/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.ModelTheory.Substructures
public import Mathlib.SetTheory.Ordinal.Family

/-!
# Levy-Montague Reflection Theorem

This file formalizes the Levy-Montague reflection theorem for first-order logic over a
continuous cumulative hierarchy `V : Ordinal.{u} → L.Substructure M` (with `M : Type u`).

Main results:

1. `tarski_vaught_reflection`: Tarski-Vaught test for a subformula-closed set `Φ` of bounded
   formulas: if `S ≤ M` contains witnesses in `M` for every negated universal formula in `Φ`
   with parameters from `S`, then `S` reflects all formulas in `Φ`.
2. `reflection_theorem`: For any continuous, monotone, exhaustive hierarchy
   `V : Ordinal.{u} → L.Substructure M`, any finite subformula-closed set `Φ`, and any starting
   stage `α₀`, there exists a stage `β ≥ α₀` such that `V β` reflects every formula in `Φ`.
3. `reflection_theorem_sentences`: Corollary for any finite set of sentences `Φ : Finset L.Sentence`,
   via the finite subformula closure `subformulas`.
-/

@[expose] public section

namespace ReflectionTheorem

universe u

open FirstOrder Language

section TarskiVaught

private lemma coe_realize_term {L : Language} {M : Type*} [L.Structure M]
    (S : L.Substructure M) {α : Type*} (v : α → S) (t : L.Term α) :
    ((t.realize v : S) : M) = t.realize (fun x => (v x : M)) := by
  induction t with
  | var _ => rfl
  | @func l f ts ih =>
    simp only [Term.realize]
    change Structure.funMap (M := M) f (fun i => ((ts i).realize v : S) : Fin l → M) = _
    congr 1; funext i; exact ih i

/-- A set of pairs `⟨n, φ⟩` (with `φ : L.BoundedFormula Empty n`) is closed under immediate
subformulas if it contains both components of every implication and the body of every universal
quantifier. -/
def IsSubformulaClosed {L : Language} (Φ : Set (Σ n, L.BoundedFormula Empty n)) : Prop :=
  (∀ {n} {φ₁ φ₂ : L.BoundedFormula Empty n}, ⟨n, φ₁ ⟹ φ₂⟩ ∈ Φ → ⟨n, φ₁⟩ ∈ Φ ∧ ⟨n, φ₂⟩ ∈ Φ) ∧
  (∀ {n} {ψ : L.BoundedFormula Empty (n + 1)}, ⟨n, ∀' ψ⟩ ∈ Φ → ⟨n + 1, ψ⟩ ∈ Φ)

/-- **Tarski-Vaught test for a subformula-closed set**:
If `S : L.Substructure M` contains a witness in `S` whenever `M` has a witness for a negated
universal formula `¬ (∀' ψ)` with `⟨n, ∀' ψ⟩ ∈ Φ` and parameters from `S`, then `S` reflects
every formula in `Φ`. -/
theorem tarski_vaught_reflection {L : Language} {M : Type*} [L.Structure M]
    (S : L.Substructure M) {Φ : Set (Σ n, L.BoundedFormula Empty n)}
    (hclosed : IsSubformulaClosed Φ)
    (hwit : ∀ {n} (ψ : L.BoundedFormula Empty (n + 1)) (xs : Fin n → S),
      ⟨n, ∀' ψ⟩ ∈ Φ →
      (∃ y : M, ¬ ψ.Realize Empty.elim (Fin.snoc (fun i => (xs i : M)) y)) →
      ∃ y : S, ¬ ψ.Realize Empty.elim (Fin.snoc (fun i => (xs i : M)) (y : M))) :
    ∀ {n} (φ : L.BoundedFormula Empty n), ⟨n, φ⟩ ∈ Φ →
      ∀ xs : Fin n → S, φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (fun i => (xs i : M))
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, _, xs => by
    simp only [BoundedFormula.Realize]
    have h1 : ((t₁.realize (Sum.elim Empty.elim xs) : S) : M) =
        t₁.realize (Sum.elim Empty.elim (fun i => (xs i : M))) := by
      rw [coe_realize_term]
      congr 1; funext x; rcases x with e | i; exact Empty.elim e; rfl
    have h2 : ((t₂.realize (Sum.elim Empty.elim xs) : S) : M) =
        t₂.realize (Sum.elim Empty.elim (fun i => (xs i : M))) := by
      rw [coe_realize_term]
      congr 1; funext x; rcases x with e | i; exact Empty.elim e; rfl
    rw [← h1, ← h2, Subtype.coe_inj]
  | _, .rel R ts, _, xs => by
    simp only [BoundedFormula.Realize]
    have hfun : (fun i => (((ts i).realize (Sum.elim Empty.elim xs) : S) : M)) =
        (fun i => (ts i).realize (Sum.elim Empty.elim (fun j => (xs j : M)))) := by
      funext i
      rw [coe_realize_term]
      congr 1; funext x; rcases x with e | j; exact Empty.elim e; rfl
    change Structure.RelMap (M := M) R (fun i => (((ts i).realize (Sum.elim Empty.elim xs) : S) : M)) ↔ _
    rw [hfun]
  | _, .imp φ₁ φ₂, hmem, xs => by
    have ⟨h1, h2⟩ := hclosed.1 hmem
    simp only [BoundedFormula.Realize]
    rw [tarski_vaught_reflection S hclosed hwit φ₁ h1 xs,
      tarski_vaught_reflection S hclosed hwit φ₂ h2 xs]
  | n, .all ψ, hmem, xs => by
    have hbody := hclosed.2 hmem
    simp only [BoundedFormula.realize_all]
    constructor
    · intro hS
      by_contra hM
      push Not at hM
      obtain ⟨y, hy⟩ := hwit ψ xs hmem hM
      have hyS : ψ.Realize Empty.elim (Fin.snoc xs y) := hS y
      rw [tarski_vaught_reflection S hclosed hwit ψ hbody (Fin.snoc xs y)] at hyS
      have hsnoc : (fun i => (((Fin.snoc xs y : Fin (n + 1) → S) i : S) : M)) =
          Fin.snoc (fun i => (xs i : M)) (y : M) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      rw [hsnoc] at hyS
      exact hy hyS
    · intro hM y
      rw [tarski_vaught_reflection S hclosed hwit ψ hbody (Fin.snoc xs y)]
      have hsnoc : (fun i => (((Fin.snoc xs y : Fin (n + 1) → S) i : S) : M)) =
          Fin.snoc (fun i => (xs i : M)) (y : M) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      rw [hsnoc]
      exact hM (y : M)

end TarskiVaught

section Subformulas

open Classical

/-- Finite set of all subformulas of a bounded formula `φ : L.BoundedFormula Empty n`. -/
noncomputable def subformulas {L : Language} :
    ∀ {n : ℕ}, L.BoundedFormula Empty n → Finset (Σ m, L.BoundedFormula Empty m)
  | n, .falsum => {⟨n, .falsum⟩}
  | n, φ@(.equal _ _) => {⟨n, φ⟩}
  | n, φ@(.rel _ _) => {⟨n, φ⟩}
  | n, φ@(.imp φ₁ φ₂) => insert ⟨n, φ⟩ (subformulas φ₁ ∪ subformulas φ₂)
  | n, φ@(.all ψ) => insert ⟨n, φ⟩ (subformulas ψ)

lemma mem_subformulas_self {L : Language} {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ⟨n, φ⟩ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

lemma isSubformulaClosed_subformulas {L : Language} {n : ℕ} (φ : L.BoundedFormula Empty n) :
    IsSubformulaClosed (subformulas φ : Set (Σ m, L.BoundedFormula Empty m)) := by
  induction φ with
  | falsum =>
    refine ⟨(by intro m _ _ h; simp [subformulas] at h; rcases h with ⟨rfl, h⟩; cases h),
      (by intro m _ h; simp [subformulas] at h; rcases h with ⟨rfl, h⟩; cases h)⟩
  | equal t₁ t₂ =>
    refine ⟨(by intro m _ _ h; simp [subformulas] at h; rcases h with ⟨rfl, h⟩; cases h),
      (by intro m _ h; simp [subformulas] at h; rcases h with ⟨rfl, h⟩; cases h)⟩
  | rel R ts =>
    refine ⟨(by intro m _ _ h; simp [subformulas] at h; rcases h with ⟨rfl, h⟩; cases h),
      (by intro m _ h; simp [subformulas] at h; rcases h with ⟨rfl, h⟩; cases h)⟩
  | imp φ₁ φ₂ ih1 ih2 =>
    refine ⟨?_, ?_⟩
    · intro m ψ₁ ψ₂ h
      simp only [Finset.mem_coe, subformulas, Finset.mem_insert, Finset.mem_union] at h ⊢
      rcases h with h | h | h
      · have hm : m = _ := congrArg Sigma.fst h
        subst hm
        have h' : ψ₁ ⟹ ψ₂ = φ₁ ⟹ φ₂ := eq_of_heq (Sigma.ext_iff.mp h).2
        cases h'
        exact ⟨Or.inr (Or.inl (mem_subformulas_self _)), Or.inr (Or.inr (mem_subformulas_self _))⟩
      · have := ih1.1 h
        exact ⟨Or.inr (Or.inl this.1), Or.inr (Or.inl this.2)⟩
      · have := ih2.1 h
        exact ⟨Or.inr (Or.inr this.1), Or.inr (Or.inr this.2)⟩
    · intro m ψ h
      simp only [Finset.mem_coe, subformulas, Finset.mem_insert, Finset.mem_union] at h ⊢
      rcases h with h | h | h
      · cases (Sigma.ext_iff.mp h).1
        have h' : ∀' ψ = φ₁ ⟹ φ₂ := eq_of_heq (Sigma.ext_iff.mp h).2
        cases h'
      · exact Or.inr (Or.inl (ih1.2 h))
      · exact Or.inr (Or.inr (ih2.2 h))
  | all ψ ih =>
    refine ⟨?_, ?_⟩
    · intro m ψ₁ ψ₂ h
      simp only [Finset.mem_coe, subformulas, Finset.mem_insert] at h ⊢
      rcases h with h | h
      · cases (Sigma.ext_iff.mp h).1
        have h' : ψ₁ ⟹ ψ₂ = ∀' ψ := eq_of_heq (Sigma.ext_iff.mp h).2
        cases h'
      · have := ih.1 h
        exact ⟨Or.inr this.1, Or.inr this.2⟩
    · intro m χ h
      simp only [Finset.mem_coe, subformulas, Finset.mem_insert] at h ⊢
      rcases h with h | h
      · have hm : m = _ := congrArg Sigma.fst h
        subst hm
        have h' : ∀' χ = ∀' ψ := eq_of_heq (Sigma.ext_iff.mp h).2
        cases h'
        exact Or.inr (mem_subformulas_self _)
      · exact Or.inr (ih.2 h)

lemma isSubformulaClosed_biUnion_subformulas {L : Language} (Φ : Finset L.Sentence) :
    IsSubformulaClosed ((Φ.biUnion fun φ => subformulas φ : Finset _) :
      Set (Σ m, L.BoundedFormula Empty m)) := by
  refine ⟨?_, ?_⟩
  · intro m ψ₁ ψ₂ h
    simp only [Finset.mem_coe, Finset.mem_biUnion] at h
    obtain ⟨φ, hφ, hmem⟩ := h
    have ⟨h1, h2⟩ := (isSubformulaClosed_subformulas φ).1 hmem
    exact ⟨Finset.mem_biUnion.mpr ⟨φ, hφ, h1⟩, Finset.mem_biUnion.mpr ⟨φ, hφ, h2⟩⟩
  · intro m χ h
    simp only [Finset.mem_coe, Finset.mem_biUnion] at h
    obtain ⟨φ, hφ, hmem⟩ := h
    exact Finset.mem_biUnion.mpr ⟨φ, hφ, (isSubformulaClosed_subformulas φ).2 hmem⟩

end Subformulas

section Reflection

open Classical

/-- **Levy-Montague reflection theorem**:
Let `V : Ordinal.{u} → L.Substructure M` be a monotone, countably continuous, and exhaustive
cumulative hierarchy of substructures of `M : Type u`. For any finite set `Φ` of bounded formulas
closed under subformulas and any ordinal `α₀ : Ordinal.{u}`, there exists an ordinal `β ≥ α₀`
such that `V β` reflects every formula in `Φ`. -/
theorem reflection_theorem {L : Language} {M : Type u} [L.Structure M]
    (V : Ordinal.{u} → L.Substructure M)
    (hmono : Monotone V)
    (hcont : ∀ (s : ℕ → Ordinal.{u}), Monotone s →
      (V (⨆ n, s n) : Set M) = ⋃ n, (V (s n) : Set M))
    (hexh : ⋃ α : Ordinal.{u}, (V α : Set M) = Set.univ)
    (Φ : Finset (Σ n, L.BoundedFormula Empty n))
    (hclosed : IsSubformulaClosed (Φ : Set (Σ n, L.BoundedFormula Empty n)))
    (α₀ : Ordinal.{u}) :
    ∃ β : Ordinal.{u}, α₀ ≤ β ∧
      ∀ {n} (φ : L.BoundedFormula Empty n), ⟨n, φ⟩ ∈ Φ →
        ∀ xs : Fin n → V β, φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (fun i => (xs i : M)) := by
  have h_ex_stage : ∀ y : M, ∃ γ : Ordinal.{u}, y ∈ V γ := by
    intro y
    have hy : y ∈ (Set.univ : Set M) := Set.mem_univ y
    rw [← hexh, Set.mem_iUnion] at hy
    exact hy
  -- For a stage `α`, `nextStage α` bounds witnesses for all universal formulas in `Φ`
  -- with parameters in `V α`.
  let witnessStage : ∀ (p : Σ n, L.BoundedFormula Empty n) (xs : Fin p.1 → M), Ordinal.{u} :=
    fun p xs =>
      match p.2 with
      | .all ψ =>
        if h : ∃ y : M, ¬ ψ.Realize Empty.elim (Fin.snoc xs y) then
          Classical.choose (h_ex_stage (Classical.choose h))
        else 0
      | _ => 0
  let nextStage : Ordinal.{u} → Ordinal.{u} := fun α =>
    α ⊔ Φ.sup (fun p => ⨆ xs : Fin p.1 → V α, witnessStage p (fun i => (xs i : M)))
  have h_next_ge : ∀ α, α ≤ nextStage α := fun α => le_sup_left
  let seq : ℕ → Ordinal.{u} := Nat.rec α₀ (fun _ prev => nextStage prev)
  have hseq_mono : Monotone seq := by
    intro m n hmn
    induction hmn with
    | refl => exact le_refl _
    | step _ ih => exact ih.trans (h_next_ge _)
  let β : Ordinal.{u} := ⨆ n : ℕ, seq n
  have hβ_small : Small.{u} (Set.range seq) :=
    small_of_surjective (f := fun x : ULift.{u} ℕ => (⟨seq x.down, x.down, rfl⟩ : Set.range seq))
      (fun ⟨_, n, rfl⟩ => ⟨ULift.up n, rfl⟩)
  have hβ_bdd : BddAbove (Set.range seq) := @Ordinal.bddAbove_of_small (Set.range seq) hβ_small
  have hα₀_le : α₀ ≤ β := le_ciSup hβ_bdd 0
  refine ⟨β, hα₀_le, ?_⟩
  apply tarski_vaught_reflection (V β) hclosed
  intro n ψ xs hmem ⟨y, hy⟩
  have hxs_mem : ∀ i : Fin n, (xs i : M) ∈ V β := fun i => (xs i).2
  have hcont_β := hcont seq hseq_mono
  have h_exists_stage : ∀ i : Fin n, ∃ k : ℕ, (xs i : M) ∈ V (seq k) := by
    intro i
    have hi : (xs i : M) ∈ (V β : Set M) := hxs_mem i
    rw [hcont_β, Set.mem_iUnion] at hi
    exact hi
  choose k_of hk_of using h_exists_stage
  let K : ℕ := Finset.univ.sup k_of
  have hxs_K : ∀ i : Fin n, (xs i : M) ∈ V (seq K) := by
    intro i
    exact hmono (hseq_mono (Finset.le_sup (f := k_of) (Finset.mem_univ i))) (hk_of i)
  let xsK : Fin n → V (seq K) := fun i => ⟨(xs i : M), hxs_K i⟩
  have h_ex_wit : ∃ y' : M, ¬ ψ.Realize Empty.elim (Fin.snoc (fun i => (xsK i : M)) y') :=
    ⟨y, hy⟩
  let y' : M := Classical.choose h_ex_wit
  have hy' : ¬ ψ.Realize Empty.elim (Fin.snoc (fun i => (xsK i : M)) y') :=
    Classical.choose_spec h_ex_wit
  let γ := Classical.choose (h_ex_stage y')
  have hy'_mem : y' ∈ V γ := Classical.choose_spec (h_ex_stage y')
  have hγ_eq : witnessStage ⟨n, ∀' ψ⟩ (fun i => (xsK i : M)) = γ := by
    dsimp [witnessStage]
    split_ifs
    rfl
  have hγ_le_next : γ ≤ nextStage (seq K) := by
    rw [← hγ_eq]
    refine le_trans ?_ le_sup_right
    have h_bdd_xs : BddAbove (Set.range fun zs : Fin n → V (seq K) =>
        witnessStage ⟨n, ∀' ψ⟩ (fun i => (zs i : M))) := Ordinal.bddAbove_of_small
    exact le_trans (le_ciSup h_bdd_xs xsK) (Finset.le_sup (f := fun p =>
      ⨆ zs : Fin p.1 → V (seq K), witnessStage p (fun i => (zs i : M))) hmem)
  have hγ_le_β : γ ≤ β := le_trans hγ_le_next (le_ciSup hβ_bdd (K + 1))
  have hy'_β : y' ∈ V β := hmono hγ_le_β hy'_mem
  exact ⟨⟨y', hy'_β⟩, hy'⟩

/-- **Levy-Montague reflection theorem for sentences**:
For any finite set of sentences `Φ : Finset L.Sentence` and any starting stage `α₀ : Ordinal.{u}`,
there exists `β ≥ α₀` such that `V β` reflects every sentence in `Φ`. -/
theorem reflection_theorem_sentences {L : Language} {M : Type u} [L.Structure M]
    (V : Ordinal.{u} → L.Substructure M)
    (hmono : Monotone V)
    (hcont : ∀ (s : ℕ → Ordinal.{u}), Monotone s →
      (V (⨆ n, s n) : Set M) = ⋃ n, (V (s n) : Set M))
    (hexh : ⋃ α : Ordinal.{u}, (V α : Set M) = Set.univ)
    (Φ : Finset L.Sentence) (α₀ : Ordinal.{u}) :
    ∃ β : Ordinal.{u}, α₀ ≤ β ∧ ∀ φ ∈ Φ, (V β ⊨ φ ↔ M ⊨ φ) := by
  obtain ⟨β, hβ, hrefl⟩ := reflection_theorem V hmono hcont hexh
    (Φ.biUnion fun φ => subformulas φ) (isSubformulaClosed_biUnion_subformulas Φ) α₀
  refine ⟨β, hβ, fun φ hφ => ?_⟩
  have hmem : ⟨0, φ⟩ ∈ Φ.biUnion fun ψ => subformulas ψ :=
    Finset.mem_biUnion.mpr ⟨φ, hφ, mem_subformulas_self φ⟩
  have h := hrefl φ hmem Fin.elim0
  simp only [Sentence.Realize, Formula.Realize]
  convert h

end Reflection

end ReflectionTheorem
