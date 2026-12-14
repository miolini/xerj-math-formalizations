module

public import Mathlib.ModelTheory.Satisfiability

/-!
# Soundness Theorem for First-Order and Propositional Logic (Q693083)

This file defines a Hilbert-style deductive proof system `BoundedProvable` / `Provable` over
Mathlib's `FirstOrder.Language` (`BoundedFormula`, `Formula`, `Sentence`) and proves:
1. `soundness_bounded` and `soundness`: every syntactically provable formula/sentence is
   semantically valid in every model of `T` (`Provable T φ → T ⊨ᵇ φ`).
2. `consistent_of_satisfiable`: every satisfiable first-order theory `T` is syntactically
   consistent (`¬ Provable T ⊥`).
-/

public section

namespace SoundnessTheorem

open FirstOrder FirstOrder.Language

section Helpers

/-- Variable substitution map replacing the bound variable at index `m` (with `m ≤ k`)
by `t : L.Term (α ⊕ Fin k)` and shifting bound variables above `m` down by `1`. -/
def substVar {L : Language} {α : Type*} {k : ℕ} (m : ℕ) (hm : m ≤ k)
    (t : L.Term (α ⊕ Fin k)) : α ⊕ Fin (k + 1) → L.Term (α ⊕ Fin k)
  | Sum.inl a => Term.var (Sum.inl a)
  | Sum.inr j =>
    if hlt : j.val < m then
      Term.var (Sum.inr ⟨j.val, Nat.lt_of_lt_of_le hlt hm⟩)
    else if heq : j.val = m then
      t
    else
      Term.var (Sum.inr ⟨j.val - 1, by have := j.isLt; omega⟩)

/-- Substitute the bound variable at index `m` (with `m ≤ k`) in a bounded formula
with a term `t : L.Term (α ⊕ Fin k)`. -/
def substAt {L : Language} {α : Type*} : ∀ {k : ℕ} (m : ℕ), m ≤ k → L.Term (α ⊕ Fin k) →
    L.BoundedFormula α (k + 1) → L.BoundedFormula α k
  | _, _, _, _, .falsum => .falsum
  | _, m, hm, t, .equal t₁ t₂ =>
      .equal (t₁.subst (substVar m hm t)) (t₂.subst (substVar m hm t))
  | _, m, hm, t, .rel R ts =>
      .rel R (fun i => (ts i).subst (substVar m hm t))
  | _, m, hm, t, .imp φ ψ =>
      (substAt m hm t φ).imp (substAt m hm t ψ)
  | k, m, hm, t, .all φ =>
      (substAt m (hm.trans k.le_succ) (t.liftAt 1 k) φ).all

/-- Instantiate the outermost bound variable of `φ : L.BoundedFormula α (n + 1)`
with `t : L.Term (α ⊕ Fin n)`. -/
def substLast {L : Language} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) (t : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  substAt n (le_refl n) t φ

/-- Right-nested implication chain `φ₁ ⟹ φ₂ ⟹ ... ⟹ ψ`. -/
def impChain {L : Language} {α : Type*} {n : ℕ} :
    List (L.BoundedFormula α n) → L.BoundedFormula α n → L.BoundedFormula α n
  | [], ψ => ψ
  | φ :: φs, ψ => φ ⟹ impChain φs ψ

/-- Insert `b : M` at index `m` (with `m ≤ k`) into `xs : Fin k → M`. -/
private def insertAt {M : Type*} {k : ℕ} (m : ℕ) (hm : m ≤ k) (b : M) (xs : Fin k → M) :
    Fin (k + 1) → M :=
  fun j =>
    if hlt : j.val < m then xs ⟨j.val, Nat.lt_of_lt_of_le hlt hm⟩
    else if heq : j.val = m then b
    else xs ⟨j.val - 1, by have := j.isLt; omega⟩

private lemma realize_substVar {L : Language} {α : Type*} {M : Type*} [L.Structure M]
    {k : ℕ} (m : ℕ) (hm : m ≤ k) (t : L.Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) (s : L.Term (α ⊕ Fin (k + 1))) :
    (s.subst (substVar m hm t)).realize (Sum.elim v xs) =
      s.realize (Sum.elim v (insertAt m hm (t.realize (Sum.elim v xs)) xs)) := by
  rw [Term.realize_subst]
  congr 1
  ext x
  rcases x with a | j
  · rfl
  · simp only [substVar, insertAt, Sum.elim_inr]
    split_ifs <;> rfl

private lemma realize_liftAt_top {L : Language} {α : Type*} {M : Type*} [L.Structure M]
    {k : ℕ} (t : L.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) (a : M) :
    (t.liftAt 1 k).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [Term.realize_liftAt]
  congr 1
  ext x
  rcases x with b | i
  · rfl
  · have hcast : ∀ i : Fin k, Fin.castLE (Nat.le_succ k) i = i.castSucc := fun _ => Fin.ext rfl
    simp [Fin.castAdd, hcast, Fin.snoc_castSucc]

private lemma snoc_insertAt {M : Type*} {k' m : ℕ} (hm : m ≤ k')
    (b : M) (xs : Fin k' → M) (a : M) :
    Fin.snoc (insertAt m hm b xs) a =
      insertAt m (hm.trans k'.le_succ) b (Fin.snoc xs a) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.snoc_last]
    simp only [insertAt, Fin.val_last]
    split_ifs with h1 h2
    · omega
    · omega
    · have hk : (⟨k' + 1 - 1, by omega⟩ : Fin (k' + 1)) = Fin.last k' := Fin.ext (by simp)
      rw [hk, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    simp only [insertAt, Fin.val_castSucc]
    split_ifs with hlt heq
    · have hi : (⟨i.val, Nat.lt_of_lt_of_le hlt (hm.trans k'.le_succ)⟩ : Fin (k' + 1)) =
          Fin.castSucc ⟨i.val, Nat.lt_of_lt_of_le hlt hm⟩ := Fin.ext rfl
      rw [hi, Fin.snoc_castSucc]
    · rfl
    · have hi : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (k' + 1)) =
          Fin.castSucc ⟨i.val - 1, by have := i.isLt; omega⟩ := Fin.ext rfl
      rw [hi, Fin.snoc_castSucc]

private lemma realize_substAt {L : Language} {α : Type*} {M : Type*} [L.Structure M] :
    ∀ {k : ℕ} (m : ℕ) (hm : m ≤ k) (t : L.Term (α ⊕ Fin k))
      (φ : L.BoundedFormula α (k + 1)) (v : α → M) (xs : Fin k → M),
      (substAt m hm t φ).Realize v xs ↔
        φ.Realize v (insertAt m hm (t.realize (Sum.elim v xs)) xs)
  | _, _, _, _, .falsum, _, _ => by simp [substAt, BoundedFormula.Realize]
  | _, m, hm, t, .equal t₁ t₂, v, xs => by
    simp only [substAt, BoundedFormula.Realize]
    simp_rw [realize_substVar]
  | _, m, hm, t, .rel R ts, v, xs => by
    simp only [substAt, BoundedFormula.Realize]
    simp_rw [realize_substVar]
  | _, m, hm, t, .imp φ₁ φ₂, v, xs => by
    simp [substAt, BoundedFormula.Realize, realize_substAt m hm t φ₁, realize_substAt m hm t φ₂]
  | k', m, hm, t, .all φ, v, xs => by
    simp only [substAt, BoundedFormula.realize_all]
    refine forall_congr' fun a => ?_
    rw [realize_substAt m (hm.trans k'.le_succ) (t.liftAt 1 k') φ v (Fin.snoc xs a)]
    rw [realize_liftAt_top, snoc_insertAt hm]

private lemma realize_substLast {L : Language} {α : Type*} {M : Type*} [L.Structure M]
    {n : ℕ} (φ : L.BoundedFormula α (n + 1)) (t : L.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (substLast φ t).Realize v xs ↔ φ.Realize v (Fin.snoc xs (t.realize (Sum.elim v xs))) := by
  have h : insertAt n (le_refl n) (t.realize (Sum.elim v xs)) xs =
      Fin.snoc xs (t.realize (Sum.elim v xs)) := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]
      simp [insertAt]
    · rw [Fin.snoc_castSucc]
      simp [insertAt, i.isLt]
  rw [← h]
  exact realize_substAt n (le_refl n) t φ v xs

private lemma realize_impChain {L : Language} {α : Type*} {M : Type*} [L.Structure M]
    {n : ℕ} (φs : List (L.BoundedFormula α n)) (ψ : L.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (impChain φs ψ).Realize v xs ↔ (∀ φ ∈ φs, φ.Realize v xs) → ψ.Realize v xs := by
  induction φs with
  | nil => simp [impChain]
  | cons φ φs ih =>
    simp only [impChain, BoundedFormula.realize_imp, ih, List.mem_cons, forall_eq_or_imp,
      and_imp]

end Helpers

/-- Hilbert-style deductive proof system for first-order logic over a theory `T` on
bounded formulas `L.BoundedFormula α n`. -/
inductive BoundedProvable {L : Language} (T : L.Theory) (α : Type*) :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | of_mem {n : ℕ} {φ : L.Sentence} (h : φ ∈ T) :
      BoundedProvable T α ((φ.relabel Empty.elim).liftAt n 0)
  | k_ax {n : ℕ} (φ ψ : L.BoundedFormula α n) :
      BoundedProvable T α (φ ⟹ ψ ⟹ φ)
  | s_ax {n : ℕ} (φ ψ χ : L.BoundedFormula α n) :
      BoundedProvable T α ((φ ⟹ ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ (φ ⟹ χ))
  | contra_ax {n : ℕ} (φ ψ : L.BoundedFormula α n) :
      BoundedProvable T α ((∼φ ⟹ ∼ψ) ⟹ ψ ⟹ φ)
  | univ_inst {n : ℕ} (φ : L.BoundedFormula α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
      BoundedProvable T α (∀' φ ⟹ substLast φ t)
  | univ_dist {n : ℕ} (φ ψ : L.BoundedFormula α (n + 1)) :
      BoundedProvable T α (∀' (φ ⟹ ψ) ⟹ (∀' φ ⟹ ∀' ψ))
  | vac_univ {n : ℕ} (φ : L.BoundedFormula α n) :
      BoundedProvable T α (φ ⟹ ∀' (φ.liftAt 1 n))
  | eq_refl {n : ℕ} (t : L.Term (α ⊕ Fin n)) :
      BoundedProvable T α (t =' t)
  | eq_symm {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
      BoundedProvable T α (t₁ =' t₂ ⟹ t₂ =' t₁)
  | eq_trans {n : ℕ} (t₁ t₂ t₃ : L.Term (α ⊕ Fin n)) :
      BoundedProvable T α (t₁ =' t₂ ⟹ t₂ =' t₃ ⟹ t₁ =' t₃)
  | eq_func {n k : ℕ} (f : L.Functions k) (s t : Fin k → L.Term (α ⊕ Fin n)) :
      BoundedProvable T α
        (impChain (List.ofFn fun i => s i =' t i) (Term.func f s =' Term.func f t))
  | eq_rel {n k : ℕ} (R : L.Relations k) (s t : Fin k → L.Term (α ⊕ Fin n)) :
      BoundedProvable T α
        (impChain (List.ofFn fun i => s i =' t i) (R.boundedFormula s ⟹ R.boundedFormula t))
  | mp {n : ℕ} {φ ψ : L.BoundedFormula α n} :
      BoundedProvable T α (φ ⟹ ψ) → BoundedProvable T α φ → BoundedProvable T α ψ
  | gen {n : ℕ} {φ : L.BoundedFormula α (n + 1)} :
      BoundedProvable T α φ → BoundedProvable T α (∀' φ)

/-- Hilbert-style provability of a first-order sentence `φ : L.Sentence` from theory `T`. -/
def Provable {L : Language} (T : L.Theory) (φ : L.Sentence) : Prop :=
  BoundedProvable T Empty φ

/-- **First-Order Soundness (Bounded Formulas)** (Q693083):
every bounded formula derivable from `T` is realized in every model of `T` under any
variable assignment. -/
theorem soundness_bounded {L : Language} {T : L.Theory} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : BoundedProvable T α φ) :
    ∀ (M : Type*) [L.Structure M] [M ⊨ T] (v : α → M) (xs : Fin n → M),
      φ.Realize v xs := by
  induction h with
  | @of_mem n φ hmem =>
    intro M _ hM v xs
    rw [BoundedFormula.realize_liftAt (Nat.zero_le 0)]
    dsimp [Formula.relabel]
    rw [BoundedFormula.realize_relabel]
    have hreal : M ⊨ φ := Theory.realize_sentence_of_mem T hmem
    simpa [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (Sum.elim v _ ∘ Sum.inl ∘ Empty.elim) default,
      Subsingleton.elim (xs ∘ fun i : Fin 0 => i.addNat n) default] using hreal
  | k_ax φ ψ =>
    intro M _ _ v xs
    simp only [BoundedFormula.realize_imp]
    exact fun hφ _ => hφ
  | s_ax φ ψ χ =>
    intro M _ _ v xs
    simp only [BoundedFormula.realize_imp]
    exact fun h1 h2 hφ => h1 hφ (h2 hφ)
  | contra_ax φ ψ =>
    intro M _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not]
    intro h1 hψ
    by_contra hφ
    exact h1 hφ hψ
  | univ_inst φ t =>
    intro M _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, realize_substLast]
    intro hall
    exact hall (t.realize (Sum.elim v xs))
  | univ_dist φ ψ =>
    intro M _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all]
    intro h1 h2 a
    exact h1 a (h2 a)
  | vac_univ φ =>
    intro M _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_liftAt_one_self]
    intro hφ a
    simpa [Fin.snoc_comp_castSucc] using hφ
  | eq_refl t =>
    intro M _ _ v xs
    simp
  | eq_symm t₁ t₂ =>
    intro M _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
    exact Eq.symm
  | eq_trans t₁ t₂ t₃ =>
    intro M _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
    exact Eq.trans
  | eq_func f s t =>
    intro M _ _ v xs
    rw [realize_impChain]
    intro heq
    have hst : (fun i => (s i).realize (Sum.elim v xs)) =
        (fun i => (t i).realize (Sum.elim v xs)) := by
      funext i
      exact (BoundedFormula.realize_bdEqual _ _).mp (heq _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    simp [Term.realize_func, hst]
  | eq_rel R s t =>
    intro M _ _ v xs
    rw [realize_impChain]
    intro heq
    have hst : (fun i => (s i).realize (Sum.elim v xs)) =
        (fun i => (t i).realize (Sum.elim v xs)) := by
      funext i
      exact (BoundedFormula.realize_bdEqual _ _).mp (heq _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    simp [BoundedFormula.Realize, hst]
  | mp _ _ ih1 ih2 =>
    intro M _ hM v xs
    have h1 := (BoundedFormula.realize_imp).mp (ih1 M v xs)
    exact h1 (ih2 M v xs)
  | gen _ ih =>
    intro M _ hM v xs
    rw [BoundedFormula.realize_all]
    intro a
    exact ih M v (Fin.snoc xs a)

/-- **First-Order Soundness (Model-Class Form)** (Q693083):
every bounded formula derivable from `T` is semantically modeled by `T` (`T ⊨ᵇ φ`). -/
theorem soundness_modelsBoundedFormula {L : Language} {T : L.Theory} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : BoundedProvable T α φ) : T ⊨ᵇ φ := by
  intro M v xs
  exact soundness_bounded h M v xs

/-- **First-Order Soundness Theorem** (Q693083):
every sentence `φ` provable from a first-order theory `T` holds in every model of `T`
(`Provable T φ → T ⊨ᵇ φ`). -/
theorem soundness {L : Language} {T : L.Theory} {φ : L.Sentence}
    (h : Provable T φ) : T ⊨ᵇ φ :=
  soundness_modelsBoundedFormula h

/-- Every sentence `φ` provable from `T` is realized in any `L`-structure `M` satisfying `T`. -/
theorem realize_of_provable {L : Language} {T : L.Theory} {φ : L.Sentence}
    (h : Provable T φ) (M : Type*) [L.Structure M] [M ⊨ T] : M ⊨ φ := by
  simpa [Sentence.Realize, Formula.Realize, Subsingleton.elim Empty.elim default,
    Subsingleton.elim Fin.elim0 default] using soundness_bounded h M Empty.elim Fin.elim0

/-- **Consistency Corollary** (Q693083):
every satisfiable first-order theory `T` is syntactically consistent (`¬ Provable T ⊥`). -/
theorem consistent_of_satisfiable {L : Language} {T : L.Theory}
    (h : T.IsSatisfiable) : ¬ Provable T (⊥ : L.Sentence) := by
  intro hbot
  obtain ⟨M⟩ := h
  have hreal : M ⊨ (⊥ : L.Sentence) := realize_of_provable hbot M
  exact (BoundedFormula.realize_bot (L := L) (M := M) (v := Empty.elim) (xs := Fin.elim0)).mp hreal

end SoundnessTheorem
