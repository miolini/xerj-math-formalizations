module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.Zorn

/-!
# Gödel's Completeness Theorem for First-Order Logic (Q902052)

This file proves Gödel's completeness theorem for first-order logic over Mathlib's
`FirstOrder.Language`:
1. A Hilbert-style deductive proof system `BoundedProvable` / `Provable` (with standard
   propositional, quantifier, nonempty-domain, and equality axioms, plus modus ponens and
   generalization).
2. `soundness`: `Provable T φ → T ⊨ᵇ φ`.
3. `lindenbaum`: every consistent theory extends to a maximal consistent theory.
4. Henkin witness construction and term model, proving `consistent_iff_satisfiable`
   (`Consistent T ↔ T.IsSatisfiable`) and `completeness` (`T ⊨ᵇ φ → Provable T φ`).
-/

public section

namespace GodelCompleteness

open FirstOrder FirstOrder.Language

section Substitution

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

end Substitution

/-- Hilbert-style deductive proof system for first-order logic over a theory `T` on
bounded formulas `L.BoundedFormula α n`. -/
inductive BoundedProvable {L : Language} (T : L.Theory) (α : Type*) :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | of_mem {n : ℕ} {φ : L.Sentence} (h : φ ∈ T) :
      BoundedProvable T α
        (((φ.relabel Empty.elim).liftAt n 0).castLE (Nat.le_of_eq (zero_add n)))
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
  | nonempty_ax {n : ℕ} (φ : L.BoundedFormula α n) :
      BoundedProvable T α (∀' (φ.liftAt 1 n) ⟹ φ)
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

/-- A first-order theory `T` is syntactically consistent if `⊥` is not provable from `T`. -/
def Consistent {L : Language} (T : L.Theory) : Prop :=
  ¬ Provable T (⊥ : L.Sentence)

private lemma soundness_bounded {L : Language} {T : L.Theory} {α : Type*} {n : ℕ}
    {ψ : L.BoundedFormula α n} (hψ : BoundedProvable T α ψ) :
    ∀ (M : Type*) [L.Structure M] [M ⊨ T] [Nonempty M] (v : α → M) (xs : Fin n → M),
      ψ.Realize v xs := by
  induction hψ with
  | @of_mem n φ hmem =>
    intro M _ hM _ v xs
    rw [BoundedFormula.realize_castLE_of_eq (zero_add n),
      BoundedFormula.realize_liftAt (Nat.zero_le 0)]
    dsimp [Formula.relabel]
    rw [BoundedFormula.realize_relabel]
    have hreal : M ⊨ φ := Theory.realize_sentence_of_mem T hmem
    simpa [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (Sum.elim v _ ∘ Sum.inl ∘ Empty.elim) default,
      Subsingleton.elim ((xs ∘ Fin.cast _) ∘ fun i : Fin 0 => i.addNat n) default] using hreal
  | k_ax φ ψ =>
    intro M _ _ _ v xs
    simp only [BoundedFormula.realize_imp]
    exact fun hφ _ => hφ
  | s_ax φ ψ χ =>
    intro M _ _ _ v xs
    simp only [BoundedFormula.realize_imp]
    exact fun h1 h2 hφ => h1 hφ (h2 hφ)
  | contra_ax φ ψ =>
    intro M _ _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not]
    intro h1 hψ
    by_contra hφ
    exact h1 hφ hψ
  | univ_inst φ t =>
    intro M _ _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, realize_substLast]
    intro hall
    exact hall (t.realize (Sum.elim v xs))
  | univ_dist φ ψ =>
    intro M _ _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all]
    intro h1 h2 a
    exact h1 a (h2 a)
  | vac_univ φ =>
    intro M _ _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_liftAt_one_self]
    intro hφ a
    simpa [Fin.snoc_comp_castSucc] using hφ
  | nonempty_ax φ =>
    intro M _ _ hne v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_liftAt_one_self]
    intro hall
    simpa [Fin.snoc_comp_castSucc] using hall (Classical.arbitrary M)
  | eq_refl t =>
    intro M _ _ _ v xs
    simp
  | eq_symm t₁ t₂ =>
    intro M _ _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
    exact Eq.symm
  | eq_trans t₁ t₂ t₃ =>
    intro M _ _ _ v xs
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
    exact Eq.trans
  | eq_func f s t =>
    intro M _ _ _ v xs
    rw [realize_impChain]
    intro heq
    have hst : (fun i => (s i).realize (Sum.elim v xs)) =
        (fun i => (t i).realize (Sum.elim v xs)) := by
      funext i
      exact (BoundedFormula.realize_bdEqual _ _).mp (heq _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    simp [Term.realize_func, hst]
  | eq_rel R s t =>
    intro M _ _ _ v xs
    rw [realize_impChain]
    intro heq
    have hst : (fun i => (s i).realize (Sum.elim v xs)) =
        (fun i => (t i).realize (Sum.elim v xs)) := by
      funext i
      exact (BoundedFormula.realize_bdEqual _ _).mp (heq _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    simp [BoundedFormula.Realize, hst]
  | mp _ _ ih1 ih2 =>
    intro M _ hM hne v xs
    exact (BoundedFormula.realize_imp).mp (ih1 M v xs) (ih2 M v xs)
  | gen _ ih =>
    intro M _ hM hne v xs
    rw [BoundedFormula.realize_all]
    intro a
    exact ih M v (Fin.snoc xs a)

/-- **Soundness Theorem** (forward direction): every provable sentence holds in every model of `T`. -/
theorem soundness {L : Language} {T : L.Theory} {φ : L.Sentence}
    (h : Provable T φ) : T ⊨ᵇ φ := by
  intro M v xs
  exact soundness_bounded h M v xs

section Deduction

private lemma imp_refl {L : Language} {T : L.Theory} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) : BoundedProvable T α (φ ⟹ φ) := by
  have h1 := BoundedProvable.s_ax (T := T) φ (φ ⟹ φ) φ
  have h2 := BoundedProvable.k_ax (T := T) φ (φ ⟹ φ)
  exact BoundedProvable.mp (BoundedProvable.mp h1 h2) (BoundedProvable.k_ax (T := T) φ φ)

private lemma imp_trans {L : Language} {T : L.Theory} {α : Type*} {n : ℕ}
    {φ ψ χ : L.BoundedFormula α n}
    (h1 : BoundedProvable T α (φ ⟹ ψ)) (h2 : BoundedProvable T α (ψ ⟹ χ)) :
    BoundedProvable T α (φ ⟹ χ) := by
  have h3 := BoundedProvable.mp (BoundedProvable.k_ax (T := T) (ψ ⟹ χ) φ) h2
  have h4 := BoundedProvable.mp (BoundedProvable.s_ax (T := T) φ ψ χ) h3
  exact BoundedProvable.mp h4 h1

private lemma ex_falso {L : Language} {T : L.Theory} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) : BoundedProvable T α (⊥ ⟹ φ) := by
  have hbot : BoundedProvable T α (∼(⊥ : L.BoundedFormula α n)) := imp_refl ⊥
  have h1 : BoundedProvable T α (∼φ ⟹ ∼(⊥ : L.BoundedFormula α n)) :=
    BoundedProvable.mp (BoundedProvable.k_ax (∼⊥) (∼φ)) hbot
  exact BoundedProvable.mp (BoundedProvable.contra_ax φ ⊥) h1

private lemma dne {L : Language} {T : L.Theory} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) : BoundedProvable T α (∼∼φ ⟹ φ) := by
  have hS := BoundedProvable.mp (BoundedProvable.s_ax (T := T) (∼∼φ) (∼φ) ⊥) (imp_refl (∼∼φ))
  have h1 := imp_trans (BoundedProvable.k_ax (T := T) (∼φ) (∼∼φ)) hS
  exact BoundedProvable.mp (BoundedProvable.contra_ax φ (∼∼φ)) h1

private lemma term_liftAt_one_liftAt_zero {L : Language} {α : Type*} (n k : ℕ)
    (t : L.Term (α ⊕ Fin k)) :
    (t.liftAt n 0).liftAt 1 n = t.liftAt (n + 1) 0 := by
  induction t with
  | var x =>
    rcases x with a | i
    · rfl
    · simp only [Term.liftAt, Term.relabel]
      congr 1
      apply congrArg Sum.inr
      apply Fin.ext
      simp [Fin.addNat]
      omega
  | func f ts ih =>
    simp only [Term.liftAt, Term.relabel]
    congr 1
    funext i
    exact ih i

private lemma liftAt_castLE_of_eq {L : Language} {α : Type*} {m m' : ℕ} (h : m = m')
    (n' k : ℕ) (φ : L.BoundedFormula α m) :
    (φ.castLE (le_of_eq h)).liftAt n' k =
      ((φ.liftAt n' k).castLE (le_of_eq (by subst h; rfl))) := by
  subst h
  simp [BoundedFormula.castLE_rfl]

private lemma liftAt_one_liftAt_zero {L : Language} {α : Type*} (n : ℕ) :
    ∀ {k : ℕ} (ψ : L.BoundedFormula α k),
      (ψ.liftAt n 0).liftAt 1 n = ψ.liftAt (n + 1) 0
  | _, .falsum => rfl
  | k, .equal t₁ t₂ => by
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [term_liftAt_one_liftAt_zero n k t₁, term_liftAt_one_liftAt_zero n k t₂]
  | k, .rel R ts => by
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    congr 1
    funext i
    exact term_liftAt_one_liftAt_zero n k (ts i)
  | _, .imp φ₁ φ₂ => by
    change (φ₁.liftAt n 0).liftAt 1 n ⟹ (φ₂.liftAt n 0).liftAt 1 n =
      φ₁.liftAt (n + 1) 0 ⟹ φ₂.liftAt (n + 1) 0
    rw [liftAt_one_liftAt_zero n φ₁, liftAt_one_liftAt_zero n φ₂]
  | k, .all φ => by
    have h_eq1 : k + 1 + n = k + n + 1 := by omega
    have h_eq2 : k + n + 1 + 1 = k + (n + 1) + 1 := by omega
    have h_eq3 : k + 1 + (n + 1) = k + (n + 1) + 1 := by omega
    change ∀' ((BoundedFormula.castLE (le_of_eq h_eq1) (φ.liftAt n 0)).liftAt 1 n).castLE
        (le_of_eq h_eq2) =
      ∀' ((φ.liftAt (n + 1) 0).castLE (le_of_eq h_eq3))
    rw [liftAt_castLE_of_eq h_eq1 1 n (φ.liftAt n 0), liftAt_one_liftAt_zero n φ]
    simp

private lemma deduction_bounded {L : Language} {T : L.Theory} {φ : L.Sentence}
    {α : Type*} {n : ℕ} {ψ : L.BoundedFormula α n}
    (h : BoundedProvable (insert φ T) α ψ) :
    BoundedProvable T α
      (((φ.relabel Empty.elim).liftAt n 0).castLE (Nat.le_of_eq (zero_add n)) ⟹ ψ) := by
  induction h with
  | @of_mem n χ hmem =>
    rcases hmem with rfl | hmemT
    · exact imp_refl _
    · exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.of_mem hmemT)
  | k_ax _ _ => exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.k_ax _ _)
  | s_ax _ _ _ => exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.s_ax _ _ _)
  | contra_ax _ _ =>
    exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.contra_ax _ _)
  | univ_inst _ _ =>
    exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.univ_inst _ _)
  | univ_dist _ _ =>
    exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.univ_dist _ _)
  | vac_univ _ =>
    exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.vac_univ _)
  | nonempty_ax _ =>
    exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.nonempty_ax _)
  | eq_refl _ =>
    exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.eq_refl _)
  | eq_symm _ _ =>
    exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.eq_symm _ _)
  | eq_trans _ _ _ =>
    exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.eq_trans _ _ _)
  | eq_func _ _ _ =>
    exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.eq_func _ _ _)
  | eq_rel _ _ _ =>
    exact BoundedProvable.mp (BoundedProvable.k_ax _ _) (BoundedProvable.eq_rel _ _ _)
  | mp _ _ ih1 ih2 =>
    exact BoundedProvable.mp (BoundedProvable.mp (BoundedProvable.s_ax _ _ _) ih1) ih2
  | @gen n χ _ ih =>
    have h1 := BoundedProvable.gen ih
    have h2 := BoundedProvable.mp (BoundedProvable.univ_dist _ χ) h1
    have hvac := BoundedProvable.vac_univ (T := T)
      (((φ.relabel (Empty.elim : Empty → α)).liftAt n 0).castLE (Nat.le_of_eq (zero_add n)))
    rw [liftAt_castLE_of_eq (zero_add n) 1 n ((φ.relabel (Empty.elim : Empty → α)).liftAt n 0),
      liftAt_one_liftAt_zero n (φ.relabel (Empty.elim : Empty → α))] at hvac
    have hcast : (((φ.relabel (Empty.elim : Empty → α)).liftAt (n + 1) 0).castLE (by omega) :
        L.BoundedFormula α (n + 1)) =
        (((φ.relabel (Empty.elim : Empty → α)).liftAt (n + 1) 0).castLE
          (Nat.le_of_eq (zero_add (n + 1)))) := rfl
    rw [hcast] at hvac
    exact imp_trans hvac h2

private lemma term_liftAt_zero {L : Language} {α : Type*} {k : ℕ} (t : L.Term (α ⊕ Fin k)) :
    t.liftAt 0 0 = t := by
  induction t with
  | var x => rcases x with a | i <;> rfl
  | func f ts ih =>
    simp only [Term.liftAt, Term.relabel]
    congr 1
    funext i
    exact ih i

private lemma liftAt_zero {L : Language} {α : Type*} :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k), φ.liftAt 0 0 = φ
  | _, .falsum => rfl
  | _, .equal t₁ t₂ => by
    simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel, term_liftAt_zero]
  | _, .rel R ts => by
    simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel, term_liftAt_zero]
  | _, .imp φ₁ φ₂ => by
    change φ₁.liftAt 0 0 ⟹ φ₂.liftAt 0 0 = φ₁ ⟹ φ₂
    rw [liftAt_zero φ₁, liftAt_zero φ₂]
  | _, .all φ => by
    change ∀' ((φ.liftAt 0 0).castLE (by omega)) = ∀' φ
    rw [liftAt_zero φ, BoundedFormula.castLE_rfl]

theorem deduction {L : Language} {T : L.Theory} {φ ψ : L.Sentence}
    (h : Provable (insert φ T) ψ) : Provable T (φ ⟹ ψ) := by
  have h1 := deduction_bounded h
  have h0 : (((φ.relabel (Empty.elim : Empty → Empty)).liftAt 0 0).castLE
      (Nat.le_of_eq (zero_add 0))) = φ := by
    dsimp [Formula.relabel]
    rw [Subsingleton.elim (Sum.inl ∘ (Empty.elim : Empty → Empty)) Sum.inl,
      BoundedFormula.relabel_sumInl]
    simp [BoundedFormula.castLE_rfl, liftAt_zero]
  rw [h0] at h1
  exact h1

private lemma provable_not_of_inconsistent {L : Language} {T : L.Theory} {φ : L.Sentence}
    (h : ¬ Consistent (insert φ T)) : Provable T (∼φ) := by
  rw [Consistent, not_not] at h
  exact deduction h

private lemma provable_of_inconsistent_not {L : Language} {T : L.Theory} {φ : L.Sentence}
    (h : ¬ Consistent (insert (∼φ) T)) : Provable T φ := by
  have h1 : Provable T (∼∼φ) := provable_not_of_inconsistent h
  exact BoundedProvable.mp (dne φ) h1

end Deduction

section Lindenbaum

/-- A theory `T` is maximal consistent if it is consistent and contains `φ` or `∼φ` for every
sentence `φ`. -/
def MaximalConsistent {L : Language} (T : L.Theory) : Prop :=
  Consistent T ∧ ∀ φ : L.Sentence, φ ∈ T ∨ ∼φ ∈ T

private lemma boundedProvable_union_of_chain {L : Language} (C : Set L.Theory)
    (hC : IsChain (· ⊆ ·) C) (hne : C.Nonempty) :
    ∀ {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n},
      BoundedProvable (⋃₀ C) α φ → ∃ U ∈ C, BoundedProvable U α φ := by
  intro α n φ h
  induction h with
  | @of_mem n ψ hmem =>
    obtain ⟨U, hUC, hψU⟩ := hmem
    exact ⟨U, hUC, BoundedProvable.of_mem hψU⟩
  | k_ax φ ψ =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.k_ax φ ψ⟩
  | s_ax φ ψ χ =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.s_ax φ ψ χ⟩
  | contra_ax φ ψ =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.contra_ax φ ψ⟩
  | univ_inst φ t =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.univ_inst φ t⟩
  | univ_dist φ ψ =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.univ_dist φ ψ⟩
  | vac_univ φ =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.vac_univ φ⟩
  | nonempty_ax φ =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.nonempty_ax φ⟩
  | eq_refl t =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.eq_refl t⟩
  | eq_symm t₁ t₂ =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.eq_symm t₁ t₂⟩
  | eq_trans t₁ t₂ t₃ =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.eq_trans t₁ t₂ t₃⟩
  | eq_func f s t =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.eq_func f s t⟩
  | eq_rel R s t =>
    obtain ⟨U, hUC⟩ := hne
    exact ⟨U, hUC, BoundedProvable.eq_rel R s t⟩
  | mp _ _ ih1 ih2 =>
    obtain ⟨U₁, hU₁, hp1⟩ := ih1
    obtain ⟨U₂, hU₂, hp2⟩ := ih2
    have hmono : ∀ {A B : L.Theory}, A ⊆ B → ∀ {m : ℕ} {χ : L.BoundedFormula α m},
        BoundedProvable A α χ → BoundedProvable B α χ := by
      intro A B hAB m χ hχ
      induction hχ with
      | of_mem hmem => exact BoundedProvable.of_mem (hAB hmem)
      | k_ax φ ψ => exact BoundedProvable.k_ax φ ψ
      | s_ax φ ψ χ => exact BoundedProvable.s_ax φ ψ χ
      | contra_ax φ ψ => exact BoundedProvable.contra_ax φ ψ
      | univ_inst φ t => exact BoundedProvable.univ_inst φ t
      | univ_dist φ ψ => exact BoundedProvable.univ_dist φ ψ
      | vac_univ φ => exact BoundedProvable.vac_univ φ
      | nonempty_ax φ => exact BoundedProvable.nonempty_ax φ
      | eq_refl t => exact BoundedProvable.eq_refl t
      | eq_symm t₁ t₂ => exact BoundedProvable.eq_symm t₁ t₂
      | eq_trans t₁ t₂ t₃ => exact BoundedProvable.eq_trans t₁ t₂ t₃
      | eq_func f s t => exact BoundedProvable.eq_func f s t
      | eq_rel R s t => exact BoundedProvable.eq_rel R s t
      | mp _ _ ih1 ih2 => exact BoundedProvable.mp ih1 ih2
      | gen _ ih => exact BoundedProvable.gen ih
    rcases hC.total hU₁ hU₂ with h12 | h21
    · exact ⟨U₂, hU₂, BoundedProvable.mp (hmono h12 hp1) hp2⟩
    · exact ⟨U₁, hU₁, BoundedProvable.mp hp1 (hmono h21 hp2)⟩
  | gen _ ih =>
    obtain ⟨U, hU, hp⟩ := ih
    exact ⟨U, hU, BoundedProvable.gen hp⟩

/-- **Lindenbaum's Lemma**: every consistent first-order theory extends to a maximal
consistent theory. -/
theorem lindenbaum {L : Language} {T : L.Theory} (hT : Consistent T) :
    ∃ M : L.Theory, T ⊆ M ∧ MaximalConsistent M := by
  let S : Set L.Theory := { U | T ⊆ U ∧ Consistent U }
  have hT_mem : T ∈ S := ⟨Set.Subset.rfl, hT⟩
  have hchain : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ S, ∀ U ∈ C, U ⊆ ub := by
    intro C hCS hC hCne
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun U hUC => Set.subset_sUnion_of_mem hUC⟩
    · obtain ⟨U, hUC⟩ := hCne
      exact (hCS hUC).1.trans (Set.subset_sUnion_of_mem hUC)
    · intro hbot
      obtain ⟨U, hUC, hUbot⟩ := boundedProvable_union_of_chain C hC hCne hbot
      exact (hCS hUC).2 hUbot
  obtain ⟨M, hTM, hMS, hmax⟩ := zorn_subset_nonempty S hchain T hT_mem
  refine ⟨M, hTM, hMS.2, fun φ => ?_⟩
  by_cases h1 : Consistent (insert φ M)
  · left
    have hsub : M ⊆ insert φ M := Set.subset_insert φ M
    have hmemS : insert φ M ∈ S := ⟨hTM.trans hsub, h1⟩
    have heq := hmax hmemS hsub
    exact heq (Set.mem_insert φ M)
  · right
    have hnot : Provable M (∼φ) := provable_not_of_inconsistent h1
    have h2 : Consistent (insert (∼φ) M) := by
      intro hbot
      have hbot' : Provable M (∼φ ⟹ ⊥) := deduction hbot
      exact hMS.2 (BoundedProvable.mp hbot' hnot)
    have hsub : M ⊆ insert (∼φ) M := Set.subset_insert (∼φ) M
    have hmemS : insert (∼φ) M ∈ S := ⟨hTM.trans hsub, h2⟩
    have heq := hmax hmemS hsub
    exact heq (Set.mem_insert (∼φ) M)

end Lindenbaum

section Henkin

universe u v

/-- Fresh witness constants added up to stage `n`. -/
private def StageConst (L : Language.{u, v}) : ℕ → Type (max u v)
  | 0 => PEmpty
  | n + 1 => StageConst L n ⊕ (L[[StageConst L n]]).BoundedFormula Empty 1

/-- All Henkin witness constants across all stages `n : ℕ`. -/
private abbrev HenkinConst (L : Language.{u, v}) : Type (max u v) :=
  Σ n : ℕ, (L[[StageConst L n]]).BoundedFormula Empty 1

private def liftStageConst {L : Language} : ∀ {k n : ℕ}, k ≤ n → StageConst L k → StageConst L n
  | k, 0, h, c => by
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk
    exact c
  | k, n + 1, h, c =>
    if hkn : k = n + 1 then hkn ▸ c
    else Sum.inl (liftStageConst (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hkn)) c)

private lemma liftStageConst_self {L : Language} {k : ℕ} (c : StageConst L k) :
    liftStageConst (le_refl k) c = c := by
  cases k with
  | zero => rfl
  | succ k => simp [liftStageConst]

private def maxStageTerm {L : Language} {β : Type*} :
    (L[[HenkinConst L]]).Term β → ℕ
  | .var _ => 0
  | .func (l := l) f ts =>
    match l, f with
    | 0, Sum.inr ⟨k, _⟩ => k + 1
    | 0, Sum.inl _ => 0
    | _ + 1, _ => Finset.univ.sup fun i => maxStageTerm (ts i)

private def maxStageFormula {L : Language} {α : Type*} :
    ∀ {n : ℕ}, (L[[HenkinConst L]]).BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => max (maxStageTerm t₁) (maxStageTerm t₂)
  | _, .rel _ ts => Finset.univ.sup fun i => maxStageTerm (ts i)
  | _, .imp φ₁ φ₂ => max (maxStageFormula φ₁) (maxStageFormula φ₂)
  | _, .all φ => maxStageFormula φ

private def termOccurs {L : Language} (c : HenkinConst L) {β : Type*} :
    L[[HenkinConst L]].Term β → Prop
  | .var _ => False
  | .func (l := l) f ts =>
    match l, f with
    | 0, Sum.inr c' => c' = c
    | 0, Sum.inl _ => False
    | _ + 1, _ => ∃ i, termOccurs c (ts i)

private def formulaOccurs {L : Language} (c : HenkinConst L) {α : Type*} :
    ∀ {n : ℕ}, L[[HenkinConst L]].BoundedFormula α n → Prop
  | _, .falsum => False
  | _, .equal t₁ t₂ => termOccurs c t₁ ∨ termOccurs c t₂
  | _, .rel _ ts => ∃ i, termOccurs c (ts i)
  | _, .imp φ₁ φ₂ => formulaOccurs c φ₁ ∨ formulaOccurs c φ₂
  | _, .all φ => formulaOccurs c φ

private lemma not_termOccurs_of_lt {L : Language} {c : HenkinConst L} {β : Type*}
    (t : L[[HenkinConst L]].Term β) (hlt : maxStageTerm t ≤ c.1) :
    ¬ termOccurs c t := by
  induction t with
  | var _ => simp [termOccurs]
  | @func l f ts ih =>
    cases l with
    | zero =>
      rcases f with f | ⟨k, c'⟩
      · exact id
      · dsimp [maxStageTerm] at hlt
        intro heq
        change Sigma.mk k c' = c at heq
        subst heq
        dsimp at hlt
        omega
    | succ l =>
      simp only [maxStageTerm] at hlt
      rintro ⟨i, hi⟩
      exact ih i ((Finset.le_sup (Finset.mem_univ i)).trans hlt) hi

private lemma not_formulaOccurs_of_lt {L : Language} {c : HenkinConst L} {α : Type*} :
    ∀ {n : ℕ} (φ : L[[HenkinConst L]].BoundedFormula α n), maxStageFormula φ ≤ c.1 →
      ¬ formulaOccurs c φ
  | _, .falsum, _ => by simp [formulaOccurs]
  | _, .equal t₁ t₂, hlt => by
    simp only [maxStageFormula, max_le_iff] at hlt
    rintro (h | h)
    · exact not_termOccurs_of_lt t₁ hlt.1 h
    · exact not_termOccurs_of_lt t₂ hlt.2 h
  | _, .rel R ts, hlt => by
    simp only [maxStageFormula] at hlt
    rintro ⟨i, hi⟩
    exact not_termOccurs_of_lt (ts i) ((Finset.le_sup (Finset.mem_univ i)).trans hlt) hi
  | _, .imp φ₁ φ₂, hlt => by
    simp only [maxStageFormula, max_le_iff] at hlt
    rintro (h | h)
    · exact not_formulaOccurs_of_lt φ₁ hlt.1 h
    · exact not_formulaOccurs_of_lt φ₂ hlt.2 h
  | _, .all φ, hlt => by
    simp only [maxStageFormula] at hlt
    exact not_formulaOccurs_of_lt φ hlt

private def toStageTerm {L : Language} (n : ℕ) {β : Type*} :
    ∀ (t : L[[HenkinConst L]].Term β), maxStageTerm t ≤ n →
      L[[StageConst L n]].Term β
  | .var x, _ => .var x
  | .func (l := 0) (Sum.inl g) _, _ => .func (Sum.inl g) Fin.elim0
  | .func (l := 0) (Sum.inr ⟨k, ψ⟩) _, h =>
      Term.func (L := L[[StageConst L n]])
        ((Sum.inr (liftStageConst (k := k + 1) (by dsimp [maxStageTerm] at h; omega)
          (Sum.inr ψ)) : L.Functions 0 ⊕ StageConst L n)) Fin.elim0
  | .func (l := _ + 1) f ts, h =>
      .func f (fun i => toStageTerm n (ts i) ((Finset.le_sup (Finset.mem_univ i)).trans h))

private def toStageFormula {L : Language} (n : ℕ) {α : Type*} :
    ∀ {k : ℕ} (φ : L[[HenkinConst L]].BoundedFormula α k), maxStageFormula φ ≤ n →
      L[[StageConst L n]].BoundedFormula α k
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, h =>
      .equal (toStageTerm n t₁ (le_trans (le_max_left _ _) h))
        (toStageTerm n t₂ (le_trans (le_max_right _ _) h))
  | _, .rel R ts, h =>
      .rel R (fun i => toStageTerm n (ts i) ((Finset.le_sup (Finset.mem_univ i)).trans h))
  | _, .imp φ₁ φ₂, h =>
      .imp (toStageFormula n φ₁ (le_trans (le_max_left _ _) h))
        (toStageFormula n φ₂ (le_trans (le_max_right _ _) h))
  | _, .all φ, h => .all (toStageFormula n φ h)

private def stageConstToHenkin {L : Language} : ∀ {n : ℕ}, StageConst L n → HenkinConst L
  | 0, c => PEmpty.elim c
  | _ + 1, Sum.inl c => stageConstToHenkin c
  | n + 1, Sum.inr φ => ⟨n, φ⟩

private lemma stageConstToHenkin_lift {L : Language} :
    ∀ {n k : ℕ} (h : k ≤ n) (c : StageConst L k),
      stageConstToHenkin (liftStageConst h c) = stageConstToHenkin c
  | 0, k, h, c => by
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk
    exact PEmpty.elim c
  | n + 1, k, h, c => by
    dsimp [liftStageConst]
    by_cases hkn : k = n + 1
    · subst hkn; simp
    · simp [hkn]
      exact stageConstToHenkin_lift (n := n) (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hkn)) c

private lemma stageConstToHenkin_of_lt {L : Language} :
    ∀ {k : ℕ} (c : StageConst L k), (stageConstToHenkin c).1 ≤ k
  | 0, c => PEmpty.elim c
  | _ + 1, Sum.inl c => (stageConstToHenkin_of_lt c).trans (Nat.le_succ _)
  | _ + 1, Sum.inr _ => Nat.le_succ _

private def stageToL {L : Language} (n : ℕ) :
    L[[StageConst L n]] →ᴸ L[[HenkinConst L]] where
  onFunction
    | 0, Sum.inl f => Sum.inl f
    | 0, Sum.inr c => Sum.inr (stageConstToHenkin c)
    | _ + 1, f => f
  onRelation _ R := R

private lemma onTerm_toStageTerm {L : Language} (n : ℕ) {β : Type*}
    (t : L[[HenkinConst L]].Term β) (h : maxStageTerm t ≤ n) :
    (stageToL n).onTerm (toStageTerm n t h) = t := by
  induction t with
  | var x => rfl
  | @func l f ts ih =>
    cases l with
    | zero =>
      rcases f with f | ⟨k', c⟩
      · simp only [toStageTerm, LHom.onTerm, stageToL]
        congr 1
        funext i
        exact Fin.elim0 i
      · simp only [toStageTerm, LHom.onTerm, stageToL]
        have h_lift := stageConstToHenkin_lift (n := n) (k := k' + 1)
          (by dsimp [maxStageTerm] at h; omega) (Sum.inr c)
        rw [h_lift]
        congr 1
        funext i
        exact Fin.elim0 i
    | succ l =>
      simp only [toStageTerm, LHom.onTerm]
      congr 1
      funext i
      exact ih i ((Finset.le_sup (Finset.mem_univ i)).trans h)

private lemma onBoundedFormula_toStageFormula {L : Language} (n : ℕ) {α : Type*} :
    ∀ {k : ℕ} (φ : L[[HenkinConst L]].BoundedFormula α k) (h : maxStageFormula φ ≤ n),
      (stageToL n).onBoundedFormula (toStageFormula n φ h) = φ
  | _, .falsum, _ => rfl
  | _, .equal t₁ t₂, h => by
    simp only [toStageFormula, LHom.onBoundedFormula, Term.bdEqual, onTerm_toStageTerm]
  | _, .rel R ts, h => by
    simp only [toStageFormula, LHom.onBoundedFormula, Relations.boundedFormula]
    congr 1
    funext i
    exact onTerm_toStageTerm n (ts i) ((Finset.le_sup (Finset.mem_univ i)).trans h)
  | _, .imp φ₁ φ₂, h => by
    simp [toStageFormula, LHom.onBoundedFormula,
      onBoundedFormula_toStageFormula n φ₁ (le_trans (le_max_left _ _) h),
      onBoundedFormula_toStageFormula n φ₂ (le_trans (le_max_right _ _) h)]
  | _, .all φ, h => by
    simp [toStageFormula, LHom.onBoundedFormula, onBoundedFormula_toStageFormula n φ h]

/-- Canonical Henkin witness constant for `φ : L[[HenkinConst L]].BoundedFormula Empty 1`. -/
private def witnessOf {L : Language} (φ : L[[HenkinConst L]].BoundedFormula Empty 1) :
    HenkinConst L :=
  ⟨maxStageFormula φ, toStageFormula (maxStageFormula φ) φ (le_refl _)⟩

private lemma witnessOf_injective {L : Language} :
    Function.Injective (witnessOf (L := L)) := by
  intro φ₁ φ₂ heq
  simp only [witnessOf, Sigma.mk.inj_iff] at heq
  obtain ⟨hn, hheq⟩ := heq
  have h1 : (stageToL (maxStageFormula φ₁)).onBoundedFormula
      (toStageFormula (maxStageFormula φ₁) φ₁ (le_refl _)) = φ₁ :=
    onBoundedFormula_toStageFormula _ φ₁ (le_refl _)
  have h2 : (stageToL (maxStageFormula φ₂)).onBoundedFormula
      (toStageFormula (maxStageFormula φ₂) φ₂ (le_refl _)) = φ₂ :=
    onBoundedFormula_toStageFormula _ φ₂ (le_refl _)
  have h12 : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
      (ψ₁ : L[[StageConst L n₁]].BoundedFormula Empty 1)
      (ψ₂ : L[[StageConst L n₂]].BoundedFormula Empty 1),
      ψ₁ ≍ ψ₂ → (stageToL n₁).onBoundedFormula ψ₁ = (stageToL n₂).onBoundedFormula ψ₂ := by
    rintro n₁ _ rfl ψ₁ ψ₂ h
    rw [eq_of_heq h]
  rw [← h1, ← h2]
  exact h12 hn _ _ hheq

/-- Henkin witness axiom for `φ`: `(∼ ∀' φ) ⟹ ∼ substLast φ (con (witnessOf φ))`. -/
private def henkinAx {L : Language} (φ : L[[HenkinConst L]].BoundedFormula Empty 1) :
    L[[HenkinConst L]].Sentence :=
  ((∀' φ).not) ⟹ (substLast φ ((L.con (witnessOf φ)).term)).not

private lemma not_formulaOccurs_of_lt_witness {L : Language}
    (φ : L[[HenkinConst L]].BoundedFormula Empty 1) :
    ¬ formulaOccurs (witnessOf φ) φ :=
  not_formulaOccurs_of_lt φ (le_refl _)

private lemma not_termOccurs_substVar {L : Language} (c : HenkinConst L) {k : ℕ} (m : ℕ) (hm : m ≤ k)
    (t : L[[HenkinConst L]].Term (Empty ⊕ Fin k)) (ht : ¬ termOccurs c t)
    (s : L[[HenkinConst L]].Term (Empty ⊕ Fin (k + 1))) (hs : ¬ termOccurs c s) :
    ¬ termOccurs c (s.subst (substVar m hm t)) := by
  induction s with
  | var x =>
    rcases x with e | j
    · exact Empty.elim e
    · simp only [Term.subst, substVar]
      split_ifs
      · simp [termOccurs]
      · exact ht
      · simp [termOccurs]
  | @func l f ts ihs =>
    cases l with
    | zero =>
      rcases f with f | c'
      · simp [Term.subst, termOccurs]
      · simp only [Term.subst, termOccurs] at hs ⊢
        exact hs
    | succ l =>
      simp only [Term.subst, termOccurs] at hs ⊢
      rintro ⟨i, hi⟩
      exact ihs i (fun h => hs ⟨i, h⟩) hi

private lemma not_termOccurs_liftAt {L : Language} (c : HenkinConst L) {α : Type*}
    {k : ℕ} (n' m : ℕ) (t : L[[HenkinConst L]].Term (α ⊕ Fin k)) (ht : ¬ termOccurs c t) :
    ¬ termOccurs c (t.liftAt n' m) := by
  induction t with
  | var _ => simp [Term.liftAt, Term.relabel, termOccurs]
  | @func l f ts iht =>
    cases l with
    | zero =>
      rcases f with f | c'
      · simp [Term.liftAt, Term.relabel, termOccurs]
      · simp only [Term.liftAt, Term.relabel, termOccurs] at ht ⊢
        exact ht
    | succ l =>
      simp only [Term.liftAt, Term.relabel, termOccurs] at ht ⊢
      rintro ⟨i, hi⟩
      exact iht i (fun h => ht ⟨i, h⟩) hi

private lemma not_formulaOccurs_substAt {L : Language} (c : HenkinConst L) :
    ∀ {k : ℕ} (m : ℕ) (hm : m ≤ k) (t : L[[HenkinConst L]].Term (Empty ⊕ Fin k))
      (χ : L[[HenkinConst L]].BoundedFormula Empty (k + 1)),
      ¬ formulaOccurs c χ → ¬ termOccurs c t → ¬ formulaOccurs c (substAt m hm t χ)
  | _, _, _, _, .falsum, _, _ => by simp [substAt, formulaOccurs]
  | _, m, hm, t, .equal t₁ t₂, hχ, ht => by
    simp only [formulaOccurs, not_or] at hχ
    simp only [substAt, formulaOccurs, not_or]
    exact ⟨not_termOccurs_substVar c m hm t ht t₁ hχ.1,
      not_termOccurs_substVar c m hm t ht t₂ hχ.2⟩
  | _, m, hm, t, .rel R ts, hχ, ht => by
    simp only [substAt, formulaOccurs]
    rintro ⟨i, hi⟩
    exact not_termOccurs_substVar c m hm t ht (ts i) (fun h => hχ ⟨i, h⟩) hi
  | _, m, hm, t, .imp χ₁ χ₂, hχ, ht => by
    simp only [substAt, formulaOccurs, not_or] at hχ ⊢
    exact ⟨not_formulaOccurs_substAt c m hm t χ₁ hχ.1 ht,
      not_formulaOccurs_substAt c m hm t χ₂ hχ.2 ht⟩
  | k', m, hm, t, .all χ, hχ, ht => by
    simp only [substAt, formulaOccurs] at hχ ⊢
    exact not_formulaOccurs_substAt c m (hm.trans k'.le_succ) (t.liftAt 1 k') χ hχ
      (not_termOccurs_liftAt c 1 k' t ht)

private lemma not_formulaOccurs_henkinAx {L : Language}
    (φ ψ : L[[HenkinConst L]].BoundedFormula Empty 1)
    (hle : (witnessOf ψ).1 ≤ (witnessOf φ).1) (hne : ψ ≠ φ) :
    ¬ formulaOccurs (witnessOf φ) (henkinAx ψ) := by
  have h1 : ¬ formulaOccurs (witnessOf φ) ψ := not_formulaOccurs_of_lt ψ hle
  have hcne : witnessOf ψ ≠ witnessOf φ := fun h => hne (witnessOf_injective h)
  have hcon : ¬ termOccurs (witnessOf φ)
      ((L.con (witnessOf ψ)).term : L[[HenkinConst L]].Term (Empty ⊕ Fin 0)) := by
    dsimp [Language.con, Constants.term, termOccurs]
    exact hcne
  simp only [henkinAx, BoundedFormula.not, formulaOccurs, not_or]
  refine ⟨⟨h1, id⟩, ⟨not_formulaOccurs_substAt (witnessOf φ) 0 (le_refl 0) _ ψ h1 hcon, id⟩⟩

section UnitElim

private def unitToBoundMap (n : ℕ) : Unit ⊕ Fin n → Empty ⊕ Fin (n + 1)
  | Sum.inl () => Sum.inr 0
  | Sum.inr i => Sum.inr i.succ

private def unitToBoundTerm {L : Language} (n : ℕ) (t : L.Term (Unit ⊕ Fin n)) :
    L.Term (Empty ⊕ Fin (n + 1)) :=
  t.relabel (unitToBoundMap n)

private def unitToBound {L : Language} :
    ∀ {n : ℕ}, L.BoundedFormula Unit n → L.BoundedFormula Empty (n + 1)
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ => .equal (unitToBoundTerm n t₁) (unitToBoundTerm n t₂)
  | n, .rel R ts => .rel R (fun i => unitToBoundTerm n (ts i))
  | _, .imp φ₁ φ₂ => (unitToBound φ₁).imp (unitToBound φ₂)
  | _, .all φ => (unitToBound φ).all

private lemma unitToBound_not {L : Language} {n : ℕ} (φ : L.BoundedFormula Unit n) :
    unitToBound (∼φ) = ∼(unitToBound φ) := rfl

private lemma unitToBound_impChain {L : Language} {n : ℕ}
    (φs : List (L.BoundedFormula Unit n)) (ψ : L.BoundedFormula Unit n) :
    unitToBound (impChain φs ψ) = impChain (φs.map unitToBound) (unitToBound ψ) := by
  induction φs with
  | nil => rfl
  | cons φ φs ih =>
    simp only [impChain, List.map_cons, unitToBound]
    rw [ih]

private lemma unitToBoundTerm_liftAt {L : Language} {n k : ℕ} (_hk : k ≤ n)
    (t : L.Term (Unit ⊕ Fin n)) :
    unitToBoundTerm (n + 1) (t.liftAt 1 k) = (unitToBoundTerm n t).liftAt 1 (k + 1) := by
  induction t with
  | var x =>
    rcases x with u | i
    · simp [unitToBoundTerm, Term.liftAt, Term.relabel, unitToBoundMap, Fin.castAdd]
    · simp only [unitToBoundTerm, Term.liftAt, Term.relabel, unitToBoundMap]
      congr 1
      apply congrArg Sum.inr
      apply Fin.ext
      dsimp
      split_ifs <;> simp <;> omega
  | func f ts ih =>
    simp only [unitToBoundTerm, Term.liftAt, Term.relabel]
    congr 1
    funext i
    exact ih i

private lemma unitToBound_liftAt_gen {L : Language} (k : ℕ) :
    ∀ {m : ℕ} (_hm : k ≤ m) (ψ : L.BoundedFormula Unit m),
      unitToBound (ψ.liftAt 1 k) = (unitToBound ψ).liftAt 1 (k + 1)
  | _, _, .falsum => rfl
  | _, hm, .equal t₁ t₂ => by
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, unitToBound]
    rw [unitToBoundTerm_liftAt hm, unitToBoundTerm_liftAt hm]
  | _, hm, .rel R ts => by
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, unitToBound]
    congr 1; funext i; exact unitToBoundTerm_liftAt hm (ts i)
  | _, hm, .imp φ₁ φ₂ => by
    change unitToBound (φ₁.liftAt 1 k) ⟹ unitToBound (φ₂.liftAt 1 k) =
      (unitToBound φ₁).liftAt 1 (k + 1) ⟹ (unitToBound φ₂).liftAt 1 (k + 1)
    rw [unitToBound_liftAt_gen k hm φ₁, unitToBound_liftAt_gen k hm φ₂]
  | _, hm, .all φ => by
    have h1 : ∀ {m₁ m₂ : ℕ} (hm' : m₁ = m₂) (χ : L.BoundedFormula Unit m₁),
        unitToBound (χ.castLE (le_of_eq hm')) =
          (unitToBound χ).castLE (le_of_eq (by subst hm'; rfl)) := by
      intro m₁ m₂ hm' χ; subst hm'; simp [BoundedFormula.castLE_rfl]
    change ∀' unitToBound ((φ.liftAt 1 k).castLE (le_of_eq (by omega))) =
      ∀' ((unitToBound φ).liftAt 1 (k + 1)).castLE (le_of_eq (by omega))
    rw [h1 (by omega) (φ.liftAt 1 k), unitToBound_liftAt_gen k (hm.trans (Nat.le_succ _)) φ]

private lemma unitToBound_liftAt {L : Language} {n : ℕ} (φ : L.BoundedFormula Unit n) :
    unitToBound (φ.liftAt 1 n) = (unitToBound φ).liftAt 1 (n + 1) :=
  unitToBound_liftAt_gen n (le_refl n) φ

private lemma unitToBoundTerm_substVar {L : Language} {k : ℕ} (m : ℕ) (hm : m ≤ k)
    (s : L.Term (Unit ⊕ Fin k)) (r : L.Term (Unit ⊕ Fin (k + 1))) :
    unitToBoundTerm k (r.subst (substVar m hm s)) =
      (unitToBoundTerm (k + 1) r).subst
        (substVar (m + 1) (Nat.succ_le_succ hm) (unitToBoundTerm k s)) := by
  induction r with
  | var x =>
    rcases x with u | j
    · simp [unitToBoundTerm, Term.subst, substVar, unitToBoundMap]
    · dsimp only [unitToBoundTerm, Term.relabel, unitToBoundMap, Term.subst, substVar]
      simp only [Fin.val_succ]
      split_ifs with h1 h2 h3 h4 <;> try omega
      · rfl
      · rfl
      · dsimp [Term.relabel, unitToBoundMap]
        congr 1; apply congrArg Sum.inr; apply Fin.ext; dsimp; omega
  | func f ts ihr =>
    simp only [unitToBoundTerm, Term.subst, Term.relabel]
    congr 1; funext i; exact ihr i

private lemma unitToBound_substAt_gen {L : Language} :
    ∀ {k : ℕ} (m : ℕ) (hm : m ≤ k) (s : L.Term (Unit ⊕ Fin k))
      (ψ : L.BoundedFormula Unit (k + 1)),
      unitToBound (substAt m hm s ψ) =
        substAt (m + 1) (Nat.succ_le_succ hm) (unitToBoundTerm k s) (unitToBound ψ)
  | _, _, _, _, .falsum => by simp [substAt, unitToBound]
  | k, m, hm, s, .equal t₁ t₂ => by
    simp only [substAt, unitToBound, unitToBoundTerm_substVar]
  | k, m, hm, s, .rel R ts => by
    simp only [substAt, unitToBound, unitToBoundTerm_substVar]
  | _, m, hm, s, .imp φ₁ φ₂ => by
    simp only [substAt, unitToBound]
    rw [unitToBound_substAt_gen m hm s φ₁, unitToBound_substAt_gen m hm s φ₂]
  | k', m, hm, s, .all φ => by
    simp only [substAt, unitToBound]
    rw [unitToBound_substAt_gen m (hm.trans k'.le_succ) (s.liftAt 1 k') φ,
      unitToBoundTerm_liftAt (by omega)]

private lemma unitToBound_substLast {L : Language} {n : ℕ}
    (φ : L.BoundedFormula Unit (n + 1)) (t : L.Term (Unit ⊕ Fin n)) :
    unitToBound (substLast φ t) = substLast (unitToBound φ) (unitToBoundTerm n t) :=
  unitToBound_substAt_gen n (le_refl n) t φ

private lemma unitToBound_of_mem_gen {L : Language} (n : ℕ) :
    ∀ {k : ℕ} (ψ : L.BoundedFormula Empty k),
      unitToBound (((BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) ψ).liftAt n 0).castLE
          (le_of_eq (congrArg (· + n) (zero_add k)))) =
        ((BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) ψ).liftAt (n + 1) 0).castLE
          (le_of_eq (congrArg (· + (n + 1)) (zero_add k)))
  | _, .falsum => rfl
  | k, .equal t₁ t₂ => by
    have ht : ∀ (t : L.Term (Empty ⊕ Fin k)),
        unitToBoundTerm (k + n)
            ((t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) k)
              |>.liftAt n 0).relabel
              (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + n) (zero_add k)))))) =
          (t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) k)
            |>.liftAt (n + 1) 0).relabel
            (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + (n + 1)) (zero_add k))))) := by
      intro t
      induction t with
      | var x =>
        rcases x with e | i
        · exact Empty.elim e
        · simp only [unitToBoundTerm, Term.relabel, Term.liftAt, unitToBoundMap,
            BoundedFormula.relabelAux]
          congr 1
      | func f ts ih =>
        simp only [unitToBoundTerm, Term.relabel, Term.liftAt]
        congr 1; funext i; exact ih i
    simp only [BoundedFormula.relabel, BoundedFormula.liftAt, BoundedFormula.castLE,
      BoundedFormula.mapTermRel, unitToBound]
    rw [ht, ht]
  | k, .rel R ts => by
    have ht : ∀ (t : L.Term (Empty ⊕ Fin k)),
        unitToBoundTerm (k + n)
            ((t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) k)
              |>.liftAt n 0).relabel
              (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + n) (zero_add k)))))) =
          (t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) k)
            |>.liftAt (n + 1) 0).relabel
            (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + (n + 1)) (zero_add k))))) := by
      intro t
      induction t with
      | var x =>
        rcases x with e | i
        · exact Empty.elim e
        · simp only [unitToBoundTerm, Term.relabel, Term.liftAt, unitToBoundMap,
            BoundedFormula.relabelAux]
          congr 1
      | func f ts ih =>
        simp only [unitToBoundTerm, Term.relabel, Term.liftAt]
        congr 1; funext i; exact ih i
    simp only [BoundedFormula.relabel, BoundedFormula.liftAt, BoundedFormula.castLE,
      BoundedFormula.mapTermRel, unitToBound]
    congr 1; funext i; exact ht (ts i)
  | _, .imp φ₁ φ₂ => by
    change unitToBound ((BoundedFormula.castLE _ ((BoundedFormula.relabel _ φ₁).liftAt n 0))) ⟹
        unitToBound ((BoundedFormula.castLE _ ((BoundedFormula.relabel _ φ₂).liftAt n 0))) =
      BoundedFormula.castLE _ ((BoundedFormula.relabel _ φ₁).liftAt (n + 1) 0) ⟹
        BoundedFormula.castLE _ ((BoundedFormula.relabel _ φ₂).liftAt (n + 1) 0)
    rw [unitToBound_of_mem_gen n φ₁, unitToBound_of_mem_gen n φ₂]
  | k', .all φ => by
    have h1 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (χ : L.BoundedFormula Unit m₁),
        unitToBound (χ.castLE (le_of_eq hm)) =
          (unitToBound χ).castLE (le_of_eq (by subst hm; rfl)) := by
      intro m₁ m₂ hm χ; subst hm; simp [BoundedFormula.castLE_rfl]
    have h_eq1 : 0 + (k' + 1) = 0 + k' + 1 := by omega
    have h_eq2 : 0 + k' + 1 + n = 0 + k' + n + 1 := by omega
    have h_eq3 : 0 + k' + 1 + (n + 1) = 0 + k' + (n + 1) + 1 := by omega
    have h_eq4 : 0 + k' + n + 1 = k' + n + 1 := by omega
    have h_eq5 : 0 + k' + (n + 1) + 1 = k' + (n + 1) + 1 := by omega
    change ∀' unitToBound ((BoundedFormula.castLE (le_of_eq h_eq2)
        ((BoundedFormula.castLE (le_of_eq h_eq1)
          (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) φ)).liftAt n 0)).castLE
          (le_of_eq h_eq4)) =
      ∀' (BoundedFormula.castLE (le_of_eq h_eq3)
        ((BoundedFormula.castLE (le_of_eq h_eq1)
          (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) φ)).liftAt (n + 1) 0)).castLE
          (le_of_eq h_eq5)
    -- `castLE` commutes with `liftAt` when `m₁ = m₂`!
    have h_eq1' : 0 + (k' + 1) = 0 + k' + 1 := (add_assoc 0 k' 1).symm
    have h_cast_lift : ∀ {α : Type} {m₁ m₂ : ℕ} (hm : m₁ = m₂) {hle : m₁ ≤ m₂} (r : ℕ)
        (χ : L.BoundedFormula α m₁),
        (χ.castLE hle).liftAt r 0 =
          (χ.liftAt r 0).castLE (le_of_eq (by subst hm; rfl)) := by
      intro α m₁ m₂ hm hle r χ; subst hm; simp [BoundedFormula.castLE_rfl]
    change ∀' unitToBound ((BoundedFormula.castLE _
        ((BoundedFormula.castLE (le_of_eq h_eq1')
          (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) φ)).liftAt n 0)).castLE _) =
      ∀' (BoundedFormula.castLE _
        ((BoundedFormula.castLE (le_of_eq h_eq1')
          (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) φ)).liftAt (n + 1) 0)).castLE _
    have hL := h_cast_lift h_eq1' (hle := le_of_eq h_eq1') n
      (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) φ)
    have hR := h_cast_lift h_eq1' (hle := le_of_eq h_eq1') (n + 1)
      (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) φ)
    rw [hL, hR]
    simp only [BoundedFormula.castLE_castLE]
    have h_ih := unitToBound_of_mem_gen n φ
    have h_ih := unitToBound_of_mem_gen n φ
    have h1' : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {hle : m₁ ≤ m₂} (χ : L.BoundedFormula Unit m₁),
        unitToBound (χ.castLE hle) =
          (unitToBound χ).castLE (le_of_eq (by subst hm; rfl)) := by
      intro m₁ m₂ hm hle χ; subst hm; simp [BoundedFormula.castLE_rfl]
    rw [h1' (by omega)] at h_ih
    -- `h_ih` has `castLE _ (unitToBound (liftAt n 0 _)) = castLE _ (liftAt (n + 1) 0 _)`.
    -- Apply `castLE (by omega)` to `h_ih`? No, `0 + k' + 1 + n = 0 + (k' + 1) + n` is `rfl`!
    -- Wait: `h_ih` has `k' + 1 + n`, while goal has `k' + n + 1`.
    have h_ih2 := congrArg (BoundedFormula.castLE (le_of_eq (by omega : (k' + 1) + n + 1 = k' + n + 1 + 1))) h_ih
    simp only [BoundedFormula.castLE_castLE] at h_ih2
    rw [h1' (by omega)]
    exact congrArg BoundedFormula.all h_ih2

private lemma unitToBound_of_mem {L : Language} (φ : L.Sentence) (n : ℕ) :
    unitToBound (((φ.relabel (Empty.elim : Empty → Unit)).liftAt n 0).castLE
        (Nat.le_of_eq (zero_add n))) =
      ((φ.relabel (Empty.elim : Empty → Empty)).liftAt (n + 1) 0).castLE
        (Nat.le_of_eq (zero_add (n + 1))) := by
  dsimp [Formula.relabel]
  have h := unitToBound_of_mem_gen n φ
  simp only [BoundedFormula.castLE_rfl] at h
  have h1 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (χ : L.BoundedFormula Unit m₁),
      unitToBound (χ.castLE (le_of_eq hm)) =
        (unitToBound χ).castLE (le_of_eq (by subst hm; rfl)) := by
    intro m₁ m₂ hm χ; subst hm; simp [BoundedFormula.castLE_rfl]
  rw [h1 (zero_add n), h]

private lemma boundedProvable_unitToBound {L : Language} {T : L.Theory} {n : ℕ}
    {ψ : L.BoundedFormula Unit n} (h : BoundedProvable T Unit ψ) :
    BoundedProvable T Empty (unitToBound ψ) := by
  induction h with
  | @of_mem n φ hmem =>
    rw [unitToBound_of_mem φ n]
    exact BoundedProvable.of_mem hmem
  | k_ax φ ψ => exact BoundedProvable.k_ax _ _
  | s_ax φ ψ χ => exact BoundedProvable.s_ax _ _ _
  | contra_ax φ ψ => exact BoundedProvable.contra_ax _ _
  | univ_inst φ t =>
    rw [unitToBound, unitToBound_substLast]
    exact BoundedProvable.univ_inst _ _
  | univ_dist φ ψ => exact BoundedProvable.univ_dist _ _
  | vac_univ φ =>
    dsimp [unitToBound]
    rw [unitToBound_liftAt]
    exact BoundedProvable.vac_univ _
  | nonempty_ax φ =>
    dsimp [unitToBound]
    rw [unitToBound_liftAt]
    exact BoundedProvable.nonempty_ax _
  | eq_refl t => exact BoundedProvable.eq_refl _
  | eq_symm t₁ t₂ => exact BoundedProvable.eq_symm _ _
  | eq_trans t₁ t₂ t₃ => exact BoundedProvable.eq_trans _ _ _
  | eq_func f s t =>
    rw [unitToBound_impChain]
    have hlist : (List.ofFn fun i => s i =' t i).map unitToBound =
        List.ofFn fun i => unitToBoundTerm _ (s i) =' unitToBoundTerm _ (t i) := by
      simp [List.map_ofFn, Function.comp_def, unitToBound, Term.bdEqual]
    rw [hlist]
    exact BoundedProvable.eq_func (T := T) f (fun i => unitToBoundTerm _ (s i))
      (fun i => unitToBoundTerm _ (t i))
  | eq_rel R s t =>
    rw [unitToBound_impChain]
    have hlist : (List.ofFn fun i => s i =' t i).map unitToBound =
        List.ofFn fun i => unitToBoundTerm _ (s i) =' unitToBoundTerm _ (t i) := by
      simp [List.map_ofFn, Function.comp_def, unitToBound, Term.bdEqual]
    rw [hlist]
    exact BoundedProvable.eq_rel (T := T) R (fun i => unitToBoundTerm _ (s i))
      (fun i => unitToBoundTerm _ (t i))
  | mp _ _ ih1 ih2 => exact BoundedProvable.mp ih1 ih2
  | gen _ ih => exact BoundedProvable.gen ih

end UnitElim

section HenkinConsistency

private def eraseHenkinMap {L : Language} (n : ℕ) :
    L[[HenkinConst L]].Term (Empty ⊕ Fin n) → L.Term (Unit ⊕ Fin n)
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .var (Sum.inr i)
  | .func (l := 0) (Sum.inl f) _ => .func f Fin.elim0
  | .func (l := 0) (Sum.inr _) _ => .var (Sum.inl ())
  | .func (l := _ + 1) (Sum.inl f) ts => .func f (fun i => eraseHenkinMap n (ts i))
  | .func (l := _ + 1) (Sum.inr e) _ => PEmpty.elim e

private def eraseHenkin {L : Language} :
    ∀ {n : ℕ}, L[[HenkinConst L]].BoundedFormula Empty n → L.BoundedFormula Unit n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ => .equal (eraseHenkinMap n t₁) (eraseHenkinMap n t₂)
  | n, .rel (Sum.inl R) ts => .rel R (fun i => eraseHenkinMap n (ts i))
  | _, .rel (Sum.inr e) _ => Empty.elim e
  | _, .imp φ₁ φ₂ => (eraseHenkin φ₁).imp (eraseHenkin φ₂)
  | _, .all φ => (eraseHenkin φ).all

private lemma eraseHenkin_impChain {L : Language} {n : ℕ}
    (φs : List (L[[HenkinConst L]].BoundedFormula Empty n))
    (ψ : L[[HenkinConst L]].BoundedFormula Empty n) :
    eraseHenkin (impChain φs ψ) = impChain (φs.map eraseHenkin) (eraseHenkin ψ) := by
  induction φs with
  | nil => rfl
  | cons φ φs ih => simp only [impChain, List.map_cons, eraseHenkin]; rw [ih]

private lemma eraseHenkinMap_liftAt {L : Language} {n k : ℕ}
    (t : L[[HenkinConst L]].Term (Empty ⊕ Fin n)) :
    eraseHenkinMap (n + 1) (t.liftAt 1 k) = (eraseHenkinMap n t).liftAt 1 k := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · simp [eraseHenkinMap, Term.liftAt, Term.relabel]
  | @func l f ts ih =>
    cases l with
    | zero =>
      rcases f with f | c
      · simp only [eraseHenkinMap, Term.liftAt, Term.relabel]; congr 1; funext i; exact Fin.elim0 i
      · simp [eraseHenkinMap, Term.liftAt, Term.relabel]
    | succ l =>
      rcases f with f | e
      · simp only [eraseHenkinMap, Term.liftAt, Term.relabel]
        congr 1; funext i; exact ih i
      · exact PEmpty.elim e

private lemma eraseHenkin_liftAt_gen {L : Language} (k : ℕ) :
    ∀ {m : ℕ} (_hm : k ≤ m) (ψ : L[[HenkinConst L]].BoundedFormula Empty m),
      eraseHenkin (ψ.liftAt 1 k) = (eraseHenkin ψ).liftAt 1 k
  | _, _, .falsum => rfl
  | _, _, .equal t₁ t₂ => by
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, eraseHenkin, eraseHenkinMap_liftAt]
  | _, _, .rel R ts => by
    rcases R with R | e
    · change BoundedFormula.rel R (fun i => eraseHenkinMap (_ + 1) (Term.liftAt 1 k (ts i))) =
        BoundedFormula.rel R (fun i => Term.liftAt 1 k (eraseHenkinMap _ (ts i)))
      congr 1; funext i; exact eraseHenkinMap_liftAt (ts i)
    · exact Empty.elim e
  | _, hm, .imp φ₁ φ₂ => by
    change eraseHenkin (φ₁.liftAt 1 k) ⟹ eraseHenkin (φ₂.liftAt 1 k) =
      (eraseHenkin φ₁).liftAt 1 k ⟹ (eraseHenkin φ₂).liftAt 1 k
    rw [eraseHenkin_liftAt_gen k hm φ₁, eraseHenkin_liftAt_gen k hm φ₂]
  | _, hm, .all φ => by
    have h1 : ∀ {m₁ m₂ : ℕ} (hm' : m₁ = m₂) (χ : L[[HenkinConst L]].BoundedFormula Empty m₁),
        eraseHenkin (χ.castLE (le_of_eq hm')) =
          (eraseHenkin χ).castLE (le_of_eq hm') := by
      intro m₁ m₂ hm' χ; subst hm'; simp [BoundedFormula.castLE_rfl]
    change ∀' eraseHenkin ((φ.liftAt 1 k).castLE (le_of_eq (by omega))) =
      ∀' ((eraseHenkin φ).liftAt 1 k).castLE (le_of_eq (by omega))
    rw [h1 (by omega), eraseHenkin_liftAt_gen k (hm.trans (Nat.le_succ _)) φ]

private lemma eraseHenkinMap_substVar {L : Language} {k : ℕ} (m : ℕ) (hm : m ≤ k)
    (s : L[[HenkinConst L]].Term (Empty ⊕ Fin k))
    (r : L[[HenkinConst L]].Term (Empty ⊕ Fin (k + 1))) :
    eraseHenkinMap k (r.subst (substVar m hm s)) =
      (eraseHenkinMap (k + 1) r).subst (substVar m hm (eraseHenkinMap k s)) := by
  induction r with
  | var x =>
    rcases x with e | j
    · exact Empty.elim e
    · dsimp only [eraseHenkinMap, Term.subst, substVar]
      split_ifs <;> rfl
  | @func l f ts ihr =>
    cases l with
    | zero =>
      rcases f with f | c
      · simp only [eraseHenkinMap, Term.subst]; congr 1; funext i; exact Fin.elim0 i
      · simp [eraseHenkinMap, Term.subst, substVar]
    | succ l =>
      rcases f with f | e
      · simp only [eraseHenkinMap, Term.subst]
        congr 1; funext i; exact ihr i
      · exact PEmpty.elim e

private lemma eraseHenkin_substAt_gen {L : Language} :
    ∀ {k : ℕ} (m : ℕ) (hm : m ≤ k) (s : L[[HenkinConst L]].Term (Empty ⊕ Fin k))
      (ψ : L[[HenkinConst L]].BoundedFormula Empty (k + 1)),
      eraseHenkin (substAt m hm s ψ) = substAt m hm (eraseHenkinMap k s) (eraseHenkin ψ)
  | _, _, _, _, .falsum => by simp [substAt, eraseHenkin]
  | _, m, hm, s, .equal t₁ t₂ => by
    simp only [substAt, eraseHenkin, eraseHenkinMap_substVar]
  | _, m, hm, s, .rel R ts => by
    rcases R with R | e
    · unfold substAt eraseHenkin
      congr 1; funext i; exact eraseHenkinMap_substVar m hm s (ts i)
    · exact Empty.elim e
  | _, m, hm, s, .imp φ₁ φ₂ => by
    simp only [substAt, eraseHenkin]
    rw [eraseHenkin_substAt_gen m hm s φ₁, eraseHenkin_substAt_gen m hm s φ₂]
  | k', m, hm, s, .all φ => by
    simp only [substAt, eraseHenkin]
    rw [eraseHenkin_substAt_gen m (hm.trans k'.le_succ) (s.liftAt 1 k') φ, eraseHenkinMap_liftAt]

private lemma eraseHenkin_onSentence_gen {L : Language} (n : ℕ) :
    ∀ {k : ℕ} (ψ : L.BoundedFormula Empty k),
      eraseHenkin ((((L.lhomWithConstants (HenkinConst L)).onBoundedFormula ψ).relabel
          (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) |>.liftAt n 0).castLE
          (le_of_eq (congrArg (· + n) (zero_add k)))) =
        ((BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) ψ).liftAt n 0).castLE
          (le_of_eq (congrArg (· + n) (zero_add k)))
  | _, .falsum => rfl
  | k, .equal t₁ t₂ => by
    have ht : ∀ (t : L.Term (Empty ⊕ Fin k)),
        eraseHenkinMap (k + n)
            ((((L.lhomWithConstants (HenkinConst L)).onTerm t).relabel
              (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) k)
              |>.liftAt n 0).relabel
              (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + n) (zero_add k)))))) =
          (t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) k)
            |>.liftAt n 0).relabel
            (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + n) (zero_add k))))) := by
      intro t
      induction t with
      | var x =>
        rcases x with e | i
        · exact Empty.elim e
        · simp [eraseHenkinMap, LHom.onTerm, Term.relabel, Term.liftAt, BoundedFormula.relabelAux]
      | @func l f ts ih =>
        cases l with
        | zero =>
          simp only [LHom.onTerm, Term.relabel, Term.liftAt, eraseHenkinMap,
            Language.lhomWithConstants_onFunction]
          congr 1; funext i; exact Fin.elim0 i
        | succ l =>
          simp only [LHom.onTerm, Term.relabel, Term.liftAt, eraseHenkinMap,
            Language.lhomWithConstants_onFunction]
          congr 1; funext i; exact ih i
    dsimp only [LHom.onBoundedFormula, BoundedFormula.relabel, BoundedFormula.liftAt,
      BoundedFormula.castLE, BoundedFormula.mapTermRel, Term.bdEqual, eraseHenkin]
    rw [ht, ht]
  | k, .rel R ts => by
    have ht : ∀ (t : L.Term (Empty ⊕ Fin k)),
        eraseHenkinMap (k + n)
            ((((L.lhomWithConstants (HenkinConst L)).onTerm t).relabel
              (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) k)
              |>.liftAt n 0).relabel
              (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + n) (zero_add k)))))) =
          (t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) k)
            |>.liftAt n 0).relabel
            (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + n) (zero_add k))))) := by
      intro t
      induction t with
      | var x =>
        rcases x with e | i
        · exact Empty.elim e
        · simp [eraseHenkinMap, LHom.onTerm, Term.relabel, Term.liftAt, BoundedFormula.relabelAux]
      | @func l f ts ih =>
        cases l with
        | zero =>
          simp only [LHom.onTerm, Term.relabel, Term.liftAt, eraseHenkinMap,
            Language.lhomWithConstants_onFunction]
          congr 1; funext i; exact Fin.elim0 i
        | succ l =>
          simp only [LHom.onTerm, Term.relabel, Term.liftAt, eraseHenkinMap,
            Language.lhomWithConstants_onFunction]
          congr 1; funext i; exact ih i
    dsimp only [LHom.onBoundedFormula, BoundedFormula.relabel, BoundedFormula.liftAt,
      BoundedFormula.castLE, BoundedFormula.mapTermRel, Relations.boundedFormula,
      LHom.onRelation, eraseHenkin, id_eq, Function.comp_apply]
    simp only [Language.lhomWithConstants_onRelation]
    dsimp only [eraseHenkin]
    congr 1; funext i; exact ht (ts i)
  | _, .imp φ₁ φ₂ => by
    have ih1 := eraseHenkin_onSentence_gen n φ₁
    have ih2 := eraseHenkin_onSentence_gen n φ₂
    dsimp only [LHom.onBoundedFormula, BoundedFormula.relabel, BoundedFormula.liftAt,
      BoundedFormula.castLE, BoundedFormula.mapTermRel, eraseHenkin] at ih1 ih2 ⊢
    change eraseHenkin _ ⟹ eraseHenkin _ = _ ⟹ _
    rw [ih1, ih2]
  | k', .all φ => by
    have h_ih := eraseHenkin_onSentence_gen n φ
    have h_eq1' : 0 + (k' + 1) = 0 + k' + 1 := (add_assoc 0 k' 1).symm
    have h_cast_lift1 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {hle : m₁ ≤ m₂}
        (r : ℕ) (χ : L[[HenkinConst L]].BoundedFormula Empty m₁),
        (χ.castLE hle).liftAt r 0 =
          (χ.liftAt r 0).castLE (le_of_eq (by subst hm; rfl)) := by
      intro m₁ m₂ hm hle r χ; subst hm; simp [BoundedFormula.castLE_rfl]
    have h_cast_lift2 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {hle : m₁ ≤ m₂}
        (r : ℕ) (χ : L.BoundedFormula Unit m₁),
        (χ.castLE hle).liftAt r 0 =
          (χ.liftAt r 0).castLE (le_of_eq (by subst hm; rfl)) := by
      intro m₁ m₂ hm hle r χ; subst hm; simp [BoundedFormula.castLE_rfl]
    have h1 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {hle : m₁ ≤ m₂}
        (χ : L[[HenkinConst L]].BoundedFormula Empty m₁),
        eraseHenkin (χ.castLE hle) =
          (eraseHenkin χ).castLE (le_of_eq (by subst hm; rfl)) := by
      intro m₁ m₂ hm hle χ; subst hm; simp [BoundedFormula.castLE_rfl]
    change ∀' eraseHenkin ((BoundedFormula.castLE _
        ((BoundedFormula.castLE (le_of_eq h_eq1')
          (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0)
            ((L.lhomWithConstants (HenkinConst L)).onBoundedFormula φ))).liftAt n 0)).castLE _) =
      ∀' (BoundedFormula.castLE _
        ((BoundedFormula.castLE (le_of_eq h_eq1')
          (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) φ)).liftAt n 0)).castLE _
    rw [h_cast_lift1 h_eq1' n, h_cast_lift2 h_eq1' n]
    simp only [BoundedFormula.castLE_castLE]
    rw [h1 (by omega)]
    rw [h1 (by omega)] at h_ih
    have h_ih2 := congrArg (BoundedFormula.castLE (le_of_eq (by omega : (k' + 1) + n = k' + n + 1))) h_ih
    simp only [BoundedFormula.castLE_castLE] at h_ih2 ⊢
    exact congrArg BoundedFormula.all h_ih2

private lemma consistent_onTheory_withConstants {L : Language} {T : L.Theory}
    (hT : Consistent T) :
    Consistent ((L.lhomWithConstants (HenkinConst L)).onTheory T) := by
  intro hbot
  have hgen : ∀ {n : ℕ} {φ : L[[HenkinConst L]].BoundedFormula Empty n},
      BoundedProvable ((L.lhomWithConstants (HenkinConst L)).onTheory T) Empty φ →
        BoundedProvable T Unit (eraseHenkin φ) := by
    intro n φ h
    induction h with
    | @of_mem n χ hmem =>
      obtain ⟨χ₀, hχ₀, rfl⟩ := hmem
      have heq : eraseHenkin ((((L.lhomWithConstants (HenkinConst L)).onSentence χ₀).relabel
          (Empty.elim : Empty → Empty) |>.liftAt n 0).castLE (Nat.le_of_eq (zero_add n))) =
          ((χ₀.relabel (Empty.elim : Empty → Unit)).liftAt n 0).castLE
            (Nat.le_of_eq (zero_add n)) := by
        dsimp [Formula.relabel, LHom.onSentence, LHom.onFormula]
        convert eraseHenkin_onSentence_gen n χ₀ <;> omega
      rw [heq]
      exact BoundedProvable.of_mem hχ₀
    | k_ax φ ψ => exact BoundedProvable.k_ax _ _
    | s_ax φ ψ χ => exact BoundedProvable.s_ax _ _ _
    | contra_ax φ ψ => exact BoundedProvable.contra_ax _ _
    | univ_inst φ t =>
      dsimp [eraseHenkin]
      rw [substLast, eraseHenkin_substAt_gen]
      exact BoundedProvable.univ_inst _ _
    | univ_dist φ ψ => exact BoundedProvable.univ_dist _ _
    | vac_univ φ =>
      dsimp [eraseHenkin]
      rw [eraseHenkin_liftAt_gen _ (le_refl _)]
      exact BoundedProvable.vac_univ _
    | nonempty_ax φ =>
      dsimp [eraseHenkin]
      rw [eraseHenkin_liftAt_gen _ (le_refl _)]
      exact BoundedProvable.nonempty_ax _
    | eq_refl t => exact BoundedProvable.eq_refl _
    | eq_symm t₁ t₂ => exact BoundedProvable.eq_symm _ _
    | eq_trans t₁ t₂ t₃ => exact BoundedProvable.eq_trans _ _ _
    | @eq_func _ k f s t =>
      cases k with
      | zero =>
        rcases f with f | c
        · rw [eraseHenkin_impChain]
          simp [List.ofFn_zero, impChain]
          exact BoundedProvable.eq_refl _
        · rw [eraseHenkin_impChain]
          simp [List.ofFn_zero, impChain]
          exact BoundedProvable.eq_refl _
      | succ k =>
        rcases f with f | e
        · rw [eraseHenkin_impChain]
          have hlist : (List.ofFn fun i => s i =' t i).map eraseHenkin =
              List.ofFn fun i => eraseHenkinMap _ (s i) =' eraseHenkinMap _ (t i) := by
            simp [List.map_ofFn, Function.comp_def, eraseHenkin, Term.bdEqual]
          rw [hlist]
          exact BoundedProvable.eq_func (T := T) f (fun i => eraseHenkinMap _ (s i))
            (fun i => eraseHenkinMap _ (t i))
        · exact PEmpty.elim e
    | eq_rel R s t =>
      rcases R with R | e
      · rw [eraseHenkin_impChain]
        have hlist : (List.ofFn fun i => s i =' t i).map eraseHenkin =
            List.ofFn fun i => eraseHenkinMap _ (s i) =' eraseHenkinMap _ (t i) := by
          simp [List.map_ofFn, Function.comp_def, eraseHenkin, Term.bdEqual]
        rw [hlist]
        exact BoundedProvable.eq_rel (T := T) R (fun i => eraseHenkinMap _ (s i))
          (fun i => eraseHenkinMap _ (t i))
      · exact Empty.elim e
    | mp _ _ ih1 ih2 => exact BoundedProvable.mp ih1 ih2
    | gen _ ih => exact BoundedProvable.gen ih
  have h1 : BoundedProvable T Unit (⊥ : L.BoundedFormula Unit 0) := hgen hbot
  have h2 := boundedProvable_unitToBound h1
  have h3 : BoundedProvable T Empty (∀' (⊥ : L.BoundedFormula Empty 1)) := BoundedProvable.gen h2
  have h4 : Provable T (⊥ : L.Sentence) :=
    BoundedProvable.mp (BoundedProvable.nonempty_ax (T := T) (⊥ : L.Sentence)) h3
  exact hT h4

private noncomputable def replaceConstMap {L : Language} (c : HenkinConst L) (n : ℕ) :
    L[[HenkinConst L]].Term (Empty ⊕ Fin n) → L[[HenkinConst L]].Term (Unit ⊕ Fin n)
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .var (Sum.inr i)
  | .func (l := l) f ts =>
    match l, f, ts with
    | 0, Sum.inl f, _ => .func (Sum.inl f) Fin.elim0
    | 0, Sum.inr c', _ =>
      letI := Classical.propDecidable
      if c' = c then .var (Sum.inl ()) else .func (Sum.inr c') Fin.elim0
    | _ + 1, f, ts => .func f (fun i => replaceConstMap c n (ts i))

private noncomputable def replaceConst {L : Language} (c : HenkinConst L) :
    ∀ {n : ℕ}, L[[HenkinConst L]].BoundedFormula Empty n →
      L[[HenkinConst L]].BoundedFormula Unit n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ => .equal (replaceConstMap c n t₁) (replaceConstMap c n t₂)
  | n, .rel R ts => .rel R (fun i => replaceConstMap c n (ts i))
  | _, .imp φ₁ φ₂ => (replaceConst c φ₁).imp (replaceConst c φ₂)
  | _, .all φ => (replaceConst c φ).all

private lemma replaceConst_impChain {L : Language} (c : HenkinConst L) {n : ℕ}
    (φs : List (L[[HenkinConst L]].BoundedFormula Empty n))
    (ψ : L[[HenkinConst L]].BoundedFormula Empty n) :
    replaceConst c (impChain φs ψ) = impChain (φs.map (replaceConst c)) (replaceConst c ψ) := by
  induction φs with
  | nil => rfl
  | cons φ φs ih => simp only [impChain, List.map_cons, replaceConst]; rw [ih]

private lemma replaceConstMap_liftAt {L : Language} (c : HenkinConst L) {n k : ℕ}
    (t : L[[HenkinConst L]].Term (Empty ⊕ Fin n)) :
    replaceConstMap c (n + 1) (t.liftAt 1 k) = (replaceConstMap c n t).liftAt 1 k := by
  induction t with
  | var x => rcases x with e | i; exact Empty.elim e; simp [replaceConstMap, Term.liftAt, Term.relabel]
  | @func l f ts ih =>
    cases l with
    | zero =>
      rcases f with f | c'
      · simp only [replaceConstMap, Term.liftAt, Term.relabel]
        congr 1; funext i; exact Fin.elim0 i
      · dsimp only [Term.liftAt, Term.relabel, replaceConstMap]
        split_ifs
        · simp [Term.relabel]
        · simp only [Term.relabel]; congr 1; funext i; exact Fin.elim0 i
    | succ l =>
      simp only [replaceConstMap, Term.liftAt, Term.relabel]
      congr 1; funext i; exact ih i

private lemma replaceConst_liftAt_gen {L : Language} (c : HenkinConst L) (k : ℕ) :
    ∀ {m : ℕ} (_hm : k ≤ m) (ψ : L[[HenkinConst L]].BoundedFormula Empty m),
      replaceConst c (ψ.liftAt 1 k) = (replaceConst c ψ).liftAt 1 k
  | _, _, .falsum => rfl
  | _, _, .equal t₁ t₂ => by
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, replaceConst,
      replaceConstMap_liftAt]
  | _, _, .rel R ts => by
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, replaceConst]
    congr 1; funext i; exact replaceConstMap_liftAt c (ts i)
  | _, hm, .imp φ₁ φ₂ => by
    change replaceConst c (φ₁.liftAt 1 k) ⟹ replaceConst c (φ₂.liftAt 1 k) =
      (replaceConst c φ₁).liftAt 1 k ⟹ (replaceConst c φ₂).liftAt 1 k
    rw [replaceConst_liftAt_gen c k hm φ₁, replaceConst_liftAt_gen c k hm φ₂]
  | _, hm, .all φ => by
    have h1 : ∀ {m₁ m₂ : ℕ} (hm' : m₁ = m₂) (χ : L[[HenkinConst L]].BoundedFormula Empty m₁),
        replaceConst c (χ.castLE (le_of_eq hm')) =
          (replaceConst c χ).castLE (le_of_eq hm') := by
      intro m₁ m₂ hm' χ; subst hm'; simp [BoundedFormula.castLE_rfl]
    change ∀' replaceConst c ((φ.liftAt 1 k).castLE (le_of_eq (by omega))) =
      ∀' ((replaceConst c φ).liftAt 1 k).castLE (le_of_eq (by omega))
    rw [h1 (by omega), replaceConst_liftAt_gen c k (hm.trans (Nat.le_succ _)) φ]

private lemma replaceConstMap_substVar {L : Language} (c : HenkinConst L) {k : ℕ}
    (m : ℕ) (hm : m ≤ k) (s : L[[HenkinConst L]].Term (Empty ⊕ Fin k))
    (r : L[[HenkinConst L]].Term (Empty ⊕ Fin (k + 1))) :
    replaceConstMap c k (r.subst (substVar m hm s)) =
      (replaceConstMap c (k + 1) r).subst (substVar m hm (replaceConstMap c k s)) := by
  induction r with
  | var x =>
    rcases x with e | j
    · exact Empty.elim e
    · dsimp only [replaceConstMap, Term.subst, substVar]; split_ifs <;> rfl
  | @func l f ts ihr =>
    cases l with
    | zero =>
      rcases f with f | c'
      · simp only [Term.subst, replaceConstMap]
        congr 1; funext i; exact Fin.elim0 i
      · dsimp only [Term.subst, replaceConstMap]
        split_ifs
        · simp only [Term.subst, substVar]
        · simp only [Term.subst]; congr 1; funext i; exact Fin.elim0 i
    | succ l =>
      simp only [replaceConstMap, Term.subst]; congr 1; funext i; exact ihr i

private lemma replaceConst_substAt_gen {L : Language} (c : HenkinConst L) :
    ∀ {k : ℕ} (m : ℕ) (hm : m ≤ k) (s : L[[HenkinConst L]].Term (Empty ⊕ Fin k))
      (ψ : L[[HenkinConst L]].BoundedFormula Empty (k + 1)),
      replaceConst c (substAt m hm s ψ) = substAt m hm (replaceConstMap c k s) (replaceConst c ψ)
  | _, _, _, _, .falsum => by simp [substAt, replaceConst]
  | _, m, hm, s, .equal t₁ t₂ => by
    simp only [substAt, replaceConst, replaceConstMap_substVar]
  | _, m, hm, s, .rel R ts => by
    simp only [substAt, replaceConst]; congr 1; funext i; exact replaceConstMap_substVar c m hm s (ts i)
  | _, m, hm, s, .imp φ₁ φ₂ => by
    simp only [substAt, replaceConst]
    rw [replaceConst_substAt_gen c m hm s φ₁, replaceConst_substAt_gen c m hm s φ₂]
  | k', m, hm, s, .all φ => by
    simp only [substAt, replaceConst]
    rw [replaceConst_substAt_gen c m (hm.trans k'.le_succ) (s.liftAt 1 k') φ,
      replaceConstMap_liftAt]

private lemma replaceConst_of_not_occurs_gen {L : Language} (c : HenkinConst L) :
    ∀ {k : ℕ} (ψ : L[[HenkinConst L]].BoundedFormula Empty k), ¬ formulaOccurs c ψ →
      replaceConst c ψ = (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) ψ).castLE
        (le_of_eq (zero_add k))
  | _, .falsum, _ => rfl
  | k, .equal t₁ t₂, h => by
    simp only [formulaOccurs, not_or] at h
    have ht : ∀ (t : L[[HenkinConst L]].Term (Empty ⊕ Fin k)), ¬ termOccurs c t →
        replaceConstMap c k t =
          (t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) k)).relabel
            (Sum.map id (Fin.castLE (le_of_eq (zero_add k)))) := by
      intro t ht0
      induction t with
      | var x =>
        rcases x with e | i
        · exact Empty.elim e
        · simp only [replaceConstMap, Term.relabel, BoundedFormula.relabelAux]
          congr 2; ext; simp
      | @func l f ts ih =>
        cases l with
        | zero =>
          rcases f with f | c'
          · simp only [replaceConstMap, Term.relabel]; congr 1; funext i; exact Fin.elim0 i
          · have hne : c' ≠ c := ht0
            simp [replaceConstMap, Term.relabel, hne]
            congr 1; funext i; exact Fin.elim0 i
        | succ l =>
          simp only [replaceConstMap, Term.relabel]
          congr 1; funext i; exact ih i (fun h' => ht0 ⟨i, h'⟩)
    simp only [replaceConst, BoundedFormula.relabel, BoundedFormula.castLE,
      BoundedFormula.mapTermRel]
    rw [ht t₁ h.1, ht t₂ h.2]
  | k, .rel R ts, h => by
    have ht : ∀ (t : L[[HenkinConst L]].Term (Empty ⊕ Fin k)), ¬ termOccurs c t →
        replaceConstMap c k t =
          (t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) k)).relabel
            (Sum.map id (Fin.castLE (le_of_eq (zero_add k)))) := by
      intro t ht0
      induction t with
      | var x =>
        rcases x with e | i
        · exact Empty.elim e
        · simp only [replaceConstMap, Term.relabel, BoundedFormula.relabelAux]
          congr 2; ext; simp
      | @func l f ts ih =>
        cases l with
        | zero =>
          rcases f with f | c'
          · simp only [replaceConstMap, Term.relabel]; congr 1; funext i; exact Fin.elim0 i
          · have hne : c' ≠ c := ht0
            simp [replaceConstMap, Term.relabel, hne]
            congr 1; funext i; exact Fin.elim0 i
        | succ l =>
          simp only [replaceConstMap, Term.relabel]
          congr 1; funext i; exact ih i (fun h' => ht0 ⟨i, h'⟩)
    simp only [replaceConst, BoundedFormula.relabel, BoundedFormula.castLE,
      BoundedFormula.mapTermRel]
    congr 1; funext i; exact ht (ts i) (fun h' => h ⟨i, h'⟩)
  | _, .imp φ₁ φ₂, h => by
    simp only [formulaOccurs, not_or] at h
    have ih1 := replaceConst_of_not_occurs_gen c φ₁ h.1
    have ih2 := replaceConst_of_not_occurs_gen c φ₂ h.2
    simp only [BoundedFormula.relabel, BoundedFormula.castLE, BoundedFormula.mapTermRel,
      replaceConst] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | k', .all φ, h => by
    have h_ih := replaceConst_of_not_occurs_gen c φ h
    simp only [BoundedFormula.relabel, BoundedFormula.castLE, BoundedFormula.mapTermRel,
      replaceConst] at h_ih ⊢
    rw [h_ih, BoundedFormula.castLE_castLE]

private lemma unitToBound_relabel_empty_one_gen {L' : Language} :
    ∀ {k : ℕ} (ψ : L'.BoundedFormula Empty (k + 1)),
      substAt 1 (Nat.succ_le_succ (Nat.zero_le k)) (Term.var (Sum.inr 0))
        (unitToBound ((BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) ψ).castLE
          (le_of_eq (zero_add (k + 1))))) = ψ
  | _, .falsum => by
    simp [BoundedFormula.relabel, BoundedFormula.castLE, BoundedFormula.mapTermRel,
      unitToBound, substAt]
  | k, .equal t₁ t₂ => by
    have ht : ∀ (t : L'.Term (Empty ⊕ Fin (k + 1))),
        (unitToBoundTerm (k + 1)
            ((t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) (k + 1))).relabel
              (Sum.map id (Fin.castLE (le_of_eq (zero_add (k + 1))))))).subst
            (substVar 1 (Nat.succ_le_succ (Nat.zero_le k)) (Term.var (Sum.inr 0))) = t := by
      intro t
      induction t with
      | var x =>
        rcases x with e | i
        · exact Empty.elim e
        · simp only [Term.relabel, BoundedFormula.relabelAux, Function.comp_def,
            Equiv.sumAssoc_apply_inr, Sum.map_inr, finSumFinEquiv_apply_right,
            id_eq, unitToBoundTerm, unitToBoundMap, Term.subst, substVar]
          split_ifs with hlt heq
          · exfalso; simp [Fin.succ] at hlt
          · congr 2; simp [Fin.succ] at heq; exact heq.symm
          · congr 2; ext; simp [Fin.succ]
      | @func l f ts ih =>
        simp only [Term.relabel, unitToBoundTerm, Term.subst]
        congr 1; funext i; exact ih i
    simp only [BoundedFormula.relabel, BoundedFormula.castLE, BoundedFormula.mapTermRel,
      unitToBound, substAt]
    rw [ht t₁, ht t₂]
  | k, .rel R ts => by
    have ht : ∀ (t : L'.Term (Empty ⊕ Fin (k + 1))),
        (unitToBoundTerm (k + 1)
            ((t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) (k + 1))).relabel
              (Sum.map id (Fin.castLE (le_of_eq (zero_add (k + 1))))))).subst
            (substVar 1 (Nat.succ_le_succ (Nat.zero_le k)) (Term.var (Sum.inr 0))) = t := by
      intro t
      induction t with
      | var x =>
        rcases x with e | i
        · exact Empty.elim e
        · simp only [Term.relabel, BoundedFormula.relabelAux, Function.comp_def,
            Equiv.sumAssoc_apply_inr, Sum.map_inr, finSumFinEquiv_apply_right,
            id_eq, unitToBoundTerm, unitToBoundMap, Term.subst, substVar]
          split_ifs with hlt heq
          · exfalso; simp [Fin.succ] at hlt
          · congr 2; simp [Fin.succ] at heq; exact heq.symm
          · congr 2; ext; simp [Fin.succ]
      | @func l' f ts ih =>
        simp only [Term.relabel, unitToBoundTerm, Term.subst]
        congr 1; funext i; exact ih i
    simp only [BoundedFormula.relabel, BoundedFormula.castLE, BoundedFormula.mapTermRel,
      unitToBound, substAt]
    congr 1; funext i; exact ht (ts i)
  | _, .imp φ₁ φ₂ => by
    have ih1 := unitToBound_relabel_empty_one_gen φ₁
    have ih2 := unitToBound_relabel_empty_one_gen φ₂
    simp only [BoundedFormula.relabel, BoundedFormula.castLE, BoundedFormula.mapTermRel,
      unitToBound, substAt] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | k, .all ψ' => by
    have ih := unitToBound_relabel_empty_one_gen ψ'
    simp only [BoundedFormula.relabel, BoundedFormula.castLE, BoundedFormula.mapTermRel,
      unitToBound, substAt] at ih ⊢
    have hlift : (Term.var (Sum.inr (0 : Fin (k + 1))) : L'.Term (Empty ⊕ Fin (k + 1))).liftAt 1 (k + 1) =
        Term.var (Sum.inr 0) := by
      simp [Term.liftAt, Term.relabel]; ext; simp
    rw [hlift]
    have hcast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (χ : L'.BoundedFormula Unit n₁),
        unitToBound (χ.castLE (le_of_eq hn)) =
          (unitToBound χ).castLE (le_of_eq (by subst hn; rfl)) := by
      intro n₁ n₂ hn χ; subst hn; simp [BoundedFormula.castLE_rfl]
    have hsubst_cast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) {hle : n₁ + 1 ≤ n₂ + 1}
        (χ : L'.BoundedFormula Empty (n₁ + 1)) (hm₁ : 1 ≤ n₁) (hm₂ : 1 ≤ n₂)
        (s₁ : L'.Term (Empty ⊕ Fin n₁)) (s₂ : L'.Term (Empty ⊕ Fin n₂))
        (hs : s₂ = s₁.relabel (Sum.map id (Fin.castLE (le_of_eq hn)))),
        substAt 1 hm₂ s₂ (χ.castLE hle) =
          (substAt 1 hm₁ s₁ χ).castLE (le_of_eq hn) := by
      intro n₁ n₂ hn hle χ hm₁ hm₂ s₁ s₂ hs; subst hn; subst hs
      simp [BoundedFormula.castLE_rfl, Term.relabel_id]
    rw [hcast (by omega)]
    rw [hsubst_cast (by omega) _ (by omega) (by omega) (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))
      (by simp [Term.relabel])]
    congr 1
    have h_zero : (0 : ℕ) + (k + 1) + 1 = k + 1 + 1 := by omega
    have h_inner : (BoundedFormula.castLE (le_of_eq (add_assoc 0 (k + 1) 1).symm)
        (BoundedFormula.mapTermRel (fun x t ↦ Term.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) x) t)
          (fun x ↦ id) (fun x ↦ BoundedFormula.castLE (le_of_eq (by omega))) ψ')) =
        (BoundedFormula.castLE (le_of_eq (zero_add (k + 1 + 1)))
          (BoundedFormula.mapTermRel (fun x t ↦ Term.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) x) t)
            (fun x ↦ id) (fun x ↦ BoundedFormula.castLE (le_of_eq (by omega))) ψ')).castLE
          (le_of_eq h_zero.symm) := by
      simp [BoundedFormula.castLE_castLE]
    rw [h_inner, hcast h_zero.symm]
    rw [hsubst_cast h_zero.symm _ (by omega) (by omega) (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))
      (by simp [Term.relabel])]
    simp only [BoundedFormula.castLE_castLE, BoundedFormula.castLE_rfl]
    exact ih

private lemma unitToBound_relabel_empty_one {L' : Language}
    (φ : L'.BoundedFormula Empty 1) :
    substLast (unitToBound ((BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) φ).castLE
        (le_of_eq (zero_add 1)))) (Term.var (Sum.inr 0)) = φ :=
  unitToBound_relabel_empty_one_gen φ

private lemma replaceConst_of_mem_gen {L : Language} (c : HenkinConst L) (n : ℕ) :
    ∀ {k : ℕ} (ψ : L[[HenkinConst L]].BoundedFormula Empty k), ¬ formulaOccurs c ψ →
      replaceConst c (((ψ.relabel (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0)).liftAt n 0).castLE
          (le_of_eq (congrArg (· + n) (zero_add k)))) =
        ((ψ.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0)).liftAt n 0).castLE
          (le_of_eq (congrArg (· + n) (zero_add k)))
  | _, .falsum, _ => rfl
  | k, .equal t₁ t₂, h => by
    simp only [formulaOccurs, not_or] at h
    have ht : ∀ (t : L[[HenkinConst L]].Term (Empty ⊕ Fin k)), ¬ termOccurs c t →
        replaceConstMap c (k + n)
            (((t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) k)).liftAt n 0).relabel
              (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + n) (zero_add k)))))) =
          ((t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) k)).liftAt n 0).relabel
            (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + n) (zero_add k))))) := by
      intro t ht0
      induction t with
      | var x =>
        rcases x with e | i
        · exact Empty.elim e
        · simp [replaceConstMap, Term.relabel, Term.liftAt, BoundedFormula.relabelAux]
      | @func l f ts ih =>
        cases l with
        | zero =>
          rcases f with f | c'
          · simp only [Term.relabel, Term.liftAt, replaceConstMap]
            congr 1; funext i; exact Fin.elim0 i
          · have hne : c' ≠ c := ht0
            simp only [Term.relabel, Term.liftAt, replaceConstMap, hne, ite_false]
            congr 1; funext i; exact Fin.elim0 i
        | succ l =>
          simp only [Term.relabel, Term.liftAt, replaceConstMap]
          congr 1; funext i; exact ih i (fun h' => ht0 ⟨i, h'⟩)
    dsimp only [BoundedFormula.relabel, BoundedFormula.liftAt, BoundedFormula.castLE,
      BoundedFormula.mapTermRel, Term.bdEqual, replaceConst]
    rw [ht t₁ h.1, ht t₂ h.2]
  | k, .rel R ts, h => by
    have ht : ∀ (t : L[[HenkinConst L]].Term (Empty ⊕ Fin k)), ¬ termOccurs c t →
        replaceConstMap c (k + n)
            (((t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) k)).liftAt n 0).relabel
              (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + n) (zero_add k)))))) =
          ((t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) k)).liftAt n 0).relabel
            (Sum.map id (Fin.castLE (le_of_eq (congrArg (· + n) (zero_add k))))) := by
      intro t ht0
      induction t with
      | var x =>
        rcases x with e | i
        · exact Empty.elim e
        · simp [replaceConstMap, Term.relabel, Term.liftAt, BoundedFormula.relabelAux]
      | @func l f ts ih =>
        cases l with
        | zero =>
          rcases f with f | c'
          · simp only [Term.relabel, Term.liftAt, replaceConstMap]
            congr 1; funext i; exact Fin.elim0 i
          · have hne : c' ≠ c := ht0
            simp only [Term.relabel, Term.liftAt, replaceConstMap, hne, ite_false]
            congr 1; funext i; exact Fin.elim0 i
        | succ l =>
          simp only [Term.relabel, Term.liftAt, replaceConstMap]
          congr 1; funext i; exact ih i (fun h' => ht0 ⟨i, h'⟩)
    dsimp only [BoundedFormula.relabel, BoundedFormula.liftAt, BoundedFormula.castLE,
      BoundedFormula.mapTermRel, replaceConst]
    congr 1; funext i; exact ht (ts i) (fun h' => h ⟨i, h'⟩)
  | _, .imp φ₁ φ₂, h => by
    simp only [formulaOccurs, not_or] at h
    have ih1 := replaceConst_of_mem_gen c n φ₁ h.1
    have ih2 := replaceConst_of_mem_gen c n φ₂ h.2
    dsimp only [BoundedFormula.relabel, BoundedFormula.liftAt, BoundedFormula.castLE,
      BoundedFormula.mapTermRel, replaceConst] at ih1 ih2 ⊢
    change replaceConst c _ ⟹ replaceConst c _ = _ ⟹ _
    rw [ih1, ih2]
  | k', .all φ, h => by
    have h_ih := replaceConst_of_mem_gen c n φ h
    have h_eq1' : 0 + (k' + 1) = 0 + k' + 1 := (add_assoc 0 k' 1).symm
    have h_cast_lift1 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {hle : m₁ ≤ m₂}
        (r : ℕ) (χ : L[[HenkinConst L]].BoundedFormula Empty m₁),
        (χ.castLE hle).liftAt r 0 =
          (χ.liftAt r 0).castLE (le_of_eq (by subst hm; rfl)) := by
      intro m₁ m₂ hm hle r χ; subst hm; simp [BoundedFormula.castLE_rfl]
    have h_cast_lift2 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {hle : m₁ ≤ m₂}
        (r : ℕ) (χ : L[[HenkinConst L]].BoundedFormula Unit m₁),
        (χ.castLE hle).liftAt r 0 =
          (χ.liftAt r 0).castLE (le_of_eq (by subst hm; rfl)) := by
      intro m₁ m₂ hm hle r χ; subst hm; simp [BoundedFormula.castLE_rfl]
    have h1 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {hle : m₁ ≤ m₂}
        (χ : L[[HenkinConst L]].BoundedFormula Empty m₁),
        replaceConst c (χ.castLE hle) =
          (replaceConst c χ).castLE (le_of_eq (by subst hm; rfl)) := by
      intro m₁ m₂ hm hle χ; subst hm; simp [BoundedFormula.castLE_rfl]
    change ∀' replaceConst c ((BoundedFormula.castLE _
        ((BoundedFormula.castLE (le_of_eq h_eq1')
          (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) φ)).liftAt n 0)).castLE _) =
      ∀' (BoundedFormula.castLE _
        ((BoundedFormula.castLE (le_of_eq h_eq1')
          (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Unit ⊕ Fin 0) φ)).liftAt n 0)).castLE _
    rw [h_cast_lift1 h_eq1' n, h_cast_lift2 h_eq1' n]
    simp only [BoundedFormula.castLE_castLE]
    rw [h1 (by omega)]
    rw [h1 (by omega)] at h_ih
    have h_ih2 := congrArg (BoundedFormula.castLE (le_of_eq (by omega : (k' + 1) + n = k' + n + 1))) h_ih
    simp only [BoundedFormula.castLE_castLE] at h_ih2 ⊢
    exact congrArg BoundedFormula.all h_ih2

private lemma boundedProvable_replaceConst {L : Language} (c : HenkinConst L)
    {T : L[[HenkinConst L]].Theory} (h_occ : ∀ φ ∈ T, ¬ formulaOccurs c φ)
    {n : ℕ} {ψ : L[[HenkinConst L]].BoundedFormula Empty n}
    (h : BoundedProvable T Empty ψ) :
    BoundedProvable T Unit (replaceConst c ψ) := by
  induction h with
  | @of_mem n φ hmem =>
    have heq : replaceConst c (((φ.relabel (Empty.elim : Empty → Empty)).liftAt n 0).castLE
        (Nat.le_of_eq (zero_add n))) =
        ((φ.relabel (Empty.elim : Empty → Unit)).liftAt n 0).castLE
          (Nat.le_of_eq (zero_add n)) := by
      dsimp [Formula.relabel]
      convert replaceConst_of_mem_gen c n φ (h_occ φ hmem) <;> omega
    rw [heq]
    exact BoundedProvable.of_mem hmem
  | k_ax φ ψ => exact BoundedProvable.k_ax _ _
  | s_ax φ ψ χ => exact BoundedProvable.s_ax _ _ _
  | contra_ax φ ψ => exact BoundedProvable.contra_ax _ _
  | univ_inst φ t =>
    dsimp [replaceConst]
    rw [substLast, replaceConst_substAt_gen]
    exact BoundedProvable.univ_inst _ _
  | univ_dist φ ψ => exact BoundedProvable.univ_dist _ _
  | vac_univ φ =>
    dsimp [replaceConst]
    rw [replaceConst_liftAt_gen c _ (le_refl _)]
    exact BoundedProvable.vac_univ _
  | nonempty_ax φ =>
    dsimp [replaceConst]
    rw [replaceConst_liftAt_gen c _ (le_refl _)]
    exact BoundedProvable.nonempty_ax _
  | eq_refl t => exact BoundedProvable.eq_refl _
  | eq_symm t₁ t₂ => exact BoundedProvable.eq_symm _ _
  | eq_trans t₁ t₂ t₃ => exact BoundedProvable.eq_trans _ _ _
  | @eq_func _ k f s t =>
    rw [replaceConst_impChain]
    have hlist : (List.ofFn fun i => s i =' t i).map (replaceConst c) =
        List.ofFn fun i => replaceConstMap c _ (s i) =' replaceConstMap c _ (t i) := by
      simp [List.map_ofFn, Function.comp_def, replaceConst, Term.bdEqual]
    rw [hlist]
    cases k with
    | zero =>
      simp only [List.ofFn_zero, impChain]
      rcases f with f | c'
      · simp only [replaceConst, Term.bdEqual, replaceConstMap]
        exact BoundedProvable.eq_refl _
      · dsimp only [replaceConst, Term.bdEqual, replaceConstMap]
        split_ifs <;> exact BoundedProvable.eq_refl _
    | succ k =>
      exact BoundedProvable.eq_func f (fun i => replaceConstMap c _ (s i))
        (fun i => replaceConstMap c _ (t i))
  | @eq_rel _ k R s t =>
    rw [replaceConst_impChain]
    have hlist : (List.ofFn fun i => s i =' t i).map (replaceConst c) =
        List.ofFn fun i => replaceConstMap c _ (s i) =' replaceConstMap c _ (t i) := by
      simp [List.map_ofFn, Function.comp_def, replaceConst, Term.bdEqual]
    rw [hlist]
    exact BoundedProvable.eq_rel R (fun i => replaceConstMap c _ (s i))
      (fun i => replaceConstMap c _ (t i))
  | mp _ _ ih1 ih2 => exact BoundedProvable.mp ih1 ih2
  | gen _ ih => exact BoundedProvable.gen ih

private lemma consistent_insert_henkinAx {L : Language} {T : L[[HenkinConst L]].Theory}
    (hT : Consistent T) (φ : L[[HenkinConst L]].BoundedFormula Empty 1)
    (h_occ : ∀ ψ ∈ T, ¬ formulaOccurs (witnessOf φ) ψ) :
    Consistent (insert (henkinAx φ) T) := by
  intro hbot
  have hneg : Provable T ((henkinAx φ).not) := deduction hbot
  -- From `¬(A ⟹ B)` we derive `A` and `¬B`
  have hA_of_not_imp : ∀ {A B : L[[HenkinConst L]].Sentence},
      Provable T ((A ⟹ B).not) → Provable T A := by
    intro A B hnot
    have hna : Provable T (A.not ⟹ (A ⟹ B)) := by
      have h_bot_imp : Provable T (A.not ⟹ (A ⟹ ⊥)) := imp_refl (T := T) A.not
      have h_k : Provable T (⊥ ⟹ B) := ex_falso B
      have h_lift : Provable T (A ⟹ (⊥ ⟹ B)) := BoundedProvable.mp (BoundedProvable.k_ax _ _) h_k
      have h_s : Provable T ((A ⟹ ⊥) ⟹ (A ⟹ B)) :=
        BoundedProvable.mp (BoundedProvable.s_ax A ⊥ B) h_lift
      exact imp_trans h_bot_imp h_s
    have hnnA : Provable T (A.not.not) :=
      imp_trans hna hnot
    exact BoundedProvable.mp (dne A) hnnA
  have hnotB_of_not_imp : ∀ {A B : L[[HenkinConst L]].Sentence},
      Provable T ((A ⟹ B).not) → Provable T (B.not) := by
    intro A B hnot
    exact imp_trans (BoundedProvable.k_ax B A) hnot
  have hnot_all : Provable T ((∀' φ).not) := hA_of_not_imp hneg
  have hnot_not_inst : Provable T ((substLast φ ((L.con (witnessOf φ)).term)).not.not) :=
    hnotB_of_not_imp hneg
  have hinst : Provable T (substLast φ ((L.con (witnessOf φ)).term)) :=
    BoundedProvable.mp (dne _) hnot_not_inst
  have hrep := boundedProvable_replaceConst (witnessOf φ) h_occ hinst
  rw [substLast, replaceConst_substAt_gen] at hrep
  have hcon : replaceConstMap (witnessOf φ) 0 ((L.con (witnessOf φ)).term) = Term.var (Sum.inl ()) := by
    dsimp [Language.con, Constants.term, replaceConstMap]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  rw [hcon] at hrep
  rw [replaceConst_of_not_occurs_gen (witnessOf φ) φ (not_formulaOccurs_of_lt_witness φ)] at hrep
  have hunit := boundedProvable_unitToBound hrep
  rw [← substLast, unitToBound_substLast] at hunit
  dsimp only [unitToBoundTerm, unitToBoundMap, Term.relabel] at hunit
  rw [unitToBound_relabel_empty_one] at hunit
  have hall : Provable T (∀' φ) := BoundedProvable.gen hunit
  exact hT (BoundedProvable.mp hnot_all hall)

private lemma not_formulaOccurs_onBoundedFormula {L : Language} (c : HenkinConst L) :
    ∀ {k : ℕ} (ψ : L.BoundedFormula Empty k),
      ¬ formulaOccurs c ((L.lhomWithConstants (HenkinConst L)).onBoundedFormula ψ)
  | _, .falsum => id
  | k, .equal t₁ t₂ => by
    have ht : ∀ (t : L.Term (Empty ⊕ Fin k)),
        ¬ termOccurs c ((L.lhomWithConstants (HenkinConst L)).onTerm t) := by
      intro t
      induction t with
      | var x => rcases x with e | i; exact Empty.elim e; simp [LHom.onTerm, termOccurs]
      | @func l f ts ih =>
        cases l with
        | zero => simp [LHom.onTerm, Language.lhomWithConstants_onFunction, termOccurs]
        | succ l =>
          simp only [LHom.onTerm, Language.lhomWithConstants_onFunction, termOccurs, not_exists]
          exact ih
    simp only [LHom.onBoundedFormula, Term.bdEqual, formulaOccurs, not_or]
    exact ⟨ht t₁, ht t₂⟩
  | k, .rel R ts => by
    have ht : ∀ (t : L.Term (Empty ⊕ Fin k)),
        ¬ termOccurs c ((L.lhomWithConstants (HenkinConst L)).onTerm t) := by
      intro t
      induction t with
      | var x => rcases x with e | i; exact Empty.elim e; simp [LHom.onTerm, termOccurs]
      | @func l f ts ih =>
        cases l with
        | zero => simp [LHom.onTerm, Language.lhomWithConstants_onFunction, termOccurs]
        | succ l =>
          simp only [LHom.onTerm, Language.lhomWithConstants_onFunction, termOccurs, not_exists]
          exact ih
    simp only [LHom.onBoundedFormula, Relations.boundedFormula,
      Language.lhomWithConstants_onRelation, formulaOccurs, not_exists]
    intro i; exact ht (ts i)
  | _, .imp φ₁ φ₂ => by
    simp only [LHom.onBoundedFormula, formulaOccurs, not_or]
    exact ⟨not_formulaOccurs_onBoundedFormula c φ₁, not_formulaOccurs_onBoundedFormula c φ₂⟩
  | _, .all φ => not_formulaOccurs_onBoundedFormula c φ

private lemma boundedProvable_mono {L' : Language} {T₁ T₂ : L'.Theory} (hsub : T₁ ⊆ T₂)
    {α : Type*} {n : ℕ} {φ : L'.BoundedFormula α n}
    (h : BoundedProvable T₁ α φ) : BoundedProvable T₂ α φ := by
  induction h with
  | of_mem hmem => exact BoundedProvable.of_mem (hsub hmem)
  | k_ax => exact BoundedProvable.k_ax _ _
  | s_ax => exact BoundedProvable.s_ax _ _ _
  | contra_ax => exact BoundedProvable.contra_ax _ _
  | univ_inst => exact BoundedProvable.univ_inst _ _
  | univ_dist => exact BoundedProvable.univ_dist _ _
  | vac_univ => exact BoundedProvable.vac_univ _
  | nonempty_ax => exact BoundedProvable.nonempty_ax _
  | eq_refl => exact BoundedProvable.eq_refl _
  | eq_symm => exact BoundedProvable.eq_symm _ _
  | eq_trans => exact BoundedProvable.eq_trans _ _ _
  | eq_func f s t => exact BoundedProvable.eq_func f s t
  | eq_rel R s t => exact BoundedProvable.eq_rel R s t
  | mp _ _ ih1 ih2 => exact BoundedProvable.mp ih1 ih2
  | gen _ ih => exact BoundedProvable.gen ih

private lemma boundedProvable_finite_subset {L' : Language} {T : L'.Theory}
    {α : Type*} {n : ℕ} {φ : L'.BoundedFormula α n}
    (h : BoundedProvable T α φ) :
    ∃ S : Finset L'.Sentence, (S : Set L'.Sentence) ⊆ T ∧ BoundedProvable (S : L'.Theory) α φ := by
  classical
  induction h with
  | @of_mem n χ hmem =>
    exact ⟨{χ}, by simpa using hmem, BoundedProvable.of_mem (by simp)⟩
  | k_ax φ ψ => exact ⟨∅, by simp, BoundedProvable.k_ax φ ψ⟩
  | s_ax φ ψ χ => exact ⟨∅, by simp, BoundedProvable.s_ax φ ψ χ⟩
  | contra_ax φ ψ => exact ⟨∅, by simp, BoundedProvable.contra_ax φ ψ⟩
  | univ_inst φ t => exact ⟨∅, by simp, BoundedProvable.univ_inst φ t⟩
  | univ_dist φ ψ => exact ⟨∅, by simp, BoundedProvable.univ_dist φ ψ⟩
  | vac_univ φ => exact ⟨∅, by simp, BoundedProvable.vac_univ φ⟩
  | nonempty_ax φ => exact ⟨∅, by simp, BoundedProvable.nonempty_ax φ⟩
  | eq_refl t => exact ⟨∅, by simp, BoundedProvable.eq_refl t⟩
  | eq_symm t₁ t₂ => exact ⟨∅, by simp, BoundedProvable.eq_symm t₁ t₂⟩
  | eq_trans t₁ t₂ t₃ => exact ⟨∅, by simp, BoundedProvable.eq_trans t₁ t₂ t₃⟩
  | eq_func f s t => exact ⟨∅, by simp, BoundedProvable.eq_func f s t⟩
  | eq_rel R s t => exact ⟨∅, by simp, BoundedProvable.eq_rel R s t⟩
  | mp _ _ ih1 ih2 =>
    obtain ⟨S₁, hS₁, hp₁⟩ := ih1
    obtain ⟨S₂, hS₂, hp₂⟩ := ih2
    refine ⟨S₁ ∪ S₂, ?_, BoundedProvable.mp
      (boundedProvable_mono (by intro x hx; simp [hx]) hp₁)
      (boundedProvable_mono (by intro x hx; simp [hx]) hp₂)⟩
    intro x hx; simp only [Finset.coe_union, Set.mem_union] at hx
    rcases hx with hx | hx; exact hS₁ hx; exact hS₂ hx
  | gen _ ih =>
    obtain ⟨S, hS, hp⟩ := ih
    exact ⟨S, hS, BoundedProvable.gen hp⟩

private def henkinTheory (L : Language) (T : L.Theory) : L[[HenkinConst L]].Theory :=
  (L.lhomWithConstants (HenkinConst L)).onTheory T ∪ Set.range (henkinAx (L := L))

open Classical in
private lemma consistent_henkinTheory_finite {L : Language} {T : L.Theory} (hT : Consistent T) :
    ∀ (k : ℕ) (F : Finset (L[[HenkinConst L]].BoundedFormula Empty 1)),
      F.card = k →
      Consistent ((L.lhomWithConstants (HenkinConst L)).onTheory T ∪
        ((F.image (henkinAx (L := L)) : Finset _) : Set _)) := by
  intro k
  induction k with
  | zero =>
    intro F hcard
    rw [Finset.card_eq_zero.mp hcard]
    simpa using consistent_onTheory_withConstants hT
  | succ k ih =>
    intro F hcard
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    have hex_max : ∀ (G : Finset (L[[HenkinConst L]].BoundedFormula Empty 1)), G.Nonempty →
        ∃ φ ∈ G, ∀ ψ ∈ G, (witnessOf ψ).1 ≤ (witnessOf φ).1 := by
      intro G hG
      induction G using Finset.induction with
      | empty => exact False.elim (Finset.not_nonempty_empty hG)
      | @insert a G ha ihG =>
        rcases G.eq_empty_or_nonempty with rfl | hG_ne
        · exact ⟨a, by simp, fun ψ hψ => by simp at hψ; subst hψ; exact le_refl _⟩
        · obtain ⟨b, hb_mem, hb_max⟩ := ihG hG_ne
          by_cases hle : (witnessOf b).1 ≤ (witnessOf a).1
          · refine ⟨a, by simp, fun ψ hψ => ?_⟩
            simp only [Finset.mem_insert] at hψ
            rcases hψ with rfl | hψ
            · exact le_refl _
            · exact (hb_max ψ hψ).trans hle
          · refine ⟨b, by simp [hb_mem], fun ψ hψ => ?_⟩
            simp only [Finset.mem_insert] at hψ
            rcases hψ with rfl | hψ
            · omega
            · exact hb_max ψ hψ
    obtain ⟨φ, hφ_mem, hφ_max⟩ := hex_max F hne
    let F' := F.erase φ
    have hcard' : F'.card = k := by
      dsimp [F']
      rw [Finset.card_erase_of_mem hφ_mem]
      omega
    have hcon' := ih F' hcard'
    have h_occ : ∀ χ ∈ ((L.lhomWithConstants (HenkinConst L)).onTheory T ∪
        ((F'.image (henkinAx (L := L)) : Finset _) : Set _)),
        ¬ formulaOccurs (witnessOf φ) χ := by
      intro χ hχ
      rcases hχ with ⟨χ₀, _, rfl⟩ | hχ
      · exact not_formulaOccurs_onBoundedFormula (witnessOf φ) χ₀
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, F', Finset.mem_erase] at hχ
        obtain ⟨ψ, ⟨hne_ψ, hψ_mem⟩, rfl⟩ := hχ
        exact not_formulaOccurs_henkinAx φ ψ (hφ_max ψ hψ_mem) hne_ψ
    have hcon_ins := consistent_insert_henkinAx hcon' φ h_occ
    have heq_set : insert (henkinAx φ) ((L.lhomWithConstants (HenkinConst L)).onTheory T ∪
        ((F'.image (henkinAx (L := L)) : Finset _) : Set _)) =
        ((L.lhomWithConstants (HenkinConst L)).onTheory T ∪
          ((F.image (henkinAx (L := L)) : Finset _) : Set _)) := by
      ext χ
      simp only [Set.mem_insert_iff, Set.mem_union, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, Finset.mem_erase, F']
      constructor
      · rintro (rfl | h | ⟨ψ, ⟨_, hψ⟩, rfl⟩)
        · exact Or.inr ⟨φ, hφ_mem, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨ψ, hψ, rfl⟩
      · rintro (h | ⟨ψ, hψ, rfl⟩)
        · exact Or.inr (Or.inl h)
        · by_cases hEq : ψ = φ
          · subst hEq; exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨ψ, ⟨hEq, hψ⟩, rfl⟩)
    rwa [heq_set] at hcon_ins

private lemma consistent_henkinTheory {L : Language} {T : L.Theory} (hT : Consistent T) :
    Consistent (henkinTheory L T) := by
  intro hbot
  obtain ⟨S, hS_sub, hS_bot⟩ := boundedProvable_finite_subset hbot
  classical
  have hS_henkin : ∃ F : Finset (L[[HenkinConst L]].BoundedFormula Empty 1),
      (S : Set L[[HenkinConst L]].Sentence) ⊆
        (L.lhomWithConstants (HenkinConst L)).onTheory T ∪
          ((F.image (henkinAx (L := L)) : Finset _) : Set _) := by
    clear hS_bot
    induction S using Finset.induction with
    | empty => exact ⟨∅, by simp⟩
    | @insert x S hx ih =>
      have hx_mem : x ∈ henkinTheory L T := hS_sub (Finset.mem_insert_self x S)
      have hS_sub' : (S : Set _) ⊆ henkinTheory L T :=
        Set.Subset.trans (by intro y hy; simp [hy]) hS_sub
      obtain ⟨F, hF⟩ := ih hS_sub'
      rcases hx_mem with hxT | ⟨φ, rfl⟩
      · refine ⟨F, ?_⟩
        intro y hy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
        rcases hy with rfl | hy
        · exact Or.inl hxT
        · exact hF hy
      · refine ⟨insert φ F, ?_⟩
        intro y hy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
        rcases hy with rfl | hy
        · exact Or.inr (by simp)
        · rcases hF hy with hyT | hyF
          · exact Or.inl hyT
          · exact Or.inr (by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe,
              Finset.mem_insert] at hyF ⊢; obtain ⟨ψ, hψ, rfl⟩ := hyF; exact ⟨ψ, Or.inr hψ, rfl⟩)
  obtain ⟨F, hF⟩ := hS_henkin
  exact consistent_henkinTheory_finite hT F.card F rfl (boundedProvable_mono hF hS_bot)

end HenkinConsistency

end Henkin

section TermModel

private lemma liftAt_zero_relabel_empty {L' : Language} :
    ∀ {k : ℕ} (ψ : L'.BoundedFormula Empty k),
      BoundedFormula.liftAt 0 0 (BoundedFormula.relabel (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) ψ) =
        ψ.castLE (le_of_eq (by omega))
  | _, .falsum => rfl
  | k, .equal t₁ t₂ => by
    have ht : ∀ (t : L'.Term (Empty ⊕ Fin k)),
        (t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) k)).liftAt 0 0 =
          t.relabel (Sum.map id (Fin.castLE (le_of_eq (by omega)))) := by
      intro t
      induction t with
      | var x => rcases x with e | i; exact Empty.elim e; (simp [Term.liftAt, Term.relabel, BoundedFormula.relabelAux]; ext; simp)
      | @func l f ts ih => simp only [Term.relabel, Term.liftAt]; congr 1; funext i; exact ih i
    simp only [BoundedFormula.relabel, BoundedFormula.liftAt, BoundedFormula.castLE,
      BoundedFormula.mapTermRel, ht]
  | k, .rel R ts => by
    have ht : ∀ (t : L'.Term (Empty ⊕ Fin k)),
        (t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Empty ⊕ Fin 0) k)).liftAt 0 0 =
          t.relabel (Sum.map id (Fin.castLE (le_of_eq (by omega)))) := by
      intro t
      induction t with
      | var x => rcases x with e | i; exact Empty.elim e; (simp [Term.liftAt, Term.relabel, BoundedFormula.relabelAux]; ext; simp)
      | @func l f ts ih => simp only [Term.relabel, Term.liftAt]; congr 1; funext i; exact ih i
    simp only [BoundedFormula.relabel, BoundedFormula.liftAt, BoundedFormula.castLE,
      BoundedFormula.mapTermRel]
    congr 1; funext i; exact ht (ts i)
  | _, .imp φ₁ φ₂ => by
    have ih1 := liftAt_zero_relabel_empty φ₁
    have ih2 := liftAt_zero_relabel_empty φ₂
    simp only [BoundedFormula.relabel, BoundedFormula.liftAt, BoundedFormula.castLE,
      BoundedFormula.mapTermRel] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | k, .all φ => by
    have ih := liftAt_zero_relabel_empty φ
    simp only [BoundedFormula.relabel, BoundedFormula.liftAt, BoundedFormula.castLE,
      BoundedFormula.mapTermRel] at ih ⊢
    exact congrArg BoundedFormula.all (by simpa [BoundedFormula.castLE_castLE] using ih)

private lemma of_mem_sentence {L' : Language} {T : L'.Theory} {φ : L'.Sentence} (h : φ ∈ T) :
    Provable T φ := by
  have h1 := BoundedProvable.of_mem (α := Empty) (n := 0) h
  have heq : ((φ.relabel Empty.elim).liftAt 0 0).castLE (Nat.le_of_eq (zero_add 0)) = φ := by
    dsimp [Formula.relabel]
    rw [liftAt_zero_relabel_empty]
    simp [BoundedFormula.castLE_rfl]
  rwa [heq] at h1

private lemma mem_of_provable {L : Language} {M : L[[HenkinConst L]].Theory}
    (hM : MaximalConsistent M) {φ : L[[HenkinConst L]].Sentence}
    (hp : Provable M φ) : φ ∈ M := by
  rcases hM.2 φ with h | hnot
  · exact h
  · exact False.elim (hM.1 (BoundedProvable.mp (of_mem_sentence hnot) hp))

private lemma not_mem_iff {L : Language} {M : L[[HenkinConst L]].Theory}
    (hM : MaximalConsistent M) (φ : L[[HenkinConst L]].Sentence) :
    (∼φ) ∈ M ↔ φ ∉ M := by
  constructor
  · intro hnot hmem
    exact hM.1 (BoundedProvable.mp (of_mem_sentence hnot) (of_mem_sentence hmem))
  · intro hnmem
    rcases hM.2 φ with h | hnot
    · exact False.elim (hnmem h)
    · exact hnot

private lemma imp_mem_iff {L : Language} {M : L[[HenkinConst L]].Theory}
    (hM : MaximalConsistent M) (φ ψ : L[[HenkinConst L]].Sentence) :
    (φ ⟹ ψ) ∈ M ↔ (φ ∈ M → ψ ∈ M) := by
  constructor
  · intro himp hφ
    exact mem_of_provable hM (BoundedProvable.mp (of_mem_sentence himp) (of_mem_sentence hφ))
  · intro h
    rcases hM.2 φ with hφ | hnφ
    · exact mem_of_provable hM (BoundedProvable.mp (BoundedProvable.k_ax ψ φ) (of_mem_sentence (h hφ)))
    · exact mem_of_provable hM (imp_trans (of_mem_sentence hnφ) (ex_falso (T := M) ψ))

private lemma provable_impChain_of_forall {L' : Language} {T : L'.Theory}
    {n : ℕ} (φs : List (L'.BoundedFormula Empty n)) (ψ : L'.BoundedFormula Empty n)
    (hmem : ∀ φ ∈ φs, BoundedProvable T Empty φ)
    (hchain : BoundedProvable T Empty (impChain φs ψ)) :
    BoundedProvable T Empty ψ := by
  induction φs with
  | nil => exact hchain
  | cons φ φs ih =>
    exact ih (fun χ hχ => hmem χ (by simp [hχ]))
      (BoundedProvable.mp hchain (hmem φ (by simp)))

private abbrev ClosedTerm (L : Language) := L[[HenkinConst L]].Term (Empty ⊕ Fin 0)

private def termSetoid {L : Language} (M : L[[HenkinConst L]].Theory)
    (hM : MaximalConsistent M) : Setoid (ClosedTerm L) where
  r t₁ t₂ := (t₁ =' t₂) ∈ M
  iseqv :=
    { refl := fun t => mem_of_provable hM (BoundedProvable.eq_refl t)
      symm := fun {t₁ t₂} h =>
        mem_of_provable hM (BoundedProvable.mp (BoundedProvable.eq_symm t₁ t₂) (of_mem_sentence h))
      trans := fun {t₁ t₂ t₃} h₁ h₂ =>
        mem_of_provable hM (BoundedProvable.mp
          (BoundedProvable.mp (BoundedProvable.eq_trans t₁ t₂ t₃) (of_mem_sentence h₁))
          (of_mem_sentence h₂)) }

private abbrev TermModel {L : Language} (M : L[[HenkinConst L]].Theory)
    (hM : MaximalConsistent M) := Quotient (termSetoid M hM)

private noncomputable instance termModelNonempty {L : Language} (M : L[[HenkinConst L]].Theory)
    (hM : MaximalConsistent M) : Nonempty (TermModel M hM) :=
  ⟨Quotient.mk (termSetoid M hM) ((L.con (witnessOf (⊥ : L[[HenkinConst L]].BoundedFormula Empty 1))).term)⟩

private noncomputable instance termModelStructure {L : Language} (M : L[[HenkinConst L]].Theory)
    (hM : MaximalConsistent M) : L[[HenkinConst L]].Structure (TermModel M hM) where
  funMap f xs := Quotient.mk (termSetoid M hM) (Term.func f (fun i => (xs i).out))
  RelMap R xs := BoundedFormula.rel R (fun i => (xs i).out) ∈ M

private lemma termModel_out_eq_mem {L : Language} {M : L[[HenkinConst L]].Theory}
    (hM : MaximalConsistent M) (t : ClosedTerm L) :
    ((Quotient.mk (termSetoid M hM) t).out =' t) ∈ M :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (termSetoid M hM) t))

private lemma termModel_funMap_eq {L : Language} {M : L[[HenkinConst L]].Theory}
    (hM : MaximalConsistent M) {n : ℕ} (f : L[[HenkinConst L]].Functions n)
    (ts : Fin n → ClosedTerm L) :
    Structure.funMap (M := TermModel M hM) f (fun i => Quotient.mk (termSetoid M hM) (ts i)) =
      Quotient.mk (termSetoid M hM) (Term.func f ts) := by
  apply Quotient.sound
  change (Term.func f (fun i => (Quotient.mk (termSetoid M hM) (ts i)).out) =' Term.func f ts) ∈ M
  apply mem_of_provable hM
  apply provable_impChain_of_forall _ _ _ (BoundedProvable.eq_func f _ ts)
  intro φ hφ
  simp only [List.mem_ofFn] at hφ
  obtain ⟨i, rfl⟩ := hφ
  exact of_mem_sentence (termModel_out_eq_mem hM (ts i))

private lemma termModel_relMap_iff {L : Language} {M : L[[HenkinConst L]].Theory}
    (hM : MaximalConsistent M) {n : ℕ} (R : L[[HenkinConst L]].Relations n)
    (ts : Fin n → ClosedTerm L) :
    Structure.RelMap (M := TermModel M hM) R (fun i => Quotient.mk (termSetoid M hM) (ts i)) ↔
      BoundedFormula.rel R ts ∈ M := by
  change BoundedFormula.rel R (fun i => (Quotient.mk (termSetoid M hM) (ts i)).out) ∈ M ↔
    BoundedFormula.rel R ts ∈ M
  constructor
  · intro h
    apply mem_of_provable hM
    refine BoundedProvable.mp (provable_impChain_of_forall _ _ ?_ (BoundedProvable.eq_rel R _ ts))
      (of_mem_sentence h)
    intro φ hφ
    simp only [List.mem_ofFn] at hφ
    obtain ⟨i, rfl⟩ := hφ
    exact of_mem_sentence (termModel_out_eq_mem hM (ts i))
  · intro h
    apply mem_of_provable hM
    refine BoundedProvable.mp (provable_impChain_of_forall _ _ ?_ (BoundedProvable.eq_rel R ts _))
      (of_mem_sentence h)
    intro φ hφ
    simp only [List.mem_ofFn] at hφ
    obtain ⟨i, rfl⟩ := hφ
    exact of_mem_sentence (Quotient.exact (Quotient.out_eq (Quotient.mk (termSetoid M hM) (ts i))).symm)

private lemma realize_term_termModel {L : Language} {M : L[[HenkinConst L]].Theory}
    (hM : MaximalConsistent M) {k : ℕ} (t : L[[HenkinConst L]].Term (Empty ⊕ Fin k))
    (xs : Fin k → ClosedTerm L) :
    t.realize (Sum.elim Empty.elim (fun i => Quotient.mk (termSetoid M hM) (xs i))) =
      Quotient.mk (termSetoid M hM) (t.subst (Sum.elim (fun e => Empty.elim e) xs)) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · rfl
  | @func l f ts ih =>
    simp only [Term.realize, Term.subst]
    have hfun : (fun i => (ts i).realize (Sum.elim Empty.elim (fun j => Quotient.mk (termSetoid M hM) (xs j)))) =
        (fun i => Quotient.mk (termSetoid M hM) ((ts i).subst (Sum.elim (fun e => Empty.elim e) xs))) := by
      funext i; exact ih i
    rw [hfun]
    exact termModel_funMap_eq hM f _

private def formulaSize {L' : Language} : ∀ {α : Type*} {n : ℕ}, L'.BoundedFormula α n → ℕ
  | _, _, .falsum => 0
  | _, _, .equal _ _ => 0
  | _, _, .rel _ _ => 0
  | _, _, .imp φ₁ φ₂ => formulaSize φ₁ + formulaSize φ₂ + 1
  | _, _, .all φ => formulaSize φ + 1

private lemma formulaSize_substAt {L' : Language} :
    ∀ {k : ℕ} (m : ℕ) (hm : m ≤ k) (s : L'.Term (Empty ⊕ Fin k))
      (ψ : L'.BoundedFormula Empty (k + 1)),
      formulaSize (substAt m hm s ψ) = formulaSize ψ
  | _, _, _, _, .falsum => by simp [substAt, formulaSize]
  | _, _, _, _, .equal _ _ => by simp [substAt, formulaSize]
  | _, _, _, _, .rel _ _ => by simp [substAt, formulaSize]
  | _, m, hm, s, .imp φ₁ φ₂ => by
    simp only [substAt, formulaSize, formulaSize_substAt m hm s φ₁, formulaSize_substAt m hm s φ₂]
  | k', m, hm, s, .all φ => by
    simp only [substAt, formulaSize, formulaSize_substAt m (hm.trans k'.le_succ) (s.liftAt 1 k') φ]

private lemma subst_empty_elim_fin0 {L : Language} (t : ClosedTerm L) :
    t.subst (Sum.elim (fun e => Empty.elim e) Fin.elim0) = t := by
  induction t with
  | var x => rcases x with e | i; exact Empty.elim e; exact Fin.elim0 i
  | @func l f ts ih => simp only [Term.subst]; congr 1; funext i; exact ih i

private lemma truth_lemma {L : Language} {M : L[[HenkinConst L]].Theory}
    (hM : MaximalConsistent M)
    (hHenkin : ∀ φ : L[[HenkinConst L]].BoundedFormula Empty 1, henkinAx φ ∈ M) :
    ∀ (sz : ℕ) (φ : L[[HenkinConst L]].Sentence), formulaSize φ ≤ sz →
      (Sentence.Realize (TermModel M hM) φ ↔ φ ∈ M) := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro φ hsz
    have h_realize_closed : ∀ t : ClosedTerm L,
        t.realize (Sum.elim default default) = Quotient.mk (termSetoid M hM) t := by
      intro t
      rw [show (Sum.elim default default : Empty ⊕ Fin 0 → TermModel M hM) =
          Sum.elim Empty.elim (fun i => Quotient.mk (termSetoid M hM) (Fin.elim0 i)) by
        funext x; rcases x with e | i; exact Empty.elim e; exact Fin.elim0 i]
      rw [realize_term_termModel hM t Fin.elim0, subst_empty_elim_fin0]
    cases φ with
    | falsum =>
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize]
      exact ⟨False.elim, fun h => hM.1 (of_mem_sentence h)⟩
    | equal t₁ t₂ =>
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize]
      rw [h_realize_closed t₁, h_realize_closed t₂]
      exact Quotient.eq (r := termSetoid M hM)
    | rel R ts =>
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize]
      have hfun : (fun i => (ts i).realize (Sum.elim default default)) =
          (fun i => Quotient.mk (termSetoid M hM) (ts i)) := by
        funext i; exact h_realize_closed (ts i)
      rw [hfun]
      exact termModel_relMap_iff hM R ts
    | imp φ₁ φ₂ =>
      simp only [formulaSize] at hsz
      have ih1 := ih (formulaSize φ₁) (by omega) φ₁ (le_refl _)
      have ih2 := ih (formulaSize φ₂) (by omega) φ₂ (le_refl _)
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize] at ih1 ih2 ⊢
      rw [ih1, ih2, imp_mem_iff hM]
    | all ψ =>
      simp only [formulaSize] at hsz
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize]
      constructor
      · intro h_all
        by_contra hnmem
        have hnot_all : (∼(∀' ψ)) ∈ M := (not_mem_iff hM _).mpr hnmem
        have hhenk : henkinAx ψ ∈ M := hHenkin ψ
        have hnot_inst : (∼(substLast ψ ((L.con (witnessOf ψ)).term))) ∈ M :=
          mem_of_provable hM (BoundedProvable.mp (of_mem_sentence hhenk)
            (of_mem_sentence hnot_all))
        have hnmem_inst : substLast ψ ((L.con (witnessOf ψ)).term) ∉ M :=
          (not_mem_iff hM _).mp hnot_inst
        have h_ih := (ih (formulaSize (substLast ψ ((L.con (witnessOf ψ)).term)))
          (by rw [substLast, formulaSize_substAt]; omega) _ (le_refl _)).mp
        apply hnmem_inst
        apply h_ih
        rw [Sentence.Realize, Formula.Realize, realize_substLast, h_realize_closed]
        convert h_all (Quotient.mk (termSetoid M hM) ((L.con (witnessOf ψ)).term))
      · intro h_mem a
        have hmem_inst : substLast ψ a.out ∈ M :=
          mem_of_provable hM (BoundedProvable.mp (BoundedProvable.univ_inst ψ a.out)
            (of_mem_sentence h_mem))
        have hr := (ih (formulaSize (substLast ψ a.out))
          (by rw [substLast, formulaSize_substAt]; omega) _ (le_refl _)).mpr hmem_inst
        rw [Sentence.Realize, Formula.Realize, realize_substLast, h_realize_closed, Quotient.out_eq] at hr
        convert hr

end TermModel

section Completeness

/-- A first-order theory is syntactically consistent if and only if it is semantically
satisfiable (has a nonempty model). -/
theorem consistent_iff_satisfiable {L : Language} {T : L.Theory} :
    Consistent T ↔ T.IsSatisfiable := by
  constructor
  · intro hT
    obtain ⟨M, hsub, hM⟩ := lindenbaum (consistent_henkinTheory hT)
    have hHenkin : ∀ φ : L[[HenkinConst L]].BoundedFormula Empty 1, henkinAx φ ∈ M :=
      fun φ => hsub (Or.inr ⟨φ, rfl⟩)
    have hM_models : TermModel M hM ⊨ henkinTheory L T := by
      rw [Theory.model_iff]
      intro φ hφ
      exact (truth_lemma hM hHenkin (formulaSize φ) φ (le_refl _)).mpr (hsub hφ)
    have hT_ext : ((L.lhomWithConstants (HenkinConst L)).onTheory T).IsSatisfiable := by
      have : TermModel M hM ⊨ (L.lhomWithConstants (HenkinConst L)).onTheory T :=
        Theory.Model.mono hM_models Set.subset_union_left
      exact ⟨Theory.ModelType.of ((L.lhomWithConstants (HenkinConst L)).onTheory T) (TermModel M hM)⟩
    exact Theory.isSatisfiable_of_isSatisfiable_onTheory (L.lhomWithConstants (HenkinConst L)) hT_ext
  · rintro ⟨N⟩ hbot
    exact soundness hbot N Empty.elim ![]

/-- **Gödel's completeness theorem**: any sentence semantically entailed by a first-order theory `T`
is syntactically provable from `T`. -/
theorem completeness {L : Language} {T : L.Theory} {φ : L.Sentence}
    (h : T ⊨ᵇ φ) : Provable T φ := by
  apply provable_of_inconsistent_not
  intro hcon
  have hsat : (insert φ.not T).IsSatisfiable := consistent_iff_satisfiable.mp hcon
  rw [Set.insert_eq, Set.union_comm] at hsat
  exact (Theory.models_iff_not_satisfiable φ).mp h hsat

/-- **Strong completeness and soundness**: a sentence is provable from `T` if and only if it is
semantically entailed by `T`. -/
theorem provable_iff_models {L : Language} {T : L.Theory} {φ : L.Sentence} :
    Provable T φ ↔ T ⊨ᵇ φ :=
  ⟨soundness, completeness⟩

end Completeness

end GodelCompleteness
