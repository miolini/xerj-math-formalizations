module

public import Mathlib.Tactic

/-!
# Shannon's Expansion Theorem

This file formalizes Shannon's expansion theorem (Boole's expansion theorem) for
Boolean functions, including:
- `shannon_expansion`: `f x = ((x i && cofactorTrue f i x) || (!x i && cofactorFalse f i x))`
- `shannon_expansion_dual`: `f x = ((x i || cofactorFalse f i x) && (!x i || cofactorTrue f i x))`
- `multi_shannon_expansion`: general multi-variable expansion over any `S : Finset α`
- `dnf_expansion` and `cnf_expansion`: complete canonical minterm (DNF) and maxterm (CNF)
  expansions on a finite variable set.
-/

public section

namespace ShannonExpansion

/-- The positive Shannon cofactor of `f` with respect to variable `i`. -/
def cofactorTrue {α : Type*} [DecidableEq α] (f : (α → Bool) → Bool) (i : α)
    (x : α → Bool) : Bool :=
  f (Function.update x i true)

/-- The negative Shannon cofactor of `f` with respect to variable `i`. -/
def cofactorFalse {α : Type*} [DecidableEq α] (f : (α → Bool) → Bool) (i : α)
    (x : α → Bool) : Bool :=
  f (Function.update x i false)

/-- **Shannon's expansion theorem** (disjunctive / sum-of-products form). -/
theorem shannon_expansion {α : Type*} [DecidableEq α] (f : (α → Bool) → Bool)
    (i : α) (x : α → Bool) :
    f x = ((x i && cofactorTrue f i x) || (!x i && cofactorFalse f i x)) := by
  by_cases h : x i = true
  · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr h.symm
    simp [cofactorTrue, h, hupd]
  · have hf : x i = false := Bool.eq_false_iff.mpr h
    have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hf.symm
    simp [cofactorFalse, hf, hupd]

/-- **Shannon's expansion theorem** (dual conjunctive / product-of-sums form). -/
theorem shannon_expansion_dual {α : Type*} [DecidableEq α] (f : (α → Bool) → Bool)
    (i : α) (x : α → Bool) :
    f x = ((x i || cofactorFalse f i x) && (!x i || cofactorTrue f i x)) := by
  by_cases h : x i = true
  · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr h.symm
    simp [cofactorTrue, h, hupd]
  · have hf : x i = false := Bool.eq_false_iff.mpr h
    have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hf.symm
    simp [cofactorFalse, hf, hupd]

section MultiVariable

private lemma fold_or_eq_true {β : Type*} [DecidableEq β] (s : Finset β) (p : β → Bool) :
    s.fold (· || ·) false p = true ↔ ∃ b ∈ s, p b = true := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Bool.or_eq_true, ih]
    simp

private lemma fold_and_eq_true {β : Type*} [DecidableEq β] (s : Finset β) (p : β → Bool) :
    s.fold (· && ·) true p = true ↔ ∀ b ∈ s, p b = true := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Bool.and_eq_true, ih]
    simp

/-- Substitute the values of variables in `S` according to the subset `T ⊆ S` (`true` on `T`,
`false` on `S \ T`), leaving variables outside `S` unchanged as in `x`. -/
def assignSubset {α : Type*} [DecidableEq α] (S T : Finset α) (x : α → Bool) : α → Bool :=
  fun j => if j ∈ S then decide (j ∈ T) else x j

/-- The minterm (cube) over `S` corresponding to the subset `T ⊆ S`. -/
def minterm {α : Type*} [DecidableEq α] (S T : Finset α) (x : α → Bool) : Bool :=
  S.fold (· && ·) true (fun j => if j ∈ T then x j else !x j)

/-- The maxterm (clause) over `S` corresponding to the subset `T ⊆ S`. -/
def maxterm {α : Type*} [DecidableEq α] (S T : Finset α) (x : α → Bool) : Bool :=
  S.fold (· || ·) false (fun j => if j ∈ T then !x j else x j)

private lemma minterm_eq_true {α : Type*} [DecidableEq α] (S T : Finset α) (x : α → Bool) :
    minterm S T x = true ↔ ∀ j ∈ S, x j = decide (j ∈ T) := by
  rw [minterm, fold_and_eq_true]
  constructor <;> intro h j hj
  · have := h j hj
    split_ifs at this with hT <;> simp_all
  · have := h j hj
    split_ifs with hT <;> simp_all

private lemma maxterm_eq_false {α : Type*} [DecidableEq α] (S T : Finset α) (x : α → Bool) :
    maxterm S T x = false ↔ ∀ j ∈ S, x j = decide (j ∈ T) := by
  have hnot : maxterm S T x = false ↔ maxterm S T x ≠ true := by
    cases maxterm S T x <;> simp
  rw [hnot, maxterm, ne_eq, fold_or_eq_true]
  push Not
  constructor <;> intro h j hj
  · have := h j hj
    split_ifs at this with hT <;> cases hxj : x j <;> simp_all
  · have := h j hj
    split_ifs with hT <;> simp_all

/-- **Multi-variable Shannon expansion** (disjunctive form) over any finite set of variables `S`. -/
theorem multi_shannon_expansion {α : Type*} [DecidableEq α] (f : (α → Bool) → Bool)
    (S : Finset α) (x : α → Bool) :
    f x = S.powerset.fold (· || ·) false
      (fun T => f (assignSubset S T x) && minterm S T x) := by
  apply Bool.eq_iff_iff.mpr
  rw [fold_or_eq_true]
  constructor
  · intro hfx
    let T₀ : Finset α := S.filter (fun j => x j = true)
    have hT₀_mem : T₀ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hmin : minterm S T₀ x = true := by
      rw [minterm_eq_true]
      intro j hj
      simp [T₀, hj]
    have hass : assignSubset S T₀ x = x := by
      ext j
      dsimp [assignSubset, T₀]
      split_ifs with hj
      · simp [hj]
      · rfl
    refine ⟨T₀, hT₀_mem, ?_⟩
    rw [Bool.and_eq_true, hass]
    exact ⟨hfx, hmin⟩
  · rintro ⟨T, _, hterm⟩
    rw [Bool.and_eq_true] at hterm
    have hmin := (minterm_eq_true S T x).mp hterm.2
    have hass : assignSubset S T x = x := by
      ext j
      dsimp [assignSubset]
      split_ifs with hj
      · exact (hmin j hj).symm
      · rfl
    rw [hass] at hterm
    exact hterm.1

/-- **Multi-variable Shannon expansion** (dual conjunctive form) over any `S : Finset α`. -/
theorem multi_shannon_expansion_dual {α : Type*} [DecidableEq α] (f : (α → Bool) → Bool)
    (S : Finset α) (x : α → Bool) :
    f x = S.powerset.fold (· && ·) true
      (fun T => f (assignSubset S T x) || maxterm S T x) := by
  apply Bool.eq_iff_iff.mpr
  rw [fold_and_eq_true]
  constructor
  · intro hfx T _
    rw [Bool.or_eq_true]
    by_cases hmax : maxterm S T x = true
    · exact Or.inr hmax
    · have hmax_f : maxterm S T x = false := Bool.eq_false_iff.mpr hmax
      have heq := (maxterm_eq_false S T x).mp hmax_f
      have hass : assignSubset S T x = x := by
        ext j
        dsimp [assignSubset]
        split_ifs with hj
        · exact (heq j hj).symm
        · rfl
      rw [hass]
      exact Or.inl hfx
  · intro h
    let T₀ : Finset α := S.filter (fun j => x j = true)
    have hT₀_mem : T₀ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hterm := h T₀ hT₀_mem
    have hmax_f : maxterm S T₀ x = false := by
      rw [maxterm_eq_false]
      intro j hj
      simp [T₀, hj]
    have hass : assignSubset S T₀ x = x := by
      ext j
      dsimp [assignSubset, T₀]
      split_ifs with hj
      · simp [hj]
      · rfl
    rw [hass, hmax_f, Bool.or_false] at hterm
    exact hterm

/-- **Canonical DNF (minterm) expansion** of any Boolean function on a finite variable type `α`. -/
theorem dnf_expansion {α : Type*} [Fintype α] [DecidableEq α] (f : (α → Bool) → Bool)
    (x : α → Bool) :
    f x = (Finset.univ : Finset α).powerset.fold (· || ·) false
      (fun T => f (fun j => decide (j ∈ T)) && minterm Finset.univ T x) := by
  have h := multi_shannon_expansion f Finset.univ x
  convert h using 4 with T _
  ext j
  simp [assignSubset]

/-- **Canonical CNF (maxterm) expansion** of any Boolean function on a finite variable type `α`. -/
theorem cnf_expansion {α : Type*} [Fintype α] [DecidableEq α] (f : (α → Bool) → Bool)
    (x : α → Bool) :
    f x = (Finset.univ : Finset α).powerset.fold (· && ·) true
      (fun T => f (fun j => decide (j ∈ T)) || maxterm Finset.univ T x) := by
  have h := multi_shannon_expansion_dual f Finset.univ x
  convert h using 4 with T _
  ext j
  simp [assignSubset]

end MultiVariable

end ShannonExpansion
