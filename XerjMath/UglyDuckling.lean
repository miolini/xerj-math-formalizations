/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# The Ugly Duckling Theorem

This file formalizes Watanabe's **Ugly Duckling Theorem** (`Q2473965`, 1969) for finite
classification universes `U` (`Fintype U`, `DecidableEq U`, `n = Fintype.card U`),
where predicates are modeled as subsets `P : Finset U` (or Boolean predicates `U → Bool`):

1. **General `k`-subset predicate count (`card_predicates_superset`)**:
   for any subset `S : Finset U`, the number of predicates `P : Finset U` containing `S`
   is `2 ^ (Fintype.card U - S.card)`.
2. **Ugly Duckling Theorem (`ugly_duckling_shared`, `ugly_duckling_shared_const`)**:
   for any two distinct objects `x ≠ y` in `U`, the number of predicates shared by `x` and `y`
   (`|{P : Finset U | x ∈ P ∧ y ∈ P}|`) equals `2 ^ (Fintype.card U - 2)`, which is
   constant across all pairs `x ≠ y`.
3. **Identical classification count (`ugly_duckling_agree`, `ugly_duckling_agree_bool`)**:
   for any two distinct objects `x ≠ y` in `U`, the number of predicates classifying `x` and `y`
   identically (`x ∈ P ↔ y ∈ P`, or `f x = f y` for `f : U → Bool`) equals
   `2 ^ (Fintype.card U - 1)`, independent of `x` and `y`.
-/

public section

namespace UglyDuckling

open Finset

/-- **General `k`-subset predicate count**: for any `S : Finset U`, the number of
predicates `P : Finset U` containing `S` is `2 ^ (Fintype.card U - S.card)`. -/
theorem card_predicates_superset {U : Type*} [Fintype U] [DecidableEq U] (S : Finset U) :
    (Finset.univ.filter (fun P : Finset U => S ⊆ P)).card = 2 ^ (Fintype.card U - S.card) := by
  let R := Finset.univ \ S
  have hbij : (Finset.univ.filter (fun P : Finset U => S ⊆ P)).card = R.powerset.card := by
    refine Finset.card_bij (fun P _ => P \ S) ?_ ?_ ?_
    · intro P _
      simp [R]
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
      have h1 : P₁ = (P₁ \ S) ∪ S := (Finset.sdiff_union_of_subset hP₁).symm
      have h2 : P₂ = (P₂ \ S) ∪ S := (Finset.sdiff_union_of_subset hP₂).symm
      rw [h1, h2, heq]
    · intro Q hQ
      rw [Finset.mem_powerset] at hQ
      refine ⟨Q ∪ S, ?_, ?_⟩
      · simp
      · have hdisj : Disjoint Q S := by
          rw [Finset.disjoint_left]
          intro x hxQ hxS
          have := hQ hxQ
          simp [R] at this
          exact this hxS
        rw [Finset.union_sdiff_cancel_right hdisj]
  rw [hbij, Finset.card_powerset, Finset.card_sdiff]
  simp [Finset.subset_univ]

/-- **Ugly Duckling Theorem (shared predicates)**: for any two distinct objects `x ≠ y`,
the number of predicates `P : Finset U` containing both `x` and `y` is `2 ^ (Fintype.card U - 2)`. -/
theorem ugly_duckling_shared {U : Type*} [Fintype U] [DecidableEq U]
    {x y : U} (hxy : x ≠ y) :
    (Finset.univ.filter (fun P : Finset U => x ∈ P ∧ y ∈ P)).card =
      2 ^ (Fintype.card U - 2) := by
  have heq : Finset.univ.filter (fun P : Finset U => x ∈ P ∧ y ∈ P) =
      Finset.univ.filter (fun P : Finset U => ({x, y} : Finset U) ⊆ P) := by
    ext P
    simp [Finset.insert_subset_iff]
  rw [heq, card_predicates_superset {x, y}, Finset.card_pair hxy]

/-- Any two distinct pairs `(x₁, y₁)` and `(x₂, y₂)` share the exact same number of
predicates. -/
theorem ugly_duckling_shared_const {U : Type*} [Fintype U] [DecidableEq U]
    {x₁ y₁ x₂ y₂ : U} (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    (Finset.univ.filter (fun P : Finset U => x₁ ∈ P ∧ y₁ ∈ P)).card =
      (Finset.univ.filter (fun P : Finset U => x₂ ∈ P ∧ y₂ ∈ P)).card := by
  rw [ugly_duckling_shared h₁, ugly_duckling_shared h₂]

/-- **Ugly Duckling Theorem (identical classification)**: for any two distinct objects
`x ≠ y`, the number of predicates `P : Finset U` that classify `x` and `y` identically
(`x ∈ P ↔ y ∈ P`) is `2 ^ (Fintype.card U - 1)`. -/
theorem ugly_duckling_agree {U : Type*} [Fintype U] [DecidableEq U]
    {x y : U} (hxy : x ≠ y) :
    (Finset.univ.filter (fun P : Finset U => x ∈ P ↔ y ∈ P)).card =
      2 ^ (Fintype.card U - 1) := by
  have hpart : Finset.univ.filter (fun P : Finset U => x ∈ P ↔ y ∈ P) =
      Finset.univ.filter (fun P : Finset U => x ∈ P ∧ y ∈ P) ∪
      Finset.univ.filter (fun P : Finset U => x ∉ P ∧ y ∉ P) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have hdisj : Disjoint
      (Finset.univ.filter (fun P : Finset U => x ∈ P ∧ y ∈ P))
      (Finset.univ.filter (fun P : Finset U => x ∉ P ∧ y ∉ P)) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1 h1.1
  have hcomp : (Finset.univ.filter (fun P : Finset U => x ∉ P ∧ y ∉ P)).card =
      (Finset.univ.filter (fun P : Finset U => x ∈ P ∧ y ∈ P)).card := by
    refine Finset.card_bij (fun P _ => Pᶜ) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hP ⊢
      exact hP
    · intro P₁ _ P₂ _ h
      exact compl_inj_iff.mp h
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      refine ⟨Qᶜ, ?_, compl_compl Q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      simpa using hQ
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcomp, ugly_duckling_shared hxy]
  have hle : 2 ≤ Fintype.card U := by
    have hsub : ({x, y} : Finset U) ⊆ Finset.univ := Finset.subset_univ _
    simpa [Finset.card_pair hxy] using Finset.card_le_card hsub
  have hpow : Fintype.card U - 1 = (Fintype.card U - 2) + 1 := by omega
  rw [hpow, pow_succ', two_mul]

/-- **Boolean-function form** of the Ugly Duckling Theorem: for any two distinct objects
`x ≠ y`, the number of Boolean predicates `f : U → Bool` with `f x = f y` is
`2 ^ (Fintype.card U - 1)`. -/
theorem ugly_duckling_agree_bool {U : Type*} [Fintype U] [DecidableEq U]
    {x y : U} (hxy : x ≠ y) :
    (Finset.univ.filter (fun f : U → Bool => f x = f y)).card =
      2 ^ (Fintype.card U - 1) := by
  rw [← ugly_duckling_agree hxy]
  refine Finset.card_bij (fun f _ => Finset.univ.filter fun u => f u = true) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rw [hf]
  · intro f₁ _ f₂ _ heq
    ext u
    have := Finset.ext_iff.mp heq u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    cases hf1 : f₁ u <;> cases hf2 : f₂ u <;> simp_all
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    refine ⟨fun u => decide (u ∈ P), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_decide]
      exact hP
    · ext u; simp

end UglyDuckling

end
