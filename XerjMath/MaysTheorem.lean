/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fintype

/-!
# May's Theorem

This file formalizes **May's theorem** (1952) in social choice theory: for a finite set of voters
casting votes in `{-1, 0, +1}` (represented by `SignType`), a social welfare function
`F : (V → SignType) → SignType` satisfies **anonymity**, **neutrality**, and
**positive responsiveness** if and only if `F` is the **simple majority rule**
`v ↦ intToVote (∑ i, voteToInt (v i))`.
-/

namespace MaysTheorem

public section

/-- Integer interpretation of a vote in `SignType` (`-1`, `0`, or `1`). -/
@[expose] public def voteToInt (s : SignType) : ℤ :=
  match s with
  | .neg => -1
  | .zero => 0
  | .pos => 1

@[simp]
lemma voteToInt_neg (s : SignType) : voteToInt (-s) = -voteToInt s := by
  cases s <;> rfl

@[simp]
lemma voteToInt_zero : voteToInt 0 = 0 := rfl

@[simp]
lemma voteToInt_pos : voteToInt 1 = 1 := rfl

@[simp]
lemma voteToInt_neg_one : voteToInt (-1) = -1 := rfl

/-- Sign of an integer as a `SignType`. -/
@[expose] public def intToVote (k : ℤ) : SignType :=
  if 0 < k then 1 else if k < 0 then -1 else 0

@[simp]
lemma intToVote_neg (k : ℤ) : intToVote (-k) = -intToVote k := by
  dsimp [intToVote]
  split_ifs with h1 h2 h3 h4 <;> try omega
  · rfl
  · rfl
  · rfl

/-- **Anonymity**: permuting the voters does not change the outcome. -/
@[expose] public def Anonymity {V : Type*} (F : (V → SignType) → SignType) : Prop :=
  ∀ (σ : Equiv.Perm V) (v : V → SignType), F (v ∘ σ) = F v

/-- **Neutrality**: reversing every vote reverses the outcome. -/
@[expose] public def Neutrality {V : Type*} (F : (V → SignType) → SignType) : Prop :=
  ∀ (v : V → SignType), F (-v) = -F v

/-- **Positive responsiveness**: if `u ≤ v` pointwise with `u ≠ v`, and the outcome at `u` is
nonnegative (`0` or `1`), then the outcome at `v` is `1`. -/
@[expose] public def PositiveResponsiveness {V : Type*} (F : (V → SignType) → SignType) : Prop :=
  ∀ (u v : V → SignType), (∀ i, voteToInt (u i) ≤ voteToInt (v i)) → u ≠ v →
    0 ≤ voteToInt (F u) → F v = 1

/-- **Simple majority rule**: returns `1` if the sum of votes is positive, `-1` if negative,
and `0` if tied. -/
@[expose] public def simpleMajority {V : Type*} [Fintype V] (v : V → SignType) : SignType :=
  intToVote (∑ i : V, voteToInt (v i))

private lemma neg_eq_self_iff (s : SignType) : -s = s ↔ s = 0 := by
  cases s <;> decide

private lemma sum_voteToInt_eq_card_sub {V : Type*} [Fintype V] [DecidableEq V]
    (v : V → SignType) :
    ∑ i : V, voteToInt (v i) =
      ((Finset.univ.filter (fun i => v i = 1)).card : ℤ) -
        ((Finset.univ.filter (fun i => v i = -1)).card : ℤ) := by
  have hpart : ∀ i : V, voteToInt (v i) =
      (if v i = 1 then (1 : ℤ) else 0) - (if v i = -1 then (1 : ℤ) else 0) := by
    intro i
    cases v i <;> decide
  have hcard : ∀ p : V → Prop, ∀ [DecidablePred p],
      ∑ i : V, (if p i then (1 : ℤ) else 0) = ((Finset.univ.filter p).card : ℤ) := by
    intro p _
    have hgen : ∀ s : Finset V,
        ∑ i ∈ s, (if p i then (1 : ℤ) else 0) = ((s.filter p).card : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.filter_insert]
        split_ifs with hp
        · rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
          omega
        · rw [ih, zero_add]
    exact hgen Finset.univ
  simp_rw [hpart, Finset.sum_sub_distrib, hcard]

private lemma eq_zero_of_balanced {V : Type*} [Fintype V] [DecidableEq V]
    (F : (V → SignType) → SignType) (hAnon : Anonymity F) (hNeut : Neutrality F)
    (v : V → SignType)
    (hbal : (Finset.univ.filter (fun i => v i = 1)).card =
      (Finset.univ.filter (fun i => v i = -1)).card) :
    F v = 0 := by
  let P := Finset.univ.filter (fun i => v i = 1)
  let M := Finset.univ.filter (fun i => v i = -1)
  have hcard : Fintype.card P = Fintype.card M := by
    simpa only [Fintype.card_coe] using hbal
  let e : P ≃ M := Fintype.equivOfCardEq hcard
  let f : V → V := fun i =>
    if hiP : i ∈ P then (e ⟨i, hiP⟩).1
    else if hiM : i ∈ M then (e.symm ⟨i, hiM⟩).1
    else i
  have hf_inv : Function.Involutive f := by
    intro i
    dsimp [f]
    by_cases hiP : i ∈ P
    · have hiM : (e ⟨i, hiP⟩).1 ∈ M := (e ⟨i, hiP⟩).2
      have hnotP : (e ⟨i, hiP⟩).1 ∉ P := by
        intro hP
        have h1 : v (e ⟨i, hiP⟩).1 = 1 := (Finset.mem_filter.mp hP).2
        have h2 : v (e ⟨i, hiP⟩).1 = -1 := (Finset.mem_filter.mp hiM).2
        rw [h1] at h2; cases h2
      simp [hiP, hiM, hnotP]
    · by_cases hiM : i ∈ M
      · have heP : (e.symm ⟨i, hiM⟩).1 ∈ P := (e.symm ⟨i, hiM⟩).2
        simp [hiP, hiM, heP]
      · simp [hiP, hiM]
  let σ : Equiv.Perm V :=
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv }
  have hcomp : v ∘ σ = -v := by
    ext i
    change v (f i) = -v i
    dsimp [f]
    by_cases hiP : i ∈ P
    · have hvi : v i = 1 := (Finset.mem_filter.mp hiP).2
      have hv_e : v (e ⟨i, hiP⟩).1 = -1 := (Finset.mem_filter.mp (e ⟨i, hiP⟩).2).2
      simp [hiP, hvi, hv_e]
    · by_cases hiM : i ∈ M
      · have hvi : v i = -1 := (Finset.mem_filter.mp hiM).2
        have hv_e : v (e.symm ⟨i, hiM⟩).1 = 1 := (Finset.mem_filter.mp (e.symm ⟨i, hiM⟩).2).2
        simp [hiP, hiM, hvi, hv_e]
      · have hvi0 : v i = 0 := by
          have h1 : v i ≠ 1 := fun h => hiP (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          have h2 : v i ≠ -1 := fun h => hiM (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          cases h : v i <;> simp_all
        simp [hiP, hiM, hvi0]
  have h1 : F (v ∘ σ) = F v := hAnon σ v
  rw [hcomp, hNeut] at h1
  exact (neg_eq_self_iff (F v)).mp h1

/-- **May's Theorem**: a social welfare function `F : (V → SignType) → SignType` on a finite
electorate satisfies anonymity, neutrality, and positive responsiveness if and only if `F` is the
simple majority rule. -/
public theorem mays_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (F : (V → SignType) → SignType) :
    (Anonymity F ∧ Neutrality F ∧ PositiveResponsiveness F) ↔ F = simpleMajority := by
  constructor
  · rintro ⟨hAnon, hNeut, hPos⟩
    ext v
    dsimp [simpleMajority]
    rw [sum_voteToInt_eq_card_sub]
    let P := Finset.univ.filter (fun i => v i = 1)
    let M := Finset.univ.filter (fun i => v i = -1)
    rcases lt_trichotomy P.card M.card with hlt | heq | hgt
    · obtain ⟨P', hP'_sub, hP'_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hlt)
      let M' := M \ P'
      let u : V → SignType := fun i => if i ∈ M' then 0 else -v i
      have h_bal_u : (Finset.univ.filter (fun i => u i = 1)).card =
          (Finset.univ.filter (fun i => u i = -1)).card := by
        have hP_u : Finset.univ.filter (fun i => u i = 1) = P' := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, M', Finset.mem_sdiff]
          by_cases hiM : i ∈ M <;> by_cases hiP' : i ∈ P'
          · simp [hiM, hiP', (Finset.mem_filter.mp hiM).2]
          · simp [hiM, hiP']
          · exact absurd (hP'_sub hiP') hiM
          · simp [hiM, hiP']
            intro h
            have hvi : v i = -1 := by
              cases h_v : v i <;> simp [h_v] at h ⊢
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩) hiM
        have hM_u : Finset.univ.filter (fun i => u i = -1) = P := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, M', Finset.mem_sdiff]
          by_cases hiM : i ∈ M
          · have hvi : v i = -1 := (Finset.mem_filter.mp hiM).2
            have hiP : i ∉ P := fun h => by
              have h1 := (Finset.mem_filter.mp h).2; rw [hvi] at h1; cases h1
            by_cases hiP' : i ∈ P'
            · simp [hiM, hiP', hiP, hvi]
            · simp [hiM, hiP', hiP]
          · have hnotM' : ¬ (i ∈ M ∧ i ∉ P') := fun h => hiM h.1
            simp only [hnotM', ↓reduceIte, P, Finset.mem_filter, Finset.mem_univ, true_and]
            cases v i <;> decide
        rw [hP_u, hM_u, hP'_card]
      have hFu : F u = 0 := eq_zero_of_balanced F hAnon hNeut u h_bal_u
      have hle : ∀ i, voteToInt (u i) ≤ voteToInt ((-v) i) := by
        intro i
        dsimp [u]
        split_ifs with hiM'
        · have hvi : v i = -1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiM').1).2
          simp [hvi]
        · exact le_refl _
      have hne : u ≠ -v := by
        have hne_sdiff : M'.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro h
          have := Finset.card_sdiff_add_card_inter M P'
          rw [Finset.inter_eq_right.mpr hP'_sub, show M \ P' = M' from rfl, h,
            Finset.card_empty, zero_add, hP'_card] at this
          omega
        obtain ⟨i, hi⟩ := hne_sdiff
        intro h
        have hi_eq := congrFun h i
        have hvi : v i = -1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        dsimp [u] at hi_eq
        simp only [hi, ↓reduceIte, hvi] at hi_eq
        cases hi_eq
      have hF_neg_v : F (-v) = 1 := hPos u (-v) hle hne (by simp [hFu])
      have hFv : F v = -1 := by
        have := hNeut v
        rw [hF_neg_v] at this
        cases h : F v <;> simp [h] at this ⊢
      have h_lt : (P.card : ℤ) - (M.card : ℤ) < 0 := sub_lt_zero.mpr (by exact_mod_cast hlt)
      have h_not : ¬ (0 : ℤ) < (P.card : ℤ) - (M.card : ℤ) := not_lt.mpr (le_of_lt h_lt)
      have h_ite : intToVote ((P.card : ℤ) - (M.card : ℤ)) = -1 := by
        simp only [intToVote, h_not, ↓reduceIte, h_lt]
      rw [hFv, h_ite]
    · have hFv : F v = 0 := eq_zero_of_balanced F hAnon hNeut v heq
      have h_eq : (P.card : ℤ) - (M.card : ℤ) = 0 := by rw [heq, sub_self]
      have h_ite : intToVote ((P.card : ℤ) - (M.card : ℤ)) = 0 := by
        simp only [intToVote, h_eq, lt_irrefl, ↓reduceIte]
      rw [hFv, h_ite]
    · obtain ⟨P', hP'_sub, hP'_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hgt)
      let u : V → SignType := fun i => if i ∈ P \ P' then 0 else v i
      have h_bal_u : (Finset.univ.filter (fun i => u i = 1)).card =
          (Finset.univ.filter (fun i => u i = -1)).card := by
        have hP_u : Finset.univ.filter (fun i => u i = 1) = P' := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, Finset.mem_sdiff]
          by_cases hiP : i ∈ P <;> by_cases hiP' : i ∈ P'
          · simp [hiP, hiP', (Finset.mem_filter.mp hiP).2]
          · simp [hiP, hiP']
          · exact absurd (hP'_sub hiP') hiP
          · simp [hiP, hiP']
            intro h
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hiP
        have hM_u : Finset.univ.filter (fun i => u i = -1) = M := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, Finset.mem_sdiff]
          by_cases hiP : i ∈ P
          · have hvi : v i = 1 := (Finset.mem_filter.mp hiP).2
            have hiM : i ∉ M := fun h => by
              have h1 := (Finset.mem_filter.mp h).2; rw [hvi] at h1; cases h1
            by_cases hiP' : i ∈ P'
            · simp [hiP, hiP', hiM, hvi]
            · simp [hiP, hiP', hiM]
          · have hnot : ¬ (i ∈ P ∧ i ∉ P') := fun h => hiP h.1
            simp only [hnot, ↓reduceIte, M, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hP_u, hM_u, hP'_card]
      have hFu : F u = 0 := eq_zero_of_balanced F hAnon hNeut u h_bal_u
      have hle : ∀ i, voteToInt (u i) ≤ voteToInt (v i) := by
        intro i
        dsimp [u]
        split_ifs with hi
        · have hvi : v i = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
          simp [hvi]
        · exact le_refl _
      have hne : u ≠ v := by
        have hne_sdiff : (P \ P').Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro h
          have := Finset.card_sdiff_add_card_inter P P'
          rw [Finset.inter_eq_right.mpr hP'_sub, h, Finset.card_empty, zero_add, hP'_card] at this
          omega
        obtain ⟨i, hi⟩ := hne_sdiff
        intro h
        have hi_eq := congrFun h i
        have hvi : v i = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        dsimp [u] at hi_eq
        simp only [hi, ↓reduceIte, hvi] at hi_eq
        cases hi_eq
      have hFv : F v = 1 := hPos u v hle hne (by simp [hFu])
      have h_pos : (0 : ℤ) < (P.card : ℤ) - (M.card : ℤ) := sub_pos.mpr (by exact_mod_cast hgt)
      have h_ite : intToVote ((P.card : ℤ) - (M.card : ℤ)) = 1 := by
        simp only [intToVote, h_pos, ↓reduceIte]
      rw [hFv, h_ite]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro σ v
      dsimp [simpleMajority]
      congr 1
      exact Equiv.sum_comp σ (fun i => voteToInt (v i))
    · intro v
      dsimp [simpleMajority]
      simp only [voteToInt_neg, Finset.sum_neg_distrib, intToVote_neg]
    · intro u v hle hne hu_nonneg
      dsimp [simpleMajority] at hu_nonneg ⊢
      have hlt_sum : ∑ i : V, voteToInt (u i) < ∑ i : V, voteToInt (v i) := by
        apply Finset.sum_lt_sum (fun i _ => hle i)
        by_contra hno
        push Not at hno
        apply hne
        ext i
        have hi : voteToInt (u i) = voteToInt (v i) :=
          le_antisymm (hle i) (hno i (Finset.mem_univ i))
        cases hu : u i <;> cases hv : v i <;> simp [hu, hv, voteToInt] at hi ⊢
      have hu_ge0 : 0 ≤ ∑ i : V, voteToInt (u i) := by
        dsimp [intToVote] at hu_nonneg
        split_ifs at hu_nonneg with h1 h2
        · exact le_of_lt h1
        · simp at hu_nonneg
        · omega
      have hv_pos : 0 < ∑ i : V, voteToInt (v i) := lt_of_le_of_lt hu_ge0 hlt_sum
      dsimp [intToVote]
      simp [hv_pos]

end

end MaysTheorem
