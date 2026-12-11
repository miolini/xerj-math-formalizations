/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The Bapat–Beg Theorem

This file formalizes the **Bapat–Beg theorem** (R. B. Bapat and M. I. Beg, *Order Statistics for
Nonidentically Distributed Variables and Permanents*, Sankhyā Ser. A 51(1):79–93, 1989;
Xerj Math `Q4857506`):

Given `n` independent (not necessarily identically distributed) real-valued random variables
`X₁, ..., Xₙ` on a probability space `(Ω, ℱ, μ)` with order statistics
`X₍₁₎ ≤ X₍₂₎ ≤ ... ≤ X₍ₙ₎` (`orderStat`), the joint cumulative distribution function of any
subset of order statistics is given explicitly as a sum of normalized **matrix permanents**.

## Main results

* `BapatBeg.permanent`: the permanent `∑ σ : Equiv.Perm (Fin n), ∏ i, M i (σ i)` of an `n × n`
  matrix over a commutative semiring.
* `BapatBeg.orderStat`: the `r`-th order statistic `x (Tuple.sort x r)` of an `n`-tuple
  `x : Fin n → ℝ`.
* `BapatBeg.orderStat_le_iff`: characterization `orderStat x r ≤ y ↔ r.val + 1 ≤ #{i | x i ≤ y}`.
* `BapatBeg.permanent_eq_factorial_mul_sum`: combinatorial permanent identity for block-column
  matrices over any `CommSemiring`.
* `BapatBeg.bapat_beg_bin_counts_ennreal` / `BapatBeg.bapat_beg_bin_counts`: exact permanent
  formula for the probability that independent random variables `X₁, ..., Xₙ` have prescribed
  counts `c j` in a measurable partition `I : Fin m → Set ℝ`.
* `BapatBeg.bapat_beg_joint_cdf`: the full Bapat–Beg theorem for the joint CDF
  `P(X₍r₁₎ ≤ y₁, ..., X₍rₖ₎ ≤ yₖ)` of order statistics at monotone thresholds `y₁ ≤ ... ≤ yₖ`.
* `BapatBeg.bapat_beg_single_cdf`: the Bapat–Beg permanent formula for a single order statistic
  `P(X₍r₎ ≤ x)` in terms of the marginal CDFs `Fᵢ(x) = P(Xᵢ ≤ x)`.
* `BapatBeg.bapat_beg_single_cdf_iid`: recovery of the classical binomial formula when the
  variables are identically distributed (`Fᵢ(x) = p`).
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace BapatBeg

public section

/-! ### Matrix permanent and order statistics -/

/-- The permanent of an `n × n` matrix `M` over a commutative semiring `R`:
`perm(M) = ∑_{σ ∈ Sₙ} ∏_{i} M i (σ i)`. -/
def permanent {n : ℕ} {R : Type*} [CommSemiring R] (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i)

/-- The `r`-th order statistic (0-indexed: `r = 0` is the minimum, `r = n - 1` is the maximum)
of an `n`-tuple `x : Fin n → ℝ`. -/
noncomputable def orderStat {n : ℕ} (x : Fin n → ℝ) (r : Fin n) : ℝ :=
  x (Tuple.sort x r)

/-- Fundamental counting characterization of the `r`-th order statistic:
`orderStat x r ≤ y` iff at least `r + 1` entries of `x` are `≤ y`. -/
theorem orderStat_le_iff {n : ℕ} (x : Fin n → ℝ) (r : Fin n) (y : ℝ) :
    orderStat x r ≤ y ↔ r.val + 1 ≤ (Finset.univ.filter (fun i : Fin n => x i ≤ y)).card := by
  have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
  constructor
  · intro hle
    let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val ≤ r.val)
    have hsub : S.image (Tuple.sort x) ⊆ Finset.univ.filter (fun i : Fin n => x i ≤ y) := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨k, hk, rfl⟩ := hi
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      exact le_trans (hmono (Fin.le_def.mpr hk.2)) hle
    have hcard_S : S.card = r.val + 1 := by
      have hbi : S = (Finset.range (r.val + 1)).attach.image
          (fun m => ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) r.isLt⟩) := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk
          exact ⟨k.val, Nat.lt_succ_of_le hk, Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact Nat.lt_succ_iff.mp hm
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    calc r.val + 1 = S.card := hcard_S.symm
      _ = (S.image (Tuple.sort x)).card :=
          (Finset.card_image_of_injective S (Tuple.sort x).injective).symm
      _ ≤ (Finset.univ.filter (fun i : Fin n => x i ≤ y)).card := Finset.card_le_card hsub
  · intro hcard
    by_contra hlt
    push Not at hlt
    let T : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < r.val)
    have hsub : (Finset.univ.filter (fun i : Fin n => x i ≤ y)).image (Tuple.sort x).symm ⊆ T := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      push Not at hge
      have h1 : orderStat x r ≤ x (Tuple.sort x ((Tuple.sort x).symm i)) :=
        hmono (Fin.le_def.mpr hge)
      rw [Equiv.apply_symm_apply] at h1
      linarith [hi.2]
    have hcard_T : T.card = r.val := by
      have hbi : T = (Finset.range r.val).attach.image
          (fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) r.isLt⟩) := by
        ext k
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk
          exact ⟨k.val, hk, Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact hm
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Tuple.sort x).symm.injective, hcard_T] at hle
    omega

/-! ### Combinatorial permanent identity for block-column matrices -/

private lemma card_fiber_perm_eq_prod_factorial {n m : ℕ}
    (colBin b : Fin n → Fin m) (c : Fin m → ℕ)
    (hcol : ∀ j : Fin m, (Finset.univ.filter (fun t : Fin n => colBin t = j)).card = c j)
    (hb : ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => b i = j)).card = c j) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => colBin ∘ σ = b)).card =
      ∏ j : Fin m, (c j).factorial := by
  let Fb (j : Fin m) := {i : Fin n // b i = j}
  let Fc (j : Fin m) := {t : Fin n // colBin t = j}
  let e : {σ : Equiv.Perm (Fin n) // colBin ∘ σ = b} ≃ ∀ j : Fin m, Fb j ≃ Fc j :=
    { toFun := fun ⟨σ, hσ⟩ j =>
        { toFun := fun ⟨i, hi⟩ => ⟨σ i, by rw [← hi]; exact congrFun hσ i⟩
          invFun := fun ⟨t, ht⟩ => ⟨σ.symm t, by
            have h1 := congrFun hσ (σ.symm t)
            simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
            exact h1.symm.trans ht⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
          right_inv := fun ⟨t, _⟩ => Subtype.ext (σ.apply_symm_apply t) }
      invFun := fun f =>
        ⟨{ toFun := fun i => (f (b i) ⟨i, rfl⟩).1
           invFun := fun t => ((f (colBin t)).symm ⟨t, rfl⟩).1
           left_inv := fun i => by
             have hfn : ∀ (j₁ j₂ : Fin m) (_ : j₁ = j₂) (x : Fc j₁) (y : Fc j₂),
                 x.1 = y.1 → ((f j₂).symm y).1 = ((f j₁).symm x).1 := by
               rintro j₁ _ rfl x y hxy
               exact congrArg (fun z => ((f j₁).symm z).1) (Subtype.ext hxy.symm)
             dsimp only
             rw [hfn (b i) _ (f (b i) ⟨i, rfl⟩).2.symm (f (b i) ⟨i, rfl⟩) ⟨_, rfl⟩ rfl,
               Equiv.symm_apply_apply]
           right_inv := fun t => by
             have hfn : ∀ (j₁ j₂ : Fin m) (_ : j₁ = j₂) (x : Fb j₁) (y : Fb j₂),
                 x.1 = y.1 → (f j₂ y).1 = (f j₁ x).1 := by
               rintro j₁ _ rfl x y hxy
               exact congrArg (fun z => (f j₁ z).1) (Subtype.ext hxy.symm)
             dsimp only
             rw [hfn (colBin t) _ ((f (colBin t)).symm ⟨t, rfl⟩).2.symm
               ((f (colBin t)).symm ⟨t, rfl⟩) ⟨_, rfl⟩ rfl, Equiv.apply_symm_apply] },
         by
           funext i
           exact (f (b i) ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        ext i
        rfl
      right_inv := fun f => by
        funext j
        ext ⟨i, hi⟩
        subst hi
        rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hFb : Fintype.card (Fb j) = c j := by
    rw [Fintype.card_subtype]; exact hb j
  have hFc : Fintype.card (Fc j) = c j := by
    rw [Fintype.card_subtype]; exact hcol j
  have heq : Fb j ≃ Fc j := Fintype.equivOfCardEq (hFb.trans hFc.symm)
  have hequiv : (Fb j ≃ Fc j) ≃ Equiv.Perm (Fb j) :=
    { toFun := fun g => g.trans heq.symm
      invFun := fun g => g.trans heq
      left_inv := fun g => by ext x; simp
      right_inv := fun g => by ext x; simp }
  rw [Fintype.card_congr hequiv, Fintype.card_perm, hFb]

/-- **Combinatorial permanent identity**:
For any column-bin assignment `colBin : Fin n → Fin m` with bin sizes `c j = #{t | colBin t = j}`
and any matrix entries `p : Fin n → Fin m → R` in a `CommSemiring R`,
`(∏ j, (c j)!) * ∑_{b : fiber sizes c} ∏_i p i (b i) = permanent (fun i t => p i (colBin t))`. -/
theorem permanent_eq_factorial_mul_sum {n m : ℕ} {R : Type*} [CommSemiring R]
    (colBin : Fin n → Fin m) (c : Fin m → ℕ)
    (hcol : ∀ j : Fin m, (Finset.univ.filter (fun t : Fin n => colBin t = j)).card = c j)
    (p : Fin n → Fin m → R) :
    (∏ j : Fin m, ((c j).factorial : R)) *
      (∑ b ∈ Finset.univ.filter (fun b : Fin n → Fin m =>
        ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => b i = j)).card = c j),
          ∏ i : Fin n, p i (b i)) =
      permanent (fun i t => p i (colBin t)) := by
  let S : Finset (Fin n → Fin m) :=
    Finset.univ.filter (fun b : Fin n → Fin m =>
      ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => b i = j)).card = c j)
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (colBin ∘ σ) ∈ S := by
    intro σ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    have himg : (Finset.univ.filter (fun i : Fin n => colBin (σ i) = j)).image σ =
        Finset.univ.filter (fun t : Fin n => colBin t = j) := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro ht; exact ⟨σ.symm t, by simpa using ht, σ.apply_symm_apply t⟩
    change (Finset.univ.filter (fun i : Fin n => colBin (σ i) = j)).card = c j
    rw [← Finset.card_image_of_injective _ σ.injective, himg, hcol j]
  unfold permanent
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => b i = j)).card = c j :=
    (Finset.mem_filter.mp hb).2
  have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => colBin ∘ σ = b),
      ∏ i : Fin n, p i (colBin (σ i)) =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => colBin ∘ σ = b)).card : R) *
        ∏ i : Fin n, p i (b i) := by
    have h1 : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => colBin ∘ σ = b),
        (∏ i : Fin n, p i (colBin (σ i))) = ∏ i : Fin n, p i (b i) := by
      intro σ hσ
      have hσ' : colBin ∘ σ = b := (Finset.mem_filter.mp hσ).2
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← congrFun hσ' i]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, card_fiber_perm_eq_prod_factorial colBin b c hcol hb', Nat.cast_prod]

/-! ### Canonical column assignment for prescribed bin counts -/

/-- Given bin counts `c : Fin m → ℕ` summing to `n`, assigns each column index `t : Fin n` to
the unique bin `j : Fin m` such that `∑_{u < j} c u ≤ t.val < ∑_{u ≤ j} c u`. -/
noncomputable def canonicalColBin {n m : ℕ} (c : Fin m → ℕ) (hsum : ∑ j : Fin m, c j = n)
    (t : Fin n) : Fin m := by
  classical
  have hex : ∃ j : Fin m, t.val < ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val ≤ j.val), c u := by
    by_cases hm : m = 0
    · subst hm; simp at hsum; have := t.isLt; omega
    · refine ⟨⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm) Nat.one_pos⟩, ?_⟩
      have hall : Finset.univ.filter (fun u : Fin m => u.val ≤ m - 1) = Finset.univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [hall, hsum]
      exact t.isLt
  let S := Finset.univ.filter (fun j : Fin m =>
    t.val < ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val ≤ j.val), c u)
  have hne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  exact S.min' hne

private lemma canonicalColBin_spec {n m : ℕ} (c : Fin m → ℕ) (hsum : ∑ j : Fin m, c j = n)
    (t : Fin n) (j : Fin m) :
    canonicalColBin c hsum t = j ↔
      (∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < j.val), c u) ≤ t.val ∧
      t.val < ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val ≤ j.val), c u := by
  classical
  let S := Finset.univ.filter (fun j : Fin m =>
    t.val < ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val ≤ j.val), c u)
  have hmono : ∀ j₁ j₂ : Fin m, j₁.val ≤ j₂.val →
      (∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val ≤ j₁.val), c u) ≤
      (∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val ≤ j₂.val), c u) := by
    intro j₁ j₂ hle
    exact Finset.sum_le_sum_of_subset fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      omega
  have hlt_eq : ∀ j : Fin m,
      (∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < j.val), c u) =
      if h : j.val = 0 then 0
      else ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val ≤ j.val - 1), c u := by
    intro j
    split_ifs with h0
    · have : Finset.univ.filter (fun u : Fin m => u.val < j.val) = ∅ := by
        ext u; simp [h0]
      rw [this, Finset.sum_empty]
    · congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hmin_mem : canonicalColBin c hsum t ∈ S := Finset.min'_mem S _
  have hmin_le : ∀ k ∈ S, canonicalColBin c hsum t ≤ k := fun k hk => Finset.min'_le S k hk
  constructor
  · rintro rfl
    refine ⟨?_, (Finset.mem_filter.mp hmin_mem).2⟩
    rw [hlt_eq]
    split_ifs with h0
    · exact Nat.zero_le _
    · let prev : Fin m := ⟨(canonicalColBin c hsum t).val - 1, by omega⟩
      by_contra hlt
      push Not at hlt
      have hprev_mem : prev ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hle := hmin_le prev hprev_mem
      have : (canonicalColBin c hsum t).val ≤ (canonicalColBin c hsum t).val - 1 := hle
      omega
  · rintro ⟨hge, hlt⟩
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hle : canonicalColBin c hsum t ≤ j := hmin_le j hj_mem
    apply le_antisymm hle
    by_contra hlt'
    push Not at hlt'
    have hval_lt : (canonicalColBin c hsum t).val < j.val := hlt'
    have hj_pos : j.val ≠ 0 := by omega
    have hprev_le : (canonicalColBin c hsum t).val ≤ j.val - 1 := by omega
    have hsum_le := hmono (canonicalColBin c hsum t) ⟨j.val - 1, by omega⟩ hprev_le
    dsimp only [Fin.val_mk] at hsum_le
    have hmin_lt : t.val < ∑ u ∈ Finset.univ.filter
        (fun u : Fin m => u.val ≤ (canonicalColBin c hsum t).val), c u :=
      (Finset.mem_filter.mp hmin_mem).2
    simp only [hlt_eq, hj_pos, ↓reduceDIte] at hge
    omega

/-- Each bin `j : Fin m` appears exactly `c j` times as a column label under `canonicalColBin`. -/
theorem canonicalColBin_card {n m : ℕ} (c : Fin m → ℕ) (hsum : ∑ j : Fin m, c j = n) (j : Fin m) :
    (Finset.univ.filter (fun t : Fin n => canonicalColBin c hsum t = j)).card = c j := by
  let a := ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < j.val), c u
  let b := ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val ≤ j.val), c u
  have hb_eq : b = a + c j := by
    have hsplit : Finset.univ.filter (fun u : Fin m => u.val ≤ j.val) =
        insert j (Finset.univ.filter (fun u : Fin m => u.val < j.val)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : j ∉ Finset.univ.filter (fun u : Fin m => u.val < j.val) := by simp
    dsimp only [a, b]
    rw [hsplit, Finset.sum_insert hnotmem, add_comm]
  have hb_le : b ≤ n := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hbi : Finset.univ.filter (fun t : Fin n => canonicalColBin c hsum t = j) =
      (Finset.Ico a b).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hb_le⟩) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalColBin_spec,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨t.val, ⟨h1, h2⟩, Fin.ext rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
  rw [hbi, Finset.card_image_of_injective]
  · simp [hb_eq]
  · intro x y hxy
    exact Subtype.ext (congrArg Fin.val hxy)

/-! ### Bapat–Beg bin-count theorem for independent random variables -/

open Classical in
/-- **Bapat–Beg bin-count theorem (`ENNReal` form)**:
Let `X : Fin n → Ω → ℝ` be independent measurable random variables under `μ`, let
`I : Fin m → Set ℝ` be a measurable partition of `ℝ`, and let `colBin : Fin n → Fin m` have
bin counts `c j = #{t | colBin t = j}`. Then
`(∏ j, (c j)!) * μ {ω | ∀ j, #{i | X i ω ∈ I j} = c j} = permanent (fun i t => μ {ω | X i ω ∈ I (colBin t)})`. -/
theorem bapat_beg_bin_counts_ennreal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hmeasX : ∀ i : Fin n, Measurable (X i))
    (I : Fin m → Set ℝ)
    (hmeasI : ∀ j : Fin m, MeasurableSet (I j))
    (hdisj : Pairwise (Function.onFun Disjoint I))
    (hcover : ⋃ j : Fin m, I j = Set.univ)
    (colBin : Fin n → Fin m) (c : Fin m → ℕ)
    (hcol : ∀ j : Fin m, (Finset.univ.filter (fun t : Fin n => colBin t = j)).card = c j) :
    (∏ j : Fin m, ((c j).factorial : ℝ≥0∞)) *
      μ {ω | ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => X i ω ∈ I j)).card = c j} =
      permanent (fun i t => μ {ω | X i ω ∈ I (colBin t)}) := by
  let S : Finset (Fin n → Fin m) :=
    Finset.univ.filter (fun b : Fin n → Fin m =>
      ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => b i = j)).card = c j)
  let A (b : Fin n → Fin m) : Set Ω := ⋂ i : Fin n, (X i) ⁻¹' (I (b i))
  have hmeasA : ∀ b : Fin n → Fin m, MeasurableSet (A b) := fun b =>
    MeasurableSet.iInter fun i => hmeasX i (hmeasI (b i))
  have hdisjA : Set.PairwiseDisjoint (S : Set (Fin n → Fin m)) A := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have hex : ∃ i : Fin n, b₁ i ≠ b₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hm1 : X i ω ∈ I (b₁ i) := Set.mem_iInter.mp h1 i
    have hm2 : X i ω ∈ I (b₂ i) := Set.mem_iInter.mp h2 i
    exact Set.disjoint_left.mp (hdisj hi) hm1 hm2
  have hunion : {ω | ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => X i ω ∈ I j)).card = c j} =
      ⋃ b ∈ S, A b := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and,
      A, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hω
      have hex : ∀ i : Fin n, ∃ j : Fin m, X i ω ∈ I j := by
        intro i
        have : X i ω ∈ ⋃ j : Fin m, I j := by rw [hcover]; trivial
        exact Set.mem_iUnion.mp this
      choose b hb using hex
      refine ⟨b, ?_, hb⟩
      intro j
      have hfilt : Finset.univ.filter (fun i : Fin n => b i = j) =
          Finset.univ.filter (fun i : Fin n => X i ω ∈ I j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro rfl; exact hb i
        · intro hi
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) (hb i) hi
      rw [hfilt]
      exact hω j
    · rintro ⟨b, hb_card, hb_mem⟩ j
      have hfilt : Finset.univ.filter (fun i : Fin n => X i ω ∈ I j) =
          Finset.univ.filter (fun i : Fin n => b i = j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) (hb_mem i) hi
        · rintro rfl; exact hb_mem i
      rw [hfilt]
      exact hb_card j
  have hmeas_union :
      μ {ω | ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => X i ω ∈ I j)).card = c j} =
        ∑ b ∈ S, μ (A b) := by
    rw [hunion, measure_biUnion_finset hdisjA (fun b _ => hmeasA b)]
  have hindep_A : ∀ b : Fin n → Fin m, μ (A b) = ∏ i : Fin n, μ {ω | X i ω ∈ I (b i)} := by
    intro b
    exact hindep.meas_iInter (fun i => ⟨I (b i), hmeasI (b i), rfl⟩)
  rw [hmeas_union]
  have hsum_eq : ∑ b ∈ S, μ (A b) = ∑ b ∈ S, ∏ i : Fin n, μ {ω | X i ω ∈ I (b i)} :=
    Finset.sum_congr rfl fun b _ => hindep_A b
  rw [hsum_eq]
  exact permanent_eq_factorial_mul_sum colBin c hcol (fun i j => μ {ω | X i ω ∈ I j})

open Classical in
/-- **Bapat–Beg bin-count theorem (real probability form)**:
On a probability space `(Ω, ℱ, μ)`, for independent measurable `X : Fin n → Ω → ℝ` and a
measurable partition `I : Fin m → Set ℝ`,
`P(∀ j, #{i | X i ∈ I j} = c j) = (∏ j, (c j)!)⁻¹ * permanent (fun i t => P(X i ∈ I (colBin t)))`. -/
theorem bapat_beg_bin_counts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {n m : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hmeasX : ∀ i : Fin n, Measurable (X i))
    (I : Fin m → Set ℝ)
    (hmeasI : ∀ j : Fin m, MeasurableSet (I j))
    (hdisj : Pairwise (Function.onFun Disjoint I))
    (hcover : ⋃ j : Fin m, I j = Set.univ)
    (colBin : Fin n → Fin m) (c : Fin m → ℕ)
    (hcol : ∀ j : Fin m, (Finset.univ.filter (fun t : Fin n => colBin t = j)).card = c j) :
    (μ {ω | ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => X i ω ∈ I j)).card = c j}).toReal =
      (∏ j : Fin m, ((c j).factorial : ℝ))⁻¹ *
        permanent (fun i t => (μ {ω | X i ω ∈ I (colBin t)}).toReal) := by
  have henn := bapat_beg_bin_counts_ennreal hindep hmeasX I hmeasI hdisj hcover colBin c hcol
  have htoReal := congrArg ENNReal.toReal henn
  have hfact_ne : (∏ j : Fin m, ((c j).factorial : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c j))
  have hlhs : ((∏ j : Fin m, ((c j).factorial : ℝ≥0∞)) *
      μ {ω | ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => X i ω ∈ I j)).card = c j}).toReal =
      (∏ j : Fin m, ((c j).factorial : ℝ)) *
        (μ {ω | ∀ j : Fin m, (Finset.univ.filter (fun i : Fin n => X i ω ∈ I j)).card = c j}).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
    congr 1
  have hrhs : (permanent (fun i t => μ {ω | X i ω ∈ I (colBin t)})).toReal =
      permanent (fun i t => (μ {ω | X i ω ∈ I (colBin t)}).toReal) := by
    unfold permanent
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [ENNReal.toReal_prod]
    · intro σ _
      exact ENNReal.prod_ne_top fun i _ => measure_ne_top μ _
  rw [hlhs, hrhs] at htoReal
  rw [← htoReal, inv_mul_cancel_left₀ hfact_ne]

/-! ### Threshold partition and Bapat–Beg joint CDF of order statistics -/

/-- The `(k + 1)` disjoint intervals determined by monotone thresholds `y : Fin k → ℝ`:
`I_j = {x | (∀ l < j, y l < x) ∧ (∀ l ≥ j, x ≤ y l)}`, representing
`(-∞, y₀], (y₀, y₁], ..., (y_{k-1}, +∞)`. -/
def thresholdInterval {k : ℕ} (y : Fin k → ℝ) (j : Fin (k + 1)) : Set ℝ :=
  {x : ℝ | (∀ l : Fin k, l.val < j.val → y l < x) ∧ (∀ l : Fin k, j.val ≤ l.val → x ≤ y l)}

private lemma thresholdInterval_measurable {k : ℕ} (y : Fin k → ℝ) (j : Fin (k + 1)) :
    MeasurableSet (thresholdInterval y j) := by
  have heq : thresholdInterval y j =
      (⋂ l : Fin k, if l.val < j.val then Set.Ioi (y l) else Set.univ) ∩
      (⋂ l : Fin k, if j.val ≤ l.val then Set.Iic (y l) else Set.univ) := by
    ext x
    simp only [thresholdInterval, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun l => by split_ifs with hl; exact h1 l hl; trivial,
             fun l => by split_ifs with hl; exact h2 l hl; trivial⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun l hl => by have := h1 l; simpa only [hl, ↓reduceIte, Set.mem_Ioi] using this,
             fun l hl => by have := h2 l; simpa only [hl, ↓reduceIte, Set.mem_Iic] using this⟩
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun l => ?_
    split_ifs
    · exact measurableSet_Ioi
    · exact MeasurableSet.univ
  · refine MeasurableSet.iInter fun l => ?_
    split_ifs
    · exact measurableSet_Iic
    · exact MeasurableSet.univ

private lemma thresholdInterval_pairwise_disjoint {k : ℕ} (y : Fin k → ℝ) :
    Pairwise (Function.onFun Disjoint (thresholdInterval y)) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x h1 h2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · let l : Fin k := ⟨j₁.val, by omega⟩
    have hle : x ≤ y l := h1.2 l (le_refl _)
    have hgt' : y l < x := h2.1 l hlt
    linarith
  · let l : Fin k := ⟨j₂.val, by omega⟩
    have hle : x ≤ y l := h2.2 l (le_refl _)
    have hgt' : y l < x := h1.1 l hgt
    linarith

private lemma thresholdInterval_iUnion {k : ℕ} {y : Fin k → ℝ} (hy : Monotone y) :
    ⋃ j : Fin (k + 1), thresholdInterval y j = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let c : ℕ := (Finset.univ.filter (fun l : Fin k => y l < x)).card
  have hc_lt : c < k + 1 := Nat.lt_succ_of_le (by
    calc c ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := Fintype.card_fin k)
  refine ⟨⟨c, hc_lt⟩, ?_, ?_⟩
  · intro l hl
    by_contra hge
    push Not at hge
    have hsub : Finset.univ.filter (fun m : Fin k => y m < x) ⊆
        Finset.univ.filter (fun m : Fin k => m.val < l.val) := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hml
      push Not at hml
      have : y l ≤ y m := hy (Fin.le_def.mpr hml)
      linarith [hm.2]
    have hcard_lt : (Finset.univ.filter (fun m : Fin k => m.val < l.val)).card = l.val := by
      have hbi : Finset.univ.filter (fun m : Fin k => m.val < l.val) =
          (Finset.range l.val).attach.image
            (fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) l.isLt⟩) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hm => ⟨m.val, hm, Fin.ext rfl⟩, fun ⟨a, ha, h⟩ => h ▸ ha⟩
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h))]
      simp
    have hle := Finset.card_le_card hsub
    rw [hcard_lt] at hle
    exact not_lt_of_ge hle hl
  · intro l hl
    by_contra hlt
    push Not at hlt
    have hsub : Finset.univ.filter (fun m : Fin k => m.val ≤ l.val) ⊆
        Finset.univ.filter (fun m : Fin k => y m < x) := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      exact lt_of_le_of_lt (hy (Fin.le_def.mpr hm.2)) hlt
    have hcard_le : (Finset.univ.filter (fun m : Fin k => m.val ≤ l.val)).card = l.val + 1 := by
      have hbi : Finset.univ.filter (fun m : Fin k => m.val ≤ l.val) =
          (Finset.range (l.val + 1)).attach.image
            (fun m => ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) l.isLt⟩) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hm => ⟨m.val, Nat.lt_succ_of_le hm, Fin.ext rfl⟩,
               fun ⟨a, ha, h⟩ => h ▸ Nat.lt_succ_iff.mp ha⟩
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h))]
      simp
    have hle := Finset.card_le_card hsub
    rw [hcard_le] at hle
    change c ≤ l.val at hl
    dsimp only [c] at hl
    omega

/-- The finite set of valid bin-count vectors `c : Fin (k + 1) → ℕ` summing to `n` such that
at least `r l + 1` variables fall in bins `0, ..., l` for every `l : Fin k`. -/
def validCounts (n : ℕ) {k : ℕ} (r : Fin k → Fin n) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range (n + 1))).filter (fun c =>
    (∑ j : Fin (k + 1), c j = n) ∧
    (∀ l : Fin k, (r l).val + 1 ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val ≤ l.val), c j))

/-- Every bin-count vector in `validCounts n r` sums to `n`. -/
theorem sum_of_mem_validCounts {n k : ℕ} {r : Fin k → Fin n} {c : Fin (k + 1) → ℕ}
    (hc : c ∈ validCounts n r) : ∑ j : Fin (k + 1), c j = n :=
  (Finset.mem_filter.mp hc).2.1

/-- **Bapat–Beg theorem (full joint CDF of order statistics)**:
For `n` independent measurable real random variables `X : Fin n → Ω → ℝ` on a probability space
`(Ω, ℱ, μ)`, monotone thresholds `y : Fin k → ℝ`, and order-statistic indices `r : Fin k → Fin n`,
```
P(∀ l, X₍r l₎ ≤ y l) = ∑_{c ∈ validCounts n r} (∏_j (c j)!)⁻¹ * permanent M_c
```
where `M_c` is the `n × n` matrix whose `j`-th block of `c j` columns contains the interval
probabilities `P(Xᵢ ∈ thresholdInterval y j)`. -/
theorem bapat_beg_joint_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {n k : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hmeasX : ∀ i : Fin n, Measurable (X i))
    {y : Fin k → ℝ} (hy : Monotone y)
    (r : Fin k → Fin n) :
    (μ {ω | ∀ l : Fin k, orderStat (fun i => X i ω) (r l) ≤ y l}).toReal =
      ∑ c ∈ (validCounts n r).attach,
        (∏ j : Fin (k + 1), ((c.1 j).factorial : ℝ))⁻¹ *
          permanent (fun i t =>
            (μ {ω | X i ω ∈ thresholdInterval y
              (canonicalColBin c.1 (sum_of_mem_validCounts c.2) t)}).toReal) := by
  classical
  let E_c (c : Fin (k + 1) → ℕ) : Set Ω :=
    {ω | ∀ j : Fin (k + 1),
      (Finset.univ.filter (fun i : Fin n => X i ω ∈ thresholdInterval y j)).card = c j}
  have hmeas_Ec : ∀ c : Fin (k + 1) → ℕ, MeasurableSet (E_c c) := by
    intro c
    have heq : E_c c = ⋂ j : Fin (k + 1), ⋃ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun s => s.card = c j),
        (⋂ i ∈ s, (X i) ⁻¹' (thresholdInterval y j)) ∩
        (⋂ i ∈ sᶜ, (X i) ⁻¹' (thresholdInterval y j)ᶜ) := by
      ext ω
      simp only [E_c, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_compl,
        Set.mem_compl_iff]
      refine forall_congr' fun j => ?_
      constructor
      · intro hcard
        refine ⟨Finset.univ.filter (fun i : Fin n => X i ω ∈ thresholdInterval y j), hcard, ?_, ?_⟩
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i hi; simpa [Finset.mem_filter] using hi
      · rintro ⟨s, hscard, h1, h2⟩
        have hs : Finset.univ.filter (fun i : Fin n => X i ω ∈ thresholdInterval y j) = s := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hi => by by_contra hni; exact h2 i hni hi, h1 i⟩
        rw [hs, hscard]
    rw [heq]
    refine MeasurableSet.iInter fun j => MeasurableSet.biUnion (Set.to_countable _) fun s _ => ?_
    refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
        hmeasX i (thresholdInterval_measurable y j)
    · exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
        hmeasX i (thresholdInterval_measurable y j).compl
  have hdisj_Ec : Set.PairwiseDisjoint (validCounts n r : Set (Fin (k + 1) → ℕ)) E_c := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (funext fun j => (h1 j).symm.trans (h2 j))
  have hcount_le : ∀ (ω : Ω) (l : Fin k),
      (Finset.univ.filter (fun i : Fin n => X i ω ≤ y l)).card =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val ≤ l.val),
          (Finset.univ.filter (fun i : Fin n => X i ω ∈ thresholdInterval y j)).card := by
    intro ω l
    have hbi : Finset.univ.filter (fun i : Fin n => X i ω ≤ y l) =
        (Finset.univ.filter (fun j : Fin (k + 1) => j.val ≤ l.val)).biUnion
          (fun j => Finset.univ.filter (fun i : Fin n => X i ω ∈ thresholdInterval y j)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hi
        have hmem : X i ω ∈ ⋃ j : Fin (k + 1), thresholdInterval y j := by
          rw [thresholdInterval_iUnion hy]; trivial
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
        refine ⟨j, ?_, hj⟩
        by_contra hgt
        push Not at hgt
        have : y l < X i ω := hj.1 l (by omega)
        linarith
      · rintro ⟨j, hjl, hj⟩
        exact hj.2 l hjl
    rw [hbi, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact Set.disjoint_left.mp (thresholdInterval_pairwise_disjoint y hne) h1.2 h2.2
  have htotal : ∀ ω : Ω,
      ∑ j : Fin (k + 1),
        (Finset.univ.filter (fun i : Fin n => X i ω ∈ thresholdInterval y j)).card = n := by
    intro ω
    have hbi : (Finset.univ : Finset (Fin n)) =
        Finset.univ.biUnion
          (fun j : Fin (k + 1) => Finset.univ.filter (fun i : Fin n => X i ω ∈ thresholdInterval y j)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      have hmem : X i ω ∈ ⋃ j : Fin (k + 1), thresholdInterval y j := by
        rw [thresholdInterval_iUnion hy]; trivial
      exact Set.mem_iUnion.mp hmem
    have hcard := congrArg Finset.card hbi
    rw [Finset.card_fin, Finset.card_biUnion] at hcard
    · exact hcard.symm
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact Set.disjoint_left.mp (thresholdInterval_pairwise_disjoint y hne) h1.2 h2.2
  have hunion : {ω | ∀ l : Fin k, orderStat (fun i => X i ω) (r l) ≤ y l} =
      ⋃ c ∈ validCounts n r, E_c c := by
    ext ω
    simp only [Set.mem_ofPred_eq, orderStat_le_iff, Set.mem_iUnion, E_c]
    constructor
    · intro hω
      let c : Fin (k + 1) → ℕ :=
        fun j => (Finset.univ.filter (fun i : Fin n => X i ω ∈ thresholdInterval y j)).card
      refine ⟨c, ?_, fun _ => rfl⟩
      rw [validCounts, Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        calc c j ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n)), htotal ω, fun l => ?_⟩
      rw [← hcount_le ω l]
      exact hω l
    · rintro ⟨c, hc, hω⟩ l
      rw [hcount_le ω l]
      have hc' := (Finset.mem_filter.mp hc).2.2 l
      simpa only [hω] using hc'
  rw [hunion, measure_biUnion_finset hdisj_Ec (fun c _ => hmeas_Ec c)]
  rw [ENNReal.toReal_sum (fun c _ => measure_ne_top μ _)]
  rw [← Finset.sum_attach (validCounts n r)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsum_c : ∑ j : Fin (k + 1), c.1 j = n := (Finset.mem_filter.mp c.2).2.1
  exact bapat_beg_bin_counts hindep hmeasX (thresholdInterval y)
    (thresholdInterval_measurable y) (thresholdInterval_pairwise_disjoint y)
    (thresholdInterval_iUnion hy) (canonicalColBin c.1 hsum_c) c.1
    (canonicalColBin_card c.1 hsum_c)

/-! ### Single order statistic CDF and i.i.d. binomial specialization -/

/-- **Bapat–Beg theorem for a single order statistic**:
For `n` independent measurable real random variables `X : Fin n → Ω → ℝ` on a probability space
`(Ω, ℱ, μ)` with marginal CDFs `F i = P(Xᵢ ≤ x)`, the CDF of the `r`-th order statistic is
```
P(X₍r₎ ≤ x) = ∑_{m = r + 1}^{n} (m! * (n - m)!)⁻¹ * permanent M_m
```
where `M_m` has `m` columns equal to `F i` and `n - m` columns equal to `1 - F i`. -/
theorem bapat_beg_single_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hmeasX : ∀ i : Fin n, Measurable (X i))
    (r : Fin n) (x : ℝ) :
    (μ {ω | orderStat (fun i => X i ω) r ≤ x}).toReal =
      ∑ m ∈ Finset.Icc (r.val + 1) n,
        (((m.factorial * (n - m).factorial : ℕ) : ℝ))⁻¹ *
          permanent (fun i (t : Fin n) =>
            if t.val < m then (μ {ω | X i ω ≤ x}).toReal
            else 1 - (μ {ω | X i ω ≤ x}).toReal) := by
  classical
  let I : Fin 2 → Set ℝ := fun j => if j = 0 then Set.Iic x else Set.Ioi x
  have hmeasI : ∀ j : Fin 2, MeasurableSet (I j) := fun j => by
    dsimp only [I]; split_ifs; exact measurableSet_Iic; exact measurableSet_Ioi
  have hdisjI : Pairwise (Function.onFun Disjoint I) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro a h1 h2
    fin_cases j₁ <;> fin_cases j₂
    · exact hne rfl
    · simp only [I] at h1 h2; linarith [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2]
    · simp only [I] at h1 h2; linarith [Set.mem_Iic.mp h2, Set.mem_Ioi.mp h1]
    · exact hne rfl
  have hcoverI : ⋃ j : Fin 2, I j = Set.univ := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_or_gt a x with h | h
    · exact ⟨0, by simpa [I] using h⟩
    · exact ⟨1, by simpa [I] using h⟩
  let E_m (m : ℕ) : Set Ω :=
    {ω | (Finset.univ.filter (fun i : Fin n => X i ω ≤ x)).card = m}
  have hmeas_Em : ∀ m : ℕ, MeasurableSet (E_m m) := by
    intro m
    have heq : E_m m = ⋃ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = m),
        (⋂ i ∈ s, (X i) ⁻¹' Set.Iic x) ∩ (⋂ i ∈ sᶜ, (X i) ⁻¹' (Set.Iic x)ᶜ) := by
      ext ω
      simp only [E_m, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
        Finset.mem_compl, Set.mem_compl_iff]
      constructor
      · intro hcard
        refine ⟨Finset.univ.filter (fun i : Fin n => X i ω ≤ x), hcard,
          fun i hi => (Finset.mem_filter.mp hi).2,
          fun i hi => by simpa [Finset.mem_filter] using hi⟩
      · rintro ⟨s, hscard, h1, h2⟩
        have hs : Finset.univ.filter (fun i : Fin n => X i ω ≤ x) = s := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hi => by by_contra hni; exact h2 i hni hi, h1 i⟩
        rw [hs, hscard]
    rw [heq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun s _ => MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.biInter (Set.to_countable _) fun i _ => hmeasX i measurableSet_Iic
    · exact MeasurableSet.biInter (Set.to_countable _) fun i _ => hmeasX i measurableSet_Iic.compl
  have hdisj_Em : Set.PairwiseDisjoint (Finset.Icc (r.val + 1) n : Set ℕ) E_m := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hunion : {ω | orderStat (fun i => X i ω) r ≤ x} =
      ⋃ m ∈ Finset.Icc (r.val + 1) n, E_m m := by
    ext ω
    simp only [Set.mem_ofPred_eq, orderStat_le_iff, Set.mem_iUnion, Finset.mem_Icc, E_m]
    constructor
    · intro hle
      refine ⟨(Finset.univ.filter (fun i : Fin n => X i ω ≤ x)).card, ⟨hle, ?_⟩, rfl⟩
      calc (Finset.univ.filter (fun i : Fin n => X i ω ≤ x)).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Fintype.card_fin n
    · rintro ⟨m, ⟨hle, _⟩, rfl⟩; exact hle
  rw [hunion, measure_biUnion_finset hdisj_Em (fun m _ => hmeas_Em m)]
  rw [ENNReal.toReal_sum (fun m _ => measure_ne_top μ _)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
  let c : Fin 2 → ℕ := fun j => if j = 0 then m else n - m
  let colBin : Fin n → Fin 2 := fun t => if t.val < m then 0 else 1
  have hcol : ∀ j : Fin 2, (Finset.univ.filter (fun t : Fin n => colBin t = j)).card = c j := by
    intro j
    fin_cases j
    · dsimp only [c, colBin]
      have hbi : Finset.univ.filter (fun t : Fin n => (if t.val < m then (0 : Fin 2) else 1) = 0) =
          (Finset.range m).attach.image
            (fun a => ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) hmn⟩) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro ht
          have hlt : t.val < m := by by_contra hge; simp [hge] at ht
          exact ⟨t.val, hlt, Fin.ext rfl⟩
        · rintro ⟨a, ha, rfl⟩; simp [ha]
      change (Finset.univ.filter (fun t : Fin n => (if t.val < m then (0 : Fin 2) else 1) = 0)).card = m
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h))]
      simp
    · dsimp only [c, colBin]
      have hbi : Finset.univ.filter (fun t : Fin n => (if t.val < m then (0 : Fin 2) else 1) = 1) =
          (Finset.Ico m n).attach.image
            (fun a => ⟨a.1, (Finset.mem_Ico.mp a.2).2⟩) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        constructor
        · intro ht
          have hge : m ≤ t.val := by by_contra hlt; push Not at hlt; simp [hlt] at ht
          exact ⟨t.val, ⟨hge, t.isLt⟩, Fin.ext rfl⟩
        · rintro ⟨a, ⟨hge, _⟩, rfl⟩
          have hnot : ¬ a < m := not_lt_of_ge hge
          simp [hnot]
      change (Finset.univ.filter (fun t : Fin n => (if t.val < m then (0 : Fin 2) else 1) = 1)).card = n - m
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h))]
      simp
  have hEm_eq : E_m m =
      {ω | ∀ j : Fin 2, (Finset.univ.filter (fun i : Fin n => X i ω ∈ I j)).card = c j} := by
    ext ω
    simp only [E_m, Set.mem_ofPred_eq]
    constructor
    · intro hcard j
      fin_cases j
      · simpa [I, c] using hcard
      · dsimp only [I, c]
        change (Finset.univ.filter (fun i : Fin n => x < X i ω)).card = n - m
        have hcomp : Finset.univ.filter (fun i : Fin n => x < X i ω) =
            (Finset.univ.filter (fun i : Fin n => X i ω ≤ x))ᶜ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_le]
        rw [hcomp, Finset.card_compl, Fintype.card_fin, hcard]
    · intro hall
      simpa [I, c] using hall 0
  rw [hEm_eq, bapat_beg_bin_counts hindep hmeasX I hmeasI hdisjI hcoverI colBin c hcol]
  have hprod_fact : (∏ j : Fin 2, ((c j).factorial : ℝ)) =
      ((m.factorial * (n - m).factorial : ℕ) : ℝ) := by
    rw [Fin.prod_univ_two]
    simp [c]
  rw [hprod_fact]
  congr 1
  unfold permanent
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
  dsimp only [colBin, I]
  by_cases hlt : (σ i).val < m
  · simp only [hlt, ↓reduceIte, Set.mem_Iic]
  · simp only [hlt, ↓reduceIte, one_ne_zero, Set.mem_Ioi]
    have hcompl : {ω | x < X i ω} = ({ω | X i ω ≤ x})ᶜ := by
      ext ω; simp [not_le]
    have hmeas_le : MeasurableSet {ω | X i ω ≤ x} := hmeasX i measurableSet_Iic
    rw [hcompl, prob_compl_eq_one_sub hmeas_le]
    rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- **i.i.d. specialization of the Bapat–Beg theorem**:
When all `n` independent variables share the same marginal CDF value `P(Xᵢ ≤ x) = p`,
`bapat_beg_single_cdf` reduces to the classical binomial sum
`P(X₍r₎ ≤ x) = ∑_{m = r + 1}^{n} (n.choose m) * p^m * (1 - p)^(n - m)`. -/
theorem bapat_beg_single_cdf_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hmeasX : ∀ i : Fin n, Measurable (X i))
    (r : Fin n) (x : ℝ) (p : ℝ)
    (hiid : ∀ i : Fin n, (μ {ω | X i ω ≤ x}).toReal = p) :
    (μ {ω | orderStat (fun i => X i ω) r ≤ x}).toReal =
      ∑ m ∈ Finset.Icc (r.val + 1) n, (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) := by
  rw [bapat_beg_single_cdf hindep hmeasX r x]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
  have hperm : permanent (fun i (t : Fin n) =>
      if t.val < m then (μ {ω | X i ω ≤ x}).toReal else 1 - (μ {ω | X i ω ≤ x}).toReal) =
      (n.factorial : ℝ) * p ^ m * (1 - p) ^ (n - m) := by
    unfold permanent
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, if (σ i).val < m then (μ {ω | X i ω ≤ x}).toReal
          else 1 - (μ {ω | X i ω ≤ x}).toReal) = p ^ m * (1 - p) ^ (n - m) := by
      intro σ
      have h1 : (∏ i : Fin n, if (σ i).val < m then (μ {ω | X i ω ≤ x}).toReal
          else 1 - (μ {ω | X i ω ≤ x}).toReal) =
          ∏ t : Fin n, if t.val < m then p else 1 - p := by
        calc _ = ∏ i : Fin n, if (σ i).val < m then p else 1 - p :=
                Finset.prod_congr rfl fun i _ => by simp [hiid i]
          _ = ∏ t : Fin n, if t.val < m then p else 1 - p :=
                Equiv.prod_comp σ (fun t : Fin n => if t.val < m then p else 1 - p)
      rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard_lt : (Finset.univ.filter (fun t : Fin n => t.val < m)).card = m := by
        have hbi : Finset.univ.filter (fun t : Fin n => t.val < m) =
            (Finset.range m).attach.image
              (fun a => ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) hmn⟩) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          exact ⟨fun ht => ⟨t.val, ht, Fin.ext rfl⟩, fun ⟨a, ha, h⟩ => h ▸ ha⟩
        rw [hbi, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h))]
        simp
      have hcard_ge : (Finset.univ.filter (fun t : Fin n => ¬ t.val < m)).card = n - m := by
        have hcomp : Finset.univ.filter (fun t : Fin n => ¬ t.val < m) =
            (Finset.univ.filter (fun t : Fin n => t.val < m))ᶜ := by
          ext t; simp
        rw [hcomp, Finset.card_compl, Fintype.card_fin, hcard_lt]
      rw [hcard_lt, hcard_ge]
    rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [hperm]
  have hden_ne : ((m.factorial * (n - m).factorial : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero (n - m)))
  have hchoose : (n.choose m : ℝ) * ((m.factorial * (n - m).factorial : ℕ) : ℝ) = (n.factorial : ℝ) := by
    have hnat : n.choose m * (m.factorial * (n - m).factorial) = n.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hmn
    exact_mod_cast hnat
  field_simp [hden_ne]
  rw [← hchoose]
  ring

end

end BapatBeg
