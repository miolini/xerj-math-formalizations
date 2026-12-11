/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.NumberTheory.Padics.MahlerBasis

/-!
# Strassmann's Theorem

This file formalizes **Strassmann's theorem** (Xerj Math `Q7621715`, MSC 11S80):
let `p` be a prime and let `f(x) = ∑' n, a n * x ^ n` be a non-zero power series
over `ℚ_[p]` whose coefficients satisfy `Tendsto a atTop (𝓝 0)` (so `f` converges
on `ℤ_[p]`). Let `N` be the largest index maximizing `‖a n‖`. Then `f` has at
most `N` zeros in `ℤ_[p]` (the closed unit ball `{x : ℚ_[p] | ‖x‖ ≤ 1}`).

## Main results

- `Strassmann.exists_maxNormIndex`: existence of the largest index `N` maximizing `‖a n‖`.
- `Strassmann.strassmann_finset`: any `Finset ℤ_[p]` of zeros of `f` has cardinality `≤ N`.
- `Strassmann.strassmann_theorem`: `{x : ℤ_[p] | ∑' n, a n * (x : ℚ_[p]) ^ n = 0}` is finite
  with `Set.ncard ≤ N`.
- `Strassmann.strassmann_closedBall`: version on `{x : ℚ_[p] | ‖x‖ ≤ 1}`.
- `Strassmann.strassmann_padicInt`: version for `a : ℕ → ℤ_[p]`.
-/

open Filter Set
open scoped Topology

namespace Strassmann

/-! ### Auxiliary lemmas -/

private lemma summable_of_tendsto_zero {p : ℕ} [Fact p.Prime]
    {c : ℕ → ℚ_[p]} (hc : Tendsto c atTop (𝓝 0)) :
    Summable c := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rwa [Nat.cofinite_eq_atTop]

private lemma summable_padic_series {p : ℕ} [Fact p.Prime]
    {a : ℕ → ℚ_[p]} (ha : Tendsto a atTop (𝓝 0)) (x : ℤ_[p]) :
    Summable (fun n => a n * (x : ℚ_[p]) ^ n) := by
  apply summable_of_tendsto_zero
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ‖a n‖ < ε := by simpa [Real.dist_eq] using hN n hn
  have h2 : ‖(x : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one x
  rw [dist_zero_right, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h2)) h1

private lemma norm_add_eq_max_of_lt_padic {p : ℕ} [Fact p.Prime]
    {u v : ℚ_[p]} (h : ‖v‖ < ‖u‖) :
    ‖u + v‖ = ‖u‖ := by
  have hle : ‖u + v‖ ≤ ‖u‖ :=
    (IsUltrametricDist.norm_add_le_max u v).trans (max_le le_rfl h.le)
  have hge : ‖u‖ ≤ ‖u + v‖ := by
    by_contra hlt
    push Not at hlt
    have h1 : ‖u‖ = ‖(u + v) + (-v)‖ := by simp
    have h2 : ‖(u + v) + (-v)‖ ≤ max ‖u + v‖ ‖-v‖ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_neg] at h2
    linarith [max_lt hlt h, h1 ▸ h2]
  exact le_antisymm hle hge

private lemma norm_tsum_lt_of_forall_lt {p : ℕ} [Fact p.Prime]
    {c : ℕ → ℚ_[p]} (hc_tend : Tendsto c atTop (𝓝 0))
    {M : ℝ} (hM : 0 < M) (hc_lt : ∀ n, ‖c n‖ < M) :
    ‖∑' n, c n‖ < M := by
  have hc_sum : Summable c := summable_of_tendsto_zero hc_tend
  rw [Metric.tendsto_atTop] at hc_tend
  obtain ⟨K, hK⟩ := hc_tend (M / 2) (half_pos hM)
  let K' := max K 1
  let B : ℝ := max (M / 2) ((Finset.range K').sup'
    ⟨0, Finset.mem_range.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))⟩ (fun n => ‖c n‖))
  have hB_lt : B < M :=
    max_lt (half_lt_self hM) ((Finset.sup'_lt_iff _).mpr fun n _ => hc_lt n)
  have hle : ∀ n, ‖c n‖ ≤ B := by
    intro n
    by_cases hn : n < K'
    · exact le_trans (Finset.le_sup' (fun k => ‖c k‖) (Finset.mem_range.mpr hn)) (le_max_right _ _)
    · have h1 := hK n (le_trans (le_max_left _ _) (le_of_not_gt hn))
      rw [dist_zero_right] at h1
      exact le_trans h1.le (le_max_left _ _)
  exact lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le hle) hB_lt

/-! ### Public theorems -/

public section

/-- For any non-zero sequence `a : ℕ → ℚ_[p]` tending to `0`, there exists a largest index `N`
maximizing `‖a n‖`. -/
theorem exists_maxNormIndex {p : ℕ} [Fact p.Prime]
    {a : ℕ → ℚ_[p]} (ha_tend : Tendsto a atTop (𝓝 0)) (ha_ne : a ≠ 0) :
    ∃ N : ℕ, 0 < ‖a N‖ ∧ (∀ n : ℕ, ‖a n‖ ≤ ‖a N‖) ∧ (∀ n : ℕ, N < n → ‖a n‖ < ‖a N‖) := by
  have hex : ∃ n₀ : ℕ, a n₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ha_ne (funext h)
  obtain ⟨n₀, hn₀⟩ := hex
  have hpos₀ : 0 < ‖a n₀‖ := norm_pos_iff.mpr hn₀
  rw [Metric.tendsto_atTop] at ha_tend
  obtain ⟨K, hK⟩ := ha_tend ‖a n₀‖ hpos₀
  let K' := max K (n₀ + 1)
  have hK'_ne : (Finset.range K').Nonempty := ⟨0, Finset.mem_range.mpr (by positivity)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range K') (fun n => ‖a n‖) hK'_ne
  have hm_pos : 0 < ‖a m‖ := by
    have hn₀_mem : n₀ ∈ Finset.range K' := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_right _ _))
    exact lt_of_lt_of_le hpos₀ (hm_max n₀ hn₀_mem)
  have hall_le : ∀ n : ℕ, ‖a n‖ ≤ ‖a m‖ := by
    intro n
    by_cases hn : n < K'
    · exact hm_max n (Finset.mem_range.mpr hn)
    · have h1 := hK n (le_trans (le_max_left _ _) (le_of_not_gt hn))
      rw [dist_zero_right] at h1
      exact le_trans h1.le (le_trans (hm_max n₀ (Finset.mem_range.mpr
        (lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_right _ _)))) le_rfl)
  let T : Finset ℕ := (Finset.range K').filter (fun n => ‖a n‖ = ‖a m‖)
  have hT_ne : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm_mem, rfl⟩⟩
  let N : ℕ := T.max' hT_ne
  have hN_mem : N ∈ T := Finset.max'_mem T hT_ne
  have hN_eq : ‖a N‖ = ‖a m‖ := (Finset.mem_filter.mp hN_mem).2
  refine ⟨N, hN_eq ▸ hm_pos, fun n => hN_eq ▸ hall_le n, fun n hn => ?_⟩
  by_contra hge
  push Not at hge
  have heq : ‖a n‖ = ‖a m‖ := le_antisymm (hall_le n) (hN_eq ▸ hge)
  by_cases hnK : n < K'
  · have hnT : n ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnK, heq⟩
    have hle := Finset.le_max' T n hnT
    omega
  · have h1 := hK n (le_trans (le_max_left _ _) (le_of_not_gt hnK))
    rw [dist_zero_right] at h1
    have h2 : ‖a n₀‖ ≤ ‖a m‖ := hm_max n₀ (Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_right _ _)))
    linarith

/-- **Strassmann's theorem (Finset form)**:
if `a : ℕ → ℚ_[p]` tends to `0` and `N` is the largest index maximizing `‖a n‖`,
then any `Finset ℤ_[p]` of zeros of `f(x) = ∑' n, a n * (x : ℚ_[p]) ^ n` has cardinality `≤ N`. -/
theorem strassmann_finset {p : ℕ} [Fact p.Prime] :
    ∀ (N : ℕ) (a : ℕ → ℚ_[p]),
      Tendsto a atTop (𝓝 0) →
      0 < ‖a N‖ →
      (∀ n : ℕ, ‖a n‖ ≤ ‖a N‖) →
      (∀ n : ℕ, N < n → ‖a n‖ < ‖a N‖) →
      ∀ S : Finset ℤ_[p],
        (∀ x ∈ S, ∑' n, a n * (x : ℚ_[p]) ^ n = 0) →
        S.card ≤ N := by
  intro N
  induction N with
  | zero =>
    intro a ha_tend ha0 _ ha_lt S hS
    by_contra hne
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hr⟩ := hS_ne
    have hf0 : ∑' n, a n * (r : ℚ_[p]) ^ n = 0 := hS r hr
    have hsum : Summable (fun n => a n * (r : ℚ_[p]) ^ n) := summable_padic_series ha_tend r
    rw [hsum.tsum_eq_zero_add] at hf0
    simp only [pow_zero, mul_one] at hf0
    let tail : ℕ → ℚ_[p] := fun k => a (k + 1) * (r : ℚ_[p]) ^ (k + 1)
    have htail_tend : Tendsto tail atTop (𝓝 0) :=
      (summable_padic_series ha_tend r).comp_injective (fun _ _ h => by omega) |>.tendsto_atTop_zero
    have htail_lt : ∀ k, ‖tail k‖ < ‖a 0‖ := by
      intro k
      dsimp [tail]
      rw [norm_mul, norm_pow]
      have hr1 : ‖(r : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one r
      exact lt_of_le_of_lt
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hr1))
        (ha_lt (k + 1) (Nat.zero_lt_succ k))
    have htsum_lt : ‖∑' k, tail k‖ < ‖a 0‖ := norm_tsum_lt_of_forall_lt htail_tend ha0 htail_lt
    have heq_norm : ‖a 0 + ∑' k, tail k‖ = ‖a 0‖ := norm_add_eq_max_of_lt_padic htsum_lt
    rw [hf0, norm_zero] at heq_norm
    linarith
  | succ N ih =>
    classical
    intro a ha_tend haN ha_le ha_lt S hS
    by_cases hS_empty : S = ∅
    · subst hS_empty; simp
    have hS_ne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS_empty
    obtain ⟨r, hr⟩ := hS_ne
    have hfr : ∑' n, a n * (r : ℚ_[p]) ^ n = 0 := hS r hr
    let b : ℕ → ℚ_[p] := fun k => ∑' j, a (k + 1 + j) * (r : ℚ_[p]) ^ j
    have hb_sum : ∀ k, Summable (fun j => a (k + 1 + j) * (r : ℚ_[p]) ^ j) := by
      intro k
      apply summable_of_tendsto_zero
      rw [Metric.tendsto_atTop] at ha_tend ⊢
      intro ε hε
      obtain ⟨M, hM⟩ := ha_tend ε hε
      refine ⟨M, fun j hj => ?_⟩
      have h1 : ‖a (k + 1 + j)‖ < ε := by simpa [Real.dist_eq] using hM (k + 1 + j) (by omega)
      rw [dist_zero_right, norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one r))) h1
    have hb_tend : Tendsto b atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at ha_tend ⊢
      intro ε hε
      obtain ⟨M, hM⟩ := ha_tend ε hε
      refine ⟨M, fun k hk => ?_⟩
      rw [dist_zero_right]
      have hlt_j : ∀ j, ‖a (k + 1 + j) * (r : ℚ_[p]) ^ j‖ < ε := by
        intro j
        have h1 : ‖a (k + 1 + j)‖ < ε := by simpa [Real.dist_eq] using hM (k + 1 + j) (by omega)
        rw [norm_mul, norm_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one r))) h1
      have htend_j : Tendsto (fun j => a (k + 1 + j) * (r : ℚ_[p]) ^ j) atTop (𝓝 0) :=
        (hb_sum k).tendsto_atTop_zero
      exact norm_tsum_lt_of_forall_lt htend_j hε hlt_j
    have hb_le : ∀ k, ‖b k‖ ≤ ‖a (N + 1)‖ := by
      intro k
      refine IsUltrametricDist.norm_tsum_le_of_forall_le fun j => ?_
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one r))).trans (ha_le (k + 1 + j))
    have hbN_eq : ‖b N‖ = ‖a (N + 1)‖ := by
      dsimp [b]
      rw [(hb_sum N).tsum_eq_zero_add]
      simp only [add_zero, pow_zero, mul_one]
      let tailN : ℕ → ℚ_[p] := fun j => a (N + 1 + (j + 1)) * (r : ℚ_[p]) ^ (j + 1)
      have htailN_tend : Tendsto tailN atTop (𝓝 0) :=
        (hb_sum N).comp_injective (fun _ _ h => by omega) |>.tendsto_atTop_zero
      have htailN_lt : ∀ j, ‖tailN j‖ < ‖a (N + 1)‖ := by
        intro j
        dsimp [tailN]
        rw [norm_mul, norm_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one r))) (ha_lt _ (by omega))
      exact norm_add_eq_max_of_lt_padic (norm_tsum_lt_of_forall_lt htailN_tend haN htailN_lt)
    have hbN_pos : 0 < ‖b N‖ := hbN_eq ▸ haN
    have hb_le' : ∀ k, ‖b k‖ ≤ ‖b N‖ := fun k => hbN_eq ▸ hb_le k
    have hb_lt' : ∀ k, N < k → ‖b k‖ < ‖b N‖ := by
      intro k hk
      rw [hbN_eq]
      have htend_j : Tendsto (fun j => a (k + 1 + j) * (r : ℚ_[p]) ^ j) atTop (𝓝 0) :=
        (hb_sum k).tendsto_atTop_zero
      refine norm_tsum_lt_of_forall_lt htend_j haN fun j => ?_
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one r))) (ha_lt _ (by omega))
    -- Recurrence: a 0 = -(r * b 0) and a (k + 1) = b k - r * b (k + 1)
    have hrec0 : a 0 = -((r : ℚ_[p]) * b 0) := by
      have hsum_r := summable_padic_series ha_tend r
      rw [hsum_r.tsum_eq_zero_add] at hfr
      simp only [pow_zero, mul_one] at hfr
      have htail_eq : ∑' k, a (k + 1) * (r : ℚ_[p]) ^ (k + 1) = (r : ℚ_[p]) * b 0 := by
        dsimp [b]
        rw [← tsum_mul_left]
        congr 1
        ext j
        rw [add_comm 1 j, pow_succ']
        ring
      rw [htail_eq] at hfr
      exact eq_neg_of_add_eq_zero_left hfr
    have hreck : ∀ k : ℕ, a (k + 1) = b k - (r : ℚ_[p]) * b (k + 1) := by
      intro k
      dsimp [b]
      rw [(hb_sum k).tsum_eq_zero_add]
      simp only [add_zero, pow_zero, mul_one]
      have htail_eq : ∑' j, a (k + 1 + (j + 1)) * (r : ℚ_[p]) ^ (j + 1) =
          (r : ℚ_[p]) * ∑' j, a (k + 1 + 1 + j) * (r : ℚ_[p]) ^ j := by
        rw [← tsum_mul_left]
        congr 1
        ext j
        have hj : k + 1 + (j + 1) = k + 1 + 1 + j := by omega
        simp_rw [hj, pow_succ']
        ring
      rw [htail_eq]
      ring
    -- Factor out (x - r) for every x ∈ S.erase r
    have hS_erase : ∀ x ∈ S.erase r, ∑' k, b k * (x : ℚ_[p]) ^ k = 0 := by
      intro x hx
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hxr : (x : ℚ_[p]) ≠ (r : ℚ_[p]) := fun h =>
        (Finset.ne_of_mem_erase hx) (Subtype.ext h)
      have hfx : ∑' n, a n * (x : ℚ_[p]) ^ n = 0 := hS x hxS
      have hsum_a : Summable (fun n => a n * (x : ℚ_[p]) ^ n) := summable_padic_series ha_tend x
      have hsum_b : Summable (fun k => b k * (x : ℚ_[p]) ^ k) := summable_padic_series hb_tend x
      have hpart : ∀ K : ℕ,
          ∑ k ∈ Finset.range (K + 1), ((x : ℚ_[p]) - (r : ℚ_[p])) * (b k * (x : ℚ_[p]) ^ k) =
          (∑ k ∈ Finset.range (K + 1), a k * (x : ℚ_[p]) ^ k) + b K * (x : ℚ_[p]) ^ (K + 1) := by
        intro K
        induction K with
        | zero =>
          rw [zero_add, Finset.sum_range_one, Finset.sum_range_one, pow_zero, mul_one, pow_one, hrec0]
          ring
        | succ K ihK =>
          rw [Finset.sum_range_succ, ihK, Finset.sum_range_succ _ (K + 1), hreck K]
          simp only [pow_succ]
          ring
      have htend_lhs : Tendsto
          (fun K : ℕ => ∑ k ∈ Finset.range (K + 1),
            ((x : ℚ_[p]) - (r : ℚ_[p])) * (b k * (x : ℚ_[p]) ^ k))
          atTop (𝓝 (((x : ℚ_[p]) - (r : ℚ_[p])) * ∑' k, b k * (x : ℚ_[p]) ^ k)) := by
        have h1 := ((hsum_b.mul_left ((x : ℚ_[p]) - (r : ℚ_[p]))).hasSum).tendsto_sum_nat
        rw [tsum_mul_left] at h1
        exact h1.comp (tendsto_add_atTop_nat 1)
      have htend_rhs : Tendsto
          (fun K : ℕ => (∑ k ∈ Finset.range (K + 1), a k * (x : ℚ_[p]) ^ k) +
            b K * (x : ℚ_[p]) ^ (K + 1))
          atTop (𝓝 (0 + 0)) := by
        have h1 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), a k * (x : ℚ_[p]) ^ k)
            atTop (𝓝 0) := by
          rw [← hfx]
          exact (hsum_a.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun K : ℕ => b K * (x : ℚ_[p]) ^ (K + 1)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop] at hb_tend ⊢
          intro ε hε
          obtain ⟨M, hM⟩ := hb_tend ε hε
          refine ⟨M, fun K hK => ?_⟩
          have hK1 : ‖b K‖ < ε := by simpa [Real.dist_eq] using hM K hK
          rw [dist_zero_right, norm_mul, norm_pow]
          exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one x))) hK1
        exact h1.add h2
      have htend_lhs' : Tendsto
          (fun K : ℕ => ∑ k ∈ Finset.range (K + 1),
            ((x : ℚ_[p]) - (r : ℚ_[p])) * (b k * (x : ℚ_[p]) ^ k))
          atTop (𝓝 0) := by
        simpa [hpart] using htend_rhs
      have hprod0 : ((x : ℚ_[p]) - (r : ℚ_[p])) * ∑' k, b k * (x : ℚ_[p]) ^ k = 0 :=
        tendsto_nhds_unique htend_lhs htend_lhs'
      exact (mul_eq_zero.mp hprod0).resolve_left (sub_ne_zero.mpr hxr)
    have hcard_erase : (S.erase r).card ≤ N :=
      ih b hb_tend hbN_pos hb_le' hb_lt' (S.erase r) hS_erase
    have hcard : S.card = (S.erase r).card + 1 := (Finset.card_erase_add_one hr).symm
    omega

/-- **Strassmann's theorem**:
for a non-zero power series `f(x) = ∑' n, a n * (x : ℚ_[p]) ^ n` over `ℚ_[p]` with
`Tendsto a atTop (𝓝 0)`, if `N` is the largest index maximizing `‖a n‖`, then
the zero set `{x : ℤ_[p] | ∑' n, a n * (x : ℚ_[p]) ^ n = 0}` is finite and has
cardinality at most `N`. -/
theorem strassmann_theorem {p : ℕ} [Fact p.Prime]
    {a : ℕ → ℚ_[p]} (ha_tend : Tendsto a atTop (𝓝 0)) (ha_ne : a ≠ 0) :
    let N := (exists_maxNormIndex ha_tend ha_ne).choose
    {x : ℤ_[p] | ∑' n, a n * (x : ℚ_[p]) ^ n = 0}.Finite ∧
    {x : ℤ_[p] | ∑' n, a n * (x : ℚ_[p]) ^ n = 0}.ncard ≤ N := by
  set Z : Set ℤ_[p] := {x : ℤ_[p] | ∑' n, a n * (x : ℚ_[p]) ^ n = 0}
  have hN := (exists_maxNormIndex ha_tend ha_ne).choose_spec
  set N := (exists_maxNormIndex ha_tend ha_ne).choose
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨S, hSZ, hScard⟩ := Set.Infinite.exists_subset_card_eq (show Z.Infinite from hinf) (N + 1)
    have hle := strassmann_finset N a ha_tend hN.1 hN.2.1 hN.2.2 S (fun x hx => hSZ hx)
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card Z hfin]
  exact strassmann_finset N a ha_tend hN.1 hN.2.1 hN.2.2 hfin.toFinset
    (fun x hx => (hfin.mem_toFinset.mp hx))

/-- **Strassmann's theorem** on the closed unit ball `{x : ℚ_[p] | ‖x‖ ≤ 1}` in `ℚ_[p]`. -/
theorem strassmann_closedBall {p : ℕ} [Fact p.Prime]
    {a : ℕ → ℚ_[p]} (ha_tend : Tendsto a atTop (𝓝 0)) (ha_ne : a ≠ 0) :
    let N := (exists_maxNormIndex ha_tend ha_ne).choose
    {x : ℚ_[p] | ‖x‖ ≤ 1 ∧ ∑' n, a n * x ^ n = 0}.Finite ∧
    {x : ℚ_[p] | ‖x‖ ≤ 1 ∧ ∑' n, a n * x ^ n = 0}.ncard ≤ N := by
  obtain ⟨hfin, hcard⟩ := strassmann_theorem ha_tend ha_ne
  set Z : Set ℤ_[p] := {x : ℤ_[p] | ∑' n, a n * (x : ℚ_[p]) ^ n = 0}
  set Z' : Set ℚ_[p] := {x : ℚ_[p] | ‖x‖ ≤ 1 ∧ ∑' n, a n * x ^ n = 0}
  have him : Z' = Subtype.val '' Z := by
    ext x
    simp only [Z', Z, mem_ofPred_eq]
    constructor
    · rintro ⟨hx1, hfx⟩
      exact ⟨⟨x, hx1⟩, hfx, rfl⟩
    · rintro ⟨⟨x, hx1⟩, hfx, rfl⟩
      exact ⟨hx1, hfx⟩
  rw [him]
  refine ⟨hfin.image _, ?_⟩
  exact le_trans (Set.ncard_image_le hfin) hcard

/-- **Strassmann's theorem** for power series with coefficients in `ℤ_[p]`. -/
theorem strassmann_padicInt {p : ℕ} [Fact p.Prime]
    {a : ℕ → ℤ_[p]} (ha_tend : Tendsto a atTop (𝓝 0)) (ha_ne : a ≠ 0) :
    let a' : ℕ → ℚ_[p] := fun n => (a n : ℚ_[p])
    let N := (exists_maxNormIndex ((continuous_subtypeVal.tendsto (0 : ℤ_[p])).comp ha_tend :
        Tendsto a' atTop (𝓝 0)) (fun h => ha_ne (funext fun n =>
      Subtype.ext (congrFun h n)))).choose
    {x : ℤ_[p] | ∑' n, a n * x ^ n = 0}.Finite ∧
    {x : ℤ_[p] | ∑' n, a n * x ^ n = 0}.ncard ≤ N := by
  let a' : ℕ → ℚ_[p] := fun n => (a n : ℚ_[p])
  have ha'_tend : Tendsto a' atTop (𝓝 0) :=
    (continuous_subtypeVal.tendsto (0 : ℤ_[p])).comp ha_tend
  have ha'_ne : a' ≠ 0 := fun h => ha_ne (funext fun n => Subtype.ext (congrFun h n))
  have heq : {x : ℤ_[p] | ∑' n, a n * x ^ n = 0} =
      {x : ℤ_[p] | ∑' n, a' n * (x : ℚ_[p]) ^ n = 0} := by
    ext x
    simp only [mem_ofPred_eq, a']
    have hsum1 : Summable (fun n => a n * x ^ n) := by
      apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      rw [Nat.cofinite_eq_atTop]
      exact tendsto_subtype_rng.mpr
        (by simpa [a'] using (summable_padic_series ha'_tend x).tendsto_atTop_zero)
    have hcoe : ((∑' n, a n * x ^ n : ℤ_[p]) : ℚ_[p]) = ∑' n, (a n : ℚ_[p]) * (x : ℚ_[p]) ^ n := by
      change (PadicInt.subring p).subtype (∑' n, a n * x ^ n) =
        ∑' n, (PadicInt.subring p).subtype (a n * x ^ n)
      exact (hsum1.hasSum.map (PadicInt.subring p).subtype.toAddMonoidHom
        continuous_subtypeVal).tsum_eq.symm
    constructor
    · intro h
      rw [← hcoe, h, PadicInt.coe_zero]
    · intro h
      apply Subtype.ext
      rw [hcoe, h, PadicInt.coe_zero]
  rw [heq]
  exact strassmann_theorem ha'_tend ha'_ne

end

end Strassmann
