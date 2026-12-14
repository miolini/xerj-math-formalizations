/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Khinchin's Theorem on Diophantine Approximation

This file formalizes Khinchin's metric theorem on Diophantine approximation.

For a nonnegative function `ψ : ℕ → ℝ` and `x ∈ [0, 1]`, we say `x` is `ψ`-well-approximable
if there exist infinitely many `q ≥ 1` and `p : ℤ` such that `|x - p / q| < ψ q / q`.
Khinchin's theorem states:
1. (`khinchin_convergent`) If `∑ q, ψ q < ∞`, the set of `ψ`-well-approximable numbers in `[0, 1]`
   has Lebesgue measure `0`.
2. (`khinchin_divergent`) If `ψ` is antitone on `{q | 1 ≤ q}` and `∑ q, ψ q = ∞`, the set of
   `ψ`-well-approximable numbers in `[0, 1]` has Lebesgue measure `1`.
-/

namespace KhinchinDiophantine

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

section Definitions

/-- The set of `ψ`-well-approximable real numbers in `[0, 1]`: those `x ∈ [0, 1]` for which
there exist infinitely many `q ≥ 1` and `p : ℤ` with `|x - (p : ℝ) / q| < ψ q / q`. -/
def wellApproxSet (ψ : ℕ → ℝ) : Set ℝ :=
  { x ∈ Set.Icc (0 : ℝ) 1 |
    { q : ℕ | 1 ≤ q ∧ ∃ p : ℤ, |x - (p : ℝ) / q| < ψ q / q }.Infinite }

end Definitions

section Convergence

private lemma volume_approxLevel_le {ψ : ℕ → ℝ} (hψ_nonneg : ∀ q, 0 ≤ ψ q) {q : ℕ}
    (hq : 1 ≤ q) :
    volume (Set.Icc (0 : ℝ) 1 ∩ ⋃ p : ℤ, Metric.ball ((p : ℝ) / q) (ψ q / q)) ≤
      ENNReal.ofReal (4 * ψ q) := by
  by_cases h_half : 1 / 2 ≤ ψ q
  · calc volume (Set.Icc (0 : ℝ) 1 ∩ ⋃ p : ℤ, Metric.ball ((p : ℝ) / q) (ψ q / q))
      _ ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono inter_subset_left
      _ = 1 := by simp [Real.volume_Icc]
      _ ≤ ENNReal.ofReal (4 * ψ q) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at h_half
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have h_sub : Set.Icc (0 : ℝ) 1 ∩ ⋃ p : ℤ, Metric.ball ((p : ℝ) / q) (ψ q / q) ⊆
        ⋃ p ∈ Finset.Icc (0 : ℤ) (q : ℤ), Metric.ball ((p : ℝ) / q) (ψ q / q) := by
      rintro x ⟨⟨hx0, hx1⟩, hx_mem⟩
      rw [mem_iUnion] at hx_mem
      obtain ⟨p, hp⟩ := hx_mem
      rw [Metric.mem_ball, Real.dist_eq] at hp
      have hp_lo : -(1 / 2 : ℝ) < p := by
        have h1 : (p : ℝ) / q > x - ψ q / q := by linarith [(abs_lt.mp hp).2]
        have h2 : -(ψ q / q) < (p : ℝ) / q := by linarith
        have h3 : -(1 / (2 * (q : ℝ))) < (p : ℝ) / q := by
          have : ψ q / q < 1 / (2 * q) := by
            rw [show (1 : ℝ) / (2 * q) = (1 / 2) / q by ring]
            exact div_lt_div_of_pos_right h_half hq_pos
          linarith
        have h4 : -(1 / 2 : ℝ) < p := by
          have := mul_lt_mul_of_pos_right h3 hq_pos
          field_simp [hq_pos.ne'] at this ⊢
          linarith
        exact h4
      have hp_hi : (p : ℝ) < q + 1 / 2 := by
        have h1 : (p : ℝ) / q < x + ψ q / q := by linarith [(abs_lt.mp hp).1]
        have h2 : (p : ℝ) / q < 1 + ψ q / q := by linarith
        have h3 : (p : ℝ) / q < 1 + 1 / (2 * (q : ℝ)) := by
          have : ψ q / q < 1 / (2 * q) := by
            rw [show (1 : ℝ) / (2 * q) = (1 / 2) / q by ring]
            exact div_lt_div_of_pos_right h_half hq_pos
          linarith
        have := mul_lt_mul_of_pos_right h3 hq_pos
        field_simp [hq_pos.ne'] at this ⊢
        linarith
      have hp_ge : (0 : ℤ) ≤ p := by
        by_contra hlt
        push Not at hlt
        have : (p : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        linarith
      have hp_le : p ≤ (q : ℤ) := by
        by_contra hlt
        push Not at hlt
        have : (q : ℝ) + 1 ≤ p := by exact_mod_cast Int.add_one_le_of_lt hlt
        linarith
      exact mem_iUnion₂.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp_ge, hp_le⟩, hp⟩
    calc volume (Set.Icc (0 : ℝ) 1 ∩ ⋃ p : ℤ, Metric.ball ((p : ℝ) / q) (ψ q / q))
      _ ≤ volume (⋃ p ∈ Finset.Icc (0 : ℤ) (q : ℤ), Metric.ball ((p : ℝ) / q) (ψ q / q)) :=
          measure_mono h_sub
      _ ≤ ∑ p ∈ Finset.Icc (0 : ℤ) (q : ℤ), volume (Metric.ball ((p : ℝ) / q) (ψ q / q)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _p ∈ Finset.Icc (0 : ℤ) (q : ℤ), ENNReal.ofReal (2 * (ψ q / q)) := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Real.volume_ball]
      _ = ((q + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * (ψ q / q)) := by
          rw [Finset.sum_const, Int.card_Icc, sub_zero]
          have hcard : ((q : ℤ) + 1).toNat = q + 1 := by omega
          rw [hcard, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((2 * q : ℝ) * (2 * (ψ q / q))) := by
          rw [← ENNReal.ofReal_natCast (q + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hq1 : ((q + 1 : ℕ) : ℝ) ≤ 2 * q := by
            push_cast
            have : (1 : ℝ) ≤ q := by exact_mod_cast hq
            linarith
          exact mul_le_mul_of_nonneg_right hq1 (mul_nonneg zero_le_two (div_nonneg (hψ_nonneg q) hq_pos.le))
      _ = ENNReal.ofReal (4 * ψ q) := by
          congr 1
          field_simp [hq_pos.ne']
          ring

/-- **Khinchin's theorem (convergence part)**: if `ψ : ℕ → ℝ` is nonnegative and `Summable ψ`,
then the set of `ψ`-well-approximable numbers in `[0, 1]` has Lebesgue measure `0`. -/
theorem khinchin_convergent {ψ : ℕ → ℝ} (hψ_nonneg : ∀ q, 0 ≤ ψ q) (hψ_sum : Summable ψ) :
    volume (wellApproxSet ψ) = 0 := by
  let A : ℕ → Set ℝ := fun q =>
    if 1 ≤ q then Set.Icc (0 : ℝ) 1 ∩ ⋃ p : ℤ, Metric.ball ((p : ℝ) / q) (ψ q / q) else ∅
  have h_sub : wellApproxSet ψ ⊆ Filter.limsup A Filter.atTop := by
    intro x ⟨hx_Icc, hx_inf⟩
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    intro N
    obtain ⟨q, hq, hqN⟩ := hx_inf.exists_gt N
    refine ⟨q, hqN.le, ?_⟩
    simp only [A, hq.1, ↓reduceIte, mem_inter_iff, mem_iUnion, Metric.mem_ball, Real.dist_eq]
    exact ⟨hx_Icc, hq.2⟩
  have h_le : ∀ q, volume (A q) ≤ ENNReal.ofReal (4 * ψ q) := by
    intro q
    by_cases hq : 1 ≤ q
    · simp only [A, hq, ↓reduceIte]
      exact volume_approxLevel_le hψ_nonneg hq
    · simp [A, hq]
  have h_sum_ne_top : ∑' q, volume (A q) ≠ ⊤ := by
    have h_sum_eq : ∑' q, ENNReal.ofReal (4 * ψ q) = ENNReal.ofReal (∑' q, 4 * ψ q) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (by norm_num) (hψ_nonneg q))
        (hψ_sum.mul_left 4)).symm
    have h_le_sum : ∑' q, volume (A q) ≤ ∑' q, ENNReal.ofReal (4 * ψ q) :=
      tsum_le_tsum h_le
    exact ne_of_lt (lt_of_le_of_lt h_le_sum (by rw [h_sum_eq]; exact ENNReal.ofReal_lt_top))
  exact measure_mono_null h_sub (measure_limsup_atTop_eq_zero h_sum_ne_top)

end Convergence

section Divergence

private lemma sum_totient_div_ge {N : ℕ} (hN : 1 ≤ N) :
    ((N + 1 : ℝ) / 2) ≤ ∑ q ∈ Finset.Icc 1 N, (q.totient : ℝ) / q := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h_nat : ∑ k ∈ Finset.Icc 1 N, k =
      ∑ q ∈ Finset.Icc 1 N, q.totient * (N / q) := by
    have h1 : ∑ k ∈ Finset.Icc 1 N, k =
        ∑ k ∈ Finset.Icc 1 N, ∑ q ∈ k.divisors, q.totient := by
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Nat.sum_totient k).symm
    rw [h1]
    have h2 : (∑ k ∈ Finset.Icc 1 N, ∑ q ∈ k.divisors, q.totient) =
        ∑ q ∈ Finset.Icc 1 N, ∑ k ∈ (Finset.Icc 1 N).filter (q ∣ ·), q.totient := by
      have h_inner : ∀ k ∈ Finset.Icc 1 N, ∑ q ∈ k.divisors, q.totient =
          ∑ q ∈ Finset.Icc 1 N, if q ∣ k then q.totient else 0 := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext q
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hqk, _⟩
          have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqk hk1
          exact ⟨⟨hq_pos, (Nat.le_of_dvd hk1 hqk).trans hkN⟩, hqk⟩
        · rintro ⟨_, hqk⟩
          exact ⟨hqk, by omega⟩
      rw [Finset.sum_congr rfl h_inner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_filter]
    rw [h2]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hq_pos : 0 < q := (Finset.mem_Icc.mp hq).1
    have h_card : ((Finset.Icc 1 N).filter (q ∣ ·)).card = N / q := by
      have h_eq : (Finset.Icc 1 N).filter (q ∣ ·) =
          (Finset.Icc 1 (N / q)).image (q * ·) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hk1, hkN⟩, m, rfl⟩
          have hm1 : 1 ≤ m := by
            by_contra hm0
            have : m = 0 := by omega
            subst this; omega
          exact ⟨m, ⟨hm1, (Nat.le_div_iff_mul_le hq_pos).mpr (by linarith)⟩, rfl⟩
        · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
          refine ⟨⟨by nlinarith, by
            calc q * m ≤ q * (N / q) := Nat.mul_le_mul_left q hmN
              _ ≤ N := Nat.mul_div_le N q⟩, ⟨m, rfl⟩⟩
      rw [h_eq, Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ hq_pos.ne' hab)]
      simp [Nat.card_Icc]
    exact h_card
  have h_real : (N : ℝ) * (N + 1) / 2 ≤
      (N : ℝ) * ∑ q ∈ Finset.Icc 1 N, (q.totient : ℝ) / q := by
    have h_lhs : (∑ k ∈ Finset.Icc 1 N, (k : ℝ)) = (N : ℝ) * (N + 1) / 2 := by
      have h_nat_sum : 2 * ∑ k ∈ Finset.Icc 1 N, k = N * (N + 1) := by
        have h_icc : Finset.Icc 1 N = Finset.range (N + 1) \ {0} := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
          omega
        have h_rng : ∑ k ∈ Finset.range (N + 1), k = N * (N + 1) / 2 := by
          have := Finset.sum_range_id (N + 1)
          simpa [Nat.add_sub_cancel, mul_comm] using this
        have h_rng2 : 2 * ∑ k ∈ Finset.range (N + 1), k = N * (N + 1) := by
          rw [h_rng]
          exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self N)
        have h_zero : ∑ k ∈ Finset.Icc 1 N, k = ∑ k ∈ Finset.range (N + 1), k := by
          rw [h_icc]
          have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
          rw [← Finset.add_sum_erase _ _ h0, zero_add]
          congr 1
          ext k; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
          tauto
        rw [h_zero, h_rng2]
      have h_c1 : (2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) = ((2 * ∑ k ∈ Finset.Icc 1 N, k : ℕ) : ℝ) := by
        push_cast; rfl
      have h_c2 : (2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) = (N : ℝ) * (N + 1) := by
        rw [h_c1, h_nat_sum]
        push_cast; ring
      linarith
    rw [← h_lhs]
    have h_nat_cast : (∑ k ∈ Finset.Icc 1 N, (k : ℝ)) =
        ∑ q ∈ Finset.Icc 1 N, (q.totient : ℝ) * ((N / q : ℕ) : ℝ) := by
      have h_c1 : (∑ k ∈ Finset.Icc 1 N, (k : ℝ)) = ((∑ k ∈ Finset.Icc 1 N, k : ℕ) : ℝ) := by
        push_cast; rfl
      have h_c2 : (∑ q ∈ Finset.Icc 1 N, (q.totient : ℝ) * ((N / q : ℕ) : ℝ)) =
          ((∑ q ∈ Finset.Icc 1 N, q.totient * (N / q) : ℕ) : ℝ) := by
        push_cast; rfl
      rw [h_c1, h_c2, h_nat]
    rw [h_nat_cast, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
    have h_div : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := by
      rw [le_div_iff₀ hq_pos]
      exact_mod_cast Nat.div_mul_le_self N q
    calc (q.totient : ℝ) * ((N / q : ℕ) : ℝ)
      _ ≤ (q.totient : ℝ) * ((N : ℝ) / q) := mul_le_mul_of_nonneg_left h_div (Nat.cast_nonneg _)
      _ = (N : ℝ) * ((q.totient : ℝ) / q) := by ring
  nlinarith

private lemma sum_totient_mul_ge {ψ : ℕ → ℝ} (hψ_nonneg : ∀ q, 0 ≤ ψ q)
    (hψ_anti : AntitoneOn ψ (Set.Ici 1)) (N : ℕ) :
    (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 N, ψ q ≤
      ∑ q ∈ Finset.Icc 1 N, ((q.totient : ℝ) / q) * ψ q := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  let S : ℕ → ℝ := fun k => ∑ q ∈ Finset.Icc 1 k, (q.totient : ℝ) / q
  have hS : ∀ k : ℕ, 1 ≤ k → (k : ℝ) / 2 ≤ S k := fun k hk => by
    have := sum_totient_div_ge hk
    dsimp [S]
    linarith
  have h_sbp_gen : ∀ (a : ℕ → ℝ) (m : ℕ), 1 ≤ m →
      ∑ q ∈ Finset.Icc 1 m, a q * ψ q =
        (∑ q ∈ Finset.Icc 1 m, a q) * ψ m +
          ∑ q ∈ Finset.Ico 1 m, (∑ j ∈ Finset.Icc 1 q, a j) * (ψ q - ψ (q + 1)) := by
    intro a m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h_icc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h_ico : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h_not_mem1 : m + 1 ∉ Finset.Icc 1 m := by simp
      have h_not_mem2 : m ∉ Finset.Ico 1 m := by simp
      rw [h_icc, Finset.sum_insert h_not_mem1, ih, Finset.sum_insert h_not_mem1,
        h_ico, Finset.sum_insert h_not_mem2]
      ring
  have hm : 1 ≤ N := Nat.pos_of_ne_zero hN
  have h1 := h_sbp_gen (fun q => (q.totient : ℝ) / q) N hm
  have h2 := h_sbp_gen (fun _ => (1 / 2 : ℝ)) N hm
  rw [← Finset.mul_sum] at h2
  rw [h1, h2]
  have h_last : (∑ q ∈ Finset.Icc 1 N, (1 / 2 : ℝ)) * ψ N ≤ S N * ψ N := by
    have h_half : ∑ _q ∈ Finset.Icc 1 N, (1 / 2 : ℝ) = (N : ℝ) / 2 := by
      simp [Finset.sum_const, Nat.card_Icc]
      ring
    rw [h_half]
    exact mul_le_mul_of_nonneg_right (hS N hm) (hψ_nonneg N)
  have h_mid : ∑ q ∈ Finset.Ico 1 N, (∑ _j ∈ Finset.Icc 1 q, (1 / 2 : ℝ)) * (ψ q - ψ (q + 1)) ≤
      ∑ q ∈ Finset.Ico 1 N, S q * (ψ q - ψ (q + 1)) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have h_diff : 0 ≤ ψ q - ψ (q + 1) := sub_nonneg.mpr (hψ_anti hq1 (by simp) (by omega))
    have h_half : ∑ _j ∈ Finset.Icc 1 q, (1 / 2 : ℝ) = (q : ℝ) / 2 := by
      simp [Finset.sum_const, Nat.card_Icc]
      ring
    rw [h_half]
    exact mul_le_mul_of_nonneg_right (hS q hq1) h_diff
  exact add_le_add h_last h_mid

private lemma volume_ball_unitAddCircle (y : UnitAddCircle) {r : ℝ} (_hr : 0 < r) :
    volume (Metric.ball y r) = ENNReal.ofReal (min 1 (2 * r)) := by
  refine le_antisymm ?_ ?_
  · calc volume (Metric.ball y r)
      _ ≤ volume (Metric.closedBall y r) := measure_mono Metric.ball_subset_closedBall
      _ = ENNReal.ofReal (min 1 (2 * r)) := AddCircle.volume_closedBall (T := (1 : ℝ)) r
  · have h_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (min 1 (2 * (r - 1 / ((n : ℝ) + 1)))))
        atTop (𝓝 (ENNReal.ofReal (min 1 (2 * r)))) := by
      refine ENNReal.tendsto_ofReal (Tendsto.min tendsto_const_nhds ?_)
      have h_sub : Tendsto (fun n : ℕ => r - 1 / ((n : ℝ) + 1)) atTop (𝓝 (r - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.mul h_sub
    refine le_of_tendsto h_tend (Eventually.of_forall fun n => ?_)
    have h_lt : r - 1 / ((n : ℝ) + 1) < r := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    calc ENNReal.ofReal (min 1 (2 * (r - 1 / ((n : ℝ) + 1))))
      _ = volume (Metric.closedBall y (r - 1 / ((n : ℝ) + 1))) :=
          (AddCircle.volume_closedBall (T := (1 : ℝ)) _).symm
      _ ≤ volume (Metric.ball y r) := measure_mono (Metric.closedBall_subset_ball h_lt)

private lemma unitAddCircle_dist_coe_rat_ge {q : ℕ} (hq : 0 < q) {p₁ p₂ : ℕ}
    (hp₁ : p₁ < q) (hp₂ : p₂ < q) (hne : p₁ ≠ p₂) :
    (1 : ℝ) / q ≤ dist (↑((p₁ : ℝ) / q) : UnitAddCircle) (↑((p₂ : ℝ) / q) : UnitAddCircle) := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq' (hp := one_pos)]
  have h1 : (1 : ℝ)⁻¹ = 1 := inv_one
  simp only [one_mul, h1]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let k : ℤ := round (((p₁ : ℝ) / q - (p₂ : ℝ) / q))
  have h_int_ne : (p₁ : ℤ) - (p₂ : ℤ) - k * (q : ℤ) ≠ 0 := by
    intro h0
    have h_div : (q : ℤ) ∣ (p₁ : ℤ) - (p₂ : ℤ) := ⟨k, by linarith⟩
    have h_lt : |(p₁ : ℤ) - (p₂ : ℤ)| < (q : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h_div h_lt
    omega
  have h_abs_ge : (1 : ℝ) ≤ |((p₁ : ℤ) - (p₂ : ℤ) - k * (q : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |(p₁ : ℤ) - (p₂ : ℤ) - k * (q : ℤ)| := Int.one_le_abs h_int_ne
    exact_mod_cast this
  have h_eq : (p₁ : ℝ) / q - (p₂ : ℝ) / q - (k : ℝ) =
      ((p₁ : ℤ) - (p₂ : ℤ) - k * (q : ℤ) : ℝ) / q := by
    push_cast
    field_simp [hq_pos.ne']
  rw [show round ((p₁ : ℝ) / q - (p₂ : ℝ) / q) = k from rfl, h_eq, abs_div,
    abs_of_pos hq_pos]
  exact div_le_div_of_nonneg_right h_abs_ge hq_pos.le

private lemma volume_approxAddOrderOf_eq {q : ℕ} (hq : 1 ≤ q) {r : ℝ}
    (hr_nonneg : 0 ≤ r) (hr_lt : r < 1 / 4) :
    volume (approxAddOrderOf UnitAddCircle q (r / q)) =
      ENNReal.ofReal (2 * (q.totient : ℝ) / q * r) := by
  have hq_pos : 0 < q := hq
  have hq_rpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  rcases eq_or_lt_of_le hr_nonneg with rfl | hr_pos
  · have h_empty : approxAddOrderOf UnitAddCircle q (0 / q) = ∅ := by
      ext y
      simp only [mem_approx_add_orderOf_iff, zero_div, Metric.mem_ball, mem_empty_iff_false,
        iff_false, not_exists, not_and, not_lt]
      exact fun _ _ => dist_nonneg
    rw [h_empty, measure_empty]
    simp
  have h_δ_pos : 0 < r / q := div_pos hr_pos hq_rpos
  have h_eq_union : approxAddOrderOf UnitAddCircle q (r / q) =
      ⋃ p ∈ (Finset.range q).filter (fun p => Nat.Coprime p q),
        Metric.ball (↑((p : ℝ) / q) : UnitAddCircle) (r / q) := by
    ext y
    simp only [UnitAddCircle.mem_approxAddOrderOf_iff hq_pos, mem_iUnion, Finset.mem_filter,
      Finset.mem_range, exists_prop, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨p, hp, hcop, hy⟩
      exact ⟨p, ⟨hp, hcop⟩, hy⟩
    · rintro ⟨p, ⟨hp, hcop⟩, hy⟩
      exact ⟨p, hp, hcop, hy⟩
  have h_disj : ((Finset.range q).filter (fun p => Nat.Coprime p q) : Set ℕ).PairwiseDisjoint
      (fun p => Metric.ball (↑((p : ℝ) / q) : UnitAddCircle) (r / q)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    rw [Function.onFun]
    refine Metric.ball_disjoint_ball ?_
    calc r / q + r / q
      _ = 2 * r / q := by ring
      _ ≤ 1 / q := by
          apply div_le_div_of_nonneg_right _ hq_rpos.le
          linarith
      _ ≤ dist (↑((p₁ : ℝ) / q) : UnitAddCircle) (↑((p₂ : ℝ) / q) : UnitAddCircle) :=
          unitAddCircle_dist_coe_rat_ge hq_pos hp₁.1 hp₂.1 hne
  rw [h_eq_union, measure_biUnion_finset h_disj (fun _ _ => measurableSet_ball)]
  have h_ball : ∀ p, volume (Metric.ball (↑((p : ℝ) / q) : UnitAddCircle) (r / q)) =
      ENNReal.ofReal (2 * (r / q)) := fun p => by
    rw [volume_ball_unitAddCircle _ h_δ_pos, min_eq_right]
    have : 2 * (r / q) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      rw [← mul_div_assoc, div_le_one hq_rpos]
      linarith
    exact this
  simp_rw [h_ball, Finset.sum_const, nsmul_eq_mul]
  have h_card : ((Finset.range q).filter (fun p => Nat.Coprime p q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext p
    simp [Nat.coprime_comm]
  rw [h_card, ← ENNReal.ofReal_natCast q.totient, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

private lemma card_pair_cong_le {q r : ℕ} (hq : 1 ≤ q) (_hr : 1 ≤ r) (m : ℤ) :
    ((Finset.range q ×ˢ Finset.range r).filter
      (fun ps : ℕ × ℕ => ((ps.1 : ℤ) * r - (ps.2 : ℤ) * q - m) % ((q : ℤ) * r) = 0)).card ≤
      Nat.gcd q r := by
  let d : ℕ := Nat.gcd q r
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hq
  let q₁ : ℕ := q / d
  let r₁ : ℕ := r / d
  have hq_eq : q = d * q₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm
  have hr_eq : r = d * r₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)).symm
  have hcop : Nat.Coprime q₁ r₁ := Nat.coprime_div_gcd_div_gcd hd_pos
  let S := (Finset.range q ×ˢ Finset.range r).filter
    (fun ps : ℕ × ℕ => ((ps.1 : ℤ) * r - (ps.2 : ℤ) * q - m) % ((q : ℤ) * r) = 0)
  rcases S.eq_empty_or_nonempty with h_emp | ⟨⟨p₀, s₀⟩, h₀⟩
  · rw [Finset.card_eq_zero.mpr h_emp]
    exact Nat.zero_le _
  dsimp [S] at h₀
  have h_mem₀ : ((p₀ : ℤ) * r - (s₀ : ℤ) * q - m) % ((q : ℤ) * r) = 0 :=
    (Finset.mem_filter.mp h₀).2
  have h_dvd₀ : (q : ℤ) * r ∣ (p₀ : ℤ) * r - (s₀ : ℤ) * q - m := Int.dvd_of_emod_eq_zero h_mem₀
  have h_inj : ∀ ps ∈ S, ps.1 % q₁ = p₀ % q₁ ∧
      ∀ ps' ∈ S, ps.1 = ps'.1 → ps.2 = ps'.2 := by
    intro ⟨p, s⟩ hps
    dsimp [S] at hps
    have hps_mem := Finset.mem_filter.mp hps
    have hps_range := Finset.mem_product.mp hps_mem.1
    have h_dvd : (q : ℤ) * r ∣ (p : ℤ) * r - (s : ℤ) * q - m :=
      Int.dvd_of_emod_eq_zero hps_mem.2
    have h_diff : (q : ℤ) * r ∣ ((p : ℤ) - p₀) * r - ((s : ℤ) - s₀) * q := by
      have := dvd_sub h_dvd h_dvd₀
      convert this using 1
      ring
    have h_diff2 : (d : ℤ) * q₁ * r₁ ∣ ((p : ℤ) - p₀) * r₁ - ((s : ℤ) - s₀) * q₁ := by
      rw [hq_eq, hr_eq] at h_diff
      push_cast at h_diff
      have h_mul : (d : ℤ) * ((d : ℤ) * q₁ * r₁) ∣
          (d : ℤ) * (((p : ℤ) - p₀) * r₁ - ((s : ℤ) - s₀) * q₁) := by
        convert h_diff using 1 <;> ring
      exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hd_pos.ne') h_mul
    have h_q1_dvd : (q₁ : ℤ) ∣ ((p : ℤ) - p₀) * r₁ := by
      have h1 : (q₁ : ℤ) ∣ (d : ℤ) * q₁ * r₁ := ⟨(d : ℤ) * r₁, by ring⟩
      have h2 := h1.trans h_diff2
      have h3 : (q₁ : ℤ) ∣ ((s : ℤ) - s₀) * q₁ := ⟨(s : ℤ) - s₀, by ring⟩
      simpa using dvd_add h2 h3
    have h_q1_p : (q₁ : ℤ) ∣ (p : ℤ) - p₀ :=
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).dvd_of_dvd_mul_right h_q1_dvd
    constructor
    · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h_q1_p) |>
        fun h => by exact_mod_cast h
    · intro ⟨p', s'⟩ hps' hp_eq
      dsimp at hp_eq
      subst hp_eq
      dsimp [S] at hps'
      have hps'_mem := Finset.mem_filter.mp hps'
      have hps'_range := Finset.mem_product.mp hps'_mem.1
      have h_dvd' : (q : ℤ) * r ∣ (p : ℤ) * r - (s' : ℤ) * q - m :=
        Int.dvd_of_emod_eq_zero hps'_mem.2
      have h_sub_s : (q : ℤ) * r ∣ ((s' : ℤ) - s) * q := by
        have := dvd_sub h_dvd h_dvd'
        convert this using 1
        ring
      have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have h_r_dvd : (r : ℤ) ∣ (s' : ℤ) - s := by
        rw [mul_comm (q : ℤ) r] at h_sub_s
        exact Int.dvd_of_mul_dvd_mul_right hq_ne h_sub_s
      have h_lt : |(s' : ℤ) - s| < (r : ℤ) := by
        have hs : s < r := Finset.mem_range.mp hps_range.2
        have hs' : s' < r := Finset.mem_range.mp hps'_range.2
        rw [abs_lt]; constructor <;> omega
      have h_s0 := Int.eq_zero_of_abs_lt_dvd h_r_dvd h_lt
      omega
  have h_sub_img : S.image Prod.fst ⊆
      (Finset.range d).image (fun u => u * q₁ + p₀ % q₁) := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨⟨p', s'⟩, hps', rfl⟩ := hp
    have hps'_mem := Finset.mem_filter.mp hps'
    dsimp [S] at hps'_mem
    have hp'_lt : p' < q := Finset.mem_range.mp (Finset.mem_product.mp hps'_mem.1).1
    have hmod := (h_inj ⟨p', s'⟩ hps').1
    dsimp at hmod
    rw [Finset.mem_image]
    refine ⟨p' / q₁, Finset.mem_range.mpr ?_, ?_⟩
    · rw [hq_eq] at hp'_lt
      have hq₁_pos : 0 < q₁ := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q r)) hd_pos
      exact (Nat.div_lt_iff_lt_mul hq₁_pos).mpr (by linarith)
    · rw [← hmod, mul_comm (p' / q₁) q₁, Nat.div_add_mod]
  calc S.card
    _ = (S.image Prod.fst).card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro a ha b hb hab
        have := (h_inj a ha).2 b hb hab
        ext <;> assumption
    _ ≤ ((Finset.range d).image (fun u => u * q₁ + p₀ % q₁)).card := Finset.card_le_card h_sub_img
    _ ≤ (Finset.range d).card := Finset.card_image_le
    _ = d := Finset.card_range d

private lemma volume_approxAddOrderOf_inter_le {ψ : ℕ → ℝ} (hψ_nonneg : ∀ q, 0 ≤ ψ q)
    (hψ_anti : AntitoneOn ψ (Set.Ici 1)) {q r : ℕ} (hq : 1 ≤ q) (hqr : q < r)
    (hψq_lt : ψ q < 1 / 4) :
    volume (approxAddOrderOf UnitAddCircle q (ψ q / q) ∩
        approxAddOrderOf UnitAddCircle r (ψ r / r)) ≤
      ENNReal.ofReal (8 * ψ q * ψ r) := by
  rcases eq_or_lt_of_le (hψ_nonneg r) with hr0 | hr_pos
  · have h_emp : approxAddOrderOf UnitAddCircle r (ψ r / r) = ∅ := by
      ext y
      simp only [mem_approx_add_orderOf_iff, ← hr0, zero_div, Metric.mem_ball,
        mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
      exact fun _ _ => dist_nonneg
    rw [h_emp, inter_empty, measure_empty]
    simp
  have hq_pos : 0 < q := hq
  have hr_pos' : 0 < r := by omega
  have hq_rpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hr_rpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos'
  have hψr_le : ψ r ≤ ψ q := hψ_anti (by simp; omega) (by simp; omega) hqr.le
  have hψq_pos : 0 < ψ q := lt_of_lt_of_le hr_pos hψr_le
  let Sq := (Finset.range q).filter (fun p => Nat.Coprime p q)
  let Sr := (Finset.range r).filter (fun s => Nat.Coprime s r)
  let Pairs := (Sq ×ˢ Sr).filter fun ps =>
    dist (↑((ps.1 : ℝ) / q) : UnitAddCircle) (↑((ps.2 : ℝ) / r) : UnitAddCircle) <
      ψ q / q + ψ r / r
  have h_sub : approxAddOrderOf UnitAddCircle q (ψ q / q) ∩
      approxAddOrderOf UnitAddCircle r (ψ r / r) ⊆
      ⋃ ps ∈ Pairs, Metric.ball (↑((ps.2 : ℝ) / r) : UnitAddCircle) (ψ r / r) := by
    intro y ⟨hyq, hyr⟩
    rw [UnitAddCircle.mem_approxAddOrderOf_iff hq_pos] at hyq
    rw [UnitAddCircle.mem_approxAddOrderOf_iff hr_pos'] at hyr
    obtain ⟨p, hp, hcop_p, hyp⟩ := hyq
    obtain ⟨s, hs, hcop_s, hys⟩ := hyr
    rw [mem_iUnion₂]
    refine ⟨(p, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hcop_p⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hcop_s⟩⟩, ?_⟩, ?_⟩
    · rw [← dist_eq_norm] at hyp hys
      exact (dist_triangle_left _ _ _).trans_lt (add_lt_add hyp hys)
    · simpa [Metric.mem_ball, dist_eq_norm] using hys
  let M : ℝ := 2 * (r : ℝ) * ψ q
  have hM_pos : 0 < M := by positivity
  let d : ℕ := Nat.gcd q r
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hq_pos
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let K_int : ℤ := Int.floor (M / d)
  let Tset : Finset ℤ := (Finset.Icc (-K_int) K_int).erase 0
  have h_pairs_sub : Pairs ⊆
      Tset.biUnion fun t => (Finset.range q ×ˢ Finset.range r).filter
        (fun ps : ℕ × ℕ => ((ps.1 : ℤ) * r - (ps.2 : ℤ) * q - (d : ℤ) * t) % ((q : ℤ) * r) = 0) := by
    intro ⟨p, s⟩ hps
    dsimp [Pairs, Sq, Sr] at hps
    have hps_mem := Finset.mem_filter.mp hps
    have hps_prod := Finset.mem_product.mp hps_mem.1
    have hp_mem := Finset.mem_filter.mp hps_prod.1
    have hs_mem := Finset.mem_filter.mp hps_prod.2
    have hp_lt : p < q := Finset.mem_range.mp hp_mem.1
    have hs_lt : s < r := Finset.mem_range.mp hs_mem.1
    have h_dist := hps_mem.2
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq' (hp := one_pos)] at h_dist
    have h1 : (1 : ℝ)⁻¹ = 1 := inv_one
    simp only [one_mul, h1] at h_dist
    let k : ℤ := round ((p : ℝ) / q - (s : ℝ) / r)
    let m : ℤ := (p : ℤ) * r - (s : ℤ) * q - k * ((q : ℤ) * r)
    have hm_ne : m ≠ 0 := by
      intro hm0
      have h_eq_rat : (↑((p : ℝ) / q) : UnitAddCircle) = ↑((s : ℝ) / r) := by
        rw [QuotientAddGroup.eq_iff_sub_mem]
        have h_sub_eq : (p : ℝ) / q - (s : ℝ) / r = (k : ℝ) := by
          have : (m : ℝ) = 0 := by exact_mod_cast hm0
          dsimp [m] at this
          push_cast at this
          field_simp [hq_rpos.ne', hr_rpos.ne']
          linarith
        rw [h_sub_eq]
        exact ⟨k, by simp⟩
      have h_ord1 : addOrderOf (↑((p : ℝ) / q) : UnitAddCircle) = q := by
        simpa using AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) hq_pos hp_mem.2
      have h_ord2 : addOrderOf (↑((s : ℝ) / r) : UnitAddCircle) = r := by
        simpa using AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) hr_pos' hs_mem.2
      rw [h_eq_rat, h_ord2] at h_ord1
      omega
    have hm_abs : |(m : ℝ)| < M := by
      have h_eq : (p : ℝ) / q - (s : ℝ) / r - (k : ℝ) = (m : ℝ) / ((q : ℝ) * r) := by
        dsimp [m]; push_cast; field_simp [hq_rpos.ne', hr_rpos.ne']
      change |(p : ℝ) / q - (s : ℝ) / r - (k : ℝ)| < _ at h_dist
      rw [h_eq, abs_div, abs_of_pos (mul_pos hq_rpos hr_rpos), div_lt_iff₀ (mul_pos hq_rpos hr_rpos)] at h_dist
      have h_rhs : (ψ q / q + ψ r / r) * ((q : ℝ) * r) ≤ M := by
        have h_eq1 : (ψ q / q + ψ r / r) * ((q : ℝ) * r) = r * ψ q + q * ψ r := by
          field_simp [hq_rpos.ne', hr_rpos.ne']
        have h_le2 : (q : ℝ) * ψ r ≤ r * ψ q := by
          have : (q : ℝ) ≤ r := by exact_mod_cast hqr.le
          exact mul_le_mul this hψr_le hr_pos.le hr_rpos.le
        rw [h_eq1]
        dsimp [M]
        linarith
      exact h_dist.trans_le h_rhs
    have hd_dvd_m : (d : ℤ) ∣ m := by
      have hdq : (d : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q r)
      have hdr : (d : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q r)
      dsimp [m]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hdr _) (dvd_mul_of_dvd_right hdq _))
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdq _) _)
    obtain ⟨t, ht⟩ := hd_dvd_m
    have ht_ne : t ≠ 0 := by
      intro ht0; subst ht0; simp at ht; exact hm_ne ht
    have ht_abs : |t| ≤ K_int := by
      have ht_r : |(t : ℝ)| < M / d := by
        rw [lt_div_iff₀ hd_rpos]
        have : |(m : ℝ)| = |(t : ℝ)| * d := by
          rw [ht, Int.cast_mul, abs_mul, show |((d : ℤ) : ℝ)| = d from by simp, mul_comm]
        linarith
      have h_le_floor : |t| ≤ K_int := Int.le_floor.mpr (by exact_mod_cast ht_r.le)
      exact h_le_floor
    rw [Finset.mem_biUnion]
    refine ⟨t, Finset.mem_erase.mpr ⟨ht_ne, Finset.mem_Icc.mpr (abs_le.mp ht_abs)⟩, ?_⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨hp_lt, hs_lt⟩, ?_⟩
    rw [← ht]
    have h_mod : ((p : ℤ) * r - (s : ℤ) * q - m) % ((q : ℤ) * r) = 0 := by
      have : (p : ℤ) * r - (s : ℤ) * q - m = k * ((q : ℤ) * r) := by dsimp [m]; ring
      rw [this, Int.mul_emod_left]
    exact h_mod
  have h_card_T : (Tset.card : ℝ) ≤ 2 * (M / d) := by
    have h_card_le : Tset.card ≤ 2 * K_int.toNat := by
      have hK_nonneg : 0 ≤ K_int := Int.floor_nonneg.mpr (div_nonneg hM_pos.le hd_rpos.le)
      have h_sub_T : Tset ⊆ (Finset.Icc (-K_int) K_int).erase 0 := Subset.rfl
      have h_icc_card : (Finset.Icc (-K_int) K_int).card = 2 * K_int.toNat + 1 := by
        rw [Int.card_Icc]
        omega
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-K_int) K_int :=
        Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hK_nonneg, hK_nonneg⟩
      rw [Finset.card_erase_of_mem h0_mem, h_icc_card]
      omega
    have hK_real : (K_int.toNat : ℝ) ≤ M / d := by
      have hK_nonneg : 0 ≤ K_int := Int.floor_nonneg.mpr (div_nonneg hM_pos.le hd_rpos.le)
      have : (K_int.toNat : ℝ) = (K_int : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hK_nonneg
      rw [this]
      exact Int.floor_le (M / d)
    calc (Tset.card : ℝ)
      _ ≤ (2 * K_int.toNat : ℕ) := by exact_mod_cast h_card_le
      _ = 2 * (K_int.toNat : ℝ) := by push_cast; ring
      _ ≤ 2 * (M / d) := by linarith
  have h_card_Pairs : (Pairs.card : ℝ) ≤ 2 * M := by
    have h1 : Pairs.card ≤ ∑ t ∈ Tset, ((Finset.range q ×ˢ Finset.range r).filter
        (fun ps : ℕ × ℕ => ((ps.1 : ℤ) * r - (ps.2 : ℤ) * q - (d : ℤ) * t) % ((q : ℤ) * r) = 0)).card :=
      (Finset.card_le_card h_pairs_sub).trans Finset.card_biUnion_le
    have h2 : (Pairs.card : ℝ) ≤ ∑ _t ∈ Tset, (d : ℝ) := by
      have h1r : (Pairs.card : ℝ) ≤ ∑ t ∈ Tset, (((Finset.range q ×ˢ Finset.range r).filter
          (fun ps : ℕ × ℕ => ((ps.1 : ℤ) * r - (ps.2 : ℤ) * q - (d : ℤ) * t) % ((q : ℤ) * r) = 0)).card : ℝ) := by
        exact_mod_cast h1
      refine h1r.trans (Finset.sum_le_sum fun t _ => ?_)
      exact_mod_cast card_pair_cong_le hq_pos hr_pos' ((d : ℤ) * t)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    calc (Pairs.card : ℝ)
      _ ≤ (Tset.card : ℝ) * d := h2
      _ ≤ (2 * (M / d)) * d := mul_le_mul_of_nonneg_right h_card_T hd_rpos.le
      _ = 2 * M := by field_simp [hd_rpos.ne']
  have h_ball : ∀ ps : ℕ × ℕ,
      volume (Metric.ball (↑((ps.2 : ℝ) / r) : UnitAddCircle) (ψ r / r)) =
        ENNReal.ofReal (2 * (ψ r / r)) := fun ps => by
    rw [volume_ball_unitAddCircle _ (div_pos hr_pos hr_rpos), min_eq_right]
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos'
    have hψr_lt : ψ r < 1 / 4 :=
      (hψ_anti (by simp; omega) (by simp; omega) hqr.le).trans_lt hψq_lt
    rw [← mul_div_assoc, div_le_one hr_rpos]
    linarith
  calc volume (approxAddOrderOf UnitAddCircle q (ψ q / q) ∩
        approxAddOrderOf UnitAddCircle r (ψ r / r))
    _ ≤ volume (⋃ ps ∈ Pairs, Metric.ball (↑((ps.2 : ℝ) / r) : UnitAddCircle) (ψ r / r)) :=
        measure_mono h_sub
    _ ≤ ∑ ps ∈ Pairs, volume (Metric.ball (↑((ps.2 : ℝ) / r) : UnitAddCircle) (ψ r / r)) :=
        measure_biUnion_finset_le _ _
    _ = (Pairs.card : ℝ≥0∞) * ENNReal.ofReal (2 * (ψ r / r)) := by
        simp_rw [h_ball, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal (2 * (ψ r / r)) := by
        rw [← ENNReal.ofReal_natCast Pairs.card]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h_card_Pairs) (by simp)
    _ = ENNReal.ofReal (8 * ψ q * ψ r) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [M]
        field_simp [hr_rpos.ne']
        ring

private lemma chung_erdos_lower_bound {ι : Type*} (s : Finset ι)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i))
    (h_sum_pos : 0 < ∑ i ∈ s, (μ (E i)).toReal) :
    (∑ i ∈ s, (μ (E i)).toReal) ^ 2 /
      (∑ i ∈ s, ∑ j ∈ s, (μ (E i ∩ E j)).toReal) ≤
      (μ (⋃ i ∈ s, E i)).toReal := by
  let U : Set Ω := ⋃ i ∈ s, E i
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion s hE
  let Z : Ω → ℝ := fun x => ∑ i ∈ s, (E i).indicator (fun _ => (1 : ℝ)) x
  have hZ_int : Integrable Z μ := by
    refine integrable_finsetSum s fun i hi => ?_
    exact (integrable_const (1 : ℝ)).indicator (hE i hi)
  have h_int_Z : ∫ x, Z x ∂μ = ∑ i ∈ s, (μ (E i)).toReal := by
    rw [integral_finsetSum s (fun i hi => (integrable_const (1 : ℝ)).indicator (hE i hi))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_indicator (hE i hi), setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have h_int_Z_U : ∫ x in U, Z x ∂μ = ∑ i ∈ s, (μ (E i)).toReal := by
    rw [← h_int_Z]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
    dsimp [Z]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_of_notMem]
    exact fun hxi => hx (mem_biUnion hi hxi)
  have h_int_Z2 : ∫ x in U, (Z x) ^ 2 ∂μ = ∑ i ∈ s, ∑ j ∈ s, (μ (E i ∩ E j)).toReal := by
    have hZ2_eq : ∀ x, (Z x) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) x := by
      intro x
      dsimp [Z]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hxi : x ∈ E i <;> by_cases hxj : x ∈ E j <;>
        simp [Set.indicator, hxi, hxj]
    have hZ2_int : Integrable (fun x => (Z x) ^ 2) μ := by
      simp_rw [hZ2_eq]
      refine integrable_finsetSum s fun i hi => integrable_finsetSum s fun j hj => ?_
      exact (integrable_const (1 : ℝ)).indicator ((hE i hi).inter (hE j hj))
    have h_all : ∫ x, (Z x) ^ 2 ∂μ = ∑ i ∈ s, ∑ j ∈ s, (μ (E i ∩ E j)).toReal := by
      simp_rw [hZ2_eq]
      rw [integral_finsetSum s (fun i hi => integrable_finsetSum s fun j hj =>
        (integrable_const (1 : ℝ)).indicator ((hE i hi).inter (hE j hj)))]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum s (fun j hj =>
        (integrable_const (1 : ℝ)).indicator ((hE i hi).inter (hE j hj)))]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_indicator ((hE i hi).inter (hE j hj)), setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]
    rw [← h_all, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have hZx : Z x = 0 := Finset.sum_eq_zero fun i hi =>
      Set.indicator_of_notMem (fun hxi => hx (mem_biUnion hi hxi)) _
    simp [hZx]
  have hU_pos : 0 < (μ U).toReal := by
    by_contra h0
    have hU0 : (μ U).toReal = 0 := le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg
    have hU_null : μ U = 0 := (ENNReal.toReal_eq_zero_iff (μ U)).mp hU0 |>.resolve_right
      (measure_ne_top μ U)
    have h_zero : ∫ x in U, Z x ∂μ = 0 := by rw [Measure.restrict_eq_zero.mpr hU_null]; simp
    linarith [h_int_Z_U]
  have hZ2_int_U : IntegrableOn (fun x => (Z x) ^ 2) U μ := by
    have hZ2_eq : ∀ x, (Z x) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) x := by
      intro x
      dsimp [Z]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hxi : x ∈ E i <;> by_cases hxj : x ∈ E j <;> simp [Set.indicator, hxi, hxj]
    simp_rw [hZ2_eq]
    exact (integrable_finsetSum s fun i hi => integrable_finsetSum s fun j hj =>
      (integrable_const (1 : ℝ)).indicator ((hE i hi).inter (hE j hj))).integrableOn
  let c : ℝ := (∑ i ∈ s, (μ (E i)).toReal) / (μ U).toReal
  have h_sq_nonneg : 0 ≤ ∫ x in U, (Z x - c) ^ 2 ∂μ :=
    setIntegral_nonneg hU_meas fun x _ => sq_nonneg _
  have h_expand : ∫ x in U, (Z x - c) ^ 2 ∂μ =
      (∫ x in U, (Z x) ^ 2 ∂μ) - 2 * c * (∫ x in U, Z x ∂μ) + c ^ 2 * (μ U).toReal := by
    have h_eq : (fun x => (Z x - c) ^ 2) = fun x => (Z x) ^ 2 - 2 * c * Z x + c ^ 2 := by
      ext x; ring
    have h_sub_int : IntegrableOn (fun x => Z x ^ 2 - 2 * c * Z x) U μ :=
      hZ2_int_U.sub (hZ_int.integrableOn.const_mul (2 * c))
    have h_add_eq : ∫ x in U, (Z x ^ 2 - 2 * c * Z x + c ^ 2) ∂μ =
        (∫ x in U, (Z x ^ 2 - 2 * c * Z x) ∂μ) + ∫ x in U, c ^ 2 ∂μ :=
      integral_add h_sub_int (integrableOn_const (hs := measure_ne_top μ U))
    have h_sub_eq : ∫ x in U, (Z x ^ 2 - 2 * c * Z x) ∂μ =
        (∫ x in U, Z x ^ 2 ∂μ) - ∫ x in U, (2 * c * Z x) ∂μ :=
      integral_sub hZ2_int_U (hZ_int.integrableOn.const_mul (2 * c))
    rw [h_eq, h_add_eq, h_sub_eq, integral_const_mul, setIntegral_const, smul_eq_mul,
      Measure.real_def]
    ring
  rw [h_expand, h_int_Z_U, h_int_Z2] at h_sq_nonneg
  have h_simp : (∑ i ∈ s, ∑ j ∈ s, (μ (E i ∩ E j)).toReal) -
      (∑ i ∈ s, (μ (E i)).toReal) ^ 2 / (μ U).toReal ≥ 0 := by
    have h_alg : 2 * c * (∑ i ∈ s, (μ (E i)).toReal) - c ^ 2 * (μ U).toReal =
        (∑ i ∈ s, (μ (E i)).toReal) ^ 2 / (μ U).toReal := by
      dsimp [c]
      field_simp [hU_pos.ne']
      ring
    linarith
  have h_den_pos : 0 < ∑ i ∈ s, ∑ j ∈ s, (μ (E i ∩ E j)).toReal := by
    have : (∑ i ∈ s, (μ (E i)).toReal) ^ 2 / (μ U).toReal > 0 := div_pos (sq_pos_of_pos h_sum_pos) hU_pos
    linarith
  rw [div_le_iff₀ h_den_pos]
  have h_mul := mul_le_mul_of_nonneg_right (show (∑ i ∈ s, (μ (E i)).toReal) ^ 2 / (μ U).toReal ≤
    ∑ i ∈ s, ∑ j ∈ s, (μ (E i ∩ E j)).toReal by linarith) hU_pos.le
  rw [div_mul_cancel₀ _ hU_pos.ne'] at h_mul
  linarith

/-- **Khinchin's theorem (divergence part)**: if `ψ : ℕ → ℝ` is nonnegative, antitone on
`{q | 1 ≤ q}`, and `¬ Summable ψ` (i.e. `∑' q, ψ q = ∞`), then the set of
`ψ`-well-approximable numbers in `[0, 1]` has Lebesgue measure `1`. -/
theorem khinchin_divergent {ψ : ℕ → ℝ} (hψ_nonneg : ∀ q, 0 ≤ ψ q)
    (hψ_anti : AntitoneOn ψ (Set.Ici 1)) (hψ_div : ¬ Summable ψ) :
    volume (wellApproxSet ψ) = 1 := by
  by_cases h_tend : Tendsto ψ atTop (𝓝 0)
  · have h_sub_Ioc : Set.Ioc (0 : ℝ) 1 ∩
        ((↑) : ℝ → UnitAddCircle) ⁻¹' addWellApproximable UnitAddCircle (fun q => ψ q / q) ⊆
        wellApproxSet ψ := by
      rintro x ⟨⟨hx0, hx1⟩, hx_app⟩
      refine ⟨⟨hx0.le, hx1⟩, ?_⟩
      change (x : UnitAddCircle) ∈ addWellApproximable UnitAddCircle (fun q => ψ q / q) at hx_app
      rw [UnitAddCircle.mem_addWellApproximable_iff] at hx_app
      refine hx_app.mono fun q hq => ?_
      obtain ⟨p, hp, _, h_norm⟩ := hq
      refine ⟨by omega, ?_⟩
      rw [← QuotientAddGroup.mk_sub, AddCircle.norm_eq' (hp := one_pos)] at h_norm
      have h1 : (1 : ℝ)⁻¹ = 1 := inv_one
      simp only [one_mul, h1] at h_norm
      let k : ℤ := round (x - (p : ℝ) / q)
      refine ⟨(p : ℤ) + k * q, ?_⟩
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h_eq : x - ((p : ℤ) + k * q : ℝ) / q = x - (p : ℝ) / q - (k : ℝ) := by
        field_simp [hq_ne]; push_cast; ring
      push_cast at h_eq ⊢
      rw [h_eq]
      exact h_norm
    have h_meas_eq : ∀ S : Set UnitAddCircle, MeasurableSet S →
        volume (Set.Ioc (0 : ℝ) 1 ∩ ((↑) : ℝ → UnitAddCircle) ⁻¹' S) = volume S := by
      intro S hS
      rw [inter_comm]
      have h_fd := isAddFundamentalDomain_Ioc' (T := (1 : ℝ)) zero_lt_one (0 : ℝ)
      have h_res := h_fd.addProjection_respects_measure_apply (volume : Measure UnitAddCircle) hS
      rw [zero_add] at h_res
      exact h_res.symm
    have h_meas_W : MeasurableSet (addWellApproximable UnitAddCircle (fun q => ψ q / q)) := by
      change MeasurableSet (blimsup (fun q => approxAddOrderOf UnitAddCircle q (ψ q / q)) atTop
        fun q => 0 < q)
      rw [blimsup_eq_iInf_biSup_of_nat]
      refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
      exact Metric.isOpen_thickening.measurableSet
    suffices h_full : volume (addWellApproximable UnitAddCircle (fun q => ψ q / q)) = 1 by
      have h_le1 : volume (wellApproxSet ψ) ≤ 1 := by
        calc volume (wellApproxSet ψ)
          _ ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono (fun _ hx => hx.1)
          _ = 1 := by simp [Real.volume_Icc]
      have h_ge1 : 1 ≤ volume (wellApproxSet ψ) := by
        calc (1 : ℝ≥0∞)
          _ = volume (addWellApproximable UnitAddCircle (fun q => ψ q / q)) := h_full.symm
          _ = volume (Set.Ioc (0 : ℝ) 1 ∩
                ((↑) : ℝ → UnitAddCircle) ⁻¹' addWellApproximable UnitAddCircle (fun q => ψ q / q)) :=
              (h_meas_eq _ h_meas_W).symm
          _ ≤ volume (wellApproxSet ψ) := measure_mono h_sub_Ioc
      exact le_antisymm h_le1 h_ge1
    have h_tend_div : Tendsto (fun q : ℕ => ψ q / q) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with q _
        exact div_nonneg (hψ_nonneg q) (Nat.cast_nonneg q)
      · filter_upwards [eventually_ge_atTop 1] with q hq
        exact div_le_self (hψ_nonneg q) (by exact_mod_cast hq)
    rcases AddCircle.addWellApproximable_ae_empty_or_univ (T := (1 : ℝ)) (fun q => ψ q / q) h_tend_div with
      h_empty | h_univ
    · exfalso
      have hW_zero : volume (addWellApproximable UnitAddCircle (fun q => ψ q / q)) = 0 := by
        simpa using ae_iff.mp h_empty
      rw [Metric.tendsto_atTop] at h_tend
      obtain ⟨N₀, hN₀⟩ := h_tend (1 / 4) (by norm_num)
      let N₁ : ℕ := max N₀ 1
      have h_lt_quarter : ∀ q ≥ N₁, ψ q < 1 / 4 := fun q hq => by
        have h1 := hN₀ q (le_trans (le_max_left _ _) hq)
        have h2 : |ψ q - 0| < 1 / 4 := by simpa [Real.dist_eq] using h1
        rw [sub_zero, abs_of_nonneg (hψ_nonneg q)] at h2
        exact h2
      let E : ℕ → Set UnitAddCircle := fun q => approxAddOrderOf UnitAddCircle q (ψ q / q)
      have hE_meas : ∀ q, MeasurableSet (E q) := fun q => Metric.isOpen_thickening.measurableSet
      have h_unbounded : ∀ B : ℝ, ∃ N : ℕ, B ≤ ∑ q ∈ Finset.range N, ψ q := by
        intro B
        by_contra h_bdd
        push Not at h_bdd
        exact hψ_div (summable_of_sum_range_le hψ_nonneg fun N => (h_bdd N).le)
      have h_tail_ge : ∀ M ≥ N₁, ENNReal.ofReal (1 / 33) ≤ volume (⋃ q ≥ M, E q) := by
        intro M hM
        let C_M : ℝ := ∑ q ∈ Finset.range M, ψ q
        have hC_nonneg : 0 ≤ C_M := Finset.sum_nonneg fun q _ => hψ_nonneg q
        obtain ⟨N, hN_ge⟩ := h_unbounded (5 * C_M + 4)
        have hN_gt_M : M ≤ N := by
          by_contra hlt
          push Not at hlt
          have h1 : ∑ q ∈ Finset.range N, ψ q ≤ C_M :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt.le) fun q _ _ => hψ_nonneg q
          linarith
        let s := Finset.Ico M N
        have h_sum_ψ : 4 * C_M + 4 ≤ ∑ q ∈ s, ψ q := by
          have h_split : ∑ q ∈ Finset.range N, ψ q = C_M + ∑ q ∈ s, ψ q := by
            dsimp [C_M, s]
            rw [← Finset.sum_range_add_sum_Ico _ hN_gt_M]
          linarith
        have h_sum_E : ∑ q ∈ s, (volume (E q)).toReal ≥
            (∑ q ∈ Finset.Icc 1 (N - 1), ψ q) - 2 * ∑ q ∈ Finset.Icc 1 (M - 1), ψ q := by
          have h_eq_E : ∑ q ∈ s, (volume (E q)).toReal =
              2 * ∑ q ∈ s, ((q.totient : ℝ) / q) * ψ q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hqM : M ≤ q := (Finset.mem_Ico.mp hq).1
            have hq1 : 1 ≤ q := le_trans (le_trans (le_max_right N₀ 1) hM) hqM
            rw [volume_approxAddOrderOf_eq hq1 (hψ_nonneg q) (h_lt_quarter q (le_trans hM hqM)),
              ENNReal.toReal_ofReal (mul_nonneg
                (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                (hψ_nonneg q))]
            ring
          rw [h_eq_E]
          have h_s_eq : Finset.Icc 1 (N - 1) = Finset.Icc 1 (M - 1) ∪ s := by
            ext q; simp only [Finset.mem_Icc, Finset.mem_union, s, Finset.mem_Ico]
            have hM1 : 1 ≤ M := le_trans (le_max_right N₀ 1) hM
            omega
          have h_disj_s : Disjoint (Finset.Icc 1 (M - 1)) s := by
            rw [Finset.disjoint_left]
            intro q hq1 hq2
            simp only [Finset.mem_Icc, s, Finset.mem_Ico] at hq1 hq2
            omega
          have h_split_tot : ∑ q ∈ Finset.Icc 1 (N - 1), ((q.totient : ℝ) / q) * ψ q =
              (∑ q ∈ Finset.Icc 1 (M - 1), ((q.totient : ℝ) / q) * ψ q) +
                ∑ q ∈ s, ((q.totient : ℝ) / q) * ψ q := by
            rw [h_s_eq, Finset.sum_union h_disj_s]
          have h_tot_le : ∑ q ∈ Finset.Icc 1 (M - 1), ((q.totient : ℝ) / q) * ψ q ≤
              ∑ q ∈ Finset.Icc 1 (M - 1), ψ q := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
            have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
            have h_le1 : (q.totient : ℝ) / q ≤ 1 := by
              rw [div_le_one hq_pos]
              exact_mod_cast Nat.totient_le q
            exact mul_le_of_le_one_left (hψ_nonneg q) h_le1
          have h_tot_ge := sum_totient_mul_ge hψ_nonneg hψ_anti (N - 1)
          linarith
        have h_sum_ψ_ge : ∑ q ∈ s, ψ q ≤ ∑ q ∈ Finset.Icc 1 (N - 1), ψ q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hψ_nonneg q
          intro q hq
          simp only [s, Finset.mem_Ico] at hq
          have hM1 : 1 ≤ M := le_trans (le_max_right N₀ 1) hM
          exact Finset.mem_Icc.mpr ⟨le_trans hM1 hq.1, by omega⟩
        have h_CM_ge : ∑ q ∈ Finset.Icc 1 (M - 1), ψ q ≤ C_M := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hψ_nonneg q
          intro q hq
          simp only [Finset.mem_Icc] at hq
          exact Finset.mem_range.mpr (by omega)
        have h_S_ge_half : (1 / 2 : ℝ) * ∑ q ∈ s, ψ q ≤ ∑ q ∈ s, (volume (E q)).toReal := by
          linarith
        have h_S_ge_one : 1 ≤ ∑ q ∈ s, (volume (E q)).toReal := by linarith
        have h_inter_sum : ∑ q ∈ s, ∑ r ∈ s, (volume (E q ∩ E r)).toReal ≤
            (∑ q ∈ s, (volume (E q)).toReal) + 8 * (∑ q ∈ s, ψ q) ^ 2 := by
          have h_pair : ∀ q ∈ s, ∀ r ∈ s, (volume (E q ∩ E r)).toReal ≤
              (if q = r then (volume (E q)).toReal else 8 * ψ q * ψ r) := by
            intro q hq r hr
            rcases lt_trichotomy q r with hqr | rfl | hrq
            · simp only [hqr.ne, ↓reduceIte]
              have hqM : M ≤ q := (Finset.mem_Ico.mp hq).1
              have hq1 : 1 ≤ q := le_trans (le_trans (le_max_right N₀ 1) hM) hqM
              have h_le := volume_approxAddOrderOf_inter_le hψ_nonneg hψ_anti hq1 hqr
                (h_lt_quarter q (le_trans hM hqM))
              calc (volume (E q ∩ E r)).toReal
                _ ≤ (ENNReal.ofReal (8 * ψ q * ψ r)).toReal :=
                    ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le
                _ = 8 * ψ q * ψ r :=
                    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) (hψ_nonneg q)) (hψ_nonneg r))
            · simp
            · simp only [hrq.ne', ↓reduceIte]
              have hrM : M ≤ r := (Finset.mem_Ico.mp hr).1
              have hr1 : 1 ≤ r := le_trans (le_trans (le_max_right N₀ 1) hM) hrM
              have h_le := volume_approxAddOrderOf_inter_le hψ_nonneg hψ_anti hr1 hrq
                (h_lt_quarter r (le_trans hM hrM))
              rw [inter_comm]
              calc (volume (E r ∩ E q)).toReal
                _ ≤ (ENNReal.ofReal (8 * ψ r * ψ q)).toReal :=
                    ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le
                _ = 8 * ψ q * ψ r := by
                    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) (hψ_nonneg r)) (hψ_nonneg q))]
                    ring
          calc ∑ q ∈ s, ∑ r ∈ s, (volume (E q ∩ E r)).toReal
            _ ≤ ∑ q ∈ s, ∑ r ∈ s, (if q = r then (volume (E q)).toReal else 8 * ψ q * ψ r) :=
                Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => h_pair q hq r hr
            _ ≤ ∑ q ∈ s, ∑ r ∈ s, ((if q = r then (volume (E q)).toReal else 0) + 8 * ψ q * ψ r) := by
                refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
                split_ifs
                · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (hψ_nonneg q)) (hψ_nonneg r))
                · exact le_add_of_nonneg_left le_rfl
            _ = (∑ q ∈ s, (volume (E q)).toReal) + 8 * (∑ q ∈ s, ψ q) ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
                congr 1
                · refine Finset.sum_congr rfl fun q hq => ?_
                  simp [hq]
                · rw [sq, Finset.sum_mul]
                  simp_rw [Finset.mul_sum]
                  simp only [mul_assoc]
        have h_den_le : ∑ q ∈ s, ∑ r ∈ s, (volume (E q ∩ E r)).toReal ≤
            33 * (∑ q ∈ s, (volume (E q)).toReal) ^ 2 := by
          have h1 : (∑ q ∈ s, (volume (E q)).toReal) ≤ (∑ q ∈ s, (volume (E q)).toReal) ^ 2 := by
            nlinarith
          have h_mul : ∑ q ∈ s, ψ q ≤ 2 * ∑ q ∈ s, (volume (E q)).toReal := by linarith
          have h_nonneg : 0 ≤ ∑ q ∈ s, ψ q := Finset.sum_nonneg fun q _ => hψ_nonneg q
          have h2 : (∑ q ∈ s, ψ q) ^ 2 ≤ 4 * (∑ q ∈ s, (volume (E q)).toReal) ^ 2 := by
            nlinarith
          linarith
        have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp [AddCircle.measure_univ]⟩
        have h_ce := chung_erdos_lower_bound s volume E (fun q _ => hE_meas q) (by linarith)
        have h_den_pos : 0 < ∑ q ∈ s, ∑ r ∈ s, (volume (E q ∩ E r)).toReal := by
          have h_diag : ∑ q ∈ s, (volume (E q)).toReal ≤
              ∑ q ∈ s, ∑ r ∈ s, (volume (E q ∩ E r)).toReal := by
            refine Finset.sum_le_sum fun q hq => ?_
            calc (volume (E q)).toReal
              _ = (volume (E q ∩ E q)).toReal := by rw [inter_self]
              _ ≤ ∑ r ∈ s, (volume (E q ∩ E r)).toReal :=
                  Finset.single_le_sum (f := fun r => (volume (E q ∩ E r)).toReal)
                    (fun r _ => ENNReal.toReal_nonneg) hq
          linarith
        have h_lb_s : (1 / 33 : ℝ) ≤ (volume (⋃ q ∈ s, E q)).toReal := by
          have h1 : (1 / 33 : ℝ) ≤ (∑ q ∈ s, (volume (E q)).toReal) ^ 2 /
              (∑ q ∈ s, ∑ r ∈ s, (volume (E q ∩ E r)).toReal) := by
            rw [le_div_iff₀ h_den_pos]
            linarith
          exact h1.trans h_ce
        have h_sub_union : ⋃ q ∈ s, E q ⊆ ⋃ q ≥ M, E q := by
          refine iUnion₂_subset fun q hq => ?_
          exact subset_iUnion_of_subset q (subset_iUnion_of_subset (Finset.mem_Ico.mp hq).1 Subset.rfl)
        have h_real_le : (1 / 33 : ℝ) ≤ (volume (⋃ q ≥ M, E q)).toReal :=
          h_lb_s.trans (ENNReal.toReal_mono (measure_ne_top volume _) (measure_mono h_sub_union))
        rw [← ENNReal.ofReal_toReal (measure_ne_top volume (⋃ q ≥ M, E q))]
        exact ENNReal.ofReal_le_ofReal h_real_le
      have h_eq_inter : addWellApproximable UnitAddCircle (fun q => ψ q / q) =
          ⋂ M : ℕ, ⋃ q ≥ M + N₁, E q := by
        change blimsup E atTop (fun q => 0 < q) = ⋂ M : ℕ, ⋃ q ≥ M + N₁, E q
        rw [blimsup_eq_iInf_biSup_of_nat]
        ext x
        simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop]
        constructor
        · intro hx M
          obtain ⟨q, ⟨_, hqM⟩, hqx⟩ := hx (M + N₁)
          exact ⟨q, hqM, hqx⟩
        · intro hx N
          obtain ⟨q, hqM, hqx⟩ := hx N
          have hq1 : 0 < q := lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
            (le_trans le_add_self hqM)
          exact ⟨q, ⟨hq1, le_trans le_self_add hqM⟩, hqx⟩
      have h_anti_tail : Antitone (fun M : ℕ => ⋃ q ≥ M + N₁, E q) := by
        intro M₁ M₂ hM x hx
        simp only [mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨q, hq, hqx⟩ := hx
        exact ⟨q, le_trans (Nat.add_le_add_right hM N₁) hq, hqx⟩
      have h_meas_tail : ∀ M : ℕ, MeasurableSet (⋃ q ≥ M + N₁, E q) := fun M =>
        MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => hE_meas q
      have h_inter_meas : volume (⋂ M : ℕ, ⋃ q ≥ M + N₁, E q) =
          ⨅ M : ℕ, volume (⋃ q ≥ M + N₁, E q) :=
        h_anti_tail.measure_iInter (fun M => (h_meas_tail M).nullMeasurableSet)
          ⟨0, measure_ne_top volume _⟩
      have h_pos : ENNReal.ofReal (1 / 33) ≤ volume (addWellApproximable UnitAddCircle (fun q => ψ q / q)) := by
        rw [h_eq_inter, h_inter_meas]
        exact le_iInf fun M => h_tail_ge (M + N₁) le_add_self
      rw [hW_zero] at h_pos
      simp at h_pos
    · have h_compl : volume (addWellApproximable UnitAddCircle (fun q => ψ q / q))ᶜ = 0 :=
        ae_iff.mp h_univ
      have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp [AddCircle.measure_univ]⟩
      have h_c := measure_compl h_meas_W (measure_ne_top volume _)
      rw [h_compl, measure_univ] at h_c
      have h_le1 : volume (addWellApproximable UnitAddCircle (fun q => ψ q / q)) ≤ 1 := by
        calc volume (addWellApproximable UnitAddCircle (fun q => ψ q / q))
          _ ≤ volume (Set.univ : Set UnitAddCircle) := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      exact le_antisymm h_le1 (tsub_eq_zero_iff_le.mp h_c.symm)
  · have h_pos_lb : ∃ c > 0, ∀ q ≥ 1, c ≤ ψ q := by
      by_contra h_all
      push Not at h_all
      apply h_tend
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN1, hN_lt⟩ := h_all ε hε
      refine ⟨N, fun q hq => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hψ_nonneg q)]
      exact (hψ_anti hN1 (by simp only [Set.mem_Ici]; omega) hq).trans_lt hN_lt
    obtain ⟨c, hc, hc_le⟩ := h_pos_lb
    have h_sub : Set.Icc (0 : ℝ) 1 ∩ { x : ℝ | Irrational x } ⊆ wellApproxSet ψ := by
      rintro x ⟨hx_Icc, hx_irr⟩
      refine ⟨hx_Icc, ?_⟩
      have h_inf := (Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational x).mpr hx_irr
      rw [Set.infinite_iff_exists_gt]
      intro N
      let D : ℕ := max N (Nat.ceil (1 / c) + 1)
      let F : Finset ℚ := (Finset.Icc 1 D).biUnion fun d =>
        (Finset.Icc ⌊(x - 1) * d⌋ ⌈(x + 1) * d⌉).image fun num : ℤ => (num : ℚ) / d
      have h_fin_sub : { q : ℚ | |x - q| < 1 / (q.den : ℝ) ^ 2 ∧ q.den ≤ D } ⊆ (F : Set ℚ) := by
        intro q ⟨hq_lt, hq_den⟩
        have hq_pos : 0 < q.den := q.pos
        have hq_rpos : (0 : ℝ) < q.den := Nat.cast_pos.mpr hq_pos
        have h_lt1 : |x - q| < 1 := by
          refine hq_lt.trans_le ?_
          rw [div_le_one (sq_pos_of_pos hq_rpos)]
          have : (1 : ℝ) ≤ q.den := by exact_mod_cast hq_pos
          nlinarith
        have h_num_lo : ⌊(x - 1) * q.den⌋ ≤ q.num := by
          refine Int.floor_le_iff.mpr ?_
          have h1 : x - 1 < q := by linarith [(abs_lt.mp h_lt1).2]
          have h2 : (q : ℝ) = (q.num : ℝ) / q.den := by rw [Rat.cast_def]
          rw [h2, lt_div_iff₀ hq_rpos] at h1
          have h3 : ((q.num : ℤ) + 1 : ℝ) = (q.num : ℝ) + 1 := by ring
          linarith
        have h_num_hi : q.num ≤ ⌈(x + 1) * q.den⌉ := by
          refine Int.le_ceil_iff.mpr ?_
          have h1 : (q : ℝ) < x + 1 := by linarith [(abs_lt.mp h_lt1).1]
          have h2 : (q : ℝ) = (q.num : ℝ) / q.den := by rw [Rat.cast_def]
          rw [h2, div_lt_iff₀ hq_rpos] at h1
          have h3 : ((q.num : ℤ) - 1 : ℝ) = (q.num : ℝ) - 1 := by ring
          linarith
        rw [Finset.mem_coe, Finset.mem_biUnion]
        refine ⟨q.den, Finset.mem_Icc.mpr ⟨hq_pos, hq_den⟩, Finset.mem_image.mpr ?_⟩
        refine ⟨q.num, Finset.mem_Icc.mpr ⟨h_num_lo, h_num_hi⟩, ?_⟩
        exact Rat.num_div_den q
      have h_exists_q : ∃ q ∈ { q : ℚ | |x - q| < 1 / (q.den : ℝ) ^ 2 }, D < q.den := by
        by_contra h_none
        push Not at h_none
        have h_sub_F : { q : ℚ | |x - q| < 1 / (q.den : ℝ) ^ 2 } ⊆ (F : Set ℚ) :=
          fun q hq => h_fin_sub ⟨hq, h_none q hq⟩
        exact h_inf (F.finite_toSet.subset h_sub_F)
      obtain ⟨q, hq_lt, hq_gt_D⟩ := h_exists_q
      have hq_gt_N : N < q.den := lt_of_le_of_lt (le_max_left _ _) hq_gt_D
      have hq_gt_c : 1 / c < q.den := by
        have h1 : (Nat.ceil (1 / c) : ℝ) < q.den := by
          exact_mod_cast lt_of_le_of_lt (le_trans (Nat.le_succ _) (le_max_right N _)) hq_gt_D
        exact (Nat.le_ceil (1 / c)).trans_lt h1
      refine ⟨q.den, ⟨q.pos, q.num, ?_⟩, hq_gt_N⟩
      have hq_rpos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
      have h_q_eq : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
      rw [← h_q_eq]
      refine hq_lt.trans_le ?_
      have h_c_le : c ≤ ψ q.den := hc_le q.den q.pos
      have h_inv : 1 / (q.den : ℝ) < c := (div_lt_iff₀ hq_rpos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hq_gt_c)
      calc 1 / (q.den : ℝ) ^ 2
        _ = (1 / (q.den : ℝ)) / q.den := by ring
        _ ≤ c / q.den := div_le_div_of_nonneg_right h_inv.le hq_rpos.le
        _ ≤ ψ q.den / q.den := div_le_div_of_nonneg_right h_c_le hq_rpos.le
    have h_le1 : volume (wellApproxSet ψ) ≤ 1 := by
      calc volume (wellApproxSet ψ)
        _ ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono (fun _ hx => hx.1)
        _ = 1 := by simp [Real.volume_Icc]
    have h_ge1 : 1 ≤ volume (wellApproxSet ψ) := by
      have h_null_rat : volume { x : ℝ | ¬ Irrational x } = 0 := by
        have h_eq : { x : ℝ | ¬ Irrational x } = Set.range ((↑) : ℚ → ℝ) := by
          ext x
          simp [Irrational]
        rw [h_eq]
        exact (Set.countable_range _).measure_zero volume
      have h_diff_null : volume (Set.Icc (0 : ℝ) 1 \ wellApproxSet ψ) = 0 := by
        refine measure_mono_null (fun x hx => ?_) h_null_rat
        intro hx_irr
        exact hx.2 (h_sub ⟨hx.1, hx_irr⟩)
      have h_Icc_le : volume (Set.Icc (0 : ℝ) 1) ≤ volume (wellApproxSet ψ) := by
        calc volume (Set.Icc (0 : ℝ) 1)
          _ ≤ volume (wellApproxSet ψ ∪ (Set.Icc (0 : ℝ) 1 \ wellApproxSet ψ)) :=
              measure_mono (fun x hx => by by_cases h : x ∈ wellApproxSet ψ <;> simp [h, hx])
          _ ≤ volume (wellApproxSet ψ) + volume (Set.Icc (0 : ℝ) 1 \ wellApproxSet ψ) :=
              measure_union_le _ _
          _ = volume (wellApproxSet ψ) := by rw [h_diff_null, add_zero]
      simpa [Real.volume_Icc] using h_Icc_le
    exact le_antisymm h_le1 h_ge1

/-- **Khinchin's theorem**: for a nonnegative function `ψ : ℕ → ℝ` that is antitone on
`{q | 1 ≤ q}`, `volume (wellApproxSet ψ) = 0` if `Summable ψ` and `1` otherwise. -/
theorem khinchin_theorem {ψ : ℕ → ℝ} (hψ_nonneg : ∀ q, 0 ≤ ψ q)
    (hψ_anti : AntitoneOn ψ (Set.Ici 1)) :
    (Summable ψ → volume (wellApproxSet ψ) = 0) ∧
      (¬ Summable ψ → volume (wellApproxSet ψ) = 1) :=
  ⟨khinchin_convergent hψ_nonneg, khinchin_divergent hψ_nonneg hψ_anti⟩

end Divergence

end KhinchinDiophantine
