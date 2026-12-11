module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tauber's theorems (Abelian and Tauberian theorems)

This file proves Tauber's first and second theorems (`Q2376918` in the Xerj Math observatory /
Mathlib 1000+ list) for real power series:

* `Tauberian.tauber_second`: **Tauber's second theorem (1897)** — if `a : ℕ → ℝ` satisfies
  `∀ r ∈ Set.Ico (0 : ℝ) 1, Summable (fun n => a n * r ^ n)`,
  `Filter.Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (n : ℝ) * a n) Filter.atTop (nhds 0)`,
  and `Filter.Tendsto (fun r => ∑' n, a n * r ^ n) (nhdsWithin 1 (Set.Iio 1)) (nhds L)`, then
  `Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, a n) Filter.atTop (nhds L)`.
* `Tauberian.tauber_first`: **Tauber's first theorem (1897)** — same conclusion under the
  classical `o(1 / n)` condition `Filter.Tendsto (fun n : ℕ => (n : ℝ) * a n) Filter.atTop (nhds 0)`.
* `Tauberian.hasSum_of_abel_of_tauber`: `HasSum a L` form of Tauber's first theorem.
-/

open Filter Topology

namespace Tauberian

/-- Cesàro mean lemma: if `b : ℕ → ℝ` tends to `0`, then
`N ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, |b n|` tends to `0`. -/
private lemma tendsto_cesaro_abs_zero {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, |b n|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hb (ε / 2) (half_pos hε)
  set S : ℝ := ∑ n ∈ Finset.range M, |b n|
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max (max M K) 1, fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNK : K ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : ∑ n ∈ Finset.range N, |b n| =
      (∑ n ∈ Finset.range M, |b n|) + ∑ n ∈ Finset.Ico M N, |b n| :=
    (Finset.sum_range_add_sum_Ico _ hNM).symm
  have htail : ∑ n ∈ Finset.Ico M N, |b n| ≤ ((N - M : ℕ) : ℝ) * (ε / 2) := by
    calc
      ∑ n ∈ Finset.Ico M N, |b n|
        ≤ ∑ _n ∈ Finset.Ico M N, (ε / 2) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 := hM n (Finset.mem_Ico.mp hn).1
          rw [Real.dist_eq, sub_zero] at h1
          exact le_of_lt h1
      _ = ((Finset.Ico M N).card : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N - M : ℕ) : ℝ) * (ε / 2) := by rw [Nat.card_Ico]
  have htail_le : ((N - M : ℕ) : ℝ) * (ε / 2) ≤ (N : ℝ) * (ε / 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (half_pos hε))
    exact_mod_cast Nat.sub_le N M
  have hhead_lt : S / (N : ℝ) < ε / 2 := by
    have hK_lt : 2 * S / ε < (N : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hNK)
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hε).mp hK_lt
    linarith
  have hnonneg : 0 ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, |b n| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hsplit, mul_add]
  have h1 : (1 / (N : ℝ)) * S = S / (N : ℝ) := by ring
  have h2 : (1 / (N : ℝ)) * ∑ n ∈ Finset.Ico M N, |b n| ≤ ε / 2 := by
    have hle := mul_le_mul_of_nonneg_left (le_trans htail htail_le)
      (by positivity : 0 ≤ 1 / (N : ℝ))
    have heq : (1 / (N : ℝ)) * ((N : ℝ) * (ε / 2)) = ε / 2 := by
      field_simp [ne_of_gt hN_pos]
    linarith
  linarith

/-- Elementary inequality: for `0 ≤ r ≤ 1` and `n : ℕ`, `1 - r ^ n ≤ n * (1 - r)`. -/
private lemma one_sub_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    1 - r ^ n ≤ (n : ℝ) * (1 - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
    nlinarith

/-- Elementary inequality: for `0 ≤ r ≤ 1` and `n : ℕ`, `n * r ^ n * (1 - r) ≤ 1 - r ^ n`. -/
private lemma mul_pow_mul_one_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    (n : ℝ) * r ^ n * (1 - r) ≤ 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hpow_le : r ^ n * r ≤ r ^ n := mul_le_of_le_one_right (pow_nonneg hr0 n) hr1
    have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have hmul : (n : ℝ) * (r ^ n * r) * (1 - r) ≤ (n : ℝ) * r ^ n * (1 - r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg n)) h1mr
    nlinarith

/-- For `0 ≤ r ≤ 1` and `n ≥ 1`, `0 ≤ (1 - r ^ n) / n - (1 - r ^ (n + 1)) / (n + 1) ≤ (1 - r) / n`. -/
private lemma one_sub_pow_div_sub_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (1 - r ^ n) / (n : ℝ) - (1 - r ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) ∧
      (1 - r ^ n) / (n : ℝ) - (1 - r ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) ≤ (1 - r) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : (1 - r ^ n) / (n : ℝ) - (1 - r ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) =
      (1 - r ^ n - (n : ℝ) * r ^ n * (1 - r)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    rw [pow_succ, Nat.cast_succ]
    field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
    ring
  rw [hrew]
  constructor
  · exact div_nonneg (sub_nonneg.mpr (mul_pow_mul_one_sub_le hr0 hr1 n)) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) hn_pos]
    have h1 : 1 - r ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * (1 - r) := one_sub_pow_le hr0 hr1 (n + 1)
    have h2 : 0 ≤ (n : ℝ) * r ^ n * (1 - r) := by
      have : 0 ≤ 1 - r := sub_nonneg.mpr hr1
      have : 0 ≤ r ^ n := pow_nonneg hr0 n
      positivity
    have h3 : 1 - r ^ n ≤ 1 - r ^ (n + 1) := by
      rw [pow_succ]
      have : r ^ n * r ≤ r ^ n := mul_le_of_le_one_right (pow_nonneg hr0 n) hr1
      linarith
    nlinarith

/-- Summation by parts on `Finset.Ico a b` (`a < b`). -/
private lemma sum_Ico_sub_mul (c u : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    ∑ n ∈ Finset.Ico a b, (c (n + 1) - c n) * u n =
      c b * u (b - 1) - c a * u a +
        ∑ n ∈ Finset.Ico a (b - 1), c (n + 1) * (u n - u (n + 1)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · simp; ring
    · rw [Finset.sum_Ico_succ_top (le_of_lt hlt), ih hlt]
      have hb1 : a ≤ b - 1 := by omega
      have hsub : b - 1 + 1 = b := by omega
      rw [Nat.add_sub_cancel, ← hsub, Finset.sum_Ico_succ_top hb1, hsub]
      ring

end Tauberian

public section

namespace Tauberian

/-- **Tauber's second theorem (1897)**: if `a : ℕ → ℝ` is Abel summable to `L` as `r → 1⁻`
(`∀ r ∈ [0, 1), Summable (fun n => a n * r ^ n)` and `∑' n, a n * r ^ n → L`) and satisfies
Tauber's Cesàro condition `(1 / N) * ∑ n ∈ Finset.range N, n * a n → 0`, then the series
converges to `L`: `Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 L)`. -/
theorem tauber_second {a : ℕ → ℝ} {L : ℝ}
    (hsumm : ∀ r ∈ Set.Ico (0 : ℝ) 1, Summable (fun n => a n * r ^ n))
    (htauber : Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (n : ℝ) * a n)
      atTop (𝓝 0))
    (habel : Tendsto (fun r : ℝ => ∑' n, a n * r ^ n) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n) atTop (𝓝 L) := by
  let c : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, (n : ℝ) * a n
  have hc_step : ∀ n : ℕ, c (n + 1) - c n = (n : ℝ) * a n := fun n => by
    dsimp only [c]
    rw [Finset.sum_range_succ]
    ring
  have hc1 : c 1 = 0 := by simp [c]
  let b : ℕ → ℝ := fun N => (1 / (N : ℝ)) * c N
  have hb_tend : Tendsto b atTop (𝓝 0) := htauber
  have hces_tend : Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, |b n|) atTop (𝓝 0) :=
    tendsto_cesaro_abs_zero hb_tend
  -- `r N = 1 - 1 / N` tends to `1⁻`.
  have hr_tend : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h0 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      change 1 - 1 / (N : ℝ) < 1
      linarith [div_pos zero_lt_one hN_pos]
  have habel_seq : Tendsto (fun N : ℕ => ∑' n, a n * (1 - 1 / (N : ℝ)) ^ n) atTop (𝓝 L) :=
    habel.comp hr_tend
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp habel_seq (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hb_tend (ε / 18) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hces_tend (ε / 12) (by positivity)
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N hN => ?_⟩
  have hN_N1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_N2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_N3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let r : ℝ := 1 - 1 / (N : ℝ)
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    have : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ N)) (le_of_lt hN_pos)
    linarith
  have hr1 : r < 1 := by
    dsimp only [r]
    linarith [div_pos zero_lt_one hN_pos]
  have h1mr : 1 - r = 1 / (N : ℝ) := by dsimp only [r]; ring
  have hs_r : Summable (fun n => a n * r ^ n) := hsumm r ⟨hr0, hr1⟩
  have hsplit : (∑ n ∈ Finset.range N, a n) - (∑' n, a n * r ^ n) =
      (∑ n ∈ Finset.range N, a n * (1 - r ^ n)) - (∑' k, a (N + k) * r ^ (N + k)) := by
    have htsum_eq : (∑' k, a (k + N) * r ^ (k + N)) = ∑' k, a (N + k) * r ^ (N + k) := by
      congr 1; ext k; rw [add_comm]
    rw [← hs_r.sum_add_tsum_nat_add N, htsum_eq]
    have hsub : (∑ n ∈ Finset.range N, a n) - (∑ n ∈ Finset.range N, a n * r ^ n) =
        ∑ n ∈ Finset.range N, a n * (1 - r ^ n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  -- Bound 1: `|∑ n ∈ Finset.range N, a n * (1 - r ^ n)| < ε / 3`.
  have hhead_bound : |∑ n ∈ Finset.range N, a n * (1 - r ^ n)| < ε / 3 := by
    let u : ℕ → ℝ := fun n => (1 - r ^ n) / (n : ℝ)
    have hsum_Ico : ∑ n ∈ Finset.range N, a n * (1 - r ^ n) =
        ∑ n ∈ Finset.Ico 1 N, (c (n + 1) - c n) * u n := by
      have h0 : ∑ n ∈ Finset.range N, a n * (1 - r ^ n) =
          (∑ n ∈ Finset.range 1, a n * (1 - r ^ n)) + ∑ n ∈ Finset.Ico 1 N, a n * (1 - r ^ n) :=
        (Finset.sum_range_add_sum_Ico _ (by omega)).symm
      rw [h0, Finset.sum_range_one]
      simp only [pow_zero, sub_self, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hn).1; omega)
      rw [hc_step n]
      dsimp only [u]
      field_simp [ne_of_gt hn_pos]
    rw [hsum_Ico, sum_Ico_sub_mul c u (by omega : 1 < N), hc1, zero_mul, sub_zero]
    have hterm1 : |c N * u (N - 1)| ≤ |b N| := by
      dsimp only [u, b]
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hu_nonneg : 0 ≤ (1 - r ^ (N - 1)) / ((N - 1 : ℕ) : ℝ) :=
        div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0 (le_of_lt hr1))) (le_of_lt hNm1_pos)
      have hu_le : (1 - r ^ (N - 1)) / ((N - 1 : ℕ) : ℝ) ≤ 1 / (N : ℝ) := by
        rw [div_le_iff₀ hNm1_pos, ← h1mr, mul_comm]
        exact one_sub_pow_le hr0 (le_of_lt hr1) (N - 1)
      rw [abs_mul, abs_of_nonneg hu_nonneg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ)),
        mul_comm (1 / (N : ℝ))]
      exact mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
    have hterm2 : |∑ n ∈ Finset.Ico 1 (N - 1), c (n + 1) * (u n - u (n + 1))| ≤
        2 * ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, |b n|) := by
      have htri := Finset.abs_sum_le_sum_abs (fun n => c (n + 1) * (u n - u (n + 1)))
        (Finset.Ico 1 (N - 1))
      have hle_each : ∑ n ∈ Finset.Ico 1 (N - 1), |c (n + 1) * (u n - u (n + 1))| ≤
          ∑ n ∈ Finset.Ico 1 (N - 1), 2 * (1 / (N : ℝ)) * |b (n + 1)| := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have ⟨hdu_nn, hdu_le⟩ := one_sub_pow_div_sub_bounds hr0 (le_of_lt hr1) hn1
        rw [abs_mul, abs_of_nonneg hdu_nn]
        have hcn1 : |c (n + 1)| = ((n + 1 : ℕ) : ℝ) * |b (n + 1)| := by
          dsimp only [b]
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ))]
          field_simp [ne_of_gt hn1_pos]
        rw [h1mr] at hdu_le
        rw [hcn1]
        have hrat : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hn_pos, Nat.cast_succ]
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
        calc
          ((n + 1 : ℕ) : ℝ) * |b (n + 1)| * (u n - u (n + 1))
            ≤ ((n + 1 : ℕ) : ℝ) * |b (n + 1)| * ((1 / (N : ℝ)) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hdu_le (by positivity)
          _ = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (1 / (N : ℝ)) * |b (n + 1)| := by ring
          _ ≤ 2 * (1 / (N : ℝ)) * |b (n + 1)| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact mul_le_mul_of_nonneg_right hrat (by positivity)
      have hshift : ∑ n ∈ Finset.Ico 1 (N - 1), |b (n + 1)| ≤ ∑ n ∈ Finset.range N, |b n| := by
        have h1 : ∑ n ∈ Finset.Ico 1 (N - 1), |b (n + 1)| = ∑ k ∈ Finset.Ico 2 N, |b k| := by
          refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          · intro _ _ _ _ h; dsimp only at h; omega
          · intro k hk
            simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Ico] at hk ⊢
            exact ⟨k - 1, by omega, by omega⟩
          · intro _ _; rfl
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          (fun _ _ _ => abs_nonneg _)
      have hmul_out : ∑ n ∈ Finset.Ico 1 (N - 1), 2 * (1 / (N : ℝ)) * |b (n + 1)| =
          2 * ((1 / (N : ℝ)) * ∑ n ∈ Finset.Ico 1 (N - 1), |b (n + 1)|) := by
        rw [← Finset.mul_sum]; ring
      have h2 := mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ 2 * (1 / (N : ℝ)))
      linarith
    have hbN : |b N| < ε / 18 := by
      have h1 := hN₂ N hN_N2
      rwa [Real.dist_eq, sub_zero] at h1
    have hcesN : (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, |b n| < ε / 12 := by
      have h1 := hN₃ N hN_N3
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))] at h1
      exact h1
    linarith [abs_add_le (c N * u (N - 1))
      (∑ n ∈ Finset.Ico 1 (N - 1), c (n + 1) * (u n - u (n + 1)))]
  -- Bound 2: `|∑' k, a (N + k) * r ^ (N + k)| ≤ ε / 6`.
  have htail_bound : |∑' k, a (N + k) * r ^ (N + k)| ≤ ε / 6 := by
    have hs_tail : Summable (fun k => a (N + k) * r ^ (N + k)) := by
      have h1 := (summable_nat_add_iff N).mpr hs_r
      simpa [add_comm] using h1
    have hpartial_tend : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, a (N + k) * r ^ (N + k))
        atTop (𝓝 (∑' k, a (N + k) * r ^ (N + k))) :=
      hs_tail.hasSum.tendsto_sum_nat
    -- Bound partial sums `∑ k ∈ range m, a (N + k) * r ^ (N + k)` by `ε / 6 + (ε / 9) * r ^ (N + m - 1)`.
    let v : ℕ → ℝ := fun n => r ^ n / (n : ℝ)
    have hpartial_le : ∀ m : ℕ, 1 ≤ m →
        |∑ k ∈ Finset.range m, a (N + k) * r ^ (N + k)| ≤
          ε / 6 + (ε / 9) * r ^ (N + m - 1) := by
      intro m hm
      have hsum_Ico : ∑ k ∈ Finset.range m, a (N + k) * r ^ (N + k) =
          ∑ n ∈ Finset.Ico N (N + m), (c (n + 1) - c n) * v n := by
        have h1 : ∑ k ∈ Finset.range m, a (N + k) * r ^ (N + k) =
            ∑ n ∈ Finset.Ico N (N + m), a n * r ^ n := by
          refine Finset.sum_nbij (N + ·) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
          · intro _ _ _ _ h; dsimp only at h; omega
          · intro n hn
            simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at hn ⊢
            exact ⟨n - N, by omega, by omega⟩
          · intro _ _; rfl
        rw [h1]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hn).1; omega)
        rw [hc_step n]
        dsimp only [v]
        field_simp [ne_of_gt hn_pos]
      rw [hsum_Ico, sum_Ico_sub_mul c v (by omega : N < N + m)]
      have hbm : ∀ k : ℕ, N ≤ k → |b k| ≤ ε / 18 := fun k hk => by
        have h1 := hN₂ k (le_trans hN_N2 hk)
        rw [Real.dist_eq, sub_zero] at h1
        exact le_of_lt h1
      have h1_bound : |c (N + m) * v (N + m - 1)| ≤ (ε / 9) * r ^ (N + m - 1) := by
        dsimp only [v]
        have hNm_pos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hNm1_pos : (0 : ℝ) < ((N + m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hc_eq : |c (N + m)| = ((N + m : ℕ) : ℝ) * |b (N + m)| := by
          dsimp only [b]
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((N + m : ℕ) : ℝ))]
          field_simp [ne_of_gt hNm_pos]
        rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hr0 _) (le_of_lt hNm1_pos)), hc_eq]
        have hrat : ((N + m : ℕ) : ℝ) / ((N + m - 1 : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hNm1_pos]
          have : (N + m : ℕ) ≤ 2 * (N + m - 1) := by omega
          exact_mod_cast this
        calc
          ((N + m : ℕ) : ℝ) * |b (N + m)| * (r ^ (N + m - 1) / ((N + m - 1 : ℕ) : ℝ))
            = (((N + m : ℕ) : ℝ) / ((N + m - 1 : ℕ) : ℝ)) * |b (N + m)| * r ^ (N + m - 1) := by ring
          _ ≤ 2 * (ε / 18) * r ^ (N + m - 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
              exact mul_le_mul hrat (hbm (N + m) (by omega)) (abs_nonneg _) (by norm_num)
          _ = (ε / 9) * r ^ (N + m - 1) := by ring
      have h2_bound : |c N * v N| ≤ ε / 18 := by
        dsimp only [v]
        have hc_eq : |c N| = (N : ℝ) * |b N| := by
          dsimp only [b]
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
          field_simp [ne_of_gt hN_pos]
        rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hr0 _) (le_of_lt hN_pos)), hc_eq]
        have heq : (N : ℝ) * |b N| * (r ^ N / (N : ℝ)) = |b N| * r ^ N := by
          field_simp [ne_of_gt hN_pos]
        rw [heq]
        calc
          |b N| * r ^ N ≤ |b N| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 (le_of_lt hr1)) (abs_nonneg _)
          _ = |b N| := mul_one _
          _ ≤ ε / 18 := hbm N (le_refl N)
      have h3_bound : |∑ n ∈ Finset.Ico N (N + m - 1), c (n + 1) * (v n - v (n + 1))| ≤ ε / 9 := by
        have htri := Finset.abs_sum_le_sum_abs (fun n => c (n + 1) * (v n - v (n + 1)))
          (Finset.Ico N (N + m - 1))
        have hsum_le : ∑ n ∈ Finset.Ico N (N + m - 1), |c (n + 1) * (v n - v (n + 1))| ≤
            ∑ n ∈ Finset.Ico N (N + m - 1), (ε / 18) * ((r ^ n - r ^ (n + 1)) + r ^ n / (N : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnN : N ≤ n := (Finset.mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hdv_nn : 0 ≤ v n - v (n + 1) := by
            dsimp only [v]
            refine sub_nonneg.mpr ?_
            rw [pow_succ]
            have h1 : r ^ n * r ≤ r ^ n := mul_le_of_le_one_right (pow_nonneg hr0 n) (le_of_lt hr1)
            have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
            exact div_le_div₀ (pow_nonneg hr0 n) h1 hn_pos h2
          have hc_eq : |c (n + 1)| = ((n + 1 : ℕ) : ℝ) * |b (n + 1)| := by
            dsimp only [b]
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ))]
            field_simp [ne_of_gt hn1_pos]
          rw [abs_mul, abs_of_nonneg hdv_nn, hc_eq]
          have hmul_dv : ((n + 1 : ℕ) : ℝ) * (v n - v (n + 1)) =
              (r ^ n - r ^ (n + 1)) + r ^ n / (n : ℝ) := by
            dsimp only [v]
            rw [Nat.cast_succ]
            field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
            ring
          have hdiv_le : r ^ n / (n : ℝ) ≤ r ^ n / (N : ℝ) :=
            div_le_div_of_nonneg_left (pow_nonneg hr0 n) hN_pos (by exact_mod_cast hnN)
          calc
            ((n + 1 : ℕ) : ℝ) * |b (n + 1)| * (v n - v (n + 1))
              = |b (n + 1)| * (((n + 1 : ℕ) : ℝ) * (v n - v (n + 1))) := by ring
            _ = |b (n + 1)| * ((r ^ n - r ^ (n + 1)) + r ^ n / (n : ℝ)) := by rw [hmul_dv]
            _ ≤ (ε / 18) * ((r ^ n - r ^ (n + 1)) + r ^ n / (N : ℝ)) := by
                have hpos_r : 0 ≤ (r ^ n - r ^ (n + 1)) + r ^ n / (n : ℝ) := by
                  rw [← hmul_dv]; exact mul_nonneg (le_of_lt hn1_pos) hdv_nn
                exact mul_le_mul (hbm (n + 1) (by omega)) (by linarith) hpos_r (by positivity)
        have htele : ∑ n ∈ Finset.Ico N (N + m - 1), (r ^ n - r ^ (n + 1)) ≤ 1 := by
          have h1 : ∀ K : ℕ, N ≤ K → ∑ n ∈ Finset.Ico N K, (r ^ n - r ^ (n + 1)) = r ^ N - r ^ K := by
            intro K hK
            induction K with
            | zero =>
              have hN0 : N = 0 := by omega
              rw [hN0]; simp
            | succ k ih =>
              rcases eq_or_lt_of_le hK with rfl | hlt
              · simp
              · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]
                ring
          rw [h1 (N + m - 1) (by omega)]
          linarith [pow_le_one₀ hr0 (le_of_lt hr1) (n := N), pow_nonneg hr0 (N + m - 1)]
        have hgeom : ∑ n ∈ Finset.Ico N (N + m - 1), r ^ n / (N : ℝ) ≤ 1 := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv]
          have hle_tsum : ∑ n ∈ Finset.Ico N (N + m - 1), r ^ n ≤ ∑' n : ℕ, r ^ n :=
            (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ => pow_nonneg hr0 _)
          rw [tsum_geometric_of_lt_one hr0 hr1, h1mr, one_div, inv_inv] at hle_tsum
          exact (div_le_one hN_pos).mpr hle_tsum
        have hsum_eval : ∑ n ∈ Finset.Ico N (N + m - 1), (ε / 18) * ((r ^ n - r ^ (n + 1)) + r ^ n / (N : ℝ)) ≤ ε / 9 := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          have hle : (∑ n ∈ Finset.Ico N (N + m - 1), (r ^ n - r ^ (n + 1))) +
              ∑ n ∈ Finset.Ico N (N + m - 1), r ^ n / (N : ℝ) ≤ 2 := by linarith
          have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ε / 18)
          linarith
        linarith
      have htri1 := abs_add_le (c (N + m) * v (N + m - 1) - c N * v N)
        (∑ n ∈ Finset.Ico N (N + m - 1), c (n + 1) * (v n - v (n + 1)))
      have htri2 := abs_sub (c (N + m) * v (N + m - 1)) (c N * v N)
      linarith
    have hr_pow_tend : Tendsto (fun m : ℕ => ε / 6 + (ε / 9) * r ^ (N + m - 1)) atTop (𝓝 (ε / 6)) := by
      have h0 : Tendsto (fun m : ℕ => r ^ (N + m - 1)) atTop (𝓝 0) := by
        have hgeom0 : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
        refine hgeom0.comp ?_
        rw [Filter.tendsto_atTop_atTop]
        intro k
        exact ⟨k + 1, fun m hm => by omega⟩
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
    exact le_of_tendsto_of_tendsto hpartial_tend.abs hr_pow_tend
      (Filter.eventually_atTop.mpr ⟨1, hpartial_le⟩)
  -- Combine with `|∑' n, a n * r ^ n - L| < ε / 3`.
  have habel_N : |(∑' n, a n * r ^ n) - L| < ε / 3 := by
    have h1 := hN₁ N hN_N1
    rwa [Real.dist_eq] at h1
  rw [Real.dist_eq]
  have hdecomp : (∑ n ∈ Finset.range N, a n) - L =
      ((∑ n ∈ Finset.range N, a n) - (∑' n, a n * r ^ n)) + ((∑' n, a n * r ^ n) - L) := by ring
  rw [hdecomp, hsplit]
  have htri1 := abs_add_le
    ((∑ n ∈ Finset.range N, a n * (1 - r ^ n)) - (∑' k, a (N + k) * r ^ (N + k)))
    ((∑' n, a n * r ^ n) - L)
  have htri2 := abs_sub (∑ n ∈ Finset.range N, a n * (1 - r ^ n))
    (∑' k, a (N + k) * r ^ (N + k))
  linarith

/-- **Tauber's first theorem (1897)**: if `a : ℕ → ℝ` is Abel summable to `L` as `r → 1⁻` and
satisfies Tauber's condition `n * a n → 0`, then `∑ n ∈ Finset.range N, a n → L`. -/
theorem tauber_first {a : ℕ → ℝ} {L : ℝ}
    (hsumm : ∀ r ∈ Set.Ico (0 : ℝ) 1, Summable (fun n => a n * r ^ n))
    (htauber : Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 0))
    (habel : Tendsto (fun r : ℝ => ∑' n, a n * r ^ n) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n) atTop (𝓝 L) := by
  refine tauber_second hsumm ?_ habel
  have hces := tendsto_cesaro_abs_zero htauber
  refine squeeze_zero_norm ?_ hces
  intro N
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- `HasSum` corollary of Tauber's first theorem: if `a : ℕ → ℝ` is nonnegative? No, note that for
arbitrary real series, convergence of partial sums `∑_{n < N} a n → L` does not imply unconditional
(`HasSum`) summability; here we state the explicit conditional convergence limit of `tauber_first`
and `tauber_second`. For nonnegative `a`, Abel summability + `n * a n → 0` yields `HasSum a L`. -/
theorem hasSum_of_abel_of_tauber_nonneg {a : ℕ → ℝ} {L : ℝ}
    (hnn : ∀ n, 0 ≤ a n)
    (hsumm : ∀ r ∈ Set.Ico (0 : ℝ) 1, Summable (fun n => a n * r ^ n))
    (htauber : Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 0))
    (habel : Tendsto (fun r : ℝ => ∑' n, a n * r ^ n) (𝓝[<] 1) (𝓝 L)) :
    HasSum a L :=
  hasSum_iff_tendsto_nat_of_nonneg hnn L |>.mpr (tauber_first hsumm htauber habel)

end Tauberian

end
