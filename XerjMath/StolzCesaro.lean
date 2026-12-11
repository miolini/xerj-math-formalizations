module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stolz–Cesàro theorem

This file proves the Stolz–Cesàro theorem (`Q1052752` in the Xerj Math observatory / Mathlib 1000+
list) for real sequences:

* `Filter.Tendsto.stolz_cesaro`: the `b n → +∞` case — if `b : ℕ → ℝ` is strictly increasing with
  `b n → +∞` and `(a (n + 1) - a n) / (b (n + 1) - b n) → L`, then `a n / b n → L`.
* `Filter.Tendsto.stolz_cesaro_atBot`: the `b n → -∞` case — if `b : ℕ → ℝ` is strictly decreasing
  with `b n → -∞` and `(a (n + 1) - a n) / (b (n + 1) - b n) → L`, then `a n / b n → L`.
* `Filter.Tendsto.stolz_cesaro_zero_of_strictMono`: the `0/0` case for strictly increasing `b`
  with `a n → 0` and `b n → 0`.
* `Filter.Tendsto.stolz_cesaro_zero_of_strictAnti`: the `0/0` case for strictly decreasing `b`
  with `a n → 0` and `b n → 0`.
-/

open Filter Topology

namespace StolzCesaro

private lemma abs_sub_le_of_step {c b : ℕ → ℝ} {δ : ℝ} {N : ℕ}
    (hstep : ∀ k, N ≤ k → |c (k + 1) - c k| ≤ δ * (b (k + 1) - b k)) :
    ∀ n, N ≤ n → |c n - c N| ≤ δ * (b n - b N) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have htri : |c (k + 1) - c N| ≤ |c (k + 1) - c k| + |c k - c N| := by
      have hsplit : c (k + 1) - c N = (c (k + 1) - c k) + (c k - c N) := by ring
      rw [hsplit]
      exact abs_add_le _ _
    have h1 := hstep k hk
    linarith

private lemma step_bound_of_tendsto {a b : ℕ → ℝ} {L δ : ℝ}
    (hb_mono : StrictMono b)
    (h : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 L))
    (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k, N ≤ k →
      |(a (k + 1) - L * b (k + 1)) - (a k - L * b k)| ≤ δ * (b (k + 1) - b k) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h δ hδ
  refine ⟨N, fun k hk => ?_⟩
  have hdiff_pos : 0 < b (k + 1) - b k := sub_pos.mpr (hb_mono (Nat.lt_succ_self k))
  have hdist : |(a (k + 1) - a k) / (b (k + 1) - b k) - L| < δ := by
    simpa [Real.dist_eq] using hN k hk
  have heq : (a (k + 1) - L * b (k + 1)) - (a k - L * b k) =
      ((a (k + 1) - a k) / (b (k + 1) - b k) - L) * (b (k + 1) - b k) := by
    have hne : b (k + 1) - b k ≠ 0 := ne_of_gt hdiff_pos
    field_simp
    ring
  rw [heq, abs_mul, abs_of_pos hdiff_pos]
  exact mul_le_mul_of_nonneg_right (le_of_lt hdist) (le_of_lt hdiff_pos)

end StolzCesaro

public section

namespace Filter.Tendsto

/-- **Stolz–Cesàro theorem** (`b n → +∞` case): if `b : ℕ → ℝ` is strictly increasing and diverges to
`+∞`, and `(a (n + 1) - a n) / (b (n + 1) - b n)` converges to `L`, then `a n / b n` converges
to `L`. -/
theorem stolz_cesaro {a b : ℕ → ℝ} {L : ℝ}
    (hb_mono : StrictMono b) (hb_top : Tendsto b atTop atTop)
    (h : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := StolzCesaro.step_bound_of_tendsto hb_mono h (half_pos hε)
  set c : ℕ → ℝ := fun n => a n - L * b n
  set C : ℝ := |c N₁| - (ε / 2) * b N₁
  obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp hb_top (max 1 (2 * C / ε + 1))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
  have hbn_ge : max 1 (2 * C / ε + 1) ≤ b n := hN₂ n hn2
  have hbn_pos : 0 < b n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hbn_ge)
  have hC_lt : C < (ε / 2) * b n := by
    have h1 : 2 * C / ε < b n := lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hbn_ge)
    have h2 : 2 * C < b n * ε := (div_lt_iff₀ hε).mp h1
    linarith
  have htele : |c n - c N₁| ≤ (ε / 2) * (b n - b N₁) :=
    StolzCesaro.abs_sub_le_of_step hN₁ n hn1
  have hcn_tri : |c n| ≤ |c n - c N₁| + |c N₁| := by
    have hsplit : c n = (c n - c N₁) + c N₁ := by ring
    conv_lhs => rw [hsplit]
    exact abs_add_le _ _
  have hcn_lt : |c n| < ε * b n := by
    have hCdef : C = |c N₁| - (ε / 2) * b N₁ := rfl
    linarith
  rw [Real.dist_eq]
  have hdiv : a n / b n - L = c n / b n := by
    have hne : b n ≠ 0 := ne_of_gt hbn_pos
    simp only [c]
    field_simp
  rw [hdiv, abs_div, abs_of_pos hbn_pos, div_lt_iff₀ hbn_pos]
  exact hcn_lt

/-- **Stolz–Cesàro theorem** (`b n → -∞` case): if `b : ℕ → ℝ` is strictly decreasing and diverges to
`-∞`, and `(a (n + 1) - a n) / (b (n + 1) - b n)` converges to `L`, then `a n / b n` converges
to `L`. -/
theorem stolz_cesaro_atBot {a b : ℕ → ℝ} {L : ℝ}
    (hb_anti : StrictAnti b) (hb_bot : Tendsto b atTop atBot)
    (h : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 L) := by
  have h' : Tendsto (fun n => (-a (n + 1) - -a n) / (-b (n + 1) - -b n)) atTop (𝓝 L) := by
    refine h.congr fun n => ?_
    have hnum : -a (n + 1) - -a n = -(a (n + 1) - a n) := by ring
    have hden : -b (n + 1) - -b n = -(b (n + 1) - b n) := by ring
    rw [hnum, hden, neg_div_neg_eq]
  have hres := stolz_cesaro (a := fun n => -a n) (b := fun n => -b n)
    hb_anti.neg (tendsto_neg_atBot_atTop.comp hb_bot) h'
  exact hres.congr fun n => neg_div_neg_eq (a n) (b n)

/-- **Stolz–Cesàro theorem** (`0/0` case, strictly increasing denominator): if `a n → 0`,
`b n → 0`, `b` is strictly increasing, and `(a (n + 1) - a n) / (b (n + 1) - b n) → L`, then
`a n / b n → L`. -/
theorem stolz_cesaro_zero_of_strictMono {a b : ℕ → ℝ} {L : ℝ}
    (hb_mono : StrictMono b)
    (ha_zero : Tendsto a atTop (𝓝 0)) (hb_zero : Tendsto b atTop (𝓝 0))
    (h : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := StolzCesaro.step_bound_of_tendsto hb_mono h (half_pos hε)
  set c : ℕ → ℝ := fun n => a n - L * b n
  have hc_zero : Tendsto c atTop (𝓝 0) := by
    simpa [c] using ha_zero.sub (hb_zero.const_mul L)
  refine ⟨N, fun n hn => ?_⟩
  have hbn_neg : b n < 0 := by
    have hle : b (n + 1) ≤ 0 := by
      refine ge_of_tendsto hb_zero ?_
      filter_upwards [Filter.eventually_ge_atTop (n + 1)] with m hm
      exact hb_mono.monotone hm
    exact lt_of_lt_of_le (hb_mono (Nat.lt_succ_self n)) hle
  have hstep_n : ∀ k, n ≤ k → |c (k + 1) - c k| ≤ (ε / 2) * (b (k + 1) - b k) :=
    fun k hk => hN k (le_trans hn hk)
  have hbound : ∀ m, n ≤ m → |c m - c n| ≤ (ε / 2) * (b m - b n) :=
    StolzCesaro.abs_sub_le_of_step hstep_n
  have hlim_lhs : Tendsto (fun m => |c m - c n|) atTop (𝓝 |c n|) := by
    have h1 : Tendsto (fun m => |c m - c n|) atTop (𝓝 |0 - c n|) :=
      (hc_zero.sub tendsto_const_nhds).abs
    simpa [zero_sub, abs_neg] using h1
  have hlim_rhs : Tendsto (fun m => (ε / 2) * (b m - b n)) atTop (𝓝 ((ε / 2) * (-b n))) := by
    have h1 : Tendsto (fun m => (ε / 2) * (b m - b n)) atTop (𝓝 ((ε / 2) * (0 - b n))) :=
      (hb_zero.sub tendsto_const_nhds).const_mul (ε / 2)
    simpa [zero_sub] using h1
  have hcn_le : |c n| ≤ (ε / 2) * (-b n) := by
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    exact hbound m hm
  have hneg_pos : 0 < -b n := neg_pos.mpr hbn_neg
  rw [Real.dist_eq]
  have hdiv : a n / b n - L = c n / b n := by
    have hne : b n ≠ 0 := ne_of_lt hbn_neg
    simp only [c]
    field_simp
  rw [hdiv, abs_div, abs_of_neg hbn_neg, div_lt_iff₀ hneg_pos]
  exact lt_of_le_of_lt hcn_le (mul_lt_mul_of_pos_right (half_lt_self hε) hneg_pos)

/-- **Stolz–Cesàro theorem** (`0/0` case, strictly decreasing denominator): if `a n → 0`,
`b n → 0`, `b` is strictly decreasing, and `(a (n + 1) - a n) / (b (n + 1) - b n) → L`, then
`a n / b n → L`. -/
theorem stolz_cesaro_zero_of_strictAnti {a b : ℕ → ℝ} {L : ℝ}
    (hb_anti : StrictAnti b)
    (ha_zero : Tendsto a atTop (𝓝 0)) (hb_zero : Tendsto b atTop (𝓝 0))
    (h : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 L) := by
  have h' : Tendsto (fun n => (-a (n + 1) - -a n) / (-b (n + 1) - -b n)) atTop (𝓝 L) := by
    refine h.congr fun n => ?_
    have hnum : -a (n + 1) - -a n = -(a (n + 1) - a n) := by ring
    have hden : -b (n + 1) - -b n = -(b (n + 1) - b n) := by ring
    rw [hnum, hden, neg_div_neg_eq]
  have ha_neg : Tendsto (fun n => -a n) atTop (𝓝 0) := by simpa using ha_zero.neg
  have hb_neg : Tendsto (fun n => -b n) atTop (𝓝 0) := by simpa using hb_zero.neg
  have hres := stolz_cesaro_zero_of_strictMono (a := fun n => -a n) (b := fun n => -b n)
    hb_anti.neg ha_neg hb_neg h'
  exact hres.congr fun n => neg_div_neg_eq (a n) (b n)

end Filter.Tendsto

end
