module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cesàro's theorem

This file proves Cesàro's theorem (`Q1051404` in the Xerj Math observatory / Mathlib 1000+ list)
in both of its classical real-analytic formulations:

* `Cesaro.tendsto_cesaro_mean`: **Cesàro mean theorem** — if `a n → L`, then
  `(∑ k ∈ Finset.range n, a k) / n → L`.
* `Cesaro.tendsto_mul_antidiagonal_div`: **Bilinear Cesàro mean theorem** — if `A n → L₁` and
  `B n → L₂`, then `(∑ k ∈ Finset.range (n + 1), A k * B (n - k)) / (n + 1) → L₁ * L₂`.
* `Cesaro.tendsto_cauchy_product_cesaro`: **Cesàro's theorem on Cauchy products** — if two real
  series `∑ a n` and `∑ b n` converge to `L₁` and `L₂`, then the Cesàro means of the partial sums
  of their Cauchy product `c n = ∑ k ∈ Finset.range (n + 1), a k * b (n - k)` converge to
  `L₁ * L₂`.
* `Cesaro.cauchy_product_limit_eq_mul`: **Corollary** — if the Cauchy product of two convergent
  series converges to `L₃`, then `L₃ = L₁ * L₂`.
-/

open Filter Topology Finset

namespace Cesaro

private lemma sum_range_cauchy_eq (f g : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (m + 1), f k * g (m - k)) =
      ∑ k ∈ Finset.range (n + 1), f k * (∑ j ∈ Finset.range (n - k + 1), g j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n + 1)]
    rw [Finset.sum_range_succ (f := fun k => f k * (∑ j ∈ Finset.range (n + 1 - k + 1), g j))]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1), f k * (∑ j ∈ Finset.range (n - k + 1), g j)) +
          ∑ k ∈ Finset.range (n + 1), f k * g (n + 1 - k) =
        ∑ k ∈ Finset.range (n + 1), f k * (∑ j ∈ Finset.range (n + 1 - k + 1), g j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hsub : n + 1 - k = n - k + 1 := by omega
      rw [hsub]
      rw [Finset.sum_range_succ (n := n - k + 1), mul_add]
    have hlast : f (n + 1) * g (n + 1 - (n + 1)) =
        f (n + 1) * (∑ j ∈ Finset.range (n + 1 - (n + 1) + 1), g j) := by
      simp
    linarith

private lemma sum_range_reflect_mul (f g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k * g (n - k) =
      ∑ k ∈ Finset.range (n + 1), g k * f (n - k) := by
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsub : n - (n - k) = k := by omega
    rw [hsub, mul_comm]

private lemma sum_cauchy_partial_sums (a b : ℕ → ℝ) (n : ℕ) :
    let A : ℕ → ℝ := fun m => ∑ k ∈ Finset.range (m + 1), a k
    let B : ℕ → ℝ := fun m => ∑ k ∈ Finset.range (m + 1), b k
    let c : ℕ → ℝ := fun m => ∑ k ∈ Finset.range (m + 1), a k * b (m - k)
    let C : ℕ → ℝ := fun m => ∑ k ∈ Finset.range (m + 1), c k
    ∑ m ∈ Finset.range (n + 1), C m = ∑ k ∈ Finset.range (n + 1), A k * B (n - k) := by
  intro A B c C
  have hC : ∀ m, C m = ∑ k ∈ Finset.range (m + 1), B k * a (m - k) := fun m => by
    calc
      C m = ∑ k ∈ Finset.range (m + 1), a k * B (m - k) := sum_range_cauchy_eq a b m
      _ = ∑ k ∈ Finset.range (m + 1), B k * a (m - k) := sum_range_reflect_mul a B m
  calc
    ∑ m ∈ Finset.range (n + 1), C m
      = ∑ m ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (m + 1), B k * a (m - k)) :=
          Finset.sum_congr rfl fun m _ => hC m
    _ = ∑ k ∈ Finset.range (n + 1), B k * A (n - k) := sum_range_cauchy_eq B a n
    _ = ∑ k ∈ Finset.range (n + 1), A k * B (n - k) := sum_range_reflect_mul B A n

private lemma exists_abs_le_of_tendsto {B : ℕ → ℝ} {L : ℝ} (hB : Tendsto B atTop (𝓝 L)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, |B n| ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB 1 zero_lt_one
  let S : ℝ := ∑ k ∈ Finset.range N, |B k|
  refine ⟨max (S + 1) (|L| + 1), lt_of_lt_of_le zero_lt_one ?_, fun n => ?_⟩
  · exact le_trans (by linarith [abs_nonneg L]) (le_max_right _ _)
  · by_cases hn : n < N
    · have hle : |B n| ≤ S :=
        Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr hn)
      exact le_trans (by linarith) (le_max_left _ _)
    · have hdist : |B n - L| < 1 := by simpa [Real.dist_eq] using hN n (not_lt.mp hn)
      have htri : |B n| ≤ |B n - L| + |L| := by
        have hsplit : B n = (B n - L) + L := by ring
        conv_lhs => rw [hsplit]
        exact abs_add_le _ _
      exact le_trans (by linarith) (le_max_right _ _)

end Cesaro

public section

namespace Cesaro

/-- **Cesàro mean theorem**: if `a : ℕ → ℝ` converges to `L`, then its Cesàro means
`(∑ k ∈ Finset.range n, a k) / n` converge to `L`. -/
theorem tendsto_cesaro_mean {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n => (∑ k ∈ Finset.range n, a k) / (n : ℝ)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (ε / 2) (half_pos hε)
  set S : ℝ := ∑ k ∈ Finset.range N, |a k - L|
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * S / ε + 1)
  refine ⟨max (N + 1) M, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (Nat.succ_pos N) (le_trans (le_max_left _ _) hn)
    exact Nat.cast_pos.mpr this
  have hNn : N ≤ n := le_trans (Nat.le_succ N) (le_trans (le_max_left _ _) hn)
  have hS_lt : S / (n : ℝ) < ε / 2 := by
    have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
    have h1 : 2 * S / ε < (n : ℝ) := by linarith
    have h2 : 2 * S < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ hn_pos]
    linarith
  have hsum_diff :
      (∑ k ∈ Finset.range n, a k) / (n : ℝ) - L =
        (∑ k ∈ Finset.range n, (a k - L)) / (n : ℝ) := by
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [Real.dist_eq, hsum_diff, abs_div, abs_of_pos hn_pos]
  have hsplit :
      ∑ k ∈ Finset.range n, |a k - L| =
        (∑ k ∈ Finset.range N, |a k - L|) + ∑ k ∈ Finset.Ico N n, |a k - L| := by
    have hIco : Finset.range n = Finset.range N ∪ Finset.Ico N n := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range N) (Finset.Ico N n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Ico] at hk2
      omega
    rw [hIco, Finset.sum_union hdisj]
  have htail : ∑ k ∈ Finset.Ico N n, |a k - L| ≤ (n : ℝ) * (ε / 2) := by
    calc
      ∑ k ∈ Finset.Ico N n, |a k - L|
        ≤ ∑ _k ∈ Finset.Ico N n, (ε / 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            exact le_of_lt (by simpa [Real.dist_eq] using hN k hk.1)
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (ε / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (half_pos hε))
            exact Nat.cast_le.mpr (Nat.sub_le n N)
  have habs_le : |∑ k ∈ Finset.range n, (a k - L)| ≤ S + (n : ℝ) * (ε / 2) := by
    calc
      |∑ k ∈ Finset.range n, (a k - L)|
        ≤ ∑ k ∈ Finset.range n, |a k - L| := Finset.abs_sum_le_sum_abs _ _
      _ = S + ∑ k ∈ Finset.Ico N n, |a k - L| := hsplit
      _ ≤ S + (n : ℝ) * (ε / 2) := by linarith
  rw [div_lt_iff₀ hn_pos]
  have hSn : S < (ε / 2) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hS_lt
  linarith

/-- **Bilinear Cesàro mean theorem**: if `A n → L₁` and `B n → L₂`, then
`(∑ k ∈ Finset.range (n + 1), A k * B (n - k)) / (n + 1)` converges to `L₁ * L₂`. -/
theorem tendsto_mul_antidiagonal_div {A B : ℕ → ℝ} {L₁ L₂ : ℝ}
    (hA : Tendsto A atTop (𝓝 L₁)) (hB : Tendsto B atTop (𝓝 L₂)) :
    Tendsto (fun n => (∑ k ∈ Finset.range (n + 1), A k * B (n - k)) / (n + 1 : ℝ))
      atTop (𝓝 (L₁ * L₂)) := by
  have hB_mean :
      Tendsto (fun n => (∑ k ∈ Finset.range (n + 1), B k) / (n + 1 : ℝ)) atTop (𝓝 L₂) := by
    have h1 := (tendsto_cesaro_mean hB).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h1
  have hA_abs_zero : Tendsto (fun k => |A k - L₁|) atTop (𝓝 0) := by
    simpa [sub_self, abs_zero] using (hA.sub (tendsto_const_nhds (x := L₁))).abs
  have hA_abs_mean :
      Tendsto (fun n => (∑ k ∈ Finset.range (n + 1), |A k - L₁|) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_cesaro_mean hA_abs_zero).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h1
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_abs_le_of_tendsto hB
  have herr_zero :
      Tendsto (fun n => (∑ k ∈ Finset.range (n + 1), (A k - L₁) * B (n - k)) / (n + 1 : ℝ))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA_abs_mean (ε / M) (div_pos hε hM_pos)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_div]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [abs_of_pos hpos]
    have hmean_lt : (∑ k ∈ Finset.range (n + 1), |A k - L₁|) / (n + 1 : ℝ) < ε / M := by
      have h1 : |(∑ k ∈ Finset.range (n + 1), |A k - L₁|) / (n + 1 : ℝ)| < ε / M := by
        simpa [Real.dist_eq] using hN n hn
      exact lt_of_le_of_lt (le_abs_self _) h1
    have hnum_le :
        |∑ k ∈ Finset.range (n + 1), (A k - L₁) * B (n - k)| ≤
          M * ∑ k ∈ Finset.range (n + 1), |A k - L₁| := by
      calc
        |∑ k ∈ Finset.range (n + 1), (A k - L₁) * B (n - k)|
          ≤ ∑ k ∈ Finset.range (n + 1), |(A k - L₁) * B (n - k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (n + 1), |A k - L₁| * |B (n - k)| := by
              refine Finset.sum_congr rfl fun k _ => abs_mul _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), |A k - L₁| * M := by
              refine Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (hM_bound (n - k)) (abs_nonneg _)
        _ = M * ∑ k ∈ Finset.range (n + 1), |A k - L₁| := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hdiv_le :
        |∑ k ∈ Finset.range (n + 1), (A k - L₁) * B (n - k)| / (n + 1 : ℝ) ≤
          M * ((∑ k ∈ Finset.range (n + 1), |A k - L₁|) / (n + 1 : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum_le (le_of_lt hpos)
    have hmul_lt : M * ((∑ k ∈ Finset.range (n + 1), |A k - L₁|) / (n + 1 : ℝ)) < ε := by
      have h1 := mul_lt_mul_of_pos_left hmean_lt hM_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at h1
    exact lt_of_le_of_lt hdiv_le hmul_lt
  have hmain :
      Tendsto (fun n => L₁ * ((∑ k ∈ Finset.range (n + 1), B k) / (n + 1 : ℝ)) +
        (∑ k ∈ Finset.range (n + 1), (A k - L₁) * B (n - k)) / (n + 1 : ℝ))
        atTop (𝓝 (L₁ * L₂ + 0)) :=
    (hB_mean.const_mul L₁).add herr_zero
  rw [add_zero] at hmain
  refine hmain.congr fun n => ?_
  have hB_refl : ∑ k ∈ Finset.range (n + 1), B (n - k) = ∑ k ∈ Finset.range (n + 1), B k := by
    have h1 := sum_range_reflect_mul (fun _ => (1 : ℝ)) B n
    simpa using h1
  have hsum :
      ∑ k ∈ Finset.range (n + 1), A k * B (n - k) =
        L₁ * (∑ k ∈ Finset.range (n + 1), B k) +
          ∑ k ∈ Finset.range (n + 1), (A k - L₁) * B (n - k) := by
    rw [← hB_refl, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum, add_div, mul_div_assoc]

/-- **Cesàro's theorem on Cauchy products**: if two real series `∑ a n` and `∑ b n` converge to
`L₁` and `L₂`, then the Cesàro means of the partial sums of their Cauchy product converge to
`L₁ * L₂`. -/
theorem tendsto_cauchy_product_cesaro {a b : ℕ → ℝ} {L₁ L₂ : ℝ}
    (ha : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), a k) atTop (𝓝 L₁))
    (hb : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), b k) atTop (𝓝 L₂)) :
    Tendsto
      (fun n =>
        (∑ m ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (m + 1),
            ∑ i ∈ Finset.range (k + 1), a i * b (k - i)) / (n + 1 : ℝ))
      atTop (𝓝 (L₁ * L₂)) := by
  have h := tendsto_mul_antidiagonal_div ha hb
  refine h.congr fun n => ?_
  rw [sum_cauchy_partial_sums a b n]

/-- **Corollary (uniqueness of Cauchy product limit)**: if `∑ a n` converges to `L₁`, `∑ b n`
converges to `L₂`, and their Cauchy product converges to `L₃`, then `L₃ = L₁ * L₂`. -/
theorem cauchy_product_limit_eq_mul {a b : ℕ → ℝ} {L₁ L₂ L₃ : ℝ}
    (ha : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), a k) atTop (𝓝 L₁))
    (hb : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), b k) atTop (𝓝 L₂))
    (hc : Tendsto
      (fun m => ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (k + 1), a i * b (k - i))
      atTop (𝓝 L₃)) :
    L₃ = L₁ * L₂ := by
  have h1 :
      Tendsto
        (fun n =>
          (∑ m ∈ Finset.range (n + 1),
            ∑ k ∈ Finset.range (m + 1),
              ∑ i ∈ Finset.range (k + 1), a i * b (k - i)) / (n + 1 : ℝ))
        atTop (𝓝 L₃) := by
    have hmean := (tendsto_cesaro_mean hc).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hmean
  exact tendsto_nhds_unique h1 (tendsto_cauchy_product_cesaro ha hb)

end Cesaro

end
