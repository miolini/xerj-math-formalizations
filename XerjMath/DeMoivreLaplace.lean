module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem of de Moivre–Laplace (local limit theorem)

This file proves the local de Moivre–Laplace theorem (`Q1855610` in the Xerj Math observatory /
Mathlib 1000+ list) using Stirling's formula (`Stirling.tendsto_stirlingSeq_sqrt_pi`) and a
cubic remainder bound for `Real.log (1 + t)`:

* `DeMoivreLaplace.local_limit`: for `0 < p < 1`, `q = 1 - p`, and any sequence `k : ℕ → ℕ` with
  `((k n : ℝ) - n * p) / √(n * p * q) → x`,
  `√(2 * π * n * p * q) * (n.choose (k n) : ℝ) * p ^ (k n) * (1 - p) ^ (n - k n) → exp (-x ^ 2 / 2)`.
* `DeMoivreLaplace.local_limit_ratio`: equivalent asymptotic ratio form
  `(b(n, k n)) / (exp (-x ^ 2 / 2) / √(2 * π * n * p * q)) → 1`.
-/

open Filter Topology

namespace DeMoivreLaplace

/-- Cubic remainder bound for `Real.log (1 + t)` on `[-1/2, 1/2]`:
`|Real.log (1 + t) - (t - t ^ 2 / 2)| ≤ |t| ^ 3`. -/
private lemma abs_log_one_add_sub_quadratic_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - (t - t ^ 2 / 2)| ≤ |t| ^ 3 := by
  have hbounds := abs_le.mp ht
  have h1 : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 0 < 1 + s := fun s hs => by linarith [hs.1]
  let φ : ℝ → ℝ := fun s => Real.log (1 + s) - (s - s ^ 2 / 2)
  let ψ : ℝ → ℝ := fun s => φ s - s ^ 3
  have hφ_deriv : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt φ (s ^ 2 / (1 + s)) s := fun s hs => by
    have hpos : 1 + s ≠ 0 := ne_of_gt (h1 s hs)
    have hlog : HasDerivAt (fun u => Real.log (1 + u)) ((1 + s)⁻¹) s := by
      simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).log hpos
    have hpoly : HasDerivAt (fun u => u - u ^ 2 / 2) (1 - s) s := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 * s) / 2) s := by
        simpa using (hasDerivAt_pow 2 s).div_const (2 : ℝ)
      convert (hasDerivAt_id' s).sub hsq using 1
      ring
    have hsub := hlog.sub hpoly
    convert hsub using 1
    field_simp
    ring
  have hψ_deriv : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt ψ (s ^ 2 / (1 + s) - 3 * s ^ 2) s := fun s hs => by
    have hcube : HasDerivAt (fun u : ℝ => u ^ 3) (3 * s ^ 2) s := by
      simpa using hasDerivAt_pow 3 s
    exact (hφ_deriv s hs).sub hcube
  have hφ_mono : MonotoneOn φ (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsm : s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := interior_subset hs
      rw [(hφ_deriv s hsm).deriv]
      exact div_nonneg (sq_nonneg s) (le_of_lt (h1 s hsm))
  have hψ_anti : AntitoneOn ψ (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsm : s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := interior_subset hs
      rw [(hψ_deriv s hsm).deriv]
      have hpos : 0 < 1 + s := h1 s hsm
      have hle2 : 1 / (1 + s) ≤ 3 := by
        rw [div_le_iff₀ hpos]
        linarith [hsm.1]
      have : s ^ 2 / (1 + s) = s ^ 2 * (1 / (1 + s)) := by ring
      rw [this]
      nlinarith [sq_nonneg s]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by constructor <;> norm_num
  have ht_mem : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨hbounds.1, hbounds.2⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ]
  by_cases ht0 : 0 ≤ t
  · have hge : 0 ≤ φ t := hφ0 ▸ hφ_mono h0_mem ht_mem ht0
    have hle : ψ t ≤ 0 := hψ0 ▸ hψ_anti h0_mem ht_mem ht0
    rw [abs_of_nonneg hge, abs_of_nonneg ht0]
    dsimp only [ψ] at hle
    linarith
  · push Not at ht0
    have hle : φ t ≤ 0 := hφ0 ▸ hφ_mono ht_mem h0_mem (le_of_lt ht0)
    have hge : 0 ≤ ψ t := hψ0 ▸ hψ_anti ht_mem h0_mem (le_of_lt ht0)
    rw [abs_of_nonpos hle, abs_of_neg ht0]
    dsimp only [ψ] at hge
    have hcube : (-t) ^ 3 = -(t ^ 3) := by ring
    linarith

private lemma choose_mul_pow_eq_stirling {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let q := 1 - p
    let m := n - k
    Real.sqrt (2 * Real.pi * n * p * q) * ((n.choose k : ℝ) * p ^ k * q ^ m) =
      (Real.sqrt Real.pi * Stirling.stirlingSeq n /
        (Stirling.stirlingSeq k * Stirling.stirlingSeq m)) *
      (Real.sqrt ((n * p / k) * (n * q / m))) *
      Real.exp (-((k : ℝ) * Real.log ((k : ℝ) / (n * p)) +
        (m : ℝ) * Real.log ((m : ℝ) / (n * q)))) := by
  intro q m
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hn0 : 0 < n := lt_trans hk0 hkn
  have hm0 : 0 < m := Nat.sub_pos_of_lt hkn
  have hkm : k + m = n := Nat.add_sub_of_le (le_of_lt hkn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hst_n : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n) := by
    unfold Stirling.stirlingSeq
    have hne : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hne]
  have hst_k : (k.factorial : ℝ) =
      Stirling.stirlingSeq k * (Real.sqrt (2 * k) * ((k : ℝ) / Real.exp 1) ^ k) := by
    unfold Stirling.stirlingSeq
    have hne : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hne]
  have hst_m : (m.factorial : ℝ) =
      Stirling.stirlingSeq m * (Real.sqrt (2 * m) * ((m : ℝ) / Real.exp 1) ^ m) := by
    unfold Stirling.stirlingSeq
    have hne : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hne]
  have hchoose : (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * (m.factorial : ℝ)) := by
    have hnat : n.choose k * (k.factorial * m.factorial) = n.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (le_of_lt hkn)
    have hne : (k.factorial : ℝ) * (m.factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hne]
    exact_mod_cast hnat
  have hexp_eq :
      Real.exp (-((k : ℝ) * Real.log ((k : ℝ) / (n * p)) +
        (m : ℝ) * Real.log ((m : ℝ) / (n * q)))) =
      ((n : ℝ) * p / k) ^ k * ((n : ℝ) * q / m) ^ m := by
    rw [neg_add, Real.exp_add, ← neg_mul, ← neg_mul]
    have h1 : Real.exp (-(k : ℝ) * Real.log ((k : ℝ) / (n * p))) = ((n : ℝ) * p / k) ^ k := by
      have hpos : 0 < (n : ℝ) * p / k := by positivity
      rw [show -(k : ℝ) * Real.log ((k : ℝ) / (n * p)) = (k : ℝ) * Real.log ((n : ℝ) * p / k) by
        rw [neg_mul, ← mul_neg, ← Real.log_inv, inv_div]]
      rw [← Real.log_pow, Real.exp_log (pow_pos hpos k)]
    have h2 : Real.exp (-(m : ℝ) * Real.log ((m : ℝ) / (n * q))) = ((n : ℝ) * q / m) ^ m := by
      have hpos : 0 < (n : ℝ) * q / m := by positivity
      rw [show -(m : ℝ) * Real.log ((m : ℝ) / (n * q)) = (m : ℝ) * Real.log ((n : ℝ) * q / m) by
        rw [neg_mul, ← mul_neg, ← Real.log_inv, inv_div]]
      rw [← Real.log_pow, Real.exp_log (pow_pos hpos m)]
    rw [h1, h2]
  have hpow_eq :
      (((n : ℝ) / Real.exp 1) ^ n / (((k : ℝ) / Real.exp 1) ^ k * ((m : ℝ) / Real.exp 1) ^ m)) *
        (p ^ k * q ^ m) =
      ((n : ℝ) * p / k) ^ k * ((n : ℝ) * q / m) ^ m := by
    rw [← hkm, pow_add, div_pow, div_pow, div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow]
    have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    field_simp
  have hsqrt_eq :
      Real.sqrt (2 * Real.pi * n * p * q) * (Real.sqrt (2 * n) / (Real.sqrt (2 * k) * Real.sqrt (2 * m))) =
      Real.sqrt Real.pi * Real.sqrt ((n * p / k) * (n * q / m)) := by
    have hpi_nonneg : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    have hL : Real.sqrt (2 * Real.pi * n * p * q) =
        Real.sqrt Real.pi * (Real.sqrt 2 * Real.sqrt (n * p * q)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul hpi_nonneg]
      congr 1; ring
    have hR1 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) n
    have hR2 : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt k :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) k
    have hR3 : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt m :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) m
    have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hR : Real.sqrt ((n * p / k) * (n * q / m)) =
        Real.sqrt (n * p * q) * Real.sqrt n / (Real.sqrt k * Real.sqrt m) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ n * p * q),
        ← Real.sqrt_mul (le_of_lt hk_pos),
        ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ n * p * q * n)]
      congr 1
      field_simp
    rw [hL, hR1, hR2, hR3, hR]
    field_simp
  rw [hexp_eq, ← hpow_eq, hchoose, hst_n, hst_k, hst_m]
  have hst_k_ne : Stirling.stirlingSeq k ≠ 0 := by
    unfold Stirling.stirlingSeq; positivity
  have hst_m_ne : Stirling.stirlingSeq m ≠ 0 := by
    unfold Stirling.stirlingSeq; positivity
  have hsq2k_ne : Real.sqrt (2 * (k : ℝ)) ≠ 0 := by positivity
  have hsq2m_ne : Real.sqrt (2 * (m : ℝ)) ≠ 0 := by positivity
  have hpk_ne : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
  have hpm_ne : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  calc
    Real.sqrt (2 * Real.pi * n * p * q) *
        (Stirling.stirlingSeq n * (Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n) /
          (Stirling.stirlingSeq k * (Real.sqrt (2 * k) * ((k : ℝ) / Real.exp 1) ^ k) *
            (Stirling.stirlingSeq m * (Real.sqrt (2 * m) * ((m : ℝ) / Real.exp 1) ^ m))) *
          p ^ k * q ^ m)
      = (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq m)) *
        (Real.sqrt (2 * Real.pi * n * p * q) *
          (Real.sqrt (2 * n) / (Real.sqrt (2 * k) * Real.sqrt (2 * m)))) *
        ((((n : ℝ) / Real.exp 1) ^ n /
          (((k : ℝ) / Real.exp 1) ^ k * ((m : ℝ) / Real.exp 1) ^ m)) * (p ^ k * q ^ m)) := by
          field_simp
    _ = (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq m)) *
        (Real.sqrt Real.pi * Real.sqrt ((n * p / k) * (n * q / m))) *
        ((((n : ℝ) / Real.exp 1) ^ n /
          (((k : ℝ) / Real.exp 1) ^ k * ((m : ℝ) / Real.exp 1) ^ m)) * (p ^ k * q ^ m)) := by
          rw [hsqrt_eq]
    _ = (Real.sqrt Real.pi * Stirling.stirlingSeq n /
          (Stirling.stirlingSeq k * Stirling.stirlingSeq m)) *
        Real.sqrt ((n * p / k) * (n * q / m)) *
        ((((n : ℝ) / Real.exp 1) ^ n /
          (((k : ℝ) / Real.exp 1) ^ k * ((m : ℝ) / Real.exp 1) ^ m)) * (p ^ k * q ^ m)) := by
          ring

end DeMoivreLaplace

public section

namespace DeMoivreLaplace

/-- **Local de Moivre–Laplace theorem**: for `p ∈ (0, 1)`, `q = 1 - p`, and any sequence
`k : ℕ → ℕ` such that `((k n : ℝ) - n * p) / √(n * p * q) → x`, the rescaled binomial
probabilities converge to the Gaussian density:
`√(2 * π * n * p * q) * (n.choose (k n) : ℝ) * p ^ (k n) * (1 - p) ^ (n - k n) → exp (-x ^ 2 / 2)`. -/
theorem local_limit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun n : ℕ => ((k n : ℝ) - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * p * (1 - p)))
      atTop (𝓝 x)) :
    Tendsto
      (fun n : ℕ => Real.sqrt (2 * Real.pi * (n : ℝ) * p * (1 - p)) *
        ((n.choose (k n) : ℝ) * p ^ (k n) * (1 - p) ^ (n - k n)))
      atTop (𝓝 (Real.exp (-(x ^ 2) / 2))) := by
  set q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  let xn : ℕ → ℝ := fun n => ((k n : ℝ) - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * p * q)
  let un : ℕ → ℝ := fun n => ((k n : ℝ) - (n : ℝ) * p) / ((n : ℝ) * p)
  let vn : ℕ → ℝ := fun n => -((k n : ℝ) - (n : ℝ) * p) / ((n : ℝ) * q)
  have hinv_sqrt_np : Tendsto (fun n : ℕ => Real.sqrt (q / ((n : ℝ) * p))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => q / ((n : ℝ) * p)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const hp0)
    simpa [Real.sqrt_zero] using h1.sqrt
  have hinv_sqrt_nq : Tendsto (fun n : ℕ => Real.sqrt (p / ((n : ℝ) * q))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => p / ((n : ℝ) * q)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const hq0)
    simpa [Real.sqrt_zero] using h1.sqrt
  have hun_eq : ∀ᶠ n : ℕ in atTop, un n = xn n * Real.sqrt (q / ((n : ℝ) * p)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    dsimp only [un, xn]
    have hsq : Real.sqrt (q / ((n : ℝ) * p)) / Real.sqrt ((n : ℝ) * p * q) = 1 / ((n : ℝ) * p) := by
      rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ q / ((n : ℝ) * p)),
        div_div, show ((n : ℝ) * p) * ((n : ℝ) * p * q) = q * ((n : ℝ) * p) ^ 2 by ring,
        div_mul_cancel_left₀ (ne_of_gt hq0), Real.sqrt_inv,
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) * p), one_div]
    calc
      ((k n : ℝ) - (n : ℝ) * p) / ((n : ℝ) * p)
        = ((k n : ℝ) - (n : ℝ) * p) * (1 / ((n : ℝ) * p)) := by rw [mul_one_div]
      _ = ((k n : ℝ) - (n : ℝ) * p) * (Real.sqrt (q / ((n : ℝ) * p)) / Real.sqrt ((n : ℝ) * p * q)) := by
            rw [hsq]
      _ = ((k n : ℝ) - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * p * q) * Real.sqrt (q / ((n : ℝ) * p)) := by
            ring
  have hvn_eq : ∀ᶠ n : ℕ in atTop, vn n = -(xn n * Real.sqrt (p / ((n : ℝ) * q))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    dsimp only [vn, xn]
    rw [neg_div]
    congr 1
    have hsq : Real.sqrt (p / ((n : ℝ) * q)) / Real.sqrt ((n : ℝ) * p * q) = 1 / ((n : ℝ) * q) := by
      rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ p / ((n : ℝ) * q)),
        div_div, show ((n : ℝ) * q) * ((n : ℝ) * p * q) = p * ((n : ℝ) * q) ^ 2 by ring,
        div_mul_cancel_left₀ (ne_of_gt hp0), Real.sqrt_inv,
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) * q), one_div]
    calc
      ((k n : ℝ) - (n : ℝ) * p) / ((n : ℝ) * q)
        = ((k n : ℝ) - (n : ℝ) * p) * (1 / ((n : ℝ) * q)) := by rw [mul_one_div]
      _ = ((k n : ℝ) - (n : ℝ) * p) * (Real.sqrt (p / ((n : ℝ) * q)) / Real.sqrt ((n : ℝ) * p * q)) := by
            rw [hsq]
      _ = ((k n : ℝ) - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * p * q) * Real.sqrt (p / ((n : ℝ) * q)) := by
            ring
  have hun_zero : Tendsto un atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => xn n * Real.sqrt (q / ((n : ℝ) * p))) atTop (𝓝 (x * 0)) :=
      hk.mul hinv_sqrt_np
    rw [mul_zero] at h0
    exact h0.congr' (hun_eq.mono fun _ h => h.symm)
  have hvn_zero : Tendsto vn atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => -(xn n * Real.sqrt (p / ((n : ℝ) * q)))) atTop (𝓝 (-(x * 0))) :=
      (hk.mul hinv_sqrt_nq).neg
    rw [mul_zero, neg_zero] at h0
    exact h0.congr' (hvn_eq.mono fun _ h => h.symm)
  have hun_small : ∀ᶠ n : ℕ in atTop, |un n| ≤ 1 / 2 := by
    have h1 := Metric.tendsto_atTop.mp hun_zero (1 / 2) (by norm_num)
    obtain ⟨N, hN⟩ := h1
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    exact le_of_lt (by simpa [Real.dist_eq] using hN n hn)
  have hvn_small : ∀ᶠ n : ℕ in atTop, |vn n| ≤ 1 / 2 := by
    have h1 := Metric.tendsto_atTop.mp hvn_zero (1 / 2) (by norm_num)
    obtain ⟨N, hN⟩ := h1
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    exact le_of_lt (by simpa [Real.dist_eq] using hN n hn)
  have hkn_bounds : ∀ᶠ n : ℕ in atTop, 0 < k n ∧ k n < n := by
    filter_upwards [Filter.eventually_ge_atTop 1, hun_small, hvn_small] with n hn hu hv
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hu1 : -(1 / 2 : ℝ) ≤ un n := (abs_le.mp hu).1
    have hv1 : -(1 / 2 : ℝ) ≤ vn n := (abs_le.mp hv).1
    have hkp : 0 < (k n : ℝ) := by
      have h1 : -(1 / 2 : ℝ) * ((n : ℝ) * p) ≤ (k n : ℝ) - (n : ℝ) * p :=
        (le_div_iff₀ (mul_pos hn_pos hp0)).mp hu1
      nlinarith [mul_pos hn_pos hp0]
    have hkn_lt : (k n : ℝ) < (n : ℝ) := by
      have h1 : -(1 / 2 : ℝ) * ((n : ℝ) * q) ≤ -((k n : ℝ) - (n : ℝ) * p) :=
        (le_div_iff₀ (mul_pos hn_pos hq0)).mp hv1
      have hnq : 0 < (n : ℝ) * q := mul_pos hn_pos hq0
      have hsum : (n : ℝ) * p + (n : ℝ) * q = (n : ℝ) := by dsimp only [q]; ring
      linarith
    exact ⟨Nat.cast_pos.mp hkp, Nat.cast_lt.mp hkn_lt⟩
  have hk_atTop : Tendsto k atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hun_small
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (2 * (M : ℝ) / p + 1)
    refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn)
    have hu1 : -(1 / 2 : ℝ) ≤ un n := (abs_le.mp (hN₁ n hn1)).1
    have h1 : -(1 / 2 : ℝ) * ((n : ℝ) * p) ≤ (k n : ℝ) - (n : ℝ) * p :=
      (le_div_iff₀ (mul_pos hn_pos hp0)).mp hu1
    have h2 : 2 * (M : ℝ) / p ≤ (n : ℝ) :=
      le_trans (by linarith) (le_trans hN₂ (Nat.cast_le.mpr hn2))
    have h3 : 2 * (M : ℝ) ≤ (n : ℝ) * p := (div_le_iff₀ hp0).mp h2
    exact Nat.cast_le.mp (show (M : ℝ) ≤ (k n : ℝ) by linarith)
  have hm_atTop : Tendsto (fun n => n - k n) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hvn_small
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hkn_bounds
    obtain ⟨N₃, hN₃⟩ := exists_nat_ge (2 * (M : ℝ) / q + 1)
    refine ⟨max (max N₁ N₂) (max N₃ 1), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    have hv1 : -(1 / 2 : ℝ) ≤ vn n := (abs_le.mp (hN₁ n hn1)).1
    have h1 : -(1 / 2 : ℝ) * ((n : ℝ) * q) ≤ -((k n : ℝ) - (n : ℝ) * p) :=
      (le_div_iff₀ (mul_pos hn_pos hq0)).mp hv1
    have h2 : 2 * (M : ℝ) / q ≤ (n : ℝ) :=
      le_trans (by linarith) (le_trans hN₃ (Nat.cast_le.mpr hn3))
    have h3 : 2 * (M : ℝ) ≤ (n : ℝ) * q := (div_le_iff₀ hq0).mp h2
    have hle_kn : k n ≤ n := le_of_lt (hN₂ n hn2).2
    have hcast : ((n - k n : ℕ) : ℝ) = (n : ℝ) - (k n : ℝ) := Nat.cast_sub hle_kn
    have hsum : (n : ℝ) * p + (n : ℝ) * q = (n : ℝ) := by dsimp only [q]; ring
    exact Nat.cast_le.mp (by rw [hcast]; linarith)
  -- Factor 1: Stirling ratio → 1
  have hF1 : Tendsto
      (fun n => Real.sqrt Real.pi * Stirling.stirlingSeq n /
        (Stirling.stirlingSeq (k n) * Stirling.stirlingSeq (n - k n)))
      atTop (𝓝 1) := by
    have hst_n := Stirling.tendsto_stirlingSeq_sqrt_pi
    have hst_k := hst_n.comp hk_atTop
    have hst_m := hst_n.comp hm_atTop
    have hnum := hst_n.const_mul (Real.sqrt Real.pi)
    have hden := hst_k.mul hst_m
    have hden_ne : Real.sqrt Real.pi * Real.sqrt Real.pi ≠ 0 := by positivity
    have hdiv := hnum.div hden hden_ne
    rw [div_self hden_ne] at hdiv
    exact hdiv.congr fun _ => rfl
  -- Factor 2: Square-root ratio → 1
  have hF2 : Tendsto
      (fun n : ℕ => Real.sqrt (((n : ℝ) * p / (k n : ℝ)) * ((n : ℝ) * q / ((n - k n : ℕ) : ℝ))))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => (k n : ℝ) / ((n : ℝ) * p)) atTop (𝓝 1) := by
      have hadd : Tendsto (fun n => 1 + un n) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hun_zero
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      dsimp only [un]
      have hne : (n : ℝ) * p ≠ 0 := ne_of_gt (mul_pos hn_pos hp0)
      field_simp
      ring
    have h2 : Tendsto (fun n => ((n - k n : ℕ) : ℝ) / ((n : ℝ) * q)) atTop (𝓝 1) := by
      have hadd : Tendsto (fun n => 1 + vn n) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hvn_zero
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hkn_bounds] with n hn hkb
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      dsimp only [vn]
      rw [Nat.cast_sub (le_of_lt hkb.2)]
      have hne : (n : ℝ) * q ≠ 0 := ne_of_gt (mul_pos hn_pos hq0)
      have hsum : (n : ℝ) * p + (n : ℝ) * q = (n : ℝ) := by dsimp only [q]; ring
      field_simp
      linarith
    have hprod : Tendsto (fun n : ℕ => ((n : ℝ) * p / (k n : ℝ)) * ((n : ℝ) * q / ((n - k n : ℕ) : ℝ)))
        atTop (𝓝 1) := by
      have hinv1 := h1.inv₀ one_ne_zero
      have hinv2 := h2.inv₀ one_ne_zero
      simpa [inv_div] using hinv1.mul hinv2
    simpa [Real.sqrt_one] using hprod.sqrt
  -- Factor 3: Exponent `k n * log (k n / (n * p)) + (n - k n) * log ((n - k n) / (n * q)) → x^2 / 2`
  have hExp : Tendsto
      (fun n => (k n : ℝ) * Real.log ((k n : ℝ) / ((n : ℝ) * p)) +
        ((n - k n : ℕ) : ℝ) * Real.log (((n - k n : ℕ) : ℝ) / ((n : ℝ) * q)))
      atTop (𝓝 (x ^ 2 / 2)) := by
    -- Show `n * p * |un n|^3 → 0` and `n * q * |vn n|^3 → 0`
    have hu3_zero : Tendsto (fun n : ℕ => (n : ℝ) * p * |un n| ^ 3) atTop (𝓝 0) := by
      have hlim : Tendsto
          (fun n => |xn n| ^ 3 * q * Real.sqrt (q / ((n : ℝ) * p)))
          atTop (𝓝 (|x| ^ 3 * q * 0)) :=
        ((hk.abs.pow 3).mul_const q).mul hinv_sqrt_np
      rw [mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hun_eq] with n hn hu
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      rw [hu, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
      have hsq3 : Real.sqrt (q / ((n : ℝ) * p)) ^ 3 =
          (q / ((n : ℝ) * p)) * Real.sqrt (q / ((n : ℝ) * p)) := by
        rw [pow_succ, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q / ((n : ℝ) * p))]
      rw [hsq3]
      have hne : (n : ℝ) * p ≠ 0 := ne_of_gt (mul_pos hn_pos hp0)
      field_simp
    have hv3_zero : Tendsto (fun n : ℕ => (n : ℝ) * q * |vn n| ^ 3) atTop (𝓝 0) := by
      have hlim : Tendsto
          (fun n => |xn n| ^ 3 * p * Real.sqrt (p / ((n : ℝ) * q)))
          atTop (𝓝 (|x| ^ 3 * p * 0)) :=
        ((hk.abs.pow 3).mul_const p).mul hinv_sqrt_nq
      rw [mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hvn_eq] with n hn hv
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      rw [hv, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
      have hsq3 : Real.sqrt (p / ((n : ℝ) * q)) ^ 3 =
          (p / ((n : ℝ) * q)) * Real.sqrt (p / ((n : ℝ) * q)) := by
        rw [pow_succ, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p / ((n : ℝ) * q))]
      rw [hsq3]
      have hne : (n : ℝ) * q ≠ 0 := ne_of_gt (mul_pos hn_pos hq0)
      field_simp
    have hmain : Tendsto (fun n => xn n ^ 2 / 2) atTop (𝓝 (x ^ 2 / 2)) :=
      (hk.pow 2).div_const 2
    -- Show the difference between the exponent and `xn n ^ 2 / 2` tends to `0`.
    have hdiff_zero : Tendsto
        (fun n =>
          ((k n : ℝ) * Real.log ((k n : ℝ) / ((n : ℝ) * p)) +
            ((n - k n : ℕ) : ℝ) * Real.log (((n - k n : ℕ) : ℝ) / ((n : ℝ) * q))) -
          xn n ^ 2 / 2)
        atTop (𝓝 0) := by
      have hbound_zero : Tendsto
          (fun n : ℕ => 2 * ((n : ℝ) * p * |un n| ^ 3) + 2 * ((n : ℝ) * q * |vn n| ^ 3))
          atTop (𝓝 0) := by
        simpa using (hu3_zero.const_mul 2).add (hv3_zero.const_mul 2)
      rw [Metric.tendsto_atTop] at hbound_zero ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hbound_zero ε hε
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        (Filter.eventually_ge_atTop 1 |>.and (hun_small.and (hvn_small.and hkn_bounds)))
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      obtain ⟨hn1, hu_sm, hv_sm, hkb⟩ := hN₂ n (le_trans (le_max_right _ _) hn)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hnp_pos : 0 < (n : ℝ) * p := mul_pos hn_pos hp0
      have hnq_pos : 0 < (n : ℝ) * q := mul_pos hn_pos hq0
      have hkn_eq : (k n : ℝ) = (n : ℝ) * p * (1 + un n) := by
        dsimp only [un]; field_simp; ring
      have hmn_eq : ((n - k n : ℕ) : ℝ) = (n : ℝ) * q * (1 + vn n) := by
        rw [Nat.cast_sub (le_of_lt hkb.2)]
        dsimp only [vn]
        have hsum : (n : ℝ) * p + (n : ℝ) * q = (n : ℝ) := by dsimp only [q]; ring
        field_simp
        linarith
      have hkp_ratio : (k n : ℝ) / ((n : ℝ) * p) = 1 + un n := by
        rw [hkn_eq, mul_div_cancel_left₀ _ (ne_of_gt hnp_pos)]
      have hmq_ratio : ((n - k n : ℕ) : ℝ) / ((n : ℝ) * q) = 1 + vn n := by
        rw [hmn_eq, mul_div_cancel_left₀ _ (ne_of_gt hnq_pos)]
      have hquad :
          (k n : ℝ) * (un n - un n ^ 2 / 2) + ((n - k n : ℕ) : ℝ) * (vn n - vn n ^ 2 / 2) -
            xn n ^ 2 / 2 =
          -(1 / 2 : ℝ) * ((n : ℝ) * p * un n ^ 3) - (1 / 2 : ℝ) * ((n : ℝ) * q * vn n ^ 3) := by
        rw [hkn_eq, hmn_eq]
        have hcancel : (n : ℝ) * p * un n + (n : ℝ) * q * vn n = 0 := by
          dsimp only [un, vn]; field_simp; ring
        have hsq_sum : (n : ℝ) * p * un n ^ 2 + (n : ℝ) * q * vn n ^ 2 = xn n ^ 2 := by
          dsimp only [un, vn, xn]
          simp only [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) * p * q)]
          have hsum : p + q = 1 := by dsimp only [q]; ring
          have hne_p : p ≠ 0 := ne_of_gt hp0
          have hne_q : q ≠ 0 := ne_of_gt hq0
          have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          field_simp
          linear_combination ((k n : ℝ) - (n : ℝ) * p) ^ 2 * hsum
        linear_combination hcancel + (1 / 2 : ℝ) * hsq_sum
      set ru : ℝ := Real.log (1 + un n) - (un n - un n ^ 2 / 2)
      set rv : ℝ := Real.log (1 + vn n) - (vn n - vn n ^ 2 / 2)
      have hru : |ru| ≤ |un n| ^ 3 := abs_log_one_add_sub_quadratic_le hu_sm
      have hrv : |rv| ≤ |vn n| ^ 3 := abs_log_one_add_sub_quadratic_le hv_sm
      have hdecomp :
          ((k n : ℝ) * Real.log ((k n : ℝ) / ((n : ℝ) * p)) +
            ((n - k n : ℕ) : ℝ) * Real.log (((n - k n : ℕ) : ℝ) / ((n : ℝ) * q))) -
          xn n ^ 2 / 2 =
          ((k n : ℝ) * ru - (1 / 2 : ℝ) * ((n : ℝ) * p * un n ^ 3)) +
            (((n - k n : ℕ) : ℝ) * rv - (1 / 2 : ℝ) * ((n : ℝ) * q * vn n ^ 3)) := by
        rw [hkp_ratio, hmq_ratio]
        have h1 : Real.log (1 + un n) = (un n - un n ^ 2 / 2) + ru := by dsimp only [ru]; ring
        have h2 : Real.log (1 + vn n) = (vn n - vn n ^ 2 / 2) + rv := by dsimp only [rv]; ring
        rw [h1, h2]
        linear_combination hquad
      have h1u : 1 + un n ≤ 3 / 2 := by linarith [(abs_le.mp hu_sm).2]
      have h1v : 1 + vn n ≤ 3 / 2 := by linarith [(abs_le.mp hv_sm).2]
      have hterm_u : |(k n : ℝ) * ru - (1 / 2 : ℝ) * ((n : ℝ) * p * un n ^ 3)| ≤
          2 * ((n : ℝ) * p * |un n| ^ 3) := by
        have htri : |(k n : ℝ) * ru - (1 / 2 : ℝ) * ((n : ℝ) * p * un n ^ 3)| ≤
            |(k n : ℝ) * ru| + |(1 / 2 : ℝ) * ((n : ℝ) * p * un n ^ 3)| := abs_sub _ _
        have ha1 : |(k n : ℝ) * ru| ≤ (3 / 2 : ℝ) * ((n : ℝ) * p * |un n| ^ 3) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hkn_eq]
          have hpos1 : 0 ≤ (n : ℝ) * p * (1 + un n) := by
            rw [← hkn_eq]; exact Nat.cast_nonneg _
          calc
            (n : ℝ) * p * (1 + un n) * |ru|
              ≤ (n : ℝ) * p * (1 + un n) * |un n| ^ 3 :=
                  mul_le_mul_of_nonneg_left hru hpos1
            _ ≤ (n : ℝ) * p * (3 / 2 : ℝ) * |un n| ^ 3 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h1u (le_of_lt hnp_pos))
                    (pow_nonneg (abs_nonneg _) 3)
            _ = (3 / 2 : ℝ) * ((n : ℝ) * p * |un n| ^ 3) := by ring
        have ha2 : |(1 / 2 : ℝ) * ((n : ℝ) * p * un n ^ 3)| =
            (1 / 2 : ℝ) * ((n : ℝ) * p * |un n| ^ 3) := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos hnp_pos]
        linarith
      have hterm_v : |((n - k n : ℕ) : ℝ) * rv - (1 / 2 : ℝ) * ((n : ℝ) * q * vn n ^ 3)| ≤
          2 * ((n : ℝ) * q * |vn n| ^ 3) := by
        have htri : |((n - k n : ℕ) : ℝ) * rv - (1 / 2 : ℝ) * ((n : ℝ) * q * vn n ^ 3)| ≤
            |((n - k n : ℕ) : ℝ) * rv| + |(1 / 2 : ℝ) * ((n : ℝ) * q * vn n ^ 3)| := abs_sub _ _
        have ha1 : |((n - k n : ℕ) : ℝ) * rv| ≤ (3 / 2 : ℝ) * ((n : ℝ) * q * |vn n| ^ 3) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hmn_eq]
          have hpos1 : 0 ≤ (n : ℝ) * q * (1 + vn n) := by
            rw [← hmn_eq]; exact Nat.cast_nonneg _
          calc
            (n : ℝ) * q * (1 + vn n) * |rv|
              ≤ (n : ℝ) * q * (1 + vn n) * |vn n| ^ 3 :=
                  mul_le_mul_of_nonneg_left hrv hpos1
            _ ≤ (n : ℝ) * q * (3 / 2 : ℝ) * |vn n| ^ 3 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h1v (le_of_lt hnq_pos))
                    (pow_nonneg (abs_nonneg _) 3)
            _ = (3 / 2 : ℝ) * ((n : ℝ) * q * |vn n| ^ 3) := by ring
        have ha2 : |(1 / 2 : ℝ) * ((n : ℝ) * q * vn n ^ 3)| =
            (1 / 2 : ℝ) * ((n : ℝ) * q * |vn n| ^ 3) := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos hnq_pos]
        linarith
      have hN1_lt : 2 * ((n : ℝ) * p * |un n| ^ 3) + 2 * ((n : ℝ) * q * |vn n| ^ 3) < ε := by
        have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
        rw [Real.dist_eq, sub_zero] at h1
        exact lt_of_le_of_lt (le_abs_self _) h1
      rw [Real.dist_eq, sub_zero, hdecomp]
      exact lt_of_le_of_lt (le_trans (abs_add_le _ _) (add_le_add hterm_u hterm_v)) hN1_lt
    have hsum := hmain.add hdiff_zero
    rw [add_zero] at hsum
    exact hsum.congr fun n => by ring
  have hF3 : Tendsto
      (fun n : ℕ => Real.exp (-((k n : ℝ) * Real.log ((k n : ℝ) / ((n : ℝ) * p)) +
        ((n - k n : ℕ) : ℝ) * Real.log (((n - k n : ℕ) : ℝ) / ((n : ℝ) * q)))))
      atTop (𝓝 (Real.exp (-(x ^ 2) / 2))) := by
    have h1 := (Real.continuous_exp.tendsto (-(x ^ 2 / 2))).comp hExp.neg
    simpa [Function.comp_def, neg_div] using h1
  have hprod := (hF1.mul hF2).mul hF3
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hkn_bounds] with n hkb
  exact (choose_mul_pow_eq_stirling hkb.1 hkb.2 hp0 hp1).symm

/-- **Local de Moivre–Laplace theorem (asymptotic ratio form)**: the ratio of the binomial
probability `(n.choose (k n)) * p^(k n) * (1 - p)^(n - k n)` to the Gaussian approximation
`exp (-x^2 / 2) / √(2 * π * n * p * (1 - p))` converges to `1`. -/
theorem local_limit_ratio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun n : ℕ => ((k n : ℝ) - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * p * (1 - p)))
      atTop (𝓝 x)) :
    Tendsto
      (fun n : ℕ =>
        ((n.choose (k n) : ℝ) * p ^ (k n) * (1 - p) ^ (n - k n)) /
          (Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi * (n : ℝ) * p * (1 - p))))
      atTop (𝓝 1) := by
  have h := (local_limit hp0 hp1 hk).div_const (Real.exp (-(x ^ 2) / 2))
  rw [div_self (Real.exp_ne_zero _)] at h
  refine h.congr fun n => ?_
  rw [div_div_eq_mul_div, mul_comm]

end DeMoivreLaplace

end
