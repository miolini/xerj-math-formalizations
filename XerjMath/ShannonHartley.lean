module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shannon–Hartley theorem and maximum entropy of the Gaussian distribution

This file proves the Shannon–Hartley theorem (`Q1756194` in the Xerj Math observatory / Mathlib
1000+ list) and the maximum differential entropy property of the Gaussian distribution:

* `ShannonHartley.diffEntropy`: differential entropy `h(p) = -∫ x, p x * Real.log (p x)`.
* `ShannonHartley.diffEntropy_gaussianPDFReal`: closed form
  `diffEntropy (gaussianPDFReal 0 v) = (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * v)`
  for any positive variance `v : ℝ≥0` (`v ≠ 0`).
* `ShannonHartley.diffEntropy_le_gaussian`: **Maximum entropy of the Gaussian distribution** —
  among all probability densities `p : ℝ → ℝ` with second moment `∫ x, x ^ 2 * p x ≤ v`,
  `diffEntropy p ≤ (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * v)`, with equality attained by
  `gaussianPDFReal 0 v`.
* `ShannonHartley.shannon_hartley_nats` and `ShannonHartley.shannon_hartley_nats_eq_gaussian`:
  **Shannon–Hartley AWGN channel capacity theorem (in nats)** — for signal power `S ≥ 0`, noise
  power `N > 0`, and any output density `p_Y` with `∫ y, y ^ 2 * p_Y y ≤ S + N`,
  `diffEntropy p_Y - diffEntropy (gaussianPDFReal 0 N) ≤ (1 / 2) * Real.log (1 + S / N)`, with
  equality attained by `p_Y = gaussianPDFReal 0 (S + N)`.
* `ShannonHartley.shannon_hartley_bits` and `ShannonHartley.shannon_hartley_bits_eq_gaussian`:
  bandwidth-`B` capacity formula in bits/second,
  `B * (2 * (diffEntropy p_Y - diffEntropy (gaussianPDFReal 0 N)) / Real.log 2) ≤ B * Real.logb 2 (1 + S / N)`,
  with equality for `p_Y = gaussianPDFReal 0 (S + N)`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace ShannonHartley

/-- Pointwise Gibbs's inequality: for `p ≥ 0` and `q > 0`,
`-(p * log p) ≤ -(p * log q) + (q - p)`. -/
private lemma neg_mul_log_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    -(p * Real.log p) ≤ -(p * Real.log q) + (q - p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp; linarith
  · have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hmul : p * Real.log (q / p) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
    rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp_pos)] at hmul
    have hrhs : p * (q / p - 1) = q - p := by
      field_simp [ne_of_gt hp_pos]
    linarith

/-- Logarithm of the zero-mean Gaussian PDF `gaussianPDFReal 0 v`. -/
private lemma log_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal 0 v x) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) - x ^ 2 / (2 * (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2piv_pos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  rw [gaussianPDFReal, sub_zero, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
    Real.log_inv, Real.log_sqrt (le_of_lt h2piv_pos), Real.log_exp]
  ring

/-- Integrability of `x ↦ x ^ 2 * gaussianPDFReal 0 v x` and its exact value `(v : ℝ)`. -/
private lemma integrable_and_integral_sq_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ => x ^ 2 * gaussianPDFReal 0 v x) ∧
      (∫ x : ℝ, x ^ 2 * gaussianPDFReal 0 v x) = (v : ℝ) := by
  have hmemLp : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hint_sq_g : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
    simpa [pow_two] using hmemLp.integrable_sq
  have hg_eq : gaussianReal 0 v = volume.withDensity (gaussianPDF 0 v) :=
    gaussianReal_of_var_ne_zero 0 hv
  have hmeas_pdf : Measurable (gaussianPDF 0 v) := measurable_gaussianPDF 0 v
  have hlt_top : ∀ᵐ x ∂volume, gaussianPDF 0 v x < ⊤ :=
    Filter.Eventually.of_forall fun x => by
      simp [gaussianPDF]
  have hint_mul : Integrable (fun x : ℝ => x ^ 2 * gaussianPDFReal 0 v x) := by
    rw [hg_eq] at hint_sq_g
    have h1 := (integrable_withDensity_iff hmeas_pdf hlt_top).mp hint_sq_g
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x)]
  refine ⟨hint_mul, ?_⟩
  have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
  rw [variance_eq_integral hmemLp.aemeasurable] at hvar
  have hmean : ∫ x : ℝ, x ∂(gaussianReal 0 v) = 0 := by
    simp
  simp only [id_eq, hmean, sub_zero] at hvar
  rw [hg_eq, integral_withDensity_eq_integral_toReal_smul hmeas_pdf hlt_top] at hvar
  have hcongr : (fun x : ℝ => (gaussianPDF 0 v x).toReal • x ^ 2) =
      (fun x : ℝ => x ^ 2 * gaussianPDFReal 0 v x) := by
    ext x
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), mul_comm]
  rwa [hcongr] at hvar

end ShannonHartley

public section

namespace ShannonHartley

/-- Differential entropy of a probability density `p : ℝ → ℝ` with respect to Lebesgue measure
(in nats): `h(p) = -∫ x, p x * Real.log (p x)`. -/
noncomputable def diffEntropy (p : ℝ → ℝ) : ℝ :=
  -∫ x : ℝ, p x * Real.log (p x)

/-- **Differential entropy of the Gaussian distribution**: for any positive variance `v : ℝ≥0`
(`v ≠ 0`),
`diffEntropy (gaussianPDFReal 0 v) = (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * v)`. -/
theorem diffEntropy_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    diffEntropy (gaussianPDFReal 0 v) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2piv_pos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  obtain ⟨hsq_int, hsq_val⟩ := integrable_and_integral_sq_mul_gaussianPDFReal hv
  have hpdf_int : Integrable (gaussianPDFReal 0 v) := integrable_gaussianPDFReal 0 v
  have hpdf_one : (∫ x : ℝ, gaussianPDFReal 0 v x) = 1 := integral_gaussianPDFReal_eq_one 0 hv
  have hrew : (fun x : ℝ => gaussianPDFReal 0 v x * Real.log (gaussianPDFReal 0 v x)) =
      (fun x : ℝ => (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ))) * gaussianPDFReal 0 v x -
        (2 * (v : ℝ))⁻¹ * (x ^ 2 * gaussianPDFReal 0 v x)) := by
    ext x
    rw [log_gaussianPDFReal hv x]
    ring
  rw [diffEntropy, hrew, integral_sub (hpdf_int.const_mul _) (hsq_int.const_mul _),
    integral_const_mul, integral_const_mul, hpdf_one, hsq_val]
  have hlog_exp : Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) =
      Real.log (2 * Real.pi * (v : ℝ)) + 1 := by
    have heq : 2 * Real.pi * Real.exp 1 * (v : ℝ) = (2 * Real.pi * (v : ℝ)) * Real.exp 1 := by ring
    rw [heq, Real.log_mul (ne_of_gt h2piv_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  rw [hlog_exp]
  field_simp [ne_of_gt hv_pos]
  ring

/-- **Maximum entropy of the Gaussian distribution**: for any probability density `p : ℝ → ℝ`
with second moment `∫ x, x ^ 2 * p x ≤ v` (`v : ℝ≥0`, `v ≠ 0`),
`diffEntropy p ≤ (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * v)`. -/
theorem diffEntropy_le_gaussian {p : ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_int : Integrable p)
    (hp_one : (∫ x : ℝ, p x) = 1)
    (hp_sq_int : Integrable (fun x : ℝ => x ^ 2 * p x))
    (hp_log_int : Integrable (fun x : ℝ => p x * Real.log (p x)))
    (hp_var : (∫ x : ℝ, x ^ 2 * p x) ≤ (v : ℝ)) :
    diffEntropy p ≤ (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2piv_pos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  let q : ℝ → ℝ := gaussianPDFReal 0 v
  have hq_pos : ∀ x, 0 < q x := fun x => gaussianPDFReal_pos 0 v x hv
  have hq_int : Integrable q := integrable_gaussianPDFReal 0 v
  have hq_one : (∫ x : ℝ, q x) = 1 := integral_gaussianPDFReal_eq_one 0 hv
  have hp_logq_eq : (fun x : ℝ => -(p x * Real.log (q x))) =
      (fun x : ℝ => ((1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ))) * p x +
        (2 * (v : ℝ))⁻¹ * (x ^ 2 * p x)) := by
    ext x
    dsimp only [q]
    rw [log_gaussianPDFReal hv x]
    ring
  have hp_logq_int : Integrable (fun x : ℝ => -(p x * Real.log (q x))) := by
    rw [hp_logq_eq]
    exact (hp_int.const_mul _).add (hp_sq_int.const_mul _)
  have hqp_int : Integrable (fun x : ℝ => q x - p x) := hq_int.sub hp_int
  have hrhs_int : Integrable (fun x : ℝ => -(p x * Real.log (q x)) + (q x - p x)) :=
    hp_logq_int.add hqp_int
  have hle_int : (∫ x : ℝ, -(p x * Real.log (p x))) ≤
      ∫ x : ℝ, (-(p x * Real.log (q x)) + (q x - p x)) :=
    integral_mono hp_log_int.neg hrhs_int fun x => neg_mul_log_le (hp_nonneg x) (hq_pos x)
  rw [integral_neg] at hle_int
  rw [integral_add hp_logq_int hqp_int, integral_sub hq_int hp_int,
    hq_one, hp_one, sub_self, add_zero, hp_logq_eq,
    integral_add (hp_int.const_mul _) (hp_sq_int.const_mul _),
    integral_const_mul, integral_const_mul, hp_one, mul_one] at hle_int
  have hvar_mul : (2 * (v : ℝ))⁻¹ * (∫ x : ℝ, x ^ 2 * p x) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hp_var (inv_nonneg.mpr (by positivity : 0 ≤ 2 * (v : ℝ)))
    have h2 : (2 * (v : ℝ))⁻¹ * (v : ℝ) = 1 / 2 := by field_simp [ne_of_gt hv_pos]
    linarith
  have hlog_exp : Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) =
      Real.log (2 * Real.pi * (v : ℝ)) + 1 := by
    have heq : 2 * Real.pi * Real.exp 1 * (v : ℝ) = (2 * Real.pi * (v : ℝ)) * Real.exp 1 := by ring
    rw [heq, Real.log_mul (ne_of_gt h2piv_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  rw [diffEntropy, hlog_exp]
  linarith

/-- **Shannon–Hartley theorem (AWGN capacity bound in nats)**: for signal power `S : ℝ≥0`,
positive noise power `N : ℝ≥0` (`N ≠ 0`), and any channel output density `p_Y : ℝ → ℝ` with
second moment `∫ y, y ^ 2 * p_Y y ≤ S + N`,
`diffEntropy p_Y - diffEntropy (gaussianPDFReal 0 N) ≤ (1 / 2) * Real.log (1 + S / N)`. -/
theorem shannon_hartley_nats {S N : ℝ≥0} (hN : N ≠ 0) {p_Y : ℝ → ℝ}
    (hp_nonneg : ∀ y, 0 ≤ p_Y y)
    (hp_int : Integrable p_Y)
    (hp_one : (∫ y : ℝ, p_Y y) = 1)
    (hp_sq_int : Integrable (fun y : ℝ => y ^ 2 * p_Y y))
    (hp_log_int : Integrable (fun y : ℝ => p_Y y * Real.log (p_Y y)))
    (hp_var : (∫ y : ℝ, y ^ 2 * p_Y y) ≤ (S : ℝ) + (N : ℝ)) :
    diffEntropy p_Y - diffEntropy (gaussianPDFReal 0 N) ≤
      (1 / 2 : ℝ) * Real.log (1 + (S : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN)
  have hSN_ne : S + N ≠ 0 := by
    intro h
    have : (N : ℝ) ≤ (S + N : ℝ≥0) := by exact_mod_cast le_add_left (le_refl N)
    rw [h] at this
    simp at this
    linarith
  have hhp : diffEntropy p_Y ≤
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((S + N : ℝ≥0) : ℝ)) :=
    diffEntropy_le_gaussian hSN_ne hp_nonneg hp_int hp_one hp_sq_int hp_log_int
      (by simpa [NNReal.coe_add] using hp_var)
  rw [diffEntropy_gaussianPDFReal hN]
  have hratio : 2 * Real.pi * Real.exp 1 * ((S + N : ℝ≥0) : ℝ) =
      (2 * Real.pi * Real.exp 1 * (N : ℝ)) * (1 + (S : ℝ) / (N : ℝ)) := by
    rw [NNReal.coe_add]
    field_simp [ne_of_gt hN_pos]
    ring
  rw [hratio, Real.log_mul (by positivity) (by positivity)] at hhp
  linarith

/-- **Shannon–Hartley theorem (capacity attainment in nats)**: the Gaussian output density
`gaussianPDFReal 0 (S + N)` (produced by a Gaussian input of power `S` plus independent Gaussian
noise of power `N`) attains the exact AWGN channel capacity `(1 / 2) * Real.log (1 + S / N)`. -/
theorem shannon_hartley_nats_eq_gaussian {S N : ℝ≥0} (hN : N ≠ 0) :
    diffEntropy (gaussianPDFReal 0 (S + N)) - diffEntropy (gaussianPDFReal 0 N) =
      (1 / 2 : ℝ) * Real.log (1 + (S : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN)
  have hSN_ne : S + N ≠ 0 := by
    intro h
    have : (N : ℝ) ≤ (S + N : ℝ≥0) := by exact_mod_cast le_add_left (le_refl N)
    rw [h] at this
    simp at this
    linarith
  rw [diffEntropy_gaussianPDFReal hSN_ne, diffEntropy_gaussianPDFReal hN]
  have hratio : 2 * Real.pi * Real.exp 1 * ((S + N : ℝ≥0) : ℝ) =
      (2 * Real.pi * Real.exp 1 * (N : ℝ)) * (1 + (S : ℝ) / (N : ℝ)) := by
    rw [NNReal.coe_add]
    field_simp [ne_of_gt hN_pos]
    ring
  rw [hratio, Real.log_mul (by positivity) (by positivity)]
  ring

/-- **Shannon–Hartley theorem (bandwidth `B` capacity bound in bits/second)**: for bandwidth
`B > 0`, signal power `S : ℝ≥0`, positive noise power `N : ℝ≥0` (`N ≠ 0`), and any output density
`p_Y` with `∫ y, y ^ 2 * p_Y y ≤ S + N`,
`B * (2 * (diffEntropy p_Y - diffEntropy (gaussianPDFReal 0 N)) / Real.log 2) ≤ B * Real.logb 2 (1 + S / N)`. -/
theorem shannon_hartley_bits {B : ℝ} (hB : 0 < B) {S N : ℝ≥0} (hN : N ≠ 0) {p_Y : ℝ → ℝ}
    (hp_nonneg : ∀ y, 0 ≤ p_Y y)
    (hp_int : Integrable p_Y)
    (hp_one : (∫ y : ℝ, p_Y y) = 1)
    (hp_sq_int : Integrable (fun y : ℝ => y ^ 2 * p_Y y))
    (hp_log_int : Integrable (fun y : ℝ => p_Y y * Real.log (p_Y y)))
    (hp_var : (∫ y : ℝ, y ^ 2 * p_Y y) ≤ (S : ℝ) + (N : ℝ)) :
    B * (2 * (diffEntropy p_Y - diffEntropy (gaussianPDFReal 0 N)) / Real.log 2) ≤
      B * Real.logb 2 (1 + (S : ℝ) / (N : ℝ)) := by
  have hnats := shannon_hartley_nats hN hp_nonneg hp_int hp_one hp_sq_int hp_log_int hp_var
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hB)
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)

/-- **Shannon–Hartley theorem (bandwidth `B` capacity attainment in bits/second)**: for `B > 0`,
`S : ℝ≥0`, and `N ≠ 0`, the Gaussian output `gaussianPDFReal 0 (S + N)` attains the exact
Shannon–Hartley capacity `B * Real.logb 2 (1 + S / N)` bits/second. -/
theorem shannon_hartley_bits_eq_gaussian (B : ℝ) {S N : ℝ≥0} (hN : N ≠ 0) :
    B * (2 * (diffEntropy (gaussianPDFReal 0 (S + N)) - diffEntropy (gaussianPDFReal 0 N)) /
      Real.log 2) = B * Real.logb 2 (1 + (S : ℝ) / (N : ℝ)) := by
  rw [shannon_hartley_nats_eq_gaussian hN, Real.logb]
  congr 1
  ring

end ShannonHartley

end
