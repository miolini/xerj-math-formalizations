module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rao–Blackwell theorem

This file proves the Rao–Blackwell theorem (`Q579515` in the Xerj Math observatory / Mathlib 1000+
list) on a probability space `(Ω, m₀, μ)` with a sub-σ-algebra `m ≤ m₀`:

* `RaoBlackwell.integral_condExp_eq`: unbiasedness preservation, `∫ ω, μ[δ | m] ω ∂μ = ∫ ω, δ ω ∂μ`.
* `RaoBlackwell.mse_decomp`: exact mean squared error decomposition,
  `∫ ω, (δ ω - θ) ^ 2 ∂μ = ∫ ω, (μ[δ | m] ω - θ) ^ 2 ∂μ + ∫ ω, (δ ω - μ[δ | m] ω) ^ 2 ∂μ`.
* `RaoBlackwell.mse_condExp_le`: the Rao–Blackwell inequality,
  `∫ ω, (μ[δ | m] ω - θ) ^ 2 ∂μ ≤ ∫ ω, (δ ω - θ) ^ 2 ∂μ`.
* `RaoBlackwell.mse_condExp_eq_iff`: equality holds if and only if `δ =ᵐ[μ] μ[δ | m]`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace RaoBlackwell

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω}

/-- **Unbiasedness preservation**: conditioning an estimator `δ` on a sub-σ-algebra `m ≤ m₀`
preserves its expectation. -/
theorem integral_condExp_eq (hm : m ≤ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (δ : Ω → ℝ) :
    ∫ ω, μ[δ | m] ω ∂μ = ∫ ω, δ ω ∂μ :=
  integral_condExp hm

/-- **Rao–Blackwell MSE decomposition**: for any square-integrable estimator `δ : Ω → ℝ`
(`MemLp δ 2 μ`), sub-σ-algebra `m ≤ m₀`, and parameter `θ : ℝ`,
`E[(δ - θ)²] = E[(E[δ | m] - θ)²] + E[(δ - E[δ | m])²]`. -/
theorem mse_decomp (hm : m ≤ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) (θ : ℝ) :
    ∫ ω, (δ ω - θ) ^ 2 ∂μ =
      (∫ ω, (μ[δ | m] ω - θ) ^ 2 ∂μ) + ∫ ω, (δ ω - μ[δ | m] ω) ^ 2 ∂μ := by
  let δ' : Ω → ℝ := μ[δ | m]
  have hδ' : MemLp δ' 2 μ := hδ.condExp (m := m) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hθ : MemLp (fun _ : Ω => θ) 2 μ := memLp_const θ
  have hf_lp : MemLp (fun ω => δ' ω - θ) 2 μ := hδ'.sub hθ
  have hdiff_lp : MemLp (fun ω => δ ω - δ' ω) 2 μ := hδ.sub hδ'
  have hf_meas : StronglyMeasurable[m] (fun ω => δ' ω - θ) :=
    stronglyMeasurable_condExp.sub stronglyMeasurable_const
  have hfδ_int : Integrable (fun ω => (δ' ω - θ) * δ ω) μ := hf_lp.integrable_mul hδ
  have hδ_int : Integrable δ μ := hδ.integrable one_le_two
  have hpull : μ[fun ω => (δ' ω - θ) * δ ω | m] =ᵐ[μ] fun ω => (δ' ω - θ) * δ' ω :=
    condExp_mul_of_stronglyMeasurable_left hf_meas hfδ_int hδ_int
  have hcross_eq : ∫ ω, (δ' ω - θ) * δ ω ∂μ = ∫ ω, (δ' ω - θ) * δ' ω ∂μ := by
    calc
      ∫ ω, (δ' ω - θ) * δ ω ∂μ
        = ∫ ω, μ[fun ω => (δ' ω - θ) * δ ω | m] ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, (δ' ω - θ) * δ' ω ∂μ := integral_congr_ae hpull
  have hfδ'_int : Integrable (fun ω => (δ' ω - θ) * δ' ω) μ := hf_lp.integrable_mul hδ'
  have hcross_zero : ∫ ω, (δ' ω - θ) * (δ ω - δ' ω) ∂μ = 0 := by
    have hsplit : (fun ω => (δ' ω - θ) * (δ ω - δ' ω)) =
        fun ω => (δ' ω - θ) * δ ω - (δ' ω - θ) * δ' ω := by
      ext ω; ring
    rw [hsplit, integral_sub hfδ_int hfδ'_int, hcross_eq, sub_self]
  have hsq1_int : Integrable (fun ω => (δ' ω - θ) ^ 2) μ := hf_lp.integrable_sq
  have hsq2_int : Integrable (fun ω => (δ ω - δ' ω) ^ 2) μ := hdiff_lp.integrable_sq
  have hsq12_int : Integrable (fun ω => (δ' ω - θ) ^ 2 + (δ ω - δ' ω) ^ 2) μ :=
    hsq1_int.add hsq2_int
  have hcross_int : Integrable (fun ω => 2 * ((δ' ω - θ) * (δ ω - δ' ω))) μ :=
    (hf_lp.integrable_mul hdiff_lp).const_mul 2
  have hpoint : (fun ω => (δ ω - θ) ^ 2) =
      fun ω => ((δ' ω - θ) ^ 2 + (δ ω - δ' ω) ^ 2) + 2 * ((δ' ω - θ) * (δ ω - δ' ω)) := by
    ext ω; ring
  rw [hpoint, integral_add hsq12_int hcross_int,
    integral_add hsq1_int hsq2_int, integral_const_mul, hcross_zero, mul_zero, add_zero]

/-- **Rao–Blackwell theorem (MSE inequality)**: conditioning a square-integrable estimator `δ`
on a sub-σ-algebra `m ≤ m₀` never increases its mean squared error:
`E[(E[δ | m] - θ)²] ≤ E[(δ - θ)²]`. -/
theorem mse_condExp_le (hm : m ≤ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) (θ : ℝ) :
    ∫ ω, (μ[δ | m] ω - θ) ^ 2 ∂μ ≤ ∫ ω, (δ ω - θ) ^ 2 ∂μ := by
  rw [mse_decomp hm hδ θ]
  have hnonneg : 0 ≤ ∫ ω, (δ ω - μ[δ | m] ω) ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

/-- **Rao–Blackwell equality characterization**: the Rao–Blackwell MSE inequality is an equality
if and only if `δ =ᵐ[μ] μ[δ | m]`. -/
theorem mse_condExp_eq_iff (hm : m ≤ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) (θ : ℝ) :
    (∫ ω, (μ[δ | m] ω - θ) ^ 2 ∂μ = ∫ ω, (δ ω - θ) ^ 2 ∂μ) ↔ δ =ᵐ[μ] μ[δ | m] := by
  have hδ' : MemLp (μ[δ | m]) 2 μ := hδ.condExp (m := m) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsq_int : Integrable (fun ω => (δ ω - μ[δ | m] ω) ^ 2) μ := (hδ.sub hδ').integrable_sq
  rw [mse_decomp hm hδ θ]
  constructor
  · intro heq
    have hzero : ∫ ω, (δ ω - μ[δ | m] ω) ^ 2 ∂μ = 0 := by linarith
    have hae : (fun ω => (δ ω - μ[δ | m] ω) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hsq_int).mp hzero
    filter_upwards [hae] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  · intro hae
    have hsq_zero : (fun ω => (δ ω - μ[δ | m] ω) ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [integral_congr_ae hsq_zero, integral_zero, add_zero]

end RaoBlackwell

end
