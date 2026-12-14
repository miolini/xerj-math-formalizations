module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic

/-!
# Vafa-Witten Theorem

This module formalizes the two main inequalities of the Vafa-Witten theorem in Euclidean
vector-like gauge theories:
1. **Vacuum-energy inequality (`vafa_witten_partition_bound`, `vafa_witten_vacuum_energy`)**:
   For a finite positive measure `μ` and measurable real topological charge `Q : X → ℝ`,
   the Euclidean partition function `Z(θ) = ∫ x, exp (I * θ * Q x) ∂μ` satisfies
   `‖Z(θ)‖ ≤ Z(0) = ∫ x, 1 ∂μ`, hence the vacuum energy `E(θ) = -log ‖Z(θ)‖` is minimized at
   `θ = 0` (`E(0) ≤ E(θ)`).
2. **Anti-Hermitian Dirac propagator bound (`dirac_pythagoras`, `dirac_norm_lower_bound`,
   `vafa_witten_propagator_bound`)**:
   For any anti-Hermitian operator `D : H →L[ℂ] H` (`⟪D u, v⟫_ℂ = -⟪u, D v⟫_ℂ`) on a complex
   inner product space `H` and mass `m > 0`,
   - `‖(D + m I) ψ‖ ^ 2 = ‖D ψ‖ ^ 2 + m ^ 2 * ‖ψ‖ ^ 2`
   - `m * ‖ψ‖ ≤ ‖(D + m I) ψ‖`
   - Any inverse `(D + m I)⁻¹` satisfies the gauge-field-independent operator-norm bound
     `‖(D + m I)⁻¹‖ ≤ 1 / m`, ruling out massless Goldstone poles for vector-like symmetries.
-/

public section

namespace VafaWitten

open MeasureTheory Complex
open scoped InnerProductSpace

/-! ### 1. Vafa-Witten Vacuum-Energy Inequality -/

/-- Euclidean partition function `Z(θ) = ∫ x, exp (I * θ * Q x) ∂μ`. -/
noncomputable def partitionFun {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : X → ℝ) (θ : ℝ) : ℂ :=
  ∫ x : X, Complex.exp (Complex.I * (θ : ℂ) * (Q x : ℂ)) ∂μ

/-- **Vafa-Witten Partition Function Bound**:
For any finite positive measure `μ` and measurable real topological charge `Q`,
`‖Z(θ)‖ ≤ ∫ x, (1 : ℝ) ∂μ = Z(0).re`. -/
theorem vafa_witten_partition_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (Q : X → ℝ) (θ : ℝ) :
    ‖partitionFun μ Q θ‖ ≤ ∫ _ : X, (1 : ℝ) ∂μ := by
  unfold partitionFun
  have hnorm : ∀ x : X, ‖Complex.exp (Complex.I * (θ : ℂ) * (Q x : ℂ))‖ = 1 := by
    intro x
    have hmul : Complex.I * (θ : ℂ) * (Q x : ℂ) = ((θ * Q x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  calc ‖∫ x : X, Complex.exp (Complex.I * (θ : ℂ) * (Q x : ℂ)) ∂μ‖
      ≤ ∫ x : X, ‖Complex.exp (Complex.I * (θ : ℂ) * (Q x : ℂ))‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ _ : X, (1 : ℝ) ∂μ := by
        refine integral_congr_ae (ae_of_all μ hnorm)

/-- **Vafa-Witten Vacuum-Energy Inequality**:
The vacuum energy `E(θ) = -Real.log ‖Z(θ)‖` is minimized at `θ = 0`: `E(0) ≤ E(θ)` whenever
`Z(θ) ≠ 0` and `0 < μ.real Set.univ`. -/
theorem vafa_witten_vacuum_energy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (Q : X → ℝ) (θ : ℝ)
    (hZθ : partitionFun μ Q θ ≠ 0) :
    -Real.log ‖partitionFun μ Q 0‖ ≤ -Real.log ‖partitionFun μ Q θ‖ := by
  have h0 : ‖partitionFun μ Q 0‖ = ∫ _ : X, (1 : ℝ) ∂μ := by
    unfold partitionFun
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    rw [integral_const, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg measureReal_nonneg]
    rw [integral_const, smul_eq_mul, mul_one]
  rw [h0]
  have hle := vafa_witten_partition_bound μ Q θ
  have hpos : 0 < ‖partitionFun μ Q θ‖ := norm_pos_iff.mpr hZθ
  linarith [Real.log_le_log hpos hle]

/-! ### 2. Vafa-Witten Anti-Hermitian Dirac Propagator Bound -/

section Dirac

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Pythagorean Identity for Anti-Hermitian `D` + Real Mass `m`**:
If `D : H →L[ℂ] H` is anti-Hermitian (`⟪D u, v⟫_ℂ = -⟪u, D v⟫_ℂ`), then for any `m : ℝ` and `ψ : H`,
`‖(D + (m : ℂ) • 1) ψ‖ ^ 2 = ‖D ψ‖ ^ 2 + m ^ 2 * ‖ψ‖ ^ 2`. -/
theorem dirac_pythagoras (D : H →L[ℂ] H)
    (hD : ∀ u v : H, ⟪D u, v⟫_ℂ = -⟪u, D v⟫_ℂ) (m : ℝ) (ψ : H) :
    ‖(D + (m : ℂ) • ContinuousLinearMap.id ℂ H) ψ‖ ^ 2 =
      ‖D ψ‖ ^ 2 + m ^ 2 * ‖ψ‖ ^ 2 := by
  have hcross : ⟪D ψ, (m : ℂ) • ψ⟫_ℂ + ⟪(m : ℂ) • ψ, D ψ⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal, hD ψ ψ]
    ring
  have h_inner_sq : ∀ x : H, (‖x‖ : ℂ) ^ 2 = ⟪x, x⟫_ℂ := fun x =>
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
  have hsq : (‖(D + (m : ℂ) • ContinuousLinearMap.id ℂ H) ψ‖ ^ 2 : ℂ) =
      (‖D ψ‖ ^ 2 : ℂ) + (m ^ 2 * ‖ψ‖ ^ 2 : ℂ) := by
    rw [h_inner_sq]
    change ⟪D ψ + (m : ℂ) • ψ, D ψ + (m : ℂ) • ψ⟫_ℂ = _
    rw [inner_add_left, inner_add_right, inner_add_right]
    have hre : ⟪D ψ, (m : ℂ) • ψ⟫_ℂ + (⟪(m : ℂ) • ψ, D ψ⟫_ℂ + ⟪(m : ℂ) • ψ, (m : ℂ) • ψ⟫_ℂ) =
        (⟪D ψ, (m : ℂ) • ψ⟫_ℂ + ⟪(m : ℂ) • ψ, D ψ⟫_ℂ) + ⟪(m : ℂ) • ψ, (m : ℂ) • ψ⟫_ℂ := by ring
    rw [add_assoc, hre, hcross, zero_add, ← h_inner_sq, ← h_inner_sq, norm_smul,
      Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [mul_pow, ← Complex.ofReal_pow (|m|) 2, sq_abs]
    push_cast
    ring
  exact_mod_cast hsq

/-- **Dirac Lower Bound**: `m * ‖ψ‖ ≤ ‖(D + m I) ψ‖` for anti-Hermitian `D` and `m ≥ 0`. -/
theorem dirac_norm_lower_bound (D : H →L[ℂ] H)
    (hD : ∀ u v : H, ⟪D u, v⟫_ℂ = -⟪u, D v⟫_ℂ) {m : ℝ} (_hm : 0 ≤ m) (ψ : H) :
    m * ‖ψ‖ ≤ ‖(D + (m : ℂ) • ContinuousLinearMap.id ℂ H) ψ‖ := by
  have hpyth := dirac_pythagoras D hD m ψ
  have hsq : (m * ‖ψ‖) ^ 2 ≤ ‖(D + (m : ℂ) • ContinuousLinearMap.id ℂ H) ψ‖ ^ 2 := by
    rw [hpyth, mul_pow]
    linarith [sq_nonneg ‖D ψ‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Vafa-Witten Propagator Bound**:
If `R : H →L[ℂ] H` is a right inverse of `D + m I` (`(D + m I) (R ψ) = ψ`) for anti-Hermitian `D`
and `m > 0`, then `‖R‖ ≤ 1 / m`, uniformly in the gauge background `D`. -/
theorem vafa_witten_propagator_bound (D R : H →L[ℂ] H)
    (hD : ∀ u v : H, ⟪D u, v⟫_ℂ = -⟪u, D v⟫_ℂ) {m : ℝ} (hm : 0 < m)
    (hinv : ∀ ψ : H, (D + (m : ℂ) • ContinuousLinearMap.id ℂ H) (R ψ) = ψ) :
    ‖R‖ ≤ 1 / m := by
  refine ContinuousLinearMap.opNorm_le_bound R (by positivity) fun ψ => ?_
  have hlow := dirac_norm_lower_bound D hD hm.le (R ψ)
  rw [hinv ψ] at hlow
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
  exact hlow

/-- **Absence of Massless Goldstone Poles**:
For any anti-Hermitian `D` with propagator `R` and `m > 0`, matrix elements of the propagator
satisfy `‖⟪u, R v⟫_ℂ‖ ≤ (1 / m) * ‖u‖ * ‖v‖` uniformly in `D`. -/
theorem vafa_witten_correlator_bound (D R : H →L[ℂ] H)
    (hD : ∀ u v : H, ⟪D u, v⟫_ℂ = -⟪u, D v⟫_ℂ) {m : ℝ} (hm : 0 < m)
    (hinv : ∀ ψ : H, (D + (m : ℂ) • ContinuousLinearMap.id ℂ H) (R ψ) = ψ)
    (u v : H) :
    ‖⟪u, R v⟫_ℂ‖ ≤ (1 / m) * ‖u‖ * ‖v‖ := by
  have hR := vafa_witten_propagator_bound D R hD hm hinv
  calc ‖⟪u, R v⟫_ℂ‖
      ≤ ‖u‖ * ‖R v‖ := norm_inner_le_norm u (R v)
    _ ≤ ‖u‖ * (‖R‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm R v) (norm_nonneg u)
    _ ≤ ‖u‖ * ((1 / m) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR (norm_nonneg v)) (norm_nonneg u)
    _ = (1 / m) * ‖u‖ * ‖v‖ := by ring

end Dirac

end VafaWitten

end
