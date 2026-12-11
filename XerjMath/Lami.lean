module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lami's theorem

This file proves Lami's theorem (`Q1149522` in the Xerj Math observatory / Mathlib 1000+ list)
for three coplanar / equilibrium vectors `F₁ + F₂ + F₃ = 0` in any real inner product space `E`
(and in particular in `ℂ`):

* `Lami.lami_area_eq`: the three parallelogram areas
  `‖F₁‖ * ‖F₂‖ * sin (angle F₁ F₂)`, `‖F₂‖ * ‖F₃‖ * sin (angle F₂ F₃)`, and
  `‖F₃‖ * ‖F₁‖ * sin (angle F₃ F₁)` are equal.
* `Lami.lami_mul`: the denominator-free cross-multiplied form of Lami's theorem,
  `‖F₁‖ * sin (angle F₃ F₁) = ‖F₂‖ * sin (angle F₂ F₃)` (and cyclic permutations), holding
  unconditionally for all `F₁ + F₂ + F₃ = 0`.
* `Lami.lami_theorem`: the classical ratio form of Lami's theorem,
  `‖F₁‖ / sin (angle F₂ F₃) = ‖F₂‖ / sin (angle F₃ F₁) = ‖F₃‖ / sin (angle F₁ F₂)`.
* `Lami.lami_angle_sum`: the angle-sum identity
  `angle F₁ F₂ + angle F₂ F₃ + angle F₃ F₁ = 2 * π` whenever at least one force is nonzero.
* `Lami.lami_complex_mul`, `Lami.lami_complex`, `Lami.lami_complex_angle_sum`,
  `Lami.lami_complex_cross`: specializations to `ℂ` including the 2D signed cross-product form.
-/

open InnerProductGeometry Real

namespace Lami

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Helper lemmas -/

private lemma parallelogram_sq_eq (u v : E) :
    (‖u‖ * ‖v‖ * Real.sin (angle u v)) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  have hcos : inner ℝ u v = ‖u‖ * ‖v‖ * Real.cos (angle u v) := by
    rw [InnerProductGeometry.cos_angle]
    by_cases hu : ‖u‖ = 0
    · rw [norm_eq_zero.mp hu]; simp
    · by_cases hv : ‖v‖ = 0
      · rw [norm_eq_zero.mp hv]; simp
      · field_simp
  rw [hcos]
  have hsc := Real.sin_sq_add_cos_sq (angle u v)
  nlinarith

private lemma parallelogram_nonneg (u v : E) :
    0 ≤ ‖u‖ * ‖v‖ * Real.sin (angle u v) :=
  mul_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (sin_nonneg_of_angle u v)
where
  sin_nonneg_of_angle (a b : E) : 0 ≤ Real.sin (angle a b) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg a b) (angle_le_pi a b)

private lemma parallelogram_eq_of_add_eq_zero {F₁ F₂ F₃ : E} (hsum : F₁ + F₂ + F₃ = 0) :
    ‖F₁‖ * ‖F₂‖ * Real.sin (angle F₁ F₂) = ‖F₂‖ * ‖F₃‖ * Real.sin (angle F₂ F₃) := by
  have hF₃ : F₃ = -(F₁ + F₂) := eq_neg_of_add_eq_zero_right hsum
  have hsq : (‖F₁‖ * ‖F₂‖ * Real.sin (angle F₁ F₂)) ^ 2 =
      (‖F₂‖ * ‖F₃‖ * Real.sin (angle F₂ F₃)) ^ 2 := by
    rw [parallelogram_sq_eq, parallelogram_sq_eq, hF₃, norm_neg,
      norm_add_sq_real, inner_neg_right, inner_add_right, real_inner_comm F₂ F₁,
      real_inner_self_eq_norm_sq]
    ring
  have h1 := parallelogram_nonneg F₁ F₂
  have h2 := parallelogram_nonneg F₂ F₃
  nlinarith

private lemma mul_sin_eq_of_add_eq_zero {F₁ F₂ F₃ : E} (hsum : F₁ + F₂ + F₃ = 0) :
    ‖F₁‖ * Real.sin (angle F₃ F₁) = ‖F₂‖ * Real.sin (angle F₂ F₃) := by
  by_cases h3 : F₃ = 0
  · subst h3
    rw [add_zero] at hsum
    have hF₂ : F₂ = -F₁ := eq_neg_of_add_eq_zero_right hsum
    rw [hF₂, norm_neg, angle_zero_left, angle_zero_right]
  · have hn3 : ‖F₃‖ ≠ 0 := norm_ne_zero_iff.mpr h3
    have hsum' : F₃ + F₁ + F₂ = 0 := by rw [← hsum]; abel
    have h1 := parallelogram_eq_of_add_eq_zero hsum
    have h2 := parallelogram_eq_of_add_eq_zero hsum'
    have hmul : ‖F₃‖ * (‖F₁‖ * Real.sin (angle F₃ F₁)) =
        ‖F₃‖ * (‖F₂‖ * Real.sin (angle F₂ F₃)) := by
      have : ‖F₃‖ * ‖F₁‖ * Real.sin (angle F₃ F₁) = ‖F₂‖ * ‖F₃‖ * Real.sin (angle F₂ F₃) := by
        rw [h2, ← h1]
      linarith
    exact mul_left_cancel₀ hn3 hmul

private lemma angle_sum_of_ne_zero {F₁ F₂ F₃ : E} (hsum : F₁ + F₂ + F₃ = 0) (h1 : F₁ ≠ 0) :
    angle F₁ F₂ + angle F₂ F₃ + angle F₃ F₁ = 2 * Real.pi := by
  have hF₂ : F₂ = -F₃ - F₁ := by
    have : F₁ + F₂ + F₃ = 0 := hsum
    calc F₂ = F₁ + F₂ + F₃ - F₃ - F₁ := by abel
      _ = 0 - F₃ - F₁ := by rw [this]
      _ = -F₃ - F₁ := by abel
  have htri := angle_add_angle_sub_add_angle_sub_eq_pi (-F₃) h1
  have ha1 : angle (-F₃) F₁ = Real.pi - angle F₃ F₁ := angle_neg_left F₃ F₁
  have ha2 : angle (-F₃) (-F₃ - F₁) = Real.pi - angle F₂ F₃ := by
    rw [← hF₂, angle_neg_left, angle_comm]
  have ha3 : angle F₁ (F₁ - (-F₃)) = Real.pi - angle F₁ F₂ := by
    have heq : F₁ - (-F₃) = -F₂ := by rw [hF₂]; abel
    rw [heq, angle_neg_right]
  linarith

public section

/-- Parallelogram-area form of Lami's theorem: for three vectors `F₁ + F₂ + F₃ = 0` in a real
inner product space, the three products `‖F_i‖ * ‖F_j‖ * sin (angle F_i F_j)` are equal. -/
theorem lami_area_eq {F₁ F₂ F₃ : E} (hsum : F₁ + F₂ + F₃ = 0) :
    ‖F₁‖ * ‖F₂‖ * Real.sin (angle F₁ F₂) = ‖F₂‖ * ‖F₃‖ * Real.sin (angle F₂ F₃) ∧
      ‖F₂‖ * ‖F₃‖ * Real.sin (angle F₂ F₃) = ‖F₃‖ * ‖F₁‖ * Real.sin (angle F₃ F₁) := by
  have hsum' : F₂ + F₃ + F₁ = 0 := by rw [← hsum]; abel
  exact ⟨parallelogram_eq_of_add_eq_zero hsum, parallelogram_eq_of_add_eq_zero hsum'⟩

/-- Cross-multiplied (denominator-free) form of Lami's theorem: for any `F₁ + F₂ + F₃ = 0` in a
real inner product space,
`‖F₁‖ * sin (angle F₃ F₁) = ‖F₂‖ * sin (angle F₂ F₃)`,
`‖F₂‖ * sin (angle F₁ F₂) = ‖F₃‖ * sin (angle F₃ F₁)`, and
`‖F₃‖ * sin (angle F₂ F₃) = ‖F₁‖ * sin (angle F₁ F₂)`. -/
theorem lami_mul {F₁ F₂ F₃ : E} (hsum : F₁ + F₂ + F₃ = 0) :
    ‖F₁‖ * Real.sin (angle F₃ F₁) = ‖F₂‖ * Real.sin (angle F₂ F₃) ∧
      ‖F₂‖ * Real.sin (angle F₁ F₂) = ‖F₃‖ * Real.sin (angle F₃ F₁) ∧
      ‖F₃‖ * Real.sin (angle F₂ F₃) = ‖F₁‖ * Real.sin (angle F₁ F₂) := by
  have hsum2 : F₂ + F₃ + F₁ = 0 := by rw [← hsum]; abel
  have hsum3 : F₃ + F₁ + F₂ = 0 := by rw [← hsum]; abel
  exact ⟨mul_sin_eq_of_add_eq_zero hsum, mul_sin_eq_of_add_eq_zero hsum2,
    mul_sin_eq_of_add_eq_zero hsum3⟩

/-- **Lami's theorem** (ratio form): if three forces `F₁, F₂, F₃` in a real inner product space
are in equilibrium (`F₁ + F₂ + F₃ = 0`) and pairwise non-collinear (so the sines of the pairwise
angles are nonzero), then each force magnitude is proportional to the sine of the angle between
the other two forces:
`‖F₁‖ / sin (angle F₂ F₃) = ‖F₂‖ / sin (angle F₃ F₁) = ‖F₃‖ / sin (angle F₁ F₂)`. -/
theorem lami_theorem {F₁ F₂ F₃ : E} (hsum : F₁ + F₂ + F₃ = 0)
    (h23 : Real.sin (angle F₂ F₃) ≠ 0) (h31 : Real.sin (angle F₃ F₁) ≠ 0)
    (h12 : Real.sin (angle F₁ F₂) ≠ 0) :
    ‖F₁‖ / Real.sin (angle F₂ F₃) = ‖F₂‖ / Real.sin (angle F₃ F₁) ∧
      ‖F₂‖ / Real.sin (angle F₃ F₁) = ‖F₃‖ / Real.sin (angle F₁ F₂) := by
  obtain ⟨hm1, hm2, _⟩ := lami_mul hsum
  exact ⟨(div_eq_div_iff h23 h31).mpr hm1, (div_eq_div_iff h31 h12).mpr hm2⟩

/-- Angle-sum identity for three equilibrium forces `F₁ + F₂ + F₃ = 0` in a real inner product
space: if at least one force is nonzero, the three pairwise angles sum to `2π`. -/
theorem lami_angle_sum {F₁ F₂ F₃ : E} (hsum : F₁ + F₂ + F₃ = 0)
    (hne : F₁ ≠ 0 ∨ F₂ ≠ 0 ∨ F₃ ≠ 0) :
    angle F₁ F₂ + angle F₂ F₃ + angle F₃ F₁ = 2 * Real.pi := by
  rcases hne with h1 | h2 | h3
  · exact angle_sum_of_ne_zero hsum h1
  · have hsum' : F₂ + F₃ + F₁ = 0 := by rw [← hsum]; abel
    linarith [angle_sum_of_ne_zero hsum' h2]
  · have hsum' : F₃ + F₁ + F₂ = 0 := by rw [← hsum]; abel
    linarith [angle_sum_of_ne_zero hsum' h3]

/-- Cross-multiplied form of Lami's theorem in the complex plane `ℂ`. -/
theorem lami_complex_mul {z₁ z₂ z₃ : ℂ} (hsum : z₁ + z₂ + z₃ = 0) :
    ‖z₁‖ * Real.sin (angle z₃ z₁) = ‖z₂‖ * Real.sin (angle z₂ z₃) ∧
      ‖z₂‖ * Real.sin (angle z₁ z₂) = ‖z₃‖ * Real.sin (angle z₃ z₁) ∧
      ‖z₃‖ * Real.sin (angle z₂ z₃) = ‖z₁‖ * Real.sin (angle z₁ z₂) :=
  lami_mul hsum

/-- Ratio form of Lami's theorem in the complex plane `ℂ`. -/
theorem lami_complex {z₁ z₂ z₃ : ℂ} (hsum : z₁ + z₂ + z₃ = 0)
    (h23 : Real.sin (angle z₂ z₃) ≠ 0) (h31 : Real.sin (angle z₃ z₁) ≠ 0)
    (h12 : Real.sin (angle z₁ z₂) ≠ 0) :
    ‖z₁‖ / Real.sin (angle z₂ z₃) = ‖z₂‖ / Real.sin (angle z₃ z₁) ∧
      ‖z₂‖ / Real.sin (angle z₃ z₁) = ‖z₃‖ / Real.sin (angle z₁ z₂) :=
  lami_theorem hsum h23 h31 h12

/-- Angle-sum identity in `ℂ`: for `z₁ + z₂ + z₃ = 0` with at least one `z_i ≠ 0`,
`angle z₁ z₂ + angle z₂ z₃ + angle z₃ z₁ = 2π`. -/
theorem lami_complex_angle_sum {z₁ z₂ z₃ : ℂ} (hsum : z₁ + z₂ + z₃ = 0)
    (hne : z₁ ≠ 0 ∨ z₂ ≠ 0 ∨ z₃ ≠ 0) :
    angle z₁ z₂ + angle z₂ z₃ + angle z₃ z₁ = 2 * Real.pi :=
  lami_angle_sum hsum hne

/-- 2D signed cross-product form of Lami's theorem in `ℂ`: for `z₁ + z₂ + z₃ = 0`, the three
2D cross products `Im(z̄₁ z₂)`, `Im(z̄₂ z₃)`, and `Im(z̄₃ z₁)` are equal. -/
theorem lami_complex_cross {z₁ z₂ z₃ : ℂ} (hsum : z₁ + z₂ + z₃ = 0) :
    (starRingEnd ℂ z₁ * z₂).im = (starRingEnd ℂ z₂ * z₃).im ∧
      (starRingEnd ℂ z₂ * z₃).im = (starRingEnd ℂ z₃ * z₁).im := by
  have h3 : z₃ = -(z₁ + z₂) := eq_neg_of_add_eq_zero_right hsum
  subst h3
  constructor <;> simp [Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

end

end Lami
