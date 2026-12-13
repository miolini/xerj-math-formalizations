module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternate Interior Angles Theorem

This file formalizes the **Alternate Interior Angles Theorem** (`Q1347094`) in both
general real inner product spaces `E` and the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.

Given two lines `L₁` (through `P` with direction `u ≠ 0`) and `L₂` (through `Q` with direction
`v ≠ 0`) cut by a transversal `PQ` (`P ≠ Q`):
1. In any real inner product space `E`, if `v = c • u` for some `c > 0` (parallel, coherently
   oriented so `u` and `-v` lie on opposite sides of the transversal), then:
   * **Alternate interior angles** are equal: `angle u (Q - P) = angle (-v) (P - Q)`.
   * **Corresponding angles** are equal: `angle u (Q - P) = angle v (Q - P)`.
   * **Consecutive interior angles** are supplementary: `angle u (Q - P) + angle v (P - Q) = π`.
2. In the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, assuming `u` and `-v` lie on opposite
   sides of the transversal `PQ` (equivalently `SameSide (Q - P) u v`), the full **iff**
   converse holds for all three angle theorems.

## Main Results

* `AlternateInteriorAngles.alternate_interior_angles_of_parallel`
* `AlternateInteriorAngles.corresponding_angles_of_parallel`
* `AlternateInteriorAngles.consecutive_interior_angles_supplementary`
* `AlternateInteriorAngles.alternate_interior_angles_iff`
* `AlternateInteriorAngles.corresponding_angles_iff`
* `AlternateInteriorAngles.consecutive_interior_angles_iff`
-/

public section

namespace AlternateInteriorAngles

open InnerProductGeometry

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Alternate Interior Angles (Forward Direction, General Inner Product Space)**:
If `v = c • u` with `0 < c`, then `angle u (Q - P) = angle (-v) (P - Q)`. -/
theorem alternate_interior_angles_of_parallel {P Q u v : E} {c : ℝ} (hc : 0 < c)
    (hv : v = c • u) :
    angle u (Q - P) = angle (-v) (P - Q) := by
  rw [hv, show P - Q = -(Q - P) by abel, angle_neg_neg, angle_smul_left_of_pos _ _ hc]

/-- **Corresponding Angles (Forward Direction, General Inner Product Space)**:
If `v = c • u` with `0 < c`, then `angle u (Q - P) = angle v (Q - P)`. -/
theorem corresponding_angles_of_parallel {P Q u v : E} {c : ℝ} (hc : 0 < c)
    (hv : v = c • u) :
    angle u (Q - P) = angle v (Q - P) := by
  rw [hv, angle_smul_left_of_pos _ _ hc]

/-- **Consecutive Interior Angles Supplementary (Forward Direction, General Inner Product Space)**:
If `v = c • u` with `0 < c`, then `angle u (Q - P) + angle v (P - Q) = Real.pi`. -/
theorem consecutive_interior_angles_supplementary {P Q u v : E} {c : ℝ} (hc : 0 < c)
    (hv : v = c • u) :
    angle u (Q - P) + angle v (P - Q) = Real.pi := by
  rw [hv, show P - Q = -(Q - P) by abel, angle_smul_left_of_pos _ _ hc, angle_neg_right]
  ring

end InnerProductSpace

section EuclideanPlane

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- 2D determinant `u₀ v₁ - u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def det2 (u v : ℝ²) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- `u` and `v` lie on the same side of line direction `w` (or both lie on `w`). -/
def SameSide (w u v : ℝ²) : Prop :=
  0 ≤ det2 w u * det2 w v

private lemma inner_sq_add_det2_sq (x w : ℝ²) :
    @inner ℝ ℝ² _ x w ^ 2 + det2 w x ^ 2 = ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial, det2, Real.norm_eq_abs, sq_abs]
  ring

private lemma eq_of_inner_eq_of_det2_eq {w x y : ℝ²} (hw : w ≠ 0)
    (hinn : @inner ℝ ℝ² _ x w = @inner ℝ ℝ² _ y w)
    (hdet : det2 w x = det2 w y) : x = y := by
  have hnorm_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hnw : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    rw [EuclideanSpace.norm_sq_eq] at hnorm_sq
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hnorm_sq
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hinn
  simp only [dotProduct, Fin.sum_univ_two, star_trivial] at hinn
  simp only [det2] at hdet
  ext i
  fin_cases i
  · change x 0 = y 0
    apply mul_right_cancel₀ hnw
    linear_combination w 0 * hinn - w 1 * hdet
  · change x 1 = y 1
    apply mul_right_cancel₀ hnw
    linear_combination w 1 * hinn + w 0 * hdet

private lemma parallel_pos_of_angle_eq {w u v : ℝ²} (hw : w ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hside : SameSide w u v) (hang : angle u w = angle v w) :
    ∃ c : ℝ, 0 < c ∧ v = c • u := by
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let uHat : ℝ² := (‖u‖)⁻¹ • u
  let vHat : ℝ² := (‖v‖)⁻¹ • v
  have hcos : Real.cos (angle u w) = Real.cos (angle v w) := congrArg Real.cos hang
  rw [cos_angle, cos_angle] at hcos
  have hinn_hat : @inner ℝ ℝ² _ uHat w = @inner ℝ ℝ² _ vHat w := by
    dsimp only [uHat, vHat]
    rw [inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    have hcos' : @inner ℝ ℝ² _ u w / ‖u‖ = @inner ℝ ℝ² _ v w / ‖v‖ := by
      have h1 : @inner ℝ ℝ² _ u w / (‖u‖ * ‖w‖) * ‖w‖ = @inner ℝ ℝ² _ v w / (‖v‖ * ‖w‖) * ‖w‖ := by
        rw [hcos]
      field_simp at h1 ⊢
      exact h1
    simpa [div_eq_inv_mul] using hcos'
  have hdet_sq : det2 w uHat ^ 2 = det2 w vHat ^ 2 := by
    have h1 := inner_sq_add_det2_sq uHat w
    have h2 := inner_sq_add_det2_sq vHat w
    have hnu_hat : ‖uHat‖ = 1 := by
      dsimp only [uHat]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ hnu]
    have hnv_hat : ‖vHat‖ = 1 := by
      dsimp only [vHat]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ hnv]
    rw [hnu_hat, one_pow, one_mul] at h1
    rw [hnv_hat, one_pow, one_mul] at h2
    have hsq : @inner ℝ ℝ² _ uHat w ^ 2 = @inner ℝ ℝ² _ vHat w ^ 2 := by rw [hinn_hat]
    linarith
  have hdet_prod : 0 ≤ det2 w uHat * det2 w vHat := by
    have hdu : det2 w uHat = (‖u‖)⁻¹ * det2 w u := by
      simp only [det2, uHat, PiLp.smul_apply, smul_eq_mul]; ring
    have hdv : det2 w vHat = (‖v‖)⁻¹ * det2 w v := by
      simp only [det2, vHat, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdu, hdv]
    have hmul : (‖u‖)⁻¹ * det2 w u * ((‖v‖)⁻¹ * det2 w v) =
        ((‖u‖)⁻¹ * (‖v‖)⁻¹) * (det2 w u * det2 w v) := by ring
    rw [hmul]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg u)) (inv_nonneg.mpr (norm_nonneg v)))
      hside
  have hdet_hat : det2 w uHat = det2 w vHat := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq with heq | heq
    · exact heq
    · rw [heq] at hdet_prod
      have hsq : det2 w vHat ^ 2 ≤ 0 := by nlinarith
      have h0 : det2 w vHat = 0 := by nlinarith [sq_nonneg (det2 w vHat)]
      rw [heq, h0, neg_zero]
  have huv_hat : uHat = vHat := eq_of_inner_eq_of_det2_eq hw hinn_hat hdet_hat
  refine ⟨‖v‖ / ‖u‖, div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hu), ?_⟩
  calc v = ‖v‖ • vHat := by
        dsimp only [vHat]; rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
    _ = ‖v‖ • uHat := by rw [← huv_hat]
    _ = (‖v‖ / ‖u‖) • u := by dsimp only [uHat]; rw [smul_smul, div_eq_mul_inv]

/-- **Alternate Interior Angles Theorem (Euclidean Plane, Full Equivalence)**:
For `u ≠ 0`, `v ≠ 0`, `P ≠ Q`, and `SameSide (Q - P) u v` (meaning `u` and `-v` lie on
opposite sides of the transversal `PQ`), `v = c • u` for some `c > 0` if and only if
`angle u (Q - P) = angle (-v) (P - Q)`. -/
theorem alternate_interior_angles_iff {P Q u v : ℝ²} (hPQ : P ≠ Q) (hu : u ≠ 0) (hv : v ≠ 0)
    (hside : SameSide (Q - P) u v) :
    (∃ c : ℝ, 0 < c ∧ v = c • u) ↔ angle u (Q - P) = angle (-v) (P - Q) := by
  constructor
  · rintro ⟨c, hc, hvc⟩
    exact alternate_interior_angles_of_parallel hc hvc
  · intro hang
    have hang' : angle u (Q - P) = angle v (Q - P) := by
      rw [hang, show P - Q = -(Q - P) by abel, angle_neg_neg]
    exact parallel_pos_of_angle_eq (sub_ne_zero.mpr hPQ.symm) hu hv hside hang'

/-- **Corresponding Angles Theorem (Euclidean Plane, Full Equivalence)**:
Under `SameSide (Q - P) u v`, `v = c • u` for some `c > 0` if and only if
`angle u (Q - P) = angle v (Q - P)`. -/
theorem corresponding_angles_iff {P Q u v : ℝ²} (hPQ : P ≠ Q) (hu : u ≠ 0) (hv : v ≠ 0)
    (hside : SameSide (Q - P) u v) :
    (∃ c : ℝ, 0 < c ∧ v = c • u) ↔ angle u (Q - P) = angle v (Q - P) := by
  constructor
  · rintro ⟨c, hc, hvc⟩
    exact corresponding_angles_of_parallel hc hvc
  · intro hang
    exact parallel_pos_of_angle_eq (sub_ne_zero.mpr hPQ.symm) hu hv hside hang

/-- **Consecutive Interior Angles Theorem (Euclidean Plane, Full Equivalence)**:
Under `SameSide (Q - P) u v`, `v = c • u` for some `c > 0` if and only if
`angle u (Q - P) + angle v (P - Q) = Real.pi`. -/
theorem consecutive_interior_angles_iff {P Q u v : ℝ²} (hPQ : P ≠ Q) (hu : u ≠ 0) (hv : v ≠ 0)
    (hside : SameSide (Q - P) u v) :
    (∃ c : ℝ, 0 < c ∧ v = c • u) ↔ angle u (Q - P) + angle v (P - Q) = Real.pi := by
  constructor
  · rintro ⟨c, hc, hvc⟩
    exact consecutive_interior_angles_supplementary hc hvc
  · intro hsupp
    have hang : angle u (Q - P) = angle v (Q - P) := by
      rw [show P - Q = -(Q - P) by abel, angle_neg_right] at hsupp
      linarith
    exact parallel_pos_of_angle_eq (sub_ne_zero.mpr hPQ.symm) hu hv hside hang

end EuclideanPlane

end AlternateInteriorAngles
