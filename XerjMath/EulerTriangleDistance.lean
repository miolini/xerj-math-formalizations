module

public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-!
# Euler's Theorem in Geometry (Distance Between Circumcenter and Incenter)

This file formalizes Euler's triangle theorem (`Q1423818`): for any non-degenerate triangle `ABC`
in the Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) with circumcenter `O`, circumradius `R`,
incenter `I`, and inradius `r`,

* `EulerTriangleDistance.euler_triangle_distance`: `dist O I ^ 2 = R * (R - 2 * r)`.
* `EulerTriangleDistance.two_mul_inradius_le_circumradius`: `2 * r ≤ R`.
* `EulerTriangleDistance.two_mul_inradius_eq_circumradius_iff_equilateral`:
  `2 * r = R` if and only if the triangle is equilateral.
-/

public section

namespace EulerTriangleDistance

open Affine Affine.Simplex EuclideanGeometry

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 2D determinant (cross product) of two vectors in `Plane`. -/
private def det₂ (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma norm_sq_euclid2 (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_euclid2 (x y : Plane) : @inner ℝ _ _ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma sq_norm_mul_sq_norm_sub_sq_inner (u v : Plane) :
    ‖u‖ ^ 2 * ‖v‖ ^ 2 - (@inner ℝ _ _ u v) ^ 2 = (det₂ u v) ^ 2 := by
  rw [norm_sq_euclid2, norm_sq_euclid2, inner_euclid2, det₂]
  ring

private lemma det₂_cyclic (A B C : Plane) :
    det₂ (B -ᵥ A) (C -ᵥ A) = det₂ (C -ᵥ B) (A -ᵥ B) := by
  simp only [det₂, vsub_eq_sub, PiLp.sub_apply]
  ring

/-- Twice the Euclidean area of a triangle in `Plane`. -/
private noncomputable def twoArea (T : Triangle ℝ Plane) : ℝ :=
  |det₂ (T.points 1 -ᵥ T.points 0) (T.points 2 -ᵥ T.points 0)|

private lemma sin_angle_mul_dist_mul_dist (A B C : Plane) :
    Real.sin (∠ A B C) * dist A B * dist C B = |det₂ (A -ᵥ B) (C -ᵥ B)| := by
  have h_cos : Real.cos (∠ A B C) =
      @inner ℝ _ _ (A -ᵥ B) (C -ᵥ B) / (‖A -ᵥ B‖ * ‖C -ᵥ B‖) := by
    rw [angle, InnerProductGeometry.cos_angle]
  have h_sin_nn : 0 ≤ Real.sin (∠ A B C) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _)
  have h_prod_nn : 0 ≤ Real.sin (∠ A B C) * dist A B * dist C B :=
    mul_nonneg (mul_nonneg h_sin_nn dist_nonneg) dist_nonneg
  rw [← Real.sqrt_sq h_prod_nn, ← Real.sqrt_sq (abs_nonneg _)]
  congr 1
  by_cases hA : A = B
  · subst hA; simp [det₂]
  by_cases hC : C = B
  · subst hC; simp [det₂]
  have hAB : ‖A -ᵥ B‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hA)
  have hCB : ‖C -ᵥ B‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hC)
  have h_sin_sq : Real.sin (∠ A B C) ^ 2 = 1 - Real.cos (∠ A B C) ^ 2 := Real.sin_sq _
  rw [dist_eq_norm_vsub Plane A B, dist_eq_norm_vsub Plane C B, sq_abs]
  calc
    (Real.sin (∠ A B C) * ‖A -ᵥ B‖ * ‖C -ᵥ B‖) ^ 2
      = Real.sin (∠ A B C) ^ 2 * (‖A -ᵥ B‖ ^ 2 * ‖C -ᵥ B‖ ^ 2) := by ring
    _ = (1 - (@inner ℝ _ _ (A -ᵥ B) (C -ᵥ B) / (‖A -ᵥ B‖ * ‖C -ᵥ B‖)) ^ 2) *
          (‖A -ᵥ B‖ ^ 2 * ‖C -ᵥ B‖ ^ 2) := by rw [h_sin_sq, h_cos]
    _ = ‖A -ᵥ B‖ ^ 2 * ‖C -ᵥ B‖ ^ 2 - (@inner ℝ _ _ (A -ᵥ B) (C -ᵥ B)) ^ 2 := by
        field_simp [hAB, hCB]
    _ = (det₂ (A -ᵥ B) (C -ᵥ B)) ^ 2 := sq_norm_mul_sq_norm_sub_sq_inner _ _

private lemma twoArea_pos (T : Triangle ℝ Plane) : 0 < twoArea T := by
  rw [twoArea, abs_pos]
  intro h_det
  let u := T.points 1 -ᵥ T.points 0
  let v := T.points 2 -ᵥ T.points 0
  have hu_ne : u ≠ 0 := vsub_ne_zero.mpr (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
  have h_lin : v = (@inner ℝ _ _ u v / ‖u‖ ^ 2) • u := by
    have h_diff_sq : ‖v - (@inner ℝ _ _ u v / ‖u‖ ^ 2) • u‖ ^ 2 = 0 := by
      have h_det0 : (det₂ u v) ^ 2 = 0 := by rw [h_det]; ring
      have h_lag := sq_norm_mul_sq_norm_sub_sq_inner u v
      rw [h_det0] at h_lag
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
      field_simp [hu_sq]
      rw [show @inner ℝ _ _ v u = @inner ℝ _ _ u v from real_inner_comm _ _]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_diff_sq))
  set c := @inner ℝ _ _ u v / ‖u‖ ^ 2
  let w : Fin 3 → ℝ := fun i => match i with | 0 => c - 1 | 1 => -c | 2 => 1
  have h_sum : ∑ i ∈ Finset.univ, w i = 0 := by
    rw [Fin.sum_univ_three]; simp [w]; ring
  have h_wvs : Finset.univ.weightedVSub T.points w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ h_sum (T.points 0),
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simp only [w, vsub_self, smul_zero, zero_add]
    change (-c) • u + (1 : ℝ) • v = 0
    rw [one_smul, h_lin]
    module
  have h1 : w 2 = 0 := T.independent Finset.univ w h_sum h_wvs 2 (Finset.mem_univ 2)
  simp [w] at h1

private lemma det₂_abs_swap (u v : Plane) : |det₂ u v| = |det₂ v u| := by
  rw [show det₂ u v = -det₂ v u by simp only [det₂]; ring, abs_neg]

private lemma height_mul_side_0 (T : Triangle ℝ Plane) :
    T.height 0 * dist (T.points 1) (T.points 2) = twoArea T := by
  rw [T.height_eq_sin_mul_dist (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2)]
  rw [mul_assoc, ← mul_assoc _ (dist (T.points 0) (T.points 1)), dist_comm (T.points 1) (T.points 2)]
  rw [sin_angle_mul_dist_mul_dist, twoArea, det₂_cyclic, det₂_abs_swap]

private lemma height_mul_side_1 (T : Triangle ℝ Plane) :
    T.height 1 * dist (T.points 2) (T.points 0) = twoArea T := by
  rw [T.height_eq_sin_mul_dist (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
    (by decide : (2 : Fin 3) ≠ 0)]
  rw [mul_assoc, ← mul_assoc _ (dist (T.points 1) (T.points 2)), dist_comm (T.points 2) (T.points 0)]
  rw [sin_angle_mul_dist_mul_dist, twoArea, det₂_cyclic, det₂_cyclic, det₂_abs_swap]

private lemma height_mul_side_2 (T : Triangle ℝ Plane) :
    T.height 2 * dist (T.points 0) (T.points 1) = twoArea T := by
  rw [T.height_eq_sin_mul_dist (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 1)]
  rw [mul_assoc, ← mul_assoc _ (dist (T.points 2) (T.points 0)), dist_comm (T.points 0) (T.points 1)]
  rw [sin_angle_mul_dist_mul_dist, twoArea, det₂_abs_swap]

private lemma inradius_eq_twoArea_div_perim (T : Triangle ℝ Plane) :
    T.inradius = twoArea T /
      (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
        dist (T.points 0) (T.points 1)) := by
  have hA : 0 < twoArea T := twoArea_pos T
  have hp : 0 < dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
      dist (T.points 0) (T.points 1) := by
    linarith [dist_pos.mpr (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)),
      @dist_nonneg _ _ (T.points 2) (T.points 0),
      @dist_nonneg _ _ (T.points 0) (T.points 1)]
  rw [T.inradius_eq_abs_inv_sum, Fin.sum_univ_three]
  simp only [excenterWeightsUnnorm_empty_apply]
  have h0 : (T.height 0)⁻¹ = dist (T.points 1) (T.points 2) / twoArea T := by
    rw [eq_div_iff hA.ne', inv_mul_eq_iff_eq_mul₀ (T.height_pos 0).ne', ← height_mul_side_0, mul_comm]
  have h1 : (T.height 1)⁻¹ = dist (T.points 2) (T.points 0) / twoArea T := by
    rw [eq_div_iff hA.ne', inv_mul_eq_iff_eq_mul₀ (T.height_pos 1).ne', ← height_mul_side_1, mul_comm]
  have h2 : (T.height 2)⁻¹ = dist (T.points 0) (T.points 1) / twoArea T := by
    rw [eq_div_iff hA.ne', inv_mul_eq_iff_eq_mul₀ (T.height_pos 2).ne', ← height_mul_side_2, mul_comm]
  rw [h0, h1, h2, ← add_div, ← add_div, inv_div, abs_of_pos (div_pos hA hp)]

private lemma incenter_vsub_eq (T : Triangle ℝ Plane) (O : Plane) :
    T.incenter -ᵥ O =
      (dist (T.points 1) (T.points 2) /
          (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
            dist (T.points 0) (T.points 1))) • (T.points 0 -ᵥ O) +
      (dist (T.points 2) (T.points 0) /
          (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
            dist (T.points 0) (T.points 1))) • (T.points 1 -ᵥ O) +
      (dist (T.points 0) (T.points 1) /
          (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
            dist (T.points 0) (T.points 1))) • (T.points 2 -ᵥ O) := by
  have hA : 0 < twoArea T := twoArea_pos T
  have hp : 0 < dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
      dist (T.points 0) (T.points 1) := by
    linarith [dist_pos.mpr (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)),
      @dist_nonneg _ _ (T.points 2) (T.points 0),
      @dist_nonneg _ _ (T.points 0) (T.points 1)]
  have h0 : (T.height 0)⁻¹ = dist (T.points 1) (T.points 2) / twoArea T := by
    rw [eq_div_iff hA.ne', inv_mul_eq_iff_eq_mul₀ (T.height_pos 0).ne', ← height_mul_side_0, mul_comm]
  have h1 : (T.height 1)⁻¹ = dist (T.points 2) (T.points 0) / twoArea T := by
    rw [eq_div_iff hA.ne', inv_mul_eq_iff_eq_mul₀ (T.height_pos 1).ne', ← height_mul_side_1, mul_comm]
  have h2 : (T.height 2)⁻¹ = dist (T.points 0) (T.points 1) / twoArea T := by
    rw [eq_div_iff hA.ne', inv_mul_eq_iff_eq_mul₀ (T.height_pos 2).ne', ← height_mul_side_2, mul_comm]
  have h_sum : ∑ j, T.excenterWeightsUnnorm ∅ j =
      (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
        dist (T.points 0) (T.points 1)) / twoArea T := by
    rw [Fin.sum_univ_three]
    simp only [excenterWeightsUnnorm_empty_apply, h0, h1, h2]
    ring
  have hw0 : T.excenterWeights ∅ 0 = dist (T.points 1) (T.points 2) /
      (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
        dist (T.points 0) (T.points 1)) := by
    rw [excenterWeights, Pi.smul_apply, smul_eq_mul, h_sum, excenterWeightsUnnorm_empty_apply, h0, inv_div]
    field_simp [hA.ne', hp.ne']
  have hw1 : T.excenterWeights ∅ 1 = dist (T.points 2) (T.points 0) /
      (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
        dist (T.points 0) (T.points 1)) := by
    rw [excenterWeights, Pi.smul_apply, smul_eq_mul, h_sum, excenterWeightsUnnorm_empty_apply, h1, inv_div]
    field_simp [hA.ne', hp.ne']
  have hw2 : T.excenterWeights ∅ 2 = dist (T.points 0) (T.points 1) /
      (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
        dist (T.points 0) (T.points 1)) := by
    rw [excenterWeights, Pi.smul_apply, smul_eq_mul, h_sum, excenterWeightsUnnorm_empty_apply, h2, inv_div]
    field_simp [hA.ne', hp.ne']
  have h_sum_w : ∑ i, T.excenterWeights ∅ i = 1 :=
    T.excenterExists_empty.sum_excenterWeights_eq_one
  rw [incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ h_sum_w O,
    vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, hw0, hw1, hw2, add_assoc]

private lemma abc_sq_identity (u v w : Plane) {R : ℝ} (hR : 0 < R)
    (hu : ‖u‖ = R) (hv : ‖v‖ = R) (hw : ‖w‖ = R) :
    ‖v - u‖ ^ 2 * ‖u - w‖ ^ 2 * ‖v - w‖ ^ 2 =
      4 * R ^ 2 * (det₂ (u - w) (v - w)) ^ 2 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = R ^ 2 := by rw [← norm_sq_euclid2, hu]
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = R ^ 2 := by rw [← norm_sq_euclid2, hv]
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = R ^ 2 := by rw [← norm_sq_euclid2, hw]
  set duv := u 0 * v 0 + u 1 * v 1
  set duw := u 0 * w 0 + u 1 * w 1
  set dvw := v 0 * w 0 + v 1 * w 1
  have h_prod : (u 0 * v 1 - u 1 * v 0) * (u 0 * w 1 - u 1 * w 0) = R ^ 2 * dvw - duv * duw := by
    simp only [duv, duw, dvw]
    linear_combination (v 0 * w 0 + v 1 * w 1) * hu2
  have h_sq1 : (u 0 * v 1 - u 1 * v 0) ^ 2 = R ^ 4 - duv ^ 2 := by
    simp only [duv]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu2 + R ^ 2 * hv2
  have h_sq2 : (u 0 * w 1 - u 1 * w 0) ^ 2 = R ^ 4 - duw ^ 2 := by
    simp only [duw]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * hu2 + R ^ 2 * hw2
  have h_gram_R2 : R ^ 2 * (R ^ 6 - R ^ 2 * (duv ^ 2 + duw ^ 2 + dvw ^ 2) + 2 * duv * duw * dvw) = 0 := by
    have h_sq_prod : (u 0 * v 1 - u 1 * v 0) ^ 2 * (u 0 * w 1 - u 1 * w 0) ^ 2 =
        (R ^ 2 * dvw - duv * duw) ^ 2 := by rw [← h_prod]; ring
    rw [h_sq1, h_sq2] at h_sq_prod
    linarith
  have h_gram : R ^ 6 - R ^ 2 * (duv ^ 2 + duw ^ 2 + dvw ^ 2) + 2 * duv * duw * dvw = 0 :=
    mul_left_cancel₀ (pow_ne_zero 2 hR.ne') (by simpa using h_gram_R2)
  have hvu : ‖v - u‖ ^ 2 = 2 * (R ^ 2 - duv) := by
    rw [norm_sq_euclid2]; simp only [PiLp.sub_apply, duv]; linear_combination hu2 + hv2
  have huw : ‖u - w‖ ^ 2 = 2 * (R ^ 2 - duw) := by
    rw [norm_sq_euclid2]; simp only [PiLp.sub_apply, duw]; linear_combination hu2 + hw2
  have hvw : ‖v - w‖ ^ 2 = 2 * (R ^ 2 - dvw) := by
    rw [norm_sq_euclid2]; simp only [PiLp.sub_apply, dvw]; linear_combination hv2 + hw2
  have hdet_sq : (det₂ (u - w) (v - w)) ^ 2 =
      4 * (R ^ 2 - duw) * (R ^ 2 - dvw) - (R ^ 2 + duv - duw - dvw) ^ 2 := by
    have h_lag : (det₂ (u - w) (v - w)) ^ 2 =
        ‖u - w‖ ^ 2 * ‖v - w‖ ^ 2 - (@inner ℝ _ _ (u - w) (v - w)) ^ 2 :=
      (sq_norm_mul_sq_norm_sub_sq_inner _ _).symm
    have h_inn : @inner ℝ _ _ (u - w) (v - w) = R ^ 2 + duv - duw - dvw := by
      rw [inner_euclid2]; simp only [PiLp.sub_apply, duv, duw, dvw]; linear_combination hw2
    rw [h_lag, huw, hvw, h_inn]
    ring
  rw [hvu, huw, hvw, hdet_sq]
  linear_combination -4 * h_gram

private lemma abc_eq_two_R_twoArea (T : Triangle ℝ Plane) :
    dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
      dist (T.points 0) (T.points 1) = 2 * T.circumradius * twoArea T := by
  let O := T.circumcenter
  let u := T.points 1 -ᵥ O
  let v := T.points 2 -ᵥ O
  let w := T.points 0 -ᵥ O
  have hu : ‖u‖ = T.circumradius := by
    simpa [u, dist_eq_norm_vsub] using T.dist_circumcenter_eq_circumradius 1
  have hv : ‖v‖ = T.circumradius := by
    simpa [v, dist_eq_norm_vsub] using T.dist_circumcenter_eq_circumradius 2
  have hw : ‖w‖ = T.circumradius := by
    simpa [w, dist_eq_norm_vsub] using T.dist_circumcenter_eq_circumradius 0
  have hR_pos : 0 < T.circumradius := T.circumradius_pos
  have h_sq := abc_sq_identity u v w hR_pos hu hv hw
  have h_uv : ‖v - u‖ = dist (T.points 1) (T.points 2) := by
    rw [dist_comm, dist_eq_norm_vsub]; congr 1; simp [u, v, vsub_eq_sub]
  have h_uw : ‖u - w‖ = dist (T.points 0) (T.points 1) := by
    rw [dist_comm, dist_eq_norm_vsub]; congr 1; simp [u, w, vsub_eq_sub]
  have h_vw : ‖v - w‖ = dist (T.points 2) (T.points 0) := by
    rw [dist_eq_norm_vsub]; congr 1; simp [v, w, vsub_eq_sub]
  have h_det : |det₂ (u - w) (v - w)| = twoArea T := by
    have h_eq : det₂ (u - w) (v - w) =
        det₂ (T.points 1 -ᵥ T.points 0) (T.points 2 -ᵥ T.points 0) := by
      congr 1 <;> simp [u, v, w, vsub_eq_sub]
    rw [h_eq, twoArea]
  have h_sq_abs : (dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
      dist (T.points 0) (T.points 1)) ^ 2 = (2 * T.circumradius * twoArea T) ^ 2 := by
    calc
      (dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
          dist (T.points 0) (T.points 1)) ^ 2
          = ‖v - u‖ ^ 2 * ‖u - w‖ ^ 2 * ‖v - w‖ ^ 2 := by rw [h_uv, h_uw, h_vw]; ring
      _ = 4 * T.circumradius ^ 2 * (det₂ (u - w) (v - w)) ^ 2 := h_sq
      _ = 4 * T.circumradius ^ 2 * |det₂ (u - w) (v - w)| ^ 2 := by rw [sq_abs]
      _ = (2 * T.circumradius * twoArea T) ^ 2 := by rw [h_det]; ring
  have h_lhs_nn : 0 ≤ dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
      dist (T.points 0) (T.points 1) :=
    mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have h_rhs_nn : 0 ≤ 2 * T.circumradius * twoArea T :=
    mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) (twoArea_pos T).le
  nlinarith

/-- **Euler's theorem in geometry (`Q1423818`)**:
For any triangle `T` in `ℝ²`, the distance `d` between its circumcenter `O` and incenter `I`
satisfies `d ^ 2 = R * (R - 2 * r)`, where `R` is the circumradius and `r` is the inradius. -/
theorem euler_triangle_distance (T : Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    dist T.circumcenter T.incenter ^ 2 =
      T.circumradius * (T.circumradius - 2 * T.inradius) := by
  let O := T.circumcenter
  let R := T.circumradius
  let a := dist (T.points 1) (T.points 2)
  let b := dist (T.points 2) (T.points 0)
  let c := dist (T.points 0) (T.points 1)
  let p := a + b + c
  have hp : 0 < p := by
    linarith [dist_pos.mpr (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)),
      @dist_nonneg _ _ (T.points 2) (T.points 0),
      @dist_nonneg _ _ (T.points 0) (T.points 1)]
  let u := T.points 0 -ᵥ O
  let v := T.points 1 -ᵥ O
  let w := T.points 2 -ᵥ O
  have hu : @inner ℝ _ _ u u = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub]
    rw [T.dist_circumcenter_eq_circumradius 0]
  have hv : @inner ℝ _ _ v v = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub]
    rw [T.dist_circumcenter_eq_circumradius 1]
  have hw : @inner ℝ _ _ w w = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub]
    rw [T.dist_circumcenter_eq_circumradius 2]
  have hvw : 2 * @inner ℝ _ _ v w = 2 * R ^ 2 - a ^ 2 := by
    have ha : a ^ 2 = ‖v - w‖ ^ 2 := by
      rw [← dist_eq_norm]; simp [a, v, w, vsub_eq_sub, dist_eq_norm]
    have h_exp : ‖v - w‖ ^ 2 = @inner ℝ _ _ v v + @inner ℝ _ _ w w - 2 * @inner ℝ _ _ v w := by
      rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    linarith
  have hwu : 2 * @inner ℝ _ _ w u = 2 * R ^ 2 - b ^ 2 := by
    have hb : b ^ 2 = ‖w - u‖ ^ 2 := by
      rw [← dist_eq_norm]; simp [b, w, u, vsub_eq_sub, dist_eq_norm]
    have h_exp : ‖w - u‖ ^ 2 = @inner ℝ _ _ w w + @inner ℝ _ _ u u - 2 * @inner ℝ _ _ w u := by
      rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    linarith
  have huv : 2 * @inner ℝ _ _ u v = 2 * R ^ 2 - c ^ 2 := by
    have hc : c ^ 2 = ‖u - v‖ ^ 2 := by
      rw [← dist_eq_norm]; simp [c, u, v, vsub_eq_sub, dist_eq_norm]
    have h_exp : ‖u - v‖ ^ 2 = @inner ℝ _ _ u u + @inner ℝ _ _ v v - 2 * @inner ℝ _ _ u v := by
      rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    linarith
  have h_inc : T.incenter -ᵥ O = (a / p) • u + (b / p) • v + (c / p) • w :=
    incenter_vsub_eq T O
  have h_dist_sq : dist O T.incenter ^ 2 = R ^ 2 - a * b * c / p := by
    rw [dist_comm, dist_eq_norm_vsub, ← real_inner_self_eq_norm_sq, h_inc]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    rw [real_inner_comm v u, real_inner_comm w v, real_inner_comm u w]
    rw [hu, hv, hw]
    have h_sum_lin :
        (a / p) * ((a / p) * R ^ 2 + (b / p) * @inner ℝ _ _ v u + (c / p) * @inner ℝ _ _ u w) +
        (b / p) * ((a / p) * @inner ℝ _ _ v u + (b / p) * R ^ 2 + (c / p) * @inner ℝ _ _ w v) +
        (c / p) * ((a / p) * @inner ℝ _ _ u w + (b / p) * @inner ℝ _ _ w v + (c / p) * R ^ 2) =
        (a ^ 2 + b ^ 2 + c ^ 2) / p ^ 2 * R ^ 2 +
          (a * b / p ^ 2) * (2 * @inner ℝ _ _ u v) +
          (b * c / p ^ 2) * (2 * @inner ℝ _ _ v w) +
          (c * a / p ^ 2) * (2 * @inner ℝ _ _ w u) := by
      rw [real_inner_comm v u, real_inner_comm u w, real_inner_comm w v]
      ring_nf
    rw [h_sum_lin, huv, hvw, hwu]
    have hp_eq : p = a + b + c := rfl
    field_simp [hp.ne']
    rw [hp_eq]
    ring
  rw [h_dist_sq, inradius_eq_twoArea_div_perim]
  have h_abc : a * b * c = 2 * R * twoArea T := abc_eq_two_R_twoArea T
  change R ^ 2 - a * b * c / p = R * (R - 2 * (twoArea T / p))
  rw [h_abc]
  ring

/-- **Euler's inequality (`Q1423818`)**: For any triangle in `ℝ²`, `2 * r ≤ R`. -/
theorem two_mul_inradius_le_circumradius (T : Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    2 * T.inradius ≤ T.circumradius := by
  have h := euler_triangle_distance T
  have h_nn : 0 ≤ T.circumradius * (T.circumradius - 2 * T.inradius) := by
    rw [← h]; exact sq_nonneg _
  have h_diff : 0 ≤ T.circumradius - 2 * T.inradius :=
    nonneg_of_mul_nonneg_right h_nn T.circumradius_pos
  linarith

/-- Equality `2 * r = R` holds in Euler's inequality if and only if the triangle is equilateral. -/
theorem two_mul_inradius_eq_circumradius_iff_equilateral (T : Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    2 * T.inradius = T.circumradius ↔
      dist (T.points 1) (T.points 2) = dist (T.points 2) (T.points 0) ∧
      dist (T.points 2) (T.points 0) = dist (T.points 0) (T.points 1) := by
  constructor
  · intro h_eq
    have h_dist : dist T.circumcenter T.incenter = 0 := by
      have h1 := euler_triangle_distance T
      rw [h_eq, sub_self, mul_zero] at h1
      exact sq_eq_zero_iff.mp h1
    have h_OI : T.circumcenter = T.incenter := dist_eq_zero.mp h_dist
    have h_side : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
        dist (T.points j) (T.points k) ^ 2 = 4 * (T.circumradius ^ 2 - T.inradius ^ 2) := by
      intro i j k hij hjk hik
      let F := T.touchpoint ∅ i
      have h_range : Set.range (T.faceOpposite i).points = {T.points j, T.points k} := by
        rw [Simplex.range_faceOpposite_points]
        ext x
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all only [ne_eq, not_true_eq_false] <;>
        · constructor
          · rintro ⟨y, hy, rfl⟩; fin_cases y <;> simp_all
          · rintro (rfl | rfl)
            · exact ⟨_, by decide, rfl⟩
            · exact ⟨_, by decide, rfl⟩
      have hF_mem : F ∈ line[ℝ, T.points j, T.points k] := by
        rw [← h_range]
        exact orthogonalProjection_mem (T.incenter)
      have h_orth : ∀ p ∈ line[ℝ, T.points j, T.points k],
          dist T.incenter p ^ 2 = dist T.incenter F ^ 2 + dist F p ^ 2 := by
        intro p hp
        have h_mem : p ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) := by
          rw [h_range]; exact hp
        have h_eq_F :
            (orthogonalProjection (affineSpan ℝ (Set.range (T.faceOpposite i).points))
              T.incenter : Plane) = F := rfl
        have h_pyth :=
          EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
            T.incenter h_mem
        rw [h_eq_F, dist_comm p T.incenter, dist_comm p F, ← sq, ← sq, ← sq] at h_pyth
        linarith
      have h_IF : dist T.incenter F = T.inradius := T.dist_incenter i
      have h_Ij : dist T.incenter (T.points j) = T.circumradius := by
        rw [← h_OI, dist_comm]; exact T.dist_circumcenter_eq_circumradius j
      have h_Ik : dist T.incenter (T.points k) = T.circumradius := by
        rw [← h_OI, dist_comm]; exact T.dist_circumcenter_eq_circumradius k
      have h_Fj_sq : dist F (T.points j) ^ 2 = T.circumradius ^ 2 - T.inradius ^ 2 := by
        have h1 := h_orth (T.points j) (left_mem_affineSpan_pair ℝ _ _)
        rw [h_Ij, h_IF] at h1; linarith
      have h_Fk_sq : dist F (T.points k) ^ 2 = T.circumradius ^ 2 - T.inradius ^ 2 := by
        have h1 := h_orth (T.points k) (right_mem_affineSpan_pair ℝ _ _)
        rw [h_Ik, h_IF] at h1; linarith
      have h_Fj_eq_Fk : dist F (T.points j) = dist F (T.points k) := by
        nlinarith [@dist_nonneg _ _ F (T.points j), @dist_nonneg _ _ F (T.points k)]
      have h_mid : F = midpoint ℝ (T.points j) (T.points k) := by
        have h_vspan : F -ᵥ T.points j ∈ vectorSpan ℝ ({T.points j, T.points k} : Set Plane) :=
          vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hF_mem (left_mem_affineSpan_pair ℝ _ _)
        rw [vectorSpan_pair_rev] at h_vspan
        obtain ⟨t, ht_eq⟩ := Submodule.mem_span_singleton.mp h_vspan
        have hF_eq : F = AffineMap.lineMap (T.points j) (T.points k) t := by
          rw [AffineMap.lineMap_apply, ht_eq, vsub_vadd]
        rw [hF_eq] at h_Fj_eq_Fk ⊢
        have h_d1 : dist (AffineMap.lineMap (T.points j) (T.points k) t) (T.points j) =
            |t| * dist (T.points j) (T.points k) := by
          rw [dist_comm, AffineMap.lineMap_apply_module, dist_eq_norm]
          have : T.points j - ((1 - t) • T.points j + t • T.points k) =
              (-t) • (T.points k - T.points j) := by module
          rw [this, norm_smul, Real.norm_eq_abs, abs_neg, ← dist_eq_norm, dist_comm]
        have h_d2 : dist (AffineMap.lineMap (T.points j) (T.points k) t) (T.points k) =
            |1 - t| * dist (T.points j) (T.points k) := by
          rw [AffineMap.lineMap_apply_module, dist_eq_norm]
          have : ((1 - t) • T.points j + t • T.points k) - T.points k =
              (1 - t) • (T.points j - T.points k) := by module
          rw [this, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        have h_jk_pos : dist (T.points j) (T.points k) ≠ 0 :=
          (dist_pos.mpr (T.independent.injective.ne hjk)).ne'
        have h_abs : |t| = |1 - t| := by
          rw [h_d1, h_d2] at h_Fj_eq_Fk
          exact mul_right_cancel₀ h_jk_pos h_Fj_eq_Fk
        have ht : t = 1 / 2 := by
          rcases abs_eq_abs.mp h_abs with h | h <;> linarith
        rw [ht, midpoint_eq_smul_add, AffineMap.lineMap_apply_module]
        norm_num
      rw [h_mid, dist_midpoint_left] at h_Fj_sq
      norm_num at h_Fj_sq
      linarith
    have h0 := h_side 0 1 2 (by decide) (by decide) (by decide)
    have h1 := h_side 1 2 0 (by decide) (by decide) (by decide)
    have h2 := h_side 2 0 1 (by decide) (by decide) (by decide)
    refine ⟨?_, ?_⟩
    · nlinarith [@dist_nonneg _ _ (T.points 1) (T.points 2), @dist_nonneg _ _ (T.points 2) (T.points 0)]
    · nlinarith [@dist_nonneg _ _ (T.points 2) (T.points 0), @dist_nonneg _ _ (T.points 0) (T.points 1)]
  · rintro ⟨hab, hbc⟩
    set a := dist (T.points 1) (T.points 2)
    have ha_pos : 0 < a := dist_pos.mpr (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    have hb_eq : dist (T.points 2) (T.points 0) = a := hab.symm
    have hc_eq : dist (T.points 0) (T.points 1) = a := (hab.trans hbc).symm
    have h_area_sq : (twoArea T) ^ 2 = (3 / 4 : ℝ) * a ^ 4 := by
      let u := T.points 1 -ᵥ T.points 0
      let v := T.points 2 -ᵥ T.points 0
      have hu_norm : ‖u‖ = a := by rw [← dist_eq_norm_vsub, dist_comm]; exact hc_eq
      have hv_norm : ‖v‖ = a := by rw [← dist_eq_norm_vsub]; exact hb_eq
      have huv_norm : ‖u - v‖ = a := by
        simp only [u, v, vsub_eq_sub, sub_sub_sub_cancel_right]
        rw [← dist_eq_norm]
      have h_inn : 2 * @inner ℝ _ _ u v = a ^ 2 := by
        have h_exp : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * @inner ℝ _ _ u v := by
          rw [norm_sub_sq_real]; ring
        rw [hu_norm, hv_norm, huv_norm] at h_exp
        linarith
      have h_lag : (det₂ u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (@inner ℝ _ _ u v) ^ 2 :=
        (sq_norm_mul_sq_norm_sub_sq_inner u v).symm
      rw [twoArea, sq_abs]
      change (det₂ u v) ^ 2 = (3 / 4 : ℝ) * a ^ 4
      rw [h_lag, hu_norm, hv_norm]
      nlinarith
    have h_abc : a ^ 3 = 2 * T.circumradius * twoArea T := by
      have h := abc_eq_two_R_twoArea T
      rw [hb_eq, hc_eq] at h
      linarith
    have h_r : T.inradius = twoArea T / (3 * a) := by
      rw [inradius_eq_twoArea_div_perim, hb_eq, hc_eq]
      change twoArea T / (a + a + a) = twoArea T / (3 * a)
      ring_nf
    have h_eq_sq : (2 * T.inradius) ^ 2 = T.circumradius ^ 2 := by
      have h1 : (2 * T.circumradius * twoArea T) ^ 2 = a ^ 6 := by
        rw [← h_abc]; ring
      have hA_pos : 0 < twoArea T := twoArea_pos T
      have h_lhs : (2 * T.inradius) ^ 2 * (9 * a ^ 2 * (twoArea T) ^ 2) =
          3 * a ^ 4 * (twoArea T) ^ 2 := by
        rw [h_r]
        have h_calc : (2 * (twoArea T / (3 * a))) ^ 2 * (9 * a ^ 2 * (twoArea T) ^ 2) =
            4 * (twoArea T) ^ 2 * (twoArea T) ^ 2 := by
          field_simp [ha_pos.ne']
          ring
        rw [h_calc, h_area_sq]
        ring
      have h_rhs : T.circumradius ^ 2 * (9 * a ^ 2 * (twoArea T) ^ 2) =
          3 * a ^ 4 * (twoArea T) ^ 2 := by
        have h_calc : T.circumradius ^ 2 * (9 * a ^ 2 * (twoArea T) ^ 2) =
            (9 / 4 : ℝ) * a ^ 2 * (2 * T.circumradius * twoArea T) ^ 2 := by ring
        rw [h_calc, h1, h_area_sq]
        ring
      have h_nz : 9 * a ^ 2 * (twoArea T) ^ 2 ≠ 0 := by positivity
      exact mul_right_cancel₀ h_nz (h_lhs.trans h_rhs.symm)
    nlinarith [T.inradius_pos, T.circumradius_pos]

end EulerTriangleDistance

end
