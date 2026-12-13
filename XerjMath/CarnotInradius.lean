module

public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Carnot's Theorem (Inradius and Circumradius)

This file formalizes **Carnot's theorem** for any non-degenerate triangle `ABC` in `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`):

* `CarnotInradius.signedDistToSide`: signed perpendicular distance from a point `P` to side `jk`,
  positive when `P` and the opposite vertex `i` lie on the same side of the line `jk`, negative
  otherwise.
* `CarnotInradius.abc_eq_four_R_area`: `a * b * c = 4 * R * Δ`.
* `CarnotInradius.signedDist_circumcenter_eq_R_mul_cos`: `d_a = R * cos A` (and cyclic analogs).
* `CarnotInradius.carnot_inradius`: `d_a + d_b + d_c = R + r`.
* `CarnotInradius.carnot_cos_sum`: `cos A + cos B + cos C = 1 + r / R`.
-/

noncomputable section

open Real EuclideanGeometry InnerProductGeometry

namespace CarnotInradius

public section

/-- 2D determinant (cross product z-component) on `EuclideanSpace ℝ (Fin 2)`. -/
def det₂ (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Signed area of a triangle in `EuclideanSpace ℝ (Fin 2)`. -/
def signedArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (1 / 2 : ℝ) * det₂ (T.points 1 - T.points 0) (T.points 2 - T.points 0)

/-- Area of a triangle in `EuclideanSpace ℝ (Fin 2)`. -/
def area (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  |signedArea T|

/-- Semiperimeter of a triangle. -/
def semiperimeter (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
    dist (T.points 0) (T.points 1)) / 2

/-- Inradius `r = Δ / s` of a triangle. -/
def inradius (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  area T / semiperimeter T

/-- Signed perpendicular distance from `P` to the side `T.points j` — `T.points k`,
taken positive when `P` and `T.points i` lie on the same side of the line through
`T.points j` and `T.points k`, and negative otherwise. -/
def signedDistToSide (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k : Fin 3) (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let σ := det₂ (T.points k - T.points j) (T.points i - T.points j)
  det₂ (T.points k - T.points j) (P - T.points j) * (σ / |σ|) / dist (T.points j) (T.points k)

private lemma det₂_ne_zero_of_triangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    det₂ (T.points 1 - T.points 0) (T.points 2 - T.points 0) ≠ 0 := by
  intro h
  have hind := T.independent
  let u : EuclideanSpace ℝ (Fin 2) := T.points 1 - T.points 0
  let v : EuclideanSpace ℝ (Fin 2) := T.points 2 - T.points 0
  have huv_ind : LinearIndependent ℝ ![u, v] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ T.points 0] at hind
    have h_eq : (fun i : {x : Fin 3 // x ≠ 0} => T.points i -ᵥ T.points 0) ∘
        (fun j : Fin 2 => if j = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩) = ![u, v] := by
      ext j i
      fin_cases j <;> simp [u, v, vsub_eq_sub]
    rw [← h_eq]
    refine hind.comp _ (fun a b hab => ?_)
    fin_cases a <;> fin_cases b <;> simp_all
  have h1 : (v 0) • u + (-(u 0)) • v = 0 := by
    ext i
    fin_cases i
    · dsimp; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      change v 0 * u 1 + -u 0 * v 1 = 0
      have hdet : u 0 * v 1 - u 1 * v 0 = 0 := h
      linear_combination -hdet
  have hc := huv_ind.eq_zero_of_pair h1
  have hu0 : u 0 = 0 := by linarith [hc.2]
  have hv0 : v 0 = 0 := hc.1
  have h2 : (v 1) • u + (-(u 1)) • v = 0 := by
    ext i
    fin_cases i
    · simp [hu0, hv0]
    · dsimp; ring
  have hc2 := huv_ind.eq_zero_of_pair h2
  have hu1 : u 1 = 0 := by linarith [hc2.2]
  have hu_zero : u = 0 := by
    ext i; fin_cases i <;> assumption
  have h01 : T.points 1 = T.points 0 := sub_eq_zero.mp hu_zero
  exact (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0)) h01

private lemma det₂_cyclic_012 (A B C : EuclideanSpace ℝ (Fin 2)) :
    det₂ (C - B) (A - B) = det₂ (B - A) (C - A) := by
  simp only [det₂, PiLp.sub_apply]; ring

private lemma det₂_cyclic_120 (A B C : EuclideanSpace ℝ (Fin 2)) :
    det₂ (A - C) (B - C) = det₂ (B - A) (C - A) := by
  simp only [det₂, PiLp.sub_apply]; ring

private lemma norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_euclid2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

private lemma abc_sq_identity (u v w : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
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
        ‖u - w‖ ^ 2 * ‖v - w‖ ^ 2 - (inner ℝ (u - w) (v - w)) ^ 2 := by
      rw [norm_sq_euclid2, norm_sq_euclid2, inner_euclid2]
      simp only [det₂, PiLp.sub_apply]
      ring
    have h_inn : inner ℝ (u - w) (v - w) = R ^ 2 + duv - duw - dvw := by
      rw [inner_euclid2]; simp only [PiLp.sub_apply, duv, duw, dvw]; linear_combination hw2
    rw [h_lag, huw, hvw, h_inn]
    ring
  rw [hvu, huw, hvw, hdet_sq]
  linear_combination -4 * h_gram

private lemma det₂_mul_sigma_identity (u v w : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (hu : ‖u‖ = R) (hv : ‖v‖ = R) (hw : ‖w‖ = R) :
    det₂ u v * det₂ (u - w) (v - w) = (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * inner ℝ (u - w) (v - w) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = R ^ 2 := by rw [← norm_sq_euclid2, hu]
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = R ^ 2 := by rw [← norm_sq_euclid2, hv]
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = R ^ 2 := by rw [← norm_sq_euclid2, hw]
  set duv := u 0 * v 0 + u 1 * v 1
  set duw := u 0 * w 0 + u 1 * w 1
  set dvw := v 0 * w 0 + v 1 * w 1
  have h_lag2 : det₂ u v * det₂ (u - w) (v - w) =
      (R ^ 2 - duw) * (R ^ 2 - dvw) - (duv - duw) * (duv - dvw) := by
    simp only [det₂, PiLp.sub_apply, duv, duw, dvw]
    linear_combination (v 0 * v 0 + v 1 * v 1 - v 0 * w 0 - v 1 * w 1) * hu2 +
      (R ^ 2 - (u 0 * w 0 + u 1 * w 1)) * hv2
  have hvu : ‖v - u‖ ^ 2 = 2 * (R ^ 2 - duv) := by
    rw [norm_sq_euclid2]; simp only [PiLp.sub_apply, duv]; linear_combination hu2 + hv2
  have h_inn : inner ℝ (u - w) (v - w) = R ^ 2 + duv - duw - dvw := by
    rw [inner_euclid2]; simp only [PiLp.sub_apply, duv, duw, dvw]; linear_combination hw2
  rw [h_lag2, hvu, h_inn]
  ring

/-- **Extended Law of Sines / Circumradius-Area Formula**:
`a * b * c = 4 * R * Δ` for any triangle in `ℝ²`. -/
theorem abc_eq_four_R_area (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
      dist (T.points 0) (T.points 1) = 4 * T.circumradius * area T := by
  let O := T.circumcenter
  let u := T.points 1 - O
  let v := T.points 2 - O
  let w := T.points 0 - O
  have hu : ‖u‖ = T.circumradius := by
    simpa [u, dist_eq_norm] using T.dist_circumcenter_eq_circumradius 1
  have hv : ‖v‖ = T.circumradius := by
    simpa [v, dist_eq_norm] using T.dist_circumcenter_eq_circumradius 2
  have hw : ‖w‖ = T.circumradius := by
    simpa [w, dist_eq_norm] using T.dist_circumcenter_eq_circumradius 0
  have hR_pos : 0 < T.circumradius := T.circumradius_pos
  have h_sq := abc_sq_identity u v w hR_pos hu hv hw
  have h_uv : ‖v - u‖ = dist (T.points 1) (T.points 2) := by
    rw [dist_comm, dist_eq_norm]; congr 1; ext i; simp [u, v]
  have h_uw : ‖u - w‖ = dist (T.points 0) (T.points 1) := by
    rw [dist_comm, dist_eq_norm]; congr 1; ext i; simp [u, w]
  have h_vw : ‖v - w‖ = dist (T.points 2) (T.points 0) := by
    rw [dist_eq_norm]; congr 1; ext i; simp [v, w]
  have h_det : |det₂ (u - w) (v - w)| = 2 * area T := by
    have h_eq : det₂ (u - w) (v - w) = det₂ (T.points 1 - T.points 0) (T.points 2 - T.points 0) := by
      congr 1 <;> ext i <;> simp [u, v, w]
    rw [h_eq, area, signedArea, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have h_sq_abs : (dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
      dist (T.points 0) (T.points 1)) ^ 2 = (4 * T.circumradius * area T) ^ 2 := by
    calc
      (dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
          dist (T.points 0) (T.points 1)) ^ 2
          = ‖v - u‖ ^ 2 * ‖u - w‖ ^ 2 * ‖v - w‖ ^ 2 := by rw [h_uv, h_uw, h_vw]; ring
      _ = 4 * T.circumradius ^ 2 * (det₂ (u - w) (v - w)) ^ 2 := h_sq
      _ = 4 * T.circumradius ^ 2 * |det₂ (u - w) (v - w)| ^ 2 := by
          rw [← sq_abs (det₂ (u - w) (v - w))]
      _ = (4 * T.circumradius * area T) ^ 2 := by rw [h_det]; ring
  have h_lhs_nn : 0 ≤ dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
      dist (T.points 0) (T.points 1) := by positivity
  have h_rhs_nn : 0 ≤ 4 * T.circumradius * area T :=
    mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) (abs_nonneg _)
  exact (sq_eq_sq₀ h_lhs_nn h_rhs_nn).mp h_sq_abs

private lemma signedDist_circumcenter_eq_R_mul_cos_aux
    (A B C O : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (h_ne : det₂ (C - B) (A - B) ≠ 0) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    det₂ (C - B) (O - B) * (det₂ (C - B) (A - B) / |det₂ (C - B) (A - B)|) / dist B C =
      R * Real.cos (∠ B A C) := by
  let u := B - O
  let v := C - O
  let w := A - O
  have hu : ‖u‖ = R := by simpa [u, dist_eq_norm] using hB
  have hv : ‖v‖ = R := by simpa [v, dist_eq_norm] using hC
  have hw : ‖w‖ = R := by simpa [w, dist_eq_norm] using hA
  have h_id := det₂_mul_sigma_identity u v w R hu hv hw
  have h_sq := abc_sq_identity u v w hR hu hv hw
  have h_det_OB : det₂ (C - B) (O - B) = det₂ u v := by
    simp only [det₂, u, v, PiLp.sub_apply]; ring
  have h_det_AB : det₂ (C - B) (A - B) = det₂ (u - w) (v - w) := by
    simp only [det₂, u, v, w, PiLp.sub_apply]; ring
  have h_vu : ‖v - u‖ = dist B C := by
    rw [dist_comm, dist_eq_norm]; congr 1; ext i; simp [u, v]
  have h_uw : ‖u - w‖ = dist B A := by
    rw [dist_eq_norm]; congr 1; ext i; simp [u, w]
  have h_vw : ‖v - w‖ = dist C A := by
    rw [dist_eq_norm]; congr 1; ext i; simp [v, w]
  have h_abc : dist B C * dist B A * dist C A = 2 * R * |det₂ (u - w) (v - w)| := by
    have h_sq_abs : (dist B C * dist B A * dist C A) ^ 2 = (2 * R * |det₂ (u - w) (v - w)|) ^ 2 := by
      calc
        (dist B C * dist B A * dist C A) ^ 2
            = ‖v - u‖ ^ 2 * ‖u - w‖ ^ 2 * ‖v - w‖ ^ 2 := by rw [h_vu, h_uw, h_vw]; ring
        _ = 4 * R ^ 2 * (det₂ (u - w) (v - w)) ^ 2 := h_sq
        _ = (2 * R * |det₂ (u - w) (v - w)|) ^ 2 := by rw [← sq_abs (det₂ (u - w) (v - w))]; ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h_sq_abs
  have h_uw_eq : B -ᵥ A = u - w := by simp [u, w, vsub_eq_sub]
  have h_vw_eq : C -ᵥ A = v - w := by simp [v, w, vsub_eq_sub]
  have h_cos : Real.cos (∠ B A C) = inner ℝ (u - w) (v - w) / (dist B A * dist C A) := by
    rw [EuclideanGeometry.angle, h_uw_eq, h_vw_eq, InnerProductGeometry.cos_angle, h_uw, h_vw]
  rw [h_det_OB, h_det_AB, h_cos]
  have hσ_pos : 0 < |det₂ (u - w) (v - w)| := abs_pos.mpr (by rwa [← h_det_AB])
  have hBC_pos : 0 < dist B C := dist_pos.mpr hBC
  have hBA_pos : 0 < dist B A := dist_pos.mpr hAB.symm
  have hCA_pos : 0 < dist C A := dist_pos.mpr hAC.symm
  field_simp
  calc
    det₂ u v * det₂ (u - w) (v - w) * dist B A * dist C A
        = ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * inner ℝ (u - w) (v - w)) * (dist B A * dist C A) := by
          rw [mul_assoc, h_id]
    _ = (1 / 2 : ℝ) * dist B C * (dist B C * dist B A * dist C A) * inner ℝ (u - w) (v - w) := by
          rw [h_vu]; ring
    _ = (1 / 2 : ℝ) * dist B C * (2 * R * |det₂ (u - w) (v - w)|) * inner ℝ (u - w) (v - w) := by
          rw [h_abc]
    _ = |det₂ (u - w) (v - w)| * dist B C * R * inner ℝ (u - w) (v - w) := by ring

/-- Signed perpendicular distance from the circumcenter to side `BC` equals `R * cos A`. -/
theorem signedDist_circumcenter_eq_R_mul_cos_0 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    signedDistToSide T 0 1 2 T.circumcenter =
      T.circumradius * Real.cos (∠ (T.points 1) (T.points 0) (T.points 2)) := by
  unfold signedDistToSide
  refine signedDist_circumcenter_eq_R_mul_cos_aux (T.points 0) (T.points 1) (T.points 2)
    T.circumcenter T.circumradius_pos
    (T.dist_circumcenter_eq_circumradius 0)
    (T.dist_circumcenter_eq_circumradius 1)
    (T.dist_circumcenter_eq_circumradius 2)
    ?_ (T.independent.injective.ne (by decide))
    (T.independent.injective.ne (by decide))
    (T.independent.injective.ne (by decide))
  rw [det₂_cyclic_012]
  exact det₂_ne_zero_of_triangle T

/-- Signed perpendicular distance from the circumcenter to side `CA` equals `R * cos B`. -/
theorem signedDist_circumcenter_eq_R_mul_cos_1 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    signedDistToSide T 1 2 0 T.circumcenter =
      T.circumradius * Real.cos (∠ (T.points 2) (T.points 1) (T.points 0)) := by
  unfold signedDistToSide
  refine signedDist_circumcenter_eq_R_mul_cos_aux (T.points 1) (T.points 2) (T.points 0)
    T.circumcenter T.circumradius_pos
    (T.dist_circumcenter_eq_circumradius 1)
    (T.dist_circumcenter_eq_circumradius 2)
    (T.dist_circumcenter_eq_circumradius 0)
    ?_ (T.independent.injective.ne (by decide))
    (T.independent.injective.ne (by decide))
    (T.independent.injective.ne (by decide))
  rw [det₂_cyclic_120]
  exact det₂_ne_zero_of_triangle T

/-- Signed perpendicular distance from the circumcenter to side `AB` equals `R * cos C`. -/
theorem signedDist_circumcenter_eq_R_mul_cos_2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    signedDistToSide T 2 0 1 T.circumcenter =
      T.circumradius * Real.cos (∠ (T.points 0) (T.points 2) (T.points 1)) := by
  unfold signedDistToSide
  refine signedDist_circumcenter_eq_R_mul_cos_aux (T.points 2) (T.points 0) (T.points 1)
    T.circumcenter T.circumradius_pos
    (T.dist_circumcenter_eq_circumradius 2)
    (T.dist_circumcenter_eq_circumradius 0)
    (T.dist_circumcenter_eq_circumradius 1)
    (det₂_ne_zero_of_triangle T)
    (T.independent.injective.ne (by decide))
    (T.independent.injective.ne (by decide))
    (T.independent.injective.ne (by decide))

/-- Area-decomposition identity for signed distances from any point `P` to the three sides:
`a * d_a + b * d_b + c * d_c = (a + b + c) * r`. -/
theorem sum_side_mul_signedDist (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) :
    dist (T.points 1) (T.points 2) * signedDistToSide T 0 1 2 P +
      dist (T.points 2) (T.points 0) * signedDistToSide T 1 2 0 P +
      dist (T.points 0) (T.points 1) * signedDistToSide T 2 0 1 P =
      (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
        dist (T.points 0) (T.points 1)) * inradius T := by
  let σ := det₂ (T.points 1 - T.points 0) (T.points 2 - T.points 0)
  have hσ : σ ≠ 0 := det₂_ne_zero_of_triangle T
  have ha : dist (T.points 1) (T.points 2) ≠ 0 :=
    dist_ne_zero.mpr (T.independent.injective.ne (by decide))
  have hb : dist (T.points 2) (T.points 0) ≠ 0 :=
    dist_ne_zero.mpr (T.independent.injective.ne (by decide))
  have hc : dist (T.points 0) (T.points 1) ≠ 0 :=
    dist_ne_zero.mpr (T.independent.injective.ne (by decide))
  have h_sum_det :
      det₂ (T.points 2 - T.points 1) (P - T.points 1) +
        det₂ (T.points 0 - T.points 2) (P - T.points 2) +
        det₂ (T.points 1 - T.points 0) (P - T.points 0) = σ := by
    simp only [σ, det₂, PiLp.sub_apply]; ring
  simp only [signedDistToSide, inradius, area, signedArea, semiperimeter]
  rw [det₂_cyclic_012 (T.points 0) (T.points 1) (T.points 2),
    det₂_cyclic_120 (T.points 0) (T.points 1) (T.points 2)]
  have h_lhs :
      dist (T.points 1) (T.points 2) *
          (det₂ (T.points 2 - T.points 1) (P - T.points 1) * (σ / |σ|) / dist (T.points 1) (T.points 2)) +
        dist (T.points 2) (T.points 0) *
          (det₂ (T.points 0 - T.points 2) (P - T.points 2) * (σ / |σ|) / dist (T.points 2) (T.points 0)) +
        dist (T.points 0) (T.points 1) *
          (det₂ (T.points 1 - T.points 0) (P - T.points 0) * (σ / |σ|) / dist (T.points 0) (T.points 1)) =
        |σ| := by
    rw [mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb, mul_div_cancel₀ _ hc]
    calc
      det₂ (T.points 2 - T.points 1) (P - T.points 1) * (σ / |σ|) +
          det₂ (T.points 0 - T.points 2) (P - T.points 2) * (σ / |σ|) +
          det₂ (T.points 1 - T.points 0) (P - T.points 0) * (σ / |σ|)
          = (det₂ (T.points 2 - T.points 1) (P - T.points 1) +
              det₂ (T.points 0 - T.points 2) (P - T.points 2) +
              det₂ (T.points 1 - T.points 0) (P - T.points 0)) * (σ / |σ|) := by ring
      _ = σ * (σ / |σ|) := by rw [h_sum_det]
      _ = σ ^ 2 / |σ| := by ring
      _ = |σ| ^ 2 / |σ| := by rw [sq_abs]
      _ = |σ| := by
          have : |σ| ≠ 0 := abs_ne_zero.mpr hσ
          field_simp
  dsimp only [σ] at h_lhs
  rw [h_lhs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hp_pos : 0 < dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
      dist (T.points 0) (T.points 1) := by
    have := dist_pos.mpr (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    have := dist_nonneg (x := T.points 2) (y := T.points 0)
    have := dist_nonneg (x := T.points 0) (y := T.points 1)
    linarith
  field_simp

private lemma side_eq_proj_cos (A B C : EuclideanSpace ℝ (Fin 2)) (hBC : B ≠ C) :
    dist A C * Real.cos (∠ A C B) + dist A B * Real.cos (∠ A B C) = dist B C := by
  have h1 := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle A C B
  have h2 := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle A B C
  have hBC_pos : 0 < dist B C := dist_pos.mpr hBC
  have h_eq1 : 2 * dist B C * (dist A C * Real.cos (∠ A C B)) =
      dist B C ^ 2 + dist A C ^ 2 - dist A B ^ 2 := by
    linarith
  have h_eq2 : 2 * dist B C * (dist A B * Real.cos (∠ A B C)) =
      dist B C ^ 2 + dist A B ^ 2 - dist A C ^ 2 := by
    rw [dist_comm C B] at h2
    linarith
  have h_sum : 2 * dist B C * (dist A C * Real.cos (∠ A C B) + dist A B * Real.cos (∠ A B C)) =
      2 * dist B C * dist B C := by
    linarith
  exact mul_left_cancel₀ (by positivity) h_sum

/-- **Carnot's theorem (inradius and circumradius)**:
for any non-degenerate triangle `T` in `ℝ²`, the sum of the signed perpendicular distances
from the circumcenter to the three sides equals `R + r`. -/
theorem carnot_inradius (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    signedDistToSide T 0 1 2 T.circumcenter +
      signedDistToSide T 1 2 0 T.circumcenter +
      signedDistToSide T 2 0 1 T.circumcenter =
      T.circumradius + inradius T := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let a := dist B C
  let b := dist C A
  let c := dist A B
  let da := signedDistToSide T 0 1 2 T.circumcenter
  let db := signedDistToSide T 1 2 0 T.circumcenter
  let dc := signedDistToSide T 2 0 1 T.circumcenter
  have hda : da = T.circumradius * Real.cos (∠ B A C) :=
    signedDist_circumcenter_eq_R_mul_cos_0 T
  have hdb : db = T.circumradius * Real.cos (∠ C B A) :=
    signedDist_circumcenter_eq_R_mul_cos_1 T
  have hdc : dc = T.circumradius * Real.cos (∠ A C B) :=
    signedDist_circumcenter_eq_R_mul_cos_2 T
  have hAB : A ≠ B := T.independent.injective.ne (by decide)
  have hAC : A ≠ C := T.independent.injective.ne (by decide)
  have hBC : B ≠ C := T.independent.injective.ne (by decide)
  have ha_eq : b * dc + c * db = a * T.circumradius := by
    rw [hdb, hdc]
    have hp := side_eq_proj_cos A B C hBC
    rw [angle_comm A B C] at hp
    calc
      b * (T.circumradius * Real.cos (∠ A C B)) + c * (T.circumradius * Real.cos (∠ C B A))
          = T.circumradius * (dist A C * Real.cos (∠ A C B) + dist A B * Real.cos (∠ C B A)) := by
              simp only [b, c, dist_comm C A]; ring
      _ = T.circumradius * a := by rw [hp]
      _ = a * T.circumradius := by ring
  have hb_eq : c * da + a * dc = b * T.circumradius := by
    rw [hda, hdc]
    have hp := side_eq_proj_cos B C A hAC.symm
    rw [angle_comm B C A] at hp
    calc
      c * (T.circumradius * Real.cos (∠ B A C)) + a * (T.circumradius * Real.cos (∠ A C B))
          = T.circumradius * (dist B A * Real.cos (∠ B A C) + dist B C * Real.cos (∠ A C B)) := by
              simp only [c, a, dist_comm A B, dist_comm B C]; ring
      _ = T.circumradius * b := by rw [hp]
      _ = b * T.circumradius := by ring
  have hc_eq : a * db + b * da = c * T.circumradius := by
    rw [hda, hdb]
    have hp := side_eq_proj_cos C A B hAB
    rw [angle_comm C A B] at hp
    calc
      a * (T.circumradius * Real.cos (∠ C B A)) + b * (T.circumradius * Real.cos (∠ B A C))
          = T.circumradius * (dist C B * Real.cos (∠ C B A) + dist C A * Real.cos (∠ B A C)) := by
              simp only [a, b, dist_comm B C]; ring
      _ = T.circumradius * c := by rw [hp]
      _ = c * T.circumradius := by ring
  have h_area := sum_side_mul_signedDist T T.circumcenter
  have h_total : (a + b + c) * (da + db + dc) = (a + b + c) * (T.circumradius + inradius T) := by
    linarith
  have hp_pos : 0 < a + b + c := by
    have : 0 < a := dist_pos.mpr hBC
    have : 0 ≤ b := dist_nonneg
    have : 0 ≤ c := dist_nonneg
    linarith
  exact mul_left_cancel₀ hp_pos.ne' h_total

/-- **Trigonometric Carnot's theorem**:
`cos A + cos B + cos C = 1 + r / R` for any non-degenerate triangle `T` in `ℝ²`. -/
theorem carnot_cos_sum (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Real.cos (∠ (T.points 1) (T.points 0) (T.points 2)) +
      Real.cos (∠ (T.points 2) (T.points 1) (T.points 0)) +
      Real.cos (∠ (T.points 0) (T.points 2) (T.points 1)) =
      1 + inradius T / T.circumradius := by
  have h_carnot := carnot_inradius T
  rw [signedDist_circumcenter_eq_R_mul_cos_0, signedDist_circumcenter_eq_R_mul_cos_1,
    signedDist_circumcenter_eq_R_mul_cos_2] at h_carnot
  have hR : T.circumradius ≠ 0 := T.circumradius_pos.ne'
  have h_eq : T.circumradius *
      (Real.cos (∠ (T.points 1) (T.points 0) (T.points 2)) +
        Real.cos (∠ (T.points 2) (T.points 1) (T.points 0)) +
        Real.cos (∠ (T.points 0) (T.points 2) (T.points 1))) =
      T.circumradius * (1 + inradius T / T.circumradius) := by
    calc
      T.circumradius * _ = _ := by ring
      _ = T.circumradius + inradius T := h_carnot
      _ = T.circumradius * (1 + inradius T / T.circumradius) := by field_simp
  exact mul_left_cancel₀ hR h_eq

end

end CarnotInradius

end
