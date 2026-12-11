module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Carnot's Theorem (Inradius and Circumradius)

This file formalizes **Carnot's theorem** relating the circumradius `R`, the inradius `r`, and
the signed perpendicular distances from the circumcenter `O` to the three sides of a triangle
`A B C` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`:

* `CarnotRadius.heron_sq`: Heron's area identity
  `16 * K ^ 2 = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)`.
* `CarnotRadius.circumradius_mul_area`: `4 * R * K = a * b * c`.
* `CarnotRadius.cos_angle_sum`:
  `cos ∠BAC + cos ∠CBA + cos ∠ACB = 1 + r / R`.
* `CarnotRadius.carnot_cos_form`:
  `R * cos ∠BAC + R * cos ∠CBA + R * cos ∠ACB = R + r`.
* `CarnotRadius.signedDistToSide_eq_mul_cos`:
  the signed perpendicular distance from `O` to side `BC` equals `R * cos ∠BAC`.
* `CarnotRadius.carnot_signed`:
  `s_a + s_b + s_c = R + r`, where `s_a, s_b, s_c` are the signed perpendicular distances from
  `O` to the sides `BC`, `CA`, `AB` (positive when `O` lies on the same side of the side-line
  as the opposite vertex, negative when on the opposite side).
* `CarnotRadius.carnot_acute`:
  For any acute (or right) triangle,
  `dist O (midpoint ℝ B C) + dist O (midpoint ℝ C A) + dist O (midpoint ℝ A B) = R + r`.
-/

namespace CarnotRadius

private abbrev P2 := EuclideanSpace ℝ (Fin 2)

private lemma dist_sq_eq (P Q : P2) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma inner_sub_eq (A B C : P2) :
    inner ℝ (B - A) (C - A) = (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma det_sq_add_law_of_cos (A B C : P2) :
    4 * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ^ 2 +
      (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) ^ 2 =
      4 * dist C A ^ 2 * dist A B ^ 2 := by
  rw [dist_sq_eq C A, dist_sq_eq A B, dist_sq_eq B C]
  ring

private lemma det_OBC_mul_det_ABC (O A B C : P2) {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R) :
    4 * ((B 0 - O 0) * (C 1 - O 1) - (B 1 - O 1) * (C 0 - O 0)) *
      ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) =
      dist B C ^ 2 * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) := by
  set ax := A 0 - O 0; set ay := A 1 - O 1
  set bx := B 0 - O 0; set by_ := B 1 - O 1
  set cx := C 0 - O 0; set cy := C 1 - O 1
  have hA : ax ^ 2 + ay ^ 2 = R ^ 2 := by
    have := dist_sq_eq O A; rw [hOA] at this; linarith
  have hB : bx ^ 2 + by_ ^ 2 = R ^ 2 := by
    have := dist_sq_eq O B; rw [hOB] at this; linarith
  have hC : cx ^ 2 + cy ^ 2 = R ^ 2 := by
    have := dist_sq_eq O C; rw [hOC] at this; linarith
  set ab := ax * bx + ay * by_
  set bc := bx * cx + by_ * cy
  set ca := cx * ax + cy * ay
  have ha : dist B C ^ 2 = 2 * (R ^ 2 - bc) := by
    have := dist_sq_eq B C
    have h1 : (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 = (bx - cx) ^ 2 + (by_ - cy) ^ 2 := by ring
    linarith
  have hb : dist C A ^ 2 = 2 * (R ^ 2 - ca) := by
    have := dist_sq_eq C A
    have h1 : (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 = (cx - ax) ^ 2 + (cy - ay) ^ 2 := by ring
    linarith
  have hc : dist A B ^ 2 = 2 * (R ^ 2 - ab) := by
    have := dist_sq_eq A B
    have h1 : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = (ax - bx) ^ 2 + (ay - by_) ^ 2 := by ring
    linarith
  have hdet_split :
      (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) =
        (ax * by_ - ay * bx) + (bx * cy - by_ * cx) + (cx * ay - cy * ax) := by
    ring
  have hsq : (bx * cy - by_ * cx) ^ 2 = R ^ 4 - bc ^ 2 := by
    have h1 : (bx * cy - by_ * cx) ^ 2 + bc ^ 2 = (bx ^ 2 + by_ ^ 2) * (cx ^ 2 + cy ^ 2) := by ring
    rw [hB, hC] at h1
    linarith
  have hprod1 : (bx * cy - by_ * cx) * (ax * by_ - ay * bx) = ab * bc - R ^ 2 * ca := by
    have h1 : (bx * cy - by_ * cx) * (ax * by_ - ay * bx) =
        ab * bc - (bx ^ 2 + by_ ^ 2) * ca := by ring
    rw [hB] at h1
    exact h1
  have hprod2 : (bx * cy - by_ * cx) * (cx * ay - cy * ax) = bc * ca - R ^ 2 * ab := by
    have h1 : (bx * cy - by_ * cx) * (cx * ay - cy * ax) =
        bc * ca - (cx ^ 2 + cy ^ 2) * ab := by ring
    rw [hC] at h1
    exact h1
  rw [hdet_split, ha, hb, hc]
  have h4 : (bx * cy - by_ * cx) *
      ((ax * by_ - ay * bx) + (bx * cy - by_ * cx) + (cx * ay - cy * ax)) =
      (bx * cy - by_ * cx) * (ax * by_ - ay * bx) + (bx * cy - by_ * cx) ^ 2 +
        (bx * cy - by_ * cx) * (cx * ay - cy * ax) := by ring
  calc
    4 * (bx * cy - by_ * cx) *
        ((ax * by_ - ay * bx) + (bx * cy - by_ * cx) + (cx * ay - cy * ax))
      = 4 * ((bx * cy - by_ * cx) *
          ((ax * by_ - ay * bx) + (bx * cy - by_ * cx) + (cx * ay - cy * ax))) := by ring
    _ = 4 * ((ab * bc - R ^ 2 * ca) + (R ^ 4 - bc ^ 2) + (bc * ca - R ^ 2 * ab)) := by
          rw [h4, hprod1, hsq, hprod2]
    _ = 2 * (R ^ 2 - bc) * (2 * (R ^ 2 - ca) + 2 * (R ^ 2 - ab) - 2 * (R ^ 2 - bc)) := by ring

private lemma det_OBC_sq (O B C : P2) {R : ℝ}
    (hOB : dist O B = R) (hOC : dist O C = R) :
    4 * ((B 0 - O 0) * (C 1 - O 1) - (B 1 - O 1) * (C 0 - O 0)) ^ 2 =
      dist B C ^ 2 * (4 * R ^ 2 - dist B C ^ 2) := by
  set bx := B 0 - O 0; set by_ := B 1 - O 1
  set cx := C 0 - O 0; set cy := C 1 - O 1
  have hB : bx ^ 2 + by_ ^ 2 = R ^ 2 := by
    have := dist_sq_eq O B; rw [hOB] at this; linarith
  have hC : cx ^ 2 + cy ^ 2 = R ^ 2 := by
    have := dist_sq_eq O C; rw [hOC] at this; linarith
  set bc := bx * cx + by_ * cy
  have ha : dist B C ^ 2 = 2 * (R ^ 2 - bc) := by
    have := dist_sq_eq B C
    have h1 : (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 = (bx - cx) ^ 2 + (by_ - cy) ^ 2 := by ring
    linarith
  have hsq : (bx * cy - by_ * cx) ^ 2 = R ^ 4 - bc ^ 2 := by
    have h1 : (bx * cy - by_ * cx) ^ 2 + bc ^ 2 = (bx ^ 2 + by_ ^ 2) * (cx ^ 2 + cy ^ 2) := by ring
    rw [hB, hC] at h1
    linarith
  rw [ha, hsq]
  ring

private lemma dist_midpoint_sq (O B C : P2) {R : ℝ}
    (hOB : dist O B = R) (hOC : dist O C = R) :
    4 * dist O (midpoint ℝ B C) ^ 2 = 4 * R ^ 2 - dist B C ^ 2 := by
  have hB : (B 0 - O 0) ^ 2 + (B 1 - O 1) ^ 2 = R ^ 2 := by
    have := dist_sq_eq O B; rw [hOB] at this; linarith
  have hC : (C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2 = R ^ 2 := by
    have := dist_sq_eq O C; rw [hOC] at this; linarith
  have hM0 : (midpoint ℝ B C) 0 = (B 0 + C 0) / 2 := by
    simp [midpoint_eq_smul_add, invOf_eq_inv]
    ring
  have hM1 : (midpoint ℝ B C) 1 = (B 1 + C 1) / 2 := by
    simp [midpoint_eq_smul_add, invOf_eq_inv]
    ring
  rw [dist_sq_eq O (midpoint ℝ B C), hM0, hM1, dist_sq_eq B C]
  linarith [show 4 * ((O 0 - (B 0 + C 0) / 2) ^ 2 + (O 1 - (B 1 + C 1) / 2) ^ 2) +
      ((B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2) =
      2 * ((B 0 - O 0) ^ 2 + (B 1 - O 1) ^ 2) + 2 * ((C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2) by ring]

private lemma cos_angle_eq_law_of_cos (A B C : P2) :
    Real.cos (EuclideanGeometry.angle B A C) =
      (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) / (2 * dist C A * dist A B) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
  change inner ℝ (B - A) (C - A) / (‖B - A‖ * ‖C - A‖) = _
  have h1 : 2 * inner ℝ (B - A) (C - A) = dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2 := by
    rw [inner_sub_eq, dist_sq_eq C A, dist_sq_eq A B, dist_sq_eq B C]
    ring
  have hn1 : ‖B - A‖ = dist A B := by rw [dist_comm, dist_eq_norm]
  have hn2 : ‖C - A‖ = dist C A := by rw [dist_eq_norm]
  rw [hn1, hn2]
  by_cases hca : dist C A = 0
  · simp [hca]
  · by_cases hab : dist A B = 0
    · simp [hab]
    · field_simp
      linarith

public section

/-- Twice the signed area of the triangle `A B C` in `EuclideanSpace ℝ (Fin 2)`. -/
def signedArea2 (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

/-- The area of the triangle `A B C` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def triangleArea (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |signedArea2 A B C| / 2

/-- The inradius `r = K / s = 2K / (a + b + c)` of a triangle `A B C`. -/
noncomputable def inradius (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * triangleArea A B C / (dist B C + dist C A + dist A B)

/-- The signed perpendicular distance from `O` to the side-line `BC` of triangle `A B C`:
positive when `O` lies on the same side of line `BC` as the opposite vertex `A`, and negative
when `O` lies on the opposite side. -/
noncomputable def signedDistToSide (O A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ signedArea2 A B C then signedArea2 O B C / dist B C else -(signedArea2 O B C / dist B C)

/-- **Heron's formula** (squared form) for a triangle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem heron_sq (A B C : EuclideanSpace ℝ (Fin 2)) :
    16 * triangleArea A B C ^ 2 =
      (dist B C + dist C A + dist A B) * (-dist B C + dist C A + dist A B) *
        (dist B C - dist C A + dist A B) * (dist B C + dist C A - dist A B) := by
  have hK : 16 * triangleArea A B C ^ 2 = 4 * signedArea2 A B C ^ 2 := by
    unfold triangleArea
    rw [div_pow, sq_abs]
    ring
  rw [hK]
  have h := det_sq_add_law_of_cos A B C
  change 4 * signedArea2 A B C ^ 2 + (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) ^ 2 =
    4 * dist C A ^ 2 * dist A B ^ 2 at h
  linarith [show (dist B C + dist C A + dist A B) * (-dist B C + dist C A + dist A B) *
      (dist B C - dist C A + dist A B) * (dist B C + dist C A - dist A B) =
      4 * dist C A ^ 2 * dist A B ^ 2 - (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) ^ 2 by ring]

/-- **Circumradius–area formula**: `4 * R * K = a * b * c` for any non-degenerate triangle with
circumcenter `O` and circumradius `R`. -/
theorem circumradius_mul_area (O A B C : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (harea : 0 < triangleArea A B C) :
    4 * R * triangleArea A B C = dist B C * dist C A * dist A B := by
  have ha_ne : dist B C ≠ 0 := by
    intro h0
    have hBC : B = C := dist_eq_zero.mp h0
    subst hBC
    have : signedArea2 A B B = 0 := by unfold signedArea2; ring
    simp [triangleArea, this] at harea
  have ha2_pos : 0 < dist B C ^ 2 := sq_pos_of_ne_zero ha_ne
  have h1 := det_OBC_mul_det_ABC O A B C hOA hOB hOC
  have h2 := det_OBC_sq O B C hOB hOC
  have h3 := det_sq_add_law_of_cos A B C
  set D := (B 0 - O 0) * (C 1 - O 1) - (B 1 - O 1) * (C 0 - O 0)
  set S := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
  have hsq_eq : dist B C ^ 2 * (16 * R ^ 2 * S ^ 2) =
      dist B C ^ 2 * (4 * dist B C ^ 2 * dist C A ^ 2 * dist A B ^ 2) := by
    have h4 : (4 * D * S) ^ 2 = (4 * D ^ 2) * (4 * S ^ 2) := by ring
    rw [h1, h2] at h4
    have h5 : (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) ^ 2 =
        4 * dist C A ^ 2 * dist A B ^ 2 - 4 * S ^ 2 := by linarith
    have h6 : (dist B C ^ 2 * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2)) ^ 2 =
        dist B C ^ 4 * (4 * dist C A ^ 2 * dist A B ^ 2 - 4 * S ^ 2) := by
      rw [mul_pow, h5]
      ring
    linarith [h4, h6]
  have hS_sq : 4 * R ^ 2 * S ^ 2 = dist B C ^ 2 * dist C A ^ 2 * dist A B ^ 2 := by
    have := mul_left_cancel₀ (ne_of_gt ha2_pos) hsq_eq
    linarith
  have hK_sq : (4 * R * triangleArea A B C) ^ 2 = (dist B C * dist C A * dist A B) ^ 2 := by
    have hK : triangleArea A B C ^ 2 = S ^ 2 / 4 := by
      unfold triangleArea signedArea2
      rw [div_pow, sq_abs]
      ring
    nlinarith
  have hlhs : 0 ≤ 4 * R * triangleArea A B C := by positivity
  have hrhs : 0 ≤ dist B C * dist C A * dist A B := by positivity
  nlinarith [sq_nonneg (4 * R * triangleArea A B C - dist B C * dist C A * dist A B)]

/-- **Carnot's theorem (trigonometric form)**:
`cos ∠BAC + cos ∠CBA + cos ∠ACB = 1 + r / R`. -/
theorem cos_angle_sum (O A B C : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (harea : 0 < triangleArea A B C) :
    Real.cos (EuclideanGeometry.angle B A C) +
      Real.cos (EuclideanGeometry.angle C B A) +
      Real.cos (EuclideanGeometry.angle A C B) =
      1 + inradius A B C / R := by
  have h4RK := circumradius_mul_area O A B C hR hOA hOB hOC harea
  have habc_pos : 0 < dist B C * dist C A * dist A B := by nlinarith
  have ha_pos : 0 < dist B C := lt_of_le_of_ne dist_nonneg (fun h => by
    rw [← h] at habc_pos; simp at habc_pos)
  have hb_pos : 0 < dist C A := lt_of_le_of_ne dist_nonneg (fun h => by
    rw [← h] at habc_pos; simp at habc_pos)
  have hc_pos : 0 < dist A B := lt_of_le_of_ne dist_nonneg (fun h => by
    rw [← h] at habc_pos; simp at habc_pos)
  have hperim_pos : 0 < dist B C + dist C A + dist A B := by linarith
  have hA : Real.cos (EuclideanGeometry.angle B A C) =
      (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) / (2 * dist C A * dist A B) :=
    cos_angle_eq_law_of_cos A B C
  have hB : Real.cos (EuclideanGeometry.angle C B A) =
      (dist A B ^ 2 + dist B C ^ 2 - dist C A ^ 2) / (2 * dist A B * dist B C) := by
    simpa [dist_comm] using cos_angle_eq_law_of_cos B C A
  have hC : Real.cos (EuclideanGeometry.angle A C B) =
      (dist B C ^ 2 + dist C A ^ 2 - dist A B ^ 2) / (2 * dist B C * dist C A) := by
    simpa [dist_comm] using cos_angle_eq_law_of_cos C A B
  rw [hA, hB, hC, inradius]
  have hheron := heron_sq A B C
  set a := dist B C; set b := dist C A; set c := dist A B
  set K := triangleArea A B C
  have hnum : a * (b ^ 2 + c ^ 2 - a ^ 2) + b * (c ^ 2 + a ^ 2 - b ^ 2) +
      c * (a ^ 2 + b ^ 2 - c ^ 2) - 2 * a * b * c =
      (-a + b + c) * (a - b + c) * (a + b - c) := by ring
  have hmul : (a + b + c) * (a * (b ^ 2 + c ^ 2 - a ^ 2) + b * (c ^ 2 + a ^ 2 - b ^ 2) +
      c * (a ^ 2 + b ^ 2 - c ^ 2) - 2 * a * b * c) = 16 * K ^ 2 := by
    rw [hnum]
    linarith [hheron]
  have htarget :
      (a * (b ^ 2 + c ^ 2 - a ^ 2) + b * (c ^ 2 + a ^ 2 - b ^ 2) +
        c * (a ^ 2 + b ^ 2 - c ^ 2)) * (R * (a + b + c)) =
      (2 * a * b * c) * (R * (a + b + c) + 2 * K) := by
    have h1 : (a * (b ^ 2 + c ^ 2 - a ^ 2) + b * (c ^ 2 + a ^ 2 - b ^ 2) +
        c * (a ^ 2 + b ^ 2 - c ^ 2) - 2 * a * b * c) * (R * (a + b + c)) =
        16 * R * K ^ 2 := by
      calc
        _ = R * ((a + b + c) * (a * (b ^ 2 + c ^ 2 - a ^ 2) + b * (c ^ 2 + a ^ 2 - b ^ 2) +
              c * (a ^ 2 + b ^ 2 - c ^ 2) - 2 * a * b * c)) := by ring
        _ = R * (16 * K ^ 2) := by rw [hmul]
        _ = 16 * R * K ^ 2 := by ring
    have h2 : 16 * R * K ^ 2 = 4 * a * b * c * K := by
      nlinarith [h4RK]
    linarith
  field_simp
  linarith

/-- **Carnot's theorem (cosine-radius form)**:
`R * cos ∠BAC + R * cos ∠CBA + R * cos ∠ACB = R + r`. -/
theorem carnot_cos_form (O A B C : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (harea : 0 < triangleArea A B C) :
    R * Real.cos (EuclideanGeometry.angle B A C) +
      R * Real.cos (EuclideanGeometry.angle C B A) +
      R * Real.cos (EuclideanGeometry.angle A C B) =
      R + inradius A B C := by
  have h := cos_angle_sum O A B C hR hOA hOB hOC harea
  have hRne : R ≠ 0 := ne_of_gt hR
  calc
    R * Real.cos (EuclideanGeometry.angle B A C) +
        R * Real.cos (EuclideanGeometry.angle C B A) +
        R * Real.cos (EuclideanGeometry.angle A C B)
      = R * (Real.cos (EuclideanGeometry.angle B A C) +
          Real.cos (EuclideanGeometry.angle C B A) +
          Real.cos (EuclideanGeometry.angle A C B)) := by ring
    _ = R * (1 + inradius A B C / R) := by rw [h]
    _ = R + inradius A B C := by field_simp

/-- The signed perpendicular distance from the circumcenter `O` to side `BC` equals
`R * cos ∠BAC`. -/
theorem signedDistToSide_eq_mul_cos (O A B C : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (harea : 0 < triangleArea A B C) :
    signedDistToSide O A B C = R * Real.cos (EuclideanGeometry.angle B A C) := by
  have h4RK := circumradius_mul_area O A B C hR hOA hOB hOC harea
  have habc_pos : 0 < dist B C * dist C A * dist A B := by nlinarith
  have ha_pos : 0 < dist B C := lt_of_le_of_ne dist_nonneg (fun h => by
    rw [← h] at habc_pos; simp at habc_pos)
  have hb_pos : 0 < dist C A := lt_of_le_of_ne dist_nonneg (fun h => by
    rw [← h] at habc_pos; simp at habc_pos)
  have hc_pos : 0 < dist A B := lt_of_le_of_ne dist_nonneg (fun h => by
    rw [← h] at habc_pos; simp at habc_pos)
  have hdet := det_OBC_mul_det_ABC O A B C hOA hOB hOC
  change 4 * signedArea2 O B C * signedArea2 A B C =
    dist B C ^ 2 * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) at hdet
  have hcos := cos_angle_eq_law_of_cos A B C
  rw [hcos, signedDistToSide]
  have hS_ne : signedArea2 A B C ≠ 0 := by
    intro h0; simp [triangleArea, h0] at harea
  split_ifs with hS_nonneg
  · have hK : 2 * triangleArea A B C = signedArea2 A B C := by
      unfold triangleArea; rw [abs_of_nonneg hS_nonneg]; ring
    have h2RS : 2 * R * signedArea2 A B C = dist B C * dist C A * dist A B := by
      nlinarith [h4RK, hK]
    field_simp
    have hcancel : (signedArea2 O B C * (2 * dist C A * dist A B)) * (2 * signedArea2 A B C) =
        (R * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) * dist B C) *
          (2 * signedArea2 A B C) := by
      calc
        (signedArea2 O B C * (2 * dist C A * dist A B)) * (2 * signedArea2 A B C)
          = (4 * signedArea2 O B C * signedArea2 A B C) * (dist C A * dist A B) := by ring
        _ = dist B C ^ 2 * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) *
              (dist C A * dist A B) := by rw [hdet]
        _ = dist B C * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) *
              (dist B C * dist C A * dist A B) := by ring
        _ = dist B C * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) *
              (2 * R * signedArea2 A B C) := by rw [← h2RS]
        _ = _ := by ring
    have h2Sne : 2 * signedArea2 A B C ≠ 0 := mul_ne_zero two_ne_zero hS_ne
    linarith [mul_right_cancel₀ h2Sne hcancel]
  · have hS_neg : signedArea2 A B C < 0 := lt_of_not_ge hS_nonneg
    have hK : 2 * triangleArea A B C = -signedArea2 A B C := by
      unfold triangleArea; rw [abs_of_neg hS_neg]; ring
    have h2RS : 2 * R * (-signedArea2 A B C) = dist B C * dist C A * dist A B := by
      nlinarith [h4RK, hK]
    field_simp
    have hcancel : (-(signedArea2 O B C * (2 * dist C A * dist A B))) * (2 * signedArea2 A B C) =
        (R * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) * dist B C) *
          (2 * signedArea2 A B C) := by
      calc
        (-(signedArea2 O B C * (2 * dist C A * dist A B))) * (2 * signedArea2 A B C)
          = -(4 * signedArea2 O B C * signedArea2 A B C) * (dist C A * dist A B) := by ring
        _ = -(dist B C ^ 2 * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2)) *
              (dist C A * dist A B) := by rw [hdet]
        _ = -(dist B C * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) *
              (dist B C * dist C A * dist A B)) := by ring
        _ = -(dist B C * (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) *
              (2 * R * (-signedArea2 A B C))) := by rw [← h2RS]
        _ = _ := by ring
    have h2Sne : 2 * signedArea2 A B C ≠ 0 := mul_ne_zero two_ne_zero hS_ne
    linarith [mul_right_cancel₀ h2Sne hcancel]

/-- **Carnot's theorem (general signed-distance form)**:
For any non-degenerate triangle `A B C` with circumcenter `O` and circumradius `R`, the sum of
the signed perpendicular distances from `O` to the three sides equals `R + r`. -/
theorem carnot_signed (O A B C : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (harea : 0 < triangleArea A B C) :
    signedDistToSide O A B C + signedDistToSide O B C A + signedDistToSide O C A B =
      R + inradius A B C := by
  have hareaBCA : 0 < triangleArea B C A := by
    have : signedArea2 B C A = signedArea2 A B C := by unfold signedArea2; ring
    simpa [triangleArea, this] using harea
  have hareaCAB : 0 < triangleArea C A B := by
    have : signedArea2 C A B = signedArea2 A B C := by unfold signedArea2; ring
    simpa [triangleArea, this] using harea
  rw [signedDistToSide_eq_mul_cos O A B C hR hOA hOB hOC harea,
      signedDistToSide_eq_mul_cos O B C A hR hOB hOC hOA hareaBCA,
      signedDistToSide_eq_mul_cos O C A B hR hOC hOA hOB hareaCAB]
  exact carnot_cos_form O A B C hR hOA hOB hOC harea

/-- **Carnot's theorem (acute/right triangle form)**:
For any non-degenerate acute (or right) triangle `A B C` with circumcenter `O` and circumradius
`R`, the sum of the perpendicular distances from `O` to the three sides (i.e., to their midpoints)
equals `R + r`. -/
theorem carnot_acute (O A B C : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (harea : 0 < triangleArea A B C)
    (hA : dist B C ^ 2 ≤ dist C A ^ 2 + dist A B ^ 2)
    (hB : dist C A ^ 2 ≤ dist A B ^ 2 + dist B C ^ 2)
    (hC : dist A B ^ 2 ≤ dist B C ^ 2 + dist C A ^ 2) :
    dist O (midpoint ℝ B C) + dist O (midpoint ℝ C A) + dist O (midpoint ℝ A B) =
      R + inradius A B C := by
  have hdist_eq : ∀ (X Y Z : P2),
      dist O X = R → dist O Y = R → dist O Z = R →
      0 < triangleArea X Y Z →
      dist Y Z ^ 2 ≤ dist Z X ^ 2 + dist X Y ^ 2 →
      dist O (midpoint ℝ Y Z) = R * Real.cos (EuclideanGeometry.angle Y X Z) := by
    intro X Y Z hOX hOY hOZ hK hle
    have h4RK := circumradius_mul_area O X Y Z hR hOX hOY hOZ hK
    have hcos := cos_angle_eq_law_of_cos X Y Z
    have hmid := dist_midpoint_sq O Y Z hOY hOZ
    have hdet := det_sq_add_law_of_cos X Y Z
    have hcos_nonneg : 0 ≤ Real.cos (EuclideanGeometry.angle Y X Z) := by
      rw [hcos]
      exact div_nonneg (by linarith) (by positivity)
    have hsq : dist O (midpoint ℝ Y Z) ^ 2 = (R * Real.cos (EuclideanGeometry.angle Y X Z)) ^ 2 := by
      have habc_pos : 0 < dist Y Z * dist Z X * dist X Y := by nlinarith
      have hzx_pos : 0 < dist Z X := lt_of_le_of_ne dist_nonneg (fun h => by
        rw [← h] at habc_pos; simp at habc_pos)
      have hxy_pos : 0 < dist X Y := lt_of_le_of_ne dist_nonneg (fun h => by
        rw [← h] at habc_pos; simp at habc_pos)
      have hS2 : 4 * ((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) ^ 2 =
          16 * triangleArea X Y Z ^ 2 := by
        unfold triangleArea signedArea2; rw [div_pow, sq_abs]; ring
      have hcos_sq : (dist Z X ^ 2 + dist X Y ^ 2 - dist Y Z ^ 2) ^ 2 =
          4 * dist Z X ^ 2 * dist X Y ^ 2 - 16 * triangleArea X Y Z ^ 2 := by linarith [hdet, hS2]
      have h4RK_sq : 16 * R ^ 2 * triangleArea X Y Z ^ 2 =
          dist Y Z ^ 2 * dist Z X ^ 2 * dist X Y ^ 2 := by
        have := congrArg (· ^ 2) h4RK
        linarith [show (4 * R * triangleArea X Y Z) ^ 2 = 16 * R ^ 2 * triangleArea X Y Z ^ 2 by ring,
                  show (dist Y Z * dist Z X * dist X Y) ^ 2 =
                    dist Y Z ^ 2 * dist Z X ^ 2 * dist X Y ^ 2 by ring]
      rw [hcos]
      field_simp
      calc
        dist O (midpoint ℝ Y Z) ^ 2 * dist Z X ^ 2 * dist X Y ^ 2 * 2 ^ 2
          = (4 * dist O (midpoint ℝ Y Z) ^ 2) * (dist Z X ^ 2 * dist X Y ^ 2) := by ring
        _ = (4 * R ^ 2 - dist Y Z ^ 2) * (dist Z X ^ 2 * dist X Y ^ 2) := by rw [hmid]
        _ = 4 * R ^ 2 * dist Z X ^ 2 * dist X Y ^ 2 -
              dist Y Z ^ 2 * dist Z X ^ 2 * dist X Y ^ 2 := by ring
        _ = 4 * R ^ 2 * dist Z X ^ 2 * dist X Y ^ 2 - 16 * R ^ 2 * triangleArea X Y Z ^ 2 := by
              rw [h4RK_sq]
        _ = R ^ 2 * (4 * dist Z X ^ 2 * dist X Y ^ 2 - 16 * triangleArea X Y Z ^ 2) := by ring
        _ = R ^ 2 * (dist Z X ^ 2 + dist X Y ^ 2 - dist Y Z ^ 2) ^ 2 := by rw [hcos_sq]
    have h1 : 0 ≤ dist O (midpoint ℝ Y Z) := dist_nonneg
    have h2 : 0 ≤ R * Real.cos (EuclideanGeometry.angle Y X Z) := by positivity
    nlinarith [sq_nonneg (dist O (midpoint ℝ Y Z) - R * Real.cos (EuclideanGeometry.angle Y X Z))]
  have hareaBCA : 0 < triangleArea B C A := by
    have : signedArea2 B C A = signedArea2 A B C := by unfold signedArea2; ring
    simpa [triangleArea, this] using harea
  have hareaCAB : 0 < triangleArea C A B := by
    have : signedArea2 C A B = signedArea2 A B C := by unfold signedArea2; ring
    simpa [triangleArea, this] using harea
  rw [hdist_eq A B C hOA hOB hOC harea hA,
      hdist_eq B C A hOB hOC hOA hareaBCA hB,
      hdist_eq C A B hOC hOA hOB hareaCAB hC]
  exact carnot_cos_form O A B C hR hOA hOB hOC harea

end

end CarnotRadius
