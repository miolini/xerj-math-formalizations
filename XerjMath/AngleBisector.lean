module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angle bisector theorem

This file proves the internal angle bisector theorem (`Q925854` in the Xerj Math observatory /
Mathlib 1000+ list) and its converse in an arbitrary real Euclidean affine space:

* `EuclideanGeometry.angle_eq_iff_dist_mul_eq_of_sbtw`: for non-collinear points `A, B, C` and a
  point `D` strictly between `B` and `C` (`Sbtw ℝ B D C`),
  `∠ B A D = ∠ D A C ↔ dist A B * dist C D = dist A C * dist B D`.
* `EuclideanGeometry.dist_mul_eq_of_angle_eq`: forward direction (angle bisector theorem).
* `EuclideanGeometry.dist_div_eq_of_angle_eq`: ratio form
  `dist A B / dist A C = dist B D / dist C D`.
* `EuclideanGeometry.angle_eq_of_dist_mul_eq`: converse of the angle bisector theorem.
* `EuclideanGeometry.angle_eq_iff_dist_mul_eq_of_mem_openSegment`: version for a real inner
  product space `V` using `D ∈ openSegment ℝ B C`.
-/

open scoped EuclideanGeometry RealInnerProductSpace

namespace AngleBisector

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private lemma lineMap_vsub_eq {A B C : P} {t : ℝ} :
    AffineMap.lineMap B C t -ᵥ A = (1 - t) • (B -ᵥ A) + t • (C -ᵥ A) := by
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A,
    smul_sub, sub_smul, one_smul]
  abel

private lemma dist_left_lineMap {B C : P} {t : ℝ} (ht0 : 0 ≤ t) :
    dist B (AffineMap.lineMap B C t) = t * dist B C := by
  rw [dist_comm B (AffineMap.lineMap B C t), dist_eq_norm_vsub V,
    AffineMap.lineMap_vsub_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
    ← dist_eq_norm_vsub V, dist_comm]

private lemma dist_right_lineMap {B C : P} {t : ℝ} (ht1 : t ≤ 1) :
    dist C (AffineMap.lineMap B C t) = (1 - t) * dist B C := by
  rw [dist_comm C (AffineMap.lineMap B C t), dist_eq_norm_vsub V,
    AffineMap.lineMap_vsub_right, norm_smul, Real.norm_eq_abs,
    show ‖B -ᵥ C‖ = dist B C from (dist_eq_norm_vsub V B C).symm]
  have hnonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rw [abs_of_nonneg hnonneg]

private lemma inner_factorization (u v : V) (t : ℝ) :
    let w : V := (1 - t) • u + t • v
    ⟪u, w⟫ * ‖v‖ - ⟪w, v⟫ * ‖u‖ =
      ((1 - t) * ‖u‖ - t * ‖v‖) * (‖u‖ * ‖v‖ - ⟪u, v⟫) := by
  intro w
  dsimp only [w]
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    inner_add_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]
  ring

private lemma inner_lt_norm_mul_of_not_collinear {A B C : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P)) :
    ⟪B -ᵥ A, C -ᵥ A⟫ < ‖B -ᵥ A‖ * ‖C -ᵥ A‖ := by
  have hAB : B ≠ A := by
    rintro rfl
    apply hnc
    simpa [Set.pair_comm] using collinear_pair ℝ B C
  have hAC : C ≠ A := by
    rintro rfl
    apply hnc
    have hset : ({C, B, C} : Set P) = {C, B} := by
      ext x; simp [or_comm]
    rw [hset]
    exact collinear_pair ℝ C B
  have hu_pos : 0 < ‖B -ᵥ A‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAB)
  have hle : ⟪B -ᵥ A, C -ᵥ A⟫ ≤ ‖B -ᵥ A‖ * ‖C -ᵥ A‖ := real_inner_le_norm _ _
  refine lt_of_le_of_ne hle fun heq => hnc ?_
  set u : V := B -ᵥ A
  set v : V := C -ᵥ A
  have hsq : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    rw [heq]
    ring
  have hzero : ‖v‖ • u - ‖u‖ • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hsmul : v = (‖v‖ / ‖u‖) • u := by
    have h1 : ‖u‖ • v = ‖v‖ • u := (sub_eq_zero.mp hzero).symm
    have h2 := congrArg ((‖u‖)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hu_pos), one_smul, smul_smul,
      inv_mul_eq_div] at h2
    exact h2
  refine (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set P))).mpr ?_
  refine ⟨u, fun x hx => ?_⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [u]⟩
  · exact ⟨‖v‖ / ‖u‖, by rw [← hsmul, vsub_vadd]⟩

private lemma not_collinear_ne {A B C : P} (hnc : ¬ Collinear ℝ ({A, B, C} : Set P)) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    apply hnc
    have hset : ({A, A, C} : Set P) = {A, C} := by ext x; simp
    rw [hset]
    exact collinear_pair ℝ A C
  · rintro rfl
    apply hnc
    have hset : ({A, B, A} : Set P) = {A, B} := by ext x; simp [or_comm]
    rw [hset]
    exact collinear_pair ℝ A B
  · rintro rfl
    apply hnc
    have hset : ({A, B, B} : Set P) = {A, B} := by ext x; simp
    rw [hset]
    exact collinear_pair ℝ A B

private lemma ne_of_sbtw_of_not_collinear {A B C D : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C) :
    A ≠ D := by
  rintro rfl
  apply hnc
  obtain ⟨t, _, ht⟩ := hD.mem_image_Ioo
  refine (collinear_iff_of_mem (by simp : B ∈ ({A, B, C} : Set P))).mpr ?_
  refine ⟨C -ᵥ B, fun x hx => ?_⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

end AngleBisector

public section

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- **Angle bisector theorem (if and only if)**: for non-collinear points `A, B, C` and a point
`D` strictly between `B` and `C` (`Sbtw ℝ B D C`), `AD` bisects `∠ B A C` if and only if
`dist A B * dist C D = dist A C * dist B D`. -/
theorem angle_eq_iff_dist_mul_eq_of_sbtw {A B C D : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C) :
    ∠ B A D = ∠ D A C ↔ dist A B * dist C D = dist A C * dist B D := by
  obtain ⟨hAB, hAC, hBC⟩ := AngleBisector.not_collinear_ne hnc
  have hAD : A ≠ D := AngleBisector.ne_of_sbtw_of_not_collinear hnc hD
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hD.mem_image_Ioo
  set u : V := B -ᵥ A
  set v : V := C -ᵥ A
  set w : V := AffineMap.lineMap B C t -ᵥ A
  have hw : w = (1 - t) • u + t • v := AngleBisector.lineMap_vsub_eq
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAB.symm)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAC.symm)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAD.symm)
  have hBC_pos : 0 < dist B C := dist_pos.mpr hBC
  have hcos_iff : ∠ B A (AffineMap.lineMap B C t) = ∠ (AffineMap.lineMap B C t) A C ↔
      Real.cos (∠ B A (AffineMap.lineMap B C t)) =
        Real.cos (∠ (AffineMap.lineMap B C t) A C) := by
    constructor
    · exact congrArg Real.cos
    · intro hcos
      exact Real.injOn_cos
        ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
        ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ hcos
  rw [hcos_iff, angle, angle, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
  have hdiv_iff :
      ⟪u, w⟫ / (‖u‖ * ‖w‖) = ⟪w, v⟫ / (‖w‖ * ‖v‖) ↔ ⟪u, w⟫ * ‖v‖ - ⟪w, v⟫ * ‖u‖ = 0 := by
    have h1 : ‖u‖ * ‖w‖ ≠ 0 := ne_of_gt (mul_pos hu_pos hw_pos)
    have h2 : ‖w‖ * ‖v‖ ≠ 0 := ne_of_gt (mul_pos hw_pos hv_pos)
    rw [div_eq_div_iff h1 h2, ← sub_eq_zero]
    have hfac : ⟪u, w⟫ * (‖w‖ * ‖v‖) - ⟪w, v⟫ * (‖u‖ * ‖w‖) =
        ‖w‖ * (⟪u, w⟫ * ‖v‖ - ⟪w, v⟫ * ‖u‖) := by ring
    rw [hfac, mul_eq_zero, or_iff_right (ne_of_gt hw_pos)]
  rw [hdiv_iff, hw, AngleBisector.inner_factorization u v t, mul_eq_zero]
  have hinner_ne : ‖u‖ * ‖v‖ - ⟪u, v⟫ ≠ 0 :=
    ne_of_gt (sub_pos.mpr (AngleBisector.inner_lt_norm_mul_of_not_collinear hnc))
  rw [or_iff_left hinner_ne, sub_eq_zero]
  have hu_dist : ‖u‖ = dist A B := by rw [dist_comm, dist_eq_norm_vsub V]
  have hv_dist : ‖v‖ = dist A C := by rw [dist_comm, dist_eq_norm_vsub V]
  rw [hu_dist, hv_dist,
    AngleBisector.dist_left_lineMap (le_of_lt ht0),
    AngleBisector.dist_right_lineMap (le_of_lt ht1)]
  constructor
  · intro h
    calc
      dist A B * ((1 - t) * dist B C) = ((1 - t) * dist A B) * dist B C := by ring
      _ = (t * dist A C) * dist B C := by rw [h]
      _ = dist A C * (t * dist B C) := by ring
  · intro h
    have hmul : ((1 - t) * dist A B) * dist B C = (t * dist A C) * dist B C := by linarith
    exact mul_right_cancel₀ (ne_of_gt hBC_pos) hmul

/-- **Angle bisector theorem**: if `A, B, C` are non-collinear, `Sbtw ℝ B D C`, and
`∠ B A D = ∠ D A C`, then `dist A B * dist C D = dist A C * dist B D`. -/
theorem dist_mul_eq_of_angle_eq {A B C D : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C)
    (hang : ∠ B A D = ∠ D A C) :
    dist A B * dist C D = dist A C * dist B D :=
  (angle_eq_iff_dist_mul_eq_of_sbtw hnc hD).mp hang

/-- **Angle bisector theorem (ratio form)**: if `A, B, C` are non-collinear,
`Sbtw ℝ B D C`, and `∠ B A D = ∠ D A C`, then `dist A B / dist A C = dist B D / dist C D`. -/
theorem dist_div_eq_of_angle_eq {A B C D : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C)
    (hang : ∠ B A D = ∠ D A C) :
    dist A B / dist A C = dist B D / dist C D := by
  obtain ⟨_, hAC, _⟩ := AngleBisector.not_collinear_ne hnc
  have hmul := dist_mul_eq_of_angle_eq hnc hD hang
  have hAC_ne : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have hCD_ne : dist C D ≠ 0 := dist_ne_zero.mpr hD.right_ne
  rw [div_eq_div_iff hAC_ne hCD_ne]
  linarith

/-- **Converse of the angle bisector theorem**: if `A, B, C` are non-collinear,
`Sbtw ℝ B D C`, and `dist A B * dist C D = dist A C * dist B D`, then `∠ B A D = ∠ D A C`. -/
theorem angle_eq_of_dist_mul_eq {A B C D : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C)
    (hmul : dist A B * dist C D = dist A C * dist B D) :
    ∠ B A D = ∠ D A C :=
  (angle_eq_iff_dist_mul_eq_of_sbtw hnc hD).mpr hmul

/-- **Angle bisector theorem (`openSegment` form)**: in a real inner product space `V`, for
non-collinear points `A, B, C` and `D ∈ openSegment ℝ B C`,
`∠ B A D = ∠ D A C ↔ dist A B * dist C D = dist A C * dist B D`. -/
theorem angle_eq_iff_dist_mul_eq_of_mem_openSegment {A B C D : V}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set V)) (hD : D ∈ openSegment ℝ B C) :
    ∠ B A D = ∠ D A C ↔ dist A B * dist C D = dist A C * dist B D := by
  obtain ⟨_, _, hBC⟩ := AngleBisector.not_collinear_ne hnc
  have hsbtw : Sbtw ℝ B D C :=
    sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨(openSegment_eq_image_lineMap ℝ B C) ▸ hD, hBC⟩
  exact angle_eq_iff_dist_mul_eq_of_sbtw hnc hsbtw

end EuclideanGeometry

end
