module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Volume.Def

import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Incenter
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Euler's Theorem in Geometry

This file formalizes **Euler's theorem in geometry** (also known as Euler's formula for the
distance between the circumcenter and incenter of a triangle) and **Euler's inequality**.

## Main results

For any non-degenerate triangle `t : Affine.Triangle ℝ P` in a Euclidean affine space `P` with
circumcenter `O = t.circumcenter`, circumradius `R = t.circumradius`, incenter `I = t.incenter`,
and inradius `r = t.inradius`:

* `EulerGeometry.dist_circumcenter_incenter_sq`:
  `dist t.circumcenter t.incenter ^ 2 = t.circumradius * (t.circumradius - 2 * t.inradius)`.
* `EulerGeometry.two_mul_inradius_le_circumradius`: **Euler's inequality**,
  `2 * t.inradius ≤ t.circumradius`.
* `EulerGeometry.two_mul_inradius_eq_circumradius_iff`: equality `2 * t.inradius = t.circumradius`
  holds if and only if `t` is equilateral.
* `EulerGeometry.circumcenter_eq_incenter_iff`: `t.circumcenter = t.incenter` if and only if `t` is
  equilateral.

We also provide explicit versions in `EuclideanSpace ℝ (Fin 2)`:
* `EulerGeometry.euler_theorem_euclidean`:
  for any non-degenerate triangle `A B C` in `EuclideanSpace ℝ (Fin 2)` with circumcenter `O`,
  circumradius `R`, incenter `I`, and inradius `r`, `dist O I ^ 2 = R * (R - 2 * r)`.
* `EulerGeometry.euler_inequality_euclidean`: `2 * r ≤ R`.
* `EulerGeometry.euler_inequality_eq_iff_euclidean`: `2 * r = R` iff `A B C` is equilateral.
-/

public section

namespace EulerGeometry

open Affine EuclideanGeometry Real
open scoped RealInnerProductSpace

section Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private lemma faceOpposite_volume_zero (t : Triangle ℝ P) :
    (t.faceOpposite 0).volume = dist (t.points 1) (t.points 2) := by
  simp [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove]

private lemma faceOpposite_volume_one (t : Triangle ℝ P) :
    (t.faceOpposite 1).volume = dist (t.points 2) (t.points 0) := by
  simp [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove, dist_comm]

private lemma faceOpposite_volume_two (t : Triangle ℝ P) :
    (t.faceOpposite 2).volume = dist (t.points 0) (t.points 1) := by
  have h1 : Fin.succAbove (2 : Fin 3) 1 = 1 := by decide
  simp [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove, h1]

private lemma sum_faceOpposite_volume (t : Triangle ℝ P) :
    ∑ i, (t.faceOpposite i).volume =
      dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0) +
        dist (t.points 0) (t.points 1) := by
  rw [Fin.sum_univ_three, faceOpposite_volume_zero, faceOpposite_volume_one,
    faceOpposite_volume_two]

private lemma prod_dist_eq_four_mul_circumradius_mul_volume (t : Triangle ℝ P) :
    dist (t.points 1) (t.points 2) * dist (t.points 2) (t.points 0) *
      dist (t.points 0) (t.points 1) = 4 * t.circumradius * t.volume := by
  have hvol := t.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hR := t.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hsin_ne : Real.sin (∠ (t.points 0) (t.points 1) (t.points 2)) ≠ 0 := by
    intro h0
    have := t.volume_pos
    rw [hvol, h0, mul_zero] at this
    exact lt_irrefl 0 this
  have hdist : dist (t.points 0) (t.points 2) =
      2 * t.circumradius * Real.sin (∠ (t.points 0) (t.points 1) (t.points 2)) :=
    (div_eq_iff hsin_ne).mp hR
  rw [dist_comm (t.points 2) (t.points 0), hdist, hvol]
  ring

private lemma prod_dist_eq_two_mul_circumradius_mul_inradius_mul_perim (t : Triangle ℝ P) :
    dist (t.points 1) (t.points 2) * dist (t.points 2) (t.points 0) *
      dist (t.points 0) (t.points 1) =
      2 * t.circumradius * t.inradius *
        (dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0) +
          dist (t.points 0) (t.points 1)) := by
  have hvol := t.volume_eq_inradius_mul
  rw [sum_faceOpposite_volume] at hvol
  rw [prod_dist_eq_four_mul_circumradius_mul_volume, hvol]
  norm_num
  ring

private lemma inner_vsub_circumcenter (t : Triangle ℝ P) (i j : Fin 3) :
    ⟪t.points i -ᵥ t.circumcenter, t.points j -ᵥ t.circumcenter⟫ =
      t.circumradius ^ 2 - dist (t.points i) (t.points j) ^ 2 / 2 := by
  have h := norm_sub_sq_real (t.points i -ᵥ t.circumcenter) (t.points j -ᵥ t.circumcenter)
  rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
    ← dist_eq_norm_vsub, t.dist_circumcenter_eq_circumradius i,
    t.dist_circumcenter_eq_circumradius j] at h
  linarith

private lemma perim_pos (t : Triangle ℝ P) :
    0 < dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0) +
      dist (t.points 0) (t.points 1) := by
  have h01 : 0 < dist (t.points 0) (t.points 1) :=
    dist_pos.mpr (t.independent.injective.ne (by decide))
  have h12 : 0 ≤ dist (t.points 1) (t.points 2) := dist_nonneg
  have h20 : 0 ≤ dist (t.points 2) (t.points 0) := dist_nonneg
  linarith

private lemma sum_excenterWeights_empty (t : Triangle ℝ P) :
    ∑ i, t.excenterWeights ∅ i = 1 := by
  simp_rw [t.excenterWeights_eq_excenterWeightsFace_div, Simplex.excenterWeightsFace_empty,
    ← Finset.sum_div]
  rw [sum_faceOpposite_volume]
  exact div_self (perim_pos t).ne'

private lemma incenter_vsub_circumcenter (t : Triangle ℝ P) :
    t.incenter -ᵥ t.circumcenter =
      (dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0) +
        dist (t.points 0) (t.points 1))⁻¹ •
        (dist (t.points 1) (t.points 2) • (t.points 0 -ᵥ t.circumcenter) +
         dist (t.points 2) (t.points 0) • (t.points 1 -ᵥ t.circumcenter) +
         dist (t.points 0) (t.points 1) • (t.points 2 -ᵥ t.circumcenter)) := by
  rw [t.incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      (sum_excenterWeights_empty t) t.circumcenter,
    vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp_rw [t.excenterWeights_eq_excenterWeightsFace_div, Simplex.excenterWeightsFace_empty,
    sum_faceOpposite_volume, faceOpposite_volume_zero, faceOpposite_volume_one,
    faceOpposite_volume_two, div_eq_inv_mul, mul_smul, ← smul_add]

/-- **Euler's theorem in geometry**: for any non-degenerate triangle `t` in a Euclidean affine
space, the squared distance between its circumcenter and incenter satisfies
`dist t.circumcenter t.incenter ^ 2 = t.circumradius * (t.circumradius - 2 * t.inradius)`. -/
theorem dist_circumcenter_incenter_sq (t : Triangle ℝ P) :
    dist t.circumcenter t.incenter ^ 2 =
      t.circumradius * (t.circumradius - 2 * t.inradius) := by
  set a := dist (t.points 1) (t.points 2)
  set b := dist (t.points 2) (t.points 0)
  set c := dist (t.points 0) (t.points 1)
  set R := t.circumradius
  set r := t.inradius
  set O := t.circumcenter
  set p := a + b + c
  have hp : 0 < p := perim_pos t
  have hp_ne : p ≠ 0 := hp.ne'
  set u0 : V := t.points 0 -ᵥ O
  set u1 : V := t.points 1 -ᵥ O
  set u2 : V := t.points 2 -ᵥ O
  have h00 : ⟪u0, u0⟫ = R ^ 2 := by
    simpa [u0, R] using inner_vsub_circumcenter t 0 0
  have h11 : ⟪u1, u1⟫ = R ^ 2 := by
    simpa [u1, R] using inner_vsub_circumcenter t 1 1
  have h22 : ⟪u2, u2⟫ = R ^ 2 := by
    simpa [u2, R] using inner_vsub_circumcenter t 2 2
  have h01 : ⟪u0, u1⟫ = R ^ 2 - c ^ 2 / 2 := by
    simpa [u0, u1, R, c] using inner_vsub_circumcenter t 0 1
  have h12 : ⟪u1, u2⟫ = R ^ 2 - a ^ 2 / 2 := by
    simpa [u1, u2, R, a] using inner_vsub_circumcenter t 1 2
  have h02 : ⟪u0, u2⟫ = R ^ 2 - b ^ 2 / 2 := by
    simpa [u0, u2, R, b, dist_comm] using inner_vsub_circumcenter t 0 2
  have hnorm_sq : ‖a • u0 + b • u1 + c • u2‖ ^ 2 = p ^ 2 * R ^ 2 - a * b * c * p := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial]
    rw [real_inner_comm u0 u1, real_inner_comm u0 u2, real_inner_comm u1 u2,
      h00, h11, h22, h01, h12, h02]
    ring
  have hIO := incenter_vsub_circumcenter t
  have hdist : dist O t.incenter ^ 2 = ‖t.incenter -ᵥ O‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm_vsub]
  rw [hdist, hIO, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, mul_pow, hnorm_sq]
  have habc : a * b * c = 2 * R * r * p :=
    prod_dist_eq_two_mul_circumradius_mul_inradius_mul_perim t
  rw [habc]
  field_simp [hp_ne]

/-- **Euler's inequality**: in any non-degenerate triangle `t`, the circumradius is at least twice
the inradius, `2 * t.inradius ≤ t.circumradius`. -/
theorem two_mul_inradius_le_circumradius (t : Triangle ℝ P) :
    2 * t.inradius ≤ t.circumradius := by
  have h := dist_circumcenter_incenter_sq t
  have hnonneg : 0 ≤ t.circumradius * (t.circumradius - 2 * t.inradius) := by
    rw [← h]
    positivity
  have hR : 0 < t.circumradius := t.circumradius_pos
  nlinarith

/-- **Equality in Euler's inequality**: `2 * t.inradius = t.circumradius` if and only if the
triangle `t` is equilateral. -/
theorem two_mul_inradius_eq_circumradius_iff (t : Triangle ℝ P) :
    2 * t.inradius = t.circumradius ↔
      dist (t.points 1) (t.points 2) = dist (t.points 2) (t.points 0) ∧
      dist (t.points 2) (t.points 0) = dist (t.points 0) (t.points 1) := by
  set a := dist (t.points 1) (t.points 2)
  set b := dist (t.points 2) (t.points 0)
  set c := dist (t.points 0) (t.points 1)
  set R := t.circumradius
  set r := t.inradius
  set s := (a + b + c) / 2
  have hp : 0 < a + b + c := perim_pos t
  have hs : 0 < s := by positivity
  have hvol_pos : 0 < t.volume := t.volume_pos
  have hvol_r : t.volume = r * s := by
    have h := t.volume_eq_inradius_mul
    rw [sum_faceOpposite_volume] at h
    change t.volume = (2 : ℝ)⁻¹ * r * (a + b + c) at h
    rw [h]
    dsimp only [s]
    ring
  have habc : a * b * c = 4 * R * t.volume :=
    prod_dist_eq_four_mul_circumradius_mul_volume t
  have hheron : t.volume ^ 2 = s * (s - a) * (s - b) * (s - c) := by
    have h := t.volume_sq_eq_mul_sub_mul_sub_mul_sub (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
    have hcomm : dist (t.points 0) (t.points 2) = b := dist_comm _ _
    simp only [hcomm] at h
    convert h using 1
    ring
  set x := s - a
  set y := s - b
  set z := s - c
  have hxy : 0 < x + y := by
    have : x + y = c := by ring
    rw [this]
    exact dist_pos.mpr (t.independent.injective.ne (by decide))
  have hyz : 0 < y + z := by
    have : y + z = a := by ring
    rw [this]
    exact dist_pos.mpr (t.independent.injective.ne (by decide))
  have hzx : 0 < z + x := by
    have : z + x = b := by ring
    rw [this]
    exact dist_pos.mpr (t.independent.injective.ne (by decide))
  have hxyz_pos : 0 < x * y * z := by
    have hprod : 0 < s * (x * y * z) := by
      have : s * (x * y * z) = t.volume ^ 2 := by
        rw [hheron]
        ring
      rw [this]
      positivity
    exact pos_of_mul_pos_right hprod hs.le
  have hx : 0 < x := by
    by_contra hle
    push Not at hle
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hneg : x * y * z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hy.le) hz.le
    linarith
  have hy : 0 < y := by
    by_contra hle
    push Not at hle
    have hz : 0 < z := by linarith
    have hneg : x * y * z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx.le hle) hz.le
    linarith
  have hz : 0 < z := by
    by_contra hle
    push Not at hle
    have hneg : x * y * z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx.le hy.le) hle
    linarith
  have hkey : 4 * t.volume * (R - 2 * r) =
      x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by
    have h1 : 4 * R * t.volume = (y + z) * (z + x) * (x + y) := by
      rw [← habc]
      have ha : a = y + z := by ring
      have hb : b = z + x := by ring
      have hc : c = x + y := by ring
      rw [ha, hb, hc]
    have h2 : 8 * r * t.volume = 8 * x * y * z := by
      have : s * (8 * r * t.volume) = s * (8 * x * y * z) := by
        calc s * (8 * r * t.volume)
            = 8 * (r * s) * t.volume := by ring
          _ = 8 * t.volume ^ 2 := by rw [← hvol_r]; ring
          _ = 8 * (s * x * y * z) := by rw [hheron]
          _ = s * (8 * x * y * z) := by ring
      exact mul_left_cancel₀ hs.ne' this
    linarith [h1, h2]
  constructor
  · intro heq
    have hzero : x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 = 0 := by
      rw [← hkey, heq, sub_self, mul_zero]
    have h1 : x * (y - z) ^ 2 ≥ 0 := by positivity
    have h2 : y * (z - x) ^ 2 ≥ 0 := by positivity
    have h3 : z * (x - y) ^ 2 ≥ 0 := by positivity
    have hyz_sq : (y - z) ^ 2 = 0 := by nlinarith
    have hzx_sq : (z - x) ^ 2 = 0 := by nlinarith
    have hyz_eq : y = z := sub_eq_zero.mp (sq_eq_zero_iff.mp hyz_sq)
    have hzx_eq : z = x := sub_eq_zero.mp (sq_eq_zero_iff.mp hzx_sq)
    constructor <;> linarith
  · rintro ⟨hab, hbc⟩
    have hxy_eq : x = y := by linarith
    have hyz_eq : y = z := by linarith
    have hzero : 4 * t.volume * (R - 2 * r) = 0 := by
      rw [hkey, hxy_eq, hyz_eq]
      ring
    have h4vol : 4 * t.volume ≠ 0 := by positivity
    have : R - 2 * r = 0 := (mul_eq_zero.mp hzero).resolve_left h4vol
    linarith

/-- The circumcenter and incenter of a triangle coincide if and only if the triangle is
equilateral. -/
theorem circumcenter_eq_incenter_iff (t : Triangle ℝ P) :
    t.circumcenter = t.incenter ↔
      dist (t.points 1) (t.points 2) = dist (t.points 2) (t.points 0) ∧
      dist (t.points 2) (t.points 0) = dist (t.points 0) (t.points 1) := by
  rw [← two_mul_inradius_eq_circumradius_iff]
  have h := dist_circumcenter_incenter_sq t
  have hR : t.circumradius ≠ 0 := t.circumradius_pos.ne'
  constructor
  · intro heq
    rw [heq, dist_self, zero_pow two_ne_zero] at h
    have : t.circumradius - 2 * t.inradius = 0 := (mul_eq_zero.mp h.symm).resolve_left hR
    linarith
  · intro heq
    rw [heq, sub_self, mul_zero] at h
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp h)

end Triangle

section EuclideanPlane

private lemma affineIndependent_of_heron_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C : E)
    (hK : 0 < √(((dist B C + dist C A + dist A B) / 2) *
      ((dist B C + dist C A + dist A B) / 2 - dist B C) *
      ((dist B C + dist C A + dist A B) / 2 - dist C A) *
      ((dist B C + dist C A + dist A B) / 2 - dist A B))) :
    AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  have hsin_eq : 2⁻¹ * dist A B * dist B C * Real.sin (∠ A B C) =
      √(((dist B C + dist C A + dist A B) / 2) *
        ((dist B C + dist C A + dist A B) / 2 - dist B C) *
        ((dist B C + dist C A + dist A B) / 2 - dist C A) *
        ((dist B C + dist C A + dist A B) / 2 - dist A B)) := by
    have h := mul_sin_eq_sqrt_mul_sub_mul_sub_mul_sub A B C
    rw [h]
    congr 1
    rw [dist_comm A C]
    ring
  have hzero : 2⁻¹ * dist A B * dist B C * Real.sin (∠ A B C) = 0 := by
    rcases collinear_iff_eq_or_eq_or_sin_eq_zero.mp hcol with hAB | hCB | hsin
    · simp [hAB]
    · simp [hCB]
    · simp [hsin]
  linarith

private lemma affineSpan_triangle_eq_top
    (t : Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    affineSpan ℝ (Set.range t.points) = ⊤ := by
  have hne : (affineSpan ℝ (Set.range t.points) : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨t.points 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hne, direction_affineSpan]
  apply Submodule.eq_top_of_finrank_eq
  rw [t.independent.finrank_vectorSpan (Fintype.card_fin 3),
    finrank_euclideanSpace_fin]

private lemma triangle_params_euclidean
    (A B C O : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < √(((dist B C + dist C A + dist A B) / 2) *
      ((dist B C + dist C A + dist A B) / 2 - dist B C) *
      ((dist B C + dist C A + dist A B) / 2 - dist C A) *
      ((dist B C + dist C A + dist A B) / 2 - dist A B))) :
    let t : Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨![A, B, C], affineIndependent_of_heron_pos A B C hK⟩
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let s := (a + b + c) / 2
    let K := √(s * (s - a) * (s - b) * (s - c))
    O = t.circumcenter ∧ R = t.circumradius ∧ K / s = t.inradius ∧
      (a + b + c)⁻¹ • (a • A + b • B + c • C) = t.incenter := by
  intro t a b c s K
  have hO_mem : O ∈ affineSpan ℝ (Set.range t.points) := by
    rw [affineSpan_triangle_eq_top t]
    trivial
  have hdist_O : ∀ i : Fin 3, dist (t.points i) O = R := by
    intro i
    fin_cases i
    · simpa [t, dist_comm] using hOA
    · simpa [t, dist_comm] using hOB
    · simpa [t, dist_comm] using hOC
  have hO_eq : O = t.circumcenter := t.eq_circumcenter_of_dist_eq hO_mem hdist_O
  have hR_eq : R = t.circumradius := t.eq_circumradius_of_dist_eq hO_mem hdist_O
  have ht0 : t.points 0 = A := rfl
  have ht1 : t.points 1 = B := rfl
  have ht2 : t.points 2 = C := rfl
  have hK_eq : K = t.volume := by
    have h := t.volume_eq_sqrt_mul_sub_mul_sub_mul_sub (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
    rw [ht0, ht1, ht2] at h
    rw [h]
    dsimp only [K, s, a, b, c]
    congr 1
    rw [dist_comm A C]
    ring
  have hp_pos : 0 < a + b + c := by
    have h := perim_pos t
    rwa [ht0, ht1, ht2] at h
  have hs_pos : 0 < s := by positivity
  have hr_eq : K / s = t.inradius := by
    have hvol := t.volume_eq_inradius_mul
    rw [sum_faceOpposite_volume, ht0, ht1, ht2, ← hK_eq] at hvol
    have hKs : K = t.inradius * s := by
      change K = (2 : ℝ)⁻¹ * t.inradius * (a + b + c) at hvol
      rw [hvol]
      dsimp only [s]
      ring
    exact (div_eq_iff hs_pos.ne').mpr hKs
  have hI_eq : (a + b + c)⁻¹ • (a • A + b • B + c • C) = t.incenter := by
    have hIO := incenter_vsub_circumcenter t
    rw [ht0, ht1, ht2, ← hO_eq, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub] at hIO
    have hsum : (a + b + c)⁻¹ • (a • (A - O) + b • (B - O) + c • (C - O)) =
        (a + b + c)⁻¹ • (a • A + b • B + c • C) - O := by
      have hscale : (a + b + c)⁻¹ • (a • O + b • O + c • O) = O := by
        rw [← add_smul, ← add_smul, smul_smul, inv_mul_cancel₀ hp_pos.ne', one_smul]
      conv_rhs => rw [← hscale]
      simp only [smul_sub, smul_add]
      abel
    rw [hsum] at hIO
    exact (sub_left_inj.mp hIO).symm
  exact ⟨hO_eq, hR_eq, hr_eq, hI_eq⟩

/-- **Euler's theorem in geometry (coordinate form in `ℝ²`)**:
for any non-degenerate triangle `A B C` in `EuclideanSpace ℝ (Fin 2)` with side lengths
`a = dist B C`, `b = dist C A`, `c = dist A B`, semiperimeter `s = (a + b + c) / 2`,
area `K = √(s * (s - a) * (s - b) * (s - c)) > 0`, circumcenter `O` and circumradius `R`,
incenter `I = (a + b + c)⁻¹ • (a • A + b • B + c • C)`, and inradius `r = K / s`,
we have `dist O I ^ 2 = R * (R - 2 * r)`. -/
theorem euler_theorem_euclidean
    (A B C O : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < √(((dist B C + dist C A + dist A B) / 2) *
      ((dist B C + dist C A + dist A B) / 2 - dist B C) *
      ((dist B C + dist C A + dist A B) / 2 - dist C A) *
      ((dist B C + dist C A + dist A B) / 2 - dist A B))) :
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let s := (a + b + c) / 2
    let K := √(s * (s - a) * (s - b) * (s - c))
    let I := (a + b + c)⁻¹ • (a • A + b • B + c • C)
    let r := K / s
    dist O I ^ 2 = R * (R - 2 * r) := by
  obtain ⟨hO, hR, hr, hI⟩ := triangle_params_euclidean A B C O R hOA hOB hOC hK
  dsimp only
  rw [hO, hR, hr, hI]
  exact dist_circumcenter_incenter_sq ⟨![A, B, C], affineIndependent_of_heron_pos A B C hK⟩

/-- **Euler's inequality (coordinate form in `ℝ²`)**:
for any non-degenerate triangle `A B C` in `EuclideanSpace ℝ (Fin 2)` with circumradius `R` and
inradius `r = K / s`, we have `2 * r ≤ R`. -/
theorem euler_inequality_euclidean
    (A B C O : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < √(((dist B C + dist C A + dist A B) / 2) *
      ((dist B C + dist C A + dist A B) / 2 - dist B C) *
      ((dist B C + dist C A + dist A B) / 2 - dist C A) *
      ((dist B C + dist C A + dist A B) / 2 - dist A B))) :
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let s := (a + b + c) / 2
    let K := √(s * (s - a) * (s - b) * (s - c))
    let r := K / s
    2 * r ≤ R := by
  obtain ⟨_, hR, hr, _⟩ := triangle_params_euclidean A B C O R hOA hOB hOC hK
  dsimp only
  rw [hR, hr]
  exact two_mul_inradius_le_circumradius ⟨![A, B, C], affineIndependent_of_heron_pos A B C hK⟩

/-- **Equality in Euler's inequality (coordinate form in `ℝ²`)**:
`2 * r = R` if and only if the triangle `A B C` is equilateral
(`dist B C = dist C A ∧ dist C A = dist A B`). -/
theorem euler_inequality_eq_iff_euclidean
    (A B C O : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < √(((dist B C + dist C A + dist A B) / 2) *
      ((dist B C + dist C A + dist A B) / 2 - dist B C) *
      ((dist B C + dist C A + dist A B) / 2 - dist C A) *
      ((dist B C + dist C A + dist A B) / 2 - dist A B))) :
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let s := (a + b + c) / 2
    let K := √(s * (s - a) * (s - b) * (s - c))
    let r := K / s
    2 * r = R ↔ a = b ∧ b = c := by
  obtain ⟨_, hR, hr, _⟩ := triangle_params_euclidean A B C O R hOA hOB hOC hK
  dsimp only
  rw [hR, hr]
  exact two_mul_inradius_eq_circumradius_iff ⟨![A, B, C], affineIndependent_of_heron_pos A B C hK⟩

end EuclideanPlane

end EulerGeometry

end
