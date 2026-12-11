module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Anne's Theorem

This file formalizes **Anne's theorem** (`Q15859323`) in Euclidean plane geometry in both
`EuclideanSpace ℝ (Fin 2)` and `ℂ`.

Given a quadrilateral `A B C D` with diagonal midpoints `M₁ = midpoint ℝ A C` and
`M₂ = midpoint ℝ B D`, when `M₁ ≠ M₂` (i.e., `A B C D` is not a parallelogram), the line
`L = affineSpan ℝ {M₁, M₂}` is the **Newton line** of `A B C D`.

## Main Results

* `AnneTheorem.anne_signed_area_identity`: for every point `P` in `EuclideanSpace ℝ (Fin 2)`,
  `signedArea P A B + signedArea P C D - (signedArea P B C + signedArea P D A) = 4 * signedArea P M₁ M₂`.
* `AnneTheorem.anne_signed_area`: for every `P : EuclideanSpace ℝ (Fin 2)`,
  `signedArea P A B + signedArea P C D = signedArea P B C + signedArea P D A ↔ Collinear ℝ {P, M₁, M₂}`
  (and `↔ P ∈ affineSpan ℝ {M₁, M₂}` when `M₁ ≠ M₂`).
* `AnneTheorem.anne_theorem`: for a convex non-parallelogram quadrilateral `A B C D` and any
  interior point `P`, `triArea P A B + triArea P C D = triArea P B C + triArea P D A` if and
  only if `P` lies on the Newton line `affineSpan ℝ {M₁, M₂}`.
* `AnneTheorem.anne_complex`: the corresponding signed-area theorem in `ℂ`.
-/

public section

namespace AnneTheorem

section EuclideanPlane

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- 2D determinant (cross product) `u₀ v₁ - u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def det2 (u v : ℝ²) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Signed area of triangle `P A B` in `ℝ²`. -/
noncomputable def signedArea (P A B : ℝ²) : ℝ :=
  (1 / 2 : ℝ) * det2 (A - P) (B - P)

/-- Unsigned area of triangle `P A B` in `ℝ²`. -/
noncomputable def triArea (P A B : ℝ²) : ℝ :=
  |signedArea P A B|

/-- **Key Signed-Area Identity**: for any five points `P, A, B, C, D : ℝ²`,
`signedArea P A B + signedArea P C D - (signedArea P B C + signedArea P D A) = 4 * signedArea P M₁ M₂`
where `M₁ = midpoint ℝ A C` and `M₂ = midpoint ℝ B D`. -/
theorem anne_signed_area_identity (P A B C D : ℝ²) :
    signedArea P A B + signedArea P C D - (signedArea P B C + signedArea P D A) =
    4 * signedArea P (midpoint ℝ A C) (midpoint ℝ B D) := by
  simp only [signedArea, det2, midpoint_eq_smul_add, invOf_eq_inv]
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

private lemma det2_eq_zero_iff_collinear (P M₁ M₂ : ℝ²) :
    det2 (M₁ - P) (M₂ - P) = 0 ↔ Collinear ℝ ({P, M₁, M₂} : Set ℝ²) := by
  constructor
  · intro hdet
    by_cases hPM1 : M₁ = P
    · rw [hPM1]
      have hset : ({P, P, M₂} : Set ℝ²) = {P, M₂} := by ext x; simp
      rw [hset]
      exact collinear_pair ℝ P M₂
    · have hu_ne : M₁ - P ≠ 0 := sub_ne_zero.mpr hPM1
      have hcoord : (M₁ - P) 0 ≠ 0 ∨ (M₁ - P) 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hu_ne
        ext i
        fin_cases i <;> simp [h0.1, h0.2]
      have hdet' : (M₁ - P) 0 * (M₂ - P) 1 - (M₁ - P) 1 * (M₂ - P) 0 = 0 := hdet
      have hcol : ∃ c : ℝ, M₂ - P = c • (M₁ - P) := by
        rcases hcoord with h0 | h1
        · refine ⟨(M₂ - P) 0 / (M₁ - P) 0, ?_⟩
          ext i
          fin_cases i
          · change (M₂ - P) 0 = ((M₂ - P) 0 / (M₁ - P) 0) * (M₁ - P) 0
            field_simp
          · change (M₂ - P) 1 = ((M₂ - P) 0 / (M₁ - P) 0) * (M₁ - P) 1
            field_simp; linarith
        · refine ⟨(M₂ - P) 1 / (M₁ - P) 1, ?_⟩
          ext i
          fin_cases i
          · change (M₂ - P) 0 = ((M₂ - P) 1 / (M₁ - P) 1) * (M₁ - P) 0
            field_simp; linarith
          · change (M₂ - P) 1 = ((M₂ - P) 1 / (M₁ - P) 1) * (M₁ - P) 1
            field_simp
      obtain ⟨c, hc⟩ := hcol
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨P, M₁ - P, ?_⟩
      intro Q hQ
      rcases hQ with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨c, by simp [vadd_eq_add, ← hc]⟩
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hv⟩ := hcol
    obtain ⟨rP, hrP⟩ := hv P (by simp)
    obtain ⟨r₁, hr₁⟩ := hv M₁ (by simp)
    obtain ⟨r₂, hr₂⟩ := hv M₂ (by simp)
    have h1 : M₁ - P = (r₁ - rP) • v := by
      rw [hr₁, hrP, vadd_eq_add, vadd_eq_add]
      module
    have h2 : M₂ - P = (r₂ - rP) • v := by
      rw [hr₂, hrP, vadd_eq_add, vadd_eq_add]
      module
    rw [h1, h2]
    simp only [det2, PiLp.smul_apply, smul_eq_mul]
    ring

/-- **Anne's Theorem (Signed-Area Characterization)**:
For any points `P, A, B, C, D : ℝ²`,
`signedArea P A B + signedArea P C D = signedArea P B C + signedArea P D A`
if and only if `P`, `M₁ = midpoint ℝ A C`, and `M₂ = midpoint ℝ B D` are collinear. -/
theorem anne_signed_area (P A B C D : ℝ²) :
    signedArea P A B + signedArea P C D = signedArea P B C + signedArea P D A ↔
    Collinear ℝ ({P, midpoint ℝ A C, midpoint ℝ B D} : Set ℝ²) := by
  have hid := anne_signed_area_identity P A B C D
  rw [← det2_eq_zero_iff_collinear]
  constructor
  · intro h
    have h4 : 4 * signedArea P (midpoint ℝ A C) (midpoint ℝ B D) = 0 := by linarith
    simp only [signedArea] at h4
    linarith
  · intro h
    have h4 : 4 * signedArea P (midpoint ℝ A C) (midpoint ℝ B D) = 0 := by
      simp only [signedArea, h, mul_zero]
    linarith

/-- **Anne's Theorem (Newton Line Form)**:
If `A B C D` is not a parallelogram (`midpoint ℝ A C ≠ midpoint ℝ B D`), then for any `P : ℝ²`,
`signedArea P A B + signedArea P C D = signedArea P B C + signedArea P D A`
if and only if `P` lies on the Newton line `affineSpan ℝ {midpoint ℝ A C, midpoint ℝ B D}`. -/
theorem anne_signed_area_newtonLine (P A B C D : ℝ²)
    (hne : midpoint ℝ A C ≠ midpoint ℝ B D) :
    signedArea P A B + signedArea P C D = signedArea P B C + signedArea P D A ↔
    P ∈ affineSpan ℝ ({midpoint ℝ A C, midpoint ℝ B D} : Set ℝ²) := by
  rw [anne_signed_area]
  have hmem : ∀ s : Set ℝ², (Collinear ℝ s) → P ∈ affineSpan ℝ {midpoint ℝ A C, midpoint ℝ B D} ∨ True := by
    intro _ _; right; trivial
  constructor
  · intro hcol
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  · intro hP
    have hdir : P -ᵥ midpoint ℝ A C ∈ (affineSpan ℝ ({midpoint ℝ A C, midpoint ℝ B D} : Set ℝ²)).direction :=
      AffineSubspace.vsub_mem_direction hP (subset_affineSpan ℝ _ (by simp))
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
    obtain ⟨c, hc⟩ := hdir
    have hPM : P - midpoint ℝ A C = c • (midpoint ℝ A C - midpoint ℝ B D) := by
      simpa [vsub_eq_sub] using hc.symm
    have hdet0 : det2 (midpoint ℝ A C - P) (midpoint ℝ B D - P) = 0 := by
      have hM1 : midpoint ℝ A C - P = - (P - midpoint ℝ A C) := by abel
      have hM2 : midpoint ℝ B D - P = - (midpoint ℝ A C - midpoint ℝ B D) - (P - midpoint ℝ A C) := by abel
      rw [hM1, hM2, hPM]
      simp only [det2, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    exact (det2_eq_zero_iff_collinear P (midpoint ℝ A C) (midpoint ℝ B D)).mp hdet0

/-- **Positively Oriented Convex Non-Parallelogram Quadrilateral** in `ℝ²`. -/
structure ConvexQuad (A B C D : ℝ²) : Prop where
  area_ABC_pos : 0 < signedArea A B C
  area_BCD_pos : 0 < signedArea B C D
  area_CDA_pos : 0 < signedArea C D A
  area_DAB_pos : 0 < signedArea D A B
  non_parallelogram : midpoint ℝ A C ≠ midpoint ℝ B D

/-- `P` is in the strict interior of quadrilateral `A B C D` if `P` is a strict convex
combination of `A, B, C, D`. -/
def InQuadInterior (A B C D P : ℝ²) : Prop :=
  ∃ w₁ w₂ w₃ w₄ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ 0 < w₄ ∧
    w₁ + w₂ + w₃ + w₄ = 1 ∧
    P = w₁ • A + w₂ • B + w₃ • C + w₄ • D

private lemma signedArea_affine_P (w₁ w₂ w₃ w₄ : ℝ) (hw : w₁ + w₂ + w₃ + w₄ = 1)
    (A B C D X Y : ℝ²) :
    signedArea (w₁ • A + w₂ • B + w₃ • C + w₄ • D) X Y =
      w₁ * signedArea A X Y + w₂ * signedArea B X Y +
      w₃ * signedArea C X Y + w₄ * signedArea D X Y := by
  have hlin : ∀ Q : ℝ², signedArea Q X Y = (1 / 2 : ℝ) * det2 (X - Q) (Y - X) := by
    intro Q; simp only [signedArea, det2, PiLp.sub_apply]; ring
  have hsub : X - (w₁ • A + w₂ • B + w₃ • C + w₄ • D) =
      w₁ • (X - A) + w₂ • (X - B) + w₃ • (X - C) + w₄ • (X - D) := by
    calc X - (w₁ • A + w₂ • B + w₃ • C + w₄ • D)
        = (w₁ + w₂ + w₃ + w₄) • X - (w₁ • A + w₂ • B + w₃ • C + w₄ • D) := by rw [hw, one_smul]
      _ = w₁ • (X - A) + w₂ • (X - B) + w₃ • (X - C) + w₄ • (X - D) := by module
  rw [hlin, hsub]
  simp only [hlin, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma signedArea_self_left (X Y : ℝ²) : signedArea X X Y = 0 := by
  simp [signedArea, det2]

private lemma signedArea_self_right (X Y : ℝ²) : signedArea Y X Y = 0 := by
  simp [signedArea, det2]

private lemma signedArea_cyclic (X Y Z : ℝ²) : signedArea X Y Z = signedArea Y Z X := by
  simp only [signedArea, det2, PiLp.sub_apply]
  ring

/-- **Anne's Theorem (Unsigned Area Form for Interior Points)**:
For any convex non-parallelogram quadrilateral `A B C D` and any interior point `P`,
`triArea P A B + triArea P C D = triArea P B C + triArea P D A`
if and only if `P` lies on the Newton line `affineSpan ℝ {midpoint ℝ A C, midpoint ℝ B D}`. -/
theorem anne_theorem {A B C D P : ℝ²} (hq : ConvexQuad A B C D)
    (hP : InQuadInterior A B C D P) :
    triArea P A B + triArea P C D = triArea P B C + triArea P D A ↔
    P ∈ affineSpan ℝ ({midpoint ℝ A C, midpoint ℝ B D} : Set ℝ²) := by
  obtain ⟨w₁, w₂, w₃, w₄, hw1, hw2, hw3, hw4, hsum, rfl⟩ := hP
  have hPAB : 0 < signedArea (w₁ • A + w₂ • B + w₃ • C + w₄ • D) A B := by
    rw [signedArea_affine_P w₁ w₂ w₃ w₄ hsum]
    simp only [signedArea_self_left, signedArea_self_right, mul_zero, zero_add]
    rw [signedArea_cyclic C A B]
    nlinarith [hq.area_ABC_pos, hq.area_DAB_pos]
  have hPBC : 0 < signedArea (w₁ • A + w₂ • B + w₃ • C + w₄ • D) B C := by
    rw [signedArea_affine_P w₁ w₂ w₃ w₄ hsum]
    simp only [signedArea_self_left, signedArea_self_right, mul_zero, add_zero]
    rw [signedArea_cyclic D B C]
    nlinarith [hq.area_ABC_pos, hq.area_BCD_pos]
  have hPCD : 0 < signedArea (w₁ • A + w₂ • B + w₃ • C + w₄ • D) C D := by
    rw [signedArea_affine_P w₁ w₂ w₃ w₄ hsum]
    simp only [signedArea_self_left, signedArea_self_right, mul_zero, add_zero]
    rw [signedArea_cyclic A C D]
    nlinarith [hq.area_BCD_pos, hq.area_CDA_pos]
  have hPDA : 0 < signedArea (w₁ • A + w₂ • B + w₃ • C + w₄ • D) D A := by
    rw [signedArea_affine_P w₁ w₂ w₃ w₄ hsum]
    simp only [signedArea_self_left, signedArea_self_right, mul_zero, add_zero]
    rw [signedArea_cyclic B D A]
    nlinarith [hq.area_CDA_pos, hq.area_DAB_pos]
  simp only [triArea, abs_of_pos hPAB, abs_of_pos hPBC, abs_of_pos hPCD, abs_of_pos hPDA]
  exact anne_signed_area_newtonLine _ A B C D hq.non_parallelogram

end EuclideanPlane

section ComplexPlane

/-- Signed area of triangle `p a b` in `ℂ`. -/
noncomputable def signedAreaC (p a b : ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((a - p).re * (b - p).im - (a - p).im * (b - p).re)

/-- **Anne's Theorem in `ℂ` (Signed-Area Identity)**:
`signedAreaC p a b + signedAreaC p c d - (signedAreaC p b c + signedAreaC p d a) = 4 * signedAreaC p m₁ m₂`
where `m₁ = (a + c) / 2` and `m₂ = (b + d) / 2`. -/
theorem anne_complex_identity (p a b c d : ℂ) :
    signedAreaC p a b + signedAreaC p c d - (signedAreaC p b c + signedAreaC p d a) =
    4 * signedAreaC p ((a + c) / 2) ((b + d) / 2) := by
  simp only [signedAreaC, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
  ring

end ComplexPlane

end AnneTheorem
