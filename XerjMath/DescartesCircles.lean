module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Descartes's theorem (kissing circles)

This file proves Descartes's circle theorem (`Q1196538` in the Xerj Math observatory /
Mathlib 1000+ list) in both `EuclideanSpace ℝ (Fin 2)` and `ℂ`:

* `DescartesCircles.descartes_circles_external`: for four pairwise externally tangent circles
  in `EuclideanSpace ℝ (Fin 2)` with positive radii `r₁, r₂, r₃, r₄` and curvatures `k_i = r_i⁻¹`,
  `(k₁ + k₂ + k₃ + k₄) ^ 2 = 2 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 + k₄ ^ 2)`.
* `DescartesCircles.descartes_circles_internal`: for three pairwise externally tangent circles
  internally tangent to a fourth circle of radius `r₄` (`k₄ = -r₄⁻¹`), the same Descartes
  quadratic relation holds.
* `DescartesCircles.descartes_circles_complex_external` and
  `DescartesCircles.descartes_circles_complex_internal`: the corresponding statements in `ℂ`.
-/

namespace DescartesCircles

/-! ### Core algebraic identity via the 3×3 Gram determinant in `ℝ²` -/

private lemma descartes_coord {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ r₁ r₂ r₃ s₄ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0) (hs₄ : s₄ ≠ 0)
    (h12 : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = (r₁ + r₂) ^ 2)
    (h23 : (x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2 = (r₂ + r₃) ^ 2)
    (h31 : (x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2 = (r₃ + r₁) ^ 2)
    (h14 : (x₁ - x₄) ^ 2 + (y₁ - y₄) ^ 2 = (r₁ + s₄) ^ 2)
    (h24 : (x₂ - x₄) ^ 2 + (y₂ - y₄) ^ 2 = (r₂ + s₄) ^ 2)
    (h34 : (x₃ - x₄) ^ 2 + (y₃ - y₄) ^ 2 = (r₃ + s₄) ^ 2) :
    (r₁⁻¹ + r₂⁻¹ + r₃⁻¹ + s₄⁻¹) ^ 2 =
      2 * ((r₁⁻¹) ^ 2 + (r₂⁻¹) ^ 2 + (r₃⁻¹) ^ 2 + (s₄⁻¹) ^ 2) := by
  set a₁ := x₁ - x₄
  set b₁ := y₁ - y₄
  set a₂ := x₂ - x₄
  set b₂ := y₂ - y₄
  set a₃ := x₃ - x₄
  set b₃ := y₃ - y₄
  have hg₁₁ : a₁ ^ 2 + b₁ ^ 2 = (r₁ + s₄) ^ 2 := h14
  have hg₂₂ : a₂ ^ 2 + b₂ ^ 2 = (r₂ + s₄) ^ 2 := h24
  have hg₃₃ : a₃ ^ 2 + b₃ ^ 2 = (r₃ + s₄) ^ 2 := h34
  have hg₁₂ : a₁ * a₂ + b₁ * b₂ = s₄ ^ 2 + s₄ * r₁ + s₄ * r₂ - r₁ * r₂ := by
    have hdiff : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = (r₁ + r₂) ^ 2 := by
      simpa [a₁, a₂, b₁, b₂] using h12
    linarith
  have hg₂₃ : a₂ * a₃ + b₂ * b₃ = s₄ ^ 2 + s₄ * r₂ + s₄ * r₃ - r₂ * r₃ := by
    have hdiff : (a₂ - a₃) ^ 2 + (b₂ - b₃) ^ 2 = (r₂ + r₃) ^ 2 := by
      simpa [a₂, a₃, b₂, b₃] using h23
    linarith
  have hg₃₁ : a₃ * a₁ + b₃ * b₁ = s₄ ^ 2 + s₄ * r₃ + s₄ * r₁ - r₃ * r₁ := by
    have hdiff : (a₃ - a₁) ^ 2 + (b₃ - b₁) ^ 2 = (r₃ + r₁) ^ 2 := by
      simpa [a₃, a₁, b₃, b₁] using h31
    linarith
  set g₁₁ := a₁ ^ 2 + b₁ ^ 2
  set g₂₂ := a₂ ^ 2 + b₂ ^ 2
  set g₃₃ := a₃ ^ 2 + b₃ ^ 2
  set g₁₂ := a₁ * a₂ + b₁ * b₂
  set g₂₃ := a₂ * a₃ + b₂ * b₃
  set g₃₁ := a₃ * a₁ + b₃ * b₁
  have hdet : g₁₁ * (g₂₂ * g₃₃ - g₂₃ ^ 2) - g₁₂ * (g₁₂ * g₃₃ - g₂₃ * g₃₁) +
      g₃₁ * (g₁₂ * g₂₃ - g₂₂ * g₃₁) = 0 := by
    simp only [g₁₁, g₂₂, g₃₃, g₁₂, g₂₃, g₃₁]
    ring
  have hpoly : (r₂ * r₃ * s₄ + r₁ * r₃ * s₄ + r₁ * r₂ * s₄ + r₁ * r₂ * r₃) ^ 2 =
      2 * ((r₂ * r₃ * s₄) ^ 2 + (r₁ * r₃ * s₄) ^ 2 +
        (r₁ * r₂ * s₄) ^ 2 + (r₁ * r₂ * r₃) ^ 2) := by
    have hfac : g₁₁ * (g₂₂ * g₃₃ - g₂₃ ^ 2) - g₁₂ * (g₁₂ * g₃₃ - g₂₃ * g₃₁) +
        g₃₁ * (g₁₂ * g₂₃ - g₂₂ * g₃₁) =
        -4 * (2 * ((r₂ * r₃ * s₄) ^ 2 + (r₁ * r₃ * s₄) ^ 2 +
          (r₁ * r₂ * s₄) ^ 2 + (r₁ * r₂ * r₃) ^ 2) -
          (r₂ * r₃ * s₄ + r₁ * r₃ * s₄ + r₁ * r₂ * s₄ + r₁ * r₂ * r₃) ^ 2) := by
      rw [hg₁₁, hg₂₂, hg₃₃, hg₁₂, hg₂₃, hg₃₁]
      ring
    linarith
  field_simp
  linarith

private lemma euclidean2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, Real.sq_sqrt (by positivity)]

private lemma complex_dist_sq (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

public section

/-- **Descartes's theorem (externally tangent circles in `ℝ²`)**: if four circles in
`EuclideanSpace ℝ (Fin 2)` with positive radii `r₁, r₂, r₃, r₄` are pairwise externally tangent,
then their curvatures `k_i = r_i⁻¹` satisfy
`(k₁ + k₂ + k₃ + k₄) ^ 2 = 2 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 + k₄ ^ 2)`. -/
theorem descartes_circles_external {c₁ c₂ c₃ c₄ : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    (h12 : dist c₁ c₂ = r₁ + r₂) (h23 : dist c₂ c₃ = r₂ + r₃) (h31 : dist c₃ c₁ = r₃ + r₁)
    (h14 : dist c₁ c₄ = r₁ + r₄) (h24 : dist c₂ c₄ = r₂ + r₄) (h34 : dist c₃ c₄ = r₃ + r₄) :
    (r₁⁻¹ + r₂⁻¹ + r₃⁻¹ + r₄⁻¹) ^ 2 =
      2 * ((r₁⁻¹) ^ 2 + (r₂⁻¹) ^ 2 + (r₃⁻¹) ^ 2 + (r₄⁻¹) ^ 2) := by
  exact descartes_coord hr₁.ne' hr₂.ne' hr₃.ne' hr₄.ne'
    (by rw [← euclidean2_dist_sq, h12])
    (by rw [← euclidean2_dist_sq, h23])
    (by rw [← euclidean2_dist_sq, h31])
    (by rw [← euclidean2_dist_sq, h14])
    (by rw [← euclidean2_dist_sq, h24])
    (by rw [← euclidean2_dist_sq, h34])

/-- **Descartes's theorem (internally tangent enclosing circle in `ℝ²`)**: if three circles in
`EuclideanSpace ℝ (Fin 2)` with positive radii `r₁, r₂, r₃` are pairwise externally tangent and
all three are internally tangent to a fourth circle of radius `r₄` (`dist c_i c_4 = r_4 - r_i`),
then with signed curvature `k₄ = -r₄⁻¹`,
`(k₁ + k₂ + k₃ + k₄) ^ 2 = 2 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 + k₄ ^ 2)`. -/
theorem descartes_circles_internal {c₁ c₂ c₃ c₄ : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    (h12 : dist c₁ c₂ = r₁ + r₂) (h23 : dist c₂ c₃ = r₂ + r₃) (h31 : dist c₃ c₁ = r₃ + r₁)
    (h14 : dist c₁ c₄ = r₄ - r₁) (h24 : dist c₂ c₄ = r₄ - r₂) (h34 : dist c₃ c₄ = r₄ - r₃) :
    (r₁⁻¹ + r₂⁻¹ + r₃⁻¹ + (-r₄⁻¹)) ^ 2 =
      2 * ((r₁⁻¹) ^ 2 + (r₂⁻¹) ^ 2 + (r₃⁻¹) ^ 2 + (-r₄⁻¹) ^ 2) := by
  have h := descartes_coord hr₁.ne' hr₂.ne' hr₃.ne' (neg_ne_zero.mpr hr₄.ne')
    (by rw [← euclidean2_dist_sq, h12])
    (by rw [← euclidean2_dist_sq, h23])
    (by rw [← euclidean2_dist_sq, h31])
    (by rw [← euclidean2_dist_sq, h14]; ring)
    (by rw [← euclidean2_dist_sq, h24]; ring)
    (by rw [← euclidean2_dist_sq, h34]; ring)
  simpa [inv_neg] using h

/-- **Descartes's theorem (externally tangent circles in `ℂ`)**. -/
theorem descartes_circles_complex_external {c₁ c₂ c₃ c₄ : ℂ}
    {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    (h12 : dist c₁ c₂ = r₁ + r₂) (h23 : dist c₂ c₃ = r₂ + r₃) (h31 : dist c₃ c₁ = r₃ + r₁)
    (h14 : dist c₁ c₄ = r₁ + r₄) (h24 : dist c₂ c₄ = r₂ + r₄) (h34 : dist c₃ c₄ = r₃ + r₄) :
    (r₁⁻¹ + r₂⁻¹ + r₃⁻¹ + r₄⁻¹) ^ 2 =
      2 * ((r₁⁻¹) ^ 2 + (r₂⁻¹) ^ 2 + (r₃⁻¹) ^ 2 + (r₄⁻¹) ^ 2) := by
  exact descartes_coord hr₁.ne' hr₂.ne' hr₃.ne' hr₄.ne'
    (by rw [← complex_dist_sq, h12])
    (by rw [← complex_dist_sq, h23])
    (by rw [← complex_dist_sq, h31])
    (by rw [← complex_dist_sq, h14])
    (by rw [← complex_dist_sq, h24])
    (by rw [← complex_dist_sq, h34])

/-- **Descartes's theorem (internally tangent enclosing circle in `ℂ`)**. -/
theorem descartes_circles_complex_internal {c₁ c₂ c₃ c₄ : ℂ}
    {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    (h12 : dist c₁ c₂ = r₁ + r₂) (h23 : dist c₂ c₃ = r₂ + r₃) (h31 : dist c₃ c₁ = r₃ + r₁)
    (h14 : dist c₁ c₄ = r₄ - r₁) (h24 : dist c₂ c₄ = r₄ - r₂) (h34 : dist c₃ c₄ = r₄ - r₃) :
    (r₁⁻¹ + r₂⁻¹ + r₃⁻¹ + (-r₄⁻¹)) ^ 2 =
      2 * ((r₁⁻¹) ^ 2 + (r₂⁻¹) ^ 2 + (r₃⁻¹) ^ 2 + (-r₄⁻¹) ^ 2) := by
  have h := descartes_coord hr₁.ne' hr₂.ne' hr₃.ne' (neg_ne_zero.mpr hr₄.ne')
    (by rw [← complex_dist_sq, h12])
    (by rw [← complex_dist_sq, h23])
    (by rw [← complex_dist_sq, h31])
    (by rw [← complex_dist_sq, h14]; ring)
    (by rw [← complex_dist_sq, h24]; ring)
    (by rw [← complex_dist_sq, h34]; ring)
  simpa [inv_neg] using h

end

end DescartesCircles
