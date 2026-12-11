module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pascal's theorem (Pascal's mystic hexagram)

This file proves Pascal's theorem (`Q899002` in the Xerj Math observatory) in both projective
(homogeneous coordinates over an arbitrary `CommRing` / `Field`) and Euclidean affine
(circle in `Fin 2 → ℝ`) forms.

Main results:

* `PascalHexagon.cross`: the cross product in `Fin 3 → K`, giving the homogeneous line joining
  two points and the homogeneous intersection of two lines.
* `PascalHexagon.pascal_conic_parametric`: **Pascal's theorem** over any `CommRing K` for six
  points in parametric homogeneous form `![s ^ 2, s * t, t ^ 2]` on `x * z = y ^ 2`.
* `PascalHexagon.pascal_conic`: **Pascal's theorem** over any `Field K` for arbitrary six points
  satisfying `P_i 0 * P_i 2 = (P_i 1) ^ 2`.
* `PascalHexagon.pascal_projective_conic`: **Pascal's theorem** for any non-degenerate projective
  conic obtained by a projective transformation `A : Matrix (Fin 3) (Fin 3) K` of `x * z = y ^ 2`.
* `PascalHexagon.pascal_circle_homogeneous`: **Pascal's theorem** on the unit circle
  `x ^ 2 + y ^ 2 = z ^ 2` over any `Field K` with `(2 : K) ≠ 0`.
* `PascalHexagon.pascal_circle_affine`: **Euclidean / affine Pascal's theorem** — for any six
  points on a circle `(x - O₀)² + (y - O₁)² = R²` (`R > 0`) in `Fin 2 → ℝ`, if the three pairs
  of opposite sides meet at `X, Y, Z`, then `Collinear ℝ ({X, Y, Z} : Set (Fin 2 → ℝ))`.
-/

namespace PascalHexagon

public section

/-- The 3D cross product on `Fin 3 → K`: in `ℙ²(K)`, `cross P Q` represents the line through
`P` and `Q`, and `cross L M` represents the intersection point of lines `L` and `M`. -/
def cross {K : Type*} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Standard parametric point `![s ^ 2, s * t, t ^ 2]` on the conic `x * z = y ^ 2`. -/
def conicPt {K : Type*} [CommRing K] (s t : K) : Fin 3 → K :=
  ![s ^ 2, s * t, t ^ 2]

/-- Affine-to-homogeneous embedding `p ↦ ![p 0, p 1, 1]` from `Fin 2 → ℝ` into `Fin 3 → ℝ`. -/
def homog (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0, p 1, 1]

end

private lemma cross_smul_left {K : Type*} [CommRing K] (c : K) (u v : Fin 3 → K) :
    cross (c • u) v = c • cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

private lemma cross_smul_right {K : Type*} [CommRing K] (c : K) (u v : Fin 3 → K) :
    cross u (c • v) = c • cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

private lemma cross_conicPt {K : Type*} [CommRing K] (s₁ t₁ s₂ t₂ : K) :
    cross (conicPt s₁ t₁) (conicPt s₂ t₂) =
      (s₁ * t₂ - t₁ * s₂) • ![t₁ * t₂, -(s₁ * t₂ + t₁ * s₂), s₁ * s₂] := by
  ext i; fin_cases i <;> simp [cross, conicPt] <;> ring

private lemma det_smul_rows {K : Type*} [CommRing K] (c₁ c₂ c₃ : K) (u v w : Fin 3 → K) :
    Matrix.det ![c₁ • u, c₂ • v, c₃ • w] = c₁ * c₂ * c₃ * Matrix.det ![u, v, w] := by
  have h1 := Matrix.det_fin_three (![c₁ • u, c₂ • v, c₃ • w] : Matrix (Fin 3) (Fin 3) K)
  have h2 := Matrix.det_fin_three (![u, v, w] : Matrix (Fin 3) (Fin 3) K)
  change Matrix.det (![c₁ • u, c₂ • v, c₃ • w] : Matrix (Fin 3) (Fin 3) K) =
    c₁ * c₂ * c₃ * Matrix.det (![u, v, w] : Matrix (Fin 3) (Fin 3) K)
  rw [h1, h2]
  simp
  ring

private lemma det_pascal_reduced {K : Type*} [CommRing K]
    (s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄ s₅ t₅ s₆ t₆ : K) :
    let L₁₂ : Fin 3 → K := ![t₁ * t₂, -(s₁ * t₂ + t₁ * s₂), s₁ * s₂]
    let L₂₃ : Fin 3 → K := ![t₂ * t₃, -(s₂ * t₃ + t₂ * s₃), s₂ * s₃]
    let L₃₄ : Fin 3 → K := ![t₃ * t₄, -(s₃ * t₄ + t₃ * s₄), s₃ * s₄]
    let L₄₅ : Fin 3 → K := ![t₄ * t₅, -(s₄ * t₅ + t₄ * s₅), s₄ * s₅]
    let L₅₆ : Fin 3 → K := ![t₅ * t₆, -(s₅ * t₆ + t₅ * s₆), s₅ * s₆]
    let L₆₁ : Fin 3 → K := ![t₆ * t₁, -(s₆ * t₁ + t₆ * s₁), s₆ * s₁]
    Matrix.det ![cross L₁₂ L₄₅, cross L₂₃ L₅₆, cross L₃₄ L₆₁] = 0 := by
  intro L₁₂ L₂₃ L₃₄ L₄₅ L₅₆ L₆₁
  have h := Matrix.det_fin_three
    (![cross L₁₂ L₄₅, cross L₂₃ L₅₆, cross L₃₄ L₆₁] : Matrix (Fin 3) (Fin 3) K)
  rw [show Matrix.det ![cross L₁₂ L₄₅, cross L₂₃ L₅₆, cross L₃₄ L₆₁] =
    Matrix.det (![cross L₁₂ L₄₅, cross L₂₃ L₅₆, cross L₃₄ L₆₁] : Matrix (Fin 3) (Fin 3) K) from rfl, h]
  simp [cross, L₁₂, L₂₃, L₃₄, L₄₅, L₅₆, L₆₁]
  ring

private lemma cross_mulVec_cross_mulVec {K : Type*} [CommRing K]
    (A : Matrix (Fin 3) (Fin 3) K) (p₁ p₂ p₄ p₅ : Fin 3 → K) :
    cross (cross (A.mulVec p₁) (A.mulVec p₂)) (cross (A.mulVec p₄) (A.mulVec p₅)) =
      A.det • A.mulVec (cross (cross p₁ p₂) (cross p₄ p₅)) := by
  ext i
  fin_cases i <;>
    simp [cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three] <;>
    ring

private lemma det_mulVec_rows {K : Type*} [CommRing K]
    (A : Matrix (Fin 3) (Fin 3) K) (X Y Z : Fin 3 → K) :
    Matrix.det ![A.mulVec X, A.mulVec Y, A.mulVec Z] = A.det * Matrix.det ![X, Y, Z] := by
  have h1 := Matrix.det_fin_three (![A.mulVec X, A.mulVec Y, A.mulVec Z] : Matrix (Fin 3) (Fin 3) K)
  have h2 := Matrix.det_fin_three (![X, Y, Z] : Matrix (Fin 3) (Fin 3) K)
  have h3 := Matrix.det_fin_three A
  change Matrix.det (![A.mulVec X, A.mulVec Y, A.mulVec Z] : Matrix (Fin 3) (Fin 3) K) =
    A.det * Matrix.det (![X, Y, Z] : Matrix (Fin 3) (Fin 3) K)
  rw [h1, h2, h3]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma exists_conicPt_of_on_conic {K : Type*} [Field K] (P : Fin 3 → K)
    (hP : P 0 * P 2 = P 1 ^ 2) :
    ∃ (c s t : K), P = c • conicPt s t := by
  by_cases h0 : P 0 = 0
  · have h1 : P 1 = 0 := by
      have : P 1 ^ 2 = 0 := by rw [← hP, h0, zero_mul]
      exact sq_eq_zero_iff.mp this
    refine ⟨P 2, 0, 1, ?_⟩
    ext i; fin_cases i <;> simp [conicPt, h0, h1]
  · refine ⟨(P 0)⁻¹, P 0, P 1, ?_⟩
    ext i; fin_cases i
    · simp [conicPt]; field_simp [h0]
    · simp [conicPt]; field_simp [h0]
    · simp [conicPt]; rw [← hP]; field_simp [h0]

public section

/-- **Pascal's theorem (parametric conic form)** over any commutative ring `K`:
for any six points `Pᵢ = ![sᵢ², sᵢ tᵢ, tᵢ²]` on the conic `x * z = y²`, the three opposite-side
intersections `X = (P₁ × P₂) × (P₄ × P₅)`, `Y = (P₂ × P₃) × (P₅ × P₆)`, and
`Z = (P₃ × P₄) × (P₆ × P₁)` are collinear (`det ![X, Y, Z] = 0`). -/
theorem pascal_conic_parametric {K : Type*} [CommRing K]
    (s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄ s₅ t₅ s₆ t₆ : K) :
    let P₁ := conicPt s₁ t₁
    let P₂ := conicPt s₂ t₂
    let P₃ := conicPt s₃ t₃
    let P₄ := conicPt s₄ t₄
    let P₅ := conicPt s₅ t₅
    let P₆ := conicPt s₆ t₆
    Matrix.det ![cross (cross P₁ P₂) (cross P₄ P₅),
                 cross (cross P₂ P₃) (cross P₅ P₆),
                 cross (cross P₃ P₄) (cross P₆ P₁)] = 0 := by
  dsimp only
  rw [cross_conicPt s₁ t₁ s₂ t₂, cross_conicPt s₄ t₄ s₅ t₅,
      cross_conicPt s₂ t₂ s₃ t₃, cross_conicPt s₅ t₅ s₆ t₆,
      cross_conicPt s₃ t₃ s₄ t₄, cross_conicPt s₆ t₆ s₁ t₁]
  simp only [cross_smul_left, cross_smul_right, smul_smul]
  rw [det_smul_rows, det_pascal_reduced, mul_zero]

/-- **Pascal's theorem (standard conic form)** over any field `K`:
for any six points `P₁, ..., P₆ : Fin 3 → K` on the conic `x * z = y²`
(`Pᵢ 0 * Pᵢ 2 = (Pᵢ 1)²`), the three opposite-side intersections
`X = (P₁ × P₂) × (P₄ × P₅)`, `Y = (P₂ × P₃) × (P₅ × P₆)`, and
`Z = (P₃ × P₄) × (P₆ × P₁)` satisfy `det ![X, Y, Z] = 0`. -/
theorem pascal_conic {K : Type*} [Field K]
    {P₁ P₂ P₃ P₄ P₅ P₆ : Fin 3 → K}
    (h₁ : P₁ 0 * P₁ 2 = P₁ 1 ^ 2) (h₂ : P₂ 0 * P₂ 2 = P₂ 1 ^ 2)
    (h₃ : P₃ 0 * P₃ 2 = P₃ 1 ^ 2) (h₄ : P₄ 0 * P₄ 2 = P₄ 1 ^ 2)
    (h₅ : P₅ 0 * P₅ 2 = P₅ 1 ^ 2) (h₆ : P₆ 0 * P₆ 2 = P₆ 1 ^ 2) :
    Matrix.det ![cross (cross P₁ P₂) (cross P₄ P₅),
                 cross (cross P₂ P₃) (cross P₅ P₆),
                 cross (cross P₃ P₄) (cross P₆ P₁)] = 0 := by
  obtain ⟨c₁, s₁, t₁, rfl⟩ := exists_conicPt_of_on_conic P₁ h₁
  obtain ⟨c₂, s₂, t₂, rfl⟩ := exists_conicPt_of_on_conic P₂ h₂
  obtain ⟨c₃, s₃, t₃, rfl⟩ := exists_conicPt_of_on_conic P₃ h₃
  obtain ⟨c₄, s₄, t₄, rfl⟩ := exists_conicPt_of_on_conic P₄ h₄
  obtain ⟨c₅, s₅, t₅, rfl⟩ := exists_conicPt_of_on_conic P₅ h₅
  obtain ⟨c₆, s₆, t₆, rfl⟩ := exists_conicPt_of_on_conic P₆ h₆
  simp only [cross_smul_left, cross_smul_right, smul_smul]
  rw [det_smul_rows, pascal_conic_parametric, mul_zero]

/-- **Pascal's theorem (projective invariance / general conic form)**:
if six points `P₁, ..., P₆` lie on any projective image `A.mulVec` of the conic `x * z = y²`,
their opposite-side intersections are collinear (`det ![X, Y, Z] = 0`). -/
theorem pascal_projective_conic {K : Type*} [Field K]
    (A : Matrix (Fin 3) (Fin 3) K)
    {Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ : Fin 3 → K}
    (h₁ : Q₁ 0 * Q₁ 2 = Q₁ 1 ^ 2) (h₂ : Q₂ 0 * Q₂ 2 = Q₂ 1 ^ 2)
    (h₃ : Q₃ 0 * Q₃ 2 = Q₃ 1 ^ 2) (h₄ : Q₄ 0 * Q₄ 2 = Q₄ 1 ^ 2)
    (h₅ : Q₅ 0 * Q₅ 2 = Q₅ 1 ^ 2) (h₆ : Q₆ 0 * Q₆ 2 = Q₆ 1 ^ 2) :
    let P₁ := A.mulVec Q₁
    let P₂ := A.mulVec Q₂
    let P₃ := A.mulVec Q₃
    let P₄ := A.mulVec Q₄
    let P₅ := A.mulVec Q₅
    let P₆ := A.mulVec Q₆
    Matrix.det ![cross (cross P₁ P₂) (cross P₄ P₅),
                 cross (cross P₂ P₃) (cross P₅ P₆),
                 cross (cross P₃ P₄) (cross P₆ P₁)] = 0 := by
  dsimp only
  rw [cross_mulVec_cross_mulVec, cross_mulVec_cross_mulVec, cross_mulVec_cross_mulVec,
      det_smul_rows, det_mulVec_rows, pascal_conic h₁ h₂ h₃ h₄ h₅ h₆, mul_zero, mul_zero]

/-- **Pascal's theorem on the projective circle `x² + y² = z²`** over any field `K` with
`(2 : K) ≠ 0`: for any six homogeneous points on `x² + y² = z²`, the three opposite-side
intersections satisfy `det ![X, Y, Z] = 0`. -/
theorem pascal_circle_homogeneous {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {P₁ P₂ P₃ P₄ P₅ P₆ : Fin 3 → K}
    (h₁ : P₁ 0 ^ 2 + P₁ 1 ^ 2 = P₁ 2 ^ 2) (h₂' : P₂ 0 ^ 2 + P₂ 1 ^ 2 = P₂ 2 ^ 2)
    (h₃ : P₃ 0 ^ 2 + P₃ 1 ^ 2 = P₃ 2 ^ 2) (h₄ : P₄ 0 ^ 2 + P₄ 1 ^ 2 = P₄ 2 ^ 2)
    (h₅ : P₅ 0 ^ 2 + P₅ 1 ^ 2 = P₅ 2 ^ 2) (h₆ : P₆ 0 ^ 2 + P₆ 1 ^ 2 = P₆ 2 ^ 2) :
    Matrix.det ![cross (cross P₁ P₂) (cross P₄ P₅),
                 cross (cross P₂ P₃) (cross P₅ P₆),
                 cross (cross P₃ P₄) (cross P₆ P₁)] = 0 := by
  let A : Matrix (Fin 3) (Fin 3) K := ![![1, 0, -1], ![0, 2, 0], ![1, 0, 1]]
  let mapPt : (Fin 3 → K) → (Fin 3 → K) := fun P => ![(P 2 + P 0) / 2, P 1 / 2, (P 2 - P 0) / 2]
  have hinv : ∀ P : Fin 3 → K, A.mulVec (mapPt P) = P := by
    intro P
    ext i; fin_cases i <;>
      simp [A, mapPt, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      field_simp [h2] <;> ring
  have hon : ∀ P : Fin 3 → K, P 0 ^ 2 + P 1 ^ 2 = P 2 ^ 2 →
      (mapPt P) 0 * (mapPt P) 2 = (mapPt P) 1 ^ 2 := by
    intro P hP
    simp [mapPt]
    field_simp [h2]
    linear_combination -hP
  rw [← hinv P₁, ← hinv P₂, ← hinv P₃, ← hinv P₄, ← hinv P₅, ← hinv P₆]
  exact pascal_projective_conic A (hon P₁ h₁) (hon P₂ h₂') (hon P₃ h₃)
    (hon P₄ h₄) (hon P₅ h₅) (hon P₆ h₆)

end

private lemma det_homog_eq_zero_of_mem_affineSpan {A B X : Fin 2 → ℝ}
    (hX : X ∈ affineSpan ℝ ({A, B} : Set (Fin 2 → ℝ))) :
    dotProduct (homog X) (cross (homog A) (homog B)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hX
  obtain ⟨r, rfl⟩ := hX
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, dotProduct, Fin.sum_univ_three,
    homog, cross]
  ring

private lemma cross_lines_eq_smul_homog {A B C D X : Fin 2 → ℝ}
    (hX1 : X ∈ affineSpan ℝ ({A, B} : Set (Fin 2 → ℝ)))
    (hX2 : X ∈ affineSpan ℝ ({C, D} : Set (Fin 2 → ℝ))) :
    let V := cross (cross (homog A) (homog B)) (cross (homog C) (homog D))
    V = (V 2) • homog X := by
  intro V
  have h1 := det_homog_eq_zero_of_mem_affineSpan hX1
  have h2 := det_homog_eq_zero_of_mem_affineSpan hX2
  set L₁ := cross (homog A) (homog B)
  set L₂ := cross (homog C) (homog D)
  simp [dotProduct, Fin.sum_univ_three, homog] at h1 h2
  change cross L₁ L₂ = (cross L₁ L₂ 2) • homog X
  ext i; fin_cases i
  · simp [cross, homog]; linear_combination -L₂ 1 * h1 + L₁ 1 * h2
  · simp [cross, homog]; linear_combination L₂ 0 * h1 - L₁ 0 * h2
  · simp [homog]

private lemma collinear_of_det_homog_eq_zero {X Y Z : Fin 2 → ℝ}
    (hdet : Matrix.det ![homog X, homog Y, homog Z] = 0) :
    Collinear ℝ ({X, Y, Z} : Set (Fin 2 → ℝ)) := by
  by_cases hXY : X = Y
  · subst hXY
    have : ({X, X, Z} : Set (Fin 2 → ℝ)) = {X, Z} := by ext p; simp
    rw [this]
    exact collinear_pair ℝ X Z
  · rw [collinear_iff_of_mem (Set.mem_insert X {Y, Z})]
    refine ⟨Y - X, ?_⟩
    intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · have h := Matrix.det_fin_three (![homog X, homog Y, homog P] : Matrix (Fin 3) (Fin 3) ℝ)
      change Matrix.det (![homog X, homog Y, homog P] : Matrix (Fin 3) (Fin 3) ℝ) = 0 at hdet
      rw [h] at hdet
      simp [homog] at hdet
      have hne : Y 0 - X 0 ≠ 0 ∨ Y 1 - X 1 ≠ 0 := by
        by_contra hc; push Not at hc
        apply hXY; ext i; fin_cases i
        · simp; linarith [hc.1]
        · simp; linarith [hc.2]
      rcases hne with hx | hy
      · refine ⟨(P 0 - X 0) / (Y 0 - X 0), ?_⟩
        ext i; fin_cases i
        · simp [vadd_eq_add]; field_simp [hx]; ring
        · simp [vadd_eq_add]; field_simp [hx]; linear_combination hdet
      · refine ⟨(P 1 - X 1) / (Y 1 - X 1), ?_⟩
        ext i; fin_cases i
        · simp [vadd_eq_add]; field_simp [hy]; linear_combination -hdet
        · simp [vadd_eq_add]; field_simp [hy]; ring

public section

/-- **Pascal's theorem (Euclidean / affine circle form)**:
for any six points `P₁, ..., P₆` on a circle `(x - O₀)² + (y - O₁)² = R²` (`R > 0`) in `Fin 2 → ℝ`,
if the three pairs of opposite sides `(P₁P₂, P₄P₅)`, `(P₂P₃, P₅P₆)`, `(P₃P₄, P₆P₁)` are
non-parallel and meet at `X, Y, Z : Fin 2 → ℝ` respectively, then `X, Y, Z` are collinear. -/
theorem pascal_circle_affine {O P₁ P₂ P₃ P₄ P₅ P₆ X Y Z : Fin 2 → ℝ} {R : ℝ} (hR : 0 < R)
    (h₁ : (P₁ 0 - O 0) ^ 2 + (P₁ 1 - O 1) ^ 2 = R ^ 2)
    (h₂ : (P₂ 0 - O 0) ^ 2 + (P₂ 1 - O 1) ^ 2 = R ^ 2)
    (h₃ : (P₃ 0 - O 0) ^ 2 + (P₃ 1 - O 1) ^ 2 = R ^ 2)
    (h₄ : (P₄ 0 - O 0) ^ 2 + (P₄ 1 - O 1) ^ 2 = R ^ 2)
    (h₅ : (P₅ 0 - O 0) ^ 2 + (P₅ 1 - O 1) ^ 2 = R ^ 2)
    (h₆ : (P₆ 0 - O 0) ^ 2 + (P₆ 1 - O 1) ^ 2 = R ^ 2)
    (hX1 : X ∈ affineSpan ℝ ({P₁, P₂} : Set (Fin 2 → ℝ)))
    (hX2 : X ∈ affineSpan ℝ ({P₄, P₅} : Set (Fin 2 → ℝ)))
    (hY1 : Y ∈ affineSpan ℝ ({P₂, P₃} : Set (Fin 2 → ℝ)))
    (hY2 : Y ∈ affineSpan ℝ ({P₅, P₆} : Set (Fin 2 → ℝ)))
    (hZ1 : Z ∈ affineSpan ℝ ({P₃, P₄} : Set (Fin 2 → ℝ)))
    (hZ2 : Z ∈ affineSpan ℝ ({P₆, P₁} : Set (Fin 2 → ℝ)))
    (hX_np : cross (cross (homog P₁) (homog P₂)) (cross (homog P₄) (homog P₅)) 2 ≠ 0)
    (hY_np : cross (cross (homog P₂) (homog P₃)) (cross (homog P₅) (homog P₆)) 2 ≠ 0)
    (hZ_np : cross (cross (homog P₃) (homog P₄)) (cross (homog P₆) (homog P₁)) 2 ≠ 0) :
    Collinear ℝ ({X, Y, Z} : Set (Fin 2 → ℝ)) := by
  -- Transform to the unit circle `x² + y² = z²` via the invertible affine matrix `T`
  let T : Matrix (Fin 3) (Fin 3) ℝ := ![![R, 0, O 0], ![0, R, O 1], ![0, 0, 1]]
  let normPt : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun P => ![P 0 - O 0, P 1 - O 1, R]
  have hT_map : ∀ P : Fin 2 → ℝ, T.mulVec (R⁻¹ • normPt P) = homog P := by
    intro P
    ext i; fin_cases i <;>
      simp [T, normPt, homog, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      field_simp [hR.ne'] <;> ring
  have hnorm_circ : ∀ P : Fin 2 → ℝ, (P 0 - O 0) ^ 2 + (P 1 - O 1) ^ 2 = R ^ 2 →
      (R⁻¹ • normPt P) 0 ^ 2 + (R⁻¹ • normPt P) 1 ^ 2 = (R⁻¹ • normPt P) 2 ^ 2 := by
    intro P hP
    simp only [normPt, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    field_simp [hR.ne']
    exact hP
  have hdet_circ := pascal_circle_homogeneous (K := ℝ) (by norm_num)
    (hnorm_circ P₁ h₁) (hnorm_circ P₂ h₂) (hnorm_circ P₃ h₃)
    (hnorm_circ P₄ h₄) (hnorm_circ P₅ h₅) (hnorm_circ P₆ h₆)
  have hdet_homog :
      Matrix.det ![cross (cross (homog P₁) (homog P₂)) (cross (homog P₄) (homog P₅)),
                   cross (cross (homog P₂) (homog P₃)) (cross (homog P₅) (homog P₆)),
                   cross (cross (homog P₃) (homog P₄)) (cross (homog P₆) (homog P₁))] = 0 := by
    rw [← hT_map P₁, ← hT_map P₂, ← hT_map P₃, ← hT_map P₄, ← hT_map P₅, ← hT_map P₆,
        cross_mulVec_cross_mulVec, cross_mulVec_cross_mulVec, cross_mulVec_cross_mulVec,
        det_smul_rows, det_mulVec_rows, hdet_circ, mul_zero, mul_zero]
  rw [cross_lines_eq_smul_homog hX1 hX2, cross_lines_eq_smul_homog hY1 hY2,
      cross_lines_eq_smul_homog hZ1 hZ2, det_smul_rows] at hdet_homog
  have hdet_XYZ : Matrix.det ![homog X, homog Y, homog Z] = 0 := by
    have hprod_ne :
        cross (cross (homog P₁) (homog P₂)) (cross (homog P₄) (homog P₅)) 2 *
        cross (cross (homog P₂) (homog P₃)) (cross (homog P₅) (homog P₆)) 2 *
        cross (cross (homog P₃) (homog P₄)) (cross (homog P₆) (homog P₁)) 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hX_np hY_np) hZ_np
    exact (mul_eq_zero.mp hdet_homog).resolve_left hprod_ne
  exact collinear_of_det_homog_eq_zero hdet_XYZ

end

end PascalHexagon
