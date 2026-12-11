module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gauss–Markov theorem (and Aitken's generalized Gauss–Markov theorem)

This file proves the Gauss–Markov theorem (`Q428134` in the Xerj Math observatory / Mathlib 1000+
list) and its Aitken / GLS generalization for finite-dimensional real linear models:

* `GaussMarkov.olsMatrix`: the OLS estimator matrix `C_OLS = (Xᵀ * X)⁻¹ * Xᵀ`.
* `GaussMarkov.gauss_markov_posSemidef`: for any linear unbiased estimator `C` (`C * X = 1`),
  `C * Cᵀ - C_OLS * C_OLSᵀ` is positive semidefinite (`Matrix.PosSemidef`).
* `GaussMarkov.gauss_markov_variance_le` & `GaussMarkov.gauss_markov_sq_sum_le`: for every
  contrast `a : Fin p → ℝ`, `aᵀ (C_OLS C_OLSᵀ) a ≤ aᵀ (C Cᵀ) a` (equivalently
  `∑ i, (C_OLSᵀ a)_i ^ 2 ≤ ∑ i, (Cᵀ a)_i ^ 2`).
* `GaussMarkov.gauss_markov_unique`: equality holds for all `a` if and only if `C = C_OLS`
  (uniqueness of the BLUE).
* `GaussMarkov.glsMatrix`, `GaussMarkov.aitken_gauss_markov_posSemidef`,
  `GaussMarkov.aitken_gauss_markov_variance_le`, `GaussMarkov.aitken_gauss_markov_unique`:
  Aitken's generalized Gauss–Markov theorem for any positive definite covariance matrix `Ω`.
-/

open Matrix

public section

namespace GaussMarkov

/-- The ordinary least squares (OLS) estimator matrix `C_OLS = (Xᵀ * X)⁻¹ * Xᵀ`. -/
noncomputable def olsMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (Xᵀ * X)⁻¹ * Xᵀ

/-- The generalized least squares (GLS / Aitken) estimator matrix
`C_GLS = (Xᵀ * Ω⁻¹ * X)⁻¹ * Xᵀ * Ω⁻¹`. -/
noncomputable def glsMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (Xᵀ * Ω⁻¹ * X)⁻¹ * Xᵀ * Ω⁻¹

/-- `C_OLS` is a linear unbiased estimator: `C_OLS * X = 1`. -/
theorem olsMatrix_mul_self {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (Xᵀ * X).det) :
    olsMatrix X * X = 1 := by
  unfold olsMatrix
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hX]

/-- The covariance factor of OLS is `(Xᵀ * X)⁻¹`: `C_OLS * C_OLSᵀ = (Xᵀ * X)⁻¹`. -/
theorem olsMatrix_mul_transpose {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (Xᵀ * X).det) :
    olsMatrix X * (olsMatrix X)ᵀ = (Xᵀ * X)⁻¹ := by
  unfold olsMatrix
  have hsym : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hsym]
  calc
    (Xᵀ * X)⁻¹ * Xᵀ * (X * (Xᵀ * X)⁻¹)
      = (Xᵀ * X)⁻¹ * (Xᵀ * X) * (Xᵀ * X)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 * (Xᵀ * X)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hX]
    _ = (Xᵀ * X)⁻¹ := Matrix.one_mul _

/-- `C_GLS` is a linear unbiased estimator: `C_GLS * X = 1`. -/
theorem glsMatrix_mul_self {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit (Xᵀ * Ω⁻¹ * X).det) :
    glsMatrix X Ω * X = 1 := by
  unfold glsMatrix
  calc
    (Xᵀ * Ω⁻¹ * X)⁻¹ * Xᵀ * Ω⁻¹ * X
      = (Xᵀ * Ω⁻¹ * X)⁻¹ * (Xᵀ * Ω⁻¹ * X) := by simp only [Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ hX

/-- **Aitken's generalized Gauss–Markov decomposition**: for any positive definite `Ω` and any
linear unbiased estimator `C` (`C * X = 1`),
`C * Ω * Cᵀ - C_GLS * Ω * C_GLSᵀ = (C - C_GLS) * Ω * (C - C_GLS)ᵀ`. -/
theorem aitken_cov_sub_eq {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ω.PosDef) (hX : IsUnit (Xᵀ * Ω⁻¹ * X).det)
    {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) :
    C * Ω * Cᵀ - glsMatrix X Ω * Ω * (glsMatrix X Ω)ᵀ =
      (C - glsMatrix X Ω) * Ω * (C - glsMatrix X Ω)ᵀ := by
  have hΩ_sym : Ωᵀ = Ω := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΩ.isHermitian.eq
  have hΩ_unit : IsUnit Ω.det := by
    by_cases hne : Nonempty (Fin n)
    · exact isUnit_iff_ne_zero.mpr (ne_of_gt hΩ.det_pos)
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hne
      simp [Matrix.det_isEmpty]
  have hΩinv_sym : (Ω⁻¹)ᵀ = Ω⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hΩ_sym]
  have hG_sym : (Xᵀ * Ω⁻¹ * X)ᵀ = Xᵀ * Ω⁻¹ * X := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΩinv_sym,
      Matrix.mul_assoc]
  have hGinv_sym : ((Xᵀ * Ω⁻¹ * X)⁻¹)ᵀ = (Xᵀ * Ω⁻¹ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG_sym]
  set G := glsMatrix X Ω
  set D := C - G
  have hDX : D * X = 0 := by
    dsimp only [D, G]
    rw [Matrix.sub_mul, hC, glsMatrix_mul_self hX, sub_self]
  have hcross : D * Ω * Gᵀ = 0 := by
    have hGt : Gᵀ = Ω⁻¹ * X * (Xᵀ * Ω⁻¹ * X)⁻¹ := by
      dsimp only [G, glsMatrix]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hΩinv_sym, hGinv_sym]
      simp only [Matrix.mul_assoc]
    rw [hGt]
    calc
      D * Ω * (Ω⁻¹ * X * (Xᵀ * Ω⁻¹ * X)⁻¹)
        = D * (Ω * Ω⁻¹) * X * (Xᵀ * Ω⁻¹ * X)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (D * X) * (Xᵀ * Ω⁻¹ * X)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hΩ_unit, Matrix.mul_one]
      _ = 0 := by rw [hDX, Matrix.zero_mul]
  have hcross' : G * Ω * Dᵀ = 0 := by
    have h1 := congrArg Matrix.transpose hcross
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΩ_sym,
      Matrix.transpose_zero] at h1
    rwa [← Matrix.mul_assoc] at h1
  have hC_eq : C = G + D := by dsimp only [D]; abel
  have hexpand : C * Ω * Cᵀ = G * Ω * Gᵀ + D * Ω * Dᵀ := by
    conv_lhs => rw [hC_eq]
    rw [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      hcross, hcross', add_zero, zero_add]
  rw [hexpand, add_sub_cancel_left]

/-- **Aitken's generalized Gauss–Markov theorem (Loewner order)**: for any positive definite
covariance matrix `Ω` and any linear unbiased estimator `C` (`C * X = 1`),
`C * Ω * Cᵀ - C_GLS * Ω * C_GLSᵀ` is positive semidefinite. -/
theorem aitken_gauss_markov_posSemidef {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ω.PosDef) (hX : IsUnit (Xᵀ * Ω⁻¹ * X).det)
    {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) :
    (C * Ω * Cᵀ - glsMatrix X Ω * Ω * (glsMatrix X Ω)ᵀ).PosSemidef := by
  rw [aitken_cov_sub_eq hΩ hX hC]
  set D := C - glsMatrix X Ω
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun a => ?_⟩
  · have hΩ_sym : Ωᵀ = Ω := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΩ.isHermitian.eq
    show (D * Ω * Dᵀ)ᴴ = D * Ω * Dᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hΩ_sym, Matrix.mul_assoc]
  · have hquad : dotProduct (star a) ((D * Ω * Dᵀ).mulVec a) =
        dotProduct (star (Dᵀ.mulVec a)) (Ω.mulVec (Dᵀ.mulVec a)) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hquad]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΩ.posSemidef).2 (Dᵀ.mulVec a)

/-- **Aitken's generalized Gauss–Markov theorem (variance optimality)**: for every contrast
`a : Fin p → ℝ`, `aᵀ (C_GLS * Ω * C_GLSᵀ) a ≤ aᵀ (C * Ω * Cᵀ) a`. -/
theorem aitken_gauss_markov_variance_le {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ω.PosDef) (hX : IsUnit (Xᵀ * Ω⁻¹ * X).det)
    {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) (a : Fin p → ℝ) :
    dotProduct a ((glsMatrix X Ω * Ω * (glsMatrix X Ω)ᵀ).mulVec a) ≤
      dotProduct a ((C * Ω * Cᵀ).mulVec a) := by
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (aitken_gauss_markov_posSemidef hΩ hX hC)).2 a
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hpsd
  linarith

/-- **Uniqueness of the generalized BLUE (Aitken)**: equality of variance holds for all contrasts
`a : Fin p → ℝ` if and only if `C = C_GLS`. -/
theorem aitken_gauss_markov_unique {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ω.PosDef) (hX : IsUnit (Xᵀ * Ω⁻¹ * X).det)
    {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) :
    (∀ a : Fin p → ℝ,
      dotProduct a ((C * Ω * Cᵀ).mulVec a) =
        dotProduct a ((glsMatrix X Ω * Ω * (glsMatrix X Ω)ᵀ).mulVec a)) ↔
      C = glsMatrix X Ω := by
  constructor
  · intro heq
    set D := C - glsMatrix X Ω
    have hD_zero : ∀ a : Fin p → ℝ, Dᵀ.mulVec a = 0 := by
      intro a
      by_contra hne
      have hpos : 0 < dotProduct (star (Dᵀ.mulVec a)) (Ω.mulVec (Dᵀ.mulVec a)) :=
        (Matrix.posDef_iff_dotProduct_mulVec.mp hΩ).2 hne
      have hquad : dotProduct (star (Dᵀ.mulVec a)) (Ω.mulVec (Dᵀ.mulVec a)) =
          dotProduct a ((D * Ω * Dᵀ).mulVec a) := by
        symm
        simp only [star_trivial]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have h0 : dotProduct a ((D * Ω * Dᵀ).mulVec a) = 0 := by
        rw [← aitken_cov_sub_eq hΩ hX hC, Matrix.sub_mulVec, dotProduct_sub, heq a, sub_self]
      linarith
    have hD : D = 0 := by
      ext i j
      have h1 := congrFun (hD_zero (Pi.single i 1)) j
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
    exact sub_eq_zero.mp hD
  · rintro rfl _
    rfl

private lemma posDef_one_real (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx => ?_⟩
  simp only [star_trivial, Matrix.one_mulVec, dotProduct]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  have hpos : 0 < x i * x i := mul_self_pos.mpr hi
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))

/-- **Gauss–Markov theorem (Loewner order)**: for any full-column-rank design matrix `X`
(`IsUnit (Xᵀ * X).det`) and any linear unbiased estimator `C` (`C * X = 1`),
`C * Cᵀ - C_OLS * C_OLSᵀ` is positive semidefinite. -/
theorem gauss_markov_posSemidef {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (Xᵀ * X).det) {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) :
    (C * Cᵀ - olsMatrix X * (olsMatrix X)ᵀ).PosSemidef := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := posDef_one_real n
  have hX' : IsUnit (Xᵀ * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * X).det := by simpa using hX
  have hgls : glsMatrix X (1 : Matrix (Fin n) (Fin n) ℝ) = olsMatrix X := by
    simp [glsMatrix, olsMatrix]
  simpa [hgls] using aitken_gauss_markov_posSemidef h1 hX' hC

/-- **Gauss–Markov theorem (variance optimality)**: for every contrast `a : Fin p → ℝ`,
`aᵀ (C_OLS * C_OLSᵀ) a ≤ aᵀ (C * Cᵀ) a`. -/
theorem gauss_markov_variance_le {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (Xᵀ * X).det) {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1)
    (a : Fin p → ℝ) :
    dotProduct a ((olsMatrix X * (olsMatrix X)ᵀ).mulVec a) ≤
      dotProduct a ((C * Cᵀ).mulVec a) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := posDef_one_real n
  have hX' : IsUnit (Xᵀ * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * X).det := by simpa using hX
  have hgls : glsMatrix X (1 : Matrix (Fin n) (Fin n) ℝ) = olsMatrix X := by
    simp [glsMatrix, olsMatrix]
  simpa [hgls] using aitken_gauss_markov_variance_le h1 hX' hC a

/-- **Gauss–Markov theorem (sum-of-squares form)**: for every contrast `a : Fin p → ℝ`,
`∑ i, ((olsMatrix X)ᵀ.mulVec a i) ^ 2 ≤ ∑ i, (Cᵀ.mulVec a i) ^ 2`. -/
theorem gauss_markov_sq_sum_le {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (Xᵀ * X).det) {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1)
    (a : Fin p → ℝ) :
    ∑ i : Fin n, ((olsMatrix X)ᵀ.mulVec a i) ^ 2 ≤ ∑ i : Fin n, (Cᵀ.mulVec a i) ^ 2 := by
  have hle := gauss_markov_variance_le hX hC a
  have hsq : ∀ M : Matrix (Fin p) (Fin n) ℝ,
      dotProduct a ((M * Mᵀ).mulVec a) = ∑ i : Fin n, (Mᵀ.mulVec a i) ^ 2 := fun M => by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, sq]
  rwa [hsq (olsMatrix X), hsq C] at hle

/-- **Uniqueness of the BLUE (Gauss–Markov)**: equality of variance holds for all contrasts
`a : Fin p → ℝ` if and only if `C = C_OLS`. -/
theorem gauss_markov_unique {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (Xᵀ * X).det) {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) :
    (∀ a : Fin p → ℝ,
      dotProduct a ((C * Cᵀ).mulVec a) =
        dotProduct a ((olsMatrix X * (olsMatrix X)ᵀ).mulVec a)) ↔
      C = olsMatrix X := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := posDef_one_real n
  have hX' : IsUnit (Xᵀ * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * X).det := by simpa using hX
  have hgls : glsMatrix X (1 : Matrix (Fin n) (Fin n) ℝ) = olsMatrix X := by
    simp [glsMatrix, olsMatrix]
  simpa [hgls] using aitken_gauss_markov_unique h1 hX' hC

end GaussMarkov

end
