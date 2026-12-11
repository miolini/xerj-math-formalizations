module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# Frisch–Waugh–Lovell (FWL) theorem

This file proves the Frisch–Waugh–Lovell theorem (`Q1059151` in the Xerj Math observatory / Mathlib
1000+ list) for partitioned real linear regression models `X = Matrix.fromCols X₁ X₂`:

* `FrischWaughLovell.annihilator`: the residual-maker / annihilator matrix
  `M₁ = 1 - X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ`.
* `FrischWaughLovell.annihilator_transpose`, `FrischWaughLovell.annihilator_mul_self`,
  `FrischWaughLovell.annihilator_mul_left`, `FrischWaughLovell.transpose_mul_annihilator`:
  symmetry, idempotence, and annihilation properties of `M₁`.
* `FrischWaughLovell.isUnit_det_partialed_out`: invertibility of `X₂'ᵀ * X₂'` where `X₂' = M₁ * X₂`.
* `FrischWaughLovell.fwl_residual_eq`: **residual equivalence** — the full OLS residual vector
  `y - X.mulVec (Sum.elim β₁ β₂)` equals the partialed-out residual vector
  `M₁.mulVec y - (M₁ * X₂).mulVec β₂`.
* `FrischWaughLovell.fwl_coeff_eq` & `FrischWaughLovell.fwl_coeff_eq_unpartialed_y`:
  **coefficient equivalence** — `β₂ = ((X₂'ᵀ * X₂')⁻¹ * X₂'ᵀ).mulVec (M₁.mulVec y)` and
  `β₂ = ((X₂'ᵀ * X₂')⁻¹ * X₂'ᵀ).mulVec y`.
-/

open Matrix

public section

namespace FrischWaughLovell

/-- The residual-maker (annihilator) matrix `M₁ = 1 - X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ`. -/
noncomputable def annihilator {n p₁ : ℕ} (X₁ : Matrix (Fin n) (Fin p₁) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ

/-- `M₁` is symmetric: `M₁ᵀ = M₁`. -/
theorem annihilator_transpose {n p₁ : ℕ} (X₁ : Matrix (Fin n) (Fin p₁) ℝ) :
    (annihilator X₁)ᵀ = annihilator X₁ := by
  unfold annihilator
  have hsym : (X₁ᵀ * X₁)ᵀ = X₁ᵀ * X₁ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hinv : ((X₁ᵀ * X₁)⁻¹)ᵀ = (X₁ᵀ * X₁)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hinv, Matrix.mul_assoc]

/-- `M₁` annihilates `X₁` on the left: `M₁ * X₁ = 0`. -/
theorem annihilator_mul_left {n p₁ : ℕ} {X₁ : Matrix (Fin n) (Fin p₁) ℝ}
    (hX₁ : IsUnit (X₁ᵀ * X₁).det) :
    annihilator X₁ * X₁ = 0 := by
  unfold annihilator
  rw [Matrix.sub_mul, Matrix.one_mul]
  have h1 : X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ * X₁ = X₁ := by
    calc
      X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ * X₁
        = X₁ * ((X₁ᵀ * X₁)⁻¹ * (X₁ᵀ * X₁)) := by simp only [Matrix.mul_assoc]
      _ = X₁ := by rw [Matrix.nonsing_inv_mul _ hX₁, Matrix.mul_one]
  rw [h1, sub_self]

/-- `M₁` annihilates `X₁ᵀ` on the right: `X₁ᵀ * M₁ = 0`. -/
theorem transpose_mul_annihilator {n p₁ : ℕ} {X₁ : Matrix (Fin n) (Fin p₁) ℝ}
    (hX₁ : IsUnit (X₁ᵀ * X₁).det) :
    X₁ᵀ * annihilator X₁ = 0 := by
  have h := congrArg Matrix.transpose (annihilator_mul_left hX₁)
  rw [Matrix.transpose_mul, annihilator_transpose, Matrix.transpose_zero] at h
  exact h

/-- `M₁` is idempotent: `M₁ * M₁ = M₁`. -/
theorem annihilator_mul_self {n p₁ : ℕ} {X₁ : Matrix (Fin n) (Fin p₁) ℝ}
    (hX₁ : IsUnit (X₁ᵀ * X₁).det) :
    annihilator X₁ * annihilator X₁ = annihilator X₁ := by
  conv_lhs => rhs; unfold annihilator
  rw [Matrix.mul_sub, Matrix.mul_one]
  have h0 : annihilator X₁ * (X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ) = 0 := by
    calc
      annihilator X₁ * (X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ)
        = (annihilator X₁ * X₁) * ((X₁ᵀ * X₁)⁻¹ * X₁ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [annihilator_mul_left hX₁, Matrix.zero_mul]
  rw [h0, sub_zero]

private lemma fromCols_mulVec_elim {n p₁ p₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin p₁) ℝ) (X₂ : Matrix (Fin n) (Fin p₂) ℝ)
    (β₁ : Fin p₁ → ℝ) (β₂ : Fin p₂ → ℝ) :
    (Matrix.fromCols X₁ X₂).mulVec (Sum.elim β₁ β₂) = X₁.mulVec β₁ + X₂.mulVec β₂ := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma fromCols_transpose_mulVec {n p₁ p₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin p₁) ℝ) (X₂ : Matrix (Fin n) (Fin p₂) ℝ)
    (r : Fin n → ℝ) :
    (Matrix.fromCols X₁ X₂)ᵀ.mulVec r = Sum.elim (X₁ᵀ.mulVec r) (X₂ᵀ.mulVec r) := by
  ext (j | j) <;> simp [Matrix.mulVec, dotProduct]

/-- **Invertibility of the partialed-out Gram matrix**: if `X₁ᵀ * X₁` and `Xᵀ * X` (where
`X = Matrix.fromCols X₁ X₂`) are invertible, then `(M₁ * X₂)ᵀ * (M₁ * X₂)` is invertible. -/
theorem isUnit_det_partialed_out {n p₁ p₂ : ℕ}
    {X₁ : Matrix (Fin n) (Fin p₁) ℝ} {X₂ : Matrix (Fin n) (Fin p₂) ℝ}
    (hX : IsUnit ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).det) :
    IsUnit ((annihilator X₁ * X₂)ᵀ * (annihilator X₁ * X₂)).det := by
  set X := Matrix.fromCols X₁ X₂
  set X₂' := annihilator X₁ * X₂
  have hinj : Function.Injective (Matrix.mulVecLin (X₂'ᵀ * X₂')) := by
    rw [injective_iff_map_eq_zero]
    intro v₂ hv₂
    have hmul0 : (X₂'ᵀ * X₂').mulVec v₂ = 0 := hv₂
    have hsq : ∑ i : Fin n, (X₂'.mulVec v₂ i) ^ 2 = 0 := by
      have h1 : dotProduct v₂ ((X₂'ᵀ * X₂').mulVec v₂) = 0 := by rw [hmul0, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose] at h1
      simpa only [dotProduct, sq] using h1
    have hX2'v : X₂'.mulVec v₂ = 0 := by
      ext i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp
        hsq i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hterm
    have hM1 : (annihilator X₁).mulVec (X₂.mulVec v₂) = 0 := by
      rwa [Matrix.mulVec_mulVec]
    let v₁ : Fin p₁ → ℝ := -(((X₁ᵀ * X₁)⁻¹ * X₁ᵀ).mulVec (X₂.mulVec v₂))
    have hXv : X.mulVec (Sum.elim v₁ v₂) = 0 := by
      rw [fromCols_mulVec_elim]
      dsimp only [v₁]
      rw [Matrix.mulVec_neg]
      have hsub : (annihilator X₁).mulVec (X₂.mulVec v₂) =
          X₂.mulVec v₂ - X₁.mulVec (((X₁ᵀ * X₁)⁻¹ * X₁ᵀ).mulVec (X₂.mulVec v₂)) := by
        unfold annihilator
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [hsub] at hM1
      have heq := sub_eq_zero.mp hM1
      conv_lhs => rhs; rw [heq]
      rw [neg_add_cancel]
    have hXtXv : (Xᵀ * X).mulVec (Sum.elim v₁ v₂) = 0 := by
      rw [← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_zero]
    have helim0 : Sum.elim v₁ v₂ = 0 := by
      have h1 := congrArg ((Xᵀ * X)⁻¹).mulVec hXtXv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    ext j
    exact congrFun helim0 (Sum.inr j)
  have hbij : Function.Bijective (Matrix.mulVecLin (X₂'ᵀ * X₂')) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective _ hbij
  let B : Matrix (Fin p₂) (Fin p₂) ℝ := Matrix.toLin'.symm e.symm.toLinearMap
  have hmul1 : (X₂'ᵀ * X₂') * B = 1 := by
    apply Matrix.toLin'.injective
    change Matrix.mulVecLin ((X₂'ᵀ * X₂') * B) = Matrix.mulVecLin 1
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one]
    apply LinearMap.ext
    intro v
    have h1 : Matrix.mulVecLin B v = e.symm v := by
      change Matrix.toLin' B v = e.symm v
      simp [B]
    change e (Matrix.mulVecLin B v) = v
    rw [h1, e.apply_symm_apply]
  have hdet1 : (X₂'ᵀ * X₂').det * B.det = 1 := by
    rw [← Matrix.det_mul, hmul1, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, hdet1⟩

/-- **Frisch–Waugh–Lovell theorem (residual equivalence)**: if `β = Sum.elim β₁ β₂` solves the
full OLS normal equations `(Xᵀ * X).mulVec β = Xᵀ.mulVec y`, then the full OLS residual vector
equals the partialed-out residual vector:
`y - X.mulVec (Sum.elim β₁ β₂) = M₁.mulVec y - (M₁ * X₂).mulVec β₂`. -/
theorem fwl_residual_eq {n p₁ p₂ : ℕ}
    {X₁ : Matrix (Fin n) (Fin p₁) ℝ} {X₂ : Matrix (Fin n) (Fin p₂) ℝ}
    (hX₁ : IsUnit (X₁ᵀ * X₁).det) {y : Fin n → ℝ}
    {β₁ : Fin p₁ → ℝ} {β₂ : Fin p₂ → ℝ}
    (hnorm : ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).mulVec (Sum.elim β₁ β₂) =
      (Matrix.fromCols X₁ X₂)ᵀ.mulVec y) :
    y - (Matrix.fromCols X₁ X₂).mulVec (Sum.elim β₁ β₂) =
      (annihilator X₁).mulVec y - (annihilator X₁ * X₂).mulVec β₂ := by
  have hres0 : (Matrix.fromCols X₁ X₂)ᵀ.mulVec
      (y - (Matrix.fromCols X₁ X₂).mulVec (Sum.elim β₁ β₂)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]
  rw [fromCols_transpose_mulVec, fromCols_mulVec_elim] at hres0
  have h1 : X₁ᵀ.mulVec (y - (X₁.mulVec β₁ + X₂.mulVec β₂)) = 0 := by
    ext j; exact congrFun hres0 (Sum.inl j)
  have hX1β1 : (X₁ᵀ * X₁).mulVec β₁ = X₁ᵀ.mulVec (y - X₂.mulVec β₂) := by
    have hsplit : y - (X₁.mulVec β₁ + X₂.mulVec β₂) = (y - X₂.mulVec β₂) - X₁.mulVec β₁ := by abel
    rw [hsplit, Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec] at h1
    exact h1.symm
  have hβ1 : β₁ = ((X₁ᵀ * X₁)⁻¹ * X₁ᵀ).mulVec (y - X₂.mulVec β₂) := by
    have h2 := congrArg ((X₁ᵀ * X₁)⁻¹).mulVec hX1β1
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX₁, Matrix.one_mulVec,
      Matrix.mulVec_mulVec] at h2
  rw [fromCols_mulVec_elim]
  have hsplit : y - (X₁.mulVec β₁ + X₂.mulVec β₂) = (y - X₂.mulVec β₂) - X₁.mulVec β₁ := by abel
  rw [hsplit, hβ1]
  have hM1_app : (annihilator X₁).mulVec (y - X₂.mulVec β₂) =
      (y - X₂.mulVec β₂) - X₁.mulVec (((X₁ᵀ * X₁)⁻¹ * X₁ᵀ).mulVec (y - X₂.mulVec β₂)) := by
    unfold annihilator
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [← hM1_app, Matrix.mulVec_sub, Matrix.mulVec_mulVec]

/-- **Frisch–Waugh–Lovell theorem (coefficient equivalence)**: if `β = Sum.elim β₁ β₂` solves the
full OLS normal equations `(Xᵀ * X).mulVec β = Xᵀ.mulVec y`, then `β₂` equals the OLS estimator
from regressing `M₁.mulVec y` on `M₁ * X₂`. -/
theorem fwl_coeff_eq {n p₁ p₂ : ℕ}
    {X₁ : Matrix (Fin n) (Fin p₁) ℝ} {X₂ : Matrix (Fin n) (Fin p₂) ℝ}
    (hX₁ : IsUnit (X₁ᵀ * X₁).det)
    (hX : IsUnit ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).det)
    {y : Fin n → ℝ} {β₁ : Fin p₁ → ℝ} {β₂ : Fin p₂ → ℝ}
    (hnorm : ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).mulVec (Sum.elim β₁ β₂) =
      (Matrix.fromCols X₁ X₂)ᵀ.mulVec y) :
    let X₂' := annihilator X₁ * X₂
    β₂ = ((X₂'ᵀ * X₂')⁻¹ * X₂'ᵀ).mulVec ((annihilator X₁).mulVec y) := by
  intro X₂'
  have hres0 : (Matrix.fromCols X₁ X₂)ᵀ.mulVec
      (y - (Matrix.fromCols X₁ X₂).mulVec (Sum.elim β₁ β₂)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]
  rw [fwl_residual_eq hX₁ hnorm, fromCols_transpose_mulVec] at hres0
  have h2 : X₂ᵀ.mulVec ((annihilator X₁).mulVec y - X₂'.mulVec β₂) = 0 := by
    ext j; exact congrFun hres0 (Sum.inr j)
  have hX2't : X₂'ᵀ = X₂ᵀ * annihilator X₁ := by
    dsimp only [X₂']
    rw [Matrix.transpose_mul, annihilator_transpose]
  have hnorm2 : (X₂'ᵀ * X₂').mulVec β₂ = X₂'ᵀ.mulVec ((annihilator X₁).mulVec y) := by
    have h3 : X₂ᵀ.mulVec ((annihilator X₁).mulVec y) = X₂ᵀ.mulVec (X₂'.mulVec β₂) := by
      rw [Matrix.mulVec_sub, sub_eq_zero] at h2
      exact h2
    have hL : (X₂'ᵀ * X₂').mulVec β₂ = X₂ᵀ.mulVec (X₂'.mulVec β₂) := by
      rw [hX2't]
      calc
        (X₂ᵀ * annihilator X₁ * X₂').mulVec β₂
          = (X₂ᵀ * (annihilator X₁ * annihilator X₁) * X₂).mulVec β₂ := by
              dsimp only [X₂']; simp only [Matrix.mul_assoc]
        _ = (X₂ᵀ * X₂').mulVec β₂ := by
              rw [annihilator_mul_self hX₁]; dsimp only [X₂']; simp only [Matrix.mul_assoc]
        _ = X₂ᵀ.mulVec (X₂'.mulVec β₂) := (Matrix.mulVec_mulVec _ _ _).symm
    have hR : X₂'ᵀ.mulVec ((annihilator X₁).mulVec y) = X₂ᵀ.mulVec ((annihilator X₁).mulVec y) := by
      rw [hX2't, Matrix.mulVec_mulVec, Matrix.mul_assoc, annihilator_mul_self hX₁,
        ← Matrix.mulVec_mulVec]
    rw [hL, hR, h3]
  have hunit := isUnit_det_partialed_out hX
  have h4 := congrArg ((X₂'ᵀ * X₂')⁻¹).mulVec hnorm2
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_mulVec] at h4

/-- **Frisch–Waugh–Lovell theorem (unpartialed `y` variant)**: `β₂` also equals the OLS estimator
from regressing the original `y` on `M₁ * X₂`. -/
theorem fwl_coeff_eq_unpartialed_y {n p₁ p₂ : ℕ}
    {X₁ : Matrix (Fin n) (Fin p₁) ℝ} {X₂ : Matrix (Fin n) (Fin p₂) ℝ}
    (hX₁ : IsUnit (X₁ᵀ * X₁).det)
    (hX : IsUnit ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).det)
    {y : Fin n → ℝ} {β₁ : Fin p₁ → ℝ} {β₂ : Fin p₂ → ℝ}
    (hnorm : ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).mulVec (Sum.elim β₁ β₂) =
      (Matrix.fromCols X₁ X₂)ᵀ.mulVec y) :
    let X₂' := annihilator X₁ * X₂
    β₂ = ((X₂'ᵀ * X₂')⁻¹ * X₂'ᵀ).mulVec y := by
  intro X₂'
  rw [fwl_coeff_eq hX₁ hX hnorm]
  have hX2'M1 : X₂'ᵀ * annihilator X₁ = X₂'ᵀ := by
    dsimp only [X₂']
    rw [Matrix.transpose_mul, annihilator_transpose, Matrix.mul_assoc, annihilator_mul_self hX₁]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hX2'M1]

end FrischWaughLovell

end
