/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving Equilibrium Theorem (Samuelson's Le Chatelier Principle)

This file formalizes Samuelson's Moving Equilibrium Theorem / Le Chatelier Principle
(Q6927135) for symmetric positive-definite block Hessian matrices.

## Main Definitions & Results

* `MovingEquilibrium.IsPosDefSymm`: predicate on a real matrix `M : Matrix ι ι ℝ`
  asserting symmetry (`Mᵀ = M`) and positive definiteness (`z ≠ 0 → 0 < z ⬝ᵥ (M *ᵥ z)`).
* `MovingEquilibrium.le_chatelier_diff_eq`: for `M = fromBlocks A B Bᵀ D` symmetric
  positive-definite, if `M *ᵥ Sum.elim u y = Sum.elim v 0` (unconstrained response) and
  `A *ᵥ w = v` (short-run constrained response), then
  `v ⬝ᵥ u - v ⬝ᵥ w = (Sum.elim (u - w) y) ⬝ᵥ (M *ᵥ Sum.elim (u - w) y)`.
* `MovingEquilibrium.le_chatelier_ineq`: `v ⬝ᵥ w ≤ v ⬝ᵥ u`, with strict inequality
  `v ⬝ᵥ w < v ⬝ᵥ u` whenever `Bᵀ *ᵥ w ≠ 0`.
* `MovingEquilibrium.moving_equilibrium_inv`: in terms of matrix inverses `M⁻¹` and `A⁻¹`,
  `v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ v ⬝ᵥ ((M⁻¹).toBlocks₁₁ *ᵥ v)`, with strict inequality when
  `Bᵀ *ᵥ (A⁻¹ *ᵥ v) ≠ 0`.
* `MovingEquilibrium.moving_equilibrium`: for any parameter shift `Δp`, the long-run
  unconstrained equilibrium response `x(p + Δp) - x(p)` is at least as elastic in the
  direction `Δp` as the short-run constrained response `x_sr(p + Δp) - x_sr(p)`.
-/

public section

namespace MovingEquilibrium

open scoped Matrix

/-- Symmetric positive-definite matrix on `ι → ℝ`. -/
structure IsPosDefSymm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop where
  symm : Mᵀ = M
  pos : ∀ z : ι → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (M *ᵥ z)

section Helpers

private lemma posDef_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsPosDefSymm M) (z : ι → ℝ) : 0 ≤ z ⬝ᵥ (M *ᵥ z) := by
  by_cases hz : z = 0
  · subst hz; simp
  · exact le_of_lt (hM.pos z hz)

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsPosDefSymm M) (x y : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec]
  conv_lhs => lhs; rw [← hM.symm]
  rw [Matrix.vecMul_transpose, dotProduct_comm]

private lemma mulVec_surjective {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsPosDefSymm M) : Function.Surjective (M *ᵥ ·) := by
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := (M *ᵥ ·)
      map_add' := Matrix.mulVec_add M
      map_smul' := fun c x => Matrix.mulVec_smul M c x }
  change Function.Surjective f
  apply LinearMap.surjective_of_injective
  intro x y hxy
  have hsub : M *ᵥ (x - y) = 0 := by
    change f (x - y) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  have h0 : (x - y) ⬝ᵥ (M *ᵥ (x - y)) = 0 := by rw [hsub, dotProduct_zero]
  by_contra hne
  have hpos := hM.pos (x - y) (sub_ne_zero.mpr hne)
  linarith

private lemma isUnit_det_of_posDefSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsPosDefSymm M) : IsUnit M.det := by
  let N : Matrix ι ι ℝ := fun i j => Classical.choose (mulVec_surjective hM (Pi.single j 1)) i
  have hMN : M * N = 1 := by
    ext i j
    have hj := congr_fun (Classical.choose_spec (mulVec_surjective hM (Pi.single j 1))) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hj
  exact isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩

private lemma isPosDefSymm_topLeft {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : IsPosDefSymm (Matrix.fromBlocks A B Bᵀ D)) : IsPosDefSymm A := by
  refine ⟨?_, ?_⟩
  · have hsym := congrArg Matrix.toBlocks₁₁ hM.symm
    simpa [Matrix.fromBlocks_transpose, Matrix.toBlocks_fromBlocks₁₁] using hsym
  · intro x hx
    have hne : Sum.elim x (0 : n → ℝ) ≠ 0 := by
      intro h0
      apply hx
      ext i
      exact congr_fun h0 (Sum.inl i)
    have hpos := hM.pos (Sum.elim x 0) hne
    simpa [Matrix.fromBlocks_mulVec, dotProduct_zero, add_zero] using hpos

end Helpers

/-- **Le Chatelier Quadratic Identity**:
for a symmetric positive-definite block matrix `M = fromBlocks A B Bᵀ D`, if
`M *ᵥ Sum.elim u y = Sum.elim v 0` and `A *ᵥ w = v`, then
`v ⬝ᵥ u - v ⬝ᵥ w = (Sum.elim (u - w) y) ⬝ᵥ (M *ᵥ Sum.elim (u - w) y)`. -/
theorem le_chatelier_diff_eq {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : IsPosDefSymm (Matrix.fromBlocks A B Bᵀ D))
    {v u w : m → ℝ} {y : n → ℝ}
    (hlong : Matrix.fromBlocks A B Bᵀ D *ᵥ Sum.elim u y = Sum.elim v 0)
    (hshort : A *ᵥ w = v) :
    v ⬝ᵥ u - v ⬝ᵥ w =
      (Sum.elim (u - w) y) ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D *ᵥ Sum.elim (u - w) y) := by
  set M := Matrix.fromBlocks A B Bᵀ D
  set z : m ⊕ n → ℝ := Sum.elim u y
  set z₀ : m ⊕ n → ℝ := Sum.elim w 0
  have hsub_eq : Sum.elim (u - w) y = z - z₀ := by
    ext x
    cases x <;> simp [z, z₀]
  rw [hsub_eq, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  have h1 : z ⬝ᵥ (M *ᵥ z) = v ⬝ᵥ u := by
    rw [hlong]
    simp [z, dotProduct_comm]
  have h2 : z₀ ⬝ᵥ (M *ᵥ z) = v ⬝ᵥ w := by
    rw [hlong]
    simp [z₀, dotProduct_comm]
  have h3 : z ⬝ᵥ (M *ᵥ z₀) = v ⬝ᵥ w := by
    rw [dotProduct_mulVec_symm hM]
    exact h2
  have h4 : z₀ ⬝ᵥ (M *ᵥ z₀) = v ⬝ᵥ w := by
    have hM0 : M *ᵥ z₀ = Sum.elim v (Bᵀ *ᵥ w) := by
      simp [M, z₀, Matrix.fromBlocks_mulVec, hshort]
    rw [hM0]
    simp [z₀, dotProduct_comm]
  rw [h1, h2, h3, h4]
  ring

/-- **Le Chatelier Inequality** (Q6927135):
`v ⬝ᵥ w ≤ v ⬝ᵥ u`, with strict inequality `v ⬝ᵥ w < v ⬝ᵥ u` whenever `Bᵀ *ᵥ w ≠ 0`. -/
theorem le_chatelier_ineq {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : IsPosDefSymm (Matrix.fromBlocks A B Bᵀ D))
    {v u w : m → ℝ} {y : n → ℝ}
    (hlong : Matrix.fromBlocks A B Bᵀ D *ᵥ Sum.elim u y = Sum.elim v 0)
    (hshort : A *ᵥ w = v) :
    v ⬝ᵥ w ≤ v ⬝ᵥ u ∧ (Bᵀ *ᵥ w ≠ 0 → v ⬝ᵥ w < v ⬝ᵥ u) := by
  have hdiff := le_chatelier_diff_eq hM hlong hshort
  refine ⟨?_, ?_⟩
  · have hnn := posDef_nonneg hM (Sum.elim (u - w) y)
    linarith
  · intro hBw
    have hne : Sum.elim (u - w) y ≠ 0 := by
      intro h0
      have huw : u - w = 0 := by
        ext i; exact congr_fun h0 (Sum.inl i)
      have hy0 : y = 0 := by
        ext j; exact congr_fun h0 (Sum.inr j)
      have hu_eq : u = w := sub_eq_zero.mp huw
      have hbot : Bᵀ *ᵥ u + D *ᵥ y = 0 := by
        ext j
        have hj := congr_fun hlong (Sum.inr j)
        simpa [Matrix.fromBlocks_mulVec] using hj
      rw [hu_eq, hy0, Matrix.mulVec_zero, add_zero] at hbot
      exact hBw hbot
    have hpos := hM.pos (Sum.elim (u - w) y) hne
    linarith

/-- **Moving Equilibrium Theorem (Matrix Inverse Form)** (Q6927135):
for a symmetric positive-definite block matrix `M = fromBlocks A B Bᵀ D`,
the unconstrained inverse top-left block `(M⁻¹).toBlocks₁₁` dominates `A⁻¹` in the
Loewner order: `v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ v ⬝ᵥ ((M⁻¹).toBlocks₁₁ *ᵥ v)` for all `v`, with
strict inequality whenever `Bᵀ *ᵥ (A⁻¹ *ᵥ v) ≠ 0`. -/
theorem moving_equilibrium_inv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : IsPosDefSymm (Matrix.fromBlocks A B Bᵀ D)) (v : m → ℝ) :
    let M := Matrix.fromBlocks A B Bᵀ D
    v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ v ⬝ᵥ ((M⁻¹).toBlocks₁₁ *ᵥ v) ∧
      (Bᵀ *ᵥ (A⁻¹ *ᵥ v) ≠ 0 → v ⬝ᵥ (A⁻¹ *ᵥ v) < v ⬝ᵥ ((M⁻¹).toBlocks₁₁ *ᵥ v)) := by
  intro M
  have hMu : IsUnit M.det := isUnit_det_of_posDefSymm hM
  have hAu : IsUnit A.det := isUnit_det_of_posDefSymm (isPosDefSymm_topLeft hM)
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAu
  let z := M⁻¹ *ᵥ Sum.elim v (0 : n → ℝ)
  let u : m → ℝ := fun i => z (Sum.inl i)
  let y : n → ℝ := fun j => z (Sum.inr j)
  let w := A⁻¹ *ᵥ v
  have hz_eq : Sum.elim u y = z := by
    ext x; cases x <;> rfl
  have hlong : M *ᵥ Sum.elim u y = Sum.elim v 0 := by
    rw [hz_eq, Matrix.mulVec_mulVec, hM_mul, Matrix.one_mulVec]
  have hshort : A *ᵥ w = v := by
    rw [Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec]
  have hu_eq : u = (M⁻¹).toBlocks₁₁ *ᵥ v := by
    ext i
    simp [u, z, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₁]
  rw [← hu_eq]
  exact le_chatelier_ineq hM hlong hshort

/-- **Samuelson's Moving Equilibrium Theorem** (Q6927135):
when a parameter shifts by `Δp`, the long-run unconstrained equilibrium response
`x(p + Δp) - x(p)` (solving `M *ᵥ (x(p), y(p)) = (p, 0)`) is at least as elastic in the
direction `Δp` as the short-run constrained response `x_sr(p + Δp) - x_sr(p)` (solving
`A *ᵥ x_sr(p) = p` with `y` fixed):
`Δp ⬝ᵥ (x_sr(p + Δp) - x_sr(p)) ≤ Δp ⬝ᵥ (x(p + Δp) - x(p))`. -/
theorem moving_equilibrium {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : IsPosDefSymm (Matrix.fromBlocks A B Bᵀ D))
    {p Δp x₁ x₂ w₁ w₂ : m → ℝ} {y₁ y₂ : n → ℝ}
    (hx₁ : Matrix.fromBlocks A B Bᵀ D *ᵥ Sum.elim x₁ y₁ = Sum.elim p 0)
    (hx₂ : Matrix.fromBlocks A B Bᵀ D *ᵥ Sum.elim x₂ y₂ = Sum.elim (p + Δp) 0)
    (hw₁ : A *ᵥ w₁ = p) (hw₂ : A *ᵥ w₂ = p + Δp) :
    Δp ⬝ᵥ (w₂ - w₁) ≤ Δp ⬝ᵥ (x₂ - x₁) ∧
      (Bᵀ *ᵥ (w₂ - w₁) ≠ 0 → Δp ⬝ᵥ (w₂ - w₁) < Δp ⬝ᵥ (x₂ - x₁)) := by
  have hlong : Matrix.fromBlocks A B Bᵀ D *ᵥ Sum.elim (x₂ - x₁) (y₂ - y₁) = Sum.elim Δp 0 := by
    have hsub : Sum.elim (x₂ - x₁) (y₂ - y₁) = Sum.elim x₂ y₂ - Sum.elim x₁ y₁ := by
      ext z; cases z <;> simp
    rw [hsub, Matrix.mulVec_sub, hx₂, hx₁]
    ext z; cases z <;> simp
  have hshort : A *ᵥ (w₂ - w₁) = Δp := by
    rw [Matrix.mulVec_sub, hw₂, hw₁, add_sub_cancel_left]
  exact le_chatelier_ineq hM hlong hshort

end MovingEquilibrium
