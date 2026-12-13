/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# The Optical Theorem

This file formalizes the **Optical Theorem** (`Q1136262`) of scattering theory in both
finite-dimensional matrix form and infinite-dimensional Hilbert space form:

1. **Matrix scattering operator** (`S : Matrix (Fin n) (Fin n) ℂ` with `Sᴴ * S = 1`):
   - Transition matrix `transitionMatrix S := -Complex.I • (S - 1)` so `S = 1 + Complex.I • T`.
   - **Generalized optical theorem** (`optical_theorem_matrix_iff`,
     `generalized_optical_theorem_matrix`): `T - Tᴴ = Complex.I • (Tᴴ * T)` if and only if
     `Sᴴ * S = 1`.
   - **Diagonal optical theorem** (`optical_theorem_matrix`):
     `2 * (T a a).im = ∑ b, ‖T b a‖ ^ 2`.
   - **Normality of `T`** (`transitionMatrix_normal`): if `S` is unitary (`Sᴴ * S = 1` and
     `S * Sᴴ = 1`), then `Tᴴ * T = T * Tᴴ`.
2. **Hilbert-space scattering operator** (`S : H →L[ℂ] H` isometric, `∀ u v, ⟪S u, S v⟫ = ⟪u, v⟫`):
   - Transition operator `transitionOp S := -Complex.I • (S - ContinuousLinearMap.id ℂ H)`.
   - **Generalized optical theorem** (`generalized_optical_theorem_hilbert`):
     `⟪u, T v⟫ - ⟪T u, v⟫ = Complex.I * ⟪T u, T v⟫`.
   - **Diagonal optical theorem** (`optical_theorem_hilbert`):
     `2 * (⟪ψ, T ψ⟫).im = ‖T ψ‖ ^ 2`.
-/

public section

namespace OpticalTheorem

open Complex Matrix
open scoped ComplexInnerProductSpace

/-! ### 1. Finite-Dimensional Matrix Form -/

/-- The transition matrix `T` associated with a scattering matrix `S`, defined by
`T = -i (S - 1)` so that `S = 1 + i T`. -/
def transitionMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) : Matrix n n ℂ :=
  -Complex.I • (S - 1)

/-- Decomposition `S = 1 + i • transitionMatrix S`. -/
theorem scattering_eq_one_add_I_smul {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) : S = 1 + Complex.I • transitionMatrix S := by
  simp only [transitionMatrix, smul_neg, neg_smul, neg_neg, smul_smul, Complex.I_mul_I, one_smul]
  abel

/-- **Unitarity-Optical Equivalence (Matrix Form)**: for `T = transitionMatrix S`,
`Sᴴ * S = 1` if and only if `T - Tᴴ = Complex.I • (Tᴴ * T)`. -/
theorem optical_theorem_matrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) :
    Sᴴ * S = 1 ↔
      transitionMatrix S - (transitionMatrix S)ᴴ =
        Complex.I • ((transitionMatrix S)ᴴ * transitionMatrix S) := by
  set T := transitionMatrix S
  have hS : S = 1 + Complex.I • T := scattering_eq_one_add_I_smul S
  have hS_conj : Sᴴ = 1 - Complex.I • Tᴴ := by
    rw [hS, conjTranspose_add, conjTranspose_one, conjTranspose_smul, Complex.star_def,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hmul : Sᴴ * S = 1 + Complex.I • (T - Tᴴ - Complex.I • (Tᴴ * T)) := by
    rw [hS_conj, hS]
    simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.I_mul_I, neg_one_smul, smul_sub]
    abel_nf
  rw [hmul]
  constructor
  · intro h
    have h0 : Complex.I • (T - Tᴴ - Complex.I • (Tᴴ * T)) = 0 := by
      have h' := congrArg (fun M => M - (1 : Matrix n n ℂ)) h
      simpa using h'
    have h1 : T - Tᴴ - Complex.I • (Tᴴ * T) = 0 := by
      have := congrArg (fun M => (-Complex.I) • M) h0
      simpa [smul_smul, Complex.I_mul_I] using this
    exact sub_eq_zero.mp h1
  · intro h
    rw [h, sub_self, smul_zero, add_zero]

/-- **Generalized Optical Theorem (Matrix Form)**: if `Sᴴ * S = 1`, then
`T - Tᴴ = i • (Tᴴ * T)`. -/
theorem generalized_optical_theorem_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) (hS : Sᴴ * S = 1) :
    transitionMatrix S - (transitionMatrix S)ᴴ =
      Complex.I • ((transitionMatrix S)ᴴ * transitionMatrix S) :=
  (optical_theorem_matrix_iff S).mp hS

/-- **Diagonal Optical Theorem (Matrix Form)**: if `Sᴴ * S = 1`, then for every channel `a`,
`2 * (T a a).im = ∑ b, ‖T b a‖ ^ 2`. -/
theorem optical_theorem_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) (hS : Sᴴ * S = 1) (a : n) :
    2 * (transitionMatrix S a a).im = ∑ b, ‖transitionMatrix S b a‖ ^ 2 := by
  set T := transitionMatrix S
  have hgen := congrFun (congrFun (generalized_optical_theorem_matrix S hS) a) a
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul, Complex.star_def] at hgen
  have hLHS : T a a - starRingEnd ℂ (T a a) = (2 * (T a a).im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [two_mul]
  have hRHS : Complex.I * ∑ b, starRingEnd ℂ (T b a) * T b a =
      ((∑ b, ‖T b a‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    have hterm : ∀ b : n, starRingEnd ℂ (T b a) * T b a = ((‖T b a‖ ^ 2 : ℝ) : ℂ) := by
      intro b
      rw [Complex.conj_mul']
      push_cast
      rfl
    simp_rw [hterm, ← Complex.ofReal_sum, mul_comm Complex.I]
  rw [hLHS, hRHS] at hgen
  have him := congrArg Complex.im hgen
  simpa [-Complex.ofReal_pow] using him

/-- If `S` is unitary (`Sᴴ * S = 1` and `S * Sᴴ = 1`), then `transitionMatrix S` is normal:
`Tᴴ * T = T * Tᴴ`. -/
theorem transitionMatrix_normal {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) (hS₁ : Sᴴ * S = 1) (hS₂ : S * Sᴴ = 1) :
    (transitionMatrix S)ᴴ * transitionMatrix S =
      transitionMatrix S * (transitionMatrix S)ᴴ := by
  have h1 := generalized_optical_theorem_matrix S hS₁
  have hS' : (Sᴴ)ᴴ * Sᴴ = 1 := by simpa using hS₂
  have h2 := generalized_optical_theorem_matrix Sᴴ hS'
  have hT' : transitionMatrix Sᴴ = -(transitionMatrix S)ᴴ := by
    simp [transitionMatrix]
  rw [hT', conjTranspose_neg, conjTranspose_conjTranspose] at h2
  have h2' : transitionMatrix S - (transitionMatrix S)ᴴ =
      Complex.I • (transitionMatrix S * (transitionMatrix S)ᴴ) := by
    simpa [neg_mul, mul_neg, neg_neg, sub_eq_add_neg, add_comm] using h2
  have hI : Complex.I • ((transitionMatrix S)ᴴ * transitionMatrix S) =
      Complex.I • (transitionMatrix S * (transitionMatrix S)ᴴ) :=
    h1.symm.trans h2'
  have := congrArg (fun M => (-Complex.I) • M) hI
  simpa [smul_smul, Complex.I_mul_I] using this

/-! ### 2. Hilbert-Space Bounded Operator Form -/

/-- The transition operator `T = -i (S - I)` of a bounded linear operator `S : H →L[ℂ] H`. -/
def transitionOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) : H →L[ℂ] H :=
  -Complex.I • (S - ContinuousLinearMap.id ℂ H)

/-- Decomposition `S = 1 + i • transitionOp S`. -/
theorem op_eq_id_add_I_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) :
    S = ContinuousLinearMap.id ℂ H + Complex.I • transitionOp S := by
  ext v
  simp [transitionOp, smul_smul, Complex.I_mul_I]

/-- **Generalized Optical Theorem (Hilbert Space Form)**: for any isometric bounded operator
`S : H →L[ℂ] H` (`∀ u v, ⟪S u, S v⟫ = ⟪u, v⟫`) and `T = transitionOp S`,
`⟪u, T v⟫ - ⟪T u, v⟫ = i * ⟪T u, T v⟫`. -/
theorem generalized_optical_theorem_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : H →L[ℂ] H)
    (hS : ∀ u v : H, ⟪S u, S v⟫ = ⟪u, v⟫) (u v : H) :
    ⟪u, transitionOp S v⟫ - ⟪transitionOp S u, v⟫ =
      Complex.I * ⟪transitionOp S u, transitionOp S v⟫ := by
  set T := transitionOp S
  have hSu : S u = u + Complex.I • T u := by
    have := congrFun (congrArg DFunLike.coe (op_eq_id_add_I_smul S)) u
    simpa using this
  have hSv : S v = v + Complex.I • T v := by
    have := congrFun (congrArg DFunLike.coe (op_eq_id_add_I_smul S)) v
    simpa using this
  have hiso := hS u v
  rw [hSu, hSv, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right] at hiso
  simp only [Complex.conj_I] at hiso
  have h0 : Complex.I * (⟪u, T v⟫ - ⟪T u, v⟫) + ⟪T u, T v⟫ = 0 := by
    have h1 : Complex.I * ⟪u, T v⟫ + -Complex.I * ⟪T u, v⟫ +
        -Complex.I * (Complex.I * ⟪T u, T v⟫) = 0 := by
      have h' := congrArg (fun z => z - ⟪u, v⟫) hiso
      simpa [add_assoc] using h'
    have hII : -Complex.I * Complex.I = 1 := by simp
    rw [← mul_assoc (-Complex.I), hII, one_mul] at h1
    linear_combination h1
  have h1 := congrArg (fun z => -Complex.I * z) h0
  simp only [mul_zero, mul_add, ← mul_assoc] at h1
  have hI : -Complex.I * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [hI, one_mul] at h1
  calc ⟪u, T v⟫ - ⟪T u, v⟫
      = (⟪u, T v⟫ - ⟪T u, v⟫ + -Complex.I * ⟪T u, T v⟫) + Complex.I * ⟪T u, T v⟫ := by ring
    _ = 0 + Complex.I * ⟪T u, T v⟫ := by rw [h1]
    _ = Complex.I * ⟪T u, T v⟫ := zero_add _

/-- **Diagonal Optical Theorem (Hilbert Space Form)**: for any isometric bounded operator
`S : H →L[ℂ] H` and any state `ψ : H`,
`2 * (⟪ψ, transitionOp S ψ⟫).im = ‖transitionOp S ψ‖ ^ 2`. -/
theorem optical_theorem_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : H →L[ℂ] H)
    (hS : ∀ u v : H, ⟪S u, S v⟫ = ⟪u, v⟫) (ψ : H) :
    2 * (⟪ψ, transitionOp S ψ⟫).im = ‖transitionOp S ψ‖ ^ 2 := by
  set T := transitionOp S
  have hgen := generalized_optical_theorem_hilbert S hS ψ ψ
  have hconj : ⟪T ψ, ψ⟫ = starRingEnd ℂ ⟪ψ, T ψ⟫ := (inner_conj_symm (T ψ) ψ).symm
  rw [hconj] at hgen
  have hsub : ∀ z : ℂ, z - starRingEnd ℂ z = ((2 * z.im : ℝ) : ℂ) * Complex.I :=
    fun z => by apply Complex.ext <;> simp [two_mul]
  have hLHS := hsub ⟪ψ, T ψ⟫
  have hRHS : Complex.I * ⟪T ψ, T ψ⟫ = ((‖T ψ‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    rw [inner_self_eq_norm_sq_to_K]
    apply Complex.ext <;> simp
  rw [hLHS, hRHS] at hgen
  have him := congrArg Complex.im hgen
  simpa [-Complex.ofReal_pow] using him

end OpticalTheorem

end
