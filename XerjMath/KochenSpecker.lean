module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic

/-!
# Kochen–Specker Theorem (Peres–Mermin Magic Square)

This file formalizes the **Kochen–Specker theorem** (Q528955) via the **Peres–Mermin
magic square** of 9 two-qubit Pauli observables on `ℂ⁴` (indexed by `Fin 2 × Fin 2`).

## Main results

- `KochenSpecker.magicSquare`: the 3×3 grid of 4×4 Hermitian involutive observables:
  - Row 0: `X ⊗ I`, `I ⊗ X`, `X ⊗ X`
  - Row 1: `I ⊗ Y`, `Y ⊗ I`, `Y ⊗ Y`
  - Row 2: `X ⊗ Y`, `Y ⊗ X`, `Z ⊗ Z`
- `KochenSpecker.magicSquare_hermitian_involutive`: every entry is Hermitian and involutive.
- `KochenSpecker.magicSquare_row_comm` and `KochenSpecker.magicSquare_col_comm`: entries in
  the same row or column pairwise commute.
- `KochenSpecker.magicSquare_row_prod` and `KochenSpecker.magicSquare_col_prod`: every row
  product is `+I`, columns `0, 1` have product `+I`, and column `2` has product `-I`.
- `KochenSpecker.kochen_specker_peres_mermin`: no noncontextual valuation `v` respecting
  products of commuting observables (`v (A * B) = v A * v B`), `v 1 = 1`, and `v (-1) = -1`
  can exist.
-/

namespace KochenSpecker

open Matrix Kronecker

public section

/-- Pauli-X matrix `σ_x = [[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli-Y matrix `σ_y = [[0, -i], [i, 0]]`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli-Z matrix `σ_z = [[1, 0], [0, -1]]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The 3×3 Peres–Mermin magic square of 4×4 two-qubit Pauli observables. -/
def magicSquare (i j : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  match i, j with
  | 0, 0 => pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | 0, 1 => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX
  | 0, 2 => pauliX ⊗ₖ pauliX
  | 1, 0 => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliY
  | 1, 1 => pauliY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | 1, 2 => pauliY ⊗ₖ pauliY
  | 2, 0 => pauliX ⊗ₖ pauliY
  | 2, 1 => pauliY ⊗ₖ pauliX
  | 2, 2 => pauliZ ⊗ₖ pauliZ

end

private lemma kronecker_mul_mixed (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (A₁ ⊗ₖ B₁) * (A₂ ⊗ₖ B₂) = (A₁ * A₂) ⊗ₖ (B₁ * B₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma kronecker_one_one :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp

private lemma kronecker_isHermitian {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, kroneckerMap_apply, star_mul']
  have h1 : star (A i₂ i₁) = A i₁ i₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i₁) i₂
  have h2 : star (B j₂ j₁) = B j₁ j₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.eq j₁) j₂
  rw [h1, h2, mul_comm]

private lemma pauliX_herm : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

private lemma pauliY_herm : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

private lemma pauliZ_herm : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

private lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]

private lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply]

private lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply]

private lemma pauli_xy : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]

private lemma pauli_yx : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]

private lemma pauli_yz : pauliY * pauliZ = Complex.I • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ, pauliX, Matrix.mul_apply]

private lemma pauli_zy : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ, pauliX, Matrix.mul_apply]

private lemma pauli_zx : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX, pauliY, Matrix.mul_apply]

private lemma pauli_xz : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX, pauliY, Matrix.mul_apply]

/-- Every observable in the Peres–Mermin magic square is Hermitian and involutive (`M² = 1`). -/
public theorem magicSquare_hermitian_involutive (i j : Fin 3) :
    (magicSquare i j).IsHermitian ∧ magicSquare i j * magicSquare i j = 1 := by
  have h1h : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := Matrix.isHermitian_one
  fin_cases i <;> fin_cases j <;>
    simp only [magicSquare, kronecker_mul_mixed, pauliX_sq, pauliY_sq, pauliZ_sq,
      Matrix.one_mul, kronecker_one_one, and_true]
  · exact kronecker_isHermitian pauliX_herm h1h
  · exact kronecker_isHermitian h1h pauliX_herm
  · exact kronecker_isHermitian pauliX_herm pauliX_herm
  · exact kronecker_isHermitian h1h pauliY_herm
  · exact kronecker_isHermitian pauliY_herm h1h
  · exact kronecker_isHermitian pauliY_herm pauliY_herm
  · exact kronecker_isHermitian pauliX_herm pauliY_herm
  · exact kronecker_isHermitian pauliY_herm pauliX_herm
  · exact kronecker_isHermitian pauliZ_herm pauliZ_herm

/-- Any two observables in the same row of the Peres–Mermin magic square commute. -/
public theorem magicSquare_row_comm (i j₁ j₂ : Fin 3) :
    magicSquare i j₁ * magicSquare i j₂ = magicSquare i j₂ * magicSquare i j₁ := by
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [magicSquare, kronecker_mul_mixed, Matrix.one_mul, Matrix.mul_one,
      pauliX_sq, pauliY_sq, pauliZ_sq, pauli_xy, pauli_yx, pauli_yz, pauli_zy,
      pauli_zx, pauli_xz] <;>
    (ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply])

/-- Any two observables in the same column of the Peres–Mermin magic square commute. -/
public theorem magicSquare_col_comm (i₁ i₂ j : Fin 3) :
    magicSquare i₁ j * magicSquare i₂ j = magicSquare i₂ j * magicSquare i₁ j := by
  fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp only [magicSquare, kronecker_mul_mixed, Matrix.one_mul, Matrix.mul_one,
      pauliX_sq, pauliY_sq, pauliZ_sq, pauli_xy, pauli_yx, pauli_yz, pauli_zy,
      pauli_zx, pauli_xz]
  all_goals (ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply])

/-- The product of the three observables in every row of the Peres–Mermin magic square is `+I`. -/
public theorem magicSquare_row_prod (i : Fin 3) :
    magicSquare i 0 * magicSquare i 1 * magicSquare i 2 = 1 := by
  fin_cases i
  · simp only [magicSquare, kronecker_mul_mixed, Matrix.mul_one, Matrix.one_mul,
      pauliX_sq, kronecker_one_one]
  · simp only [magicSquare, kronecker_mul_mixed, Matrix.mul_one, Matrix.one_mul,
      pauliY_sq, kronecker_one_one]
  · simp only [magicSquare, kronecker_mul_mixed, pauli_xy, pauli_yx]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [kroneckerMap_apply, pauliZ]

/-- The column products of the Peres–Mermin magic square are `+I`, `+I`, and `-I`. -/
public theorem magicSquare_col_prod :
    (magicSquare 0 0 * magicSquare 1 0 * magicSquare 2 0 = 1) ∧
    (magicSquare 0 1 * magicSquare 1 1 * magicSquare 2 1 = 1) ∧
    (magicSquare 0 2 * magicSquare 1 2 * magicSquare 2 2 = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [magicSquare, kronecker_mul_mixed, Matrix.mul_one, Matrix.one_mul,
      pauliX_sq, pauliY_sq, kronecker_one_one]
  · simp only [magicSquare, kronecker_mul_mixed, Matrix.mul_one, Matrix.one_mul,
      pauliX_sq, pauliY_sq, kronecker_one_one]
  · simp only [magicSquare, kronecker_mul_mixed, pauli_xy]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [kroneckerMap_apply, pauliZ]

/-- **Kochen–Specker theorem (Peres–Mermin)**: there exists NO noncontextual valuation
`v : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → ℤ` satisfying `v 1 = 1`, `v (-1) = -1`,
and multiplicativity `v (A * B) = v A * v B` on commuting observables. -/
public theorem kochen_specker_peres_mermin
    (v : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → ℤ)
    (hv_one : v 1 = 1)
    (hv_neg_one : v (-1) = -1)
    (hv_mul : ∀ A B, A * B = B * A → v (A * B) = v A * v B) :
    False := by
  have hrow : ∀ i : Fin 3,
      v (magicSquare i 0) * v (magicSquare i 1) * v (magicSquare i 2) = 1 := by
    intro i
    have hcomm01 : magicSquare i 0 * magicSquare i 1 = magicSquare i 1 * magicSquare i 0 :=
      magicSquare_row_comm i 0 1
    have hcomm012 : (magicSquare i 0 * magicSquare i 1) * magicSquare i 2 =
        magicSquare i 2 * (magicSquare i 0 * magicSquare i 1) := by
      calc (magicSquare i 0 * magicSquare i 1) * magicSquare i 2
          = magicSquare i 0 * (magicSquare i 1 * magicSquare i 2) := Matrix.mul_assoc _ _ _
        _ = magicSquare i 0 * (magicSquare i 2 * magicSquare i 1) := by
            rw [magicSquare_row_comm i 1 2]
        _ = (magicSquare i 0 * magicSquare i 2) * magicSquare i 1 := (Matrix.mul_assoc _ _ _).symm
        _ = (magicSquare i 2 * magicSquare i 0) * magicSquare i 1 := by
            rw [magicSquare_row_comm i 0 2]
        _ = magicSquare i 2 * (magicSquare i 0 * magicSquare i 1) := Matrix.mul_assoc _ _ _
    rw [← hv_mul _ _ hcomm01, ← hv_mul _ _ hcomm012, magicSquare_row_prod i, hv_one]
  have hcol : ∀ j : Fin 3,
      v (magicSquare 0 j) * v (magicSquare 1 j) * v (magicSquare 2 j) =
        v (magicSquare 0 j * magicSquare 1 j * magicSquare 2 j) := by
    intro j
    have hcomm01 : magicSquare 0 j * magicSquare 1 j = magicSquare 1 j * magicSquare 0 j :=
      magicSquare_col_comm 0 1 j
    have hcomm012 : (magicSquare 0 j * magicSquare 1 j) * magicSquare 2 j =
        magicSquare 2 j * (magicSquare 0 j * magicSquare 1 j) := by
      calc (magicSquare 0 j * magicSquare 1 j) * magicSquare 2 j
          = magicSquare 0 j * (magicSquare 1 j * magicSquare 2 j) := Matrix.mul_assoc _ _ _
        _ = magicSquare 0 j * (magicSquare 2 j * magicSquare 1 j) := by
            rw [magicSquare_col_comm 1 2 j]
        _ = (magicSquare 0 j * magicSquare 2 j) * magicSquare 1 j := (Matrix.mul_assoc _ _ _).symm
        _ = (magicSquare 2 j * magicSquare 0 j) * magicSquare 1 j := by
            rw [magicSquare_col_comm 0 2 j]
        _ = magicSquare 2 j * (magicSquare 0 j * magicSquare 1 j) := Matrix.mul_assoc _ _ _
    rw [← hv_mul _ _ hcomm01, ← hv_mul _ _ hcomm012]
  obtain ⟨hc0, hc1, hc2⟩ := magicSquare_col_prod
  have hprod_rows :
      (v (magicSquare 0 0) * v (magicSquare 0 1) * v (magicSquare 0 2)) *
      (v (magicSquare 1 0) * v (magicSquare 1 1) * v (magicSquare 1 2)) *
      (v (magicSquare 2 0) * v (magicSquare 2 1) * v (magicSquare 2 2)) = 1 := by
    rw [hrow 0, hrow 1, hrow 2]; norm_num
  have hprod_cols :
      (v (magicSquare 0 0) * v (magicSquare 1 0) * v (magicSquare 2 0)) *
      (v (magicSquare 0 1) * v (magicSquare 1 1) * v (magicSquare 2 1)) *
      (v (magicSquare 0 2) * v (magicSquare 1 2) * v (magicSquare 2 2)) = -1 := by
    rw [hcol 0, hcol 1, hcol 2, hc0, hc1, hc2, hv_one, hv_neg_one]; norm_num
  linarith [show (v (magicSquare 0 0) * v (magicSquare 0 1) * v (magicSquare 0 2)) *
      (v (magicSquare 1 0) * v (magicSquare 1 1) * v (magicSquare 1 2)) *
      (v (magicSquare 2 0) * v (magicSquare 2 1) * v (magicSquare 2 2)) =
      (v (magicSquare 0 0) * v (magicSquare 1 0) * v (magicSquare 2 0)) *
      (v (magicSquare 0 1) * v (magicSquare 1 1) * v (magicSquare 2 1)) *
      (v (magicSquare 0 2) * v (magicSquare 1 2) * v (magicSquare 2 2)) by ring]

end KochenSpecker
