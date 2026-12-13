module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Principal Axis Theorem

This file formalizes the **Principal Axis Theorem** for real symmetric matrices
`A : Matrix (Fin n) (Fin n) ℝ` (`A.IsHermitian`) and their associated quadratic forms
`quadForm A x = ∑ i, ∑ j, x i * A i j * x j`.

We prove:
1. `principal_axis_theorem`: there exist a special orthogonal matrix `P : Matrix (Fin n) (Fin n) ℝ`
   (`Pᵀ * P = 1`, `P * Pᵀ = 1`, `P.det = 1`) and real eigenvalues `lam : Fin n → ℝ` such that
   `Pᵀ * A * P = Matrix.diagonal lam` and `quadForm A (P *ᵥ y) = ∑ i, lam i * (y i) ^ 2` for all
   `y : Fin n → ℝ`.
2. `principal_axis_ellipsoid`: if `A` is positive definite (`A.PosDef`), then every eigenvalue
   `lam i` is strictly positive and with principal semi-axes `a i = 1 / √(lam i)`, the level
   quadric `{x | quadForm A x = 1}` is transformed by `P` into the canonical ellipsoid
   `∑ i, (y i / a i) ^ 2 = 1`.
-/

@[expose] public section

namespace PrincipalAxisTheorem

open Matrix

/-- Quadratic form associated to a real matrix `A`: `Q(x) = ∑ i, ∑ j, x i * A i j * x j`. -/
def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- `quadForm A x` equals `dotProduct x (A *ᵥ x)`. -/
theorem quadForm_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm A x = dotProduct x (A *ᵥ x) := by
  simp only [quadForm, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Congruence identity for quadratic forms: `quadForm A (P *ᵥ y) = quadForm (Pᵀ * A * P) y`. -/
theorem quadForm_mulVec {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    quadForm A (P *ᵥ y) = quadForm (Pᵀ * A * P) y := by
  rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct]
  have hPy : (P *ᵥ y) ᵥ* A = y ᵥ* (Pᵀ * A) := by
    rw [← vecMul_transpose, vecMul_vecMul]
  rw [dotProduct_mulVec, hPy, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec]

/-- Quadratic form of a diagonal matrix is a sum of squares weighted by the diagonal entries. -/
theorem quadForm_diagonal {n : ℕ} (lam : Fin n → ℝ) (y : Fin n → ℝ) :
    quadForm (Matrix.diagonal lam) y = ∑ i, lam i * (y i) ^ 2 := by
  simp only [quadForm, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Principal Axis Theorem**:
for any real symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ` (`A.IsHermitian`), there exist a
special orthogonal matrix `P : Matrix (Fin n) (Fin n) ℝ` (`Pᵀ * P = 1`, `P * Pᵀ = 1`, `P.det = 1`)
and real eigenvalues `lam : Fin n → ℝ` such that `Pᵀ * A * P = Matrix.diagonal lam` and
`quadForm A (P *ᵥ y) = ∑ i, lam i * (y i) ^ 2` for all `y : Fin n → ℝ`. -/
theorem principal_axis_theorem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧ P.det = 1 ∧
      Pᵀ * A * P = Matrix.diagonal lam ∧
      ∀ y : Fin n → ℝ, quadForm A (P *ᵥ y) = ∑ i, lam i * (y i) ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hA.eigenvalues
  have hU_mem : U ∈ unitaryGroup (Fin n) ℝ := hA.eigenvectorUnitary.prop
  have hUtU : Uᵀ * U = 1 := by
    have h1 := (mem_unitaryGroup_iff').mp hU_mem
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h1
  have hUUt : U * Uᵀ = 1 := by
    have h1 := (mem_unitaryGroup_iff).mp hU_mem
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h1
  have h_diag : Uᵀ * A * U = Matrix.diagonal lam := by
    have hspec := hA.spectral_theorem
    have hspec' : A = U * Matrix.diagonal lam * Uᵀ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hspec
    calc
      Uᵀ * A * U = Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U := by rw [hspec']
      _ = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hdet_sq : U.det * U.det = 1 := by
    calc
      U.det * U.det = Uᵀ.det * U.det := by rw [Matrix.det_transpose]
      _ = (Uᵀ * U).det := by rw [← Matrix.det_mul]
      _ = 1 := by rw [hUtU, Matrix.det_one]
  rcases mul_self_eq_one_iff.mp hdet_sq with hdet_pos | hdet_neg
  · refine ⟨U, lam, hUtU, hUUt, hdet_pos, h_diag, fun y => ?_⟩
    rw [quadForm_mulVec, h_diag, quadForm_diagonal]
  · cases n with
    | zero =>
      have hdet0 : U.det = 1 := Matrix.det_isEmpty
      linarith
    | succ m =>
      let sgn : Fin (m + 1) → ℝ := fun j => if j = 0 then -1 else 1
      let D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal sgn
      let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U * D₀
      have hD₀_T : D₀ᵀ = D₀ := Matrix.diagonal_transpose sgn
      have hD₀_sq : D₀ * D₀ = 1 := by
        rw [← Matrix.diagonal_one]
        simp only [D₀, Matrix.diagonal_mul_diagonal]
        congr 1
        ext i
        dsimp [sgn]
        split_ifs <;> norm_num
      have hD₀_det : D₀.det = -1 := by
        rw [Matrix.det_diagonal]
        simp [sgn]
      have hPtP : Pᵀ * P = 1 := by
        calc
          Pᵀ * P = (D₀ᵀ * Uᵀ) * (U * D₀) := by simp [P, Matrix.transpose_mul]
          _ = D₀ * (Uᵀ * U) * D₀ := by rw [hD₀_T]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hUtU, Matrix.mul_one, hD₀_sq]
      have hPPt : P * Pᵀ = 1 := by
        calc
          P * Pᵀ = (U * D₀) * (D₀ᵀ * Uᵀ) := by simp [P, Matrix.transpose_mul]
          _ = U * (D₀ * D₀) * Uᵀ := by rw [hD₀_T]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hD₀_sq, Matrix.mul_one, hUUt]
      have hP_det : P.det = 1 := by
        calc
          P.det = U.det * D₀.det := Matrix.det_mul U D₀
          _ = (-1) * (-1) := by rw [hdet_neg, hD₀_det]
          _ = 1 := by norm_num
      have hP_diag : Pᵀ * A * P = Matrix.diagonal lam := by
        calc
          Pᵀ * A * P = (D₀ᵀ * Uᵀ) * A * (U * D₀) := by simp [P, Matrix.transpose_mul]
          _ = D₀ * (Uᵀ * A * U) * D₀ := by rw [hD₀_T]; simp only [Matrix.mul_assoc]
          _ = D₀ * Matrix.diagonal lam * D₀ := by rw [h_diag]
          _ = Matrix.diagonal (fun i => sgn i * lam i * sgn i) := by
            simp [D₀, Matrix.diagonal_mul_diagonal]
          _ = Matrix.diagonal lam := by
            congr 1; ext i; dsimp [sgn]; split_ifs <;> ring
      refine ⟨P, lam, hPtP, hPPt, hP_det, hP_diag, fun y => ?_⟩
      rw [quadForm_mulVec, hP_diag, quadForm_diagonal]

/-- **Principal Axis Theorem (ellipsoid canonical form for positive-definite matrices)**:
if `A : Matrix (Fin n) (Fin n) ℝ` is positive definite (`A.PosDef`), then in the special orthogonal
frame `P` from `principal_axis_theorem`, every eigenvalue `lam i` is strictly positive and with
principal semi-axes `a i = 1 / √(lam i)`, the level quadric `{x | quadForm A x = 1}` is
characterized by `∑ i, (y i / a i) ^ 2 = 1` where `x = P *ᵥ y`. -/
theorem principal_axis_ellipsoid {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧ P.det = 1 ∧
      (∀ i, 0 < lam i) ∧
      (∀ y : Fin n → ℝ,
        quadForm A (P *ᵥ y) = 1 ↔ ∑ i, (y i / (1 / Real.sqrt (lam i))) ^ 2 = 1) ∧
      (∀ x : Fin n → ℝ,
        quadForm A x = 1 ↔ ∑ i, ((Pᵀ *ᵥ x) i / (1 / Real.sqrt (lam i))) ^ 2 = 1) := by
  rcases principal_axis_theorem hA.isHermitian with ⟨P, lam, hPtP, hPPt, hPdet, _, hQ⟩
  have hlam_pos : ∀ i, 0 < lam i := by
    intro i
    let e : Fin n → ℝ := Pi.single i 1
    have he_ne : P *ᵥ e ≠ 0 := by
      intro h0
      have h1 : Pᵀ *ᵥ (P *ᵥ e) = 0 := by rw [h0, mulVec_zero]
      rw [mulVec_mulVec, hPtP, one_mulVec] at h1
      have h1i := congrFun h1 i
      simp [e] at h1i
    have hpos : 0 < quadForm A (P *ᵥ e) := by
      have hf_ne : Finsupp.equivFunOnFinite.symm (P *ᵥ e) ≠ 0 :=
        fun h => he_ne (by ext i; simpa using congrArg (fun f => f i) h)
      simpa [quadForm, Finsupp.sum_fintype] using hA.2 hf_ne
    rw [hQ e] at hpos
    simpa [e, Pi.single_apply] using hpos
  have h_eq_sum : ∀ y : Fin n → ℝ,
      quadForm A (P *ᵥ y) = ∑ i, (y i / (1 / Real.sqrt (lam i))) ^ 2 := by
    intro y
    rw [hQ y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_div_eq_mul_div, div_one, mul_pow, Real.sq_sqrt (le_of_lt (hlam_pos i)), mul_comm]
  refine ⟨P, lam, hPtP, hPPt, hPdet, hlam_pos, ?_, ?_⟩
  · intro y
    rw [h_eq_sum y]
  · intro x
    have hx : P *ᵥ (Pᵀ *ᵥ x) = x := by rw [mulVec_mulVec, hPPt, one_mulVec]
    conv_lhs => rw [← hx]
    rw [h_eq_sum (Pᵀ *ᵥ x)]

end PrincipalAxisTheorem
