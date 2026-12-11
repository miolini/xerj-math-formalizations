module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Finsler–Hadwiger Theorem

This file formalizes the **Finsler–Hadwiger theorem** (Q15895894) in both the complex plane `ℂ`
and the 2-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)`.

## Main results

Given two positively oriented squares `ABCD` and `AB'C'D'` sharing vertex `A`, with centers
`Q₁ = midpoint ℝ A C` and `Q₃ = midpoint ℝ A C'`, and midpoints `Q₂ = midpoint ℝ B D'` and
`Q₄ = midpoint ℝ D B'`:
- `FinslerHadwiger.finsler_hadwiger_complex`: `Q₁Q₂Q₃Q₄` is a square in `ℂ` with side length
  `dist B B' / 2`, area `(dist B B') ^ 2 / 4`, and orthogonal diagonals of length `dist B B' / √2`.
- `FinslerHadwiger.finsler_hadwiger_euclidean`: the same theorem in `EuclideanSpace ℝ (Fin 2)`.
-/

namespace FinslerHadwiger

public section

/-- A quadrilateral `P₁P₂P₃P₄` in an inner product space is a square if all four sides have equal
length and all four consecutive side vectors are orthogonal. -/
def IsSquare {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P₁ P₂ P₃ P₄ : V) : Prop :=
  dist P₁ P₂ = dist P₂ P₃ ∧ dist P₂ P₃ = dist P₃ P₄ ∧ dist P₃ P₄ = dist P₄ P₁ ∧
    inner ℝ (P₂ - P₁) (P₃ - P₂) = 0 ∧
    inner ℝ (P₃ - P₂) (P₄ - P₃) = 0 ∧
    inner ℝ (P₄ - P₃) (P₁ - P₄) = 0 ∧
    inner ℝ (P₁ - P₄) (P₂ - P₁) = 0

/-- Counterclockwise 90° rotation in `EuclideanSpace ℝ (Fin 2)`. -/
def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-v 1, v 0]

/-- `ABCD` is a positively oriented square in `ℂ` if `C - B = i * (B - A)` and
`D - A = i * (B - A)`. -/
def IsPosSquareℂ (A B C D : ℂ) : Prop :=
  C = B + Complex.I * (B - A) ∧ D = A + Complex.I * (B - A)

/-- `ABCD` is a positively oriented square in `EuclideanSpace ℝ (Fin 2)` if
`C - B = rot90 (B - A)` and `D - A = rot90 (B - A)`. -/
def IsPosSquareEuc (A B C D : EuclideanSpace ℝ (Fin 2)) : Prop :=
  C = B + rot90 (B - A) ∧ D = A + rot90 (B - A)

end

private lemma inner_complex_mul_I (z : ℂ) : inner ℝ (Complex.I * z) z = 0 := by
  simp [Complex.inner, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

private lemma norm_complex_mul_I (z : ℂ) : ‖Complex.I * z‖ = ‖z‖ := by
  simp [Complex.norm_I]

/-- **Finsler–Hadwiger theorem in `ℂ`**: for two positively oriented squares `ABCD` and `AB'C'D'`
sharing vertex `A`, the centers `Q₁, Q₃` and the midpoints `Q₂, Q₄` of `BD'` and `DB'` form a
square `Q₁Q₂Q₃Q₄` with side length `dist B B' / 2`, area `(dist B B') ^ 2 / 4`, and orthogonal
diagonals of length `dist B B' / √2`. -/
public theorem finsler_hadwiger_complex {A B C D B' C' D' : ℂ}
    (h1 : IsPosSquareℂ A B C D) (h2 : IsPosSquareℂ A B' C' D') :
    let Q₁ := midpoint ℝ A C
    let Q₂ := midpoint ℝ B D'
    let Q₃ := midpoint ℝ A C'
    let Q₄ := midpoint ℝ D B'
    IsSquare Q₁ Q₂ Q₃ Q₄ ∧
      dist Q₁ Q₂ = dist B B' / 2 ∧
      (dist Q₁ Q₂) ^ 2 = (dist B B') ^ 2 / 4 ∧
      dist Q₁ Q₃ = dist B B' / Real.sqrt 2 ∧
      dist Q₂ Q₄ = dist B B' / Real.sqrt 2 ∧
      inner ℝ (Q₃ - Q₁) (Q₄ - Q₂) = 0 := by
  rcases h1 with ⟨rfl, rfl⟩
  rcases h2 with ⟨rfl, rfl⟩
  intro Q₁ Q₂ Q₃ Q₄
  have hQ₁ : Q₁ = (A + (B + Complex.I * (B - A))) / 2 := by
    simp only [Q₁, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    push_cast; ring
  have hQ₂ : Q₂ = (B + (A + Complex.I * (B' - A))) / 2 := by
    simp only [Q₂, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    push_cast; ring
  have hQ₃ : Q₃ = (A + (B' + Complex.I * (B' - A))) / 2 := by
    simp only [Q₃, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    push_cast; ring
  have hQ₄ : Q₄ = ((A + Complex.I * (B - A)) + B') / 2 := by
    simp only [Q₄, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    push_cast; ring
  have hs1 : Q₂ - Q₁ = Complex.I * ((B' - B) / 2) := by rw [hQ₁, hQ₂]; ring
  have hs2 : Q₃ - Q₂ = (B' - B) / 2 := by rw [hQ₂, hQ₃]; ring
  have hs3 : Q₄ - Q₃ = -(Complex.I * ((B' - B) / 2)) := by rw [hQ₃, hQ₄]; ring
  have hs4 : Q₁ - Q₄ = -((B' - B) / 2) := by rw [hQ₄, hQ₁]; ring
  have hd1 : Q₃ - Q₁ = (1 + Complex.I) * ((B' - B) / 2) := by rw [hQ₁, hQ₃]; ring
  have hd2 : Q₄ - Q₂ = (1 - Complex.I) * ((B' - B) / 2) := by rw [hQ₂, hQ₄]; ring
  have hnorm_half : ‖(B' - B) / 2‖ = dist B B' / 2 := by
    rw [dist_eq_norm, norm_sub_rev, div_eq_inv_mul, norm_mul, norm_inv, Complex.norm_ofNat]
    ring
  have hnorm_s1 : dist Q₁ Q₂ = dist B B' / 2 := by
    rw [dist_eq_norm, norm_sub_rev, hs1, norm_complex_mul_I, hnorm_half]
  have hnorm_s2 : dist Q₂ Q₃ = dist B B' / 2 := by
    rw [dist_eq_norm, norm_sub_rev, hs2, hnorm_half]
  have hnorm_s3 : dist Q₃ Q₄ = dist B B' / 2 := by
    rw [dist_eq_norm, norm_sub_rev, hs3, norm_neg, norm_complex_mul_I, hnorm_half]
  have hnorm_s4 : dist Q₄ Q₁ = dist B B' / 2 := by
    rw [dist_eq_norm, norm_sub_rev, hs4, norm_neg, hnorm_half]
  have h12 : inner ℝ (Q₂ - Q₁) (Q₃ - Q₂) = 0 := by
    rw [hs1, hs2, inner_complex_mul_I]
  have h23 : inner ℝ (Q₃ - Q₂) (Q₄ - Q₃) = 0 := by
    rw [hs2, hs3, inner_neg_right, real_inner_comm, inner_complex_mul_I, neg_zero]
  have h34 : inner ℝ (Q₄ - Q₃) (Q₁ - Q₄) = 0 := by
    rw [hs3, hs4, inner_neg_left, inner_neg_right, neg_neg, inner_complex_mul_I]
  have h41 : inner ℝ (Q₁ - Q₄) (Q₂ - Q₁) = 0 := by
    rw [hs4, hs1, inner_neg_left, real_inner_comm, inner_complex_mul_I, neg_zero]
  have hnorm_1pI : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    norm_num
  have hnorm_1mI : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    norm_num
  have hdiag1 : dist Q₁ Q₃ = dist B B' / Real.sqrt 2 := by
    rw [dist_eq_norm, norm_sub_rev, hd1, norm_mul, hnorm_1pI, hnorm_half]
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq]
    rw [Real.sq_sqrt (by norm_num)]; ring
  have hdiag2 : dist Q₂ Q₄ = dist B B' / Real.sqrt 2 := by
    rw [dist_eq_norm, norm_sub_rev, hd2, norm_mul, hnorm_1mI, hnorm_half]
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq]
    rw [Real.sq_sqrt (by norm_num)]; ring
  have hdiag_perp : inner ℝ (Q₃ - Q₁) (Q₄ - Q₂) = 0 := by
    have hid : Q₃ - Q₁ = Complex.I * (Q₄ - Q₂) := by
      rw [hd1, hd2]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hid, inner_complex_mul_I]
  refine ⟨⟨?_, ?_, ?_, h12, h23, h34, h41⟩, hnorm_s1, ?_, hdiag1, hdiag2, hdiag_perp⟩
  · rw [hnorm_s1, hnorm_s2]
  · rw [hnorm_s2, hnorm_s3]
  · rw [hnorm_s3, hnorm_s4]
  · rw [hnorm_s1]; ring

private lemma rot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : (rot90 v) 0 = -v 1 := rfl
private lemma rot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : (rot90 v) 1 = v 0 := rfl

private lemma inner_rot90_self (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ (rot90 v) v = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [rot90_apply_zero, rot90_apply_one]
  ring

private lemma norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, rot90_apply_zero, rot90_apply_one,
    Real.norm_eq_abs, sq_abs, neg_sq]
  ring

private lemma rot90_add (u v : EuclideanSpace ℝ (Fin 2)) : rot90 (u + v) = rot90 u + rot90 v := by
  ext i
  fin_cases i
  · simp [rot90_apply_zero]; ring
  · simp [rot90_apply_one]

private lemma rot90_sub (u v : EuclideanSpace ℝ (Fin 2)) : rot90 (u - v) = rot90 u - rot90 v := by
  ext i
  fin_cases i
  · simp [rot90_apply_zero]; ring
  · simp [rot90_apply_one]

private lemma rot90_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (c • v) = c • rot90 v := by
  ext i
  fin_cases i <;> simp [rot90_apply_zero, rot90_apply_one]

private lemma rot90_rot90 (v : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 v) = -v := by
  ext i
  fin_cases i <;> simp [rot90_apply_zero, rot90_apply_one]

/-- **Finsler–Hadwiger theorem in `EuclideanSpace ℝ (Fin 2)`**: for two positively oriented squares
`ABCD` and `AB'C'D'` sharing vertex `A`, the centers `Q₁, Q₃` and the midpoints `Q₂, Q₄` of
`BD'` and `DB'` form a square `Q₁Q₂Q₃Q₄` with side length `dist B B' / 2`, area
`(dist B B') ^ 2 / 4`, and orthogonal diagonals of length `dist B B' / √2`. -/
public theorem finsler_hadwiger_euclidean {A B C D B' C' D' : EuclideanSpace ℝ (Fin 2)}
    (h1 : IsPosSquareEuc A B C D) (h2 : IsPosSquareEuc A B' C' D') :
    let Q₁ := midpoint ℝ A C
    let Q₂ := midpoint ℝ B D'
    let Q₃ := midpoint ℝ A C'
    let Q₄ := midpoint ℝ D B'
    IsSquare Q₁ Q₂ Q₃ Q₄ ∧
      dist Q₁ Q₂ = dist B B' / 2 ∧
      (dist Q₁ Q₂) ^ 2 = (dist B B') ^ 2 / 4 ∧
      dist Q₁ Q₃ = dist B B' / Real.sqrt 2 ∧
      dist Q₂ Q₄ = dist B B' / Real.sqrt 2 ∧
      inner ℝ (Q₃ - Q₁) (Q₄ - Q₂) = 0 := by
  rcases h1 with ⟨rfl, rfl⟩
  rcases h2 with ⟨rfl, rfl⟩
  intro Q₁ Q₂ Q₃ Q₄
  have hQ₁ : Q₁ = (2 : ℝ)⁻¹ • (A + (B + rot90 (B - A))) := by
    simp only [Q₁, midpoint_eq_smul_add, invOf_eq_inv]
  have hQ₂ : Q₂ = (2 : ℝ)⁻¹ • (B + (A + rot90 (B' - A))) := by
    simp only [Q₂, midpoint_eq_smul_add, invOf_eq_inv]
  have hQ₃ : Q₃ = (2 : ℝ)⁻¹ • (A + (B' + rot90 (B' - A))) := by
    simp only [Q₃, midpoint_eq_smul_add, invOf_eq_inv]
  have hQ₄ : Q₄ = (2 : ℝ)⁻¹ • ((A + rot90 (B - A)) + B') := by
    simp only [Q₄, midpoint_eq_smul_add, invOf_eq_inv]
  let w : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (B' - B)
  have hs1 : Q₂ - Q₁ = rot90 w := by
    rw [hQ₁, hQ₂]
    ext i
    fin_cases i <;> simp [w, rot90_apply_zero, rot90_apply_one] <;> ring
  have hs2 : Q₃ - Q₂ = w := by
    rw [hQ₂, hQ₃]
    ext i
    fin_cases i <;> simp [w, rot90_apply_zero, rot90_apply_one] <;> ring
  have hs3 : Q₄ - Q₃ = -rot90 w := by
    rw [hQ₃, hQ₄]
    ext i
    fin_cases i <;> simp [w, rot90_apply_zero, rot90_apply_one] <;> ring
  have hs4 : Q₁ - Q₄ = -w := by
    rw [hQ₄, hQ₁]
    ext i
    fin_cases i <;> simp [w, rot90_apply_zero, rot90_apply_one] <;> ring
  have hd1 : Q₃ - Q₁ = w + rot90 w := by
    calc Q₃ - Q₁ = (Q₃ - Q₂) + (Q₂ - Q₁) := by abel
      _ = w + rot90 w := by rw [hs2, hs1]
  have hd2 : Q₄ - Q₂ = w - rot90 w := by
    calc Q₄ - Q₂ = (Q₄ - Q₃) + (Q₃ - Q₂) := by abel
      _ = w - rot90 w := by rw [hs3, hs2]; abel
  have hnorm_w : ‖w‖ = dist B B' / 2 := by
    rw [dist_eq_norm, norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    ring
  have hnorm_s1 : dist Q₁ Q₂ = dist B B' / 2 := by
    rw [dist_eq_norm, norm_sub_rev, hs1, norm_rot90, hnorm_w]
  have hnorm_s2 : dist Q₂ Q₃ = dist B B' / 2 := by
    rw [dist_eq_norm, norm_sub_rev, hs2, hnorm_w]
  have hnorm_s3 : dist Q₃ Q₄ = dist B B' / 2 := by
    rw [dist_eq_norm, norm_sub_rev, hs3, norm_neg, norm_rot90, hnorm_w]
  have hnorm_s4 : dist Q₄ Q₁ = dist B B' / 2 := by
    rw [dist_eq_norm, norm_sub_rev, hs4, norm_neg, hnorm_w]
  have h12 : inner ℝ (Q₂ - Q₁) (Q₃ - Q₂) = 0 := by
    rw [hs1, hs2, inner_rot90_self]
  have h23 : inner ℝ (Q₃ - Q₂) (Q₄ - Q₃) = 0 := by
    rw [hs2, hs3, inner_neg_right, real_inner_comm, inner_rot90_self, neg_zero]
  have h34 : inner ℝ (Q₄ - Q₃) (Q₁ - Q₄) = 0 := by
    rw [hs3, hs4, inner_neg_left, inner_neg_right, neg_neg, inner_rot90_self]
  have h41 : inner ℝ (Q₁ - Q₄) (Q₂ - Q₁) = 0 := by
    rw [hs4, hs1, inner_neg_left, real_inner_comm, inner_rot90_self, neg_zero]
  have hnorm_diag1_sq : ‖w + rot90 w‖ ^ 2 = 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, norm_rot90, real_inner_comm, inner_rot90_self]
    ring
  have hnorm_diag2_sq : ‖w - rot90 w‖ ^ 2 = 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_rot90, real_inner_comm, inner_rot90_self]
    ring
  have hdiag_calc : Real.sqrt (2 * ‖w‖ ^ 2) = dist B B' / Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _), hnorm_w]
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq]
    rw [Real.sq_sqrt (by norm_num)]; ring
  have hdiag1 : dist Q₁ Q₃ = dist B B' / Real.sqrt 2 := by
    rw [dist_eq_norm, norm_sub_rev, hd1, ← Real.sqrt_sq (norm_nonneg _), hnorm_diag1_sq, hdiag_calc]
  have hdiag2 : dist Q₂ Q₄ = dist B B' / Real.sqrt 2 := by
    rw [dist_eq_norm, norm_sub_rev, hd2, ← Real.sqrt_sq (norm_nonneg _), hnorm_diag2_sq, hdiag_calc]
  have hdiag_perp : inner ℝ (Q₃ - Q₁) (Q₄ - Q₂) = 0 := by
    have hcomm : inner ℝ w (rot90 w) = 0 := by rw [real_inner_comm, inner_rot90_self]
    rw [hd1, hd2, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_rot90,
      inner_rot90_self, hcomm]
    ring
  refine ⟨⟨?_, ?_, ?_, h12, h23, h34, h41⟩, hnorm_s1, ?_, hdiag1, hdiag2, hdiag_perp⟩
  · rw [hnorm_s1, hnorm_s2]
  · rw [hnorm_s2, hnorm_s3]
  · rw [hnorm_s3, hnorm_s4]
  · rw [hnorm_s1]; ring

end FinslerHadwiger
