module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# De Gua's theorem and its `n`-dimensional generalization

This file proves De Gua's theorem (`Q1202608` in the Xerj Math observatory) for right-corner
tetrahedra in any real inner product space `E` (including `EuclideanSpace ℝ (Fin 3)`), as well
as its full `n`-dimensional generalization for right-corner simplices via Gram determinants.

Main results:

* `DeGua.triangleArea`: the area of a triangle `P Q R` in a real inner product space `E`,
  `(1 / 2) * √(‖Q - P‖² * ‖R - P‖² - ⟪Q - P, R - P⟫²)`.
* `DeGua.de_gua_3d`: **De Gua's theorem** — if `A - O`, `B - O`, `C - O` are pairwise
  orthogonal, then `triangleArea A B C ^ 2 = triangleArea O A B ^ 2 + triangleArea O B C ^ 2 +
  triangleArea O C A ^ 2`.
* `DeGua.de_gua_3d_dist`: explicit edge-length form in terms of `dist O A`, `dist O B`,
  `dist O C`.
* `DeGua.gram`: the Gram matrix `⟪w i, w j⟫` of a family of vectors `w : Fin k → E`.
* `DeGua.det_diagonal_add_const`: closed-form determinant of `diagonal d + const c`.
* `DeGua.de_gua_gram_nd`: **`n`-dimensional De Gua's theorem** (Gram determinant form) — for
  `n + 1` pairwise orthogonal vectors `v : Fin (n + 1) → E`, the Gram determinant of the
  slanted facet `fun i : Fin n => v i.succ - v 0` equals the sum of the Gram determinants of
  the `n + 1` orthogonal coordinate facets `fun i : Fin n => v (k.succAbove i)`.
* `DeGua.simplexVolSq` & `DeGua.de_gua_simplex_nd`: **`n`-dimensional De Gua's theorem**
  in terms of squared `n`-dimensional simplex volumes `(1 / (n!)²) * det (Gram)`.
-/

namespace DeGua

section Triangle3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public section

/-- The area of triangle `P Q R` in a real inner product space `E`, given by
`(1 / 2) * √(‖Q - P‖² * ‖R - P‖² - ⟪Q - P, R - P⟫²)`. -/
noncomputable def triangleArea (P Q R : E) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (‖Q - P‖ ^ 2 * ‖R - P‖ ^ 2 - (inner ℝ (Q - P) (R - P)) ^ 2)

/-- The squared area of triangle `P Q R` equals
`(1 / 4) * (‖Q - P‖² * ‖R - P‖² - ⟪Q - P, R - P⟫²)`. -/
theorem triangleArea_sq (P Q R : E) :
    triangleArea P Q R ^ 2 =
      (1 / 4 : ℝ) * (‖Q - P‖ ^ 2 * ‖R - P‖ ^ 2 - (inner ℝ (Q - P) (R - P)) ^ 2) := by
  have hcs : (inner ℝ (Q - P) (R - P)) ^ 2 ≤ ‖Q - P‖ ^ 2 * ‖R - P‖ ^ 2 := by
    have h := abs_real_inner_le_norm (Q - P) (R - P)
    have hsq : |inner ℝ (Q - P) (R - P)| ^ 2 ≤ (‖Q - P‖ * ‖R - P‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  unfold triangleArea
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-- **De Gua's theorem** in any real inner product space `E` (in particular
`EuclideanSpace ℝ (Fin 3)`): for a right-corner tetrahedron `O A B C` whose three edges from
`O` are pairwise orthogonal, the square of the area of the slanted face `ABC` equals the sum
of the squares of the areas of the three right-angled faces `OAB`, `OBC`, `OCA`. -/
theorem de_gua_3d {O A B C : E}
    (hAB : inner ℝ (A - O) (B - O) = 0)
    (hBC : inner ℝ (B - O) (C - O) = 0)
    (hCA : inner ℝ (C - O) (A - O) = 0) :
    triangleArea A B C ^ 2 =
      triangleArea O A B ^ 2 + triangleArea O B C ^ 2 + triangleArea O C A ^ 2 := by
  set u : E := A - O
  set v : E := B - O
  set w : E := C - O
  have hBA : inner ℝ v u = 0 := by rw [real_inner_comm]; exact hAB
  have hCB : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hBC
  have hAC : inner ℝ u w = 0 := by rw [real_inner_comm]; exact hCA
  have hB_A : B - A = v - u := by dsimp only [u, v]; abel
  have hC_A : C - A = w - u := by dsimp only [u, w]; abel
  have hnorm_BA : ‖B - A‖ ^ 2 = ‖v‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [hB_A, norm_sub_sq_real, hBA]; ring
  have hnorm_CA : ‖C - A‖ ^ 2 = ‖w‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [hC_A, norm_sub_sq_real, hCA]; ring
  have hinner_BC : inner ℝ (B - A) (C - A) = ‖u‖ ^ 2 := by
    rw [hB_A, hC_A, inner_sub_left, inner_sub_right v, inner_sub_right u,
      hBC, hBA, hAC, real_inner_self_eq_norm_sq]
    ring
  rw [triangleArea_sq A B C, triangleArea_sq O A B, triangleArea_sq O B C, triangleArea_sq O C A,
    hnorm_BA, hnorm_CA, hinner_BC]
  change (1 / 4 : ℝ) * ((‖v‖ ^ 2 + ‖u‖ ^ 2) * (‖w‖ ^ 2 + ‖u‖ ^ 2) - (‖u‖ ^ 2) ^ 2) =
    (1 / 4 : ℝ) * (‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2) +
    (1 / 4 : ℝ) * (‖v‖ ^ 2 * ‖w‖ ^ 2 - (inner ℝ v w) ^ 2) +
    (1 / 4 : ℝ) * (‖w‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ w u) ^ 2)
  rw [hAB, hBC, hCA]
  ring

/-- Edge-length form of **De Gua's theorem**: for a right-corner tetrahedron `O A B C`,
`triangleArea A B C ^ 2 = (a * b / 2) ^ 2 + (b * c / 2) ^ 2 + (c * a / 2) ^ 2`,
where `a = dist O A`, `b = dist O B`, `c = dist O C`. -/
theorem de_gua_3d_dist {O A B C : E}
    (hAB : inner ℝ (A - O) (B - O) = 0)
    (hBC : inner ℝ (B - O) (C - O) = 0)
    (hCA : inner ℝ (C - O) (A - O) = 0) :
    triangleArea A B C ^ 2 =
      (dist O A * dist O B / 2) ^ 2 +
      (dist O B * dist O C / 2) ^ 2 +
      (dist O C * dist O A / 2) ^ 2 := by
  rw [de_gua_3d hAB hBC hCA, triangleArea_sq O A B, triangleArea_sq O B C, triangleArea_sq O C A,
    hAB, hBC, hCA, dist_comm O A, dist_comm O B, dist_comm O C,
    dist_eq_norm, dist_eq_norm, dist_eq_norm]
  ring

end

end Triangle3D

section HigherDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public section

/-- The Gram matrix `G_{ij} = ⟪w i, w j⟫` of a finite family of vectors `w : Fin k → E`. -/
def gram {k : ℕ} (w : Fin k → E) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => inner ℝ (w i) (w j)

/-- Squared `k`-dimensional volume of the simplex spanned by `0` and `w : Fin k → E`,
defined via the Gram determinant as `(1 / (k! : ℝ) ^ 2) * det (gram w)`. -/
noncomputable def simplexVolSq {k : ℕ} (w : Fin k → E) : ℝ :=
  (1 / ((Nat.factorial k : ℝ) ^ 2)) * (gram w).det

/-- Closed-form determinant of a diagonal matrix plus a constant rank-1 matrix:
`det (diagonal d + const c) = ∏ i, d i + c * ∑ k, ∏ i ∈ univ.erase k, d i`. -/
theorem det_diagonal_add_const : ∀ {n : ℕ} (d : Fin n → ℝ) (c : ℝ),
    (Matrix.diagonal d + Matrix.of (fun _ _ => c)).det =
      (∏ i : Fin n, d i) + c * ∑ k : Fin n, ∏ i ∈ Finset.univ.erase k, d i
  | 0, _, _ => by simp
  | n + 1, d, c => by
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal d + Matrix.of (fun _ _ => c)
    let r₁ : Fin (n + 1) → ℝ := fun j => if j = 0 then d 0 else 0
    let r₂ : Fin (n + 1) → ℝ := fun _ => c
    have hrow0 : M 0 = r₁ + r₂ := by
      ext j
      simp only [M, r₁, r₂, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply, Pi.add_apply]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    have hsplit : M.det = (M.updateRow 0 r₁).det + (M.updateRow 0 r₂).det := by
      have h1 : M = M.updateRow 0 (r₁ + r₂) := by
        rw [← hrow0, Matrix.updateRow_eq_self]
      conv_lhs => rw [h1]
      exact Matrix.det_updateRow_add M 0 r₁ r₂
    -- First determinant: row 0 is `(d 0, 0, ..., 0)`
    have hdet1 : (M.updateRow 0 r₁).det =
        d 0 * ((∏ i : Fin n, d i.succ) + c * ∑ k : Fin n, ∏ i ∈ Finset.univ.erase k, d i.succ) := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have htail : ∀ j : Fin n,
          (-1 : ℝ) ^ (j.succ : ℕ) * (M.updateRow 0 r₁) 0 j.succ *
            ((M.updateRow 0 r₁).submatrix Fin.succ j.succ.succAbove).det = 0 := by
        intro j
        simp [r₁]
      rw [Finset.sum_eq_zero (fun j _ => htail j), add_zero]
      simp only [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, r₁, ↓reduceIte]
      congr 1
      have hsub : (M.updateRow 0 r₁).submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
          Matrix.diagonal (d ∘ Fin.succ) + Matrix.of (fun _ _ => c) := by
        ext i j
        simp [M, Matrix.submatrix_apply, Matrix.diagonal_apply, Fin.succ_inj]
      rw [hsub]
      exact det_diagonal_add_const (d ∘ Fin.succ) c
    -- Second determinant: row 0 is `(c, c, ..., c)`; subtract row 0 from rows `1..n` to get upper triangular
    have hdet2 : (M.updateRow 0 r₂).det = c * ∏ i : Fin n, d i.succ := by
      let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun i j => if i = 0 then c else if i = j then d i else 0
      -- `M.updateRow 0 r₂` is obtained from `B` by adding row `0` to each row `i ≠ 0`,
      -- equivalently `M.updateRow 0 r₂ = E * B` where `E` is unit lower triangular!
      let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun i j => if i = j then 1 else if j = 0 then 1 else 0
      have hEB : E * B = M.updateRow 0 r₂ := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        by_cases hi : i = 0
        · subst hi
          have h0 : ∀ k : Fin n, E 0 k.succ * B k.succ j = 0 := by
            intro k; simp [E, Ne.symm (Fin.succ_ne_zero k)]
          rw [Finset.sum_eq_zero (fun k _ => h0 k), add_zero]
          simp [E, B, r₂]
        · obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi
          have hsum : ∑ k : Fin n, E i'.succ k.succ * B k.succ j = B i'.succ j := by
            rw [Finset.sum_eq_single i']
            · simp [E]
            · intro k _ hki
              have : i'.succ ≠ k.succ := fun h => hki (Fin.succ_injective _ h).symm
              simp [E, this]
            · intro h; exact absurd (Finset.mem_univ i') h
          rw [hsum]
          simp only [E, B, M, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, one_mul,
            Matrix.updateRow_ne (Fin.succ_ne_zero i'), Matrix.add_apply, Matrix.diagonal_apply]
          ring
      have hE_tri : E.IsLowerTriangular := by
        intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hij
        simp [E, hne, hj0]
      have hB_tri : B.BlockTriangular id := by
        intro i j hij
        have hlt : j < i := hij
        have hne : i ≠ j := ne_of_gt hlt
        have hi0 : i ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hlt
        simp [B, hi0, hne]
      rw [← hEB, Matrix.det_mul, Matrix.det_of_isLowerTriangular E hE_tri,
        Matrix.det_of_isUpperTriangular hB_tri]
      have hE_prod : ∏ i : Fin (n + 1), E i i = 1 :=
        Finset.prod_eq_one fun i _ => by simp [E]
      rw [hE_prod, one_mul, Fin.prod_univ_succ]
      simp [B]
    rw [hsplit, hdet1, hdet2, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have herase0 : ∏ i ∈ Finset.univ.erase (0 : Fin (n + 1)), d i = ∏ i : Fin n, d i.succ := by
      symm
      refine Finset.prod_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
      · intro i _; simp [Fin.succ_ne_zero]
      · intro _ _ _ _ h; exact Fin.succ_injective _ h
      · intro b hb
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
        obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hb
        exact ⟨k, Finset.mem_univ k, rfl⟩
      · intro i _; rfl
    have herase_succ : ∀ k : Fin n,
        ∏ i ∈ Finset.univ.erase k.succ, d i = d 0 * ∏ i ∈ Finset.univ.erase k, d i.succ := by
      intro k
      have h0mem : (0 : Fin (n + 1)) ∈ Finset.univ.erase k.succ := by
        simp [Ne.symm (Fin.succ_ne_zero k)]
      rw [← Finset.mul_prod_erase _ _ h0mem]
      congr 1
      symm
      refine Finset.prod_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
        exact ⟨Fin.succ_ne_zero i, fun h => hi (Fin.succ_injective _ h)⟩
      · intro _ _ _ _ h; exact Fin.succ_injective _ h
      · intro b hb
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
        obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hb.1
        exact ⟨i, Finset.mem_erase.mpr ⟨fun h => hb.2 (congrArg Fin.succ h), Finset.mem_univ i⟩, rfl⟩
      · intro i _; rfl
    rw [herase0]
    simp_rw [herase_succ]
    rw [← Finset.mul_sum]
    ring

/-- **`n`-dimensional De Gua's theorem** (Gram determinant form):
for `n + 1` pairwise orthogonal vectors `v : Fin (n + 1) → E` in a real inner product space `E`,
the Gram determinant of the slanted facet spanned by `{v i.succ - v 0 | i : Fin n}` equals the
sum of the Gram determinants of the `n + 1` orthogonal coordinate facets spanned by
`{v (k.succAbove i) | i : Fin n}` for `k : Fin (n + 1)`. -/
theorem de_gua_gram_nd {n : ℕ} {v : Fin (n + 1) → E}
    (horth : ∀ i j : Fin (n + 1), i ≠ j → inner ℝ (v i) (v j) = 0) :
    (gram (fun i : Fin n => v i.succ - v 0)).det =
      ∑ k : Fin (n + 1), (gram (fun i : Fin n => v (k.succAbove i))).det := by
  -- Slanted facet Gram matrix is `diagonal (fun i => ‖v i.succ‖²) + const ‖v 0‖²`
  have hslanted : gram (fun i : Fin n => v i.succ - v 0) =
      Matrix.diagonal (fun i : Fin n => ‖v i.succ‖ ^ 2) +
        Matrix.of (fun _ _ => ‖v 0‖ ^ 2) := by
    ext i j
    simp only [gram, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_apply,
      inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
      horth _ 0 (Fin.succ_ne_zero _), horth 0 _ (Fin.succ_ne_zero _).symm]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
      simp [hij, horth _ _ hne]
  -- Each coordinate facet Gram matrix is diagonal with entries `‖v (k.succAbove i)‖²`
  have hfacet : ∀ k : Fin (n + 1),
      (gram (fun i : Fin n => v (k.succAbove i))).det =
        ∏ i : Fin n, ‖v (k.succAbove i)‖ ^ 2 := by
    intro k
    have hdiag : gram (fun i : Fin n => v (k.succAbove i)) =
        Matrix.diagonal (fun i : Fin n => ‖v (k.succAbove i)‖ ^ 2) := by
      ext i j
      simp only [gram, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : k.succAbove i ≠ k.succAbove j := fun h => hij (Fin.succAbove_right_injective h)
        simp [hij, horth _ _ hne]
    rw [hdiag, Matrix.det_diagonal]
  rw [hslanted, det_diagonal_add_const]
  simp_rw [hfacet]
  rw [Fin.sum_univ_succ]
  have h0 : ∏ i : Fin n, ‖v ((0 : Fin (n + 1)).succAbove i)‖ ^ 2 =
      ∏ i : Fin n, ‖v i.succ‖ ^ 2 := rfl
  rw [h0]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod : ∏ i : Fin n, ‖v (k.succ.succAbove i)‖ ^ 2 =
      ‖v 0‖ ^ 2 * ∏ i ∈ Finset.univ.erase k, ‖v i.succ‖ ^ 2 := by
    have hbij1 : ∏ i : Fin n, ‖v (k.succ.succAbove i)‖ ^ 2 =
        ∏ j ∈ Finset.univ.erase k.succ, ‖v j‖ ^ 2 := by
      refine Finset.prod_bij (fun i _ => k.succ.succAbove i) ?_ ?_ ?_ ?_
      · intro i _; simp [Fin.succAbove_ne]
      · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨i, Finset.mem_univ i, rfl⟩
      · intro i _; rfl
    rw [hbij1]
    have h0mem : (0 : Fin (n + 1)) ∈ Finset.univ.erase k.succ := by
      simp [Ne.symm (Fin.succ_ne_zero k)]
    rw [← Finset.mul_prod_erase _ _ h0mem]
    congr 1
    symm
    refine Finset.prod_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      exact ⟨Fin.succ_ne_zero i, fun h => hi (Fin.succ_injective _ h)⟩
    · intro _ _ _ _ h; exact Fin.succ_injective _ h
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hb.1
      exact ⟨i, Finset.mem_erase.mpr ⟨fun h => hb.2 (congrArg Fin.succ h), Finset.mem_univ i⟩, rfl⟩
    · intro i _; rfl
  exact hprod.symm

/-- **`n`-dimensional De Gua's theorem** (squared simplex volume form):
for `n + 1` pairwise orthogonal vectors `v : Fin (n + 1) → E`, the squared `n`-dimensional
volume of the slanted simplex `conv {v 0, ..., v n}` equals the sum of the squared
`n`-dimensional volumes of the `n + 1` orthogonal coordinate facets. -/
theorem de_gua_simplex_nd {n : ℕ} {v : Fin (n + 1) → E}
    (horth : ∀ i j : Fin (n + 1), i ≠ j → inner ℝ (v i) (v j) = 0) :
    simplexVolSq (fun i : Fin n => v i.succ - v 0) =
      ∑ k : Fin (n + 1), simplexVolSq (fun i : Fin n => v (k.succAbove i)) := by
  simp only [simplexVolSq, ← Finset.mul_sum, de_gua_gram_nd horth]

end

end HigherDim

end DeGua
