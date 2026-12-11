/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Thébault's Theorem (Problem I)

This file formalizes **Thébault's first theorem** (Victor Thébault, 1938; Xerj Math `Q2500408`):

Given any parallelogram `ABCD` in the Euclidean plane, if squares are constructed either all
externally or all internally on its four sides `AB`, `BC`, `CD`, `DA`, then the centers
`O₁, O₂, O₃, O₄` of these four squares form a square concentric with `ABCD`.

## Main results

* `Thebault.squareCenter` / `Thebault.squareCenter₂`: the center of the square constructed on
  a directed segment `PQ` in `ℂ` and in `EuclideanSpace ℝ (Fin 2)`, parameterized by orientation
  `ε` (`ε ^ 2 = 1`, where `ε = 1` constructs the square on the left/CCW side and `ε = -1` on the
  right/CW side).
* `Thebault.squareVertices₂_isSquare`: verifies that the four vertices `P, Q, Q + ε • rot90 (Q - P),
  P + ε • rot90 (Q - P)` form a genuine square of side length `dist P Q` with center
  `squareCenter₂ ε P Q`.
* `Thebault.thebault_complex`: Thébault's theorem in `ℂ` (90° rotation relation between consecutive
  sides, equal side lengths, equal diagonals of length `√2` times side length, concentricity).
* `Thebault.thebault_euclidean`: Thébault's theorem in `EuclideanSpace ℝ (Fin 2)` (equal sides,
  all four interior angles right, equal perpendicular diagonals, concentricity via `midpoint ℝ`).
* `Thebault.thebault_area_sum` and `Thebault.thebault_area_diff`: the sum of the areas of the
  external and internal Thébault squares equals `dist A B ^ 2 + dist A D ^ 2`, and their
  difference equals twice the signed area of the parallelogram `ABCD`.
-/

namespace Thebault

public section

/-! ### Complex-plane formulation -/

/-- The center of the square constructed on the directed segment from `P` to `Q` in `ℂ`,
on the left (counterclockwise) side when `ε = 1` and on the right (clockwise) side when `ε = -1`. -/
noncomputable def squareCenter (ε : ℝ) (P Q : ℂ) : ℂ :=
  (P + Q) / 2 + (ε : ℂ) * (Complex.I / 2) * (Q - P)

/-- `squareCenter ε P Q` is the midpoint of both diagonals of the square with vertices
`P`, `Q`, `Q + ε * I * (Q - P)`, and `P + ε * I * (Q - P)`. -/
theorem squareCenter_eq_midpoint_diags (ε : ℝ) (P Q : ℂ) :
    squareCenter ε P Q = (P + (Q + (ε : ℂ) * Complex.I * (Q - P))) / 2 ∧
    squareCenter ε P Q = (Q + (P + (ε : ℂ) * Complex.I * (Q - P))) / 2 := by
  unfold squareCenter
  constructor <;> ring

/-- **Thébault's theorem (Problem I) in `ℂ`**:
for any parallelogram `A B C D : ℂ` (`A + C = B + D`) and consistent orientation `ε : ℝ` with
`ε ^ 2 = 1`, the centers `O₁, O₂, O₃, O₄` of the four squares constructed on `AB, BC, CD, DA`
form a square concentric with `ABCD`. -/
theorem thebault_complex {A B C D : ℂ} (hpara : A + C = B + D) {ε : ℝ} (hε : ε ^ 2 = 1) :
    let O₁ := squareCenter ε A B
    let O₂ := squareCenter ε B C
    let O₃ := squareCenter ε C D
    let O₄ := squareCenter ε D A
    (O₃ - O₂ = -(ε : ℂ) * Complex.I * (O₂ - O₁) ∧
     O₄ - O₃ = -(O₂ - O₁) ∧
     O₁ - O₄ = -(O₃ - O₂)) ∧
    (dist O₁ O₂ = dist O₂ O₃ ∧ dist O₂ O₃ = dist O₃ O₄ ∧ dist O₃ O₄ = dist O₄ O₁) ∧
    (dist O₁ O₃ = dist O₂ O₄ ∧ dist O₁ O₃ = Real.sqrt 2 * dist O₁ O₂) ∧
    ((O₁ + O₃) / 2 = (A + C) / 2 ∧ (O₂ + O₄) / 2 = (A + C) / 2) := by
  intro O₁ O₂ O₃ O₄
  have hC : C = B + D - A := by linear_combination hpara
  have hrot1 : O₃ - O₂ = -(ε : ℂ) * Complex.I * (O₂ - O₁) := by
    dsimp only [O₁, O₂, O₃, squareCenter]
    rw [hC]
    rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
      · push_cast
        linear_combination ((D - B) / 2) * Complex.I_sq
  have hrot2 : O₄ - O₃ = -(O₂ - O₁) := by
    dsimp only [O₁, O₂, O₃, O₄, squareCenter]
    rw [hC]; ring
  have hrot3 : O₁ - O₄ = -(O₃ - O₂) := by
    dsimp only [O₁, O₂, O₃, O₄, squareCenter]
    rw [hC]; ring
  have hnorm_coeff : ‖-(ε : ℂ) * Complex.I‖ = 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hεabs : |ε| ^ 2 = 1 := by rw [sq_abs]; exact hε
    nlinarith [abs_nonneg ε]
  have hnorm1 : ‖O₃ - O₂‖ = ‖O₂ - O₁‖ := by
    rw [hrot1, norm_mul, hnorm_coeff, one_mul]
  have hnorm2 : ‖O₄ - O₃‖ = ‖O₂ - O₁‖ := by
    rw [hrot2, norm_neg]
  have hnorm3 : ‖O₁ - O₄‖ = ‖O₂ - O₁‖ := by
    rw [hrot3, norm_neg, hnorm1]
  have hd12_23 : dist O₁ O₂ = dist O₂ O₃ := by
    rw [dist_comm O₁ O₂, dist_comm O₂ O₃, dist_eq_norm, dist_eq_norm, hnorm1]
  have hd23_34 : dist O₂ O₃ = dist O₃ O₄ := by
    rw [dist_comm O₂ O₃, dist_comm O₃ O₄, dist_eq_norm, dist_eq_norm, hnorm1, hnorm2]
  have hd34_41 : dist O₃ O₄ = dist O₄ O₁ := by
    rw [dist_comm O₃ O₄, dist_comm O₄ O₁, dist_eq_norm, dist_eq_norm, hnorm2, hnorm3]
  have hdiag1 : O₃ - O₁ = (1 - (ε : ℂ) * Complex.I) * (O₂ - O₁) := by
    have : O₃ - O₁ = (O₃ - O₂) + (O₂ - O₁) := by ring
    rw [this, hrot1]; ring
  have hdiag2 : O₄ - O₂ = (-1 - (ε : ℂ) * Complex.I) * (O₂ - O₁) := by
    have : O₄ - O₂ = (O₄ - O₃) + (O₃ - O₂) := by ring
    rw [this, hrot2, hrot1]; ring
  have hnorm_1m : ‖(1 : ℂ) - (ε : ℂ) * Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : ((1 : ℂ) - (ε : ℂ) * Complex.I).re = 1 := by simp
    have him : ((1 : ℂ) - (ε : ℂ) * Complex.I).im = -ε := by simp
    rw [hre, him]
    congr 1
    nlinarith [hε]
  have hnorm_m1m : ‖(-1 : ℂ) - (ε : ℂ) * Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : ((-1 : ℂ) - (ε : ℂ) * Complex.I).re = -1 := by simp
    have him : ((-1 : ℂ) - (ε : ℂ) * Complex.I).im = -ε := by simp
    rw [hre, him]
    congr 1
    nlinarith [hε]
  have hdiag_len : dist O₁ O₃ = Real.sqrt 2 * dist O₁ O₂ := by
    rw [dist_comm O₁ O₃, dist_comm O₁ O₂, dist_eq_norm, dist_eq_norm, hdiag1, norm_mul, hnorm_1m]
  have hdiag_eq : dist O₁ O₃ = dist O₂ O₄ := by
    rw [hdiag_len, dist_comm O₂ O₄, dist_comm O₁ O₂, dist_eq_norm, dist_eq_norm, hdiag2, norm_mul,
      hnorm_m1m]
  have hmid1 : (O₁ + O₃) / 2 = (A + C) / 2 := by
    dsimp only [O₁, O₃, squareCenter]
    rw [hC]; ring
  have hmid2 : (O₂ + O₄) / 2 = (A + C) / 2 := by
    dsimp only [O₂, O₄, squareCenter]
    rw [hC]; ring
  exact ⟨⟨hrot1, hrot2, hrot3⟩, ⟨hd12_23, hd23_34, hd34_41⟩, ⟨hdiag_eq, hdiag_len⟩, ⟨hmid1, hmid2⟩⟩

/-! ### Euclidean plane `EuclideanSpace ℝ (Fin 2)` formulation -/

/-- Counterclockwise 90° rotation `(x, y) ↦ (-y, x)` in `EuclideanSpace ℝ (Fin 2)`. -/
def rot90 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, x 0]

/-- The center of the square constructed on the directed segment from `P` to `Q` in
`EuclideanSpace ℝ (Fin 2)`, on the left (counterclockwise) side when `ε = 1` and on the
right (clockwise) side when `ε = -1`. -/
noncomputable def squareCenter₂ (ε : ℝ) (P Q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (P + Q) + (ε / 2 : ℝ) • rot90 (Q - P)

private lemma norm_sq_eq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma inner_eq_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Fin.sum_univ_two, star_trivial]
  ring

private lemma rot90_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    rot90 x 0 = -x 1 := rfl

private lemma rot90_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    rot90 x 1 = x 0 := rfl

private lemma rot90_neg (x : EuclideanSpace ℝ (Fin 2)) :
    rot90 (-x) = -rot90 x := by
  ext i
  fin_cases i
  · change -((-x) 1) = -(rot90 x 0); simp [rot90_apply_zero]
  · change (-x) 0 = -(rot90 x 1); simp [rot90_apply_one]

/-- Verification that for any directed segment `PQ` and `ε ^ 2 = 1`, the four vertices
`P, Q, R, S` where `R = Q + ε • rot90 (Q - P)` and `S = P + ε • rot90 (Q - P)` form a square
of side length `dist P Q` whose center (midpoint of both diagonals) is `squareCenter₂ ε P Q`. -/
theorem squareVertices₂_isSquare {ε : ℝ} (hε : ε ^ 2 = 1) (P Q : EuclideanSpace ℝ (Fin 2)) :
    let R := Q + ε • rot90 (Q - P)
    let S := P + ε • rot90 (Q - P)
    (dist P Q = dist Q R ∧ dist Q R = dist R S ∧ dist R S = dist S P) ∧
    (inner ℝ (Q - P) (R - Q) = 0 ∧ inner ℝ (R - Q) (S - R) = 0 ∧
     inner ℝ (S - R) (P - S) = 0 ∧ inner ℝ (P - S) (Q - P) = 0) ∧
    (midpoint ℝ P R = squareCenter₂ ε P Q ∧ midpoint ℝ Q S = squareCenter₂ ε P Q) := by
  intro R S
  have hRQ : R - Q = ε • rot90 (Q - P) := by dsimp only [R]; abel
  have hSR : S - R = -(Q - P) := by dsimp only [R, S]; abel
  have hPS : P - S = -(ε • rot90 (Q - P)) := by dsimp only [S]; abel
  have hnorm_rot : ‖ε • rot90 (Q - P)‖ = ‖Q - P‖ := by
    have hsq : ‖ε • rot90 (Q - P)‖ ^ 2 = ‖Q - P‖ ^ 2 := by
      rw [norm_sq_eq_coords, norm_sq_eq_coords]
      simp only [PiLp.smul_apply, smul_eq_mul, rot90_apply_zero, rot90_apply_one, PiLp.sub_apply]
      linear_combination ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) * hε
    nlinarith [norm_nonneg (ε • rot90 (Q - P)), norm_nonneg (Q - P)]
  have hd1 : dist P Q = dist Q R := by
    rw [dist_comm P Q, dist_comm Q R, dist_eq_norm, dist_eq_norm, hRQ, hnorm_rot]
  have hd2 : dist Q R = dist R S := by
    rw [dist_comm Q R, dist_comm R S, dist_eq_norm, dist_eq_norm, hRQ, hSR, norm_neg, hnorm_rot]
  have hd3 : dist R S = dist S P := by
    rw [dist_comm R S, dist_comm S P, dist_eq_norm, dist_eq_norm, hSR, hPS, norm_neg, norm_neg,
      hnorm_rot]
  have horth : inner ℝ (Q - P) (ε • rot90 (Q - P)) = 0 := by
    rw [inner_eq_coords]
    simp only [PiLp.smul_apply, smul_eq_mul, rot90_apply_zero, rot90_apply_one, PiLp.sub_apply]
    ring
  have ha1 : inner ℝ (Q - P) (R - Q) = 0 := by rw [hRQ]; exact horth
  have ha2 : inner ℝ (R - Q) (S - R) = 0 := by
    rw [hRQ, hSR, inner_neg_right, real_inner_comm, horth, neg_zero]
  have ha3 : inner ℝ (S - R) (P - S) = 0 := by
    rw [hSR, hPS, inner_neg_left, inner_neg_right, neg_neg, horth]
  have ha4 : inner ℝ (P - S) (Q - P) = 0 := by
    rw [hPS, inner_neg_left, real_inner_comm, horth, neg_zero]
  have hmid1 : midpoint ℝ P R = squareCenter₂ ε P Q := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    ext i
    dsimp only [R, squareCenter₂]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hmid2 : midpoint ℝ Q S = squareCenter₂ ε P Q := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    ext i
    dsimp only [S, squareCenter₂]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact ⟨⟨hd1, hd2, hd3⟩, ⟨ha1, ha2, ha3, ha4⟩, ⟨hmid1, hmid2⟩⟩

/-- **Thébault's theorem (Problem I) in `EuclideanSpace ℝ (Fin 2)`**:
for any parallelogram `A B C D` (`A + C = B + D`) and consistent orientation `ε : ℝ` with
`ε ^ 2 = 1`, the centers `O₁, O₂, O₃, O₄` of the four squares constructed on `AB, BC, CD, DA`
form a square concentric with `ABCD` (equal side lengths, all four angles right, equal
perpendicular diagonals, and shared center). -/
theorem thebault_euclidean {A B C D : EuclideanSpace ℝ (Fin 2)} (hpara : A + C = B + D)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    let O₁ := squareCenter₂ ε A B
    let O₂ := squareCenter₂ ε B C
    let O₃ := squareCenter₂ ε C D
    let O₄ := squareCenter₂ ε D A
    (dist O₁ O₂ = dist O₂ O₃ ∧ dist O₂ O₃ = dist O₃ O₄ ∧ dist O₃ O₄ = dist O₄ O₁) ∧
    (inner ℝ (O₂ - O₁) (O₃ - O₂) = 0 ∧ inner ℝ (O₃ - O₂) (O₄ - O₃) = 0 ∧
     inner ℝ (O₄ - O₃) (O₁ - O₄) = 0 ∧ inner ℝ (O₁ - O₄) (O₂ - O₁) = 0) ∧
    (dist O₁ O₃ = dist O₂ O₄ ∧ inner ℝ (O₃ - O₁) (O₄ - O₂) = 0) ∧
    (midpoint ℝ O₁ O₃ = midpoint ℝ A C ∧ midpoint ℝ O₂ O₄ = midpoint ℝ A C) := by
  intro O₁ O₂ O₃ O₄
  have hC : C = B + D - A := by
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x i) hpara
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  have hDC : D - C = -(B - A) := by rw [hC]; abel
  have hCB : C - B = -(A - D) := by rw [hC]; abel
  have hrot1 : O₃ - O₂ = (-ε) • rot90 (O₂ - O₁) := by
    ext i
    fin_cases i
    · change (O₃ - O₂) 0 = ((-ε) • rot90 (O₂ - O₁)) 0
      dsimp only [O₁, O₂, O₃, squareCenter₂]
      rw [hDC, hC]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        rot90_neg, rot90_apply_zero, rot90_apply_one]
      linear_combination ((B 0 - D 0) / 2) * hε
    · change (O₃ - O₂) 1 = ((-ε) • rot90 (O₂ - O₁)) 1
      dsimp only [O₁, O₂, O₃, squareCenter₂]
      rw [hDC, hC]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        rot90_neg, rot90_apply_zero, rot90_apply_one]
      linear_combination ((B 1 - D 1) / 2) * hε
  have hrot2 : O₄ - O₃ = -(O₂ - O₁) := by
    dsimp only [O₁, O₂, O₃, O₄, squareCenter₂]
    rw [hDC, hCB, rot90_neg, rot90_neg, hC]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  have hrot3 : O₁ - O₄ = -(O₃ - O₂) := by
    dsimp only [O₁, O₂, O₃, O₄, squareCenter₂]
    rw [hDC, hCB, rot90_neg, rot90_neg, hC]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  have hnorm_rot : ‖O₃ - O₂‖ = ‖O₂ - O₁‖ := by
    have hsq : ‖O₃ - O₂‖ ^ 2 = ‖O₂ - O₁‖ ^ 2 := by
      rw [hrot1, norm_sq_eq_coords, norm_sq_eq_coords]
      simp only [PiLp.smul_apply, smul_eq_mul, rot90_apply_zero, rot90_apply_one]
      linear_combination (((O₂ - O₁) 0) ^ 2 + ((O₂ - O₁) 1) ^ 2) * hε
    nlinarith [norm_nonneg (O₃ - O₂), norm_nonneg (O₂ - O₁)]
  have hd1 : dist O₁ O₂ = dist O₂ O₃ := by
    rw [dist_comm O₁ O₂, dist_comm O₂ O₃, dist_eq_norm, dist_eq_norm, hnorm_rot]
  have hd2 : dist O₂ O₃ = dist O₃ O₄ := by
    rw [dist_comm O₂ O₃, dist_comm O₃ O₄, dist_eq_norm, dist_eq_norm, hrot2, norm_neg, hnorm_rot]
  have hd3 : dist O₃ O₄ = dist O₄ O₁ := by
    rw [dist_comm O₃ O₄, dist_comm O₄ O₁, dist_eq_norm, dist_eq_norm, hrot2, hrot3, norm_neg,
      norm_neg, hnorm_rot]
  have ha1 : inner ℝ (O₂ - O₁) (O₃ - O₂) = 0 := by
    rw [hrot1, inner_eq_coords]
    simp only [PiLp.smul_apply, smul_eq_mul, rot90_apply_zero, rot90_apply_one]
    ring
  have ha2 : inner ℝ (O₃ - O₂) (O₄ - O₃) = 0 := by
    rw [hrot2, inner_neg_right, real_inner_comm, ha1, neg_zero]
  have ha3 : inner ℝ (O₄ - O₃) (O₁ - O₄) = 0 := by
    rw [hrot2, hrot3, inner_neg_left, inner_neg_right, neg_neg, ha1]
  have ha4 : inner ℝ (O₁ - O₄) (O₂ - O₁) = 0 := by
    rw [hrot3, inner_neg_left, real_inner_comm, ha1, neg_zero]
  have hdiag_eq : dist O₁ O₃ = dist O₂ O₄ := by
    let u := O₃ - O₂
    let v := O₂ - O₁
    have h13 : O₃ - O₁ = u + v := by dsimp only [u, v]; abel
    have h24 : O₄ - O₂ = u - v := by
      have : O₄ - O₂ = (O₄ - O₃) + (O₃ - O₂) := by abel
      rw [this, hrot2]; dsimp only [u, v]; abel
    rw [dist_comm O₁ O₃, dist_comm O₂ O₄, dist_eq_norm, dist_eq_norm]
    have hsq : ‖O₃ - O₁‖ ^ 2 = ‖O₄ - O₂‖ ^ 2 := by
      rw [h13, h24, norm_add_sq_real u v, norm_sub_sq_real u v, real_inner_comm v u]
      have huv : inner ℝ v u = 0 := ha1
      rw [huv]; ring
    nlinarith [norm_nonneg (O₃ - O₁), norm_nonneg (O₄ - O₂)]
  have hdiag_orth : inner ℝ (O₃ - O₁) (O₄ - O₂) = 0 := by
    let u := O₃ - O₂
    let v := O₂ - O₁
    have h13 : O₃ - O₁ = u + v := by dsimp only [u, v]; abel
    have h24 : O₄ - O₂ = u - v := by
      have : O₄ - O₂ = (O₄ - O₃) + (O₃ - O₂) := by abel
      rw [this, hrot2]; dsimp only [u, v]; abel
    rw [h13, h24, inner_add_left u v (u - v), inner_sub_right u u v, inner_sub_right v u v,
      real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v, real_inner_comm v u]
    have hnu : ‖u‖ = ‖v‖ := hnorm_rot
    rw [hnu]; ring
  have hmid1 : midpoint ℝ O₁ O₃ = midpoint ℝ A C := by
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
    dsimp only [O₁, O₃, squareCenter₂]
    rw [hDC, rot90_neg, hC]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  have hmid2 : midpoint ℝ O₂ O₄ = midpoint ℝ A C := by
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
    dsimp only [O₂, O₄, squareCenter₂]
    rw [hCB, rot90_neg, hC]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  exact ⟨⟨hd1, hd2, hd3⟩, ⟨ha1, ha2, ha3, ha4⟩, ⟨hdiag_eq, hdiag_orth⟩, ⟨hmid1, hmid2⟩⟩

/-! ### Area identities for the external and internal Thébault squares -/

/-- The sum of the areas of the two Thébault squares (`ε = -1` and `ε = 1`) built on a
parallelogram `ABCD` equals `dist A B ^ 2 + dist A D ^ 2`. -/
theorem thebault_area_sum {A B C D : EuclideanSpace ℝ (Fin 2)} (hpara : A + C = B + D) :
    dist (squareCenter₂ (-1) A B) (squareCenter₂ (-1) B C) ^ 2 +
    dist (squareCenter₂ 1 A B) (squareCenter₂ 1 B C) ^ 2 =
      dist A B ^ 2 + dist A D ^ 2 := by
  have hC : C = B + D - A := by
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x i) hpara
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    norm_sq_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords]
  dsimp only [squareCenter₂]
  rw [hC]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    rot90_apply_zero, rot90_apply_one]
  ring

/-- The difference of the areas of the two Thébault squares (`ε = -1` minus `ε = 1`) built on a
parallelogram `ABCD` equals twice the signed area `(B₀ - A₀)(D₁ - A₁) - (B₁ - A₁)(D₀ - A₀)` of
the parallelogram `ABCD`. -/
theorem thebault_area_diff {A B C D : EuclideanSpace ℝ (Fin 2)} (hpara : A + C = B + D) :
    dist (squareCenter₂ (-1) A B) (squareCenter₂ (-1) B C) ^ 2 -
    dist (squareCenter₂ 1 A B) (squareCenter₂ 1 B C) ^ 2 =
      2 * ((B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0)) := by
  have hC : C = B + D - A := by
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x i) hpara
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  rw [dist_eq_norm, dist_eq_norm, norm_sq_eq_coords, norm_sq_eq_coords]
  dsimp only [squareCenter₂]
  rw [hC]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    rot90_apply_zero, rot90_apply_one]
  ring

end

end Thebault
