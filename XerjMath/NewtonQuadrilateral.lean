/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Newton's Theorem on Tangential Quadrilaterals

This file formalizes Newton's theorem for tangential quadrilaterals in `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`), together with Anne's theorem and Pitot's theorem.

## Main definitions

* `NewtonQuadrilateral.cross2`: the 2D determinant / cross product on `EuclideanSpace ℝ (Fin 2)`.
* `NewtonQuadrilateral.signedArea`: the signed area of a triangle `P Q R` in `ℝ²`.
* `NewtonQuadrilateral.TangentialQuad`: a positively oriented tangential quadrilateral
  `A, B, C, D` in `ℝ²` with incenter `I` and inradius `r > 0`.

## Main results

* `NewtonQuadrilateral.anne_theorem`: Anne's theorem characterizing points `P` on the Newton line
  `M₁M₂` by `signedArea P A B + signedArea P C D = (1 / 2) * Area(ABCD)`.
* `NewtonQuadrilateral.pitot_theorem`: Pitot's theorem `dist A B + dist C D = dist B C + dist D A`.
* `NewtonQuadrilateral.newton_theorem`: Newton's theorem: the incenter `I` is collinear with
  the diagonal midpoints `M₁ = midpoint ℝ A C` and `M₂ = midpoint ℝ B D`.
-/

@[expose] public section

namespace NewtonQuadrilateral

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

/-- The Euclidean plane `ℝ²`. -/
abbrev P2 := EuclideanSpace ℝ (Fin 2)

/-- The 2D signed area determinant `u 0 * v 1 - u 1 * v 0`. -/
def cross2 (u v : P2) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The signed area of the triangle `P Q R` in `ℝ²`. -/
def signedArea (P Q R : P2) : ℝ := (1 / 2 : ℝ) * cross2 (Q - P) (R - P)

private lemma dist_sq_eq_sum_sq (X Y : P2) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma norm_sq_eq_sum_sq (v : P2) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma inner_eq_sum_mul (u v : P2) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- The sum of signed areas from any point `P` to the four sides of `ABCD` equals
the signed area `signedArea A B C + signedArea C D A`. -/
theorem signedArea_quad_eq_sum (P A B C D : P2) :
    signedArea P A B + signedArea P B C + signedArea P C D + signedArea P D A =
      signedArea A B C + signedArea C D A := by
  simp only [signedArea, cross2, PiLp.sub_apply]
  ring

/-- Anne's identity: `signedArea P A B + signedArea P C D - ½ Area(ABCD) = - cross2 (P - M₁) (M₂ - M₁)`,
where `M₁ = midpoint ℝ A C` and `M₂ = midpoint ℝ B D`. -/
theorem anne_identity (P A B C D : P2) :
    signedArea P A B + signedArea P C D -
        (1 / 2 : ℝ) * (signedArea A B C + signedArea C D A) =
      -cross2 (P - midpoint ℝ A C) (midpoint ℝ B D - midpoint ℝ A C) := by
  simp only [signedArea, cross2, midpoint_eq_smul_add, invOf_eq_inv,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- **Anne's theorem** (determinant form): `signedArea P A B + signedArea P C D = ½ Area(ABCD)`
if and only if `cross2 (P - M₁) (M₂ - M₁) = 0`. -/
theorem anne_theorem (P A B C D : P2) :
    signedArea P A B + signedArea P C D = (1 / 2 : ℝ) * (signedArea A B C + signedArea C D A) ↔
      cross2 (P - midpoint ℝ A C) (midpoint ℝ B D - midpoint ℝ A C) = 0 := by
  have h := anne_identity P A B C D
  constructor
  · intro hp
    linarith
  · intro hc
    linarith

/-- If `cross2 (P - M₁) (M₂ - M₁) = 0` in `ℝ²`, then `{M₁, M₂, P}` is collinear. -/
theorem collinear_of_cross2_eq_zero {M₁ M₂ P : P2}
    (h : cross2 (P - M₁) (M₂ - M₁) = 0) :
    Collinear ℝ ({M₁, M₂, P} : Set P2) := by
  by_cases hM : M₁ = M₂
  · subst hM
    simpa [Set.insert_eq_of_mem] using collinear_pair ℝ M₁ P
  · have hv : M₂ - M₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hM)
    have hcomp : (M₂ - M₁) 0 ≠ 0 ∨ (M₂ - M₁) 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hv
      ext i
      fin_cases i <;> simp [h0.1, h0.2]
    have hP : ∃ t : ℝ, P - M₁ = t • (M₂ - M₁) := by
      simp only [cross2, PiLp.sub_apply] at h hcomp
      rcases hcomp with h0 | h1
      · refine ⟨(P.ofLp 0 - M₁.ofLp 0) / (M₂.ofLp 0 - M₁.ofLp 0), ?_⟩
        ext i
        fin_cases i <;> simp [PiLp.sub_apply, PiLp.smul_apply]
        · field_simp [h0]
        · field_simp [h0]
          linarith
      · refine ⟨(P.ofLp 1 - M₁.ofLp 1) / (M₂.ofLp 1 - M₁.ofLp 1), ?_⟩
        ext i
        fin_cases i <;> simp [PiLp.sub_apply, PiLp.smul_apply]
        · field_simp [h1]
          linarith
        · field_simp [h1]
    rcases hP with ⟨t, hP⟩
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨M₁, M₂ - M₁, fun q hq => ?_⟩
    rcases hq with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨t, by simp [← hP]⟩

/-- A positively oriented tangential quadrilateral `A, B, C, D` in `ℝ²` with incenter `I`
and inradius `r > 0` tangent to the four sides `AB, BC, CD, DA` at `T_AB, T_BC, T_CD, T_DA`. -/
structure TangentialQuad where
  A : P2
  B : P2
  C : P2
  D : P2
  I : P2
  r : ℝ
  r_pos : 0 < r
  T_AB : P2
  T_BC : P2
  T_CD : P2
  T_DA : P2
  T_AB_mem : T_AB ∈ segment ℝ A B
  T_BC_mem : T_BC ∈ segment ℝ B C
  T_CD_mem : T_CD ∈ segment ℝ C D
  T_DA_mem : T_DA ∈ segment ℝ D A
  dist_AB : dist I T_AB = r
  dist_BC : dist I T_BC = r
  dist_CD : dist I T_CD = r
  dist_DA : dist I T_DA = r
  perp_AB : ⟪I - T_AB, B - A⟫_ℝ = 0
  perp_BC : ⟪I - T_BC, C - B⟫_ℝ = 0
  perp_CD : ⟪I - T_CD, D - C⟫_ℝ = 0
  perp_DA : ⟪I - T_DA, A - D⟫_ℝ = 0
  area_AB_nonneg : 0 ≤ signedArea I A B
  area_BC_nonneg : 0 ≤ signedArea I B C
  area_CD_nonneg : 0 ≤ signedArea I C D
  area_DA_nonneg : 0 ≤ signedArea I D A

private lemma tangent_dist_eq_of_perp {X Y I T_XY : P2} {r : ℝ}
    (_hr : 0 ≤ r) (hmem : T_XY ∈ segment ℝ X Y)
    (hdist : dist I T_XY = r) (hperp : ⟪I - T_XY, Y - X⟫_ℝ = 0) :
    dist X T_XY ^ 2 + r ^ 2 = dist X I ^ 2 ∧ dist Y T_XY ^ 2 + r ^ 2 = dist Y I ^ 2 := by
  rcases hmem with ⟨a, b, ha, hb, hab, hT⟩
  have hTX : X - T_XY = b • (X - Y) := by
    rw [← hT]
    calc X - (a • X + b • Y) = (a + b) • X - (a • X + b • Y) := by rw [hab, one_smul]
      _ = b • (X - Y) := by module
  have hTY : Y - T_XY = a • (Y - X) := by
    rw [← hT]
    calc Y - (a • X + b • Y) = (a + b) • Y - (a • X + b • Y) := by rw [hab, one_smul]
      _ = a • (Y - X) := by module
  have h_perp_X : ⟪X - T_XY, T_XY - I⟫_ℝ = 0 := by
    rw [hTX, inner_smul_left, ← neg_sub I T_XY, ← neg_sub Y X]
    simp only [inner_neg_left, inner_neg_right, neg_neg, starRingEnd_apply, star_trivial]
    rw [real_inner_comm, hperp, mul_zero]
  have h_perp_Y : ⟪Y - T_XY, T_XY - I⟫_ℝ = 0 := by
    rw [hTY, inner_smul_left, ← neg_sub I T_XY, inner_neg_right, starRingEnd_apply, star_trivial]
    rw [real_inner_comm, hperp, neg_zero, mul_zero]
  have h_pyth : ∀ Z : P2, ⟪Z - T_XY, T_XY - I⟫_ℝ = 0 →
      dist Z T_XY ^ 2 + r ^ 2 = dist Z I ^ 2 := by
    intro Z hZ
    have hZI : Z - I = (Z - T_XY) + (T_XY - I) := by abel
    rw [dist_eq_norm, norm_sub_rev] at hdist
    rw [dist_eq_norm, dist_eq_norm, ← hdist, hZI, norm_add_sq_real, hZ]
    ring
  exact ⟨h_pyth X h_perp_X, h_pyth Y h_perp_Y⟩

private lemma tangent_dist_vertex_eq {V T₁ T₂ I : P2} {r : ℝ}
    (h1 : dist V T₁ ^ 2 + r ^ 2 = dist V I ^ 2)
    (h2 : dist V T₂ ^ 2 + r ^ 2 = dist V I ^ 2) :
    dist V T₁ = dist V T₂ := by
  have hsq : dist V T₁ ^ 2 = dist V T₂ ^ 2 := by linarith
  nlinarith [dist_nonneg (x := V) (y := T₁), dist_nonneg (x := V) (y := T₂)]

private lemma dist_add_of_mem_segment {X Y T : P2} (hT : T ∈ segment ℝ X Y) :
    dist X T + dist T Y = dist X Y :=
  dist_add_dist_of_mem_segment hT

/-- **Pitot's theorem**: in a tangential quadrilateral `A, B, C, D`, the sums of
opposite side lengths are equal: `dist A B + dist C D = dist B C + dist D A`. -/
theorem pitot_theorem (Q : TangentialQuad) :
    dist Q.A Q.B + dist Q.C Q.D = dist Q.B Q.C + dist Q.D Q.A := by
  have hAB := tangent_dist_eq_of_perp Q.r_pos.le Q.T_AB_mem Q.dist_AB Q.perp_AB
  have hBC := tangent_dist_eq_of_perp Q.r_pos.le Q.T_BC_mem Q.dist_BC Q.perp_BC
  have hCD := tangent_dist_eq_of_perp Q.r_pos.le Q.T_CD_mem Q.dist_CD Q.perp_CD
  have hDA := tangent_dist_eq_of_perp Q.r_pos.le Q.T_DA_mem Q.dist_DA Q.perp_DA
  have hA : dist Q.A Q.T_AB = dist Q.A Q.T_DA := tangent_dist_vertex_eq hAB.1 hDA.2
  have hB : dist Q.B Q.T_AB = dist Q.B Q.T_BC := tangent_dist_vertex_eq hAB.2 hBC.1
  have hC : dist Q.C Q.T_BC = dist Q.C Q.T_CD := tangent_dist_vertex_eq hBC.2 hCD.1
  have hD : dist Q.D Q.T_CD = dist Q.D Q.T_DA := tangent_dist_vertex_eq hCD.2 hDA.1
  have sAB := dist_add_of_mem_segment Q.T_AB_mem
  have sBC := dist_add_of_mem_segment Q.T_BC_mem
  have sCD := dist_add_of_mem_segment Q.T_CD_mem
  have sDA := dist_add_of_mem_segment Q.T_DA_mem
  rw [dist_comm Q.T_AB Q.B] at sAB
  rw [dist_comm Q.T_BC Q.C] at sBC
  rw [dist_comm Q.T_CD Q.D] at sCD
  rw [dist_comm Q.T_DA Q.A] at sDA
  linarith

/-- For a side `XY` tangent to the inscribed circle of center `I` and radius `r ≥ 0`
at `T_XY ∈ segment ℝ X Y` with `0 ≤ signedArea I X Y`, we have `signedArea I X Y = ½ r · dist X Y`. -/
theorem signedArea_tangent_eq {X Y I T_XY : P2} {r : ℝ}
    (hr : 0 ≤ r) (hmem : T_XY ∈ segment ℝ X Y)
    (hdist : dist I T_XY = r) (hperp : ⟪I - T_XY, Y - X⟫_ℝ = 0)
    (harea : 0 ≤ signedArea I X Y) :
    signedArea I X Y = (1 / 2 : ℝ) * r * dist X Y := by
  rcases hmem with ⟨a, b, _, _, hab, hT⟩
  have h_cross_eq : cross2 (X - I) (Y - I) = cross2 (T_XY - I) (Y - X) := by
    have hX : X - T_XY = b • (X - Y) := by
      rw [← hT]
      calc X - (a • X + b • Y) = (a + b) • X - (a • X + b • Y) := by rw [hab, one_smul]
        _ = b • (X - Y) := by module
    have hY : Y - T_XY = a • (Y - X) := by
      rw [← hT]
      calc Y - (a • X + b • Y) = (a + b) • Y - (a • X + b • Y) := by rw [hab, one_smul]
        _ = a • (Y - X) := by module
    have hX' : X - I = (T_XY - I) + b • (X - Y) := by rw [← hX]; abel
    have hY' : Y - I = (T_XY - I) + a • (Y - X) := by rw [← hY]; abel
    rw [hX', hY']
    simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    have hb : b = 1 - a := by linarith
    rw [hb]
    ring
  have h_lagrange :
      cross2 (T_XY - I) (Y - X) ^ 2 + ⟪T_XY - I, Y - X⟫_ℝ ^ 2 =
        ‖T_XY - I‖ ^ 2 * ‖Y - X‖ ^ 2 := by
    simp only [cross2, inner_eq_sum_mul, norm_sq_eq_sum_sq, PiLp.sub_apply]
    ring
  have h_perp' : ⟪T_XY - I, Y - X⟫_ℝ = 0 := by
    rw [← neg_sub I T_XY, inner_neg_left, hperp, neg_zero]
  rw [h_perp', zero_pow (by norm_num), add_zero] at h_lagrange
  have h_norm_T : ‖T_XY - I‖ = r := by
    rw [← dist_eq_norm, dist_comm, hdist]
  have h_norm_XY : ‖Y - X‖ = dist X Y := by
    rw [← dist_eq_norm, dist_comm]
  rw [h_norm_T, h_norm_XY, ← h_cross_eq] at h_lagrange
  have h_sq : (2 * signedArea I X Y) ^ 2 = (r * dist X Y) ^ 2 := by
    have hs : 2 * signedArea I X Y = cross2 (X - I) (Y - I) := by
      simp [signedArea]
    rw [hs, h_lagrange]
    ring
  have h_eq : 2 * signedArea I X Y = r * dist X Y := by
    nlinarith [harea, mul_nonneg hr (dist_nonneg (x := X) (y := Y))]
  linarith

/-- **Newton's theorem on tangential quadrilaterals**: in a tangential quadrilateral `Q`,
the incenter `Q.I` is collinear with the midpoints `midpoint ℝ Q.A Q.C` and `midpoint ℝ Q.B Q.D`
of the two diagonals. -/
theorem newton_theorem (Q : TangentialQuad) :
    Collinear ℝ ({midpoint ℝ Q.A Q.C, midpoint ℝ Q.B Q.D, Q.I} : Set P2) := by
  have hAB := signedArea_tangent_eq Q.r_pos.le Q.T_AB_mem Q.dist_AB Q.perp_AB Q.area_AB_nonneg
  have hBC := signedArea_tangent_eq Q.r_pos.le Q.T_BC_mem Q.dist_BC Q.perp_BC Q.area_BC_nonneg
  have hCD := signedArea_tangent_eq Q.r_pos.le Q.T_CD_mem Q.dist_CD Q.perp_CD Q.area_CD_nonneg
  have hDA := signedArea_tangent_eq Q.r_pos.le Q.T_DA_mem Q.dist_DA Q.perp_DA Q.area_DA_nonneg
  have h_pitot := pitot_theorem Q
  have h_opp : signedArea Q.I Q.A Q.B + signedArea Q.I Q.C Q.D =
      signedArea Q.I Q.B Q.C + signedArea Q.I Q.D Q.A := by
    rw [hAB, hBC, hCD, hDA]
    linear_combination (1 / 2 * Q.r) * h_pitot
  have h_quad := signedArea_quad_eq_sum Q.I Q.A Q.B Q.C Q.D
  have h_anne_lhs : signedArea Q.I Q.A Q.B + signedArea Q.I Q.C Q.D =
      (1 / 2 : ℝ) * (signedArea Q.A Q.B Q.C + signedArea Q.C Q.D Q.A) := by
    linarith
  exact collinear_of_cross2_eq_zero ((anne_theorem Q.I Q.A Q.B Q.C Q.D).mp h_anne_lhs)

end

end NewtonQuadrilateral
