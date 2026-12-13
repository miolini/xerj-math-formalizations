module

public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pitot's Theorem

This file formalizes Pitot's theorem (1725) for convex quadrilaterals in `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`):
- `pitot_forward`: if a quadrilateral `A B C D` admits an inscribed circle of radius `r > 0`
  centered at `I` tangent to all four sides `AB, BC, CD, DA`, then
  `dist A B + dist C D = dist B C + dist D A`.
- `pitot_converse`: conversely, if `A B C D` is a non-degenerate convex quadrilateral
  satisfying `dist A B + dist C D = dist B C + dist D A`, then there exists an incenter `I`
  and radius `r > 0` such that the circle `B(I, r)` is tangent to all four sides
  `AB, BC, CD, DA` (with each tangent point lying on the corresponding side segment).
-/

public section

namespace PitotTheorem

open scoped RealInnerProductSpace

/-- Two-dimensional determinant (cross product) on `ℝ²`. -/
def det2 (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * q 1 - p 1 * q 0

/-- A quadrilateral `A B C D` in `ℝ²` is a positively oriented convex quadrilateral if all four
consecutive turns are strictly positive. -/
def IsConvexQuad (A B C D : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < det2 (B - A) (C - A) ∧
  0 < det2 (C - B) (D - B) ∧
  0 < det2 (D - C) (A - C) ∧
  0 < det2 (A - D) (B - D)

/-- A circle centered at `I` of radius `r > 0` is inscribed in the quadrilateral `A B C D`
if there exist tangent points `P_AB, P_BC, P_CD, P_DA` on the respective side segments at
distance `r` from `I` whose radii from `I` are orthogonal to the respective sides. -/
def HasIncircle (A B C D I : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  0 < r ∧
  (∃ P_AB ∈ segment ℝ A B, dist I P_AB = r ∧ inner ℝ (P_AB - I) (B - A) = 0) ∧
  (∃ P_BC ∈ segment ℝ B C, dist I P_BC = r ∧ inner ℝ (P_BC - I) (C - B) = 0) ∧
  (∃ P_CD ∈ segment ℝ C D, dist I P_CD = r ∧ inner ℝ (P_CD - I) (D - C) = 0) ∧
  (∃ P_DA ∈ segment ℝ D A, dist I P_DA = r ∧ inner ℝ (P_DA - I) (A - D) = 0)

section Helpers

private lemma dist_tangent_eq {X Y Z P Q I : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hP_seg : P ∈ segment ℝ X Y)
    (hQ_seg : Q ∈ segment ℝ X Z)
    (hPr : dist I P = r) (hQr : dist I Q = r)
    (hP_perp : inner ℝ (P - I) (Y - X) = 0)
    (hQ_perp : inner ℝ (Q - I) (Z - X) = 0) :
    dist X P = dist X Q := by
  have hXP : inner ℝ (X - P) (P - I) = 0 := by
    rw [segment_eq_image] at hP_seg
    rcases hP_seg with ⟨t, _, ht⟩
    have h1 : X - P = (-t) • (Y - X) := by
      have : P = X + t • (Y - X) := by
        rw [← ht]; simp; module
      rw [this]; module
    rw [h1, inner_smul_left, real_inner_comm, hP_perp, mul_zero]
  have hXQ : inner ℝ (X - Q) (Q - I) = 0 := by
    rw [segment_eq_image] at hQ_seg
    rcases hQ_seg with ⟨t, _, ht⟩
    have h1 : X - Q = (-t) • (Z - X) := by
      have : Q = X + t • (Z - X) := by
        rw [← ht]; simp; module
      rw [this]; module
    rw [h1, inner_smul_left, real_inner_comm, hQ_perp, mul_zero]
  have hpythP : dist X P ^ 2 + r ^ 2 = dist X I ^ 2 := by
    rw [← hPr, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsq := norm_add_sq_real (X - P) (P - I)
    rw [show (X - P) + (P - I) = X - I by module, hXP, mul_zero, add_zero] at hsq
    rw [norm_sub_rev I P]
    linarith
  have hpythQ : dist X Q ^ 2 + r ^ 2 = dist X I ^ 2 := by
    rw [← hQr, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsq := norm_add_sq_real (X - Q) (Q - I)
    rw [show (X - Q) + (Q - I) = X - I by module, hXQ, mul_zero, add_zero] at hsq
    rw [norm_sub_rev I Q]
    linarith
  have hsq_eq : dist X P ^ 2 = dist X Q ^ 2 := by linarith
  nlinarith [dist_nonneg (x := X) (y := P), dist_nonneg (x := X) (y := Q)]

private lemma dist_add_dist_of_mem_segment {X Y P : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ segment ℝ X Y) :
    dist X P + dist P Y = dist X Y := by
  rw [segment_eq_image] at hP
  rcases hP with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [dist_eq_norm]
  rw [show X - ((1 - t) • X + t • Y) = (-t) • (Y - X) by module,
    show ((1 - t) • X + t • Y) - Y = (t - 1) • (Y - X) by module,
    norm_smul, norm_smul, Real.norm_of_nonpos (by linarith),
    Real.norm_of_nonpos (by linarith), norm_sub_rev Y X]
  ring

end Helpers

/-- **Pitot's theorem (forward direction)**: if a quadrilateral `A B C D` has an inscribed
circle tangent to all four sides, then the sums of opposite sides are equal:
`dist A B + dist C D = dist B C + dist D A`. -/
theorem pitot_forward {A B C D I : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h : HasIncircle A B C D I r) :
    dist A B + dist C D = dist B C + dist D A := by
  rcases h with ⟨_, ⟨P_AB, hAB, hABr, hABp⟩, ⟨P_BC, hBC, hBCr, hBCp⟩,
    ⟨P_CD, hCD, hCDr, hCDp⟩, ⟨P_DA, hDA, hDAr, hDAp⟩⟩
  have hA : dist A P_AB = dist A P_DA := by
    apply dist_tangent_eq hAB (segment_symm ℝ D A ▸ hDA) hABr hDAr hABp
    rw [← neg_sub A D, inner_neg_right, hDAp, neg_zero]
  have hB : dist B P_AB = dist B P_BC := by
    apply dist_tangent_eq (segment_symm ℝ A B ▸ hAB) hBC hABr hBCr
    · rw [← neg_sub B A, inner_neg_right, hABp, neg_zero]
    · exact hBCp
  have hC : dist C P_BC = dist C P_CD := by
    apply dist_tangent_eq (segment_symm ℝ B C ▸ hBC) hCD hBCr hCDr
    · rw [← neg_sub C B, inner_neg_right, hBCp, neg_zero]
    · exact hCDp
  have hD : dist D P_CD = dist D P_DA := by
    apply dist_tangent_eq (segment_symm ℝ C D ▸ hCD) hDA hCDr hDAr
    · rw [← neg_sub D C, inner_neg_right, hCDp, neg_zero]
    · exact hDAp
  have sAB := dist_add_dist_of_mem_segment hAB
  have sBC := dist_add_dist_of_mem_segment hBC
  have sCD := dist_add_dist_of_mem_segment hCD
  have sDA := dist_add_dist_of_mem_segment hDA
  rw [dist_comm P_AB B] at sAB
  rw [dist_comm P_BC C] at sBC
  rw [dist_comm P_CD D] at sCD
  rw [dist_comm P_DA A] at sDA
  linarith

section ConverseHelpers

private noncomputable def mk2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp] private lemma mk2_apply_0 (x y : ℝ) : mk2 x y 0 = x := rfl
@[simp] private lemma mk2_apply_1 (x y : ℝ) : mk2 x y 1 = y := rfl

private lemma inner_eq_sum (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma det2_eq_zero_iff_collinear (v w : EuclideanSpace ℝ (Fin 2)) :
    det2 v w = 0 ↔ (∃ c : ℝ, w = c • v) ∨ v = 0 := by
  constructor
  · intro h
    by_cases hv : v = 0
    · exact Or.inr hv
    · left
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := by
          intro h1
          apply hv
          ext i; fin_cases i <;> assumption
        refine ⟨w 1 / v 1, ?_⟩
        ext i; fin_cases i
        · dsimp [det2] at h
          rw [hv0, zero_mul, zero_sub, neg_eq_zero] at h
          have hw0 : w 0 = 0 := (mul_eq_zero.mp h).resolve_left hv1
          simp [hw0, hv0]
        · simp [div_mul_cancel₀ _ hv1]
      · refine ⟨w 0 / v 0, ?_⟩
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ hv0]
        · dsimp [det2] at h
          simp only [PiLp.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, eq_div_iff hv0]
          change w.ofLp 1 * v.ofLp 0 = w.ofLp 0 * v.ofLp 1
          linarith
  · rintro (⟨c, rfl⟩ | rfl)
    · simp [det2]; ring
    · simp [det2]

private lemma solve_linear_2x2 (v w : EuclideanSpace ℝ (Fin 2)) (hdet : det2 v w ≠ 0) (a b : ℝ) :
    ∃ I : EuclideanSpace ℝ (Fin 2), inner ℝ I v = a ∧ inner ℝ I w = b := by
  let d := det2 v w
  have hd' : w 1 * v 0 - v 1 * w 0 ≠ 0 := by
    intro h0; apply hdet; dsimp [det2]; linarith
  refine ⟨mk2 ((a * w 1 - b * v 1) / d) ((b * v 0 - a * w 0) / d), ?_, ?_⟩
  · rw [inner_eq_sum, mk2_apply_0, mk2_apply_1]
    dsimp [d, det2] at hdet ⊢
    field_simp [hdet, hd']
    ring
  · rw [inner_eq_sum, mk2_apply_0, mk2_apply_1]
    dsimp [d, det2] at hdet ⊢
    field_simp [hdet, hd']
    ring

private lemma circumcenter_of_noncollinear (D E F : EuclideanSpace ℝ (Fin 2))
    (hdet : det2 (E - D) (F - D) ≠ 0) :
    ∃ I : EuclideanSpace ℝ (Fin 2), dist I D = dist I E ∧ dist I D = dist I F := by
  let m₁ := midpoint ℝ D E
  let m₂ := midpoint ℝ D F
  obtain ⟨I, hI1, hI2⟩ := solve_linear_2x2 (E - D) (F - D) hdet
    (inner ℝ m₁ (E - D)) (inner ℝ m₂ (F - D))
  have hDE : dist I D ^ 2 - dist I E ^ 2 = 0 := by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : ‖I - D‖ ^ 2 - ‖I - E‖ ^ 2 =
        inner ℝ ((I - D) + (I - E)) ((I - D) - (I - E)) := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_eq_sum, inner_eq_sum, inner_eq_sum]
      simp only [PiLp.add_apply, PiLp.sub_apply]
      ring
    rw [h1]
    have hsum : (I - D) + (I - E) = (2 : ℝ) • (I - m₁) := by
      ext i; fin_cases i <;>
        simp [m₁, midpoint, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul] <;>
        ring
    have hdiff : (I - D) - (I - E) = E - D := by module
    rw [hsum, hdiff, real_inner_smul_left, inner_sub_left, hI1, sub_self, mul_zero]
  have hDF : dist I D ^ 2 - dist I F ^ 2 = 0 := by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : ‖I - D‖ ^ 2 - ‖I - F‖ ^ 2 =
        inner ℝ ((I - D) + (I - F)) ((I - D) - (I - F)) := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_eq_sum, inner_eq_sum, inner_eq_sum]
      simp only [PiLp.add_apply, PiLp.sub_apply]
      ring
    rw [h1]
    have hsum : (I - D) + (I - F) = (2 : ℝ) • (I - m₂) := by
      ext i; fin_cases i <;>
        simp [m₂, midpoint, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul] <;>
        ring
    have hdiff : (I - D) - (I - F) = F - D := by module
    rw [hsum, hdiff, real_inner_smul_left, inner_sub_left, hI2, sub_self, mul_zero]
  refine ⟨I, ?_, ?_⟩
  · nlinarith [dist_nonneg (x := I) (y := D), dist_nonneg (x := I) (y := E)]
  · nlinarith [dist_nonneg (x := I) (y := D), dist_nonneg (x := I) (y := F)]

private noncomputable def projPt (X Y I : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  X + (inner ℝ (I - X) (Y - X) / inner ℝ (Y - X) (Y - X)) • (Y - X)

private lemma projPt_perp (X Y I : EuclideanSpace ℝ (Fin 2)) (hXY : Y ≠ X) :
    inner ℝ (projPt X Y I - I) (Y - X) = 0 := by
  have hnorm : inner ℝ (Y - X) (Y - X) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hXY))
  dsimp [projPt]
  rw [show X + (inner ℝ (I - X) (Y - X) / inner ℝ (Y - X) (Y - X)) • (Y - X) - I =
    (inner ℝ (I - X) (Y - X) / inner ℝ (Y - X) (Y - X)) • (Y - X) - (I - X) by module]
  rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hnorm, sub_self]

private lemma projPt_isosceles {X Y₁ Y₂ I : EuclideanSpace ℝ (Fin 2)}
    (h1 : Y₁ ≠ X) (h2 : Y₂ ≠ X)
    (hdX : dist X Y₁ = dist X Y₂) (hdI : dist I Y₁ = dist I Y₂) :
    dist I (projPt X Y₁ I) = dist I (projPt X Y₂ I) ∧
    inner ℝ (I - X) (Y₁ - X) / inner ℝ (Y₁ - X) (Y₁ - X) =
      inner ℝ (I - X) (Y₂ - X) / inner ℝ (Y₂ - X) (Y₂ - X) := by
  have hnorm1 : inner ℝ (Y₁ - X) (Y₁ - X) = dist X Y₁ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, dist_eq_norm, norm_sub_rev]
  have hnorm2 : inner ℝ (Y₂ - X) (Y₂ - X) = dist X Y₂ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, dist_eq_norm, norm_sub_rev]
  have hinner1 : 2 * inner ℝ (I - X) (Y₁ - X) =
      dist X I ^ 2 + dist X Y₁ ^ 2 - dist I Y₁ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have := norm_sub_sq_real (I - X) (Y₁ - X)
    rw [show (I - X) - (Y₁ - X) = I - Y₁ by module, norm_sub_rev I X, norm_sub_rev Y₁ X] at this
    linarith
  have hinner2 : 2 * inner ℝ (I - X) (Y₂ - X) =
      dist X I ^ 2 + dist X Y₂ ^ 2 - dist I Y₂ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have := norm_sub_sq_real (I - X) (Y₂ - X)
    rw [show (I - X) - (Y₂ - X) = I - Y₂ by module, norm_sub_rev I X, norm_sub_rev Y₂ X] at this
    linarith
  have hinner_eq : inner ℝ (I - X) (Y₁ - X) = inner ℝ (I - X) (Y₂ - X) := by
    rw [hdX, hdI] at hinner1
    linarith
  have hnorm_eq : inner ℝ (Y₁ - X) (Y₁ - X) = inner ℝ (Y₂ - X) (Y₂ - X) := by
    rw [hnorm1, hnorm2, hdX]
  have ht_eq : inner ℝ (I - X) (Y₁ - X) / inner ℝ (Y₁ - X) (Y₁ - X) =
      inner ℝ (I - X) (Y₂ - X) / inner ℝ (Y₂ - X) (Y₂ - X) := by
    rw [hinner_eq, hnorm_eq]
  refine ⟨?_, ht_eq⟩
  have hpyth1 : dist I (projPt X Y₁ I) ^ 2 + dist X (projPt X Y₁ I) ^ 2 = dist X I ^ 2 := by
    have hperp : inner ℝ (X - projPt X Y₁ I) (projPt X Y₁ I - I) = 0 := by
      rw [show X - projPt X Y₁ I =
        -(inner ℝ (I - X) (Y₁ - X) / inner ℝ (Y₁ - X) (Y₁ - X)) • (Y₁ - X) by dsimp [projPt]; module]
      rw [real_inner_smul_left, real_inner_comm (projPt X Y₁ I - I) (Y₁ - X),
        projPt_perp X Y₁ I h1, mul_zero]
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsq := norm_add_sq_real (X - projPt X Y₁ I) (projPt X Y₁ I - I)
    rw [show (X - projPt X Y₁ I) + (projPt X Y₁ I - I) = X - I by module, hperp, mul_zero,
      add_zero, norm_sub_rev (projPt X Y₁ I) I] at hsq
    linarith
  have hpyth2 : dist I (projPt X Y₂ I) ^ 2 + dist X (projPt X Y₂ I) ^ 2 = dist X I ^ 2 := by
    have hperp : inner ℝ (X - projPt X Y₂ I) (projPt X Y₂ I - I) = 0 := by
      rw [show X - projPt X Y₂ I =
        -(inner ℝ (I - X) (Y₂ - X) / inner ℝ (Y₂ - X) (Y₂ - X)) • (Y₂ - X) by dsimp [projPt]; module]
      rw [real_inner_smul_left, real_inner_comm (projPt X Y₂ I - I) (Y₂ - X),
        projPt_perp X Y₂ I h2, mul_zero]
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsq := norm_add_sq_real (X - projPt X Y₂ I) (projPt X Y₂ I - I)
    rw [show (X - projPt X Y₂ I) + (projPt X Y₂ I - I) = X - I by module, hperp, mul_zero,
      add_zero, norm_sub_rev (projPt X Y₂ I) I] at hsq
    linarith
  have hd_proj : dist X (projPt X Y₁ I) ^ 2 = dist X (projPt X Y₂ I) ^ 2 := by
    dsimp [projPt]
    rw [dist_eq_norm, dist_eq_norm]
    simp only [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
    rw [← ht_eq, mul_pow, mul_pow, ← dist_eq_norm, ← dist_eq_norm, dist_comm Y₁ X,
      dist_comm Y₂ X, hdX]
  have hsq_eq : dist I (projPt X Y₁ I) ^ 2 = dist I (projPt X Y₂ I) ^ 2 := by linarith
  nlinarith [dist_nonneg (x := I) (y := projPt X Y₁ I), dist_nonneg (x := I) (y := projPt X Y₂ I)]

private lemma mem_segment_projPt {X Y I : EuclideanSpace ℝ (Fin 2)}
    (ht0 : 0 ≤ inner ℝ (I - X) (Y - X) / inner ℝ (Y - X) (Y - X))
    (ht1 : inner ℝ (I - X) (Y - X) / inner ℝ (Y - X) (Y - X) ≤ 1) :
    projPt X Y I ∈ segment ℝ X Y := by
  rw [segment_eq_image]
  refine ⟨_, ⟨ht0, ht1⟩, ?_⟩
  simp only [projPt]
  module

private lemma projPt_scale {X Y Y' I : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hc : c ≠ 0) (h : Y' - X = c • (Y - X)) :
    projPt X Y' I = projPt X Y I := by
  dsimp [projPt]
  rw [h, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  by_cases hv : inner ℝ (Y - X) (Y - X) = 0
  · have hv0 : Y - X = 0 := by
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hv
      exact hv
    simp [hv0]
  · have ht : (c * inner ℝ (I - X) (Y - X)) / (c * (c * inner ℝ (Y - X) (Y - X))) * c =
        inner ℝ (I - X) (Y - X) / inner ℝ (Y - X) (Y - X) := by
      field_simp [hc, hv]
    rw [smul_smul, ht]

private lemma projPt_symm {X Y I : EuclideanSpace ℝ (Fin 2)} (hXY : X ≠ Y) :
    projPt Y X I = projPt X Y I := by
  have hnorm : inner ℝ (X - Y) (X - Y) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hXY))
  dsimp [projPt]
  rw [show Y - X = -(X - Y) by module, show I - Y = (I - X) + (X - Y) by module,
    inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, inner_add_left,
    add_div, div_self hnorm, add_smul, one_smul]
  module

private lemma dist_projPt_sq {X Y I : EuclideanSpace ℝ (Fin 2)} (hXY : 0 < dist X Y) :
    dist I (projPt X Y I) ^ 2 = det2 ((1 / dist X Y) • (Y - X)) (I - X) ^ 2 := by
  have hnorm : inner ℝ (Y - X) (Y - X) = dist X Y ^ 2 := by
    rw [real_inner_self_eq_norm_sq, dist_eq_norm, norm_sub_rev]
  have hd2 : (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 = dist X Y ^ 2 := by
    rw [← hnorm, inner_eq_sum]; simp only [PiLp.sub_apply]; ring
  let t := inner ℝ (I - X) (Y - X) / dist X Y ^ 2
  have h1 : I - projPt X Y I = (I - X) - t • (Y - X) := by
    dsimp [projPt, t]; rw [hnorm]; module
  have hsq : dist I (projPt X Y I) ^ 2 =
      ‖I - X‖ ^ 2 - inner ℝ (I - X) (Y - X) ^ 2 / dist X Y ^ 2 := by
    rw [dist_eq_norm, h1, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      mul_pow, sq_abs, ← real_inner_self_eq_norm_sq (Y - X), hnorm]
    dsimp [t]
    have hxy2 : dist X Y ^ 2 ≠ 0 := pow_ne_zero 2 hXY.ne'
    field_simp [hxy2]; ring
  have h_id : det2 ((1 / dist X Y) • (Y - X)) (I - X) ^ 2 =
      ‖I - X‖ ^ 2 - inner ℝ (I - X) (Y - X) ^ 2 / dist X Y ^ 2 := by
    have h_id' : det2 ((1 / dist X Y) • (Y - X)) (I - X) ^ 2 =
        ((Y.ofLp 0 - X.ofLp 0) * (I.ofLp 1 - X.ofLp 1) -
          (Y.ofLp 1 - X.ofLp 1) * (I.ofLp 0 - X.ofLp 0)) ^ 2 / dist X Y ^ 2 := by
      simp only [det2, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; ring
    have h_lag : ((Y.ofLp 0 - X.ofLp 0) * (I.ofLp 1 - X.ofLp 1) -
          (Y.ofLp 1 - X.ofLp 1) * (I.ofLp 0 - X.ofLp 0)) ^ 2 =
        ((I.ofLp 0 - X.ofLp 0) ^ 2 + (I.ofLp 1 - X.ofLp 1) ^ 2) *
          ((Y.ofLp 0 - X.ofLp 0) ^ 2 + (Y.ofLp 1 - X.ofLp 1) ^ 2) -
        ((I.ofLp 0 - X.ofLp 0) * (Y.ofLp 0 - X.ofLp 0) +
          (I.ofLp 1 - X.ofLp 1) * (Y.ofLp 1 - X.ofLp 1)) ^ 2 := by ring
    have hI2 : (I.ofLp 0 - X.ofLp 0) ^ 2 + (I.ofLp 1 - X.ofLp 1) ^ 2 = ‖I - X‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (I - X), inner_eq_sum]; simp only [PiLp.sub_apply]; ring
    have hIY : (I.ofLp 0 - X.ofLp 0) * (Y.ofLp 0 - X.ofLp 0) +
        (I.ofLp 1 - X.ofLp 1) * (Y.ofLp 1 - X.ofLp 1) = inner ℝ (I - X) (Y - X) := by
      rw [inner_eq_sum]; simp only [PiLp.sub_apply]
    rw [h_id', h_lag, hI2, hd2, hIY]
    have hxy2 : dist X Y ^ 2 ≠ 0 := pow_ne_zero 2 hXY.ne'
    field_simp [hxy2]
  rw [hsq, h_id]

private lemma mem_segment_of_inner_pos {X Y I : EuclideanSpace ℝ (Fin 2)}
    (hXY : 0 < dist X Y)
    (h1 : 0 < inner ℝ (I - X) ((1 / dist X Y) • (Y - X)))
    (h2 : 0 < inner ℝ (I - Y) (-((1 / dist X Y) • (Y - X)))) :
    projPt X Y I ∈ segment ℝ X Y := by
  rw [real_inner_smul_right] at h1
  rw [inner_neg_right, real_inner_smul_right] at h2
  have hnorm : inner ℝ (Y - X) (Y - X) = dist X Y ^ 2 := by
    rw [real_inner_self_eq_norm_sq, dist_eq_norm, norm_sub_rev]
  have hpos1 : 0 < inner ℝ (I - X) (Y - X) := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 1 / dist X Y) (not_lt.mp hle)
    linarith
  have hpos2 : 0 < -(inner ℝ (I - Y) (Y - X)) := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 1 / dist X Y) (not_lt.mp hle)
    linarith
  have hsub : inner ℝ (I - Y) (Y - X) = inner ℝ (I - X) (Y - X) - dist X Y ^ 2 := by
    rw [show I - Y = (I - X) - (Y - X) by module, inner_sub_left, hnorm]
  apply mem_segment_projPt
  · rw [hnorm]; positivity
  · rw [hnorm, div_le_one (by positivity)]; linarith

private lemma convex_quad_sides_pos {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hconv : IsConvexQuad A B C D) :
    0 < dist A B ∧ 0 < dist B C ∧ 0 < dist C D ∧ 0 < dist D A := by
  rcases hconv with ⟨h1, h2, h3, h4⟩
  refine ⟨dist_pos.mpr ?_, dist_pos.mpr ?_, dist_pos.mpr ?_, dist_pos.mpr ?_⟩
  · intro h; subst h; simp [det2] at h1
  · intro h; subst h; simp [det2] at h2
  · intro h; subst h; simp [det2] at h3
  · intro h; subst h; simp [det2] at h4

private lemma det2_sub_left (p q : EuclideanSpace ℝ (Fin 2)) :
    det2 (p - q) q = det2 p q := by
  simp [det2]; ring

private lemma det2_sub_right (p q : EuclideanSpace ℝ (Fin 2)) :
    det2 p (q - p) = det2 p q := by
  simp [det2]; ring

private lemma basis_2d (v w z : EuclideanSpace ℝ (Fin 2)) (hdet : det2 v w ≠ 0) :
    z = (det2 z w / det2 v w) • v + (det2 v z / det2 v w) • w := by
  have hd : v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0 ≠ 0 := hdet
  have hd' : w.ofLp 1 * v.ofLp 0 - w.ofLp 0 * v.ofLp 1 ≠ 0 := by
    intro h0; apply hd; linarith
  ext i; fin_cases i
  · change z.ofLp 0 = (det2 z w / det2 v w) * v.ofLp 0 + (det2 v z / det2 v w) * w.ofLp 0
    dsimp [det2]; field_simp [hd, hd']; ring
  · change z.ofLp 1 = (det2 z w / det2 v w) * v.ofLp 1 + (det2 v z / det2 v w) * w.ofLp 1
    dsimp [det2]; field_simp [hd, hd']; ring

set_option maxHeartbeats 1600000 in
private lemma pitot_converse_lt {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hconv : IsConvexQuad A B C D)
    (hsum : dist A B + dist C D = dist B C + dist D A)
    (hlt : dist A D < dist A B) :
    ∃ I r, HasIncircle A B C D I r := by
  obtain ⟨hAB_pos, hBC_pos, hCD_pos, hDA_pos⟩ := convex_quad_sides_pos hconv
  rcases hconv with ⟨h1, h2, h3, h4⟩
  have hCD_lt : dist C D < dist B C := by
    rw [dist_comm D A] at hsum; linarith
  let α := dist A D / dist A B
  let β := dist C D / dist C B
  have hα0 : 0 < α := div_pos (by rw [dist_comm]; exact hDA_pos) hAB_pos
  have hα1 : α < 1 := (div_lt_one hAB_pos).mpr hlt
  have hβ0 : 0 < β := div_pos hCD_pos (by rw [dist_comm]; exact hBC_pos)
  have hβ1 : β < 1 := (div_lt_one (by rw [dist_comm]; exact hBC_pos)).mpr
    (by rw [dist_comm C B]; exact hCD_lt)
  let E := A + α • (B - A)
  let F := C + β • (B - C)
  have hEA : E ≠ A := by
    intro h
    have : α • (B - A) = 0 := by
      have := sub_eq_zero.mpr h; simpa [E] using this
    rcases smul_eq_zero.mp this with h0 | h0
    · linarith
    · exact hAB_pos.ne' (dist_eq_zero.mpr (sub_eq_zero.mp h0).symm)
  have hEB : E ≠ B := by
    intro h
    have : (α - 1) • (B - A) = 0 := by
      have := sub_eq_zero.mpr h; rw [show E - B = (α - 1) • (B - A) by dsimp [E]; module] at this
      exact this
    rcases smul_eq_zero.mp this with h0 | h0
    · linarith
    · exact hAB_pos.ne' (dist_eq_zero.mpr (sub_eq_zero.mp h0).symm)
  have hFC : F ≠ C := by
    intro h
    have : β • (B - C) = 0 := by
      have := sub_eq_zero.mpr h; simpa [F] using this
    rcases smul_eq_zero.mp this with h0 | h0
    · linarith
    · exact hBC_pos.ne' (dist_eq_zero.mpr (sub_eq_zero.mp h0))
  have hFB : F ≠ B := by
    intro h
    have : (β - 1) • (B - C) = 0 := by
      have := sub_eq_zero.mpr h; rw [show F - B = (β - 1) • (B - C) by dsimp [F]; module] at this
      exact this
    rcases smul_eq_zero.mp this with h0 | h0
    · linarith
    · exact hBC_pos.ne' (dist_eq_zero.mpr (sub_eq_zero.mp h0))
  have hAE_eq : dist A E = dist A D := by
    dsimp [E]; rw [dist_eq_norm, show A - (A + α • (B - A)) = (-α) • (B - A) by module,
      norm_smul, Real.norm_of_nonpos (by linarith), neg_neg, ← dist_eq_norm, dist_comm B A]
    dsimp [α]; exact div_mul_cancel₀ _ hAB_pos.ne'
  have hCF_eq : dist C F = dist C D := by
    dsimp [F]; rw [dist_eq_norm, show C - (C + β • (B - C)) = (-β) • (B - C) by module,
      norm_smul, Real.norm_of_nonpos (by linarith), neg_neg, ← dist_eq_norm, dist_comm B C]
    dsimp [β]; exact div_mul_cancel₀ _ (by rw [dist_comm]; exact hBC_pos.ne')
  have hBE_eq : dist B E = dist B F := by
    have h1' : dist B E = (1 - α) * dist A B := by
      dsimp [E]; rw [dist_eq_norm, show B - (A + α • (B - A)) = (1 - α) • (B - A) by module,
        norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm B A]
    have h2' : dist B F = (1 - β) * dist B C := by
      dsimp [F]; rw [dist_eq_norm, show B - (C + β • (B - C)) = (1 - β) • (B - C) by module,
        norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm B C]
    rw [h1', h2']
    dsimp [α, β]
    rw [dist_comm C B]
    field_simp [hAB_pos.ne', hBC_pos.ne']
    rw [dist_comm D A] at hsum; linarith
  have hdet_DEF : det2 (E - D) (F - D) ≠ 0 := by
    -- Express `D - B` in the basis `{A - B, C - B}` using `det2 (B - A) (C - A) > 0`.
    have hdet_ABC : det2 (A - B) (C - B) = -det2 (B - A) (C - A) := by
      simp [det2]; ring
    have hdet_ne : det2 (A - B) (C - B) ≠ 0 := by linarith
    let x := det2 (D - B) (C - B) / det2 (A - B) (C - B)
    let y := det2 (A - B) (D - B) / det2 (A - B) (C - B)
    have hx_pos : 0 < x := by
      dsimp [x]; rw [hdet_ABC]
      have : det2 (D - B) (C - B) = -det2 (C - B) (D - B) := by simp [det2]; ring
      rw [this, neg_div_neg_eq]
      exact div_pos h2 h1
    have hy_pos : 0 < y := by
      dsimp [y]; rw [hdet_ABC]
      have : det2 (A - B) (D - B) = -det2 (B - A) (D - A) := by simp [det2]; ring
      have h4' : det2 (B - A) (D - A) = det2 (A - D) (B - D) := by simp [det2]; ring
      rw [this, h4', neg_div_neg_eq]
      exact div_pos h4 h1
    have hxy_gt : 1 < x + y := by
      have hsum_xy : x + y - 1 = det2 (D - C) (A - C) / det2 (B - A) (C - A) := by
        dsimp [x, y]; rw [hdet_ABC]
        field_simp [h1.ne']
        simp [det2]; ring
      have := div_pos h3 h1
      linarith
    have hD_basis : D - B = x • (A - B) + y • (C - B) :=
      basis_2d (A - B) (C - B) (D - B) hdet_ne
    have hdet_expr : det2 (E - D) (F - D) =
        (1 - α) * (1 - β) * det2 (B - A) (C - A) * (x / (1 - α) + y / (1 - β) - 1) := by
      have hE_B : E - B = (1 - α) • (A - B) := by dsimp [E]; module
      have hF_B : F - B = (1 - β) • (C - B) := by dsimp [F]; module
      rw [show E - D = (E - B) - (D - B) by module,
        show F - D = (F - B) - (D - B) by module, hE_B, hF_B, hD_basis]
      simp only [det2, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [(by linarith : 1 - α ≠ 0), (by linarith : 1 - β ≠ 0)]
      ring
    rw [hdet_expr]
    have h1a : 1 < 1 / (1 - α) := one_lt_one_div (by linarith) (by linarith)
    have h1b : 1 < 1 / (1 - β) := one_lt_one_div (by linarith) (by linarith)
    have hbig : 1 < x / (1 - α) + y / (1 - β) := by
      have hx_lt : x < x / (1 - α) := by
        rw [div_eq_mul_one_div]; exact lt_mul_of_one_lt_right hx_pos h1a
      have hy_lt : y < y / (1 - β) := by
        rw [div_eq_mul_one_div]; exact lt_mul_of_one_lt_right hy_pos h1b
      linarith
    have hpos : 0 < (1 - α) * (1 - β) * det2 (B - A) (C - A) *
        (x / (1 - α) + y / (1 - β) - 1) := by
      positivity
    exact hpos.ne'
  obtain ⟨I, hIDE, hIDF⟩ := circumcenter_of_noncollinear D E F hdet_DEF
  have hIEF : dist I E = dist I F := hIDE.symm.trans hIDF
  have hA_iso := projPt_isosceles hEA (dist_pos.mp hDA_pos) hAE_eq hIDE.symm
  have hB_iso := projPt_isosceles hEB hFB hBE_eq hIEF
  have hC_iso := projPt_isosceles hFC (dist_pos.mp hCD_pos).symm hCF_eq hIDF.symm
  -- Wait: `projPt A B I = projPt A E I` since `E - A = α • (B - A)` with `α > 0`!
  have hPAB_eq : projPt A B I = projPt A E I :=
    (projPt_scale hα0.ne' (show E - A = α • (B - A) by dsimp [E]; module)).symm
  have hPBA_eq : projPt B A I = projPt B E I :=
    (projPt_scale (by linarith : 1 - α ≠ 0)
      (show E - B = (1 - α) • (A - B) by dsimp [E]; module)).symm
  have hPBC_eq : projPt B C I = projPt B F I :=
    (projPt_scale (by linarith : 1 - β ≠ 0)
      (show F - B = (1 - β) • (C - B) by dsimp [F]; module)).symm
  have hPCB_eq : projPt C B I = projPt C F I :=
    (projPt_scale hβ0.ne' (show F - C = β • (B - C) by dsimp [F]; module)).symm
  let P_AB := projPt A B I
  let P_BC := projPt B C I
  let P_CD := projPt C D I
  let P_DA := projPt A D I
  have hr_AB_DA : dist I P_AB = dist I P_DA := by
    dsimp [P_AB, P_DA]; rw [hPAB_eq]; exact hA_iso.1
  have hr_AB_BC : dist I P_AB = dist I P_BC := by
    dsimp [P_AB, P_BC]
    rw [← projPt_symm (dist_pos.mp hAB_pos), hPBA_eq, hPBC_eq]
    exact hB_iso.1
  have hr_BC_CD : dist I P_BC = dist I P_CD := by
    dsimp [P_BC, P_CD]
    rw [← projPt_symm (dist_pos.mp hBC_pos), hPCB_eq]
    exact hC_iso.1
  let r := dist I P_AB
  have hr_pos : 0 < r := by
    by_contra hr0
    have hreq0 : r = 0 := le_antisymm (not_lt.mp hr0) dist_nonneg
    have hI_AB : I = P_AB := dist_eq_zero.mp hreq0
    have hI_BC : I = P_BC := dist_eq_zero.mp (hr_AB_BC.symm.trans hreq0)
    have hI_CD : I = P_CD := dist_eq_zero.mp (hr_BC_CD.symm.trans (hr_AB_BC.symm.trans hreq0))
    -- If `I` lies on lines `AB`, `BC`, `CD`, then `I = B` (since `det2 (B-A) (C-A) > 0`),
    -- and then `B` lies on line `CD` (contradicting `det2 (C-B) (D-B) > 0`).
    have hdet_AB_BC : det2 (B - A) (C - B) ≠ 0 := by
      have : det2 (B - A) (C - B) = det2 (B - A) (C - A) := by simp [det2]; ring
      rw [this]; exact h1.ne'
    have hI_eq_B : I = B := by
      have hAB_mem : ∃ t : ℝ, P_AB - A = t • (B - A) :=
        ⟨inner ℝ (I - A) (B - A) / inner ℝ (B - A) (B - A), by dsimp [P_AB, projPt]; module⟩
      have hBC_mem : ∃ s : ℝ, P_BC - B = s • (C - B) :=
        ⟨inner ℝ (I - B) (C - B) / inner ℝ (C - B) (C - B), by dsimp [P_BC, projPt]; module⟩
      rcases hAB_mem with ⟨t, ht⟩
      rcases hBC_mem with ⟨s, hs⟩
      have hIB1 : I - B = (t - 1) • (B - A) := by
        rw [hI_AB]; rw [show P_AB - B = (P_AB - A) - (B - A) by module, ht]; module
      have hIB2 : I - B = s • (C - B) := by rw [hI_BC]; exact hs
      have hdet0 : (t - 1) * det2 (B - A) (C - B) = 0 := by
        have h := congrArg (fun v => det2 v (C - B)) (hIB1.symm.trans hIB2)
        have hL : det2 ((t - 1) • (B - A)) (C - B) = (t - 1) * det2 (B - A) (C - B) := by
          simp [det2]; ring
        have hR : det2 (s • (C - B)) (C - B) = 0 := by simp [det2]; ring
        rw [hL, hR] at h; exact h
      have ht1 : t - 1 = 0 := (mul_eq_zero.mp hdet0).resolve_right hdet_AB_BC
      rw [ht1, zero_smul] at hIB1
      exact sub_eq_zero.mp hIB1
    have hCD_mem : ∃ u : ℝ, P_CD - C = u • (D - C) :=
      ⟨inner ℝ (I - C) (D - C) / inner ℝ (D - C) (D - C), by dsimp [P_CD, projPt]; module⟩
    rcases hCD_mem with ⟨u, hu⟩
    have hBC_lin : B - C = u • (D - C) := by
      rw [← hI_eq_B, hI_CD]; exact hu
    have hdet0 : det2 (C - B) (D - B) = 0 := by
      have h1' : B - C = u • (D - C) := hBC_lin
      rw [show D - B = (D - C) - (B - C) by module, show C - B = -(B - C) by module, h1']
      simp [det2]; ring
    exact h2.ne' hdet0
  -- Now prove `det2 (B - A) (I - A) > 0` via the signed-area sum identity!
  -- Let `r_s := det2 (B - A) (I - A) / dist A B`.
  let u₁ := (1 / dist A B) • (B - A)
  let u₂ := (1 / dist B C) • (C - B)
  let u₃ := (1 / dist C D) • (D - C)
  let u₄ := (1 / dist D A) • (A - D)
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]; rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm B A,
      one_div, inv_mul_cancel₀ hAB_pos.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    dsimp [u₂]; rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm C B,
      one_div, inv_mul_cancel₀ hBC_pos.ne']
  have hu₃ : ‖u₃‖ = 1 := by
    dsimp [u₃]; rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm D C,
      one_div, inv_mul_cancel₀ hCD_pos.ne']
  have hu₄ : ‖u₄‖ = 1 := by
    dsimp [u₄]; rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm A D,
      one_div, inv_mul_cancel₀ hDA_pos.ne']
  have hdet_proj : ∀ (X Y : EuclideanSpace ℝ (Fin 2)) (hXY : 0 < dist X Y),
      (det2 ((1 / dist X Y) • (Y - X)) (I - X)) ^ 2 = dist I (projPt X Y I) ^ 2 :=
    fun X Y hXY => (dist_projPt_sq hXY).symm
  have hI_A_perp : inner ℝ (I - A) (u₁ + u₄) = 0 := by
    have hEA' : u₁ = (1 / dist A D) • (E - A) := by
      have hAD_pos : 0 < dist A D := by rw [dist_comm]; exact hDA_pos
      dsimp [u₁, E]; rw [add_sub_cancel_left, smul_smul]; congr 1
      dsimp [α]; field_simp [hAB_pos.ne', hAD_pos.ne']
    have hDA' : u₄ = (1 / dist A D) • (A - D) := by
      dsimp [u₄]; rw [dist_comm D A]
    rw [hEA', hDA', show (1 / dist A D) • (E - A) + (1 / dist A D) • (A - D) =
      (1 / dist A D) • (E - D) by module, real_inner_smul_right]
    have hED : 2 * inner ℝ (I - A) (E - D) =
        (dist I D ^ 2 - dist I E ^ 2) - (dist A D ^ 2 - dist A E ^ 2) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have h1' := norm_sub_sq_real (I - A) (E - A)
      have h2' := norm_sub_sq_real (I - A) (D - A)
      rw [show (I - A) - (E - A) = I - E by module, norm_sub_rev E A] at h1'
      rw [show (I - A) - (D - A) = I - D by module, norm_sub_rev D A] at h2'
      rw [show E - D = (E - A) - (D - A) by module, inner_sub_right]
      linarith
    rw [hIDE, hAE_eq, sub_self, sub_self, sub_zero] at hED
    have : inner ℝ (I - A) (E - D) = 0 := by linarith
    rw [this, mul_zero]
  have hdet_eq_of_perp : ∀ (X : EuclideanSpace ℝ (Fin 2)) (u v : EuclideanSpace ℝ (Fin 2)),
      ‖u‖ = 1 → ‖v‖ = 1 → u + v ≠ 0 → inner ℝ (I - X) (u + v) = 0 →
      det2 u (I - X) = det2 v (I - X) := by
    intro X u v hu hv huv hperp
    have hid : (inner ℝ (u + v) (u + v)) * det2 (u - v) (I - X) =
        det2 (u - v) (u + v) * inner ℝ (I - X) (u + v) := by
      have hnu : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
        have h2 := congrArg (· ^ 2) hu
        rw [← real_inner_self_eq_norm_sq u, inner_eq_sum] at h2; nlinarith
      have hnv : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
        have h2 := congrArg (· ^ 2) hv
        rw [← real_inner_self_eq_norm_sq v, inner_eq_sum] at h2; nlinarith
      have hu_sq : u.ofLp 0 ^ 2 = 1 - u.ofLp 1 ^ 2 := by linarith
      have hv_sq : v.ofLp 0 ^ 2 = 1 - v.ofLp 1 ^ 2 := by linarith
      simp only [det2, inner_eq_sum, PiLp.add_apply, PiLp.sub_apply]
      ring_nf
      rw [show u.ofLp 0 ^ 3 = u.ofLp 0 * u.ofLp 0 ^ 2 by ring,
        show v.ofLp 0 ^ 3 = v.ofLp 0 * v.ofLp 0 ^ 2 by ring]
      simp only [hu_sq, hv_sq]
      ring
    rw [hperp, mul_zero] at hid
    have hne : inner ℝ (u + v) (u + v) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr huv)
    have h0 := (mul_eq_zero.mp hid).resolve_left hne
    simp only [det2, PiLp.sub_apply] at h0 ⊢
    linarith
  have hinner_perp_isosceles : ∀ (X Y₁ Y₂ : EuclideanSpace ℝ (Fin 2)),
      dist X Y₁ = dist X Y₂ → dist I Y₁ = dist I Y₂ → inner ℝ (I - X) (Y₁ - Y₂) = 0 := by
    intro X Y₁ Y₂ hdX hdI
    have hED : 2 * inner ℝ (I - X) (Y₁ - Y₂) =
        (dist I Y₂ ^ 2 - dist I Y₁ ^ 2) - (dist X Y₂ ^ 2 - dist X Y₁ ^ 2) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have h1' := norm_sub_sq_real (I - X) (Y₁ - X)
      have h2' := norm_sub_sq_real (I - X) (Y₂ - X)
      rw [show (I - X) - (Y₁ - X) = I - Y₁ by module, norm_sub_rev Y₁ X] at h1'
      rw [show (I - X) - (Y₂ - X) = I - Y₂ by module, norm_sub_rev Y₂ X] at h2'
      rw [show Y₁ - Y₂ = (Y₁ - X) - (Y₂ - X) by module, inner_sub_right]
      linarith
    rw [hdI, hdX, sub_self, sub_self, sub_zero] at hED
    linarith
  have hdet_A_D : det2 u₁ (I - A) = det2 u₄ (I - D) := by
    have hEA' : u₁ = (1 / dist A D) • (E - A) := by
      have hAD_pos : 0 < dist A D := by rw [dist_comm]; exact hDA_pos
      dsimp [u₁, E]; rw [add_sub_cancel_left, smul_smul]; congr 1
      dsimp [α]; field_simp [hAB_pos.ne', hAD_pos.ne']
    have hDA' : u₄ = (1 / dist A D) • (A - D) := by dsimp [u₄]; rw [dist_comm D A]
    have hperp : inner ℝ (I - A) (u₁ + u₄) = 0 := by
      rw [hEA', hDA', show (1 / dist A D) • (E - A) + (1 / dist A D) • (A - D) =
        (1 / dist A D) • (E - D) by module, inner_smul_right,
        hinner_perp_isosceles A E D hAE_eq hIDE.symm, mul_zero]
    have huv_ne : u₁ + u₄ ≠ 0 := by
      intro h0
      have h' : (1 / dist D A) • (A - D) = -((1 / dist A B) • (B - A)) :=
        eq_neg_of_add_eq_zero_right h0
      have h'' : A - D = (-(dist D A / dist A B)) • (B - A) := by
        have := congrArg (fun v => dist D A • v) h'
        simp only [smul_smul] at this
        rw [mul_one_div, div_self hDA_pos.ne', one_smul] at this
        rw [this]; module
      have hdet0 : det2 (A - D) (B - D) = 0 := by
        rw [show B - D = (B - A) + (A - D) by module, h'']
        simp [det2]; ring
      exact h4.ne' hdet0
    have h1' := hdet_eq_of_perp A u₁ u₄ hu₁ hu₄ huv_ne hperp
    have hDA0 : det2 u₄ (A - D) = 0 := by dsimp [u₄]; simp [det2]; ring
    rw [h1', show I - D = (I - A) + (A - D) by module]
    simp only [det2, PiLp.add_apply] at hDA0 ⊢
    linarith
  have hdet_A_B : det2 u₁ (I - A) = det2 u₂ (I - B) := by
    have hBE' : -u₁ = (1 / dist B E) • (E - B) := by
      dsimp [u₁, E]
      have hBE_len : dist B E = (1 - α) * dist A B := by
        rw [dist_eq_norm, show B - (A + α • (B - A)) = (1 - α) • (B - A) by module,
          norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm B A]
      rw [hBE_len, show A + α • (B - A) - B = (-(1 - α)) • (B - A) by module, smul_smul,
        show -((1 / dist A B) • (B - A)) = (-(1 / dist A B)) • (B - A) by module]
      congr 1; field_simp [(by linarith : 1 - α ≠ 0), hAB_pos.ne']
    have hBF' : u₂ = (1 / dist B E) • (F - B) := by
      dsimp [u₂, F]
      have hBF_len : dist B F = (1 - β) * dist B C := by
        rw [dist_eq_norm, show B - (C + β • (B - C)) = (1 - β) • (B - C) by module,
          norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm B C]
      rw [hBE_eq, hBF_len, show C + β • (B - C) - B = (1 - β) • (C - B) by module, smul_smul]
      congr 1; field_simp [(by linarith : 1 - β ≠ 0), hBC_pos.ne']
    have hperp : inner ℝ (I - B) ((-u₁) + (-u₂)) = 0 := by
      rw [show (-u₁) + (-u₂) = (1 / dist B E) • (E - F) by rw [hBE', hBF']; module,
        inner_smul_right, hinner_perp_isosceles B E F hBE_eq hIEF, mul_zero]
    have huv_ne : (-u₁) + (-u₂) ≠ 0 := by
      intro h0
      have : u₁ + u₂ = 0 := by
        have := neg_eq_zero.mpr h0; rw [neg_add, neg_neg, neg_neg] at this; exact this
      have h' : (1 / dist B C) • (C - B) = -((1 / dist A B) • (B - A)) :=
        eq_neg_of_add_eq_zero_right this
      have h'' : C - B = (-(dist B C / dist A B)) • (B - A) := by
        have := congrArg (fun v => dist B C • v) h'
        simp only [smul_smul] at this
        rw [mul_one_div, div_self hBC_pos.ne', one_smul] at this
        rw [this]; module
      have hdet0 : det2 (B - A) (C - A) = 0 := by
        rw [show C - A = (C - B) + (B - A) by module, h'']
        simp [det2]; ring
      exact h1.ne' hdet0
    have h1' := hdet_eq_of_perp B (-u₁) (-u₂) (by simpa using hu₁) (by simpa using hu₂) huv_ne hperp
    have hAB0 : det2 u₁ (B - A) = 0 := by dsimp [u₁]; simp [det2]; ring
    have h1'' : det2 u₁ (I - B) = det2 u₂ (I - B) := by
      simp only [det2, PiLp.neg_apply] at h1' ⊢; linarith
    rw [← h1'', show I - B = (I - A) - (B - A) by module]
    simp only [det2, PiLp.sub_apply] at hAB0 ⊢
    linarith
  have hdet_B_C : det2 u₂ (I - B) = det2 u₃ (I - C) := by
    have hCF' : u₃ = (1 / dist C D) • (D - C) := rfl
    have hCF2' : -u₂ = (1 / dist C D) • (F - C) := by
      dsimp [u₂, F]
      rw [show C + β • (B - C) - C = β • (B - C) by module, smul_smul]
      have h1' : (1 / dist B C) • (C - B) = -((1 / dist B C) • (B - C)) := by module
      rw [h1', neg_neg]
      congr 1; dsimp [β]; rw [dist_comm C B]; field_simp [hCD_pos.ne', hBC_pos.ne']
    have hperp : inner ℝ (I - C) ((-u₂) + (-u₃)) = 0 := by
      rw [show (-u₂) + (-u₃) = (1 / dist C D) • (F - D) by rw [hCF2', hCF']; module,
        inner_smul_right, hinner_perp_isosceles C F D hCF_eq hIDF.symm, mul_zero]
    have huv_ne : (-u₂) + (-u₃) ≠ 0 := by
      intro h0
      have h' : u₃ = -u₂ := by
        have := neg_eq_zero.mpr h0; rw [neg_add, neg_neg, neg_neg] at this
        exact (eq_neg_of_add_eq_zero_right this)
      have h'' : D - C = (-(dist C D / dist B C)) • (C - B) := by
        have := congrArg (fun v => dist C D • v) h'
        dsimp [u₃, u₂] at this
        simp only [smul_smul] at this
        rw [mul_one_div, div_self hCD_pos.ne', one_smul] at this
        rw [this]; module
      have hdet0 : det2 (C - B) (D - B) = 0 := by
        rw [show D - B = (D - C) + (C - B) by module, h'']
        simp [det2]; ring
      exact h2.ne' hdet0
    have h1' := hdet_eq_of_perp C (-u₂) (-u₃) (by simpa using hu₂) (by simpa using hu₃) huv_ne hperp
    have hBC0 : det2 u₂ (C - B) = 0 := by dsimp [u₂]; simp [det2]; ring
    have h1'' : det2 u₂ (I - C) = det2 u₃ (I - C) := by
      simp only [det2, PiLp.neg_apply] at h1' ⊢; linarith
    rw [← h1'', show I - C = (I - B) - (C - B) by module]
    simp only [det2, PiLp.sub_apply] at hBC0 ⊢
    linarith
  let r_s := det2 u₁ (I - A)
  have hr_s_pos : 0 < r_s := by
    have harea_sum : det2 (B - A) (I - A) + det2 (C - B) (I - B) +
        det2 (D - C) (I - C) + det2 (A - D) (I - D) =
        det2 (B - A) (C - A) + det2 (D - C) (A - C) := by
      simp [det2]; ring
    have h1' : det2 (B - A) (I - A) = r_s * dist A B := by
      dsimp [r_s, u₁]; simp [det2]; field_simp [hAB_pos.ne']
    have h2' : det2 (C - B) (I - B) = r_s * dist B C := by
      rw [show r_s = det2 u₂ (I - B) from hdet_A_B]
      dsimp [u₂]; simp [det2]; field_simp [hBC_pos.ne']
    have h3' : det2 (D - C) (I - C) = r_s * dist C D := by
      rw [show r_s = det2 u₃ (I - C) from hdet_A_B.trans hdet_B_C]
      dsimp [u₃]; simp [det2]; field_simp [hCD_pos.ne']
    have h4' : det2 (A - D) (I - D) = r_s * dist D A := by
      rw [show r_s = det2 u₄ (I - D) from hdet_A_D]
      dsimp [u₄]; simp [det2]; field_simp [hDA_pos.ne']
    rw [h1', h2', h3', h4'] at harea_sum
    have hpos_rhs : 0 < det2 (B - A) (C - A) + det2 (D - C) (A - C) := add_pos h1 h3
    have hpos_dist : 0 < dist A B + dist B C + dist C D + dist D A := by linarith
    nlinarith
  have hr_eq_rs : r = r_s := by
    have hsq := hdet_proj A B hAB_pos
    have hsq' : r_s ^ 2 = r ^ 2 := by simpa [r_s, u₁, r, P_AB] using hsq
    nlinarith [hr_pos, hr_s_pos]
  -- Helper: if `u, v` are unit vectors with `det2 u v > 0` and `det2 u w = r > 0` and
  -- `det2 v w = -r < 0`, then `inner ℝ w u > 0`.
  have hinner_pos_of_det2 : ∀ (u v w : EuclideanSpace ℝ (Fin 2)),
      ‖u‖ = 1 → ‖v‖ = 1 → 0 < det2 u v → det2 u w = r → det2 v w = -r →
      0 < inner ℝ w u := by
    intro u v w hu hv huv hdw1 hdw2
    have hdet_sum : det2 (u + v) w = 0 := by
      simp only [det2, PiLp.add_apply] at hdw1 hdw2 ⊢; linarith
    have huv_ne : u + v ≠ 0 := by
      intro h0
      have : v = -u := eq_neg_of_add_eq_zero_right h0
      rw [this] at huv; simp [det2] at huv; linarith
    obtain ⟨k, hk⟩ | h0 := (det2_eq_zero_iff_collinear (u + v) w).mp hdet_sum
    · rw [hk] at hdw1
      have hdw1' : k * det2 u v = r := by
        have h1' : det2 u (k • (u + v)) = k * det2 u v := by
          simp [det2]; ring
        linarith
      have hk_pos : 0 < k := by
        by_contra hk0
        have : k * det2 u v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hk0) huv.le
        linarith
      have hinner_uv : -1 < inner ℝ u v := by
        have hcs := abs_real_inner_le_norm u v
        rw [hu, hv, mul_one] at hcs
        have hne_neg1 : inner ℝ u v ≠ -1 := by
          intro heq
          have hsq0 : ‖u + v‖ ^ 2 = 0 := by
            rw [norm_add_sq_real, hu, hv, heq]; norm_num
          have : u + v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          exact huv_ne this
        exact lt_of_le_of_ne (abs_le.mp hcs).1 hne_neg1.symm
      rw [hk, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hu, one_pow,
        real_inner_comm]
      exact mul_pos hk_pos (by linarith)
    · exact False.elim (huv_ne h0)
  -- Apply `hinner_pos_of_det2` at `A, B, C, D`!
  have hsA_pos : 0 < inner ℝ (I - A) u₁ := by
    apply hinner_pos_of_det2 u₁ (-u₄) (I - A) hu₁ (by simpa using hu₄)
    · have h4' : det2 (B - A) (A - D) = -det2 (A - D) (B - D) := by simp [det2]; ring
      dsimp [u₁, u₄]
      have : det2 ((1 / dist A B) • (B - A)) (-((1 / dist D A) • (A - D))) =
          (1 / dist A B) * (1 / dist D A) * det2 (A - D) (B - D) := by
        simp [det2]; ring
      rw [this]; positivity
    · exact hr_eq_rs.symm
    · have hDA0 : det2 u₄ (A - D) = 0 := by dsimp [u₄]; simp [det2]; ring
      have h1' : det2 (-u₄) (I - A) = -det2 u₄ (I - D) := by
        rw [show I - A = (I - D) - (A - D) by module]
        simp only [det2, PiLp.neg_apply, PiLp.sub_apply] at hDA0 ⊢; linarith
      rw [h1', ← hdet_A_D]; exact congrArg Neg.neg hr_eq_rs.symm
  have hsB_pos : 0 < inner ℝ (I - B) u₂ := by
    apply hinner_pos_of_det2 u₂ (-u₁) (I - B) hu₂ (by simpa using hu₁)
    · dsimp [u₂, u₁]
      have h1' : det2 ((1 / dist B C) • (C - B)) (-((1 / dist A B) • (B - A))) =
          (1 / dist B C) * (1 / dist A B) * det2 (B - A) (C - A) := by
        simp [det2]; ring
      rw [h1']; positivity
    · rw [← hdet_A_B]; exact hr_eq_rs.symm
    · have hAB0 : det2 u₁ (B - A) = 0 := by dsimp [u₁]; simp [det2]; ring
      have h1' : det2 (-u₁) (I - B) = -det2 u₁ (I - A) := by
        rw [show I - B = (I - A) - (B - A) by module]
        simp only [det2, PiLp.neg_apply, PiLp.sub_apply] at hAB0 ⊢; linarith
      rw [h1']; exact congrArg Neg.neg hr_eq_rs.symm
  have hsC_pos : 0 < inner ℝ (I - C) u₃ := by
    apply hinner_pos_of_det2 u₃ (-u₂) (I - C) hu₃ (by simpa using hu₂)
    · dsimp [u₃, u₂]
      have h2' : det2 ((1 / dist C D) • (D - C)) (-((1 / dist B C) • (C - B))) =
          (1 / dist C D) * (1 / dist B C) * det2 (C - B) (D - B) := by
        simp [det2]; ring
      rw [h2']; positivity
    · rw [← hdet_B_C, ← hdet_A_B]; exact hr_eq_rs.symm
    · have hBC0 : det2 u₂ (C - B) = 0 := by dsimp [u₂]; simp [det2]; ring
      have h1' : det2 (-u₂) (I - C) = -det2 u₂ (I - B) := by
        rw [show I - C = (I - B) - (C - B) by module]
        simp only [det2, PiLp.neg_apply, PiLp.sub_apply] at hBC0 ⊢; linarith
      rw [h1', ← hdet_A_B]; exact congrArg Neg.neg hr_eq_rs.symm
  have hsD_pos : 0 < inner ℝ (I - D) u₄ := by
    apply hinner_pos_of_det2 u₄ (-u₃) (I - D) hu₄ (by simpa using hu₃)
    · dsimp [u₄, u₃]
      have h3' : det2 ((1 / dist D A) • (A - D)) (-((1 / dist C D) • (D - C))) =
          (1 / dist D A) * (1 / dist C D) * det2 (D - C) (A - C) := by
        simp [det2]; ring
      rw [h3']; positivity
    · rw [← hdet_A_D]; exact hr_eq_rs.symm
    · have hCD0 : det2 u₃ (D - C) = 0 := by dsimp [u₃]; simp [det2]; ring
      have h1' : det2 (-u₃) (I - D) = -det2 u₃ (I - C) := by
        rw [show I - D = (I - C) - (D - C) by module]
        simp only [det2, PiLp.neg_apply, PiLp.sub_apply] at hCD0 ⊢; linarith
      rw [h1', ← hdet_B_C, ← hdet_A_B]; exact congrArg Neg.neg hr_eq_rs.symm
  -- Also `inner ℝ (I - B) (-u₁) > 0`, `inner ℝ (I - C) (-u₂) > 0`, `inner ℝ (I - D) (-u₃) > 0`, `inner ℝ (I - A) (-u₄) > 0`!
  -- Because `inner ℝ (I - B) (-u₁) = dist A B - inner ℝ (I - A) u₁`! Wait: we can get `inner ℝ w v > 0` directly from `hinner_pos_of_det2`!
  -- Actually `hinner_pos_of_det2` gave `inner ℝ w u > 0` AND by swapping `u ↔ v` (with `-det2 v u = det2 u v > 0`) we get `inner ℝ w v > 0`!
  have hsB'_pos : 0 < inner ℝ (I - B) (-u₁) := by
    have hsum' : inner ℝ (I - B) u₂ = inner ℝ (I - B) (-u₁) := by
      have : u₂ + (-u₁) ≠ 0 := by
        intro h0; have : u₂ = u₁ := eq_neg_of_add_eq_zero_left h0 |> (by simpa using ·)
        have hdet0 : det2 (B - A) (C - A) = 0 := by
          have : (1 / dist B C) • (C - B) = (1 / dist A B) • (B - A) := this
          have h'' : C - B = (dist B C / dist A B) • (B - A) := by
            have := congrArg (fun v => dist B C • v) this
            simp only [smul_smul] at this
            rw [mul_one_div, div_self hBC_pos.ne', one_smul] at this
            rw [mul_one_div] at this; exact this
          rw [show C - A = (C - B) + (B - A) by module, h'']; simp [det2]; ring
        exact h1.ne' hdet0
      have hdet_sum : det2 (u₂ + (-u₁)) (I - B) = 0 := by
        have hAB0 : det2 u₁ (B - A) = 0 := by dsimp [u₁]; simp [det2]; ring
        have h1' : det2 (-u₁) (I - B) = -det2 u₁ (I - A) := by
          rw [show I - B = (I - A) - (B - A) by module]
          simp only [det2, PiLp.neg_apply, PiLp.sub_apply] at hAB0 ⊢; linarith
        simp only [det2, PiLp.add_apply] at *; linarith
      obtain ⟨k, hk⟩ | h0 := (det2_eq_zero_iff_collinear (u₂ + (-u₁)) (I - B)).mp hdet_sum
      · rw [hk, real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₂, norm_neg, hu₁,
          real_inner_comm (-u₁) u₂]
        ring
      · exact False.elim (this h0)
    linarith
  have hsC'_pos : 0 < inner ℝ (I - C) (-u₂) := by
    have hsum' : inner ℝ (I - C) u₃ = inner ℝ (I - C) (-u₂) := by
      have hne : u₃ + (-u₂) ≠ 0 := by
        intro h0; have : u₃ = u₂ := eq_neg_of_add_eq_zero_left h0 |> (by simpa using ·)
        have hdet0 : det2 (C - B) (D - B) = 0 := by
          have : (1 / dist C D) • (D - C) = (1 / dist B C) • (C - B) := this
          have h'' : D - C = (dist C D / dist B C) • (C - B) := by
            have := congrArg (fun v => dist C D • v) this
            simp only [smul_smul] at this
            rw [mul_one_div, div_self hCD_pos.ne', one_smul] at this
            rw [mul_one_div] at this; exact this
          rw [show D - B = (D - C) + (C - B) by module, h'']; simp [det2]; ring
        exact h2.ne' hdet0
      have hdet_sum : det2 (u₃ + (-u₂)) (I - C) = 0 := by
        have hBC0 : det2 u₂ (C - B) = 0 := by dsimp [u₂]; simp [det2]; ring
        have h1' : det2 (-u₂) (I - C) = -det2 u₂ (I - B) := by
          rw [show I - C = (I - B) - (C - B) by module]
          simp only [det2, PiLp.neg_apply, PiLp.sub_apply] at hBC0 ⊢; linarith
        simp only [det2, PiLp.add_apply] at *; linarith
      obtain ⟨k, hk⟩ | h0 := (det2_eq_zero_iff_collinear (u₃ + (-u₂)) (I - C)).mp hdet_sum
      · rw [hk, real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₃, norm_neg, hu₂,
          real_inner_comm (-u₂) u₃]
        ring
      · exact False.elim (hne h0)
    linarith
  have hsD'_pos : 0 < inner ℝ (I - D) (-u₃) := by
    have hsum' : inner ℝ (I - D) u₄ = inner ℝ (I - D) (-u₃) := by
      have hne : u₄ + (-u₃) ≠ 0 := by
        intro h0; have : u₄ = u₃ := eq_neg_of_add_eq_zero_left h0 |> (by simpa using ·)
        have hdet0 : det2 (D - C) (A - C) = 0 := by
          have : (1 / dist D A) • (A - D) = (1 / dist C D) • (D - C) := this
          have h'' : A - D = (dist D A / dist C D) • (D - C) := by
            have := congrArg (fun v => dist D A • v) this
            simp only [smul_smul] at this
            rw [mul_one_div, div_self hDA_pos.ne', one_smul] at this
            rw [mul_one_div] at this; exact this
          rw [show A - C = (A - D) + (D - C) by module, h'']; simp [det2]; ring
        exact h3.ne' hdet0
      have hdet_sum : det2 (u₄ + (-u₃)) (I - D) = 0 := by
        have hCD0 : det2 u₃ (D - C) = 0 := by dsimp [u₃]; simp [det2]; ring
        have h1' : det2 (-u₃) (I - D) = -det2 u₃ (I - C) := by
          rw [show I - D = (I - C) - (D - C) by module]
          simp only [det2, PiLp.neg_apply, PiLp.sub_apply] at hCD0 ⊢; linarith
        simp only [det2, PiLp.add_apply] at *; linarith
      obtain ⟨k, hk⟩ | h0 := (det2_eq_zero_iff_collinear (u₄ + (-u₃)) (I - D)).mp hdet_sum
      · rw [hk, real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₄, norm_neg, hu₃,
          real_inner_comm (-u₃) u₄]
        ring
      · exact False.elim (hne h0)
    linarith
  have hsA'_pos : 0 < inner ℝ (I - A) (-u₄) := by
    have hsum' : inner ℝ (I - A) u₁ = inner ℝ (I - A) (-u₄) := by
      have hne : u₁ + (-u₄) ≠ 0 := by
        intro h0; have : u₁ = u₄ := eq_neg_of_add_eq_zero_left h0 |> (by simpa using ·)
        have hdet0 : det2 (A - D) (B - D) = 0 := by
          have : (1 / dist A B) • (B - A) = (1 / dist D A) • (A - D) := this
          have h'' : B - A = (dist A B / dist D A) • (A - D) := by
            have := congrArg (fun v => dist A B • v) this
            simp only [smul_smul] at this
            rw [mul_one_div, div_self hAB_pos.ne', one_smul] at this
            rw [mul_one_div] at this; exact this
          rw [show B - D = (B - A) + (A - D) by module, h'']; simp [det2]; ring
        exact h4.ne' hdet0
      have hdet_sum : det2 (u₁ + (-u₄)) (I - A) = 0 := by
        have hDA0 : det2 u₄ (A - D) = 0 := by dsimp [u₄]; simp [det2]; ring
        have h1' : det2 (-u₄) (I - A) = -det2 u₄ (I - D) := by
          rw [show I - A = (I - D) - (A - D) by module]
          simp only [det2, PiLp.neg_apply, PiLp.sub_apply] at hDA0 ⊢; linarith
        simp only [det2, PiLp.add_apply] at *; linarith
      obtain ⟨k, hk⟩ | h0 := (det2_eq_zero_iff_collinear (u₁ + (-u₄)) (I - A)).mp hdet_sum
      · rw [hk, real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, norm_neg, hu₄,
          real_inner_comm (-u₄) u₁]
        ring
      · exact False.elim (hne h0)
    linarith
  -- Convert `0 < inner (I - X) u` and `0 < inner (I - Y) (-u)` to `0 ≤ t ≤ 1`!
  refine ⟨I, r, hr_pos,
    ⟨P_AB, mem_segment_of_inner_pos hAB_pos hsA_pos hsB'_pos, rfl, projPt_perp A B I (dist_pos.mp hAB_pos).symm⟩,
    ⟨P_BC, mem_segment_of_inner_pos hBC_pos hsB_pos hsC'_pos, hr_AB_BC.symm, projPt_perp B C I (dist_pos.mp hBC_pos).symm⟩,
    ⟨P_CD, mem_segment_of_inner_pos hCD_pos hsC_pos hsD'_pos, (hr_AB_BC.trans hr_BC_CD).symm, projPt_perp C D I (dist_pos.mp hCD_pos).symm⟩,
    ⟨projPt D A I, mem_segment_of_inner_pos hDA_pos hsD_pos hsA'_pos, ?_, projPt_perp D A I (dist_pos.mp hDA_pos).symm⟩⟩
  have hp_DA : projPt D A I = P_DA := projPt_symm (dist_pos.mp hDA_pos).symm
  rw [hp_DA]; exact hr_AB_DA.symm

end ConverseHelpers

set_option maxHeartbeats 800000 in
/-- **Pitot's theorem (converse direction)**: every non-degenerate convex quadrilateral
`A B C D` with `dist A B + dist C D = dist B C + dist D A` admits an inscribed circle
tangent to all four sides. -/
theorem pitot_converse {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hconv : IsConvexQuad A B C D)
    (hsum : dist A B + dist C D = dist B C + dist D A) :
    ∃ I r, HasIncircle A B C D I r := by
  rcases lt_trichotomy (dist A D) (dist A B) with hlt | heq | hgt
  · exact pitot_converse_lt hconv hsum hlt
  · -- Kite case: `dist A B = dist A D` and `dist B C = dist C D`.
    obtain ⟨hAB_pos, hBC_pos, hCD_pos, hDA_pos⟩ := convex_quad_sides_pos hconv
    rcases hconv with ⟨h1, h2, h3, h4⟩
    have hBC_CD : dist B C = dist C D := by rw [dist_comm D A] at hsum; linarith
    let c := dist A B
    let a := dist B C
    let s := c + a
    have hs_pos : 0 < s := add_pos hAB_pos hBC_pos
    have hs1 : c / s + a / s = 1 := by
      dsimp [s]; rw [← add_div, div_self hs_pos.ne']
    let I := (c / s) • C + (a / s) • A
    let r := det2 (B - A) (C - A) / s
    have hr_pos : 0 < r := div_pos h1 hs_pos
    have hIA : I - A = (c / s) • (C - A) := by
      dsimp [I]
      have hA1 : A = (c / s + a / s) • A := by rw [hs1, one_smul]
      nth_rw 2 [hA1]; rw [add_smul]; module
    have hIC : I - C = (a / s) • (A - C) := by
      dsimp [I]
      have hC1 : C = (c / s + a / s) • C := by rw [hs1, one_smul]
      nth_rw 2 [hC1]; rw [add_smul]; module
    have hIB : I - B = (c / s) • (C - B) + (a / s) • (A - B) := by
      dsimp [I]
      have hB1 : B = (c / s + a / s) • B := by rw [hs1, one_smul]
      nth_rw 1 [hB1]; rw [add_smul]; module
    have hID : I - D = (c / s) • (C - D) + (a / s) • (A - D) := by
      dsimp [I]
      have hD1 : D = (c / s + a / s) • D := by rw [hs1, one_smul]
      nth_rw 1 [hD1]; rw [add_smul]; module
    -- By SSS (`AB = AD` and `CB = CD`), `det2 (B - A) (C - A) = det2 (D - C) (A - C)`!
    have hdet_AC_eq : det2 (D - C) (A - C) = det2 (B - A) (C - A) := by
      have hdet_sq : ∀ p q : EuclideanSpace ℝ (Fin 2),
          det2 p q ^ 2 = inner ℝ p p * inner ℝ q q - inner ℝ p q ^ 2 := by
        intro p q; simp only [det2, inner_eq_sum]; ring
      have hinner_AC : inner ℝ (B - A) (C - A) = inner ℝ (D - A) (C - A) := by
        have h1' : 2 * inner ℝ (B - A) (C - A) = dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have := norm_sub_sq_real (B - A) (C - A)
          rw [show (B - A) - (C - A) = B - C by module, norm_sub_rev B A, norm_sub_rev C A] at this
          linarith
        have h2' : 2 * inner ℝ (D - A) (C - A) = dist A D ^ 2 + dist A C ^ 2 - dist D C ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have := norm_sub_sq_real (D - A) (C - A)
          rw [show (D - A) - (C - A) = D - C by module, norm_sub_rev D A, norm_sub_rev C A] at this
          linarith
        rw [heq, dist_comm D C, ← hBC_CD] at h2'; linarith
      have hnorm_BD : inner ℝ (B - A) (B - A) = inner ℝ (D - A) (D - A) := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_rev B A,
          norm_sub_rev D A, ← dist_eq_norm, ← dist_eq_norm, heq]
      have hsq : det2 (B - A) (C - A) ^ 2 = det2 (D - A) (C - A) ^ 2 := by
        rw [hdet_sq, hdet_sq, hnorm_BD, hinner_AC]
      have hdet_DAC : det2 (D - A) (C - A) = -det2 (D - C) (A - C) := by simp [det2]; ring
      rw [hdet_DAC, neg_sq] at hsq
      nlinarith [h1, h3]
    -- Helper: `dist I (projPt X Y I) = |det2 ((1 / dist X Y) • (Y - X)) (I - X)|`.
    have hdist_proj : ∀ (X Y : EuclideanSpace ℝ (Fin 2)) (hXY : 0 < dist X Y),
        dist I (projPt X Y I) ^ 2 = det2 ((1 / dist X Y) • (Y - X)) (I - X) ^ 2 :=
      fun X Y hXY => dist_projPt_sq hXY
    have hr_AB : dist I (projPt A B I) = r := by
      have hsq := hdist_proj A B hAB_pos
      have hdet : det2 ((1 / dist A B) • (B - A)) (I - A) = r := by
        rw [hIA]; dsimp [c, r, s]; simp [det2]; field_simp [hAB_pos.ne', hs_pos.ne']
      rw [hdet] at hsq; nlinarith [hr_pos, dist_nonneg (x := I) (y := projPt A B I)]
    have hr_BC : dist I (projPt B C I) = r := by
      have hsq := hdist_proj B C hBC_pos
      have hdet : det2 ((1 / dist B C) • (C - B)) (I - B) = r := by
        rw [hIB]; dsimp [a, r, s]; simp [det2]; field_simp [hBC_pos.ne', hs_pos.ne']; ring
      rw [hdet] at hsq; nlinarith [hr_pos, dist_nonneg (x := I) (y := projPt B C I)]
    have hr_CD : dist I (projPt C D I) = r := by
      have hsq := hdist_proj C D hCD_pos
      have hdet : det2 ((1 / dist C D) • (D - C)) (I - C) = r := by
        rw [hIC]; dsimp [a, r, s]; rw [← hBC_CD]
        have h1' : det2 ((1 / dist B C) • (D - C)) ((dist B C / (dist A B + dist B C)) • (A - C)) =
            det2 (D - C) (A - C) / (dist A B + dist B C) := by
          simp [det2]; field_simp [hBC_pos.ne', hs_pos.ne']
        rw [h1', hdet_AC_eq]
      rw [hdet] at hsq; nlinarith [hr_pos, dist_nonneg (x := I) (y := projPt C D I)]
    have hr_DA : dist I (projPt D A I) = r := by
      have hsq := hdist_proj D A hDA_pos
      have hdet : det2 ((1 / dist D A) • (A - D)) (I - D) = r := by
        rw [hID]; dsimp [c, r, s]
        have h1' : det2 ((1 / dist D A) • (A - D))
            ((dist A B / (dist A B + dist B C)) • (C - D) +
              (dist B C / (dist A B + dist B C)) • (A - D)) =
            det2 (D - C) (A - C) / (dist A B + dist B C) := by
          rw [dist_comm D A, heq]
          simp [det2]; field_simp [hAB_pos.ne', hs_pos.ne']; ring
        rw [h1', hdet_AC_eq]
      rw [hdet] at hsq; nlinarith [hr_pos, dist_nonneg (x := I) (y := projPt D A I)]
    -- Now check `0 ≤ inner (I - X) (Y - X)` and `inner (I - X) (Y - X) ≤ dist X Y ^ 2` for all 4 sides!
    -- At `A`: `inner (C - A) (B - A) = inner (C - A) (D - A)`. Since `det2 (B - A) (D - A) > 0`
    -- and `det2 (B - A) (C - A) = det2 (C - A) (D - A) > 0`, `inner (C - A) (B - A) > 0`.
    have hinner_CAB : 0 < inner ℝ (C - A) (B - A) := by
      have h_eq : inner ℝ (C - A) (B - A) = inner ℝ (C - A) (D - A) := by
        rw [real_inner_comm (B - A) (C - A), real_inner_comm (D - A) (C - A)]
        have h1' : 2 * inner ℝ (B - A) (C - A) = dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have := norm_sub_sq_real (B - A) (C - A)
          rw [show (B - A) - (C - A) = B - C by module, norm_sub_rev B A, norm_sub_rev C A] at this
          linarith
        have h2' : 2 * inner ℝ (D - A) (C - A) = dist A D ^ 2 + dist A C ^ 2 - dist D C ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have := norm_sub_sq_real (D - A) (C - A)
          rw [show (D - A) - (C - A) = D - C by module, norm_sub_rev D A, norm_sub_rev C A] at this
          linarith
        rw [heq, dist_comm D C, ← hBC_CD] at h2'; linarith
      have hdet_sum : det2 ((B - A) + (D - A)) (C - A) = 0 := by
        have : det2 (D - A) (C - A) = -det2 (B - A) (C - A) := by
          rw [← hdet_AC_eq]; simp [det2]; ring
        simp only [det2, PiLp.add_apply] at this ⊢; linarith
      have hne : (B - A) + (D - A) ≠ 0 := by
        intro h0; have : D - A = -(B - A) := eq_neg_of_add_eq_zero_right h0
        have : det2 (A - D) (B - D) = 0 := by
          rw [show A - D = -(D - A) by module, show B - D = (B - A) - (D - A) by module, this]
          simp [det2]; ring
        linarith
      obtain ⟨k, hk⟩ | h0 := (det2_eq_zero_iff_collinear ((B - A) + (D - A)) (C - A)).mp hdet_sum
      · have hk_pos : 0 < k := by
          have hdet_BD : det2 (B - A) (D - A) = det2 (A - D) (B - D) := by simp [det2]; ring
          have h1' : det2 (B - A) (C - A) = k * det2 (B - A) (D - A) := by
            rw [hk]; simp [det2]; ring
          rw [hdet_BD] at h1'
          by_contra hk0
          have : k * det2 (A - D) (B - D) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hk0) h4.le
          linarith
        have hcs : -(dist A B ^ 2) < inner ℝ (D - A) (B - A) := by
          have hcs0 := abs_real_inner_le_norm (D - A) (B - A)
          rw [norm_sub_rev D A, norm_sub_rev B A, ← dist_eq_norm, ← dist_eq_norm, ← heq] at hcs0
          have hne_neg : inner ℝ (D - A) (B - A) ≠ -(dist A B ^ 2) := by
            intro heq'
            have hsq0 : ‖(B - A) + (D - A)‖ ^ 2 = 0 := by
              rw [norm_add_sq_real, norm_sub_rev B A, norm_sub_rev D A, ← dist_eq_norm,
                ← dist_eq_norm, heq, real_inner_comm (D - A) (B - A), heq']
              ring
            exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
          exact lt_of_le_of_ne (by nlinarith [abs_le.mp hcs0]) hne_neg.symm
        rw [hk, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq,
          norm_sub_rev B A, ← dist_eq_norm]
        exact mul_pos hk_pos (by linarith only [hcs])
      · exact False.elim (hne h0)
    have hinner_ACB : 0 < inner ℝ (A - C) (B - C) := by
      have hdet_sum : det2 ((B - C) + (D - C)) (A - C) = 0 := by
        have hBC' : det2 (B - C) (A - C) = -det2 (B - A) (C - A) := by simp [det2]; ring
        have hDC' : det2 (D - C) (A - C) = det2 (B - A) (C - A) := hdet_AC_eq
        simp only [det2, PiLp.add_apply] at hBC' hDC' ⊢; linarith
      have hne : (B - C) + (D - C) ≠ 0 := by
        intro h0; have : D - C = -(B - C) := eq_neg_of_add_eq_zero_right h0
        have : det2 (C - B) (D - B) = 0 := by
          rw [show D - B = (D - C) + (C - B) by module, this]; simp [det2]; ring
        linarith
      obtain ⟨k, hk⟩ | h0 := (det2_eq_zero_iff_collinear ((B - C) + (D - C)) (A - C)).mp hdet_sum
      · have hk_pos : 0 < k := by
          have hdet_BD : det2 (B - C) (D - C) = -det2 (C - B) (D - B) := by simp [det2]; ring
          have h1' : det2 (B - C) (A - C) = k * det2 (B - C) (D - C) := by
            rw [hk]; simp [det2]; ring
          have h1'' : det2 (B - C) (A - C) = -det2 (B - A) (C - A) := by simp [det2]; ring
          rw [hdet_BD, h1''] at h1'
          by_contra hk0
          have : k * (-det2 (C - B) (D - B)) ≥ 0 :=
            mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hk0) (by linarith)
          linarith
        have hcs : -(dist B C ^ 2) < inner ℝ (D - C) (B - C) := by
          have hcs0 := abs_real_inner_le_norm (D - C) (B - C)
          rw [norm_sub_rev D C, norm_sub_rev B C, ← dist_eq_norm, ← dist_eq_norm,
            ← hBC_CD, dist_comm C B] at hcs0
          have hne_neg : inner ℝ (D - C) (B - C) ≠ -(dist B C ^ 2) := by
            intro heq'
            have hsq0 : ‖(B - C) + (D - C)‖ ^ 2 = 0 := by
              rw [norm_add_sq_real, norm_sub_rev B C, norm_sub_rev D C, ← dist_eq_norm,
                ← dist_eq_norm, ← hBC_CD, dist_comm C B, real_inner_comm (D - C) (B - C), heq']
              ring
            exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
          exact lt_of_le_of_ne (by nlinarith [abs_le.mp hcs0]) hne_neg.symm
        rw [hk, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq,
          norm_sub_rev B C, ← dist_eq_norm, dist_comm C B]
        exact mul_pos hk_pos (by linarith only [hcs])
      · exact False.elim (hne h0)
    -- `inner (I - A) (B - A) > 0` and `inner (I - C) (B - C) > 0`:
    have htAB0 : 0 < inner ℝ (I - A) (B - A) := by
      rw [hIA, real_inner_smul_left]; exact mul_pos (div_pos hAB_pos hs_pos) hinner_CAB
    have htCB0 : 0 < inner ℝ (I - C) (B - C) := by
      rw [hIC, real_inner_smul_left]; exact mul_pos (div_pos hBC_pos hs_pos) hinner_ACB
    -- Also `inner (I - B) (A - B) > 0` and `inner (I - B) (C - B) > 0`:
    have htBA0 : 0 < inner ℝ (I - B) (A - B) := by
      rw [hIB, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_sub_rev A B, ← dist_eq_norm]
      have hcs := abs_real_inner_le_norm (C - B) (A - B)
      rw [norm_sub_rev C B, norm_sub_rev A B, ← dist_eq_norm, ← dist_eq_norm, dist_comm B A] at hcs
      have hne_neg : inner ℝ (C - B) (A - B) ≠ -(a * c) := by
        intro heq'
        have hdet0 : det2 (B - A) (C - A) = 0 := by
          have hsq : det2 (C - B) (A - B) ^ 2 =
              inner ℝ (C - B) (C - B) * inner ℝ (A - B) (A - B) - inner ℝ (C - B) (A - B) ^ 2 := by
            simp only [det2, inner_eq_sum]; ring
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_rev C B,
            norm_sub_rev A B, ← dist_eq_norm, ← dist_eq_norm, heq'] at hsq
          have hdet_eq : det2 (C - B) (A - B) = det2 (B - A) (C - A) := by simp [det2]; ring
          rw [hdet_eq] at hsq
          dsimp [a, c] at hsq
          rw [dist_comm B A] at hsq
          exact sq_eq_zero_iff.mp (by rw [hsq]; ring)
        exact h1.ne' hdet0
      have hgt_neg : -(a * c) < inner ℝ (C - B) (A - B) := by
        have := (abs_le.mp hcs).1; exact lt_of_le_of_ne this hne_neg.symm
      have h1' : (c / s) * (-(a * c)) < (c / s) * inner ℝ (C - B) (A - B) :=
        mul_lt_mul_of_pos_left hgt_neg (div_pos hAB_pos hs_pos)
      have h2' : (c / s) * (-(a * c)) + (a / s) * c ^ 2 = 0 := by ring
      rw [dist_comm B A]
      change 0 < (c / s) * inner ℝ (C - B) (A - B) + (a / s) * c ^ 2
      linarith only [h1', h2']
    have hmem_seg : ∀ (X Y : EuclideanSpace ℝ (Fin 2)) (hXY : 0 < dist X Y),
        0 ≤ inner ℝ (I - X) (Y - X) → 0 ≤ inner ℝ (I - Y) (X - Y) →
        projPt X Y I ∈ segment ℝ X Y := by
      intro X Y hXY h1' h2'
      have hnorm : inner ℝ (Y - X) (Y - X) = dist X Y ^ 2 := by
        rw [real_inner_self_eq_norm_sq, dist_eq_norm, norm_sub_rev]
      have hsub : inner ℝ (I - Y) (X - Y) = dist X Y ^ 2 - inner ℝ (I - X) (Y - X) := by
        rw [show I - Y = (I - X) - (Y - X) by module, show X - Y = -(Y - X) by module,
          inner_neg_right, inner_sub_left, hnorm]; ring
      apply mem_segment_projPt
      · rw [hnorm]; positivity
      · rw [hnorm, div_le_one (by positivity)]; linarith
    have htBC0 : 0 < inner ℝ (I - B) (C - B) := by
      rw [hIB, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_sub_rev C B, ← dist_eq_norm]
      have hcs := abs_real_inner_le_norm (A - B) (C - B)
      rw [norm_sub_rev A B, norm_sub_rev C B, ← dist_eq_norm, ← dist_eq_norm, dist_comm B A] at hcs
      have hne_neg : inner ℝ (A - B) (C - B) ≠ -(c * a) := by
        intro heq'
        have hdet0 : det2 (B - A) (C - A) = 0 := by
          have hsq : det2 (A - B) (C - B) ^ 2 =
              inner ℝ (A - B) (A - B) * inner ℝ (C - B) (C - B) - inner ℝ (A - B) (C - B) ^ 2 := by
            simp only [det2, inner_eq_sum]; ring
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_rev A B,
            norm_sub_rev C B, ← dist_eq_norm, ← dist_eq_norm, dist_comm B A, heq'] at hsq
          have hdet_eq : det2 (A - B) (C - B) = -det2 (B - A) (C - A) := by simp [det2]; ring
          rw [hdet_eq, neg_sq] at hsq
          dsimp [a, c] at hsq
          exact sq_eq_zero_iff.mp (by rw [hsq]; ring)
        exact h1.ne' hdet0
      have hgt_neg : -(c * a) < inner ℝ (A - B) (C - B) := by
        have := (abs_le.mp hcs).1; exact lt_of_le_of_ne this hne_neg.symm
      have h1' : (a / s) * (-(c * a)) < (a / s) * inner ℝ (A - B) (C - B) :=
        mul_lt_mul_of_pos_left hgt_neg (div_pos hBC_pos hs_pos)
      have h2' : (c / s) * a ^ 2 + (a / s) * (-(c * a)) = 0 := by ring
      change 0 < (c / s) * a ^ 2 + (a / s) * inner ℝ (A - B) (C - B)
      linarith only [h1', h2']
    have htDA0 : 0 < inner ℝ (I - A) (D - A) := by
      have h_eq : inner ℝ (C - A) (B - A) = inner ℝ (C - A) (D - A) := by
        rw [real_inner_comm (B - A) (C - A), real_inner_comm (D - A) (C - A)]
        have h1' : 2 * inner ℝ (B - A) (C - A) = dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have := norm_sub_sq_real (B - A) (C - A)
          rw [show (B - A) - (C - A) = B - C by module, norm_sub_rev B A, norm_sub_rev C A] at this
          linarith
        have h2' : 2 * inner ℝ (D - A) (C - A) = dist A D ^ 2 + dist A C ^ 2 - dist D C ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have := norm_sub_sq_real (D - A) (C - A)
          rw [show (D - A) - (C - A) = D - C by module, norm_sub_rev D A, norm_sub_rev C A] at this
          linarith
        rw [heq, dist_comm D C, ← hBC_CD] at h2'; linarith
      rw [hIA, real_inner_smul_left, ← h_eq]; exact mul_pos (div_pos hAB_pos hs_pos) hinner_CAB
    have htDC0 : 0 < inner ℝ (I - C) (D - C) := by
      have h_eq : inner ℝ (A - C) (B - C) = inner ℝ (A - C) (D - C) := by
        rw [real_inner_comm (B - C) (A - C), real_inner_comm (D - C) (A - C)]
        have h1' : 2 * inner ℝ (B - C) (A - C) = dist C B ^ 2 + dist C A ^ 2 - dist B A ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have := norm_sub_sq_real (B - C) (A - C)
          rw [show (B - C) - (A - C) = B - A by module, norm_sub_rev B C, norm_sub_rev A C] at this
          linarith
        have h2' : 2 * inner ℝ (D - C) (A - C) = dist C D ^ 2 + dist C A ^ 2 - dist D A ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have := norm_sub_sq_real (D - C) (A - C)
          rw [show (D - C) - (A - C) = D - A by module, norm_sub_rev D C, norm_sub_rev A C] at this
          linarith
        rw [dist_comm C B, dist_comm B A] at h1'
        rw [← hBC_CD, dist_comm D A, heq] at h2'
        linarith only [h1', h2']
      rw [hIC, real_inner_smul_left, ← h_eq]; exact mul_pos (div_pos hBC_pos hs_pos) hinner_ACB
    have htD_A0 : 0 < inner ℝ (I - D) (A - D) := by
      rw [hID, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_sub_rev A D, ← dist_eq_norm, dist_comm D A, heq]
      have hcs := abs_real_inner_le_norm (C - D) (A - D)
      rw [norm_sub_rev C D, norm_sub_rev A D, ← dist_eq_norm, ← dist_eq_norm, dist_comm D C,
        ← hBC_CD, dist_comm D A, heq] at hcs
      have hne_neg : inner ℝ (C - D) (A - D) ≠ -(a * c) := by
        intro heq'
        have hdet0 : det2 (D - C) (A - C) = 0 := by
          have hsq : det2 (C - D) (A - D) ^ 2 =
              inner ℝ (C - D) (C - D) * inner ℝ (A - D) (A - D) - inner ℝ (C - D) (A - D) ^ 2 := by
            simp only [det2, inner_eq_sum]; ring
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_rev C D,
            norm_sub_rev A D, ← dist_eq_norm, ← dist_eq_norm, dist_comm D C, ← hBC_CD,
            dist_comm D A, heq, heq'] at hsq
          have hdet_eq : det2 (C - D) (A - D) = -det2 (D - C) (A - C) := by simp [det2]; ring
          rw [hdet_eq, neg_sq] at hsq
          dsimp [a, c] at hsq
          exact sq_eq_zero_iff.mp (by rw [hsq]; ring)
        exact h3.ne' hdet0
      have hgt_neg : -(a * c) < inner ℝ (C - D) (A - D) := by
        have := (abs_le.mp hcs).1; exact lt_of_le_of_ne this hne_neg.symm
      have h1' : (c / s) * (-(a * c)) < (c / s) * inner ℝ (C - D) (A - D) :=
        mul_lt_mul_of_pos_left hgt_neg (div_pos hAB_pos hs_pos)
      have h2' : (c / s) * (-(a * c)) + (a / s) * dist A B ^ 2 = 0 := by
        dsimp [a, c]; ring
      linarith only [h1', h2']
    have htD_C0 : 0 < inner ℝ (I - D) (C - D) := by
      rw [hID, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_sub_rev C D, ← dist_eq_norm, dist_comm D C, ← hBC_CD]
      have hcs := abs_real_inner_le_norm (A - D) (C - D)
      rw [norm_sub_rev A D, norm_sub_rev C D, ← dist_eq_norm, ← dist_eq_norm, dist_comm D C,
        ← hBC_CD, dist_comm D A, heq] at hcs
      have hne_neg : inner ℝ (A - D) (C - D) ≠ -(c * a) := by
        intro heq'
        have hdet0 : det2 (D - C) (A - C) = 0 := by
          have hsq : det2 (A - D) (C - D) ^ 2 =
              inner ℝ (A - D) (A - D) * inner ℝ (C - D) (C - D) - inner ℝ (A - D) (C - D) ^ 2 := by
            simp only [det2, inner_eq_sum]; ring
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_rev A D,
            norm_sub_rev C D, ← dist_eq_norm, ← dist_eq_norm, dist_comm D C, ← hBC_CD,
            dist_comm D A, heq, heq'] at hsq
          have hdet_eq : det2 (A - D) (C - D) = det2 (D - C) (A - C) := by simp [det2]; ring
          rw [hdet_eq] at hsq
          dsimp [a, c] at hsq
          exact sq_eq_zero_iff.mp (by rw [hsq]; ring)
        exact h3.ne' hdet0
      have hgt_neg : -(c * a) < inner ℝ (A - D) (C - D) := by
        have := (abs_le.mp hcs).1; exact lt_of_le_of_ne this hne_neg.symm
      have h1' : (a / s) * (-(c * a)) < (a / s) * inner ℝ (A - D) (C - D) :=
        mul_lt_mul_of_pos_left hgt_neg (div_pos hBC_pos hs_pos)
      have h2' : (c / s) * a ^ 2 + (a / s) * (-(c * a)) = 0 := by ring
      change 0 < (c / s) * a ^ 2 + (a / s) * inner ℝ (A - D) (C - D)
      linarith only [h1', h2']
    refine ⟨I, r, hr_pos,
      ⟨projPt A B I, hmem_seg A B hAB_pos htAB0.le htBA0.le, hr_AB, projPt_perp A B I (dist_pos.mp hAB_pos).symm⟩,
      ⟨projPt B C I, hmem_seg B C hBC_pos htBC0.le htCB0.le, hr_BC, projPt_perp B C I (dist_pos.mp hBC_pos).symm⟩,
      ⟨projPt C D I, hmem_seg C D hCD_pos htDC0.le htD_C0.le, hr_CD, projPt_perp C D I (dist_pos.mp hCD_pos).symm⟩,
      ⟨projPt D A I, hmem_seg D A hDA_pos htD_A0.le htDA0.le, hr_DA, projPt_perp D A I (dist_pos.mp hDA_pos).symm⟩⟩
  · -- Reflect across x-axis `p ↦ mk2 (p 0) (-p 1)` and swap `B ↔ D` to reduce to `pitot_converse_lt`!
    let refl (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := mk2 (p 0) (-p 1)
    have hrefl_dist : ∀ p q, dist (refl p) (refl q) = dist p q := by
      intro p q
      simp only [dist_eq_norm, refl]
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_eq_sum, inner_eq_sum]
      simp [mk2]; ring
    have hrefl_det2 : ∀ p q, det2 (refl p) (refl q) = -det2 p q := by
      intro p q; simp [det2, refl]; ring
    have hrefl_sub : ∀ p q, refl p - refl q = refl (p - q) := by
      intro p q; ext i; fin_cases i
      · simp [refl]
      · simp [refl]; ring
    have hconv' : IsConvexQuad (refl A) (refl D) (refl C) (refl B) := by
      rcases hconv with ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrefl_sub, hrefl_sub, hrefl_det2]
        have : -det2 (D - A) (C - A) = det2 (D - C) (A - C) := by simp [det2]; ring
        linarith
      · rw [hrefl_sub, hrefl_sub, hrefl_det2]
        have : -det2 (C - D) (B - D) = det2 (C - B) (D - B) := by simp [det2]; ring
        linarith
      · rw [hrefl_sub, hrefl_sub, hrefl_det2]
        have : -det2 (B - C) (A - C) = det2 (B - A) (C - A) := by simp [det2]; ring
        linarith
      · rw [hrefl_sub, hrefl_sub, hrefl_det2]
        have : -det2 (A - B) (D - B) = det2 (A - D) (B - D) := by simp [det2]; ring
        linarith
    have hsum' : dist (refl A) (refl D) + dist (refl C) (refl B) =
        dist (refl D) (refl C) + dist (refl B) (refl A) := by
      simp only [hrefl_dist]; rw [dist_comm C B, dist_comm B A, dist_comm D C, dist_comm A D]
      linarith
    have hlt' : dist (refl A) (refl B) < dist (refl A) (refl D) := by
      simp only [hrefl_dist]; exact hgt
    obtain ⟨I', r, hr, hAD', hDC', hCB', hBA'⟩ := pitot_converse_lt hconv' hsum' hlt'
    have hrefl_inv : ∀ p, refl (refl p) = p := by
      intro p; ext i; fin_cases i <;> simp [refl]
    have hrefl_seg : ∀ {X Y P}, P ∈ segment ℝ (refl X) (refl Y) → refl P ∈ segment ℝ X Y := by
      intro X Y P hP
      rw [segment_eq_image] at hP ⊢
      rcases hP with ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      ext i; fin_cases i
      · simp [refl]
      · simp [refl]; ring
    have hrefl_inner : ∀ p q, inner ℝ (refl p) (refl q) = inner ℝ p q := by
      intro p q; rw [inner_eq_sum, inner_eq_sum]; simp [refl]
    refine ⟨refl I', r, hr, ?_, ?_, ?_, ?_⟩
    · rcases hBA' with ⟨P, hP, hPr, hPp⟩
      refine ⟨refl P, segment_symm ℝ A B ▸ hrefl_seg hP, ?_, ?_⟩
      · rw [hrefl_dist]; exact hPr
      · rw [hrefl_sub, show B - A = refl (refl B - refl A) by rw [← hrefl_sub, hrefl_inv, hrefl_inv],
          hrefl_inner, ← neg_sub (refl A) (refl B), inner_neg_right, hPp, neg_zero]
    · rcases hCB' with ⟨P, hP, hPr, hPp⟩
      refine ⟨refl P, segment_symm ℝ B C ▸ hrefl_seg hP, ?_, ?_⟩
      · rw [hrefl_dist]; exact hPr
      · rw [hrefl_sub, show C - B = refl (refl C - refl B) by rw [← hrefl_sub, hrefl_inv, hrefl_inv],
          hrefl_inner, ← neg_sub (refl B) (refl C), inner_neg_right, hPp, neg_zero]
    · rcases hDC' with ⟨P, hP, hPr, hPp⟩
      refine ⟨refl P, segment_symm ℝ C D ▸ hrefl_seg hP, ?_, ?_⟩
      · rw [hrefl_dist]; exact hPr
      · rw [hrefl_sub, show D - C = refl (refl D - refl C) by rw [← hrefl_sub, hrefl_inv, hrefl_inv],
          hrefl_inner, ← neg_sub (refl C) (refl D), inner_neg_right, hPp, neg_zero]
    · rcases hAD' with ⟨P, hP, hPr, hPp⟩
      refine ⟨refl P, segment_symm ℝ D A ▸ hrefl_seg hP, ?_, ?_⟩
      · rw [hrefl_dist]; exact hPr
      · rw [hrefl_sub, show A - D = refl (refl A - refl D) by rw [← hrefl_sub, hrefl_inv, hrefl_inv],
          hrefl_inner, ← neg_sub (refl D) (refl A), inner_neg_right, hPp, neg_zero]

end PitotTheorem
