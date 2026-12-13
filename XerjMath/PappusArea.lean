/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pappus's Area Theorem

This file formalizes **Pappus's area theorem** in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`):
for any triangle `A, B, C` and two arbitrary parallelograms `ABDE` (with `D = B + u`, `E = A + u`)
and `CAFG` (with `F = A + v`, `G = C + v`) erected on sides `AB` and `CA` such that the lines
`DE` and `FG` meet at `H`, the parallelogram `BCLK` on `BC` with translation vector `A - H`
satisfies:
1. `pappus_signed_area`: `signedAreaParallelogram B C (A - H) = signedAreaParallelogram A B u + signedAreaParallelogram C A v`.
2. `pappus_area`: when `signedAreaParallelogram A B u` and `signedAreaParallelogram C A v` have
   the same sign, `areaParallelogram B C (A - H) = areaParallelogram A B u + areaParallelogram C A v`.
3. `pythagoras_from_pappus`: specializing to a right triangle at `A` with squares on the three
   sides recovers `dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2`.
-/

namespace PappusArea

public section

/-- 2D determinant (signed parallelogram area) of two vectors in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] public def det2 (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * y 1 - x 1 * y 0

/-- Signed area of the parallelogram with base edge `A → B` and side vector `u`. -/
@[expose] public def signedAreaParallelogram (A B u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  det2 (B - A) u

/-- Unsigned area of the parallelogram with base edge `A → B` and side vector `u`. -/
@[expose] public def areaParallelogram (A B u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |signedAreaParallelogram A B u|

private lemma det2_sub_left (x y z : EuclideanSpace ℝ (Fin 2)) :
    det2 (x - y) z = det2 x z - det2 y z := by
  simp only [det2, PiLp.sub_apply]
  ring

private lemma det2_neg_right (x y : EuclideanSpace ℝ (Fin 2)) :
    det2 x (-y) = -det2 x y := by
  simp only [det2, PiLp.neg_apply]
  ring

private lemma det2_add_smul_self (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    det2 x (y + t • x) = det2 x y := by
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Pappus's Area Theorem (signed version)**: if `H` lies on both the line through `A + u`
parallel to `AB` and the line through `A + v` parallel to `CA`, then
`signedAreaParallelogram B C (A - H) = signedAreaParallelogram A B u + signedAreaParallelogram C A v`. -/
public theorem pappus_signed_area (A B C u v H : EuclideanSpace ℝ (Fin 2))
    (hH₁ : ∃ t : ℝ, H = A + u + t • (B - A))
    (hH₂ : ∃ s : ℝ, H = A + v + s • (A - C)) :
    signedAreaParallelogram B C (A - H) =
      signedAreaParallelogram A B u + signedAreaParallelogram C A v := by
  rcases hH₁ with ⟨t, ht⟩
  rcases hH₂ with ⟨s, hs⟩
  have h1 : det2 (B - A) (H - A) = det2 (B - A) u := by
    have : H - A = u + t • (B - A) := by rw [ht]; module
    rw [this, det2_add_smul_self]
  have h2 : det2 (A - C) (H - A) = det2 (A - C) v := by
    have : H - A = v + s • (A - C) := by rw [hs]; module
    rw [this, det2_add_smul_self]
  simp only [signedAreaParallelogram]
  have hBC : C - B = -((B - A) + (A - C)) := by module
  rw [hBC, show A - H = -(H - A) by module]
  simp only [det2, PiLp.neg_apply, PiLp.add_apply] at h1 h2 ⊢
  linarith

/-- **Pappus's Area Theorem (unsigned area version)**: when the two parallelograms have the same
orientation (`0 ≤ signedAreaParallelogram A B u * signedAreaParallelogram C A v`),
`areaParallelogram B C (A - H) = areaParallelogram A B u + areaParallelogram C A v`. -/
public theorem pappus_area (A B C u v H : EuclideanSpace ℝ (Fin 2))
    (hH₁ : ∃ t : ℝ, H = A + u + t • (B - A))
    (hH₂ : ∃ s : ℝ, H = A + v + s • (A - C))
    (hsame : 0 ≤ signedAreaParallelogram A B u * signedAreaParallelogram C A v) :
    areaParallelogram B C (A - H) =
      areaParallelogram A B u + areaParallelogram C A v := by
  simp only [areaParallelogram]
  rw [pappus_signed_area A B C u v H hH₁ hH₂]
  by_cases ha0 : signedAreaParallelogram A B u = 0
  · rw [ha0, zero_add, abs_zero, zero_add]
  · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · have hb : signedAreaParallelogram C A v ≤ 0 := by
        by_contra h
        push Not at h
        exact absurd (mul_neg_of_neg_of_pos ha_neg h) (not_lt.mpr hsame)
      rw [abs_of_nonpos (add_nonpos ha_neg.le hb), abs_of_nonpos ha_neg.le, abs_of_nonpos hb]
      ring
    · have hb : 0 ≤ signedAreaParallelogram C A v := nonneg_of_mul_nonneg_right hsame ha_pos
      rw [abs_of_nonneg (add_nonneg ha_pos.le hb), abs_of_nonneg ha_pos.le, abs_of_nonneg hb]

/-- **Pythagorean Theorem as a specialization of Pappus's Area Theorem**: for a right triangle
`A, B, C` at `A` (`⟪B - A, C - A⟫ = 0`), erecting squares on `AB` and `CA` yields
`dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2`. -/
public theorem pythagoras_from_pappus (A B C : EuclideanSpace ℝ (Fin 2))
    (hright : @inner ℝ _ _ (B - A) (C - A) = 0) :
    dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2 := by
  let rot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x =>
    WithLp.toLp 2 ![-x 1, x 0]
  let u : EuclideanSpace ℝ (Fin 2) := rot (B - A)
  let v : EuclideanSpace ℝ (Fin 2) := rot (A - C)
  -- Since `B - A ⊥ A - C`, `u = rot (B - A)` is parallel to `A - C` and `v = rot (A - C)` is
  -- parallel to `B - A`?Wait: `A + u + v` lies on BOTH lines `A + u + t (B - A)` and `A + v + s (A - C)`?
  -- Wait: `A + u + v` is `A + u + v`! That requires `v` to be parallel to `B - A` and `u` parallel to `A - C`!
  -- Yes! Since `⟪B - A, A - C⟫ = 0`, `rot (A - C)` IS parallel to `B - A` (when `A ≠ C`)!
  -- Wait: if `B - A = 0` or `A - C = 0`, `dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2` is trivial!
  by_cases hAB : B - A = 0
  · have hBA : B = A := sub_eq_zero.mp hAB
    rw [hBA, dist_self, zero_pow two_ne_zero, zero_add]
  by_cases hAC : A - C = 0
  · have hCA : A = C := sub_eq_zero.mp hAC
    rw [hCA, dist_self, zero_pow two_ne_zero, add_zero, dist_comm]
  have h_orth : (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) = 0 := by
    have h0 : (C 0 - A 0) * (B 0 - A 0) + (C 1 - A 1) * (B 1 - A 1) = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        PiLp.sub_apply] using hright
    linarith
  have hu_par : ∃ s : ℝ, u = s • (A - C) := by
    have hAC_ne : (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 ≠ 0 := by
      intro h0
      apply hAC
      ext k; fin_cases k <;> simp <;> nlinarith
    refine ⟨((B 0 - A 0) * (A 1 - C 1) - (B 1 - A 1) * (A 0 - C 0)) /
        ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2), ?_⟩
    ext k; fin_cases k <;> dsimp [u, rot]
    · field_simp [hAC_ne]
      linear_combination (A 1 - C 1) * h_orth
    · field_simp [hAC_ne]
      linear_combination -(A 0 - C 0) * h_orth
  have hv_par : ∃ t : ℝ, v = t • (B - A) := by
    have hAB_ne : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 ≠ 0 := by
      intro h0
      apply hAB
      ext k; fin_cases k <;> simp <;> nlinarith
    refine ⟨((A 0 - C 0) * (B 1 - A 1) - (A 1 - C 1) * (B 0 - A 0)) /
        ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2), ?_⟩
    ext k; fin_cases k <;> dsimp [v, rot]
    · field_simp [hAB_ne]
      linear_combination (B 1 - A 1) * h_orth
    · field_simp [hAB_ne]
      linear_combination -(B 0 - A 0) * h_orth
  let H : EuclideanSpace ℝ (Fin 2) := A + u + v
  have hH₁ : ∃ t : ℝ, H = A + u + t • (B - A) := by
    rcases hv_par with ⟨t, ht⟩
    exact ⟨t, by simp only [H, ht]⟩
  have hH₂ : ∃ s : ℝ, H = A + v + s • (A - C) := by
    rcases hu_par with ⟨s, hs⟩
    exact ⟨s, by simp only [H, hs]; module⟩
  have hpap := pappus_signed_area A B C u v H hH₁ hH₂
  have hsAB : signedAreaParallelogram A B u = dist A B ^ 2 := by
    rw [signedAreaParallelogram, det2]
    rw [dist_comm, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    dsimp [u, rot]
    simp only [Real.dist_eq, sq_abs]
    ring
  have hsCA : signedAreaParallelogram C A v = dist A C ^ 2 := by
    rw [signedAreaParallelogram, det2]
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    dsimp [v, rot]
    simp only [Real.dist_eq, sq_abs]
    ring
  have hsBC : signedAreaParallelogram B C (A - H) = dist B C ^ 2 := by
    have hAH : A - H = -(rot (B - A) + rot (A - C)) := by simp only [H, u, v]; module
    rw [signedAreaParallelogram, det2, hAH]
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    dsimp [rot]
    simp only [Real.dist_eq, sq_abs]
    ring
  linarith

end

end PappusArea
