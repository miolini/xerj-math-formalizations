module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Van Schooten's Theorem

This file formalizes **Van Schooten's theorem** (`Q15844093`) in both `ℂ` and
`EuclideanSpace ℝ (Fin 2)`.

For an equilateral triangle `A B C` with circumcenter `O = (A + B + C) / 3` and
circumradius `R = dist A O`:
1. **Pompeiu's inequality**: for every point `P` in the plane, `dist P A ≤ dist P B + dist P C`.
2. **Van Schooten's theorem**: if `P` lies on the minor arc `BC` of the circumcircle (opposite
   `A`, characterized by `dist P O = R` and `⟪P - O, A - O⟫ ≤ -(1 / 2) * R ^ 2`), then
   `dist P A = dist P B + dist P C`.
3. **Circumcircle trichotomy**: for every point `P` on the circumcircle (`dist P O = R`),
   one of `dist P A`, `dist P B`, `dist P C` equals the sum of the other two.
4. **Converse**: if `dist P A = dist P B + dist P C` for an equilateral triangle `A B C`, then
   `P` necessarily lies on the minor arc `BC` of the circumcircle.

## Main Results

* `VanSchooten.pompeiu_ineq_C`, `VanSchooten.van_schooten_C`,
  `VanSchooten.van_schooten_circumcircle_C`, `VanSchooten.van_schooten_converse_C` (in `ℂ`).
* `VanSchooten.van_schooten`, `VanSchooten.van_schooten_circumcircle`,
  `VanSchooten.van_schooten_converse` (in `EuclideanSpace ℝ (Fin 2)`).
-/

public section

namespace VanSchooten

section ComplexPlane

/-- Primitive cube root of unity `ω = (-1 + i √3) / 2`. -/
noncomputable def ω : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma ω_sq : ω ^ 2 = ⟨-1 / 2, -Real.sqrt 3 / 2⟩ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [ω, sq]; nlinarith
  · simp [ω, sq]; ring

private lemma ω_add_sq_add_one : ω ^ 2 + ω + 1 = 0 := by
  rw [ω_sq]
  apply Complex.ext
  · simp [ω]
  · simp [ω]; ring

private lemma ω_cube : ω ^ 3 = 1 := by
  have h : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
  rw [ω_add_sq_add_one, mul_zero, sub_eq_zero] at h
  exact h

private lemma norm_ω : ‖ω‖ = 1 := by
  have hsq : ‖ω‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [ω]
    ring_nf
    norm_num
  nlinarith [norm_nonneg ω]

private lemma norm_ω_sq : ‖ω ^ 2‖ = 1 := by
  rw [norm_pow, norm_ω, one_pow]

/-- An equilateral triangle `A B C` in `ℂ`. -/
def EquilateralC (A B C : ℂ) : Prop :=
  dist A B = dist B C ∧ dist B C = dist C A ∧ A ≠ B

/-- Circumcenter of `A B C` in `ℂ`. -/
noncomputable def circumcenterC (A B C : ℂ) : ℂ :=
  (A + B + C) / 3

/-- Minor arc `BC` (opposite `A`) of the circumcircle of `A B C` in `ℂ`. -/
def OnMinorArcBC_C (A B C P : ℂ) : Prop :=
  let O := circumcenterC A B C
  dist P O = dist A O ∧
    ((P - O).re * (A - O).re + (P - O).im * (A - O).im ≤ -(1 / 2 : ℝ) * dist A O ^ 2)

private lemma equilateralC_linear_char {A B C : ℂ} (h : EquilateralC A B C) :
    A + ω * B + ω ^ 2 * C = 0 ∨ A + ω ^ 2 * B + ω * C = 0 := by
  obtain ⟨hAB, hBC, hne⟩ := h
  have hBA_ne : B - A ≠ 0 := sub_ne_zero.mpr hne.symm
  let z : ℂ := (C - A) / (B - A)
  have hz_norm : ‖z‖ = 1 := by
    have hdist_ne : dist A B ≠ 0 := dist_ne_zero.mpr hne
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, dist_comm B A, ← hBC, ← hAB,
      div_self hdist_ne]
  have hz1_norm : ‖z - 1‖ = 1 := by
    have hdist_ne : dist A B ≠ 0 := dist_ne_zero.mpr hne
    have hsub : z - 1 = (C - B) / (B - A) := by
      dsimp only [z]
      rw [div_sub_one hBA_ne]
      ring_nf
    rw [hsub, norm_div, ← dist_eq_norm, ← dist_eq_norm, dist_comm C B, dist_comm B A, ← hAB,
      div_self hdist_ne]
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz_norm, one_pow, Complex.normSq_apply] at this
    linarith
  have hz1_sq : (z.re - 1) ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm (z - 1)
    rw [hz1_norm, one_pow, Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith
  have hre : z.re = 1 / 2 := by linarith
  have him_sq : z.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [hre] at hz_sq
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · have hz_eq : z = -ω ^ 2 := by
      apply Complex.ext <;> simp [ω_sq, hre, him] <;> ring
    have hCA : C - A = -ω ^ 2 * (B - A) := by
      dsimp only [z] at hz_eq
      rw [div_eq_iff hBA_ne] at hz_eq
      exact hz_eq
    left
    have hsum : A + ω * B + ω ^ 2 * C = (1 + ω + ω ^ 2) * A + (ω - ω ^ 4) * (B - A) := by
      linear_combination ω ^ 2 * hCA
    have h01 : 1 + ω + ω ^ 2 = 0 := by linear_combination ω_add_sq_add_one
    have h02 : ω - ω ^ 4 = 0 := by
      calc ω - ω ^ 4 = ω * (1 - ω ^ 3) := by ring
        _ = 0 := by rw [ω_cube]; ring
    rw [h01, h02, zero_mul, zero_mul, add_zero] at hsum
    exact hsum
  · have hz_eq : z = -ω := by
      apply Complex.ext
      · simp [ω, hre]; ring
      · simp [ω, him]
    have hCA : C - A = -ω * (B - A) := by
      dsimp only [z] at hz_eq
      rw [div_eq_iff hBA_ne] at hz_eq
      exact hz_eq
    right
    have hsum : A + ω ^ 2 * B + ω * C = (1 + ω + ω ^ 2) * A + (ω ^ 2 - ω ^ 2) * (B - A) := by
      linear_combination ω * hCA
    have h01 : 1 + ω + ω ^ 2 = 0 := by linear_combination ω_add_sq_add_one
    rw [h01, sub_self, zero_mul, zero_mul, add_zero] at hsum
    exact hsum

private lemma equilateralC_circumcenter_eq {A B C : ℂ}
    (h : A + ω * B + ω ^ 2 * C = 0) :
    let O := circumcenterC A B C
    B - O = ω * (A - O) ∧ C - O = ω ^ 2 * (A - O) := by
  intro O
  have h1 : A + B + C = 3 * O := by dsimp only [O, circumcenterC]; ring
  have hB : 3 * (B - O) = 3 * (ω * (A - O)) := by
    have hdiff : (2 * B - A - C) - ω * (2 * A - B - C) =
        (-1 - 2 * ω) * (A + ω * B + ω ^ 2 * C) +
        (ω ^ 2 + ω + 1) * (2 * B + C) - (ω ^ 3 - 1) * (-2 * C) := by ring
    rw [h, ω_add_sq_add_one, ω_cube] at hdiff
    have hdiff0 : (2 * B - A - C) - ω * (2 * A - B - C) = 0 := by
      rw [hdiff]; ring
    have h2 : 2 * B - A - C = ω * (2 * A - B - C) := sub_eq_zero.mp hdiff0
    calc 3 * (B - O) = 2 * B - A - C := by
          have : 3 * O = A + B + C := h1.symm
          calc 3 * (B - O) = 3 * B - 3 * O := by ring
            _ = 3 * B - (A + B + C) := by rw [this]
            _ = 2 * B - A - C := by ring
      _ = ω * (2 * A - B - C) := h2
      _ = ω * (3 * A - (A + B + C)) := by ring
      _ = 3 * (ω * (A - O)) := by rw [h1]; ring
  have hC : 3 * (C - O) = 3 * (ω ^ 2 * (A - O)) := by
    have hdiff : (2 * C - A - B) - ω ^ 2 * (2 * A - B - C) =
        (-1 - 2 * ω ^ 2) * (A + ω * B + ω ^ 2 * C) +
        (ω ^ 2 + ω + 1) * (B + 2 * C) - (ω ^ 3 - 1) * (-2 * B - 2 * ω * C) := by ring
    rw [h, ω_add_sq_add_one, ω_cube] at hdiff
    have hdiff0 : (2 * C - A - B) - ω ^ 2 * (2 * A - B - C) = 0 := by
      rw [hdiff]; ring
    have h2 : 2 * C - A - B = ω ^ 2 * (2 * A - B - C) := sub_eq_zero.mp hdiff0
    calc 3 * (C - O) = 2 * C - A - B := by
          have : 3 * O = A + B + C := h1.symm
          calc 3 * (C - O) = 3 * C - 3 * O := by ring
            _ = 3 * C - (A + B + C) := by rw [this]
            _ = 2 * C - A - B := by ring
      _ = ω ^ 2 * (2 * A - B - C) := h2
      _ = ω ^ 2 * (3 * A - (A + B + C)) := by ring
      _ = 3 * (ω ^ 2 * (A - O)) := by rw [h1]; ring
  exact ⟨mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) hB,
    mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) hC⟩

private lemma equilateralC_radius_pos {A B C : ℂ} (h : EquilateralC A B C) :
    0 < dist A (circumcenterC A B C) := by
  by_contra hle
  have h0 : dist A (circumcenterC A B C) = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
  have hAO : A = circumcenterC A B C := dist_eq_zero.mp h0
  rcases equilateralC_linear_char h with h1 | h2
  · have hB := (equilateralC_circumcenter_eq h1).1
    rw [← hAO, sub_self, mul_zero, sub_eq_zero] at hB
    exact h.2.2 hB.symm
  · have hC : A + ω * C + ω ^ 2 * B = 0 := by linear_combination h2
    have hO_sym : circumcenterC A C B = circumcenterC A B C := by simp only [circumcenterC]; ring
    have hB := (equilateralC_circumcenter_eq hC).2
    rw [hO_sym, ← hAO, sub_self, mul_zero, sub_eq_zero] at hB
    exact h.2.2 hB.symm

/-- **Pompeiu's Inequality** in `ℂ`:
For any equilateral triangle `A B C` and any point `P : ℂ`,
`dist P A ≤ dist P B + dist P C`. -/
theorem pompeiu_ineq_C {A B C : ℂ} (h : EquilateralC A B C) (P : ℂ) :
    dist P A ≤ dist P B + dist P C := by
  rcases equilateralC_linear_char h with h1 | h2
  · have hid : -(A - P) = ω * (B - P) + ω ^ 2 * (C - P) := by
      rw [← sub_eq_zero]
      calc -(A - P) - (ω * (B - P) + ω ^ 2 * (C - P))
          = -(A + ω * B + ω ^ 2 * C) + (ω ^ 2 + ω + 1) * P := by ring
        _ = 0 := by rw [h1, ω_add_sq_add_one]; ring
    calc dist P A = ‖A - P‖ := by rw [dist_comm, dist_eq_norm]
      _ = ‖-(A - P)‖ := (norm_neg _).symm
      _ = ‖ω * (B - P) + ω ^ 2 * (C - P)‖ := by rw [hid]
      _ ≤ ‖ω * (B - P)‖ + ‖ω ^ 2 * (C - P)‖ := norm_add_le _ _
      _ = ‖B - P‖ + ‖C - P‖ := by rw [norm_mul, norm_mul, norm_ω, norm_ω_sq, one_mul, one_mul]
      _ = dist P B + dist P C := by simp only [dist_comm P, dist_eq_norm]
  · have hid : -(A - P) = ω ^ 2 * (B - P) + ω * (C - P) := by
      rw [← sub_eq_zero]
      calc -(A - P) - (ω ^ 2 * (B - P) + ω * (C - P))
          = -(A + ω ^ 2 * B + ω * C) + (ω ^ 2 + ω + 1) * P := by ring
        _ = 0 := by rw [h2, ω_add_sq_add_one]; ring
    calc dist P A = ‖A - P‖ := by rw [dist_comm, dist_eq_norm]
      _ = ‖-(A - P)‖ := (norm_neg _).symm
      _ = ‖ω ^ 2 * (B - P) + ω * (C - P)‖ := by rw [hid]
      _ ≤ ‖ω ^ 2 * (B - P)‖ + ‖ω * (C - P)‖ := norm_add_le _ _
      _ = ‖B - P‖ + ‖C - P‖ := by rw [norm_mul, norm_mul, norm_ω_sq, norm_ω, one_mul, one_mul]
      _ = dist P B + dist P C := by simp only [dist_comm P, dist_eq_norm]

private lemma unit_minor_arc_sum {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ -1 / 2) :
    ‖z - 1‖ = ‖z - ω‖ + ‖z - ω ^ 2‖ := by
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, one_pow, Complex.normSq_apply] at this
    linarith
  have h1 : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linarith
  have h2 : ‖z - ω‖ ^ 2 = 2 + z.re - Real.sqrt 3 * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, ω]
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h3 : ‖z - ω ^ 2‖ ^ 2 = 2 + z.re + Real.sqrt 3 * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, ω_sq]
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hprod_sq : (‖z - ω‖ * ‖z - ω ^ 2‖) ^ 2 = (-(2 * z.re + 1)) ^ 2 := by
    rw [mul_pow, h2, h3]
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hprod : ‖z - ω‖ * ‖z - ω ^ 2‖ = -(2 * z.re + 1) := by
    have hnn1 : 0 ≤ ‖z - ω‖ * ‖z - ω ^ 2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hnn2 : 0 ≤ -(2 * z.re + 1) := by linarith
    nlinarith
  have hsum_sq : (‖z - ω‖ + ‖z - ω ^ 2‖) ^ 2 = ‖z - 1‖ ^ 2 := by
    nlinarith
  nlinarith [norm_nonneg (z - 1), norm_nonneg (z - ω), norm_nonneg (z - ω ^ 2)]

private lemma unit_converse_eq {z : ℂ} (heq : ‖z - 1‖ = ‖z - ω‖ + ‖z - ω ^ 2‖) :
    ‖z‖ = 1 ∧ z.re ≤ -1 / 2 := by
  let r2 := z.re ^ 2 + z.im ^ 2
  have h1 : ‖z - 1‖ ^ 2 = r2 - 2 * z.re + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    dsimp only [r2]; ring
  have h2 : ‖z - ω‖ ^ 2 = r2 + z.re - Real.sqrt 3 * z.im + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, ω]
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp only [r2]; nlinarith
  have h3 : ‖z - ω ^ 2‖ ^ 2 = r2 + z.re + Real.sqrt 3 * z.im + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, ω_sq]
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp only [r2]; nlinarith
  have h2ab : 2 * (‖z - ω‖ * ‖z - ω ^ 2‖) = -(r2 + 4 * z.re + 1) := by
    have hsq : ‖z - 1‖ ^ 2 = (‖z - ω‖ + ‖z - ω ^ 2‖) ^ 2 := by rw [heq]
    linarith
  have h4ab_sq : 4 * (‖z - ω‖ ^ 2 * ‖z - ω ^ 2‖ ^ 2) = (r2 + 4 * z.re + 1) ^ 2 := by
    have : (2 * (‖z - ω‖ * ‖z - ω ^ 2‖)) ^ 2 = (-(r2 + 4 * z.re + 1)) ^ 2 := by rw [h2ab]
    nlinarith
  have hpoly : 3 * (r2 - 1) ^ 2 = 0 := by
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hr2 : z.im ^ 2 = r2 - z.re ^ 2 := by dsimp only [r2]; ring
    rw [h2, h3] at h4ab_sq
    nlinarith
  have hr2_eq : r2 = 1 := by nlinarith [sq_nonneg (r2 - 1)]
  have hnorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [r2] at hr2_eq
      linarith
    nlinarith [norm_nonneg z]
  have hnn : 0 ≤ 2 * (‖z - ω‖ * ‖z - ω ^ 2‖) := by positivity
  rw [h2ab, hr2_eq] at hnn
  exact ⟨hnorm, by linarith⟩

private lemma minor_arc_iff_z {A B C P : ℂ} (hR_pos : 0 < dist A (circumcenterC A B C)) :
    let O := circumcenterC A B C
    let z := (P - O) / (A - O)
    OnMinorArcBC_C A B C P ↔ ‖z‖ = 1 ∧ z.re ≤ -1 / 2 := by
  intro O z
  have hAO_ne : A - O ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hR_pos)
  have hnorm_AO : ‖A - O‖ = dist A O := (dist_eq_norm A O).symm
  have hz_norm : ‖z‖ = 1 ↔ dist P O = dist A O := by
    dsimp only [z]
    rw [norm_div, ← dist_eq_norm P O, ← dist_eq_norm A O, div_eq_one_iff_eq hR_pos.ne']
  have hre_iff : z.re ≤ -1 / 2 ↔
      (P - O).re * (A - O).re + (P - O).im * (A - O).im ≤ -(1 / 2 : ℝ) * dist A O ^ 2 := by
    have hnormSq : Complex.normSq (A - O) = dist A O ^ 2 := by
      rw [← Complex.sq_norm, dist_eq_norm]
    have hzre : z.re = ((P - O).re * (A - O).re + (P - O).im * (A - O).im) / dist A O ^ 2 := by
      dsimp only [z]
      rw [Complex.div_re, hnormSq]
      ring
    rw [hzre, div_le_iff₀ (by positivity)]
    ring_nf
  rw [OnMinorArcBC_C, hz_norm, hre_iff]

/-- **Van Schooten's Theorem** in `ℂ`:
If `A B C` is an equilateral triangle and `P` lies on the minor arc `BC` of its circumcircle,
then `dist P A = dist P B + dist P C`. -/
theorem van_schooten_C {A B C P : ℂ} (h : EquilateralC A B C)
    (hP : OnMinorArcBC_C A B C P) :
    dist P A = dist P B + dist P C := by
  let O := circumcenterC A B C
  have hR_pos : 0 < dist A O := equilateralC_radius_pos h
  have hAO_ne : A - O ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hR_pos)
  rcases equilateralC_linear_char h with h1 | h2
  · obtain ⟨hBO, hCO⟩ := equilateralC_circumcenter_eq h1
    let z := (P - O) / (A - O)
    obtain ⟨hz, hre⟩ := (minor_arc_iff_z hR_pos).mp hP
    have hunit := unit_minor_arc_sum hz hre
    have hPA : dist P A = dist A O * ‖z - 1‖ := by
      rw [dist_eq_norm, show P - A = (A - O) * (z - 1) by dsimp only [z]; field_simp; ring,
        norm_mul, ← dist_eq_norm]
    have hPB : dist P B = dist A O * ‖z - ω‖ := by
      rw [dist_eq_norm, show P - B = (A - O) * (z - ω) by
        dsimp only [z]; rw [show P - B = (P - O) - (B - O) by ring, hBO]; field_simp; ring,
        norm_mul, ← dist_eq_norm]
    have hPC : dist P C = dist A O * ‖z - ω ^ 2‖ := by
      rw [dist_eq_norm, show P - C = (A - O) * (z - ω ^ 2) by
        dsimp only [z]; rw [show P - C = (P - O) - (C - O) by ring, hCO]; field_simp; ring,
        norm_mul, ← dist_eq_norm]
    rw [hPA, hPB, hPC, hunit, mul_add]
  · have h1 : A + ω * C + ω ^ 2 * B = 0 := by linear_combination h2
    have hO_sym : circumcenterC A C B = O := by simp only [O, circumcenterC]; ring
    obtain ⟨hCO, hBO⟩ := equilateralC_circumcenter_eq h1
    rw [hO_sym] at hCO hBO
    let z := (P - O) / (A - O)
    obtain ⟨hz, hre⟩ := (minor_arc_iff_z hR_pos).mp hP
    have hunit := unit_minor_arc_sum hz hre
    have hPA : dist P A = dist A O * ‖z - 1‖ := by
      rw [dist_eq_norm, show P - A = (A - O) * (z - 1) by dsimp only [z]; field_simp; ring,
        norm_mul, ← dist_eq_norm]
    have hPB : dist P B = dist A O * ‖z - ω ^ 2‖ := by
      rw [dist_eq_norm, show P - B = (A - O) * (z - ω ^ 2) by
        dsimp only [z]; rw [show P - B = (P - O) - (B - O) by ring, hBO]; field_simp,
        norm_mul, ← dist_eq_norm]
    have hPC : dist P C = dist A O * ‖z - ω‖ := by
      rw [dist_eq_norm, show P - C = (A - O) * (z - ω) by
        dsimp only [z]; rw [show P - C = (P - O) - (C - O) by ring, hCO]; field_simp,
        norm_mul, ← dist_eq_norm]
    rw [hPA, hPB, hPC, hunit]
    ring

/-- **Converse of Van Schooten's Theorem** in `ℂ`:
If `A B C` is an equilateral triangle and `dist P A = dist P B + dist P C`, then `P` lies on
the minor arc `BC` of the circumcircle of `A B C`. -/
theorem van_schooten_converse_C {A B C P : ℂ} (h : EquilateralC A B C)
    (heq : dist P A = dist P B + dist P C) :
    OnMinorArcBC_C A B C P := by
  let O := circumcenterC A B C
  have hR_pos : 0 < dist A O := equilateralC_radius_pos h
  have hAO_ne : A - O ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hR_pos)
  let z := (P - O) / (A - O)
  have hPA : dist P A = dist A O * ‖z - 1‖ := by
    rw [dist_eq_norm, show P - A = (A - O) * (z - 1) by dsimp only [z]; field_simp; ring,
      norm_mul, ← dist_eq_norm]
  rcases equilateralC_linear_char h with h1 | h2
  · obtain ⟨hBO, hCO⟩ := equilateralC_circumcenter_eq h1
    have hPB : dist P B = dist A O * ‖z - ω‖ := by
      rw [dist_eq_norm, show P - B = (A - O) * (z - ω) by
        dsimp only [z]; rw [show P - B = (P - O) - (B - O) by ring, hBO]; field_simp; ring,
        norm_mul, ← dist_eq_norm]
    have hPC : dist P C = dist A O * ‖z - ω ^ 2‖ := by
      rw [dist_eq_norm, show P - C = (A - O) * (z - ω ^ 2) by
        dsimp only [z]; rw [show P - C = (P - O) - (C - O) by ring, hCO]; field_simp; ring,
        norm_mul, ← dist_eq_norm]
    rw [hPA, hPB, hPC, ← mul_add] at heq
    have hz_eq := mul_left_cancel₀ hR_pos.ne' heq
    exact (minor_arc_iff_z hR_pos).mpr (unit_converse_eq hz_eq)
  · have h1 : A + ω * C + ω ^ 2 * B = 0 := by linear_combination h2
    have hO_sym : circumcenterC A C B = O := by simp only [O, circumcenterC]; ring
    obtain ⟨hCO, hBO⟩ := equilateralC_circumcenter_eq h1
    rw [hO_sym] at hCO hBO
    have hPB : dist P B = dist A O * ‖z - ω ^ 2‖ := by
      rw [dist_eq_norm, show P - B = (A - O) * (z - ω ^ 2) by
        dsimp only [z]; rw [show P - B = (P - O) - (B - O) by ring, hBO]; field_simp,
        norm_mul, ← dist_eq_norm]
    have hPC : dist P C = dist A O * ‖z - ω‖ := by
      rw [dist_eq_norm, show P - C = (A - O) * (z - ω) by
        dsimp only [z]; rw [show P - C = (P - O) - (C - O) by ring, hCO]; field_simp,
        norm_mul, ← dist_eq_norm]
    rw [hPA, hPB, hPC, ← mul_add, add_comm ‖z - ω ^ 2‖] at heq
    have hz_eq := mul_left_cancel₀ hR_pos.ne' heq
    exact (minor_arc_iff_z hR_pos).mpr (unit_converse_eq hz_eq)

/-- **Circumcircle Trichotomy** in `ℂ`:
For any point `P` on the circumcircle of an equilateral triangle `A B C`, one of
`dist P A`, `dist P B`, `dist P C` equals the sum of the other two. -/
theorem van_schooten_circumcircle_C {A B C P : ℂ} (h : EquilateralC A B C)
    (hcirc : dist P (circumcenterC A B C) = dist A (circumcenterC A B C)) :
    dist P A = dist P B + dist P C ∨
    dist P B = dist P C + dist P A ∨
    dist P C = dist P A + dist P B := by
  let O := circumcenterC A B C
  have hR_pos : 0 < dist A O := equilateralC_radius_pos h
  have hAO_ne : A - O ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hR_pos)
  let z := (P - O) / (A - O)
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_div, ← dist_eq_norm P O, ← dist_eq_norm A O, hcirc, div_self hR_pos.ne']
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, one_pow, Complex.normSq_apply] at this
    linarith
  have htri : z.re ≤ -1 / 2 ∨ (ω ^ 2 * z).re ≤ -1 / 2 ∨ (ω * z).re ≤ -1 / 2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, h3⟩ := hnot
    have h2' : -1 / 2 < -(1 / 2) * z.re + Real.sqrt 3 / 2 * z.im := by
      simp only [ω_sq, Complex.mul_re] at h2; linarith
    have h3' : -1 / 2 < -(1 / 2) * z.re - Real.sqrt 3 / 2 * z.im := by
      simp only [ω, Complex.mul_re] at h3; linarith
    have habs : Real.sqrt 3 * |z.im| < 1 - z.re := by
      cases abs_cases z.im with
      | inl hm => rw [hm.1]; linarith
      | inr hm => rw [hm.1]; linarith
    have h0 : 0 ≤ Real.sqrt 3 * |z.im| := by positivity
    have h1' : 0 ≤ 1 - z.re := by linarith [show z.re ≤ 1 by nlinarith [sq_nonneg z.im]]
    have hsq_lt : (Real.sqrt 3 * |z.im|) ^ 2 < (1 - z.re) ^ 2 := by nlinarith
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have habs_sq : |z.im| ^ 2 = z.im ^ 2 := sq_abs z.im
    have hzr_le : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
    nlinarith
  have hPA : dist P A = dist A O * ‖z - 1‖ := by
    rw [dist_eq_norm, show P - A = (A - O) * (z - 1) by dsimp only [z]; field_simp; ring,
      norm_mul, ← dist_eq_norm]
  have hrot1 : ‖ω ^ 2 * z‖ = 1 := by rw [norm_mul, norm_ω_sq, hz, mul_one]
  have hrot2 : ‖ω * z‖ = 1 := by rw [norm_mul, norm_ω, hz, mul_one]
  have hnorm_z_w : ‖z - ω‖ = ‖ω ^ 2 * z - 1‖ := by
    calc ‖z - ω‖ = ‖ω * (ω ^ 2 * z - 1)‖ := by
          congr 1; calc z - ω = ω ^ 3 * z - ω := by rw [ω_cube, one_mul]
            _ = ω * (ω ^ 2 * z - 1) := by ring
      _ = ‖ω ^ 2 * z - 1‖ := by rw [norm_mul, norm_ω, one_mul]
  have hnorm_z_w2 : ‖z - ω ^ 2‖ = ‖ω * z - 1‖ := by
    calc ‖z - ω ^ 2‖ = ‖ω ^ 2 * (ω * z - 1)‖ := by
          congr 1; calc z - ω ^ 2 = ω ^ 3 * z - ω ^ 2 := by rw [ω_cube, one_mul]
            _ = ω ^ 2 * (ω * z - 1) := by ring
      _ = ‖ω * z - 1‖ := by rw [norm_mul, norm_ω_sq, one_mul]
  have hnorm_w_z : ‖ω ^ 2 * z - ω ^ 2‖ = ‖z - 1‖ := by
    calc ‖ω ^ 2 * z - ω ^ 2‖ = ‖ω ^ 2 * (z - 1)‖ := by ring_nf
      _ = ‖z - 1‖ := by rw [norm_mul, norm_ω_sq, one_mul]
  have hnorm_w2_w : ‖ω * z - ω‖ = ‖z - 1‖ := by
    calc ‖ω * z - ω‖ = ‖ω * (z - 1)‖ := by ring_nf
      _ = ‖z - 1‖ := by rw [norm_mul, norm_ω, one_mul]
  have hsum1 : ‖ω ^ 2 * z - 1‖ = ‖ω ^ 2 * z - ω‖ + ‖ω ^ 2 * z - ω ^ 2‖ →
      ‖z - ω‖ = ‖z - ω ^ 2‖ + ‖z - 1‖ := by
    intro hsum
    have h1' : ‖ω ^ 2 * z - ω‖ = ‖z - ω ^ 2‖ := by
      calc ‖ω ^ 2 * z - ω‖ = ‖ω ^ 2 * (z - ω ^ 2)‖ := by
            congr 1
            have h4 : ω ^ 4 = ω := by
              calc ω ^ 4 = ω ^ 3 * ω := by ring
                _ = ω := by rw [ω_cube, one_mul]
            calc ω ^ 2 * z - ω = ω ^ 2 * z - ω ^ 4 := by rw [h4]
              _ = ω ^ 2 * (z - ω ^ 2) := by ring
        _ = ‖z - ω ^ 2‖ := by rw [norm_mul, norm_ω_sq, one_mul]
    linarith [hnorm_z_w, h1', hnorm_w_z]
  have hsum2 : ‖ω * z - 1‖ = ‖ω * z - ω‖ + ‖ω * z - ω ^ 2‖ →
      ‖z - ω ^ 2‖ = ‖z - 1‖ + ‖z - ω‖ := by
    intro hsum
    have h2' : ‖ω * z - ω ^ 2‖ = ‖z - ω‖ := by
      calc ‖ω * z - ω ^ 2‖ = ‖ω * (z - ω)‖ := by ring_nf
        _ = ‖z - ω‖ := by rw [norm_mul, norm_ω, one_mul]
    linarith [hnorm_z_w2, h2', hnorm_w2_w]
  rcases equilateralC_linear_char h with h1 | h2
  · obtain ⟨hBO, hCO⟩ := equilateralC_circumcenter_eq h1
    have hPB : dist P B = dist A O * ‖z - ω‖ := by
      rw [dist_eq_norm, show P - B = (A - O) * (z - ω) by
        dsimp only [z]; rw [show P - B = (P - O) - (B - O) by ring, hBO]; field_simp; ring,
        norm_mul, ← dist_eq_norm]
    have hPC : dist P C = dist A O * ‖z - ω ^ 2‖ := by
      rw [dist_eq_norm, show P - C = (A - O) * (z - ω ^ 2) by
        dsimp only [z]; rw [show P - C = (P - O) - (C - O) by ring, hCO]; field_simp; ring,
        norm_mul, ← dist_eq_norm]
    rcases htri with ha | hb | hc
    · left; rw [hPA, hPB, hPC, unit_minor_arc_sum hz ha, mul_add]
    · right; left; rw [hPB, hPC, hPA, hsum1 (unit_minor_arc_sum hrot1 hb), mul_add]
    · right; right; rw [hPC, hPA, hPB, hsum2 (unit_minor_arc_sum hrot2 hc), mul_add]
  · have h1 : A + ω * C + ω ^ 2 * B = 0 := by linear_combination h2
    have hO_sym : circumcenterC A C B = O := by simp only [O, circumcenterC]; ring
    obtain ⟨hCO, hBO⟩ := equilateralC_circumcenter_eq h1
    rw [hO_sym] at hCO hBO
    have hPB : dist P B = dist A O * ‖z - ω ^ 2‖ := by
      rw [dist_eq_norm, show P - B = (A - O) * (z - ω ^ 2) by
        dsimp only [z]; rw [show P - B = (P - O) - (B - O) by ring, hBO]; field_simp,
        norm_mul, ← dist_eq_norm]
    have hPC : dist P C = dist A O * ‖z - ω‖ := by
      rw [dist_eq_norm, show P - C = (A - O) * (z - ω) by
        dsimp only [z]; rw [show P - C = (P - O) - (C - O) by ring, hCO]; field_simp,
        norm_mul, ← dist_eq_norm]
    rcases htri with ha | hb | hc
    · left; rw [hPA, hPB, hPC, unit_minor_arc_sum hz ha]; ring
    · right; right; rw [hPC, hPA, hPB, hsum1 (unit_minor_arc_sum hrot1 hb)]; ring
    · right; left; rw [hPB, hPC, hPA, hsum2 (unit_minor_arc_sum hrot2 hc)]; ring

end ComplexPlane

section EuclideanPlane

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Isometric map from `EuclideanSpace ℝ (Fin 2)` to `ℂ`. -/
noncomputable def toComplex (p : ℝ²) : ℂ :=
  ⟨p 0, p 1⟩

lemma dist_toComplex (p q : ℝ²) : dist (toComplex p) (toComplex q) = dist p q := by
  have hsq : dist (toComplex p) (toComplex q) ^ 2 = dist p q ^ 2 := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.dist_sq_eq]
    simp only [toComplex, Complex.sub_re, Complex.sub_im, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    ring
  nlinarith [dist_nonneg (x := toComplex p) (y := toComplex q), dist_nonneg (x := p) (y := q)]

/-- An equilateral triangle `A B C` in `EuclideanSpace ℝ (Fin 2)`. -/
def Equilateral (A B C : ℝ²) : Prop :=
  dist A B = dist B C ∧ dist B C = dist C A ∧ A ≠ B

/-- Circumcenter of `A B C` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circumcenter (A B C : ℝ²) : ℝ² :=
  (1 / 3 : ℝ) • (A + B + C)

/-- Minor arc `BC` (opposite `A`) of the circumcircle of `A B C` in `ℝ²`. -/
def OnMinorArcBC (A B C P : ℝ²) : Prop :=
  let O := circumcenter A B C
  dist P O = dist A O ∧
    @inner ℝ ℝ² _ (P - O) (A - O) ≤ -(1 / 2 : ℝ) * dist A O ^ 2

private lemma toComplex_circumcenter (A B C : ℝ²) :
    toComplex (circumcenter A B C) = circumcenterC (toComplex A) (toComplex B) (toComplex C) := by
  apply Complex.ext
  · simp [toComplex, circumcenter, circumcenterC]; ring
  · simp [toComplex, circumcenter, circumcenterC]; ring

private lemma toComplex_equilateral {A B C : ℝ²} (h : Equilateral A B C) :
    EquilateralC (toComplex A) (toComplex B) (toComplex C) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_toComplex, dist_toComplex]; exact h.1
  · rw [dist_toComplex, dist_toComplex]; exact h.2.1
  · intro heq
    apply h.2.2
    have h0 : dist A B = 0 := by rw [← dist_toComplex, heq, dist_self]
    exact dist_eq_zero.mp h0

private lemma toComplex_minorArc {A B C P : ℝ²} :
    OnMinorArcBC A B C P ↔ OnMinorArcBC_C (toComplex A) (toComplex B) (toComplex C) (toComplex P) := by
  simp only [OnMinorArcBC, OnMinorArcBC_C, ← toComplex_circumcenter, dist_toComplex]
  have hinner : @inner ℝ ℝ² _ (P - circumcenter A B C) (A - circumcenter A B C) =
      (toComplex P - toComplex (circumcenter A B C)).re *
        (toComplex A - toComplex (circumcenter A B C)).re +
      (toComplex P - toComplex (circumcenter A B C)).im *
        (toComplex A - toComplex (circumcenter A B C)).im := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, toComplex]
    ring
  rw [hinner]

/-- **Van Schooten's Theorem** in `EuclideanSpace ℝ (Fin 2)`:
For an equilateral triangle `A B C` and any point `P` on the minor arc `BC` of its
circumcircle, `dist P A = dist P B + dist P C`. -/
theorem van_schooten {A B C P : ℝ²} (h : Equilateral A B C) (hP : OnMinorArcBC A B C P) :
    dist P A = dist P B + dist P C := by
  rw [← dist_toComplex P A, ← dist_toComplex P B, ← dist_toComplex P C]
  exact van_schooten_C (toComplex_equilateral h) (toComplex_minorArc.mp hP)

/-- **Circumcircle Trichotomy** in `EuclideanSpace ℝ (Fin 2)`:
For any point `P` on the circumcircle of an equilateral triangle `A B C`, one of
`dist P A`, `dist P B`, `dist P C` equals the sum of the other two. -/
theorem van_schooten_circumcircle {A B C P : ℝ²} (h : Equilateral A B C)
    (hcirc : dist P (circumcenter A B C) = dist A (circumcenter A B C)) :
    dist P A = dist P B + dist P C ∨
    dist P B = dist P C + dist P A ∨
    dist P C = dist P A + dist P B := by
  have hcirc' : dist (toComplex P) (circumcenterC (toComplex A) (toComplex B) (toComplex C)) =
      dist (toComplex A) (circumcenterC (toComplex A) (toComplex B) (toComplex C)) := by
    rw [← toComplex_circumcenter, dist_toComplex, dist_toComplex]; exact hcirc
  simpa only [dist_toComplex] using van_schooten_circumcircle_C (toComplex_equilateral h) hcirc'

/-- **Converse of Van Schooten's Theorem** in `EuclideanSpace ℝ (Fin 2)`:
If `A B C` is an equilateral triangle and `dist P A = dist P B + dist P C`, then `P` lies on
the minor arc `BC` of the circumcircle of `A B C`. -/
theorem van_schooten_converse {A B C P : ℝ²} (h : Equilateral A B C)
    (heq : dist P A = dist P B + dist P C) :
    OnMinorArcBC A B C P := by
  rw [toComplex_minorArc]
  apply van_schooten_converse_C (toComplex_equilateral h)
  simpa only [dist_toComplex] using heq

end EuclideanPlane

end VanSchooten
