/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant Chord Theorem

This file formalizes the Constant Chord Theorem and the associated Constant Angle /
Direct Similarity Theorem for two intersecting circles in `ℂ` (`ℝ²`) (Q60681777).

## Main Definitions & Results

* `ConstantChord.otherIntersection`: the second intersection point `P - 2 Re((P - O) * conj u) • u`
  of the line `P + ℝ • u` (`‖u‖ = 1`) with the circle centered at `O` passing through `P`.
* `ConstantChord.eq_otherIntersection`: any point `A ≠ P` on the circle and on the line
  `P + ℝ • u` equals `otherIntersection O P u`.
* `ConstantChord.chord_sub_eq`: for secants through `P` with unit direction `u` meeting `C₁`
  at `A ≠ P` and `C₂` at `B ≠ P`, `B - A = (2 * Re ((O₂ - O₁) * star u)) • u`.
* `ConstantChord.constant_chord_dist_cos`: `dist A B = 2 * dist O₁ O₂ * |Real.cos θ|` when
  `u` makes angle `θ` with `O₂ - O₁`.
* `ConstantChord.constant_chord_parallel`: parallel secants through `P` and `Q` cut chords
  with `B - A = B' - A'` and `dist A B = dist A' B'`.
* `ConstantChord.ratio_sub_eq`: for any secant through `P` meeting `C₁` at `A ≠ P, Q` and `C₂`
  at `B ≠ P`, `(B - Q) / (A - Q) = (Q - O₂) / (Q - O₁)`, independent of the choice of line.
* `ConstantChord.triangles_directly_similar`: any two such triangles `ΔQAB` and `ΔQA'B'`
  satisfy `(B - Q) / (A - Q) = (B' - Q) / (A' - Q)`.
-/

public section

namespace ConstantChord

open Complex

/-- The second intersection point of the line through `P` with unit direction `u`
and the circle centered at `O` passing through `P` (equal to `P` when tangent). -/
def otherIntersection (O P u : ℂ) : ℂ :=
  P - ((2 * ((P - O) * star u).re : ℝ) : ℂ) * u

section Helpers

private lemma normSq_add_real_mul {z u : ℂ} (hu : ‖u‖ = 1) (s : ℝ) :
    ‖z + (s : ℂ) * u‖ ^ 2 = ‖z‖ ^ 2 + 2 * s * (z * star u).re + s ^ 2 := by
  have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  have hsu : ‖(s : ℂ) * u‖ ^ 2 = s ^ 2 := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hu2, mul_one]
  rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, hsu]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, star_def]
  ring

private lemma conj_ratio_perp_bisector {O P Q : ℂ} (hPQ : P ≠ Q)
    (hO : ‖P - O‖ = ‖Q - O‖) :
    star (P - O) / (Q - O) = - (star (P - Q) / (P - Q)) := by
  have hQO : Q - O ≠ 0 := by
    intro h0
    have h1 : ‖P - O‖ = 0 := by rw [hO, h0, norm_zero]
    exact hPQ (sub_eq_zero.mp (norm_eq_zero.mp h1) |>.trans (sub_eq_zero.mp h0).symm)
  have hPQ0 : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  have hsq : ‖P - O‖ ^ 2 = ‖Q - O‖ ^ 2 := by rw [hO]
  have hre : ((O - (P + Q) / 2) * star (P - Q)).re = 0 := by
    have hnorm : ‖P - O‖ ^ 2 - ‖Q - O‖ ^ 2 = 0 := sub_eq_zero.mpr hsq
    rw [Complex.sq_norm, Complex.sq_norm] at hnorm
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hnorm
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.add_re, Complex.add_im, star_def, Complex.conj_re,
      Complex.conj_im]
    linarith
  rw [← neg_div, div_eq_div_iff hQO hPQ0]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.sub_im,
      star_def, Complex.conj_re, Complex.conj_im, Complex.neg_im]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.add_re, Complex.add_im, star_def, Complex.conj_re,
      Complex.conj_im] at hre
    linarith
  · simp only [Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.sub_re, Complex.sub_im,
      star_def, Complex.conj_re, Complex.conj_im]
    ring

end Helpers

/-- `otherIntersection O P u` always lies on the circle centered at `O` passing through `P`. -/
theorem norm_otherIntersection {O P u : ℂ} (hu : ‖u‖ = 1) :
    ‖otherIntersection O P u - O‖ = ‖P - O‖ := by
  have hsub : otherIntersection O P u - O =
      (P - O) + ((- (2 * ((P - O) * star u).re) : ℝ) : ℂ) * u := by
    simp only [otherIntersection, Complex.ofReal_neg]
    ring
  have hsq : ‖otherIntersection O P u - O‖ ^ 2 = ‖P - O‖ ^ 2 := by
    rw [hsub, normSq_add_real_mul hu]
    ring
  nlinarith [norm_nonneg (otherIntersection O P u - O), norm_nonneg (P - O)]

/-- Any point `A ≠ P` on the circle centered at `O` through `P` and on the line `P + ℝ • u`
(`‖u‖ = 1`) must equal `otherIntersection O P u`. -/
theorem eq_otherIntersection {O P u A : ℂ} (hu : ‖u‖ = 1) (hA : ‖A - O‖ = ‖P - O‖)
    (hAP : A ≠ P) {s : ℝ} (hs : A - P = (s : ℂ) * u) :
    A = otherIntersection O P u := by
  have hs0 : s ≠ 0 := by
    intro h0
    apply hAP
    rw [← sub_eq_zero, hs, h0, Complex.ofReal_zero, zero_mul]
  have hA_eq : A - O = (P - O) + (s : ℂ) * u := by rw [← hs]; ring
  have hsq : ‖A - O‖ ^ 2 = ‖P - O‖ ^ 2 := by rw [hA]
  rw [hA_eq, normSq_add_real_mul hu s] at hsq
  have hs_val : s = - (2 * ((P - O) * star u).re) := by
    have hfac : s * (s + 2 * ((P - O) * star u).re) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hs0
    · linarith
  rw [← sub_eq_zero]
  have : A - otherIntersection O P u = (A - P) - (otherIntersection O P u - P) := by ring
  rw [this, hs, hs_val]
  simp only [otherIntersection, Complex.ofReal_neg]
  ring

/-- **Vector Chord Identity**: if `A ≠ P` lies on `C₁` (center `O₁`) and `B ≠ P` lies on `C₂`
(center `O₂`), both on the line through `P` with unit direction `u`, then
`B - A = (2 * ((O₂ - O₁) * star u).re) • u`. -/
theorem chord_sub_eq {O₁ O₂ P u A B : ℂ} (hu : ‖u‖ = 1)
    (hA : ‖A - O₁‖ = ‖P - O₁‖) (hB : ‖B - O₂‖ = ‖P - O₂‖)
    (hAP : A ≠ P) (hBP : B ≠ P) {s t : ℝ}
    (hs : A - P = (s : ℂ) * u) (ht : B - P = (t : ℂ) * u) :
    B - A = ((2 * ((O₂ - O₁) * star u).re : ℝ) : ℂ) * u := by
  rw [eq_otherIntersection hu hA hAP hs, eq_otherIntersection hu hB hBP ht]
  simp only [otherIntersection, sub_sub_sub_cancel_left]
  have hre : ((P - O₁) * star u).re - ((P - O₂) * star u).re = ((O₂ - O₁) * star u).re := by
    have : (P - O₁) * star u - (P - O₂) * star u = (O₂ - O₁) * star u := by ring
    rw [← Complex.sub_re, this]
  rw [← sub_mul, ← Complex.ofReal_sub]
  have : (2 * ((P - O₁) * star u).re - 2 * ((P - O₂) * star u).re) =
      2 * ((O₂ - O₁) * star u).re := by linarith
  rw [this]

/-- **Constant Chord Theorem (Length Formula)** (Q60681777):
`dist A B = 2 * |((O₂ - O₁) * star u).re|`, independent of `P`. -/
theorem constant_chord_dist {O₁ O₂ P u A B : ℂ} (hu : ‖u‖ = 1)
    (hA : ‖A - O₁‖ = ‖P - O₁‖) (hB : ‖B - O₂‖ = ‖P - O₂‖)
    (hAP : A ≠ P) (hBP : B ≠ P) {s t : ℝ}
    (hs : A - P = (s : ℂ) * u) (ht : B - P = (t : ℂ) * u) :
    dist A B = 2 * |((O₂ - O₁) * star u).re| := by
  rw [dist_comm, Complex.dist_eq, chord_sub_eq hu hA hB hAP hBP hs ht]
  rw [Complex.norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]

/-- **Constant Chord Theorem (Cosine Form)** (Q60681777):
if `u = exp (θ * I) * ((O₂ - O₁) / ‖O₂ - O₁‖)` makes angle `θ` with the line of centers
`O₂ - O₁` (`O₁ ≠ O₂`), then `dist A B = 2 * dist O₁ O₂ * |Real.cos θ|`. -/
theorem constant_chord_dist_cos {O₁ O₂ P A B : ℂ} {θ : ℝ} (hO : O₁ ≠ O₂)
    (hA : ‖A - O₁‖ = ‖P - O₁‖) (hB : ‖B - O₂‖ = ‖P - O₂‖)
    (hAP : A ≠ P) (hBP : B ≠ P) {s t : ℝ}
    (hs : A - P = (s : ℂ) * (Complex.exp (θ * Complex.I) * ((O₂ - O₁) / ‖O₂ - O₁‖)))
    (ht : B - P = (t : ℂ) * (Complex.exp (θ * Complex.I) * ((O₂ - O₁) / ‖O₂ - O₁‖))) :
    dist A B = 2 * dist O₁ O₂ * |Real.cos θ| := by
  set u : ℂ := Complex.exp (θ * Complex.I) * ((O₂ - O₁) / ‖O₂ - O₁‖)
  have hO_norm : ‖O₂ - O₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hO.symm)
  have hu : ‖u‖ = 1 := by
    simp only [u, Complex.norm_mul, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), Complex.norm_exp_ofReal_mul_I, one_mul,
      div_self hO_norm]
  rw [constant_chord_dist hu hA hB hAP hBP hs ht]
  have hprod : (O₂ - O₁) * star u =
      ((‖O₂ - O₁‖ : ℝ) : ℂ) * Complex.exp ((-θ : ℝ) * Complex.I) := by
    have hmul : (O₂ - O₁) * star (O₂ - O₁) = ((‖O₂ - O₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
    have hstar : star u =
        Complex.exp ((-θ : ℝ) * Complex.I) * (star (O₂ - O₁) / ‖O₂ - O₁‖) := by
      simp only [u, star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]
      ring
    rw [hstar]
    calc
      (O₂ - O₁) * (Complex.exp ((-θ : ℝ) * Complex.I) * (star (O₂ - O₁) / ‖O₂ - O₁‖))
          = ((O₂ - O₁) * star (O₂ - O₁) / ‖O₂ - O₁‖) * Complex.exp ((-θ : ℝ) * Complex.I) := by
              ring
      _ = (((‖O₂ - O₁‖ ^ 2 : ℝ) : ℂ) / ‖O₂ - O₁‖) * Complex.exp ((-θ : ℝ) * Complex.I) := by
              rw [hmul]
      _ = ((‖O₂ - O₁‖ : ℝ) : ℂ) * Complex.exp ((-θ : ℝ) * Complex.I) := by
              congr 1
              rw [Complex.ofReal_pow, sq]
              field_simp [hO_norm]
  rw [hprod]
  have hre : (((‖O₂ - O₁‖ : ℝ) : ℂ) * Complex.exp ((-θ : ℝ) * Complex.I)).re =
      ‖O₂ - O₁‖ * Real.cos θ := by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hre, abs_mul, abs_of_nonneg (norm_nonneg _), dist_comm, Complex.dist_eq]
  ring

/-- **Constant Chord Theorem (Parallel Secants)** (Q60681777):
for any two parallel secant lines through `P` and `Q` (with the same unit direction `u`)
meeting `C₁` at `A, A'` and `C₂` at `B, B'`, the resulting chords are equal and parallel:
`B - A = B' - A'` and `dist A B = dist A' B'`. -/
theorem constant_chord_parallel {O₁ O₂ P Q u A B A' B' : ℂ} (hu : ‖u‖ = 1)
    (hA : ‖A - O₁‖ = ‖P - O₁‖) (hB : ‖B - O₂‖ = ‖P - O₂‖)
    (hA' : ‖A' - O₁‖ = ‖Q - O₁‖) (hB' : ‖B' - O₂‖ = ‖Q - O₂‖)
    (hAP : A ≠ P) (hBP : B ≠ P) (hA'Q : A' ≠ Q) (hB'Q : B' ≠ Q)
    {s t s' t' : ℝ}
    (hs : A - P = (s : ℂ) * u) (ht : B - P = (t : ℂ) * u)
    (hs' : A' - Q = (s' : ℂ) * u) (ht' : B' - Q = (t' : ℂ) * u) :
    B - A = B' - A' ∧ dist A B = dist A' B' := by
  have h1 := chord_sub_eq hu hA hB hAP hBP hs ht
  have h2 := chord_sub_eq hu hA' hB' hA'Q hB'Q hs' ht'
  have hsub : B - A = B' - A' := by rw [h1, h2]
  refine ⟨hsub, ?_⟩
  rw [dist_comm A B, dist_comm A' B', Complex.dist_eq, Complex.dist_eq, hsub]

/-- **Constant Ratio / Angle Theorem for Intersecting Circles**:
if `C₁` (center `O₁`) and `C₂` (center `O₂`) intersect at `P ≠ Q`, and a line through `P`
meets `C₁` at `A ≠ P, Q` and `C₂` at `B ≠ P`, then
`(B - Q) / (A - Q) = (Q - O₂) / (Q - O₁)`, independent of the choice of line through `P`. -/
theorem ratio_sub_eq {O₁ O₂ P Q u A B : ℂ} (hu : ‖u‖ = 1) (hPQ : P ≠ Q)
    (hP₁ : ‖P - O₁‖ = ‖Q - O₁‖) (hP₂ : ‖P - O₂‖ = ‖Q - O₂‖)
    (hA : ‖A - O₁‖ = ‖P - O₁‖) (hB : ‖B - O₂‖ = ‖P - O₂‖)
    (hAP : A ≠ P) (hBP : B ≠ P) (hAQ : A ≠ Q) {s t : ℝ}
    (hs : A - P = (s : ℂ) * u) (ht : B - P = (t : ℂ) * u) :
    (B - Q) / (A - Q) = (Q - O₂) / (Q - O₁) := by
  have hQO₁ : Q - O₁ ≠ 0 := by
    intro h0
    have h1 : ‖P - O₁‖ = 0 := by rw [hP₁, h0, norm_zero]
    exact hPQ (sub_eq_zero.mp (norm_eq_zero.mp h1) |>.trans (sub_eq_zero.mp h0).symm)
  have hQO₂ : Q - O₂ ≠ 0 := by
    intro h0
    have h1 : ‖P - O₂‖ = 0 := by rw [hP₂, h0, norm_zero]
    exact hPQ (sub_eq_zero.mp (norm_eq_zero.mp h1) |>.trans (sub_eq_zero.mp h0).symm)
  have hAQ0 : A - Q ≠ 0 := sub_ne_zero.mpr hAQ
  have hu2 : star u * u = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu, one_pow,
      Complex.ofReal_one]
  have key : ∀ (O X : ℂ) (hPO : ‖P - O‖ = ‖Q - O‖) (hXO : ‖X - O‖ = ‖P - O‖)
      (hXP : X ≠ P) (r : ℝ) (hr : X - P = (r : ℂ) * u) (hQO : Q - O ≠ 0),
      (X - Q) / (Q - O) = -1 + (star (P - Q) / (P - Q)) * u ^ 2 := by
    intro O X hPO hXO hXP r hr hQO
    rw [eq_otherIntersection hu hXO hXP hr]
    have hre_eq : ((2 * ((P - O) * star u).re : ℝ) : ℂ) =
        (P - O) * star u + star (P - O) * u := by
      apply Complex.ext
      · simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      · simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, star_def,
          Complex.conj_re, Complex.conj_im]
        ring
    have hXO_eq : otherIntersection O P u - Q =
        -(Q - O) - star (P - O) * u ^ 2 := by
      simp only [otherIntersection]
      rw [hre_eq]
      calc
        P - ((P - O) * star u + star (P - O) * u) * u - Q
            = (P - Q) - (P - O) * (star u * u) - star (P - O) * u ^ 2 := by ring
        _ = (P - Q) - (P - O) * 1 - star (P - O) * u ^ 2 := by rw [hu2]
        _ = -(Q - O) - star (P - O) * u ^ 2 := by ring
    rw [hXO_eq, sub_div, neg_div, div_self hQO, mul_div_right_comm,
      conj_ratio_perp_bisector hPQ hPO]
    ring
  have h1 := key O₁ A hP₁ hA hAP s hs hQO₁
  have h2 := key O₂ B hP₂ hB hBP t ht hQO₂
  rw [div_eq_div_iff hAQ0 hQO₁]
  have h1' : A - Q = (Q - O₁) * (-1 + (star (P - Q) / (P - Q)) * u ^ 2) := by
    rw [← h1]; field_simp [hQO₁]
  have h2' : B - Q = (Q - O₂) * (-1 + (star (P - Q) / (P - Q)) * u ^ 2) := by
    rw [← h2]; field_simp [hQO₂]
  rw [h1', h2']
  ring

/-- **Direct Similarity of `ΔQAB` and `ΔQA'B'`** (Q60681777):
any two secants through `P` meeting `C₁` at `A, A'` (`≠ P, Q`) and `C₂` at `B, B'` (`≠ P`)
form directly similar triangles: `(B - Q) / (A - Q) = (B' - Q) / (A' - Q)`. -/
theorem triangles_directly_similar {O₁ O₂ P Q u u' A B A' B' : ℂ}
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hPQ : P ≠ Q)
    (hP₁ : ‖P - O₁‖ = ‖Q - O₁‖) (hP₂ : ‖P - O₂‖ = ‖Q - O₂‖)
    (hA : ‖A - O₁‖ = ‖P - O₁‖) (hB : ‖B - O₂‖ = ‖P - O₂‖)
    (hA' : ‖A' - O₁‖ = ‖P - O₁‖) (hB' : ‖B' - O₂‖ = ‖P - O₂‖)
    (hAP : A ≠ P) (hBP : B ≠ P) (hAQ : A ≠ Q)
    (hA'P : A' ≠ P) (hB'P : B' ≠ P) (hA'Q : A' ≠ Q)
    {s t s' t' : ℝ}
    (hs : A - P = (s : ℂ) * u) (ht : B - P = (t : ℂ) * u)
    (hs' : A' - P = (s' : ℂ) * u') (ht' : B' - P = (t' : ℂ) * u') :
    (B - Q) / (A - Q) = (B' - Q) / (A' - Q) := by
  rw [ratio_sub_eq hu hPQ hP₁ hP₂ hA hB hAP hBP hAQ hs ht,
    ratio_sub_eq hu' hPQ hP₁ hP₂ hA' hB' hA'P hB'P hA'Q hs' ht']

end ConstantChord
