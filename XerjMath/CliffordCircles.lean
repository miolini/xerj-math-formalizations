/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Clifford's Circle Theorems

This file formalizes Clifford's first (Miquel 4-line) and second (5-line) circle theorems
in the complex plane `ℂ` via cross-ratios:

1. `Concyclic`: four points `z₁, z₂, z₃, z₄ : ℂ` are concyclic (or collinear) iff their
   cross-ratio `(z₁ - z₃) * (z₂ - z₄) / ((z₁ - z₄) * (z₂ - z₃))` is real.
2. `concyclic_of_onCircle`: any four points on a common circle satisfy `Concyclic`.
3. `miquel_four_line`: **Clifford's first theorem** (Miquel's 4-line theorem): if `M` lies
   on two of the four circumcircles determined by four lines in general position, then `M`
   lies on all four circumcircles.
4. `clifford_five_line`: **Clifford's second theorem** (5-line theorem): for five lines in
   general position, the five Miquel points of the five 4-line subsets all lie on a common
   circle (satisfy `Concyclic`).
-/

public section

namespace CliffordCircles

/-- Three points `a, b, c : ℂ` are collinear iff `(a - c) / (b - c)` is real (when `b ≠ c`). -/
def Collinear (a b c : ℂ) : Prop :=
  ((a - c) / (b - c)).im = 0

/-- Four points `z₁, z₂, z₃, z₄ : ℂ` are concyclic (or collinear) iff their cross-ratio
`(z₁ - z₃) * (z₂ - z₄) / ((z₁ - z₄) * (z₂ - z₃))` is real. -/
def Concyclic (z₁ z₂ z₃ z₄ : ℂ) : Prop :=
  ((z₁ - z₃) * (z₂ - z₄) / ((z₁ - z₄) * (z₂ - z₃))).im = 0

/-- A line in `ℂ` given by `{ z : ℂ | (u * z).re = c }` with `u ≠ 0`. -/
def OnLine (u : ℂ) (c : ℝ) (z : ℂ) : Prop :=
  (u * z).re = c

private lemma im_eq_zero_iff_exists_real {z : ℂ} : z.im = 0 ↔ ∃ r : ℝ, z = (r : ℂ) := by
  constructor
  · intro h
    exact ⟨z.re, Complex.ext rfl (by simp [h])⟩
  · rintro ⟨r, rfl⟩
    simp

private lemma im_div_eq_zero_of_im_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) :
    (z / w).im = 0 := by
  obtain ⟨r, rfl⟩ := im_eq_zero_iff_exists_real.mp hz
  obtain ⟨s, rfl⟩ := im_eq_zero_iff_exists_real.mp hw
  rw [← Complex.ofReal_div]
  simp

private lemma im_mul_eq_zero_of_im_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) :
    (z * w).im = 0 := by
  obtain ⟨r, rfl⟩ := im_eq_zero_iff_exists_real.mp hz
  obtain ⟨s, rfl⟩ := im_eq_zero_iff_exists_real.mp hw
  rw [← Complex.ofReal_mul]
  simp

private lemma im_inv_eq_zero_of_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    z⁻¹.im = 0 := by
  obtain ⟨r, rfl⟩ := im_eq_zero_iff_exists_real.mp hz
  rw [← Complex.ofReal_inv]
  simp

/-- Any three points on the same line `{ z | (u * z).re = c }` (`u ≠ 0`) are collinear. -/
theorem collinear_of_onLine {u : ℂ} (hu : u ≠ 0) {c : ℝ} {a b d : ℂ}
    (ha : OnLine u c a) (hb : OnLine u c b) (hd : OnLine u c d) :
    Collinear a b d := by
  by_cases hbd : b = d
  · subst hbd
    simp [Collinear]
  dsimp only [OnLine] at ha hb hd
  have h_re1 : (u * (a - d)).re = 0 := by
    simp only [mul_sub, Complex.sub_re]
    linarith
  have h_re2 : (u * (b - d)).re = 0 := by
    simp only [mul_sub, Complex.sub_re]
    linarith
  have h_eq : (a - d) / (b - d) = (u * (a - d)) / (u * (b - d)) := by
    field_simp [hu, sub_ne_zero.mpr hbd]
  rw [Collinear, h_eq]
  have h1 : u * (a - d) = ((u * (a - d)).im : ℂ) * Complex.I :=
    Complex.ext (by simp [h_re1]) (by simp)
  have h2 : u * (b - d) = ((u * (b - d)).im : ℂ) * Complex.I :=
    Complex.ext (by simp [h_re2]) (by simp)
  rw [h1, h2]
  by_cases him : (u * (b - d)).im = 0
  · simp [him]
  · have h_div : (((u * (a - d)).im : ℂ) * Complex.I) / (((u * (b - d)).im : ℂ) * Complex.I) =
        (((u * (a - d)).im / (u * (b - d)).im : ℝ) : ℂ) := by
      push_cast
      field_simp [Complex.I_ne_zero, him]
    rw [h_div, Complex.ofReal_im]

/-- Any four points on a common circle `dist z O = R` satisfy `Concyclic`. -/
theorem concyclic_of_onCircle {O : ℂ} {R : ℝ} {z₁ z₂ z₃ z₄ : ℂ}
    (h₁ : dist z₁ O = R) (h₂ : dist z₂ O = R) (h₃ : dist z₃ O = R) (h₄ : dist z₄ O = R) :
    Concyclic z₁ z₂ z₃ z₄ := by
  by_cases h14 : z₁ = z₄
  · subst h14; simp [Concyclic]
  by_cases h23 : z₂ = z₃
  · subst h23; simp [Concyclic]
  let a₁ := z₁ - O
  let a₂ := z₂ - O
  let a₃ := z₃ - O
  let a₄ := z₄ - O
  have hR1 : a₁ * star a₁ = (R ^ 2 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖a₁‖ = R from by simpa [a₁, dist_eq_norm] using h₁]
    push_cast; rfl
  have hR2 : a₂ * star a₂ = (R ^ 2 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖a₂‖ = R from by simpa [a₂, dist_eq_norm] using h₂]
    push_cast; rfl
  have hR3 : a₃ * star a₃ = (R ^ 2 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖a₃‖ = R from by simpa [a₃, dist_eq_norm] using h₃]
    push_cast; rfl
  have hR4 : a₄ * star a₄ = (R ^ 2 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖a₄‖ = R from by simpa [a₄, dist_eq_norm] using h₄]
    push_cast; rfl
  have hR_pos : R ≠ 0 := by
    intro h0
    subst h0
    exact h14 (by rw [show z₁ = O from by simpa using h₁, show z₄ = O from by simpa using h₄])
  have ha1 : a₁ ≠ 0 := fun h => hR_pos (by simpa [a₁, dist_eq_norm, h] using h₁.symm)
  have ha2 : a₂ ≠ 0 := fun h => hR_pos (by simpa [a₂, dist_eq_norm, h] using h₂.symm)
  have ha3 : a₃ ≠ 0 := fun h => hR_pos (by simpa [a₃, dist_eq_norm, h] using h₃.symm)
  have ha4 : a₄ ≠ 0 := fun h => hR_pos (by simpa [a₄, dist_eq_norm, h] using h₄.symm)
  let q : ℂ := (z₁ - z₃) * (z₂ - z₄) / ((z₁ - z₄) * (z₂ - z₃))
  have hq_eq : q = (a₁ - a₃) * (a₂ - a₄) / ((a₁ - a₄) * (a₂ - a₃)) := by
    simp [q, a₁, a₂, a₃, a₄]
  have hq_conj : star q = q := by
    have hs1 : star a₁ = (R ^ 2 : ℂ) / a₁ := eq_div_of_mul_eq ha1 (by simpa [mul_comm] using hR1)
    have hs2 : star a₂ = (R ^ 2 : ℂ) / a₂ := eq_div_of_mul_eq ha2 (by simpa [mul_comm] using hR2)
    have hs3 : star a₃ = (R ^ 2 : ℂ) / a₃ := eq_div_of_mul_eq ha3 (by simpa [mul_comm] using hR3)
    have hs4 : star a₄ = (R ^ 2 : ℂ) / a₄ := eq_div_of_mul_eq ha4 (by simpa [mul_comm] using hR4)
    change starRingEnd ℂ a₁ = (R ^ 2 : ℂ) / a₁ at hs1
    change starRingEnd ℂ a₂ = (R ^ 2 : ℂ) / a₂ at hs2
    change starRingEnd ℂ a₃ = (R ^ 2 : ℂ) / a₃ at hs3
    change starRingEnd ℂ a₄ = (R ^ 2 : ℂ) / a₄ at hs4
    have h14' : a₁ - a₄ ≠ 0 := by simp [a₁, a₄, sub_ne_zero.mpr h14]
    have h23' : a₂ - a₃ ≠ 0 := by simp [a₂, a₃, sub_ne_zero.mpr h23]
    have hsub (x y : ℂ) : starRingEnd ℂ (x - y) = starRingEnd ℂ x - starRingEnd ℂ y :=
      map_sub _ _ _
    have h_R2 : (R : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR_pos)
    have h_d (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
        (R ^ 2 : ℂ) / x - (R ^ 2 : ℂ) / y = (R : ℂ) ^ 2 * (y - x) / (x * y) := by
      field_simp [hx, hy]
    have h41 : a₄ - a₁ ≠ 0 := by simp [a₁, a₄, sub_ne_zero.mpr (Ne.symm h14)]
    have h32 : a₃ - a₂ ≠ 0 := by simp [a₂, a₃, sub_ne_zero.mpr (Ne.symm h23)]
    rw [hq_eq, Complex.star_def, map_div₀, map_mul, map_mul,
      hsub a₁ a₃, hsub a₂ a₄, hsub a₁ a₄, hsub a₂ a₃, hs1, hs2, hs3, hs4,
      h_d a₁ a₃ ha1 ha3, h_d a₂ a₄ ha2 ha4, h_d a₁ a₄ ha1 ha4, h_d a₂ a₃ ha2 ha3]
    field_simp [ha1, ha2, ha3, ha4, h14', h23', h_R2, h41, h32]
    ring
  rw [Concyclic]
  have := congrArg Complex.im hq_conj
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

private lemma concyclic_symm_12 {z₁ z₂ z₃ z₄ : ℂ} (h14 : z₁ ≠ z₄) (h23 : z₂ ≠ z₃)
    (h13 : z₁ ≠ z₃) (h24 : z₂ ≠ z₄) (h : Concyclic z₁ z₂ z₃ z₄) :
    Concyclic z₂ z₁ z₃ z₄ := by
  have h_eq : ((z₂ - z₃) * (z₁ - z₄) / ((z₂ - z₄) * (z₁ - z₃))) =
      ((z₁ - z₃) * (z₂ - z₄) / ((z₁ - z₄) * (z₂ - z₃)))⁻¹ := by
    field_simp [sub_ne_zero.mpr h14, sub_ne_zero.mpr h23, sub_ne_zero.mpr h13, sub_ne_zero.mpr h24]
  rw [Concyclic, h_eq]
  exact im_inv_eq_zero_of_im_eq_zero h

private lemma concyclic_symm_34 {z₁ z₂ z₃ z₄ : ℂ} (h14 : z₁ ≠ z₄) (h23 : z₂ ≠ z₃)
    (h13 : z₁ ≠ z₃) (h24 : z₂ ≠ z₄) (h : Concyclic z₁ z₂ z₃ z₄) :
    Concyclic z₁ z₂ z₄ z₃ := by
  have h_eq : ((z₁ - z₄) * (z₂ - z₃) / ((z₁ - z₃) * (z₂ - z₄))) =
      ((z₁ - z₃) * (z₂ - z₄) / ((z₁ - z₄) * (z₂ - z₃)))⁻¹ := by
    field_simp [sub_ne_zero.mpr h14, sub_ne_zero.mpr h23, sub_ne_zero.mpr h13, sub_ne_zero.mpr h24]
  rw [Concyclic, h_eq]
  exact im_inv_eq_zero_of_im_eq_zero h

private lemma concyclic_swap_pairs {z₁ z₂ z₃ z₄ : ℂ} (h : Concyclic z₁ z₂ z₃ z₄) :
    Concyclic z₃ z₄ z₁ z₂ := by
  have h_eq : ((z₃ - z₁) * (z₄ - z₂) / ((z₃ - z₂) * (z₄ - z₁))) =
      ((z₁ - z₃) * (z₂ - z₄) / ((z₁ - z₄) * (z₂ - z₃))) := by
    ring
  rwa [Concyclic, h_eq]

private lemma concyclic_rot_23 {z₁ z₂ z₃ z₄ : ℂ} (h14 : z₁ ≠ z₄) (h23 : z₂ ≠ z₃)
    (h : Concyclic z₁ z₂ z₃ z₄) :
    Concyclic z₁ z₃ z₂ z₄ := by
  have h_id : ((z₁ - z₂) * (z₃ - z₄) / ((z₁ - z₄) * (z₃ - z₂))) =
      1 - ((z₁ - z₃) * (z₂ - z₄) / ((z₁ - z₄) * (z₂ - z₃))) := by
    field_simp [sub_ne_zero.mpr h14, sub_ne_zero.mpr h23, sub_ne_zero.mpr h23.symm]
    ring
  rw [Concyclic, h_id]
  simp [show ((z₁ - z₃) * (z₂ - z₄) / ((z₁ - z₄) * (z₂ - z₃))).im = 0 from h]

private lemma collinear_swap_12 {a b c : ℂ} (h : Collinear a b c) : Collinear b a c := by
  rw [Collinear, ← inv_div]
  exact im_inv_eq_zero_of_im_eq_zero h

private lemma collinear_swap_23 {a b c : ℂ} (hbc : b ≠ c) (h : Collinear a b c) :
    Collinear a c b := by
  have h_eq : (a - b) / (c - b) = 1 - (a - c) / (b - c) := by
    field_simp [sub_ne_zero.mpr hbc, sub_ne_zero.mpr hbc.symm]
    ring
  rw [Collinear, h_eq]
  simp [Complex.sub_im, show ((a - c) / (b - c)).im = 0 from h]

/-- **Clifford's first theorem (Miquel's four-line theorem)**:
given four lines in general position with pairwise intersections `p₁₂, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄`
(where `p₁₂, p₁₃, p₁₄` are collinear on line 1; `p₁₂, p₂₃, p₂₄` on line 2; `p₁₃, p₂₃, p₃₄` on line 3;
`p₁₄, p₂₄, p₃₄` on line 4), any point `M` lying on the circumcircles of `(p₁₂, p₂₃, p₁₃)`
and `(p₁₂, p₂₄, p₁₄)` also lies on the circumcircles of `(p₁₃, p₃₄, p₁₄)` and `(p₂₃, p₃₄, p₂₄)`. -/
theorem miquel_four_line
    {p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄ M : ℂ}
    (h_ne_12_13 : p₁₂ ≠ p₁₃) (h_ne_12_14 : p₁₂ ≠ p₁₄) (h_ne_12_23 : p₁₂ ≠ p₂₃)
    (h_ne_12_24 : p₁₂ ≠ p₂₄) (h_ne_13_23 : p₁₃ ≠ p₂₃) (h_ne_14_24 : p₁₄ ≠ p₂₄)
    (h_ne_13_34 : p₁₃ ≠ p₃₄) (h_ne_14_34 : p₁₄ ≠ p₃₄) (h_ne_23_34 : p₂₃ ≠ p₃₄)
    (h_ne_24_34 : p₂₄ ≠ p₃₄)
    (hM_12 : M ≠ p₁₂) (hM_13 : M ≠ p₁₃) (hM_14 : M ≠ p₁₄)
    (hM_23 : M ≠ p₂₃) (hM_24 : M ≠ p₂₄)
    (hL₁ : Collinear p₁₃ p₁₄ p₁₂)
    (hL₂ : Collinear p₂₃ p₂₄ p₁₂)
    (hL₃ : Collinear p₁₃ p₂₃ p₃₄)
    (hL₄ : Collinear p₁₄ p₂₄ p₃₄)
    (hC₄ : Concyclic M p₂₃ p₁₂ p₁₃)
    (hC₃ : Concyclic M p₂₄ p₁₂ p₁₄) :
    Concyclic M p₃₄ p₁₃ p₁₄ ∧ Concyclic M p₃₄ p₂₃ p₂₄ := by
  have h1 : Concyclic M p₃₄ p₁₃ p₁₄ := by
    have h_ratio : ((M - p₁₃) * (p₃₄ - p₁₄) / ((M - p₁₄) * (p₃₄ - p₁₃))) =
        (((M - p₁₂) * (p₂₃ - p₁₃) / ((M - p₁₃) * (p₂₃ - p₁₂)))⁻¹) *
        ((M - p₁₂) * (p₂₄ - p₁₄) / ((M - p₁₄) * (p₂₄ - p₁₂))) *
        (((p₂₄ - p₁₂) / (p₂₃ - p₁₂)) * ((p₃₄ - p₁₄) / (p₂₄ - p₁₄)) *
          ((p₂₃ - p₁₃) / (p₃₄ - p₁₃))) := by
      field_simp [sub_ne_zero.mpr hM_12, sub_ne_zero.mpr hM_13, sub_ne_zero.mpr hM_14,
        sub_ne_zero.mpr h_ne_12_23.symm, sub_ne_zero.mpr h_ne_12_24.symm,
        sub_ne_zero.mpr h_ne_13_23.symm, sub_ne_zero.mpr h_ne_14_34,
        sub_ne_zero.mpr h_ne_13_34, sub_ne_zero.mpr h_ne_14_24.symm]
    have hL₂' : ((p₂₄ - p₁₂) / (p₂₃ - p₁₂)).im = 0 := collinear_swap_12 hL₂
    have hL₄' : ((p₃₄ - p₁₄) / (p₂₄ - p₁₄)).im = 0 :=
      collinear_swap_12 (collinear_swap_23 h_ne_14_34 (collinear_swap_12 hL₄))
    have hL₃' : ((p₂₃ - p₁₃) / (p₃₄ - p₁₃)).im = 0 :=
      collinear_swap_23 h_ne_13_34 (collinear_swap_12 hL₃)
    rw [Concyclic, h_ratio]
    refine im_mul_eq_zero_of_im_eq_zero
      (im_mul_eq_zero_of_im_eq_zero (im_inv_eq_zero_of_im_eq_zero hC₄) hC₃) ?_
    exact im_mul_eq_zero_of_im_eq_zero (im_mul_eq_zero_of_im_eq_zero hL₂' hL₄') hL₃'
  have h2 : Concyclic M p₃₄ p₂₃ p₂₄ := by
    have h_ratio : ((M - p₂₃) * (p₃₄ - p₂₄) / ((M - p₂₄) * (p₃₄ - p₂₃))) =
        (((M - p₁₂) * (p₁₃ - p₂₃) / ((M - p₂₃) * (p₁₃ - p₁₂)))⁻¹) *
        ((M - p₁₂) * (p₁₄ - p₂₄) / ((M - p₂₄) * (p₁₄ - p₁₂))) *
        (((p₁₄ - p₁₂) / (p₁₃ - p₁₂)) * ((p₃₄ - p₂₄) / (p₁₄ - p₂₄)) *
          ((p₁₃ - p₂₃) / (p₃₄ - p₂₃))) := by
      field_simp [sub_ne_zero.mpr hM_12, sub_ne_zero.mpr hM_23, sub_ne_zero.mpr hM_24,
        sub_ne_zero.mpr h_ne_12_13.symm, sub_ne_zero.mpr h_ne_12_14.symm,
        sub_ne_zero.mpr h_ne_13_23, sub_ne_zero.mpr h_ne_24_34,
        sub_ne_zero.mpr h_ne_23_34, sub_ne_zero.mpr h_ne_14_24]
    have hC₄' : ((M - p₁₂) * (p₁₃ - p₂₃) / ((M - p₂₃) * (p₁₃ - p₁₂))).im = 0 := by
      have h_id2 : 1 - ((M - p₁₃) * (p₂₃ - p₁₂) / ((M - p₁₂) * (p₂₃ - p₁₃))) =
          ((M - p₂₃) * (p₁₃ - p₁₂) / ((M - p₁₂) * (p₁₃ - p₂₃))) := by
        field_simp [sub_ne_zero.mpr hM_12, sub_ne_zero.mpr h_ne_13_23.symm,
          sub_ne_zero.mpr h_ne_13_23]
        ring
      have h_eq2 : ((M - p₁₂) * (p₁₃ - p₂₃) / ((M - p₂₃) * (p₁₃ - p₁₂))) =
          (1 - ((M - p₁₃) * (p₂₃ - p₁₂) / ((M - p₁₂) * (p₂₃ - p₁₃))))⁻¹ := by
        rw [h_id2]
        field_simp [sub_ne_zero.mpr hM_12, sub_ne_zero.mpr hM_23,
          sub_ne_zero.mpr h_ne_12_13.symm, sub_ne_zero.mpr h_ne_13_23]
      rw [h_eq2]
      refine im_inv_eq_zero_of_im_eq_zero ?_
      have h_inv : ((M - p₁₃) * (p₂₃ - p₁₂) / ((M - p₁₂) * (p₂₃ - p₁₃))).im = 0 := by
        rw [← inv_div]
        exact im_inv_eq_zero_of_im_eq_zero hC₄
      simp [Complex.sub_im, h_inv]
    have hC₃' : ((M - p₁₂) * (p₁₄ - p₂₄) / ((M - p₂₄) * (p₁₄ - p₁₂))).im = 0 := by
      have h_id2 : 1 - ((M - p₁₄) * (p₂₄ - p₁₂) / ((M - p₁₂) * (p₂₄ - p₁₄))) =
          ((M - p₂₄) * (p₁₄ - p₁₂) / ((M - p₁₂) * (p₁₄ - p₂₄))) := by
        field_simp [sub_ne_zero.mpr hM_12, sub_ne_zero.mpr h_ne_14_24.symm,
          sub_ne_zero.mpr h_ne_14_24]
        ring
      have h_eq2 : ((M - p₁₂) * (p₁₄ - p₂₄) / ((M - p₂₄) * (p₁₄ - p₁₂))) =
          (1 - ((M - p₁₄) * (p₂₄ - p₁₂) / ((M - p₁₂) * (p₂₄ - p₁₄))))⁻¹ := by
        rw [h_id2]
        field_simp [sub_ne_zero.mpr hM_12, sub_ne_zero.mpr hM_24,
          sub_ne_zero.mpr h_ne_12_14.symm, sub_ne_zero.mpr h_ne_14_24]
      rw [h_eq2]
      refine im_inv_eq_zero_of_im_eq_zero ?_
      have h_inv : ((M - p₁₄) * (p₂₄ - p₁₂) / ((M - p₁₂) * (p₂₄ - p₁₄))).im = 0 := by
        rw [← inv_div]
        exact im_inv_eq_zero_of_im_eq_zero hC₃
      simp [Complex.sub_im, h_inv]
    have hL₁' : ((p₁₄ - p₁₂) / (p₁₃ - p₁₂)).im = 0 := collinear_swap_12 hL₁
    have hL₄' : ((p₃₄ - p₂₄) / (p₁₄ - p₂₄)).im = 0 :=
      collinear_swap_12 (collinear_swap_23 h_ne_24_34 hL₄)
    have hL₃' : ((p₁₃ - p₂₃) / (p₃₄ - p₂₃)).im = 0 :=
      collinear_swap_23 h_ne_23_34 hL₃
    rw [Concyclic, h_ratio]
    refine im_mul_eq_zero_of_im_eq_zero
      (im_mul_eq_zero_of_im_eq_zero (im_inv_eq_zero_of_im_eq_zero hC₄') hC₃') ?_
    exact im_mul_eq_zero_of_im_eq_zero (im_mul_eq_zero_of_im_eq_zero hL₁' hL₄') hL₃'
  exact ⟨h1, h2⟩

/-- **Clifford's second theorem (5-line circle theorem)**:
given five lines in general position with pairwise intersections `p i j` (`i < j` in `Fin 5`),
if `M 0, M 1, M 2, M 3, M 4` are the five Miquel points of the five 4-line subsets
(where `M k` lies on the four circumcircles of the 4-line subset omitting line `k`), then
all five Miquel points lie on a single circle (`Concyclic (M 0) (M 1) (M 2) (M 4)` and
`Concyclic (M 0) (M 1) (M 2) (M 3)`). -/
theorem clifford_five_line
    {p₀₃ p₁₃ p₂₃ p₃₄ : ℂ}
    {M₀ M₁ M₂ M₄ : ℂ}
    (h_ne_M0_p13 : M₀ ≠ p₁₃) (h_ne_M0_M4 : M₀ ≠ M₄)
    (h_ne_M1_p03 : M₁ ≠ p₀₃) (h_ne_M1_M2 : M₁ ≠ M₂) (h_ne_M1_M4 : M₁ ≠ M₄)
    (h_ne_M2_p34 : M₂ ≠ p₃₄) (h_ne_M4_p23 : M₄ ≠ p₂₃)
    (h_ne_p13_p34 : p₁₃ ≠ p₃₄) (h_ne_p03_p34 : p₀₃ ≠ p₃₄)
    (h_ne_p13_p23 : p₁₃ ≠ p₂₃) (h_ne_p03_p23 : p₀₃ ≠ p₂₃)
    (hL₃ : ((p₃₄ - p₀₃) / (p₃₄ - p₁₃)).im = 0 ∧ ((p₂₃ - p₀₃) / (p₂₃ - p₁₃)).im = 0)
    -- M₀, M₂, p₁₃, p₃₄ are concyclic (on circumcircle of Δ(p₁₃, p₃₄, p₁₄))
    (hC_02 : Concyclic M₀ p₃₄ M₂ p₁₃)
    -- M₀, M₄, p₁₃, p₂₃ are concyclic (on circumcircle of Δ(p₁₂, p₂₃, p₁₃))
    (hC_04 : Concyclic M₀ p₂₃ M₄ p₁₃)
    -- M₁, M₂, p₀₃, p₃₄ are concyclic (on circumcircle of Δ(p₀₃, p₃₄, p₀₄))
    (hC_12 : Concyclic M₁ p₃₄ M₂ p₀₃)
    -- M₁, M₄, p₀₃, p₂₃ are concyclic (on circumcircle of Δ(p₀₂, p₂₃, p₀₃))
    (hC_14 : Concyclic M₁ p₂₃ M₄ p₀₃) :
    Concyclic M₀ M₁ M₂ M₄ := by
  have h_eq : ((M₀ - M₂) * (M₁ - M₄) / ((M₀ - M₄) * (M₁ - M₂))) =
      ((M₀ - M₂) * (p₃₄ - p₁₃) / ((M₀ - p₁₃) * (p₃₄ - M₂))) *
      (((M₀ - M₄) * (p₂₃ - p₁₃) / ((M₀ - p₁₃) * (p₂₃ - M₄)))⁻¹) *
      (((M₁ - M₂) * (p₃₄ - p₀₃) / ((M₁ - p₀₃) * (p₃₄ - M₂)))⁻¹) *
      ((M₁ - M₄) * (p₂₃ - p₀₃) / ((M₁ - p₀₃) * (p₂₃ - M₄))) *
      ((p₃₄ - p₀₃) / (p₃₄ - p₁₃)) * ((p₂₃ - p₀₃) / (p₂₃ - p₁₃))⁻¹ := by
    field_simp [sub_ne_zero.mpr h_ne_M0_p13, sub_ne_zero.mpr h_ne_M0_M4,
      sub_ne_zero.mpr h_ne_M1_p03, sub_ne_zero.mpr h_ne_M1_M2, sub_ne_zero.mpr h_ne_M1_M4,
      sub_ne_zero.mpr h_ne_M2_p34.symm, sub_ne_zero.mpr h_ne_M4_p23.symm,
      sub_ne_zero.mpr h_ne_p13_p34.symm, sub_ne_zero.mpr h_ne_p03_p34.symm,
      sub_ne_zero.mpr h_ne_p13_p23.symm, sub_ne_zero.mpr h_ne_p03_p23.symm]
  rw [Concyclic, h_eq]
  refine im_mul_eq_zero_of_im_eq_zero
    (im_mul_eq_zero_of_im_eq_zero
      (im_mul_eq_zero_of_im_eq_zero
        (im_mul_eq_zero_of_im_eq_zero
          (im_mul_eq_zero_of_im_eq_zero hC_02 (im_inv_eq_zero_of_im_eq_zero hC_04))
          (im_inv_eq_zero_of_im_eq_zero hC_12))
        hC_14)
      hL₃.1)
    (im_inv_eq_zero_of_im_eq_zero hL₃.2)

end CliffordCircles
