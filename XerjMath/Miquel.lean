module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Miquel's theorem

This file proves Miquel's theorem (`Q2449984` in the Xerj Math observatory / Mathlib 1000+ list)
in the complex plane `ℂ`:

* `Miquel.Concyclic`: four points `p₁, p₂, p₃, p₄ : ℂ` have a real cross-ratio,
  `((p₁ - p₃) * (p₂ - p₄) * star ((p₁ - p₄) * (p₂ - p₃))).im = 0`.
* `Miquel.OnLine`: `P` lies on the affine line through `A` and `B`, i.e.,
  `∃ t : ℝ, P = (1 - t : ℝ) * A + (t : ℝ) * B`.
* `Miquel.concyclic_of_on_circle` and `Miquel.on_circle_of_concyclic`: equivalence between
  `Concyclic` and lying on a common circle `dist p_i O = R` (`0 < R`) for non-collinear triples.
* `Miquel.miquel_concyclic`: algebraic/cross-ratio form of Miquel's theorem — if `D, E, F` lie
  on lines `BC, CA, AB` respectively (distinct from `A, B, C`) and `M` (`M ≠ D, E, F`) satisfies
  `Concyclic A E F M` and `Concyclic B F D M`, then `Concyclic C D E M`.
* `Miquel.miquel_point_exists`: existence of the Miquel point `M : ℂ` lying simultaneously on
  all three circumcircles `⊙(A, E, F)`, `⊙(B, F, D)`, and `⊙(C, D, E)` (covering both the
  transverse and tangent circle cases).
-/

open Complex

namespace Miquel

public section

/-- Four points `p₁, p₂, p₃, p₄ : ℂ` are concyclic (or collinear) iff their cross-ratio is real,
expressed denominator-free as `Im((p₁ - p₃)(p₂ - p₄) conj((p₁ - p₄)(p₂ - p₃))) = 0`. -/
def Concyclic (p₁ p₂ p₃ p₄ : ℂ) : Prop :=
  ((p₁ - p₃) * (p₂ - p₄) * starRingEnd ℂ ((p₁ - p₄) * (p₂ - p₃))).im = 0

/-- `P` lies on the affine line through `A` and `B` in `ℂ`. -/
def OnLine (A B P : ℂ) : Prop :=
  ∃ t : ℝ, P = ((1 - t : ℝ) : ℂ) * A + (t : ℂ) * B

end

/-! ### Helper lemmas for real complex numbers and circles -/

private lemma im_eq_zero_iff_conj_eq (z : ℂ) : z.im = 0 ↔ starRingEnd ℂ z = z := by
  constructor
  · intro h
    apply Complex.ext
    · simp
    · simp [h]
  · intro h
    have him := congr_arg Complex.im h
    simp only [Complex.conj_im] at him
    linarith

private lemma div_im_eq_zero_iff {u v : ℂ} (hv : v ≠ 0) :
    (u / v).im = 0 ↔ (u * starRingEnd ℂ v).im = 0 := by
  have hdiv : u / v = (u * starRingEnd ℂ v) * (((Complex.normSq v)⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def]
    ring
  rw [hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hpos : (Complex.normSq v)⁻¹ ≠ 0 := inv_ne_zero (Complex.normSq_pos.mpr hv).ne'
  exact mul_eq_zero_iff_right hpos

private lemma mul_im_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z * w).im = 0 := by
  simp [Complex.mul_im, hz, hw]

private lemma div_im_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z / w).im = 0 := by
  by_cases hw0 : w = 0
  · simp [hw0]
  · rw [div_im_eq_zero_iff hw0]
    simp [Complex.mul_im, hz, hw]

private lemma onLine_ratio_im_eq_zero {A B P : ℂ} (hP : OnLine A B P) (hPB : P ≠ B) :
    ((A - P) / (B - P)).im = 0 := by
  obtain ⟨t, rfl⟩ := hP
  have h1 : A - (((1 - t : ℝ) : ℂ) * A + (t : ℂ) * B) = (t : ℂ) * (A - B) := by
    push_cast; ring
  have h2 : B - (((1 - t : ℝ) : ℂ) * A + (t : ℂ) * B) = ((t - 1 : ℝ) : ℂ) * (A - B) := by
    push_cast; ring
  have hAB : A - B ≠ 0 := by
    intro h0
    apply hPB
    have hAB' : A = B := sub_eq_zero.mp h0
    rw [hAB']
    push_cast; ring
  rw [h1, h2, mul_div_mul_right _ _ hAB]
  have hreal : ((t : ℂ) / ((t - 1 : ℝ) : ℂ)) = ((t / (t - 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, Complex.ofReal_im]

private lemma concyclic_iff_ratio_alt {p₁ p₂ p₃ p₄ : ℂ}
    (h12 : p₁ ≠ p₂) (h34 : p₃ ≠ p₄) :
    Concyclic p₁ p₂ p₃ p₄ ↔
      (((p₁ - p₃) * (p₂ - p₄)) / ((p₁ - p₂) * (p₃ - p₄))).im = 0 := by
  unfold Concyclic
  have hden1 : (p₁ - p₂) * (p₃ - p₄) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h34)
  by_cases h14 : p₁ = p₄
  · subst h14
    simp only [sub_self, zero_mul, map_zero, mul_zero, Complex.zero_im, true_iff]
    have hsimp : ((p₁ - p₃) * (p₂ - p₁)) / ((p₁ - p₂) * (p₃ - p₁)) = (1 : ℂ) := by
      field_simp; ring
    rw [hsimp, Complex.one_im]
  · by_cases h23 : p₂ = p₃
    · subst h23
      simp only [sub_self, mul_zero, map_zero, Complex.zero_im, true_iff]
      have hsimp : ((p₁ - p₂) * (p₂ - p₄)) / ((p₁ - p₂) * (p₂ - p₄)) = (1 : ℂ) := by
        field_simp
      rw [hsimp, Complex.one_im]
    · have hden2 : (p₁ - p₄) * (p₂ - p₃) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr h14) (sub_ne_zero.mpr h23)
      rw [← div_im_eq_zero_iff hden2]
      have hid : ((p₁ - p₂) * (p₃ - p₄)) / ((p₁ - p₄) * (p₂ - p₃)) =
          ((p₁ - p₃) * (p₂ - p₄)) / ((p₁ - p₄) * (p₂ - p₃)) - 1 := by
        field_simp; ring
      have hinv : ((p₁ - p₃) * (p₂ - p₄)) / ((p₁ - p₂) * (p₃ - p₄)) =
          (((p₁ - p₃) * (p₂ - p₄)) / ((p₁ - p₄) * (p₂ - p₃))) /
            (((p₁ - p₃) * (p₂ - p₄)) / ((p₁ - p₄) * (p₂ - p₃)) - 1) := by
        rw [← hid]
        field_simp
      set w := ((p₁ - p₃) * (p₂ - p₄)) / ((p₁ - p₄) * (p₂ - p₃))
      rw [hinv]
      have hwm1 : w - 1 ≠ 0 := by
        rw [← hid]
        exact div_ne_zero hden1 hden2
      constructor
      · intro hw
        exact div_im_eq_zero hw (by simp [hw])
      · intro hdiv
        rw [div_im_eq_zero_iff hwm1] at hdiv
        have hcalc : w * starRingEnd ℂ (w - 1) = w * starRingEnd ℂ w - w := by
          simp only [map_sub, map_one]; ring
        rw [hcalc, Complex.sub_im] at hdiv
        have hnorm : (w * starRingEnd ℂ w).im = 0 := by
          rw [Complex.mul_conj, Complex.ofReal_im]
        linarith

private lemma conj_sub_on_circle {O p : ℂ} {R : ℝ} (h : dist p O = R) :
    (p - O) * starRingEnd ℂ (p - O) = (R : ℂ) ^ 2 := by
  rw [Complex.mul_conj]
  have hn : Complex.normSq (p - O) = R ^ 2 := by
    rw [← Complex.sq_norm, ← Complex.dist_eq, h]
  rw [hn]
  push_cast
  rfl

private lemma circle_tangent_ratio_im_eq_zero {O A E F : ℂ} {R : ℝ} (hR : 0 < R)
    (hA : dist A O = R) (hE : dist E O = R) (hF : dist F O = R) (hAE : A ≠ E) :
    (((A - F) * (E - F)) / ((A - E) * (Complex.I * (F - O)))).im = 0 := by
  set a := A - O
  set e := E - O
  set f := F - O
  have ha0 : a ≠ 0 := by
    intro h0; have : dist A O = 0 := by rw [Complex.dist_eq]; change ‖a‖ = 0; rw [h0, norm_zero]
    linarith
  have he0 : e ≠ 0 := by
    intro h0; have : dist E O = 0 := by rw [Complex.dist_eq]; change ‖e‖ = 0; rw [h0, norm_zero]
    linarith
  have hf0 : f ≠ 0 := by
    intro h0; have : dist F O = 0 := by rw [Complex.dist_eq]; change ‖f‖ = 0; rw [h0, norm_zero]
    linarith
  have hae : a - e ≠ 0 := by
    intro h0; apply hAE; simp only [a, e] at h0; exact sub_eq_zero.mp (by linear_combination h0)
  have hca : starRingEnd ℂ a = (R : ℂ) ^ 2 / a := by
    have := conj_sub_on_circle hA; rw [eq_div_iff ha0]; linear_combination this
  have hce : starRingEnd ℂ e = (R : ℂ) ^ 2 / e := by
    have := conj_sub_on_circle hE; rw [eq_div_iff he0]; linear_combination this
  have hcf : starRingEnd ℂ f = (R : ℂ) ^ 2 / f := by
    have := conj_sub_on_circle hF; rw [eq_div_iff hf0]; linear_combination this
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hrewrite : ((A - F) * (E - F)) / ((A - E) * (Complex.I * (F - O))) =
      ((a - f) * (e - f)) / ((a - e) * (Complex.I * f)) := by
    simp only [a, e, f]; ring_nf
  rw [hrewrite, im_eq_zero_iff_conj_eq]
  simp only [map_div₀, map_mul, map_sub, Complex.conj_I, hca, hce, hcf]
  have hea : e - a ≠ 0 := by intro h; apply hae; linear_combination -h
  have h1 : (R : ℂ) ^ 2 / a - (R : ℂ) ^ 2 / f = (R : ℂ) ^ 2 * (f - a) / (a * f) := by
    field_simp [ha0, hf0]
  have h2 : (R : ℂ) ^ 2 / e - (R : ℂ) ^ 2 / f = (R : ℂ) ^ 2 * (f - e) / (e * f) := by
    field_simp [he0, hf0]
  have h3 : (R : ℂ) ^ 2 / a - (R : ℂ) ^ 2 / e = (R : ℂ) ^ 2 * (e - a) / (a * e) := by
    field_simp [ha0, he0]
  rw [h1, h2, h3]
  field_simp [ha0, he0, hf0, hae, hea, hR0, Complex.I_ne_zero]
  ring

public section

/-- Four points lying on a circle of center `O` and positive radius `R` are concyclic. -/
theorem concyclic_of_on_circle {O p₁ p₂ p₃ p₄ : ℂ} {R : ℝ} (hR : 0 < R)
    (h1 : dist p₁ O = R) (h2 : dist p₂ O = R) (h3 : dist p₃ O = R) (h4 : dist p₄ O = R) :
    Concyclic p₁ p₂ p₃ p₄ := by
  unfold Concyclic
  set a₁ := p₁ - O
  set a₂ := p₂ - O
  set a₃ := p₃ - O
  set a₄ := p₄ - O
  have h0 : ∀ p : ℂ, dist p O = R → p - O ≠ 0 := fun p hp h => by
    have : dist p O = 0 := by rw [Complex.dist_eq, h, norm_zero]
    linarith
  have ha₁ : a₁ ≠ 0 := h0 p₁ h1
  have ha₂ : a₂ ≠ 0 := h0 p₂ h2
  have ha₃ : a₃ ≠ 0 := h0 p₃ h3
  have ha₄ : a₄ ≠ 0 := h0 p₄ h4
  have hc₁ : starRingEnd ℂ a₁ = (R : ℂ) ^ 2 / a₁ := by
    rw [eq_div_iff ha₁]; linear_combination conj_sub_on_circle h1
  have hc₂ : starRingEnd ℂ a₂ = (R : ℂ) ^ 2 / a₂ := by
    rw [eq_div_iff ha₂]; linear_combination conj_sub_on_circle h2
  have hc₃ : starRingEnd ℂ a₃ = (R : ℂ) ^ 2 / a₃ := by
    rw [eq_div_iff ha₃]; linear_combination conj_sub_on_circle h3
  have hc₄ : starRingEnd ℂ a₄ = (R : ℂ) ^ 2 / a₄ := by
    rw [eq_div_iff ha₄]; linear_combination conj_sub_on_circle h4
  have heq : (p₁ - p₃) * (p₂ - p₄) * starRingEnd ℂ ((p₁ - p₄) * (p₂ - p₃)) =
      (a₁ - a₃) * (a₂ - a₄) * starRingEnd ℂ ((a₁ - a₄) * (a₂ - a₃)) := by
    simp only [a₁, a₂, a₃, a₄]; ring_nf
  rw [heq, im_eq_zero_iff_conj_eq]
  simp only [map_mul, map_sub, Complex.conj_conj]
  rw [hc₁, hc₂, hc₃, hc₄]
  field_simp [ha₁, ha₂, ha₃, ha₄]
  ring

/-- Conversely, if three distinct points `p₁, p₂, p₃` lie on a circle `(O, R)` (`0 < R`) and
`Concyclic p₁ p₂ p₃ p₄`, then `p₄` also lies on the circle `(O, R)`. -/
theorem on_circle_of_concyclic {O p₁ p₂ p₃ p₄ : ℂ} {R : ℝ} (hR : 0 < R)
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h31 : p₃ ≠ p₁)
    (h1 : dist p₁ O = R) (h2 : dist p₂ O = R) (h3 : dist p₃ O = R)
    (hconc : Concyclic p₁ p₂ p₃ p₄) :
    dist p₄ O = R := by
  set a₁ := p₁ - O
  set a₂ := p₂ - O
  set a₃ := p₃ - O
  set a₄ := p₄ - O
  have h0 : ∀ p : ℂ, dist p O = R → p - O ≠ 0 := fun p hp h => by
    have : dist p O = 0 := by rw [Complex.dist_eq, h, norm_zero]
    linarith
  have ha₁ : a₁ ≠ 0 := h0 p₁ h1
  have ha₂ : a₂ ≠ 0 := h0 p₂ h2
  have ha₃ : a₃ ≠ 0 := h0 p₃ h3
  have hc₁ : starRingEnd ℂ a₁ = (R : ℂ) ^ 2 / a₁ := by
    rw [eq_div_iff ha₁]; linear_combination conj_sub_on_circle h1
  have hc₂ : starRingEnd ℂ a₂ = (R : ℂ) ^ 2 / a₂ := by
    rw [eq_div_iff ha₂]; linear_combination conj_sub_on_circle h2
  have hc₃ : starRingEnd ℂ a₃ = (R : ℂ) ^ 2 / a₃ := by
    rw [eq_div_iff ha₃]; linear_combination conj_sub_on_circle h3
  unfold Concyclic at hconc
  have heq : (p₁ - p₃) * (p₂ - p₄) * starRingEnd ℂ ((p₁ - p₄) * (p₂ - p₃)) =
      (a₁ - a₃) * (a₂ - a₄) * starRingEnd ℂ ((a₁ - a₄) * (a₂ - a₃)) := by
    simp only [a₁, a₂, a₃, a₄]; ring_nf
  rw [heq, im_eq_zero_iff_conj_eq] at hconc
  simp only [map_mul, map_sub, Complex.conj_conj] at hconc
  have hsub : (a₁ - a₃) * (a₂ - a₄) * ((starRingEnd ℂ a₁ - starRingEnd ℂ a₄) *
      (starRingEnd ℂ a₂ - starRingEnd ℂ a₃)) -
      (starRingEnd ℂ a₁ - starRingEnd ℂ a₃) * (starRingEnd ℂ a₂ - starRingEnd ℂ a₄) *
      ((a₁ - a₄) * (a₂ - a₃)) = 0 := sub_eq_zero.mpr hconc.symm
  rw [hc₁, hc₂, hc₃] at hsub
  have hfac : (R : ℂ) ^ 2 * (a₁ - a₃) * (a₃ - a₂) * (a₁ - a₂) *
      (a₄ * starRingEnd ℂ a₄ - (R : ℂ) ^ 2) = 0 := by
    have hmul := congr_arg (fun z => a₁ * a₂ * a₃ * z) hsub
    simp only [mul_zero] at hmul
    rw [← hmul]
    field_simp [ha₁, ha₂, ha₃]
    ring
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have ha12 : a₁ - a₂ ≠ 0 := by
    intro h; apply h12; simp only [a₁, a₂] at h; exact sub_eq_zero.mp (by linear_combination h)
  have ha32 : a₃ - a₂ ≠ 0 := by
    intro h; apply h23; simp only [a₃, a₂] at h; exact (sub_eq_zero.mp (by linear_combination h)).symm
  have ha13 : a₁ - a₃ ≠ 0 := by
    intro h; apply h31; simp only [a₁, a₃] at h; exact (sub_eq_zero.mp (by linear_combination h)).symm
  have hpre : (R : ℂ) ^ 2 * (a₁ - a₃) * (a₃ - a₂) * (a₁ - a₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hR0) ha13) ha32) ha12
  have hnorm : a₄ * starRingEnd ℂ a₄ = (R : ℂ) ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpre)
  rw [Complex.mul_conj] at hnorm
  have hnormR : Complex.normSq a₄ = R ^ 2 := by
    have := congr_arg Complex.re hnorm
    simpa [sq] using this
  have hsq : dist p₄ O ^ 2 = R ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm]
    exact hnormR
  nlinarith [dist_nonneg (x := p₄) (y := O)]

/-- **Miquel's theorem (cross-ratio / algebraic form)**: given `A, B, C : ℂ` and points `D, E, F`
on the lines `BC, CA, AB` respectively (distinct from the corresponding vertices), if `M : ℂ`
(`M ≠ D, E, F`) satisfies `Concyclic A E F M` and `Concyclic B F D M`, then `Concyclic C D E M`. -/
theorem miquel_concyclic {A B C D E F M : ℂ}
    (hD : OnLine B C D) (hE : OnLine C A E) (hF : OnLine A B F)
    (hAE : A ≠ E) (hAF : A ≠ F) (hBF : B ≠ F) (hBD : B ≠ D) (hCD : C ≠ D) (hCE : C ≠ E)
    (hMD : M ≠ D) (hME : M ≠ E) (hMF : M ≠ F)
    (h1 : Concyclic A E F M) (h2 : Concyclic B F D M) :
    Concyclic C D E M := by
  rw [concyclic_iff_ratio_alt hAE hMF.symm] at h1
  rw [concyclic_iff_ratio_alt hBF hMD.symm] at h2
  rw [concyclic_iff_ratio_alt hCD hME.symm]
  have hF_real : ((A - F) / (B - F)).im = 0 := onLine_ratio_im_eq_zero hF hBF.symm
  have hD_real : ((B - D) / (C - D)).im = 0 := onLine_ratio_im_eq_zero hD hCD.symm
  have hE_real : ((C - E) / (A - E)).im = 0 := onLine_ratio_im_eq_zero hE hAE.symm
  have hprod_real : (((A - F) / (B - F)) * ((B - D) / (C - D)) * ((C - E) / (A - E))).im = 0 :=
    mul_im_eq_zero (mul_im_eq_zero hF_real hD_real) hE_real
  set z₁ := ((A - F) * (E - M)) / ((A - E) * (F - M))
  set z₂ := ((B - D) * (F - M)) / ((B - F) * (D - M))
  set z₃ := ((C - E) * (D - M)) / ((C - D) * (E - M))
  have hz₁_ne : z₁ ≠ 0 := by
    simp only [z₁]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hAF) (sub_ne_zero.mpr hME.symm))
      (mul_ne_zero (sub_ne_zero.mpr hAE) (sub_ne_zero.mpr hMF.symm))
  have hz₂_ne : z₂ ≠ 0 := by
    simp only [z₂]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hBD) (sub_ne_zero.mpr hMF.symm))
      (mul_ne_zero (sub_ne_zero.mpr hBF) (sub_ne_zero.mpr hMD.symm))
  have hident : z₃ = (((A - F) / (B - F)) * ((B - D) / (C - D)) * ((C - E) / (A - E))) /
      (z₁ * z₂) := by
    have hAF0 : A - F ≠ 0 := sub_ne_zero.mpr hAF
    have hAE0 : A - E ≠ 0 := sub_ne_zero.mpr hAE
    have hBF0 : B - F ≠ 0 := sub_ne_zero.mpr hBF
    have hBD0 : B - D ≠ 0 := sub_ne_zero.mpr hBD
    have hCD0 : C - D ≠ 0 := sub_ne_zero.mpr hCD
    have hCE0 : C - E ≠ 0 := sub_ne_zero.mpr hCE
    have hMD0 : D - M ≠ 0 := sub_ne_zero.mpr hMD.symm
    have hME0 : E - M ≠ 0 := sub_ne_zero.mpr hME.symm
    have hMF0 : F - M ≠ 0 := sub_ne_zero.mpr hMF.symm
    simp only [z₁, z₂, z₃]
    field_simp [hAF0, hAE0, hBF0, hBD0, hCD0, hCE0, hMD0, hME0, hMF0]
  rw [hident]
  exact div_im_eq_zero hprod_real (mul_im_eq_zero h1 h2)

/-- **Miquel's theorem (existence of the Miquel point)**: given a triangle `A, B, C : ℂ`,
points `D, E, F` on lines `BC, CA, AB` respectively (distinct from `A, B, C` and with
`D ≠ E, E ≠ F, F ≠ D`), and the circumcircles `(O₁, R₁)` of `△AEF`, `(O₂, R₂)` of `△BFD`,
and `(O₃, R₃)` of `△CDE` (`R₁, R₂, R₃ > 0`), there exists a Miquel point `M : ℂ` lying
simultaneously on all three circumcircles. -/
theorem miquel_point_exists {A B C D E F O₁ O₂ O₃ : ℂ} {R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : 0 < R₃)
    (hD : OnLine B C D) (hE : OnLine C A E) (hF : OnLine A B F)
    (hAE : A ≠ E) (hAF : A ≠ F) (hBF : B ≠ F) (hBD : B ≠ D) (hCD : C ≠ D) (hCE : C ≠ E)
    (hDE : D ≠ E)
    (h1A : dist A O₁ = R₁) (h1E : dist E O₁ = R₁) (h1F : dist F O₁ = R₁)
    (h2B : dist B O₂ = R₂) (h2F : dist F O₂ = R₂) (h2D : dist D O₂ = R₂)
    (h3C : dist C O₃ = R₃) (h3D : dist D O₃ = R₃) (h3E : dist E O₃ = R₃) :
    ∃ M : ℂ, dist M O₁ = R₁ ∧ dist M O₂ = R₂ ∧ dist M O₃ = R₃ := by
  let M : ℂ := if O₁ = O₂ then F
    else O₁ + ((O₂ - O₁) / starRingEnd ℂ (O₂ - O₁)) * starRingEnd ℂ (F - O₁)
  have hM1 : dist M O₁ = R₁ := by
    by_cases hO : O₁ = O₂
    · dsimp only [M]; simp only [hO, ↓reduceIte]; exact hO ▸ h1F
    · simp only [M, hO, ↓reduceIte]
      have hne : O₂ - O₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hO)
      rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_conj,
        div_self (norm_ne_zero_iff.mpr hne), one_mul, Complex.norm_conj, ← Complex.dist_eq]
      exact h1F
  have hM2 : dist M O₂ = R₂ := by
    by_cases hO : O₁ = O₂
    · dsimp only [M]; simp only [hO, ↓reduceIte]; exact h2F
    · simp only [M, hO, ↓reduceIte]
      have hne : O₂ - O₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hO)
      have hsub : O₁ + ((O₂ - O₁) / starRingEnd ℂ (O₂ - O₁)) * starRingEnd ℂ (F - O₁) - O₂ =
          ((O₂ - O₁) / starRingEnd ℂ (O₂ - O₁)) * starRingEnd ℂ (F - O₂) := by
        have hconj_ne : starRingEnd ℂ (O₂ - O₁) ≠ 0 := by
          intro hc; apply hne
          simpa using congr_arg (starRingEnd ℂ) hc
        have hF : F - O₂ = (F - O₁) - (O₂ - O₁) := by ring
        rw [hF, map_sub (starRingEnd ℂ) (F - O₁) (O₂ - O₁)]
        field_simp [hconj_ne]
        ring
      rw [Complex.dist_eq, hsub, norm_mul, norm_div, Complex.norm_conj,
        div_self (norm_ne_zero_iff.mpr hne), one_mul, Complex.norm_conj, ← Complex.dist_eq]
      exact h2F
  refine ⟨M, hM1, hM2, ?_⟩
  by_cases hMD : M = D
  · rw [hMD]; exact h3D
  · by_cases hME : M = E
    · rw [hME]; exact h3E
    · by_cases hMF : M = F
      · rw [hMF]
        have hcol : ((F - O₁) / (F - O₂)).im = 0 := by
          have hF1 : F - O₁ ≠ 0 := by
            intro h; have : dist F O₁ = 0 := by rw [Complex.dist_eq, h, norm_zero]
            linarith
          have hF2 : F - O₂ ≠ 0 := by
            intro h; have : dist F O₂ = 0 := by rw [Complex.dist_eq, h, norm_zero]
            linarith
          by_cases hO : O₁ = O₂
          · rw [hO, div_self hF2, Complex.one_im]
          · simp only [M, hO, ↓reduceIte] at hMF
            have hne : O₂ - O₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hO)
            have hconj_ne : starRingEnd ℂ (O₂ - O₁) ≠ 0 := by
              intro hc; apply hne; simpa using congr_arg (starRingEnd ℂ) hc
            have hfixed : (F - O₁) * starRingEnd ℂ (O₂ - O₁) =
                (O₂ - O₁) * starRingEnd ℂ (F - O₁) := by
              have h1 : ((O₂ - O₁) / starRingEnd ℂ (O₂ - O₁)) * starRingEnd ℂ (F - O₁) = F - O₁ :=
                by linear_combination hMF
              rw [div_mul_eq_mul_div, div_eq_iff hconj_ne] at h1
              exact h1.symm
            have hratio : ((F - O₁) / (O₂ - O₁)).im = 0 := by
              rw [div_im_eq_zero_iff hne, im_eq_zero_iff_conj_eq]
              simp only [map_mul, Complex.conj_conj]
              linear_combination hfixed.symm
            have hdecomp : (F - O₂) / (F - O₁) = 1 - (O₂ - O₁) / (F - O₁) := by
              field_simp [hF1]; ring
            have h1 : ((F - O₂) / (F - O₁)).im = 0 := by
              rw [hdecomp]
              have hinv : ((O₂ - O₁) / (F - O₁)).im = 0 := by
                have := div_im_eq_zero (Complex.one_im) hratio
                simpa [one_div, inv_div] using this
              simp [hinv]
            have h2 := div_im_eq_zero Complex.one_im h1
            simpa [one_div, inv_div] using h2
        have ht1 := circle_tangent_ratio_im_eq_zero hR₁ h1A h1E h1F hAE
        have ht2 := circle_tangent_ratio_im_eq_zero hR₂ h2B h2D h2F hBD
        have hF_real : ((A - F) / (B - F)).im = 0 := onLine_ratio_im_eq_zero hF hBF.symm
        have hD_real : ((B - D) / (C - D)).im = 0 := onLine_ratio_im_eq_zero hD hCD.symm
        have hE_real : ((C - E) / (A - E)).im = 0 := onLine_ratio_im_eq_zero hE hAE.symm
        have hconcF : Concyclic C D E F := by
          rw [concyclic_iff_ratio_alt hCD (by intro h; exact hME (hMF.trans h.symm))]
          have hAF0 : A - F ≠ 0 := sub_ne_zero.mpr hAF
          have hAE0 : A - E ≠ 0 := sub_ne_zero.mpr hAE
          have hBF0 : B - F ≠ 0 := sub_ne_zero.mpr hBF
          have hBD0 : B - D ≠ 0 := sub_ne_zero.mpr hBD
          have hCD0 : C - D ≠ 0 := sub_ne_zero.mpr hCD
          have hCE0 : C - E ≠ 0 := sub_ne_zero.mpr hCE
          have hEF0 : E - F ≠ 0 := by intro h; exact hME (hMF.trans (sub_eq_zero.mp h).symm)
          have hDF0 : D - F ≠ 0 := by intro h; exact hMD (hMF.trans (sub_eq_zero.mp h).symm)
          have hF1 : F - O₁ ≠ 0 := by
            intro h; have : dist F O₁ = 0 := by rw [Complex.dist_eq, h, norm_zero]
            linarith
          have hF2 : F - O₂ ≠ 0 := by
            intro h; have : dist F O₂ = 0 := by rw [Complex.dist_eq, h, norm_zero]
            linarith
          have hid : ((C - E) * (D - F)) / ((C - D) * (E - F)) =
              (((C - E) / (A - E)) * ((B - D) / (C - D)) * ((A - F) / (B - F))) *
                (((B - F) * (D - F)) / ((B - D) * (Complex.I * (F - O₂)))) /
                ((((A - F) * (E - F)) / ((A - E) * (Complex.I * (F - O₁)))) *
                  ((F - O₁) / (F - O₂))) := by
            field_simp [hAF0, hAE0, hBF0, hBD0, hCD0, hCE0, hEF0, hDF0, hF1, hF2,
              Complex.I_ne_zero]
          rw [hid]
          exact div_im_eq_zero
            (mul_im_eq_zero (mul_im_eq_zero (mul_im_eq_zero hE_real hD_real) hF_real) ht2)
            (mul_im_eq_zero ht1 hcol)
        exact on_circle_of_concyclic hR₃ hCD hDE hCE.symm h3C h3D h3E hconcF
      · have hconc1 : Concyclic A E F M := concyclic_of_on_circle hR₁ h1A h1E h1F hM1
        have hconc2 : Concyclic B F D M := concyclic_of_on_circle hR₂ h2B h2F h2D hM2
        have hconc3 : Concyclic C D E M :=
          miquel_concyclic hD hE hF hAE hAF hBF hBD hCD hCE hMD hME hMF hconc1 hconc2
        exact on_circle_of_concyclic hR₃ hCD hDE hCE.symm h3C h3D h3E hconc3

end

end Miquel
