module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Holditch's Theorem

This file formalizes **Holditch's theorem** for a chord of fixed length `a + b` moving smoothly
around a closed curve in `ℂ`:

* `Holditch.signedAreaOn` / `Holditch.signedArea`: the Green's theorem signed enclosed area
  `(1 / 2) * ∫ t in 0..T, ((c t).re * (deriv c t).im - (c t).im * (deriv c t).re)`.
* `Holditch.holditch_general_on`: for any `C¹` curves `A, B : ℝ → ℂ` and `C¹` angle `θ : ℝ → ℝ`
  with `B t - A t = (a + b) * exp (I * θ t)`, the dividing point
  `P t = (b / (a + b)) • A t + (a / (a + b)) • B t` satisfies
  `signedAreaOn P T = (b / (a + b)) * signedAreaOn A T + (a / (a + b)) * signedAreaOn B T - (1 / 2) * a * b * (θ T - θ 0)`.
* `Holditch.holditch_general`: specialization to `T = 2π` and winding `θ(2π) - θ(0) = 2π`:
  `signedArea P = (b / (a + b)) * signedArea A + (a / (a + b)) * signedArea B - π * a * b`.
* `Holditch.holditch_theorem`: classical **Holditch's theorem** when `signedArea A = signedArea B`:
  `signedArea A - signedArea P = π * a * b`.
* `Holditch.holditch_winding`: general winding number `n : ℤ`:
  `signedArea A - signedArea P = n * π * a * b`.
* `Holditch.chord_distances`: verification that `dist (A t) (B t) = a + b`,
  `dist (A t) (P t) = a`, and `dist (P t) (B t) = b` for `0 ≤ a, 0 ≤ b`.
-/

namespace Holditch

private lemma bilinear_area_identity (A A' B B' : ℂ) (s : ℝ) :
    (1 - s) * (A.re * A'.im - A.im * A'.re) + s * (B.re * B'.im - B.im * B'.re) -
      (((1 - s) • A + s • B).re * ((1 - s) • A' + s • B').im -
        ((1 - s) • A + s • B).im * ((1 - s) • A' + s • B').re) =
      s * (1 - s) * ((B - A).re * (B' - A').im - (B - A).im * (B' - A').re) := by
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma hasDerivAt_chord (L : ℝ) {θ : ℝ → ℝ} {t θ' : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun u => (L : ℂ) * Complex.exp (Complex.I * θ u))
      ((L : ℂ) * (Complex.I * (θ' : ℂ) * Complex.exp (Complex.I * θ t))) t := by
  have h1 : HasDerivAt (fun u => (θ u : ℂ)) (θ' : ℂ) t := hθ.ofReal_comp
  have h2 : HasDerivAt (fun u => Complex.I * (θ u : ℂ)) (Complex.I * (θ' : ℂ)) t := by
    simpa [Pi.mul_def] using (hasDerivAt_const t Complex.I).mul h1
  have h3 : HasDerivAt (fun u => Complex.exp (Complex.I * (θ u : ℂ)))
      (Complex.exp (Complex.I * (θ t : ℂ)) * (Complex.I * (θ' : ℂ))) t := by
    have hexp : HasDerivAt Complex.exp (Complex.exp (Complex.I * (θ t : ℂ)))
        (Complex.I * (θ t : ℂ)) := Complex.hasDerivAt_exp _
    have hcomp := (hexp.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h2
    simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm] using hcomp
  have h4 : HasDerivAt (fun u => (L : ℂ) * Complex.exp (Complex.I * (θ u : ℂ)))
      ((L : ℂ) * (Complex.exp (Complex.I * (θ t : ℂ)) * (Complex.I * (θ' : ℂ)))) t := by
    simpa [Pi.mul_def] using (hasDerivAt_const t (L : ℂ)).mul h3
  convert h4 using 1
  ring

private lemma chord_area_integrand (L θ θ' : ℝ) :
    ((L : ℂ) * Complex.exp (Complex.I * θ)).re *
        ((L : ℂ) * (Complex.I * (θ' : ℂ) * Complex.exp (Complex.I * θ))).im -
      ((L : ℂ) * Complex.exp (Complex.I * θ)).im *
        ((L : ℂ) * (Complex.I * (θ' : ℂ) * Complex.exp (Complex.I * θ))).re =
      L ^ 2 * θ' := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hsc := Real.sin_sq_add_cos_sq θ
  linear_combination L ^ 2 * θ' * hsc

private lemma continuous_area_integrand {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) :
    Continuous (fun t => (c t).re * (deriv c t).im - (c t).im * (deriv c t).re) := by
  have h0 : Continuous c := hc.continuous
  have h1 : Continuous (deriv c) := hc.continuous_deriv le_rfl
  exact ((Complex.continuous_re.comp h0).mul (Complex.continuous_im.comp h1)).sub
    ((Complex.continuous_im.comp h0).mul (Complex.continuous_re.comp h1))

public section

/-- The Green's theorem signed area integral of a curve `c : ℝ → ℂ` over `[0, T]`. -/
noncomputable def signedAreaOn (c : ℝ → ℂ) (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ((c t).re * (deriv c t).im - (c t).im * (deriv c t).re)

/-- The Green's theorem signed enclosed area of a `2π`-periodic curve `c : ℝ → ℂ`. -/
noncomputable def signedArea (c : ℝ → ℂ) : ℝ :=
  signedAreaOn c (2 * Real.pi)

/-- Verification of the chord length `a + b` and dividing distances `a, b` for `P t`. -/
theorem chord_distances {A B : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hchord : ∀ t, B t - A t = ((a + b : ℝ) : ℂ) * Complex.exp (Complex.I * θ t)) (t : ℝ) :
    let P := fun u => (b / (a + b)) • A u + (a / (a + b)) • B u
    dist (A t) (B t) = a + b ∧ dist (A t) (P t) = a ∧ dist (P t) (B t) = b := by
  intro P
  have hnorm_e : ‖Complex.exp (Complex.I * θ t)‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hAB : dist (A t) (B t) = a + b := by
    rw [dist_comm, dist_eq_norm, hchord t, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hab.le, hnorm_e, mul_one]
  have hne : a + b ≠ 0 := ne_of_gt hab
  have hneC : ((a + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  have hPA : P t - A t = (a / (a + b)) • (B t - A t) := by
    simp only [P, Complex.real_smul, Complex.ofReal_div]
    field_simp [hneC]
    push_cast
    ring
  have hBP : B t - P t = (b / (a + b)) • (B t - A t) := by
    simp only [P, Complex.real_smul, Complex.ofReal_div]
    field_simp [hneC]
    push_cast
    ring
  refine ⟨hAB, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm, hPA, norm_smul, Real.norm_of_nonneg (div_nonneg ha hab.le),
      ← dist_eq_norm, dist_comm, hAB, div_mul_cancel₀ _ hne]
  · rw [dist_comm, dist_eq_norm, hBP, norm_smul, Real.norm_of_nonneg (div_nonneg hb hab.le),
      ← dist_eq_norm, dist_comm, hAB, div_mul_cancel₀ _ hne]

/-- **Holditch's identity (general interval `[0, T]` and angle change `θ T - θ 0`)**:
For any `C¹` curves `A, B : ℝ → ℂ` and `C¹` angle `θ : ℝ → ℝ` with
`B t - A t = (a + b) * exp (I * θ t)` (`a + b ≠ 0`), the point
`P t = (b / (a + b)) • A t + (a / (a + b)) • B t` satisfies
`signedAreaOn P T = (b / (a + b)) * signedAreaOn A T + (a / (a + b)) * signedAreaOn B T - (1 / 2) * a * b * (θ T - θ 0)`. -/
theorem holditch_general_on {A B : ℝ → ℂ} {θ : ℝ → ℝ} {a b T : ℝ}
    (hab : a + b ≠ 0)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hθ : ContDiff ℝ 1 θ)
    (hchord : ∀ t, B t - A t = ((a + b : ℝ) : ℂ) * Complex.exp (Complex.I * θ t)) :
    let P := fun t => (b / (a + b)) • A t + (a / (a + b)) • B t
    signedAreaOn P T =
      (b / (a + b)) * signedAreaOn A T + (a / (a + b)) * signedAreaOn B T -
        (1 / 2 : ℝ) * a * b * (θ T - θ 0) := by
  set s : ℝ := a / (a + b)
  have h1s : 1 - s = b / (a + b) := by
    simp only [s]; field_simp [hab]; ring
  set P : ℝ → ℂ := fun t => (b / (a + b)) • A t + (a / (a + b)) • B t
  have hP_eq : ∀ t, P t = (1 - s) • A t + s • B t := fun t => by simp [P, h1s, s]
  have hP_cd : ContDiff ℝ 1 P :=
    (hA.const_smul (b / (a + b))).add (hB.const_smul (a / (a + b)))
  have hderiv_P : ∀ t, deriv P t = (1 - s) • deriv A t + s • deriv B t := by
    intro t
    have hdA : HasDerivAt A (deriv A t) t :=
      (hA.differentiable one_ne_zero t).hasDerivAt
    have hdB : HasDerivAt B (deriv B t) t :=
      (hB.differentiable one_ne_zero t).hasDerivAt
    have hdP : HasDerivAt P ((1 - s) • deriv A t + s • deriv B t) t := by
      have hfun : P = fun u => (1 - s) • A u + s • B u := funext hP_eq
      rw [hfun]
      exact (hdA.const_smul (1 - s)).add (hdB.const_smul s)
    exact hdP.deriv
  have hderiv_diff : ∀ t, deriv B t - deriv A t =
      ((a + b : ℝ) : ℂ) * (Complex.I * ((deriv θ t : ℝ) : ℂ) * Complex.exp (Complex.I * θ t)) := by
    intro t
    have hdA : HasDerivAt A (deriv A t) t :=
      (hA.differentiable one_ne_zero t).hasDerivAt
    have hdB : HasDerivAt B (deriv B t) t :=
      (hB.differentiable one_ne_zero t).hasDerivAt
    have hdθ : HasDerivAt θ (deriv θ t) t :=
      (hθ.differentiable one_ne_zero t).hasDerivAt
    have hsub1 : HasDerivAt (fun u => B u - A u) (deriv B t - deriv A t) t := hdB.sub hdA
    have hsub2 : HasDerivAt (fun u => B u - A u)
        (((a + b : ℝ) : ℂ) * (Complex.I * ((deriv θ t : ℝ) : ℂ) * Complex.exp (Complex.I * θ t))) t := by
      have hfun : (fun u => B u - A u) = fun u => ((a + b : ℝ) : ℂ) * Complex.exp (Complex.I * θ u) :=
        funext hchord
      rw [hfun]
      exact hasDerivAt_chord (a + b) hdθ
    exact hsub1.unique hsub2
  have hpt : ∀ t,
      (1 - s) * ((A t).re * (deriv A t).im - (A t).im * (deriv A t).re) +
        s * ((B t).re * (deriv B t).im - (B t).im * (deriv B t).re) -
        ((P t).re * (deriv P t).im - (P t).im * (deriv P t).re) =
        a * b * deriv θ t := by
    intro t
    rw [hP_eq t, hderiv_P t, bilinear_area_identity, hchord t, hderiv_diff t, chord_area_integrand]
    have hcoeff : s * (1 - s) * (a + b) ^ 2 = a * b := by
      rw [h1s]; simp only [s]; field_simp [hab]
    linear_combination deriv θ t * hcoeff
  have hintA : IntervalIntegrable
      (fun t => (A t).re * (deriv A t).im - (A t).im * (deriv A t).re) MeasureTheory.volume 0 T :=
    (continuous_area_integrand hA).intervalIntegrable 0 T
  have hintB : IntervalIntegrable
      (fun t => (B t).re * (deriv B t).im - (B t).im * (deriv B t).re) MeasureTheory.volume 0 T :=
    (continuous_area_integrand hB).intervalIntegrable 0 T
  have hintP : IntervalIntegrable
      (fun t => (P t).re * (deriv P t).im - (P t).im * (deriv P t).re) MeasureTheory.volume 0 T :=
    (continuous_area_integrand hP_cd).intervalIntegrable 0 T
  have hintθ : IntervalIntegrable (fun t => deriv θ t) MeasureTheory.volume 0 T :=
    (hθ.continuous_deriv le_rfl).intervalIntegrable 0 T
  have hftc : ∫ t in (0 : ℝ)..T, deriv θ t = θ T - θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hθ.differentiable one_ne_zero t).hasDerivAt) hintθ
  have hint_eq :
      (1 - s) * (∫ t in (0 : ℝ)..T, ((A t).re * (deriv A t).im - (A t).im * (deriv A t).re)) +
        s * (∫ t in (0 : ℝ)..T, ((B t).re * (deriv B t).im - (B t).im * (deriv B t).re)) -
        (∫ t in (0 : ℝ)..T, ((P t).re * (deriv P t).im - (P t).im * (deriv P t).re)) =
        a * b * (θ T - θ 0) := by
    rw [← intervalIntegral.integral_const_mul (1 - s),
      ← intervalIntegral.integral_const_mul s,
      ← intervalIntegral.integral_add (hintA.const_mul (1 - s)) (hintB.const_mul s),
      ← intervalIntegral.integral_sub ((hintA.const_mul (1 - s)).add (hintB.const_mul s)) hintP]
    calc
      ∫ t in (0 : ℝ)..T,
          ((1 - s) * ((A t).re * (deriv A t).im - (A t).im * (deriv A t).re) +
            s * ((B t).re * (deriv B t).im - (B t).im * (deriv B t).re) -
            ((P t).re * (deriv P t).im - (P t).im * (deriv P t).re))
        = ∫ t in (0 : ℝ)..T, a * b * deriv θ t :=
            intervalIntegral.integral_congr fun t _ => hpt t
      _ = a * b * ∫ t in (0 : ℝ)..T, deriv θ t := intervalIntegral.integral_const_mul _ _
      _ = a * b * (θ T - θ 0) := by rw [hftc]
  dsimp only [signedAreaOn]
  rw [← h1s]
  linarith

/-- **Holditch's identity (general curves, single full rotation `θ(2π) - θ(0) = 2π`)**:
`signedArea P = (b / (a + b)) * signedArea A + (a / (a + b)) * signedArea B - π * a * b`. -/
theorem holditch_general {A B : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ}
    (hab : a + b ≠ 0)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hθ : ContDiff ℝ 1 θ)
    (hchord : ∀ t, B t - A t = ((a + b : ℝ) : ℂ) * Complex.exp (Complex.I * θ t))
    (hwind : θ (2 * Real.pi) - θ 0 = 2 * Real.pi) :
    let P := fun t => (b / (a + b)) • A t + (a / (a + b)) • B t
    signedArea P =
      (b / (a + b)) * signedArea A + (a / (a + b)) * signedArea B - Real.pi * a * b := by
  have h := holditch_general_on (T := 2 * Real.pi) hab hA hB hθ hchord
  dsimp only [signedArea]
  rw [hwind] at h
  linarith

/-- **Holditch's theorem**:
If both endpoints `A` and `B` of a chord of fixed length `a + b` trace a closed curve with equal
signed enclosed area (`signedArea A = signedArea B`) while the chord makes one full rotation
(`θ(2π) - θ(0) = 2π`), then the area between the outer curve and the locus `P` of the dividing
point equals `π * a * b`, independent of the shape of the curve. -/
theorem holditch_theorem {A B : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ}
    (hab : a + b ≠ 0)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hθ : ContDiff ℝ 1 θ)
    (hchord : ∀ t, B t - A t = ((a + b : ℝ) : ℂ) * Complex.exp (Complex.I * θ t))
    (hwind : θ (2 * Real.pi) - θ 0 = 2 * Real.pi)
    (harea : signedArea A = signedArea B) :
    let P := fun t => (b / (a + b)) • A t + (a / (a + b)) • B t
    signedArea A - signedArea P = Real.pi * a * b := by
  have h := holditch_general hab hA hB hθ hchord hwind
  rw [← harea] at h
  have hsum : b / (a + b) + a / (a + b) = 1 := by field_simp [hab]; ring
  have h1 : (b / (a + b)) * signedArea A + (a / (a + b)) * signedArea A = signedArea A := by
    calc
      (b / (a + b)) * signedArea A + (a / (a + b)) * signedArea A
        = (b / (a + b) + a / (a + b)) * signedArea A := by ring
      _ = signedArea A := by rw [hsum, one_mul]
  linarith

/-- **Holditch's theorem (arbitrary integer winding number `n`)**:
When `θ(2π) - θ(0) = 2π * n` and `signedArea A = signedArea B`,
`signedArea A - signedArea P = n * π * a * b`. -/
theorem holditch_winding {A B : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ} {n : ℤ}
    (hab : a + b ≠ 0)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hθ : ContDiff ℝ 1 θ)
    (hchord : ∀ t, B t - A t = ((a + b : ℝ) : ℂ) * Complex.exp (Complex.I * θ t))
    (hwind : θ (2 * Real.pi) - θ 0 = 2 * Real.pi * n)
    (harea : signedArea A = signedArea B) :
    let P := fun t => (b / (a + b)) • A t + (a / (a + b)) • B t
    signedArea A - signedArea P = (n : ℝ) * Real.pi * a * b := by
  have h := holditch_general_on (T := 2 * Real.pi) hab hA hB hθ hchord
  dsimp only [signedArea] at harea ⊢
  rw [← harea, hwind] at h
  have hsum : b / (a + b) + a / (a + b) = 1 := by field_simp [hab]; ring
  have h1 : (b / (a + b)) * signedAreaOn A (2 * Real.pi) +
      (a / (a + b)) * signedAreaOn A (2 * Real.pi) = signedAreaOn A (2 * Real.pi) := by
    calc
      _ = (b / (a + b) + a / (a + b)) * signedAreaOn A (2 * Real.pi) := by ring
      _ = signedAreaOn A (2 * Real.pi) := by rw [hsum, one_mul]
  linarith

end

end Holditch
