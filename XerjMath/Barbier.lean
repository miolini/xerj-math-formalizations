module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barbier's theorem

This file proves Barbier's theorem (`Q1188048` in the Xerj Math observatory / Mathlib 1000+ list)
for smooth closed convex plane curves parameterized by their support function `h : ℝ → ℝ`:

* `Barbier.supportCurve`: the envelope / boundary curve
  `γ(θ) = h(θ) e^{iθ} + h'(θ) i e^{iθ}` in `ℂ`.
* `Barbier.hasDerivAt_supportCurve` and `Barbier.norm_deriv_supportCurve`: the velocity vector
  is `γ'(θ) = (h(θ) + h''(θ)) i e^{iθ}`, with speed `‖γ'(θ)‖ = h(θ) + h''(θ)` when the radius
  of curvature `h + h''` is nonnegative.
* `Barbier.inner_supportCurve` and `Barbier.support_width`: the projection of `γ(θ)` onto the
  outward unit normal `e^{iθ}` is `h(θ)`, and for constant width `w` the distance between
  parallel supporting lines is `inner ℝ (γ(θ) - γ(θ + π)) (e^{iθ}) = w`.
* `Barbier.cauchy_perimeter`: Cauchy's perimeter formula
  `∫ θ in 0..2π, ‖deriv γ θ‖ = ∫ θ in 0..2π, h θ` for any `C²`, `2π`-periodic convex support
  function.
* `Barbier.barbier_theorem`: every smooth plane curve of constant width `w` has perimeter
  `∫ θ in 0..2π, ‖deriv γ θ‖ = π * w`.
-/

open Complex Real MeasureTheory intervalIntegral

namespace Barbier

public section

/-- Envelope / boundary curve `γ : ℝ → ℂ` reconstructed from a support function `h : ℝ → ℝ`:
`γ(θ) = h(θ) e^{iθ} + h'(θ) i e^{iθ}`. -/
noncomputable def supportCurve (h : ℝ → ℝ) (θ : ℝ) : ℂ :=
  (h θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
    ((deriv h θ : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))

end

/-! ### Helper lemmas -/

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {θ : ℝ} (hf : DifferentiableAt ℝ f θ) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) ((deriv f θ : ℝ) : ℂ) θ := by
  exact hf.hasDerivAt.ofReal_comp

private lemma hasDerivAt_exp_I_mul (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := by
    simpa using hasDerivAt_ofReal_comp (f := id) (differentiableAt_id)
  have h2 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using h1.const_mul Complex.I
  simpa [mul_comm] using h2.cexp

private lemma norm_I_mul_exp_I (θ : ℝ) :
    ‖Complex.I * Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma contDiff_two_differentiable {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    Differentiable ℝ h ∧ Differentiable ℝ (deriv h) ∧ Continuous (deriv (deriv h)) := by
  have h1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hd : Differentiable ℝ h := h1.differentiable (by norm_num)
  have hdh : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  have hdd : Differentiable ℝ (deriv h) := hdh.differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv h)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hdh).2.2.continuous
  exact ⟨hd, hdd, hc2⟩

private lemma periodic_deriv {h : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic h T) :
    Function.Periodic (deriv h) T := by
  intro θ
  have hfun : (fun t => h (t + T)) = h := funext hper
  have hcomp : deriv (fun t => h (t + T)) θ = deriv h (θ + T) := by
    simpa using deriv_comp_add_const h T θ
  rw [← hcomp, hfun]

public section

/-- Velocity vector of the support curve `γ(θ) = h(θ) e^{iθ} + h'(θ) i e^{iθ}`:
`γ'(θ) = (h(θ) + h''(θ)) i e^{iθ}`. -/
theorem hasDerivAt_supportCurve {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (θ : ℝ) :
    HasDerivAt (supportCurve h)
      (((h θ + deriv (deriv h) θ : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))))
      θ := by
  obtain ⟨hd, hdd, _⟩ := contDiff_two_differentiable hh
  have he := hasDerivAt_exp_I_mul θ
  have hie : HasDerivAt (fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ)))
      (-Complex.exp (Complex.I * (θ : ℂ))) θ := by
    have h := he.const_mul Complex.I
    convert h using 1
    calc -Complex.exp (Complex.I * (θ : ℂ))
        = (Complex.I * Complex.I) * Complex.exp (Complex.I * (θ : ℂ)) := by
          rw [Complex.I_mul_I]; ring
      _ = Complex.I * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) := by ring
  have hterm1 := (hasDerivAt_ofReal_comp (hd θ)).mul he
  have hterm2 := (hasDerivAt_ofReal_comp (hdd θ)).mul hie
  have hsum := hterm1.add hterm2
  convert hsum using 1
  · ext t; rfl
  · push_cast; ring

/-- Speed (arc-length element) of the support curve: when the radius of curvature
`h(θ) + h''(θ)` is nonnegative, `‖deriv (supportCurve h) θ‖ = h(θ) + h''(θ)`. -/
theorem norm_deriv_supportCurve {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {θ : ℝ}
    (hcurv : 0 ≤ h θ + deriv (deriv h) θ) :
    ‖deriv (supportCurve h) θ‖ = h θ + deriv (deriv h) θ := by
  rw [(hasDerivAt_supportCurve hh θ).deriv, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hcurv, norm_I_mul_exp_I, mul_one]

/-- The inner product of the support curve point `γ(θ)` with the outward unit normal `e^{iθ}`
recovers the support function `h(θ)`. -/
theorem inner_supportCurve (h : ℝ → ℝ) (θ : ℝ) :
    inner ℝ (supportCurve h θ) (Complex.exp (Complex.I * (θ : ℂ))) = h θ := by
  unfold supportCurve
  rw [Complex.inner]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_comm Complex.I]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc _ = h θ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = h θ := by rw [hsc, mul_one]

/-- Support-line width verification: for a constant-width support function
`h(θ) + h(θ + π) = w`, the signed distance between the parallel supporting lines at `γ(θ)` and
`γ(θ + π)` in direction `e^{iθ}` equals `w`. -/
theorem support_width {h : ℝ → ℝ} {w : ℝ}
    (hw : ∀ θ : ℝ, h θ + h (θ + Real.pi) = w) (θ : ℝ) :
    inner ℝ (supportCurve h θ - supportCurve h (θ + Real.pi))
      (Complex.exp (Complex.I * (θ : ℂ))) = w := by
  have hexp : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (θ : ℂ)) := by
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  rw [inner_sub_left, inner_supportCurve]
  have hneg : inner ℝ (supportCurve h (θ + Real.pi)) (Complex.exp (Complex.I * (θ : ℂ))) =
      -h (θ + Real.pi) := by
    have h1 := inner_supportCurve h (θ + Real.pi)
    rw [hexp, inner_neg_right] at h1
    linarith
  rw [hneg]
  linarith [hw θ]

/-- **Cauchy's perimeter formula** for smooth plane convex curves: for any `C²`, `2π`-periodic
support function `h : ℝ → ℝ` with nonnegative radius of curvature `h + h'' ≥ 0`,
`∫ θ in 0..2π, ‖deriv (supportCurve h) θ‖ = ∫ θ in 0..2π, h θ`. -/
theorem cauchy_perimeter {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Function.Periodic h (2 * Real.pi))
    (hcurv : ∀ θ : ℝ, 0 ≤ h θ + deriv (deriv h) θ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (supportCurve h) θ‖ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ := by
  obtain ⟨hd, hdd, hc2⟩ := contDiff_two_differentiable hh
  have hcongr : ∀ θ : ℝ, ‖deriv (supportCurve h) θ‖ = h θ + deriv (deriv h) θ :=
    fun θ => norm_deriv_supportCurve hh (hcurv θ)
  simp_rw [hcongr]
  have hint1 : IntervalIntegrable h volume 0 (2 * Real.pi) :=
    hd.continuous.intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (deriv (deriv h)) volume 0 (2 * Real.pi) :=
    hc2.intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add hint1 hint2]
  have hftc : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv h) θ =
      deriv h (2 * Real.pi) - deriv h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => (hdd θ).hasDerivAt) hint2
  have hper' : deriv h (2 * Real.pi) = deriv h 0 := by
    simpa using periodic_deriv hper 0
  rw [hftc, hper', sub_self, add_zero]

/-- **Barbier's theorem**: every smooth closed convex plane curve of constant width `w`
(parameterized by a `C²`, `2π`-periodic support function `h` with `h(θ) + h(θ + π) = w` and
`h(θ) + h''(θ) ≥ 0`) has perimeter `π * w`. -/
theorem barbier_theorem {h : ℝ → ℝ} {w : ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Function.Periodic h (2 * Real.pi))
    (hcurv : ∀ θ : ℝ, 0 ≤ h θ + deriv (deriv h) θ)
    (hw : ∀ θ : ℝ, h θ + h (θ + Real.pi) = w) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (supportCurve h) θ‖ = Real.pi * w := by
  rw [cauchy_perimeter hh hper hcurv]
  obtain ⟨hd, _, _⟩ := contDiff_two_differentiable hh
  have hcont : Continuous h := hd.continuous
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ =
      (∫ θ in (0 : ℝ)..Real.pi, h θ) + ∫ θ in Real.pi..(2 * Real.pi), h θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 Real.pi)
      (hcont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hshift : ∫ θ in Real.pi..(2 * Real.pi), h θ =
      ∫ θ in (0 : ℝ)..Real.pi, h (θ + Real.pi) := by
    have h := intervalIntegral.integral_comp_add_right h Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, ← two_mul] at h
    exact h.symm
  have hint_shift : IntervalIntegrable (fun θ => h (θ + Real.pi)) volume 0 Real.pi :=
    (hcont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 Real.pi
  rw [hsplit, hshift, ← intervalIntegral.integral_add
    (hcont.intervalIntegrable 0 Real.pi) hint_shift]
  simp_rw [hw]
  simp [intervalIntegral.integral_const, smul_eq_mul]

end

end Barbier
