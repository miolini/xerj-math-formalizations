module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Paley-Wiener Theorem

This file formalizes the Paley-Wiener theorem on `ℝ`:
1. **Forward direction**: for `f : ℝ → ℂ` supported in `[-R, R]` (`0 ≤ R`) and integrable on
   `[-R, R]`, the Fourier-Laplace transform
   `fourierLaplace f R z = ∫ t in (-R)..R, f t * Complex.exp (-I * z * t)`
   is an entire function (`Differentiable ℂ`) of exponential type `≤ R`:
   `‖fourierLaplace f R z‖ ≤ (∫ t in (-R)..R, ‖f t‖) * Real.exp (R * |z.im|)`.
2. **Paley-Wiener-Schwartz rapid decay**: if `f` is `C^N` with `iteratedDeriv k f (±R) = 0` for
   all `k < N`, then `‖fourierLaplace f R z‖ ≤ C * (1 + ‖z‖) ^ (-(N : ℤ)) * Real.exp (R * |z.im|)`.
3. **Converse direction**: if `F : ℂ → ℂ` is entire, of exponential type `≤ R`, and satisfies the
   decay bound `‖F z‖ ≤ C * (1 + ‖z‖) ^ (-2 : ℤ) * Real.exp (R * |z.im|)`, then by shifting
   the horizontal contour of integration via Cauchy's integral theorem, the inverse Fourier
   transform `invFourierLaplace F t = (2 * π)⁻¹ * ∫ x : ℝ, F x * Complex.exp (I * t * x)`
   vanishes for all `t ∉ [-R, R]`.

## Main declarations

* `PaleyWiener.fourierLaplace`: `∫ t in (-R)..R, f t * Complex.exp (-I * z * t)`.
* `PaleyWiener.differentiable_fourierLaplace`: entirety of `fourierLaplace f R`.
* `PaleyWiener.norm_fourierLaplace_le`: exponential type `≤ R` bound.
* `PaleyWiener.norm_fourierLaplace_rapid_decay`: Paley-Wiener-Schwartz rapid decay bound.
* `PaleyWiener.invFourierLaplace`: `(2 * π)⁻¹ * ∫ x : ℝ, F x * Complex.exp (I * t * x)`.
* `PaleyWiener.paley_wiener_converse`: `Function.support (invFourierLaplace F) ⊆ Set.Icc (-R) R`.
-/

open Complex MeasureTheory Filter Topology

namespace PaleyWiener

public section

/-- The Fourier-Laplace transform of `f : ℝ → ℂ` on `[-R, R]`. -/
noncomputable def fourierLaplace (f : ℝ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (-R)..R, f t * Complex.exp (-I * z * (t : ℂ))

/-- The inverse Fourier transform `(2π)⁻¹ ∫_{ℝ} F(x) exp(i t x) dx`. -/
noncomputable def invFourierLaplace (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ x : ℝ, F (x : ℂ) * Complex.exp (I * (t : ℂ) * (x : ℂ))

private lemma norm_cexp_neg_I_mul_le {R : ℝ} (hR : 0 ≤ R) {z : ℂ} {t : ℝ}
    (ht : t ∈ Set.uIcc (-R) R) :
    ‖Complex.exp (-I * z * (t : ℂ))‖ ≤ Real.exp (R * |z.im|) := by
  rw [Complex.norm_exp]
  have hre : (-I * z * (t : ℂ)).re = z.im * t := by
    simp [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  rw [hre, Real.exp_le_exp]
  have habs : |t| ≤ R := by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact abs_le.mpr ht
  calc
    z.im * t ≤ |z.im * t| := le_abs_self _
    _ = |z.im| * |t| := abs_mul _ _
    _ ≤ |z.im| * R := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = R * |z.im| := mul_comm _ _

/-- **Exponential type bound**: for `0 ≤ R` and `f` interval-integrable on `[-R, R]`,
`‖fourierLaplace f R z‖ ≤ (∫ t in (-R)..R, ‖f t‖) * Real.exp (R * |z.im|)`. -/
theorem norm_fourierLaplace_le {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntervalIntegrable f volume (-R) R) (z : ℂ) :
    ‖fourierLaplace f R z‖ ≤ (∫ t in (-R)..R, ‖f t‖) * Real.exp (R * |z.im|) := by
  unfold fourierLaplace
  have h_le : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-R) R →
      ‖f t * Complex.exp (-I * z * (t : ℂ))‖ ≤ ‖f t‖ * Real.exp (R * |z.im|) := by
    refine Eventually.of_forall fun t ht => ?_
    rw [norm_mul]
    have ht_icc : t ∈ Set.uIcc (-R) R := by
      rw [Set.uIcc_of_le (by linarith)]
      exact Set.Ioc_subset_Icc_self ht
    exact mul_le_mul_of_nonneg_left
      (norm_cexp_neg_I_mul_le hR ht_icc) (norm_nonneg _)
  have h_int_norm : IntervalIntegrable (fun t => ‖f t‖ * Real.exp (R * |z.im|)) volume (-R) R :=
    hf.norm.mul_const _
  have h_bound := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -R ≤ R) h_le h_int_norm
  simpa [intervalIntegral.integral_mul_const] using h_bound

/-- **Entirety of the Fourier-Laplace transform**: for `0 ≤ R` and `f` interval-integrable on
`[-R, R]`, `fourierLaplace f R` is complex differentiable on `ℂ`. -/
theorem differentiable_fourierLaplace {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntervalIntegrable f volume (-R) R) :
    Differentiable ℂ (fourierLaplace f R) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => f t * Complex.exp (-I * z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => f t * (-I * (t : ℂ) * Complex.exp (-I * z * (t : ℂ)))
  let s : Set ℂ := Metric.ball z₀ 1
  let bound : ℝ → ℝ := fun t => ‖f t‖ * (R * Real.exp (R * (|z₀.im| + 1)))
  have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  have h_cont_exp : ∀ z : ℂ, Continuous (fun t : ℝ => Complex.exp (-I * z * (t : ℂ))) :=
    fun z => by fun_prop
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc (-R) R)) :=
    Eventually.of_forall fun z =>
      (hf.mul_continuousOn (h_cont_exp z).continuousOn).1.aestronglyMeasurable.mono_set
        (Set.uIoc_of_le (by linarith)).subset
  have hF_int : IntervalIntegrable (F z₀) volume (-R) R :=
    hf.mul_continuousOn (h_cont_exp z₀).continuousOn
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc (-R) R)) :=
    (hf.mul_continuousOn
      ((continuous_const.mul Complex.continuous_ofReal).mul (h_cont_exp z₀)).continuousOn).1.aestronglyMeasurable.mono_set
        (Set.uIoc_of_le (by linarith)).subset
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-R) R → ∀ z ∈ s, ‖F' z t‖ ≤ bound t := by
    refine Eventually.of_forall fun t ht z hz => ?_
    have ht_icc : t ∈ Set.uIcc (-R) R := Set.uIoc_subset_uIcc ht
    have ht_abs : |t| ≤ R := by
      rw [Set.uIcc_of_le (by linarith)] at ht_icc
      exact abs_le.mpr ht_icc
    have hz_im : |z.im| ≤ |z₀.im| + 1 := by
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have h_im := (Complex.abs_im_le_norm (z - z₀)).trans hz.le
      rw [sub_im] at h_im
      linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
    have hexp : ‖Complex.exp (-I * z * (t : ℂ))‖ ≤ Real.exp (R * (|z₀.im| + 1)) :=
      le_trans (norm_cexp_neg_I_mul_le hR ht_icc)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_im hR))
    simp only [F', bound, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ht_abs hexp (norm_nonneg _) hR) (norm_nonneg _)
  have h_bound_int : IntervalIntegrable bound volume (-R) R := hf.norm.mul_const _
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-R) R → ∀ z ∈ s,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    refine Eventually.of_forall fun t _ z _ => ?_
    have h_lin : HasDerivAt (fun w : ℂ => -I * w * (t : ℂ)) (-I * (t : ℂ)) z := by
      have h1 : HasDerivAt (fun w : ℂ => (-I * (t : ℂ)) * w) (-I * (t : ℂ) * 1) z :=
        (hasDerivAt_id z).const_mul _
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    have h_exp := (Complex.hasDerivAt_exp (-I * z * (t : ℂ))).comp z h_lin
    have h_mul := h_exp.const_mul (f t)
    simpa [F, F', mul_assoc, mul_comm, mul_left_comm] using h_mul
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2.differentiableAt

/-- Integration by parts for `fourierLaplace` when `f` is `C^1` and vanishes at `±R`. -/
lemma fourierLaplace_ibp {f : ℝ → ℂ} {R : ℝ} (_hR : 0 ≤ R)
    (hf : ContDiff ℝ 1 f) (hf_neg : f (-R) = 0) (hf_pos : f R = 0) (z : ℂ) :
    (I * z) * fourierLaplace f R z = fourierLaplace (deriv f) R z := by
  let g : ℝ → ℂ := fun t => Complex.exp (-I * z * (t : ℂ))
  have hf_deriv : ∀ t ∈ Set.uIcc (-R) R, HasDerivAt f (deriv f t) t := fun t _ =>
    (hf.differentiable one_ne_zero t).hasDerivAt
  have hg_deriv : ∀ t ∈ Set.uIcc (-R) R, HasDerivAt g (-I * z * g t) t := fun t _ => by
    have h_lin : HasDerivAt (fun s : ℝ => (-I * z) * (s : ℂ)) (-I * z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I * z)
    have h_exp := (Complex.hasDerivAt_exp (-I * z * (t : ℂ))).scomp t h_lin
    simpa [g, Function.comp_def, mul_comm] using h_exp
  have hf'_int : IntervalIntegrable (deriv f) volume (-R) R :=
    (hf.continuous_deriv le_rfl).intervalIntegrable (-R) R
  have hg'_int : IntervalIntegrable (fun t => -I * z * g t) volume (-R) R := by
    have hc : Continuous (fun t : ℝ => -I * z * g t) := by fun_prop
    exact hc.intervalIntegrable (-R) R
  have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_deriv hg_deriv hf'_int hg'_int
  have h_bd : f R * g R - f (-R) * g (-R) = 0 := by simp [hf_pos, hf_neg]
  rw [h_bd] at h_ibp
  have h_lhs : (∫ t in (-R)..R, f t * (-I * z * g t)) = -(I * z) * fourierLaplace f R z := by
    have h_eq : (fun t => f t * (-I * z * g t)) = fun t => -(I * z) * (f t * g t) := by
      ext t; ring
    rw [h_eq, intervalIntegral.integral_const_mul]
    rfl
  rw [h_lhs] at h_ibp
  have h_rhs : (∫ t in (-R)..R, deriv f t * g t) = fourierLaplace (deriv f) R z := rfl
  rw [h_rhs] at h_ibp
  linear_combination -h_ibp

/-- Iterated integration by parts for `fourierLaplace` when `f` is `C^N` and `iteratedDeriv k f (±R) = 0`
for all `k < N`. -/
lemma fourierLaplace_iterated_ibp {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R) (N : ℕ)
    (hf : ContDiff ℝ N f)
    (h_vanish : ∀ k < N, iteratedDeriv k f (-R) = 0 ∧ iteratedDeriv k f R = 0) (z : ℂ) :
    (I * z) ^ N * fourierLaplace f R z = fourierLaplace (iteratedDeriv N f) R z := by
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 N)
    have hf_van0 := h_vanish 0 (Nat.zero_lt_succ N)
    simp only [iteratedDeriv_zero] at hf_van0
    have h_step := fourierLaplace_ibp hR hf1 hf_van0.1 hf_van0.2 z
    have h_deriv_cd : ContDiff ℝ N (deriv f) := by
      have hf' : ContDiff ℝ ((N + 1 : ℕ) : ℕ∞) f := hf
      simpa using hf'.iterate_deriv' N 1
    have h_van_deriv : ∀ k < N, iteratedDeriv k (deriv f) (-R) = 0 ∧ iteratedDeriv k (deriv f) R = 0 := by
      intro k hk
      simpa [iteratedDeriv_succ'] using h_vanish (k + 1) (Nat.succ_lt_succ hk)
    have h_ih := ih h_deriv_cd h_van_deriv
    rw [← h_step] at h_ih
    rw [pow_succ, mul_assoc]
    simpa [iteratedDeriv_succ'] using h_ih

/-- **Paley-Wiener-Schwartz rapid decay bound**: if `f : ℝ → ℂ` is `C^N` and `iteratedDeriv k f (±R) = 0`
for `k < N` (`0 ≤ R`), then there exists `C ≥ 0` such that
`‖fourierLaplace f R z‖ ≤ C * (1 + ‖z‖) ^ (-(N : ℤ)) * Real.exp (R * |z.im|)` for all `z : ℂ`. -/
theorem norm_fourierLaplace_rapid_decay {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R) (N : ℕ)
    (hf : ContDiff ℝ N f)
    (h_vanish : ∀ k < N, iteratedDeriv k f (-R) = 0 ∧ iteratedDeriv k f R = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      ‖fourierLaplace f R z‖ ≤ C * (1 + ‖z‖) ^ (-(N : ℤ)) * Real.exp (R * |z.im|) := by
  let C₀ : ℝ := ∫ t in (-R)..R, ‖f t‖
  let C_N : ℝ := ∫ t in (-R)..R, ‖iteratedDeriv N f t‖
  have hC₀_nonneg : 0 ≤ C₀ :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => norm_nonneg _
  have hC_N_nonneg : 0 ≤ C_N :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => norm_nonneg _
  refine ⟨2 ^ N * (C₀ + C_N), by positivity, fun z => ?_⟩
  have hf_int : IntervalIntegrable f volume (-R) R :=
    hf.continuous.intervalIntegrable (-R) R
  have hfN_int : IntervalIntegrable (iteratedDeriv N f) volume (-R) R :=
    (hf.continuous_iteratedDeriv N le_rfl).intervalIntegrable (-R) R
  have h0 := norm_fourierLaplace_le hR hf_int z
  have hN_eq := fourierLaplace_iterated_ibp hR N hf h_vanish z
  have hN : ‖z‖ ^ N * ‖fourierLaplace f R z‖ ≤ C_N * Real.exp (R * |z.im|) := by
    have h_norm := congrArg norm hN_eq
    rw [norm_mul, norm_pow, norm_mul, norm_I, one_mul] at h_norm
    rw [h_norm]
    exact norm_fourierLaplace_le hR hfN_int z
  have h_sum_bound : (1 + ‖z‖ ^ N) * ‖fourierLaplace f R z‖ ≤
      (C₀ + C_N) * Real.exp (R * |z.im|) := by
    linarith
  have h_pow_le : (1 + ‖z‖) ^ N ≤ 2 ^ N * (1 + ‖z‖ ^ N) := by
    have h_max : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
      linarith [le_max_left (1 : ℝ) ‖z‖, le_max_right (1 : ℝ) ‖z‖]
    calc
      (1 + ‖z‖) ^ N ≤ (2 * max 1 ‖z‖) ^ N :=
        pow_le_pow_left₀ (by positivity) h_max N
      _ = 2 ^ N * (max 1 ‖z‖) ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + ‖z‖ ^ N) := by
            gcongr
            rcases le_total 1 ‖z‖ with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg z) N]
  have h_pos_1z : 0 < 1 + ‖z‖ := by positivity
  have h_pow_pos : 0 < (1 + ‖z‖) ^ N := pow_pos h_pos_1z N
  rw [zpow_neg, zpow_natCast, mul_assoc, mul_comm ((1 + ‖z‖) ^ N)⁻¹, ← mul_assoc, ← div_eq_mul_inv]
  rw [le_div_iff₀ h_pow_pos]
  calc
    ‖fourierLaplace f R z‖ * (1 + ‖z‖) ^ N
        ≤ ‖fourierLaplace f R z‖ * (2 ^ N * (1 + ‖z‖ ^ N)) :=
          mul_le_mul_of_nonneg_left h_pow_le (norm_nonneg _)
    _ = 2 ^ N * ((1 + ‖z‖ ^ N) * ‖fourierLaplace f R z‖) := by ring
    _ ≤ 2 ^ N * ((C₀ + C_N) * Real.exp (R * |z.im|)) := by gcongr
    _ = 2 ^ N * (C₀ + C_N) * Real.exp (R * |z.im|) := by ring

private lemma integrable_one_add_abs_neg_two :
    Integrable (fun x : ℝ => (1 + |x|) ^ (-2 : ℤ)) volume := by
  have h_eq : (fun x : ℝ => (1 + |x|) ^ (-2 : ℤ)) = fun x : ℝ => ((1 + |x|) ^ 2)⁻¹ := by
    ext x
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
  rw [h_eq]
  have h_meas : AEStronglyMeasurable (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹) volume :=
    (Continuous.inv₀ ((continuous_const.add continuous_abs).pow 2)
      (fun x : ℝ => by dsimp; positivity)).aestronglyMeasurable
  refine Integrable.mono' integrable_inv_one_add_sq h_meas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine inv_anti₀ (by positivity) ?_
  have : 0 ≤ 2 * |x| := by positivity
  nlinarith [sq_abs x]

/-- **Converse Paley-Wiener theorem**: if `F : ℂ → ℂ` is entire (`Differentiable ℂ F`),
of exponential type `≤ R` (`0 ≤ R`), and satisfies the decay bound
`‖F z‖ ≤ C * (1 + ‖z‖) ^ (-2 : ℤ) * Real.exp (R * |z.im|)`, then for every `t : ℝ` with `R < |t|`,
the inverse Fourier transform `invFourierLaplace F t` vanishes (so `Function.support (invFourierLaplace F) ⊆ Set.Icc (-R) R`). -/
theorem paley_wiener_converse {F : ℂ → ℂ} (hF : Differentiable ℂ F) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (h_bound : ∀ z : ℂ, ‖F z‖ ≤ C * (1 + ‖z‖) ^ (-2 : ℤ) * Real.exp (R * |z.im|)) :
    Function.support (invFourierLaplace F) ⊆ Set.Icc (-R) R := by
  intro t ht
  by_contra ht_not
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht_not
  have h_re_bound : ∀ z : ℂ, ‖F z‖ ≤ C * (1 + |z.re|) ^ (-2 : ℤ) * Real.exp (R * |z.im|) := by
    intro z
    refine le_trans (h_bound z) ?_
    have h1 : 1 + |z.re| ≤ 1 + ‖z‖ := add_le_add_right (Complex.abs_re_le_norm z) 1
    have h2 : (1 + ‖z‖) ^ (-2 : ℤ) ≤ (1 + |z.re|) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2)
    gcongr
  let g : ℂ → ℂ := fun z => F z * Complex.exp (I * (t : ℂ) * z)
  have hg_diff : Differentiable ℂ g :=
    hF.mul (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id))
  have hg_shift : ∀ η : ℝ,
      (∫ x : ℝ, g (x : ℂ)) = ∫ x : ℝ, g ((x : ℂ) + (η : ℂ) * I) := by
    intro η
    have h_int_line : ∀ y : ℝ, Integrable (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume := by
      intro y
      have h_dom : Integrable (fun x : ℝ => C * Real.exp (R * |y| - t * y) * (1 + |x|) ^ (-2 : ℤ)) volume :=
        integrable_one_add_abs_neg_two.const_mul _
      refine Integrable.mono' h_dom (hg_diff.continuous.comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have h_re : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
      have h_im : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
      have h_exp_norm : ‖Complex.exp (I * (t : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ = Real.exp (-t * y) := by
        rw [Complex.norm_exp]
        have h_re_exp : (I * (t : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re = -t * y := by
          simp [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
        rw [h_re_exp]
      rw [norm_mul, h_exp_norm]
      have hFb := h_re_bound ((x : ℂ) + (y : ℂ) * I)
      rw [h_re, h_im] at hFb
      calc
        ‖F ((x : ℂ) + (y : ℂ) * I)‖ * Real.exp (-t * y)
            ≤ (C * (1 + |x|) ^ (-2 : ℤ) * Real.exp (R * |y|)) * Real.exp (-t * y) := by gcongr
        _ = C * Real.exp (R * |y| - t * y) * (1 + |x|) ^ (-2 : ℤ) := by
            rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul]; ring
    have h_rect : ∀ M : ℝ, 0 ≤ M →
        (∫ x in (-M)..M, g (x : ℂ)) - (∫ x in (-M)..M, g ((x : ℂ) + (η : ℂ) * I)) =
          I • (∫ y in (0 : ℝ)..η, g ((-M : ℂ) + (y : ℂ) * I)) -
          I • (∫ y in (0 : ℝ)..η, g ((M : ℂ) + (y : ℂ) * I)) := by
      intro M _
      have h_cauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (-M) (M + η * I)
        (hg_diff.differentiableOn.mono (Set.subset_univ _))
      simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, add_re, mul_re, I_re, mul_zero,
        I_im, ofReal_im, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add] at h_cauchy
      have h0 : ∀ x : ℝ, (x : ℂ) + (0 : ℝ) * I = (x : ℂ) := fun x => by simp
      simp only [ofReal_zero, zero_mul, add_zero, ofReal_neg] at h_cauchy
      linear_combination h_cauchy
    have h_vert_tend : ∀ s : ℝ, s ≠ 0 →
        Tendsto (fun M : ℝ => ∫ y in (0 : ℝ)..η, g ((s * M : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      intro s hs
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K : ℝ := |η| * (C * Real.exp (R * |η| + |t| * |η|))
      have hK_nonneg : 0 ≤ K := by positivity
      have htend0 : Tendsto (fun M : ℝ => K * (1 + |s * M|) ^ (-2 : ℤ)) atTop (𝓝 0) := by
        have h_inv : Tendsto (fun M : ℝ => (1 + |s * M|)⁻¹) atTop (𝓝 0) := by
          refine tendsto_inv_atTop_zero.comp ?_
          rw [tendsto_atTop_atTop]
          intro b
          refine ⟨max 0 ((b - 1) / |s|), fun M hM => ?_⟩
          have hs_pos : 0 < |s| := abs_pos.mpr hs
          have h1 : (b - 1) / |s| ≤ M := le_trans (le_max_right _ _) hM
          have h2 : b - 1 ≤ |s| * M := (div_le_iff₀' hs_pos).mp h1
          have hM0 : 0 ≤ M := le_trans (le_max_left _ _) hM
          rw [abs_mul, abs_of_nonneg hM0]
          linarith
        have h_sq : Tendsto (fun M : ℝ => (1 + |s * M|) ^ (-2 : ℤ)) atTop (𝓝 0) := by
          have h2 : Tendsto (fun M : ℝ => ((1 + |s * M|)⁻¹) ^ 2) atTop (𝓝 (0 ^ 2)) := h_inv.pow 2
          rw [zero_pow two_ne_zero] at h2
          refine h2.congr (fun M => ?_)
          rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, inv_pow]
        simpa using h_sq.const_mul K
      rw [Metric.tendsto_atTop] at htend0
      obtain ⟨M₀, hM₀⟩ := htend0 ε hε
      refine ⟨max M₀ 0, fun M hM => ?_⟩
      have hM_nonneg : 0 ≤ M := le_trans (le_max_right _ _) hM
      have h_bound_y : ∀ y ∈ Set.uIoc (0 : ℝ) η,
          ‖g ((s * M : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (R * |η| + |t| * |η|) * (1 + |s * M|) ^ (-2 : ℤ) := by
        intro y hy
        have hy_abs : |y| ≤ |η| := by
          rcases le_total 0 η with hη | hη
          · rw [Set.uIoc_of_le hη] at hy
            rw [abs_of_pos hy.1, abs_of_nonneg hη]
            exact hy.2
          · rw [Set.uIoc_of_ge hη] at hy
            rw [abs_of_nonpos hy.2, abs_of_nonpos hη]
            linarith [hy.1]
        have h_exp_norm : ‖Complex.exp (I * (t : ℂ) * ((s * M : ℂ) + (y : ℂ) * I))‖ = Real.exp (-t * y) := by
          rw [Complex.norm_exp]
          have h_re_exp : (I * (t : ℂ) * ((s * M : ℂ) + (y : ℂ) * I)).re = -t * y := by
            simp [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
          rw [h_re_exp]
        rw [norm_mul, h_exp_norm]
        have hFb := h_re_bound ((s * M : ℂ) + (y : ℂ) * I)
        have h_re : ((s * M : ℂ) + (y : ℂ) * I).re = s * M := by simp
        have h_im : ((s * M : ℂ) + (y : ℂ) * I).im = y := by simp
        rw [h_re, h_im] at hFb
        have h_exp1 : Real.exp (R * |y|) ≤ Real.exp (R * |η|) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_abs hR)
        have h_exp2 : Real.exp (-t * y) ≤ Real.exp (|t| * |η|) := by
          refine Real.exp_le_exp.mpr ?_
          calc
            -t * y ≤ |-t * y| := le_abs_self _
            _ = |t| * |y| := by rw [abs_mul, abs_neg]
            _ ≤ |t| * |η| := mul_le_mul_of_nonneg_left hy_abs (abs_nonneg _)
        calc
          ‖F ((s * M : ℂ) + (y : ℂ) * I)‖ * Real.exp (-t * y)
              ≤ (C * (1 + |s * M|) ^ (-2 : ℤ) * Real.exp (R * |y|)) * Real.exp (-t * y) := by gcongr
          _ ≤ (C * (1 + |s * M|) ^ (-2 : ℤ) * Real.exp (R * |η|)) * Real.exp (|t| * |η|) := by
              gcongr
          _ = C * Real.exp (R * |η| + |t| * |η|) * (1 + |s * M|) ^ (-2 : ℤ) := by
              rw [Real.exp_add]; ring
      have h_int_y := intervalIntegral.norm_integral_le_of_norm_le_const h_bound_y
      have h_dist := hM₀ M (le_trans (le_max_left _ _) hM)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_nonneg (by positivity))] at h_dist
      rw [Complex.dist_eq, sub_zero]
      have h_eq_K : C * Real.exp (R * |η| + |t| * |η|) * (1 + |s * M|) ^ (-2 : ℤ) * |η - 0| =
          K * (1 + |s * M|) ^ (-2 : ℤ) := by
        simp only [K, sub_zero]; ring
      rw [h_eq_K] at h_int_y
      exact lt_of_le_of_lt h_int_y h_dist
    have h_tend_lhs : Tendsto (fun M : ℝ =>
        (∫ x in (-M)..M, g (x : ℂ)) - (∫ x in (-M)..M, g ((x : ℂ) + (η : ℂ) * I))) atTop
        (𝓝 ((∫ x : ℝ, g (x : ℂ)) - (∫ x : ℝ, g ((x : ℂ) + (η : ℂ) * I)))) :=
      (intervalIntegral_tendsto_integral ((h_int_line 0).congr (Eventually.of_forall fun x => by simp))
        tendsto_neg_atTop_atBot tendsto_id).sub
        (intervalIntegral_tendsto_integral (h_int_line η) tendsto_neg_atTop_atBot tendsto_id)
    have h_tend_rhs : Tendsto (fun M : ℝ =>
        I • (∫ y in (0 : ℝ)..η, g ((-M : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (0 : ℝ)..η, g ((M : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℝ => I • (∫ y in (0 : ℝ)..η, g ((-M : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
        have h := (h_vert_tend (-1) (by norm_num)).const_smul I
        rw [smul_zero] at h
        refine h.congr (fun M => ?_)
        simp only [ofReal_neg, ofReal_one, neg_mul, one_mul]
      have h2 : Tendsto (fun M : ℝ => I • (∫ y in (0 : ℝ)..η, g ((M : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
        have h := (h_vert_tend 1 (by norm_num)).const_smul I
        rw [smul_zero] at h
        refine h.congr (fun M => ?_)
        simp only [ofReal_one, one_mul]
      have h12 := h1.sub h2
      rwa [sub_zero] at h12
    have h_eq_ev : ∀ᶠ M : ℝ in atTop,
        (∫ x in (-M)..M, g (x : ℂ)) - (∫ x in (-M)..M, g ((x : ℂ) + (η : ℂ) * I)) =
        I • (∫ y in (0 : ℝ)..η, g ((-M : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (0 : ℝ)..η, g ((M : ℂ) + (y : ℂ) * I)) := by
      rw [eventually_atTop]
      exact ⟨0, h_rect⟩
    exact sub_eq_zero.mp (tendsto_nhds_unique h_tend_lhs (h_tend_rhs.congr' (h_eq_ev.mono fun _ h => h.symm)))
  have h_int_zero : (∫ x : ℝ, g (x : ℂ)) = 0 := by
    let I₀ : ℝ := C * ∫ x : ℝ, (1 + |x|) ^ (-2 : ℤ)
    have hI₀_nonneg : 0 ≤ I₀ :=
      mul_nonneg hC (integral_nonneg fun x => by positivity)
    have h_bound_eta : ∀ η : ℝ, ‖∫ x : ℝ, g (x : ℂ)‖ ≤ I₀ * Real.exp (R * |η| - t * η) := by
      intro η
      rw [hg_shift η]
      have h_dom : Integrable (fun x : ℝ => C * Real.exp (R * |η| - t * η) * (1 + |x|) ^ (-2 : ℤ)) volume :=
        integrable_one_add_abs_neg_two.const_mul _
      have h_le : ∀ x : ℝ, ‖g ((x : ℂ) + (η : ℂ) * I)‖ ≤
          C * Real.exp (R * |η| - t * η) * (1 + |x|) ^ (-2 : ℤ) := fun x => by
        have h_exp_norm : ‖Complex.exp (I * (t : ℂ) * ((x : ℂ) + (η : ℂ) * I))‖ = Real.exp (-t * η) := by
          rw [Complex.norm_exp]
          have h_re_exp : (I * (t : ℂ) * ((x : ℂ) + (η : ℂ) * I)).re = -t * η := by
            simp [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
          rw [h_re_exp]
        rw [norm_mul, h_exp_norm]
        have hFb := h_re_bound ((x : ℂ) + (η : ℂ) * I)
        have h_re : ((x : ℂ) + (η : ℂ) * I).re = x := by simp
        have h_im : ((x : ℂ) + (η : ℂ) * I).im = η := by simp
        rw [h_re, h_im] at hFb
        calc
          ‖F ((x : ℂ) + (η : ℂ) * I)‖ * Real.exp (-t * η)
              ≤ (C * (1 + |x|) ^ (-2 : ℤ) * Real.exp (R * |η|)) * Real.exp (-t * η) := by gcongr
          _ = C * Real.exp (R * |η| - t * η) * (1 + |x|) ^ (-2 : ℤ) := by
              rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul]; ring
      have h_norm_int := MeasureTheory.norm_integral_le_of_norm_le h_dom (Eventually.of_forall h_le)
      rw [MeasureTheory.integral_const_mul] at h_norm_int
      calc
        ‖∫ x : ℝ, g ((x : ℂ) + (η : ℂ) * I)‖ ≤ C * Real.exp (R * |η| - t * η) * ∫ x : ℝ, (1 + |x|) ^ (-2 : ℤ) :=
          h_norm_int
        _ = I₀ * Real.exp (R * |η| - t * η) := by simp only [I₀]; ring
    rcases ht_not with ht_lt | ht_gt
    · have h_tend_neg : Tendsto (fun η : ℝ => I₀ * Real.exp (R * |η| - t * η)) atBot (𝓝 0) := by
        have h_ev : ∀ᶠ η : ℝ in atBot, R * |η| - t * η = (R + t) * (-η) := by
          rw [eventually_atBot]
          refine ⟨0, fun η hη => ?_⟩
          rw [abs_of_nonpos hη]
          ring
        have h_exp_tend : Tendsto (fun η : ℝ => Real.exp ((R + t) * (-η))) atBot (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          rw [tendsto_atBot_atBot]
          intro b
          have h_neg_pos : 0 < -(R + t) := by linarith
          refine ⟨b / -(R + t), fun η hη => ?_⟩
          have : η * -(R + t) ≤ b := (le_div_iff₀ h_neg_pos).mp hη
          rw [show (R + t) * -η = η * -(R + t) by ring]
          exact this
        simpa using (h_exp_tend.congr' (h_ev.mono fun η h => by rw [h])).const_mul I₀
      have h_le0 : ‖∫ x : ℝ, g (x : ℂ)‖ ≤ 0 :=
        ge_of_tendsto h_tend_neg (Eventually.of_forall h_bound_eta)
      exact norm_eq_zero.mp (le_antisymm h_le0 (norm_nonneg _))
    · have h_tend_pos : Tendsto (fun η : ℝ => I₀ * Real.exp (R * |η| - t * η)) atTop (𝓝 0) := by
        have h_ev : ∀ᶠ η : ℝ in atTop, R * |η| - t * η = (R - t) * η := by
          rw [eventually_atTop]
          refine ⟨0, fun η hη => ?_⟩
          rw [abs_of_nonneg hη]
          ring
        have h_exp_tend : Tendsto (fun η : ℝ => Real.exp ((R - t) * η)) atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          rw [tendsto_atTop_atBot]
          intro b
          have h_neg_pos : 0 < t - R := by linarith
          refine ⟨(-b) / (t - R), fun η hη => ?_⟩
          have : -b ≤ η * (t - R) := (div_le_iff₀ h_neg_pos).mp hη
          linarith
        simpa using (h_exp_tend.congr' (h_ev.mono fun η h => by rw [h])).const_mul I₀
      have h_le0 : ‖∫ x : ℝ, g (x : ℂ)‖ ≤ 0 :=
        ge_of_tendsto h_tend_pos (Eventually.of_forall h_bound_eta)
      exact norm_eq_zero.mp (le_antisymm h_le0 (norm_nonneg _))
  apply ht
  unfold invFourierLaplace
  rw [show (∫ x : ℝ, F (x : ℂ) * Complex.exp (I * (t : ℂ) * (x : ℂ))) = ∫ x : ℝ, g (x : ℂ) from rfl,
    h_int_zero, mul_zero]

end

end PaleyWiener
