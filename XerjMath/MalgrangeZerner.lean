module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Malgrange-Zerner Theorem (Fourier-Laplace Tube Extension)

This file formalizes the **Malgrange-Zerner theorem** in two complex variables:
1. **1D Cauchy-Strip Fourier-Laplace Shift** (`cauchy_strip_fourier_shift`):
   If `h : ℂ → ℂ` is continuous on the closed strip `{z | 0 ≤ z.im ∧ z.im ≤ H}` and
   holomorphic on the open strip `{z | 0 < z.im ∧ z.im < H}` with vanishing vertical-side
   integrals at `±∞`, then for every `ξ ≥ 0`,
   `∫ x : ℝ, exp (I * ξ * x) * h x = exp (-H * ξ) * ∫ x : ℝ, exp (I * ξ * x) * h (x + H * I)`,
   and consequently `‖∫ x, exp (I * ξ * x) * h x‖ ≤ exp(-H * ξ) * ∫ x, ‖h (x + H * I)‖`.
2. **Flat-Tube Boundary Exponential Decay** (`fourier2D_exp_decay`):
   For a function `f : ℂ × ℂ → ℂ` on the flat-tube boundary
   `X = (ℝ × i[0, b]) ∪ (i[0, a] × ℝ)` that is separately holomorphic on each slice with
   integrable decay along the real directions, its 2D Fourier-Laplace transform `fourier2D f ξ₁ ξ₂`
   satisfies the exponential decay bound
   `‖fourier2D f ξ₁ ξ₂‖ ≤ C * Real.exp (-max (a * ξ₁) (b * ξ₂))` for all `ξ₁ ≥ 0, ξ₂ ≥ 0`.
3. **Holomorphic Extension to the Convex-Hull Tube** (`convTube_holomorphic_extension`):
   Any measurable `g : ℝ × ℝ → ℂ` satisfying `‖g (ξ₁, ξ₂)‖ ≤ C * exp (-max (a * ξ₁) (b * ξ₂))`
   on `[0, ∞) × [0, ∞)` defines a holomorphic function
   `tubeExtension g (z₁, z₂) = ∫_{ξ₁ > 0, ξ₂ > 0} exp (-I * (ξ₁ z₁ + ξ₂ z₂)) * g (ξ₁, ξ₂)`
   on the open convex-hull tube `convTube a b = {(z₁, z₂) | 0 < Im z₁ ∧ 0 < Im z₂ ∧ Im z₁ / a + Im z₂ / b < 1}`.
-/

public section

open scoped Topology
open Complex MeasureTheory Set Filter

namespace MalgrangeZerner

/-! ## Section 1: 1D Cauchy-Strip Fourier-Laplace Shift -/

/-- **1D Cauchy-Strip Fourier-Laplace Shift**:
If `h : ℂ → ℂ` is continuous on `{z | 0 ≤ z.im ∧ z.im ≤ H}`, holomorphic on
`{z | 0 < z.im ∧ z.im < H}`, integrable on the bottom and top boundary lines, and has
vanishing vertical-side `L¹` norms as `R → ±∞`, then for all `ξ ≥ 0`:
`∫ x : ℝ, exp (I * ξ * x) * h x = exp (-H * ξ) * ∫ x : ℝ, exp (I * ξ * x) * h (x + H * I)`
and `‖∫ x : ℝ, exp (I * ξ * x) * h x‖ ≤ Real.exp (-H * ξ) * ∫ x : ℝ, ‖h (x + H * I)‖`. -/
theorem cauchy_strip_fourier_shift {H : ℝ} (hH : 0 ≤ H) (h : ℂ → ℂ)
    (h_cont : ContinuousOn h {z : ℂ | 0 ≤ z.im ∧ z.im ≤ H})
    (h_diff : DifferentiableOn ℂ h {z : ℂ | 0 < z.im ∧ z.im < H})
    (h_int0 : Integrable (fun x : ℝ => h x))
    (h_intH : Integrable (fun x : ℝ => h (x + H * I)))
    (h_side_pos : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..H, ‖h (R + y * I)‖) atTop (𝓝 0))
    (h_side_neg : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..H, ‖h (-R + y * I)‖) atTop (𝓝 0))
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * h x) =
      Complex.exp (-(H : ℂ) * (ξ : ℂ)) *
        (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * h (x + H * Complex.I)) ∧
    ‖∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * h x‖ ≤
      Real.exp (-H * ξ) * ∫ x : ℝ, ‖h (x + H * Complex.I)‖ := by
  let F : ℂ → ℂ := fun z => Complex.exp (Complex.I * (ξ : ℂ) * z) * h z
  have h_rect : ∀ R : ℝ, 0 < R →
      (∫ x in (-R)..R, F x) - (∫ x in (-R)..R, F (x + H * Complex.I)) +
        Complex.I • (∫ y in (0 : ℝ)..H, F (R + y * Complex.I)) -
        Complex.I • (∫ y in (0 : ℝ)..H, F (-R + y * Complex.I)) = 0 := by
    intro R hR
    have h_sub_closed : Set.uIcc (-R : ℂ).re (R + H * Complex.I).re ×ℂ
        Set.uIcc (-R : ℂ).im (R + H * Complex.I).im ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ H} := by
      intro z hz
      simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re,
        mul_one, mul_zero, add_zero, zero_add, neg_zero] at hz
      have him : z.im ∈ Set.uIcc 0 H := hz.2
      rw [Set.uIcc_of_le hH] at him
      exact him
    have h_sub_open : (Ioo (-R : ℝ) R ×ℂ Ioo (0 : ℝ) H) ⊆ {z : ℂ | 0 < z.im ∧ z.im < H} := by
      intro z hz
      exact hz.2
    have hF_cont : ContinuousOn F (Set.uIcc (-R : ℂ).re (R + H * Complex.I).re ×ℂ
        Set.uIcc (-R : ℂ).im (R + H * Complex.I).im) := by
      refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (h_cont.mono h_sub_closed)
    have hF_diff : DifferentiableOn ℂ F (Ioo (-R : ℝ) R ×ℂ Ioo (0 : ℝ) H) := by
      refine DifferentiableOn.mul (Differentiable.differentiableOn (by fun_prop))
        (h_diff.mono h_sub_open)
    have h_cauchy := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      F (-R : ℂ) (R + H * Complex.I) hF_cont ?_
    · simpa [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_add, add_zero] using h_cauchy
    · simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero, neg_zero]
      rw [min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left hH, max_eq_right hH]
      exact hF_diff
  have hF0_int : Integrable (fun x : ℝ => F x) := by
    refine h_int0.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [show Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h_top_eq : (fun x : ℝ => F (x + H * Complex.I)) =
      fun x : ℝ => Complex.exp (-(H : ℂ) * (ξ : ℂ)) *
        (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * h (x + H * Complex.I)) := by
    ext x
    dsimp only [F]
    rw [show Complex.I * (ξ : ℂ) * ((x : ℂ) + H * Complex.I) =
        (-(H : ℂ) * (ξ : ℂ)) + (Complex.I * (ξ : ℂ) * (x : ℂ)) by
      have hI : Complex.I * (ξ : ℂ) * (H * Complex.I) = -(H : ℂ) * (ξ : ℂ) := by
        calc Complex.I * (ξ : ℂ) * (H * Complex.I)
            = (Complex.I * Complex.I) * ((H : ℂ) * (ξ : ℂ)) := by ring
          _ = -1 * ((H : ℂ) * (ξ : ℂ)) := by rw [Complex.I_mul_I]
          _ = -(H : ℂ) * (ξ : ℂ) := by ring
      rw [mul_add, hI, add_comm]]
    rw [Complex.exp_add]; ring
  have hFH_int : Integrable (fun x : ℝ => F (x + H * Complex.I)) := by
    rw [h_top_eq]
    refine Integrable.const_mul ?_ _
    refine h_intH.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [show Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h_side_bound : ∀ (s y : ℝ), y ∈ Set.Icc 0 H →
      ‖F (s + y * Complex.I)‖ ≤ ‖h (s + y * Complex.I)‖ := by
    intro s y hy
    dsimp only [F]
    rw [norm_mul, show Complex.I * (ξ : ℂ) * ((s : ℂ) + y * Complex.I) =
        ((- (y * ξ) : ℝ) : ℂ) + ((ξ * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring_nf; rw [Complex.I_sq]; ring]
    rw [Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_exp_ofReal]
    have h_exp_le : Real.exp (-(y * ξ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hy.1 hξ])
    exact mul_le_of_le_one_left (norm_nonneg _) h_exp_le
  have h_side_tendsto_pos :
      Tendsto (fun R : ℝ => Complex.I • ∫ y in (0 : ℝ)..H, F (R + y * Complex.I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_side_pos
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    rw [norm_smul, Complex.norm_I, one_mul]
    calc ‖∫ y in (0 : ℝ)..H, F (R + y * Complex.I)‖
        ≤ ∫ y in (0 : ℝ)..H, ‖F (R + y * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hH
      _ ≤ ∫ y in (0 : ℝ)..H, ‖h (R + y * Complex.I)‖ :=
          intervalIntegral.integral_mono_on hH
            (ContinuousOn.intervalIntegrable (by
              refine (ContinuousOn.norm ?_)
              have h_sub : (fun y : ℝ => (R : ℂ) + y * Complex.I) '' Set.Icc 0 H ⊆
                  {z : ℂ | 0 ≤ z.im ∧ z.im ≤ H} := by
                rintro z ⟨y, hy, rfl⟩; simp [hy.1, hy.2]
              exact (ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
                (h_cont.comp (Continuous.continuousOn (by fun_prop)) (fun y hy => h_sub ⟨y, hy, rfl⟩))).mono
                (fun y hy => by simpa [Set.uIcc_of_le hH] using hy)))
            (ContinuousOn.intervalIntegrable (ContinuousOn.norm (h_cont.comp
              (Continuous.continuousOn (by fun_prop)) (fun y hy => by
                rw [Set.uIcc_of_le hH] at hy; simp [hy.1, hy.2]))))
            (fun y hy => h_side_bound R y hy)
  have h_side_tendsto_neg :
      Tendsto (fun R : ℝ => Complex.I • ∫ y in (0 : ℝ)..H, F (-R + y * Complex.I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_side_neg
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    rw [norm_smul, Complex.norm_I, one_mul]
    calc ‖∫ y in (0 : ℝ)..H, F (-R + y * Complex.I)‖
        ≤ ∫ y in (0 : ℝ)..H, ‖F (-R + y * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hH
      _ ≤ ∫ y in (0 : ℝ)..H, ‖h (-R + y * Complex.I)‖ :=
          intervalIntegral.integral_mono_on hH
            (ContinuousOn.intervalIntegrable (by
              refine ContinuousOn.norm ?_
              exact (ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
                (h_cont.comp (Continuous.continuousOn (by fun_prop)) (fun y hy => by
                  rw [Set.uIcc_of_le hH] at hy; simp [hy.1, hy.2])))))
            (ContinuousOn.intervalIntegrable (ContinuousOn.norm (h_cont.comp
              (Continuous.continuousOn (by fun_prop)) (fun y hy => by
                rw [Set.uIcc_of_le hH] at hy; simp [hy.1, hy.2]))))
            (fun y hy => by simpa using h_side_bound (-R) y hy)
  have hF0_tend : Tendsto (fun R : ℝ => ∫ x in (-R)..R, F x) atTop (𝓝 (∫ x : ℝ, F x)) :=
    intervalIntegral_tendsto_integral hF0_int tendsto_neg_atTop_atBot tendsto_id
  have hFH_tend : Tendsto (fun R : ℝ => ∫ x in (-R)..R, F (x + H * Complex.I))
      atTop (𝓝 (∫ x : ℝ, F (x + H * Complex.I))) :=
    intervalIntegral_tendsto_integral hFH_int tendsto_neg_atTop_atBot tendsto_id
  have h_diff_tend : Tendsto (fun R : ℝ =>
      (∫ x in (-R)..R, F x) - (∫ x in (-R)..R, F (x + H * Complex.I)) +
        Complex.I • (∫ y in (0 : ℝ)..H, F (R + y * Complex.I)) -
        Complex.I • (∫ y in (0 : ℝ)..H, F (-R + y * Complex.I)))
      atTop (𝓝 ((∫ x : ℝ, F x) - (∫ x : ℝ, F (x + H * Complex.I)) + 0 - 0)) :=
    ((hF0_tend.sub hFH_tend).add h_side_tendsto_pos).sub h_side_tendsto_neg
  have h_zero_lim : (∫ x : ℝ, F x) - (∫ x : ℝ, F (x + H * Complex.I)) + 0 - 0 = 0 :=
    tendsto_nhds_unique h_diff_tend (Tendsto.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (h_rect R hR).symm) tendsto_const_nhds)
  have h_eq : (∫ x : ℝ, F x) = ∫ x : ℝ, F (x + H * Complex.I) := sub_eq_zero.mp (by simpa using h_zero_lim)
  rw [h_top_eq, integral_const_mul] at h_eq
  refine ⟨h_eq, ?_⟩
  rw [h_eq, norm_mul, show -(H : ℂ) * (ξ : ℂ) = ((- (H * ξ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal, show -(H * ξ) = -H * ξ by ring]
  gcongr
  calc ‖∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * h (x + H * Complex.I)‖
      ≤ ∫ x : ℝ, ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * h (x + H * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ‖h (x + H * Complex.I)‖ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [norm_mul, show Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ## Section 2: 2D Fourier-Laplace Transform and Exponential Decay -/

/-- The 2D Fourier-Laplace transform of `f` along the real slice `ℝ × ℝ`. -/
noncomputable def fourier2D (f : ℂ × ℂ → ℂ) (ξ₁ ξ₂ : ℝ) : ℂ :=
  ∫ x₁ : ℝ, ∫ x₂ : ℝ,
    Complex.exp (Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ))) * f (x₁, x₂)

/-- **Flat-Tube Exponential Decay (Malgrange-Zerner Key Estimate)**:
If `f : ℂ × ℂ → ℂ` satisfies the 1D Cauchy-strip hypotheses in `z₁` (width `a ≥ 0`) for each
fixed `x₂ : ℝ` and in `z₂` (width `b ≥ 0`) for each fixed `x₁ : ℝ`, with `L¹` boundary slices
`C_a = ∫ x₂, ∫ x₁, ‖f (x₁ + a * I, x₂)‖` and `C_b = ∫ x₁, ∫ x₂, ‖f (x₁, x₂ + b * I)‖`, then
for all `ξ₁ ≥ 0` and `ξ₂ ≥ 0`,
`‖fourier2D f ξ₁ ξ₂‖ ≤ max C_a C_b * Real.exp (-max (a * ξ₁) (b * ξ₂))`. -/
theorem fourier2D_exp_decay {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : ℂ × ℂ → ℂ)
    (hf_int : Integrable (fun p : ℝ × ℝ => f (p.1, p.2)))
    (hf_slice₁_cont : ∀ x₂ : ℝ, ContinuousOn (fun z₁ : ℂ => f (z₁, x₂)) {z | 0 ≤ z.im ∧ z.im ≤ a})
    (hf_slice₁_diff : ∀ x₂ : ℝ, DifferentiableOn ℂ (fun z₁ : ℂ => f (z₁, x₂)) {z | 0 < z.im ∧ z.im < a})
    (hf_slice₁_int0 : ∀ x₂ : ℝ, Integrable (fun x₁ : ℝ => f (x₁, x₂)))
    (hf_slice₁_intA : ∀ x₂ : ℝ, Integrable (fun x₁ : ℝ => f (x₁ + a * I, x₂)))
    (hf_slice₁_pos : ∀ x₂ : ℝ, Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..a, ‖f (R + y * I, x₂)‖) atTop (𝓝 0))
    (hf_slice₁_neg : ∀ x₂ : ℝ, Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..a, ‖f (-R + y * I, x₂)‖) atTop (𝓝 0))
    (hf_slice₁_L1 : Integrable (fun x₂ : ℝ => ∫ x₁ : ℝ, ‖f (x₁ + a * I, x₂)‖))
    (hf_slice₂_cont : ∀ x₁ : ℝ, ContinuousOn (fun z₂ : ℂ => f (x₁, z₂)) {z | 0 ≤ z.im ∧ z.im ≤ b})
    (hf_slice₂_diff : ∀ x₁ : ℝ, DifferentiableOn ℂ (fun z₂ : ℂ => f (x₁, z₂)) {z | 0 < z.im ∧ z.im < b})
    (hf_slice₂_int0 : ∀ x₁ : ℝ, Integrable (fun x₂ : ℝ => f (x₁, x₂)))
    (hf_slice₂_intB : ∀ x₁ : ℝ, Integrable (fun x₂ : ℝ => f (x₁, x₂ + b * I)))
    (hf_slice₂_pos : ∀ x₁ : ℝ, Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..b, ‖f (x₁, R + y * I)‖) atTop (𝓝 0))
    (hf_slice₂_neg : ∀ x₁ : ℝ, Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..b, ‖f (x₁, -R + y * I)‖) atTop (𝓝 0))
    (hf_slice₂_L1 : Integrable (fun x₁ : ℝ => ∫ x₂ : ℝ, ‖f (x₁, x₂ + b * I)‖))
    {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) :
    ‖fourier2D f ξ₁ ξ₂‖ ≤
      max (∫ x₂ : ℝ, ∫ x₁ : ℝ, ‖f (x₁ + a * I, x₂)‖)
          (∫ x₁ : ℝ, ∫ x₂ : ℝ, ‖f (x₁, x₂ + b * I)‖) *
        Real.exp (-max (a * ξ₁) (b * ξ₂)) := by
  let C_a := ∫ x₂ : ℝ, ∫ x₁ : ℝ, ‖f (x₁ + a * I, x₂)‖
  let C_b := ∫ x₁ : ℝ, ∫ x₂ : ℝ, ‖f (x₁, x₂ + b * I)‖
  have h_bd_b : ‖fourier2D f ξ₁ ξ₂‖ ≤ C_b * Real.exp (-b * ξ₂) := by
    have h_inner : ∀ x₁ : ℝ,
        ‖∫ x₂ : ℝ, Complex.exp (Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ))) * f (x₁, x₂)‖ ≤
          Real.exp (-b * ξ₂) * ∫ x₂ : ℝ, ‖f (x₁, x₂ + b * I)‖ := by
      intro x₁
      have h_fac : (fun x₂ : ℝ =>
          Complex.exp (Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ))) * f (x₁, x₂)) =
          fun x₂ : ℝ => Complex.exp (Complex.I * (ξ₁ : ℂ) * (x₁ : ℂ)) *
            (Complex.exp (Complex.I * (ξ₂ : ℂ) * (x₂ : ℂ)) * f (x₁, x₂)) := by
        ext x₂
        rw [show Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ)) =
            Complex.I * (ξ₁ : ℂ) * (x₁ : ℂ) + Complex.I * (ξ₂ : ℂ) * (x₂ : ℂ) by ring,
          Complex.exp_add]
        ring
      rw [h_fac, integral_const_mul, norm_mul,
        show Complex.I * (ξ₁ : ℂ) * (x₁ : ℂ) = ((ξ₁ * x₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (cauchy_strip_fourier_shift hb (fun z₂ => f (x₁, z₂))
        (hf_slice₂_cont x₁) (hf_slice₂_diff x₁) (hf_slice₂_int0 x₁) (hf_slice₂_intB x₁)
        (hf_slice₂_pos x₁) (hf_slice₂_neg x₁) hξ₂).2
    calc ‖fourier2D f ξ₁ ξ₂‖
        ≤ ∫ x₁ : ℝ, ‖∫ x₂ : ℝ,
            Complex.exp (Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ))) * f (x₁, x₂)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x₁ : ℝ, Real.exp (-b * ξ₂) * ∫ x₂ : ℝ, ‖f (x₁, x₂ + b * I)‖ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hf_slice₂_L1.const_mul _) (ae_of_all _ h_inner)
      _ = C_b * Real.exp (-b * ξ₂) := by
          rw [integral_const_mul, mul_comm]
  have h_bd_a : ‖fourier2D f ξ₁ ξ₂‖ ≤ C_a * Real.exp (-a * ξ₁) := by
    have h_swap : fourier2D f ξ₁ ξ₂ = ∫ x₂ : ℝ, ∫ x₁ : ℝ,
        Complex.exp (Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ))) * f (x₁, x₂) := by
      dsimp only [fourier2D]
      refine integral_integral_swap ?_
      refine hf_int.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with p
      rw [show Complex.I * ((ξ₁ : ℂ) * (p.1 : ℂ) + (ξ₂ : ℂ) * (p.2 : ℂ)) =
          ((ξ₁ * p.1 + ξ₂ * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h_inner : ∀ x₂ : ℝ,
        ‖∫ x₁ : ℝ, Complex.exp (Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ))) * f (x₁, x₂)‖ ≤
          Real.exp (-a * ξ₁) * ∫ x₁ : ℝ, ‖f (x₁ + a * I, x₂)‖ := by
      intro x₂
      have h_fac : (fun x₁ : ℝ =>
          Complex.exp (Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ))) * f (x₁, x₂)) =
          fun x₁ : ℝ => Complex.exp (Complex.I * (ξ₂ : ℂ) * (x₂ : ℂ)) *
            (Complex.exp (Complex.I * (ξ₁ : ℂ) * (x₁ : ℂ)) * f (x₁, x₂)) := by
        ext x₁
        rw [show Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ)) =
            Complex.I * (ξ₂ : ℂ) * (x₂ : ℂ) + Complex.I * (ξ₁ : ℂ) * (x₁ : ℂ) by ring,
          Complex.exp_add]
        ring
      rw [h_fac, integral_const_mul, norm_mul,
        show Complex.I * (ξ₂ : ℂ) * (x₂ : ℂ) = ((ξ₂ * x₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (cauchy_strip_fourier_shift ha (fun z₁ => f (z₁, x₂))
        (hf_slice₁_cont x₂) (hf_slice₁_diff x₂) (hf_slice₁_int0 x₂) (hf_slice₁_intA x₂)
        (hf_slice₁_pos x₂) (hf_slice₁_neg x₂) hξ₁).2
    rw [h_swap]
    calc ‖∫ x₂ : ℝ, ∫ x₁ : ℝ,
            Complex.exp (Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ))) * f (x₁, x₂)‖
        ≤ ∫ x₂ : ℝ, ‖∫ x₁ : ℝ,
            Complex.exp (Complex.I * ((ξ₁ : ℂ) * (x₁ : ℂ) + (ξ₂ : ℂ) * (x₂ : ℂ))) * f (x₁, x₂)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x₂ : ℝ, Real.exp (-a * ξ₁) * ∫ x₁ : ℝ, ‖f (x₁ + a * I, x₂)‖ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hf_slice₁_L1.const_mul _) (ae_of_all _ h_inner)
      _ = C_a * Real.exp (-a * ξ₁) := by
          rw [integral_const_mul, mul_comm]
  by_cases h_max : a * ξ₁ ≤ b * ξ₂
  · rw [max_eq_right h_max]
    simpa [neg_mul] using
      h_bd_b.trans (mul_le_mul_of_nonneg_right (le_max_right C_a C_b) (Real.exp_pos _).le)
  · push Not at h_max
    rw [max_eq_left h_max.le]
    simpa [neg_mul] using
      h_bd_a.trans (mul_le_mul_of_nonneg_right (le_max_left C_a C_b) (Real.exp_pos _).le)

/-! ## Section 3: Holomorphic Extension to the Convex-Hull Tube -/

/-- The open convex-hull tube `ℝ² + i · int(conv({(0,0), (a,0), (0,b)}))`. -/
def convTube (a b : ℝ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | 0 < p.1.im ∧ 0 < p.2.im ∧ p.1.im / a + p.2.im / b < 1}

/-- The Fourier-Laplace tube extension on the positive quadrant `ℝ_{>0} × ℝ_{>0}`. -/
noncomputable def tubeExtension (g : ℝ × ℝ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∫ ξ : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    Complex.exp (-Complex.I * ((ξ.1 : ℂ) * z.1 + (ξ.2 : ℂ) * z.2)) * g ξ

/-- **Malgrange-Zerner Holomorphic Tube Extension**:
For `a, b > 0` and any measurable `g : ℝ × ℝ → ℂ` satisfying the exponential decay bound
`‖g (ξ₁, ξ₂)‖ ≤ C * Real.exp (-max (a * ξ₁) (b * ξ₂))` for `ξ₁, ξ₂ ≥ 0`, the Fourier-Laplace
integral `tubeExtension g` is complex differentiable (holomorphic) on `convTube a b`. -/
theorem convTube_holomorphic_extension {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : ℝ × ℝ → ℂ) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))))
    (hg_bd : ∀ ξ : ℝ × ℝ, 0 < ξ.1 → 0 < ξ.2 →
      ‖g ξ‖ ≤ C * Real.exp (-max (a * ξ.1) (b * ξ.2))) :
    DifferentiableOn ℂ (tubeExtension g) (convTube a b) := by
  intro z₀ hz₀
  have hz₀_open : IsOpen (convTube a b) := by
    have h1 : IsOpen {p : ℂ × ℂ | 0 < p.1.im} :=
      isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
    have h2 : IsOpen {p : ℂ × ℂ | 0 < p.2.im} :=
      isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)
    have h3 : IsOpen {p : ℂ × ℂ | p.1.im / a + p.2.im / b < 1} :=
      isOpen_lt (((Complex.continuous_im.comp continuous_fst).div_const a).add
        ((Complex.continuous_im.comp continuous_snd).div_const b)) continuous_const
    exact h1.inter (h2.inter h3)
  -- Choose a small open ball around `z₀` inside `convTube a b` with uniform margin `δ > 0`.
  let δ := (1 - (z₀.1.im / a + z₀.2.im / b)) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]; linarith [hz₀.2.2]
  let ε : ℝ := min (z₀.1.im / 2) (min (z₀.2.im / 2) (δ * min a b / 2))
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min (half_pos hz₀.1) (lt_min (half_pos hz₀.2.1)
      (by positivity))
  let μ : Measure (ℝ × ℝ) := volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
  let F : ℂ × ℂ → (ℝ × ℝ) → ℂ := fun z ξ =>
    Complex.exp (-Complex.I * ((ξ.1 : ℂ) * z.1 + (ξ.2 : ℂ) * z.2)) * g ξ
  let F' : ℂ × ℂ → (ℝ × ℝ) → (ℂ × ℂ →L[ℂ] ℂ) := fun z ξ =>
    (Complex.exp (-Complex.I * ((ξ.1 : ℂ) * z.1 + (ξ.2 : ℂ) * z.2)) * g ξ) •
      ((-Complex.I * (ξ.1 : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       (-Complex.I * (ξ.2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ)
  -- Uniform exponential bound on `Metric.ball z₀ ε` for both `F` and `F'`.
  let α₁ := δ * a / 2
  let α₂ := δ * b / 2
  have hα₁ : 0 < α₁ := by positivity
  have hα₂ : 0 < α₂ := by positivity
  let bound : (ℝ × ℝ) → ℝ := fun ξ =>
    max C 0 * (1 + ξ.1 + ξ.2) * Real.exp (-(α₁ * ξ.1 + α₂ * ξ.2))
  have h_exp0_int : ∀ {α : ℝ}, 0 < α → Integrable (fun t : ℝ => Real.exp (-α * t))
      (volume.restrict (Ioi (0 : ℝ))) := by
    intro α hα
    simpa [IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0)
      (by norm_num) one_pos hα
  have h_exp_int : ∀ {α : ℝ}, 0 < α → Integrable (fun t : ℝ => (1 + t) * Real.exp (-α * t))
      (volume.restrict (Ioi (0 : ℝ))) := by
    intro α hα
    have h1 : Integrable (fun t : ℝ => Real.exp (-α * t)) (volume.restrict (Ioi (0 : ℝ))) :=
      h_exp0_int hα
    have h2 : Integrable (fun t : ℝ => t * Real.exp (-α * t)) (volume.restrict (Ioi (0 : ℝ))) := by
      simpa [IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
        (by norm_num) one_pos hα
    convert h1.add h2 using 1
    ext t
    simp [add_mul]
  have h_bound_int : Integrable bound μ := by
    have h_prod_int : Integrable (fun ξ : ℝ × ℝ =>
        ((1 + ξ.1) * Real.exp (-α₁ * ξ.1)) * Real.exp (-α₂ * ξ.2) +
        Real.exp (-α₁ * ξ.1) * ((1 + ξ.2) * Real.exp (-α₂ * ξ.2))) μ := by
      have h1 := (h_exp_int hα₁).mul_prod (h_exp0_int hα₂)
      have h2 := (h_exp0_int hα₁).mul_prod (h_exp_int hα₂)
      have h_eq_prod : μ = (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
        dsimp only [μ]
        rw [Measure.prod_restrict]
        rfl
      rw [h_eq_prod]
      convert h1.add h2 using 1
    refine (h_prod_int.const_mul (max C 0)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with ξ hξ
    rw [Real.norm_of_nonneg (by
      apply mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith [hξ.1.le, hξ.2.le]))
        (Real.exp_pos _).le)]
    dsimp only [bound]
    have h_le : 1 + ξ.1 + ξ.2 ≤ (1 + ξ.1) + (1 + ξ.2) := by linarith
    have h_exp_eq : Real.exp (-(α₁ * ξ.1 + α₂ * ξ.2)) =
        Real.exp (-α₁ * ξ.1) * Real.exp (-α₂ * ξ.2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h_exp_eq]
    calc max C 0 * (1 + ξ.1 + ξ.2) * (Real.exp (-α₁ * ξ.1) * Real.exp (-α₂ * ξ.2))
        ≤ max C 0 * ((1 + ξ.1) + (1 + ξ.2)) * (Real.exp (-α₁ * ξ.1) * Real.exp (-α₂ * ξ.2)) := by
          gcongr
      _ = max C 0 * (((1 + ξ.1) * Real.exp (-α₁ * ξ.1)) * Real.exp (-α₂ * ξ.2) +
            Real.exp (-α₁ * ξ.1) * ((1 + ξ.2) * Real.exp (-α₂ * ξ.2))) := by ring
  have h_ball_bd : ∀ z ∈ Metric.ball z₀ ε, ∀ ξ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ‖F z ξ‖ ≤ bound ξ ∧ ‖F' z ξ‖ ≤ bound ξ := by
    intro z hz ξ hξ
    have hz_dist : dist z z₀ < ε := hz
    rw [Prod.dist_eq] at hz_dist
    have h_im1 : z.1.im ≤ z₀.1.im + ε := by
      have h1 : |z.1.im - z₀.1.im| ≤ max (dist z.1 z₀.1) (dist z.2 z₀.2) := by
        rw [dist_eq_norm, dist_eq_norm]
        exact (Complex.abs_im_le_norm (z.1 - z₀.1)).trans (le_max_left _ _)
      linarith [(abs_le.mp (h1.trans hz_dist.le)).2]
    have h_im2 : z.2.im ≤ z₀.2.im + ε := by
      have h2 : |z.2.im - z₀.2.im| ≤ max (dist z.1 z₀.1) (dist z.2 z₀.2) := by
        rw [dist_eq_norm, dist_eq_norm]
        exact (Complex.abs_im_le_norm (z.2 - z₀.2)).trans (le_max_right _ _)
      linarith [(abs_le.mp (h2.trans hz_dist.le)).2]
    have h_comb : z.1.im / a + z.2.im / b ≤ 1 - δ := by
      have hε_ab : ε / a + ε / b ≤ δ := by
        have hε_le : ε ≤ δ * min a b / 2 := (min_le_right _ _).trans (min_le_right _ _)
        calc ε / a + ε / b ≤ (δ * min a b / 2) / a + (δ * min a b / 2) / b := by gcongr
          _ ≤ (δ * a / 2) / a + (δ * b / 2) / b := by gcongr <;> [exact min_le_left _ _; exact min_le_right _ _]
          _ = δ / 2 + δ / 2 := by field_simp [ha.ne', hb.ne']
          _ = δ := by ring
      calc z.1.im / a + z.2.im / b ≤ (z₀.1.im + ε) / a + (z₀.2.im + ε) / b := by gcongr
        _ = (z₀.1.im / a + z₀.2.im / b) + (ε / a + ε / b) := by ring
        _ ≤ (1 - 2 * δ) + δ := by
            have : z₀.1.im / a + z₀.2.im / b = 1 - 2 * δ := by dsimp only [δ]; ring
            linarith
        _ = 1 - δ := by ring
    have h_norm_exp : ‖Complex.exp (-Complex.I * ((ξ.1 : ℂ) * z.1 + (ξ.2 : ℂ) * z.2))‖ =
        Real.exp (z.1.im * ξ.1 + z.2.im * ξ.2) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.add_re]
      ring
    have h_exp_prod : Real.exp (z.1.im * ξ.1 + z.2.im * ξ.2) * ‖g ξ‖ ≤
        max C 0 * Real.exp (-(α₁ * ξ.1 + α₂ * ξ.2)) := by
      have h_lin_le : z.1.im * ξ.1 + z.2.im * ξ.2 ≤ (1 - δ) * max (a * ξ.1) (b * ξ.2) := by
        have h1 : z.1.im * ξ.1 = (z.1.im / a) * (a * ξ.1) := by field_simp [ha.ne']
        have h2 : z.2.im * ξ.2 = (z.2.im / b) * (b * ξ.2) := by field_simp [hb.ne']
        have h_z1_nn : 0 ≤ z.1.im := by
          have h1' : |z.1.im - z₀.1.im| ≤ ε := by
            have h1'' : |z.1.im - z₀.1.im| ≤ max (dist z.1 z₀.1) (dist z.2 z₀.2) := by
              rw [dist_eq_norm, dist_eq_norm]
              exact (Complex.abs_im_le_norm (z.1 - z₀.1)).trans (le_max_left _ _)
            exact h1''.trans hz_dist.le
          have hε1 : ε ≤ z₀.1.im / 2 := min_le_left _ _
          linarith [(abs_le.mp h1').1]
        have h_z2_nn : 0 ≤ z.2.im := by
          have h2' : |z.2.im - z₀.2.im| ≤ ε := by
            have h2'' : |z.2.im - z₀.2.im| ≤ max (dist z.1 z₀.1) (dist z.2 z₀.2) := by
              rw [dist_eq_norm, dist_eq_norm]
              exact (Complex.abs_im_le_norm (z.2 - z₀.2)).trans (le_max_right _ _)
            exact h2''.trans hz_dist.le
          have hε2 : ε ≤ z₀.2.im / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith [(abs_le.mp h2').1]
        calc z.1.im * ξ.1 + z.2.im * ξ.2
            = (z.1.im / a) * (a * ξ.1) + (z.2.im / b) * (b * ξ.2) := by rw [h1, h2]
          _ ≤ (z.1.im / a) * max (a * ξ.1) (b * ξ.2) +
                (z.2.im / b) * max (a * ξ.1) (b * ξ.2) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg h_z1_nn ha.le))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg h_z2_nn hb.le))
          _ = (z.1.im / a + z.2.im / b) * max (a * ξ.1) (b * ξ.2) := by ring
          _ ≤ (1 - δ) * max (a * ξ.1) (b * ξ.2) := by
              gcongr; exact le_max_of_le_left (mul_nonneg ha.le hξ.1.le)
      have h_max_avg : (a * ξ.1 + b * ξ.2) / 2 ≤ max (a * ξ.1) (b * ξ.2) := by
        linarith [le_max_left (a * ξ.1) (b * ξ.2), le_max_right (a * ξ.1) (b * ξ.2)]
      calc Real.exp (z.1.im * ξ.1 + z.2.im * ξ.2) * ‖g ξ‖
          ≤ Real.exp (z.1.im * ξ.1 + z.2.im * ξ.2) * (C * Real.exp (-max (a * ξ.1) (b * ξ.2))) := by
            gcongr; exact hg_bd ξ hξ.1 hξ.2
        _ ≤ Real.exp (z.1.im * ξ.1 + z.2.im * ξ.2) * (max C 0 * Real.exp (-max (a * ξ.1) (b * ξ.2))) := by
            gcongr; exact le_max_left _ _
        _ = max C 0 * Real.exp ((z.1.im * ξ.1 + z.2.im * ξ.2) - max (a * ξ.1) (b * ξ.2)) := by
            rw [mul_left_comm, ← Real.exp_add]; rfl
        _ ≤ max C 0 * Real.exp (-(δ * max (a * ξ.1) (b * ξ.2))) := by
            gcongr; linarith
        _ ≤ max C 0 * Real.exp (-(α₁ * ξ.1 + α₂ * ξ.2)) := by
            gcongr
            dsimp only [α₁, α₂]
            linarith [mul_le_mul_of_nonneg_left h_max_avg hδ.le]
    have hF_bd : ‖F z ξ‖ ≤ bound ξ := by
      dsimp only [F, bound]
      rw [norm_mul, h_norm_exp]
      calc Real.exp (z.1.im * ξ.1 + z.2.im * ξ.2) * ‖g ξ‖
          ≤ max C 0 * Real.exp (-(α₁ * ξ.1 + α₂ * ξ.2)) := h_exp_prod
        _ = max C 0 * 1 * Real.exp (-(α₁ * ξ.1 + α₂ * ξ.2)) := by ring
        _ ≤ max C 0 * (1 + ξ.1 + ξ.2) * Real.exp (-(α₁ * ξ.1 + α₂ * ξ.2)) := by
            have h1_le : 1 ≤ 1 + ξ.1 + ξ.2 := by linarith [hξ.1.le, hξ.2.le]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1_le (le_max_right _ _)) (Real.exp_pos _).le
    have hF'_bd : ‖F' z ξ‖ ≤ bound ξ := by
      dsimp only [F', bound]
      rw [norm_smul, norm_mul, h_norm_exp]
      have h_fst_le : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
          simpa using norm_fst_le p
      have h_snd_le : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
          simpa using norm_snd_le p
      have h_term1 : ‖(-Complex.I * (ξ.1 : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ ξ.1 := by
        rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hξ.1.le]
        exact mul_le_of_le_one_right hξ.1.le h_fst_le
      have h_term2 : ‖(-Complex.I * (ξ.2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ ξ.2 := by
        rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hξ.2.le]
        exact mul_le_of_le_one_right hξ.2.le h_snd_le
      have h_lin_bd : ‖(-Complex.I * (ξ.1 : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          (-Complex.I * (ξ.2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 + ξ.1 + ξ.2 := by
        calc ‖(-Complex.I * (ξ.1 : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
              (-Complex.I * (ξ.2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖
            ≤ ‖(-Complex.I * (ξ.1 : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ‖ +
              ‖(-Complex.I * (ξ.2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖ := norm_add_le _ _
          _ ≤ ξ.1 + ξ.2 := add_le_add h_term1 h_term2
          _ ≤ 1 + ξ.1 + ξ.2 := by linarith
      calc Real.exp (z.1.im * ξ.1 + z.2.im * ξ.2) * ‖g ξ‖ *
            ‖(-Complex.I * (ξ.1 : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
             (-Complex.I * (ξ.2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖
          ≤ (max C 0 * Real.exp (-(α₁ * ξ.1 + α₂ * ξ.2))) * (1 + ξ.1 + ξ.2) :=
            mul_le_mul h_exp_prod h_lin_bd (norm_nonneg _)
              (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
        _ = max C 0 * (1 + ξ.1 + ξ.2) * Real.exp (-(α₁ * ξ.1 + α₂ * ξ.2)) := by ring
    exact ⟨hF_bd, hF'_bd⟩
  have hF_meas : ∀ z : ℂ × ℂ, AEStronglyMeasurable (F z) μ := fun z =>
    AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop)) hg_meas
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have h_part : AEStronglyMeasurable
        (fun ξ : ℝ × ℝ => Complex.exp (-Complex.I * ((ξ.1 : ℂ) * z₀.1 + (ξ.2 : ℂ) * z₀.2)) * g ξ) μ :=
      AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop)) hg_meas
    exact h_part.smul (Measurable.aestronglyMeasurable (by fun_prop))
  have h_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (Metric.ball_mem_nhds z₀ hε)
    (Eventually.of_forall hF_meas)
    (Integrable.mono' h_bound_int (hF_meas z₀) (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with ξ hξ
      exact (h_ball_bd z₀ (Metric.mem_ball_self hε) ξ hξ).1))
    hF'_meas
    (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun ξ hξ z hz =>
      (h_ball_bd z hz ξ hξ).2)
    h_bound_int
    (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun ξ _ z _ => by
      dsimp only [F, F']
      have h_lin : HasFDerivAt (fun w : ℂ × ℂ => -Complex.I * ((ξ.1 : ℂ) * w.1 + (ξ.2 : ℂ) * w.2))
          ((-Complex.I * (ξ.1 : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
           (-Complex.I * (ξ.2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
        have h1 : HasFDerivAt (fun w : ℂ × ℂ => (ξ.1 : ℂ) * w.1)
            ((ξ.1 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
          (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_mul (ξ.1 : ℂ)
        have h2 : HasFDerivAt (fun w : ℂ × ℂ => (ξ.2 : ℂ) * w.2)
            ((ξ.2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) z :=
          (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.const_mul (ξ.2 : ℂ)
        have h_add := (h1.add h2).const_mul (-Complex.I)
        rw [smul_add, smul_smul, smul_smul] at h_add
        exact h_add
      have h_exp : HasFDerivAt (fun w : ℂ × ℂ => Complex.exp (-Complex.I * ((ξ.1 : ℂ) * w.1 + (ξ.2 : ℂ) * w.2)))
          (Complex.exp (-Complex.I * ((ξ.1 : ℂ) * z.1 + (ξ.2 : ℂ) * z.2)) •
            ((-Complex.I * (ξ.1 : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
             (-Complex.I * (ξ.2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ)) z :=
        h_lin.cexp
      have h_mul := h_exp.mul_const (g ξ)
      rw [← mul_smul, mul_comm (g ξ)] at h_mul
      exact h_mul)
  exact h_deriv.differentiableAt.differentiableWithinAt

end MalgrangeZerner
