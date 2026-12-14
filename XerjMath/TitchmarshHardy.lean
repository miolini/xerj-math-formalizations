module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Titchmarsh's Theorem (Hardy Space Characterization)

This file formalizes Titchmarsh's theorem (`Q685437`) for `L²(ℝ)`: for any `f ∈ L²(ℝ)`
whose Fourier transform `𝓕 f` vanishes a.e. on `(-∞, 0)`, the Laplace-Fourier extension
`F(x + i y) = ∫_0^∞ (𝓕 f)(ξ) e^{2π i ξ (x + i y)} dξ`
is holomorphic on the upper half-plane `{z : ℂ | 0 < z.im}`, satisfies the Hardy norm
identity `sup_{y > 0} ∫ |F(x + i y)|² dx = ∫ |f(x)|² dx`, converges to `f` in `L²(ℝ)` as
`y → 0⁺`, and satisfies the Kramers-Kronig / Hilbert-transform multiplier identity
`(𝓕 f)(ξ) = ((1 + sgn(ξ)) / 2) * (𝓕 f)(ξ)` a.e.

## Main statements

* `TitchmarshHardy.laplaceFourierExt`: the Laplace-Fourier extension `F(z)`.
* `TitchmarshHardy.laplaceFourierExt_differentiableOn`: holomorphicity on `{Im z > 0}`.
* `TitchmarshHardy.laplaceFourierExt_iSup_l2`: `⨆ y > 0, ∫ |F(x + i y)|² dx = ∫ |f(x)|² dx`.
* `TitchmarshHardy.laplaceFourierExt_l2_tendsto`: `∫ |F(x + i y) - f(x)|² dx → 0` as `y → 0⁺`.
* `TitchmarshHardy.kramers_kronig_multiplier`: `(𝓕 f)(ξ) = ((1 + sgn(ξ))/2) * (𝓕 f)(ξ)` a.e.
* `TitchmarshHardy.titchmarsh_theorem`: combined statement of Titchmarsh's theorem.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped FourierTransform BigOperators InnerProductSpace SchwartzMap

namespace TitchmarshHardy

/-- The Laplace-Fourier extension of `f ∈ L²(ℝ)` to the complex plane:
`F(z) = ∫_{ξ ≥ 0} (𝓕 f)(ξ) * exp(2π i ξ z) dξ`. -/
noncomputable def laplaceFourierExt (f : Lp (α := ℝ) ℂ 2) (z : ℂ) : ℂ :=
  ∫ ξ in Set.Ici (0 : ℝ), ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ *
    Complex.exp (2 * Real.pi * Complex.I * ξ * z)

section Helpers

/-- For `c > 0`, `ξ ↦ exp (-c * ξ)` is in `L²` on `[0, ∞)` (zero on `(-∞, 0)`). -/
private lemma memLp_exp_neg_on_Ici {c : ℝ} (hc : 0 < c) :
    MemLp (Set.indicator (Set.Ici (0 : ℝ)) (fun ξ : ℝ => Real.exp (-c * ξ))) 2 volume := by
  have h_meas : AEStronglyMeasurable
      (Set.indicator (Set.Ici (0 : ℝ)) (fun ξ : ℝ => Real.exp (-c * ξ))) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ici
  rw [memLp_two_iff_integrable_sq h_meas]
  have h_int : IntegrableOn (fun ξ : ℝ => (Real.exp (-c * ξ)) ^ 2) (Set.Ici (0 : ℝ)) volume := by
    have h_eq : ∀ ξ : ℝ, (Real.exp (-c * ξ)) ^ 2 = Real.exp (-(2 * c) * ξ) := fun ξ => by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    simp_rw [h_eq]
    have h_ae : Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ici (0 : ℝ) := Ioi_ae_eq_Ici
    exact (exp_neg_integrableOn_Ioi 0 (by linarith)).congr_set_ae h_ae.symm
  rw [← integrable_indicator_iff measurableSet_Ici] at h_int
  refine h_int.congr (Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ ∈ Set.Ici (0 : ℝ) <;> simp [hξ]

/-- For `c > 0`, `ξ ↦ ξ * exp (-c * ξ)` is in `L²` on `[0, ∞)`. -/
private lemma memLp_mul_exp_neg_on_Ici {c : ℝ} (hc : 0 < c) :
    MemLp (Set.indicator (Set.Ici (0 : ℝ)) (fun ξ : ℝ => ξ * Real.exp (-c * ξ))) 2 volume := by
  have h_le : ∀ ξ ∈ Set.Ici (0 : ℝ), |ξ * Real.exp (-c * ξ)| ≤ (2 / c) * Real.exp (-(c / 2) * ξ) := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := hξ
    rw [abs_of_nonneg (mul_nonneg hξ0 (Real.exp_pos _).le)]
    have h_exp : (c / 2) * ξ + 1 ≤ Real.exp ((c / 2) * ξ) := by
      linarith [Real.add_one_le_exp ((c / 2) * ξ)]
    have h_mul : ξ ≤ (2 / c) * Real.exp ((c / 2) * ξ) := by
      have : (c / 2) * ξ ≤ Real.exp ((c / 2) * ξ) := by linarith
      calc ξ = (2 / c) * ((c / 2) * ξ) := by field_simp [hc.ne']
        _ ≤ (2 / c) * Real.exp ((c / 2) * ξ) := mul_le_mul_of_nonneg_left this (by positivity)
    calc ξ * Real.exp (-c * ξ)
        ≤ (2 / c) * Real.exp ((c / 2) * ξ) * Real.exp (-c * ξ) :=
          mul_le_mul_of_nonneg_right h_mul (Real.exp_pos _).le
      _ = (2 / c) * Real.exp (-(c / 2) * ξ) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have h_dom := (memLp_exp_neg_on_Ici (by linarith : 0 < c / 2)).const_mul (2 / c)
  refine h_dom.mono ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ici
  · filter_upwards with ξ
    by_cases hξ : ξ ∈ Set.Ici (0 : ℝ)
    · simp only [Set.indicator_of_mem hξ, Real.norm_eq_abs]
      rw [abs_of_pos (mul_pos (div_pos (by norm_num) hc) (Real.exp_pos _))]
      exact h_le ξ hξ
    · simp [Set.indicator_of_notMem hξ]

/-- For `y > 0`, `ξ ↦ 1_[0, ∞)(ξ) * (𝓕 f)(ξ) * exp (-2π y ξ)` is integrable on `ℝ` and in `L²(ℝ)`. -/
private lemma integrable_and_memLp_damped (f : Lp (α := ℝ) ℂ 2) {y : ℝ} (hy : 0 < y) :
    let g : ℝ → ℂ := Set.indicator (Set.Ici (0 : ℝ))
      (fun ξ : ℝ => ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ * Complex.exp (-2 * Real.pi * y * ξ))
    Integrable g volume ∧ MemLp g 2 volume := by
  intro g
  have h_f_mem : MemLp ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) 2 volume :=
    Lp.memLp (𝓕 f : Lp (α := ℝ) ℂ 2 volume)
  have hc : 0 < 2 * Real.pi * y := by positivity
  have h_exp_mem := memLp_exp_neg_on_Ici hc
  have h_meas : AEStronglyMeasurable g volume := by
    refine ((Lp.aestronglyMeasurable (𝓕 f : Lp (α := ℝ) ℂ 2 volume)).mul ?_).indicator
      measurableSet_Ici
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have h_norm_int : Integrable (fun ξ : ℝ => ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ *
      Set.indicator (Set.Ici (0 : ℝ)) (fun ξ : ℝ => Real.exp (-(2 * Real.pi * y) * ξ)) ξ) volume :=
    h_f_mem.norm.integrable_mul h_exp_mem
  have h_int : Integrable g volume := by
    refine h_norm_int.mono h_meas ?_
    filter_upwards with ξ
    by_cases hξ : ξ ∈ Set.Ici (0 : ℝ)
    · simp only [g, Set.indicator_of_mem hξ, norm_mul]
      have h_eq : ‖Complex.exp (-2 * Real.pi * y * ↑ξ)‖ = Real.exp (-(2 * Real.pi * y) * ξ) := by
        rw [Complex.norm_exp]
        congr 1
        have h_re : (-2 * Real.pi * y * (ξ : ℂ)).re = -(2 * Real.pi * y) * ξ := by
          simp [Complex.mul_re]
        exact h_re
      rw [h_eq, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
    · simp [g, Set.indicator_of_notMem hξ]
  have h_mem2 : MemLp g 2 volume := by
    refine h_f_mem.mono h_meas ?_
    filter_upwards with ξ
    by_cases hξ : ξ ∈ Set.Ici (0 : ℝ)
    · simp only [g, Set.indicator_of_mem hξ, norm_mul]
      have h_eq : ‖Complex.exp (-2 * Real.pi * y * ↑ξ)‖ = Real.exp (-(2 * Real.pi * y) * ξ) := by
        rw [Complex.norm_exp]
        congr 1
        have h_re : (-2 * Real.pi * y * (ξ : ℂ)).re = -(2 * Real.pi * y) * ξ := by
          simp [Complex.mul_re]
        exact h_re
      rw [h_eq]
      have h_le1 : Real.exp (-(2 * Real.pi * y) * ξ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hξ)
      exact mul_le_of_le_one_right (norm_nonneg _) h_le1
    · simp [g, Set.indicator_of_notMem hξ]
  exact ⟨h_int, h_mem2⟩

private lemma lp_zero_of_inner_schwartz_zero (v : Lp (α := ℝ) ℂ 2 volume)
    (h_inner_zero : ∀ ψ : 𝓢(ℝ, ℂ), ⟪v, ψ.toLp 2 volume⟫_ℂ = 0) : v = 0 := by
  by_contra h_ne
  have h_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr h_ne
  have h_dense := (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top)
  rw [Metric.denseRange_iff] at h_dense
  obtain ⟨ψ, hψ⟩ := h_dense v (‖v‖ / 2) (by positivity)
  have h_inner_ψ : ⟪v, ψ.toLp 2 volume⟫_ℂ = 0 := h_inner_zero ψ
  have h_re_eq : ‖v‖ ^ 2 = (⟪v, v - ψ.toLp 2 volume⟫_ℂ).re := by
    rw [inner_sub_right, h_inner_ψ, sub_zero, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
  have h_cs : ‖v‖ ^ 2 ≤ ‖v‖ * ‖v - ψ.toLp 2 volume‖ := by
    rw [h_re_eq]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h_dist : ‖v - ψ.toLp 2 volume‖ < ‖v‖ / 2 := by
    rw [SchwartzMap.toLpCLM_apply] at hψ
    rw [← dist_eq_norm]
    exact hψ
  nlinarith

/-- For any `g : ℝ → ℂ` in `L¹(ℝ) ∩ L²(ℝ)`, the `L²` inverse Fourier transform
`𝓕⁻ (g_L2)` agrees a.e. with the `L¹` inverse Fourier integral `x ↦ 𝓕⁻ g x`. -/
private lemma fourierInv_Lp_eq_ae_of_integrable {g : ℝ → ℂ} (hg1 : Integrable g volume)
    (hg2 : MemLp g 2 volume) :
    ((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  have h_inner_eq : ∀ ψ : 𝓢(ℝ, ℂ),
      ∫ x : ℝ, star (((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) x) * ψ x =
      ∫ x : ℝ, star (𝓕⁻ g x) * ψ x := by
    intro ψ
    have h1 : ∫ x : ℝ, star (((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) x) * ψ x =
        ⟪(𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume), ψ.toLp 2 volume⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp (p := 2) (by norm_num) volume] with x hx
      simp only [RCLike.inner_apply, hx]
      rw [mul_comm]
      rfl
    have h2 : ⟪(𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume), ψ.toLp 2 volume⟫_ℂ =
        ⟪hg2.toLp g, 𝓕 (ψ.toLp 2 volume)⟫_ℂ := by
      have h_iso := Lp.inner_fourier_eq (E := ℝ) (F := ℂ)
        (𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) (ψ.toLp 2 volume)
      rw [FourierInvPair.fourier_fourierInv_eq] at h_iso
      exact h_iso.symm
    have h3 : ⟪hg2.toLp g, 𝓕 (ψ.toLp 2 volume)⟫_ℂ = ∫ ξ : ℝ, star (g ξ) * (𝓕 (ψ : ℝ → ℂ) ξ) := by
      rw [SchwartzMap.toLp_fourier_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg2.coeFn_toLp, (𝓕 ψ).coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ1 hξ2
      simp only [RCLike.inner_apply, hξ1, hξ2, SchwartzMap.fourier_coe]
      rw [mul_comm]
      rfl
    have h4 : ∫ ξ : ℝ, star (g ξ) * (𝓕 (ψ : ℝ → ℂ) ξ) =
        ∫ x : ℝ, star (𝓕⁻ g x) * ψ x := by
      simp_rw [Real.fourier_eq', Real.fourierInv_eq']
      have h_prod_int : Integrable (Function.uncurry fun ξ x : ℝ =>
          star (g ξ) * (Complex.exp (-(↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I)) * ψ x))
          (volume.prod volume) := by
        have h_norm : Integrable (Function.uncurry fun ξ x : ℝ =>
            ‖g ξ‖ * ‖(ψ : ℝ → ℂ) x‖) (volume.prod volume) :=
          hg1.norm.mul_prod ψ.integrable.norm
        refine h_norm.mono ?_ ?_
        · refine (hg1.aestronglyMeasurable.star.comp_fst.mul ?_)
          have h_exp_c : Continuous (fun p : ℝ × ℝ =>
              Complex.exp (-(↑(2 * Real.pi * ⟪p.1, p.2⟫_ℝ) * Complex.I))) := by fun_prop
          exact h_exp_c.aestronglyMeasurable.mul (ψ.continuous.aestronglyMeasurable.comp_snd)
        · filter_upwards with ⟨ξ, x⟩
          simp only [Function.uncurry_apply_pair, norm_mul]
          have h_exp_norm : ‖Complex.exp (-(↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I))‖ = 1 := by
            rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
          rw [h_exp_norm, one_mul, norm_star,
            Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
      calc ∫ ξ : ℝ, star (g ξ) * ∫ x : ℝ,
              Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) • ψ x
          = ∫ ξ : ℝ, ∫ x : ℝ,
              star (g ξ) * (Complex.exp (-(↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I)) * ψ x) := by
              refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
              dsimp only
              rw [← integral_const_mul]
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [smul_eq_mul, real_inner_comm]
              congr 2
              simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul]
        _ = ∫ x : ℝ, ∫ ξ : ℝ,
              star (g ξ) * (Complex.exp (-(↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I)) * ψ x) :=
              integral_integral_swap h_prod_int
        _ = ∫ x : ℝ, star (∫ ξ : ℝ,
              Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) • g ξ) * ψ x := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              have h_conj_int : star (∫ ξ : ℝ,
                  Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) * g ξ) =
                  ∫ ξ : ℝ, star (Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) * g ξ) := by
                simp only [Complex.star_def, integral_conj]
              simp_rw [smul_eq_mul]
              rw [h_conj_int, ← integral_mul_const]
              refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
              dsimp only
              rw [star_mul, Complex.star_def, ← Complex.exp_conj]
              simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
              ring
    exact h1.trans (h2.trans (h3.trans h4))
  set h : ℝ → ℂ := fun x => ((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) x - 𝓕⁻ g x
  have hg1_mem : MemLp g 1 volume := memLp_one_iff_integrable.mpr hg1
  have h_cont_inv : Continuous (𝓕⁻ g) := by
    rw [← Real.Lp.fourierTransformInv_toLp hg1_mem]
    exact (Real.Lp.fourierTransformInv hg1_mem.toLp).continuous
  have h_ae_on_Icc : ∀ R : ℕ, ∀ᵐ x ∂volume, x ∈ Set.Icc (-(R : ℝ)) (R : ℝ) → h x = 0 := by
    intro R
    let bump : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by positivity, by linarith⟩
    let χ : ℝ → ℝ := bump
    have hχ_supp : HasCompactSupport χ := bump.hasCompactSupport
    have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := bump.contDiff
    let χh : ℝ → ℂ := fun x => (χ x : ℂ) * h x
    have h_f2 : MemLp ((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) 2 volume := Lp.memLp _
    have h_χh_mem : MemLp χh 2 volume := by
      have h_part1 : MemLp (fun x => (χ x : ℂ) * ((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) x) 2 volume := by
        refine h_f2.mono ?_ ?_
        · exact ((Complex.continuous_ofReal.comp hχ_smooth.continuous).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable _))
        · filter_upwards with x
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |χ x| ≤ 1 := by
            rw [abs_of_nonneg bump.nonneg]
            exact bump.le_one
          exact mul_le_of_le_one_left (norm_nonneg _) h1
      have h_part2 : MemLp (fun x => (χ x : ℂ) * (𝓕⁻ g x)) 2 volume := by
        have h_cont2 : Continuous (fun x => (χ x : ℂ) * (𝓕⁻ g x)) :=
          (Complex.continuous_ofReal.comp hχ_smooth.continuous).mul h_cont_inv
        have h_supp2 : HasCompactSupport (fun x => (χ x : ℂ) * (𝓕⁻ g x)) :=
          (hχ_supp.comp_left Complex.ofReal_zero).mul_right
        exact (h_cont2.memLp_of_hasCompactSupport h_supp2)
      have h_eq : ((fun x => (χ x : ℂ) * ((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) x) -
          (fun x => (χ x : ℂ) * (𝓕⁻ g x))) = χh := by
        ext x
        simp [χh, h, mul_sub]
      exact h_eq ▸ h_part1.sub h_part2
    have h_inner_zero : ∀ ψ : 𝓢(ℝ, ℂ), ⟪h_χh_mem.toLp χh, ψ.toLp 2 volume⟫_ℂ = 0 := by
      intro ψ
      let φ_fun : ℝ → ℂ := fun x => (χ x : ℂ) * (ψ x)
      have hφ_supp : HasCompactSupport φ_fun :=
        (hχ_supp.comp_left Complex.ofReal_zero).mul_right
      have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ_fun :=
        (Complex.ofRealCLM.contDiff.comp hχ_smooth).mul ψ.smooth'
      let φ : 𝓢(ℝ, ℂ) := hφ_supp.toSchwartzMap hφ_smooth
      have h_eq_L2 : ⟪h_χh_mem.toLp χh, ψ.toLp 2 volume⟫_ℂ =
          (∫ x : ℝ, star (((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) x) * φ x) -
            (∫ x : ℝ, star (𝓕⁻ g x) * φ x) := by
        rw [L2.inner_def]
        have h_int1 : Integrable (fun x : ℝ => star (((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) x) * φ x) volume := by
          have h_mem1 : MemLp ((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) 2 volume := Lp.memLp _
          exact (h_mem1.norm.integrable_mul (φ.memLp 2 (by norm_num) volume).norm).mono
            (h_mem1.aestronglyMeasurable.star.mul φ.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x => by simp [norm_mul])
        have h_int2 : Integrable (fun x : ℝ => star (𝓕⁻ g x) * φ x) volume := by
          have h_bdd : ∃ C, ∀ x, ‖star (𝓕⁻ g x)‖ ≤ C := by
            refine ⟨∫ ξ, ‖g ξ‖, fun x => ?_⟩
            rw [norm_star, Real.fourierInv_eq']
            calc ‖∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) • g ξ‖
                ≤ ∫ ξ : ℝ, ‖Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) • g ξ‖ :=
                  norm_integral_le_integral_norm _
              _ = ∫ ξ : ℝ, ‖g ξ‖ := by
                  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                  dsimp only
                  rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          obtain ⟨C, hC⟩ := h_bdd
          have hC_nonneg : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
          exact (φ.integrable.norm.const_mul C).mono
            ((h_cont_inv.star.aestronglyMeasurable).mul φ.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hC_nonneg (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
        rw [← integral_sub h_int1 h_int2]
        refine integral_congr_ae ?_
        filter_upwards [h_χh_mem.coeFn_toLp, ψ.coeFn_toLp (p := 2) (by norm_num) volume] with x hx1 hx2
        simp only [RCLike.inner_apply, hx1, hx2, χh, h]
        change ψ x * star ((χ x : ℂ) * (((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) x - 𝓕⁻ g x)) =
          star (((𝓕⁻ (hg2.toLp g) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) x) * φ_fun x - star (𝓕⁻ g x) * φ_fun x
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, map_sub]
        dsimp [φ_fun]
        ring
      rw [h_eq_L2, h_inner_eq φ, sub_self]
    have h_toLp_zero : h_χh_mem.toLp χh = 0 :=
      lp_zero_of_inner_schwartz_zero (h_χh_mem.toLp χh) h_inner_zero
    have h_ae_zero : χh =ᵐ[volume] 0 := by
      filter_upwards [h_χh_mem.coeFn_toLp, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with x hx hx0
      rw [h_toLp_zero, hx0] at hx
      exact hx.symm
    filter_upwards [h_ae_zero] with x hx h_mem
    have h_one : χ x = 1 := by
      apply bump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h_mem.1], by linarith [h_mem.2]⟩
    dsimp [χh] at hx
    rw [h_one, Complex.ofReal_one, one_mul] at hx
    exact hx
  have h_ae_all : ∀ᵐ x ∂volume, h x = 0 := by
    have h_all : ∀ᵐ x ∂volume, ∀ R : ℕ, x ∈ Set.Icc (-(R : ℝ)) (R : ℝ) → h x = 0 :=
      ae_all_iff.mpr h_ae_on_Icc
    filter_upwards [h_all] with x hx
    obtain ⟨R, hR⟩ := exists_nat_ge |x|
    apply hx R
    rw [Set.mem_Icc, ← abs_le]
    exact hR
  filter_upwards [h_ae_all] with x hx
  exact sub_eq_zero.mp hx

end Helpers

section MainTheorems

/-- **Holomorphicity of the Laplace-Fourier extension**: for any `f ∈ L²(ℝ)`,
`F(z) = ∫_{ξ ≥ 0} (𝓕 f)(ξ) exp(2π i ξ z) dξ` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem laplaceFourierExt_differentiableOn (f : Lp (α := ℝ) ℂ 2) :
    DifferentiableOn ℂ (laplaceFourierExt f) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.im := hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  -- Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on `Metric.ball z₀ (z₀.im / 2)`
  let r : ℝ := z₀.im / 2
  have hr_pos : 0 < r := by positivity
  let s : Set ℂ := Metric.ball z₀ r
  have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr_pos
  let F : ℂ → ℝ → ℂ := fun z ξ =>
    ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * z)
  let F' : ℂ → ℝ → ℂ := fun z ξ =>
    (2 * Real.pi * Complex.I * ξ) * ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ *
      Complex.exp (2 * Real.pi * Complex.I * ξ * z)
  let c : ℝ := 2 * Real.pi * r
  have hc_pos : 0 < c := by positivity
  let bound : ℝ → ℝ := fun ξ =>
    (2 * Real.pi) * ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ *
      Set.indicator (Set.Ici (0 : ℝ)) (fun ξ => ξ * Real.exp (-c * ξ)) ξ
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Set.Ici (0 : ℝ))) := by
    refine Eventually.of_forall fun z => ?_
    exact ((Lp.aestronglyMeasurable (𝓕 f : Lp (α := ℝ) ℂ 2 volume)).restrict).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Ici (0 : ℝ))) := by
    have h_mem := (integrable_and_memLp_damped f hz₀_pos).1
    have h_meas : AEStronglyMeasurable (F z₀) (volume.restrict (Set.Ici (0 : ℝ))) :=
      ((Lp.aestronglyMeasurable (𝓕 f : Lp (α := ℝ) ℂ 2 volume)).restrict).mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
    refine h_mem.restrict.mono h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ
    simp only [F, Set.indicator_of_mem hξ, norm_mul]
    have h_exp1 : ‖Complex.exp (2 * Real.pi * Complex.I * ↑ξ * z₀)‖ =
        Real.exp (-(2 * Real.pi * z₀.im) * ξ) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have h_exp2 : ‖Complex.exp (-2 * Real.pi * z₀.im * ↑ξ)‖ =
        Real.exp (-(2 * Real.pi * z₀.im) * ξ) := by
      rw [Complex.norm_exp]
      congr 1
      have h_re : (-2 * Real.pi * z₀.im * (ξ : ℂ)).re = -(2 * Real.pi * z₀.im) * ξ := by
        simp [Complex.mul_re]
      exact h_re
    rw [h_exp1, h_exp2]
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ici (0 : ℝ))) := by
    refine (((((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (𝓕 f : Lp (α := ℝ) ℂ 2 volume))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)).restrict
  have h_bound : ∀ᵐ ξ ∂(volume.restrict (Set.Ici (0 : ℝ))), ∀ z ∈ s, ‖F' z ξ‖ ≤ bound ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ z hz
    have hz_im : r < z.im := by
      have h_dist : |z.im - z₀.im| < r := by
        calc |z.im - z₀.im| = |(z - z₀).im| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
          _ < r := mem_ball_iff_norm.mp hz
      rw [abs_lt] at h_dist
      dsimp [r] at h_dist ⊢
      linarith
    have hξ0 : 0 ≤ ξ := hξ
    simp only [F', bound, Set.indicator_of_mem hξ]
    rw [norm_mul, norm_mul]
    have h_norm_coeff : ‖(2 * Real.pi * Complex.I * ↑ξ : ℂ)‖ = 2 * Real.pi * ξ := by
      rw [show (2 * Real.pi * Complex.I * ↑ξ : ℂ) = ↑(2 * Real.pi * ξ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h_norm_exp : ‖Complex.exp (2 * Real.pi * Complex.I * ↑ξ * z)‖ =
        Real.exp (-(2 * Real.pi * z.im) * ξ) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]; ring
    rw [h_norm_coeff, h_norm_exp]
    have h_exp_le : Real.exp (-(2 * Real.pi * z.im) * ξ) ≤ Real.exp (-c * ξ) := by
      refine Real.exp_le_exp.mpr ?_
      have : 2 * Real.pi * r * ξ ≤ 2 * Real.pi * z.im * ξ := by
        have : 0 ≤ 2 * Real.pi * ξ := by positivity
        nlinarith
      linarith [show c = 2 * Real.pi * r from rfl]
    calc 2 * Real.pi * ξ * ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ * Real.exp (-(2 * Real.pi * z.im) * ξ)
        ≤ 2 * Real.pi * ξ * ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ * Real.exp (-c * ξ) := by gcongr
      _ = 2 * Real.pi * ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ * (ξ * Real.exp (-c * ξ)) := by ring
  have h_bound_int : Integrable bound (volume.restrict (Set.Ici (0 : ℝ))) := by
    have h_mul := (Lp.memLp (𝓕 f : Lp (α := ℝ) ℂ 2 volume)).norm.integrable_mul (memLp_mul_exp_neg_on_Ici hc_pos)
    exact (h_mul.const_mul (2 * Real.pi)).restrict.congr (Eventually.of_forall fun ξ => by
      simp [bound, mul_assoc])
  have h_deriv : ∀ᵐ ξ ∂(volume.restrict (Set.Ici (0 : ℝ))),
      ∀ z ∈ s, HasDerivAt (fun w => F w ξ) (F' z ξ) z := by
    filter_upwards with ξ z _
    have h_lin : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * ↑ξ * w)
        (2 * Real.pi * Complex.I * ↑ξ) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * ↑ξ)
    have h_exp := (Complex.hasDerivAt_exp (2 * Real.pi * Complex.I * ↑ξ * z)).comp z h_lin
    exact (h_exp.const_mul (((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound h_bound_int h_deriv).2.differentiableAt

private lemma norm_sq_Lp_eq_integral (g : Lp (α := ℝ) ℂ 2) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖(g : ℝ → ℂ) x‖ ^ 2 := by
  have h : ⟪g, g⟫_ℂ = ∫ x : ℝ, ⟪(g : ℝ → ℂ) x, (g : ℝ → ℂ) x⟫_ℂ := L2.inner_def g g
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  have h_eq_integrand : (fun x : ℝ => ⟪(g : ℝ → ℂ) x, (g : ℝ → ℂ) x⟫_ℂ) =
      fun x : ℝ => RCLike.ofReal (‖(g : ℝ → ℂ) x‖ ^ 2) := by
    ext x
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((g : ℝ → ℂ) x), ← map_pow]
  rw [h_eq_integrand, integral_ofReal] at h
  exact_mod_cast h

private lemma memLp_norm_sq_integrable {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    Integrable (fun x : ℝ => ‖g x‖ ^ 2) volume := by
  exact (hg.norm.integrable_mul hg.norm).congr (Eventually.of_forall fun x => (sq _).symm)

private lemma laplaceFourierExt_eq_ae_fourierInv (f : Lp (α := ℝ) ℂ 2) {y : ℝ} (hy : 0 < y) :
    (fun x : ℝ => laplaceFourierExt f (x + y * Complex.I)) =ᵐ[volume]
      ((𝓕⁻ ((integrable_and_memLp_damped f hy).2.toLp _) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) := by
  let g : ℝ → ℂ := Set.indicator (Set.Ici (0 : ℝ))
    (fun ξ : ℝ => ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ * Complex.exp (-2 * Real.pi * y * ξ))
  have h_eq_pt : ∀ x : ℝ, laplaceFourierExt f (x + y * Complex.I) = 𝓕⁻ g x := by
    intro x
    rw [laplaceFourierExt, Real.fourierInv_eq']
    rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ Set.Ici (0 : ℝ)
    · simp only [Set.indicator_of_mem hξ, g, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [Set.indicator_of_notMem hξ, g]
  filter_upwards [fourierInv_Lp_eq_ae_of_integrable (integrable_and_memLp_damped f hy).1
      (integrable_and_memLp_damped f hy).2] with x hx
  rw [h_eq_pt x, hx]

/-- **Hardy norm bound on horizontal lines**: for `f ∈ L²(ℝ)` with `𝓕 f` supported on `[0, ∞)`
and `y > 0`, `x ↦ F(x + i y)` belongs to `L²(ℝ)` and `∫ |F(x + i y)|² dx ≤ ∫ |f(x)|² dx`. -/
theorem laplaceFourierExt_memLp_and_norm_le (f : Lp (α := ℝ) ℂ 2)
    (_h_supp : ∀ᵐ ξ ∂volume, ξ < 0 → ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ = 0) {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ => laplaceFourierExt f (x + y * Complex.I)) 2 volume ∧
      ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I)‖ ^ 2 ≤ ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 := by
  let g : ℝ → ℂ := Set.indicator (Set.Ici (0 : ℝ))
    (fun ξ : ℝ => ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ * Complex.exp (-2 * Real.pi * y * ξ))
  have hg2 := (integrable_and_memLp_damped f hy).2
  let G : Lp (α := ℝ) ℂ 2 volume := hg2.toLp g
  have h_ae := laplaceFourierExt_eq_ae_fourierInv f hy
  have h_mem : MemLp (fun x : ℝ => laplaceFourierExt f (x + y * Complex.I)) 2 volume :=
    (Lp.memLp (𝓕⁻ G : Lp (α := ℝ) ℂ 2 volume)).ae_eq h_ae.symm
  refine ⟨h_mem, ?_⟩
  have h_int_eq : ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I)‖ ^ 2 =
      ‖(𝓕⁻ G : Lp (α := ℝ) ℂ 2 volume)‖ ^ 2 := by
    rw [norm_sq_Lp_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [h_ae] with x hx
    rw [hx]
  have h_iso : ‖(𝓕⁻ G : Lp (α := ℝ) ℂ 2 volume)‖ = ‖G‖ := by
    have h1 := Lp.norm_fourier_eq (𝓕⁻ G : Lp (α := ℝ) ℂ 2 volume)
    rw [FourierInvPair.fourier_fourierInv_eq] at h1
    exact h1.symm
  have h_le_fhat : ‖G‖ ^ 2 ≤ ‖(𝓕 f : Lp (α := ℝ) ℂ 2 volume)‖ ^ 2 := by
    rw [norm_sq_Lp_eq_integral, norm_sq_Lp_eq_integral]
    refine integral_mono_ae ?_ ?_ ?_
    · exact memLp_norm_sq_integrable (Lp.memLp G)
    · exact memLp_norm_sq_integrable (Lp.memLp (𝓕 f : Lp (α := ℝ) ℂ 2 volume))
    · filter_upwards [hg2.coeFn_toLp] with ξ hξ
      rw [hξ]
      by_cases hξ_mem : ξ ∈ Set.Ici (0 : ℝ)
      · simp only [Set.indicator_of_mem hξ_mem, norm_mul]
        have h_exp_le : ‖Complex.exp (-2 * Real.pi * y * ↑ξ)‖ ≤ 1 := by
          rw [Complex.norm_exp]
          have : (-2 * Real.pi * y * ↑ξ : ℂ).re = -(2 * Real.pi * y) * ξ := by
            simp [mul_assoc]
          rw [this]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hξ_mem)
        have h1 : ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ * ‖Complex.exp (-2 * Real.pi * y * ↑ξ)‖ ≤ ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ :=
          mul_le_of_le_one_right (norm_nonneg _) h_exp_le
        exact pow_le_pow_left₀ (by positivity) h1 2
      · simp [Set.indicator_of_notMem hξ_mem]
  rw [h_int_eq, h_iso]
  calc ‖G‖ ^ 2 ≤ ‖(𝓕 f : Lp (α := ℝ) ℂ 2 volume)‖ ^ 2 := h_le_fhat
    _ = ‖f‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 := norm_sq_Lp_eq_integral f

/-- **`L²` boundary convergence**: for `f ∈ L²(ℝ)` with `𝓕 f` supported on `[0, ∞)`,
`∫ |F(x + i y) - f(x)|² dx → 0` as `y → 0⁺`. -/
theorem laplaceFourierExt_l2_tendsto (f : Lp (α := ℝ) ℂ 2)
    (h_supp : ∀ᵐ ξ ∂volume, ξ < 0 → ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ = 0) :
    Tendsto (fun y : ℝ => ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I) - (f : ℝ → ℂ) x‖ ^ 2)
      (𝓝[>] 0) (nhds 0) := by
  have h_eq_on : ∀ y : ℝ, 0 < y →
      ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I) - (f : ℝ → ℂ) x‖ ^ 2 =
      ∫ ξ : ℝ, ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 *
        (if 0 ≤ ξ then (1 - Real.exp (-(2 * Real.pi * y) * ξ)) ^ 2 else 0) := by
    intro y hy
    let g : ℝ → ℂ := Set.indicator (Set.Ici (0 : ℝ))
      (fun ξ : ℝ => ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ * Complex.exp (-2 * Real.pi * y * ξ))
    have hg2 := (integrable_and_memLp_damped f hy).2
    let G : Lp (α := ℝ) ℂ 2 volume := hg2.toLp g
    have h_ae := laplaceFourierExt_eq_ae_fourierInv f hy
    have h_l2_eq : ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I) - (f : ℝ → ℂ) x‖ ^ 2 =
        ‖(𝓕⁻ G : Lp (α := ℝ) ℂ 2 volume) - f‖ ^ 2 := by
      rw [norm_sq_Lp_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [h_ae, Lp.coeFn_sub (𝓕⁻ G : Lp (α := ℝ) ℂ 2 volume) f] with x hx1 hx2
      rw [hx2, Pi.sub_apply, hx1]
    have h_iso : ‖(𝓕⁻ G : Lp (α := ℝ) ℂ 2 volume) - f‖ = ‖G - (𝓕 f : Lp (α := ℝ) ℂ 2 volume)‖ := by
      have h1 : (𝓕 ((𝓕⁻ G : Lp (α := ℝ) ℂ 2 volume) - f) : Lp (α := ℝ) ℂ 2 volume) =
          G - (𝓕 f : Lp (α := ℝ) ℂ 2 volume) := by
        rw [FourierTransform.fourier_sub, FourierInvPair.fourier_fourierInv_eq]
      rw [← Lp.norm_fourier_eq ((𝓕⁻ G : Lp (α := ℝ) ℂ 2 volume) - f), h1]
    rw [h_l2_eq, h_iso, norm_sq_Lp_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub G (𝓕 f : Lp (α := ℝ) ℂ 2 volume), hg2.coeFn_toLp, h_supp] with ξ hξ1 hξ2 hξ3
    rw [hξ1, Pi.sub_apply, hξ2]
    by_cases hξ0 : 0 ≤ ξ
    · rw [Set.indicator_of_mem hξ0]
      simp only [hξ0, ↓reduceIte]
      have h_sub : ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ * Complex.exp (-2 * Real.pi * y * ↑ξ) - ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ =
          ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ * (Complex.exp (-2 * Real.pi * y * ↑ξ) - 1) := by ring
      rw [h_sub, norm_mul, mul_pow]
      congr 1
      have h_real : (Complex.exp (-2 * Real.pi * y * ↑ξ) - 1) =
          ↑(Real.exp (-(2 * Real.pi * y) * ξ) - 1) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp,
          show (-2 * Real.pi * y * ↑ξ : ℂ) = ↑(-(2 * Real.pi * y) * ξ) by push_cast; ring]
      rw [h_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    · have hξ_lt : ξ < 0 := not_le.mp hξ0
      have hξ_nmem : ξ ∉ Set.Ici (0 : ℝ) := hξ0
      rw [Set.indicator_of_notMem hξ_nmem, hξ3 hξ_lt]
      simp [hξ0]
  have h_dom_tendsto : Tendsto (fun y : ℝ => ∫ ξ : ℝ, ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 *
      (if 0 ≤ ξ then (1 - Real.exp (-(2 * Real.pi * y) * ξ)) ^ 2 else 0)) (𝓝[>] 0) (nhds 0) := by
    have h0 : Tendsto (fun y : ℝ => ∫ ξ : ℝ, ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 *
        (if 0 ≤ ξ then (1 - Real.exp (-(2 * Real.pi * y) * ξ)) ^ 2 else 0))
        (𝓝[>] 0) (nhds (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) ?_ ?_ ?_ ?_
      · refine eventually_nhdsWithin_of_forall fun y _ => ?_
        refine ((memLp_norm_sq_integrable (Lp.memLp (𝓕 f : Lp (α := ℝ) ℂ 2 volume))).aestronglyMeasurable).mul ?_
        exact (((by fun_prop : Continuous (fun ξ : ℝ => (1 - Real.exp (-(2 * Real.pi * y) * ξ)) ^ 2)).aestronglyMeasurable).indicator measurableSet_Ici).congr
          (Eventually.of_forall fun ξ => by
            by_cases hξ : 0 ≤ ξ
            · rw [Set.indicator_of_mem hξ]; dsimp; simp only [hξ, ↓reduceIte]
            · rw [Set.indicator_of_notMem hξ]; dsimp; simp only [hξ, ↓reduceIte])
      · refine eventually_nhdsWithin_of_forall fun y hy => Eventually.of_forall fun ξ => ?_
        have hy0 : 0 < y := hy
        by_cases hξ : 0 ≤ ξ
        · simp only [hξ, ↓reduceIte]
          have h_exp_le : Real.exp (-(2 * Real.pi * y) * ξ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hξ)
          have h_exp_pos : 0 ≤ Real.exp (-(2 * Real.pi * y) * ξ) := (Real.exp_pos _).le
          have h_sq_le : (1 - Real.exp (-(2 * Real.pi * y) * ξ)) ^ 2 ≤ 1 := by nlinarith
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact mul_le_of_le_one_right (sq_nonneg _) h_sq_le
        · simp [hξ]
      · exact memLp_norm_sq_integrable (Lp.memLp (𝓕 f : Lp (α := ℝ) ℂ 2 volume))
      · refine Eventually.of_forall fun ξ => ?_
        by_cases hξ : 0 ≤ ξ
        · simp only [hξ, ↓reduceIte]
          have h_lim : Tendsto (fun y : ℝ => ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 *
              (1 - Real.exp (-(2 * Real.pi * y) * ξ)) ^ 2) (𝓝[>] 0) (nhds 0) := by
            have h_cont : Continuous (fun y : ℝ => ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 *
                (1 - Real.exp (-(2 * Real.pi * y) * ξ)) ^ 2) := by fun_prop
            have h_at0 : ‖((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 * (1 - Real.exp (-(2 * Real.pi * 0) * ξ)) ^ 2 = 0 := by
              simp
            simpa [h_at0] using (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds
          exact h_lim
        · simp [hξ]
    simpa using h0
  refine h_dom_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (h_eq_on y hy).symm

/-- **Hardy norm supremum identity**: for `f ∈ L²(ℝ)` with `𝓕 f` supported on `[0, ∞)`,
`⨆ (y : ℝ) (_ : 0 < y), ∫ |F(x + i y)|² dx = ∫ |f(x)|² dx`. -/
theorem laplaceFourierExt_iSup_l2 (f : Lp (α := ℝ) ℂ 2)
    (h_supp : ∀ᵐ ξ ∂volume, ξ < 0 → ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ = 0) :
    (⨆ (y : ℝ) (_ : 0 < y), ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I)‖ ^ 2) =
      ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun y => ?_
    by_cases hy : 0 < y
    · rw [ciSup_pos hy]
      exact (laplaceFourierExt_memLp_and_norm_le f h_supp hy).2
    · simp [hy]
      exact integral_nonneg fun _ => sq_nonneg _
  · -- Lower bound: `‖F_y‖_{L²} ≥ ‖f‖_{L²} - ‖F_y - f‖_{L²} → ‖f‖_{L²}` as `y → 0⁺`.
    by_contra h_lt
    push Not at h_lt
    set S := ⨆ (y : ℝ) (_ : 0 < y), ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I)‖ ^ 2
    set I := ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2
    have hS_nonneg : 0 ≤ S := by
      have h1 := (laplaceFourierExt_memLp_and_norm_le f h_supp zero_lt_one).1
      have h_le : ∫ x : ℝ, ‖laplaceFourierExt f (x + (1 : ℝ) * Complex.I)‖ ^ 2 ≤ S := by
        refine le_ciSup ?_ 1 |>.trans' ?_
        · refine ⟨I, Set.forall_mem_range.mpr fun y => ?_⟩
          by_cases hy : 0 < y
          · rw [ciSup_pos hy]; exact (laplaceFourierExt_memLp_and_norm_le f h_supp hy).2
          · simp [hy]; exact integral_nonneg fun x => sq_nonneg _
        · rw [ciSup_pos zero_lt_one]
      exact le_trans (integral_nonneg fun x => sq_nonneg _) h_le
    have h_diff_pos : 0 < Real.sqrt I - Real.sqrt S := by
      have hI_pos : 0 < I := lt_of_le_of_lt hS_nonneg h_lt
      exact sub_pos.mpr (Real.sqrt_lt_sqrt hS_nonneg h_lt)
    have h_tend := laplaceFourierExt_l2_tendsto f h_supp
    rw [Metric.tendsto_nhdsWithin_nhds] at h_tend
    obtain ⟨δ, hδ_pos, hδ⟩ := h_tend ((Real.sqrt I - Real.sqrt S) ^ 2) (sq_pos_of_pos h_diff_pos)
    set y : ℝ := min 1 (δ / 2)
    have hy_pos : 0 < y := lt_min zero_lt_one (div_pos hδ_pos (by norm_num))
    have hy_dist : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h_l2_small := hδ hy_pos hy_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h_l2_small
    -- Triangle inequality in `L²`: `‖f‖ ≤ ‖F_y‖ + ‖F_y - f‖`
    let Fy_mem := (laplaceFourierExt_memLp_and_norm_le f h_supp hy_pos).1
    let Fy_Lp := Fy_mem.toLp (fun x : ℝ => laplaceFourierExt f (x + y * Complex.I))
    have h_tri : ‖f‖ ≤ ‖Fy_Lp‖ + ‖Fy_Lp - f‖ := by
      calc ‖f‖ = ‖Fy_Lp - (Fy_Lp - f)‖ := by congr 1; abel
        _ ≤ ‖Fy_Lp‖ + ‖Fy_Lp - f‖ := norm_sub_le _ _
    have h_norm_f : ‖f‖ = Real.sqrt I := by
      rw [← Real.sqrt_sq (norm_nonneg f), norm_sq_Lp_eq_integral]
    have h_norm_Fy : ‖Fy_Lp‖ ^ 2 ≤ S := by
      have h_eq : ‖Fy_Lp‖ ^ 2 = ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I)‖ ^ 2 := by
        rw [norm_sq_Lp_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Fy_mem.coeFn_toLp] with x hx
        rw [hx]
      rw [h_eq]
      refine le_trans ?_ (le_ciSup (f := fun t : ℝ =>
          ⨆ (_ : 0 < t), ∫ x : ℝ, ‖laplaceFourierExt f (x + t * Complex.I)‖ ^ 2) ?_ y)
      · rw [ciSup_pos hy_pos]
      · refine ⟨I, Set.forall_mem_range.mpr fun t => ?_⟩
        by_cases ht : 0 < t
        · rw [ciSup_pos ht]; exact (laplaceFourierExt_memLp_and_norm_le f h_supp ht).2
        · simp [ht]; exact integral_nonneg fun _ => sq_nonneg _
    have h_norm_Fy_le : ‖Fy_Lp‖ ≤ Real.sqrt S := by
      rw [← Real.sqrt_sq (norm_nonneg Fy_Lp)]
      exact Real.sqrt_le_sqrt h_norm_Fy
    have h_norm_diff_sq : ‖Fy_Lp - f‖ ^ 2 =
        ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I) - (f : ℝ → ℂ) x‖ ^ 2 := by
      rw [norm_sq_Lp_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub Fy_Lp f, Fy_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have h_norm_diff_lt : ‖Fy_Lp - f‖ < Real.sqrt I - Real.sqrt S := by
      rw [← Real.sqrt_sq (norm_nonneg (Fy_Lp - f)), h_norm_diff_sq]
      rw [← Real.sqrt_sq h_diff_pos.le]
      exact Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) h_l2_small
    linarith

/-- **Kramers–Kronig / Hilbert-transform multiplier identity**: if `𝓕 f` vanishes a.e. on
`(-∞, 0)`, then `(𝓕 f)(ξ) = ((1 + sgn(ξ)) / 2) * (𝓕 f)(ξ)` for a.e. `ξ ∈ ℝ`. -/
theorem kramers_kronig_multiplier (f : Lp (α := ℝ) ℂ 2)
    (h_supp : ∀ᵐ ξ ∂volume, ξ < 0 → ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ = 0) :
    ∀ᵐ ξ ∂volume, ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ = (((1 + Real.sign ξ) / 2 : ℝ) : ℂ) * ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ := by
  have h_ne_zero : ∀ᵐ ξ ∂volume, (ξ : ℝ) ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h_supp, h_ne_zero] with ξ hξ hξ0
  rcases lt_or_gt_of_ne hξ0 with hlt | hgt
  · rw [hξ hlt, mul_zero]
  · simp [Real.sign_of_pos hgt]

/-- **Titchmarsh's theorem** (`Q685437`): for `f ∈ L²(ℝ)` whose Fourier transform `𝓕 f`
vanishes a.e. on `(-∞, 0)`, the Laplace-Fourier extension
`F(z) = ∫_{ξ ≥ 0} (𝓕 f)(ξ) e^{2π i ξ z} dξ`:
1. is holomorphic on `{z : ℂ | 0 < z.im}`,
2. satisfies `⨆ y > 0, ∫ |F(x + i y)|² dx = ∫ |f(x)|² dx`,
3. converges to `f` in `L²(ℝ)` as `y → 0⁺`, and
4. satisfies `(𝓕 f)(ξ) = ((1 + sgn(ξ)) / 2) * (𝓕 f)(ξ)` a.e. -/
theorem titchmarsh_theorem (f : Lp (α := ℝ) ℂ 2)
    (h_supp : ∀ᵐ ξ ∂volume, ξ < 0 → ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ = 0) :
    DifferentiableOn ℂ (laplaceFourierExt f) {z : ℂ | 0 < z.im} ∧
    ((⨆ (y : ℝ) (_ : 0 < y), ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I)‖ ^ 2) =
      ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2) ∧
    Tendsto (fun y : ℝ => ∫ x : ℝ, ‖laplaceFourierExt f (x + y * Complex.I) - (f : ℝ → ℂ) x‖ ^ 2)
      (𝓝[>] 0) (nhds 0) ∧
    (∀ᵐ ξ ∂volume, ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ = (((1 + Real.sign ξ) / 2 : ℝ) : ℂ) * ((𝓕 f : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ) :=
  ⟨laplaceFourierExt_differentiableOn f,
   laplaceFourierExt_iSup_l2 f h_supp,
   laplaceFourierExt_l2_tendsto f h_supp,
   kramers_kronig_multiplier f h_supp⟩

end MainTheorems

end TitchmarshHardy

