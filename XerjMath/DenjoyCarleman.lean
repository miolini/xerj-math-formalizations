/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Denjoy-Carleman Theorem

This file formalizes the Denjoy-Carleman theorem on quasi-analytic classes `C^M`:
* `DenjoyCarleman.nonQuasiAnalytic_of_summable`: If `a_k > 0` and `∑ a_k < ∞`, we construct a
  nonzero compactly supported smooth function `f : ℝ → ℝ` via infinite convolution of scaled
  indicator functions satisfying `|f^{(k)}(x)| ≤ (1/2) ∏_{j < k} a_j⁻¹`. In particular, when
  `∑ M_k / M_{k+1} < ∞`, the class `C^M` is not quasi-analytic.
* `DenjoyCarleman.quasiAnalytic_of_not_summable`: Carleman's quasi-analyticity theorem: if `M`
  is positive, log-convex, and `∑ M_k / M_{k+1} = ∞`, then any `f ∈ C^M` vanishing to infinite
  order at a point `x₀` vanishes identically.
* `DenjoyCarleman.denjoy_carleman`: Equivalence of quasi-analyticity of `C^M` and divergence of
  `∑ M_k / M_{k+1}` for positive log-convex sequences `M`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace DenjoyCarleman

section DenjoyCarlemanDefs

/-- A smooth function `f : ℝ → ℝ` belongs to the Denjoy-Carleman class `C^M` if there exist
constants `C > 0` and `A > 0` such that `|iteratedDeriv k f x| ≤ C * A ^ k * M k` for all
`k : ℕ` and `x : ℝ`. -/
def InDenjoyCarlemanClass (M : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k f x| ≤ C * A ^ k * M k

/-- A Denjoy-Carleman class `C^M` is quasi-analytic if every function in `C^M` whose derivatives
of all orders vanish at some point `x₀` is identically zero. -/
def IsQuasiAnalytic (M : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, InDenjoyCarlemanClass M f →
    (∃ x₀ : ℝ, ∀ k : ℕ, iteratedDeriv k f x₀ = 0) → ∀ x : ℝ, f x = 0

/-- A sequence `M : ℕ → ℝ` is log-convex if `M (k + 1) ^ 2 ≤ M k * M (k + 2)` for all `k`. -/
def LogConvex (M : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, M (k + 1) ^ 2 ≤ M k * M (k + 2)

end DenjoyCarlemanDefs

section NonQuasiAnalytic

/-- Base indicator density on `[-1, 1]`. -/
private noncomputable def bump0 (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 1 / 2 else 0

private lemma bump0_nonneg (x : ℝ) : 0 ≤ bump0 x := by
  unfold bump0
  split_ifs <;> norm_num

private lemma bump0_le (x : ℝ) : bump0 x ≤ 1 / 2 := by
  unfold bump0
  split_ifs <;> norm_num

private lemma bump0_support {x : ℝ} (hx : 1 < |x|) : bump0 x = 0 := by
  unfold bump0
  simp [not_le.mpr hx]

private lemma bump0_integrable : Integrable bump0 := by
  have h_eq : bump0 = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 / 2 : ℝ)) := by
    ext x
    simp only [bump0, Set.indicator_apply, Set.mem_Icc, abs_le]
  rw [h_eq]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma bump0_integral : ∫ x, bump0 x = 1 := by
  have h_eq : bump0 = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 / 2 : ℝ)) := by
    ext x
    simp only [bump0, Set.indicator_apply, Set.mem_Icc, abs_le]
  rw [h_eq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Measure.real_def, Real.volume_Icc]
  norm_num

/-- Smoothing convolution operator with the normalized indicator on `[-δ, δ]`. -/
private noncomputable def smoothStep (δ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * δ)) * ∫ t in (x - δ)..(x + δ), g t

private lemma smoothStep_nonneg {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t)
    (_hg_int : ∀ a b, IntervalIntegrable g volume a b) (x : ℝ) :
    0 ≤ smoothStep δ g x := by
  unfold smoothStep
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => hg t)

private lemma smoothStep_bound {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} {B : ℝ}
    (hg : ∀ t, |g t| ≤ B) (hg_int : ∀ a b, IntervalIntegrable g volume a b) (x : ℝ) :
    |smoothStep δ g x| ≤ B := by
  unfold smoothStep
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * δ))]
  have h_int_le : |∫ t in (x - δ)..(x + δ), g t| ≤ B * (2 * δ) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := x - δ) (b := x + δ) (f := g) (by linarith)
    simp only [Real.norm_eq_abs] at h1
    have h2 : ∫ t in (x - δ)..(x + δ), |g t| ≤ ∫ _ in (x - δ)..(x + δ), B :=
      intervalIntegral.integral_mono_on (by linarith) (hg_int _ _).abs intervalIntegrable_const
        (fun t _ => hg t)
    rw [intervalIntegral.integral_const, smul_eq_mul, show x + δ - (x - δ) = 2 * δ by ring] at h2
    linarith
  calc (1 / (2 * δ)) * |∫ t in (x - δ)..(x + δ), g t|
    _ ≤ (1 / (2 * δ)) * (B * (2 * δ)) := mul_le_mul_of_nonneg_left h_int_le (by positivity)
    _ = B := by field_simp

private lemma smoothStep_support {δ R : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t, R < |t| → g t = 0) {x : ℝ} (hx : R + |δ| < |x|) :
    smoothStep δ g x = 0 := by
  unfold smoothStep
  have h_zero : ∫ t in (x - δ)..(x + δ), g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [Set.mem_uIcc] at ht
    have h_dist : |x - t| ≤ |δ| := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le δ, le_abs_self δ]
    have h_abs_t : R < |t| := by
      have := abs_sub_abs_le_abs_sub x t
      linarith
    exact hg t h_abs_t
  rw [h_zero, mul_zero]

private lemma smoothStep_hasDerivAt_of_continuous {δ : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (x : ℝ) :
    HasDerivAt (smoothStep δ g) ((g (x + δ) - g (x - δ)) / (2 * δ)) x := by
  have h_hi : HasDerivAt (fun y => ∫ t in (0 : ℝ)..(y + δ), g t) (g (x + δ)) x := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 (x + δ)) (hg.stronglyMeasurableAtFilter volume (𝓝 (x + δ)))
      hg.continuousAt
    simpa [Function.comp_def] using h1.comp x ((hasDerivAt_id x).add_const δ)
  have h_lo : HasDerivAt (fun y => ∫ t in (0 : ℝ)..(y - δ), g t) (g (x - δ)) x := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 (x - δ)) (hg.stronglyMeasurableAtFilter volume (𝓝 (x - δ)))
      hg.continuousAt
    simpa [Function.comp_def] using h1.comp x ((hasDerivAt_id x).sub_const δ)
  have h_sub := h_hi.sub h_lo
  have h_eq : (fun y => (1 / (2 * δ)) * ((∫ t in (0 : ℝ)..(y + δ), g t) -
      ∫ t in (0 : ℝ)..(y - δ), g t)) = smoothStep δ g := by
    ext y
    unfold smoothStep
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
  rw [← h_eq]
  simpa [div_eq_mul_inv, mul_comm] using h_sub.const_mul (1 / (2 * δ))

private lemma smoothStep_contDiff_succ {δ : ℝ} (_hδ : 0 < δ) {k : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ k g) :
    ContDiff ℝ (k + 1) (smoothStep δ g) ∧
    ∀ x, deriv (smoothStep δ g) x = (g (x + δ) - g (x - δ)) / (2 * δ) := by
  have h_cont : Continuous g := hg.continuous
  have h_deriv : ∀ x, deriv (smoothStep δ g) x = (g (x + δ) - g (x - δ)) / (2 * δ) :=
    fun x => (smoothStep_hasDerivAt_of_continuous h_cont x).deriv
  refine ⟨?_, h_deriv⟩
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x => (smoothStep_hasDerivAt_of_continuous h_cont x).differentiableAt,
    fun h => absurd h (by simp), ?_⟩
  have h_eq : deriv (smoothStep δ g) = fun x => (g (x + δ) - g (x - δ)) / (2 * δ) :=
    funext h_deriv
  rw [h_eq]
  have h1 : ContDiff ℝ k (fun x => g (x + δ)) := hg.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ k (fun x => g (x - δ)) := hg.comp (contDiff_id.sub contDiff_const)
  exact (h1.sub h2).div_const (2 * δ)

private lemma smoothStep_iteratedDeriv_succ {δ : ℝ} (hδ : 0 < δ) {k : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ k g) (x : ℝ) :
    iteratedDeriv (k + 1) (smoothStep δ g) x =
      (iteratedDeriv k g (x + δ) - iteratedDeriv k g (x - δ)) / (2 * δ) := by
  rw [iteratedDeriv_succ']
  have h_eq : deriv (smoothStep δ g) = fun y => (g (y + δ) - g (y - δ)) / (2 * δ) :=
    funext (smoothStep_contDiff_succ hδ hg).2
  rw [h_eq]
  have h1 : ContDiff ℝ k (fun y => g (y + δ)) := hg.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ k (fun y => g (y - δ)) := hg.comp (contDiff_id.sub contDiff_const)
  have h_div : (fun y => (g (y + δ) - g (y - δ)) / (2 * δ)) =
      (1 / (2 * δ)) • (fun y => g (y + δ) - g (y - δ)) := by
    ext y; simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have h_sub_eq : iteratedDeriv k (fun y => g (y + δ) - g (y - δ)) x =
      iteratedDeriv k (fun y => g (y + δ)) x - iteratedDeriv k (fun y => g (y - δ)) x :=
    iteratedDeriv_sub h1.contDiffAt h2.contDiffAt
  rw [h_div, iteratedDeriv_const_smul_field, h_sub_eq]
  have h_add : iteratedDeriv k (fun y => g (y + δ)) x = iteratedDeriv k g (x + δ) :=
    congrFun (iteratedDeriv_comp_add_const k g δ) x
  have h_sub : iteratedDeriv k (fun y => g (y - δ)) x = iteratedDeriv k g (x - δ) := by
    simpa [sub_eq_add_neg] using congrFun (iteratedDeriv_comp_add_const k g (-δ)) x
  rw [h_add, h_sub, smul_eq_mul, div_eq_mul_inv]
  ring

private lemma smoothStep_iteratedDeriv_comm {δ : ℝ} (hδ : 0 < δ) {m k : ℕ} (hmk : m ≤ k)
    {g : ℝ → ℝ} (hg : ContDiff ℝ k g) (x : ℝ) :
    iteratedDeriv m (smoothStep δ g) x = smoothStep δ (iteratedDeriv m g) x := by
  induction m generalizing k g x with
  | zero => simp
  | succ m ih =>
    have hk1 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hk1_le : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ k)
    have h_deriv_eq : deriv (smoothStep δ g) = smoothStep δ (deriv g) := by
      ext y
      rw [(smoothStep_contDiff_succ hδ hg).2]
      unfold smoothStep
      have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := y - δ) (b := y + δ)
        (fun t _ => (hg.differentiable hk1 t).hasDerivAt)
        ((hg.continuous_deriv hk1_le).intervalIntegrable _ _)
      rw [h_int]
      ring
    have h_m1 : ((m : WithTop ℕ∞) + 1) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hmk
    have h_deriv_g : ContDiff ℝ m (deriv g) :=
      (contDiff_succ_iff_deriv.mp (hg.of_le h_m1)).2.2
    rw [iteratedDeriv_succ', h_deriv_eq, ih (le_refl m) h_deriv_g, ← iteratedDeriv_succ']

private lemma smoothStep_diff_le {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} {B₁ : ℝ}
    (hg : Differentiable ℝ g) (hg' : ∀ t, |deriv g t| ≤ B₁) (x : ℝ) :
    |smoothStep δ g x - g x| ≤ δ * B₁ := by
  unfold smoothStep
  have h_eq : (1 / (2 * δ)) * (∫ t in (x - δ)..(x + δ), g t) - g x =
      (1 / (2 * δ)) * ∫ t in (x - δ)..(x + δ), (g t - g x) := by
    rw [intervalIntegral.integral_sub (hg.continuous.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      show x + δ - (x - δ) = 2 * δ by ring]
    field_simp
  rw [h_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * δ))]
  have h_int_le : |∫ t in (x - δ)..(x + δ), (g t - g x)| ≤ (δ * B₁) * (2 * δ) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := x - δ) (b := x + δ)
      (f := fun t => g t - g x) (by linarith)
    simp only [Real.norm_eq_abs] at h1
    have h_pt : ∀ t ∈ Set.Icc (x - δ) (x + δ), |g t - g x| ≤ δ * B₁ := by
      intro t ht
      have hx_mem : x ∈ Set.Icc (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
      have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun y _ => hg y) (fun y _ => by simpa using hg' y)
        (convex_Icc (x - δ) (x + δ)) hx_mem ht
      simp only [Real.norm_eq_abs] at h_mvt
      have h_dist : |t - x| ≤ δ := by
        rw [abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hB1 : 0 ≤ B₁ := le_trans (abs_nonneg _) (hg' 0)
      calc |g t - g x| ≤ B₁ * |t - x| := h_mvt
        _ ≤ B₁ * δ := mul_le_mul_of_nonneg_left h_dist hB1
        _ = δ * B₁ := mul_comm _ _
    have h2 : ∫ t in (x - δ)..(x + δ), |g t - g x| ≤ ∫ _ in (x - δ)..(x + δ), (δ * B₁) :=
      intervalIntegral.integral_mono_on (by linarith)
        ((hg.continuous.sub continuous_const).intervalIntegrable _ _).abs
        intervalIntegrable_const (fun t ht => h_pt t ht)
    rw [intervalIntegral.integral_const, smul_eq_mul, show x + δ - (x - δ) = 2 * δ by ring] at h2
    linarith
  calc (1 / (2 * δ)) * |∫ t in (x - δ)..(x + δ), (g t - g x)|
    _ ≤ (1 / (2 * δ)) * ((δ * B₁) * (2 * δ)) := mul_le_mul_of_nonneg_left h_int_le (by positivity)
    _ = δ * B₁ := by field_simp

private lemma integrable_of_bounded_support {g : ℝ → ℝ}
    (hg_meas : Measurable g) {B R : ℝ} (hB : ∀ t, |g t| ≤ B)
    (hR : ∀ t, R < |t| → g t = 0) : Integrable g := by
  have h_eq : g = Set.indicator (Set.Icc (-R) R) g := by
    ext t
    rw [Set.indicator_apply]
    split_ifs with ht
    · rfl
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      have h_abs : R < |t| := by
        rcases ht with h | h
        · have := neg_le_abs t; linarith
        · have := le_abs_self t; linarith
      exact hR t h_abs
  rw [h_eq]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  exact (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
    hg_meas.aestronglyMeasurable (Eventually.of_forall fun t => by simpa using hB t)

private lemma smoothStep_integral {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∃ B, ∀ t, |g t| ≤ B)
    (hg_supp : ∃ R, ∀ t, R < |t| → g t = 0) :
    ∫ x, smoothStep δ g x = ∫ x, g x := by
  obtain ⟨B, hB⟩ := hg_bdd
  obtain ⟨R, hR⟩ := hg_supp
  have hg_int : Integrable g := integrable_of_bounded_support hg_meas hB hR
  have h_eq : ∀ x, smoothStep δ g x = ∫ t in Set.Icc (-δ) δ, (1 / (2 * δ)) * g (x + t) := by
    intro x
    unfold smoothStep
    rw [show x - δ = x + -δ by ring, ← intervalIntegral.integral_comp_add_left (a := -δ) (b := δ) g x]
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    rw [integral_const_mul]
  simp_rw [h_eq]
  have h_prod_int : Integrable (fun p : ℝ × ℝ => (1 / (2 * δ)) * g (p.1 + p.2))
      (volume.prod (volume.restrict (Set.Icc (-δ) δ))) := by
    rw [integrable_prod_iff']
    refine ⟨?_, ?_⟩
    · filter_upwards with t
      exact (hg_int.comp_add_right t).const_mul _
    · have h_const : (fun t : ℝ => ∫ x, ‖(1 / (2 * δ)) * g (x + t)‖) =
          fun _ => (1 / (2 * δ)) * ∫ x, ‖g x‖ := by
        ext t
        simp_rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * δ))]
        rw [integral_const_mul, integral_add_right_eq_self (fun a => ‖g a‖) t]
      rw [h_const]
      exact integrableOn_const (C := (1 / (2 * δ)) * ∫ x, ‖g x‖) (hs := measure_Icc_lt_top.ne)
    · exact ((hg_meas.comp measurable_add).const_mul _).aestronglyMeasurable
  rw [integral_integral_swap h_prod_int]
  have h_inner : ∀ t : ℝ, (∫ x, (1 / (2 * δ)) * g (x + t)) = (1 / (2 * δ)) * ∫ x, g x := by
    intro t
    rw [integral_const_mul, integral_add_right_eq_self]
  simp_rw [h_inner, integral_const, smul_eq_mul, Measure.real_def,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  have h_eq2 : (ENNReal.ofReal (δ - -δ)).toReal = 2 * δ := by
    rw [show δ - -δ = 2 * δ by ring, ENNReal.toReal_ofReal (by linarith)]
  rw [h_eq2]
  field_simp

/-- Continuous tent density on `[-1, 1]`. -/
private noncomputable def tent0 (x : ℝ) : ℝ := max 0 (1 - |x|)

private lemma tent0_continuous : Continuous tent0 := by
  unfold tent0
  fun_prop

private lemma tent0_nonneg (x : ℝ) : 0 ≤ tent0 x := le_max_left _ _

private lemma tent0_le_one (x : ℝ) : tent0 x ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg x])

private lemma tent0_abs_le_one (x : ℝ) : |tent0 x| ≤ 1 := by
  rw [abs_of_nonneg (tent0_nonneg x)]
  exact tent0_le_one x

private lemma tent0_support {x : ℝ} (hx : 1 < |x|) : tent0 x = 0 :=
  max_eq_left (by linarith)

private lemma tent0_integral : ∫ x, tent0 x = 1 := by
  have h_int : Integrable tent0 :=
    integrable_of_bounded_support tent0_continuous.measurable tent0_abs_le_one (fun _ h => tent0_support h)
  have h_eq_set : ∫ x, tent0 x = ∫ x in Set.Ioc (-1 : ℝ) 1, tent0 x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · by_cases hx1 : x = -1
      · subst hx1; simp [tent0]
      · exact tent0_support (by have := neg_le_abs x; have : x < -1 := lt_of_le_of_ne hx hx1; linarith)
    · exact tent0_support (by have := le_abs_self x; linarith)
  rw [h_eq_set, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tent0_continuous.intervalIntegrable (-1) 0)
    (tent0_continuous.intervalIntegrable 0 1)]
  have h_left : ∫ x in (-1 : ℝ)..0, tent0 x = ∫ x in (-1 : ℝ)..0, (1 + x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx0 : x ≤ 0 := hx.2
    have hx1 : -1 ≤ x := hx.1
    unfold tent0
    rw [abs_of_nonpos hx0, sub_neg_eq_add]
    exact max_eq_right (by linarith)
  have h_right : ∫ x in (0 : ℝ)..1, tent0 x = ∫ x in (0 : ℝ)..1, (1 - x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    unfold tent0
    rw [abs_of_nonneg hx0]
    exact max_eq_right (by linarith)
  rw [h_left, h_right]
  have h1 : ∫ x in (-1 : ℝ)..0, (1 + x) = 1 / 2 := by
    rw [intervalIntegral.integral_add (f := fun _ => (1 : ℝ)) (g := fun x => x)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have h2 : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  linarith

/-- Sequence of increasingly smooth compactly supported approximations obtained by repeated
averaging with step sizes `a 0, a 1, ...`. -/
private noncomputable def fSeq (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => smoothStep (a 0) tent0
  | n + 1 => smoothStep (a (n + 1)) (fSeq a n)

private lemma fSeq_contDiff {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (n : ℕ) :
    ContDiff ℝ (n + 1 : ℕ) (fSeq a n) := by
  induction n with
  | zero =>
    have h0 : ContDiff ℝ (0 : ℕ) tent0 := contDiff_zero.mpr tent0_continuous
    exact (smoothStep_contDiff_succ (ha 0) h0).1
  | succ n ih =>
    exact (smoothStep_contDiff_succ (ha (n + 1)) ih).1

private lemma fSeq_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (n : ℕ) (x : ℝ) :
    0 ≤ fSeq a n x := by
  induction n generalizing x with
  | zero =>
    exact smoothStep_nonneg (ha 0) tent0_nonneg
      (fun _ _ => tent0_continuous.intervalIntegrable _ _) x
  | succ n ih =>
    exact smoothStep_nonneg (ha (n + 1)) ih
      (fun _ _ => (fSeq_contDiff ha n).continuous.intervalIntegrable _ _) x

private lemma fSeq_deriv_bound {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (n : ℕ) :
    ∀ k ≤ n + 1, ∀ x, |iteratedDeriv k (fSeq a n) x| ≤ ∏ j ∈ Finset.range k, (1 / a j) := by
  induction n with
  | zero =>
    intro k hk x
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · simp only [iteratedDeriv_zero, Finset.range_zero, Finset.prod_empty]
      exact smoothStep_bound (ha 0) tent0_abs_le_one
        (fun _ _ => tent0_continuous.intervalIntegrable _ _) x
    · simp only [Finset.range_one, Finset.prod_singleton]
      have h0 : ContDiff ℝ (0 : ℕ) tent0 := contDiff_zero.mpr tent0_continuous
      rw [fSeq, smoothStep_iteratedDeriv_succ (ha 0) h0 x, iteratedDeriv_zero, abs_div,
        abs_of_pos (by linarith [ha 0] : 0 < 2 * a 0)]
      have h_num : |tent0 (x + a 0) - tent0 (x - a 0)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [tent0_nonneg (x + a 0), tent0_le_one (x + a 0),
          tent0_nonneg (x - a 0), tent0_le_one (x - a 0)]
      calc |tent0 (x + a 0) - tent0 (x - a 0)| / (2 * a 0)
        _ ≤ 1 / (2 * a 0) := div_le_div_of_nonneg_right h_num (by linarith [ha 0])
        _ ≤ 1 / a 0 := by
          rw [div_le_div_iff₀ (by linarith [ha 0]) (ha 0)]
          linarith [ha 0]
  | succ n ih =>
    intro k hk x
    by_cases hkn : k ≤ n + 1
    · rw [fSeq, smoothStep_iteratedDeriv_comm (ha (n + 1)) hkn (fSeq_contDiff ha n) x]
      exact smoothStep_bound (ha (n + 1)) (ih k hkn)
        (fun _ _ => ((fSeq_contDiff ha n).continuous_iteratedDeriv k
          (by exact_mod_cast hkn : (k : WithTop ℕ∞) ≤ (n + 1 : ℕ))).intervalIntegrable _ _) x
    · have hk_eq : k = n + 2 := by omega
      subst hk_eq
      rw [fSeq, smoothStep_iteratedDeriv_succ (ha (n + 1)) (fSeq_contDiff ha n) x,
        abs_div, abs_of_pos (by linarith [ha (n + 1)] : 0 < 2 * a (n + 1))]
      have h_b1 := ih (n + 1) le_rfl (x + a (n + 1))
      have h_b2 := ih (n + 1) le_rfl (x - a (n + 1))
      have h_tri : |iteratedDeriv (n + 1) (fSeq a n) (x + a (n + 1)) -
          iteratedDeriv (n + 1) (fSeq a n) (x - a (n + 1))| ≤
          2 * ∏ j ∈ Finset.range (n + 1), (1 / a j) := by
        have := abs_sub (iteratedDeriv (n + 1) (fSeq a n) (x + a (n + 1)))
          (iteratedDeriv (n + 1) (fSeq a n) (x - a (n + 1)))
        linarith
      calc |iteratedDeriv (n + 1) (fSeq a n) (x + a (n + 1)) -
            iteratedDeriv (n + 1) (fSeq a n) (x - a (n + 1))| / (2 * a (n + 1))
        _ ≤ (2 * ∏ j ∈ Finset.range (n + 1), (1 / a j)) / (2 * a (n + 1)) :=
              div_le_div_of_nonneg_right h_tri (by linarith [ha (n + 1)])
        _ = ∏ j ∈ Finset.range (n + 2), (1 / a j) := by
              conv_rhs => rw [Finset.prod_range_succ]
              field_simp [(ha (n + 1)).ne']

private lemma fSeq_support {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (n : ℕ) :
    ∀ x, 1 + ∑ j ∈ Finset.range (n + 1), a j < |x| → fSeq a n x = 0 := by
  induction n with
  | zero =>
    intro x hx
    rw [Finset.range_one, Finset.sum_singleton] at hx
    rw [fSeq]
    refine smoothStep_support (R := 1) (fun _ h => tent0_support h) ?_
    rwa [abs_of_pos (ha 0)]
  | succ n ih =>
    intro x hx
    rw [fSeq]
    refine smoothStep_support (R := 1 + ∑ j ∈ Finset.range (n + 1), a j) ih ?_
    rw [abs_of_pos (ha (n + 1))]
    rw [Finset.sum_range_succ] at hx
    linarith

private lemma fSeq_integral {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (n : ℕ) :
    ∫ x, fSeq a n x = 1 := by
  induction n with
  | zero =>
    rw [fSeq, smoothStep_integral (ha 0) tent0_continuous.measurable ⟨1, tent0_abs_le_one⟩
      ⟨1, fun _ h => tent0_support h⟩, tent0_integral]
  | succ n ih =>
    rw [fSeq, smoothStep_integral (ha (n + 1)) (fSeq_contDiff ha n).continuous.measurable
      ⟨1, fun x => by simpa using fSeq_deriv_bound ha n 0 (Nat.zero_le _) x⟩
      ⟨1 + ∑ j ∈ Finset.range (n + 1), a j, fSeq_support ha n⟩, ih]

private lemma fSeq_deriv_diff {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (n k : ℕ) (hkn : k ≤ n) (x : ℝ) :
    |iteratedDeriv k (fSeq a (n + 1)) x - iteratedDeriv k (fSeq a n) x| ≤
      a (n + 1) * ∏ j ∈ Finset.range (k + 1), (1 / a j) := by
  rw [fSeq, smoothStep_iteratedDeriv_comm (ha (n + 1)) (by omega : k ≤ n + 1) (fSeq_contDiff ha n) x]
  have h_diff : Differentiable ℝ (iteratedDeriv k (fSeq a n)) :=
    (fSeq_contDiff ha n).differentiable_iteratedDeriv k
      (by exact_mod_cast (by omega : k < n + 1) : (k : WithTop ℕ∞) < (n + 1 : ℕ))
  have h_bound : ∀ t, |deriv (iteratedDeriv k (fSeq a n)) t| ≤
      ∏ j ∈ Finset.range (k + 1), (1 / a j) := by
    intro t
    have h_eq : deriv (iteratedDeriv k (fSeq a n)) t = iteratedDeriv (k + 1) (fSeq a n) t :=
      congr_fun (iteratedDeriv_succ (n := k) (f := fSeq a n)).symm t
    rw [h_eq]
    exact fSeq_deriv_bound ha n (k + 1) (by omega) t
  exact smoothStep_diff_le (ha (n + 1)) h_diff h_bound x

/-- **Denjoy-Carleman non-quasi-analyticity**: if `a_k > 0` and `∑ a_k < ∞`, there exists a
nonzero compactly supported smooth function `f : ℝ → ℝ` with `∫ f = 1`, `f ≥ 0`, and
`|iteratedDeriv k f x| ≤ ∏ j ∈ Finset.range k, (1 / a j)` for all `k` and `x`. -/
theorem nonQuasiAnalytic_of_summable {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∃ x, f x ≠ 0) ∧
      (∀ x, 1 + ∑' k, a k < |x| → f x = 0) ∧
      (∀ (k : ℕ) (x : ℝ), |iteratedDeriv k f x| ≤ ∏ j ∈ Finset.range k, (1 / a j)) := by
  have h_cauchy : ∀ k : ℕ, ∃ g : ℝ → ℝ,
      TendstoUniformly (fun n => iteratedDeriv k (fSeq a n)) g atTop := by
    intro k
    let B : ℝ := ∏ j ∈ Finset.range (k + 1), (1 / a j)
    have hB : 0 ≤ B := Finset.prod_nonneg fun j _ => div_nonneg zero_le_one (ha_pos j).le
    have h_unif_cauchy : UniformCauchySeqOn (fun n => iteratedDeriv k (fSeq a n)) atTop Set.univ := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have h_tail : Summable (fun n => a (n + 1) * B) :=
        ((summable_nat_add_iff 1).mpr ha_sum).mul_right B
      have h_cs : CauchySeq (fun n => ∑ j ∈ Finset.range n, a (j + 1) * B) :=
        h_tail.hasSum.tendsto_sum_nat.cauchySeq
      rw [Metric.cauchySeq_iff] at h_cs
      obtain ⟨N₀, hN₀⟩ := h_cs ε hε
      refine ⟨max N₀ k, fun n hn m hm x _ => ?_⟩
      wlog hnm : n ≤ m generalizing n m
      · rw [dist_comm]
        exact this m hm n hn (le_of_not_ge hnm)
      have hn_le_m : n ≤ m := hnm
      have hk_le_n : k ≤ n := (le_max_right N₀ k).trans hn
      have h_tel : iteratedDeriv k (fSeq a m) x - iteratedDeriv k (fSeq a n) x =
          ∑ j ∈ Finset.Ico n m,
            (iteratedDeriv k (fSeq a (j + 1)) x - iteratedDeriv k (fSeq a j) x) := by
        rw [Finset.sum_Ico_eq_sub _ hn_le_m,
          Finset.sum_range_sub (fun j => iteratedDeriv k (fSeq a j) x) m,
          Finset.sum_range_sub (fun j => iteratedDeriv k (fSeq a j) x) n]
        ring
      have h_norm : |iteratedDeriv k (fSeq a n) x - iteratedDeriv k (fSeq a m) x| ≤
          ∑ j ∈ Finset.Ico n m, a (j + 1) * B := by
        rw [abs_sub_comm, h_tel]
        calc |∑ j ∈ Finset.Ico n m,
              (iteratedDeriv k (fSeq a (j + 1)) x - iteratedDeriv k (fSeq a j) x)|
            ≤ ∑ j ∈ Finset.Ico n m,
                |iteratedDeriv k (fSeq a (j + 1)) x - iteratedDeriv k (fSeq a j) x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.Ico n m, a (j + 1) * B := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_Ico] at hj
              exact fSeq_deriv_diff ha_pos j k (hk_le_n.trans hj.1) x
      have h_sum_lt : ∑ j ∈ Finset.Ico n m, a (j + 1) * B < ε := by
        have h_eq : ∑ j ∈ Finset.Ico n m, a (j + 1) * B =
            (∑ j ∈ Finset.range m, a (j + 1) * B) - (∑ j ∈ Finset.range n, a (j + 1) * B) := by
          rw [Finset.sum_Ico_eq_sub _ hn_le_m]
        have h_nonneg : 0 ≤ ∑ j ∈ Finset.Ico n m, a (j + 1) * B :=
          Finset.sum_nonneg fun j _ => mul_nonneg (ha_pos (j + 1)).le hB
        rw [← abs_of_nonneg h_nonneg, h_eq, ← Real.dist_eq, dist_comm]
        exact hN₀ n ((le_max_left N₀ k).trans hn) m ((le_max_left N₀ k).trans hm)
      rw [Real.dist_eq]
      exact h_norm.trans_lt h_sum_lt
    have h_ptwise : ∀ x, ∃ y, Tendsto (fun n => iteratedDeriv k (fSeq a n) x) atTop (𝓝 y) := fun x =>
      cauchySeq_tendsto_of_complete (h_unif_cauchy.cauchySeq (Set.mem_univ x))
    choose g hg_pt using h_ptwise
    exact ⟨g, tendstoUniformlyOn_univ.mp (h_unif_cauchy.tendstoUniformlyOn_of_tendsto fun x _ => hg_pt x)⟩
  choose g hg using h_cauchy
  have hg_deriv : ∀ k x, HasDerivAt (g k) (g (k + 1) x) x := by
    intro k x
    have h_ev : ∀ᶠ n in atTop, ∀ y : ℝ,
        HasDerivAt (iteratedDeriv k (fSeq a n)) (iteratedDeriv (k + 1) (fSeq a n) y) y := by
      rw [eventually_atTop]
      refine ⟨k, fun n hn y => ?_⟩
      have hcd : ContDiff ℝ (k + 1 : ℕ) (fSeq a n) :=
        (fSeq_contDiff ha_pos n).of_le (by exact_mod_cast Nat.succ_le_succ hn)
      have hdiff : DifferentiableAt ℝ (iteratedDeriv k (fSeq a n)) y :=
        (hcd.differentiable_iteratedDeriv k
          (by exact_mod_cast Nat.lt_succ_self k : (k : WithTop ℕ∞) < (k + 1 : ℕ))).differentiableAt
      have h_eq : deriv (iteratedDeriv k (fSeq a n)) y = iteratedDeriv (k + 1) (fSeq a n) y :=
        congr_fun (iteratedDeriv_succ (n := k) (f := fSeq a n)).symm y
      rw [← h_eq]
      exact hdiff.hasDerivAt
    exact hasDerivAt_of_tendstoUniformly (hg (k + 1)) h_ev (fun y => (hg k).tendsto_at y) x
  have hg_deriv_eq : ∀ k, deriv (g k) = g (k + 1) :=
    fun k => funext fun x => (hg_deriv k x).deriv
  have hg_contDiff_nat : ∀ k m : ℕ, ContDiff ℝ (k : ℕ) (g m) := by
    intro k
    induction k with
    | zero =>
      intro m
      simp only [Nat.cast_zero]
      rw [contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun x => (hg_deriv m x).continuousAt
    | succ k ih =>
      intro m
      simp only [Nat.cast_add, Nat.cast_one]
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun x => (hg_deriv m x).differentiableAt, ?_⟩
      simpa [hg_deriv_eq m] using ih (m + 1)
  have hg_contDiff : ContDiff ℝ (⊤ : ℕ∞) (g 0) :=
    contDiff_infty.mpr fun k => hg_contDiff_nat k 0
  have hg_iter : ∀ k m : ℕ, iteratedDeriv k (g m) = g (m + k) := by
    intro k
    induction k with
    | zero =>
      intro m
      simp [iteratedDeriv_zero]
    | succ k ih =>
      intro m
      rw [iteratedDeriv_succ, ih m, hg_deriv_eq (m + k), Nat.add_assoc]
  have hg_support : ∀ x, 1 + ∑' k, a k < |x| → g 0 x = 0 := by
    intro x hx
    have h_ev : ∀ n : ℕ, fSeq a n x = 0 := by
      intro n
      apply fSeq_support ha_pos n
      have h_le : ∑ j ∈ Finset.range (n + 1), a j ≤ ∑' k, a k :=
        ha_sum.sum_le_tsum (Finset.range (n + 1)) fun j _ => (ha_pos j).le
      linarith
    have h_lim : Tendsto (fun n => fSeq a n x) atTop (𝓝 (g 0 x)) := by
      simpa [iteratedDeriv_zero] using (hg 0).tendsto_at x
    have h_zero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (g 0 x)) := by
      simpa [h_ev] using h_lim
    exact tendsto_nhds_unique h_zero tendsto_const_nhds
  have hg_bound : ∀ (k : ℕ) (x : ℝ),
      |iteratedDeriv k (g 0) x| ≤ ∏ j ∈ Finset.range k, (1 / a j) := by
    intro k x
    have h_eq : iteratedDeriv k (g 0) x = g k x := by rw [hg_iter k 0, zero_add]
    rw [h_eq]
    have h_ev : ∀ᶠ n in atTop,
        |iteratedDeriv k (fSeq a n) x| ≤ ∏ j ∈ Finset.range k, (1 / a j) := by
      rw [eventually_atTop]
      exact ⟨k, fun n hn => fSeq_deriv_bound ha_pos n k (by omega) x⟩
    exact le_of_tendsto ((hg k).tendsto_at x).abs h_ev
  have hg_int : ∫ x, g 0 x = 1 := by
    let R : ℝ := 1 + ∑' k, a k
    let bound : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) (fun _ => 1)
    have h_bound_int : Integrable bound volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have h_dom : ∀ n, ∀ᵐ x ∂volume, ‖fSeq a n x‖ ≤ bound x := by
      intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Set.Icc (-R) R
      · dsimp [bound]
        rw [Set.indicator_of_mem hx]
        simpa using fSeq_deriv_bound ha_pos n 0 (Nat.zero_le _) x
      · dsimp [bound]
        rw [Set.indicator_of_notMem hx]
        have hx_abs : R < |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with hx | hx
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
          · exact lt_of_lt_of_le hx (le_abs_self x)
        have h_le : ∑ j ∈ Finset.range (n + 1), a j ≤ ∑' k, a k :=
          ha_sum.sum_le_tsum (Finset.range (n + 1)) fun j _ => (ha_pos j).le
        have h_zero : fSeq a n x = 0 := fSeq_support ha_pos n x (by linarith)
        rw [h_zero, abs_zero]
    have h_meas : ∀ n, AEStronglyMeasurable (fSeq a n) volume := fun n =>
      (fSeq_contDiff ha_pos n).continuous.aestronglyMeasurable
    have h_lim : ∀ᵐ x ∂volume, Tendsto (fun n => fSeq a n x) atTop (𝓝 (g 0 x)) :=
      ae_of_all _ fun x => by simpa [iteratedDeriv_zero] using (hg 0).tendsto_at x
    have h_tendsto := MeasureTheory.tendsto_integral_of_dominated_convergence bound h_meas
      h_bound_int h_dom h_lim
    have h_const : Tendsto (fun n => ∫ x, fSeq a n x) atTop (𝓝 (1 : ℝ)) := by
      simp_rw [fSeq_integral ha_pos]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h_tendsto h_const
  have hg_nonzero : ∃ x, g 0 x ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have h0 : ∫ x, g 0 x = 0 := by simp [h_all]
    linarith
  exact ⟨g 0, hg_contDiff, hg_nonzero, hg_support, hg_bound⟩

/-- **Denjoy-Carleman non-quasi-analyticity** in terms of the sequence `M`:
if `M_k > 0` and `∑ M_k / M_{k+1} < ∞`, then `C^M` is not quasi-analytic (in fact, there is a
nonzero compactly supported function in `C^M` vanishing outside `[-(1 + S), 1 + S]`). -/
theorem nonQuasiAnalytic_of_ratio_summable {M : ℕ → ℝ} (hM_pos : ∀ k, 0 < M k)
    (hM_sum : Summable (fun k => M k / M (k + 1))) :
    ¬ IsQuasiAnalytic M := by
  let a : ℕ → ℝ := fun k => M k / M (k + 1)
  have ha_pos : ∀ k, 0 < a k := fun k => div_pos (hM_pos k) (hM_pos (k + 1))
  obtain ⟨f, hf_cd, ⟨x₀, hx₀⟩, hf_supp, hf_bound⟩ := nonQuasiAnalytic_of_summable ha_pos hM_sum
  have h_prod : ∀ k, ∏ j ∈ Finset.range k, (1 / a j) = M k / M 0 := by
    intro k
    induction k with
    | zero => simp [(hM_pos 0).ne']
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      simp only [a, one_div, inv_div]
      field_simp [(hM_pos 0).ne', (hM_pos k).ne', (hM_pos (k + 1)).ne']
  have hf_class : InDenjoyCarlemanClass M f := by
    refine ⟨hf_cd, 1 / M 0, 1, div_pos one_pos (hM_pos 0), one_pos, fun k x => ?_⟩
    calc |iteratedDeriv k f x|
      _ ≤ ∏ j ∈ Finset.range k, (1 / a j) := hf_bound k x
      _ = M k / M 0 := h_prod k
      _ = 1 / M 0 * 1 ^ k * M k := by ring
  let R : ℝ := 1 + ∑' k, a k + 1
  have hf_vanish : ∀ k : ℕ, iteratedDeriv k f R = 0 := by
    intro k
    have h_zero_on : Set.EqOn f 0 (Set.Ioi (1 + ∑' k, a k)) := fun y hy => by
      have h_abs : 1 + ∑' k, a k < |y| := lt_of_lt_of_le hy (le_abs_self y)
      exact hf_supp y h_abs
    have h_it : Set.EqOn (iteratedDeriv k f) (iteratedDeriv k (0 : ℝ → ℝ)) (Set.Ioi (1 + ∑' k, a k)) :=
      h_zero_on.iteratedDeriv_of_isOpen isOpen_Ioi k
    have hR_mem : R ∈ Set.Ioi (1 + ∑' k, a k) := by
      dsimp [R]
      simp only [Set.mem_Ioi]
      linarith
    simpa using h_it hR_mem
  intro hqa
  exact hx₀ (hqa f hf_class ⟨R, hf_vanish⟩ x₀)

end NonQuasiAnalytic

section QuasiAnalytic

private lemma logConvex_ratio_antitone {M : ℕ → ℝ} (hM_pos : ∀ k, 0 < M k)
    (hM_lc : LogConvex M) : Antitone (fun k => M k / M (k + 1)) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have h1 : 0 < M (k + 1) := hM_pos (k + 1)
  have h2 : 0 < M (k + 2) := hM_pos (k + 2)
  rw [div_le_div_iff₀ h2 h1]
  have hsq : M (k + 1) ^ 2 ≤ M k * M (k + 2) := hM_lc k
  linarith [sq (M (k + 1))]

private lemma logConvex_prod_ratio {M : ℕ → ℝ} (hM_pos : ∀ k, 0 < M k) (k : ℕ) :
    M k = M 0 / ∏ j ∈ Finset.range k, (M j / M (j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [(hM_pos 0).ne', (hM_pos k).ne', (hM_pos (k + 1)).ne']
    have hprod : ∏ j ∈ Finset.range k, (M j / M (j + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => div_ne_zero (hM_pos j).ne' (hM_pos (j + 1)).ne'
    field_simp [hprod]

private noncomputable def laplaceTransform (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))

private lemma integrableOn_exp_neg_Ioi (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi 0) volume := by
  have h := integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
  simpa [mul_comm] using h

private lemma integral_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) = 1 := by
  have h := integral_exp_mul_Ioi (a := -1) (by norm_num) 0
  simpa using h

private lemma laplaceTransform_integrand_norm {f : ℝ → ℝ} {K : ℝ} (_hK : 0 ≤ K)
    (hf_bound : ∀ t, |f t| ≤ K) (z : ℂ) (t : ℝ) :
    ‖(f t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))‖ ≤ K * Real.exp (-(z.re + 1) * t) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (-(z + 1) * (t : ℂ)).re = -(z.re + 1) * t := by
    simp [Complex.mul_re, Complex.add_re]
  rw [hre]
  exact mul_le_mul_of_nonneg_right (hf_bound t) (Real.exp_pos _).le

private lemma laplaceTransform_norm_le {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf_cont : Continuous f) (hf_bound : ∀ t, |f t| ≤ K) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplaceTransform f z‖ ≤ K := by
  have h_dom : IntegrableOn (fun t : ℝ => K * Real.exp (-t)) (Set.Ioi 0) volume := by
    unfold IntegrableOn
    have h := (integrableOn_exp_neg_Ioi 1 zero_lt_one).const_mul K
    simpa using h
  have h_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(f t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))‖ ≤ K * Real.exp (-t) := by
    intro t ht
    have h1 := laplaceTransform_integrand_norm hK hf_bound z t
    have h2 : Real.exp (-(z.re + 1) * t) ≤ Real.exp (-t) := by
      rw [Real.exp_le_exp]
      nlinarith [ht.out]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK)
  have h_meas : AEStronglyMeasurable
      (fun t : ℝ => (f t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))) (volume.restrict (Set.Ioi 0)) := by
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  calc ‖laplaceTransform f z‖
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(f t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), K * Real.exp (-t) := by
        refine setIntegral_mono_on ?_ h_dom measurableSet_Ioi h_le
        exact h_dom.mono' (h_meas.norm)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
            simpa [norm_norm] using h_le t ht)
    _ = K * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) := integral_const_mul K _
    _ = K := by rw [integral_exp_neg_Ioi, mul_one]

private lemma laplaceTransform_analyticOnNhd {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf_cont : Continuous f) (hf_bound : ∀ t, |f t| ≤ K) :
    AnalyticOnNhd ℂ (laplaceTransform f) {z : ℂ | -1 / 2 < z.re} := by
  have h_open : IsOpen {z : ℂ | (-1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ h_open
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  let r : ℝ := (z₀.re + 1 / 2) / 2
  have hr : 0 < r := by dsimp [r]; linarith [hz₀.out]
  let F : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => -(t : ℂ) * (f t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))
  let bound : ℝ → ℝ := fun t => K * (t * Real.exp (-(1 / 2 : ℝ) * t))
  have h_bound_int : IntegrableOn bound (Set.Ioi 0) volume := by
    have h_exp : IntegrableOn (fun t : ℝ => t * Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi 0) volume := by
      have h_le : ∀ t ∈ Set.Ioi (0 : ℝ),
          t * Real.exp (-(1 / 2 : ℝ) * t) ≤ 4 * Real.exp (-(1 / 4 : ℝ) * t) := by
        intro t ht
        have hexp : t ≤ 4 * Real.exp ((1 / 4 : ℝ) * t) := by
          have := Real.add_one_le_exp ((1 / 4 : ℝ) * t)
          linarith
        calc t * Real.exp (-(1 / 2 : ℝ) * t)
          _ ≤ (4 * Real.exp ((1 / 4 : ℝ) * t)) * Real.exp (-(1 / 2 : ℝ) * t) :=
              mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
          _ = 4 * Real.exp (-(1 / 4 : ℝ) * t) := by
              rw [mul_assoc, ← Real.exp_add]
              ring_nf
      refine ((integrableOn_exp_neg_Ioi (1 / 4) (by norm_num)).const_mul 4).mono' ?_ ?_
      · exact (by fun_prop : Continuous (fun t : ℝ => t * Real.exp (-(1 / 2 : ℝ) * t))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (mul_nonneg ht.out.le (Real.exp_pos _).le)]
        exact h_le t ht
    exact h_exp.const_mul K
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) := by
    refine Filter.Eventually.of_forall fun z => ?_
    exact (by fun_prop : Continuous (F z)).aestronglyMeasurable
  have hF_int : IntegrableOn (F z₀) (Set.Ioi 0) volume := by
    have h_le : ∀ t ∈ Set.Ioi (0 : ℝ), ‖F z₀ t‖ ≤ K * Real.exp (-(1 / 2 : ℝ) * t) := by
      intro t ht
      have h1 := laplaceTransform_integrand_norm hK hf_bound z₀ t
      have h2 : Real.exp (-(z₀.re + 1) * t) ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
        rw [Real.exp_le_exp]
        nlinarith [ht.out, hz₀.out]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hK)
    refine ((integrableOn_exp_neg_Ioi (1 / 2) (by norm_num)).const_mul K).mono' ?_ ?_
    · exact (by fun_prop : Continuous (F z₀)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact h_le t ht
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Continuous (F' z₀)).aestronglyMeasurable
  have h_ball : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ∀ z ∈ Metric.ball z₀ r, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have hz_re : -1 / 2 < z.re := by
      have hdist : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
      have hlt : ‖z - z₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
      have hsub : -(z.re - z₀.re) ≤ ‖z - z₀‖ := (neg_le_abs _).trans hdist
      have : z₀.re - r < z.re := by linarith
      dsimp [r] at this
      linarith [hz₀.out]
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ht.out, Complex.norm_exp]
    have hre : (-(z + 1) * (t : ℂ)).re = -(z.re + 1) * t := by
      simp [Complex.mul_re, Complex.add_re]
    rw [hre]
    have hexp : Real.exp (-(z.re + 1) * t) ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
      rw [Real.exp_le_exp]
      nlinarith [ht.out]
    calc t * |f t| * Real.exp (-(z.re + 1) * t)
      _ ≤ t * K * Real.exp (-(z.re + 1) * t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hf_bound t) ht.out.le) (Real.exp_pos _).le
      _ ≤ t * K * Real.exp (-(1 / 2 : ℝ) * t) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg ht.out.le hK)
      _ = K * (t * Real.exp (-(1 / 2 : ℝ) * t)) := by ring
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ∀ z ∈ Metric.ball z₀ r, HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards with t z _
    have h1 : HasDerivAt (fun w : ℂ => -(w + 1) * (t : ℂ)) (-(t : ℂ)) z := by
      have := ((hasDerivAt_id z).add_const (1 : ℂ)).neg.mul_const (t : ℂ)
      simpa using this
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-(w + 1) * (t : ℂ)))
        (Complex.exp (-(z + 1) * (t : ℂ)) * (-(t : ℂ))) z := h1.cexp
    have h3 : HasDerivAt (fun w : ℂ => (f t : ℂ) * Complex.exp (-(w + 1) * (t : ℂ)))
        ((f t : ℂ) * (Complex.exp (-(z + 1) * (t : ℂ)) * (-(t : ℂ)))) z := h2.const_mul _
    convert h3 using 1
    dsimp [F']
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le h_ball hF_meas hF_int hF'_meas
    h_bound h_bound_int h_diff).2.differentiableAt

private lemma laplaceTransform_ibp_step {g : ℝ → ℝ} {K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hg0 : g 0 = 0) (hg_bound : ∀ t, |g t| ≤ K₁) (hg'_bound : ∀ t, |deriv g t| ≤ K₂)
    {z : ℂ} (hz : 0 ≤ z.re) :
    laplaceTransform g z = (z + 1)⁻¹ * laplaceTransform (deriv g) z := by
  have hzw : z + 1 ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have h_eq_R : ∀ R : ℝ, 0 ≤ R →
      ∫ t in (0 : ℝ)..R, (g t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) =
        (g R : ℂ) * (-((z + 1)⁻¹) * Complex.exp (-(z + 1) * (R : ℂ))) +
        (z + 1)⁻¹ * ∫ t in (0 : ℝ)..R, ((deriv g t : ℝ) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) := by
    intro R _
    let u : ℝ → ℂ := fun t => (g t : ℂ)
    let u' : ℝ → ℂ := fun t => ((deriv g t : ℝ) : ℂ)
    let v : ℝ → ℂ := fun t => -((z + 1)⁻¹) * Complex.exp (-(z + 1) * (t : ℂ))
    let v' : ℝ → ℂ := fun t => Complex.exp (-(z + 1) * (t : ℂ))
    have hu : ∀ t ∈ Set.uIcc 0 R, HasDerivAt u (u' t) t := fun t _ =>
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hg_diff t).hasDerivAt
    have hv : ∀ t ∈ Set.uIcc 0 R, HasDerivAt v (v' t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => -(z + 1) * (s : ℂ)) (-(z + 1)) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul (-(z + 1)))
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-(z + 1) * (s : ℂ)))
          (Complex.exp (-(z + 1) * (t : ℂ)) * (-(z + 1))) t := h1.cexp
      have h3 := h2.const_mul (-((z + 1)⁻¹))
      convert h3 using 1
      dsimp [v']
      field_simp [hzw]
    have hu'_int : IntervalIntegrable u' volume 0 R :=
      (Continuous.comp Complex.continuous_ofReal hg'_cont).intervalIntegrable 0 R
    have hv'_int : IntervalIntegrable v' volume 0 R := by
      refine Continuous.intervalIntegrable ?_ 0 R
      fun_prop
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hu0 : u 0 = 0 := by simp [u, hg0]
    rw [hu0, zero_mul, sub_zero] at h_ibp
    have h_int_eq : ∫ t in (0 : ℝ)..R, u' t * v t =
        -((z + 1)⁻¹) * ∫ t in (0 : ℝ)..R, ((deriv g t : ℝ) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [u', v]
      ring
    rw [h_int_eq] at h_ibp
    linear_combination h_ibp
  have h_int_g : IntegrableOn (fun t : ℝ => (g t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)))
      (Set.Ioi 0) volume := by
    have h_dom : IntegrableOn (fun t : ℝ => K₁ * Real.exp (-t)) (Set.Ioi 0) volume := by
      unfold IntegrableOn
      have h := (integrableOn_exp_neg_Ioi 1 zero_lt_one).const_mul K₁
      simpa using h
    refine h_dom.mono' ?_ ?_
    · have := hg_diff.continuous
      exact (by fun_prop : Continuous (fun t : ℝ => (g t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 := laplaceTransform_integrand_norm hK₁ hg_bound z t
      have h2 : Real.exp (-(z.re + 1) * t) ≤ Real.exp (-t) := by
        rw [Real.exp_le_exp]
        nlinarith [ht.out]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hK₁)
  have h_int_g' : IntegrableOn (fun t : ℝ => ((deriv g t : ℝ) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)))
      (Set.Ioi 0) volume := by
    have h_dom : IntegrableOn (fun t : ℝ => K₂ * Real.exp (-t)) (Set.Ioi 0) volume := by
      unfold IntegrableOn
      have h := (integrableOn_exp_neg_Ioi 1 zero_lt_one).const_mul K₂
      simpa using h
    refine h_dom.mono' ?_ ?_
    · exact (by fun_prop : Continuous (fun t : ℝ => ((deriv g t : ℝ) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 := laplaceTransform_integrand_norm hK₂ hg'_bound z t
      have h2 : Real.exp (-(z.re + 1) * t) ≤ Real.exp (-t) := by
        rw [Real.exp_le_exp]
        nlinarith [ht.out]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hK₂)
  have h_lim_lhs : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (g t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)))
      atTop (𝓝 (laplaceTransform g z)) :=
    intervalIntegral_tendsto_integral_Ioi 0 h_int_g tendsto_id
  have h_lim_rhs_int : Tendsto (fun R : ℝ => (z + 1)⁻¹ *
      ∫ t in (0 : ℝ)..R, ((deriv g t : ℝ) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)))
      atTop (𝓝 ((z + 1)⁻¹ * laplaceTransform (deriv g) z)) :=
    tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi 0 h_int_g' tendsto_id)
  have h_lim_bdry : Tendsto (fun R : ℝ => (g R : ℂ) * (-((z + 1)⁻¹) * Complex.exp (-(z + 1) * (R : ℂ))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun R => K₁ * ‖z + 1‖⁻¹ * Real.exp (-R))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · rw [eventually_atTop]
      refine ⟨0, fun R hR => ?_⟩
      rw [norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp]
      have hre : (-(z + 1) * (R : ℂ)).re = -(z.re + 1) * R := by
        simp [Complex.mul_re, Complex.add_re]
      rw [hre]
      have hexp : Real.exp (-(z.re + 1) * R) ≤ Real.exp (-R) := by
        rw [Real.exp_le_exp]
        nlinarith
      calc |g R| * (‖z + 1‖⁻¹ * Real.exp (-(z.re + 1) * R))
        _ ≤ K₁ * (‖z + 1‖⁻¹ * Real.exp (-(z.re + 1) * R)) :=
            mul_le_mul_of_nonneg_right (hg_bound R) (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (Real.exp_pos _).le)
        _ ≤ K₁ * (‖z + 1‖⁻¹ * Real.exp (-R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (norm_nonneg _))) hK₁
        _ = K₁ * ‖z + 1‖⁻¹ * Real.exp (-R) := by ring
    · simpa using (tendsto_const_nhds (x := K₁ * ‖z + 1‖⁻¹)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  have h_lim_rhs : Tendsto (fun R : ℝ =>
      (g R : ℂ) * (-((z + 1)⁻¹) * Complex.exp (-(z + 1) * (R : ℂ))) +
      (z + 1)⁻¹ * ∫ t in (0 : ℝ)..R, ((deriv g t : ℝ) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)))
      atTop (𝓝 (0 + (z + 1)⁻¹ * laplaceTransform (deriv g) z)) :=
    h_lim_bdry.add h_lim_rhs_int
  have h_ev : ∀ᶠ R in atTop,
      ∫ t in (0 : ℝ)..R, (g t : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) =
        (g R : ℂ) * (-((z + 1)⁻¹) * Complex.exp (-(z + 1) * (R : ℂ))) +
        (z + 1)⁻¹ * ∫ t in (0 : ℝ)..R, ((deriv g t : ℝ) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) := by
    rw [eventually_atTop]
    exact ⟨0, h_eq_R⟩
  rw [zero_add] at h_lim_rhs
  exact tendsto_nhds_unique (h_lim_lhs.congr' h_ev) h_lim_rhs

private lemma laplaceTransform_ibp {f : ℝ → ℝ} {M : ℕ → ℝ} {C A : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hM_pos : ∀ k, 0 < M k)
    (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf0 : ∀ k, iteratedDeriv k f 0 = 0)
    (hf_bound : ∀ k t, |iteratedDeriv k f t| ≤ C * A ^ k * M k)
    {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (k : ℕ) :
    ‖laplaceTransform f z‖ ≤ C * A ^ k * M k / ‖z‖ ^ k := by
  have h_eq : laplaceTransform f z =
      (z + 1)⁻¹ ^ k * laplaceTransform (iteratedDeriv k f) z := by
    induction k with
    | zero => simp [iteratedDeriv_zero]
    | succ k ih =>
      rw [ih, pow_succ', mul_assoc]
      have hK₁ : 0 ≤ C * A ^ k * M k :=
        mul_nonneg (mul_nonneg hC.le (pow_nonneg hA.le k)) (hM_pos k).le
      have hK₂ : 0 ≤ C * A ^ (k + 1) * M (k + 1) :=
        mul_nonneg (mul_nonneg hC.le (pow_nonneg hA.le (k + 1))) (hM_pos (k + 1)).le
      have h_diff : Differentiable ℝ (iteratedDeriv k f) :=
        hf_cd.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
      have h_cont : Continuous (deriv (iteratedDeriv k f)) := by
        rw [← iteratedDeriv_succ]
        exact hf_cd.continuous_iteratedDeriv (k + 1) (WithTop.coe_le_coe.mpr le_top)
      have h_bd' : ∀ t, |deriv (iteratedDeriv k f) t| ≤ C * A ^ (k + 1) * M (k + 1) := by
        intro t
        rw [← iteratedDeriv_succ]
        exact hf_bound (k + 1) t
      have h_step := laplaceTransform_ibp_step hK₁ hK₂ h_diff h_cont (hf0 k)
        (hf_bound k) h_bd' hz
      rw [h_step, iteratedDeriv_succ]
      ring
  have hK : 0 ≤ C * A ^ k * M k :=
    mul_nonneg (mul_nonneg hC.le (pow_nonneg hA.le k)) (hM_pos k).le
  have h_norm_int : ‖laplaceTransform (iteratedDeriv k f) z‖ ≤ C * A ^ k * M k :=
    laplaceTransform_norm_le hK (hf_cd.continuous_iteratedDeriv k (by simp)) (hf_bound k) hz
  have h_norm_le : ‖z‖ ≤ ‖z + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    nlinarith
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzw_pos : 0 < ‖z + 1‖ := lt_of_lt_of_le hz_pos h_norm_le
  rw [h_eq, norm_mul, norm_pow, norm_inv]
  calc (‖z + 1‖⁻¹) ^ k * ‖laplaceTransform (iteratedDeriv k f) z‖
    _ ≤ (‖z + 1‖⁻¹) ^ k * (C * A ^ k * M k) :=
        mul_le_mul_of_nonneg_left h_norm_int (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) k)
    _ ≤ (‖z‖⁻¹) ^ k * (C * A ^ k * M k) := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        exact pow_le_pow_left₀ (inv_nonneg.mpr hzw_pos.le) (inv_anti₀ hz_pos h_norm_le) k
    _ = C * A ^ k * M k / ‖z‖ ^ k := by
        rw [inv_pow, div_eq_mul_inv, mul_comm]

private lemma laplaceTransform_eq_zero_imp {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf_cont : Continuous f) (hf_bound : ∀ t, |f t| ≤ K)
    (hf_lap : ∀ x : ℝ, 0 < x → laplaceTransform f (x : ℂ) = 0) :
    ∀ t : ℝ, 0 ≤ t → f t = 0 := by
  have h_real_int : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), f t * Real.exp (-((n : ℝ) + 2) * t) = 0 := by
    intro n
    have h_zero := hf_lap ((n : ℝ) + 1) (by positivity)
    have h_re := congr_arg Complex.re h_zero
    rw [Complex.zero_re] at h_re
    have h_int_eq : laplaceTransform f (((n : ℝ) + 1 : ℝ) : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ), f t * Real.exp (-((n : ℝ) + 2) * t) : ℝ) : ℂ) := by
      unfold laplaceTransform
      have h_fun : (fun t : ℝ => (f t : ℂ) * Complex.exp (-((((n : ℝ) + 1 : ℝ) : ℂ) + 1) * (t : ℂ))) =
          fun t : ℝ => ((f t * Real.exp (-((n : ℝ) + 2) * t) : ℝ) : ℂ) := by
        ext t
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2
        push_cast
        ring
      rw [h_fun]
      exact integral_ofReal
    rw [h_int_eq, Complex.ofReal_re] at h_re
    exact h_re
  let h : ℝ → ℝ := fun u => if 0 < u then u * f (-Real.log u) else 0
  have h_cont : ContinuousOn h (Set.Icc 0 1) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [ContinuousWithinAt]
      simp only [h, lt_irrefl, ↓reduceIte]
      have h_lim : Tendsto h (𝓝 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun v => |v| * K) (fun _ => norm_nonneg _) (fun v => ?_) ?_
        · show |h v| ≤ |v| * K
          dsimp [h]
          split_ifs with hv
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hf_bound _) (abs_nonneg v)
          · rw [abs_zero]
            exact mul_nonneg (abs_nonneg v) hK
        · simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mul_const K
      exact h_lim.mono_left nhdsWithin_le_nhds
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have h_eq : h =ᶠ[𝓝 u] fun v => v * f (-Real.log v) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu_pos] with v hv
        simp [h, hv.out]
      have h_cat : ContinuousAt (fun v : ℝ => v * f (-Real.log v)) u := by
        refine continuousAt_id.mul (hf_cont.continuousAt.comp ?_)
        exact (Real.continuousAt_log hu0).neg
      exact (h_cat.congr_of_eventuallyEq h_eq).continuousWithinAt
  have h_mom : ∀ n : ℕ, ∫ u in (0 : ℝ)..1, h u * u ^ n = 0 := by
    intro n
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    let φ : ℝ → ℝ := fun t => Real.exp (-t)
    have h_img : φ '' Set.Ioi 0 = Set.Ioo 0 1 := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, φ]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
      · rintro ⟨hu0, hu1⟩
        exact ⟨-Real.log u, by linarith [Real.log_neg hu0 hu1], by simp [Real.exp_log hu0]⟩
    rw [← h_img]
    have h_cov := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
      (f := φ) (f' := fun t => -Real.exp (-t))
      measurableSet_Ioi
      (fun t _ => by simpa [φ] using ((hasDerivAt_id t).neg.exp).hasDerivWithinAt)
      (fun t₁ _ t₂ _ ht => by linarith [Real.exp_injective ht])
      (fun u => h u * u ^ n)
    rw [h_cov]
    have h_eq_integrand : Set.EqOn
        (fun t => |-Real.exp (-t)| • (h (φ t) * (φ t) ^ n))
        (fun t => f t * Real.exp (-((n : ℝ) + 2) * t)) (Set.Ioi 0) := by
      intro t _
      have hφ_pos : 0 < φ t := Real.exp_pos (-t)
      simp only [smul_eq_mul, abs_neg, abs_of_pos hφ_pos, h, hφ_pos, ↓reduceIte, φ,
        Real.log_exp, neg_neg]
      have hpow : Real.exp (-t) ^ n = Real.exp (-(n : ℝ) * t) := by
        rw [← Real.exp_natCast_mul]
        ring_nf
      rw [hpow]
      calc Real.exp (-t) * (Real.exp (-t) * f t * Real.exp (-(n : ℝ) * t))
        _ = f t * (Real.exp (-t) * (Real.exp (-t) * Real.exp (-(n : ℝ) * t))) := by ring
        _ = f t * Real.exp (-((n : ℝ) + 2) * t) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
            ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq_integrand]
    exact h_real_int n
  have h_poly : ∀ p : Polynomial ℝ, ∫ u in (0 : ℝ)..1, h u * p.eval u = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hp_int : IntervalIntegrable (fun u => h u * p.eval u) volume 0 1 :=
        (h_cont.mul p.continuous.continuousOn).intervalIntegrable_of_Icc zero_le_one
      have hq_int : IntervalIntegrable (fun u => h u * q.eval u) volume 0 1 :=
        (h_cont.mul q.continuous.continuousOn).intervalIntegrable_of_Icc zero_le_one
      simp only [Polynomial.eval_add, mul_add]
      rw [intervalIntegral.integral_add hp_int hq_int, hp, hq, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      have : (fun u => h u * (a * u ^ n)) = fun u => a * (h u * u ^ n) := by ext u; ring
      rw [this, intervalIntegral.integral_const_mul, h_mom n, mul_zero]
  have h_sq_zero : ∫ u in (0 : ℝ)..1, (h u) ^ 2 = 0 := by
    have h_int_sq : IntervalIntegrable (fun u => (h u) ^ 2) volume 0 1 :=
      (h_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
    have h_nonneg : 0 ≤ ∫ u in (0 : ℝ)..1, (h u) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun u _ => sq_nonneg (h u)
    have h_le_eps : ∀ ε > 0, ∫ u in (0 : ℝ)..1, (h u) ^ 2 ≤ ε := by
      intro ε hε
      let M_abs : ℝ := ∫ u in (0 : ℝ)..1, |h u|
      have hM_nonneg : 0 ≤ M_abs :=
        intervalIntegral.integral_nonneg zero_le_one fun u _ => abs_nonneg (h u)
      let δ : ℝ := ε / (M_abs + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 h h_cont δ hδ
      have h_sub : ∫ u in (0 : ℝ)..1, (h u) ^ 2 = ∫ u in (0 : ℝ)..1, h u * (h u - p.eval u) := by
        have h_diff_int : IntervalIntegrable (fun u => h u * p.eval u) volume 0 1 :=
          (h_cont.mul p.continuous.continuousOn).intervalIntegrable_of_Icc zero_le_one
        have : (fun u => h u * (h u - p.eval u)) = fun u => (h u) ^ 2 - h u * p.eval u := by
          ext u; ring
        rw [this, intervalIntegral.integral_sub h_int_sq h_diff_int, h_poly p, sub_zero]
      rw [h_sub]
      have h_bound_int : IntervalIntegrable (fun u => δ * |h u|) volume 0 1 :=
        ((h_cont.abs).const_mul δ).intervalIntegrable_of_Icc zero_le_one
      have h_mono : ∫ u in (0 : ℝ)..1, h u * (h u - p.eval u) ≤ ∫ u in (0 : ℝ)..1, δ * |h u| := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((h_cont.mul (h_cont.sub p.continuous.continuousOn)).intervalIntegrable_of_Icc zero_le_one)
          h_bound_int fun u hu => ?_
        calc h u * (h u - p.eval u)
          _ ≤ |h u * (h u - p.eval u)| := le_abs_self _
          _ = |h u| * |h u - p.eval u| := abs_mul _ _
          _ = |h u| * |p.eval u - h u| := by rw [abs_sub_comm]
          _ ≤ |h u| * δ := mul_le_mul_of_nonneg_left (hp u hu).le (abs_nonneg _)
          _ = δ * |h u| := mul_comm _ _
      calc ∫ u in (0 : ℝ)..1, h u * (h u - p.eval u)
        _ ≤ ∫ u in (0 : ℝ)..1, δ * |h u| := h_mono
        _ = δ * M_abs := intervalIntegral.integral_const_mul δ _
        _ ≤ δ * (M_abs + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = ε := by dsimp [δ]; field_simp [(by linarith : M_abs + 1 ≠ 0)]
    by_contra h_ne
    have h_pos : 0 < ∫ u in (0 : ℝ)..1, (h u) ^ 2 := lt_of_le_of_ne h_nonneg (Ne.symm h_ne)
    linarith [h_le_eps ((∫ u in (0 : ℝ)..1, (h u) ^ 2) / 2) (half_pos h_pos)]
  have hf_pos : ∀ t : ℝ, 0 < t → f t = 0 := by
    have h_ae_zero : (fun u => (h u) ^ 2) =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
        (ae_of_all _ fun u => sq_nonneg (h u))
        ((h_cont.pow 2).intervalIntegrable_of_Icc zero_le_one)).mp h_sq_zero
    intro t ht
    by_contra hft
    let u₀ : ℝ := Real.exp (-t)
    have hu₀_mem : u₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    have hu₀_sq : 0 < (h u₀) ^ 2 := by
      have hu₀_ne : h u₀ ≠ 0 := by
        simp only [h, Real.exp_pos, ↓reduceIte, u₀, Real.log_exp, neg_neg]
        exact mul_ne_zero (Real.exp_pos _).ne' hft
      exact sq_pos_iff.mpr hu₀_ne
    have h_cont_sq : ContinuousAt (fun u => (h u) ^ 2) u₀ := by
      have h_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 u₀ :=
        mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, hu₀_mem⟩
      exact (h_cont.pow 2).continuousAt h_nhds
    have h_pos_nhds : ∀ᶠ u in 𝓝 u₀, 0 < (h u) ^ 2 :=
      h_cont_sq.eventually (lt_mem_nhds hu₀_sq)
    have h_ioc_nhds : Set.Ioc (0 : ℝ) 1 ∈ 𝓝 u₀ :=
      mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hu₀_mem⟩
    obtain ⟨δ, hδ, h_ball⟩ := Metric.eventually_nhds_iff.mp (h_pos_nhds.and h_ioc_nhds)
    have h_vol_pos : 0 < (volume.restrict (Set.Ioc 0 1)) (Metric.ball u₀ δ) := by
      rw [Measure.restrict_apply measurableSet_ball]
      have h_sub : Metric.ball u₀ δ ⊆ Metric.ball u₀ δ ∩ Set.Ioc 0 1 :=
        Set.subset_inter Set.Subset.rfl fun u hu => (h_ball (by simpa [Metric.mem_ball] using hu)).2
      calc 0 < volume (Metric.ball u₀ δ) := Metric.measure_ball_pos volume u₀ hδ
        _ ≤ volume (Metric.ball u₀ δ ∩ Set.Ioc 0 1) := measure_mono h_sub
    have h_zero_ball : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 1)), u ∈ Metric.ball u₀ δ → (h u) ^ 2 = 0 := by
      filter_upwards [h_ae_zero] with u hu _
      exact hu
    have h_empty : (volume.restrict (Set.Ioc 0 1)) (Metric.ball u₀ δ) = 0 := by
      refine measure_mono_null (fun u hu => ?_) (ae_iff.mp h_ae_zero)
      simp only [Set.mem_ofPred_eq, Pi.zero_apply]
      exact (h_ball (by simpa [Metric.mem_ball] using hu)).1.ne'
    exact h_vol_pos.ne' h_empty
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    have h_lim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_zero_lim : Tendsto f (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hf_pos s hs).symm)
    exact tendsto_nhds_unique h_lim h_zero_lim
  · exact hf_pos t (lt_of_le_of_ne ht (Ne.symm ht0))

private lemma laplaceTransform_jensen_zero {f : ℝ → ℝ} {M : ℕ → ℝ} {C A : ℝ}
    (hM_pos : ∀ k, 0 < M k) (hM_lc : LogConvex M)
    (hM_div : ¬ Summable (fun k => M k / M (k + 1)))
    (hC : 0 < C) (hA : 0 < A)
    (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf0 : ∀ k, iteratedDeriv k f 0 = 0)
    (hf_bound : ∀ k t, |iteratedDeriv k f t| ≤ C * A ^ k * M k) :
    ∀ x : ℝ, 0 < x → laplaceTransform f (x : ℂ) = 0 := by
  by_contra h_ne
  push Not at h_ne
  obtain ⟨x₀, hx₀_pos, hx₀_ne⟩ := h_ne
  let w : ℂ → ℂ := fun ζ => (x₀ : ℂ) * ((1 + ζ) / (1 - ζ))
  let H : ℂ → ℂ := fun ζ => laplaceTransform f (w ζ)
  have hw_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (w ζ).re := by
    intro ζ hζ
    have h1ζ : 1 - ζ ≠ 0 := by
      intro h
      have : ‖ζ‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
      linarith
    have h_eq : (1 + ζ) / (1 - ζ) = ((1 + ζ) * star (1 - ζ)) / ((‖1 - ζ‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : (1 - ζ) * star (1 - ζ) = ((‖1 - ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_eq_div_iff h1ζ (by exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr h1ζ)).ne')]
      rw [← hnorm]
      ring
    have h_re_num : ((1 + ζ) * star (1 - ζ)).re = 1 - ‖ζ‖ ^ 2 := by
      simp only [Complex.star_def, Complex.mul_re, Complex.add_re, Complex.one_re,
        Complex.sub_re, Complex.conj_re, Complex.add_im, Complex.one_im, Complex.sub_im,
        Complex.conj_im, zero_add, zero_sub]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have h_re_quot : ((1 + ζ) / (1 - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
      rw [h_eq, Complex.div_ofReal_re, h_re_num]
    have hw_eq : (w ζ).re = x₀ * ((1 + ζ) / (1 - ζ)).re := by
      dsimp [w]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hw_eq, h_re_quot]
    exact mul_pos hx₀_pos (div_pos (by nlinarith [norm_nonneg ζ])
      (sq_pos_of_pos (norm_pos_iff.mpr h1ζ)))
  have hw_an : AnalyticOnNhd ℂ w (Metric.ball 0 1) := by
    refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
    intro ζ hζ
    have h1ζ : 1 - ζ ≠ 0 := by
      intro h
      have hmem : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hζ
      have : ‖ζ‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
      linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    have hd : DifferentiableAt ℂ (fun z : ℂ => (x₀ : ℂ) * ((1 + z) / (1 - z))) ζ := by
      refine DifferentiableAt.const_mul ?_ _
      exact ((differentiableAt_const 1).add differentiableAt_id).div
        ((differentiableAt_const 1).sub differentiableAt_id) h1ζ
    exact hd
  have hL_an : AnalyticOnNhd ℂ (laplaceTransform f) {z : ℂ | -1 / 2 < z.re} :=
    laplaceTransform_analyticOnNhd (mul_nonneg hC.le (hM_pos 0).le)
      (hf_cd.continuous_iteratedDeriv 0 (WithTop.coe_le_coe.mpr le_top) |>.congr (fun _ => rfl))
      (fun t => by simpa [iteratedDeriv_zero] using hf_bound 0 t)
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball 0 1) :=
    hL_an.comp hw_an fun ζ hζ => by
      have hlt : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hζ
      have := hw_re ζ hlt
      show (-1 / 2 : ℝ) < (w ζ).re
      linarith
  have hH0 : H 0 ≠ 0 := by
    simpa [H, w] using hx₀_ne
  let C₀ : ℝ := max (C * M 0) 1
  have hC₀_ge : 1 ≤ C₀ := le_max_right _ _
  have h_logC₀ : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀_ge
  have hH_bound : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖H ζ‖ ≤ C₀ := by
    intro ζ hζ
    have hlt : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hζ
    have hre := (hw_re ζ hlt).le
    have hK0 : 0 ≤ C * M 0 := mul_nonneg hC.le (hM_pos 0).le
    have hle := laplaceTransform_norm_le hK0 hf_cd.continuous
      (fun t => by simpa [iteratedDeriv_zero] using hf_bound 0 t) hre
    exact hle.trans (le_max_left _ _)
  have h_logH_bound : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, Real.log ‖H ζ‖ ≤ Real.log C₀ := by
    intro ζ hζ
    by_cases hHz : H ζ = 0
    · simp [hHz, h_logC₀]
    · exact Real.log_le_log (norm_pos_iff.mpr hHz) (hH_bound ζ hζ)
  let rseq : ℕ → ℝ := fun k => M k / M (k + 1)
  have hrseq_pos : ∀ k, 0 < rseq k := fun k => div_pos (hM_pos k) (hM_pos (k + 1))
  have hr_anti : Antitone rseq := logConvex_ratio_antitone hM_pos hM_lc
  let c₀ : ℝ := x₀ / (2 * Real.sqrt 2 * A)
  have hc₀ : 0 < c₀ := div_pos hx₀_pos (by positivity)
  let θ : ℕ → ℝ := fun k => min (Real.pi / 2) (c₀ * rseq k)
  have hθ_pos : ∀ k, 0 < θ k := fun k => lt_min (by positivity) (mul_pos hc₀ (hrseq_pos k))
  have hθ_anti : Antitone θ := fun _ _ h => min_le_min_left _ (mul_le_mul_of_nonneg_left (hr_anti h) hc₀.le)
  have hθ_not_sum : ¬ Summable θ := by
    intro h_sum
    have h_lim : Tendsto θ atTop (𝓝 0) := h_sum.tendsto_atTop_zero
    have h_ev : ∀ᶠ k in atTop, θ k < Real.pi / 2 := h_lim (gt_mem_nhds (by positivity))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h_ev
    have h_eq : ∀ k ≥ K₀, θ k = c₀ * rseq k := fun k hk =>
      min_eq_right (le_of_not_gt fun hgt => by
        have := hK₀ k hk
        simp only [θ, min_eq_left hgt.le] at this
        exact lt_irrefl _ this)
    have h_sum_c : Summable (fun k => c₀ * rseq (k + K₀)) := by
      have h_sub := (summable_nat_add_iff K₀).mpr h_sum
      refine h_sub.congr fun k => ?_
      exact h_eq (k + K₀) (Nat.le_add_left K₀ k)
    have h_sum_r : Summable rseq :=
      (summable_nat_add_iff K₀).mp ((summable_mul_left_iff hc₀.ne').mp h_sum_c)
    exact hM_div h_sum_r
  have h_tendsto_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, θ k) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have h_not_le : ¬ ∀ N, ∑ k ∈ Finset.range N, θ k ≤ max b 0 := by
      intro h_le
      exact hθ_not_sum (summable_of_sum_range_le (fun k => (hθ_pos k).le) h_le)
    push Not at h_not_le
    obtain ⟨N₀, hN₀⟩ := h_not_le
    refine ⟨N₀, fun N hN => ?_⟩
    have h_mono : ∑ k ∈ Finset.range N₀, θ k ≤ ∑ k ∈ Finset.range N, θ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ => (hθ_pos _).le
    exact (le_max_left b 0).trans (hN₀.le.trans h_mono)
  let target : ℝ := 2 * Real.pi * (Real.log C₀ - Real.log ‖H 0‖) / Real.log 2 + 1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_atTop.mp h_tendsto_sum target)
  let N : ℕ := max N₁ 1
  have hN_ge1 : 1 ≤ N := le_max_right _ _
  have hN_sum : target ≤ ∑ k ∈ Finset.range N, θ k := hN₁ N (le_max_left _ _)
  let δ : ℝ := min (min (1 / 2) (θ (N - 1))) (1 / (N : ℝ))
  have hδ_pos : 0 < δ := lt_min (lt_min (by norm_num) (hθ_pos (N - 1))) (by positivity)
  let r : ℝ := 1 - δ / 2
  have hr_ge : 1 / 2 ≤ r := by
    have : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have h1r_le_θ : ∀ k < N, 1 - r ≤ θ k := by
    intro k hk
    have h1 : 1 - r ≤ δ := by dsimp [r]; linarith
    have h2 : δ ≤ θ (N - 1) := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : θ (N - 1) ≤ θ k := hθ_anti (by omega)
    linarith
  have hN_1r : (N : ℝ) * (1 - r) ≤ 1 / 2 := by
    have h1 : 1 - r ≤ 1 / (2 * (N : ℝ)) := by
      have h_half : δ / 2 ≤ (1 / (N : ℝ)) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      rw [div_div, mul_comm (N : ℝ) 2] at h_half
      dsimp [r]; linarith
    calc (N : ℝ) * (1 - r)
      _ ≤ (N : ℝ) * (1 / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
      _ = 1 / 2 := by field_simp [(Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)]
  have h_sub_ball : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr_lt
  have hH_an_cb : AnalyticOnNhd ℂ H (Metric.closedBall 0 r) := hH_an.mono h_sub_ball
  have hH_an_cb' : AnalyticOnNhd ℂ H (Metric.closedBall 0 |r|) := by
    simpa [abs_of_pos hr_pos] using hH_an_cb
  have h_jensen := hH_an_cb'.circleAverage_log_norm (R := r) hH0
  have h_div_nonneg : 0 ≤ ∑ᶠ u : ℂ,
      (MeromorphicOn.divisor H (Metric.closedBall 0 |r|) u : ℝ) *
        Real.log (r * ‖0 - u‖⁻¹) := by
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |r|
    · have hu_norm : ‖u‖ ≤ r := by
        simpa [Metric.mem_closedBall, Complex.dist_eq, abs_of_pos hr_pos] using hu
      have h_div_pos : 0 ≤ (MeromorphicOn.divisor H (Metric.closedBall 0 |r|) u : ℝ) := by
        exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hH_an_cb') u
      have h_log_pos : 0 ≤ Real.log (r * ‖0 - u‖⁻¹) := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · rw [zero_sub, norm_neg, ← div_eq_mul_inv]
          apply Real.log_nonneg
          rw [one_le_div (norm_pos_iff.mpr hu0)]
          exact hu_norm
      exact mul_nonneg h_div_pos h_log_pos
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu, Int.cast_zero, zero_mul]
  have h_avg_ge : Real.log ‖H 0‖ ≤ Real.circleAverage (fun ζ => Real.log ‖H ζ‖) 0 r := by
    linarith [h_jensen, h_div_nonneg]
  let S : Set ℂ := {ζ ∈ Metric.closedBall (0 : ℂ) r | H ζ = 0}
  have hS_finite : S.Finite := by
    by_contra h_inf
    obtain ⟨z₀, hz₀_cb, hz₀_acc⟩ :=
      (Set.Infinite.exists_accPt_of_subset_isCompact h_inf (isCompact_closedBall 0 r)
        (fun _ h => h.1))
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := h_sub_ball hz₀_cb
    have h_freq : ∃ᶠ z in 𝓝[≠] z₀, H z = 0 := by
      rw [accPt_iff_frequently_nhdsNE] at hz₀_acc
      exact hz₀_acc.mono fun z hz => hz.2
    have h_zero := hH_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 1).isPreconnected hz₀_ball h_freq
    exact hH0 (h_zero (Metric.mem_ball_self zero_lt_one))
  have h_ae_ne_zero : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      H (circleMap 0 r t) ≠ 0 := by
    have h_null : volume (circleMap 0 r ⁻¹' S) = 0 :=
      (hS_finite.countable.preimage_circleMap 0 hr_pos.ne').measure_zero _
    have h_ae_all : ∀ᵐ t ∂volume, t ∉ circleMap 0 r ⁻¹' S := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using h_null
    filter_upwards [ae_restrict_of_ae h_ae_all] with t ht
    intro hHt
    exact ht ⟨by simp [Metric.mem_closedBall, abs_of_pos hr_pos], hHt⟩
  have h_circle_int : IntervalIntegrable (fun t => Real.log ‖H (circleMap 0 r t)‖)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
      ((hH_an_cb'.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm).1
  have h_w_norm_ge : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 1 - r ≤ t →
      x₀ / (Real.sqrt 2 * t) ≤ ‖w (circleMap 0 r t)‖ := by
    intro t ht h1rt
    have h_num : 1 ≤ ‖1 + circleMap 0 r t‖ := by
      rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, Complex.sq_norm, Complex.normSq_apply]
      simp only [circleMap, zero_add, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add]
      have h_cos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      have h_re_eq : ((r : ℂ) * Complex.exp (t * Complex.I)).re = r * Real.cos t := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          zero_mul, sub_zero]
      have h_im_eq : ((r : ℂ) * Complex.exp (t * Complex.I)).im = r * Real.sin t := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
          zero_mul, add_zero]
      rw [h_re_eq, h_im_eq]
      nlinarith [Real.sin_sq_add_cos_sq t, mul_nonneg hr_pos.le h_cos]
    have h_den : ‖1 - circleMap 0 r t‖ ≤ Real.sqrt 2 * t := by
      have ht_nonneg : 0 ≤ t := ht.1
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ht_nonneg),
        mul_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
      simp only [circleMap, zero_add, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, zero_sub]
      have h_re_eq : ((r : ℂ) * Complex.exp (t * Complex.I)).re = r * Real.cos t := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          zero_mul, sub_zero]
      have h_im_eq : ((r : ℂ) * Complex.exp (t * Complex.I)).im = r * Real.sin t := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
          zero_mul, add_zero]
      rw [h_re_eq, h_im_eq]
      have h_id : (1 - r * Real.cos t) * (1 - r * Real.cos t) + (-(r * Real.sin t)) * (-(r * Real.sin t)) =
          (1 - r) ^ 2 + 4 * r * (Real.sin (t / 2)) ^ 2 := by
        have h_cos2 : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
          have := Real.cos_two_mul (t / 2)
          rw [mul_div_cancel₀ _ (by norm_num)] at this
          linarith [Real.sin_sq_add_cos_sq (t / 2)]
        calc (1 - r * Real.cos t) * (1 - r * Real.cos t) + (-(r * Real.sin t)) * (-(r * Real.sin t))
          _ = 1 - 2 * r * Real.cos t + r ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
          _ = 1 - 2 * r * Real.cos t + r ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq t]
          _ = (1 - r) ^ 2 + 4 * r * (Real.sin (t / 2)) ^ 2 := by rw [h_cos2]; ring
      rw [h_id]
      have h_sin : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
      have h_4r : 4 * r * (Real.sin (t / 2)) ^ 2 ≤ t ^ 2 := by
        calc 4 * r * (Real.sin (t / 2)) ^ 2
          _ ≤ 4 * 1 * (t / 2) ^ 2 := by nlinarith [hr_lt.le, hr_pos.le]
          _ = t ^ 2 := by ring
      have h_1r : (1 - r) ^ 2 ≤ t ^ 2 := by
        nlinarith [hr_lt.le]
      linarith
    have h_den_pos : 0 < ‖1 - circleMap 0 r t‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro h_eq
      have : ‖circleMap 0 r t‖ = 1 := by rw [← h_eq]; simp
      simp only [norm_circleMap_zero, abs_of_pos hr_pos] at this
      linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) h1rt
    dsimp [w]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀_pos]
    calc x₀ / (Real.sqrt 2 * t)
      _ ≤ x₀ / ‖1 - circleMap 0 r t‖ :=
          div_le_div_of_nonneg_left hx₀_pos.le h_den_pos h_den
      _ = x₀ * (1 / ‖1 - circleMap 0 r t‖) := by ring
      _ ≤ x₀ * (‖1 + circleMap 0 r t‖ / ‖1 - circleMap 0 r t‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hx₀_pos.le
          exact div_le_div_of_nonneg_right h_num h_den_pos.le
  have h_log_k : ∀ k < N, ∀ t ∈ Set.Ioc (1 - r) (θ k), H (circleMap 0 r t) ≠ 0 →
      Real.log ‖H (circleMap 0 r t)‖ ≤ Real.log C₀ - ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
    intro k hk t ht hHne
    have ht_mem : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨by linarith [ht.1, hr_lt.le], ht.2.trans (min_le_left _ _)⟩
    have hw_ge_t := h_w_norm_ge t ht_mem ht.1.le
    have ht_le_c : t ≤ c₀ * rseq k := ht.2.trans (min_le_right _ _)
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith [hr_lt]) ht.1.le
    have hw_ge_rk : 2 * A / rseq k ≤ ‖w (circleMap 0 r t)‖ := by
      have h1 : 2 * A / rseq k = x₀ / (Real.sqrt 2 * (c₀ * rseq k)) := by
        dsimp [c₀]
        field_simp [hc₀.ne', (hrseq_pos k).ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      rw [h1]
      exact (div_le_div_of_nonneg_left hx₀_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left ht_le_c (Real.sqrt_nonneg _))).trans hw_ge_t
    have hw_mem : circleMap 0 r t ∈ Metric.ball (0 : ℂ) 1 :=
      h_sub_ball (by simp [Metric.mem_closedBall, abs_of_pos hr_pos])
    have hw_re_pos : 0 < (w (circleMap 0 r t)).re :=
      hw_re (circleMap 0 r t) (by simpa [Metric.mem_ball, Complex.dist_eq] using hw_mem)
    have hw_ne : w (circleMap 0 r t) ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hw_re_pos
      exact lt_irrefl 0 hw_re_pos
    have h_ibp := laplaceTransform_ibp hC hA hM_pos hf_cd hf0 hf_bound hw_re_pos.le hw_ne (k + 1)
    have h_prod_rk : A ^ (k + 1) * M (k + 1) / ‖w (circleMap 0 r t)‖ ^ (k + 1) ≤
        M 0 * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [logConvex_prod_ratio hM_pos (k + 1)]
      have h_eq : A ^ (k + 1) * (M 0 / ∏ j ∈ Finset.range (k + 1), rseq j) /
          ‖w (circleMap 0 r t)‖ ^ (k + 1) =
          M 0 * ∏ j ∈ Finset.range (k + 1), (A / (‖w (circleMap 0 r t)‖ * rseq j)) := by
        conv_rhs =>
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, Finset.card_range]
        have h_prod_r : ∏ j ∈ Finset.range (k + 1), rseq j ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => (hrseq_pos j).ne'
        field_simp [(norm_pos_iff.mpr hw_ne).ne', h_prod_r]
      rw [h_eq]
      have h_term : ∀ j < k + 1, 0 ≤ A / (‖w (circleMap 0 r t)‖ * rseq j) ∧
          A / (‖w (circleMap 0 r t)‖ * rseq j) ≤ 1 / 2 := by
        intro j hj
        refine ⟨div_nonneg hA.le (mul_nonneg (norm_nonneg _) (hrseq_pos j).le), ?_⟩
        have hjk : j ≤ k := Nat.lt_succ_iff.mp hj
        have hr_ge : rseq k ≤ rseq j := hr_anti hjk
        have h_mul : 2 * A ≤ ‖w (circleMap 0 r t)‖ * rseq j := by
          calc 2 * A = (2 * A / rseq k) * rseq k := by field_simp [(hrseq_pos k).ne']
            _ ≤ ‖w (circleMap 0 r t)‖ * rseq k := mul_le_mul_of_nonneg_right hw_ge_rk (hrseq_pos k).le
            _ ≤ ‖w (circleMap 0 r t)‖ * rseq j := mul_le_mul_of_nonneg_left hr_ge (norm_nonneg _)
        rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hw_ne) (hrseq_pos j)) (by norm_num)]
        linarith
      have h_prod_bound : ∀ m ≤ k + 1,
          ∏ j ∈ Finset.range m, (A / (‖w (circleMap 0 r t)‖ * rseq j)) ≤ (1 / 2 : ℝ) ^ m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, pow_succ]
          have hm_le : m ≤ k + 1 := Nat.le_of_succ_le hm
          have h1 := ih hm_le
          have h2 := h_term m hm
          exact mul_le_mul h1 h2.2 h2.1 (by positivity)
      exact mul_le_mul_of_nonneg_left (h_prod_bound (k + 1) le_rfl) (hM_pos 0).le
    have hH_le : ‖H (circleMap 0 r t)‖ ≤ C₀ * (1 / 2 : ℝ) ^ (k + 1) := by
      calc ‖H (circleMap 0 r t)‖
        _ ≤ C * A ^ (k + 1) * M (k + 1) / ‖w (circleMap 0 r t)‖ ^ (k + 1) := h_ibp
        _ = C * (A ^ (k + 1) * M (k + 1) / ‖w (circleMap 0 r t)‖ ^ (k + 1)) := by ring
        _ ≤ C * (M 0 * (1 / 2 : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left h_prod_rk hC.le
        _ = (C * M 0) * (1 / 2 : ℝ) ^ (k + 1) := by ring
        _ ≤ C₀ * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc Real.log ‖H (circleMap 0 r t)‖
      _ ≤ Real.log (C₀ * (1 / 2 : ℝ) ^ (k + 1)) :=
          Real.log_le_log (norm_pos_iff.mpr hHne) hH_le
      _ = Real.log C₀ + Real.log ((1 / 2 : ℝ) ^ (k + 1)) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log C₀ - ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
          rw [Real.log_pow, one_div, Real.log_inv]
          ring
  let g_upper : ℝ → ℝ := fun t =>
    Real.log C₀ - ∑ k ∈ Finset.range N, Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t
  have h_ae_le : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      Real.log ‖H (circleMap 0 r t)‖ ≤ g_upper t := by
    filter_upwards [h_ae_ne_zero] with t ht
    by_cases h_any : ∃ k ∈ Finset.range N, t ∈ Set.Ioc (1 - r) (θ k)
    · let S_t := (Finset.range N).filter (fun k => t ∈ Set.Ioc (1 - r) (θ k))
      have hSt_ne : S_t.Nonempty := by
        obtain ⟨k, hk1, hk2⟩ := h_any
        exact ⟨k, Finset.mem_filter.mpr ⟨hk1, hk2⟩⟩
      let k₀ := S_t.max' hSt_ne
      have hk₀_mem := Finset.max'_mem S_t hSt_ne
      rw [Finset.mem_filter, Finset.mem_range] at hk₀_mem
      have h_sum_eq : ∑ k ∈ Finset.range N,
          Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t =
          ((k₀ + 1 : ℕ) : ℝ) * Real.log 2 := by
        have h_sub : Finset.range (k₀ + 1) = S_t := by
          ext j
          simp only [Finset.mem_range, Finset.mem_filter, S_t]
          constructor
          · intro hj
            refine ⟨by omega, hk₀_mem.2.1, ?_⟩
            exact hk₀_mem.2.2.trans (hθ_anti (by omega))
          · rintro ⟨hj1, hj2⟩
            have := Finset.le_max' S_t j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, hj2⟩)
            omega
        calc ∑ k ∈ Finset.range N,
              Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t
          _ = ∑ k ∈ Finset.range N, (if t ∈ Set.Ioc (1 - r) (θ k) then Real.log 2 else 0) :=
              Finset.sum_congr rfl fun k _ => Set.indicator_apply _ _ _
          _ = ∑ _k ∈ S_t, Real.log 2 := (Finset.sum_filter _ _).symm
          _ = ∑ _k ∈ Finset.range (k₀ + 1), Real.log 2 := by rw [h_sub]
          _ = ((k₀ + 1 : ℕ) : ℝ) * Real.log 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [g_upper]
      rw [h_sum_eq]
      exact h_log_k k₀ hk₀_mem.1 t hk₀_mem.2 ht
    · push Not at h_any
      have h_sum_zero : ∑ k ∈ Finset.range N,
          Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t = 0 :=
        Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (h_any k hk) _
      dsimp [g_upper]
      rw [h_sum_zero, sub_zero]
      exact h_logH_bound _ (h_sub_ball (by simp [Metric.mem_closedBall, abs_of_pos hr_pos]))
  have h_ind_int : ∀ k : ℕ, IntervalIntegrable
      (fun t => Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t)
      volume 0 (2 * Real.pi) := fun k =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
      ((integrableOn_const (C := Real.log 2) (hs := measure_Ioc_lt_top.ne)).indicator
        measurableSet_Ioc)
  have h_sum_int : IntervalIntegrable
      (fun t => ∑ k ∈ Finset.range N,
        Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t)
      volume 0 (2 * Real.pi) := by
    convert IntervalIntegrable.sum (Finset.range N) fun k _ => h_ind_int k using 1
    ext t
    simp [Finset.sum_apply]
  have h_upper_int : IntervalIntegrable g_upper volume 0 (2 * Real.pi) :=
    IntervalIntegrable.sub intervalIntegrable_const h_sum_int
  have h_int_le : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖H (circleMap 0 r t)‖ ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), g_upper t := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_mono_ae h_circle_int.1 h_upper_int.1 h_ae_le
  have h_upper_val : ∫ t in (0 : ℝ)..(2 * Real.pi), g_upper t =
      2 * Real.pi * Real.log C₀ -
        ((∑ k ∈ Finset.range N, θ k) - (N : ℝ) * (1 - r)) * Real.log 2 := by
    dsimp [g_upper]
    rw [intervalIntegral.integral_sub
      (f := fun _ => Real.log C₀)
      (g := fun t => ∑ k ∈ Finset.range N,
        Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t)
      intervalIntegrable_const h_sum_int]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h_sum_int_eq : ∀ s : Finset ℕ,
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ∑ k ∈ s, Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t =
        ∑ k ∈ s, ∫ t in (0 : ℝ)..(2 * Real.pi),
          Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        have hs_int : IntervalIntegrable
            (fun t => ∑ k ∈ s, Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t)
            volume 0 (2 * Real.pi) := by
          convert IntervalIntegrable.sum s fun k _ => h_ind_int k using 1
          ext t; simp [Finset.sum_apply]
        rw [intervalIntegral.integral_add (h_ind_int a) hs_int, ih]
    rw [h_sum_int_eq (Finset.range N)]
    have h_each : ∀ k ∈ Finset.range N,
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Set.indicator (Set.Ioc (1 - r) (θ k)) (fun _ => Real.log 2) t =
        (θ k - (1 - r)) * Real.log 2 := by
      intro k hk
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        setIntegral_indicator measurableSet_Ioc]
      have h_sub : Set.Ioc 0 (2 * Real.pi) ∩ Set.Ioc (1 - r) (θ k) = Set.Ioc (1 - r) (θ k) := by
        refine Set.inter_eq_right.mpr fun t ht => ⟨?_, ?_⟩
        · linarith [ht.1, hr_lt.le]
        · exact ht.2.trans ((min_le_left _ _).trans (by linarith [Real.pi_pos]))
      rw [h_sub, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (h1r_le_θ k (Finset.mem_range.mp hk))]
    rw [Finset.sum_congr rfl h_each, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h_avg_lt : Real.circleAverage (fun ζ => Real.log ‖H ζ‖) 0 r < Real.log ‖H 0‖ := by
    rw [Real.circleAverage_def, smul_eq_mul]
    have h_diff_gt : Real.log C₀ - Real.log ‖H 0‖ <
        ((∑ k ∈ Finset.range N, θ k) - (N : ℝ) * (1 - r)) * Real.log 2 / (2 * Real.pi) := by
      have h1 : target ≤ ∑ k ∈ Finset.range N, θ k := hN_sum
      dsimp [target] at h1
      have h_log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2 : 2 * Real.pi * (Real.log C₀ - Real.log ‖H 0‖) <
          ((∑ k ∈ Finset.range N, θ k) - (N : ℝ) * (1 - r)) * Real.log 2 := by
        have h_lt1 : 2 * Real.pi * (Real.log C₀ - Real.log ‖H 0‖) / Real.log 2 <
            (∑ k ∈ Finset.range N, θ k) - (N : ℝ) * (1 - r) := by linarith
        rwa [div_lt_iff₀ h_log2] at h_lt1
      rw [lt_div_iff₀ Real.two_pi_pos]
      linarith
    calc (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖H (circleMap 0 r t)‖
      _ ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g_upper t :=
          mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = Real.log C₀ - ((∑ k ∈ Finset.range N, θ k) - (N : ℝ) * (1 - r)) * Real.log 2 / (2 * Real.pi) := by
          rw [h_upper_val]; field_simp [Real.pi_ne_zero]
      _ < Real.log ‖H 0‖ := by linarith
  linarith

private lemma quasiAnalytic_of_not_summable_half {M : ℕ → ℝ}
    (hM_pos : ∀ k, 0 < M k) (hM_lc : LogConvex M)
    (hM_div : ¬ Summable (fun k => M k / M (k + 1)))
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    {C A : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hf_bound : ∀ (k : ℕ) (t : ℝ), |iteratedDeriv k f t| ≤ C * A ^ k * M k)
    (hf0 : ∀ k : ℕ, iteratedDeriv k f 0 = 0) :
    ∀ t : ℝ, 0 ≤ t → f t = 0 := by
  have h_lap := laplaceTransform_jensen_zero hM_pos hM_lc hM_div hC hA hf_cd hf0 hf_bound
  exact laplaceTransform_eq_zero_imp (mul_nonneg hC.le (hM_pos 0).le) hf_cd.continuous
    (fun t => by simpa [iteratedDeriv_zero] using hf_bound 0 t) h_lap

/-- **Carleman's quasi-analyticity theorem**: if `M_k > 0`, `M` is log-convex, and
`∑ M_k / M_{k+1} = ∞`, then `C^M` is quasi-analytic. -/
theorem quasiAnalytic_of_not_summable {M : ℕ → ℝ}
    (hM_pos : ∀ k, 0 < M k) (hM_lc : LogConvex M)
    (hM_div : ¬ Summable (fun k => M k / M (k + 1))) :
    IsQuasiAnalytic M := by
  intro f ⟨hf_cd, C, A, hC, hA, hf_bound⟩ ⟨x₀, hx₀⟩ x
  let fR : ℝ → ℝ := fun t => f (x₀ + t)
  have hfR_cd : ContDiff ℝ (⊤ : ℕ∞) fR :=
    hf_cd.comp (contDiff_const.add contDiff_id)
  have hfR_deriv : ∀ k t, iteratedDeriv k fR t = iteratedDeriv k f (x₀ + t) := by
    intro k t
    simpa [fR, add_comm] using congrFun (iteratedDeriv_comp_add_const k f x₀) t
  have hfR_bound : ∀ k t, |iteratedDeriv k fR t| ≤ C * A ^ k * M k := fun k t => by
    rw [hfR_deriv]; exact hf_bound k (x₀ + t)
  have hfR0 : ∀ k, iteratedDeriv k fR 0 = 0 := fun k => by
    rw [hfR_deriv, add_zero]; exact hx₀ k
  have h_right := quasiAnalytic_of_not_summable_half hM_pos hM_lc hM_div hfR_cd hC hA hfR_bound hfR0
  let fL : ℝ → ℝ := fun t => f (x₀ - t)
  have hfL_cd : ContDiff ℝ (⊤ : ℕ∞) fL :=
    hf_cd.comp (contDiff_const.sub contDiff_id)
  have hfL_deriv : ∀ k t, iteratedDeriv k fL t = (-1 : ℝ) ^ k * iteratedDeriv k f (x₀ - t) := by
    intro k
    induction k with
    | zero => intro t; simp [fL, iteratedDeriv_zero]
    | succ k ih =>
      intro t
      rw [iteratedDeriv_succ]
      have h_eq : iteratedDeriv k fL = fun s => (-1 : ℝ) ^ k * iteratedDeriv k f (x₀ - s) :=
        funext ih
      rw [h_eq]
      have h_diff : DifferentiableAt ℝ (iteratedDeriv k f) (x₀ - t) :=
        (hf_cd.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))).differentiableAt
      have h_comp : HasDerivAt (fun s => iteratedDeriv k f (x₀ - s))
          (deriv (iteratedDeriv k f) (x₀ - t) * (-1)) t := by
        simpa [Function.comp_def] using
          h_diff.hasDerivAt.comp t ((hasDerivAt_const t x₀).sub (hasDerivAt_id t))
      have h_mul := h_comp.const_mul ((-1 : ℝ) ^ k)
      rw [h_mul.deriv, ← iteratedDeriv_succ]
      ring
  have hfL_bound : ∀ k t, |iteratedDeriv k fL t| ≤ C * A ^ k * M k := fun k t => by
    rw [hfL_deriv, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hf_bound k (x₀ - t)
  have hfL0 : ∀ k, iteratedDeriv k fL 0 = 0 := fun k => by
    rw [hfL_deriv, sub_zero, hx₀ k, mul_zero]
  have h_left := quasiAnalytic_of_not_summable_half hM_pos hM_lc hM_div hfL_cd hC hA hfL_bound hfL0
  rcases le_total x₀ x with hx | hx
  · simpa [fR] using h_right (x - x₀) (sub_nonneg.mpr hx)
  · simpa [fL] using h_left (x₀ - x) (sub_nonneg.mpr hx)

end QuasiAnalytic

/-- **Denjoy-Carleman theorem**: for a positive log-convex sequence `M : ℕ → ℝ`, the
Denjoy-Carleman class `C^M` is quasi-analytic if and only if `∑ k, M k / M (k + 1)` diverges. -/
theorem denjoy_carleman {M : ℕ → ℝ} (hM_pos : ∀ k, 0 < M k) (hM_lc : LogConvex M) :
    IsQuasiAnalytic M ↔ ¬ Summable (fun k => M k / M (k + 1)) :=
  ⟨fun hqa hsum => nonQuasiAnalytic_of_ratio_summable hM_pos hsum hqa,
   fun hdiv => quasiAnalytic_of_not_summable hM_pos hM_lc hdiv⟩

end DenjoyCarleman
