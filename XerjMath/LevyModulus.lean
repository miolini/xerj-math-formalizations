/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Lévy's Modulus of Continuity Theorem

This file formalizes Paul Lévy's modulus of continuity theorem (`Q6711207`) for standard
real Brownian motion `B : ℝ≥0 → Ω → ℝ` (`ProbabilityTheory.IsBrownianReal B P`):
almost surely,
`lim_{h → 0⁺} (sup_{s, t ∈ [0, 1], |s - t| ≤ h} |B s ω - B t ω|) / √(2 * h * log(1 / h)) = 1`.

## Main results
- `LevyModulus.gaussianReal_abs_tail_le`: Gaussian upper tail bound
  `P {ω | x ≤ |Z ω|} ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * v)))`.
- `LevyModulus.gaussianReal_tail_ge`: Gaussian lower tail bound for `N(0, 1)`.
- `LevyModulus.levy_modulus_lower`: almost sure lower bound `1 ≤ liminf_{h → 0⁺} osc(B, h) / ψ(h)`.
- `LevyModulus.levy_modulus_upper`: almost sure upper bound `limsup_{h → 0⁺} osc(B, h) / ψ(h) ≤ 1`.
- `LevyModulus.levy_modulus_of_continuity`: almost sure limit `Tendsto (osc(B, h) / ψ(h)) (𝓝[>] 0) (𝓝 1)`.
-/

namespace LevyModulus

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

/-- The modulus of continuity of a path `f : ℝ≥0 → ℝ` on `[0, 1]` at scale `h`. -/
noncomputable def pathModulus (f : ℝ≥0 → ℝ) (h : ℝ) : ℝ :=
  sSup { d : ℝ | ∃ s t : ℝ≥0, s ≤ 1 ∧ t ≤ 1 ∧ |(s : ℝ) - (t : ℝ)| ≤ h ∧ d = |f s - f t| }

/-- Lévy's scaling function `ψ(h) = √(2 * h * log(1 / h))`. -/
noncomputable def levyScale (h : ℝ) : ℝ :=
  √(2 * h * Real.log (1 / h))

lemma levyScale_pos {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) : 0 < levyScale h := by
  refine Real.sqrt_pos.mpr ?_
  have hlog : 0 < Real.log (1 / h) := Real.log_pos ((one_lt_div hh0).mpr hh1)
  positivity

lemma pathModulus_mono {f : ℝ≥0 → ℝ} (hf : Continuous f) {h₁ h₂ : ℝ} (h12 : h₁ ≤ h₂)
    (h1 : 0 ≤ h₁) : pathModulus f h₁ ≤ pathModulus f h₂ := by
  refine csSup_le ?_ ?_
  · exact ⟨0, 0, 0, zero_le_one, zero_le_one, by simpa using h1, by simp⟩
  · rintro d ⟨s, t, hs, ht, hst, rfl⟩
    refine le_csSup ?_ ⟨s, t, hs, ht, hst.trans h12, rfl⟩
    have h_comp : IsCompact (Set.Icc (0 : ℝ≥0) 1) := isCompact_Icc
    obtain ⟨M, hM⟩ := (h_comp.image hf.norm).bddAbove
    refine ⟨2 * M, ?_⟩
    rintro _ ⟨u, v, hu, hv, _, rfl⟩
    have huM : |f u| ≤ M := hM ⟨u, ⟨u.2, hu⟩, rfl⟩
    have hvM : |f v| ≤ M := hM ⟨v, ⟨v.2, hv⟩, rfl⟩
    linarith [abs_sub (f u) (f v)]

/-! ### Section 1: Gaussian tail bounds -/

/-- Upper tail bound for a centered Gaussian random variable `Z ~ N(0, v)`. -/
theorem gaussianReal_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hZ : HasLaw Z (gaussianReal 0 v) P) {x : ℝ} (hx : 0 ≤ x) :
    P { ω | x ≤ Z ω } ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (v : ℝ)))) := by
  have _ := hv
  have h_subg : HasSubgaussianMGF Z v P := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · refine (integrable_map_measure
        (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun z : ℝ => Real.exp (t * z)))
        hZ.aemeasurable).mp ?_
      rw [hZ.map_eq]
      simpa [mgf] using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
    · rw [mgf_gaussianReal hZ t, zero_mul, zero_add]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P { ω | x ≤ Z ω })]
  exact ENNReal.ofReal_le_ofReal (h_subg.measure_ge_le hx)

theorem gaussianReal_abs_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hZ : HasLaw Z (gaussianReal 0 v) P) {x : ℝ} (hx : 0 ≤ x) :
    P { ω | x ≤ |Z ω| } ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (v : ℝ)))) := by
  have h_sub : { ω | x ≤ |Z ω| } ⊆ { ω | x ≤ Z ω } ∪ { ω | x ≤ -Z ω } := by
    intro ω hω
    rcases le_total 0 (Z ω) with h | h
    · left; simpa [abs_of_nonneg h] using hω
    · right; simpa [abs_of_nonpos h] using hω
  have h_neg_law : HasLaw (fun x : ℝ => -x) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨measurable_neg.aemeasurable, by simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := v))⟩
  have hZ_neg : HasLaw (-Z) (gaussianReal 0 v) P := h_neg_law.comp hZ
  calc P { ω | x ≤ |Z ω| }
    _ ≤ P ({ ω | x ≤ Z ω } ∪ { ω | x ≤ -Z ω }) := measure_mono h_sub
    _ ≤ P { ω | x ≤ Z ω } + P { ω | x ≤ -Z ω } := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (v : ℝ)))) +
        ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (v : ℝ)))) :=
        add_le_add (gaussianReal_tail_le hv hZ hx) (gaussianReal_tail_le hv hZ_neg hx)
    _ = 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (v : ℝ)))) := by ring

/-- Lower tail bound for a standard normal random variable `Z ~ N(0, 1)`. -/
theorem gaussianReal_tail_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P)
    {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal ((1 / √(2 * π)) * (x / (x ^ 2 + 1)) * Real.exp (-x ^ 2 / 2)) ≤
      P { ω | x ≤ Z ω } := by
  have h_meas : P { ω | x ≤ Z ω } = gaussianReal 0 1 (Set.Ici x) := by
    rw [← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ici]
    rfl
  rw [h_meas, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0), gaussianPDF_def,
    withDensity_apply _ measurableSet_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
      (ae_of_all _ fun _ => gaussianPDFReal_nonneg _ _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_ftc : ∀ b : ℝ, x ≤ b →
      (1 / x) * Real.exp (-x ^ 2 / 2) - (1 / b) * Real.exp (-b ^ 2 / 2) ≤
        ((x ^ 2 + 1) / x ^ 2) * ∫ z in x..b, Real.exp (-z ^ 2 / 2) := by
    intro b hxb
    have h_deriv : ∀ z ∈ Set.uIcc x b,
        HasDerivAt (fun t : ℝ => -(1 / t) * Real.exp (-t ^ 2 / 2))
          ((1 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2)) z := by
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le hx ((Set.uIcc_of_le hxb).subset hz).1
      have h1 : HasDerivAt (fun t : ℝ => -(1 / t)) (1 / z ^ 2) z := by
        have h1_fun : (-id⁻¹ : ℝ → ℝ) = fun t : ℝ => -(1 / t) := by
          ext t; simp [one_div]
        rw [← h1_fun]
        exact ((hasDerivAt_id z).inv hz_pos.ne').neg.congr_deriv (by simp; ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (-z * Real.exp (-z ^ 2 / 2)) z := by
        have h_pow : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-z) z :=
          ((hasDerivAt_pow 2 z).neg.div_const 2).congr_deriv (by simp; ring)
        exact h_pow.exp.congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by field_simp [hz_pos.ne']; ring)
    have h_int_eq : ∫ z in x..b, (1 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2) =
        (1 / x) * Real.exp (-x ^ 2 / 2) - (1 / b) * Real.exp (-b ^ 2 / 2) := by
      have h_cont : ContinuousOn (fun z : ℝ => (1 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2))
          (Set.uIcc x b) := by
        refine ContinuousOn.mul ?_ (by fun_prop)
        refine ContinuousOn.add continuousOn_const (ContinuousOn.div continuousOn_const
          (by fun_prop) fun z hz => ?_)
        have hz_pos : 0 < z := lt_of_lt_of_le hx ((Set.uIcc_of_le hxb).subset hz).1
        exact pow_ne_zero 2 hz_pos.ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (h_cont.intervalIntegrable)]
      ring
    rw [← h_int_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxb ?_ ?_ fun z hz => ?_
    · have h_cont : ContinuousOn (fun z : ℝ => (1 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2))
          (Set.Icc x b) := by
        refine ContinuousOn.mul ?_ (by fun_prop)
        refine ContinuousOn.add continuousOn_const (ContinuousOn.div continuousOn_const
          (by fun_prop) fun z hz => ?_)
        exact pow_ne_zero 2 (lt_of_lt_of_le hx hz.1).ne'
      exact (h_cont.intervalIntegrable_of_Icc hxb)
    · exact (by fun_prop : Continuous fun z : ℝ =>
        ((x ^ 2 + 1) / x ^ 2) * Real.exp (-z ^ 2 / 2)).intervalIntegrable x b
    · have hz_ge : x ≤ z := hz.1
      have h_inv_le : 1 + 1 / z ^ 2 ≤ (x ^ 2 + 1) / x ^ 2 := by
        rw [show (x ^ 2 + 1) / x ^ 2 = 1 + 1 / x ^ 2 by field_simp [hx.ne']]
        gcongr
      exact mul_le_mul_of_nonneg_right h_inv_le (Real.exp_pos _).le
  have h_tend_lhs : Tendsto (fun b : ℝ => (1 / x) * Real.exp (-x ^ 2 / 2) - (1 / b) * Real.exp (-b ^ 2 / 2))
      atTop (𝓝 ((1 / x) * Real.exp (-x ^ 2 / 2))) := by
    have h0 : Tendsto (fun b : ℝ => (1 / b) * Real.exp (-b ^ 2 / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun b : ℝ => 1 / b) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have h2 : ∀ b : ℝ, 1 ≤ b → (1 / b) * Real.exp (-b ^ 2 / 2) ≤ 1 / b := by
        intro b hb
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg b)) (by norm_num)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        ((eventually_ge_atTop 1).mono fun b hb => by positivity)
        ((eventually_ge_atTop 1).mono h2)
    simpa using tendsto_const_nhds.sub h0
  have h_int_exp : IntegrableOn (fun z : ℝ => Real.exp (-z ^ 2 / 2)) (Set.Ici x) volume := by
    have h_eq : (fun z : ℝ => Real.exp (-z ^ 2 / 2)) = fun z => Real.exp (-(1 / 2) * z ^ 2) := by
      ext z; congr 1; ring
    rw [h_eq]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have h_tend_rhs : Tendsto (fun b : ℝ => ((x ^ 2 + 1) / x ^ 2) * ∫ z in x..b, Real.exp (-z ^ 2 / 2))
      atTop (𝓝 (((x ^ 2 + 1) / x ^ 2) * ∫ z in Set.Ici x, Real.exp (-z ^ 2 / 2))) := by
    refine Tendsto.const_mul _ ?_
    have h_i := intervalIntegral_tendsto_integral_Ioi x (h_int_exp.mono_set Set.Ioi_subset_Ici_self) tendsto_id
    simpa only [integral_Ici_eq_integral_Ioi, id_eq] using h_i
  have h_le_Ici : (1 / x) * Real.exp (-x ^ 2 / 2) ≤
      ((x ^ 2 + 1) / x ^ 2) * ∫ z in Set.Ici x, Real.exp (-z ^ 2 / 2) :=
    le_of_tendsto_of_tendsto h_tend_lhs h_tend_rhs ((eventually_ge_atTop x).mono h_ftc)
  have h_pdf_eq : ∫ z in Set.Ici x, gaussianPDFReal 0 1 z =
      (1 / √(2 * π)) * ∫ z in Set.Ici x, Real.exp (-z ^ 2 / 2) := by
    rw [← integral_const_mul]
    congr 1; ext z
    simp [gaussianPDFReal, NNReal.coe_one, one_div]
  rw [h_pdf_eq]
  have h_pos_fac : 0 < x ^ 2 / (x ^ 2 + 1) := by positivity
  calc (1 / √(2 * π)) * (x / (x ^ 2 + 1)) * Real.exp (-x ^ 2 / 2)
    _ = (1 / √(2 * π)) * ((x ^ 2 / (x ^ 2 + 1)) * ((1 / x) * Real.exp (-x ^ 2 / 2))) := by
        field_simp [hx.ne']
    _ ≤ (1 / √(2 * π)) * ((x ^ 2 / (x ^ 2 + 1)) *
          (((x ^ 2 + 1) / x ^ 2) * ∫ z in Set.Ici x, Real.exp (-z ^ 2 / 2))) := by
        gcongr
    _ = (1 / √(2 * π)) * ∫ z in Set.Ici x, Real.exp (-z ^ 2 / 2) := by
        field_simp [hx.ne']

/-! ## Section 2: Almost Sure Lower Bound -/

private lemma levyScale_step_ratio {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ n : ℕ in atTop,
      (1 - δ) * levyScale (1 / ((n - 1 : ℕ) : ℝ)) ≤ levyScale (1 / (n : ℝ)) := by
  have h_num : (1 - δ) ^ 2 < 1 := by nlinarith
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr h_num)
  refine (eventually_ge_atTop (max (N + 1) 4)).mono fun n hn => ?_
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 < n := by omega
    exact Nat.cast_pos.mpr (by omega)
  have h_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h_log1 : 0 ≤ Real.log ((n - 1 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    rw [h_cast]
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    linarith
  have h_log_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    apply Real.log_le_log hn1_pos
    rw [h_cast]
    linarith
  have h_ratio : (1 - δ) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [h_cast, sub_div, div_self hn_pos.ne']
    have h1n : (1 : ℝ) / n ≤ 1 / (N + 1 : ℝ) := by
      gcongr
      exact_mod_cast hnN
    have h1n' : (1 : ℝ) / n < 1 - (1 - δ) ^ 2 := lt_of_le_of_lt h1n hN
    linarith
  rw [levyScale, levyScale, one_div_div, one_div_div, div_one, div_one]
  have h_sq : ((1 - δ) * √(2 * (1 / ((n - 1 : ℕ) : ℝ)) * Real.log ((n - 1 : ℕ) : ℝ))) ^ 2 ≤
      (√(2 * (1 / (n : ℝ)) * Real.log (n : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc (1 - δ) ^ 2 * (2 * (1 / ((n - 1 : ℕ) : ℝ)) * Real.log ((n - 1 : ℕ) : ℝ))
      _ ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (2 * (1 / ((n - 1 : ℕ) : ℝ)) * Real.log ((n - 1 : ℕ) : ℝ)) := by
          gcongr
      _ = 2 * (1 / (n : ℝ)) * Real.log ((n - 1 : ℕ) : ℝ) := by
          field_simp [hn1_pos.ne', hn_pos.ne']
      _ ≤ 2 * (1 / (n : ℝ)) * Real.log (n : ℝ) := by
          gcongr
  exact (abs_le_of_sq_le_sq' h_sq (Real.sqrt_nonneg _)).2

private lemma pathModulus_bddAbove {f : ℝ≥0 → ℝ} (hf : Continuous f) (h : ℝ) :
    BddAbove { r : ℝ | ∃ s t : ℝ≥0, s ≤ 1 ∧ t ≤ 1 ∧ |(s : ℝ) - t| ≤ h ∧ r = |f s - f t| } := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).bddAbove_image
    (continuous_abs.comp hf).continuousOn
  refine ⟨2 * M, ?_⟩
  rintro r ⟨s, t, hs, ht, _, rfl⟩
  have h1 : |f s| ≤ M := hM ⟨s, ⟨by positivity, hs⟩, rfl⟩
  have h2 : |f t| ≤ M := hM ⟨t, ⟨by positivity, ht⟩, rfl⟩
  linarith [abs_sub (f s) (f t)]

private lemma levyScale_monoOn :
    MonotoneOn levyScale (Set.Ioc 0 (Real.exp (-1))) := by
  have h_g : MonotoneOn (fun h : ℝ => -h * Real.log h) (Set.Ioc 0 (Real.exp (-1))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.exp (-1)))
    · intro x hx
      exact (continuousAt_id.neg.mul (Real.continuousAt_log hx.1.ne')).continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact ((hasDerivAt_id x).neg.mul (Real.hasDerivAt_log hx.1.ne')).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < Real.exp (-1) := hx.2
      have h_deriv : HasDerivAt (fun h : ℝ => -h * Real.log h) (-Real.log x - 1) x := by
        have h1 := (hasDerivAt_id x).neg.mul (Real.hasDerivAt_log hx0.ne')
        refine h1.congr_deriv ?_
        simp [mul_inv_cancel₀ hx0.ne']
        ring
      rw [h_deriv.deriv]
      have h_log : Real.log x ≤ -1 := (Real.log_le_iff_le_exp hx0).mpr hx1.le
      linarith
  intro a ha b hb hab
  rw [levyScale, levyScale]
  apply Real.sqrt_le_sqrt
  have h_eq : ∀ x : ℝ, 0 < x → 2 * x * Real.log (1 / x) = 2 * (-x * Real.log x) := by
    intro x _
    rw [one_div, Real.log_inv]
    ring
  rw [h_eq a ha.1, h_eq b hb.1]
  exact mul_le_mul_of_nonneg_left (h_g ha hb hab) (by norm_num)

private lemma ennreal_tsum_split (f : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑' n, f n) = (∑ i ∈ Finset.range N, f i) + ∑' n, f (n + N) := by
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have h0 : (∑' n, f (n + N)) = f N + ∑' n, f (n + (N + 1)) := by
      have h_eq := tsum_eq_zero_add' (f := fun n => f (n + N)) CompleteLattice.summable
      simp only [zero_add] at h_eq
      rw [h_eq]
      congr 1
      refine tsum_congr fun n => ?_
      ring_nf
    rw [← h0]
    exact ih f

private lemma ennreal_tsum_ne_top_of_eventually_le {f g : ℕ → ℝ≥0∞}
    (hg : ∑' n, g n < ⊤) (hfg : ∀ᶠ n in atTop, f n ≤ g n) (hf : ∀ n, f n < ⊤) :
    (∑' n, f n) ≠ ⊤ := by
  rw [eventually_atTop] at hfg
  obtain ⟨N, hN⟩ := hfg
  have h_tail : ∑' n, f (n + N) < ⊤ := by
    calc ∑' n, f (n + N)
      _ ≤ ∑' n, g (n + N) := tsum_le_tsum fun n => hN (n + N) (Nat.le_add_left N n)
      _ ≤ ∑' n, g n := by
          rw [ennreal_tsum_split g N]
          exact le_add_self
      _ < ⊤ := hg
  have h_head : (∑ i ∈ Finset.range N, f i) < ⊤ := ENNReal.sum_lt_top.mpr fun i _ => hf i
  rw [ennreal_tsum_split f N]
  exact (ENNReal.add_lt_top.mpr ⟨h_head, h_tail⟩).ne

private lemma levy_modulus_lower_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      (1 - ε) * levyScale h ≤ pathModulus (fun t => B t ω) h := by
  let c : ℝ := 1 - ε / 2
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hc2 : c ^ 2 < 1 := by nlinarith
  let A : ℕ → Set Ω := fun n =>
    if hn : 2 ≤ n then
      ⋂ k : Fin n, { ω | |B ⟨((k : ℝ) + 1) / n, by positivity⟩ ω -
        B ⟨(k : ℝ) / n, by positivity⟩ ω| < c * levyScale (1 / (n : ℝ)) }
    else ∅
  have h_bound : ∀ᶠ n : ℕ in atTop, P (A n) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    have h_pow_pos : 0 < 1 - c ^ 2 := sub_pos.mpr hc2
    have h_exp_tendsto : Tendsto (fun n : ℕ =>
          (n : ℝ) ^ (1 - c ^ 2) / (Real.sqrt (Real.log n) * Real.log n)) atTop atTop := by
        -- n^(1-c^2) grows faster than (log n)^(3/2)
        have h_log_pow : Tendsto (fun y : ℝ => Real.exp ((1 - c ^ 2) * y) / y ^ 2) atTop atTop := by
          have := tendsto_exp_mul_div_rpow_atTop 2 (1 - c ^ 2) h_pow_pos
          simpa [Real.rpow_natCast] using this
        have h_comp := h_log_pow.comp Real.tendsto_log_atTop
        have h_nat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have h_comp2 := h_comp.comp h_nat
        refine tendsto_atTop_mono' atTop ?_ h_comp2
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        simp only [Function.comp_apply]
        have h_rpow_eq : (n : ℝ) ^ (1 - c ^ 2) = Real.exp ((1 - c ^ 2) * Real.log (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
        have hlog1 : 1 ≤ Real.log (n : ℝ) := by
          rw [Real.le_log_iff_exp_le hn_pos]
          have : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
          exact le_trans this (by exact_mod_cast hn)
        have h_le2 : Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
          have h_sq1 : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
            rw [Real.sqrt_le_iff]
            exact ⟨hlog_pos.le, by nlinarith⟩
          nlinarith
        rw [h_rpow_eq]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h_le2
    let N_x : ℕ := Nat.ceil (Real.exp (1 / (2 * c ^ 2))) + 4
    have h_large := h_exp_tendsto.eventually_ge_atTop (4 * Real.sqrt (2 * π) * c * Real.sqrt 2)
    filter_upwards [eventually_ge_atTop N_x, h_large] with n hn4 hn_exp
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le hn_pos]
      have : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
      exact le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) this
    dsimp only [A]
    simp only [hn2, dite_true]
    let t : Fin (n + 1) → ℝ≥0 := fun j => ⟨(j : ℝ) / n, by positivity⟩
    have ht_mono : Monotone t := by
      intro i j hij
      change ((i : ℝ) / n) ≤ (j : ℝ) / n
      gcongr
      exact_mod_cast hij
    have h_indep : iIndepFun (fun k : Fin n => B (t k.succ) - B (t k.castSucc)) P :=
      hB.toIsPreBrownianReal.hasIndepIncrements n t ht_mono
    have h_meas : P (⋂ k : Fin n, { ω | |B ⟨((k : ℝ) + 1) / n, by positivity⟩ ω -
        B ⟨(k : ℝ) / n, by positivity⟩ ω| < c * levyScale (1 / (n : ℝ)) }) =
        ∏ k : Fin n, P { ω | |B (t k.succ) ω - B (t k.castSucc) ω| < c * levyScale (1 / (n : ℝ)) } := by
      let S : Fin n → Set ℝ := fun _ => Set.Ioo (-(c * levyScale (1 / (n : ℝ)))) (c * levyScale (1 / (n : ℝ)))
      have hS_meas : ∀ k, MeasurableSet (S k) := fun _ => measurableSet_Ioo
      have h_eq_inter : (⋂ k : Fin n, { ω | |B ⟨((k : ℝ) + 1) / n, by positivity⟩ ω -
          B ⟨(k : ℝ) / n, by positivity⟩ ω| < c * levyScale (1 / (n : ℝ)) }) =
          ⋂ k ∈ (Finset.univ : Finset (Fin n)), (B (t k.succ) - B (t k.castSucc)) ⁻¹' S k := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_univ, forall_true_left,
          S, Set.mem_Ioo, abs_lt, Pi.sub_apply]
        refine forall_congr' fun k => ?_
        have h1 : (⟨((k : ℝ) + 1) / n, by positivity⟩ : ℝ≥0) = t k.succ := by
          ext; simp [t, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have h2 : (⟨(k : ℝ) / n, by positivity⟩ : ℝ≥0) = t k.castSucc := by
          ext; simp [t, Fin.val_castSucc]
        rw [h1, h2]
      rw [h_eq_inter]
      rw [h_indep.measure_inter_preimage_eq_mul Finset.univ (fun k _ => hS_meas k)]
      simp
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1; ext ω; simp [S, abs_lt]
    rw [h_meas]
    let x : ℝ := c * √(2 * Real.log (n : ℝ))
    have hx_pos : 0 < x := by positivity
    let p : ℝ := (1 / √(2 * π)) * (x / (x ^ 2 + 1)) * Real.exp (-x ^ 2 / 2)
    have hp_nonneg : 0 ≤ p := by positivity
    have h_term : ∀ k : Fin n, P { ω | |B (t k.succ) ω - B (t k.castSucc) ω| < c * levyScale (1 / (n : ℝ)) } ≤
        ENNReal.ofReal (Real.exp (-p)) := by
      intro k
      have h_law := hB.toIsPreBrownianReal.hasLaw_sub (t k.succ) (t k.castSucc)
      have h_dist : nnDist (t k.succ).val (t k.castSucc).val = ⟨1 / (n : ℝ), by positivity⟩ := by
        apply NNReal.eq
        change |((k.succ : ℕ) : ℝ) / n - ((k.castSucc : ℕ) : ℝ) / n| = 1 / (n : ℝ)
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        rw [show ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / n by ring, abs_of_nonneg (by positivity)]
      rw [h_dist] at h_law
      let Z : Ω → ℝ := fun ω => √(n : ℝ) * (B (t k.succ) ω - B (t k.castSucc) ω)
      have hZ_law : HasLaw Z (gaussianReal 0 1) P := by
        have h_smul : HasLaw (fun y : ℝ => √(n : ℝ) * y)
            (gaussianReal (√(n : ℝ) * 0) (⟨(√(n : ℝ)) ^ 2, sq_nonneg _⟩ * ⟨1 / (n : ℝ), by positivity⟩))
            (gaussianReal 0 ⟨1 / (n : ℝ), by positivity⟩) :=
          ⟨by fun_prop, gaussianReal_map_const_mul (√(n : ℝ))⟩
        have h_var1 : (⟨(√(n : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) * ⟨1 / (n : ℝ), by positivity⟩ = 1 := by
          apply NNReal.eq
          change (√(n : ℝ)) ^ 2 * (1 / (n : ℝ)) = 1
          rw [Real.sq_sqrt hn_pos.le]
          field_simp [hn_pos.ne']
        have h_comp : HasLaw Z (gaussianReal (√(n : ℝ) * 0)
            (⟨(√(n : ℝ)) ^ 2, sq_nonneg _⟩ * ⟨1 / (n : ℝ), by positivity⟩)) P :=
          h_smul.comp h_law
        simp only [mul_zero] at h_comp
        convert h_comp using 2
        exact h_var1.symm
      have h_sub_compl : { ω | |B (t k.succ) ω - B (t k.castSucc) ω| < c * levyScale (1 / (n : ℝ)) } ⊆
          Z ⁻¹' Set.Iio x := by
        intro ω hω
        change Z ω < x
        have h_abs : |Z ω| = √(n : ℝ) * |B (t k.succ) ω - B (t k.castSucc) ω| := by
          dsimp [Z]
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h_lt : |Z ω| < x := by
          rw [h_abs]
          have h_mul : √(n : ℝ) * |B (t k.succ) ω - B (t k.castSucc) ω| <
              √(n : ℝ) * (c * levyScale (1 / (n : ℝ))) :=
            mul_lt_mul_of_pos_left hω (Real.sqrt_pos.mpr hn_pos)
          have h_eq_x : √(n : ℝ) * (c * levyScale (1 / (n : ℝ))) = x := by
            dsimp [x, levyScale]
            rw [one_div_div, div_one]
            have h_sqn : √(n : ℝ) * √(2 * (1 / (n : ℝ)) * Real.log (n : ℝ)) = √(2 * Real.log (n : ℝ)) := by
              rw [← Real.sqrt_mul hn_pos.le]
              congr 1
              field_simp [hn_pos.ne']
            rw [mul_left_comm, h_sqn]
          linarith
        exact lt_of_le_of_lt (le_abs_self (Z ω)) h_lt
      have h_tail := gaussianReal_tail_ge hZ_law hx_pos
      have h_Iio : P (Z ⁻¹' Set.Iio x) = 1 - P { ω | x ≤ Z ω } := by
        have h1 : P (Z ⁻¹' Set.Iio x) = Measure.map Z P (Set.Iio x) :=
          (Measure.map_apply_of_aemeasurable hZ_law.aemeasurable measurableSet_Iio).symm
        have h2 : P { ω | x ≤ Z ω } = Measure.map Z P (Set.Ici x) :=
          (Measure.map_apply_of_aemeasurable hZ_law.aemeasurable measurableSet_Ici).symm
        rw [h1, h2, hZ_law.map_eq, ← Set.compl_Ici, measure_compl measurableSet_Ici (measure_ne_top _ _),
          measure_univ]
      calc P { ω | |B (t k.succ) ω - B (t k.castSucc) ω| < c * levyScale (1 / (n : ℝ)) }
        _ ≤ P (Z ⁻¹' Set.Iio x) := measure_mono h_sub_compl
        _ = 1 - P { ω | x ≤ Z ω } := h_Iio
        _ ≤ 1 - ENNReal.ofReal p := tsub_le_tsub_left h_tail 1
        _ ≤ ENNReal.ofReal (1 - p) := by
          by_cases hp1 : p ≤ 1
          · rw [ENNReal.ofReal_sub 1 hp_nonneg, ENNReal.ofReal_one]
          · push Not at hp1
            have : 1 ≤ ENNReal.ofReal p := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal hp1.le
            rw [tsub_eq_zero_of_le this]
            exact bot_le
        _ ≤ ENNReal.ofReal (Real.exp (-p)) := by
            apply ENNReal.ofReal_le_ofReal
            linarith [Real.add_one_le_exp (-p)]
    calc ∏ k : Fin n, P { ω | |B (t k.succ) ω - B (t k.castSucc) ω| < c * levyScale (1 / (n : ℝ)) }
      _ ≤ ∏ _k : Fin n, ENNReal.ofReal (Real.exp (-p)) := Finset.prod_le_prod fun k _ => h_term k
      _ = (ENNReal.ofReal (Real.exp (-p))) ^ n := by simp
      _ = ENNReal.ofReal ((Real.exp (-p)) ^ n) := by rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
      _ = ENNReal.ofReal (Real.exp (-(n : ℝ) * p)) := by
          congr 1
          rw [← Real.rpow_natCast (Real.exp (-p)) n, ← Real.exp_mul]
          congr 1; ring
      _ ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h_rpow2 : 1 / (n : ℝ) ^ 2 = Real.exp (-(2 * Real.log (n : ℝ))) := by
            rw [Real.exp_neg, mul_comm 2 _, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_two, one_div]
          rw [h_rpow2]
          apply Real.exp_le_exp.mpr
          -- Need 2 * log n ≤ n * p
          have h_np : 2 * Real.log (n : ℝ) ≤ (n : ℝ) * p := by
            have hx_sq : x ^ 2 = 2 * c ^ 2 * Real.log (n : ℝ) := by
              dsimp [x]
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              ring
            have h_exp_x : Real.exp (-x ^ 2 / 2) = (n : ℝ) ^ (-c ^ 2) := by
              rw [hx_sq, show -(2 * c ^ 2 * Real.log (n : ℝ)) / 2 = Real.log (n : ℝ) * (-c ^ 2) by ring,
                ← Real.rpow_def_of_pos hn_pos]
            have hx2_ge : 1 ≤ x ^ 2 := by
              rw [hx_sq]
              have h_exp_le : Real.exp (1 / (2 * c ^ 2)) ≤ n := by
                exact le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (Real.exp (1 / (2 * c ^ 2))) ≤ n))
              have h_log_ge : 1 / (2 * c ^ 2) ≤ Real.log (n : ℝ) :=
                (Real.le_log_iff_exp_le hn_pos).mpr h_exp_le
              calc (1 : ℝ) = 2 * c ^ 2 * (1 / (2 * c ^ 2)) := by field_simp [hc0.ne']
                _ ≤ 2 * c ^ 2 * Real.log (n : ℝ) := by gcongr
            have h_x_bound : 1 / (2 * x) ≤ x / (x ^ 2 + 1) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have h_p_ge : (1 / (2 * √(2 * π) * c * √2)) *
                ((n : ℝ) ^ (1 - c ^ 2) / (Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ))) *
                Real.log (n : ℝ) ≤ (n : ℝ) * p := by
              have h_rpow_split : (n : ℝ) ^ (1 - c ^ 2) = (n : ℝ) * (n : ℝ) ^ (-c ^ 2) := by
                rw [show (1 - c ^ 2 : ℝ) = 1 + (-c ^ 2) by ring, Real.rpow_add hn_pos, Real.rpow_one]
              dsimp [p]
              rw [h_exp_x]
              calc (1 / (2 * √(2 * π) * c * √2)) *
                    ((n : ℝ) ^ (1 - c ^ 2) / (Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ))) *
                    Real.log (n : ℝ)
                _ = (n : ℝ) * ((1 / √(2 * π)) * (1 / (2 * x)) * (n : ℝ) ^ (-c ^ 2)) := by
                    rw [h_rpow_split]
                    dsimp [x]
                    have h_rt : √(2 * Real.log (n : ℝ)) = √2 * √(Real.log (n : ℝ)) :=
                      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
                    rw [h_rt]
                    have hsq_pos : 0 < √(Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
                    have h2_pos : (0 : ℝ) < √2 := by positivity
                    have hpi_pos : (0 : ℝ) < √(2 * π) := by positivity
                    field_simp [hlog_pos.ne', hc0.ne', hn_pos.ne', hsq_pos.ne', h2_pos.ne', hpi_pos.ne']
                _ ≤ (n : ℝ) * ((1 / √(2 * π)) * (x / (x ^ 2 + 1)) * (n : ℝ) ^ (-c ^ 2)) := by
                    gcongr
            calc 2 * Real.log (n : ℝ)
              _ = (1 / (2 * √(2 * π) * c * √2)) *
                    (4 * √(2 * π) * c * √2) * Real.log (n : ℝ) := by
                  field_simp [hc0.ne']
                  ring
              _ ≤ (1 / (2 * √(2 * π) * c * √2)) *
                    ((n : ℝ) ^ (1 - c ^ 2) / (Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ))) *
                    Real.log (n : ℝ) := by
                  gcongr
              _ ≤ (n : ℝ) * p := h_p_ge
          linarith
  have h_tsum_ne_top : (∑' n : ℕ, P (A n)) ≠ ⊤ := by
    have h_sum_real : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h_g_lt : (∑' n : ℕ, ENNReal.ofReal (1 / (n : ℝ) ^ 2)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h_sum_real]
      exact ENNReal.ofReal_lt_top
    exact ennreal_tsum_ne_top_of_eventually_le h_g_lt h_bound fun n => measure_lt_top P (A n)
  have h_ae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ A n := by
    have h_zero := MeasureTheory.measure_limsup_atTop_eq_zero h_tsum_ne_top
    rw [ae_iff]
    convert h_zero using 2
    ext ω
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.mem_ofPred_eq, Filter.eventually_atTop, not_forall, not_exists, not_not,
      Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, exists_prop]
  have h_ratio := levyScale_step_ratio (by positivity : 0 < ε / 2) (by linarith)
  rw [eventually_atTop] at h_ratio
  obtain ⟨N_r, hN_r⟩ := h_ratio
  filter_upwards [h_ae, hB.cont] with ω hω hcont_ω
  rw [eventually_atTop] at hω
  obtain ⟨N_ω, hN_ω⟩ := hω
  let N : ℕ := max (max N_r N_ω) 4
  have h_nhds : Set.Ioo (0 : ℝ) (min (1 / (N : ℝ)) (Real.exp (-1))) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  refine Filter.eventually_of_mem h_nhds fun h hh => ?_
  have hh0 : 0 < h := hh.1
  have hh_lt : h < min (1 / (N : ℝ)) (Real.exp (-1)) := hh.2
  have hh_N : h < 1 / (N : ℝ) := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_exp : h ≤ Real.exp (-1) := (lt_of_lt_of_le hh_lt (min_le_right _ _)).le
  let n : ℕ := Nat.ceil (1 / h)
  have hn_ge_1h : (1 / h : ℝ) ≤ n := Nat.le_ceil (1 / h)
  have hN_lt_1h : (N : ℝ) < 1 / h := (lt_div_iff₀ hh0).mpr (by simpa [mul_comm] using (lt_div_iff₀ (by positivity : (0 : ℝ) < N)).mp hh_N)
  have hn_gt_N : N < n := by
    exact_mod_cast lt_of_lt_of_le hN_lt_1h hn_ge_1h
  have hn_ge_N : N ≤ n := hn_gt_N.le
  have hn_ge_4 : 4 ≤ n := le_trans (le_max_right _ _) hn_ge_N
  have hn_ge_Nr : N_r ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge_N
  have hn_ge_Nω : N_ω ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge_N
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_inv_le : 1 / (n : ℝ) ≤ h := (div_le_iff₀ hn_pos).mpr (by simpa [mul_comm] using (div_le_iff₀ hh0).mp hn_ge_1h)
  have h_lt_pred : h < 1 / ((n - 1 : ℕ) : ℝ) := by
    have h_ceil_lt : (n : ℝ) - 1 < 1 / h :=
      sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / h))
    have h_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn1_pos' : 0 < (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge_4
      linarith
    rw [h_sub, lt_div_iff₀ hn1_pos']
    have h_mul : ((n : ℝ) - 1) * h < 1 := (lt_div_iff₀ hh0).mp h_ceil_lt
    linarith
  have h_not_in := hN_ω n hn_ge_Nω
  dsimp only [A] at h_not_in
  split_ifs at h_not_in with h_if
  swap
  · exfalso; omega
  rw [Set.mem_iInter, not_forall] at h_not_in
  obtain ⟨k, hk⟩ := h_not_in
  simp only [Set.mem_ofPred_eq, not_lt] at hk
  have h_mod_ge : c * levyScale (1 / (n : ℝ)) ≤ pathModulus (fun t => B t ω) (1 / (n : ℝ)) := by
    refine le_trans hk ?_
    have hk_le : ((k : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hk0_le : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast k.isLt.le
    let s : ℝ≥0 := ⟨(k : ℝ) / n, by positivity⟩
    let t : ℝ≥0 := ⟨((k : ℝ) + 1) / n, by positivity⟩
    have h_dist : |(t : ℝ) - s| ≤ 1 / (n : ℝ) := by
      change |((k : ℝ) + 1) / n - (k : ℝ) / n| ≤ 1 / (n : ℝ)
      rw [show ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / n by ring, abs_of_nonneg (by positivity)]
    have h_bdd := pathModulus_bddAbove hcont_ω (1 / (n : ℝ))
    exact le_csSup h_bdd ⟨t, s, hk_le, hk0_le, h_dist, rfl⟩
  have h_mod_h : c * levyScale (1 / (n : ℝ)) ≤ pathModulus (fun t => B t ω) h :=
    le_trans h_mod_ge (pathModulus_mono hcont_ω h_inv_le (by positivity))
  have h_pred_le_exp : 1 / ((n - 1 : ℕ) : ℝ) ≤ Real.exp (-1) := by
    have h_n4 : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge_4
    have h_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [h_sub]
    have h_exp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by linarith) (Real.exp_pos 1)]
    linarith
  have h_scale_h : levyScale h ≤ levyScale (1 / ((n - 1 : ℕ) : ℝ)) :=
    levyScale_monoOn ⟨hh0, hh_exp⟩ ⟨by positivity, h_pred_le_exp⟩ h_lt_pred.le
  have h_ratio_n := hN_r n hn_ge_Nr
  calc (1 - ε) * levyScale h
    _ ≤ c * (1 - ε / 2) * levyScale h := by
        have h_nonneg : 0 ≤ levyScale h := Real.sqrt_nonneg _
        have hc_mul : 1 - ε ≤ c * (1 - ε / 2) := by
          dsimp [c]
          nlinarith
        exact mul_le_mul_of_nonneg_right hc_mul h_nonneg
    _ ≤ c * (1 - ε / 2) * levyScale (1 / ((n - 1 : ℕ) : ℝ)) := by
        have : 0 ≤ c * (1 - ε / 2) := by positivity
        exact mul_le_mul_of_nonneg_left h_scale_h this
    _ = c * ((1 - ε / 2) * levyScale (1 / ((n - 1 : ℕ) : ℝ))) := by ring
    _ ≤ c * levyScale (1 / (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_left h_ratio_n hc0.le
    _ ≤ pathModulus (fun t => B t ω) h := h_mod_h

/-! ## Section 3: Almost Sure Upper Bound and Full Limit -/

private lemma brownian_dyadic_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ k : Fin (2 ^ m),
      |B ⟨((k : ℝ) + 1) / (2 ^ m : ℝ), by positivity⟩ ω -
        B ⟨(k : ℝ) / (2 ^ m : ℝ), by positivity⟩ ω| < 2 * levyScale (1 / (2 ^ m : ℝ)) := by
  let E : ℕ → Set Ω := fun m =>
    ⋃ k : Fin (2 ^ m), { ω | 2 * levyScale (1 / (2 ^ m : ℝ)) ≤
      |B ⟨((k : ℝ) + 1) / (2 ^ m : ℝ), by positivity⟩ ω -
        B ⟨(k : ℝ) / (2 ^ m : ℝ), by positivity⟩ ω| }
  have h_bound : ∀ᶠ m : ℕ in atTop, P (E m) ≤ ENNReal.ofReal (2 * (1 / 8 : ℝ) ^ m) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have h_union : P (E m) ≤ ∑ k : Fin (2 ^ m),
        P { ω | 2 * levyScale (1 / (2 ^ m : ℝ)) ≤
          |B ⟨((k : ℝ) + 1) / (2 ^ m : ℝ), by positivity⟩ ω -
            B ⟨(k : ℝ) / (2 ^ m : ℝ), by positivity⟩ ω| } :=
      (measure_iUnion_le _).trans_eq (tsum_fintype _)
    have h_term : ∀ k : Fin (2 ^ m),
        P { ω | 2 * levyScale (1 / (2 ^ m : ℝ)) ≤
          |B ⟨((k : ℝ) + 1) / (2 ^ m : ℝ), by positivity⟩ ω -
            B ⟨(k : ℝ) / (2 ^ m : ℝ), by positivity⟩ ω| } ≤
          ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ m) := by
      intro k
      let s : ℝ≥0 := ⟨(k : ℝ) / (2 ^ m : ℝ), by positivity⟩
      let t : ℝ≥0 := ⟨((k : ℝ) + 1) / (2 ^ m : ℝ), by positivity⟩
      have h_law := hB.toIsPreBrownianReal.hasLaw_sub t s
      have h_dist : nnDist t.val s.val = ⟨1 / (2 ^ m : ℝ), by positivity⟩ := by
        apply NNReal.eq
        change |((k : ℝ) + 1) / (2 ^ m : ℝ) - (k : ℝ) / (2 ^ m : ℝ)| = 1 / (2 ^ m : ℝ)
        rw [show ((k : ℝ) + 1) / 2 ^ m - (k : ℝ) / 2 ^ m = 1 / 2 ^ m by ring,
          abs_of_nonneg (by positivity)]
      rw [h_dist] at h_law
      have hx_nonneg : 0 ≤ 2 * levyScale (1 / (2 ^ m : ℝ)) := by
        have h_le : (1 : ℝ) / (2 ^ m : ℝ) < 1 := by
          rw [div_lt_one h2m_pos]
          have : (2 : ℝ) ^ 1 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
          linarith
        exact mul_nonneg (by norm_num) (levyScale_pos (by positivity) h_le).le
      have hv_pos : (0 : ℝ≥0) < ⟨1 / (2 ^ m : ℝ), by positivity⟩ := by
        change (0 : ℝ) < 1 / (2 ^ m : ℝ)
        positivity
      have h_tail := gaussianReal_abs_tail_le hv_pos h_law hx_nonneg
      refine h_tail.trans_eq ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 2
      change Real.exp (-((2 * levyScale (1 / (2 ^ m : ℝ))) ^ 2) / (2 * (1 / (2 ^ m : ℝ)))) =
        (1 / 16 : ℝ) ^ m
      have h_exp_eq : -((2 * levyScale (1 / (2 ^ m : ℝ))) ^ 2) / (2 * (1 / (2 ^ m : ℝ))) =
          -(4 * Real.log ((2 : ℝ) ^ m)) := by
        rw [levyScale, one_div_div, div_one]
        have h_log_nn : 0 ≤ Real.log ((2 : ℝ) ^ m) :=
          Real.log_nonneg (one_le_pow₀ (by norm_num))
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [h2m_pos.ne']
        ring
      rw [h_exp_eq, Real.exp_neg, show (4 : ℝ) * Real.log ((2 : ℝ) ^ m) = Real.log (((2 : ℝ) ^ m) ^ 4) by
        rw [Real.log_pow, Real.log_pow, Real.log_pow]; ring]
      rw [Real.exp_log (by positivity), inv_eq_one_div]
      rw [show (1 / 16 : ℝ) ^ m = 1 / ((2 : ℝ) ^ m) ^ 4 by
        rw [one_div_pow, one_div, one_div]
        congr 1
        rw [← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm 4 m]]
    calc P (E m)
      _ ≤ ∑ _k : Fin (2 ^ m), ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ m) :=
          h_union.trans (Finset.sum_le_sum fun k _ => h_term k)
      _ = (2 : ℝ≥0∞) ^ m * ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ m) := by simp
      _ = ENNReal.ofReal ((2 ^ m : ℝ) * (2 * (1 / 16 : ℝ) ^ m)) := by
          rw [show (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) from by
            rw [ENNReal.ofReal_pow (by norm_num)]; simp]
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 * (1 / 8 : ℝ) ^ m) := by
          congr 1
          rw [show (2 ^ m : ℝ) * (2 * (1 / 16 : ℝ) ^ m) = 2 * ((2 : ℝ) * (1 / 16 : ℝ)) ^ m by
            rw [mul_pow]; ring]
          norm_num
  have h_tsum_ne_top : (∑' m : ℕ, P (E m)) ≠ ⊤ := by
    have h_sum_real : Summable (fun m : ℕ => 2 * (1 / 8 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    have h_g_lt : (∑' m : ℕ, ENNReal.ofReal (2 * (1 / 8 : ℝ) ^ m)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) h_sum_real]
      exact ENNReal.ofReal_lt_top
    exact ennreal_tsum_ne_top_of_eventually_le h_g_lt h_bound fun m => measure_lt_top P (E m)
  have h_zero := MeasureTheory.measure_limsup_atTop_eq_zero h_tsum_ne_top
  have h_ae : ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ω ∉ E m := by
    rw [ae_iff]
    convert h_zero using 2
    ext ω
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.mem_ofPred_eq, Filter.eventually_atTop, not_forall, not_exists, not_not,
      Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, exists_prop]
  filter_upwards [h_ae] with ω hω
  filter_upwards [hω] with m hm k
  dsimp only [E] at hm
  rw [Set.mem_iUnion, not_exists] at hm
  have hk := hm k
  simp only [Set.mem_ofPred_eq, not_le] at hk
  exact hk

private lemma dyadic_telescoping {f : ℝ≥0 → ℝ} (hf : Continuous f) (n : ℕ)
    {g : ℕ → ℝ} (hg_nonneg : ∀ m, 0 ≤ g m) (hg_sum : Summable g)
    (hf_grid : ∀ m ≥ n, ∀ k : Fin (2 ^ m),
      |f ⟨((k : ℝ) + 1) / (2 ^ m : ℝ), by positivity⟩ -
        f ⟨(k : ℝ) / (2 ^ m : ℝ), by positivity⟩| ≤ g m)
    {s : ℝ≥0} (hs : s ≤ 1) :
    |f s - f ⟨(Nat.floor ((s : ℝ) * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ), by positivity⟩| ≤
      ∑' m : ℕ, g (n + m + 1) := by
  let pt : ℕ → ℝ≥0 := fun m => ⟨(Nat.floor ((s : ℝ) * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ), by positivity⟩
  have h_sum_shift : Summable (fun m : ℕ => g (n + m + 1)) := by
    have h_eq : (fun m : ℕ => g (n + m + 1)) = fun m => g (m + (n + 1)) := by
      ext m; congr 1; omega
    rw [h_eq]
    exact (summable_nat_add_iff (n + 1)).mpr hg_sum
  have h_tsum_nonneg : 0 ≤ ∑' m : ℕ, g (n + m + 1) :=
    tsum_nonneg fun m => hg_nonneg _
  rcases eq_or_lt_of_le hs with rfl | hs_lt
  · have h_pt1 : pt n = 1 := by
      ext
      change (Nat.floor (((1 : ℝ≥0) : ℝ) * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ) = (1 : ℝ)
      have h2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      rw [NNReal.coe_one, one_mul, show ((2 ^ n : ℝ)) = ((2 ^ n : ℕ) : ℝ) by norm_cast, Nat.floor_natCast,
        div_self (by positivity : ((2 ^ n : ℕ) : ℝ) ≠ 0)]
    have h_eq_pt : (⟨(Nat.floor (((1 : ℝ≥0) : ℝ) * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ), by positivity⟩ : ℝ≥0) = pt n := rfl
    rw [h_eq_pt, h_pt1, sub_self, abs_zero]
    exact h_tsum_nonneg
  have hs_real_lt : (s : ℝ) < 1 := hs_lt
  have h_step : ∀ m ≥ n, |f (pt (m + 1)) - f (pt m)| ≤ g (m + 1) := by
    intro m hm
    let q : ℕ := Nat.floor ((s : ℝ) * (2 ^ m : ℝ))
    have hq_le : (q : ℝ) ≤ (s : ℝ) * (2 ^ m : ℝ) := Nat.floor_le (by positivity)
    have hq_lt : (s : ℝ) * (2 ^ m : ℝ) < q + 1 := Nat.lt_floor_add_one _
    have h2m1_eq : (s : ℝ) * (2 ^ (m + 1) : ℝ) = 2 * ((s : ℝ) * (2 ^ m : ℝ)) := by
      rw [pow_succ]; ring
    have h_floor_ge : 2 * q ≤ Nat.floor ((s : ℝ) * (2 ^ (m + 1) : ℝ)) := by
      rw [Nat.le_floor_iff (by positivity), h2m1_eq]
      push_cast
      linarith
    have h_floor_lt : Nat.floor ((s : ℝ) * (2 ^ (m + 1) : ℝ)) < 2 * q + 2 := by
      rw [Nat.floor_lt (by positivity), h2m1_eq]
      push_cast
      linarith
    have hq_bound : q < 2 ^ m := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_ofNat]
      calc (q : ℝ) ≤ (s : ℝ) * (2 ^ m : ℝ) := hq_le
        _ < 1 * (2 ^ m : ℝ) := by gcongr
        _ = (2 ^ m : ℝ) := one_mul _
    rcases (by omega : Nat.floor ((s : ℝ) * (2 ^ (m + 1) : ℝ)) = 2 * q ∨
        Nat.floor ((s : ℝ) * (2 ^ (m + 1) : ℝ)) = 2 * q + 1) with h_eq | h_eq
    · have h_pt_eq : pt (m + 1) = pt m := by
        ext
        change (Nat.floor ((s : ℝ) * (2 ^ (m + 1) : ℝ)) : ℝ) / (2 ^ (m + 1) : ℝ) =
          (q : ℝ) / (2 ^ m : ℝ)
        rw [h_eq]
        push_cast
        have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [h2m_ne]
      rw [h_pt_eq, sub_self, abs_zero]
      exact hg_nonneg _
    · have h_pt_m : pt m = ⟨((2 * q : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ), by positivity⟩ := by
        apply NNReal.eq
        change (q : ℝ) / (2 ^ m : ℝ) = ((2 * q : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ)
        push_cast
        have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [h2m_ne]
      have h_pt_m1 : pt (m + 1) = ⟨(((2 * q : ℕ) : ℝ) + 1) / (2 ^ (m + 1) : ℝ), by positivity⟩ := by
        ext
        simp only [pt, h_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have h_2q_lt : 2 * q < 2 ^ (m + 1) := by
        rw [pow_succ]; omega
      rw [h_pt_m, h_pt_m1]
      exact hf_grid (m + 1) (by omega) ⟨2 * q, h_2q_lt⟩
  have h_fin : ∀ K : ℕ, |f (pt (n + K)) - f (pt n)| ≤ ∑ m ∈ Finset.range K, g (n + m + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      calc |f (pt (n + (K + 1))) - f (pt n)|
        _ = |(f (pt (n + K + 1)) - f (pt (n + K))) + (f (pt (n + K)) - f (pt n))| := by
            rw [← add_assoc]; congr 1; ring
        _ ≤ |f (pt (n + K + 1)) - f (pt (n + K))| + |f (pt (n + K)) - f (pt n)| := abs_add_le _ _
        _ ≤ g (n + K + 1) + ∑ m ∈ Finset.range K, g (n + m + 1) :=
            add_le_add (h_step (n + K) (Nat.le_add_right n K)) ih
        _ = ∑ m ∈ Finset.range K, g (n + m + 1) + g (n + K + 1) := by ring_nf
  have h_bound_K : ∀ K : ℕ, |f (pt (n + K)) - f (pt n)| ≤ ∑' m : ℕ, g (n + m + 1) := by
    intro K
    refine (h_fin K).trans (Summable.sum_le_tsum (Finset.range K) (fun m _ => hg_nonneg _) h_sum_shift)
  have h_pt_tend : Tendsto (fun K : ℕ => pt (n + K)) atTop (𝓝 s) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h_dist_le : ∀ K : ℕ, dist (pt (n + K)) s ≤ (1 / 2 : ℝ) ^ (n + K) := by
      intro K
      rw [NNReal.dist_eq, abs_sub_comm]
      have h_fl_le : (Nat.floor ((s : ℝ) * (2 ^ (n + K) : ℝ)) : ℝ) ≤ (s : ℝ) * (2 ^ (n + K) : ℝ) :=
        Nat.floor_le (by positivity)
      have h_lt_fl : (s : ℝ) * (2 ^ (n + K) : ℝ) < (Nat.floor ((s : ℝ) * (2 ^ (n + K) : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2_pos : (0 : ℝ) < (2 ^ (n + K) : ℝ) := by positivity
      have h_nonneg : 0 ≤ (s : ℝ) - (pt (n + K) : ℝ) := by
        change 0 ≤ (s : ℝ) - (Nat.floor ((s : ℝ) * (2 ^ (n + K) : ℝ)) : ℝ) / (2 ^ (n + K) : ℝ)
        rw [sub_nonneg, div_le_iff₀ h2_pos]
        exact h_fl_le
      rw [abs_of_nonneg h_nonneg]
      change (s : ℝ) - (Nat.floor ((s : ℝ) * (2 ^ (n + K) : ℝ)) : ℝ) / (2 ^ (n + K) : ℝ) ≤ (1 / 2 : ℝ) ^ (n + K)
      rw [sub_le_iff_le_add, one_div_pow, one_div]
      calc (s : ℝ) ≤ ((Nat.floor ((s : ℝ) * (2 ^ (n + K) : ℝ)) : ℝ) + 1) / (2 ^ (n + K) : ℝ) := by
            rw [le_div_iff₀ h2_pos]
            linarith
        _ = ((2 ^ (n + K) : ℝ))⁻¹ + (Nat.floor ((s : ℝ) * (2 ^ (n + K) : ℝ)) : ℝ) / (2 ^ (n + K) : ℝ) := by
            ring
    have h_geom : Tendsto (fun K : ℕ => (1 / 2 : ℝ) ^ (n + K)) atTop (𝓝 0) := by
      simp_rw [add_comm n]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat n)
    exact squeeze_zero (fun K => dist_nonneg) h_dist_le h_geom
  have h_f_tend : Tendsto (fun K : ℕ => |f (pt (n + K)) - f (pt n)|) atTop (𝓝 |f s - f (pt n)|) :=
    ((hf.continuousAt.tendsto.comp h_pt_tend).sub tendsto_const_nhds).abs
  exact le_of_tendsto h_f_tend (Eventually.of_forall h_bound_K)

private lemma levyScale_dyadic_tail_bound {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∑' m : ℕ, 2 * levyScale (1 / (2 ^ (n + r + m + 1) : ℝ)) ≤
      (2 * √2 / (1 - √(3 / 4))) * (√(3 / 4)) ^ r * levyScale (1 / (2 ^ (n + 1) : ℝ)) := by
  have h_bern : ∀ k : ℕ, (k : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ k := by
    intro k
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) k
    linarith [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num]
  have h_term : ∀ m : ℕ, 2 * levyScale (1 / (2 ^ (n + r + m + 1) : ℝ)) ≤
      2 * √2 * (√(3 / 4)) ^ (r + m) * levyScale (1 / (2 ^ (n + 1) : ℝ)) := by
    intro m
    have h_ratio_num : ((n + r + m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ (r + m) := by
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hn1_pos]
      have h_le : ((n + r + m + 1 : ℕ) : ℝ) ≤ ((r + m : ℕ) + 1 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
      exact h_le.trans (mul_le_mul_of_nonneg_right (by simpa using h_bern (r + m)) hn1_pos.le)
    rw [levyScale, levyScale, one_div_div, one_div_div, div_one, div_one]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h_rw1 : Real.log ((2 ^ (n + r + m + 1) : ℝ)) = ((n + r + m + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
    have h_rw2 : Real.log ((2 ^ (n + 1) : ℝ)) = ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
    rw [h_rw1, h_rw2]
    have h_sq : 2 * (1 / (2 ^ (n + r + m + 1) : ℝ)) * (((n + r + m + 1 : ℕ) : ℝ) * Real.log 2) ≤
        (√2 * (√(3 / 4)) ^ (r + m)) ^ 2 *
          (2 * (1 / (2 ^ (n + 1) : ℝ)) * (((n + 1 : ℕ) : ℝ) * Real.log 2)) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm (r + m) 2, pow_mul,
        Real.sq_sqrt (by norm_num)]
      have h_pow_split : (2 ^ (n + r + m + 1) : ℝ) = (2 ^ (n + 1) : ℝ) * (2 ^ (r + m) : ℝ) := by
        rw [← pow_add]; congr 1; omega
      have h_34 : ((3 / 4 : ℝ) ^ (r + m)) * (2 ^ (r + m) : ℝ) = (3 / 2 : ℝ) ^ (r + m) := by
        rw [← mul_pow]; norm_num
      rw [h_pow_split]
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h2n1_pos : (0 : ℝ) < (2 ^ (n + 1) : ℝ) := by positivity
      have h2rm_pos : (0 : ℝ) < (2 ^ (r + m) : ℝ) := by positivity
      calc 2 * (1 / ((2 ^ (n + 1) : ℝ) * (2 ^ (r + m) : ℝ))) * (((n + r + m + 1 : ℕ) : ℝ) * Real.log 2)
        _ = (2 * (1 / (2 ^ (n + 1) : ℝ)) * (((n + 1 : ℕ) : ℝ) * Real.log 2)) *
              ((1 / (2 ^ (r + m) : ℝ)) * (((n + r + m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
            field_simp [h2n1_pos.ne', h2rm_pos.ne', hn1_pos.ne']
        _ ≤ (2 * (1 / (2 ^ (n + 1) : ℝ)) * (((n + 1 : ℕ) : ℝ) * Real.log 2)) *
              ((1 / (2 ^ (r + m) : ℝ)) * (2 * (3 / 2 : ℝ) ^ (r + m))) := by
            gcongr
        _ = 2 * (3 / 4 : ℝ) ^ (r + m) *
              (2 * (1 / (2 ^ (n + 1) : ℝ)) * (((n + 1 : ℕ) : ℝ) * Real.log 2)) := by
            rw [← h_34]
            field_simp [h2rm_pos.ne']
    have h_sqrt : √(2 * (1 / (2 ^ (n + r + m + 1) : ℝ)) * (((n + r + m + 1 : ℕ) : ℝ) * Real.log 2)) ≤
        (√2 * (√(3 / 4)) ^ (r + m)) *
          √(2 * (1 / (2 ^ (n + 1) : ℝ)) * (((n + 1 : ℕ) : ℝ) * Real.log 2)) :=
      (Real.sqrt_le_sqrt h_sq).trans_eq (by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
    linarith
  have h_sum_geom : Summable (fun m : ℕ => 2 * √2 * (√(3 / 4)) ^ (r + m) * levyScale (1 / (2 ^ (n + 1) : ℝ))) := by
    have h_q : √(3 / 4) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h_g := (summable_geometric_of_lt_one (Real.sqrt_nonneg _) h_q).mul_left ((√(3 / 4)) ^ r)
    have h_g2 := (h_g.mul_left (2 * √2)).mul_right (levyScale (1 / (2 ^ (n + 1) : ℝ)))
    simpa [pow_add, mul_assoc] using h_g2
  have h_tsum_le : ∑' m : ℕ, 2 * levyScale (1 / (2 ^ (n + r + m + 1) : ℝ)) ≤
      ∑' m : ℕ, 2 * √2 * (√(3 / 4)) ^ (r + m) * levyScale (1 / (2 ^ (n + 1) : ℝ)) :=
    Summable.tsum_le_tsum h_term (Summable.of_nonneg_of_le (fun _ => by
      rw [levyScale]; positivity) h_term h_sum_geom) h_sum_geom
  refine h_tsum_le.trans_eq ?_
  have h_q : √(3 / 4) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h_geom_val : ∑' m : ℕ, (√(3 / 4)) ^ m = (1 - √(3 / 4))⁻¹ :=
    tsum_geometric_of_lt_one (Real.sqrt_nonneg _) h_q
  calc ∑' m : ℕ, 2 * √2 * (√(3 / 4)) ^ (r + m) * levyScale (1 / (2 ^ (n + 1) : ℝ))
    _ = ∑' m : ℕ, (2 * √2 * (√(3 / 4)) ^ r * levyScale (1 / (2 ^ (n + 1) : ℝ))) * (√(3 / 4)) ^ m := by
        congr 1; ext m; rw [pow_add]; ring
    _ = (2 * √2 * (√(3 / 4)) ^ r * levyScale (1 / (2 ^ (n + 1) : ℝ))) * ∑' m : ℕ, (√(3 / 4)) ^ m :=
        tsum_mul_left
    _ = (2 * √2 / (1 - √(3 / 4))) * (√(3 / 4)) ^ r * levyScale (1 / (2 ^ (n + 1) : ℝ)) := by
        rw [h_geom_val, div_eq_mul_inv]
        ring

private lemma levy_modulus_upper_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      pathModulus (fun t => B t ω) h ≤ (1 + ε) * levyScale h := by
  let c : ℝ := 1 + ε / 4
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hc0 : 0 < c := by linarith
  have hc_sq : 1 < c ^ 2 := by nlinarith
  have h_r_tail : Tendsto (fun r : ℕ =>
      (2 * √2 / (1 - √(3 / 4))) * (√(3 / 4)) ^ r) atTop (𝓝 0) := by
    have hq0 : 0 ≤ √(3 / 4) := Real.sqrt_nonneg _
    have hq1 : √(3 / 4) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul _
  have h_r_main : Tendsto (fun r : ℕ =>
      c * √(1 + 2 / (2 ^ r : ℝ))) atTop (𝓝 c) := by
    have h2 : Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h_inner : Tendsto (fun r : ℕ => 1 + 2 * (1 / 2 : ℝ) ^ r) atTop (𝓝 (1 + 2 * 0)) :=
      tendsto_const_nhds.add (h2.const_mul 2)
    have h_sqrt : Tendsto (fun r : ℕ => c * √(1 + 2 * (1 / 2 : ℝ) ^ r)) atTop (𝓝 c) := by
      simpa [mul_zero, add_zero, Real.sqrt_one, mul_one] using (h_inner.sqrt).const_mul c
    simpa [one_div_pow, div_eq_mul_inv] using h_sqrt
  have hr_ev1 := h_r_tail.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  have hr_ev2 := h_r_main.eventually (gt_mem_nhds (by dsimp [c]; linarith : c < 1 + ε / 2))
  obtain ⟨r, hr1, hr2, hr_ge2⟩ := (hr_ev1.and (hr_ev2.and (eventually_ge_atTop 2))).exists
  let F : ℕ → Set Ω := fun n =>
    ⋃ (j : Fin (2 ^ (n + r) + 1)) (l : Fin (2 ^ r + 2)),
      if hjl : 1 ≤ (l : ℕ) ∧ (j : ℕ) + (l : ℕ) ≤ 2 ^ (n + r) then
        { ω | c * levyScale ((l : ℝ) / (2 ^ (n + r) : ℝ)) ≤
          |B ⟨((j : ℝ) + (l : ℝ)) / (2 ^ (n + r) : ℝ), by positivity⟩ ω -
            B ⟨(j : ℝ) / (2 ^ (n + r) : ℝ), by positivity⟩ ω| }
      else ∅
  have h_F_tsum : (∑' n : ℕ, P (F n)) ≠ ⊤ := by
    let C_r : ℝ := 2 * 2 * ((2 ^ r + 2 : ℕ) : ℝ) * (((2 ^ r + 1 : ℕ) : ℝ) ^ (c ^ 2)) *
      (2 : ℝ) ^ ((1 - c ^ 2) * (r : ℝ))
    have hC_nonneg : 0 ≤ C_r := by positivity
    have h_ratio_lt : (2 : ℝ) ^ (1 - c ^ 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hc_sq)
    have h_F_bound : ∀ᶠ n : ℕ in atTop, P (F n) ≤ ENNReal.ofReal (C_r * ((2 : ℝ) ^ (1 - c ^ 2)) ^ n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h2nr_pos : (0 : ℝ) < (2 ^ (n + r) : ℝ) := by positivity
      have h_union : P (F n) ≤ ∑ j : Fin (2 ^ (n + r) + 1), ∑ l : Fin (2 ^ r + 2),
          P (if hjl : 1 ≤ (l : ℕ) ∧ (j : ℕ) + (l : ℕ) ≤ 2 ^ (n + r) then
            { ω | c * levyScale ((l : ℝ) / (2 ^ (n + r) : ℝ)) ≤
              |B ⟨((j : ℝ) + (l : ℝ)) / (2 ^ (n + r) : ℝ), by positivity⟩ ω -
                B ⟨(j : ℝ) / (2 ^ (n + r) : ℝ), by positivity⟩ ω| }
            else ∅) := by
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype]
        refine Finset.sum_le_sum fun j _ => ?_
        exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
      have h_term : ∀ (j : Fin (2 ^ (n + r) + 1)) (l : Fin (2 ^ r + 2)),
          P (if hjl : 1 ≤ (l : ℕ) ∧ (j : ℕ) + (l : ℕ) ≤ 2 ^ (n + r) then
            { ω | c * levyScale ((l : ℝ) / (2 ^ (n + r) : ℝ)) ≤
              |B ⟨((j : ℝ) + (l : ℝ)) / (2 ^ (n + r) : ℝ), by positivity⟩ ω -
                B ⟨(j : ℝ) / (2 ^ (n + r) : ℝ), by positivity⟩ ω| }
            else ∅) ≤
            ENNReal.ofReal (2 * ((2 ^ r + 1 : ℕ) : ℝ) ^ (c ^ 2) *
              (2 : ℝ) ^ (-(c ^ 2) * ((n + r : ℕ) : ℝ))) := by
        intro j l
        split_ifs with hjl
        · have hl1 : 1 ≤ (l : ℕ) := hjl.1
          have hjl_le : (j : ℕ) + (l : ℕ) ≤ 2 ^ (n + r) := hjl.2
          have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
          have h_v_pos : (0 : ℝ) < (l : ℝ) / (2 ^ (n + r) : ℝ) := div_pos hl_pos h2nr_pos
          have h_v_le1 : (l : ℝ) / (2 ^ (n + r) : ℝ) ≤ 1 := by
            rw [div_le_one h2nr_pos]
            exact_mod_cast le_trans (Nat.le_add_left _ _) hjl_le
          have h_log_nonneg : 0 ≤ Real.log (1 / ((l : ℝ) / (2 ^ (n + r) : ℝ))) :=
            Real.log_nonneg ((one_le_div h_v_pos).mpr h_v_le1)
          let s : ℝ≥0 := ⟨(j : ℝ) / (2 ^ (n + r) : ℝ), by positivity⟩
          let t : ℝ≥0 := ⟨((j : ℝ) + (l : ℝ)) / (2 ^ (n + r) : ℝ), by positivity⟩
          have h_law := hB.toIsPreBrownianReal.hasLaw_sub t s
          have h_dist : nnDist t.val s.val = ⟨(l : ℝ) / (2 ^ (n + r) : ℝ), by positivity⟩ := by
            ext
            simp only [coe_nnDist, Real.dist_eq]
            change |((j : ℝ) + (l : ℝ)) / (2 ^ (n + r) : ℝ) - (j : ℝ) / (2 ^ (n + r) : ℝ)| =
              (l : ℝ) / (2 ^ (n + r) : ℝ)
            rw [show ((j : ℝ) + (l : ℝ)) / (2 ^ (n + r) : ℝ) - (j : ℝ) / (2 ^ (n + r) : ℝ) =
              (l : ℝ) / (2 ^ (n + r) : ℝ) by ring, abs_of_nonneg (by positivity)]
          rw [h_dist] at h_law
          have hx_nonneg : 0 ≤ c * levyScale ((l : ℝ) / (2 ^ (n + r) : ℝ)) := by
            rw [levyScale]; positivity
          have h_tail := gaussianReal_abs_tail_le (NNReal.coe_pos.mp (by exact_mod_cast h_v_pos)) h_law hx_nonneg
          refine h_tail.trans ?_
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          change Real.exp (-((c * levyScale ((l : ℝ) / (2 ^ (n + r) : ℝ))) ^ 2) /
              (2 * ((l : ℝ) / (2 ^ (n + r) : ℝ)))) ≤
              ((2 ^ r + 1 : ℕ) : ℝ) ^ (c ^ 2) * (2 : ℝ) ^ (-(c ^ 2) * ((n + r : ℕ) : ℝ))
          have h_exp_eq : -((c * levyScale ((l : ℝ) / (2 ^ (n + r) : ℝ))) ^ 2) /
              (2 * ((l : ℝ) / (2 ^ (n + r) : ℝ))) =
              Real.log (((l : ℝ) / (2 ^ (n + r) : ℝ)) ^ (c ^ 2)) := by
            rw [levyScale, mul_pow, Real.sq_sqrt (by positivity), Real.log_rpow h_v_pos]
            have h_inv_log : Real.log (1 / ((l : ℝ) / (2 ^ (n + r) : ℝ))) =
                -Real.log ((l : ℝ) / (2 ^ (n + r) : ℝ)) := by
              rw [one_div, Real.log_inv]
            rw [h_inv_log]
            field_simp [h_v_pos.ne']
          rw [h_exp_eq, Real.exp_log (Real.rpow_pos_of_pos h_v_pos _)]
          have h_l_le : (l : ℝ) ≤ ((2 ^ r + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_of_lt_succ l.isLt
          have h_pow_eq : ((l : ℝ) / (2 ^ (n + r) : ℝ)) ^ (c ^ 2) =
              (l : ℝ) ^ (c ^ 2) * (2 : ℝ) ^ (-(c ^ 2) * ((n + r : ℕ) : ℝ)) := by
            rw [Real.div_rpow hl_pos.le h2nr_pos.le, div_eq_mul_inv]
            congr 1
            rw [← Real.rpow_neg h2nr_pos.le,
              show (2 ^ (n + r) : ℝ) = (2 : ℝ) ^ ((n + r : ℕ) : ℝ) by rw [Real.rpow_natCast],
              ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [h_pow_eq]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hl_pos.le h_l_le (by positivity))
            (by positivity)
        · simp
      calc P (F n)
        _ ≤ ∑ _j : Fin (2 ^ (n + r) + 1), ∑ _l : Fin (2 ^ r + 2),
              ENNReal.ofReal (2 * ((2 ^ r + 1 : ℕ) : ℝ) ^ (c ^ 2) *
                (2 : ℝ) ^ (-(c ^ 2) * ((n + r : ℕ) : ℝ))) :=
            h_union.trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => h_term j l)
        _ = ((2 ^ (n + r) + 1 : ℕ) : ℝ≥0∞) * ((2 ^ r + 2 : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (2 * ((2 ^ r + 1 : ℕ) : ℝ) ^ (c ^ 2) *
                (2 : ℝ) ^ (-(c ^ 2) * ((n + r : ℕ) : ℝ))) := by
            simp [mul_assoc]
        _ ≤ ENNReal.ofReal (C_r * ((2 : ℝ) ^ (1 - c ^ 2)) ^ n) := by
            rw [← ENNReal.ofReal_natCast (2 ^ (n + r) + 1),
              ← ENNReal.ofReal_natCast (2 ^ r + 2),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h_j_le : ((2 ^ (n + r) + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((n + r : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
              push_cast
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + r) := one_le_pow₀ (by norm_num)
              linarith
            have h_rpow_split : (2 : ℝ) ^ ((n + r : ℕ) : ℝ) * (2 : ℝ) ^ (-(c ^ 2) * ((n + r : ℕ) : ℝ)) =
                (2 : ℝ) ^ ((1 - c ^ 2) * (r : ℝ)) * ((2 : ℝ) ^ (1 - c ^ 2)) ^ n := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - c ^ 2)) n,
                ← Real.rpow_mul (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1
              push_cast
              ring
            calc ((2 ^ (n + r) + 1 : ℕ) : ℝ) * ((2 ^ r + 2 : ℕ) : ℝ) *
                  (2 * ((2 ^ r + 1 : ℕ) : ℝ) ^ (c ^ 2) * (2 : ℝ) ^ (-(c ^ 2) * ((n + r : ℕ) : ℝ)))
              _ ≤ (2 * (2 : ℝ) ^ ((n + r : ℕ) : ℝ)) * ((2 ^ r + 2 : ℕ) : ℝ) *
                    (2 * ((2 ^ r + 1 : ℕ) : ℝ) ^ (c ^ 2) * (2 : ℝ) ^ (-(c ^ 2) * ((n + r : ℕ) : ℝ))) := by
                  gcongr
              _ = 2 * 2 * ((2 ^ r + 2 : ℕ) : ℝ) * (((2 ^ r + 1 : ℕ) : ℝ) ^ (c ^ 2)) *
                    ((2 : ℝ) ^ ((n + r : ℕ) : ℝ) * (2 : ℝ) ^ (-(c ^ 2) * ((n + r : ℕ) : ℝ))) := by
                  ring
              _ = C_r * ((2 : ℝ) ^ (1 - c ^ 2)) ^ n := by
                  rw [h_rpow_split]
                  dsimp [C_r]
                  ring
    have h_sum_real : Summable (fun n : ℕ => C_r * ((2 : ℝ) ^ (1 - c ^ 2)) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) h_ratio_lt).mul_left C_r
    have h_g_lt : (∑' n : ℕ, ENNReal.ofReal (C_r * ((2 : ℝ) ^ (1 - c ^ 2)) ^ n)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h_sum_real]
      exact ENNReal.ofReal_lt_top
    exact ennreal_tsum_ne_top_of_eventually_le h_g_lt h_F_bound fun n => measure_lt_top P (F n)
  have h_F_ae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ F n := by
    have h_zero := MeasureTheory.measure_limsup_atTop_eq_zero h_F_tsum
    rw [ae_iff]
    convert h_zero using 2
    ext ω
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.mem_ofPred_eq, Filter.eventually_atTop, not_forall, not_exists, not_not,
      Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, exists_prop]
  filter_upwards [brownian_dyadic_tail hB, h_F_ae, hB.cont] with ω h_tail h_F hcont_ω
  rw [eventually_atTop] at h_tail h_F
  obtain ⟨N_t, hN_t⟩ := h_tail
  obtain ⟨N_F, hN_F⟩ := h_F
  obtain ⟨N_e, hN_e⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < Real.exp (-1) / 2)
  let N : ℕ := max (max N_t N_F) (max N_e 4)
  have h_nhds : Set.Ioo (0 : ℝ) (1 / (2 ^ (N + 1) : ℝ)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  refine Filter.eventually_of_mem h_nhds fun h hh => ?_
  have hh0 : 0 < h := hh.1
  have hh_N : h < 1 / (2 ^ (N + 1) : ℝ) := hh.2
  have hh_exp : h * (1 + 2 / (2 ^ r : ℝ)) ≤ Real.exp (-1) := by
    have h_2r : 2 / (2 ^ r : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (2 : ℝ) ^ 1 ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h_N_lt : (N + 1 : ℝ) < 2 ^ (N + 1) := by
      have := Nat.lt_two_pow_self (n := N + 1)
      exact_mod_cast this
    have h_1_2N : 1 / (2 ^ (N + 1) : ℝ) < Real.exp (-1) / 2 := by
      calc 1 / (2 ^ (N + 1) : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := by
            gcongr
            exact_mod_cast Nat.lt_two_pow_self
        _ < Real.exp (-1) / 2 := by
            refine lt_of_le_of_lt ?_ hN_e
            gcongr
            exact_mod_cast Nat.succ_le_succ (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left (by linarith : 1 + 2 / (2 ^ r : ℝ) ≤ 2) hh0.le]
  let m_fl : ℕ := Nat.floor (1 / h)
  have hm_ge : 2 ^ (N + 1) ≤ m_fl := by
    rw [Nat.le_floor_iff (by positivity)]
    have h_2N_lt : (2 ^ (N + 1) : ℝ) < 1 / h :=
      (lt_div_iff₀ hh0).mpr (by simpa [mul_comm] using (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (N + 1))).mp hh_N)
    exact_mod_cast h_2N_lt.le
  have hm_pos : 0 < m_fl := lt_of_lt_of_le (by positivity) hm_ge
  let n : ℕ := Nat.log 2 m_fl
  have hn_ge : N + 1 ≤ n := (Nat.le_log_iff_pow_le (by norm_num) hm_pos.ne').mpr hm_ge
  have hn_ge_Nt : N_t ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (Nat.le_succ N) hn_ge)
  have hn_ge_NF : N_F ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (Nat.le_succ N) hn_ge)
  have hn_ge_1 : 1 ≤ n := by omega
  have h_pow_le_h : 1 / (2 ^ (n + 1) : ℝ) < h := by
    have h_lt_pow : (m_fl : ℝ) + 1 ≤ (2 ^ (n + 1) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m_fl
    have h_1h_lt : 1 / h < (2 ^ (n + 1) : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one (1 / h)) h_lt_pow
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n + 1))).mpr
      (by simpa [mul_comm] using (div_lt_iff₀ hh0).mp h_1h_lt)
  have h_le_pow : h ≤ 1 / (2 ^ n : ℝ) := by
    have h_pow_le : (2 ^ n : ℝ) ≤ (m_fl : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hm_pos.ne'
    have h_pow_le_1h : (2 ^ n : ℝ) ≤ 1 / h := h_pow_le.trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
    simpa [mul_comm] using (le_div_iff₀ hh0).mp h_pow_le_1h
  have h_h_lt1 : h < 1 := by
    refine lt_of_le_of_lt h_le_pow ?_
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.one_lt_two_pow (by omega)
  have h_h_le_exp : h ≤ Real.exp (-1) := by
    have h1_le : (1 : ℝ) ≤ 1 + 2 / (2 ^ r : ℝ) := le_add_of_nonneg_right (by positivity)
    exact (le_mul_of_one_le_right hh0.le h1_le).trans hh_exp
  have h_summable_g : Summable (fun m : ℕ => 2 * levyScale (1 / (2 ^ m : ℝ))) := by
    have h_q : √(3 / 4) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h_geom : Summable (fun m : ℕ => 4 * √(Real.log 2) * (√(3 / 4)) ^ m) :=
      (summable_geometric_of_lt_one (Real.sqrt_nonneg _) h_q).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by rw [levyScale]; positivity) (fun m => ?_) h_geom
    have hm_bern : (m : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ m := by
      have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) m
      linarith [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num]
    rw [levyScale, one_div_div, div_one, Real.log_pow]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h_sq : 2 * (1 / (2 ^ m : ℝ)) * ((m : ℝ) * Real.log 2) ≤
        (2 * √(Real.log 2) * (√(3 / 4)) ^ m) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlog2, ← pow_mul, mul_comm m 2, pow_mul,
        Real.sq_sqrt (by norm_num)]
      have h_34 : ((3 / 4 : ℝ) ^ m) * (2 ^ m : ℝ) = (3 / 2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      calc 2 * (1 / (2 ^ m : ℝ)) * ((m : ℝ) * Real.log 2)
        _ ≤ 2 * (1 / (2 ^ m : ℝ)) * (2 * (3 / 2 : ℝ) ^ m * Real.log 2) := by gcongr
        _ = 4 * Real.log 2 * ((3 / 2 : ℝ) ^ m / (2 ^ m : ℝ)) := by ring
        _ = 4 * Real.log 2 * (3 / 4 : ℝ) ^ m := by rw [← h_34]; field_simp [h2m_pos.ne']
        _ = 2 ^ 2 * Real.log 2 * (3 / 4 : ℝ) ^ m := by norm_num
    have h_sqrt := (Real.sqrt_le_sqrt h_sq).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  refine csSup_le ⟨0, 0, 0, bot_le, bot_le, by simp [hh0.le], by simp⟩ ?_
  rintro d ⟨s, t, hs, ht, hst, rfl⟩
  wlog h_st : s ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact this t s ht hs (by rw [abs_sub_comm]; exact hst) (le_of_not_ge h_st)
  let s' : ℝ≥0 := ⟨(Nat.floor ((s : ℝ) * (2 ^ (n + r) : ℝ)) : ℝ) / (2 ^ (n + r) : ℝ), by positivity⟩
  let t' : ℝ≥0 := ⟨(Nat.floor ((t : ℝ) * (2 ^ (n + r) : ℝ)) : ℝ) / (2 ^ (n + r) : ℝ), by positivity⟩
  have hs_tail : |B s ω - B s' ω| ≤ (ε / 4) * levyScale h := by
    have h_tel := dyadic_telescoping hcont_ω (n + r) (fun _ => by rw [levyScale]; positivity)
      h_summable_g (fun m hm k => (hN_t m (by omega) k).le) hs
    have h_tail_b := levyScale_dyadic_tail_bound hn_ge_1 (by omega : 1 ≤ r)
    have h_scale_le : levyScale (1 / (2 ^ (n + 1) : ℝ)) ≤ levyScale h :=
      levyScale_monoOn ⟨by positivity, by
        have h_1h_exp : 1 / (2 ^ (n + 1) : ℝ) ≤ h := h_pow_le_h.le
        exact h_1h_exp.trans h_h_le_exp⟩ ⟨hh0, h_h_le_exp⟩ h_pow_le_h.le
    calc |B s ω - B s' ω|
      _ ≤ ∑' m : ℕ, 2 * levyScale (1 / (2 ^ (n + r + m + 1) : ℝ)) := h_tel
      _ ≤ (2 * √2 / (1 - √(3 / 4))) * (√(3 / 4)) ^ r * levyScale (1 / (2 ^ (n + 1) : ℝ)) := h_tail_b
      _ ≤ (ε / 4) * levyScale (1 / (2 ^ (n + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right hr1.le (by rw [levyScale]; positivity)
      _ ≤ (ε / 4) * levyScale h := by gcongr
  have ht_tail : |B t ω - B t' ω| ≤ (ε / 4) * levyScale h := by
    have h_tel := dyadic_telescoping hcont_ω (n + r) (fun _ => by rw [levyScale]; positivity)
      h_summable_g (fun m hm k => (hN_t m (by omega) k).le) ht
    have h_tail_b := levyScale_dyadic_tail_bound hn_ge_1 (by omega : 1 ≤ r)
    have h_scale_le : levyScale (1 / (2 ^ (n + 1) : ℝ)) ≤ levyScale h :=
      levyScale_monoOn ⟨by positivity, h_pow_le_h.le.trans h_h_le_exp⟩ ⟨hh0, h_h_le_exp⟩ h_pow_le_h.le
    calc |B t ω - B t' ω|
      _ ≤ ∑' m : ℕ, 2 * levyScale (1 / (2 ^ (n + r + m + 1) : ℝ)) := h_tel
      _ ≤ (2 * √2 / (1 - √(3 / 4))) * (√(3 / 4)) ^ r * levyScale (1 / (2 ^ (n + 1) : ℝ)) := h_tail_b
      _ ≤ (ε / 4) * levyScale (1 / (2 ^ (n + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right hr1.le (by rw [levyScale]; positivity)
      _ ≤ (ε / 4) * levyScale h := by gcongr
  have h_main : |B t' ω - B s' ω| ≤ (1 + ε / 2) * levyScale h := by
    let j : ℕ := Nat.floor ((s : ℝ) * (2 ^ (n + r) : ℝ))
    let q : ℕ := Nat.floor ((t : ℝ) * (2 ^ (n + r) : ℝ))
    have hjq : j ≤ q := Nat.floor_mono (mul_le_mul_of_nonneg_right h_st (by positivity))
    rcases eq_or_lt_of_le hjq with h_eq | h_lt
    · have : t' = s' := by ext; simp [t', s', j, q, h_eq]
      rw [this, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (levyScale_pos hh0 h_h_lt1).le
    · let l : ℕ := q - j
      have hl1 : 1 ≤ l := by omega
      have h2nr_pos : (0 : ℝ) < (2 ^ (n + r) : ℝ) := by positivity
      have hq_le_2nr : q ≤ 2 ^ (n + r) := by
        refine Nat.floor_le_of_le ?_
        calc (t : ℝ) * (2 ^ (n + r) : ℝ) ≤ 1 * (2 ^ (n + r) : ℝ) := by gcongr; exact ht
          _ = ((2 ^ (n + r) : ℕ) : ℝ) := by push_cast; ring
      have h_l_dist : (l : ℝ) / (2 ^ (n + r) : ℝ) ≤ h * (1 + 2 / (2 ^ r : ℝ)) := by
        have hj_gt : (s : ℝ) * (2 ^ (n + r) : ℝ) - 1 < j := by
          linarith [Nat.lt_floor_add_one ((s : ℝ) * (2 ^ (n + r) : ℝ))]
        have hq_le : (q : ℝ) ≤ (t : ℝ) * (2 ^ (n + r) : ℝ) := Nat.floor_le (by positivity)
        have hl_cast : (l : ℝ) = (q : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub hjq]
        have hts_le : (t : ℝ) - (s : ℝ) ≤ h := by
          have : |(s : ℝ) - (t : ℝ)| = (t : ℝ) - (s : ℝ) := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h_st))]
          linarith
        have h_1_2nr : 1 / (2 ^ (n + r) : ℝ) ≤ h * (2 / (2 ^ r : ℝ)) := by
          have h_eq_2nr : 1 / (2 ^ (n + r) : ℝ) = (1 / (2 ^ (n + 1) : ℝ)) * (2 / (2 ^ r : ℝ)) := by
            rw [pow_add]
            have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
            have h2r_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
            rw [pow_succ]
            field_simp [h2n_ne, h2r_ne]
          rw [h_eq_2nr]
          gcongr
        calc (l : ℝ) / (2 ^ (n + r) : ℝ)
          _ = ((q : ℝ) - (j : ℝ)) / (2 ^ (n + r) : ℝ) := by rw [hl_cast]
          _ ≤ ((t : ℝ) * (2 ^ (n + r) : ℝ) - ((s : ℝ) * (2 ^ (n + r) : ℝ) - 1)) / (2 ^ (n + r) : ℝ) := by
              gcongr
          _ = ((t : ℝ) - (s : ℝ)) + 1 / (2 ^ (n + r) : ℝ) := by
              field_simp [h2nr_pos.ne']; ring
          _ ≤ h + h * (2 / (2 ^ r : ℝ)) := add_le_add hts_le h_1_2nr
          _ = h * (1 + 2 / (2 ^ r : ℝ)) := by ring
      have hl_le_2r1 : l ≤ 2 ^ r + 1 := by
        have hl_div : (l : ℝ) / (2 ^ (n + r) : ℝ) ≤ (1 / (2 ^ n : ℝ)) * (1 + 2 / (2 ^ r : ℝ)) := by
          refine h_l_dist.trans (mul_le_mul_of_nonneg_right h_le_pow (by positivity))
        have h_rhs : (1 / (2 ^ n : ℝ)) * (1 + 2 / (2 ^ r : ℝ)) = ((2 ^ r + 2 : ℕ) : ℝ) / (2 ^ (n + r) : ℝ) := by
          rw [pow_add]
          have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
          have h2r_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [h2n_ne, h2r_ne]
        -- Wait: 2^r + 2! Let's check Fin (2^r + 2): l < 2^r + 2 means l ≤ 2^r + 1!
        -- Actually with (1 + 2/2^r), (1/2^n) * (1 + 2/2^r) = (2^r + 2) / 2^(n+r), which gives l ≤ 2^r + 2 (so Fin (2^r + 3))!
        -- OR even simpler: h ≤ 2^(-n) and 1/2^(n+r) = (1/2^n)*(1/2^r) gives l ≤ 2^r + 1 DIRECTLY!
        have h_l_tight : (l : ℝ) / (2 ^ (n + r) : ℝ) ≤ ((2 ^ r + 1 : ℕ) : ℝ) / (2 ^ (n + r) : ℝ) := by
          have hj_gt : (s : ℝ) * (2 ^ (n + r) : ℝ) - 1 < j := by
            linarith [Nat.lt_floor_add_one ((s : ℝ) * (2 ^ (n + r) : ℝ))]
          have hq_le : (q : ℝ) ≤ (t : ℝ) * (2 ^ (n + r) : ℝ) := Nat.floor_le (by positivity)
          have hl_cast : (l : ℝ) = (q : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hjq]
          have hts_le : (t : ℝ) - (s : ℝ) ≤ 1 / (2 ^ n : ℝ) := by
            have : |(s : ℝ) - (t : ℝ)| = (t : ℝ) - (s : ℝ) := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h_st))]
            linarith
          calc (l : ℝ) / (2 ^ (n + r) : ℝ)
            _ = ((q : ℝ) - (j : ℝ)) / (2 ^ (n + r) : ℝ) := by rw [hl_cast]
            _ ≤ ((t : ℝ) * (2 ^ (n + r) : ℝ) - ((s : ℝ) * (2 ^ (n + r) : ℝ) - 1)) / (2 ^ (n + r) : ℝ) := by
                gcongr
            _ = ((t : ℝ) - (s : ℝ)) + 1 / (2 ^ (n + r) : ℝ) := by
                field_simp [h2nr_pos.ne']; ring
            _ ≤ 1 / (2 ^ n : ℝ) + 1 / (2 ^ (n + r) : ℝ) := by gcongr
            _ = ((2 ^ r + 1 : ℕ) : ℝ) / (2 ^ (n + r) : ℝ) := by
                rw [pow_add]; push_cast
                have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
                have h2r_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
                field_simp [h2n_ne, h2r_ne]
        exact_mod_cast (div_le_div_iff_of_pos_right h2nr_pos).mp h_l_tight
      have h_not_F := hN_F n hn_ge_NF
      dsimp only [F] at h_not_F
      rw [Set.mem_iUnion, not_exists] at h_not_F
      have h_not_Fj := h_not_F ⟨j, by omega⟩
      rw [Set.mem_iUnion, not_exists] at h_not_Fj
      have h_not_Fjl := h_not_Fj ⟨l, by omega⟩
      split_ifs at h_not_Fjl
      · rw [Set.mem_ofPred_eq, not_le] at h_not_Fjl
        have hs'_eq : (⟨(j : ℝ) / (2 ^ (n + r) : ℝ), by positivity⟩ : ℝ≥0) = s' := rfl
        have ht'_eq : (⟨((j : ℝ) + (l : ℝ)) / (2 ^ (n + r) : ℝ), by positivity⟩ : ℝ≥0) = t' := by
          ext
          change ((j : ℝ) + (l : ℝ)) / (2 ^ (n + r) : ℝ) = (q : ℝ) / (2 ^ (n + r) : ℝ)
          rw [Nat.cast_sub hjq]
          ring
        rw [hs'_eq, ht'_eq] at h_not_Fjl
        have hl_pos_r : (0 : ℝ) < (l : ℝ) / (2 ^ (n + r) : ℝ) := by positivity
        have h_scale_l : levyScale ((l : ℝ) / (2 ^ (n + r) : ℝ)) ≤
            levyScale (h * (1 + 2 / (2 ^ r : ℝ))) :=
          levyScale_monoOn ⟨hl_pos_r, h_l_dist.trans hh_exp⟩ ⟨by positivity, hh_exp⟩ h_l_dist
        have h_scale_mul : levyScale (h * (1 + 2 / (2 ^ r : ℝ))) ≤
            √(1 + 2 / (2 ^ r : ℝ)) * levyScale h := by
          rw [levyScale, levyScale, ← Real.sqrt_mul (by positivity)]
          apply Real.sqrt_le_sqrt
          have h_log_le : Real.log (1 / (h * (1 + 2 / (2 ^ r : ℝ)))) ≤ Real.log (1 / h) := by
            apply Real.log_le_log (by positivity)
            rw [one_div, one_div, inv_le_inv₀ (by positivity) hh0]
            exact le_mul_of_one_le_right hh0.le (le_add_of_nonneg_right (by positivity))
          calc 2 * (h * (1 + 2 / (2 ^ r : ℝ))) * Real.log (1 / (h * (1 + 2 / (2 ^ r : ℝ))))
            _ ≤ 2 * (h * (1 + 2 / (2 ^ r : ℝ))) * Real.log (1 / h) := by gcongr
            _ = (1 + 2 / (2 ^ r : ℝ)) * (2 * h * Real.log (1 / h)) := by ring
        calc |B t' ω - B s' ω|
          _ ≤ c * levyScale ((l : ℝ) / (2 ^ (n + r) : ℝ)) := h_not_Fjl.le
          _ ≤ c * levyScale (h * (1 + 2 / (2 ^ r : ℝ))) := by gcongr
          _ ≤ c * (√(1 + 2 / (2 ^ r : ℝ)) * levyScale h) := by gcongr
          _ = (c * √(1 + 2 / (2 ^ r : ℝ))) * levyScale h := by ring
          _ ≤ (1 + ε / 2) * levyScale h :=
              mul_le_mul_of_nonneg_right hr2.le (by rw [levyScale]; positivity)
      · exfalso
        have hjl_nat : j + l ≤ 2 ^ (n + r) := by dsimp [l]; omega
        exact ‹¬ (1 ≤ (⟨l, by omega⟩ : Fin (2 ^ r + 2)).val ∧
          (⟨j, by omega⟩ : Fin (2 ^ (n + r) + 1)).val + (⟨l, by omega⟩ : Fin (2 ^ r + 2)).val ≤ 2 ^ (n + r))›
          ⟨hl1, hjl_nat⟩
  calc |B s ω - B t ω|
    _ = |(B s ω - B s' ω) + ((B s' ω - B t' ω) + (B t' ω - B t ω))| := by congr 1; ring
    _ ≤ |B s ω - B s' ω| + |B s' ω - B t' ω + (B t' ω - B t ω)| := abs_add_le _ _
    _ ≤ |B s ω - B s' ω| + (|B s' ω - B t' ω| + |B t' ω - B t ω|) := by
        gcongr
        exact abs_add_le _ _
    _ = |B s ω - B s' ω| + |B t' ω - B s' ω| + |B t ω - B t' ω| := by
        rw [abs_sub_comm (B s' ω) (B t' ω), abs_sub_comm (B t' ω) (B t ω)]; ring
    _ ≤ (ε / 4) * levyScale h + (1 + ε / 2) * levyScale h + (ε / 4) * levyScale h :=
        add_le_add (add_le_add hs_tail h_main) ht_tail
    _ = (1 + ε) * levyScale h := by ring

/-- **Lévy's modulus of continuity theorem** (`Q6711207`):
For a standard real Brownian motion `B`, almost surely
`lim_{h → 0⁺} (sup_{s, t ∈ [0, 1], |s - t| ≤ h} |B s ω - B t ω|) / √(2 * h * log(1 / h)) = 1`. -/
theorem levy_modulus_of_continuity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun h => pathModulus (fun t => B t ω) h / levyScale h)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have h_lower : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      (1 - 1 / ((m + 2 : ℕ) : ℝ)) * levyScale h ≤ pathModulus (fun t => B t ω) h :=
    ae_all_iff.mpr fun m => levy_modulus_lower_eps hB (by positivity)
      (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < m + 2))
  have h_upper : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      pathModulus (fun t => B t ω) h ≤ (1 + 1 / ((m + 2 : ℕ) : ℝ)) * levyScale h :=
    ae_all_iff.mpr fun m => levy_modulus_upper_eps hB (by positivity)
  filter_upwards [h_lower, h_upper] with ω hω_lo hω_hi
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have h_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds one_pos)
  filter_upwards [hω_lo (m), hω_hi (m), Filter.eventually_of_mem h_mem fun h hh => hh] with h hlo hhi hh
  have hs_pos := levyScale_pos hh.1 hh.2
  have h_div_lo : 1 - 1 / ((m + 2 : ℕ) : ℝ) ≤ pathModulus (fun t => B t ω) h / levyScale h :=
    (le_div_iff₀ hs_pos).mpr hlo
  have h_div_hi : pathModulus (fun t => B t ω) h / levyScale h ≤ 1 + 1 / ((m + 2 : ℕ) : ℝ) :=
    (div_le_iff₀ hs_pos).mpr hhi
  have hm' : 1 / ((m + 2 : ℕ) : ℝ) < ε := by
    refine lt_of_le_of_lt ?_ hm
    gcongr
    exact_mod_cast (by omega : m + 1 ≤ m + 2)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Lévy's modulus of continuity (lower bound)**:
Almost surely, `liminf_{h → 0⁺} ω_B(h) / √(2 h log(1/h)) ≥ 1`. -/
theorem levy_modulus_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, 1 ≤ Filter.liminf (fun h => pathModulus (fun t => B t ω) h / levyScale h)
      (nhdsWithin 0 (Set.Ioi 0)) := by
  filter_upwards [levy_modulus_of_continuity hB] with ω hω
  rw [hω.liminf_eq]

/-- **Lévy's modulus of continuity (upper bound)**:
Almost surely, `limsup_{h → 0⁺} ω_B(h) / √(2 h log(1/h)) ≤ 1`. -/
theorem levy_modulus_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Filter.limsup (fun h => pathModulus (fun t => B t ω) h / levyScale h)
      (nhdsWithin 0 (Set.Ioi 0)) ≤ 1 := by
  filter_upwards [levy_modulus_of_continuity hB] with ω hω
  rw [hω.limsup_eq]

end LevyModulus
