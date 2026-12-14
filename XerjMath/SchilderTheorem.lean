/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib

@[expose] public section

/-!
# Schilder's Theorem (Large Deviations for Scaled Brownian Motion)

This file formalizes Schilder's large deviation principle for scaled Brownian motion `√ε B` on
`C([0, 1], ℝ)`:

* Section 1 (`gaussian_tail_bound`, `gaussian_pi_ldp_lower`): Finite-dimensional Gaussian tail
  bounds and LDP lower bound with rate `(1/2) ∑ x_k²`.
* Section 2 (`Partition01`, `cameronMartinEnergy`, `cameronMartinEnergy_compact_sublevel`,
  `piecewiseLinear`): The Cameron-Martin energy rate function `I(f)`, lower semicontinuity,
  compactness of sublevel sets via Arzelà-Ascoli, and dyadic polygonal approximations.
* Section 3 (`IsBrownianMotion`, `schilder_ldp_lower`, `schilder_ldp_upper`): Exponential
  approximation via dyadic increments and Schilder's LDP lower and upper bounds on `C([0, 1], ℝ)`.
-/

namespace SchilderTheorem

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

/-! ### Section 1: Finite-Dimensional Gaussian Tail and LDP Bounds -/

/-- Gaussian tail bound: if `X ~ gaussianReal 0 v` with `0 < v`, then for every `u ≥ 0`,
`P(|X| ≥ u) ≤ 2 * exp (-u² / (2 v))`. -/
theorem gaussian_tail_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hX : HasLaw X (gaussianReal 0 v) P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |X ω|} ≤ 2 * Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < v := hv
  let t : ℝ := u / (v : ℝ)
  have ht_nonneg : 0 ≤ t := div_nonneg hu hv_pos.le
  have h_pos_tail : P.real {ω | u ≤ X ω} ≤ Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by
    have h_int : Integrable (fun ω => Real.exp (t * X ω)) P := by
      have h_law := hX.aemeasurable
      change Integrable ((fun x => Real.exp (t * x)) ∘ X) P
      rw [← integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) h_law, hX.map_eq]
      exact integrable_exp_mul_gaussianReal t
    have h_markov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => (Real.exp_pos _).le) h_int (Real.exp (t * u))
    have h_sub : {ω | u ≤ X ω} ⊆ {ω | Real.exp (t * u) ≤ Real.exp (t * X ω)} := by
      intro ω hω
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht_nonneg)
    have h_mono := measureReal_mono h_sub (measure_ne_top P _)
    have h_mgf : ∫ ω, Real.exp (t * X ω) ∂P = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      have := mgf_gaussianReal hX t
      simpa [mgf] using this
    have h_mul : Real.exp (t * u) * P.real {ω | u ≤ X ω} ≤ Real.exp ((v : ℝ) * t ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_left h_mono (Real.exp_pos _).le).trans (h_markov.trans_eq h_mgf)
    have h_div := (le_div_iff₀' (Real.exp_pos (t * u))).mpr h_mul
    have h_exp_eq : Real.exp ((v : ℝ) * t ^ 2 / 2) / Real.exp (t * u) =
        Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [t]
      field_simp [hv_pos.ne']
      ring
    exact h_div.trans_eq h_exp_eq
  have h_neg_tail : P.real {ω | u ≤ -X ω} ≤ Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by
    have h_neg_law : HasLaw (-X) (gaussianReal 0 v) P := by
      simpa using gaussianReal_neg hX
    have h_int : Integrable (fun ω => Real.exp (t * (-X ω))) P := by
      change Integrable ((fun x => Real.exp (t * x)) ∘ (-X)) P
      rw [← integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
        h_neg_law.aemeasurable, h_neg_law.map_eq]
      exact integrable_exp_mul_gaussianReal t
    have h_markov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => (Real.exp_pos _).le) h_int (Real.exp (t * u))
    have h_sub : {ω | u ≤ -X ω} ⊆ {ω | Real.exp (t * u) ≤ Real.exp (t * (-X ω))} := by
      intro ω hω
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht_nonneg)
    have h_mono := measureReal_mono h_sub (measure_ne_top P _)
    have h_mgf : ∫ ω, Real.exp (t * (-X ω)) ∂P = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      have := mgf_gaussianReal h_neg_law t
      simpa [mgf] using this
    have h_mul : Real.exp (t * u) * P.real {ω | u ≤ -X ω} ≤ Real.exp ((v : ℝ) * t ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_left h_mono (Real.exp_pos _).le).trans (h_markov.trans_eq h_mgf)
    have h_div := (le_div_iff₀' (Real.exp_pos (t * u))).mpr h_mul
    have h_exp_eq : Real.exp ((v : ℝ) * t ^ 2 / 2) / Real.exp (t * u) =
        Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [t]
      field_simp [hv_pos.ne']
      ring
    exact h_div.trans_eq h_exp_eq
  have h_union : {ω | u ≤ |X ω|} ⊆ {ω | u ≤ X ω} ∪ {ω | u ≤ -X ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · left; exact h
    · right; exact h
  calc P.real {ω | u ≤ |X ω|}
      ≤ P.real ({ω | u ≤ X ω} ∪ {ω | u ≤ -X ω}) := measureReal_mono h_union (measure_ne_top P _)
    _ ≤ P.real {ω | u ≤ X ω} + P.real {ω | u ≤ -X ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-u ^ 2 / (2 * (v : ℝ))) + Real.exp (-u ^ 2 / (2 * (v : ℝ))) :=
        add_le_add h_pos_tail h_neg_tail
    _ = 2 * Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by ring

/-- 1D Gaussian ball lower bound: if `X ~ gaussianReal 0 1`, then for `y : ℝ`, `δ > 0`, `ε > 0`,
`P(|√ε * X - y| < δ) ≥ (2 * δ / √(2 * π * ε)) * exp (-(|y| + δ)² / (2 * ε))`. -/
lemma gaussian_ball_lower_1d {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    (y : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    (2 * δ / Real.sqrt (2 * Real.pi * ε)) * Real.exp (-(|y| + δ) ^ 2 / (2 * ε)) ≤
      P.real {ω | |Real.sqrt ε * X ω - y| < δ} := by
  let a : ℝ := (y - δ) / Real.sqrt ε
  let b : ℝ := (y + δ) / Real.sqrt ε
  have h_sε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hab : a < b := by
    dsimp [a, b]
    exact div_lt_div_of_pos_right (by linarith) h_sε
  have h_set_eq : {ω | |Real.sqrt ε * X ω - y| < δ} = X ⁻¹' Set.Ioo a b := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_lt]
    dsimp [a, b]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_lt_iff₀ h_sε).mpr (by linarith), (lt_div_iff₀ h_sε).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have h1' := (div_lt_iff₀ h_sε).mp h1
      have h2' := (lt_div_iff₀ h_sε).mp h2
      exact ⟨by linarith, by linarith⟩
  rw [h_set_eq, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioo, hX.map_eq]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioo]
  have h_ptwise : ∀ x ∈ Set.Ioo a b,
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|y| + δ) ^ 2 / (2 * ε))) ≤
        ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    have h_abs_x : |x| ≤ (|y| + δ) / Real.sqrt ε := by
      rw [abs_le]
      have hx1 : (y - δ) / Real.sqrt ε < x := hx.1
      have hx2 : x < (y + δ) / Real.sqrt ε := hx.2
      have h_lb : -(|y| + δ) ≤ y - δ := by linarith [neg_abs_le y]
      have h_ub : y + δ ≤ |y| + δ := by linarith [le_abs_self y]
      constructor
      · calc -((|y| + δ) / Real.sqrt ε) = (-(|y| + δ)) / Real.sqrt ε := by ring
          _ ≤ (y - δ) / Real.sqrt ε := div_le_div_of_nonneg_right h_lb h_sε.le
          _ ≤ x := hx1.le
      · calc x ≤ (y + δ) / Real.sqrt ε := hx2.le
          _ ≤ (|y| + δ) / Real.sqrt ε := div_le_div_of_nonneg_right h_ub h_sε.le
    have hx2_le : x ^ 2 ≤ (|y| + δ) ^ 2 / ε := by
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ ((|y| + δ) / Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_abs_x 2
        _ = (|y| + δ) ^ 2 / ε := by rw [div_pow, Real.sq_sqrt hε.le]
    have h_exp : Real.exp (-(|y| + δ) ^ 2 / (2 * ε)) ≤ Real.exp (-x ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h_neg : -((|y| + δ) ^ 2 / ε) / 2 ≤ -x ^ 2 / 2 :=
        div_le_div_of_nonneg_right (neg_le_neg hx2_le) (by positivity)
      linarith [show -(|y| + δ) ^ 2 / (2 * ε) = -((|y| + δ) ^ 2 / ε) / 2 by ring]
    have h_inv_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left h_exp h_inv_nonneg
  have h_lint : ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|y| + δ) ^ 2 / (2 * ε))) *
      volume (Set.Ioo a b) ≤ ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae ?_ (Eventually.of_forall h_ptwise)
    have h_cont_pdf : Continuous fun x : ℝ => gaussianPDFReal 0 1 x := by
      simp only [gaussianPDFReal]
      fun_prop
    exact (ENNReal.continuous_ofReal.comp h_cont_pdf).measurable.aemeasurable
  have h_vol : volume (Set.Ioo a b) = ENNReal.ofReal (2 * δ / Real.sqrt ε) := by
    rw [Real.volume_Ioo]
    congr 1
    dsimp [a, b]
    ring
  have h_lint2 : ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|y| + δ) ^ 2 / (2 * ε)) *
      (2 * δ / Real.sqrt ε)) ≤ ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [ENNReal.ofReal_mul (by positivity), ← h_vol]
    exact h_lint
  have h_ne_top : (∫⁻ x in Set.Ioo a b, ENNReal.ofReal (gaussianPDFReal 0 1 x)) ≠ ⊤ := by
    have h_le_1 : ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (gaussianPDFReal 0 1 x) ≤
        ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 x) := setLIntegral_le_lintegral _ _
    have h_one : ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 x) = 1 := by
      have := lintegral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
      exact this
    rw [h_one] at h_le_1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h_le_1
  have h_toReal : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|y| + δ) ^ 2 / (2 * ε)) *
      (2 * δ / Real.sqrt ε) ≤
      (∫⁻ x in Set.Ioo a b, ENNReal.ofReal (gaussianPDFReal 0 1 x)).toReal := by
    have h_lhs_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|y| + δ) ^ 2 / (2 * ε)) *
        (2 * δ / Real.sqrt ε) := by positivity
    simpa only [ENNReal.toReal_ofReal h_lhs_nonneg] using ENNReal.toReal_mono h_ne_top h_lint2
  refine le_trans ?_ h_toReal
  have h_eq_rhs : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|y| + δ) ^ 2 / (2 * ε)) *
      (2 * δ / Real.sqrt ε) =
      (2 * δ / Real.sqrt (2 * Real.pi * ε)) * Real.exp (-(|y| + δ) ^ 2 / (2 * ε)) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    ring
  exact h_eq_rhs.symm.le

/-- Finite-dimensional Gaussian LDP lower bound for independent `N(0, 1)` coordinates:
for any open `U ⊆ Fin d → ℝ` and `y ∈ U`, for any `R > (1/2) ∑ y_k²`,
eventually as `ε → 0⁺`, `ε * log P(√ε • Z ∈ U) ≥ -R`. -/
theorem gaussian_pi_ldp_lower {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → Fin d → ℝ}
    (hZ : HasLaw Z (Measure.pi fun _ => gaussianReal 0 1) P)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {y : Fin d → ℝ} (hy : y ∈ U)
    {R : ℝ} (hR : (1 / 2 : ℝ) * ∑ k : Fin d, y k ^ 2 < R) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), -R ≤ ε * Real.log (P.real {ω | Real.sqrt ε • Z ω ∈ U}) := by
  have h_cont : Continuous (fun δ : ℝ => (1 / 2 : ℝ) * ∑ k : Fin d, (|y k| + δ) ^ 2) := by
    fun_prop
  have h_at0 : (1 / 2 : ℝ) * ∑ k : Fin d, (|y k| + 0) ^ 2 = (1 / 2 : ℝ) * ∑ k : Fin d, y k ^ 2 := by
    simp [sq_abs]
  have h_nhds := h_cont.continuousAt.tendsto.eventually (gt_mem_nhds (h_at0.symm ▸ hR))
  rw [Metric.eventually_nhds_iff] at h_nhds
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := h_nhds
  have hU_nhds : U ∈ 𝓝 y := hU.mem_nhds hy
  rw [Metric.mem_nhds_iff] at hU_nhds
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hU_nhds
  let δ : ℝ := min (δ₀ / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hδ₁_pos)
  have hδ_lt_δ₀ : dist δ 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have h_rate_lt : (1 / 2 : ℝ) * ∑ k : Fin d, (|y k| + δ) ^ 2 < R := hδ₀ hδ_lt_δ₀
  let I_δ : ℝ := (1 / 2 : ℝ) * ∑ k : Fin d, (|y k| + δ) ^ 2
  have h_ball_sub : Metric.ball y δ ⊆ U := by
    refine Set.Subset.trans ?_ hδ₁
    exact Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hδ₁_pos.le))
  -- Product of 1D Gaussian probabilities on the sup-norm ball
  have h_indep_prod : ∀ ε > 0,
      P.real {ω | Real.sqrt ε • Z ω ∈ Metric.ball y δ} =
        ∏ k : Fin d, P.real {ω | |Real.sqrt ε * Z ω k - y k| < δ} := by
    intro ε hε
    have h_sε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    let s : Fin d → Set ℝ := fun k => Set.Ioo ((y k - δ) / Real.sqrt ε) ((y k + δ) / Real.sqrt ε)
    have h_pi_eq : {ω | Real.sqrt ε • Z ω ∈ Metric.ball y δ} = Z ⁻¹' (Set.univ.pi s) := by
      ext ω
      simp only [Metric.mem_ball, dist_pi_lt_iff hδ_pos, Real.dist_eq, Pi.smul_apply, smul_eq_mul,
        Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, s, Set.mem_Ioo, abs_lt]
      refine forall_congr' fun k => ?_
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(div_lt_iff₀ h_sε).mpr (by linarith), (lt_div_iff₀ h_sε).mpr (by linarith)⟩
      · rintro ⟨h1, h2⟩
        have h1' := (div_lt_iff₀ h_sε).mp h1
        have h2' := (lt_div_iff₀ h_sε).mp h2
        exact ⟨by linarith, by linarith⟩
    have h_coord_law : ∀ k : Fin d, HasLaw (fun ω => Z ω k) (gaussianReal 0 1) P := by
      intro k
      refine ⟨(measurable_pi_apply k).comp_aemeasurable hZ.aemeasurable, ?_⟩
      have h_eq : (fun ω => Z ω k) = (fun f : Fin d → ℝ => f k) ∘ Z := rfl
      rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable
        hZ.aemeasurable, hZ.map_eq,
        (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k).map_eq]
    have h_coord_eq : ∀ k : Fin d,
        {ω | |Real.sqrt ε * Z ω k - y k| < δ} = (fun ω => Z ω k) ⁻¹' (s k) := by
      intro k
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, s, Set.mem_Ioo, abs_lt]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(div_lt_iff₀ h_sε).mpr (by linarith), (lt_div_iff₀ h_sε).mpr (by linarith)⟩
      · rintro ⟨h1, h2⟩
        have h1' := (div_lt_iff₀ h_sε).mp h1
        have h2' := (lt_div_iff₀ h_sε).mp h2
        exact ⟨by linarith, by linarith⟩
    rw [h_pi_eq, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hZ.aemeasurable
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
      hZ.map_eq, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [h_coord_eq k, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (h_coord_law k).aemeasurable measurableSet_Ioo,
      (h_coord_law k).map_eq]
  have h_log_tend : Tendsto (fun ε : ℝ => (d : ℝ) * ε * Real.log (2 * δ / Real.sqrt (2 * Real.pi * ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (d : ℝ) * ε * Real.log (2 * δ / Real.sqrt (2 * Real.pi * ε)) =
          (d : ℝ) * (ε * Real.log (2 * δ / Real.sqrt (2 * Real.pi)) - (1 / 2 : ℝ) * (ε * Real.log ε)) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← div_div,
        Real.log_div (by positivity) (Real.sqrt_pos.mpr hε).ne',
        Real.log_sqrt hε.le]
      ring
    refine Tendsto.congr' (h_eq.mono fun _ h => h.symm) ?_
    have h_t1 : Tendsto (fun ε : ℝ => ε * Real.log (2 * δ / Real.sqrt (2 * Real.pi)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0 : ℝ)).mul_const
        (Real.log (2 * δ / Real.sqrt (2 * Real.pi)))).mono_left nhdsWithin_le_nhds
    have h_t2 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.mul (h_t1.sub (tendsto_const_nhds.mul h_t2))
  have h_ev_log := h_log_tend.eventually (lt_mem_nhds (by dsimp [I_δ]; linarith : -(R - I_δ) < 0))
  filter_upwards [self_mem_nhdsWithin, h_ev_log] with ε (hε : 0 < ε) h_small
  have h_coord_law : ∀ k : Fin d, HasLaw (fun ω => Z ω k) (gaussianReal 0 1) P := by
    intro k
    refine ⟨(measurable_pi_apply k).comp_aemeasurable hZ.aemeasurable, ?_⟩
    have h_eq : (fun ω => Z ω k) = (fun f : Fin d → ℝ => f k) ∘ Z := rfl
    rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable
      hZ.aemeasurable, hZ.map_eq,
      (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k).map_eq]
  have h_prod_lb : (2 * δ / Real.sqrt (2 * Real.pi * ε)) ^ d * Real.exp (-I_δ / ε) ≤
      P.real {ω | Real.sqrt ε • Z ω ∈ Metric.ball y δ} := by
    rw [h_indep_prod ε hε]
    have h_fac : ∀ k : Fin d,
        (2 * δ / Real.sqrt (2 * Real.pi * ε)) * Real.exp (-(|y k| + δ) ^ 2 / (2 * ε)) ≤
          P.real {ω | |Real.sqrt ε * Z ω k - y k| < δ} := fun k =>
      gaussian_ball_lower_1d (h_coord_law k) (y k) hδ_pos hε
    have h_prod_mono : ∀ (s : Finset (Fin d)),
        ∏ k ∈ s, ((2 * δ / Real.sqrt (2 * Real.pi * ε)) *
            Real.exp (-(|y k| + δ) ^ 2 / (2 * ε))) ≤
          ∏ k ∈ s, P.real {ω | |Real.sqrt ε * Z ω k - y k| < δ} := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.prod_insert hk]
        exact mul_le_mul (h_fac k) ih (by positivity) (by positivity)
    calc (2 * δ / Real.sqrt (2 * Real.pi * ε)) ^ d * Real.exp (-I_δ / ε)
        = ∏ k : Fin d, ((2 * δ / Real.sqrt (2 * Real.pi * ε)) *
            Real.exp (-(|y k| + δ) ^ 2 / (2 * ε))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_sum]
          congr 2
          dsimp [I_δ]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ ∏ k : Fin d, P.real {ω | |Real.sqrt ε * Z ω k - y k| < δ} :=
          h_prod_mono Finset.univ
  have h_mono : P.real {ω | Real.sqrt ε • Z ω ∈ Metric.ball y δ} ≤
      P.real {ω | Real.sqrt ε • Z ω ∈ U} :=
    measureReal_mono (fun ω hω => h_ball_sub hω) (measure_ne_top P _)
  have h_lb_pos : 0 < (2 * δ / Real.sqrt (2 * Real.pi * ε)) ^ d * Real.exp (-I_δ / ε) := by
    positivity
  have h_log_le : Real.log ((2 * δ / Real.sqrt (2 * Real.pi * ε)) ^ d * Real.exp (-I_δ / ε)) ≤
      Real.log (P.real {ω | Real.sqrt ε • Z ω ∈ U}) :=
    Real.log_le_log h_lb_pos (h_prod_lb.trans h_mono)
  have h_log_lhs : Real.log ((2 * δ / Real.sqrt (2 * Real.pi * ε)) ^ d * Real.exp (-I_δ / ε)) =
      (d : ℝ) * Real.log (2 * δ / Real.sqrt (2 * Real.pi * ε)) + (-I_δ / ε) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  have h_mul_le := mul_le_mul_of_nonneg_left h_log_le hε.le
  rw [h_log_lhs, mul_add, mul_div_cancel₀ _ hε.ne', ← mul_assoc] at h_mul_le
  linarith

lemma gaussian_pi_open_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → Fin d → ℝ}
    (hZ : HasLaw Z (Measure.pi fun _ => gaussianReal 0 1) P)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {y : Fin d → ℝ} (hy : y ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    0 < P.real {ω | Real.sqrt ε • Z ω ∈ U} := by
  obtain ⟨δ, hδ_pos, h_ball⟩ := Metric.isOpen_iff.mp hU y hy
  have h_sε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  let s : Fin d → Set ℝ := fun k => Set.Ioo ((y k - δ) / Real.sqrt ε) ((y k + δ) / Real.sqrt ε)
  have h_pi_eq : {ω | Real.sqrt ε • Z ω ∈ Metric.ball y δ} = Z ⁻¹' (Set.univ.pi s) := by
    ext ω
    simp only [Metric.mem_ball, dist_pi_lt_iff hδ_pos, Real.dist_eq, Pi.smul_apply, smul_eq_mul,
      Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, s, Set.mem_Ioo, abs_lt]
    refine forall_congr' fun k => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_lt_iff₀ h_sε).mpr (by linarith), (lt_div_iff₀ h_sε).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have h1' := (div_lt_iff₀ h_sε).mp h1
      have h2' := (lt_div_iff₀ h_sε).mp h2
      exact ⟨by linarith, by linarith⟩
  have h_coord_law : ∀ k : Fin d, HasLaw (fun ω => Z ω k) (gaussianReal 0 1) P := by
    intro k
    refine ⟨(measurable_pi_apply k).comp_aemeasurable hZ.aemeasurable, ?_⟩
    have h_eq : (fun ω => Z ω k) = (fun f : Fin d → ℝ => f k) ∘ Z := rfl
    rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable
      hZ.aemeasurable, hZ.map_eq,
      (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k).map_eq]
  have h_coord_eq : ∀ k : Fin d,
      {ω | |Real.sqrt ε * Z ω k - y k| < δ} = (fun ω => Z ω k) ⁻¹' (s k) := by
    intro k
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, s, Set.mem_Ioo, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_lt_iff₀ h_sε).mpr (by linarith), (lt_div_iff₀ h_sε).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have h1' := (div_lt_iff₀ h_sε).mp h1
      have h2' := (lt_div_iff₀ h_sε).mp h2
      exact ⟨by linarith, by linarith⟩
  have h_prod_eq : P.real {ω | Real.sqrt ε • Z ω ∈ Metric.ball y δ} =
      ∏ k : Fin d, P.real {ω | |Real.sqrt ε * Z ω k - y k| < δ} := by
    rw [h_pi_eq, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hZ.aemeasurable
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
      hZ.map_eq, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [h_coord_eq k, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (h_coord_law k).aemeasurable measurableSet_Ioo,
      (h_coord_law k).map_eq]
  have h_ball_pos : 0 < P.real {ω | Real.sqrt ε • Z ω ∈ Metric.ball y δ} := by
    rw [h_prod_eq]
    refine Finset.prod_pos fun k _ => ?_
    exact lt_of_lt_of_le (by positivity) (gaussian_ball_lower_1d (h_coord_law k) (y k) hδ_pos hε)
  exact lt_of_lt_of_le h_ball_pos (measureReal_mono (fun ω hω => h_ball hω) (measure_ne_top P _))

/-! ## Section 2: Cameron-Martin Energy and Dyadic Piecewise-Linear Approximations -/

/-- A finite partition `0 = t_0 < t_1 < ... < t_n = 1` of `[0, 1]` with `n ≥ 1`. -/
structure Partition01 where
  n : ℕ
  hn : 0 < n
  t : Fin (n + 1) → Set.Icc (0 : ℝ) 1
  strictMono : StrictMono t
  t_zero : (t 0 : ℝ) = 0
  t_last : (t ⟨n, Nat.lt_succ_self n⟩ : ℝ) = 1

/-- Discrete Cameron-Martin energy of `f ∈ C([0, 1], ℝ)` along a partition `P`:
`(1/2) * ∑ k, (f(t_{k+1}) - f(t_k))² / (t_{k+1} - t_k)`. -/
noncomputable def energySum (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (P : Partition01) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin P.n,
    (f (P.t k.succ) - f (P.t k.castSucc)) ^ 2 /
      ((P.t k.succ : ℝ) - (P.t k.castSucc : ℝ))

lemma energySum_nonneg (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (P : Partition01) :
    0 ≤ energySum f P := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  have h_pos : 0 < (P.t k.succ : ℝ) - (P.t k.castSucc : ℝ) :=
    sub_pos.mpr (P.strictMono Fin.castSucc_lt_succ)
  exact div_nonneg (sq_nonneg _) h_pos.le

lemma energySum_continuous (P : Partition01) :
    Continuous fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => energySum f P := by
  unfold energySum
  fun_prop

/-- The Cameron-Martin rate function `I(f)` on `C([0, 1], ℝ)`:
`I(f) = sup_P energySum f P` if `f(0) = 0`, and `⊤` otherwise. -/
noncomputable def cameronMartinEnergy (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ≥0∞ :=
  if f ⟨0, by norm_num⟩ = 0 then ⨆ P : Partition01, ENNReal.ofReal (energySum f P) else ⊤

/-- Sublevel sets of `cameronMartinEnergy` are closed (lower semicontinuity). -/
theorem cameronMartinEnergy_lsc (α : ℝ≥0∞) :
    IsClosed {f : C(Set.Icc (0 : ℝ) 1, ℝ) | cameronMartinEnergy f ≤ α} := by
  by_cases hα : α = ⊤
  · subst hα
    simp
  · have h_eq : {f : C(Set.Icc (0 : ℝ) 1, ℝ) | cameronMartinEnergy f ≤ α} =
        {f : C(Set.Icc (0 : ℝ) 1, ℝ) | f ⟨0, by norm_num⟩ = 0} ∩
          ⋂ P : Partition01, {f : C(Set.Icc (0 : ℝ) 1, ℝ) | energySum f P ≤ α.toReal} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, cameronMartinEnergy]
      constructor
      · intro hf
        by_cases hf0 : f ⟨0, by norm_num⟩ = 0
        · refine ⟨hf0, fun P => ?_⟩
          simp only [hf0, ↓reduceIte] at hf
          have hP : ENNReal.ofReal (energySum f P) ≤ α := (le_iSup _ P).trans hf
          exact (ENNReal.ofReal_le_iff_le_toReal hα).mp hP
        · simp only [hf0, ↓reduceIte] at hf
          exact False.elim (hα (top_le_iff.mp hf))
      · rintro ⟨hf0, hP⟩
        simp only [hf0, ↓reduceIte]
        refine iSup_le fun P => ?_
        exact (ENNReal.ofReal_le_iff_le_toReal hα).mpr (hP P)
    rw [h_eq]
    have h_eval0 : Continuous fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f ⟨0, by norm_num⟩ := by fun_prop
    refine (isClosed_eq h_eval0 continuous_const).inter ?_
    exact isClosed_iInter fun P => isClosed_le (energySum_continuous P) continuous_const

lemma cameronMartinEnergy_increment_le (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {α : ℝ}
    (hf : cameronMartinEnergy f ≤ ENNReal.ofReal α) (hα : 0 ≤ α)
    {s t : Set.Icc (0 : ℝ) 1} (hst : s < t) :
    (f t - f s) ^ 2 / ((t : ℝ) - (s : ℝ)) ≤ 2 * α := by
  have hf0 : f ⟨0, by norm_num⟩ = 0 := by
    by_contra hne
    have htop : cameronMartinEnergy f = ⊤ := by
      rw [cameronMartinEnergy]
      split_ifs with h_eq
      · exact False.elim (hne h_eq)
      · rfl
    rw [htop] at hf
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hf)
  have h_le_sum : ∀ P : Partition01, energySum f P ≤ α := by
    intro P
    have h1 : ENNReal.ofReal (energySum f P) ≤ ENNReal.ofReal α := by
      calc ENNReal.ofReal (energySum f P)
          ≤ ⨆ Q : Partition01, ENNReal.ofReal (energySum f Q) :=
            le_iSup (fun Q : Partition01 => ENNReal.ofReal (energySum f Q)) P
        _ = cameronMartinEnergy f := by
          rw [cameronMartinEnergy]
          split_ifs with h_eq
          · rfl
          · exact False.elim (h_eq hf0)
        _ ≤ ENNReal.ofReal α := hf
    exact (ENNReal.ofReal_le_ofReal_iff hα).mp h1
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hst_real : (s : ℝ) < (t : ℝ) := hst
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h_pair : ∀ (P : Partition01) (k : Fin P.n), P.t k.castSucc = s → P.t k.succ = t →
      (f t - f s) ^ 2 / ((t : ℝ) - (s : ℝ)) ≤ 2 * α := by
    intro P k hks hkt
    have h_term : (f (P.t k.succ) - f (P.t k.castSucc)) ^ 2 /
        ((P.t k.succ : ℝ) - (P.t k.castSucc : ℝ)) ≤ 2 * energySum f P := by
      have h_single : (f (P.t k.succ) - f (P.t k.castSucc)) ^ 2 /
          ((P.t k.succ : ℝ) - (P.t k.castSucc : ℝ)) ≤
          ∑ j : Fin P.n, (f (P.t j.succ) - f (P.t j.castSucc)) ^ 2 /
            ((P.t j.succ : ℝ) - (P.t j.castSucc : ℝ)) :=
        Finset.single_le_sum
          (f := fun j : Fin P.n => (f (P.t j.succ) - f (P.t j.castSucc)) ^ 2 /
            ((P.t j.succ : ℝ) - (P.t j.castSucc : ℝ)))
          (fun j _ => div_nonneg (sq_nonneg _)
            (sub_nonneg.mpr (P.strictMono Fin.castSucc_lt_succ).le))
          (Finset.mem_univ k)
      unfold energySum
      linarith
    rw [hks, hkt] at h_term
    linarith [h_le_sum P]
  by_cases hs_eq0 : (s : ℝ) = 0
  · by_cases ht_eq1 : (t : ℝ) = 1
    · refine h_pair ⟨1, Nat.zero_lt_one, ![s, t], ?_, hs_eq0, ht_eq1⟩ 0 (by simp) (by simp)
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij; exact hst
    · have ht_lt1 : t < z1 := lt_of_le_of_ne ht1 (fun h => ht_eq1 (congrArg Subtype.val h))
      refine h_pair ⟨2, by norm_num, ![s, t, z1], ?_, hs_eq0, rfl⟩ 0 (by simp) (by simp)
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact hst
      · exact hst.trans ht_lt1
      · exact ht_lt1
  · have hs_gt0 : z0 < s := lt_of_le_of_ne hs0 (fun h => hs_eq0 (congrArg Subtype.val h).symm)
    by_cases ht_eq1 : (t : ℝ) = 1
    · refine h_pair ⟨2, by norm_num, ![z0, s, t], ?_, rfl, ht_eq1⟩ 1 (by simp) (by simp)
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact hs_gt0
      · exact hs_gt0.trans hst
      · exact hst
    · have ht_lt1 : t < z1 := lt_of_le_of_ne ht1 (fun h => ht_eq1 (congrArg Subtype.val h))
      refine h_pair ⟨3, by norm_num, ![z0, s, t, z1], ?_, rfl, rfl⟩ 1 (by simp) (by simp)
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact hs_gt0
      · exact hs_gt0.trans hst
      · exact (hs_gt0.trans hst).trans ht_lt1
      · exact hst
      · exact hst.trans ht_lt1
      · exact ht_lt1

lemma cameronMartinEnergy_modulus (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {α : ℝ}
    (hf : cameronMartinEnergy f ≤ ENNReal.ofReal α) (hα : 0 ≤ α)
    (s t : Set.Icc (0 : ℝ) 1) :
    |f t - f s| ≤ Real.sqrt (2 * α * |(t : ℝ) - (s : ℝ)|) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have h_inc := cameronMartinEnergy_increment_le f hf hα hst
    have h_diff_pos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
    have h_sq : (f t - f s) ^ 2 ≤ 2 * α * ((t : ℝ) - (s : ℝ)) := (div_le_iff₀ h_diff_pos).mp h_inc
    rw [abs_of_pos h_diff_pos]
    calc |f t - f s| = Real.sqrt ((f t - f s) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (2 * α * ((t : ℝ) - (s : ℝ))) := Real.sqrt_le_sqrt h_sq
  · simp
  · have h_inc := cameronMartinEnergy_increment_le f hf hα hts
    have h_diff_pos : 0 < (s : ℝ) - (t : ℝ) := sub_pos.mpr hts
    have h_sq : (f s - f t) ^ 2 ≤ 2 * α * ((s : ℝ) - (t : ℝ)) := (div_le_iff₀ h_diff_pos).mp h_inc
    have h_abs_eq : |(t : ℝ) - (s : ℝ)| = (s : ℝ) - (t : ℝ) := by
      rw [abs_sub_comm, abs_of_pos h_diff_pos]
    rw [h_abs_eq, abs_sub_comm]
    calc |f s - f t| = Real.sqrt ((f s - f t) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (2 * α * ((s : ℝ) - (t : ℝ))) := Real.sqrt_le_sqrt h_sq

/-- Every finite sublevel set of `cameronMartinEnergy` is compact in `C([0, 1], ℝ)`
(good rate function property via Arzela-Ascoli). -/
theorem cameronMartinEnergy_compact_sublevel (α : ℝ) :
    IsCompact {f : C(Set.Icc (0 : ℝ) 1, ℝ) | cameronMartinEnergy f ≤ ENNReal.ofReal α} := by
  let α' : ℝ := max α 0
  have hα' : 0 ≤ α' := le_max_right α 0
  have h_ofReal_eq : ENNReal.ofReal α = ENNReal.ofReal α' := by
    dsimp [α']
    rcases le_total α 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  rw [h_ofReal_eq]
  let A : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) :=
    ContinuousMap.equivBoundedOfCompact (Set.Icc (0 : ℝ) 1) ℝ ''
      {f : C(Set.Icc (0 : ℝ) 1, ℝ) | cameronMartinEnergy f ≤ ENNReal.ofReal α'}
  have h_emb := ContinuousMap.isUniformEmbedding_equivBoundedOfCompact (Set.Icc (0 : ℝ) 1) ℝ
  have h_comp_A : IsCompact A := by
    refine BoundedContinuousFunction.arzela_ascoli₂
      (Set.Icc (-Real.sqrt (2 * α')) (Real.sqrt (2 * α'))) isCompact_Icc A ?_ ?_ ?_
    · have h_symm_cont :
          Continuous (ContinuousMap.equivBoundedOfCompact (Set.Icc (0 : ℝ) 1) ℝ).symm := by
        refine h_emb.isInducing.continuous_iff.mpr ?_
        change Continuous (fun x => (ContinuousMap.equivBoundedOfCompact (Set.Icc (0 : ℝ) 1) ℝ)
          ((ContinuousMap.equivBoundedOfCompact (Set.Icc (0 : ℝ) 1) ℝ).symm x))
        simp only [Equiv.apply_symm_apply]
        exact continuous_id
      have h_img_eq : A = (ContinuousMap.equivBoundedOfCompact (Set.Icc (0 : ℝ) 1) ℝ).symm ⁻¹'
          {f : C(Set.Icc (0 : ℝ) 1, ℝ) | cameronMartinEnergy f ≤ ENNReal.ofReal α'} :=
        Equiv.image_eq_preimage_symm _ _
      rw [h_img_eq]
      exact (cameronMartinEnergy_lsc (ENNReal.ofReal α')).preimage h_symm_cont
    · rintro g x ⟨f, hf, rfl⟩
      have hf0 : f ⟨0, by norm_num⟩ = 0 := by
        by_contra hne
        have htop : cameronMartinEnergy f = ⊤ := by
          rw [cameronMartinEnergy]
          split_ifs with h_eq
          · exact False.elim (hne h_eq)
          · rfl
        simp only [Set.mem_ofPred_eq] at hf
        rw [htop] at hf
        exact ENNReal.ofReal_ne_top (top_le_iff.mp hf)
      have h_mod := cameronMartinEnergy_modulus f hf hα' ⟨0, by norm_num⟩ x
      rw [hf0, sub_zero] at h_mod
      have h_le1 : |(x : ℝ) - 0| ≤ 1 := by
        rw [sub_zero, abs_of_nonneg x.2.1]
        exact x.2.2
      have h_abs_le : |f x| ≤ Real.sqrt (2 * α') := by
        calc |f x| ≤ Real.sqrt (2 * α' * |(x : ℝ) - 0|) := h_mod
          _ ≤ Real.sqrt (2 * α' * 1) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_le1 (by positivity))
          _ = Real.sqrt (2 * α') := by rw [mul_one]
      exact abs_le.mp h_abs_le
    · refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => Real.sqrt (2 * α' * t))
        (by simpa using ((by fun_prop : Continuous fun t : ℝ => Real.sqrt (2 * α' * t)).tendsto 0))
        _ ?_
      rintro x y ⟨g, ⟨f, hf, rfl⟩⟩
      exact cameronMartinEnergy_modulus f hf hα' y x
  exact h_emb.isInducing.isCompact_iff.mpr h_comp_A

/-- Dyadic grid point `k / 2^m ∈ [0, 1]` for `k : Fin (2^m + 1)`. -/
noncomputable def dyadicPt (m : ℕ) (k : Fin (2 ^ m + 1)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(k : ℝ) / (2 : ℝ) ^ m,
    div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr (by
      exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩

/-- The uniform dyadic partition of `[0, 1]` into `2^m` subintervals of length `2^(-m)`. -/
noncomputable def dyadicPartition (m : ℕ) : Partition01 where
  n := 2 ^ m
  hn := pow_pos (by norm_num) m
  t := dyadicPt m
  strictMono := by
    intro i j hij
    change (i : ℝ) / (2 : ℝ) ^ m < (j : ℝ) / (2 : ℝ) ^ m
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
  t_zero := by simp [dyadicPt]
  t_last := by simp [dyadicPt]

/-- Piecewise-linear interpolation of `f ∈ C([0, 1], ℝ)` on the dyadic partition of level `m`. -/
noncomputable def piecewiseLinear (m : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := f ⟨0, by norm_num⟩ + ∑ k : Fin (2 ^ m),
    max 0 (min 1 ((x : ℝ) * (2 : ℝ) ^ m - (k : ℝ))) *
      (f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc))
  continuous_toFun := by fun_prop

lemma piecewiseLinear_apply_zero (m : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    piecewiseLinear m f ⟨0, by norm_num⟩ = f ⟨0, by norm_num⟩ := by
  simp [piecewiseLinear]

lemma piecewiseLinear_apply_dyadicPt (m : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (j : Fin (2 ^ m + 1)) :
    piecewiseLinear m f (dyadicPt m j) = f (dyadicPt m j) := by
  have h_pt : ∀ k : Fin (2 ^ m),
      max 0 (min 1 (((dyadicPt m j : Set.Icc (0 : ℝ) 1) : ℝ) * (2 : ℝ) ^ m - (k : ℝ))) =
        if (k : ℕ) < (j : ℕ) then (1 : ℝ) else 0 := by
    intro k
    have h_val : ((dyadicPt m j : Set.Icc (0 : ℝ) 1) : ℝ) * (2 : ℝ) ^ m = (j : ℝ) := by
      simp [dyadicPt, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0)]
    rw [h_val]
    split_ifs with hkj
    · have hk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hkj
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_gt hkj
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  simp only [piecewiseLinear, ContinuousMap.coe_mk]
  simp_rw [h_pt, ite_mul, one_mul, zero_mul]
  have h_sum_aux : ∀ (n : ℕ) (hn : n ≤ 2 ^ m) (j' : Fin (2 ^ m + 1)), (j' : ℕ) = n →
      ∑ k : Fin (2 ^ m),
        (if (k : ℕ) < n then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) =
        f (dyadicPt m j') - f (dyadicPt m 0) := by
    intro n
    induction n with
    | zero =>
      intro _ j' hj'
      have hj0 : j' = 0 := Fin.ext hj'
      subst hj0
      simp
    | succ n ih =>
      intro hn j' hj'
      have hn_lt : n < 2 ^ m := hn
      let k₀ : Fin (2 ^ m) := ⟨n, hn_lt⟩
      have h_split : ∀ k : Fin (2 ^ m),
          (if (k : ℕ) < n + 1 then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) =
          (if (k : ℕ) < n then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) +
          (if k = k₀ then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) := by
        intro k
        by_cases hk : (k : ℕ) < n
        · have hk_ne : k ≠ k₀ := fun h => by subst h; exact Nat.lt_irrefl n hk
          simp [hk, hk.trans (Nat.lt_succ_self n), hk_ne]
        · by_cases hk_eq : k = k₀
          · subst hk_eq
            simp [k₀]
          · have hk_not : ¬ (k : ℕ) < n + 1 := by
              intro h
              have hk_val : (k : ℕ) = n := by omega
              exact hk_eq (Fin.ext hk_val)
            simp [hk, hk_eq, hk_not]
      simp_rw [h_split, Finset.sum_add_distrib]
      rw [ih hn_lt.le k₀.castSucc rfl, Finset.sum_ite_eq' Finset.univ k₀]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hj_eq : j' = k₀.succ := Fin.ext hj'
      rw [hj_eq]
      ring
  have h_res := h_sum_aux (j : ℕ) (Nat.le_of_lt_succ j.isLt) j rfl
  rw [h_res]
  have h0 : dyadicPt m 0 = ⟨0, by norm_num⟩ := by ext; simp [dyadicPt]
  rw [h0]
  ring

lemma sum_max_zero_min_one (M : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    ∑ j : Fin M, max 0 (min 1 (u - (j : ℝ))) = u := by
  induction M generalizing u with
  | zero =>
    have hu_eq : u = 0 := le_antisymm (by simpa using huM) hu0
    simp [hu_eq]
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hu_le : u ≤ M
    · have h_last : max 0 (min 1 (u - (M : ℝ))) = 0 := by
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [Fin.val_last, h_last, add_zero]
      exact ih hu0 hu_le
    · have hM_lt : (M : ℝ) < u := lt_of_not_ge hu_le
      have h_first : ∀ j : Fin M, max 0 (min 1 (u - ((j.castSucc : Fin (M + 1)) : ℝ))) = 1 := by
        intro j
        have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
        rw [Fin.val_castSucc, min_eq_left (by linarith), max_eq_right (by norm_num)]
      have h_last : max 0 (min 1 (u - (M : ℝ))) = u - (M : ℝ) := by
        have huM' : u ≤ (M : ℝ) + 1 := by simpa using huM
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      simp_rw [h_first]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Fin.val_last, h_last]
      ring

theorem piecewiseLinear_energy_le (m : ℕ) {f : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf0 : f ⟨0, by norm_num⟩ = 0) :
    cameronMartinEnergy (piecewiseLinear m f) ≤ ENNReal.ofReal (energySum f (dyadicPartition m)) := by
  let g := piecewiseLinear m f
  have hg0 : g ⟨0, by norm_num⟩ = 0 := by
    change piecewiseLinear m f ⟨0, by norm_num⟩ = 0
    rw [piecewiseLinear_apply_zero, hf0]
  rw [cameronMartinEnergy]
  split_ifs with h_eq
  swap
  · exact False.elim (h_eq hg0)
  refine iSup_le fun P => ENNReal.ofReal_le_ofReal ?_
  let N : ℝ := (2 : ℝ) ^ m
  have hN_pos : 0 < N := by positivity
  let w : Fin (2 ^ m) → Set.Icc (0 : ℝ) 1 → ℝ :=
    fun j x => max 0 (min 1 ((x : ℝ) * N - (j : ℝ)))
  let Δ : Fin (2 ^ m) → ℝ := fun j => f (dyadicPt m j.succ) - f (dyadicPt m j.castSucc)
  have hw_mono : ∀ (j : Fin (2 ^ m)) {s t : Set.Icc (0 : ℝ) 1}, s ≤ t → 0 ≤ w j t - w j s := by
    intro j s t hst
    refine sub_nonneg.mpr (max_le_max_left 0 (min_le_min_left 1 ?_))
    have hst' : (s : ℝ) ≤ (t : ℝ) := hst
    linarith [mul_le_mul_of_nonneg_right hst' hN_pos.le]
  have hw_sum : ∀ x : Set.Icc (0 : ℝ) 1, ∑ j : Fin (2 ^ m), w j x = (x : ℝ) * N := by
    intro x
    refine sum_max_zero_min_one (2 ^ m) (mul_nonneg x.2.1 hN_pos.le) ?_
    calc (x : ℝ) * N ≤ 1 * N := mul_le_mul_of_nonneg_right x.2.2 hN_pos.le
      _ = ((2 ^ m : ℕ) : ℝ) := by norm_num [N]
  have hw_zero : ∀ j : Fin (2 ^ m), w j ⟨0, by norm_num⟩ = 0 := by
    intro j
    simp [w]
  have hw_one : ∀ j : Fin (2 ^ m), w j ⟨1, by norm_num⟩ = 1 := by
    intro j
    have hj1 : (j : ℝ) + 1 ≤ N := by
      have : (j : ℕ) + 1 ≤ 2 ^ m := j.isLt
      dsimp [N]
      exact_mod_cast this
    dsimp [w]
    rw [one_mul, min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hg_diff : ∀ s t : Set.Icc (0 : ℝ) 1,
      g t - g s = ∑ j : Fin (2 ^ m), (w j t - w j s) * Δ j := by
    intro s t
    dsimp [g, piecewiseLinear, w, Δ, N]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h_cs : ∀ {s t : Set.Icc (0 : ℝ) 1}, s < t →
      (g t - g s) ^ 2 / ((t : ℝ) - (s : ℝ)) ≤
        N * ∑ j : Fin (2 ^ m), (w j t - w j s) * Δ j ^ 2 := by
    intro s t hst
    have h_diff_pos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
    rw [div_le_iff₀ h_diff_pos]
    have h_sum_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 ^ m)))
      (fun j => Real.sqrt (w j t - w j s))
      (fun j => Real.sqrt (w j t - w j s) * Δ j)
    have h_lhs_eq : (∑ j : Fin (2 ^ m), Real.sqrt (w j t - w j s) *
        (Real.sqrt (w j t - w j s) * Δ j)) ^ 2 = (g t - g s) ^ 2 := by
      rw [hg_diff]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_mono j hst.le)]
    have h_sum_a : ∑ j : Fin (2 ^ m), Real.sqrt (w j t - w j s) ^ 2 =
        N * ((t : ℝ) - (s : ℝ)) := by
      have h_sq : ∀ j : Fin (2 ^ m), Real.sqrt (w j t - w j s) ^ 2 = w j t - w j s := fun j =>
        Real.sq_sqrt (hw_mono j hst.le)
      simp_rw [h_sq, Finset.sum_sub_distrib, hw_sum]
      ring
    have h_sum_b : ∑ j : Fin (2 ^ m), (Real.sqrt (w j t - w j s) * Δ j) ^ 2 =
        ∑ j : Fin (2 ^ m), (w j t - w j s) * Δ j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_mono j hst.le)]
    rw [h_lhs_eq, h_sum_a, h_sum_b] at h_sum_sq
    linarith
  have h_tel_fin : ∀ (n : ℕ) (φ : Fin (n + 1) → ℝ),
      ∑ k : Fin n, (φ k.succ - φ k.castSucc) = φ ⟨n, Nat.lt_succ_self n⟩ - φ 0 := by
    intro n
    induction n with
    | zero => intro φ; simp
    | succ n ih =>
      intro φ
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.succ_castSucc]
      rw [ih (fun i => φ i.castSucc)]
      have h0 : Fin.castSucc (0 : Fin (n + 1)) = 0 := rfl
      have h1 : (Fin.last n).castSucc = ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := rfl
      have h2 : (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ :=
        Fin.ext (by simp [Fin.val_last])
      have h3 : φ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc =
          φ ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := rfl
      rw [h0, h1, h2, h3]
      ring
  have h_sum_P : ∑ k : Fin P.n, (g (P.t k.succ) - g (P.t k.castSucc)) ^ 2 /
      ((P.t k.succ : ℝ) - (P.t k.castSucc : ℝ)) ≤
      N * ∑ j : Fin (2 ^ m), Δ j ^ 2 := by
    calc ∑ k : Fin P.n, (g (P.t k.succ) - g (P.t k.castSucc)) ^ 2 /
          ((P.t k.succ : ℝ) - (P.t k.castSucc : ℝ))
        ≤ ∑ k : Fin P.n, N * ∑ j : Fin (2 ^ m), (w j (P.t k.succ) - w j (P.t k.castSucc)) * Δ j ^ 2 :=
          Finset.sum_le_sum fun k _ => h_cs (P.strictMono Fin.castSucc_lt_succ)
      _ = N * ∑ j : Fin (2 ^ m), (∑ k : Fin P.n, (w j (P.t k.succ) - w j (P.t k.castSucc))) * Δ j ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ = N * ∑ j : Fin (2 ^ m), Δ j ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h_tel := h_tel_fin P.n (fun i => w j (P.t i))
          have ht0 : P.t 0 = ⟨0, by norm_num⟩ := Subtype.ext P.t_zero
          have ht1 : P.t ⟨P.n, Nat.lt_succ_self P.n⟩ = ⟨1, by norm_num⟩ := Subtype.ext P.t_last
          rw [h_tel, ht0, ht1, hw_zero j, hw_one j, sub_zero, one_mul]
  have h_dyadic_eq : energySum f (dyadicPartition m) = (1 / 2 : ℝ) * (N * ∑ j : Fin (2 ^ m), Δ j ^ 2) := by
    unfold energySum dyadicPartition
    dsimp [dyadicPt, Δ, N]
    rw [Finset.mul_sum (a := (2 : ℝ) ^ m)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_step : ((j : ℕ) + 1 : ℝ) / (2 : ℝ) ^ m - (j : ℝ) / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by
      ring
    have h_step' : (((j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - (j : ℝ) / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by
      push_cast
      exact h_step
    rw [h_step', div_inv_eq_mul]
    ring
  rw [h_dyadic_eq]
  unfold energySum
  exact mul_le_mul_of_nonneg_left h_sum_P (by positivity)

theorem piecewiseLinear_dist_le (m : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h_osc : ∀ x y : Set.Icc (0 : ℝ) 1, |(x : ℝ) - (y : ℝ)| ≤ 1 / (2 : ℝ) ^ m → |f x - f y| ≤ δ) :
    dist (piecewiseLinear m f) f ≤ δ := by
  refine (ContinuousMap.dist_le hδ).mpr fun x => ?_
  rw [Real.dist_eq]
  let N : ℝ := (2 : ℝ) ^ m
  have hN_pos : 0 < N := by positivity
  let j₀ : ℕ := min (Nat.floor ((x : ℝ) * N)) (2 ^ m - 1)
  have hj₀_lt : j₀ < 2 ^ m := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (pow_pos (by norm_num) m) Nat.one_pos)
  let k₀ : Fin (2 ^ m) := ⟨j₀, hj₀_lt⟩
  have hj₀_le : (j₀ : ℝ) ≤ (x : ℝ) * N := by
    have h1 : (j₀ : ℝ) ≤ Nat.floor ((x : ℝ) * N) := by exact_mod_cast min_le_left _ _
    exact h1.trans (Nat.floor_le (mul_nonneg x.2.1 hN_pos.le))
  have hx_le_j₀1 : (x : ℝ) * N ≤ (j₀ : ℝ) + 1 := by
    rcases le_or_gt (Nat.floor ((x : ℝ) * N)) (2 ^ m - 1) with h | h
    · have hj_eq : j₀ = Nat.floor ((x : ℝ) * N) := min_eq_left h
      rw [hj_eq]
      exact (Nat.lt_floor_add_one ((x : ℝ) * N)).le
    · have hj_eq : j₀ = 2 ^ m - 1 := min_eq_right h.le
      have h_pow_ge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      have hj_cast : (j₀ : ℝ) + 1 = N := by
        rw [hj_eq, Nat.cast_sub h_pow_ge]
        norm_num [N]
      rw [hj_cast]
      calc (x : ℝ) * N ≤ 1 * N := mul_le_mul_of_nonneg_right x.2.2 hN_pos.le
        _ = N := one_mul N
  let θ : ℝ := (x : ℝ) * N - (j₀ : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr hj₀_le
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  let p0 := dyadicPt m k₀.castSucc
  let p1 := dyadicPt m k₀.succ
  have h_val : piecewiseLinear m f x = (1 - θ) * f p0 + θ * f p1 := by
    have h_term : ∀ k : Fin (2 ^ m),
        max 0 (min 1 ((x : ℝ) * (2 : ℝ) ^ m - (k : ℝ))) *
          (f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc)) =
        (if (k : ℕ) < j₀ then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) +
        (if k = k₀ then θ * (f p1 - f p0) else 0) := by
      intro k
      by_cases hk : (k : ℕ) < j₀
      · have hk_ne : k ≠ k₀ := fun h => by subst h; exact Nat.lt_irrefl j₀ hk
        have hk1 : (k : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast hk
        have h_le1 : 1 ≤ (x : ℝ) * (2 : ℝ) ^ m - (k : ℝ) := by dsimp [N] at hj₀_le; linarith
        rw [min_eq_left h_le1, max_eq_right (by norm_num), one_mul]
        simp [hk, hk_ne]
      · by_cases hk_eq : k = k₀
        · subst hk_eq
          have h_eq_θ : (x : ℝ) * (2 : ℝ) ^ m - (k₀ : ℝ) = θ := rfl
          rw [h_eq_θ, min_eq_right hθ1, max_eq_right hθ0]
          simp [k₀, p0, p1]
        · have hk_ge : (j₀ : ℝ) + 1 ≤ (k : ℝ) := by
            have hk_nat : j₀ + 1 ≤ (k : ℕ) := by
              have : (k : ℕ) ≠ j₀ := fun h => hk_eq (Fin.ext h)
              omega
            exact_mod_cast hk_nat
          have h_le0 : (x : ℝ) * (2 : ℝ) ^ m - (k : ℝ) ≤ 0 := by dsimp [N] at hx_le_j₀1; linarith
          rw [min_eq_right (h_le0.trans (by norm_num)), max_eq_left h_le0, zero_mul]
          simp [hk, hk_eq]
    dsimp [piecewiseLinear]
    simp_rw [h_term, Finset.sum_add_distrib]
    have h_tel_sum : ∑ k : Fin (2 ^ m),
        (if (k : ℕ) < j₀ then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) =
        f p0 - f ⟨0, by norm_num⟩ := by
      have h_aux : ∀ (n : ℕ) (hn : n ≤ 2 ^ m) (j' : Fin (2 ^ m + 1)), (j' : ℕ) = n →
          ∑ k : Fin (2 ^ m),
            (if (k : ℕ) < n then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) =
            f (dyadicPt m j') - f ⟨0, by norm_num⟩ := by
        intro n
        induction n with
        | zero =>
          intro _ j' hj'
          have hj0 : j' = 0 := Fin.ext hj'
          subst hj0
          have h0 : dyadicPt m 0 = ⟨0, by norm_num⟩ := by ext; simp [dyadicPt]
          rw [Finset.sum_eq_zero (fun k _ => ite_eq_right_iff.mpr fun h =>
            False.elim (Nat.not_lt_zero _ h)), h0, sub_self]
        | succ n ih =>
          intro hn j' hj'
          let k₁ : Fin (2 ^ m) := ⟨n, hn⟩
          have h_split : ∀ k : Fin (2 ^ m),
              (if (k : ℕ) < n + 1 then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) =
              (if (k : ℕ) < n then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) +
              (if k = k₁ then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) := by
            intro k
            by_cases hk : (k : ℕ) < n
            · have hk_ne : k ≠ k₁ := fun h => by subst h; exact Nat.lt_irrefl n hk
              simp [hk, hk.trans (Nat.lt_succ_self n), hk_ne]
            · by_cases hk_eq : k = k₁
              · subst hk_eq; simp [k₁]
              · have : ¬ (k : ℕ) < n + 1 := by
                  intro h
                  have hk_val : (k : ℕ) = n := by omega
                  exact hk_eq (Fin.ext hk_val)
                simp [hk, hk_eq, this]
          simp_rw [h_split, Finset.sum_add_distrib]
          rw [ih (Nat.le_of_succ_le hn) k₁.castSucc rfl, Finset.sum_ite_eq' Finset.univ k₁]
          simp only [Finset.mem_univ, ↓reduceIte]
          rw [show j' = k₁.succ from Fin.ext hj']
          ring
      exact h_aux j₀ hj₀_lt.le k₀.castSucc rfl
    rw [h_tel_sum, Finset.sum_ite_eq' Finset.univ k₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [show (0 : Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ from rfl]
    ring
  have hp0_dist : |(p0 : ℝ) - (x : ℝ)| ≤ 1 / (2 : ℝ) ^ m := by
    have hp0_val : (p0 : ℝ) = (j₀ : ℝ) / (2 : ℝ) ^ m := by simp [p0, dyadicPt, k₀]
    have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hj₀_le' : (j₀ : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ m := hj₀_le
    have hx_le' : (x : ℝ) * (2 : ℝ) ^ m ≤ (j₀ : ℝ) + 1 := hx_le_j₀1
    rw [hp0_val, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h_pos2).mpr hj₀_le'))]
    rw [sub_le_iff_le_add, ← add_div]
    exact (le_div_iff₀ h_pos2).mpr (by linarith)
  have hp1_dist : |(p1 : ℝ) - (x : ℝ)| ≤ 1 / (2 : ℝ) ^ m := by
    have hp1_val : (p1 : ℝ) = ((j₀ : ℝ) + 1) / (2 : ℝ) ^ m := by simp [p1, dyadicPt, k₀]
    have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hj₀_le' : (j₀ : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ m := hj₀_le
    have hx_le' : (x : ℝ) * (2 : ℝ) ^ m ≤ (j₀ : ℝ) + 1 := hx_le_j₀1
    rw [hp1_val, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ h_pos2).mpr hx_le'))]
    rw [sub_le_iff_le_add]
    refine (div_le_iff₀ h_pos2).mpr ?_
    rw [add_mul, one_div_mul_cancel h_pos2.ne']
    linarith
  have hf0 : |f p0 - f x| ≤ δ := h_osc p0 x hp0_dist
  have hf1 : |f p1 - f x| ≤ δ := h_osc p1 x hp1_dist
  rw [h_val]
  calc |(1 - θ) * f p0 + θ * f p1 - f x|
      = |(1 - θ) * (f p0 - f x) + θ * (f p1 - f x)| := by congr 1; ring
    _ ≤ |(1 - θ) * (f p0 - f x)| + |θ * (f p1 - f x)| := abs_add_le _ _
    _ = (1 - θ) * |f p0 - f x| + θ * |f p1 - f x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * δ + θ * δ :=
        add_le_add (mul_le_mul_of_nonneg_left hf0 (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left hf1 hθ0)
    _ = δ := by ring

/-! ## Section 3: Brownian Motion and Schilder's Large Deviation Principle -/

/-- A standard Brownian motion on `[0, 1]` with continuous sample paths:
`B ω 0 = 0`, `B` is measurable into `C([0, 1], ℝ)`, and for every partition `Q`,
the normalized increments `(B(t_{k+1}) - B(t_k)) / √(t_{k+1} - t_k)` are i.i.d. `N(0, 1)`. -/
structure IsBrownianMotion {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (B : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)) : Prop where
  start_zero : ∀ ω, B ω ⟨0, by norm_num⟩ = 0
  measurable : Measurable B
  increments_gaussian : ∀ Q : Partition01,
    HasLaw (fun ω (k : Fin Q.n) =>
      (B ω (Q.t k.succ) - B ω (Q.t k.castSucc)) /
        Real.sqrt ((Q.t k.succ : ℝ) - (Q.t k.castSucc : ℝ)))
      (Measure.pi fun _ => gaussianReal 0 1) P

lemma dyadic_chaining_dist_le (m : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    {c : ℕ → ℝ} (hc_nonneg : ∀ j, 0 ≤ c j) (hc_sum : Summable c)
    (h_inc : ∀ j : ℕ, ∀ k : Fin (2 ^ (m + j)),
      |f (dyadicPt (m + j) k.succ) - f (dyadicPt (m + j) k.castSucc)| ≤ c j) :
    dist (piecewiseLinear m f) f ≤ ∑' j, c j := by
  have hc_tsum_nonneg : 0 ≤ ∑' j, c j := tsum_nonneg hc_nonneg
  refine (ContinuousMap.dist_le hc_tsum_nonneg).mpr fun x => ?_
  rw [Real.dist_eq]
  let idx : ℕ → ℕ := fun j => min (Nat.floor ((x : ℝ) * (2 : ℝ) ^ j)) (2 ^ j - 1)
  have h_idx_lt : ∀ j, idx j < 2 ^ j := fun j =>
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (pow_pos (by norm_num) j) Nat.one_pos)
  let q : ℕ → Set.Icc (0 : ℝ) 1 := fun j =>
    dyadicPt j ⟨idx j, (h_idx_lt j).trans (Nat.lt_succ_self _)⟩
  have h_idx_le : ∀ j, (idx j : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ j := fun j =>
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg x.2.1 (by positivity)))
  have h_x_le_idx : ∀ j, (x : ℝ) * (2 : ℝ) ^ j ≤ (idx j : ℝ) + 1 := by
    intro j
    rcases le_or_gt (Nat.floor ((x : ℝ) * (2 : ℝ) ^ j)) (2 ^ j - 1) with h | h
    · have hj_eq : idx j = Nat.floor ((x : ℝ) * (2 : ℝ) ^ j) := min_eq_left h
      rw [hj_eq]
      exact (Nat.lt_floor_add_one _).le
    · have hj_eq : idx j = 2 ^ j - 1 := min_eq_right h.le
      have h_pow_ge : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hj_cast : (idx j : ℝ) + 1 = (2 : ℝ) ^ j := by
        rw [hj_eq, Nat.cast_sub h_pow_ge]
        norm_num
      rw [hj_cast]
      calc (x : ℝ) * (2 : ℝ) ^ j ≤ 1 * (2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right x.2.2 (by positivity)
        _ = (2 : ℝ) ^ j := one_mul _
  have h_idx_step : ∀ j, idx (j + 1) = 2 * idx j ∨ idx (j + 1) = 2 * idx j + 1 := by
    intro j
    have h1 : (2 * idx j : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ (j + 1) := by
      have := h_idx_le j
      rw [pow_succ]
      linarith
    have h2 : (x : ℝ) * (2 : ℝ) ^ (j + 1) ≤ (2 * idx j + 2 : ℝ) := by
      have := h_x_le_idx j
      rw [pow_succ]
      linarith
    have h_le : 2 * idx j ≤ idx (j + 1) := by
      have h_fl : 2 * idx j ≤ Nat.floor ((x : ℝ) * (2 : ℝ) ^ (j + 1)) :=
        Nat.le_floor (by exact_mod_cast h1)
      have h_bd : 2 * idx j ≤ 2 ^ (j + 1) - 1 := by
        have := h_idx_lt j
        rw [pow_succ]
        omega
      exact le_min h_fl h_bd
    have h_ub : idx (j + 1) ≤ 2 * idx j + 1 := by
      have h_pow : idx (j + 1) ≤ 2 ^ (j + 1) - 1 := min_le_right _ _
      by_cases h_eq_max : (x : ℝ) * (2 : ℝ) ^ (j + 1) = (2 * idx j + 2 : ℝ)
      · have h_xj : (x : ℝ) * (2 : ℝ) ^ j = (idx j : ℝ) + 1 := by
          rw [pow_succ] at h_eq_max
          linarith
        have h_idx_max : idx j = 2 ^ j - 1 := by
          by_contra h_ne
          have h_lt_pow : idx j < 2 ^ j - 1 := lt_of_le_of_ne (min_le_right _ _) h_ne
          have h_eq_fl : idx j = Nat.floor ((x : ℝ) * (2 : ℝ) ^ j) := by
            dsimp [idx]
            rcases le_total (Nat.floor ((x : ℝ) * (2 : ℝ) ^ j)) (2 ^ j - 1) with h | h
            · exact min_eq_left h
            · exfalso
              have h_lt_pow' : min (Nat.floor ((x : ℝ) * (2 : ℝ) ^ j)) (2 ^ j - 1) < 2 ^ j - 1 := h_lt_pow
              rw [min_eq_right h] at h_lt_pow'
              exact lt_irrefl _ h_lt_pow'
          have h_lt_add : (x : ℝ) * (2 : ℝ) ^ j < (idx j : ℝ) + 1 := by
            rw [h_eq_fl]
            exact Nat.lt_floor_add_one _
          linarith
        have h_x1 : (x : ℝ) = 1 := by
          have h_pow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have h_pow_ge : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          have h_cast : ((2 ^ j - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ j := by
            rw [Nat.cast_sub h_pow_ge]
            norm_num
          rw [h_idx_max, h_cast] at h_xj
          exact mul_right_cancel₀ h_pow_pos.ne' (by linarith)
        have h_idx_next : idx (j + 1) = 2 ^ (j + 1) - 1 := by
          dsimp [idx]
          rw [h_x1, one_mul, show (2 : ℝ) ^ (j + 1) = ((2 ^ (j + 1) : ℕ) : ℝ) by push_cast; rfl,
            Nat.floor_natCast]
          exact min_eq_right (Nat.sub_le _ _)
        rw [h_idx_next, h_idx_max, pow_succ]
        have h_pow_ge : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        omega
      · have h_lt2 : (x : ℝ) * (2 : ℝ) ^ (j + 1) < (2 * idx j + 2 : ℝ) :=
          lt_of_le_of_ne h2 h_eq_max
        have h_fl : Nat.floor ((x : ℝ) * (2 : ℝ) ^ (j + 1)) < 2 * idx j + 2 :=
          Nat.floor_lt (mul_nonneg x.2.1 (by positivity)) |>.mpr (by exact_mod_cast h_lt2)
        exact (min_le_left _ _).trans (Nat.lt_succ_iff.mp h_fl)
    omega
  have h_q_step : ∀ n : ℕ, |f (q (m + n + 1)) - f (q (m + n))| ≤ c (n + 1) := by
    intro n
    rcases h_idx_step (m + n) with h0 | h1
    · have hq_eq : q (m + n + 1) = q (m + n) := by
        ext
        simp only [q, dyadicPt, h0, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
        ring
      rw [hq_eq, sub_self, abs_zero]
      exact hc_nonneg (n + 1)
    · have hk_lt : 2 * idx (m + n) < 2 ^ (m + n + 1) := by
        have := h_idx_lt (m + n)
        rw [pow_succ]
        omega
      let k : Fin (2 ^ (m + n + 1)) := ⟨2 * idx (m + n), hk_lt⟩
      have hq0 : q (m + n) = dyadicPt (m + n + 1) k.castSucc := by
        ext
        simp only [q, dyadicPt, k, Fin.val_castSucc, pow_succ]
        have h_nz : (2 : ℝ) ^ (m + n) ≠ 0 := by positivity
        field_simp [h_nz]
        push_cast
        ring
      have hq1 : q (m + n + 1) = dyadicPt (m + n + 1) k.succ := by
        ext
        simp only [q, dyadicPt, k, h1, Fin.val_succ]
      rw [hq0, hq1]
      exact h_inc (n + 1) k
  have hc_shift : Summable fun n => c (n + 1) := (summable_nat_add_iff 1).mpr hc_sum
  have h_q_diff : ∀ N : ℕ, |f (q (m + N)) - f (q m)| ≤ ∑' n, c (n + 1) := by
    intro N
    have h_fin : |f (q (m + N)) - f (q m)| ≤ ∑ n ∈ Finset.range N, c (n + 1) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        calc |f (q (m + (N + 1))) - f (q m)|
            = |(f (q (m + N + 1)) - f (q (m + N))) + (f (q (m + N)) - f (q m))| := by
              rw [show m + (N + 1) = m + N + 1 by omega, sub_add_sub_cancel]
          _ ≤ |f (q (m + N + 1)) - f (q (m + N))| + |f (q (m + N)) - f (q m)| := abs_add_le _ _
          _ ≤ c (N + 1) + ∑ n ∈ Finset.range N, c (n + 1) := add_le_add (h_q_step N) ih
          _ = ∑ n ∈ Finset.range N, c (n + 1) + c (N + 1) := add_comm _ _
    exact h_fin.trans (hc_shift.sum_le_tsum (Finset.range N) (fun n _ => hc_nonneg (n + 1)))
  have h_q_tend : Tendsto (fun N => q (m + N)) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨M, fun N hN => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have hq_dist : |(q (m + N) : ℝ) - (x : ℝ)| ≤ (1 / 2 : ℝ) ^ (m + N) := by
      have hq_val : (q (m + N) : ℝ) = (idx (m + N) : ℝ) / (2 : ℝ) ^ (m + N) := by
        simp [q, dyadicPt]
      have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ (m + N) := by positivity
      rw [hq_val, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h_pos2).mpr (h_idx_le (m + N))))]
      rw [sub_le_iff_le_add, one_div_pow, ← add_div]
      exact (le_div_iff₀ h_pos2).mpr (by linarith [h_x_le_idx (m + N)])
    have h_pow_le : (1 / 2 : ℝ) ^ (m + N) ≤ (1 / 2 : ℝ) ^ M :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact hq_dist.trans_lt (h_pow_le.trans_lt hM)
  have h_fx_qm : |f x - f (q m)| ≤ ∑' n, c (n + 1) := by
    have h_lim : Tendsto (fun N => |f (q (m + N)) - f (q m)|) atTop (𝓝 |f x - f (q m)|) :=
      ((f.continuous.tendsto x).comp h_q_tend).sub_const (f (q m)) |>.abs
    exact le_of_tendsto h_lim (Eventually.of_forall h_q_diff)
  let k₀ : Fin (2 ^ m) := ⟨idx m, h_idx_lt m⟩
  let p0 := dyadicPt m k₀.castSucc
  let p1 := dyadicPt m k₀.succ
  have hp0_eq : p0 = q m := rfl
  have h_fx_p0 : |f x - f p0| ≤ ∑' n, c n := by
    rw [hp0_eq, hc_sum.tsum_eq_zero_add]
    linarith [hc_nonneg 0]
  have h_fx_p1 : |f x - f p1| ≤ ∑' n, c n := by
    have h_p0_p1 : |f p0 - f p1| ≤ c 0 := by
      rw [abs_sub_comm]
      simpa using h_inc 0 k₀
    rw [hc_sum.tsum_eq_zero_add]
    calc |f x - f p1| = |(f x - f p0) + (f p0 - f p1)| := by congr 1; ring
      _ ≤ |f x - f p0| + |f p0 - f p1| := abs_add_le _ _
      _ ≤ (∑' n, c (n + 1)) + c 0 := add_le_add h_fx_qm h_p0_p1
      _ = c 0 + ∑' n, c (n + 1) := add_comm _ _
  let θ : ℝ := (x : ℝ) * (2 : ℝ) ^ m - (idx m : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (h_idx_le m)
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith [h_x_le_idx m]
  have h_val : piecewiseLinear m f x = (1 - θ) * f p0 + θ * f p1 := by
    have h_term : ∀ k : Fin (2 ^ m),
        max 0 (min 1 ((x : ℝ) * (2 : ℝ) ^ m - (k : ℝ))) *
          (f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc)) =
        (if (k : ℕ) < idx m then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) +
        (if k = k₀ then θ * (f p1 - f p0) else 0) := by
      intro k
      by_cases hk : (k : ℕ) < idx m
      · have hk_ne : k ≠ k₀ := fun h => by subst h; exact Nat.lt_irrefl (idx m) hk
        have hk1 : (k : ℝ) + 1 ≤ (idx m : ℝ) := by exact_mod_cast hk
        have h_le1 : 1 ≤ (x : ℝ) * (2 : ℝ) ^ m - (k : ℝ) := by linarith [h_idx_le m]
        rw [min_eq_left h_le1, max_eq_right (by norm_num), one_mul]
        simp [hk, hk_ne]
      · by_cases hk_eq : k = k₀
        · subst hk_eq
          have h_eq_θ : (x : ℝ) * (2 : ℝ) ^ m - (k₀ : ℝ) = θ := rfl
          rw [h_eq_θ, min_eq_right hθ1, max_eq_right hθ0]
          simp [k₀, p0, p1]
        · have hk_ge : (idx m : ℝ) + 1 ≤ (k : ℝ) := by
            have hk_nat : idx m + 1 ≤ (k : ℕ) := by
              have : (k : ℕ) ≠ idx m := fun h => hk_eq (Fin.ext h)
              omega
            exact_mod_cast hk_nat
          have h_le0 : (x : ℝ) * (2 : ℝ) ^ m - (k : ℝ) ≤ 0 := by linarith [h_x_le_idx m]
          rw [min_eq_right (h_le0.trans (by norm_num)), max_eq_left h_le0, zero_mul]
          simp [hk, hk_eq]
    dsimp [piecewiseLinear]
    simp_rw [h_term, Finset.sum_add_distrib]
    have h_tel_sum : ∑ k : Fin (2 ^ m),
        (if (k : ℕ) < idx m then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) =
        f p0 - f ⟨0, by norm_num⟩ := by
      have h_aux : ∀ (n : ℕ) (hn : n ≤ 2 ^ m) (j' : Fin (2 ^ m + 1)), (j' : ℕ) = n →
          ∑ k : Fin (2 ^ m),
            (if (k : ℕ) < n then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) =
            f (dyadicPt m j') - f ⟨0, by norm_num⟩ := by
        intro n
        induction n with
        | zero =>
          intro _ j' hj'
          have hj0 : j' = 0 := Fin.ext hj'
          subst hj0
          have h0 : dyadicPt m 0 = ⟨0, by norm_num⟩ := by ext; simp [dyadicPt]
          rw [Finset.sum_eq_zero (fun k _ => ite_eq_right_iff.mpr fun h =>
            False.elim (Nat.not_lt_zero _ h)), h0, sub_self]
        | succ n ih =>
          intro hn j' hj'
          let k₁ : Fin (2 ^ m) := ⟨n, hn⟩
          have h_split : ∀ k : Fin (2 ^ m),
              (if (k : ℕ) < n + 1 then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) =
              (if (k : ℕ) < n then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) +
              (if k = k₁ then f (dyadicPt m k.succ) - f (dyadicPt m k.castSucc) else 0) := by
            intro k
            by_cases hk : (k : ℕ) < n
            · have hk_ne : k ≠ k₁ := fun h => by subst h; exact Nat.lt_irrefl n hk
              simp [hk, hk.trans (Nat.lt_succ_self n), hk_ne]
            · by_cases hk_eq : k = k₁
              · subst hk_eq; simp [k₁]
              · have : ¬ (k : ℕ) < n + 1 := by
                  intro h
                  have hk_val : (k : ℕ) = n := by omega
                  exact hk_eq (Fin.ext hk_val)
                simp [hk, hk_eq, this]
          simp_rw [h_split, Finset.sum_add_distrib]
          rw [ih (Nat.le_of_succ_le hn) k₁.castSucc rfl, Finset.sum_ite_eq' Finset.univ k₁]
          simp only [Finset.mem_univ, ↓reduceIte]
          rw [show j' = k₁.succ from Fin.ext hj']
          ring
      exact h_aux (idx m) (h_idx_lt m).le k₀.castSucc rfl
    rw [h_tel_sum, Finset.sum_ite_eq' Finset.univ k₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [show (0 : Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ from rfl]
    ring
  rw [h_val]
  calc |(1 - θ) * f p0 + θ * f p1 - f x|
      = |(1 - θ) * (f p0 - f x) + θ * (f p1 - f x)| := by congr 1; ring
    _ ≤ |(1 - θ) * (f p0 - f x)| + |θ * (f p1 - f x)| := abs_add_le _ _
    _ = (1 - θ) * |f p0 - f x| + θ * |f p1 - f x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    _ = (1 - θ) * |f x - f p0| + θ * |f x - f p1| := by rw [abs_sub_comm (f p0), abs_sub_comm (f p1)]
    _ ≤ (1 - θ) * (∑' n, c n) + θ * (∑' n, c n) :=
        add_le_add (mul_le_mul_of_nonneg_left h_fx_p0 (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left h_fx_p1 hθ0)
    _ = ∑' n, c n := by ring

/-- Exponential dyadic approximation bound for scaled Brownian motion:
for any `δ > 0` and `R : ℝ`, there exists `m₀` such that for all `m ≥ m₀`,
eventually as `ε → 0⁺`,
`P(δ ≤ dist(piecewiseLinear m (√ε • B), √ε • B)) ≤ exp (-R / ε)`. -/
theorem brownian_dyadic_approx_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hB : IsBrownianMotion P B) {δ R : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      P.real {ω | δ ≤ dist (piecewiseLinear m (Real.sqrt ε • B ω))
        (Real.sqrt ε • B ω)} ≤ Real.exp (-R / ε) := by
  have h_arch : ∃ m₀ : ℕ, R + 1 ≤ (δ ^ 2 / 128) * (2 : ℝ) ^ m₀ := by
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((R + 1) / (δ ^ 2 / 128))
    refine ⟨m₀, ?_⟩
    have h_m_le : (m₀ : ℝ) ≤ (2 : ℝ) ^ m₀ := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m₀)).le
    have h_pos : 0 < δ ^ 2 / 128 := by positivity
    calc R + 1 ≤ (δ ^ 2 / 128) * (m₀ : ℝ) := by
          rw [div_lt_iff₀ h_pos] at hm₀
          linarith
      _ ≤ (δ ^ 2 / 128) * (2 : ℝ) ^ m₀ := mul_le_mul_of_nonneg_left h_m_le h_pos.le
  obtain ⟨m₀, hm₀⟩ := h_arch
  refine ⟨m₀, fun m hm => ?_⟩
  have h_rate_m : R + 1 ≤ (δ ^ 2 / 128) * (2 : ℝ) ^ m := by
    refine hm₀.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_right₀ (by norm_num) hm
  let c : ℕ → ℝ := fun j => (δ / 8) * (3 / 4 : ℝ) ^ j
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j => by positivity
  have hc_sum : Summable c := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hc_tsum : ∑' j, c j = δ / 2 := by
    dsimp [c]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have h_ev_small : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε ≤ (δ ^ 2 / 128) * (2 : ℝ) ^ m / 16 ∧
      (2 : ℝ) ^ (m + 2) * Real.exp (-1 / ε) ≤ 1 := by
    have h_mem : Set.Iio ((δ ^ 2 / 128) * (2 : ℝ) ^ m / 16) ∈ 𝓝 (0 : ℝ) :=
      Iio_mem_nhds (by positivity)
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < (δ ^ 2 / 128) * (2 : ℝ) ^ m / 16 :=
      mem_nhdsWithin_of_mem_nhds h_mem
    have h2 : Tendsto (fun ε : ℝ => (2 : ℝ) ^ (m + 2) * Real.exp (-1 / ε)) (𝓝[>] 0) (𝓝 0) := by
      have h_inv : Tendsto (fun ε : ℝ => -1 / ε) (𝓝[>] 0) atBot := by
        refine (tendsto_neg_atTop_atBot.comp
          (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop)).congr'
            (Eventually.of_forall fun ε => by simp [neg_div, one_div])
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h_inv)
    have h_mem2 : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
    have h2_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (2 : ℝ) ^ (m + 2) * Real.exp (-1 / ε) < 1 :=
      h2.eventually h_mem2
    filter_upwards [h1, h2_ev] with ε hε1 hε2
    exact ⟨hε1.le, hε2.le⟩
  filter_upwards [self_mem_nhdsWithin, h_ev_small] with ε (hε : 0 < ε) ⟨hε_le1, hε_le2⟩
  let E : ℕ → Set Ω := fun j =>
    ⋃ k : Fin (2 ^ (m + j)),
      {ω | c j ≤ |(Real.sqrt ε • B ω) (dyadicPt (m + j) k.succ) -
        (Real.sqrt ε • B ω) (dyadicPt (m + j) k.castSucc)|}
  have h_sub_union : {ω | δ ≤ dist (piecewiseLinear m (Real.sqrt ε • B ω))
      (Real.sqrt ε • B ω)} ⊆ ⋃ j : ℕ, E j := by
    intro ω hω
    by_contra h_not
    simp only [Set.mem_iUnion, not_exists, E, Set.mem_ofPred_eq, not_le] at h_not
    have h_dist := dyadic_chaining_dist_le m (Real.sqrt ε • B ω) hc_nonneg hc_sum
      (fun j k => (h_not j k).le)
    rw [hc_tsum] at h_dist
    have : δ ≤ δ / 2 := hω.trans h_dist
    linarith
  let A : ℝ := (δ ^ 2 / 128) * (2 : ℝ) ^ m / ε
  have hA_ge_16 : 16 ≤ A := by
    dsimp [A]
    exact (le_div_iff₀ hε).mpr (by linarith [mul_le_mul_of_nonneg_left hε_le1 (by norm_num : (0 : ℝ) ≤ 16)])
  have hA_pos : 0 < A := by linarith
  have h_exp_step : (2 : ℝ) * Real.exp (-A / 8) ≤ 1 / 2 := by
    have h_e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h_e_neg2 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg]
      have h_sq : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h_e2 2
          _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
      exact inv_le_of_inv_le₀ (by norm_num) (by simpa using h_sq)
    have h_le_neg2 : -A / 8 ≤ -2 := by linarith
    calc (2 : ℝ) * Real.exp (-A / 8) ≤ 2 * Real.exp (-2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_le_neg2) (by norm_num)
      _ ≤ 2 * (1 / 4) := mul_le_mul_of_nonneg_left h_e_neg2 (by norm_num)
      _ = 1 / 2 := by norm_num
  have h_Ej_bound : ∀ j : ℕ,
      P.real (E j) ≤ (2 : ℝ) ^ (m + 1) * Real.exp (-A) * (2 * Real.exp (-A / 8)) ^ j := by
    intro j
    have h_coord_tail : ∀ k : Fin (2 ^ (m + j)),
        P.real {ω | c j ≤ |(Real.sqrt ε • B ω) (dyadicPt (m + j) k.succ) -
          (Real.sqrt ε • B ω) (dyadicPt (m + j) k.castSucc)|} ≤
        2 * Real.exp (-A * (9 / 8 : ℝ) ^ j) := by
      intro k
      let Q := dyadicPartition (m + j)
      have hZ := hB.increments_gaussian Q
      let k' : Fin Q.n := k
      have h_coord_law : HasLaw (fun ω =>
          (B ω (Q.t k'.succ) - B ω (Q.t k'.castSucc)) /
            Real.sqrt ((Q.t k'.succ : ℝ) - (Q.t k'.castSucc : ℝ)))
          (gaussianReal 0 1) P := by
        refine ⟨(measurable_pi_apply k').comp_aemeasurable hZ.aemeasurable, ?_⟩
        have h_eq : (fun ω => (B ω (Q.t k'.succ) - B ω (Q.t k'.castSucc)) /
            Real.sqrt ((Q.t k'.succ : ℝ) - (Q.t k'.castSucc : ℝ))) =
            (fun f : Fin Q.n → ℝ => f k') ∘
            (fun ω (i : Fin Q.n) => (B ω (Q.t i.succ) - B ω (Q.t i.castSucc)) /
              Real.sqrt ((Q.t i.succ : ℝ) - (Q.t i.castSucc : ℝ))) := rfl
        rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k').aemeasurable
          hZ.aemeasurable, hZ.map_eq,
          (measurePreserving_eval (fun _ : Fin Q.n => gaussianReal 0 1) k').map_eq]
      have h_dt : (dyadicPt (m + j) k.succ : ℝ) - (dyadicPt (m + j) k.castSucc : ℝ) =
          ((2 : ℝ) ^ (m + j))⁻¹ := by
        dsimp [dyadicPt]
        simp only [Nat.cast_add, Nat.cast_one]
        have h_p : (2 : ℝ) ^ (m + j) ≠ 0 := by positivity
        field_simp [h_p]
        ring
      have h_sε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have h_sdt : 0 < Real.sqrt ((dyadicPt (m + j) k.succ : ℝ) - (dyadicPt (m + j) k.castSucc : ℝ)) :=
        Real.sqrt_pos.mpr (by rw [h_dt]; positivity)
      let u : ℝ := c j / (Real.sqrt ε *
        Real.sqrt ((dyadicPt (m + j) k.succ : ℝ) - (dyadicPt (m + j) k.castSucc : ℝ)))
      have hu : 0 ≤ u := by positivity
      have h_set_eq : {ω | c j ≤ |(Real.sqrt ε • B ω) (dyadicPt (m + j) k.succ) -
            (Real.sqrt ε • B ω) (dyadicPt (m + j) k.castSucc)|} =
          {ω | u ≤ |(B ω (Q.t k'.succ) - B ω (Q.t k'.castSucc)) /
            Real.sqrt ((Q.t k'.succ : ℝ) - (Q.t k'.castSucc : ℝ))|} := by
        ext ω
        have h_pt1 : Q.t k'.succ = dyadicPt (m + j) k.succ := rfl
        have h_pt0 : Q.t k'.castSucc = dyadicPt (m + j) k.castSucc := rfl
        rw [h_pt1, h_pt0]
        simp only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul, ← mul_sub,
          abs_mul, abs_div, abs_of_pos h_sε, abs_of_pos h_sdt]
        dsimp [u]
        rw [div_le_div_iff₀ (mul_pos h_sε h_sdt) h_sdt]
        constructor
        · intro h
          calc c j * Real.sqrt ((dyadicPt (m + j) k.succ : ℝ) - (dyadicPt (m + j) k.castSucc : ℝ))
              ≤ Real.sqrt ε * |B ω (dyadicPt (m + j) k.succ) - B ω (dyadicPt (m + j) k.castSucc)| *
                Real.sqrt ((dyadicPt (m + j) k.succ : ℝ) - (dyadicPt (m + j) k.castSucc : ℝ)) :=
                mul_le_mul_of_nonneg_right h h_sdt.le
            _ = |B ω (dyadicPt (m + j) k.succ) - B ω (dyadicPt (m + j) k.castSucc)| *
                (Real.sqrt ε * Real.sqrt ((dyadicPt (m + j) k.succ : ℝ) - (dyadicPt (m + j) k.castSucc : ℝ))) := by ring
        · intro h
          have h' : c j * Real.sqrt ((dyadicPt (m + j) k.succ : ℝ) - (dyadicPt (m + j) k.castSucc : ℝ)) ≤
              Real.sqrt ε * |B ω (dyadicPt (m + j) k.succ) - B ω (dyadicPt (m + j) k.castSucc)| *
                Real.sqrt ((dyadicPt (m + j) k.succ : ℝ) - (dyadicPt (m + j) k.castSucc : ℝ)) := by linarith
          exact le_of_mul_le_mul_right h' h_sdt
      rw [h_set_eq]
      have h_tail := gaussian_tail_bound (v := 1) one_pos h_coord_law hu
      have h_exp_eq : -u ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -A * (9 / 8 : ℝ) ^ j := by
        dsimp [u, c, A]
        have h_2 : ((2 : ℝ) ^ (m + j))⁻¹ = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ j)⁻¹ := by
          rw [pow_add, mul_inv]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hε.le,
          Real.sq_sqrt (by rw [h_dt]; positivity), h_dt, h_2, mul_one]
        have h_pow_j : ((3 / 4 : ℝ) ^ j) ^ 2 / ((2 : ℝ) ^ j)⁻¹ = (9 / 8 : ℝ) ^ j := by
          rw [div_inv_eq_mul, ← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
          norm_num
        have h_pow_nz : (2 : ℝ) ^ m ≠ 0 := by positivity
        calc -((δ / 8) ^ 2 * ((3 / 4) ^ j) ^ 2 / (ε * (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ j)⁻¹))) / 2
            = -((δ / 8) ^ 2 * (((3 / 4 : ℝ) ^ j) ^ 2 / ((2 : ℝ) ^ j)⁻¹) / (ε * ((2 : ℝ) ^ m)⁻¹)) / 2 := by
              ring
          _ = -((δ / 8) ^ 2 * (9 / 8 : ℝ) ^ j / (ε * ((2 : ℝ) ^ m)⁻¹)) / 2 := by rw [h_pow_j]
          _ = -(δ ^ 2 / 128 * (2 : ℝ) ^ m / ε) * (9 / 8) ^ j := by
              field_simp [hε.ne', h_pow_nz]
              ring
      rwa [h_exp_eq] at h_tail
    have h_bern : 1 + (j : ℝ) / 8 ≤ (9 / 8 : ℝ) ^ j := by
      have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 8) j
      linarith [show (1 + 1 / 8 : ℝ) = 9 / 8 by norm_num, show (1 / 8 : ℝ) * j = j / 8 by ring]
    have h_exp_le : Real.exp (-A * (9 / 8 : ℝ) ^ j) ≤
        Real.exp (-A) * (Real.exp (-A / 8)) ^ j := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h_mul := mul_le_mul_of_nonneg_left h_bern hA_pos.le
      linarith [show -(A * (1 + (j : ℝ) / 8)) = -A + (j : ℝ) * (-A / 8) by ring]
    have h_union : P.real (E j) ≤ ∑ k : Fin (2 ^ (m + j)),
        P.real {ω | c j ≤ |(Real.sqrt ε • B ω) (dyadicPt (m + j) k.succ) -
          (Real.sqrt ε • B ω) (dyadicPt (m + j) k.castSucc)|} :=
      measureReal_iUnion_fintype_le _
    calc P.real (E j)
        ≤ ∑ _k : Fin (2 ^ (m + j)), 2 * Real.exp (-A * (9 / 8 : ℝ) ^ j) :=
          h_union.trans (Finset.sum_le_sum fun k _ => h_coord_tail k)
      _ = (2 : ℝ) ^ (m + j) * (2 * Real.exp (-A * (9 / 8 : ℝ) ^ j)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rfl
      _ ≤ (2 : ℝ) ^ (m + j) * (2 * (Real.exp (-A) * (Real.exp (-A / 8)) ^ j)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_exp_le (by norm_num))
            (by positivity)
      _ = (2 : ℝ) ^ (m + 1) * Real.exp (-A) * (2 * Real.exp (-A / 8)) ^ j := by
          rw [pow_add, pow_add, mul_pow]
          ring
  have h_geom_sum : Summable fun j : ℕ => (2 * Real.exp (-A / 8)) ^ j :=
    summable_geometric_of_lt_one (by positivity) (h_exp_step.trans_lt (by norm_num))
  have h_rhs_sum : Summable fun j : ℕ =>
      (2 : ℝ) ^ (m + 1) * Real.exp (-A) * (2 * Real.exp (-A / 8)) ^ j :=
    h_geom_sum.mul_left _
  have h_tsum_le : ∑' j : ℕ, (2 : ℝ) ^ (m + 1) * Real.exp (-A) * (2 * Real.exp (-A / 8)) ^ j ≤
      (2 : ℝ) ^ (m + 2) * Real.exp (-A) := by
    rw [tsum_mul_left]
    have h_g_le : ∑' j : ℕ, (2 * Real.exp (-A / 8)) ^ j ≤ 2 := by
      calc ∑' j : ℕ, (2 * Real.exp (-A / 8)) ^ j
          ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
            h_geom_sum.tsum_le_tsum (fun j => pow_le_pow_left₀ (by positivity) h_exp_step j)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        _ = 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
    calc (2 : ℝ) ^ (m + 1) * Real.exp (-A) * ∑' j : ℕ, (2 * Real.exp (-A / 8)) ^ j
        ≤ (2 : ℝ) ^ (m + 1) * Real.exp (-A) * 2 :=
          mul_le_mul_of_nonneg_left h_g_le (by positivity)
      _ = (2 : ℝ) ^ (m + 2) * Real.exp (-A) := by rw [pow_succ]; ring
  have h_meas_iUnion : P.real {ω | δ ≤ dist (piecewiseLinear m (Real.sqrt ε • B ω))
      (Real.sqrt ε • B ω)} ≤ ∑' j : ℕ, P.real (E j) := by
    have h_le1 : P {ω | δ ≤ dist (piecewiseLinear m (Real.sqrt ε • B ω))
        (Real.sqrt ε • B ω)} ≤ ∑' j : ℕ, P (E j) :=
      (measure_mono h_sub_union).trans (measure_iUnion_le E)
    have h_enn : ∑' j : ℕ, P (E j) = ∑' j : ℕ, ENNReal.ofReal (P.real (E j)) := by
      refine tsum_congr fun j => ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    have h_sum_real : Summable (fun j : ℕ => P.real (E j)) :=
      Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) h_Ej_bound h_rhs_sum
    have h_le2 := ENNReal.toReal_mono (by
      rw [h_enn]
      exact h_sum_real.tsum_ofReal_ne_top) h_le1
    rw [measureReal_def]
    refine h_le2.trans_eq ?_
    rw [h_enn, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) h_sum_real,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => measureReal_nonneg)]
  calc P.real {ω | δ ≤ dist (piecewiseLinear m (Real.sqrt ε • B ω)) (Real.sqrt ε • B ω)}
      ≤ ∑' j : ℕ, P.real (E j) := h_meas_iUnion
    _ ≤ ∑' j : ℕ, (2 : ℝ) ^ (m + 1) * Real.exp (-A) * (2 * Real.exp (-A / 8)) ^ j :=
        (Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) h_Ej_bound h_rhs_sum).tsum_le_tsum
          h_Ej_bound h_rhs_sum
    _ ≤ (2 : ℝ) ^ (m + 2) * Real.exp (-A) := h_tsum_le
    _ ≤ (2 : ℝ) ^ (m + 2) * Real.exp (-(R + 1) / ε) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        dsimp [A]
        rw [neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right h_rate_m hε.le
    _ = ((2 : ℝ) ^ (m + 2) * Real.exp (-1 / ε)) * Real.exp (-R / ε) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ 1 * Real.exp (-R / ε) := mul_le_mul_of_nonneg_right hε_le2 (Real.exp_pos _).le
    _ = Real.exp (-R / ε) := one_mul _

/-- Schilder's theorem (LDP lower bound):
for any open `U ⊆ C([0, 1], ℝ)`, any `f ∈ U` with finite Cameron-Martin energy `I(f) < ⊤`,
and any `R > I(f).toReal`, eventually as `ε → 0⁺`,
`ε * log P(√ε • B ∈ U) ≥ -R`. -/
theorem schilder_ldp_lower {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hB : IsBrownianMotion P B) {U : Set C(Set.Icc (0 : ℝ) 1, ℝ)} (hU : IsOpen U)
    {f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hf : f ∈ U) (hf_fin : cameronMartinEnergy f < ⊤)
    {R : ℝ} (hR : (cameronMartinEnergy f).toReal < R) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), -R ≤ ε * Real.log (P.real {ω | Real.sqrt ε • B ω ∈ U}) := by
  have hf0 : f ⟨0, by norm_num⟩ = 0 := by
    by_contra hne
    have htop : cameronMartinEnergy f = ⊤ := by
      rw [cameronMartinEnergy]; split_ifs with h_eq; exact False.elim (hne h_eq); rfl
    rw [htop] at hf_fin
    exact lt_irrefl ⊤ hf_fin
  obtain ⟨δ, hδ_pos, h_ball⟩ := Metric.isOpen_iff.mp hU f hf
  obtain ⟨m₀, hm₀⟩ := brownian_dyadic_approx_bound hB (δ := δ / 2) (R := R + 1) (half_pos hδ_pos)
  let α : ℝ := (cameronMartinEnergy f).toReal
  have hα_nonneg : 0 ≤ α := ENNReal.toReal_nonneg
  have hf_le_α : cameronMartinEnergy f ≤ ENNReal.ofReal α := by
    rw [ENNReal.ofReal_toReal hf_fin.ne]
  have h_arch_m : ∃ m₁ : ℕ, Real.sqrt (2 * α / (2 : ℝ) ^ m₁) < δ / 2 := by
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((2 * α) / ((δ / 2) ^ 2))
    refine ⟨m₁, ?_⟩
    have hm₁_pow : (m₁ : ℝ) ≤ (2 : ℝ) ^ m₁ := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m₁)).le
    have h_lt : 2 * α / (2 : ℝ) ^ m₁ < (δ / 2) ^ 2 := by
      rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
      · rw [← hα0, mul_zero, zero_div]; positivity
      · have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by
          have : 0 < 2 * α / (δ / 2) ^ 2 :=
            div_pos (mul_pos two_pos hα_pos) (sq_pos_of_pos (half_pos hδ_pos))
          linarith
        calc 2 * α / (2 : ℝ) ^ m₁ ≤ 2 * α / (m₁ : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hm₁_pos hm₁_pow
          _ < (δ / 2) ^ 2 := (div_lt_iff₀ hm₁_pos).mpr (by
              rw [div_lt_iff₀ (by positivity : 0 < (δ / 2) ^ 2)] at hm₁
              linarith)
    calc Real.sqrt (2 * α / (2 : ℝ) ^ m₁) < Real.sqrt ((δ / 2) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) h_lt
      _ = δ / 2 := Real.sqrt_sq (half_pos hδ_pos).le
  obtain ⟨m₁, hm₁⟩ := h_arch_m
  let m : ℕ := max m₀ m₁
  have hm_ge0 : m₀ ≤ m := le_max_left _ _
  have hm_ge1 : m₁ ≤ m := le_max_right _ _
  have h_approx_m := hm₀ m hm_ge0
  have h_dist_f : dist (piecewiseLinear m f) f < δ / 2 := by
    have h_osc : ∀ x y : Set.Icc (0 : ℝ) 1, |(x : ℝ) - (y : ℝ)| ≤ 1 / (2 : ℝ) ^ m →
        |f x - f y| ≤ Real.sqrt (2 * α / (2 : ℝ) ^ m₁) := by
      intro x y hxy
      have h_mod := cameronMartinEnergy_modulus f hf_le_α hα_nonneg y x
      refine h_mod.trans (Real.sqrt_le_sqrt ?_)
      have h_pow : (2 : ℝ) ^ m₁ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge1
      calc 2 * α * |(x : ℝ) - (y : ℝ)| ≤ 2 * α * (1 / (2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hxy (by positivity)
        _ = 2 * α / (2 : ℝ) ^ m := by ring
        _ ≤ 2 * α / (2 : ℝ) ^ m₁ :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_pow
    exact (piecewiseLinear_dist_le m f (Real.sqrt_nonneg _) h_osc).trans_lt hm₁
  let Q := dyadicPartition m
  let Z : Ω → Fin (2 ^ m) → ℝ := fun ω k =>
    (B ω (Q.t k.succ) - B ω (Q.t k.castSucc)) /
      Real.sqrt ((Q.t k.succ : ℝ) - (Q.t k.castSucc : ℝ))
  have hZ : HasLaw Z (Measure.pi fun _ => gaussianReal 0 1) P := hB.increments_gaussian Q
  let y : Fin (2 ^ m) → ℝ := fun k =>
    (f (Q.t k.succ) - f (Q.t k.castSucc)) /
      Real.sqrt ((Q.t k.succ : ℝ) - (Q.t k.castSucc : ℝ))
  have hy_energy : (1 / 2 : ℝ) * ∑ k : Fin (2 ^ m), y k ^ 2 < (R + α) / 2 := by
    have h_eq : (1 / 2 : ℝ) * ∑ k : Fin (2 ^ m), y k ^ 2 = energySum f Q := by
      unfold energySum
      dsimp [Q, dyadicPartition]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have h_dt : 0 < (dyadicPt m k.succ : ℝ) - (dyadicPt m k.castSucc : ℝ) :=
        sub_pos.mpr ((dyadicPartition m).strictMono Fin.castSucc_lt_succ)
      dsimp [y, Q, dyadicPartition]
      rw [div_pow, Real.sq_sqrt h_dt.le]
    have h_le_α : energySum f Q ≤ α := by
      have h1 : ENNReal.ofReal (energySum f Q) ≤ ENNReal.ofReal α := by
        calc ENNReal.ofReal (energySum f Q)
            ≤ ⨆ P' : Partition01, ENNReal.ofReal (energySum f P') :=
              le_iSup (fun P' : Partition01 => ENNReal.ofReal (energySum f P')) Q
          _ = cameronMartinEnergy f := by
              rw [cameronMartinEnergy]
              split_ifs with h_eq
              · rfl
              · exact False.elim (h_eq (by convert hf0))
          _ ≤ ENNReal.ofReal α := hf_le_α
      exact (ENNReal.ofReal_le_ofReal_iff hα_nonneg).mp h1
    rw [h_eq]
    linarith [hR]
  let L : (Fin (2 ^ m) → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) := fun v =>
    { toFun := fun x => ∑ k : Fin (2 ^ m),
        max 0 (min 1 ((x : ℝ) * (2 : ℝ) ^ m - (k : ℝ))) *
          (Real.sqrt ((Q.t k.succ : ℝ) - (Q.t k.castSucc : ℝ)) * v k)
      continuous_toFun := by fun_prop }
  have hL_cont : Continuous L := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    dsimp [Function.uncurry, L]
    fun_prop
  have hL_y : L y = piecewiseLinear m f := by
    ext x
    simp only [L, piecewiseLinear, ContinuousMap.coe_mk, hf0, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h_dt : 0 < (Q.t k.succ : ℝ) - (Q.t k.castSucc : ℝ) :=
      sub_pos.mpr (Q.strictMono Fin.castSucc_lt_succ)
    dsimp [y]
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr h_dt).ne']
    rfl
  have hL_smul : ∀ (ε : ℝ) (hε : 0 ≤ ε) (ω : Ω),
      L (Real.sqrt ε • Z ω) = piecewiseLinear m (Real.sqrt ε • B ω) := by
    intro ε hε ω
    ext x
    simp only [L, piecewiseLinear, ContinuousMap.coe_mk, smul_apply, smul_eq_mul,
      hB.start_zero ω, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [Z]
    have h_dt : 0 < (dyadicPt m k.succ : ℝ) - (dyadicPt m k.castSucc : ℝ) :=
      sub_pos.mpr ((dyadicPartition m).strictMono Fin.castSucc_lt_succ)
    congr 1
    have h_t1 : Q.t k.succ = dyadicPt m k.succ := rfl
    have h_t0 : Q.t k.castSucc = dyadicPt m k.castSucc := rfl
    change Real.sqrt ((dyadicPt m k.succ : ℝ) - (dyadicPt m k.castSucc : ℝ)) *
        (Real.sqrt ε * (((B ω) (dyadicPt m k.succ) - (B ω) (dyadicPt m k.castSucc)) /
          Real.sqrt ((dyadicPt m k.succ : ℝ) - (dyadicPt m k.castSucc : ℝ)))) =
        (Real.sqrt ε • B ω) (dyadicPt m k.succ) - (Real.sqrt ε • B ω) (dyadicPt m k.castSucc)
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [(Real.sqrt_pos.mpr h_dt).ne']
  let V : Set (Fin (2 ^ m) → ℝ) := L ⁻¹' Metric.ball f (δ / 2)
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage hL_cont
  have hy_in_V : y ∈ V := by
    change L y ∈ Metric.ball f (δ / 2)
    rw [hL_y]
    exact h_dist_f
  let R' : ℝ := (R + α) / 2
  have h_pi_lb := gaussian_pi_ldp_lower hZ hV_open hy_in_V (R := R') hy_energy
  have h_ev_log2 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε * Real.log (1 / 2) ≥ -(R - R') ∧
      Real.exp (-(R + 1) / ε) ≤ (1 / 2 : ℝ) * Real.exp (-R' / ε) := by
    have hR'_lt : R' < R := by dsimp [R']; linarith
    have h1 : Tendsto (fun ε : ℝ => ε * Real.log (1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0 : ℝ)).mul_const (Real.log (1 / 2))).mono_left
        nhdsWithin_le_nhds
    have h1_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, -(R - R') < ε * Real.log (1 / 2) :=
      h1.eventually (Ioi_mem_nhds (by linarith : -(R - R') < 0))
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-(1 + R - R') / ε) ≤ 1 / 2 := by
      have h_pos_num : 0 < 1 + R - R' := by linarith
      have h_inv : Tendsto (fun ε : ℝ => -(1 + R - R') / ε) (𝓝[>] 0) atBot := by
        have h_lim := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop h_pos_num)
        refine h_lim.congr' (Eventually.of_forall fun ε => ?_)
        dsimp [Function.comp_def]
        ring
      exact ((Real.tendsto_exp_atBot.comp h_inv).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
    filter_upwards [self_mem_nhdsWithin, h1_ev, h2] with ε (hε : 0 < ε) hε1 hε2
    refine ⟨hε1.le, ?_⟩
    calc Real.exp (-(R + 1) / ε)
        = Real.exp (-(1 + R - R') / ε) * Real.exp (-R' / ε) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-R' / ε) := mul_le_mul_of_nonneg_right hε2 (Real.exp_pos _).le
  filter_upwards [self_mem_nhdsWithin, h_pi_lb, h_approx_m, h_ev_log2] with
    ε (hε : 0 < ε) h_pi h_app ⟨h_log2, h_exp_half⟩
  have h_pi_exp : Real.exp (-R' / ε) ≤ P.real {ω | Real.sqrt ε • Z ω ∈ V} := by
    have h_div : -R' / ε ≤ Real.log (P.real {ω | Real.sqrt ε • Z ω ∈ V}) := by
      rw [div_le_iff₀ hε]
      linarith
    calc Real.exp (-R' / ε) ≤ Real.exp (Real.log (P.real {ω | Real.sqrt ε • Z ω ∈ V})) :=
          Real.exp_le_exp.mpr h_div
      _ = P.real {ω | Real.sqrt ε • Z ω ∈ V} :=
          Real.exp_log (gaussian_pi_open_pos hZ hV_open hy_in_V hε)
  have h_sub_events : {ω | Real.sqrt ε • Z ω ∈ V} ⊆
      {ω | Real.sqrt ε • B ω ∈ U} ∪
      {ω | δ / 2 ≤ dist (piecewiseLinear m (Real.sqrt ε • B ω)) (Real.sqrt ε • B ω)} := by
    intro ω hω
    by_cases h_close : dist (piecewiseLinear m (Real.sqrt ε • B ω)) (Real.sqrt ε • B ω) < δ / 2
    · left
      refine h_ball ?_
      rw [Metric.mem_ball]
      have hω' : dist (L (Real.sqrt ε • Z ω)) f < δ / 2 := hω
      rw [hL_smul ε hε.le ω] at hω'
      calc dist (Real.sqrt ε • B ω) f
          ≤ dist (Real.sqrt ε • B ω) (piecewiseLinear m (Real.sqrt ε • B ω)) +
            dist (piecewiseLinear m (Real.sqrt ε • B ω)) f := dist_triangle _ _ _
        _ = dist (piecewiseLinear m (Real.sqrt ε • B ω)) (Real.sqrt ε • B ω) +
            dist (piecewiseLinear m (Real.sqrt ε • B ω)) f := by rw [dist_comm]
        _ < δ / 2 + δ / 2 := add_lt_add h_close hω'
        _ = δ := add_halves δ
    · right
      exact not_lt.mp h_close
  have h_union_le : P.real {ω | Real.sqrt ε • Z ω ∈ V} ≤
      P.real {ω | Real.sqrt ε • B ω ∈ U} +
      P.real {ω | δ / 2 ≤ dist (piecewiseLinear m (Real.sqrt ε • B ω)) (Real.sqrt ε • B ω)} :=
    (measureReal_mono h_sub_events (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have h_U_lb : (1 / 2 : ℝ) * Real.exp (-R' / ε) ≤ P.real {ω | Real.sqrt ε • B ω ∈ U} := by
    have h_app' : P.real {ω | δ / 2 ≤ dist (piecewiseLinear m (Real.sqrt ε • B ω))
        (Real.sqrt ε • B ω)} ≤ (1 / 2 : ℝ) * Real.exp (-R' / ε) := h_app.trans h_exp_half
    linarith
  have h_log_le : Real.log ((1 / 2 : ℝ) * Real.exp (-R' / ε)) ≤
      Real.log (P.real {ω | Real.sqrt ε • B ω ∈ U}) :=
    Real.log_le_log (by positivity) h_U_lb
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h_log_le
  have h_mul := mul_le_mul_of_nonneg_left h_log_le hε.le
  rw [mul_add, mul_div_cancel₀ _ hε.ne'] at h_mul
  linarith

/-- Schilder's theorem (LDP upper bound):
for any closed `F ⊆ C([0, 1], ℝ)` and any `α : ℝ` with `∀ f ∈ F, (α : ℝ≥0∞) < cameronMartinEnergy f`,
eventually as `ε → 0⁺`, `P(√ε • B ∈ F) ≤ exp (-α / ε)`. -/
theorem schilder_ldp_upper {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hB : IsBrownianMotion P B) {F : Set C(Set.Icc (0 : ℝ) 1, ℝ)} (hF : IsClosed F)
    {α : ℝ} (hα : ∀ f ∈ F, ENNReal.ofReal α < cameronMartinEnergy f) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      P.real {ω | Real.sqrt ε • B ω ∈ F} ≤ Real.exp (-α / ε) := by
  by_cases hα_neg : α ≤ 0
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h_le1 : P.real {ω | Real.sqrt ε • B ω ∈ F} ≤ 1 := measureReal_le_one
    have h_exp1 : 1 ≤ Real.exp (-α / ε) := Real.one_le_exp (div_nonneg (neg_nonneg.mpr hα_neg) hε.le)
    exact h_le1.trans h_exp1
  have hα_pos : 0 < α := lt_of_not_ge hα_neg
  have h_gap : ∃ α' : ℝ, α < α' ∧
      Disjoint {f : C(Set.Icc (0 : ℝ) 1, ℝ) | cameronMartinEnergy f ≤ ENNReal.ofReal α'} F := by
    by_contra h_no
    push Not at h_no
    let S : ℕ → Set C(Set.Icc (0 : ℝ) 1, ℝ) := fun n =>
      {f : C(Set.Icc (0 : ℝ) 1, ℝ) | cameronMartinEnergy f ≤ ENNReal.ofReal (α + 1 / ((n : ℝ) + 1))} ∩ F
    have hS_ne : ∀ n, (S n).Nonempty := by
      intro n
      have h_not_disj := h_no (α + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      exact Set.not_disjoint_iff_nonempty_inter.mp h_not_disj
    have hS_comp : ∀ n, IsCompact (S n) := fun n =>
      (cameronMartinEnergy_compact_sublevel _).inter_right hF
    have hS_closed : ∀ n, IsClosed (S n) := fun n =>
      (cameronMartinEnergy_lsc _).inter hF
    have hS_anti : Antitone S := by
      intro m n hmn f ⟨hf1, hf2⟩
      refine ⟨hf1.trans (ENNReal.ofReal_le_ofReal ?_), hf2⟩
      have h_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    obtain ⟨f, hf⟩ := (hS_comp 0).nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      (fun i => hS_anti (Nat.le_succ i)) hS_ne hS_closed
    have hf_F : f ∈ F := (Set.mem_iInter.mp hf 0).2
    have hf_le : cameronMartinEnergy f ≤ ENNReal.ofReal α := by
      have hf_all : ∀ n : ℕ, cameronMartinEnergy f ≤ ENNReal.ofReal (α + 1 / ((n : ℝ) + 1)) :=
        fun n => (Set.mem_iInter.mp hf n).1
      have h_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (α + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal α)) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have h_add : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp h_add)
      exact ge_of_tendsto h_tend (Eventually.of_forall hf_all)
    exact (hα f hf_F).not_ge hf_le
  obtain ⟨α', hα_lt_α', h_disj⟩ := h_gap
  have hα'_pos : 0 < α' := hα_pos.trans hα_lt_α'
  let K := {f : C(Set.Icc (0 : ℝ) 1, ℝ) | cameronMartinEnergy f ≤ ENNReal.ofReal α'}
  have hK_comp : IsCompact K := cameronMartinEnergy_compact_sublevel α'
  have h_dist_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ K, ∀ g ∈ F, δ ≤ dist f g := by
    have h_rad : ∀ f : K, ∃ r : ℝ, 0 < r ∧ Metric.ball (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (2 * r) ⊆ Fᶜ := by
      rintro ⟨f, hfK⟩
      have hf_compl : f ∈ Fᶜ := Set.disjoint_left.mp h_disj hfK
      obtain ⟨r0, hr0_pos, hr0⟩ := Metric.isOpen_iff.mp hF.isOpen_compl f hf_compl
      refine ⟨r0 / 2, half_pos hr0_pos, ?_⟩
      rw [show 2 * (r0 / 2) = r0 by ring]
      exact hr0
    choose r hr_pos hr_sub using h_rad
    obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover
      (fun f : K => Metric.ball (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (r f))
      (fun _ => Metric.isOpen_ball) (fun f hfK => by
        simp only [Set.mem_iUnion]
        exact ⟨⟨f, hfK⟩, Metric.mem_ball_self (hr_pos ⟨f, hfK⟩)⟩)
    by_cases hs_ne : s.Nonempty
    · refine ⟨s.inf' hs_ne r, (Finset.lt_inf'_iff hs_ne).mpr fun f _ => hr_pos f, ?_⟩
      intro f hfK g hgF
      have hf_mem := hs_cov hfK
      simp only [Set.mem_iUnion, exists_prop] at hf_mem
      obtain ⟨f₀, hf₀_s, hf_ball⟩ := hf_mem
      have hg_not_ball : g ∉ Metric.ball (f₀ : C(Set.Icc (0 : ℝ) 1, ℝ)) (2 * r f₀) :=
        fun h => (hr_sub f₀ h) hgF
      rw [Metric.mem_ball, not_lt] at hg_not_ball
      rw [Metric.mem_ball] at hf_ball
      have h_le_r : s.inf' hs_ne r ≤ r f₀ := Finset.inf'_le r (Finset.mem_coe.mp hf₀_s)
      have h_tri : dist (f₀ : C(Set.Icc (0 : ℝ) 1, ℝ)) g ≤
          dist (f₀ : C(Set.Icc (0 : ℝ) 1, ℝ)) f + dist f g := dist_triangle _ _ _
      rw [dist_comm] at hf_ball hg_not_ball
      calc s.inf' hs_ne r ≤ r f₀ := h_le_r
        _ = 2 * r f₀ - r f₀ := by ring
        _ ≤ dist (f₀ : C(Set.Icc (0 : ℝ) 1, ℝ)) g - dist (f₀ : C(Set.Icc (0 : ℝ) 1, ℝ)) f :=
            sub_le_sub hg_not_ball hf_ball.le
        _ ≤ dist f g := by linarith [h_tri]
    · exact ⟨1, one_pos, fun f hfK => by
        have := hs_cov hfK
        simp [Finset.not_nonempty_iff_eq_empty.mp hs_ne] at this⟩
  obtain ⟨δ, hδ_pos, h_gap_dist⟩ := h_dist_gap
  obtain ⟨m, hm⟩ := brownian_dyadic_approx_bound hB (δ := δ / 2) (R := α' + 1) (half_pos hδ_pos)
  have h_approx := hm m le_rfl
  let Q := dyadicPartition m
  let Z : Ω → Fin (2 ^ m) → ℝ := fun ω k =>
    (B ω (Q.t k.succ) - B ω (Q.t k.castSucc)) /
      Real.sqrt ((Q.t k.succ : ℝ) - (Q.t k.castSucc : ℝ))
  have hZ : HasLaw Z (Measure.pi fun _ => gaussianReal 0 1) P := hB.increments_gaussian Q
  have hZ_meas : Measurable Z := by
    rw [measurable_pi_iff]
    intro k
    have h_ev1 : Measurable fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f (Q.t k.succ) :=
      (by fun_prop : Continuous fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f (Q.t k.succ)).measurable
    have h_ev0 : Measurable fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f (Q.t k.castSucc) :=
      (by fun_prop : Continuous fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f (Q.t k.castSucc)).measurable
    exact (((h_ev1.comp hB.measurable).sub (h_ev0.comp hB.measurable)).div_const _)
  let t : ℝ := (α / α' + 1) / 4
  have ht_pos : 0 < t := by positivity
  have ht_lt_half : t < 1 / 2 := by
    have : α / α' < 1 := (div_lt_one hα'_pos).mpr hα_lt_α'
    dsimp [t]
    linarith
  let b : ℝ := 1 / 2 - t
  have hb_pos : 0 < b := by dsimp [b]; linarith
  let C_t : ℝ≥0∞ := ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x ^ 2)) ∂(gaussianReal 0 1)
  have hC_t_lt_top : C_t < ⊤ := by
    dsimp [C_t]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul₀
        (measurable_gaussianPDF 0 1).aemeasurable
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (t * x ^ 2)).measurable.ennreal_ofReal.aemeasurable)]
    have h_eq : (fun x : ℝ => gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (t * x ^ 2))) =
        fun x : ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * x ^ 2)) := by
      ext x
      unfold gaussianPDF
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      congr 1
      simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [b]
      ring
    simp_rw [Pi.mul_apply, h_eq]
    have h_int : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * x ^ 2)) :=
      (integrable_exp_neg_mul_sq hb_pos).const_mul _
    have h_enorm : (fun x : ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * x ^ 2))) =
        fun x : ℝ => ‖(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * x ^ 2)‖ₑ :=
      funext fun x => (Real.eNorm_of_nonneg (by positivity)).symm
    rw [h_enorm]
    exact h_int.hasFiniteIntegral
  have h_pi_lint : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ k : Fin (2 ^ m), Z ω k ^ 2)) ∂P =
      C_t ^ (2 ^ m) := by
    have h_prod_eq : (fun ω => ENNReal.ofReal (Real.exp (t * ∑ k : Fin (2 ^ m), Z ω k ^ 2))) =
        fun ω => ∏ k : Fin (2 ^ m), ENNReal.ofReal (Real.exp (t * Z ω k ^ 2)) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum]
      exact ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le)
    rw [h_prod_eq]
    have h_f_meas : Measurable (fun z : Fin (2 ^ m) → ℝ =>
        ∏ k : Fin (2 ^ m), ENNReal.ofReal (Real.exp (t * z k ^ 2))) :=
      Finset.measurable_prod _ fun k _ =>
        (by fun_prop : Continuous fun x : ℝ => Real.exp (t * x ^ 2)).measurable.ennreal_ofReal.comp
          (measurable_pi_apply k)
    have h_map : ∫⁻ ω, ∏ k : Fin (2 ^ m), ENNReal.ofReal (Real.exp (t * Z ω k ^ 2)) ∂P =
        ∫⁻ z : Fin (2 ^ m) → ℝ, ∏ k : Fin (2 ^ m), ENNReal.ofReal (Real.exp (t * z k ^ 2))
          ∂(Measure.pi fun _ : Fin (2 ^ m) => gaussianReal 0 1) := by
      change ∫⁻ ω, (fun z : Fin (2 ^ m) → ℝ =>
          ∏ k : Fin (2 ^ m), ENNReal.ofReal (Real.exp (t * z k ^ 2))) (Z ω) ∂P =
        ∫⁻ z : Fin (2 ^ m) → ℝ, ∏ k : Fin (2 ^ m), ENNReal.ofReal (Real.exp (t * z k ^ 2))
          ∂(Measure.pi fun _ : Fin (2 ^ m) => gaussianReal 0 1)
      rw [← lintegral_map' h_f_meas.aemeasurable hZ.aemeasurable, hZ.map_eq]
    rw [h_map, ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun k (z : Fin (2 ^ m) → ℝ) => ENNReal.ofReal (Real.exp (t * z k ^ 2)))
      (ProbabilityTheory.iIndepFun_pi
        (X := fun (_ : Fin (2 ^ m)) (x : ℝ) => ENNReal.ofReal (Real.exp (t * x ^ 2)))
        (fun _ => (by fun_prop : Continuous fun x : ℝ => Real.exp (t * x ^ 2)).measurable.ennreal_ofReal.aemeasurable))
      (fun k => (by fun_prop : Continuous fun x : ℝ => Real.exp (t * x ^ 2)).measurable.ennreal_ofReal.comp
        (measurable_pi_apply k))]
    have h_fac : ∀ k : Fin (2 ^ m),
        ∫⁻ z : Fin (2 ^ m) → ℝ, ENNReal.ofReal (Real.exp (t * z k ^ 2))
          ∂(Measure.pi fun _ : Fin (2 ^ m) => gaussianReal 0 1) = C_t := by
      intro k
      have h_mp := measurePreserving_eval (fun _ : Fin (2 ^ m) => gaussianReal 0 1) k
      have h_meas_f : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (t * x ^ 2)) :=
        (by fun_prop : Continuous fun x : ℝ => Real.exp (t * x ^ 2)).measurable.ennreal_ofReal
      change ∫⁻ z : Fin (2 ^ m) → ℝ, (fun x : ℝ => ENNReal.ofReal (Real.exp (t * x ^ 2))) (Function.eval k z)
          ∂(Measure.pi fun _ : Fin (2 ^ m) => gaussianReal 0 1) = C_t
      rw [← lintegral_map h_meas_f (measurable_pi_apply k), h_mp.map_eq]
    simp_rw [h_fac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hC_t_pow_ne_top : C_t ^ (2 ^ m) ≠ ⊤ := (ENNReal.pow_lt_top hC_t_lt_top).ne
  let C_m : ℝ := (C_t ^ (2 ^ m)).toReal
  have hC_m_nonneg : 0 ≤ C_m := ENNReal.toReal_nonneg
  have h_ev_small : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      C_m * Real.exp (-((α + α') / 2) / ε) + Real.exp (-(α' + 1) / ε) ≤ Real.exp (-α / ε) := by
    have h_t1 : Tendsto (fun ε : ℝ => C_m * Real.exp (-((α' - α) / 2) / ε)) (𝓝[>] 0) (𝓝 0) := by
      have h_pos_num : 0 < (α' - α) / 2 := by linarith
      have h_inv : Tendsto (fun ε : ℝ => -((α' - α) / 2) / ε) (𝓝[>] 0) atBot := by
        have h_lim := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop h_pos_num)
        refine h_lim.congr' (Eventually.of_forall fun ε => ?_)
        dsimp [Function.comp_def]
        ring
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h_inv)
    have h_t2 : Tendsto (fun ε : ℝ => Real.exp (-(α' + 1 - α) / ε)) (𝓝[>] 0) (𝓝 0) := by
      have h_pos_num : 0 < α' + 1 - α := by linarith
      have h_inv : Tendsto (fun ε : ℝ => -(α' + 1 - α) / ε) (𝓝[>] 0) atBot := by
        have h_lim := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop h_pos_num)
        refine h_lim.congr' (Eventually.of_forall fun ε => ?_)
        dsimp [Function.comp_def]
        ring
      exact Real.tendsto_exp_atBot.comp h_inv
    have h_sum_t : Tendsto (fun ε : ℝ =>
        C_m * Real.exp (-((α' - α) / 2) / ε) + Real.exp (-(α' + 1 - α) / ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using h_t1.add h_t2
    have h_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        C_m * Real.exp (-((α' - α) / 2) / ε) + Real.exp (-(α' + 1 - α) / ε) ≤ 1 :=
      (h_sum_t.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => h.le
    filter_upwards [self_mem_nhdsWithin, h_ev] with ε (hε : 0 < ε) hε_le
    calc C_m * Real.exp (-((α + α') / 2) / ε) + Real.exp (-(α' + 1) / ε)
        = (C_m * Real.exp (-((α' - α) / 2) / ε) + Real.exp (-(α' + 1 - α) / ε)) *
            Real.exp (-α / ε) := by
          rw [add_mul, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2 <;> congr 1 <;> ring
      _ ≤ 1 * Real.exp (-α / ε) := mul_le_mul_of_nonneg_right hε_le (Real.exp_pos _).le
      _ = Real.exp (-α / ε) := one_mul _
  filter_upwards [self_mem_nhdsWithin, h_approx, h_ev_small] with
    ε (hε : 0 < ε) h_app h_small
  have h_sub_events : {ω | Real.sqrt ε • B ω ∈ F} ⊆
      {ω | δ / 2 ≤ dist (piecewiseLinear m (Real.sqrt ε • B ω)) (Real.sqrt ε • B ω)} ∪
      {ω | 2 * α' / ε < ∑ k : Fin (2 ^ m), Z ω k ^ 2} := by
    intro ω hωF
    by_cases h_close : dist (piecewiseLinear m (Real.sqrt ε • B ω)) (Real.sqrt ε • B ω) < δ / 2
    · right
      have h_not_K : piecewiseLinear m (Real.sqrt ε • B ω) ∉ K := by
        intro hK
        have h_dist := h_gap_dist _ hK _ hωF
        linarith
      have h_energy_gt : ENNReal.ofReal α' < cameronMartinEnergy (piecewiseLinear m (Real.sqrt ε • B ω)) :=
        lt_of_not_ge h_not_K
      have h_smul0 : (Real.sqrt ε • B ω) ⟨0, by norm_num⟩ = 0 := by
        rw [smul_apply, smul_eq_mul, hB.start_zero ω, mul_zero]
      have h_pl_le := piecewiseLinear_energy_le m h_smul0
      have h_sum_gt : α' < energySum (Real.sqrt ε • B ω) Q := by
        have h_ofReal_lt : ENNReal.ofReal α' < ENNReal.ofReal (energySum (Real.sqrt ε • B ω) Q) :=
          h_energy_gt.trans_le h_pl_le
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα'_pos.le |>.mp h_ofReal_lt
      have h_sum_eq : energySum (Real.sqrt ε • B ω) Q =
          (ε / 2) * ∑ k : Fin (2 ^ m), Z ω k ^ 2 := by
        unfold energySum
        dsimp [Q, dyadicPartition]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h_dt : 0 < (dyadicPt m k.succ : ℝ) - (dyadicPt m k.castSucc : ℝ) :=
          sub_pos.mpr ((dyadicPartition m).strictMono Fin.castSucc_lt_succ)
        dsimp [Z, Q, dyadicPartition]
        simp only [smul_apply, smul_eq_mul]
        rw [← mul_sub, mul_pow, Real.sq_sqrt hε.le, div_pow, Real.sq_sqrt h_dt.le]
        field_simp [h_dt.ne']
      rw [h_sum_eq] at h_sum_gt
      exact (div_lt_iff₀ hε).mpr (by linarith)
    · left
      exact not_lt.mp h_close
  have h_chi_bound : P.real {ω | 2 * α' / ε < ∑ k : Fin (2 ^ m), Z ω k ^ 2} ≤
      C_m * Real.exp (-((α + α') / 2) / ε) := by
    let thresh : ℝ := Real.exp (t * (2 * α' / ε))
    have h_thresh_pos : 0 < thresh := Real.exp_pos _
    have h_meas_exp : AEMeasurable
        (fun ω => ENNReal.ofReal (Real.exp (t * ∑ k : Fin (2 ^ m), Z ω k ^ 2))) P := by
      refine Measurable.aemeasurable ?_
      refine (by fun_prop : Continuous fun x : ℝ => Real.exp (t * x)).measurable.ennreal_ofReal.comp ?_
      exact Finset.measurable_sum Finset.univ fun k _ =>
        ((measurable_pi_apply k).comp hZ_meas).pow_const 2
    have h_markov := mul_meas_ge_le_lintegral₀ h_meas_exp (ENNReal.ofReal thresh)
    have h_sub_chi : {ω | 2 * α' / ε < ∑ k : Fin (2 ^ m), Z ω k ^ 2} ⊆
        {ω | ENNReal.ofReal thresh ≤ ENNReal.ofReal (Real.exp (t * ∑ k : Fin (2 ^ m), Z ω k ^ 2))} := by
      intro ω hω
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left hω.le ht_pos.le
    have h_enn_le : ENNReal.ofReal thresh *
        P {ω | 2 * α' / ε < ∑ k : Fin (2 ^ m), Z ω k ^ 2} ≤ C_t ^ (2 ^ m) := by
      calc ENNReal.ofReal thresh * P {ω | 2 * α' / ε < ∑ k : Fin (2 ^ m), Z ω k ^ 2}
          ≤ ENNReal.ofReal thresh *
              P {ω | ENNReal.ofReal thresh ≤
                ENNReal.ofReal (Real.exp (t * ∑ k : Fin (2 ^ m), Z ω k ^ 2))} :=
            mul_le_mul_of_nonneg_left (measure_mono h_sub_chi) bot_le
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ k : Fin (2 ^ m), Z ω k ^ 2)) ∂P := h_markov
        _ = C_t ^ (2 ^ m) := h_pi_lint
    have h_toReal := ENNReal.toReal_mono hC_t_pow_ne_top h_enn_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h_thresh_pos.le, ← measureReal_def] at h_toReal
    have h_div := (le_div_iff₀' h_thresh_pos).mpr h_toReal
    refine h_div.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    dsimp [t]
    field_simp [hα'_pos.ne', hε.ne']
    ring
  calc P.real {ω | Real.sqrt ε • B ω ∈ F}
      ≤ P.real {ω | δ / 2 ≤ dist (piecewiseLinear m (Real.sqrt ε • B ω)) (Real.sqrt ε • B ω)} +
        P.real {ω | 2 * α' / ε < ∑ k : Fin (2 ^ m), Z ω k ^ 2} :=
          (measureReal_mono h_sub_events (measure_ne_top P _)).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-(α' + 1) / ε) + C_m * Real.exp (-((α + α') / 2) / ε) :=
          add_le_add h_app h_chi_bound
    _ = C_m * Real.exp (-((α + α') / 2) / ε) + Real.exp (-(α' + 1) / ε) := add_comm _ _
    _ ≤ Real.exp (-α / ε) := h_small

end SchilderTheorem
