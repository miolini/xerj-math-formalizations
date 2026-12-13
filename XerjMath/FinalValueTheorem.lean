module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Final Value Theorem and Initial Value Theorem for the Laplace Transform (`Q4272645`)

This file defines the one-sided real Laplace transform `laplace f s` and proves:
1. `FinalValueTheorem.final_value_theorem`: If `e^{-s t} f(t)` is integrable on `(0, ∞)` for
   all `s > 0` and `f(t) → L` as `t → +∞`, then `s * laplace f s → L` as `s → 0⁺`.
2. `FinalValueTheorem.final_value_theorem_deriv`: The derivative form: if `f` is differentiable
   on `(0, ∞)` with `f(t) → f₀` as `t → 0⁺`, `f(t) → L` as `t → +∞`, and `e^{-s t} f(t)`,
   `e^{-s t} f'(t)` are integrable on `(0, ∞)` for `s > 0`, then `laplace f' s + f₀ → L`
   as `s → 0⁺`.
3. `FinalValueTheorem.initial_value_theorem`: If `e^{-s₀ t} f(t)` is integrable on `(0, ∞)` for
   some `s₀ > 0` and `f(t) → L₀` as `t → 0⁺`, then `s * laplace f s → L₀` as `s → +∞`.
-/

public section

namespace FinalValueTheorem

open Filter MeasureTheory Set Topology

/-- The one-sided real Laplace transform of `f : ℝ → ℝ` at `s : ℝ`. -/
noncomputable def laplace (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t

private lemma integrableOn_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t)) (Ioi 0) := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -(s⁻¹) * Real.exp (-s * x)) (Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -s * x) (-s) t := by
      simpa using (hasDerivAt_id t).const_mul (-s)
    have h2 : HasDerivAt (fun x => Real.exp (-s * x)) (Real.exp (-s * t) * (-s)) t :=
      h1.exp
    convert h2.const_mul (-(s⁻¹)) using 1
    field_simp [hs.ne']
  have htend : Tendsto (fun x : ℝ => -(s⁻¹) * Real.exp (-s * x)) atTop (𝓝 0) := by
    have h_exp : Tendsto (fun x : ℝ => Real.exp (-s * x)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
    simpa using h_exp.const_mul (-(s⁻¹))
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ => (Real.exp_pos _).le) htend

private lemma integral_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) = s⁻¹ := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -(s⁻¹) * Real.exp (-s * x)) (Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -s * x) (-s) t := by
      simpa using (hasDerivAt_id t).const_mul (-s)
    convert (h1.exp).const_mul (-(s⁻¹)) using 1
    field_simp [hs.ne']
  have htend : Tendsto (fun x : ℝ => -(s⁻¹) * Real.exp (-s * x)) atTop (𝓝 0) := by
    have h_exp : Tendsto (fun x : ℝ => Real.exp (-s * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
    simpa using h_exp.const_mul (-(s⁻¹))
  have h_eq := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t _ => (Real.exp_pos _).le) htend
  simpa using h_eq

private lemma integrableOn_Ioc_of_integrableOn_exp {f : ℝ → ℝ} {s₀ : ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-s₀ * t) * f t) (Ioi 0)) {T : ℝ} (_hT : 0 < T) :
    IntegrableOn f (Ioc 0 T) := by
  have hf_Ioc : IntegrableOn (fun t => Real.exp (-s₀ * t) * f t) (Ioc 0 T) :=
    hf.mono_set Ioc_subset_Ioi_self
  have h_eq : EqOn (fun t => Real.exp (s₀ * t) * (Real.exp (-s₀ * t) * f t)) f (Ioc 0 T) := by
    intro t _
    dsimp only
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have h_bdd : IntegrableOn (fun t => Real.exp (s₀ * t) * (Real.exp (-s₀ * t) * f t)) (Ioc 0 T) := by
    refine hf_Ioc.bdd_mul (c := max 1 (Real.exp (s₀ * T)))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_or_gt 0 s₀ with hs₀ | hs₀
    · exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hs₀))
        (le_max_right _ _)
    · have : s₀ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs₀.le ht.1.le
      exact le_trans (Real.exp_le_one_iff.mpr this) (le_max_left _ _)
  exact h_bdd.congr_fun h_eq measurableSet_Ioc

private lemma integrableOn_exp_Ioi_of_bounded_tail {f : ℝ → ℝ} {s₀ : ℝ}
    (hf₀ : IntegrableOn (fun t => Real.exp (-s₀ * t) * f t) (Ioi 0))
    {T M : ℝ} (hT : 0 < T) (hM : ∀ t ∈ Ioi T, ‖f t‖ ≤ M)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => Real.exp (-s * t) * f t) (Ioi 0) := by
  have h_union : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
  rw [h_union]
  refine IntegrableOn.union ?_ ?_
  · have hf_Ioc := integrableOn_Ioc_of_integrableOn_exp hf₀ hT
    refine hf_Ioc.bdd_mul (c := 1)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) ht.1.le)
  · have h_exp_Ioi : IntegrableOn (fun t => Real.exp (-s * t)) (Ioi T) :=
      (integrableOn_exp_neg_mul_Ioi hs).mono_set (Ioi_subset_Ioi hT.le)
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi T)) := by
      have h_meas0 := (hf₀.mono_set (Ioi_subset_Ioi hT.le)).aestronglyMeasurable
      have h_eq : (fun t => Real.exp (s₀ * t) * (Real.exp (-s₀ * t) * f t)) = f := by
        ext t; rw [← mul_assoc, ← Real.exp_add]; simp
      rw [← h_eq]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul h_meas0
    exact IntegrableOn.congr_fun
      (h_exp_Ioi.bdd_mul (c := M) hf_meas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hM t ht))
      (fun t _ => by simp [mul_comm]) measurableSet_Ioi

/-- **Final value theorem (`Q4272645`)**: If `e^{-s₀ t} f(t)` is integrable on `(0, ∞)` for
some `s₀ > 0` and `f(t) → L` as `t → +∞`, then `s * laplace f s → L` as `s → 0⁺`. -/
theorem final_value_theorem {f : ℝ → ℝ} {L : ℝ} {s₀ : ℝ}
    (hf_int : IntegrableOn (fun t => Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hf_lim : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun s => s * laplace f s) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hf_lim (ε / 2) (half_pos hε)
  set T := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h_tail : ∀ t ∈ Ioi T, |f t - L| ≤ ε / 2 := by
    intro t ht
    have ht' : T₀ ≤ t := le_trans (le_max_left _ _) ht.le
    exact (hT₀ t ht').le
  have h_tail_bdd : ∀ t ∈ Ioi T, ‖f t‖ ≤ |L| + ε / 2 := by
    intro t ht
    rw [Real.norm_eq_abs]
    have h1 := h_tail t ht
    linarith [abs_sub_abs_le_abs_sub (f t) L]
  have hf_Ioc : IntegrableOn (fun t => f t - L) (Ioc 0 T) :=
    (integrableOn_Ioc_of_integrableOn_exp hf_int hT_pos).sub (integrableOn_const (by simp))
  set C := ∫ t in Ioc 0 T, |f t - L|
  have hC_nonneg : 0 ≤ C := integral_nonneg (fun _ => abs_nonneg _)
  have h_delta : 0 < ε / (2 * (C + 1)) := by positivity
  refine ⟨ε / (2 * (C + 1)), h_delta, fun s hs_mem hs_dist => ?_⟩
  have hs : 0 < s := hs_mem
  have hs_lt : s < ε / (2 * (C + 1)) := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hs] at hs_dist
  have hf_s : IntegrableOn (fun t => Real.exp (-s * t) * f t) (Ioi 0) :=
    integrableOn_exp_Ioi_of_bounded_tail hf_int hT_pos h_tail_bdd hs
  have h_exp_s := integrableOn_exp_neg_mul_Ioi hs
  have h_L_s : IntegrableOn (fun t => Real.exp (-s * t) * L) (Ioi 0) :=
    h_exp_s.mul_const L
  have h_diff_int : IntegrableOn (fun t => Real.exp (-s * t) * (f t - L)) (Ioi 0) := by
    have : (fun t => Real.exp (-s * t) * (f t - L)) =
        (fun t => Real.exp (-s * t) * f t - Real.exp (-s * t) * L) := by
      ext t; ring
    rw [this]
    exact hf_s.sub h_L_s
  have h_rewrite : s * laplace f s - L =
      s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (f t - L) := by
    unfold laplace
    have h_int_L : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * L = L * s⁻¹ := by
      rw [integral_mul_const, integral_exp_neg_mul_Ioi hs, mul_comm]
    have h_sub : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (f t - L) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t) -
          (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * L) := by
      have : (fun t => Real.exp (-s * t) * (f t - L)) =
          (fun t => Real.exp (-s * t) * f t - Real.exp (-s * t) * L) := by ext t; ring
      rw [this, integral_sub hf_s h_L_s]
    rw [h_sub, h_int_L]
    field_simp [hs.ne']
  rw [Real.dist_eq, h_rewrite, abs_mul, abs_of_pos hs]
  have h_split : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (f t - L) =
      (∫ t in Ioc 0 T, Real.exp (-s * t) * (f t - L)) +
        (∫ t in Ioi T, Real.exp (-s * t) * (f t - L)) := by
    have h_disj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := Ioc_disjoint_Ioi_same
    have h_union := setIntegral_union h_disj measurableSet_Ioi
      (h_diff_int.mono_set Ioc_subset_Ioi_self) (h_diff_int.mono_set (Ioi_subset_Ioi hT_pos.le))
    rw [Ioc_union_Ioi_eq_Ioi hT_pos.le] at h_union
    exact h_union
  rw [h_split]
  have h_Ioc_bound : |∫ t in Ioc 0 T, Real.exp (-s * t) * (f t - L)| ≤ C := by
    calc |∫ t in Ioc 0 T, Real.exp (-s * t) * (f t - L)|
        = ‖∫ t in Ioc 0 T, Real.exp (-s * t) * (f t - L)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioc 0 T, ‖Real.exp (-s * t) * (f t - L)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc 0 T, |f t - L| := by
          refine setIntegral_mono_on ?_ hf_Ioc.abs measurableSet_Ioc (fun t ht => ?_)
          · exact (h_diff_int.mono_set Ioc_subset_Ioi_self).norm
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h_le1 : Real.exp (-s * t) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) ht.1.le)
            exact mul_le_of_le_one_left (abs_nonneg _) h_le1
  have h_Ioi_bound : |∫ t in Ioi T, Real.exp (-s * t) * (f t - L)| ≤ (ε / 2) * s⁻¹ := by
    calc |∫ t in Ioi T, Real.exp (-s * t) * (f t - L)|
        = ‖∫ t in Ioi T, Real.exp (-s * t) * (f t - L)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioi T, ‖Real.exp (-s * t) * (f t - L)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, Real.exp (-s * t) * (ε / 2) := by
          refine setIntegral_mono_on ?_ (h_exp_s.mono_set (Ioi_subset_Ioi hT_pos.le) |>.mul_const _)
            measurableSet_Ioi (fun t ht => ?_)
          · exact (h_diff_int.mono_set (Ioi_subset_Ioi hT_pos.le)).norm
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (h_tail t ht) (Real.exp_pos _).le
      _ ≤ ∫ t in Ioi 0, Real.exp (-s * t) * (ε / 2) := by
          refine setIntegral_mono_set (h_exp_s.mul_const _) ?_
            (Eventually.of_forall (fun _ hx => Ioi_subset_Ioi hT_pos.le hx))
          exact Eventually.of_forall (fun t => mul_nonneg (Real.exp_pos _).le (half_pos hε).le)
      _ = (ε / 2) * s⁻¹ := by
          rw [integral_mul_const, integral_exp_neg_mul_Ioi hs, mul_comm]
  have h_tri : |(∫ t in Ioc 0 T, Real.exp (-s * t) * (f t - L)) +
      (∫ t in Ioi T, Real.exp (-s * t) * (f t - L))| ≤ C + (ε / 2) * s⁻¹ :=
    le_trans (abs_add_le _ _) (add_le_add h_Ioc_bound h_Ioi_bound)
  have hs_C : s * C < ε / 2 := by
    have h1 : s * (C + 1) < ε / 2 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))] at hs_lt
      linarith
    linarith [show s * C < s * (C + 1) by nlinarith]
  have hs_tail : s * ((ε / 2) * s⁻¹) = ε / 2 := by field_simp [hs.ne']
  calc s * |(∫ t in Ioc 0 T, Real.exp (-s * t) * (f t - L)) +
        (∫ t in Ioi T, Real.exp (-s * t) * (f t - L))|
      ≤ s * (C + (ε / 2) * s⁻¹) := mul_le_mul_of_nonneg_left h_tri hs.le
    _ = s * C + s * ((ε / 2) * s⁻¹) := by ring
    _ = s * C + ε / 2 := by rw [hs_tail]
    _ < ε / 2 + ε / 2 := add_lt_add_left hs_C _
    _ = ε := add_halves ε

/-- **Final value theorem (derivative form, `Q4272645`)**: If `f` is differentiable on `(0, ∞)`
with derivative `f'`, `f(t) → f₀` as `t → 0⁺`, `f(t) → L` as `t → +∞`, and both `e^{-s₀ t} f(t)`
and `e^{-s t} f'(t)` are integrable on `(0, ∞)`, then `laplace f' s + f₀ → L` as `s → 0⁺`. -/
theorem final_value_theorem_deriv {f f' : ℝ → ℝ} {f₀ L : ℝ} {s₀ : ℝ}
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    (hf_lim : Tendsto f atTop (𝓝 L))
    (hf_int : IntegrableOn (fun t => Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hf'_int : ∀ s > 0, IntegrableOn (fun t => Real.exp (-s * t) * f' t) (Ioi 0)) :
    Tendsto (fun s => laplace f' s + f₀) (𝓝[>] 0) (𝓝 L) := by
  have h_fvt := final_value_theorem hf_int hf_lim
  refine h_fvt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hT_pos : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hf_lim 1 zero_lt_one
  set T := max T₀ 1
  have h_tail_bdd : ∀ t ∈ Ioi T, ‖f t‖ ≤ |L| + 1 := by
    intro t ht
    rw [Real.norm_eq_abs]
    have h1 := (hT₀ t (le_trans (le_max_left _ _) ht.le)).le
    rw [Real.dist_eq] at h1
    linarith [abs_sub_abs_le_abs_sub (f t) L]
  have hf_s : IntegrableOn (fun t => Real.exp (-s * t) * f t) (Ioi 0) :=
    integrableOn_exp_Ioi_of_bounded_tail hf_int (lt_of_lt_of_le hT_pos (le_max_right _ _)) h_tail_bdd hs
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun x => Real.exp (-s * x)) (-s * Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -s * x) (-s) t := by simpa using (hasDerivAt_id t).const_mul (-s)
    convert h1.exp using 1; ring
  have h_zero : Tendsto (fun t => Real.exp (-s * t) * f t) (𝓝[>] 0) (𝓝 f₀) := by
    have h_exp0 : Tendsto (fun t : ℝ => Real.exp (-s * t)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : ContinuousAt (fun t : ℝ => Real.exp (-s * t)) 0 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h_exp0.mul hf_zero
  have h_infty : Tendsto (fun t => Real.exp (-s * t) * f t) atTop (𝓝 0) := by
    have h_exp_inf : Tendsto (fun t : ℝ => Real.exp (-s * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
    simpa using h_exp_inf.mul hf_lim
  have h_ibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hderiv (hf'_int s hs)
    (by
      have : (fun t => (-s * Real.exp (-s * t)) * f t) =
          (fun t => -s * (Real.exp (-s * t) * f t)) := by ext t; ring
      change IntegrableOn (fun t => (-s * Real.exp (-s * t)) * f t) (Ioi 0)
      rw [this]
      exact hf_s.const_mul (-s))
    h_zero h_infty
  have h_neg_s : ∫ t in Ioi (0 : ℝ), (-s * Real.exp (-s * t)) * f t =
      -s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t := by
    have : (fun t => (-s * Real.exp (-s * t)) * f t) =
        (fun t => -s * (Real.exp (-s * t) * f t)) := by ext t; ring
    rw [this, integral_const_mul]
  rw [h_neg_s] at h_ibp
  change laplace f' s = 0 - f₀ - -s * laplace f s at h_ibp
  linarith

/-- **Initial value theorem (`Q4272645`)**: If `e^{-s₀ t} f(t)` is integrable on `(0, ∞)` for
some `s₀ > 0` and `f(t) → L₀` as `t → 0⁺`, then `s * laplace f s → L₀` as `s → +∞`. -/
theorem initial_value_theorem {f : ℝ → ℝ} {L₀ : ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hf_int : IntegrableOn (fun t => Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 L₀)) :
    Tendsto (fun s => s * laplace f s) atTop (𝓝 L₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_zero (ε / 2) (half_pos hε)
  set δ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have h_small : ∀ t ∈ Ioc 0 δ, |f t - L₀| ≤ ε / 2 := by
    intro t ht
    have ht_dist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_le_of_lt ht.2 (half_lt_self hδ₀_pos)
    exact (hδ₀ ht.1 ht_dist).le
  have h_Ioi_int : IntegrableOn (fun t => Real.exp (-s₀ * t) * |f t - L₀|) (Ioi δ) := by
    have h_fL : IntegrableOn (fun t => Real.exp (-s₀ * t) * (f t - L₀)) (Ioi 0) := by
      have : (fun t => Real.exp (-s₀ * t) * (f t - L₀)) =
          (fun t => Real.exp (-s₀ * t) * f t - Real.exp (-s₀ * t) * L₀) := by ext t; ring
      rw [this]
      exact hf_int.sub ((integrableOn_exp_neg_mul_Ioi hs₀).mul_const L₀)
    have h_norm := (h_fL.mono_set (Ioi_subset_Ioi hδ_pos.le)).norm
    refine IntegrableOn.congr_fun h_norm (fun t _ => ?_) measurableSet_Ioi
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  set C := ∫ t in Ioi δ, Real.exp (-s₀ * t) * |f t - L₀|
  have hC_nonneg : 0 ≤ C := integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have h_tend_zero : Tendsto (fun s : ℝ => s * Real.exp (-(s - s₀) * δ) * C) atTop (𝓝 0) := by
    have h_sub : Tendsto (fun s : ℝ => s * Real.exp (-s * δ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := h1.comp (Filter.Tendsto.const_mul_atTop hδ_pos tendsto_id)
      have h3 : (fun s : ℝ => s * Real.exp (-s * δ)) =
          (fun s : ℝ => δ⁻¹ * ((δ * s) * Real.exp (-(δ * s)))) := by
        ext s; field_simp [hδ_pos.ne']
      rw [h3]
      simpa using h2.const_mul δ⁻¹
    have h_eq : (fun s : ℝ => s * Real.exp (-(s - s₀) * δ) * C) =
        (fun s : ℝ => (Real.exp (s₀ * δ) * C) * (s * Real.exp (-s * δ))) := by
      ext s
      rw [show -(s - s₀) * δ = s₀ * δ + (-s * δ) by ring, Real.exp_add]
      ring
    rw [h_eq]
    simpa using h_sub.const_mul (Real.exp (s₀ * δ) * C)
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp h_tend_zero (ε / 2) (half_pos hε)
  refine ⟨max (S₀ + 1) (s₀ + 1), fun s hs => ?_⟩
  have hs_S₀ : S₀ ≤ s := le_trans (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_left _ _)) hs
  have hs_s₀ : s₀ < s := lt_of_lt_of_le (lt_add_one s₀) (le_trans (le_max_right _ _) hs)
  have hs_pos : 0 < s := lt_trans hs₀ hs_s₀
  have hf_s : IntegrableOn (fun t => Real.exp (-s * t) * f t) (Ioi 0) := by
    have h_eq : (fun t => Real.exp (-(s - s₀) * t) * (Real.exp (-s₀ * t) * f t)) =
        (fun t => Real.exp (-s * t) * f t) := by
      ext t; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [← h_eq]
    refine hf_int.bdd_mul (c := 1)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_pos.mpr hs_s₀).le) ht.le)
  have h_exp_s := integrableOn_exp_neg_mul_Ioi hs_pos
  have h_L_s := h_exp_s.mul_const L₀
  have h_diff_int : IntegrableOn (fun t => Real.exp (-s * t) * (f t - L₀)) (Ioi 0) := by
    have : (fun t => Real.exp (-s * t) * (f t - L₀)) =
        (fun t => Real.exp (-s * t) * f t - Real.exp (-s * t) * L₀) := by ext t; ring
    rw [this]; exact hf_s.sub h_L_s
  have h_rewrite : s * laplace f s - L₀ =
      s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (f t - L₀) := by
    unfold laplace
    have h_int_L : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * L₀ = L₀ * s⁻¹ := by
      rw [integral_mul_const, integral_exp_neg_mul_Ioi hs_pos, mul_comm]
    have h_sub : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (f t - L₀) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t) -
          (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * L₀) := by
      have : (fun t => Real.exp (-s * t) * (f t - L₀)) =
          (fun t => Real.exp (-s * t) * f t - Real.exp (-s * t) * L₀) := by ext t; ring
      rw [this, integral_sub hf_s h_L_s]
    rw [h_sub, h_int_L]
    field_simp [hs_pos.ne']
  rw [Real.dist_eq, h_rewrite, abs_mul, abs_of_pos hs_pos]
  have h_split : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (f t - L₀) =
      (∫ t in Ioc 0 δ, Real.exp (-s * t) * (f t - L₀)) +
        (∫ t in Ioi δ, Real.exp (-s * t) * (f t - L₀)) := by
    have h_union := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h_diff_int.mono_set Ioc_subset_Ioi_self) (h_diff_int.mono_set (Ioi_subset_Ioi hδ_pos.le))
    rw [Ioc_union_Ioi_eq_Ioi hδ_pos.le] at h_union
    exact h_union
  rw [h_split]
  have h_Ioc_bound : |∫ t in Ioc 0 δ, Real.exp (-s * t) * (f t - L₀)| ≤ (ε / 2) * s⁻¹ := by
    calc |∫ t in Ioc 0 δ, Real.exp (-s * t) * (f t - L₀)|
        = ‖∫ t in Ioc 0 δ, Real.exp (-s * t) * (f t - L₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioc 0 δ, ‖Real.exp (-s * t) * (f t - L₀)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc 0 δ, Real.exp (-s * t) * (ε / 2) := by
          refine setIntegral_mono_on ?_ (h_exp_s.mono_set Ioc_subset_Ioi_self |>.mul_const _)
            measurableSet_Ioc (fun t ht => ?_)
          · exact (h_diff_int.mono_set Ioc_subset_Ioi_self).norm
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (h_small t ht) (Real.exp_pos _).le
      _ ≤ ∫ t in Ioi 0, Real.exp (-s * t) * (ε / 2) := by
          refine setIntegral_mono_set (h_exp_s.mul_const _) ?_
            (Eventually.of_forall (fun _ hx => Ioc_subset_Ioi_self hx))
          exact Eventually.of_forall (fun t => mul_nonneg (Real.exp_pos _).le (half_pos hε).le)
      _ = (ε / 2) * s⁻¹ := by
          rw [integral_mul_const, integral_exp_neg_mul_Ioi hs_pos, mul_comm]
  have h_Ioi_bound : |∫ t in Ioi δ, Real.exp (-s * t) * (f t - L₀)| ≤
      Real.exp (-(s - s₀) * δ) * C := by
    calc |∫ t in Ioi δ, Real.exp (-s * t) * (f t - L₀)|
        = ‖∫ t in Ioi δ, Real.exp (-s * t) * (f t - L₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioi δ, ‖Real.exp (-s * t) * (f t - L₀)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi δ, Real.exp (-(s - s₀) * δ) * (Real.exp (-s₀ * t) * |f t - L₀|) := by
          refine setIntegral_mono_on ?_ (h_Ioi_int.const_mul _) measurableSet_Ioi (fun t ht => ?_)
          · exact (h_diff_int.mono_set (Ioi_subset_Ioi hδ_pos.le)).norm
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h_exp_le : Real.exp (-s * t) ≤ Real.exp (-(s - s₀) * δ) * Real.exp (-s₀ * t) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              nlinarith [ht.out]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h_exp_le (abs_nonneg _)
      _ = Real.exp (-(s - s₀) * δ) * C := integral_const_mul _ _
  have h_tri : |(∫ t in Ioc 0 δ, Real.exp (-s * t) * (f t - L₀)) +
      (∫ t in Ioi δ, Real.exp (-s * t) * (f t - L₀))| ≤
      (ε / 2) * s⁻¹ + Real.exp (-(s - s₀) * δ) * C :=
    le_trans (abs_add_le _ _) (add_le_add h_Ioc_bound h_Ioi_bound)
  have hs_tail_lt : s * Real.exp (-(s - s₀) * δ) * C < ε / 2 := by
    have h1 := hS₀ s hs_S₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  have hs_head : s * ((ε / 2) * s⁻¹) = ε / 2 := by field_simp [hs_pos.ne']
  calc s * |(∫ t in Ioc 0 δ, Real.exp (-s * t) * (f t - L₀)) +
        (∫ t in Ioi δ, Real.exp (-s * t) * (f t - L₀))|
      ≤ s * ((ε / 2) * s⁻¹ + Real.exp (-(s - s₀) * δ) * C) := mul_le_mul_of_nonneg_left h_tri hs_pos.le
    _ = s * ((ε / 2) * s⁻¹) + s * Real.exp (-(s - s₀) * δ) * C := by ring
    _ = ε / 2 + s * Real.exp (-(s - s₀) * δ) * C := by rw [hs_head]
    _ < ε / 2 + ε / 2 := add_lt_add_right hs_tail_lt _
    _ = ε := add_halves ε

end FinalValueTheorem
