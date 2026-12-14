module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Trudinger's Theorem (1D Moser-Trudinger & Exponential Orlicz-Sobolev Embedding)

This file formalizes **Trudinger's theorem** (the critical 1D Sobolev / Moser-Trudinger
exponential integrability and Orlicz-Sobolev embedding theorem):

1. **Conjugate exponent & pointwise Sobolev bound** (`holderConjugate_trudinger`,
   `sobolev_1d_pointwise_bound`, `sobolev_1d_pointwise_bound_unit`):
   for `1 < p` with conjugate exponent `q = p / (p - 1)`, if `u : ℝ → ℝ` has `u 0 = 0`,
   derivative `u'` continuous on `[0, 1]`, and `(∫ t in 0..1, |u' t| ^ p) ^ (1 / p) ≤ M`
   (`0 ≤ M`), then for every `x ∈ [0, 1]`:
   `|u x| ≤ M * x ^ (1 - 1 / p)`.
   In particular, when `‖u'‖_{L^p([0, 1])} ≤ 1`, `|u x| ≤ x ^ (1 - 1 / p)`.
2. **Moser-Trudinger exponential integrability** (`moser_trudinger_1d`,
   `moser_trudinger_1d_unit`):
   for any `α > 0` and `0 < M`,
   `∫ x in 0..1, Real.exp (α * (|u x| / M) ^ (p / (p - 1))) ≤ (Real.exp α - 1) / α`
   (and for `M = 1`, `∫ x in 0..1, Real.exp (α * |u x| ^ (p / (p - 1))) ≤ (Real.exp α - 1) / α`).
3. **Orlicz-Sobolev Luxemburg bound** (`trudinger_orlicz_sobolev_embedding`):
   for `Φ(t) = Real.exp (t ^ (p / (p - 1))) - 1`, if `0 < M` and `(∫ t in 0..1, |u' t| ^ p) ^ (1 / p) ≤ M`,
   then `∫ x in 0..1, (Real.exp ((|u x| / M) ^ (p / (p - 1))) - 1) ≤ Real.exp 1 - 2 ≤ 1`.
-/

public section

namespace TrudingerTheorem

open MeasureTheory Filter Topology Set

section PointwiseSobolev

lemma holderConjugate_trudinger {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  field_simp [hp0, hp1]
  ring

/-- **1D Critical Sobolev Pointwise Bound**: if `u : ℝ → ℝ` satisfies `u 0 = 0`,
`HasDerivAt u (u' t) t` on `[0, 1]`, `u'` is continuous on `[0, 1]`, and
`(∫ t in 0..1, |u' t| ^ p) ^ (1 / p) ≤ M` (`0 ≤ M`), then for all `x ∈ [0, 1]`:
`|u x| ≤ M * x ^ (1 - 1 / p)`. -/
theorem sobolev_1d_pointwise_bound {p M : ℝ} (hp : 1 < p) (hM : 0 ≤ M)
    {u u' : ℝ → ℝ} (hu0 : u 0 = 0)
    (hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Icc (0 : ℝ) 1))
    (h_lp : (∫ t in (0 : ℝ)..1, |u' t| ^ p) ^ (1 / p) ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |u x| ≤ M * x ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [hu0, abs_zero]
    exact mul_nonneg hM (Real.rpow_nonneg le_rfl _)
  have hIcc_sub : Set.uIcc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hx.1]
    exact Set.Icc_subset_Icc_right hx.2
  have hu_ftc : u x = ∫ t in (0 : ℝ)..x, u' t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hu_deriv t (hIcc_sub ht))
      ((hu'_cont.mono hIcc_sub).intervalIntegrable)
    rw [hu0, sub_zero] at h
    exact h.symm
  have h_abs_le : |u x| ≤ ∫ t in (0 : ℝ)..x, |u' t| := by
    rw [hu_ftc]
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := u') hx.1
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) x)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have h_int_eq : ∫ t in (0 : ℝ)..x, |u' t| = ∫ t, |u' t| * (1 : ℝ) ∂μ := by
    rw [intervalIntegral.integral_of_le hx.1]
    simp only [mul_one, μ]
  have h_pq : p.HolderConjugate (p / (p - 1)) := holderConjugate_trudinger hp
  have hu'_cont_x : ContinuousOn (fun t => |u' t|) (Set.Icc (0 : ℝ) x) :=
    (hu'_cont.mono (Set.Icc_subset_Icc_right hx.2)).abs
  have h_mem_u' : MemLp (fun t => |u' t|) (ENNReal.ofReal p) μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_cont_x
    have h_meas : AEStronglyMeasurable (fun t => |u' t|) μ := by
      have h_sub_Ioc : Set.Ioc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) x := Set.Ioc_subset_Icc_self
      exact (hu'_cont_x.mono h_sub_Ioc).aestronglyMeasurable measurableSet_Ioc
    refine memLp_of_bounded (a := 0) (b := C)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        ⟨abs_nonneg _, by simpa using hC t (Set.Ioc_subset_Icc_self ht)⟩)
      h_meas _
  have h_mem_one : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (p / (p - 1))) μ :=
    memLp_const 1
  have h_holder : ∫ t, |u' t| * (1 : ℝ) ∂μ ≤
      (∫ t, |u' t| ^ p ∂μ) ^ (1 / p) * (∫ _ : ℝ, (1 : ℝ) ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) := by
    refine integral_mul_le_Lp_mul_Lq_of_nonneg h_pq
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => zero_le_one) h_mem_u' h_mem_one
  have h_lp_x : (∫ t, |u' t| ^ p ∂μ) ^ (1 / p) ≤ M := by
    have h_le_full : ∫ t, |u' t| ^ p ∂μ ≤ ∫ t in (0 : ℝ)..1, |u' t| ^ p := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have h_eq_x : ∫ t, |u' t| ^ p ∂μ = ∫ t in Set.Ioc (0 : ℝ) x, |u' t| ^ p := rfl
      rw [h_eq_x]
      refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall fun _ ht => Set.Ioc_subset_Ioc_right hx.2 ht)
      have h_cont_pow : ContinuousOn (fun t => |u' t| ^ p) (Set.Icc (0 : ℝ) 1) :=
        (hu'_cont.abs).rpow_const fun _ _ => Or.inr hp0.le
      exact (h_cont_pow.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      h_le_full (by positivity)).trans h_lp
  have h_one_q : (∫ _ : ℝ, (1 : ℝ) ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) = x ^ (1 - 1 / p) := by
    have h_int1 : ∫ _ : ℝ, (1 : ℝ) ^ (p / (p - 1)) ∂μ = x := by
      simp only [Real.one_rpow, integral_const, smul_eq_mul, mul_one, μ]
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hx.1]
    have h_exp : 1 / (p / (p - 1)) = 1 - 1 / p := by
      have hp_ne : p ≠ 0 := hp0.ne'
      field_simp [hp_ne]
    rw [h_int1, h_exp]
  calc |u x|
      ≤ ∫ t in (0 : ℝ)..x, |u' t| := h_abs_le
    _ = ∫ t, |u' t| * (1 : ℝ) ∂μ := h_int_eq
    _ ≤ (∫ t, |u' t| ^ p ∂μ) ^ (1 / p) *
          (∫ _ : ℝ, (1 : ℝ) ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) := h_holder
    _ ≤ M * x ^ (1 - 1 / p) := by
        rw [h_one_q]
        exact mul_le_mul_of_nonneg_right h_lp_x (Real.rpow_nonneg hx.1 _)

/-- Unit-norm specialization of `sobolev_1d_pointwise_bound`: if `‖u'‖_{L^p([0, 1])} ≤ 1`, then
`|u x| ≤ x ^ (1 - 1 / p)` for all `x ∈ [0, 1]`. -/
theorem sobolev_1d_pointwise_bound_unit {p : ℝ} (hp : 1 < p)
    {u u' : ℝ → ℝ} (hu0 : u 0 = 0)
    (hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Icc (0 : ℝ) 1))
    (h_lp : (∫ t in (0 : ℝ)..1, |u' t| ^ p) ^ (1 / p) ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |u x| ≤ x ^ (1 - 1 / p) := by
  simpa using sobolev_1d_pointwise_bound hp zero_le_one hu0 hu_deriv hu'_cont h_lp hx

end PointwiseSobolev

section MoserTrudinger

private lemma rpow_conjugate_bound {p M x u_x : ℝ} (hp : 1 < p) (hM : 0 < M)
    (hx0 : 0 ≤ x) (h_pt : |u_x| ≤ M * x ^ (1 - 1 / p)) :
    (|u_x| / M) ^ (p / (p - 1)) ≤ x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq_pos : 0 < p / (p - 1) := div_pos hp0 hp1
  have h_div : |u_x| / M ≤ x ^ (1 - 1 / p) := (div_le_iff₀ hM).mpr (by simpa [mul_comm] using h_pt)
  have h_pow : (|u_x| / M) ^ (p / (p - 1)) ≤ (x ^ (1 - 1 / p)) ^ (p / (p - 1)) :=
    Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hM.le) h_div hq_pos.le
  have h_exp : (1 - 1 / p) * (p / (p - 1)) = 1 := by
    have hp_ne : p ≠ 0 := hp0.ne'
    have hp1_ne : p - 1 ≠ 0 := hp1.ne'
    field_simp [hp_ne, hp1_ne]
  rw [← Real.rpow_mul hx0, h_exp, Real.rpow_one] at h_pow
  exact h_pow

private lemma continuousOn_u_of_hasDerivAt {u u' : ℝ → ℝ}
    (hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' t) t) :
    ContinuousOn u (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  exact (hu_deriv t ht).continuousAt.continuousWithinAt

private lemma integral_exp_mul_eq {α : ℝ} (hα : α ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.exp (α * x) = (Real.exp α - 1) / α := by
  let F : ℝ → ℝ := fun x => Real.exp (α * x) / α
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (α * x)) x := by
    intro x _
    have h_lin : HasDerivAt (fun t : ℝ => α * t) α x := by
      simpa using (hasDerivAt_id x).const_mul α
    have h_exp := (Real.hasDerivAt_exp (α * x)).comp x h_lin
    simpa [F, mul_div_cancel_right₀ _ hα] using h_exp.div_const α
  have h_cont : Continuous (fun x : ℝ => Real.exp (α * x)) := by continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (h_cont.intervalIntegrable 0 1)]
  simp [F, sub_div]

/-- **Trudinger's Theorem / 1D Moser-Trudinger Exponential Integrability Inequality**:
for `1 < p`, `0 < M`, `α > 0`, and `u : ℝ → ℝ` with `u 0 = 0`, continuous derivative `u'` on
`[0, 1]`, and `(∫ t in 0..1, |u' t| ^ p) ^ (1 / p) ≤ M`:
`∫ x in 0..1, Real.exp (α * (|u x| / M) ^ (p / (p - 1))) ≤ (Real.exp α - 1) / α`. -/
theorem moser_trudinger_1d {p M α : ℝ} (hp : 1 < p) (hM : 0 < M) (hα : 0 < α)
    {u u' : ℝ → ℝ} (hu0 : u 0 = 0)
    (hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Icc (0 : ℝ) 1))
    (h_lp : (∫ t in (0 : ℝ)..1, |u' t| ^ p) ^ (1 / p) ≤ M) :
    ∫ x in (0 : ℝ)..1, Real.exp (α * (|u x| / M) ^ (p / (p - 1))) ≤ (Real.exp α - 1) / α := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq_pos : 0 < p / (p - 1) := div_pos hp0 hp1
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1) := continuousOn_u_of_hasDerivAt hu_deriv
  have h_lhs_cont : ContinuousOn (fun x => Real.exp (α * (|u x| / M) ^ (p / (p - 1))))
      (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.rexp (continuousOn_const.mul ?_)
    refine (hu_cont.abs.div_const M).rpow_const fun _ _ => Or.inr hq_pos.le
  have h_rhs_cont : Continuous (fun x : ℝ => Real.exp (α * x)) := by continuity
  have h_mono :
      ∫ x in (0 : ℝ)..1, Real.exp (α * (|u x| / M) ^ (p / (p - 1))) ≤
        ∫ x in (0 : ℝ)..1, Real.exp (α * x) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((h_lhs_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
      (h_rhs_cont.intervalIntegrable 0 1) fun x hx => ?_
    rw [Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    exact rpow_conjugate_bound hp hM hx.1
      (sobolev_1d_pointwise_bound hp hM.le hu0 hu_deriv hu'_cont h_lp hx)
  exact h_mono.trans_eq (integral_exp_mul_eq hα.ne')

/-- Unit-norm specialization of `moser_trudinger_1d`: for `‖u'‖_{L^p([0, 1])} ≤ 1` and `α > 0`,
`∫ x in 0..1, Real.exp (α * |u x| ^ (p / (p - 1))) ≤ (Real.exp α - 1) / α`. -/
theorem moser_trudinger_1d_unit {p α : ℝ} (hp : 1 < p) (hα : 0 < α)
    {u u' : ℝ → ℝ} (hu0 : u 0 = 0)
    (hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Icc (0 : ℝ) 1))
    (h_lp : (∫ t in (0 : ℝ)..1, |u' t| ^ p) ^ (1 / p) ≤ 1) :
    ∫ x in (0 : ℝ)..1, Real.exp (α * |u x| ^ (p / (p - 1))) ≤ (Real.exp α - 1) / α := by
  simpa using moser_trudinger_1d hp zero_lt_one hα hu0 hu_deriv hu'_cont h_lp

/-- **Trudinger's Exponential Orlicz-Sobolev Embedding**: for the Young function
`Φ(t) = Real.exp (t ^ (p / (p - 1))) - 1`, if `1 < p`, `0 < M`, `u 0 = 0`, and
`(∫ t in 0..1, |u' t| ^ p) ^ (1 / p) ≤ M`, then the modular satisfies
`∫ x in 0..1, (Real.exp ((|u x| / M) ^ (p / (p - 1))) - 1) ≤ Real.exp 1 - 2` and hence `≤ 1`. -/
theorem trudinger_orlicz_sobolev_embedding {p M : ℝ} (hp : 1 < p) (hM : 0 < M)
    {u u' : ℝ → ℝ} (hu0 : u 0 = 0)
    (hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Icc (0 : ℝ) 1))
    (h_lp : (∫ t in (0 : ℝ)..1, |u' t| ^ p) ^ (1 / p) ≤ M) :
    ∫ x in (0 : ℝ)..1, (Real.exp ((|u x| / M) ^ (p / (p - 1))) - 1) ≤ Real.exp 1 - 2 ∧
      ∫ x in (0 : ℝ)..1, (Real.exp ((|u x| / M) ^ (p / (p - 1))) - 1) ≤ 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq_pos : 0 < p / (p - 1) := div_pos hp0 hp1
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1) := continuousOn_u_of_hasDerivAt hu_deriv
  have h_exp_cont : ContinuousOn (fun x => Real.exp ((|u x| / M) ^ (p / (p - 1))))
      (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.rexp ?_
    refine (hu_cont.abs.div_const M).rpow_const fun _ _ => Or.inr hq_pos.le
  have h_sub_eq :
      ∫ x in (0 : ℝ)..1, (Real.exp ((|u x| / M) ^ (p / (p - 1))) - 1) =
        (∫ x in (0 : ℝ)..1, Real.exp ((|u x| / M) ^ (p / (p - 1)))) - 1 := by
    rw [intervalIntegral.integral_sub
      ((h_exp_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
      intervalIntegrable_const]
    simp
  have h_mt := moser_trudinger_1d hp hM zero_lt_one hu0 hu_deriv hu'_cont h_lp
  simp only [one_mul, div_one] at h_mt
  have h_bd : ∫ x in (0 : ℝ)..1, (Real.exp ((|u x| / M) ^ (p / (p - 1))) - 1) ≤ Real.exp 1 - 2 := by
    rw [h_sub_eq]
    linarith
  have h_exp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  exact ⟨h_bd, by linarith⟩

end MoserTrudinger

end TrudingerTheorem
