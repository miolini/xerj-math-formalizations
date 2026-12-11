module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial value theorem and Final value theorem (Laplace transform)

This file proves the Initial Value Theorem (`Q4272300` in the Xerj Math observatory / Mathlib 1000+
list) and the Final Value Theorem for the one-sided Laplace transform on `ℝ`:

* `InitialValueTheorem.laplace`: the one-sided Laplace transform
  `ℒ f s = ∫ t in Set.Ioi 0, Real.exp (-s * t) * f t`.
* `InitialValueTheorem.initial_value_theorem_tendsto`: if `f : ℝ → ℝ` has a right-hand limit
  `Tendsto f (𝓝[>] 0) (𝓝 L)` and `IntegrableOn (fun t => Real.exp (-s₀ * t) * f t) (Set.Ioi 0)`
  for some `s₀ : ℝ`, then `Tendsto (fun s => s * laplace f s) atTop (𝓝 L)`.
* `InitialValueTheorem.initial_value_theorem`: specialization for `ContinuousWithinAt f (Set.Ioi 0) 0`
  giving `Tendsto (fun s => s * laplace f s) atTop (𝓝 (f 0))`.
* `InitialValueTheorem.initial_value_theorem_of_exp_order`: specialization for measurable `f` of
  exponential order (`∀ t > 0, |f t| ≤ M * Real.exp (c * t)`).
* `InitialValueTheorem.final_value_theorem`: if `f : ℝ → ℝ` is locally integrable on `(0, ∞)`
  (`∀ M > 0, IntegrableOn f (Set.Ioc 0 M)`) and `Tendsto f atTop (𝓝 L)`, then
  `Tendsto (fun s => s * laplace f s) (𝓝[>] 0) (𝓝 L)`.
-/

open Filter Topology MeasureTheory Real

namespace InitialValueTheorem

/-- For `s > 0` and `a : ℝ`, `t ↦ exp (-s * t)` is integrable on `Set.Ioi a` with integral
`s⁻¹ * exp (-s * a)`. -/
private lemma integrableOn_and_integral_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t)) (Set.Ioi a) ∧
      (∫ t in Set.Ioi a, Real.exp (-s * t)) = s⁻¹ * Real.exp (-s * a) := by
  have hderiv : ∀ t ∈ Set.Ioi a,
      HasDerivAt (fun x : ℝ => -s⁻¹ * Real.exp (-s * x)) (Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -s * x) (-s) t := by
      simpa using (hasDerivAt_id t).const_mul (-s)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-s * x)) (Real.exp (-s * t) * (-s)) t :=
      h1.exp
    have h3 := h2.const_mul (-s⁻¹)
    convert h3 using 1
    field_simp [ne_of_gt hs]
  have htend_atTop : Tendsto (fun x : ℝ => -s⁻¹ * Real.exp (-s * x)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ => -s * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs) tendsto_id
    have hexp : Tendsto (fun x : ℝ => Real.exp (-s * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using hexp.const_mul (-s⁻¹)
  have hcont : ContinuousWithinAt (fun x : ℝ => -s⁻¹ * Real.exp (-s * x)) (Set.Ici a) a :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousWithinAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv
    (fun t _ => le_of_lt (Real.exp_pos _)) htend_atTop
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend_atTop
  refine ⟨hint, ?_⟩
  rw [hval]
  ring

/-- For `δ > 0` and `s₀ : ℝ`, `s * exp (-(s - s₀) * δ) → 0` as `s → +∞`. -/
private lemma tendsto_mul_exp_neg_sub_mul_atTop {δ : ℝ} (hδ : 0 < δ) (s₀ : ℝ) :
    Tendsto (fun s : ℝ => s * Real.exp (-(s - s₀) * δ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa using h
  have h2 : Tendsto (fun s : ℝ => (s * δ) * Real.exp (-(s * δ))) atTop (𝓝 0) :=
    h1.comp (Tendsto.atTop_mul_const hδ tendsto_id)
  have h3 : Tendsto (fun s : ℝ => (Real.exp (s₀ * δ) / δ) * ((s * δ) * Real.exp (-(s * δ)))) atTop (𝓝 0) := by
    simpa using h2.const_mul (Real.exp (s₀ * δ) / δ)
  refine h3.congr fun s => ?_
  have hexp : Real.exp (-(s - s₀) * δ) = Real.exp (s₀ * δ) * Real.exp (-(s * δ)) := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [hexp]
  field_simp [ne_of_gt hδ]

end InitialValueTheorem

public section

namespace InitialValueTheorem

/-- The one-sided Laplace transform of `f : ℝ → ℝ` at `s : ℝ`:
`∫ t in Set.Ioi 0, Real.exp (-s * t) * f t`. -/
noncomputable def laplace (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * f t

/-- **Initial value theorem (right-limit form)**: if `f : ℝ → ℝ` satisfies
`Tendsto f (𝓝[>] 0) (𝓝 L)` and `IntegrableOn (fun t => Real.exp (-s₀ * t) * f t) (Set.Ioi 0)` for
some `s₀ : ℝ`, then `Tendsto (fun s => s * laplace f s) atTop (𝓝 L)`. -/
theorem initial_value_theorem_tendsto {f : ℝ → ℝ} {L s₀ : ℝ}
    (hf_lim : Tendsto f (𝓝[>] 0) (𝓝 L))
    (hf_int : IntegrableOn (fun t : ℝ => Real.exp (-s₀ * t) * f t) (Set.Ioi 0)) :
    Tendsto (fun s : ℝ => s * laplace f s) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t - L| < ε / 2 := by
    have h1 := Metric.tendsto_nhds.mp hf_lim (ε / 2) (half_pos hε)
    filter_upwards [h1] with t ht
    rwa [Real.dist_eq] at ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
  obtain ⟨δ, hδ_pos, hδ⟩ := hnear
  have hnear_Ioc : ∀ t ∈ Set.Ioo (0 : ℝ) δ, |f t - L| < ε / 2 := fun t ht => by
    apply hδ
    · rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
    · exact ht.1
  -- Set `C := ∫ t in Ioi 0, |exp (-s₀ * t) * f t|`.
  set C : ℝ := ∫ t in Set.Ioi (0 : ℝ), |Real.exp (-s₀ * t) * f t|
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  have htail1 : Tendsto (fun s : ℝ => s * Real.exp (-(s - s₀) * δ) * C) atTop (𝓝 0) := by
    simpa using (tendsto_mul_exp_neg_sub_mul_atTop hδ_pos s₀).mul_const C
  have htail2 : Tendsto (fun s : ℝ => Real.exp (-s * δ) * |L|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-s * δ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hδ_pos tendsto_neg_atTop_atBot)
    simpa using h1.mul_const |L|
  obtain ⟨S₁, hS₁⟩ := (Metric.tendsto_atTop.mp htail1 (ε / 4) (by positivity))
  obtain ⟨S₂, hS₂⟩ := (Metric.tendsto_atTop.mp htail2 (ε / 4) (by positivity))
  refine ⟨max (max S₁ S₂) (max s₀ 0 + 1), fun s hs => ?_⟩
  have hs_S1 : S₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs_S2 : S₂ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs_gt_s0 : s₀ < s := by
    have h1 : max s₀ 0 + 1 ≤ s := le_trans (le_max_right _ _) hs
    linarith [le_max_left s₀ 0]
  have hs_pos : 0 < s := by
    have h1 : max s₀ 0 + 1 ≤ s := le_trans (le_max_right _ _) hs
    linarith [le_max_right s₀ 0]
  have ⟨hexp_int, hexp_val⟩ := integrableOn_and_integral_exp_neg_mul_Ioi hs_pos 0
  have ⟨hexp_δ_int, hexp_δ_val⟩ := integrableOn_and_integral_exp_neg_mul_Ioi hs_pos δ
  -- `exp (-s * t) * f t` is integrable on `Ioi 0`.
  have hsf_int : IntegrableOn (fun t : ℝ => Real.exp (-s * t) * f t) (Set.Ioi 0) := by
    have hbound : ∀ t ∈ Set.Ioi (0 : ℝ),
        ‖Real.exp (-s * t) * f t‖ ≤ ‖Real.exp (-s₀ * t) * f t‖ := fun t ht => by
      have ht_pos : 0 < t := ht
      have hfactor : Real.exp (-s * t) * f t =
          Real.exp (-(s - s₀) * t) * (Real.exp (-s₀ * t) * f t) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hfactor, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      have hle1 : Real.exp (-(s - s₀) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_le_of_le_one_left (abs_nonneg _) hle1
    have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (-s * t) * f t)
        (volume.restrict (Set.Ioi 0)) := by
      have heq : (fun t : ℝ => Real.exp (-s * t) * f t) =
          fun t => Real.exp (-(s - s₀) * t) * (Real.exp (-s₀ * t) * f t) := by
        ext t; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [heq]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hf_int.aestronglyMeasurable
    exact hf_int.norm.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi hbound)
  have hsub_int : IntegrableOn (fun t : ℝ => Real.exp (-s * t) * (f t - L)) (Set.Ioi 0) := by
    have heq : (fun t : ℝ => Real.exp (-s * t) * (f t - L)) =
        fun t => Real.exp (-s * t) * f t - L * Real.exp (-s * t) := by ext t; ring
    rw [heq]
    exact hsf_int.sub (hexp_int.const_mul L)
  have hdiff : s * laplace f s - L =
      s * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (f t - L) := by
    have hL_eq : L = s * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * L := by
      rw [integral_mul_const, hexp_val]
      simp only [mul_zero, Real.exp_zero, mul_one]
      field_simp [ne_of_gt hs_pos]
    have hrew : (fun t : ℝ => Real.exp (-s * t) * (f t - L)) =
        fun t => Real.exp (-s * t) * f t - Real.exp (-s * t) * L := by ext t; ring
    rw [hrew, integral_sub hsf_int (hexp_int.mul_const L), mul_sub]
    dsimp only [laplace]
    linarith
  -- Split `Set.Ioi 0 = Set.Ioc 0 δ ∪ Set.Ioi δ`.
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (f t - L)) =
      (∫ t in Set.Ioc (0 : ℝ) δ, Real.exp (-s * t) * (f t - L)) +
        ∫ t in Set.Ioi δ, Real.exp (-s * t) * (f t - L) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) δ ∪ Set.Ioi δ :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hδ_pos)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) δ) (Set.Ioi δ) := Set.Ioc_disjoint_Ioi_same
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hsub_int.mono_set (Set.Ioc_subset_Ioi_self))
      (hsub_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hδ_pos)))]
  -- Bound 1: on `Ioc 0 δ` (= `Ioo 0 δ` a.e.), integral is `≤ s⁻¹ * (ε / 2)`.
  have hbound_near : |∫ t in Set.Ioc (0 : ℝ) δ, Real.exp (-s * t) * (f t - L)| ≤
      s⁻¹ * (ε / 2) := by
    rw [integral_Ioc_eq_integral_Ioo]
    have hnorm := norm_integral_le_integral_norm (f := fun t => Real.exp (-s * t) * (f t - L))
      (μ := volume.restrict (Set.Ioo (0 : ℝ) δ))
    rw [Real.norm_eq_abs] at hnorm
    have hle1 : (∫ t in Set.Ioo (0 : ℝ) δ, ‖Real.exp (-s * t) * (f t - L)‖) ≤
        ∫ t in Set.Ioo (0 : ℝ) δ, Real.exp (-s * t) * (ε / 2) := by
      refine setIntegral_mono_on (hsub_int.mono_set Set.Ioo_subset_Ioi_self).norm
        ((hexp_int.mono_set Set.Ioo_subset_Ioi_self).mul_const (ε / 2)) measurableSet_Ioo
        fun t ht => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (le_of_lt (hnear_Ioc t ht)) (le_of_lt (Real.exp_pos _))
    have hle2 : (∫ t in Set.Ioo (0 : ℝ) δ, Real.exp (-s * t) * (ε / 2)) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (ε / 2) := by
      refine setIntegral_mono_set (hexp_int.mul_const (ε / 2))
        (Filter.Eventually.of_forall fun t => by positivity)
        (Filter.Eventually.of_forall Set.Ioo_subset_Ioi_self)
    rw [integral_mul_const, integral_mul_const, hexp_val] at hle2
    simp only [mul_zero, Real.exp_zero, mul_one] at hle2
    rw [integral_mul_const] at hle1
    linarith
  -- Bound 2: on `Ioi δ`, `s * |∫ t in Ioi δ, exp (-s * t) * (f t - L)| < ε / 2`.
  have hbound_far : s * |∫ t in Set.Ioi δ, Real.exp (-s * t) * (f t - L)| < ε / 2 := by
    have hnorm := norm_integral_le_integral_norm (f := fun t => Real.exp (-s * t) * (f t - L))
      (μ := volume.restrict (Set.Ioi δ))
    rw [Real.norm_eq_abs] at hnorm
    have hle1 : (∫ t in Set.Ioi δ, ‖Real.exp (-s * t) * (f t - L)‖) ≤
        ∫ t in Set.Ioi δ, (Real.exp (-(s - s₀) * δ) * |Real.exp (-s₀ * t) * f t| +
          Real.exp (-s * t) * |L|) := by
      have hint_rhs : IntegrableOn
          (fun t => Real.exp (-(s - s₀) * δ) * |Real.exp (-s₀ * t) * f t| +
            Real.exp (-s * t) * |L|) (Set.Ioi δ) :=
        ((hf_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hδ_pos))).abs.const_mul _).add
          (hexp_δ_int.mul_const _)
      refine setIntegral_mono_on
        (hsub_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hδ_pos))).norm
        hint_rhs measurableSet_Ioi fun t ht => ?_
      have ht_gt : δ < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have htri : |f t - L| ≤ |f t| + |L| := abs_sub (f t) L
      have h1 : Real.exp (-s * t) * |f t - L| ≤ Real.exp (-s * t) * |f t| + Real.exp (-s * t) * |L| := by
        have := mul_le_mul_of_nonneg_left htri (le_of_lt (Real.exp_pos (-s * t)))
        linarith
      have h2 : Real.exp (-s * t) * |f t| =
          Real.exp (-(s - s₀) * t) * |Real.exp (-s₀ * t) * f t| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
        congr 2; ring
      have h3 : Real.exp (-(s - s₀) * t) ≤ Real.exp (-(s - s₀) * δ) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (Real.exp (-s₀ * t) * f t))
      linarith
    have hsplit_rhs : (∫ t in Set.Ioi δ, (Real.exp (-(s - s₀) * δ) * |Real.exp (-s₀ * t) * f t| +
          Real.exp (-s * t) * |L|)) ≤ Real.exp (-(s - s₀) * δ) * C + s⁻¹ * Real.exp (-s * δ) * |L| := by
      rw [integral_add ((hf_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hδ_pos))).abs.const_mul _)
          (hexp_δ_int.mul_const _),
        integral_const_mul, integral_mul_const, hexp_δ_val]
      have hC_le : (∫ t in Set.Ioi δ, |Real.exp (-s₀ * t) * f t|) ≤ C :=
        setIntegral_mono_set hf_int.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi (le_of_lt hδ_pos)))
      have h1 := mul_le_mul_of_nonneg_left hC_le (le_of_lt (Real.exp_pos (-(s - s₀) * δ)))
      linarith
    have hmul_s : s * |∫ t in Set.Ioi δ, Real.exp (-s * t) * (f t - L)| ≤
        s * Real.exp (-(s - s₀) * δ) * C + Real.exp (-s * δ) * |L| := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans hnorm (le_trans hle1 hsplit_rhs)) (le_of_lt hs_pos)
      have h2 : s * (Real.exp (-(s - s₀) * δ) * C + s⁻¹ * Real.exp (-s * δ) * |L|) =
          s * Real.exp (-(s - s₀) * δ) * C + Real.exp (-s * δ) * |L| := by
        field_simp [ne_of_gt hs_pos]
      linarith
    have ht1 : s * Real.exp (-(s - s₀) * δ) * C < ε / 4 := by
      have h := hS₁ s hs_S1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have ht2 : Real.exp (-s * δ) * |L| < ε / 4 := by
      have h := hS₂ s hs_S2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    linarith
  rw [Real.dist_eq, hdiff, hsplit, abs_mul, abs_of_pos hs_pos]
  have htri := abs_add_le (∫ t in Set.Ioc (0 : ℝ) δ, Real.exp (-s * t) * (f t - L))
    (∫ t in Set.Ioi δ, Real.exp (-s * t) * (f t - L))
  have hnear_s : s * |∫ t in Set.Ioc (0 : ℝ) δ, Real.exp (-s * t) * (f t - L)| ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbound_near (le_of_lt hs_pos)
    have h2 : s * (s⁻¹ * (ε / 2)) = ε / 2 := by field_simp [ne_of_gt hs_pos]
    linarith
  have hmul_tri := mul_le_mul_of_nonneg_left htri (le_of_lt hs_pos)
  linarith

/-- **Initial value theorem (right-continuous form)**: if `f : ℝ → ℝ` is right-continuous at `0`
(`ContinuousWithinAt f (Set.Ioi 0) 0`) and `IntegrableOn (fun t => Real.exp (-s₀ * t) * f t) (Set.Ioi 0)`
for some `s₀ : ℝ`, then `Tendsto (fun s => s * laplace f s) atTop (𝓝 (f 0))`. -/
theorem initial_value_theorem {f : ℝ → ℝ} {s₀ : ℝ}
    (hf_cont : ContinuousWithinAt f (Set.Ioi 0) 0)
    (hf_int : IntegrableOn (fun t : ℝ => Real.exp (-s₀ * t) * f t) (Set.Ioi 0)) :
    Tendsto (fun s : ℝ => s * laplace f s) atTop (𝓝 (f 0)) :=
  initial_value_theorem_tendsto hf_cont.tendsto hf_int

/-- **Initial value theorem (exponential-order form)**: if `f : ℝ → ℝ` is measurable,
right-continuous at `0`, and of exponential order (`∀ t > 0, |f t| ≤ M * Real.exp (c * t)`), then
`Tendsto (fun s => s * laplace f s) atTop (𝓝 (f 0))`. -/
theorem initial_value_theorem_of_exp_order {f : ℝ → ℝ} {M c : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_cont : ContinuousWithinAt f (Set.Ioi 0) 0)
    (hf_exp : ∀ t : ℝ, 0 < t → |f t| ≤ M * Real.exp (c * t)) :
    Tendsto (fun s : ℝ => s * laplace f s) atTop (𝓝 (f 0)) := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(c + 1) * t) * f t) (Set.Ioi 0) := by
    have ⟨hexp1, _⟩ := integrableOn_and_integral_exp_neg_mul_Ioi zero_lt_one 0
    have hM_int : IntegrableOn (fun t : ℝ => |M| * Real.exp (-1 * t)) (Set.Ioi 0) :=
      hexp1.const_mul |M|
    have hm : AEStronglyMeasurable (fun t : ℝ => Real.exp (-(c + 1) * t) * f t)
        (volume.restrict (Set.Ioi 0)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hf_meas
    refine hM_int.mono' hm (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul_of_nonneg_left (hf_exp t ht) (le_of_lt (Real.exp_pos (-(c + 1) * t)))
    have h2 : Real.exp (-(c + 1) * t) * (M * Real.exp (c * t)) = M * Real.exp (-1 * t) := by
      rw [← mul_assoc, mul_comm (Real.exp (-(c + 1) * t)) M, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have h3 : M * Real.exp (-1 * t) ≤ |M| * Real.exp (-1 * t) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) (le_of_lt (Real.exp_pos _))
    linarith
  exact initial_value_theorem hf_cont hdom

/-- **Final value theorem**: if `f : ℝ → ℝ` is locally integrable on `(0, ∞)`
(`∀ M > 0, IntegrableOn f (Set.Ioc 0 M)`) and `Tendsto f atTop (𝓝 L)`, then
`Tendsto (fun s => s * laplace f s) (𝓝[>] 0) (𝓝 L)`. -/
theorem final_value_theorem {f : ℝ → ℝ} {L : ℝ}
    (hf_loc : ∀ M : ℝ, 0 < M → IntegrableOn f (Set.Ioc 0 M))
    (hf_lim : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun s : ℝ => s * laplace f s) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf_lim (ε / 2) (half_pos hε)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfar : ∀ t : ℝ, M ≤ t → |f t - L| < ε / 2 := fun t ht => by
    have h1 := hM₀ t (le_trans (le_max_left _ _) ht)
    rwa [Real.dist_eq] at h1
  have hlocM : IntegrableOn f (Set.Ioc 0 M) := hf_loc M hM_pos
  have hsub_locM : IntegrableOn (fun t : ℝ => f t - L) (Set.Ioc 0 M) :=
    hlocM.sub (integrableOn_const (by simp))
  set C : ℝ := ∫ t in Set.Ioc (0 : ℝ) M, |f t - L|
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  refine ⟨ε / (2 * (C + 1)), by positivity, fun s hs_pos hs_dist => ?_⟩
  have hs_pos' : 0 < s := hs_pos
  have hs_lt : s < ε / (2 * (C + 1)) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos'] at hs_dist
    exact hs_dist
  have ⟨hexp_int, hexp_val⟩ := integrableOn_and_integral_exp_neg_mul_Ioi hs_pos' 0
  have ⟨hexp_M_int, _⟩ := integrableOn_and_integral_exp_neg_mul_Ioi hs_pos' M
  -- `exp (-s * t) * (f t - L)` is integrable on `Ioi 0`.
  have hsub_far_int : IntegrableOn (fun t : ℝ => Real.exp (-s * t) * (f t - L)) (Set.Ioi M) := by
    have hm : AEStronglyMeasurable (fun t : ℝ => Real.exp (-s * t) * (f t - L))
        (volume.restrict (Set.Ioi M)) := by
      have hm_f : AEStronglyMeasurable f (volume.restrict (Set.Ioi M)) := by
        -- `f` is integrable on every `Ioc 0 (M + n + 1)`, hence a.e. strongly measurable on `Ioi M`.
        have hcover : Set.Ioi M = ⋃ n : ℕ, Set.Ioc M (M + (n : ℝ) + 1) := by
          ext t
          simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
          constructor
          · intro ht
            obtain ⟨n, hn⟩ := exists_nat_gt (t - M)
            exact ⟨n, ht, by linarith⟩
          · rintro ⟨_, ht, _⟩; exact ht
        rw [hcover, aestronglyMeasurable_iUnion_iff]
        intro n
        exact (hf_loc (M + (n : ℝ) + 1) (by positivity)).aestronglyMeasurable.mono_set
          (Set.Ioc_subset_Ioc_left (le_of_lt hM_pos))
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        (hm_f.sub aestronglyMeasurable_const)
    refine (hexp_M_int.mul_const (ε / 2)).mono' hm
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (le_of_lt (hfar t (le_of_lt ht))) (le_of_lt (Real.exp_pos _))
  have hsub_near_int : IntegrableOn (fun t : ℝ => Real.exp (-s * t) * (f t - L)) (Set.Ioc 0 M) := by
    refine hsub_locM.norm.mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hsub_locM.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    have hle1 : Real.exp (-s * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    exact mul_le_of_le_one_left (abs_nonneg _) hle1
  have hsub_int : IntegrableOn (fun t : ℝ => Real.exp (-s * t) * (f t - L)) (Set.Ioi 0) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) M ∪ Set.Ioi M :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hM_pos)).symm
    rw [hunion]
    exact hsub_near_int.union hsub_far_int
  have hsf_int : IntegrableOn (fun t : ℝ => Real.exp (-s * t) * f t) (Set.Ioi 0) := by
    have heq : (fun t : ℝ => Real.exp (-s * t) * f t) =
        fun t => Real.exp (-s * t) * (f t - L) + Real.exp (-s * t) * L := by ext t; ring
    rw [heq]
    exact hsub_int.add (hexp_int.mul_const L)
  have hdiff : s * laplace f s - L =
      s * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (f t - L) := by
    have hL_eq : L = s * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * L := by
      rw [integral_mul_const, hexp_val]
      simp only [mul_zero, Real.exp_zero, mul_one]
      field_simp [ne_of_gt hs_pos']
    have hrew : (fun t : ℝ => Real.exp (-s * t) * (f t - L)) =
        fun t => Real.exp (-s * t) * f t - Real.exp (-s * t) * L := by ext t; ring
    rw [hrew, integral_sub hsf_int (hexp_int.mul_const L), mul_sub]
    dsimp only [laplace]
    linarith
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (f t - L)) =
      (∫ t in Set.Ioc (0 : ℝ) M, Real.exp (-s * t) * (f t - L)) +
        ∫ t in Set.Ioi M, Real.exp (-s * t) * (f t - L) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) M ∪ Set.Ioi M :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hM_pos)).symm
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hsub_near_int hsub_far_int]
  have hbound_near : |∫ t in Set.Ioc (0 : ℝ) M, Real.exp (-s * t) * (f t - L)| ≤ C := by
    have hnorm := norm_integral_le_integral_norm (f := fun t => Real.exp (-s * t) * (f t - L))
      (μ := volume.restrict (Set.Ioc (0 : ℝ) M))
    rw [Real.norm_eq_abs] at hnorm
    have hle : (∫ t in Set.Ioc (0 : ℝ) M, ‖Real.exp (-s * t) * (f t - L)‖) ≤ C := by
      refine setIntegral_mono_on hsub_near_int.norm hsub_locM.abs measurableSet_Ioc fun t ht => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle1 : Real.exp (-s * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      exact mul_le_of_le_one_left (abs_nonneg _) hle1
    linarith
  have hbound_far : |∫ t in Set.Ioi M, Real.exp (-s * t) * (f t - L)| ≤ s⁻¹ * (ε / 2) := by
    have hnorm := norm_integral_le_integral_norm (f := fun t => Real.exp (-s * t) * (f t - L))
      (μ := volume.restrict (Set.Ioi M))
    rw [Real.norm_eq_abs] at hnorm
    have hle1 : (∫ t in Set.Ioi M, ‖Real.exp (-s * t) * (f t - L)‖) ≤
        ∫ t in Set.Ioi M, Real.exp (-s * t) * (ε / 2) := by
      refine setIntegral_mono_on hsub_far_int.norm (hexp_M_int.mul_const (ε / 2))
        measurableSet_Ioi fun t ht => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (le_of_lt (hfar t (le_of_lt ht))) (le_of_lt (Real.exp_pos _))
    have hle2 : (∫ t in Set.Ioi M, Real.exp (-s * t) * (ε / 2)) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (ε / 2) :=
      setIntegral_mono_set (hexp_int.mul_const (ε / 2))
        (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi (le_of_lt hM_pos)))
    rw [integral_mul_const, integral_mul_const, hexp_val] at hle2
    simp only [mul_zero, Real.exp_zero, mul_one] at hle2
    rw [integral_mul_const] at hle1
    linarith
  rw [Real.dist_eq, hdiff, hsplit, abs_mul, abs_of_pos hs_pos']
  have htri := abs_add_le (∫ t in Set.Ioc (0 : ℝ) M, Real.exp (-s * t) * (f t - L))
    (∫ t in Set.Ioi M, Real.exp (-s * t) * (f t - L))
  have hnear_s : s * |∫ t in Set.Ioc (0 : ℝ) M, Real.exp (-s * t) * (f t - L)| < ε / 2 := by
    have h1 : s * |∫ t in Set.Ioc (0 : ℝ) M, Real.exp (-s * t) * (f t - L)| ≤ s * C :=
      mul_le_mul_of_nonneg_left hbound_near (le_of_lt hs_pos')
    have h2 : s * C ≤ s * (C + 1) := by nlinarith
    have h3 : s * (C + 1) < (ε / (2 * (C + 1))) * (C + 1) :=
      mul_lt_mul_of_pos_right hs_lt (by positivity)
    have h4 : (ε / (2 * (C + 1))) * (C + 1) = ε / 2 := by
      have hC1_ne : C + 1 ≠ 0 := by positivity
      field_simp [hC1_ne]
    linarith
  have hfar_s : s * |∫ t in Set.Ioi M, Real.exp (-s * t) * (f t - L)| ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbound_far (le_of_lt hs_pos')
    have h2 : s * (s⁻¹ * (ε / 2)) = ε / 2 := by field_simp [ne_of_gt hs_pos']
    linarith
  have hmul_tri := mul_le_mul_of_nonneg_left htri (le_of_lt hs_pos')
  linarith

end InitialValueTheorem

end
