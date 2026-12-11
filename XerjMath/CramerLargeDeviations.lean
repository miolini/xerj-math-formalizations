/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Cramér's Theorem (Large Deviations)

This file formalizes **Cramér's large deviations theorem** (Xerj Math `Q55647729`, MSC 60F10)
for i.i.d. real-valued random variables `X : ℕ → Ω → ℝ` with finite moment generating function
`mgf (X 0) P t = ∫ ω, exp (t * X 0 ω) ∂P < ∞` for all `t : ℝ`.

## Main definitions
- `CramerLargeDeviations.rateFunction`: the Legendre–Fenchel transform
  `I(a) = sSup {t * a - cgf X₀ P t | t : ℝ}` of the cumulant generating function `cgf X₀ P t`.
- `CramerLargeDeviations.tiltedMean`, `CramerLargeDeviations.tiltedVar`: mean and variance
  under the exponentially tilted measure `dQ_t = exp(t x - cgf X₀ P t) dP`.

## Main results
- `CramerLargeDeviations.cramer_upper_bound_nonasymp`: non-asymptotic Chernoff upper bound
  `P.real {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n} ≤ exp (-n * rateFunction (X 0) P a)`.
- `CramerLargeDeviations.cramer_upper_bound`: `limsup (1/n) log P(S_n / n ≥ a) ≤ -I(a)`.
- `CramerLargeDeviations.cramer_lower_bound`: `liminf (1/n) log P(S_n / n ≥ a) ≥ -I(a)`.
- `CramerLargeDeviations.cramer_theorem`: exact large-deviations limit
  `Tendsto (fun n => (1 / (n : ℝ)) * log (P.real {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n})) atTop (nhds (-rateFunction (X 0) P a))`.
-/

public section

namespace CramerLargeDeviations

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology BigOperators

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Legendre–Fenchel rate function `I(a) = sup_{t ∈ ℝ} (t * a - Λ(t))` associated with
the cumulant generating function `Λ(t) = cgf X₀ P t`. -/
noncomputable def rateFunction (X₀ : Ω → ℝ) (P : Measure Ω) (a : ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ => t * a - cgf X₀ P t)

/-- The mean of `X₀` under the exponentially tilted measure `dQ_t = exp(t X₀ - Λ(t)) dP`. -/
noncomputable def tiltedMean (X₀ : Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℝ :=
  (∫ ω, X₀ ω * Real.exp (t * X₀ ω) ∂P) / mgf X₀ P t

/-- The variance of `X₀` under the exponentially tilted measure `dQ_t = exp(t X₀ - Λ(t)) dP`. -/
noncomputable def tiltedVar (X₀ : Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℝ :=
  (∫ ω, (X₀ ω - tiltedMean X₀ P t) ^ 2 * Real.exp (t * X₀ ω) ∂P) / mgf X₀ P t

end Definitions

section IntegrabilityHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma mgf_pos [IsProbabilityMeasure P] {X₀ : Ω → ℝ}
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P) (t : ℝ) :
    0 < mgf X₀ P t := by
  unfold mgf
  rw [integral_pos_iff_support_of_nonneg (fun ω => (Real.exp_pos _).le) (h_int t)]
  have hsupp : Function.support (fun ω => Real.exp (t * X₀ ω)) = Set.univ := by
    ext ω; simp [(Real.exp_pos _).ne']
  rw [hsupp]
  simp

private lemma abs_le_exp_add_exp_neg (x : ℝ) : |x| ≤ Real.exp x + Real.exp (-x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
    linarith
  · rw [abs_of_nonpos hx]
    have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    have h2 : 0 < Real.exp x := Real.exp_pos x
    linarith

private lemma sq_le_two_exp_add_exp_neg (x : ℝ) :
    x ^ 2 ≤ 2 * (Real.exp x + Real.exp (-x)) := by
  have h1 : |x| ≤ Real.exp |x| := by
    have := Real.add_one_le_exp |x|
    linarith
  have h2 : x ^ 2 / 2 ≤ Real.exp |x| := by
    have := Real.sum_le_exp_of_nonneg (abs_nonneg x) 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith [sq_abs x, abs_nonneg x]
  have h3 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  linarith

private lemma integrable_id_of_exp {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P) :
    Integrable X₀ P := by
  refine Integrable.mono' ((h_int 1).add (h_int (-1))) hX₀.aestronglyMeasurable ?_
  filter_upwards with ω
  simpa [Real.norm_eq_abs, one_mul, neg_one_mul] using abs_le_exp_add_exp_neg (X₀ ω)

private lemma integrable_mul_exp {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P) (t : ℝ) :
    Integrable (fun ω => X₀ ω * Real.exp (t * X₀ ω)) P := by
  refine Integrable.mono' ((h_int (t + 1)).add (h_int (t - 1))) (by fun_prop) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (abs_le_exp_add_exp_neg (X₀ ω)) (Real.exp_pos (t * X₀ ω)).le
  calc |X₀ ω| * Real.exp (t * X₀ ω)
      ≤ (Real.exp (X₀ ω) + Real.exp (-X₀ ω)) * Real.exp (t * X₀ ω) := h
    _ = Real.exp ((t + 1) * X₀ ω) + Real.exp ((t - 1) * X₀ ω) := by
        rw [add_mul, ← Real.exp_add, ← Real.exp_add]
        ring_nf

private lemma integrable_sq_mul_exp {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P) (t : ℝ) :
    Integrable (fun ω => X₀ ω ^ 2 * Real.exp (t * X₀ ω)) P := by
  refine Integrable.mono' (((h_int (t + 1)).add (h_int (t - 1))).const_mul 2) (by fun_prop) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (sq_le_two_exp_add_exp_neg (X₀ ω)) (Real.exp_pos (t * X₀ ω)).le
  calc X₀ ω ^ 2 * Real.exp (t * X₀ ω)
      ≤ 2 * (Real.exp (X₀ ω) + Real.exp (-X₀ ω)) * Real.exp (t * X₀ ω) := h
    _ = 2 * (Real.exp ((t + 1) * X₀ ω) + Real.exp ((t - 1) * X₀ ω)) := by
        rw [mul_assoc, add_mul, ← Real.exp_add, ← Real.exp_add]
        ring_nf

private lemma integrable_sub_sq_mul_exp [IsFiniteMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P) (m t : ℝ) :
    Integrable (fun ω => (X₀ ω - m) ^ 2 * Real.exp (t * X₀ ω)) P := by
  have heq : (fun ω => (X₀ ω - m) ^ 2 * Real.exp (t * X₀ ω)) =
      fun ω => X₀ ω ^ 2 * Real.exp (t * X₀ ω) +
        ((-2 * m) * (X₀ ω * Real.exp (t * X₀ ω)) + m ^ 2 * Real.exp (t * X₀ ω)) := by
    ext ω; ring
  rw [heq]
  exact (integrable_sq_mul_exp hX₀ h_int t).add
    (((integrable_mul_exp hX₀ h_int t).const_mul _).add ((h_int t).const_mul _))

end IntegrabilityHelpers

section TiltedProperties

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma continuous_mgf {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P) :
    Continuous (mgf X₀ P) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have h_bound : ∀ ω, ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1),
      ‖Real.exp (t * X₀ ω)‖ ≤ Real.exp ((t₀ + 1) * X₀ ω) + Real.exp ((t₀ - 1) * X₀ ω) := by
    intro ω t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 (X₀ ω) with hx | hx
    · have : Real.exp (t * X₀ ω) ≤ Real.exp ((t₀ + 1) * X₀ ω) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hx)
      linarith [Real.exp_pos ((t₀ - 1) * X₀ ω)]
    · have : Real.exp (t * X₀ ω) ≤ Real.exp ((t₀ - 1) * X₀ ω) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ht.1 hx)
      linarith [Real.exp_pos ((t₀ + 1) * X₀ ω)]
  refine continuousAt_of_dominated
    (bound := fun ω => Real.exp ((t₀ + 1) * X₀ ω) + Real.exp ((t₀ - 1) * X₀ ω)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun t => (by fun_prop : Measurable fun ω => Real.exp (t * X₀ ω)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with t ht
    exact Filter.Eventually.of_forall fun ω => h_bound ω t ht
  · exact (h_int (t₀ + 1)).add (h_int (t₀ - 1))
  · exact Filter.Eventually.of_forall fun ω => by fun_prop

omit [IsProbabilityMeasure P] in
private lemma continuous_integral_mul_exp {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P) :
    Continuous (fun t => ∫ ω, X₀ ω * Real.exp (t * X₀ ω) ∂P) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have h_bound : ∀ ω, ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1),
      ‖X₀ ω * Real.exp (t * X₀ ω)‖ ≤
        |X₀ ω| * (Real.exp ((t₀ + 1) * X₀ ω) + Real.exp ((t₀ - 1) * X₀ ω)) := by
    intro ω t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_total 0 (X₀ ω) with hx | hx
    · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hx)
      linarith [Real.exp_pos ((t₀ - 1) * X₀ ω)]
    · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ht.1 hx)
      linarith [Real.exp_pos ((t₀ + 1) * X₀ ω)]
  have h_dom_int : Integrable (fun ω => |X₀ ω| * (Real.exp ((t₀ + 1) * X₀ ω) + Real.exp ((t₀ - 1) * X₀ ω))) P := by
    refine Integrable.mono'
      (((h_int (t₀ + 2)).add (h_int t₀)).add ((h_int t₀).add (h_int (t₀ - 2))))
      (by fun_prop) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    have h := mul_le_mul_of_nonneg_right (abs_le_exp_add_exp_neg (X₀ ω))
      (add_pos (Real.exp_pos ((t₀ + 1) * X₀ ω)) (Real.exp_pos ((t₀ - 1) * X₀ ω))).le
    calc |X₀ ω| * (Real.exp ((t₀ + 1) * X₀ ω) + Real.exp ((t₀ - 1) * X₀ ω))
        ≤ (Real.exp (X₀ ω) + Real.exp (-X₀ ω)) *
            (Real.exp ((t₀ + 1) * X₀ ω) + Real.exp ((t₀ - 1) * X₀ ω)) := h
      _ = (Real.exp ((t₀ + 2) * X₀ ω) + Real.exp (t₀ * X₀ ω)) +
            (Real.exp (t₀ * X₀ ω) + Real.exp ((t₀ - 2) * X₀ ω)) := by
          rw [add_mul, mul_add, mul_add, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add, ← Real.exp_add]
          ring_nf
  refine continuousAt_of_dominated
    (bound := fun ω => |X₀ ω| * (Real.exp ((t₀ + 1) * X₀ ω) + Real.exp ((t₀ - 1) * X₀ ω))) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun t =>
      (by fun_prop : Measurable fun ω => X₀ ω * Real.exp (t * X₀ ω)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with t ht
    exact Filter.Eventually.of_forall fun ω => h_bound ω t ht
  · exact h_dom_int
  · exact Filter.Eventually.of_forall fun ω => by fun_prop

private lemma continuous_tiltedMean {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P) :
    Continuous (tiltedMean X₀ P) :=
  (continuous_integral_mul_exp hX₀ h_int).div (continuous_mgf hX₀ h_int)
    fun t => (mgf_pos h_int t).ne'

@[simp]
private lemma tiltedMean_zero {X₀ : Ω → ℝ} : tiltedMean X₀ P 0 = ∫ ω, X₀ ω ∂P := by
  simp [tiltedMean, mgf]

private lemma tiltedMean_strictMono {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P)
    (h_nonconst : ¬ ∃ c : ℝ, X₀ =ᵐ[P] fun _ => c) :
    StrictMono (tiltedMean X₀ P) := by
  intro t₀ t₁ ht
  set m₀ := tiltedMean X₀ P t₀
  have hM₀ : 0 < mgf X₀ P t₀ := mgf_pos h_int t₀
  have hM₁ : 0 < mgf X₀ P t₁ := mgf_pos h_int t₁
  have h_sub_zero : ∫ ω, (X₀ ω - m₀) * Real.exp (t₀ * X₀ ω) ∂P = 0 := by
    have h1 := integrable_mul_exp hX₀ h_int t₀
    have h2 := (h_int t₀).const_mul m₀
    have : (fun ω => (X₀ ω - m₀) * Real.exp (t₀ * X₀ ω)) =
        fun ω => X₀ ω * Real.exp (t₀ * X₀ ω) - m₀ * Real.exp (t₀ * X₀ ω) := by
      ext ω; ring
    rw [this, integral_sub h1 h2, integral_const_mul]
    have hm₀ : m₀ * mgf X₀ P t₀ = ∫ ω, X₀ ω * Real.exp (t₀ * X₀ ω) ∂P := by
      dsimp [m₀, tiltedMean]
      exact div_mul_cancel₀ _ hM₀.ne'
    change (∫ ω, X₀ ω * Real.exp (t₀ * X₀ ω) ∂P) - m₀ * mgf X₀ P t₀ = 0
    linarith
  have h_num_pos : 0 < ∫ ω, (X₀ ω - m₀) * Real.exp (t₁ * X₀ ω) ∂P := by
    let f : Ω → ℝ := fun ω =>
      (X₀ ω - m₀) * (Real.exp ((t₁ - t₀) * X₀ ω) - Real.exp ((t₁ - t₀) * m₀)) *
        Real.exp (t₀ * X₀ ω)
    have hf_eq : ∀ ω, f ω =
        (X₀ ω - m₀) * Real.exp (t₁ * X₀ ω) -
          Real.exp ((t₁ - t₀) * m₀) * ((X₀ ω - m₀) * Real.exp (t₀ * X₀ ω)) := by
      intro ω
      dsimp [f]
      have hexp : Real.exp ((t₁ - t₀) * X₀ ω) * Real.exp (t₀ * X₀ ω) = Real.exp (t₁ * X₀ ω) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (X₀ ω - m₀) * (Real.exp ((t₁ - t₀) * X₀ ω) - Real.exp ((t₁ - t₀) * m₀)) *
            Real.exp (t₀ * X₀ ω)
          = (X₀ ω - m₀) * (Real.exp ((t₁ - t₀) * X₀ ω) * Real.exp (t₀ * X₀ ω)) -
              Real.exp ((t₁ - t₀) * m₀) * ((X₀ ω - m₀) * Real.exp (t₀ * X₀ ω)) := by ring
        _ = (X₀ ω - m₀) * Real.exp (t₁ * X₀ ω) -
              Real.exp ((t₁ - t₀) * m₀) * ((X₀ ω - m₀) * Real.exp (t₀ * X₀ ω)) := by rw [hexp]
    have hf_int : Integrable f P := by
      have : f = fun ω => (X₀ ω - m₀) * Real.exp (t₁ * X₀ ω) -
          Real.exp ((t₁ - t₀) * m₀) * ((X₀ ω - m₀) * Real.exp (t₀ * X₀ ω)) :=
        funext hf_eq
      rw [this]
      refine Integrable.sub ?_ ?_
      · have h1 : (fun ω => (X₀ ω - m₀) * Real.exp (t₁ * X₀ ω)) =
            fun ω => X₀ ω * Real.exp (t₁ * X₀ ω) - m₀ * Real.exp (t₁ * X₀ ω) := by ext ω; ring
        rw [h1]
        exact (integrable_mul_exp hX₀ h_int t₁).sub ((h_int t₁).const_mul m₀)
      · refine Integrable.const_mul ?_ _
        have h1 : (fun ω => (X₀ ω - m₀) * Real.exp (t₀ * X₀ ω)) =
            fun ω => X₀ ω * Real.exp (t₀ * X₀ ω) - m₀ * Real.exp (t₀ * X₀ ω) := by ext ω; ring
        rw [h1]
        exact (integrable_mul_exp hX₀ h_int t₀).sub ((h_int t₀).const_mul m₀)
    have hf_nonneg : ∀ ω, 0 ≤ f ω := by
      intro ω
      dsimp [f]
      refine mul_nonneg ?_ (Real.exp_pos _).le
      rcases le_total m₀ (X₀ ω) with h | h
      · refine mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ?_)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (sub_pos.mpr ht).le)
      · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr ?_)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (sub_pos.mpr ht).le)
    have hf_pos : 0 < ∫ ω, f ω ∂P := by
      rw [integral_pos_iff_support_of_nonneg hf_nonneg hf_int]
      by_contra hzero
      have hzero_ae : ∀ᵐ ω ∂P, f ω = 0 := by
        rw [ae_iff]
        simpa [Function.support] using hzero
      apply h_nonconst
      refine ⟨m₀, ?_⟩
      filter_upwards [hzero_ae] with ω hω
      by_contra hne
      have hpos_exp : Real.exp (t₀ * X₀ ω) ≠ 0 := (Real.exp_pos _).ne'
      have h1 : X₀ ω - m₀ ≠ 0 := sub_ne_zero.mpr hne
      have h2 : Real.exp ((t₁ - t₀) * X₀ ω) - Real.exp ((t₁ - t₀) * m₀) ≠ 0 := by
        rw [sub_ne_zero]
        exact fun h => hne (mul_left_cancel₀ (sub_pos.mpr ht).ne' (Real.exp_eq_exp.mp h))
      exact mul_ne_zero (mul_ne_zero h1 h2) hpos_exp hω
    have hf_int_eq : ∫ ω, f ω ∂P = ∫ ω, (X₀ ω - m₀) * Real.exp (t₁ * X₀ ω) ∂P := by
      have h_sub_int : Integrable (fun ω => (X₀ ω - m₀) * Real.exp (t₀ * X₀ ω)) P := by
        have h1 : (fun ω => (X₀ ω - m₀) * Real.exp (t₀ * X₀ ω)) =
            fun ω => X₀ ω * Real.exp (t₀ * X₀ ω) - m₀ * Real.exp (t₀ * X₀ ω) := by ext ω; ring
        rw [h1]
        exact (integrable_mul_exp hX₀ h_int t₀).sub ((h_int t₀).const_mul m₀)
      have h_sub_int1 : Integrable (fun ω => (X₀ ω - m₀) * Real.exp (t₁ * X₀ ω)) P := by
        have h1 : (fun ω => (X₀ ω - m₀) * Real.exp (t₁ * X₀ ω)) =
            fun ω => X₀ ω * Real.exp (t₁ * X₀ ω) - m₀ * Real.exp (t₁ * X₀ ω) := by ext ω; ring
        rw [h1]
        exact (integrable_mul_exp hX₀ h_int t₁).sub ((h_int t₁).const_mul m₀)
      have : f = fun ω => (X₀ ω - m₀) * Real.exp (t₁ * X₀ ω) -
          Real.exp ((t₁ - t₀) * m₀) * ((X₀ ω - m₀) * Real.exp (t₀ * X₀ ω)) := funext hf_eq
      rw [this, integral_sub h_sub_int1 (h_sub_int.const_mul _), integral_const_mul,
        h_sub_zero, mul_zero, sub_zero]
    linarith
  have h1 : (fun ω => (X₀ ω - m₀) * Real.exp (t₁ * X₀ ω)) =
      fun ω => X₀ ω * Real.exp (t₁ * X₀ ω) - m₀ * Real.exp (t₁ * X₀ ω) := by ext ω; ring
  rw [h1, integral_sub (integrable_mul_exp hX₀ h_int t₁) ((h_int t₁).const_mul m₀),
    integral_const_mul] at h_num_pos
  change 0 < (∫ ω, X₀ ω * Real.exp (t₁ * X₀ ω) ∂P) - m₀ * mgf X₀ P t₁ at h_num_pos
  rw [tiltedMean, lt_div_iff₀ hM₁]
  linarith

private lemma exists_tiltedMean_eq {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P)
    {a : ℝ} (ha_mean : ∫ ω, X₀ ω ∂P ≤ a) (ha_sup : 0 < P {ω | a < X₀ ω}) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ tiltedMean X₀ P t₀ = a := by
  have h_union : {ω | a < X₀ ω} = ⋃ n : ℕ, {ω | a + 1 / ((n : ℝ) + 1) ≤ X₀ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have h_exists_delta : ∃ δ : ℝ, 0 < δ ∧ 0 < P.real {ω | a + δ ≤ X₀ ω} := by
    by_contra h_all
    push Not at h_all
    have hzero : ∀ n : ℕ, P {ω | a + 1 / ((n : ℝ) + 1) ≤ X₀ ω} = 0 := by
      intro n
      have hn := h_all (1 / ((n : ℝ) + 1)) (by positivity)
      rw [← measureReal_eq_zero_iff (measure_ne_top P _)]
      exact le_antisymm hn measureReal_nonneg
    have h_u := measure_iUnion_null hzero
    rw [← h_union] at h_u
    exact ha_sup.ne' h_u
  obtain ⟨δ, hδ_pos, hp₀_pos⟩ := h_exists_delta
  set p₀ := P.real {ω | a + δ ≤ X₀ ω}
  have hX₀_int : Integrable X₀ P := integrable_id_of_exp hX₀ h_int
  set C := ∫ ω, |X₀ ω - (a + δ / 2)| ∂P
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  have h_large_t : ∃ T : ℝ, 0 < T ∧ a < tiltedMean X₀ P T := by
    have h_tend : Tendsto (fun t : ℝ => p₀ * (δ / 2) * Real.exp (t * (δ / 2)) - C) atTop atTop :=
      ((tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (by positivity : 0 < δ / 2))).const_mul_atTop
        (by positivity : 0 < p₀ * (δ / 2))).atTop_add tendsto_const_nhds
    obtain ⟨T, hT⟩ := (h_tend.eventually (eventually_gt_atTop 0)).exists_forall_of_atTop
    have hT_pos : 0 < max T 1 := by positivity
    set T' := max T 1
    have h_pos_diff : 0 < p₀ * (δ / 2) * Real.exp (T' * (δ / 2)) - C := hT T' (le_max_left _ _)
    refine ⟨T', hT_pos, ?_⟩
    have h_split : ∫ ω, (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) ∂P =
        (∫ ω in {ω | a + δ ≤ X₀ ω}, (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) ∂P) +
        (∫ ω in {ω | a + δ ≤ X₀ ω}ᶜ, (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) ∂P) := by
      have hint : Integrable (fun ω => (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω)) P := by
        have : (fun ω => (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω)) =
            fun ω => X₀ ω * Real.exp (T' * X₀ ω) - (a + δ / 2) * Real.exp (T' * X₀ ω) := by ext ω; ring
        rw [this]
        exact (integrable_mul_exp hX₀ h_int T').sub ((h_int T').const_mul _)
      exact (integral_add_compl (measurableSet_le measurable_const hX₀) hint).symm
    have h_part1 : p₀ * (δ / 2) * Real.exp (T' * (a + δ)) ≤
        ∫ ω in {ω | a + δ ≤ X₀ ω}, (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) ∂P := by
      have h_le : ∀ ω ∈ {ω | a + δ ≤ X₀ ω},
          (δ / 2) * Real.exp (T' * (a + δ)) ≤ (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω
        refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hT_pos.le))
          (Real.exp_pos _).le (by linarith)
        linarith
      calc p₀ * (δ / 2) * Real.exp (T' * (a + δ))
          = ∫ _ in {ω | a + δ ≤ X₀ ω}, (δ / 2) * Real.exp (T' * (a + δ)) ∂P := by
              rw [setIntegral_const, smul_eq_mul]; ring
        _ ≤ ∫ ω in {ω | a + δ ≤ X₀ ω}, (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) ∂P := by
              refine setIntegral_mono_on (integrableOn_const) ?_ (measurableSet_le measurable_const hX₀) h_le
              have : (fun ω => (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω)) =
                  fun ω => X₀ ω * Real.exp (T' * X₀ ω) - (a + δ / 2) * Real.exp (T' * X₀ ω) := by ext ω; ring
              rw [this]
              exact ((integrable_mul_exp hX₀ h_int T').sub ((h_int T').const_mul _)).integrableOn
    have h_part2 : -C * Real.exp (T' * (a + δ / 2)) ≤
        ∫ ω in {ω | a + δ ≤ X₀ ω}ᶜ, (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) ∂P := by
      have h_le : ∀ ω ∈ {ω | a + δ ≤ X₀ ω}ᶜ,
          -|X₀ ω - (a + δ / 2)| * Real.exp (T' * (a + δ / 2)) ≤
            (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) := by
        intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
        rcases le_total (a + δ / 2) (X₀ ω) with h | h
        · have h1 : 0 ≤ (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) :=
            mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos _).le
          have h2 : -|X₀ ω - (a + δ / 2)| * Real.exp (T' * (a + δ / 2)) ≤ 0 := by
            rw [neg_mul]
            exact neg_nonpos.mpr (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          linarith
        · have h1 : -|X₀ ω - (a + δ / 2)| = X₀ ω - (a + δ / 2) := by
            rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
          rw [h1]
          have h2 : Real.exp (T' * X₀ ω) ≤ Real.exp (T' * (a + δ / 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hT_pos.le)
          nlinarith [sub_nonpos.mpr h]
      have h_int_abs : Integrable (fun ω => |X₀ ω - (a + δ / 2)| * Real.exp (T' * (a + δ / 2))) P :=
        ((hX₀_int.sub (integrable_const _)).abs).mul_const _
      have h_le_int : ∫ ω in {ω | a + δ ≤ X₀ ω}ᶜ,
          |X₀ ω - (a + δ / 2)| * Real.exp (T' * (a + δ / 2)) ∂P ≤ C * Real.exp (T' * (a + δ / 2)) := by
        calc ∫ ω in {ω | a + δ ≤ X₀ ω}ᶜ,
              |X₀ ω - (a + δ / 2)| * Real.exp (T' * (a + δ / 2)) ∂P
            ≤ ∫ ω, |X₀ ω - (a + δ / 2)| * Real.exp (T' * (a + δ / 2)) ∂P :=
              setIntegral_le_integral h_int_abs
                (Filter.Eventually.of_forall fun ω => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          _ = C * Real.exp (T' * (a + δ / 2)) := by rw [integral_mul_const]
      calc -C * Real.exp (T' * (a + δ / 2))
          ≤ -(∫ ω in {ω | a + δ ≤ X₀ ω}ᶜ,
              |X₀ ω - (a + δ / 2)| * Real.exp (T' * (a + δ / 2)) ∂P) := by linarith
        _ = ∫ ω in {ω | a + δ ≤ X₀ ω}ᶜ,
              -|X₀ ω - (a + δ / 2)| * Real.exp (T' * (a + δ / 2)) ∂P := by
              rw [← integral_neg]; congr 1; ext ω; ring
        _ ≤ ∫ ω in {ω | a + δ ≤ X₀ ω}ᶜ, (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) ∂P := by
              refine setIntegral_mono_on
                (((hX₀_int.sub (integrable_const _)).abs.neg).mul_const _).integrableOn ?_
                (measurableSet_le measurable_const hX₀).compl h_le
              have : (fun ω => (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω)) =
                  fun ω => X₀ ω * Real.exp (T' * X₀ ω) - (a + δ / 2) * Real.exp (T' * X₀ ω) := by ext ω; ring
              rw [this]
              exact ((integrable_mul_exp hX₀ h_int T').sub ((h_int T').const_mul _)).integrableOn
    have h_comb : 0 < ∫ ω, (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) ∂P := by
      have hexp_eq : Real.exp (T' * (a + δ)) = Real.exp (T' * (δ / 2)) * Real.exp (T' * (a + δ / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h_part1' : p₀ * (δ / 2) * Real.exp (T' * (δ / 2)) * Real.exp (T' * (a + δ / 2)) ≤
          ∫ ω in {ω | a + δ ≤ X₀ ω}, (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω) ∂P := by
        linarith [h_part1, show p₀ * (δ / 2) * Real.exp (T' * (a + δ)) =
          p₀ * (δ / 2) * Real.exp (T' * (δ / 2)) * Real.exp (T' * (a + δ / 2)) by rw [hexp_eq]; ring]
      have h_pos_prod : 0 < (p₀ * (δ / 2) * Real.exp (T' * (δ / 2)) - C) * Real.exp (T' * (a + δ / 2)) :=
        mul_pos h_pos_diff (Real.exp_pos _)
      linarith [h_split, h_part1', h_part2]
    have h1 : (fun ω => (X₀ ω - (a + δ / 2)) * Real.exp (T' * X₀ ω)) =
        fun ω => X₀ ω * Real.exp (T' * X₀ ω) - (a + δ / 2) * Real.exp (T' * X₀ ω) := by ext ω; ring
    rw [h1, integral_sub (integrable_mul_exp hX₀ h_int T') ((h_int T').const_mul _),
      integral_const_mul] at h_comb
    change 0 < (∫ ω, X₀ ω * Real.exp (T' * X₀ ω) ∂P) - (a + δ / 2) * mgf X₀ P T' at h_comb
    have ha_lt : a + δ / 2 < tiltedMean X₀ P T' := by
      rw [tiltedMean, lt_div_iff₀ (mgf_pos h_int T')]
      linarith
    linarith
  obtain ⟨T, hT_pos, hT_gt⟩ := h_large_t
  have ha_mem : a ∈ Set.Icc (tiltedMean X₀ P 0) (tiltedMean X₀ P T) := by
    rw [tiltedMean_zero]
    exact ⟨ha_mean, hT_gt.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
    intermediate_value_Icc hT_pos.le (continuous_tiltedMean hX₀ h_int).continuousOn ha_mem
  exact ⟨t₀, ht₀_mem.1, ht₀_eq⟩

end TiltedProperties

section UpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For `a ≥ E[X₀]` and `t ≤ 0`, `t * a - cgf X₀ P t ≤ 0` by Jensen's inequality. -/
private lemma rateTerm_nonpos_of_nonpos {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P)
    {a : ℝ} (ha : ∫ ω, X₀ ω ∂P ≤ a) {t : ℝ} (ht : t ≤ 0) :
    t * a - cgf X₀ P t ≤ 0 := by
  have hX₀_int := integrable_id_of_exp hX₀ h_int
  have hjensen : Real.exp (∫ ω, t * X₀ ω ∂P) ≤ ∫ ω, Real.exp (t * X₀ ω) ∂P :=
    convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) (hX₀_int.const_mul t) (h_int t)
  rw [integral_const_mul] at hjensen
  have hlog : t * ∫ ω, X₀ ω ∂P ≤ cgf X₀ P t := by
    rw [cgf, ← Real.log_exp (t * ∫ ω, X₀ ω ∂P)]
    exact Real.log_le_log (Real.exp_pos _) hjensen
  have hmul : t * a ≤ t * ∫ ω, X₀ ω ∂P := mul_le_mul_of_nonpos_left ha ht
  linarith

/-- If `P.real {ω | a ≤ X₀ ω} > 0`, then `t * a - cgf X₀ P t` is bounded above on `ℝ`
whenever `a ≥ E[X₀]`. -/
lemma bddAbove_rateFunction_set {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X₀ ω)) P)
    {a : ℝ} (ha : ∫ ω, X₀ ω ∂P ≤ a) (hp : 0 < P.real {ω | a ≤ X₀ ω}) :
    BddAbove (Set.range fun t : ℝ => t * a - cgf X₀ P t) := by
  refine ⟨-Real.log (P.real {ω | a ≤ X₀ ω}), ?_⟩
  rintro _ ⟨t, rfl⟩
  rcases le_or_gt t 0 with ht | ht
  · have h1 := rateTerm_nonpos_of_nonpos hX₀ h_int ha ht
    have h2 : P.real {ω | a ≤ X₀ ω} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
    have h3 : 0 ≤ -Real.log (P.real {ω | a ≤ X₀ ω}) :=
      neg_nonneg.mpr (Real.log_nonpos hp.le h2)
    linarith
  · have h_chernoff : P.real {ω | a ≤ X₀ ω} ≤ Real.exp (-t * a + cgf X₀ P t) :=
      measure_ge_le_exp_cgf a ht.le (h_int t)
    have h_log := Real.log_le_log hp h_chernoff
    rw [Real.log_exp] at h_log
    linarith

/-- The rate function is nonnegative whenever the defining set is bounded above. -/
theorem rateFunction_nonneg {X₀ : Ω → ℝ} {a : ℝ}
    (h_bdd : BddAbove (Set.range fun t : ℝ => t * a - cgf X₀ P t)) :
    0 ≤ rateFunction X₀ P a := by
  have h0 : (0 : ℝ) ∈ Set.range fun t : ℝ => t * a - cgf X₀ P t := by
    refine ⟨0, ?_⟩
    simp [cgf, mgf]
  exact le_csSup h_bdd h0

/-- **Non-asymptotic Cramér upper bound (Chernoff bound)**:
for any i.i.d. sequence `X` with finite MGF and `a ≥ E[X₀]` with `P(X₀ ≥ a) > 0`,
`P(S_n / n ≥ a) ≤ exp (-n * I(a))` for all `n ≥ 1`. -/
theorem cramer_upper_bound_nonasymp {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X 0 ω)) P)
    {a : ℝ} (ha : ∫ ω, X 0 ω ∂P ≤ a) (hp : 0 < P.real {ω | a ≤ X 0 ω})
    {n : ℕ} (hn : 0 < n) :
    P.real {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n} ≤
      Real.exp (-n * rateFunction (X 0) P a) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_eq_set : {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n} =
      {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, X i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, le_div_iff₀ hn_pos]
    ring_nf
  rw [h_eq_set]
  have h_bdd := bddAbove_rateFunction_set (hmeas 0) h_int ha hp
  have h_le_exp : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, X i ω} ≤
        Real.exp (-((n : ℝ) * (t * a - cgf (X 0) P t))) := by
    intro t ht
    have h_int_i : ∀ i ∈ Finset.range n, Integrable (fun ω => Real.exp (t * X i ω)) P := by
      intro i _
      exact ((hident i).symm.comp (measurable_const.mul measurable_id).exp).integrable_snd (h_int t)
    have h_int_sum : Integrable (fun ω => Real.exp (t * ∑ i ∈ Finset.range n, X i ω)) P := by
      simpa [Finset.sum_apply] using hindep.integrable_exp_mul_sum hmeas h_int_i
    have h_chernoff := measure_ge_le_exp_cgf ((n : ℝ) * a) ht h_int_sum
    have h_cgf_sum : cgf (∑ i ∈ Finset.range n, X i) P t = n * cgf (X 0) P t := by
      have h_id_sum : cgf (∑ i ∈ Finset.range n, X i) P t = ∑ i ∈ Finset.range n, cgf (X i) P t := by
        simpa [Finset.sum_apply] using hindep.cgf_sum hmeas h_int_i
      rw [h_id_sum]
      have h_cgf_eq : ∀ i ∈ Finset.range n, cgf (X i) P t = cgf (X 0) P t := by
        intro i _
        have h_aesm : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (P.map (X i)) :=
          (measurable_const.mul measurable_id).exp.aestronglyMeasurable
        have h_aesm0 : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (P.map (X 0)) :=
          (measurable_const.mul measurable_id).exp.aestronglyMeasurable
        rw [cgf, cgf, mgf, mgf, ← integral_map (hmeas i).aemeasurable h_aesm,
          ← integral_map (hmeas 0).aemeasurable h_aesm0, (hident i).map_eq]
      rw [Finset.sum_congr rfl h_cgf_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h_eq_arg : -t * ((n : ℝ) * a) + cgf (∑ i ∈ Finset.range n, X i) P t =
        -((n : ℝ) * (t * a - cgf (X 0) P t)) := by
      rw [h_cgf_sum]; ring
    have h_eq_fn : (fun ω => ∑ i ∈ Finset.range n, X i ω) = ∑ i ∈ Finset.range n, X i := by
      ext ω; simp
    rw [h_eq_fn] at h_chernoff
    rwa [h_eq_arg] at h_chernoff
  by_cases h_zero : P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, X i ω} = 0
  · rw [h_zero]; exact (Real.exp_pos _).le
  have h_pos : 0 < P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, X i ω} :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm h_zero)
  have h_log_le : ∀ t : ℝ,
      t * a - cgf (X 0) P t ≤ -(Real.log (P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, X i ω}) / n) := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · have h1 := rateTerm_nonpos_of_nonpos (hmeas 0) h_int ha ht
      have h2 : P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, X i ω} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
      have h3 : Real.log (P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, X i ω}) ≤ 0 :=
        Real.log_nonpos h_pos.le h2
      have h4 : 0 ≤ -(Real.log (P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, X i ω}) / n) :=
        neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg h3 hn_pos.le)
      linarith
    · have h1 := Real.log_le_log h_pos (h_le_exp t ht.le)
      rw [Real.log_exp] at h1
      rw [le_neg, div_le_iff₀ hn_pos]
      linarith
  have h_sup_le : rateFunction (X 0) P a ≤
      -(Real.log (P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, X i ω}) / n) :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h_log_le t)
  have h_exp_le : Real.log (P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, X i ω}) ≤
      -(n : ℝ) * rateFunction (X 0) P a := by
    rw [le_neg, div_le_iff₀ hn_pos] at h_sup_le
    linarith
  simpa [Real.exp_log h_pos] using Real.exp_le_exp.mpr h_exp_le

end UpperBound

section LowerBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_prod_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (f : ι → ℝ → ℝ) (hf_meas : ∀ i, Measurable (f i))
    (hf_int : ∀ i, Integrable (fun ω => f i (X i ω)) P) (s : Finset ι) :
    Integrable (fun ω => ∏ i ∈ s, f i (X i ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h_eq : (fun ω => ∏ k ∈ insert i s, f k (X k ω)) =
        fun ω => f i (X i ω) * ∏ k ∈ s, f k (X k ω) := by
      ext ω; rw [Finset.prod_insert hi]
    rw [h_eq]
    have hindep_prod : (fun ω => f i (X i ω)) ⟂ᵢ[P] (fun ω => ∏ k ∈ s, f k (X k ω)) := by
      have h1 : (∏ j ∈ s, f j ∘ X j) ⟂ᵢ[P] (f i ∘ X i) :=
        (hindep.comp f hf_meas).indepFun_finsetProd_of_notMem
          (fun k => (hf_meas k).comp (hmeas k)) hi
      have h2 : (fun ω => f i (X i ω)) ⟂ᵢ[P] (fun ω => ∏ k ∈ s, f k (X k ω)) := by
        have heq_f : (fun ω => f i (X i ω)) = f i ∘ X i := rfl
        have heq_p : (fun ω => ∏ k ∈ s, f k (X k ω)) = ∏ j ∈ s, f j ∘ X j := by
          ext ω; simp
        rw [heq_f, heq_p]
        exact h1.symm
      exact h2
    exact hindep_prod.integrable_bilin (hf_int i) ih (ContinuousLinearMap.mul ℝ ℝ)

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h_eq : (fun ω => ∑ k ∈ insert i s, f k ω) = fun ω => f i ω + ∑ k ∈ s, f k ω := by
      ext ω; rw [Finset.sum_insert hi]
    rw [h_eq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma tilted_total_integral {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X 0 ω)) P)
    (t : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (t * (∑ i ∈ Finset.range n, X i ω) - n * cgf (X 0) P t) ∂P = 1 := by
  have hM_pos : 0 < mgf (X 0) P t := mgf_pos h_int t
  have heq : (fun ω => Real.exp (t * (∑ i ∈ Finset.range n, X i ω) - n * cgf (X 0) P t)) =
      fun ω => Real.exp (-((n : ℝ) * cgf (X 0) P t)) *
        Real.exp (t * ∑ i ∈ Finset.range n, X i ω) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul]
  have h_mgf_sum : ∫ ω, Real.exp (t * ∑ i ∈ Finset.range n, X i ω) ∂P = (mgf (X 0) P t) ^ n := by
    have h_int_i : ∀ i ∈ Finset.range n, Integrable (fun ω => Real.exp (t * X i ω)) P := by
      intro i _
      exact ((hident i).symm.comp (measurable_const.mul measurable_id).exp).integrable_snd (h_int t)
    have heq_sum : (fun ω => Real.exp (t * ∑ i ∈ Finset.range n, X i ω)) =
        fun ω => ∏ i ∈ Finset.range n, Real.exp (t * X i ω) := by
      ext ω; rw [Finset.mul_sum, Real.exp_sum]
    rw [heq_sum]
    have h_prod := (hindep.precomp Fin.val_injective).integral_fun_prod_comp
      (f := fun (_ : Fin n) (x : ℝ) => Real.exp (t * x))
      (fun (k : Fin n) => (hmeas k).aemeasurable)
      (fun (k : Fin n) => (measurable_const.mul measurable_id).exp.aestronglyMeasurable)
    have h_fin_prod : (fun ω => ∏ i ∈ Finset.range n, Real.exp (t * X i ω)) =
        fun ω => ∏ k : Fin n, Real.exp (t * X k ω) := by
      ext ω; exact (Fin.prod_univ_eq_prod_range (fun i => Real.exp (t * X i ω)) n).symm
    rw [h_fin_prod, h_prod]
    have h_each : ∀ k : Fin n, ∫ ω, Real.exp (t * X k ω) ∂P = mgf (X 0) P t := by
      intro k
      exact ((hident k).comp (measurable_const.mul measurable_id).exp).integral_eq
    simp [h_each]
  rw [h_mgf_sum, Real.exp_neg, Real.exp_natCast_mul, cgf, Real.exp_log hM_pos,
    inv_mul_cancel₀ (pow_ne_zero n hM_pos.ne')]

private lemma integrable_tilted_sum_sq_W {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X 0 ω)) P)
    (t m : ℝ) (n : ℕ) :
    Integrable (fun ω => (∑ i ∈ Finset.range n, (X i ω - m)) ^ 2 *
      Real.exp (t * (∑ i ∈ Finset.range n, X i ω) - n * cgf (X 0) P t)) P := by
  set Λ := cgf (X 0) P t
  have h_exp_int_i : ∀ i, Integrable (fun ω => Real.exp (t * X i ω)) P := fun i =>
    ((hident i).symm.comp (measurable_const.mul measurable_id).exp).integrable_snd (h_int t)
  have h_sum_eq : (fun ω => (∑ i ∈ Finset.range n, (X i ω - m)) ^ 2 *
        Real.exp (t * (∑ i ∈ Finset.range n, X i ω) - n * Λ)) =
      fun ω => ∑ i : Fin n, ∑ j : Fin n, ((X i ω - m) * (X j ω - m)) *
        ∏ k : Fin n, Real.exp (t * X k ω - Λ) := by
    ext ω
    have hZ : Real.exp (t * (∑ i ∈ Finset.range n, X i ω) - n * Λ) =
        ∏ k ∈ Finset.range n, Real.exp (t * X k ω - Λ) := by
      rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    rw [hZ, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range,
      ← Fin.prod_univ_eq_prod_range]
  rw [h_sum_eq]
  refine integrable_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ => ?_
  let g : Fin n → ℝ → ℝ := fun k x =>
    (if k = i then x - m else 1) * (if k = j then x - m else 1) * Real.exp (t * x - Λ)
  have heq_prod : (fun ω => ((X i ω - m) * (X j ω - m)) *
        ∏ k : Fin n, Real.exp (t * X k ω - Λ)) = fun ω => ∏ k : Fin n, g k (X k ω) := by
    ext ω; dsimp [g]
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [heq_prod]
  refine integrable_prod_of_iIndepFun (X := fun (k : Fin n) => X k)
    (fun k => hmeas k) (hindep.precomp Fin.val_injective)
    g (fun k => by dsimp [g]; fun_prop) (fun k => ?_) Finset.univ
  dsimp [g]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · simp_rw [ite_eq_left hki, ite_eq_left hkj]
    have heq : (fun ω => (X k ω - m) * (X k ω - m) * Real.exp (t * X k ω - Λ)) =
        fun ω => Real.exp (-Λ) * ((X k ω - m) ^ 2 * Real.exp (t * X k ω)) := by
      ext ω; rw [sub_eq_add_neg (t * X ↑k ω) Λ, add_comm (t * X ↑k ω) (-Λ), Real.exp_add]; ring
    rw [heq]
    exact (((hident k).symm.comp (((measurable_id.sub measurable_const).pow_const 2).mul
      (measurable_const.mul measurable_id).exp)).integrable_snd
        (integrable_sub_sq_mul_exp (hmeas 0) h_int m t)).const_mul _
  · simp_rw [ite_eq_left hki, ite_eq_right hkj, mul_one]
    have heq : (fun ω => (X k ω - m) * Real.exp (t * X k ω - Λ)) =
        fun ω => Real.exp (-Λ) * (X k ω * Real.exp (t * X k ω) - m * Real.exp (t * X k ω)) := by
      ext ω; rw [sub_eq_add_neg (t * X ↑k ω) Λ, add_comm (t * X ↑k ω) (-Λ), Real.exp_add]; ring
    rw [heq]
    have h1 : Integrable (fun ω => X k ω * Real.exp (t * X k ω)) P :=
      ((hident k).symm.comp (measurable_id.mul (measurable_const.mul measurable_id).exp)).integrable_snd
        (integrable_mul_exp (hmeas 0) h_int t)
    exact (h1.sub ((h_exp_int_i k).const_mul m)).const_mul _
  · simp_rw [ite_eq_right hki, ite_eq_left hkj, one_mul]
    have heq : (fun ω => (X k ω - m) * Real.exp (t * X k ω - Λ)) =
        fun ω => Real.exp (-Λ) * (X k ω * Real.exp (t * X k ω) - m * Real.exp (t * X k ω)) := by
      ext ω; rw [sub_eq_add_neg (t * X ↑k ω) Λ, add_comm (t * X ↑k ω) (-Λ), Real.exp_add]; ring
    rw [heq]
    have h1 : Integrable (fun ω => X k ω * Real.exp (t * X k ω)) P :=
      ((hident k).symm.comp (measurable_id.mul (measurable_const.mul measurable_id).exp)).integrable_snd
        (integrable_mul_exp (hmeas 0) h_int t)
    exact (h1.sub ((h_exp_int_i k).const_mul m)).const_mul _
  · simp_rw [ite_eq_right hki, ite_eq_right hkj, mul_one, one_mul]
    have heq : (fun ω => Real.exp (t * X k ω - Λ)) =
        fun ω => Real.exp (-Λ) * Real.exp (t * X k ω) := by
      ext ω; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (h_exp_int_i k).const_mul _

/-- Exponential tilting Chebyshev variance identity: for i.i.d. `X`,
`∫ ω, (∑ i ∈ range n, (X i ω - m)) ^ 2 * exp (t * ∑ i ∈ range n, X i ω - n * Λ(t)) ∂P = n * tiltedVar (X 0) P t`. -/
private lemma tilted_sum_sq_integral {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X 0 ω)) P)
    (t : ℝ) (n : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range n, (X i ω - tiltedMean (X 0) P t)) ^ 2 *
        Real.exp (t * (∑ i ∈ Finset.range n, X i ω) - n * cgf (X 0) P t) ∂P =
      n * tiltedVar (X 0) P t := by
  set m := tiltedMean (X 0) P t
  set Λ := cgf (X 0) P t
  set M := mgf (X 0) P t
  have hM_pos : 0 < M := mgf_pos h_int t
  have hΛ_exp : Real.exp Λ = M := Real.exp_log hM_pos
  let Z : ℕ → Ω → ℝ := fun i ω => Real.exp (t * X i ω - Λ)
  let Y : ℕ → Ω → ℝ := fun i ω => X i ω - m
  have h_exp_int_i : ∀ i, Integrable (fun ω => Real.exp (t * X i ω)) P := fun i =>
    ((hident i).symm.comp (measurable_const.mul measurable_id).exp).integrable_snd (h_int t)
  have hZ_eq : ∀ ω, Real.exp (t * (∑ i ∈ Finset.range n, X i ω) - n * Λ) =
      ∏ i ∈ Finset.range n, Z i ω := by
    intro ω
    dsimp [Z]
    rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hZ_int : ∀ i, ∫ ω, Z i ω ∂P = 1 := by
    intro i
    have heq : Z i = fun ω => Real.exp (-Λ) * Real.exp (t * X i ω) := by
      ext ω; dsimp [Z]; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul]
    have h_id : ∫ ω, Real.exp (t * X i ω) ∂P = M :=
      ((hident i).comp (measurable_const.mul measurable_id).exp).integral_eq
    rw [h_id, Real.exp_neg, hΛ_exp, inv_mul_cancel₀ hM_pos.ne']
  have hYZ_int : ∀ i, ∫ ω, Y i ω * Z i ω ∂P = 0 := by
    intro i
    have heq : (fun ω => Y i ω * Z i ω) =
        fun ω => Real.exp (-Λ) * (X i ω * Real.exp (t * X i ω) - m * Real.exp (t * X i ω)) := by
      ext ω; dsimp [Y, Z]
      rw [show t * X i ω - Λ = -Λ + t * X i ω by ring, Real.exp_add]
      ring
    rw [heq, integral_const_mul]
    have h_id_eq1 : ∫ ω, X i ω * Real.exp (t * X i ω) ∂P = ∫ ω, X 0 ω * Real.exp (t * X 0 ω) ∂P :=
      ((hident i).comp (measurable_id.mul (measurable_const.mul measurable_id).exp)).integral_eq
    have h_id_eq2 : ∫ ω, Real.exp (t * X i ω) ∂P = M :=
      ((hident i).comp (measurable_const.mul measurable_id).exp).integral_eq
    have h1 : Integrable (fun ω => X i ω * Real.exp (t * X i ω)) P :=
      ((hident i).symm.comp (measurable_id.mul (measurable_const.mul measurable_id).exp)).integrable_snd
        (integrable_mul_exp (hmeas 0) h_int t)
    have h2 : Integrable (fun ω => m * Real.exp (t * X i ω)) P := (h_exp_int_i i).const_mul m
    rw [integral_sub h1 h2, integral_const_mul, h_id_eq1, h_id_eq2]
    have hm : m * M = ∫ ω, X 0 ω * Real.exp (t * X 0 ω) ∂P := div_mul_cancel₀ _ hM_pos.ne'
    rw [hm, sub_self, mul_zero]
  have hY2Z_int : ∀ i, ∫ ω, Y i ω ^ 2 * Z i ω ∂P = tiltedVar (X 0) P t := by
    intro i
    have heq : (fun ω => Y i ω ^ 2 * Z i ω) =
        fun ω => Real.exp (-Λ) * ((X i ω - m) ^ 2 * Real.exp (t * X i ω)) := by
      ext ω; dsimp [Y, Z]
      rw [show t * X i ω - Λ = -Λ + t * X i ω by ring, Real.exp_add]
      ring
    rw [heq, integral_const_mul]
    have h_id_eq : ∫ ω, (X i ω - m) ^ 2 * Real.exp (t * X i ω) ∂P =
        ∫ ω, (X 0 ω - m) ^ 2 * Real.exp (t * X 0 ω) ∂P :=
      ((hident i).comp (((measurable_id.sub measurable_const).pow_const 2).mul
        (measurable_const.mul measurable_id).exp)).integral_eq
    rw [h_id_eq, Real.exp_neg, hΛ_exp, inv_mul_eq_div]
    rfl
  have hindep_fin : iIndepFun (fun (i : Fin n) => X i) P := hindep.precomp Fin.val_injective
  have h_term_int : ∀ i j : Fin n,
      Integrable (fun ω => (Y i ω * Y j ω) * ∏ k : Fin n, Z k ω) P := by
    intro i j
    let g : Fin n → ℝ → ℝ := fun k x =>
      (if k = i then x - m else 1) * (if k = j then x - m else 1) * Real.exp (t * x - Λ)
    have hg_meas : ∀ k : Fin n, Measurable (g k) := by
      intro k; dsimp [g]; fun_prop
    have hg_int : ∀ k : Fin n, Integrable (fun ω => g k (X k ω)) P := by
      intro k
      dsimp [g]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · simp_rw [ite_eq_left hki, ite_eq_left hkj]
        have heq : (fun ω => (X k ω - m) * (X k ω - m) * Real.exp (t * X k ω - Λ)) =
            fun ω => Real.exp (-Λ) * ((X k ω - m) ^ 2 * Real.exp (t * X k ω)) := by
          ext ω; rw [sub_eq_add_neg (t * X ↑k ω) Λ, add_comm (t * X ↑k ω) (-Λ), Real.exp_add]; ring
        rw [heq]
        exact (((hident k).symm.comp (((measurable_id.sub measurable_const).pow_const 2).mul
          (measurable_const.mul measurable_id).exp)).integrable_snd
            (integrable_sub_sq_mul_exp (hmeas 0) h_int m t)).const_mul _
      · simp_rw [ite_eq_left hki, ite_eq_right hkj, mul_one]
        have heq : (fun ω => (X k ω - m) * Real.exp (t * X k ω - Λ)) =
            fun ω => Real.exp (-Λ) * (X k ω * Real.exp (t * X k ω) - m * Real.exp (t * X k ω)) := by
          ext ω; rw [sub_eq_add_neg (t * X ↑k ω) Λ, add_comm (t * X ↑k ω) (-Λ), Real.exp_add]; ring
        rw [heq]
        have h1 : Integrable (fun ω => X k ω * Real.exp (t * X k ω)) P :=
          ((hident k).symm.comp (measurable_id.mul (measurable_const.mul measurable_id).exp)).integrable_snd
            (integrable_mul_exp (hmeas 0) h_int t)
        exact (h1.sub ((h_exp_int_i k).const_mul m)).const_mul _
      · simp_rw [ite_eq_right hki, ite_eq_left hkj, one_mul]
        have heq : (fun ω => (X k ω - m) * Real.exp (t * X k ω - Λ)) =
            fun ω => Real.exp (-Λ) * (X k ω * Real.exp (t * X k ω) - m * Real.exp (t * X k ω)) := by
          ext ω; rw [sub_eq_add_neg (t * X ↑k ω) Λ, add_comm (t * X ↑k ω) (-Λ), Real.exp_add]; ring
        rw [heq]
        have h1 : Integrable (fun ω => X k ω * Real.exp (t * X k ω)) P :=
          ((hident k).symm.comp (measurable_id.mul (measurable_const.mul measurable_id).exp)).integrable_snd
            (integrable_mul_exp (hmeas 0) h_int t)
        exact (h1.sub ((h_exp_int_i k).const_mul m)).const_mul _
      · simp_rw [ite_eq_right hki, ite_eq_right hkj, mul_one, one_mul]
        have heq : (fun ω => Real.exp (t * X k ω - Λ)) =
            fun ω => Real.exp (-Λ) * Real.exp (t * X k ω) := by
          ext ω; rw [← Real.exp_add]; congr 1; ring
        rw [heq]
        exact (h_exp_int_i k).const_mul _
    have heq_prod : (fun ω => (Y i ω * Y j ω) * ∏ k : Fin n, Z k ω) =
        fun ω => ∏ k : Fin n, g k (X k ω) := by
      ext ω
      dsimp [g, Y, Z]
      simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [heq_prod]
    exact integrable_prod_of_iIndepFun (X := fun (k : Fin n) => X k)
      (fun k => hmeas k) hindep_fin g hg_meas hg_int Finset.univ
  have h_sum_eq : (fun ω => (∑ i ∈ Finset.range n, Y i ω) ^ 2 *
        Real.exp (t * (∑ i ∈ Finset.range n, X i ω) - n * Λ)) =
      fun ω => ∑ i : Fin n, ∑ j : Fin n, (Y i ω * Y j ω) * ∏ k : Fin n, Z k ω := by
    ext ω
    rw [hZ_eq, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range, ← Fin.prod_univ_eq_prod_range]
  rw [h_sum_eq, integral_finsetSum _ fun i _ =>
    integrable_finset_sum' _ fun j _ => h_term_int i j]
  simp_rw [integral_finsetSum _ fun j _ => h_term_int _ j]
  have h_eval : ∀ i j : Fin n,
      ∫ ω, (Y i ω * Y j ω) * ∏ k : Fin n, Z k ω ∂P =
        if i = j then tiltedVar (X 0) P t else 0 := by
    intro i j
    have heq_prod : (fun ω => (Y i ω * Y j ω) * ∏ k : Fin n, Z k ω) =
        fun ω => ∏ k : Fin n, ((if k = i then Y k ω else 1) * (if k = j then Y k ω else 1) * Z k ω) := by
      ext ω
      simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [heq_prod, hindep_fin.integral_fun_prod_comp
      (f := fun k x => (if k = i then x - m else 1) * (if k = j then x - m else 1) * Real.exp (t * x - Λ))
      (fun k => (hmeas k).aemeasurable)
      (fun k => ((by fun_prop : Measurable fun x : ℝ =>
        (if k = i then x - m else 1) * (if k = j then x - m else 1) *
          Real.exp (t * x - Λ))).aestronglyMeasurable)]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have h_prod_eq : ∀ k : Fin n,
          (∫ ω, (if k = i then X k ω - m else 1) * (if k = i then X k ω - m else 1) *
            Real.exp (t * X k ω - Λ) ∂P) = if k = i then tiltedVar (X 0) P t else 1 := by
        intro k
        by_cases hki : k = i
        · subst hki
          have h_sq_eq : (fun ω => (X ↑k ω - m) * (X ↑k ω - m) * Real.exp (t * X ↑k ω - Λ)) =
              fun ω => Y ↑k ω ^ 2 * Z ↑k ω := by
            ext ω; dsimp [Y, Z]; ring
          simp only [↓reduceIte, h_sq_eq, hY2Z_int]
        · simp only [hki, ↓reduceIte, mul_one, one_mul]
          exact hZ_int ↑k
      rw [Finset.prod_congr rfl fun k _ => h_prod_eq k]
      simp
    · simp only [hij, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [↓reduceIte, hij, mul_one]
      exact hYZ_int ↑i
  simp_rw [h_eval]
  simp

/-- **Cramér lower bound**: for i.i.d. `X` with finite MGF and `E[X₀] ≤ a` with `P(a < X₀) > 0`,
eventually `(1 / n) * log P(S_n / n ≥ a) ≥ -I(a) - η` for every `η > 0`. -/
private lemma cramer_lower_bound_pos {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X 0 ω)) P)
    {a : ℝ} (ha_mean : ∫ ω, X 0 ω ∂P ≤ a) (ha_sup : 0 < P {ω | a < X 0 ω}) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        0 < P.real {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n} ∧
        -rateFunction (X 0) P a - η ≤
          (1 / (n : ℝ)) * Real.log (P.real {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n}) := by
  intro η hη
  have h_nonconst : ¬ ∃ c : ℝ, X 0 =ᵐ[P] fun _ => c := by
    rintro ⟨c, hc⟩
    have hc_eq : ∫ ω, X 0 ω ∂P = c := by
      rw [integral_congr_ae hc, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hc_le : c ≤ a := hc_eq ▸ ha_mean
    have hzero : P {ω | a < X 0 ω} = 0 := by
      refine measure_mono_null (fun ω (hω : a < X 0 ω) => ?_) (ae_iff.mp hc)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    exact ha_sup.ne' hzero
  have ha_ge_prob : 0 < P.real {ω | a ≤ X 0 ω} :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le ha_sup (measure_mono fun ω (hω : a < X 0 ω) => hω.le)).ne'
      (measure_ne_top P _)
  have h_bdd := bddAbove_rateFunction_set (hmeas 0) h_int ha_mean ha_ge_prob
  obtain ⟨t₀, ht₀_nonneg, ht₀_mean⟩ := exists_tiltedMean_eq (hmeas 0) h_int ha_mean ha_sup
  have h_cont : ContinuousAt (fun t : ℝ => t * 2 * (tiltedMean (X 0) P t - a)) t₀ :=
    ((continuous_id.mul continuous_const).mul
      ((continuous_tiltedMean (hmeas 0) h_int).sub continuous_const)).continuousAt
  have h_val0 : t₀ * 2 * (tiltedMean (X 0) P t₀ - a) = 0 := by rw [ht₀_mean, sub_self, mul_zero]
  rw [Metric.continuousAt_iff] at h_cont
  obtain ⟨r, hr_pos, hr⟩ := h_cont (η / 2) (by positivity)
  set t₁ := t₀ + min (r / 2) 1
  have ht₀_lt_t₁ : t₀ < t₁ := by dsimp [t₁]; linarith [lt_min (half_pos hr_pos) one_pos]
  have ht₁_nonneg : 0 ≤ t₁ := le_trans ht₀_nonneg ht₀_lt_t₁.le
  have ht₁_dist : dist t₁ t₀ < r := by
    dsimp [t₁]
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (lt_min (half_pos hr_pos) one_pos)]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have h_err_lt : t₁ * 2 * (tiltedMean (X 0) P t₁ - a) < η / 2 := by
    have h1 := hr ht₁_dist
    rw [h_val0, Real.dist_eq, sub_zero] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  set m₁ := tiltedMean (X 0) P t₁
  have ha_lt_m₁ : a < m₁ := by
    rw [← ht₀_mean]
    exact tiltedMean_strictMono (hmeas 0) h_int h_nonconst ht₀_lt_t₁
  set δ := m₁ - a
  have hδ_pos : 0 < δ := sub_pos.mpr ha_lt_m₁
  set σ2 := tiltedVar (X 0) P t₁
  have hσ2_nonneg : 0 ≤ σ2 :=
    div_nonneg (integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (mgf_pos h_int t₁).le
  have h_tend_n : Tendsto (fun n : ℕ => σ2 / ((n : ℝ) * δ ^ 2)) atTop (nhds 0) := by
    have : (fun n : ℕ => σ2 / ((n : ℝ) * δ ^ 2)) =
        fun n : ℕ => (σ2 / δ ^ 2) * (n : ℝ)⁻¹ := by
      ext n; ring_nf
    rw [this]
    simpa using (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h_log_tend : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log (1 / 2 : ℝ)) atTop (nhds 0) := by
    have : (fun n : ℕ => (1 / (n : ℝ)) * Real.log (1 / 2 : ℝ)) =
        fun n : ℕ => (n : ℝ)⁻¹ * Real.log (1 / 2 : ℝ) := by
      ext n; rw [one_div]
    rw [this]
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (Real.log (1 / 2 : ℝ))
  have h_ev1 : ∀ᶠ n : ℕ in atTop, σ2 / ((n : ℝ) * δ ^ 2) ≤ 1 / 2 :=
    h_tend_n.eventually (Iic_mem_nhds (by norm_num))
  have h_ev2 : ∀ᶠ n : ℕ in atTop, -(η / 2) ≤ (1 / (n : ℝ)) * Real.log (1 / 2 : ℝ) :=
    h_log_tend.eventually (Ici_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 1, h_ev1, h_ev2] with n hn_ge h_cheb h_log_half
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, X i ω
  let W : Ω → ℝ := fun ω => Real.exp (t₁ * S ω - n * cgf (X 0) P t₁)
  have hW_pos : ∀ ω, 0 < W ω := fun ω => Real.exp_pos _
  have hW_int_eq : ∫ ω, W ω ∂P = 1 := tilted_total_integral hmeas hindep hident h_int t₁ n
  have hW_int : Integrable W P := by
    have heq : W = fun ω => Real.exp (-((n : ℝ) * cgf (X 0) P t₁)) * Real.exp (t₁ * S ω) := by
      ext ω; dsimp [W]; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    have h_int_i : ∀ i ∈ Finset.range n, Integrable (fun ω => Real.exp (t₁ * X i ω)) P := by
      intro i _
      exact ((hident i).symm.comp (measurable_const.mul measurable_id).exp).integrable_snd (h_int t₁)
    simpa [S, Finset.sum_apply] using (hindep.integrable_exp_mul_sum hmeas h_int_i).const_mul _
  let E : Set Ω := {ω | δ ≤ |S ω / n - m₁|}
  have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ => hmeas i
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp ((hS_meas.div_const _).sub measurable_const))
  have h_sq_int : ∫ ω, (∑ i ∈ Finset.range n, (X i ω - m₁)) ^ 2 * W ω ∂P = n * σ2 :=
    tilted_sum_sq_integral hmeas hindep hident h_int t₁ n
  have h_cheb_E : ∫ ω in E, W ω ∂P ≤ σ2 / ((n : ℝ) * δ ^ 2) := by
    have h_on_E : ∀ ω ∈ E, (n * δ) ^ 2 * W ω ≤ (∑ i ∈ Finset.range n, (X i ω - m₁)) ^ 2 * W ω := by
      intro ω hω
      simp only [E, Set.mem_ofPred_eq] at hω
      refine mul_le_mul_of_nonneg_right ?_ (hW_pos ω).le
      have h_eq_sum : ∑ i ∈ Finset.range n, (X i ω - m₁) = n * (S ω / n - m₁) := by
        dsimp [S]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [h_eq_sum]
      calc ((n : ℝ) * δ) ^ 2
          = (n : ℝ) ^ 2 * δ ^ 2 := by ring
        _ ≤ (n : ℝ) ^ 2 * |S ω / n - m₁| ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg (S ω / n - m₁)]) hω)
              (sq_nonneg _)
        _ = ((n : ℝ) * (S ω / n - m₁)) ^ 2 := by rw [sq_abs, mul_pow]
    have h_int_sqW : Integrable (fun ω => (∑ i ∈ Finset.range n, (X i ω - m₁)) ^ 2 * W ω) P :=
      integrable_tilted_sum_sq_W hmeas hindep hident h_int t₁ m₁ n
    have h_mul_le : (n * δ) ^ 2 * ∫ ω in E, W ω ∂P ≤ n * σ2 := by
      calc (n * δ) ^ 2 * ∫ ω in E, W ω ∂P
          = ∫ ω in E, (n * δ) ^ 2 * W ω ∂P := by rw [integral_const_mul]
        _ ≤ ∫ ω in E, (∑ i ∈ Finset.range n, (X i ω - m₁)) ^ 2 * W ω ∂P :=
            setIntegral_mono_on (hW_int.integrableOn.const_mul _) h_int_sqW.integrableOn
              hE_meas h_on_E
        _ ≤ ∫ ω, (∑ i ∈ Finset.range n, (X i ω - m₁)) ^ 2 * W ω ∂P :=
            setIntegral_le_integral h_int_sqW
              (Filter.Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hW_pos ω).le)
        _ = n * σ2 := h_sq_int
    rw [le_div_iff₀ (by positivity)]
    have : (∫ ω in E, W ω ∂P) * ((n : ℝ) * δ ^ 2) =
        ((n * δ) ^ 2 * ∫ ω in E, W ω ∂P) / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [this, div_le_iff₀ hn_pos]
    linarith
  have h_compl_ge : 1 / 2 ≤ ∫ ω in Eᶜ, W ω ∂P := by
    have h_add := integral_add_compl hE_meas hW_int
    rw [hW_int_eq] at h_add
    linarith
  let A : Set Ω := {ω | a ≤ S ω / n}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const (hS_meas.div_const _)
  have hEc_sub : Eᶜ ⊆ {ω | a ≤ S ω / n ∧ S ω / n ≤ a + 2 * δ} := by
    intro ω hω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, abs_lt] at hω
    refine ⟨?_, ?_⟩ <;> linarith
  have h_W_bound : ∀ ω ∈ Eᶜ, W ω ≤ Real.exp (n * (t₁ * (a + 2 * δ) - cgf (X 0) P t₁)) := by
    intro ω hω
    have h_mem := hEc_sub hω
    dsimp [W]
    refine Real.exp_le_exp.mpr ?_
    have h_S_le : S ω ≤ n * (a + 2 * δ) := by
      have := (div_le_iff₀ hn_pos).mp h_mem.2
      linarith
    have h_tS_le : t₁ * S ω ≤ t₁ * (n * (a + 2 * δ)) := mul_le_mul_of_nonneg_left h_S_le ht₁_nonneg
    linarith
  have h_compl_le : ∫ ω in Eᶜ, W ω ∂P ≤
      Real.exp (n * (t₁ * (a + 2 * δ) - cgf (X 0) P t₁)) * P.real A := by
    calc ∫ ω in Eᶜ, W ω ∂P
        ≤ ∫ _ in Eᶜ, Real.exp (n * (t₁ * (a + 2 * δ) - cgf (X 0) P t₁)) ∂P :=
            setIntegral_mono_on hW_int.integrableOn integrableOn_const hE_meas.compl h_W_bound
      _ = Real.exp (n * (t₁ * (a + 2 * δ) - cgf (X 0) P t₁)) * P.real Eᶜ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ Real.exp (n * (t₁ * (a + 2 * δ) - cgf (X 0) P t₁)) * P.real A := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact measureReal_mono (fun ω hω => (hEc_sub hω).1) (measure_ne_top P _)
  have hPA_pos : 0 < P.real A := by
    by_contra h0
    have hPA0 : P.real A ≤ 0 := not_lt.mp h0
    have : P.real A = 0 := le_antisymm hPA0 measureReal_nonneg
    rw [this, mul_zero] at h_compl_le
    linarith
  have h_log_ineq : Real.log (1 / 2 : ℝ) ≤
      n * (t₁ * (a + 2 * δ) - cgf (X 0) P t₁) + Real.log (P.real A) := by
    have h_prod_ge : 1 / 2 ≤ Real.exp (n * (t₁ * (a + 2 * δ) - cgf (X 0) P t₁)) * P.real A :=
      le_trans h_compl_ge h_compl_le
    have h_log := Real.log_le_log (by norm_num) h_prod_ge
    rw [Real.log_mul (Real.exp_pos _).ne' hPA_pos.ne', Real.log_exp] at h_log
    exact h_log
  have h_rate_le : t₁ * a - cgf (X 0) P t₁ ≤ rateFunction (X 0) P a :=
    le_csSup h_bdd ⟨t₁, rfl⟩
  have h_t_term : t₁ * (a + 2 * δ) - cgf (X 0) P t₁ ≤ rateFunction (X 0) P a + η / 2 := by
    have : t₁ * (a + 2 * δ) - cgf (X 0) P t₁ =
        (t₁ * a - cgf (X 0) P t₁) + t₁ * 2 * (m₁ - a) := by
      dsimp [δ]; ring
    linarith [h_rate_le, h_err_lt]
  have h_div_log : (1 / (n : ℝ)) * Real.log (1 / 2 : ℝ) - (rateFunction (X 0) P a + η / 2) ≤
      (1 / (n : ℝ)) * Real.log (P.real A) := by
    have h1 : (1 / (n : ℝ)) * Real.log (1 / 2 : ℝ) ≤
        (t₁ * (a + 2 * δ) - cgf (X 0) P t₁) + (1 / (n : ℝ)) * Real.log (P.real A) := by
      have h2 := mul_le_mul_of_nonneg_left h_log_ineq (one_div_nonneg.mpr hn_pos.le)
      have h3 : (1 / (n : ℝ)) * ((n : ℝ) * (t₁ * (a + 2 * δ) - cgf (X 0) P t₁) + Real.log (P.real A)) =
          (t₁ * (a + 2 * δ) - cgf (X 0) P t₁) + (1 / (n : ℝ)) * Real.log (P.real A) := by
        field_simp [hn_pos.ne']
      linarith
    linarith
  exact ⟨hPA_pos, by linarith⟩

/-- **Cramér lower bound**: for i.i.d. `X` with finite MGF and `E[X₀] ≤ a` with `P(a < X₀) > 0`,
eventually `(1 / n) * log P(S_n / n ≥ a) ≥ -I(a) - η` for every `η > 0`. -/
theorem cramer_lower_bound {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X 0 ω)) P)
    {a : ℝ} (ha_mean : ∫ ω, X 0 ω ∂P ≤ a) (ha_sup : 0 < P {ω | a < X 0 ω}) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        -rateFunction (X 0) P a - η ≤
          (1 / (n : ℝ)) * Real.log (P.real {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n}) :=
  fun η hη => (cramer_lower_bound_pos hmeas hindep hident h_int ha_mean ha_sup η hη).mono
    fun _ hn => hn.2

end LowerBound

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Cramér's theorem (exact large deviations limit)**:
for i.i.d. real random variables `X : ℕ → Ω → ℝ` with finite MGF everywhere on `ℝ` and
any `a` with `E[X₀] ≤ a` and `P(a < X₀) > 0`,
`(1 / n) * log P(S_n / n ≥ a) → -I(a)` as `n → ∞`. -/
theorem cramer_theorem {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X 0 ω)) P)
    {a : ℝ} (ha_mean : ∫ ω, X 0 ω ∂P ≤ a) (ha_sup : 0 < P {ω | a < X 0 ω}) :
    Tendsto (fun n : ℕ =>
      (1 / (n : ℝ)) * Real.log (P.real {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n}))
      atTop (nhds (-rateFunction (X 0) P a)) := by
  have ha_ge_prob : 0 < P.real {ω | a ≤ X 0 ω} :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le ha_sup (measure_mono fun ω (hω : a < X 0 ω) => hω.le)).ne'
      (measure_ne_top P _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h_lower := cramer_lower_bound_pos hmeas hindep hident h_int ha_mean ha_sup (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := (eventually_atTop.mp h_lower)
  refine ⟨max N₁ 1, fun n hn => ?_⟩
  have hn_pos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  obtain ⟨h_prob_pos, h_low_n⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
  have h_upp_n := cramer_upper_bound_nonasymp hmeas hindep hident h_int ha_mean ha_ge_prob hn_pos_nat
  have h_log_upp : (1 / (n : ℝ)) * Real.log (P.real {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n}) ≤
      -rateFunction (X 0) P a := by
    have h1 := Real.log_le_log h_prob_pos h_upp_n
    rw [Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hn_pos.le)
    have h3 : (1 / (n : ℝ)) * (-(n : ℝ) * rateFunction (X 0) P a) = -rateFunction (X 0) P a := by
      field_simp [hn_pos.ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Cramér upper bound (limsup)**:
`limsup (1 / n) * log P(S_n / n ≥ a) ≤ -I(a)`. -/
theorem cramer_limsup {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X 0 ω)) P)
    {a : ℝ} (ha_mean : ∫ ω, X 0 ω ∂P ≤ a) (ha_sup : 0 < P {ω | a < X 0 ω}) :
    limsup (fun n : ℕ =>
      (1 / (n : ℝ)) * Real.log (P.real {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n})) atTop ≤
      -rateFunction (X 0) P a :=
  (cramer_theorem hmeas hindep hident h_int ha_mean ha_sup).limsup_eq.le

/-- **Cramér lower bound (liminf)**:
`-I(a) ≤ liminf (1 / n) * log P(S_n / n ≥ a)`. -/
theorem cramer_liminf {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X 0 ω)) P)
    {a : ℝ} (ha_mean : ∫ ω, X 0 ω ∂P ≤ a) (ha_sup : 0 < P {ω | a < X 0 ω}) :
    -rateFunction (X 0) P a ≤
      liminf (fun n : ℕ =>
        (1 / (n : ℝ)) * Real.log (P.real {ω | a ≤ (∑ i ∈ Finset.range n, X i ω) / n})) atTop :=
  (cramer_theorem hmeas hindep hident h_int ha_mean ha_sup).liminf_eq.ge

end MainTheorems

end CramerLargeDeviations
