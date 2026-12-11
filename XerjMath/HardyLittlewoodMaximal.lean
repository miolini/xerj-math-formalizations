module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Hardy–Littlewood maximal theorem

This file proves the **Hardy–Littlewood maximal inequality** (weak-type `(1, 1)` estimate,
`Q3075250` in the Xerj Math observatory) via the Vitali covering lemma:

* `HardyLittlewoodMaximal.maximalFunction`: the centered Hardy–Littlewood maximal function
  `M f x = ⨆ (r : ℝ) (_ : 0 < r), (μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ`.
* `HardyLittlewoodMaximal.weak_type_one_one_mul`: in any finite-dimensional real normed space `E`
  with an additive Haar measure `μ`,
  `t * μ {x | t < maximalFunction μ f x} ≤ 5 ^ Module.finrank ℝ E * ∫⁻ y, ‖f y‖ₑ ∂μ`.
* `HardyLittlewoodMaximal.weak_type_one_one`: for `0 < t`,
  `μ {x | t < maximalFunction μ f x} ≤ (5 ^ Module.finrank ℝ E / t) * ∫⁻ y, ‖f y‖ₑ ∂μ`.
* `HardyLittlewoodMaximal.weak_type_one_one_euclidean`: specialization to `EuclideanSpace ℝ (Fin d)`
  with Lebesgue measure `volume`.
* `HardyLittlewoodMaximal.weak_type_one_one_real`: specialization to `ℝ` with Lebesgue measure
  `volume`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace HardyLittlewoodMaximal

public section

/-- The centered Hardy–Littlewood maximal function of `f : E → F` with respect to a measure `μ`. -/
noncomputable def maximalFunction {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] (μ : Measure E) (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ∂μ

end

section Private

private lemma mul_measure_closedBall_le_lintegral_of_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → F} {x : E} {r : ℝ} (hr : 0 < r) {t : ℝ≥0∞}
    (hlt : t < (μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ∂μ) :
    t * μ (Metric.closedBall x r) ≤ ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ∂μ := by
  have hpos : μ (Metric.closedBall x r) ≠ 0 := by
    have hball : 0 < μ (Metric.ball x r) :=
      Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)
    exact ne_of_gt (lt_of_lt_of_le hball (measure_mono Metric.ball_subset_closedBall))
  have hfin : μ (Metric.closedBall x r) ≠ ⊤ :=
    ne_of_lt (isCompact_closedBall x r).measure_lt_top
  calc
    t * μ (Metric.closedBall x r)
      ≤ ((μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ∂μ) *
          μ (Metric.closedBall x r) :=
        mul_le_mul_left hlt.le _
    _ = ((μ (Metric.closedBall x r))⁻¹ * μ (Metric.closedBall x r)) *
          ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ∂μ := by ring
    _ = ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ∂μ := by
        rw [ENNReal.inv_mul_cancel hpos hfin, one_mul]

private lemma weak_type_one_one_truncated
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) (t : ℝ≥0∞) (R : ℕ) :
    t * μ {x : E | ∃ r : ℝ, 0 < r ∧ r ≤ (R : ℝ) ∧
        t < (μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ∂μ} ≤
      (5 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  classical
  set S : Set E := {x : E | ∃ r : ℝ, 0 < r ∧ r ≤ (R : ℝ) ∧
      t < (μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ∂μ}
  let r : E → ℝ := fun x => if h : x ∈ S then Classical.choose h else 0
  have hr_spec : ∀ x ∈ S, 0 < r x ∧ r x ≤ (R : ℝ) ∧
      t < (μ (Metric.closedBall x (r x)))⁻¹ * ∫⁻ y in Metric.closedBall x (r x), ‖f y‖ₑ ∂μ := by
    intro x hx
    simpa [r, hx] using Classical.choose_spec hx
  have hr_le : ∀ x ∈ S, r x ≤ (R : ℝ) := fun x hx => (hr_spec x hx).2.1
  obtain ⟨u, huS, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall S id r (R : ℝ) hr_le 5
      (by norm_num)
  have hu_count : u.Countable := by
    have hdisj_ball : u.PairwiseDisjoint (fun x => Metric.ball x (r x)) := by
      intro x hx y hy hxy
      exact (hu_disj hx hy hxy).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    exact hdisj_ball.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
      (fun x hx => Metric.nonempty_ball.mpr (hr_spec x (huS hx)).1)
  have hS_sub : S ⊆ ⋃ x ∈ u, Metric.closedBall x (5 * r x) := by
    intro x hx
    obtain ⟨y, hyu, hxy⟩ := hu_cov x hx
    exact Set.mem_biUnion hyu (hxy (Metric.mem_closedBall_self (le_of_lt (hr_spec x hx).1)))
  have hμS_le : μ S ≤ ∑' x : u, μ (Metric.closedBall x.1 (5 * r x.1)) := by
    calc
      μ S ≤ μ (⋃ x ∈ u, Metric.closedBall x (5 * r x)) := measure_mono hS_sub
      _ = μ (⋃ x : u, Metric.closedBall x.1 (5 * r x.1)) := by rw [Set.biUnion_eq_iUnion]
      _ ≤ ∑' x : u, μ (Metric.closedBall x.1 (5 * r x.1)) := by
          have : Countable u := hu_count.to_subtype
          exact measure_iUnion_le _
  have hscale : ∀ x ∈ u,
      μ (Metric.closedBall x (5 * r x)) =
        (5 : ℝ≥0∞) ^ Module.finrank ℝ E * μ (Metric.closedBall x (r x)) := by
    intro x hx
    have hrx : 0 ≤ r x := le_of_lt (hr_spec x (huS hx)).1
    rw [Measure.addHaar_closedBall_mul μ x (by norm_num : (0 : ℝ) ≤ 5) hrx,
      Measure.addHaar_closedBall_center μ x]
    congr 1
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have h5_tsum :
      t * μ S ≤ (5 : ℝ≥0∞) ^ Module.finrank ℝ E *
        ∑' x : u, ∫⁻ y in Metric.closedBall x.1 (r x.1), ‖f y‖ₑ ∂μ := by
    calc
      t * μ S ≤ t * ∑' x : u, μ (Metric.closedBall x.1 (5 * r x.1)) :=
        mul_le_mul_right hμS_le t
      _ = ∑' x : u, t * μ (Metric.closedBall x.1 (5 * r x.1)) :=
        ENNReal.tsum_mul_left.symm
      _ = ∑' x : u, (5 : ℝ≥0∞) ^ Module.finrank ℝ E * (t * μ (Metric.closedBall x.1 (r x.1))) := by
        congr 1
        ext ⟨x, hx⟩
        rw [hscale x hx]
        ring
      _ = (5 : ℝ≥0∞) ^ Module.finrank ℝ E * ∑' x : u, t * μ (Metric.closedBall x.1 (r x.1)) :=
        ENNReal.tsum_mul_left
      _ ≤ (5 : ℝ≥0∞) ^ Module.finrank ℝ E *
            ∑' x : u, ∫⁻ y in Metric.closedBall x.1 (r x.1), ‖f y‖ₑ ∂μ := by
        gcongr with x
        exact mul_measure_closedBall_le_lintegral_of_lt (hr_spec x.1 (huS x.2)).1
          (hr_spec x.1 (huS x.2)).2.2
  have hdisj_sub : Pairwise (Function.onFun Disjoint (fun x : u => Metric.closedBall x.1 (r x.1))) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact hu_disj hx hy (fun h => hxy (Subtype.ext h))
  have htsum_le :
      ∑' x : u, ∫⁻ y in Metric.closedBall x.1 (r x.1), ‖f y‖ₑ ∂μ ≤ ∫⁻ y, ‖f y‖ₑ ∂μ := by
    have : Countable u := hu_count.to_subtype
    rw [← lintegral_iUnion (fun x : u => measurableSet_closedBall) hdisj_sub]
    exact setLIntegral_le_lintegral _ _
  exact h5_tsum.trans (mul_le_mul_right htsum_le _)

end Private

public section

/-- **Hardy–Littlewood maximal theorem** (multiplicative weak-type `(1, 1)` form):
in any finite-dimensional real normed space `E` equipped with an additive Haar measure `μ`,
`t * μ {x | t < maximalFunction μ f x} ≤ 5 ^ Module.finrank ℝ E * ∫⁻ y, ‖f y‖ₑ ∂μ`. -/
theorem weak_type_one_one_mul
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) (t : ℝ≥0∞) :
    t * μ {x : E | t < maximalFunction μ f x} ≤
      (5 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  let S : ℕ → Set E := fun R =>
    {x : E | ∃ r : ℝ, 0 < r ∧ r ≤ (R : ℝ) ∧
      t < (μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ∂μ}
  have hmono : Monotone S := by
    intro R₁ R₂ hR x ⟨r, hr0, hrR, hlt⟩
    exact ⟨r, hr0, hrR.trans (Nat.cast_le.mpr hR), hlt⟩
  have hunion : {x : E | t < maximalFunction μ f x} = ⋃ R : ℕ, S R := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, maximalFunction, lt_iSup_iff, S]
    constructor
    · rintro ⟨r, hr0, hlt⟩
      obtain ⟨R, hR⟩ := exists_nat_ge r
      exact ⟨R, r, hr0, hR, hlt⟩
    · rintro ⟨R, r, hr0, _, hlt⟩
      exact ⟨r, hr0, hlt⟩
  rw [hunion, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun R => weak_type_one_one_truncated μ f t R

/-- **Hardy–Littlewood maximal theorem** (weak-type `(1, 1)` inequality):
in any finite-dimensional real normed space `E` with additive Haar measure `μ`, for every `t > 0`,
`μ {x | t < maximalFunction μ f x} ≤ (5 ^ Module.finrank ℝ E / t) * ∫⁻ y, ‖f y‖ₑ ∂μ`. -/
theorem weak_type_one_one
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) {t : ℝ≥0∞} (ht : 0 < t) :
    μ {x : E | t < maximalFunction μ f x} ≤
      ((5 : ℝ≥0∞) ^ Module.finrank ℝ E / t) * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  by_cases htop : t = ⊤
  · subst htop
    have hemp : {x : E | (⊤ : ℝ≥0∞) < maximalFunction μ f x} = ∅ := by
      ext x; simp
    rw [hemp, measure_empty]
    exact bot_le
  · have hmul := weak_type_one_one_mul μ f t
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt ht)) (Or.inl htop), mul_comm]
    exact hmul

/-- **Hardy–Littlewood maximal theorem** in `EuclideanSpace ℝ (Fin d)` with Lebesgue measure:
for every `t > 0`,
`volume {x | t < maximalFunction volume f x} ≤ (5 ^ d / t) * ∫⁻ y, ‖f y‖ₑ`. -/
theorem weak_type_one_one_euclidean {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin d) → F) {t : ℝ≥0∞} (ht : 0 < t) :
    volume {x : EuclideanSpace ℝ (Fin d) | t < maximalFunction volume f x} ≤
      ((5 : ℝ≥0∞) ^ d / t) * ∫⁻ y, ‖f y‖ₑ := by
  simpa [finrank_euclideanSpace_fin] using weak_type_one_one volume f ht

/-- **Hardy–Littlewood maximal theorem** on `ℝ` with Lebesgue measure:
for every `t > 0`,
`volume {x : ℝ | t < maximalFunction volume f x} ≤ (5 / t) * ∫⁻ y, ‖f y‖ₑ`. -/
theorem weak_type_one_one_real {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) {t : ℝ≥0∞} (ht : 0 < t) :
    volume {x : ℝ | t < maximalFunction volume f x} ≤
      ((5 : ℝ≥0∞) / t) * ∫⁻ y, ‖f y‖ₑ := by
  simpa [Module.finrank_self] using weak_type_one_one volume f ht

end

end HardyLittlewoodMaximal
