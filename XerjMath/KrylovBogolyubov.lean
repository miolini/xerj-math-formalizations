module

public import Mathlib.MeasureTheory.Measure.Prokhorov

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Krylov-Bogolyubov Theorem

This file formalizes the **Krylov-Bogolyubov theorem** (`Q1121027`) in ergodic theory and
topological dynamics.

Given a nonempty compact metric space `X` (`MetricSpace X`, `CompactSpace X`, `Nonempty X`,
`MeasurableSpace X`, `BorelSpace X`) and a continuous map `T : X → X`, we construct the
Cesàro empirical measures
`μ_N = (N + 1)⁻¹ ∑_{k = 0}^N δ_{T^k x₀}`
and extract a weak-* convergent subsequence in `ProbabilityMeasure X` via Prokhorov's
theorem (`CompactSpace (ProbabilityMeasure X)`). A telescoping-sum estimate shows that any
cluster point `μ` is `T`-invariant (`Measure.map T μ = μ`).

## Main Results

* `KrylovBogolyubov.cesaroProbMeasure`: the `N`-th Cesàro average probability measure.
* `KrylovBogolyubov.cesaro_integral_eq`: exact formula for `∫ f ∂(cesaroProbMeasure x₀ T N)`.
* `KrylovBogolyubov.krylov_bogolyubov_prob`: existence of a `T`-invariant `ProbabilityMeasure X`.
* `KrylovBogolyubov.krylov_bogolyubov`: existence of a Borel probability measure `μ : Measure X`
  (`IsProbabilityMeasure μ`) with `Measure.map T μ = μ`.
-/

public section

namespace KrylovBogolyubov

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

/-- The `(N + 1)`-step Cesàro average measure starting at `x₀` under `T`. -/
noncomputable def cesaroMeasure {X : Type*} [MeasurableSpace X] (x₀ : X) (T : X → X)
    (N : ℕ) : Measure X :=
  ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) • ∑ k ∈ Finset.range (N + 1), Measure.dirac (T^[k] x₀)

lemma cesaroMeasure_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (x₀ : X) (T : X → X) (N : ℕ) :
    IsProbabilityMeasure (cesaroMeasure x₀ T N) := by
  refine ⟨?_⟩
  unfold cesaroMeasure
  rw [smul_apply, smul_eq_mul]
  have hsum : (∑ k ∈ Finset.range (N + 1), Measure.dirac (T^[k] x₀)) Set.univ =
      ((N + 1 : ℕ) : ℝ≥0∞) := by
    induction (N + 1) with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, FunLike.coe_add, Pi.add_apply, ih,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
      push_cast
      rfl
  rw [hsum]
  have hne0 : ((N + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hnetop : ((N + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (N + 1)
  rw [one_div, ENNReal.inv_mul_cancel hne0 hnetop]

/-- The `(N + 1)`-step Cesàro average as a `ProbabilityMeasure X`. -/
noncomputable def cesaroProbMeasure {X : Type*} [MeasurableSpace X]
    (x₀ : X) (T : X → X) (N : ℕ) : ProbabilityMeasure X :=
  ⟨cesaroMeasure x₀ T N, cesaroMeasure_isProbabilityMeasure x₀ T N⟩

lemma cesaro_integral_eq {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] (x₀ : X) (T : X → X) (N : ℕ)
    (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(cesaroProbMeasure x₀ T N : Measure X) =
      (1 / ((N + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N + 1), f (T^[k] x₀) := by
  change ∫ x, f x ∂(cesaroMeasure x₀ T N) = _
  unfold cesaroMeasure
  rw [integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
    smul_eq_mul]
  congr 1
  have hint : ∀ n : ℕ, ∫ x, f x ∂(∑ k ∈ Finset.range n, Measure.dirac (T^[k] x₀)) =
      ∑ k ∈ Finset.range n, f (T^[k] x₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hfin : IsFiniteMeasure (∑ k ∈ Finset.range n, Measure.dirac (T^[k] x₀)) := by
        infer_instance
      rw [Finset.sum_range_succ, Finset.sum_range_succ, integral_add_measure, ih, integral_dirac]
      · exact Integrable.of_bound f.continuous.stronglyMeasurable.aestronglyMeasurable ‖f‖
          (ae_of_all _ fun x => f.norm_coe_le_norm x)
      · exact Integrable.of_bound f.continuous.stronglyMeasurable.aestronglyMeasurable ‖f‖
          (ae_of_all _ fun x => f.norm_coe_le_norm x)
  exact hint (N + 1)

private lemma cesaro_map_integral_diff {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [MeasurableSingletonClass X] (x₀ : X) {T : X → X} (hT : Continuous T)
    (N : ℕ) (f : X →ᵇ ℝ) :
    |∫ x, f x ∂((cesaroProbMeasure x₀ T N).map T : Measure X) -
      ∫ x, f x ∂(cesaroProbMeasure x₀ T N : Measure X)| ≤
    (2 * ‖f‖) / ((N + 1 : ℕ) : ℝ) := by
  have hmap : ∫ x, f x ∂((cesaroProbMeasure x₀ T N).map T : Measure X) =
      ∫ x, f (T x) ∂(cesaroProbMeasure x₀ T N : Measure X) := by
    change ∫ x, f x ∂(Measure.map T (cesaroMeasure x₀ T N)) = _
    rw [integral_map hT.measurable.aemeasurable
      (f.continuous.stronglyMeasurable.aestronglyMeasurable)]
    rfl
  let fT : X →ᵇ ℝ := f.compContinuous ⟨T, hT⟩
  have hfT : ∫ x, f (T x) ∂(cesaroProbMeasure x₀ T N : Measure X) =
      (1 / ((N + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N + 1), f (T^[k + 1] x₀) := by
    have h1 := cesaro_integral_eq x₀ T N fT
    simpa [fT, Function.iterate_succ_apply'] using h1
  have hf0 := cesaro_integral_eq x₀ T N f
  rw [hmap, hfT, hf0, ← mul_sub]
  have htel : ∑ k ∈ Finset.range (N + 1), f (T^[k + 1] x₀) -
      ∑ k ∈ Finset.range (N + 1), f (T^[k] x₀) = f (T^[N + 1] x₀) - f x₀ := by
    have hA : ∑ k ∈ Finset.range (N + 1), f (T^[k + 1] x₀) =
        ∑ k ∈ Finset.range N, f (T^[k + 1] x₀) + f (T^[N + 1] x₀) :=
      Finset.sum_range_succ _ N
    have hB : ∑ k ∈ Finset.range (N + 1), f (T^[k] x₀) =
        f x₀ + ∑ k ∈ Finset.range N, f (T^[k + 1] x₀) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    linarith
  rw [htel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ)),
    one_div_mul_eq_div]
  have hbd : |f (T^[N + 1] x₀) - f x₀| ≤ 2 * ‖f‖ := by
    have h1 : |f (T^[N + 1] x₀)| ≤ ‖f‖ := f.norm_coe_le_norm _
    have h2 : |f x₀| ≤ ‖f‖ := f.norm_coe_le_norm _
    calc |f (T^[N + 1] x₀) - f x₀|
        ≤ |f (T^[N + 1] x₀)| + |f x₀| := abs_sub _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add h1 h2
      _ = 2 * ‖f‖ := by ring
  exact div_le_div_of_nonneg_right hbd (by positivity)

/-- **Krylov-Bogolyubov Theorem (`ProbabilityMeasure` Form)**:
For any nonempty compact metric space `X` (with Borel measurable space) and continuous map
`T : X → X`, there exists a `T`-invariant `ProbabilityMeasure X`. -/
theorem krylov_bogolyubov_prob {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) :
    ∃ μ : ProbabilityMeasure X, μ.map T = μ := by
  let x₀ : X := Classical.arbitrary X
  let μs : ℕ → ProbabilityMeasure X := cesaroProbMeasure x₀ T
  obtain ⟨μ, _, hμ_cl⟩ := isCompact_univ (f := Filter.map μs atTop) (by simp)
  let F : Filter ℕ := atTop ⊓ Filter.comap μs (nhds μ)
  have hF_neBot : F.NeBot := by
    refine ⟨fun hbot => ?_⟩
    rw [Filter.inf_eq_bot_iff] at hbot
    obtain ⟨A, hA, B, hB, hAB⟩ := hbot
    obtain ⟨C, hC, hCB⟩ := Filter.mem_comap.mp hB
    have hdisj : C ∩ (μs '' A) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hy ⟨n, hnA, rfl⟩
      have hnC : n ∈ μs ⁻¹' C := hy
      have hnB : n ∈ B := hCB hnC
      have hmem : n ∈ A ∩ B := ⟨hnA, hnB⟩
      rw [hAB] at hmem
      exact hmem
    have hcl_bot : nhds μ ⊓ Filter.map μs atTop = ⊥ := by
      rw [Filter.inf_eq_bot_iff]
      exact ⟨C, hC, μs '' A, Filter.image_mem_map hA, hdisj⟩
    exact hμ_cl.ne hcl_bot
  have hF_tend : Tendsto μs F (nhds μ) :=
    tendsto_inf_right tendsto_comap
  refine ⟨μ, ?_⟩
  have hmap_tend : Tendsto (fun n => (μs n).map T) F (nhds (μ.map T)) :=
    (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp hF_tend
  have hconst_tend : Tendsto (fun _ : ℕ => μ.map T) F (nhds μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have ht1 : Tendsto (fun n => ∫ x, f x ∂(μs n : Measure X)) F
        (nhds (∫ x, f x ∂(μ : Measure X))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hF_tend) f
    have ht2 : Tendsto (fun n => ∫ x, f x ∂((μs n).map T : Measure X)) F
        (nhds (∫ x, f x ∂(μ.map T : Measure X))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap_tend) f
    have hdiff_atTop : Tendsto (fun n => ∫ x, f x ∂((μs n).map T : Measure X) -
        ∫ x, f x ∂(μs n : Measure X)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ‖f‖ / ε)
      refine ⟨N₀, fun n hn => ?_⟩
      have hbd := cesaro_map_integral_diff x₀ hT n f
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlt : 2 * ‖f‖ / ((n + 1 : ℕ) : ℝ) < ε := by
        rw [div_lt_iff₀ hpos]
        have h1 : 2 * ‖f‖ < ε * (N₀ : ℝ) := by
          rw [← div_lt_iff₀' hε]
          exact hN₀
        have h2 : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n + 1)
        nlinarith
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hbd hlt
    have hdiff_tend : Tendsto (fun n => ∫ x, f x ∂((μs n).map T : Measure X) -
        ∫ x, f x ∂(μs n : Measure X)) F (nhds 0) :=
      hdiff_atTop.mono_left inf_le_left
    have heq_int : ∫ x, f x ∂(μ.map T : Measure X) = ∫ x, f x ∂(μ : Measure X) := by
      have hsub := ht2.sub ht1
      have hlim := tendsto_nhds_unique hsub hdiff_tend
      exact sub_eq_zero.mp hlim
    rw [heq_int]
    exact tendsto_const_nhds
  exact (tendsto_nhds_unique hconst_tend tendsto_const_nhds).symm

/-- **Krylov-Bogolyubov Theorem (`Measure` Form)**:
For any nonempty compact metric space `X` (with Borel measurable space) and continuous map
`T : X → X`, there exists a Borel probability measure `μ : Measure X` (`IsProbabilityMeasure μ`)
that is `T`-invariant (`Measure.map T μ = μ`). -/
theorem krylov_bogolyubov {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Measure.map T μ = μ := by
  obtain ⟨μ, hμ⟩ := krylov_bogolyubov_prob hT
  refine ⟨(μ : Measure X), μ.prop, ?_⟩
  have h := congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X)) hμ
  simpa using h

end KrylovBogolyubov
