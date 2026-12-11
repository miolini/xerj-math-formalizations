module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Glivenko–Cantelli theorem

This file proves the Glivenko–Cantelli theorem (`Q544369` in the Xerj Math observatory /
Mathlib 1000+ list):

* `GlivenkoCantelli.trueCDF`: the cumulative distribution function `F(x) = μ({ω | X 0 ω ≤ x}).toReal`.
* `GlivenkoCantelli.empiricalCDF`: the empirical CDF
  `F_n(ω, x) = (1 / n) * ∑ i ∈ range n, if X i ω ≤ x then 1 else 0`.
* `GlivenkoCantelli.glivenko_cantelli_uniform`: almost surely, `F_n(ω, x)` converges uniformly in
  `x : ℝ` to `F(x)` as `n → ∞`.
* `GlivenkoCantelli.glivenko_cantelli`: almost surely,
  `Filter.Tendsto (fun n => ⨆ x : ℝ, |empiricalCDF X n ω x - trueCDF X μ x|) atTop (nhds 0)`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace GlivenkoCantelli

/-- Left-limit CDF `F⁻(x) = μ({ω | X 0 ω < x}).toReal`. -/
private noncomputable def leftCDF {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (μ : Measure Ω) (x : ℝ) : ℝ :=
  (μ {ω | X 0 ω < x}).toReal

/-- Left-limit empirical CDF `F_n⁻(ω, x) = (1 / n) * ∑ i ∈ range n, if X i ω < x then 1 else 0`. -/
private noncomputable def empiricalLeftCDF {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (x : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, if X i ω < x then (1 : ℝ) else 0

end GlivenkoCantelli

public section

namespace GlivenkoCantelli

/-- The true cumulative distribution function `F(x) = μ({ω | X 0 ω ≤ x}).toReal`. -/
noncomputable def trueCDF {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (μ : Measure Ω) (x : ℝ) : ℝ :=
  (μ {ω | X 0 ω ≤ x}).toReal

/-- The empirical cumulative distribution function
`F_n(ω, x) = (1 / n) * ∑ i ∈ range n, if X i ω ≤ x then 1 else 0`. -/
noncomputable def empiricalCDF {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, if X i ω ≤ x then (1 : ℝ) else 0

end GlivenkoCantelli

end

namespace GlivenkoCantelli

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma trueCDF_mono (X : ℕ → Ω → ℝ) : Monotone (trueCDF X μ) := by
  intro x y hxy
  unfold trueCDF
  exact ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono fun ω hω => le_trans hω hxy)

omit [IsProbabilityMeasure μ] in
private lemma trueCDF_nonneg (X : ℕ → Ω → ℝ) (x : ℝ) : 0 ≤ trueCDF X μ x :=
  ENNReal.toReal_nonneg

private lemma trueCDF_le_one (X : ℕ → Ω → ℝ) (x : ℝ) : trueCDF X μ x ≤ 1 := by
  unfold trueCDF
  have hle : μ {ω | X 0 ω ≤ x} ≤ 1 := by
    calc μ {ω | X 0 ω ≤ x} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

private lemma trueCDF_le_leftCDF_of_lt (X : ℕ → Ω → ℝ) {x y : ℝ} (hxy : x < y) :
    trueCDF X μ x ≤ leftCDF X μ y := by
  unfold trueCDF leftCDF
  exact ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono fun ω hω => lt_of_le_of_lt hω hxy)

omit [MeasurableSpace Ω] in
private lemma empiricalCDF_nonneg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℝ) :
    0 ≤ empiricalCDF X n ω x := by
  unfold empiricalCDF
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  split_ifs <;> norm_num

omit [MeasurableSpace Ω] in
private lemma empiricalCDF_le_one (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℝ) :
    empiricalCDF X n ω x ≤ 1 := by
  unfold empiricalCDF
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : ∑ i ∈ Finset.range n, (if X i ω ≤ x then (1 : ℝ) else 0) ≤ (n : ℝ) := by
      calc ∑ i ∈ Finset.range n, (if X i ω ≤ x then (1 : ℝ) else 0)
          ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ = (n : ℝ) := by simp
    calc (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (if X i ω ≤ x then (1 : ℝ) else 0)
        ≤ (1 / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hn_pos.ne'

omit [MeasurableSpace Ω] in
private lemma empiricalCDF_mono (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Monotone (empiricalCDF X n ω) := by
  intro x y hxy
  unfold empiricalCDF
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (le_trans h1 hxy)).elim
  · norm_num
  · exact le_rfl

omit [MeasurableSpace Ω] in
private lemma empiricalCDF_le_empiricalLeftCDF_of_lt (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    {x y : ℝ} (hxy : x < y) :
    empiricalCDF X n ω x ≤ empiricalLeftCDF X n ω y := by
  unfold empiricalCDF empiricalLeftCDF
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (lt_of_le_of_lt h1 hxy)).elim
  · norm_num
  · exact le_rfl

/-- `trueCDF X μ (k : ℝ) → 1` as `k → +∞`. -/
private lemma tendsto_trueCDF_nat (X : ℕ → Ω → ℝ) :
    Tendsto (fun k : ℕ => trueCDF X μ (k : ℝ)) atTop (𝓝 1) := by
  have hunion : (⋃ k : ℕ, {ω : Ω | X 0 ω ≤ (k : ℝ)}) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge (X 0 ω)
  have hmono : Monotone (fun k : ℕ => {ω : Ω | X 0 ω ≤ (k : ℝ)}) := by
    intro a b hab ω hω
    change X 0 ω ≤ (a : ℝ) at hω
    change X 0 ω ≤ (b : ℝ)
    exact le_trans hω (Nat.cast_le.mpr hab)
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hunion, measure_univ] at ht
  have htR := (ENNReal.continuousAt_toReal (by simp : (1 : ENNReal) ≠ ⊤)).tendsto.comp ht
  simpa [Function.comp_def, trueCDF] using htR

/-- `trueCDF X μ (-(k : ℝ)) → 0` as `k → +∞`. -/
private lemma tendsto_trueCDF_neg_nat (X : ℕ → Ω → ℝ) (hmeas : Measurable (X 0)) :
    Tendsto (fun k : ℕ => trueCDF X μ (-(k : ℝ))) atTop (𝓝 0) := by
  have hinter : (⋂ k : ℕ, {ω : Ω | X 0 ω ≤ -(k : ℝ)}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    push Not
    obtain ⟨k, hk⟩ := exists_nat_gt (-X 0 ω)
    exact ⟨k, by linarith⟩
  have hanti : Antitone (fun k : ℕ => {ω : Ω | X 0 ω ≤ -(k : ℝ)}) := by
    intro a b hab ω hω
    change X 0 ω ≤ -(b : ℝ) at hω
    change X 0 ω ≤ -(a : ℝ)
    have : -(b : ℝ) ≤ -(a : ℝ) := neg_le_neg (Nat.cast_le.mpr hab)
    exact le_trans hω this
  have hnull : ∀ k : ℕ, NullMeasurableSet {ω : Ω | X 0 ω ≤ -(k : ℝ)} μ := fun k =>
    (hmeas measurableSet_Iic).nullMeasurableSet
  have ht := tendsto_measure_iInter_atTop hnull hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter, measure_empty] at ht
  have htR := (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp ht
  simpa [Function.comp_def, trueCDF] using htR

/-- Quantile point `t_k = inf {x | k / m ≤ F(x)}` for `1 ≤ k < m`. -/
private noncomputable def quantile (X : ℕ → Ω → ℝ) (μ : Measure Ω) (m k : ℕ) : ℝ :=
  sInf {x : ℝ | (k : ℝ) / (m : ℝ) ≤ trueCDF X μ x}

private lemma quantile_set_nonempty (X : ℕ → Ω → ℝ) {m k : ℕ} (hkm : k < m) :
    {x : ℝ | (k : ℝ) / (m : ℝ) ≤ trueCDF X μ x}.Nonempty := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt1 : (k : ℝ) / (m : ℝ) < 1 := by
    rw [div_lt_one hm_pos]
    exact Nat.cast_lt.mpr hkm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_trueCDF_nat (μ := μ) X))
    (1 - (k : ℝ) / (m : ℝ)) (by linarith)
  refine ⟨(N : ℝ), ?_⟩
  have h1 := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (trueCDF_le_one X (N : ℝ)))] at h1
  change (k : ℝ) / (m : ℝ) ≤ trueCDF X μ (N : ℝ)
  linarith

private lemma quantile_set_bddBelow (X : ℕ → Ω → ℝ) (hmeas : Measurable (X 0))
    {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    BddBelow {x : ℝ | (k : ℝ) / (m : ℝ) ≤ trueCDF X μ x} := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (k : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hm_pos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_trueCDF_neg_nat (μ := μ) X hmeas))
    ((k : ℝ) / (m : ℝ)) hpos
  refine ⟨-(N : ℝ), fun x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (trueCDF_nonneg X _)] at h1
  have h2 : trueCDF X μ x ≤ trueCDF X μ (-(N : ℝ)) := trueCDF_mono X hlt.le
  exact not_lt.mpr hx (lt_of_le_of_lt h2 h1)

/-- `F⁻(t_k) ≤ k / m` for `1 ≤ k < m`. -/
private lemma leftCDF_quantile_le (X : ℕ → Ω → ℝ) (hmeas : Measurable (X 0))
    {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    leftCDF X μ (quantile X μ m k) ≤ (k : ℝ) / (m : ℝ) := by
  set t := quantile X μ m k
  have hbd := quantile_set_bddBelow (μ := μ) X hmeas hk hkm
  have hle_n : ∀ n : ℕ, trueCDF X μ (t - 1 / ((n : ℝ) + 1)) ≤ (k : ℝ) / (m : ℝ) := by
    intro n
    have hlt : t - 1 / ((n : ℝ) + 1) < t := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    by_contra hgt
    push Not at hgt
    exact not_lt.mpr (csInf_le hbd hgt.le) hlt
  have hunion : (⋃ n : ℕ, {ω : Ω | X 0 ω ≤ t - 1 / ((n : ℝ) + 1)}) = {ω : Ω | X 0 ω < t} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - X 0 ω))
      refine ⟨n, ?_⟩
      have hpos : 0 < t - X 0 ω := by linarith
      have h1 : 1 / ((n : ℝ) + 1) < t - X 0 ω := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 1 / (t - X 0 ω) < (n : ℝ) + 1 := by linarith
        rw [div_lt_iff₀ hpos] at h2
        linarith
      linarith
  have hmono : Monotone (fun n : ℕ => {ω : Ω | X 0 ω ≤ t - 1 / ((n : ℝ) + 1)}) := by
    intro a b hab ω hω
    change X 0 ω ≤ t - 1 / ((a : ℝ) + 1) at hω
    change X 0 ω ≤ t - 1 / ((b : ℝ) + 1)
    have h1 : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    linarith
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hunion] at ht
  have htR : Tendsto (fun n : ℕ => trueCDF X μ (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 (leftCDF X μ t)) := by
    have := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht
    simpa [Function.comp_def, trueCDF, leftCDF] using this
  exact le_of_tendsto htR (Eventually.of_forall hle_n)

/-- `k / m ≤ F(t_k)` for `k < m`. -/
private lemma le_trueCDF_quantile (X : ℕ → Ω → ℝ) (hmeas : Measurable (X 0))
    {m k : ℕ} (hkm : k < m) :
    (k : ℝ) / (m : ℝ) ≤ trueCDF X μ (quantile X μ m k) := by
  set t := quantile X μ m k
  have hne := quantile_set_nonempty (μ := μ) X hkm
  have hge_n : ∀ n : ℕ, (k : ℝ) / (m : ℝ) ≤ trueCDF X μ (t + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, hx_mem, hx_lt⟩ := Real.lt_sInf_add_pos hne hpos
    exact le_trans hx_mem (trueCDF_mono X hx_lt.le)
  have hinter : (⋂ n : ℕ, {ω : Ω | X 0 ω ≤ t + 1 / ((n : ℝ) + 1)}) = {ω : Ω | X 0 ω ≤ t} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hall
      by_contra hgt
      push Not at hgt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (X 0 ω - t))
      have hpos : 0 < X 0 ω - t := by linarith
      have h1 : 1 / ((n : ℝ) + 1) < X 0 ω - t := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 1 / (X 0 ω - t) < (n : ℝ) + 1 := by linarith
        rw [div_lt_iff₀ hpos] at h2
        linarith
      linarith [hall n]
    · intro hle n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hanti : Antitone (fun n : ℕ => {ω : Ω | X 0 ω ≤ t + 1 / ((n : ℝ) + 1)}) := by
    intro a b hab ω hω
    change X 0 ω ≤ t + 1 / ((b : ℝ) + 1) at hω
    change X 0 ω ≤ t + 1 / ((a : ℝ) + 1)
    have h1 : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    linarith
  have hnull : ∀ n : ℕ, NullMeasurableSet {ω : Ω | X 0 ω ≤ t + 1 / ((n : ℝ) + 1)} μ := fun n =>
    (hmeas measurableSet_Iic).nullMeasurableSet
  have ht := tendsto_measure_iInter_atTop hnull hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter] at ht
  have htR : Tendsto (fun n : ℕ => trueCDF X μ (t + 1 / ((n : ℝ) + 1))) atTop (𝓝 (trueCDF X μ t)) := by
    have := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht
    simpa [Function.comp_def, trueCDF] using this
  exact ge_of_tendsto htR (Eventually.of_forall hge_n)

/-- SLLN applied to `fun i ω => if X i ω ≤ c then 1 else 0`. -/
private lemma slln_le (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmeas : ∀ n, Measurable (X n)) (c : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalCDF X n ω c) atTop (𝓝 (trueCDF X μ c)) := by
  let g : ℝ → ℝ := fun r => if r ≤ c then (1 : ℝ) else 0
  have hg_meas : Measurable g :=
    measurable_const.ite measurableSet_Iic measurable_const
  let Y : ℕ → Ω → ℝ := fun i ω => g (X i ω)
  have hint : Integrable (Y 0) μ := by
    refine Integrable.of_bound (hg_meas.comp (hmeas 0)).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    simp only [Y, g, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hpair : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) Y) := fun i j hij =>
    (hindep.indepFun hij).comp hg_meas hg_meas
  have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i =>
    (hident i).comp hg_meas
  have hslln := ProbabilityTheory.strong_law_ae_real Y hint hpair hidentY
  have hint_eq : μ[Y 0] = trueCDF X μ c := by
    have hY_ind : Y 0 = ({ω | X 0 ω ≤ c}).indicator (fun _ => (1 : ℝ)) := by
      ext ω
      simp [Y, g, Set.indicator]
    have hmeas_set : MeasurableSet {ω | X 0 ω ≤ c} := hmeas 0 measurableSet_Iic
    rw [hY_ind, integral_indicator_const _ hmeas_set, smul_eq_mul, mul_one,
      Measure.real, trueCDF]
  rw [hint_eq] at hslln
  filter_upwards [hslln] with ω hω
  have heq : (fun n => empiricalCDF X n ω c) = (fun n => (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) := by
    ext n
    simp [empiricalCDF, Y, g, div_eq_mul_inv, mul_comm]
  rwa [heq]

/-- SLLN applied to `fun i ω => if X i ω < c then 1 else 0`. -/
private lemma slln_lt (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmeas : ∀ n, Measurable (X n)) (c : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalLeftCDF X n ω c) atTop (𝓝 (leftCDF X μ c)) := by
  let g : ℝ → ℝ := fun r => if r < c then (1 : ℝ) else 0
  have hg_meas : Measurable g :=
    measurable_const.ite measurableSet_Iio measurable_const
  let Y : ℕ → Ω → ℝ := fun i ω => g (X i ω)
  have hint : Integrable (Y 0) μ := by
    refine Integrable.of_bound (hg_meas.comp (hmeas 0)).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    simp only [Y, g, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hpair : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) Y) := fun i j hij =>
    (hindep.indepFun hij).comp hg_meas hg_meas
  have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i =>
    (hident i).comp hg_meas
  have hslln := ProbabilityTheory.strong_law_ae_real Y hint hpair hidentY
  have hint_eq : μ[Y 0] = leftCDF X μ c := by
    have hY_ind : Y 0 = ({ω | X 0 ω < c}).indicator (fun _ => (1 : ℝ)) := by
      ext ω
      simp [Y, g, Set.indicator]
    have hmeas_set : MeasurableSet {ω | X 0 ω < c} := hmeas 0 measurableSet_Iio
    rw [hY_ind, integral_indicator_const _ hmeas_set, smul_eq_mul, mul_one,
      Measure.real, leftCDF]
  rw [hint_eq] at hslln
  filter_upwards [hslln] with ω hω
  have heq : (fun n => empiricalLeftCDF X n ω c) =
      (fun n => (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) := by
    ext n
    simp [empiricalLeftCDF, Y, g, div_eq_mul_inv, mul_comm]
  rwa [heq]

/-- Uniform sandwich bound: if on a quantile grid of size `m ≥ 2` both `F_n(t_k)` and `F_n⁻(t_k)`
are within `δ` of `F(t_k)` and `F⁻(t_k)`, then `|F_n(x) - F(x)| ≤ δ + 1 / m` for all `x : ℝ`. -/
private lemma uniform_bound_of_grid (X : ℕ → Ω → ℝ) (hmeas : Measurable (X 0))
    {m : ℕ} (hm : 2 ≤ m) {n : ℕ} {ω : Ω} {δ : ℝ} (hδ : 0 ≤ δ)
    (hle : ∀ k ∈ Finset.Ico 1 m,
      |empiricalCDF X n ω (quantile X μ m k) - trueCDF X μ (quantile X μ m k)| ≤ δ)
    (hlt : ∀ k ∈ Finset.Ico 1 m,
      |empiricalLeftCDF X n ω (quantile X μ m k) - leftCDF X μ (quantile X μ m k)| ≤ δ)
    (x : ℝ) :
    |empiricalCDF X n ω x - trueCDF X μ x| ≤ δ + 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℕ → ℝ := quantile X μ m
  -- Either `x < t 1`, or `t (m - 1) ≤ x`, or `t k ≤ x < t (k + 1)` for some `1 ≤ k < m - 1`.
  have htrich : x < t 1 ∨ t (m - 1) ≤ x ∨ ∃ k ∈ Finset.Ico 1 (m - 1), t k ≤ x ∧ x < t (k + 1) := by
    by_cases h1 : x < t 1
    · exact Or.inl h1
    · push Not at h1
      by_cases hm1 : t (m - 1) ≤ x
      · exact Or.inr (Or.inl hm1)
      · push Not at hm1
        right; right
        -- Take the largest `k ∈ Ico 1 m` with `t k ≤ x`.
        let S : Finset ℕ := (Finset.Ico 1 m).filter (fun k => t k ≤ x)
        have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, h1⟩⟩
        let k := S.max' hS_ne
        have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
        have hk_ico : k ∈ Finset.Ico 1 m := (Finset.mem_filter.mp hk_mem).1
        have hk_le : t k ≤ x := (Finset.mem_filter.mp hk_mem).2
        have hk_lt : k < m - 1 := by
          have h1' := (Finset.mem_Ico.mp hk_ico).2
          by_contra hge
          have hkeq : k = m - 1 := by omega
          exact not_lt.mpr (hkeq ▸ hk_le) hm1
        have hk1_gt : x < t (k + 1) := by
          by_contra hle'
          push Not at hle'
          have hk1_S : k + 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hle'⟩
          have := Finset.le_max' S (k + 1) hk1_S
          omega
        exact ⟨k, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk_ico).1, hk_lt⟩, hk_le, hk1_gt⟩
  rw [abs_le]
  rcases htrich with hx_lt | hx_ge | ⟨k, hk_ico, hkx, hxk1⟩
  · -- Case A: `x < t 1`.
    have h1_mem : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hFt1 : leftCDF X μ (t 1) ≤ 1 / (m : ℝ) := by
      simpa using leftCDF_quantile_le (μ := μ) X hmeas le_rfl (by omega : 1 < m)
    have hFn_le : empiricalCDF X n ω x ≤ empiricalLeftCDF X n ω (t 1) :=
      empiricalCDF_le_empiricalLeftCDF_of_lt X n ω hx_lt
    have hF_le : trueCDF X μ x ≤ leftCDF X μ (t 1) :=
      trueCDF_le_leftCDF_of_lt X hx_lt
    have h1 := (abs_le.mp (hlt 1 h1_mem)).2
    have hFn0 := empiricalCDF_nonneg X n ω x
    have hF0 := trueCDF_nonneg (μ := μ) X x
    constructor <;> linarith
  · -- Case B: `t (m - 1) ≤ x`.
    have hm1_mem : m - 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hFtm1 : 1 - 1 / (m : ℝ) ≤ trueCDF X μ (t (m - 1)) := by
      have h := le_trueCDF_quantile (μ := μ) X hmeas (by omega : m - 1 < m)
      have heq : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        field_simp [hm_pos.ne']
      linarith
    have hFn_ge : empiricalCDF X n ω (t (m - 1)) ≤ empiricalCDF X n ω x :=
      empiricalCDF_mono X n ω hx_ge
    have hF_ge : trueCDF X μ (t (m - 1)) ≤ trueCDF X μ x :=
      trueCDF_mono (μ := μ) X hx_ge
    have h1 := (abs_le.mp (hle (m - 1) hm1_mem)).1
    have hFn1 := empiricalCDF_le_one X n ω x
    have hF1 := trueCDF_le_one (μ := μ) X x
    constructor <;> linarith
  · -- Case C: `t k ≤ x < t (k + 1)`.
    have hk_bounds := Finset.mem_Ico.mp hk_ico
    have hk_mem : k ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨hk_bounds.1, by omega⟩
    have hk1_mem : k + 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hFk : (k : ℝ) / (m : ℝ) ≤ trueCDF X μ (t k) :=
      le_trueCDF_quantile (μ := μ) X hmeas (by omega)
    have hFk1 : leftCDF X μ (t (k + 1)) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) :=
      leftCDF_quantile_le (μ := μ) X hmeas (by omega) (by omega)
    have hFn_ge : empiricalCDF X n ω (t k) ≤ empiricalCDF X n ω x :=
      empiricalCDF_mono X n ω hkx
    have hFn_le : empiricalCDF X n ω x ≤ empiricalLeftCDF X n ω (t (k + 1)) :=
      empiricalCDF_le_empiricalLeftCDF_of_lt X n ω hxk1
    have hF_ge : trueCDF X μ (t k) ≤ trueCDF X μ x :=
      trueCDF_mono (μ := μ) X hkx
    have hF_le : trueCDF X μ x ≤ leftCDF X μ (t (k + 1)) :=
      trueCDF_le_leftCDF_of_lt X hxk1
    have h1 := (abs_le.mp (hle k hk_mem)).1
    have h2 := (abs_le.mp (hlt (k + 1) hk1_mem)).2
    have hdiff : ((k + 1 : ℕ) : ℝ) / (m : ℝ) - (k : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
      push_cast
      field_simp [hm_pos.ne']
      ring
    constructor <;> linarith

end Helpers

end GlivenkoCantelli

public section

namespace GlivenkoCantelli

/-- **Glivenko–Cantelli theorem** (uniform convergence form): for an i.i.d. sequence of real
random variables `X : ℕ → Ω → ℝ` on a probability space `(Ω, μ)`, almost surely the empirical
CDF converges uniformly on `ℝ` to the true CDF. -/
theorem glivenko_cantelli_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmeas : ∀ n, Measurable (X n)) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
      |empiricalCDF X n ω x - trueCDF X μ x| ≤ ε := by
  have hall_le : ∀ᵐ ω ∂μ, ∀ p : ℕ × ℕ,
      Tendsto (fun n => empiricalCDF X n ω (quantile X μ p.1 p.2)) atTop
        (𝓝 (trueCDF X μ (quantile X μ p.1 p.2))) := by
    rw [ae_all_iff]
    intro p
    exact slln_le X hindep hident hmeas (quantile X μ p.1 p.2)
  have hall_lt : ∀ᵐ ω ∂μ, ∀ p : ℕ × ℕ,
      Tendsto (fun n => empiricalLeftCDF X n ω (quantile X μ p.1 p.2)) atTop
        (𝓝 (leftCDF X μ (quantile X μ p.1 p.2))) := by
    rw [ae_all_iff]
    intro p
    exact slln_lt X hindep hident hmeas (quantile X μ p.1 p.2)
  filter_upwards [hall_le, hall_lt] with ω hω_le hω_lt
  intro ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (2 / ε)
  set m : ℕ := max m0 2
  have hm2 : 2 ≤ m := le_max_right m0 2
  have hm_inv : 1 / (m : ℝ) < ε / 2 := by
    have hm_gt : 2 / ε < (m : ℝ) := lt_of_lt_of_le hm0 (Nat.cast_le.mpr (le_max_left m0 2))
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m)]
    have := (div_lt_iff₀ hε).mp hm_gt
    linarith
  -- For each `k ∈ Ico 1 m`, both `empiricalCDF` and `empiricalLeftCDF` at `t_k` are eventually
  -- within `ε / 2`.
  have hev : ∀ k ∈ Finset.Ico 1 m, ∃ N_k : ℕ, ∀ n ≥ N_k,
      |empiricalCDF X n ω (quantile X μ m k) - trueCDF X μ (quantile X μ m k)| ≤ ε / 2 ∧
      |empiricalLeftCDF X n ω (quantile X μ m k) - leftCDF X μ (quantile X μ m k)| ≤ ε / 2 := by
    intro k _
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hω_le (m, k))) (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hω_lt (m, k))) (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun n hn => ⟨?_, ?_⟩⟩
    · exact le_of_lt (by simpa [Real.dist_eq] using hN₁ n (le_trans (le_max_left _ _) hn))
    · exact le_of_lt (by simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn))
  classical
  choose N_fn hN_fn using hev
  let N : ℕ := (Finset.Ico 1 m).attach.sup fun k => N_fn k.1 k.2
  refine ⟨N, fun n hn x => ?_⟩
  have hle_grid : ∀ k ∈ Finset.Ico 1 m,
      |empiricalCDF X n ω (quantile X μ m k) - trueCDF X μ (quantile X μ m k)| ≤ ε / 2 := by
    intro k hk
    have hNk : N_fn k hk ≤ N := Finset.le_sup (f := fun j : {k // k ∈ Finset.Ico 1 m} => N_fn j.1 j.2)
      (Finset.mem_attach _ ⟨k, hk⟩)
    exact (hN_fn k hk n (le_trans hNk hn)).1
  have hlt_grid : ∀ k ∈ Finset.Ico 1 m,
      |empiricalLeftCDF X n ω (quantile X μ m k) - leftCDF X μ (quantile X μ m k)| ≤ ε / 2 := by
    intro k hk
    have hNk : N_fn k hk ≤ N := Finset.le_sup (f := fun j : {k // k ∈ Finset.Ico 1 m} => N_fn j.1 j.2)
      (Finset.mem_attach _ ⟨k, hk⟩)
    exact (hN_fn k hk n (le_trans hNk hn)).2
  have hbound := uniform_bound_of_grid (μ := μ) X (hmeas 0) hm2 (by linarith) hle_grid hlt_grid x
  linarith

/-- **Glivenko–Cantelli theorem** (supremum norm form): for an i.i.d. sequence of real random
variables `X : ℕ → Ω → ℝ` on a probability space `(Ω, μ)`, almost surely
`⨆ x : ℝ, |empiricalCDF X n ω x - trueCDF X μ x| → 0` as `n → ∞`. -/
theorem glivenko_cantelli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmeas : ∀ n, Measurable (X n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ⨆ x : ℝ, |empiricalCDF X n ω x - trueCDF X μ x|) atTop (𝓝 0) := by
  filter_upwards [glivenko_cantelli_uniform X hindep hident hmeas] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hω (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hnonneg : 0 ≤ ⨆ x : ℝ, |empiricalCDF X n ω x - trueCDF X μ x| :=
    Real.iSup_nonneg fun x => abs_nonneg _
  have hle : (⨆ x : ℝ, |empiricalCDF X n ω x - trueCDF X μ x|) ≤ ε / 2 :=
    ciSup_le fun x => hN n hn x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

end GlivenkoCantelli

end
