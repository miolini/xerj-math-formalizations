module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Monotone

/-!
# Skorokhod's Representation Theorem

This file formalizes Skorokhod's representation theorem on `ℝ`:
for a sequence of probability measures `μ_n` converging weakly to a probability measure `μ` on `ℝ`
(or equivalently whose CDFs `F_n(x)` converge to `F(x)` at every continuity point of `F`),
the quantile functions `X_n(u) = inf {x ∈ ℝ | F_n(x) ≥ u}` and `X(u) = inf {x ∈ ℝ | F(x) ≥ u}`
on `((0, 1), Lebesgue)` satisfy:
1. `(X_n)_# Lebesgue = μ_n` and `X_# Lebesgue = μ`,
2. `X_n(u) → X(u)` as `n → ∞` for almost every `u ∈ (0, 1)` (specifically, at every continuity
   point of `X`, whose complement in `(0, 1)` is countable).

## Main declarations

* `SkorokhodRepresentation.unitIntervalMeasure`: Lebesgue measure restricted to `(0, 1)`.
* `SkorokhodRepresentation.quantile`: the generalized inverse / quantile function of a measure on `ℝ`.
* `SkorokhodRepresentation.map_quantile_unitIntervalMeasure`: the pushforward of Lebesgue measure
  on `(0, 1)` under `quantile μ` equals `μ`.
* `SkorokhodRepresentation.cdf_tendsto_of_weak_tendsto`: weak convergence of probability measures
  on `ℝ` implies pointwise convergence of CDFs at continuity points.
* `SkorokhodRepresentation.skorokhod_representation_of_cdf`: Skorokhod's representation theorem
  from CDF convergence at continuity points.
* `SkorokhodRepresentation.skorokhod_representation`: Skorokhod's representation theorem for
  weakly convergent sequences of probability measures on `ℝ`.
-/

open MeasureTheory Filter Topology ProbabilityTheory Set

namespace SkorokhodRepresentation

public section

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

instance isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by simp [unitIntervalMeasure, Real.volume_Ioo]⟩

/-- The generalized inverse (quantile function) of a probability measure `μ` on `ℝ`:
for `u ∈ (0, 1)`, `quantile μ u = inf {x ∈ ℝ | u ≤ cdf μ x}`, and `0` outside `(0, 1)`. -/
noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} else 0

lemma quantile_eq_sInf {μ : Measure ℝ} {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    quantile μ u = sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} := by
  simp [quantile, hu]

lemma quantile_bddBelow (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    BddBelow {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} := by
  have hbot := ProbabilityTheory.tendsto_cdf_atBot μ
  rw [tendsto_order] at hbot
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hbot.2 u hu.1)
  refine ⟨M, fun x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  exact absurd hx (not_le.mpr (hM x (le_of_lt hlt)))

lemma quantile_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}.Nonempty := by
  have htop := ProbabilityTheory.tendsto_cdf_atTop μ
  rw [tendsto_order] at htop
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htop.1 u hu.2)
  exact ⟨M, (hM M le_rfl).le⟩

lemma le_cdf_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    u ≤ ProbabilityTheory.cdf μ (quantile μ u) := by
  rw [quantile_eq_sInf hu]
  set q := sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}
  have hbdd := quantile_bddBelow μ hu
  have hne := quantile_nonempty μ hu
  have hseq : ∀ n : ℕ, ∃ x : ℝ, u ≤ ProbabilityTheory.cdf μ x ∧ x < q + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, hx_mem, hx_lt⟩ := Real.lt_sInf_add_pos hne hpos
    exact ⟨x, hx_mem, hx_lt⟩
  choose x hx_mem hx_lt using hseq
  have hle : ∀ n : ℕ, u ≤ ProbabilityTheory.cdf μ (q + 1 / ((n : ℝ) + 1)) := fun n =>
    le_trans (hx_mem n) (ProbabilityTheory.monotone_cdf μ (le_of_lt (hx_lt n)))
  have htend_arg : Tendsto (fun n : ℕ => q + 1 / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici q] q) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    · simp only [Set.mem_Ici, le_add_iff_nonneg_right]
      positivity
  have hrc := (ProbabilityTheory.cdf μ).right_continuous q
  exact ge_of_tendsto (hrc.tendsto.comp htend_arg) (Eventually.of_forall hle)

lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {u x : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    quantile μ u ≤ x ↔ u ≤ ProbabilityTheory.cdf μ x := by
  constructor
  · intro hle
    exact le_trans (le_cdf_quantile μ hu) (ProbabilityTheory.monotone_cdf μ hle)
  · intro hle
    rw [quantile_eq_sInf hu]
    exact csInf_le (quantile_bddBelow μ hu) hle

lemma lt_quantile_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {u x : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    x < quantile μ u ↔ ProbabilityTheory.cdf μ x < u := by
  rw [← not_le, ← not_le, quantile_le_iff μ hu]

lemma monotoneOn_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MonotoneOn (quantile μ) (Set.Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  rw [quantile_le_iff μ hu]
  exact le_trans huv (le_cdf_quantile μ hv)

lemma measurable_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (quantile μ) := by
  refine measurable_of_Iic fun x => ?_
  have hpre : quantile μ ⁻¹' Set.Iic x =
      (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf μ x)) ∪
        (if 0 ≤ x then (Set.Ioo (0 : ℝ) 1)ᶜ else ∅) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · by_cases hx : 0 ≤ x
      · simp [hu, hx, quantile_le_iff μ hu]
      · simp [hu, hx, quantile_le_iff μ hu]
    · have hq0 : quantile μ u = 0 := by simp [quantile, hu]
      by_cases hx : 0 ≤ x
      · simp [hu, hx, hq0]
      · simp [hu, hx, hq0]
  rw [hpre]
  refine (measurableSet_Ioo.inter measurableSet_Iic).union ?_
  split_ifs
  · exact measurableSet_Ioo.compl
  · exact MeasurableSet.empty

private lemma volume_Ioo_inter_Iic {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c) = ENNReal.ofReal c := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have h_empty : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (0 : ℝ) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, h2⟩
      linarith
    rw [h_empty, measure_empty, ENNReal.ofReal_zero]
  · rcases eq_or_lt_of_le hc1 with rfl | hc_lt
    · have h_eq : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, and_iff_left_iff_imp]
        intro hy
        exact le_of_lt hy.2
      rw [h_eq, Real.volume_Ioo, sub_zero]
    · have h_eq : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c = Set.Ioc 0 c := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_of_le_of_lt h2 hc_lt⟩, h2⟩⟩
      rw [h_eq, Real.volume_Ioc, sub_zero]

/-- The pushforward of Lebesgue measure on `(0, 1)` under `quantile μ` equals `μ`. -/
theorem map_quantile_unitIntervalMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.map (quantile μ) unitIntervalMeasure = μ := by
  have : IsProbabilityMeasure (Measure.map (quantile μ) unitIntervalMeasure) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quantile μ).aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ (DFunLike.ext _ _ fun x => ?_)
  have h1 : ENNReal.ofReal (ProbabilityTheory.cdf (Measure.map (quantile μ) unitIntervalMeasure) x) =
      ENNReal.ofReal (ProbabilityTheory.cdf μ x) := by
    rw [ProbabilityTheory.ofReal_cdf,
      Measure.map_apply (measurable_quantile μ) measurableSet_Iic,
      unitIntervalMeasure, Measure.restrict_apply (measurableSet_Iic.preimage (measurable_quantile μ))]
    have hset : quantile μ ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf μ x) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
      constructor
      · rintro ⟨hle, hu⟩
        exact ⟨hu, (quantile_le_iff μ hu).mp hle⟩
      · rintro ⟨hu, hle⟩
        exact ⟨(quantile_le_iff μ hu).mpr hle, hu⟩
    rw [hset, volume_Ioo_inter_Iic (ProbabilityTheory.cdf_nonneg μ x)
      (ProbabilityTheory.cdf_le_one μ x), ProbabilityTheory.ofReal_cdf]
  exact (ENNReal.ofReal_eq_ofReal_iff (ProbabilityTheory.cdf_nonneg _ x)
    (ProbabilityTheory.cdf_nonneg μ x)).mp h1

private noncomputable def bumpLeft (a δ : ℝ) (_hδ : 0 < δ) :
    BoundedContinuousFunction ℝ ℝ where
  toFun t := max 0 (min 1 (1 - (t - a) / δ))
  continuous_toFun :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_id.sub continuous_const).div_const δ)))
  map_bounded' := by
    refine ⟨1, fun x y => ?_⟩
    have hx0 : 0 ≤ max 0 (min 1 (1 - (x - a) / δ)) := le_max_left _ _
    have hx1 : max 0 (min 1 (1 - (x - a) / δ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hy0 : 0 ≤ max 0 (min 1 (1 - (y - a) / δ)) := le_max_left _ _
    have hy1 : max 0 (min 1 (1 - (y - a) / δ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

private lemma bumpLeft_nonneg (a δ : ℝ) (hδ : 0 < δ) (t : ℝ) : 0 ≤ bumpLeft a δ hδ t :=
  le_max_left _ _

private lemma bumpLeft_le_one (a δ : ℝ) (hδ : 0 < δ) (t : ℝ) : bumpLeft a δ hδ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma bumpLeft_eq_one_of_le (a δ : ℝ) (hδ : 0 < δ) {t : ℝ} (ht : t ≤ a) :
    bumpLeft a δ hδ t = 1 := by
  change max 0 (min 1 (1 - (t - a) / δ)) = 1
  have h1 : 1 ≤ 1 - (t - a) / δ := by
    have : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma bumpLeft_eq_zero_of_ge (a δ : ℝ) (hδ : 0 < δ) {t : ℝ} (ht : a + δ ≤ t) :
    bumpLeft a δ hδ t = 0 := by
  change max 0 (min 1 (1 - (t - a) / δ)) = 0
  have h0 : 1 - (t - a) / δ ≤ 0 := by
    have : 1 ≤ (t - a) / δ := (one_le_div hδ).mpr (by linarith)
    linarith
  rw [min_eq_right (le_trans h0 zero_le_one), max_eq_left h0]

private lemma cdf_le_integral_bumpLeft (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a δ : ℝ) (hδ : 0 < δ) :
    ProbabilityTheory.cdf ν a ≤ ∫ t, bumpLeft a δ hδ t ∂ν := by
  rw [ProbabilityTheory.cdf_eq_real]
  have hint : Integrable (bumpLeft a δ hδ) ν := (bumpLeft a δ hδ).integrable ν
  have hind : Integrable (Set.indicator (Set.Iic a) (fun _ => (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hle : Set.indicator (Set.Iic a) (fun _ => (1 : ℝ)) ≤ bumpLeft a δ hδ := by
    intro t
    by_cases ht : t ≤ a
    · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr ht), bumpLeft_eq_one_of_le a δ hδ ht,
        le_refl]
    · simp only [Set.indicator_of_notMem (Set.mem_Iic.not.mpr ht)]
      exact bumpLeft_nonneg a δ hδ t
  calc
    ν.real (Set.Iic a) = ∫ t, Set.indicator (Set.Iic a) (fun _ => (1 : ℝ)) t ∂ν := by
      simp [integral_indicator measurableSet_Iic, measureReal_def]
    _ ≤ ∫ t, bumpLeft a δ hδ t ∂ν := integral_mono hind hint hle

private lemma integral_bumpLeft_le_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a δ : ℝ) (hδ : 0 < δ) :
    ∫ t, bumpLeft a δ hδ t ∂ν ≤ ProbabilityTheory.cdf ν (a + δ) := by
  rw [ProbabilityTheory.cdf_eq_real]
  have hint : Integrable (bumpLeft a δ hδ) ν := (bumpLeft a δ hδ).integrable ν
  have hind : Integrable (Set.indicator (Set.Iic (a + δ)) (fun _ => (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hle : (bumpLeft a δ hδ : ℝ → ℝ) ≤ Set.indicator (Set.Iic (a + δ)) (fun _ => (1 : ℝ)) := by
    intro t
    by_cases ht : t ≤ a + δ
    · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr ht)]
      exact bumpLeft_le_one a δ hδ t
    · simp only [Set.indicator_of_notMem (Set.mem_Iic.not.mpr ht)]
      rw [bumpLeft_eq_zero_of_ge a δ hδ (le_of_not_ge ht)]
  calc
    ∫ t, bumpLeft a δ hδ t ∂ν ≤ ∫ t, Set.indicator (Set.Iic (a + δ)) (fun _ => (1 : ℝ)) t ∂ν :=
      integral_mono hint hind hle
    _ = ν.real (Set.Iic (a + δ)) := by
      simp [integral_indicator measurableSet_Iic, measureReal_def]

/-- Weak convergence of probability measures on `ℝ` implies convergence of their CDFs at every
continuity point of the limit CDF. -/
theorem cdf_tendsto_of_weak_tendsto {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hlim : Tendsto μs atTop (𝓝 μ)) {x : ℝ}
    (hcont : ContinuousAt (ProbabilityTheory.cdf (μ : Measure ℝ)) x) :
    Tendsto (fun n => ProbabilityTheory.cdf (μs n : Measure ℝ) x) atTop
      (𝓝 (ProbabilityTheory.cdf (μ : Measure ℝ) x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (ε / 2) (half_pos hε)
  let δ' := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have h_hi_bound : ProbabilityTheory.cdf (μ : Measure ℝ) (x + δ') <
      ProbabilityTheory.cdf (μ : Measure ℝ) x + ε / 2 := by
    have hdist : dist (x + δ') x < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ'_pos]
      exact half_lt_self hδ_pos
    have hc := hδ hdist
    rw [Real.dist_eq, abs_lt] at hc
    linarith
  have h_lo_bound : ProbabilityTheory.cdf (μ : Measure ℝ) x - ε / 2 <
      ProbabilityTheory.cdf (μ : Measure ℝ) (x - δ') := by
    have hdist : dist (x - δ') x < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ'_pos]
      exact half_lt_self hδ_pos
    have hc := hδ hdist
    rw [Real.dist_eq, abs_lt] at hc
    linarith
  have htend := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
  have htend_hi := Metric.tendsto_atTop.mp (htend (bumpLeft x δ' hδ'_pos)) (ε / 2) (half_pos hε)
  have htend_lo := Metric.tendsto_atTop.mp (htend (bumpLeft (x - δ') δ' hδ'_pos)) (ε / 2)
    (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := htend_hi
  obtain ⟨N₂, hN₂⟩ := htend_lo
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have h2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have h_upper : ProbabilityTheory.cdf (μs n : Measure ℝ) x <
      ProbabilityTheory.cdf (μ : Measure ℝ) x + ε := by
    have h_a : ProbabilityTheory.cdf (μs n : Measure ℝ) x ≤
        ∫ t, bumpLeft x δ' hδ'_pos t ∂(μs n : Measure ℝ) :=
      cdf_le_integral_bumpLeft (μs n : Measure ℝ) x δ' hδ'_pos
    have h_b : ∫ t, bumpLeft x δ' hδ'_pos t ∂(μ : Measure ℝ) ≤
        ProbabilityTheory.cdf (μ : Measure ℝ) (x + δ') :=
      integral_bumpLeft_le_cdf (μ : Measure ℝ) x δ' hδ'_pos
    linarith
  have h_lower : ProbabilityTheory.cdf (μ : Measure ℝ) x - ε <
      ProbabilityTheory.cdf (μs n : Measure ℝ) x := by
    have h_a : ProbabilityTheory.cdf (μ : Measure ℝ) (x - δ') ≤
        ∫ t, bumpLeft (x - δ') δ' hδ'_pos t ∂(μ : Measure ℝ) :=
      cdf_le_integral_bumpLeft (μ : Measure ℝ) (x - δ') δ' hδ'_pos
    have h_b : ∫ t, bumpLeft (x - δ') δ' hδ'_pos t ∂(μs n : Measure ℝ) ≤
        ProbabilityTheory.cdf (μs n : Measure ℝ) x := by
      simpa [sub_add_cancel] using
        integral_bumpLeft_le_cdf (μs n : Measure ℝ) (x - δ') δ' hδ'_pos
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, ContinuousAt (ProbabilityTheory.cdf μ) x := by
  by_contra hnone
  push Not at hnone
  have hsub : Set.Ioo a b ⊆ {x : ℝ | ¬ ContinuousAt (ProbabilityTheory.cdf μ) x} :=
    fun x hx => hnone x hx
  have hcount : (Set.Ioo a b).Countable :=
    (ProbabilityTheory.monotone_cdf μ).countable_not_continuousAt.mono hsub
  have hzero : volume (Set.Ioo a b) = 0 := hcount.measure_zero volume
  rw [Real.volume_Ioo] at hzero
  have hpos : (0 : ENNReal) < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hpos.ne' hzero

/-- At every continuity point `u ∈ (0, 1)` of `quantile μ`, `quantile (μs n) u → quantile μ u`
whenever the CDFs `cdf (μs n)` converge to `cdf μ` at all continuity points of `cdf μ`. -/
theorem skorokhod_tendsto_at_continuousAt {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ]
    (hcdf : ∀ x, ContinuousAt (ProbabilityTheory.cdf μ) x →
      Tendsto (fun n => ProbabilityTheory.cdf (μs n) x) atTop
        (𝓝 (ProbabilityTheory.cdf μ x)))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hu_cont : ContinuousAt (quantile μ) u) :
    Tendsto (fun n => quantile (μs n) u) atTop (𝓝 (quantile μ u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x₁, hx₁_mem, hx₁_cont⟩ :=
    exists_continuousAt_cdf_in_Ioo μ (sub_lt_self (quantile μ u) hε)
  have hx₁_lt : ProbabilityTheory.cdf μ x₁ < u := (lt_quantile_iff μ hu).mp hx₁_mem.2
  have htend₁ := Metric.tendsto_atTop.mp (hcdf x₁ hx₁_cont)
    (u - ProbabilityTheory.cdf μ x₁) (sub_pos.mpr hx₁_lt)
  obtain ⟨N₁, hN₁⟩ := htend₁
  rw [Metric.continuousAt_iff] at hu_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := hu_cont (ε / 2) (half_pos hε)
  let v := min ((u + 1) / 2) (u + δ / 2)
  have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · exact lt_min (by linarith [hu.1, hu.2]) (by linarith [hu.1])
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hu.2])
  have huv : u < v := lt_min (by linarith [hu.2]) (by linarith)
  have hv_dist : dist v u < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huv)]
    have : v - u ≤ δ / 2 := by
      have := min_le_right ((u + 1) / 2) (u + δ / 2)
      linarith
    linarith
  have hqv_lt : quantile μ v < quantile μ u + ε := by
    have hq_dist := hδ hv_dist
    rw [Real.dist_eq, abs_lt] at hq_dist
    linarith
  obtain ⟨x₂, hx₂_mem, hx₂_cont⟩ := exists_continuousAt_cdf_in_Ioo μ hqv_lt
  have hx₂_ge : v ≤ ProbabilityTheory.cdf μ x₂ :=
    (quantile_le_iff μ hv_mem).mp (le_of_lt hx₂_mem.1)
  have h_u_lt_cdf₂ : u < ProbabilityTheory.cdf μ x₂ := lt_of_lt_of_le huv hx₂_ge
  have htend₂ := Metric.tendsto_atTop.mp (hcdf x₂ hx₂_cont)
    (ProbabilityTheory.cdf μ x₂ - u) (sub_pos.mpr h_u_lt_cdf₂)
  obtain ⟨N₂, hN₂⟩ := htend₂
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have h2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have h_cdf₁_lt : ProbabilityTheory.cdf (μs n) x₁ < u := by linarith
  have h_u_le_cdf₂ : u ≤ ProbabilityTheory.cdf (μs n) x₂ := by linarith
  have hq_lower : quantile μ u - ε < quantile (μs n) u :=
    lt_trans hx₁_mem.1 ((lt_quantile_iff (μs n) hu).mpr h_cdf₁_lt)
  have hq_upper : quantile (μs n) u < quantile μ u + ε :=
    lt_of_le_of_lt ((quantile_le_iff (μs n) hu).mpr h_u_le_cdf₂) hx₂_mem.2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Skorokhod's representation theorem** (CDF form):
if `μs n` and `μ` are probability measures on `ℝ` such that `cdf (μs n) x → cdf μ x` at every
continuity point `x` of `cdf μ`, then `quantile (μs n)` has law `μs n`, `quantile μ` has law `μ`,
and `quantile (μs n) u → quantile μ u` for Lebesgue-almost every `u ∈ (0, 1)`. -/
theorem skorokhod_representation_of_cdf {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ]
    (hcdf : ∀ x, ContinuousAt (ProbabilityTheory.cdf μ) x →
      Tendsto (fun n => ProbabilityTheory.cdf (μs n) x) atTop
        (𝓝 (ProbabilityTheory.cdf μ x))) :
    (∀ n, Measure.map (quantile (μs n)) unitIntervalMeasure = μs n) ∧
    Measure.map (quantile μ) unitIntervalMeasure = μ ∧
    (∀ᵐ u ∂unitIntervalMeasure,
      Tendsto (fun n => quantile (μs n) u) atTop (𝓝 (quantile μ u))) := by
  refine ⟨fun n => map_quantile_unitIntervalMeasure (μs n),
    map_quantile_unitIntervalMeasure μ, ?_⟩
  have hcount : ({u ∈ Set.Ioo (0 : ℝ) 1 |
      ¬ ContinuousWithinAt (quantile μ) (Set.Ioo (0 : ℝ) 1) u}).Countable :=
    (monotoneOn_quantile μ).countable_not_continuousWithinAt
  have hae_not_mem : ∀ᵐ u ∂volume, u ∉ {u ∈ Set.Ioo (0 : ℝ) 1 |
      ¬ ContinuousWithinAt (quantile μ) (Set.Ioo (0 : ℝ) 1) u} :=
    hcount.ae_notMem volume
  have hae_restrict : ∀ᵐ u ∂unitIntervalMeasure, u ∈ Set.Ioo (0 : ℝ) 1 ∧
      u ∉ {u ∈ Set.Ioo (0 : ℝ) 1 |
        ¬ ContinuousWithinAt (quantile μ) (Set.Ioo (0 : ℝ) 1) u} := by
    rw [unitIntervalMeasure, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_not_mem] with u hu hmem
    exact ⟨hmem, hu⟩
  filter_upwards [hae_restrict] with u ⟨hu_mem, hu_not_discont⟩
  have hcw : ContinuousWithinAt (quantile μ) (Set.Ioo (0 : ℝ) 1) u := by
    by_contra hnot
    exact hu_not_discont ⟨hu_mem, hnot⟩
  have hca : ContinuousAt (quantile μ) u := hcw.continuousAt (isOpen_Ioo.mem_nhds hu_mem)
  exact skorokhod_tendsto_at_continuousAt hcdf hu_mem hca

/-- **Skorokhod's representation theorem** on `ℝ`:
for any sequence of probability measures `μs n` converging weakly to `μ` on `ℝ`, there exist
measurable random variables `X n` and `X` on `((0, 1), Lebesgue)` such that `X n` has law `μs n`,
`X` has law `μ`, and `X n → X` almost surely. -/
theorem skorokhod_representation {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hlim : Tendsto μs atTop (𝓝 μ)) :
    ∃ (X : ℕ → ℝ → ℝ) (X_lim : ℝ → ℝ),
      (∀ n, Measurable (X n)) ∧
      Measurable X_lim ∧
      (∀ n, Measure.map (X n) unitIntervalMeasure = (μs n : Measure ℝ)) ∧
      Measure.map X_lim unitIntervalMeasure = (μ : Measure ℝ) ∧
      (∀ᵐ u ∂unitIntervalMeasure, Tendsto (fun n => X n u) atTop (𝓝 (X_lim u))) := by
  refine ⟨fun n => quantile (μs n : Measure ℝ), quantile (μ : Measure ℝ),
    fun n => measurable_quantile (μs n : Measure ℝ),
    measurable_quantile (μ : Measure ℝ), ?_⟩
  exact skorokhod_representation_of_cdf (fun _ hx => cdf_tendsto_of_weak_tendsto hlim hx)

end

end SkorokhodRepresentation
