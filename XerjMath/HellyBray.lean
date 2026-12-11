/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.Compact

/-!
# Helly–Bray Theorem

This file formalizes the **Helly–Bray theorem** (Xerj Math `Q5709171`, MSC 60B10):
a sequence of probability measures `μ n` on `ℝ` converges weakly to a probability
measure `ν` on `ℝ` if and only if their cumulative distribution functions
`Fₙ(x) = (μ n (Set.Iic x)).toReal` converge to `F(x) = (ν (Set.Iic x)).toReal`
at every continuity point `x` of `F`.

## Main results

- `HellyBray.helly_bray_forward`: pointwise convergence of CDFs at all continuity points
  of the limiting CDF implies convergence of `∫ g ∂(μ n) → ∫ g ∂ν` for every bounded
  continuous function `g : ℝ → ℝ`.
- `HellyBray.helly_bray_converse`: convergence of `∫ g ∂(μ n) → ∫ g ∂ν` for every bounded
  continuous function `g : ℝ → ℝ` implies pointwise convergence of CDFs at every continuity
  point of the limiting CDF.
- `HellyBray.helly_bray_iff`: the full equivalence for bounded continuous functions `ℝ → ℝ`.
- `HellyBray.helly_bray_bcf_iff`: the equivalence phrased with `BoundedContinuousFunction ℝ ℝ`.
- `HellyBray.helly_bray_probabilityMeasure_iff`: weak convergence in `ProbabilityMeasure ℝ`
  is equivalent to convergence of `ProbabilityTheory.cdf` at every continuity point.
-/

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace HellyBray

/-! ### Auxiliary lemmas -/

private lemma cdfFun_eq_cdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (fun t => (ρ (Iic t)).toReal) = fun t => ProbabilityTheory.cdf ρ t := by
  ext t
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def]

private lemma cdfFun_mono (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Monotone (fun t => (ρ (Iic t)).toReal) := by
  rw [cdfFun_eq_cdf]
  exact ProbabilityTheory.monotone_cdf ρ

private lemma cdfFun_tendsto_atBot (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Tendsto (fun t => (ρ (Iic t)).toReal) atBot (𝓝 0) := by
  rw [cdfFun_eq_cdf]
  exact ProbabilityTheory.tendsto_cdf_atBot ρ

private lemma cdfFun_tendsto_atTop (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Tendsto (fun t => (ρ (Iic t)).toReal) atTop (𝓝 1) := by
  rw [cdfFun_eq_cdf]
  exact ProbabilityTheory.tendsto_cdf_atTop ρ

private lemma exists_continuousAt_Ioo {F : ℝ → ℝ} (hF : Monotone F) {u v : ℝ} (huv : u < v) :
    ∃ x ∈ Ioo u v, ContinuousAt F x := by
  by_contra h
  push Not at h
  have hsub : Ioo u v ⊆ {x | ¬ ContinuousAt F x} := fun x hx => h x hx
  have hcount : (Ioo u v).Countable := hF.countable_not_continuousAt.mono hsub
  have hzero : volume (Ioo u v) = 0 := hcount.measure_zero volume
  rw [Real.volume_Ioo] at hzero
  have hpos : (0 : ENNReal) < ENNReal.ofReal (v - u) :=
    ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  exact (ne_of_gt hpos) hzero

private lemma measure_Ioc_toReal (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {u v : ℝ} (huv : u ≤ v) :
    (ρ (Ioc u v)).toReal = (ρ (Iic v)).toReal - (ρ (Iic u)).toReal := by
  have hdiff : Iic v \ Iic u = Ioc u v := by
    ext x
    simp
  rw [← hdiff, measure_sdiff (Iic_subset_Iic.mpr huv) measurableSet_Iic.nullMeasurableSet
    (measure_ne_top ρ _), ENNReal.toReal_sub_of_le (measure_mono (Iic_subset_Iic.mpr huv))
    (measure_ne_top ρ _)]

private lemma measure_compl_Ioc_toReal (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {a b : ℝ} (hab : a ≤ b) :
    (ρ (Ioc a b)ᶜ).toReal = (ρ (Iic a)).toReal + (1 - (ρ (Iic b)).toReal) := by
  have huniv : ρ (Ioc a b)ᶜ = 1 - ρ (Ioc a b) := by
    rw [measure_compl measurableSet_Ioc (measure_ne_top ρ _), measure_univ]
  rw [huniv, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
    ENNReal.toReal_one, measure_Ioc_toReal ρ hab]
  ring

private lemma integrable_of_continuous_bdd (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    Integrable g ρ := by
  refine Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all ρ fun x => ?_)
  simpa [Real.norm_eq_abs] using hM x

private lemma integral_indicator_one_toReal (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂ρ = (ρ s).toReal := by
  rw [MeasureTheory.integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one, measureReal_def]

/-- Partition `[a, b]` by continuity points `t 0 = a < t 1 < ... < t k = b` with mesh `< δ`. -/
private lemma exists_continuity_partition {F : ℝ → ℝ} (hF : Monotone F)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (ha : ContinuousAt F a) (hb : ContinuousAt F b) :
    ∃ (k : ℕ) (_ : 0 < k) (t : Fin (k + 1) → ℝ),
      t 0 = a ∧ t ⟨k, Nat.lt_succ_self k⟩ = b ∧
      StrictMono t ∧
      (∀ i, ContinuousAt F (t i)) ∧
      (∀ i : Fin k, t i.succ - t i.castSucc < δ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (b - a) / δ)
  have hk_pos : 0 < k := by
    have hpos : 0 < 2 * (b - a) / δ := div_pos (by linarith) hδ
    have : (0 : ℝ) < k := lt_trans hpos hk
    exact_mod_cast this
  have hstep_pos : 0 < (b - a) / k := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hk_pos)
  have hstep_lt : 2 * ((b - a) / k) < δ := by
    rw [div_lt_iff₀ hδ] at hk
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    rw [mul_div_assoc', div_lt_iff₀ hk_r]
    linarith
  have hpick : ∀ i : Fin (k + 1),
      ∃ x : ℝ, ContinuousAt F x ∧
        (i.val = 0 → x = a) ∧
        (i.val = k → x = b) ∧
        (0 < i.val → i.val < k →
          a + ((i.val : ℝ) - 1 / 4) * ((b - a) / k) < x ∧
          x < a + ((i.val : ℝ) + 1 / 4) * ((b - a) / k)) := by
    intro i
    by_cases h0 : i.val = 0
    · exact ⟨a, ha, fun _ => rfl, fun hk' => by omega, fun h => by omega⟩
    · by_cases hk' : i.val = k
      · exact ⟨b, hb, fun h => by omega, fun _ => rfl, fun _ h => by omega⟩
      · have hlt : a + ((i.val : ℝ) - 1 / 4) * ((b - a) / k) <
            a + ((i.val : ℝ) + 1 / 4) * ((b - a) / k) := by nlinarith
        obtain ⟨x, hx_mem, hx_cont⟩ := exists_continuousAt_Ioo hF hlt
        exact ⟨x, hx_cont, fun h => absurd h h0, fun h => absurd h hk',
          fun _ _ => hx_mem⟩
  choose t ht_cont ht0 htk ht_mid using hpick
  have ht_bounds : ∀ i : Fin (k + 1),
      a + ((i.val : ℝ) - 1 / 4) * ((b - a) / k) ≤ t i ∧
      t i ≤ a + ((i.val : ℝ) + 1 / 4) * ((b - a) / k) := by
    intro i
    by_cases h0 : i.val = 0
    · rw [ht0 i h0, h0]
      simp only [Nat.cast_zero, zero_sub, zero_add]
      constructor <;> nlinarith
    · by_cases hk' : i.val = k
      · rw [htk i hk', hk']
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
        have hba : (k : ℝ) * ((b - a) / k) = b - a := mul_div_cancel₀ (b - a) hk_ne
        constructor <;> nlinarith
      · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero h0
        have hi_lt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hk'
        exact ⟨le_of_lt (ht_mid i hi_pos hi_lt).1, le_of_lt (ht_mid i hi_pos hi_lt).2⟩
  have ht_step_pos : ∀ i : Fin k, t i.castSucc < t i.succ := by
    intro i
    have h1 := (ht_bounds i.castSucc).2
    have h2 := (ht_bounds i.succ).1
    have hval : ((i.succ.val : ℝ)) = (i.castSucc.val : ℝ) + 1 := by
      simp [Fin.val_succ, Fin.val_castSucc]
    rw [hval] at h2
    nlinarith
  have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht_step_pos
  have ht_mesh : ∀ i : Fin k, t i.succ - t i.castSucc < δ := by
    intro i
    have h1 := (ht_bounds i.castSucc).1
    have h2 := (ht_bounds i.succ).2
    have hval : ((i.succ.val : ℝ)) = (i.castSucc.val : ℝ) + 1 := by
      simp [Fin.val_succ, Fin.val_castSucc]
    rw [hval] at h2
    nlinarith
  exact ⟨k, hk_pos, t, ht0 0 rfl, htk ⟨k, Nat.lt_succ_self k⟩ rfl, ht_mono, ht_cont, ht_mesh⟩

/-- For a strictly increasing partition `t 0 < t 1 < ... < t k`, every `x ∈ Ioc (t 0) (t k)`
belongs to a unique subinterval `Ioc (t i) (t (i + 1))`. -/
private lemma existsUnique_mem_Ioc_partition {k : ℕ} {t : Fin (k + 1) → ℝ}
    (ht : StrictMono t) {x : ℝ} (hx : x ∈ Ioc (t 0) (t ⟨k, Nat.lt_succ_self k⟩)) :
    ∃! i : Fin k, x ∈ Ioc (t i.castSucc) (t i.succ) := by
  have hex : ∃ i : Fin k, x ∈ Ioc (t i.castSucc) (t i.succ) := by
    induction k with
    | zero =>
      simp only [Fin.mk_zero, mem_Ioc] at hx
      linarith
    | succ m ih =>
      by_cases hxm : x ≤ t ⟨m, by omega⟩
      · have hx' : x ∈ Ioc (t 0) (t ⟨m, by omega⟩) := ⟨hx.1, hxm⟩
        obtain ⟨i, hi⟩ := ih (t := fun j => t j.castSucc)
          (fun a b hab => ht (Fin.castSucc_lt_castSucc_iff.mpr hab)) hx'
        exact ⟨i.castSucc, hi⟩
      · refine ⟨⟨m, Nat.lt_succ_self m⟩, ⟨lt_of_not_ge hxm, hx.2⟩⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have h1 : t j.succ ≤ t i.castSucc := ht.monotone hle
    linarith [hj.2, hi.1]
  · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have h1 : t i.succ ≤ t j.castSucc := ht.monotone hle
    linarith [hi.2, hj.1]

/-- Smooth ramp function equal to `1` on `(-∞, a]` and `0` on `[b, ∞)` (for `a < b`). -/
private noncomputable def ramp (a b : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 ((b - t) / (b - a)))

private lemma continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

private lemma ramp_nonneg (a b t : ℝ) : 0 ≤ ramp a b t :=
  le_max_left _ _

private lemma ramp_le_one (a b t : ℝ) : ramp a b t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma abs_ramp_le_one (a b t : ℝ) : |ramp a b t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ramp_nonneg a b t], ramp_le_one a b t⟩

private lemma indicator_Iic_le_ramp {a b : ℝ} (hab : a < b) (t : ℝ) :
    (Iic a).indicator (fun _ => (1 : ℝ)) t ≤ ramp a b t := by
  by_cases ht : t ∈ Iic a
  · rw [indicator_of_mem ht]
    unfold ramp
    have h1 : 1 ≤ (b - t) / (b - a) := by
      rw [one_le_div (sub_pos.mpr hab)]
      linarith [mem_Iic.mp ht]
    rw [min_eq_left h1, max_eq_right zero_le_one]
  · rw [indicator_of_notMem ht]
    exact ramp_nonneg a b t

private lemma ramp_le_indicator_Iic {a b : ℝ} (hab : a < b) (t : ℝ) :
    ramp a b t ≤ (Iic b).indicator (fun _ => (1 : ℝ)) t := by
  by_cases ht : t ∈ Iic b
  · rw [indicator_of_mem ht]
    exact ramp_le_one a b t
  · rw [indicator_of_notMem ht]
    unfold ramp
    have h0 : (b - t) / (b - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp (show ¬ t ≤ b from ht)])
        (le_of_lt (sub_pos.mpr hab))
    exact max_le le_rfl (le_trans (min_le_right _ _) h0)

/-! ### Main theorems -/

public section

/-- **Helly–Bray theorem (forward direction)**:
If the CDFs `Fₙ(x) = (μ n (Set.Iic x)).toReal` of probability measures `μ n` on `ℝ`
converge pointwise to `F(x) = (ν (Set.Iic x)).toReal` at every continuity point `x` of `F`,
then `∫ x, g x ∂(μ n) → ∫ x, g x ∂ν` for every bounded continuous function `g : ℝ → ℝ`. -/
theorem helly_bray_forward
    (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcdf : ∀ x : ℝ, ContinuousAt (fun t => (ν (Iic t)).toReal) x →
      Tendsto (fun n => (μ n (Iic x)).toReal) atTop (𝓝 ((ν (Iic x)).toReal)))
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_bdd : ∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M) :
    Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν)) := by
  obtain ⟨M₀, hM₀⟩ := hg_bdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM : ∀ x, |g x| ≤ M := fun x => le_trans (hM₀ x) (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set F : ℝ → ℝ := fun t => (ν (Iic t)).toReal
  set F_n : ℕ → ℝ → ℝ := fun n t => (μ n (Iic t)).toReal
  have hF_mono : Monotone F := cdfFun_mono ν
  -- Step 1: Choose continuity points a < b of F with small tail mass.
  set η : ℝ := ε / (16 * M)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hbot : ∀ᶠ t in atBot, dist (F t) 0 < η :=
    (cdfFun_tendsto_atBot ν).eventually (Metric.ball_mem_nhds 0 hη_pos)
  rw [Filter.eventually_atBot] at hbot
  obtain ⟨A, hA⟩ := hbot
  have htop : ∀ᶠ t in atTop, dist (F t) 1 < η :=
    (cdfFun_tendsto_atTop ν).eventually (Metric.ball_mem_nhds 1 hη_pos)
  rw [Filter.eventually_atTop] at htop
  obtain ⟨B, hB⟩ := htop
  obtain ⟨a, ha_mem, ha_cont⟩ := exists_continuousAt_Ioo hF_mono (show A - 1 < A by linarith)
  obtain ⟨b, hb_mem, hb_cont⟩ :=
    exists_continuousAt_Ioo hF_mono (show max B (a + 1) < max B (a + 1) + 1 by linarith)
  have hab : a < b := by
    have : a + 1 ≤ max B (a + 1) := le_max_right _ _
    linarith [hb_mem.1]
  have hFa_lt : F a < η := by
    have := hA a (le_of_lt ha_mem.2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
    exact this
  have hFb_gt : 1 - F b < η := by
    have := hB b (le_trans (le_max_left _ _) (le_of_lt hb_mem.1))
    rw [Real.dist_eq, abs_lt] at this
    linarith
  -- Tail mass for μ n is eventually < 4 * η.
  have hFa_tend : Tendsto (fun n => F_n n a) atTop (𝓝 (F a)) := hcdf a ha_cont
  have hFb_tend : Tendsto (fun n => F_n n b) atTop (𝓝 (F b)) := hcdf b hb_cont
  obtain ⟨N₁a, hN₁a⟩ := (Metric.tendsto_atTop.mp hFa_tend) η hη_pos
  obtain ⟨N₁b, hN₁b⟩ := (Metric.tendsto_atTop.mp hFb_tend) η hη_pos
  -- Step 2: Uniform continuity of g on [a, b].
  have huc : UniformContinuousOn g (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 8) (by positivity)
  -- Step 3: Partition [a, b] by continuity points of F with mesh < δ.
  obtain ⟨k, _, t, ht0, htk, ht_mono, ht_cont, ht_mesh⟩ :=
    exists_continuity_partition hF_mono hab hδ_pos ha_cont hb_cont
  -- Step 4: Simple step function s approximating g on Ioc a b.
  let s : ℝ → ℝ := fun x =>
    ∑ i : Fin k, g (t i.succ) * (Ioc (t i.castSucc) (t i.succ)).indicator (fun _ => (1 : ℝ)) x
  have hs_int : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      Integrable s ρ ∧
      ∫ x, s x ∂ρ = ∑ i : Fin k, g (t i.succ) * ((ρ (Iic (t i.succ))).toReal -
        (ρ (Iic (t i.castSucc))).toReal) := by
    intro ρ _
    have hterm : ∀ i : Fin k,
        Integrable (fun x => g (t i.succ) *
          (Ioc (t i.castSucc) (t i.succ)).indicator (fun _ => (1 : ℝ)) x) ρ := fun i =>
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul _
    refine ⟨integrable_finsetSum _ fun i _ => hterm i, ?_⟩
    rw [integral_finsetSum _ fun i _ => hterm i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_indicator_one_toReal ρ measurableSet_Ioc,
      measure_Ioc_toReal ρ (le_of_lt (ht_mono Fin.castSucc_lt_succ))]
  -- Step 5: Pointwise error bound |g x - s x| ≤ ε / 8 + M * (Ioc a b)ᶜ.indicator 1 x.
  have hpw : ∀ x : ℝ,
      |g x - s x| ≤ ε / 8 + M * (Ioc a b)ᶜ.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Ioc a b
    · rw [indicator_of_notMem (by simpa using hx), mul_zero, add_zero]
      have hx' : x ∈ Ioc (t 0) (t ⟨k, Nat.lt_succ_self k⟩) := by rwa [ht0, htk]
      obtain ⟨i₀, hi₀, hi₀_uniq⟩ := existsUnique_mem_Ioc_partition ht_mono hx'
      have hsx : s x = g (t i₀.succ) := by
        dsimp only [s]
        rw [Finset.sum_eq_single i₀]
        · rw [indicator_of_mem hi₀, mul_one]
        · intro j _ hji
          have hj : x ∉ Ioc (t j.castSucc) (t j.succ) := fun h => hji (hi₀_uniq j h)
          rw [indicator_of_notMem hj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsx]
      have hx_Icc : x ∈ Icc a b := ⟨le_of_lt hx.1, hx.2⟩
      have ht_Icc : t i₀.succ ∈ Icc a b := by
        refine ⟨?_, ?_⟩
        · rw [← ht0]; exact ht_mono.monotone (Fin.zero_le _)
        · rw [← htk]; exact ht_mono.monotone (Fin.le_last _)
      have hdist : dist x (t i₀.succ) < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi₀.2)]
        linarith [hi₀.1, ht_mesh i₀]
      have := hδ x hx_Icc (t i₀.succ) ht_Icc hdist
      rw [Real.dist_eq] at this
      exact le_of_lt this
    · have hsx : s x = 0 := by
        dsimp only [s]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hsub : Ioc (t i.castSucc) (t i.succ) ⊆ Ioc a b := by
          intro y hy
          refine ⟨lt_of_le_of_lt ?_ hy.1, le_trans hy.2 ?_⟩
          · rw [← ht0]; exact ht_mono.monotone (Fin.zero_le _)
          · rw [← htk]; exact ht_mono.monotone (Fin.le_last _)
        rw [indicator_of_notMem (fun h => hx (hsub h)), mul_zero]
      rw [hsx, sub_zero, indicator_of_mem (show x ∈ (Ioc a b)ᶜ from hx), mul_one]
      linarith [hM x]
  -- Step 6: Integral approximation bound for any probability measure ρ.
  have hint_err : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      |∫ x, g x ∂ρ - ∫ x, s x ∂ρ| ≤
        ε / 8 + M * ((ρ (Iic a)).toReal + (1 - (ρ (Iic b)).toReal)) := by
    intro ρ _
    have hg_int : Integrable g ρ := integrable_of_continuous_bdd ρ hg_cont hM
    have hs_i : Integrable s ρ := (hs_int ρ).1
    have hbound_int : Integrable
        (fun x => ε / 8 + M * (Ioc a b)ᶜ.indicator (fun _ => (1 : ℝ)) x) ρ :=
      (integrable_const _).add
        (((integrable_const (1 : ℝ)).indicator measurableSet_Ioc.compl).const_mul M)
    calc |∫ x, g x ∂ρ - ∫ x, s x ∂ρ|
        = |∫ x, (g x - s x) ∂ρ| := by rw [integral_sub hg_int hs_i]
      _ ≤ ∫ x, |g x - s x| ∂ρ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (g - s)
      _ ≤ ∫ x, (ε / 8 + M * (Ioc a b)ᶜ.indicator (fun _ => (1 : ℝ)) x) ∂ρ :=
          integral_mono (hg_int.sub hs_i).abs hbound_int hpw
      _ = ε / 8 + M * (ρ (Ioc a b)ᶜ).toReal := by
          rw [integral_add (integrable_const _)
            (((integrable_const (1 : ℝ)).indicator measurableSet_Ioc.compl).const_mul M),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_indicator_one_toReal ρ measurableSet_Ioc.compl]
      _ = ε / 8 + M * ((ρ (Iic a)).toReal + (1 - (ρ (Iic b)).toReal)) := by
          rw [measure_compl_Ioc_toReal ρ (le_of_lt hab)]
  -- Step 7: Convergence of ∫ s ∂(μ n) → ∫ s ∂ν.
  have hs_tend : Tendsto (fun n => ∫ x, s x ∂(μ n)) atTop (𝓝 (∫ x, s x ∂ν)) := by
    simp_rw [(hs_int _).2]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    exact ((hcdf (t i.succ) (ht_cont i.succ)).sub
      (hcdf (t i.castSucc) (ht_cont i.castSucc))).const_mul (g (t i.succ))
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hs_tend) (ε / 4) (by positivity)
  -- Step 8: Combine bounds via the triangle inequality.
  refine ⟨max (max N₁a N₁b) N₂, fun n hn => ?_⟩
  have hn1a : N₁a ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1b : N₁b ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hFna : F_n n a < 2 * η := by
    have := hN₁a n hn1a
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hFnb : 1 - F_n n b < 2 * η := by
    have := hN₁b n hn1b
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have herr_ν : |∫ x, g x ∂ν - ∫ x, s x ∂ν| < ε / 4 := by
    have h1 := hint_err ν
    have hMη : M * (2 * η) = ε / 8 := by
      dsimp only [η]
      field_simp
      ring
    nlinarith [h1, hFa_lt, hFb_gt, hMη]
  have herr_μ : |∫ x, g x ∂(μ n) - ∫ x, s x ∂(μ n)| < 3 * ε / 8 := by
    have h1 := hint_err (μ n)
    have hMη : M * (4 * η) = ε / 4 := by
      dsimp only [η]
      field_simp
      ring
    nlinarith [h1, hFna, hFnb, hMη]
  have herr_s : |∫ x, s x ∂(μ n) - ∫ x, s x ∂ν| < ε / 4 := by
    simpa [Real.dist_eq] using hN₂ n hn2
  rw [Real.dist_eq]
  have htri : |∫ x, g x ∂(μ n) - ∫ x, g x ∂ν| ≤
      |∫ x, g x ∂(μ n) - ∫ x, s x ∂(μ n)| +
      |∫ x, s x ∂(μ n) - ∫ x, s x ∂ν| +
      |∫ x, g x ∂ν - ∫ x, s x ∂ν| := by
    have h1 : ∫ x, g x ∂(μ n) - ∫ x, g x ∂ν =
        (∫ x, g x ∂(μ n) - ∫ x, s x ∂(μ n)) +
        ((∫ x, s x ∂(μ n) - ∫ x, s x ∂ν) - (∫ x, g x ∂ν - ∫ x, s x ∂ν)) := by ring
    rw [h1]
    calc |(∫ x, g x ∂(μ n) - ∫ x, s x ∂(μ n)) +
            ((∫ x, s x ∂(μ n) - ∫ x, s x ∂ν) - (∫ x, g x ∂ν - ∫ x, s x ∂ν))|
        ≤ |∫ x, g x ∂(μ n) - ∫ x, s x ∂(μ n)| +
            |(∫ x, s x ∂(μ n) - ∫ x, s x ∂ν) - (∫ x, g x ∂ν - ∫ x, s x ∂ν)| := abs_add_le _ _
      _ ≤ |∫ x, g x ∂(μ n) - ∫ x, s x ∂(μ n)| +
            (|∫ x, s x ∂(μ n) - ∫ x, s x ∂ν| + |∫ x, g x ∂ν - ∫ x, s x ∂ν|) := by
          gcongr; exact abs_sub _ _
      _ = _ := by ring
  linarith

/-- **Helly–Bray theorem (converse direction)**:
If `∫ x, g x ∂(μ n) → ∫ x, g x ∂ν` for every bounded continuous function `g : ℝ → ℝ`,
then `(μ n (Set.Iic x)).toReal → (ν (Set.Iic x)).toReal` at every continuity point `x`
of `t ↦ (ν (Set.Iic t)).toReal`. -/
theorem helly_bray_converse
    (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : ∀ g : ℝ → ℝ, Continuous g → (∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M) →
      Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν)))
    (x : ℝ) (hx : ContinuousAt (fun t => (ν (Iic t)).toReal) x) :
    Tendsto (fun n => (μ n (Iic x)).toReal) atTop (𝓝 ((ν (Iic x)).toReal)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.continuousAt_iff] at hx
  obtain ⟨δ, hδ_pos, hδ⟩ := hx (ε / 2) (by positivity)
  have hF_hi : (ν (Iic (x + δ / 2))).toReal < (ν (Iic x)).toReal + ε / 2 := by
    have h1 := hδ (x := x + δ / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hF_lo : (ν (Iic x)).toReal - ε / 2 < (ν (Iic (x - δ / 2))).toReal := by
    have h1 := hδ (x := x - δ / 2) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
      linarith)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  -- Upper ramp on [x, x + δ/2]
  have hhi_tend := hint (ramp x (x + δ / 2)) (continuous_ramp _ _) ⟨1, abs_ramp_le_one _ _⟩
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhi_tend) (ε / 2) (by positivity)
  -- Lower ramp on [x - δ/2, x]
  have hlo_tend := hint (ramp (x - δ / 2) x) (continuous_ramp _ _) ⟨1, abs_ramp_le_one _ _⟩
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlo_tend) (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hlt1 : x < x + δ / 2 := by linarith
  have hlt2 : x - δ / 2 < x := by linarith
  have hhi_int_μ : Integrable (ramp x (x + δ / 2)) (μ n) :=
    integrable_of_continuous_bdd (μ n) (continuous_ramp _ _) (abs_ramp_le_one _ _)
  have hhi_int_ν : Integrable (ramp x (x + δ / 2)) ν :=
    integrable_of_continuous_bdd ν (continuous_ramp _ _) (abs_ramp_le_one _ _)
  have hlo_int_μ : Integrable (ramp (x - δ / 2) x) (μ n) :=
    integrable_of_continuous_bdd (μ n) (continuous_ramp _ _) (abs_ramp_le_one _ _)
  have hlo_int_ν : Integrable (ramp (x - δ / 2) x) ν :=
    integrable_of_continuous_bdd ν (continuous_ramp _ _) (abs_ramp_le_one _ _)
  -- Upper bound: F_n x ≤ ∫ ramp_hi dμ_n < ∫ ramp_hi dν + ε/2 ≤ F(x + δ/2) + ε/2 < F x + ε
  have hμ_le_hi : (μ n (Iic x)).toReal ≤ ∫ t, ramp x (x + δ / 2) t ∂(μ n) := by
    rw [← integral_indicator_one_toReal (μ n) measurableSet_Iic]
    exact integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) hhi_int_μ
      (indicator_Iic_le_ramp hlt1)
  have hhi_le_ν : ∫ t, ramp x (x + δ / 2) t ∂ν ≤ (ν (Iic (x + δ / 2))).toReal := by
    rw [← integral_indicator_one_toReal ν measurableSet_Iic]
    exact integral_mono hhi_int_ν ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (ramp_le_indicator_Iic hlt1)
  have hhi_close := hN₁ n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, abs_lt] at hhi_close
  -- Lower bound: F x - ε < F(x - δ/2) - ε/2 ≤ ∫ ramp_lo dν - ε/2 < ∫ ramp_lo dμ_n ≤ F_n x
  have hν_le_lo : (ν (Iic (x - δ / 2))).toReal ≤ ∫ t, ramp (x - δ / 2) x t ∂ν := by
    rw [← integral_indicator_one_toReal ν measurableSet_Iic]
    exact integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) hlo_int_ν
      (indicator_Iic_le_ramp hlt2)
  have hlo_le_μ : ∫ t, ramp (x - δ / 2) x t ∂(μ n) ≤ (μ n (Iic x)).toReal := by
    rw [← integral_indicator_one_toReal (μ n) measurableSet_Iic]
    exact integral_mono hlo_int_μ ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (ramp_le_indicator_Iic hlt2)
  have hlo_close := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt] at hlo_close
  constructor <;> linarith

/-- **Helly–Bray theorem**:
For a sequence of probability measures `μ n` and a probability measure `ν` on `ℝ`,
the integrals `∫ x, g x ∂(μ n)` converge to `∫ x, g x ∂ν` for every bounded continuous
function `g : ℝ → ℝ` if and only if the CDFs `(μ n (Set.Iic x)).toReal` converge to
`(ν (Set.Iic x)).toReal` at every continuity point `x` of `t ↦ (ν (Set.Iic t)).toReal`. -/
theorem helly_bray_iff
    (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∀ g : ℝ → ℝ, Continuous g → (∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M) →
      Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν))) ↔
    (∀ x : ℝ, ContinuousAt (fun t => (ν (Iic t)).toReal) x →
      Tendsto (fun n => (μ n (Iic x)).toReal) atTop (𝓝 ((ν (Iic x)).toReal))) :=
  ⟨fun h x hx => helly_bray_converse μ ν h x hx,
   fun h g hg hbdd => helly_bray_forward μ ν h g hg hbdd⟩

/-- **Helly–Bray theorem** phrased using `BoundedContinuousFunction ℝ ℝ`. -/
theorem helly_bray_bcf_iff
    (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∀ g : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν))) ↔
    (∀ x : ℝ, ContinuousAt (fun t => (ν (Iic t)).toReal) x →
      Tendsto (fun n => (μ n (Iic x)).toReal) atTop (𝓝 ((ν (Iic x)).toReal))) := by
  rw [← helly_bray_iff μ ν]
  constructor
  · intro h g hg ⟨M, hM⟩
    let gb : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * M) fun x y => by
      rw [Real.dist_eq]
      calc |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM x) (hM y)
        _ = 2 * M := by ring
    exact h gb
  · intro h g
    exact h g g.continuous ⟨‖g‖, fun x => by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x⟩

/-- **Helly–Bray theorem** in terms of weak convergence in `ProbabilityMeasure ℝ`
and `ProbabilityTheory.cdf`. -/
theorem helly_bray_probabilityMeasure_iff
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ) :
    Tendsto μ atTop (𝓝 ν) ↔
    (∀ x : ℝ, ContinuousAt (ProbabilityTheory.cdf (ν : Measure ℝ)) x →
      Tendsto (fun n => ProbabilityTheory.cdf (μ n : Measure ℝ) x) atTop
        (𝓝 (ProbabilityTheory.cdf (ν : Measure ℝ) x))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto,
    helly_bray_bcf_iff (fun n => (μ n : Measure ℝ)) (ν : Measure ℝ)]
  have hν : (fun t => ((ν : Measure ℝ) (Iic t)).toReal) =
      ⇑(ProbabilityTheory.cdf (ν : Measure ℝ)) := cdfFun_eq_cdf (ν : Measure ℝ)
  rw [hν]
  simp only [ProbabilityTheory.cdf_eq_real, measureReal_def]

end

end HellyBray
