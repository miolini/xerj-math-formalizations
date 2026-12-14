/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Fisher-Tippett-Gnedenko Theorem

This file formalizes the Fisher-Tippett-Gnedenko theorem (Extreme Value Theorem):
1. `FisherTippettGnedenko.gumbelCDF`, `FisherTippettGnedenko.frechetCDF`,
   `FisherTippettGnedenko.weibullCDF`: The three extreme value distribution families.
2. `FisherTippettGnedenko.gumbel_maxStable`, `FisherTippettGnedenko.frechet_maxStable`,
   `FisherTippettGnedenko.weibull_maxStable`: Each family is a non-degenerate max-stable CDF.
3. `FisherTippettGnedenko.fisher_tippett_gnedenko`: Every non-degenerate max-stable CDF belongs
   to one of the three extreme value families (Gumbel, Fréchet, or Weibull).
-/

@[expose] public section

open Filter Topology Set

namespace FisherTippettGnedenko

section Definitions

/-- A function `G : ℝ → ℝ` is a cumulative distribution function (CDF) if it is monotone,
right-continuous everywhere, tends to `0` at `-∞`, and tends to `1` at `+∞`. -/
def IsCDF (G : ℝ → ℝ) : Prop :=
  Monotone G ∧ (∀ x : ℝ, ContinuousWithinAt G (Ici x) x) ∧
    Tendsto G atBot (𝓝 0) ∧ Tendsto G atTop (𝓝 1)

/-- A CDF `G` is non-degenerate if it takes at least two distinct values strictly between `0` and `1`. -/
def IsNonDegenerate (G : ℝ → ℝ) : Prop :=
  ∃ x₁ x₂ : ℝ, 0 < G x₁ ∧ G x₁ < G x₂ ∧ G x₂ < 1

/-- A CDF `G` is max-stable if for every `t > 0` there exist `a > 0` and `b : ℝ` such that
`(G (a * x + b)) ^ t = G x` for all `x : ℝ`. -/
def IsMaxStable (G : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ a b : ℝ, 0 < a ∧ ∀ x : ℝ, (G (a * x + b)) ^ t = G x

/-- **Gumbel** cumulative distribution function with location `μ` and scale `σ > 0`. -/
noncomputable def gumbelCDF (μ σ x : ℝ) : ℝ :=
  Real.exp (-Real.exp (-((x - μ) / σ)))

/-- **Fréchet** cumulative distribution function with location `μ`, scale `σ > 0`, and shape `α > 0`. -/
noncomputable def frechetCDF (μ σ α x : ℝ) : ℝ :=
  if x ≤ μ then 0 else Real.exp (-(((x - μ) / σ) ^ (-α)))

/-- **Weibull** (reversed) cumulative distribution function with location `μ`, scale `σ > 0`,
and shape `α > 0`. -/
noncomputable def weibullCDF (μ σ α x : ℝ) : ℝ :=
  if μ ≤ x then 1 else Real.exp (-(((μ - x) / σ) ^ α))

end Definitions

section FamilyProperties

lemma gumbel_isCDF (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) : IsCDF (gumbelCDF μ σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp [gumbelCDF]
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    gcongr
  · intro x
    have hc : Continuous (gumbelCDF μ σ) := by
      unfold gumbelCDF
      fun_prop
    exact hc.continuousAt.continuousWithinAt
  · unfold gumbelCDF
    have h1 : Tendsto (fun x : ℝ => -((x - μ) / σ)) atBot atTop := by
      have h_sub : Tendsto (fun x : ℝ => x - μ) atBot atBot := by
        rw [Filter.tendsto_atBot]
        intro b
        rw [Filter.eventually_atBot]
        exact ⟨b + μ, fun x hx => by linarith⟩
      have h_div : Tendsto (fun x : ℝ => (x - μ) / σ) atBot atBot :=
        h_sub.atBot_div_const hσ
      exact tendsto_neg_atBot_atTop.comp h_div
    have h2 : Tendsto (fun x : ℝ => -Real.exp (-((x - μ) / σ))) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp h1)
    exact Real.tendsto_exp_atBot.comp h2
  · unfold gumbelCDF
    have h1 : Tendsto (fun x : ℝ => -((x - μ) / σ)) atTop atBot := by
      have h_sub : Tendsto (fun x : ℝ => x - μ) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro b
        rw [Filter.eventually_atTop]
        exact ⟨b + μ, fun x hx => by linarith⟩
      have h_div : Tendsto (fun x : ℝ => (x - μ) / σ) atTop atTop :=
        h_sub.atTop_div_const hσ
      exact tendsto_neg_atTop_atBot.comp h_div
    have h2 : Tendsto (fun x : ℝ => -Real.exp (-((x - μ) / σ))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h2

lemma gumbel_maxStable (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsNonDegenerate (gumbelCDF μ σ) ∧ IsMaxStable (gumbelCDF μ σ) := by
  refine ⟨⟨μ, μ + σ, ?_, ?_, ?_⟩, ?_⟩
  · dsimp [gumbelCDF]; exact Real.exp_pos _
  · dsimp [gumbelCDF]
    rw [Real.exp_lt_exp, neg_lt_neg_iff, Real.exp_lt_exp, neg_lt_neg_iff]
    rw [sub_self, zero_div, add_sub_cancel_left, div_self hσ.ne']
    linarith
  · dsimp [gumbelCDF]
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    exact Real.exp_pos _
  · intro t ht
    refine ⟨1, σ * Real.log t, one_pos, fun x => ?_⟩
    dsimp [gumbelCDF]
    rw [one_mul, ← Real.exp_mul]
    congr 1
    have h_eq : -((x + σ * Real.log t - μ) / σ) = -((x - μ) / σ) - Real.log t := by
      field_simp [hσ.ne']; ring
    rw [h_eq, sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log t), Real.exp_log ht]
    field_simp [ht.ne']

lemma frechet_maxStable (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsNonDegenerate (frechetCDF μ σ α) ∧ IsMaxStable (frechetCDF μ σ α) := by
  refine ⟨⟨μ + σ, μ + 2 * σ, ?_, ?_, ?_⟩, ?_⟩
  · dsimp [frechetCDF]
    simp only [show ¬ (μ + σ ≤ μ) by linarith, ↓reduceIte]
    exact Real.exp_pos _
  · dsimp [frechetCDF]
    simp only [show ¬ (μ + σ ≤ μ) by linarith, show ¬ (μ + 2 * σ ≤ μ) by linarith, ↓reduceIte]
    rw [Real.exp_lt_exp, neg_lt_neg_iff]
    have h1 : (μ + σ - μ) / σ = 1 := by field_simp [hσ.ne']; ring
    have h2 : (μ + 2 * σ - μ) / σ = 2 := by field_simp [hσ.ne']; ring
    rw [h1, h2, Real.one_rpow]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)
  · dsimp [frechetCDF]
    simp only [show ¬ (μ + 2 * σ ≤ μ) by linarith, ↓reduceIte]
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    exact Real.rpow_pos_of_pos (div_pos (by linarith) hσ) _
  · intro t ht
    refine ⟨t ^ (1 / α), μ * (1 - t ^ (1 / α)), Real.rpow_pos_of_pos ht _, fun x => ?_⟩
    dsimp [frechetCDF]
    have ha_pos : 0 < t ^ (1 / α) := Real.rpow_pos_of_pos ht _
    by_cases hx : x ≤ μ
    · have hx' : t ^ (1 / α) * x + μ * (1 - t ^ (1 / α)) ≤ μ := by nlinarith
      simp only [hx, hx', ↓reduceIte, Real.zero_rpow ht.ne']
    · push Not at hx
      have hx' : ¬ (t ^ (1 / α) * x + μ * (1 - t ^ (1 / α)) ≤ μ) := by nlinarith
      simp only [hx.not_ge, hx', ↓reduceIte, ← Real.exp_mul]
      congr 1
      have h_lin : (t ^ (1 / α) * x + μ * (1 - t ^ (1 / α)) - μ) / σ =
          t ^ (1 / α) * ((x - μ) / σ) := by ring
      rw [h_lin, Real.mul_rpow ha_pos.le (by positivity : 0 ≤ (x - μ) / σ)]
      have h_pow : (t ^ (1 / α)) ^ (-α) = t⁻¹ := by
        rw [← Real.rpow_mul ht.le, mul_neg, one_div_mul_cancel hα.ne', Real.rpow_neg_one]
      rw [h_pow]
      have : -((t⁻¹ * ((x - μ) / σ) ^ (-α))) * t = -(((x - μ) / σ) ^ (-α)) := by
        field_simp [ht.ne']
      exact this

lemma weibull_maxStable (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsNonDegenerate (weibullCDF μ σ α) ∧ IsMaxStable (weibullCDF μ σ α) := by
  refine ⟨⟨μ - 2 * σ, μ - σ, ?_, ?_, ?_⟩, ?_⟩
  · dsimp [weibullCDF]
    simp only [show ¬ (μ ≤ μ - 2 * σ) by linarith, ↓reduceIte]
    exact Real.exp_pos _
  · dsimp [weibullCDF]
    simp only [show ¬ (μ ≤ μ - 2 * σ) by linarith, show ¬ (μ ≤ μ - σ) by linarith, ↓reduceIte]
    rw [Real.exp_lt_exp, neg_lt_neg_iff]
    have h1 : (μ - (μ - 2 * σ)) / σ = 2 := by field_simp [hσ.ne']; ring
    have h2 : (μ - (μ - σ)) / σ = 1 := by field_simp [hσ.ne']; ring
    rw [h1, h2, Real.one_rpow]
    exact Real.one_lt_rpow (by norm_num) hα
  · dsimp [weibullCDF]
    simp only [show ¬ (μ ≤ μ - σ) by linarith, ↓reduceIte]
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    exact Real.rpow_pos_of_pos (div_pos (by linarith) hσ) _
  · intro t ht
    refine ⟨t ^ (-1 / α), μ * (1 - t ^ (-1 / α)), Real.rpow_pos_of_pos ht _, fun x => ?_⟩
    dsimp [weibullCDF]
    have ha_pos : 0 < t ^ (-1 / α) := Real.rpow_pos_of_pos ht _
    by_cases hx : μ ≤ x
    · have hx' : μ ≤ t ^ (-1 / α) * x + μ * (1 - t ^ (-1 / α)) := by nlinarith
      simp only [hx, hx', ↓reduceIte, Real.one_rpow]
    · push Not at hx
      have hx' : ¬ (μ ≤ t ^ (-1 / α) * x + μ * (1 - t ^ (-1 / α))) := by nlinarith
      simp only [hx.not_ge, hx', ↓reduceIte, ← Real.exp_mul]
      congr 1
      have h_lin : (μ - (t ^ (-1 / α) * x + μ * (1 - t ^ (-1 / α)))) / σ =
          t ^ (-1 / α) * ((μ - x) / σ) := by ring
      rw [h_lin, Real.mul_rpow ha_pos.le (by positivity : 0 ≤ (μ - x) / σ)]
      have h_pow : (t ^ (-1 / α)) ^ α = t⁻¹ := by
        rw [← Real.rpow_mul ht.le, neg_div, neg_mul, one_div_mul_cancel hα.ne', Real.rpow_neg_one]
      rw [h_pow]
      have : -((t⁻¹ * ((μ - x) / σ) ^ α)) * t = -(((μ - x) / σ) ^ α) := by
        field_simp [ht.ne']
      exact this

end FamilyProperties

section Helpers

private noncomputable def quantile (G : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {x : ℝ | u ≤ G x}

private lemma quantile_nonempty {G : ℝ → ℝ} (hG : IsCDF G) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    {x : ℝ | u ≤ G x}.Nonempty := by
  have h_ev := hG.2.2.2.eventually (Ioi_mem_nhds hu.2)
  obtain ⟨x, hx⟩ := h_ev.exists
  exact ⟨x, hx.le⟩

private lemma quantile_bddBelow {G : ℝ → ℝ} (hG : IsCDF G) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    BddBelow {x : ℝ | u ≤ G x} := by
  have h_ev := hG.2.2.1.eventually (Iio_mem_nhds hu.1)
  rw [eventually_atBot] at h_ev
  obtain ⟨M, hM⟩ := h_ev
  refine ⟨M, fun x hx => ?_⟩
  dsimp at hx
  by_contra hlt
  push Not at hlt
  have := hM x hlt.le
  linarith

private lemma quantile_le_iff {G : ℝ → ℝ} (hG : IsCDF G) {u : ℝ} (hu : u ∈ Ioo 0 1) (x : ℝ) :
    quantile G u ≤ x ↔ u ≤ G x := by
  constructor
  · intro hq
    by_contra hlt
    push Not at hlt
    have h_rc := hG.2.1 x
    have h_ev := h_rc.eventually (Iio_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
    obtain ⟨δ, hδ_pos, hδ⟩ := h_ev
    have h_lb : x + δ / 2 ∈ lowerBounds {y : ℝ | u ≤ G y} := by
      intro y hy
      dsimp at hy
      by_contra h_ylt
      push Not at h_ylt
      by_cases hyx : x ≤ y
      · have h_dist : dist y x < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
          linarith
        have := hδ h_dist hyx
        linarith
      · push Not at hyx
        have := hG.1 hyx.le
        have := hδ (by simpa using hδ_pos) le_rfl
        linarith
    have h_le : x + δ / 2 ≤ quantile G u := le_csInf (quantile_nonempty hG hu) h_lb
    linarith
  · intro hux
    exact csInf_le (quantile_bddBelow hG hu) hux

private lemma quantile_mono {G : ℝ → ℝ} (hG : IsCDF G) {u v : ℝ}
    (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) (huv : u ≤ v) :
    quantile G u ≤ quantile G v := by
  refine csInf_le_csInf (quantile_bddBelow hG hu) (quantile_nonempty hG hv) fun x hx => ?_
  exact huv.trans hx

private lemma exists_continuousAt_in_Ioo {f : ℝ → ℝ} (hf : Antitone f) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ContinuousAt f c := by
  by_contra h_none
  push Not at h_none
  have h_sub : Ioo a b ⊆ {x | ¬ ContinuousAt f x} := fun x hx => h_none x hx
  have h_count : (Ioo a b).Countable := hf.countable_not_continuousAt.mono h_sub
  have h_uncount : ¬ (Ioo a b).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hab, not_le]
    exact Cardinal.aleph0_lt_continuum
  exact h_uncount h_count

private lemma exp_cauchy_eq {α : ℝ → ℝ} (h_pos : ∀ r, 0 < α r)
    (h_mul : ∀ r s, α (r + s) = α r * α s) (h_cont0 : ContinuousAt α 0) :
    ∀ r : ℝ, α r = Real.exp (Real.log (α 1) * r) := by
  have h0 : α 0 = 1 := by
    have := h_mul 0 0
    rw [add_zero] at this
    nlinarith [h_pos 0]
  have h_cont : Continuous α := by
    rw [continuous_iff_continuousAt]
    intro r₀
    have h_sub : Tendsto (fun r => r - r₀) (𝓝 r₀) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 r₀)).sub_const r₀
    have h_lim : Tendsto (fun r => α r₀ * α (r - r₀)) (𝓝 r₀) (𝓝 (α r₀)) := by
      simpa [h0] using (h_cont0.tendsto.comp h_sub).const_mul (α r₀)
    exact h_lim.congr fun r => by rw [← h_mul r₀ (r - r₀), add_sub_cancel]
  have h_nat : ∀ n : ℕ, α (n : ℝ) = Real.exp (Real.log (α 1) * (n : ℝ)) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      push_cast
      rw [h_mul, ih, mul_add, mul_one, Real.exp_add, Real.exp_log (h_pos 1)]
  have h_int : ∀ k : ℤ, α (k : ℝ) = Real.exp (Real.log (α 1) * (k : ℝ)) := by
    intro k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact_mod_cast h_nat n
    · have h1 : α (-(n : ℝ)) * α (n : ℝ) = 1 := by
        rw [← h_mul, neg_add_cancel, h0]
      have h2 : Real.exp (Real.log (α 1) * -(n : ℝ)) * Real.exp (Real.log (α 1) * (n : ℝ)) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      have hn := h_nat n
      push_cast
      rw [hn] at h1
      nlinarith [Real.exp_pos (Real.log (α 1) * (n : ℝ))]
  have h_rat : ∀ q : ℚ, α (q : ℝ) = Real.exp (Real.log (α 1) * (q : ℝ)) := by
    intro q
    have h_den_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have h_pow : (α (q : ℝ)) ^ q.den = (Real.exp (Real.log (α 1) * (q : ℝ))) ^ q.den := by
      have h_mul_n : ∀ m : ℕ, ∀ x : ℝ, α (m * x) = α x ^ m := by
        intro m x
        induction m with
        | zero => simp [h0]
        | succ m ihm =>
          push_cast
          rw [add_mul, one_mul, h_mul, ihm, pow_succ]
      rw [← h_mul_n q.den (q : ℝ)]
      have hq_eq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
        rw [Rat.cast_def]
        field_simp [h_den_ne]
      rw [hq_eq, h_int q.num, ← Real.exp_natCast_mul]
      congr 1
      rw [← hq_eq]
      ring
    exact (pow_left_inj₀ (h_pos _).le (Real.exp_pos _).le q.den_ne_zero).mp h_pow
  have h_exp_cont : Continuous (fun r : ℝ => Real.exp (Real.log (α 1) * r)) := by fun_prop
  intro r
  exact congrFun (Rat.isDenseEmbedding_coe_real.dense.equalizer h_cont h_exp_cont
    (funext fun q => h_rat q)) r

private lemma antitone_additive_eq {f : ℝ → ℝ} (hf : Antitone f)
    (h_add : ∀ r s, f (r + s) = f r + f s) : ∀ r : ℝ, f r = r * f 1 := by
  have h0 : f 0 = 0 := by have := h_add 0 0; rw [add_zero] at this; linarith
  have h_nat : ∀ n : ℕ, f (n : ℝ) = (n : ℝ) * f 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih => push_cast; rw [h_add, ih]; ring
  have h_int : ∀ k : ℤ, f (k : ℝ) = (k : ℝ) * f 1 := by
    intro k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact_mod_cast h_nat n
    · have h1 : f (-(n : ℝ)) + f (n : ℝ) = 0 := by rw [← h_add, neg_add_cancel, h0]
      push_cast
      linarith [h_nat n]
  have h_rat : ∀ q : ℚ, f (q : ℝ) = (q : ℝ) * f 1 := by
    intro q
    have h_mul_n : ∀ m : ℕ, ∀ x : ℝ, f (m * x) = m * f x := by
      intro m x
      induction m with
      | zero => simp [h0]
      | succ m ihm => push_cast; rw [add_mul, one_mul, h_add, ihm]; ring
    have hq_eq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      have h_den_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      rw [Rat.cast_def]
      field_simp [h_den_ne]
    have h1 := h_mul_n q.den (q : ℝ)
    rw [hq_eq, h_int q.num] at h1
    have h_den_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have : (q.den : ℝ) * f (q : ℝ) = (q.den : ℝ) * ((q : ℝ) * f 1) := by
      calc (q.den : ℝ) * f (q : ℝ) = (q.num : ℝ) * f 1 := h1.symm
        _ = (q.den : ℝ) * ((q : ℝ) * f 1) := by rw [← hq_eq]; ring
    exact mul_left_cancel₀ h_den_ne this
  intro r
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hf1_le : f 1 ≤ 0 := by linarith [hf (zero_le_one' ℝ), h0]
    rcases eq_or_lt_of_le hf1_le with hf1_0 | hf1_neg
    · obtain ⟨q, hqr⟩ := exists_rat_lt r
      have := hf hqr.le
      rw [h_rat q, hf1_0, mul_zero] at this
      rw [hf1_0, mul_zero] at hlt
      linarith
    · have h_lt_q : (r * f 1 + (f r - r * f 1) / 2) / f 1 < r := by
        rw [div_lt_iff_of_neg hf1_neg]
        linarith
      obtain ⟨q, hqr1, hqr2⟩ := exists_rat_btwn h_lt_q
      have h_fq := hf hqr2.le
      rw [h_rat q] at h_fq
      have h_mul : (q : ℝ) * f 1 < r * f 1 + (f r - r * f 1) / 2 := by
        rwa [div_lt_iff_of_neg hf1_neg] at hqr1
      linarith
  · by_contra hlt
    push Not at hlt
    have hf1_le : f 1 ≤ 0 := by linarith [hf (zero_le_one' ℝ), h0]
    rcases eq_or_lt_of_le hf1_le with hf1_0 | hf1_neg
    · obtain ⟨q, hqr⟩ := exists_rat_gt r
      have := hf hqr.le
      rw [h_rat q, hf1_0, mul_zero] at this
      rw [hf1_0, mul_zero] at hlt
      linarith
    · have h_gt_q : r < (r * f 1 - (r * f 1 - f r) / 2) / f 1 := by
        rw [lt_div_iff_of_neg hf1_neg]
        linarith
      obtain ⟨q, hqr1, hqr2⟩ := exists_rat_btwn h_gt_q
      have h_fq := hf hqr1.le
      rw [h_rat q] at h_fq
      have h_mul : r * f 1 - (r * f 1 - f r) / 2 < (q : ℝ) * f 1 := by
        rwa [lt_div_iff_of_neg hf1_neg] at hqr2
      linarith

private lemma cdf_nonneg {G : ℝ → ℝ} (hG : IsCDF G) (x : ℝ) : 0 ≤ G x :=
  le_of_tendsto hG.2.2.1 (eventually_atBot.mpr ⟨x, fun _ hy => hG.1 hy⟩)

private lemma cdf_le_one {G : ℝ → ℝ} (hG : IsCDF G) (x : ℝ) : G x ≤ 1 :=
  ge_of_tendsto hG.2.2.2 (eventually_atTop.mpr ⟨x, fun _ hy => hG.1 hy⟩)

private lemma eq_of_Ioo_le_iff {G F : ℝ → ℝ} (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    (h_iff : ∀ v ∈ Ioo 0 1, ∀ x : ℝ, v ≤ G x ↔ v ≤ F x) : G = F := by
  ext x
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨v, hv1, hv2⟩ := exists_between hlt
    have hv_mem : v ∈ Ioo 0 1 := ⟨lt_of_le_of_lt (hF0 x) hv1, lt_of_lt_of_le hv2 (hG1 x)⟩
    have := (h_iff v hv_mem x).mp hv2.le
    linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨v, hv1, hv2⟩ := exists_between hlt
    have hv_mem : v ∈ Ioo 0 1 := ⟨lt_of_le_of_lt (hG0 x) hv1, lt_of_lt_of_le hv2 (hF1 x)⟩
    have := (h_iff v hv_mem x).mpr hv2.le
    linarith

end Helpers

/-- **Fisher-Tippett-Gnedenko Theorem**:
Every non-degenerate max-stable cumulative distribution function `G : ℝ → ℝ` belongs to one
of the three extreme value families:
1. Gumbel: `G = gumbelCDF μ σ` for some `μ : ℝ` and `σ > 0`,
2. Fréchet: `G = frechetCDF μ σ α` for some `μ : ℝ` and `σ, α > 0`, or
3. Weibull: `G = weibullCDF μ σ α` for some `μ : ℝ` and `σ, α > 0`. -/
theorem fisher_tippett_gnedenko {G : ℝ → ℝ} (hCDF : IsCDF G)
    (hND : IsNonDegenerate G) (hMS : IsMaxStable G) :
    (∃ μ σ : ℝ, 0 < σ ∧ G = gumbelCDF μ σ) ∨
    (∃ μ σ α : ℝ, 0 < σ ∧ 0 < α ∧ G = frechetCDF μ σ α) ∨
    (∃ μ σ α : ℝ, 0 < σ ∧ 0 < α ∧ G = weibullCDF μ σ α) := by
  let h : ℝ → ℝ := fun u => quantile G (Real.exp (-Real.exp u))
  have h_mem_Ioo : ∀ u : ℝ, Real.exp (-Real.exp u) ∈ Ioo 0 1 := fun u =>
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos u))⟩
  have h_anti : Antitone h := by
    intro u v huv
    apply quantile_mono hCDF (h_mem_Ioo v) (h_mem_Ioo u)
    rw [Real.exp_le_exp, neg_le_neg_iff, Real.exp_le_exp]
    exact huv
  obtain ⟨x₁, x₂, hx₁_pos, hx₁₂, hx₂_lt⟩ := hND
  let u₁ : ℝ := Real.log (-Real.log (G x₁))
  let u₂ : ℝ := Real.log (-Real.log (G x₂))
  have hu₁_eq : Real.exp (-Real.exp u₁) = G x₁ := by
    dsimp [u₁]
    rw [Real.exp_log (neg_pos.mpr (Real.log_neg hx₁_pos (hx₁₂.trans hx₂_lt))),
      neg_neg, Real.exp_log hx₁_pos]
  have hu₂_eq : Real.exp (-Real.exp u₂) = G x₂ := by
    dsimp [u₂]
    rw [Real.exp_log (neg_pos.mpr (Real.log_neg (hx₁_pos.trans hx₁₂) hx₂_lt)),
      neg_neg, Real.exp_log (hx₁_pos.trans hx₁₂)]
  have hu₂₁ : u₂ < u₁ := by
    dsimp [u₁, u₂]
    rw [Real.log_lt_log_iff (neg_pos.mpr (Real.log_neg (hx₁_pos.trans hx₁₂) hx₂_lt))
      (neg_pos.mpr (Real.log_neg hx₁_pos (hx₁₂.trans hx₂_lt))), neg_lt_neg_iff]
    exact Real.log_lt_log hx₁_pos hx₁₂
  have hh_lt : h u₁ < h u₂ := by
    have h1 : h u₁ ≤ x₁ := by
      dsimp [h]; rw [hu₁_eq, quantile_le_iff hCDF ⟨hx₁_pos, hx₁₂.trans hx₂_lt⟩]
    have h2 : x₁ < h u₂ := by
      by_contra hle
      push Not at hle
      have : h u₂ ≤ x₁ := hle
      dsimp [h] at this
      rw [hu₂_eq, quantile_le_iff hCDF ⟨hx₁_pos.trans hx₁₂, hx₂_lt⟩] at this
      linarith
    linarith
  have h_scale : ∀ r : ℝ, ∃ a b : ℝ, 0 < a ∧ ∀ u : ℝ, h (u + r) = a * h u + b := by
    intro r
    obtain ⟨a, b, ha_pos, hab⟩ := hMS (Real.exp (-r)) (Real.exp_pos (-r))
    refine ⟨a, b, ha_pos, fun u => ?_⟩
    have h_v : (Real.exp (-Real.exp (u + r))) ^ Real.exp (-r) = Real.exp (-Real.exp u) := by
      rw [← Real.exp_mul]
      congr 1
      rw [Real.exp_add]
      have : -(Real.exp u * Real.exp r) * Real.exp (-r) = -Real.exp u * (Real.exp r * Real.exp (-r)) := by ring
      rw [this, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h_le : ∀ x : ℝ, h (u + r) ≤ a * x + b ↔ h u ≤ x := by
      intro x
      dsimp [h]
      rw [quantile_le_iff hCDF (h_mem_Ioo (u + r)), quantile_le_iff hCDF (h_mem_Ioo u)]
      constructor
      · intro hux
        rw [← hab x]
        have := Real.rpow_le_rpow (Real.exp_pos _).le hux (Real.exp_pos (-r)).le
        rwa [h_v] at this
      · intro hux
        rw [← hab x] at hux
        have h_pow := Real.rpow_le_rpow (Real.exp_pos _).le hux (Real.exp_pos r).le
        rw [← Real.rpow_mul (cdf_nonneg hCDF (a * x + b)), ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, Real.rpow_one] at h_pow
        have h_v2 : (Real.exp (-Real.exp u)) ^ Real.exp r = Real.exp (-Real.exp (u + r)) := by
          rw [← Real.exp_mul]
          congr 1
          rw [Real.exp_add]
          ring
        rwa [h_v2] at h_pow
    apply le_antisymm
    · exact (h_le (h u)).mpr le_rfl
    · have h1 : h u ≤ (h (u + r) - b) / a := by
        rw [← h_le ((h (u + r) - b) / a)]
        have : a * ((h (u + r) - b) / a) + b = h (u + r) := by
          field_simp [ha_pos.ne']; ring
        rw [this]
      rw [le_div_iff₀' ha_pos] at h1
      linarith
  choose α β hα_pos h_ab using h_scale
  have hα_mul : ∀ r s : ℝ, α (r + s) = α r * α s := by
    intro r s
    have h1 := h_ab (r + s) u₁
    have h2 := h_ab s (u₁ + r)
    rw [h_ab r u₁, add_assoc] at h2
    have h3 := h_ab (r + s) u₂
    have h4 := h_ab s (u₂ + r)
    rw [h_ab r u₂, add_assoc] at h4
    have h_diff1 : α (r + s) * h u₁ + β (r + s) = α s * (α r * h u₁ + β r) + β s := h1.symm.trans h2
    have h_diff2 : α (r + s) * h u₂ + β (r + s) = α s * (α r * h u₂ + β r) + β s := h3.symm.trans h4
    have h_sub : (α (r + s) - α s * α r) * (h u₂ - h u₁) = 0 := by linarith
    rcases mul_eq_zero.mp h_sub with h_eq | h_eq
    · linarith
    · linarith
  obtain ⟨c₂, hc₂_mem, hc₂_cont⟩ := exists_continuousAt_in_Ioo h_anti (by linarith : u₂ - 1 < u₂)
  obtain ⟨c₁, hc₁_mem, hc₁_cont⟩ := exists_continuousAt_in_Ioo h_anti (by linarith : u₁ < u₁ + 1)
  have hc_lt : h c₁ < h c₂ := by
    have h1 : h c₁ ≤ h u₁ := h_anti hc₁_mem.1.le
    have h2 : h u₂ ≤ h c₂ := h_anti hc₂_mem.2.le
    linarith
  have hα_cont0 : ContinuousAt α 0 := by
    have h_eq : α = fun r => (h (c₂ + r) - h (c₁ + r)) / (h c₂ - h c₁) := by
      ext r
      have h1 := h_ab r c₂
      have h2 := h_ab r c₁
      have h_sub : h (c₂ + r) - h (c₁ + r) = α r * (h c₂ - h c₁) := by linarith
      rw [h_sub, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hc_lt.ne')]
    rw [h_eq]
    have hc₂_shift : ContinuousAt (fun r => h (c₂ + r)) 0 :=
      hc₂_cont.comp_of_eq (continuous_const_add c₂).continuousAt (add_zero c₂)
    have hc₁_shift : ContinuousAt (fun r => h (c₁ + r)) 0 :=
      hc₁_cont.comp_of_eq (continuous_const_add c₁).continuousAt (add_zero c₁)
    exact (hc₂_shift.sub hc₁_shift).div_const _
  let γ : ℝ := Real.log (α 1)
  have hα_exp : ∀ r : ℝ, α r = Real.exp (γ * r) := exp_cauchy_eq hα_pos hα_mul hα_cont0
  have h_v_iff : ∀ v ∈ Ioo 0 1, ∀ x : ℝ, v ≤ G x ↔ h (Real.log (-Real.log v)) ≤ x := by
    intro v hv x
    have hv_eq : Real.exp (-Real.exp (Real.log (-Real.log v))) = v := by
      rw [Real.exp_log (neg_pos.mpr (Real.log_neg hv.1 hv.2)), neg_neg, Real.exp_log hv.1]
    dsimp [h]
    rw [hv_eq, quantile_le_iff hCDF hv]
  rcases lt_trichotomy γ 0 with hγ_neg | hγ_0 | hγ_pos
  · -- Case γ < 0: Fréchet
    right; left
    have h_eq_u : ∀ u : ℝ, h u - h 0 =
        ((h 1 - h 0) / (Real.exp γ - 1)) * (Real.exp (γ * u) - 1) := by
      intro u
      have h_u1 := h_ab 1 u
      have h_1u := h_ab u 1
      have h_01 := h_ab 1 0
      have h_0u := h_ab u 0
      rw [zero_add, hα_exp] at h_01 h_0u
      rw [hα_exp] at h_u1 h_1u
      rw [add_comm u 1] at h_u1
      have h_lhs : h (1 + u) = Real.exp (γ * 1) * (h u - h 0) + h 1 := by linarith
      have h_rhs : h (1 + u) = Real.exp (γ * u) * (h 1 - h 0) + h u := by linarith
      have h_alg : (h u - h 0) * (Real.exp γ - 1) = (h 1 - h 0) * (Real.exp (γ * u) - 1) := by
        rw [mul_one] at h_lhs; linarith
      have h_ne : Real.exp γ - 1 ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr hγ_neg).ne
      rw [div_mul_eq_mul_div, eq_div_iff h_ne]
      exact h_alg
    have h_h1_lt : h 1 < h 0 := by
      by_contra hle
      push Not at hle
      have h_le0 := h_anti (zero_le_one' ℝ)
      have h_eq0 : h 1 - h 0 = 0 := by linarith
      have h_const : ∀ u, h u = h 0 := fun u => by
        have := h_eq_u u; rw [h_eq0, zero_div, zero_mul] at this; linarith
      linarith [h_const u₁, h_const u₂]
    let σ : ℝ := (h 1 - h 0) / (Real.exp γ - 1)
    have hσ_pos : 0 < σ := div_pos_of_neg_of_neg (by linarith) (by linarith [Real.exp_lt_one_iff.mpr hγ_neg])
    let μ : ℝ := h 0 - σ
    let α_sh : ℝ := -1 / γ
    have hα_sh_pos : 0 < α_sh := div_pos_of_neg_of_neg (by norm_num) hγ_neg
    refine ⟨μ, σ, α_sh, hσ_pos, hα_sh_pos, eq_of_Ioo_le_iff (cdf_nonneg hCDF) (cdf_le_one hCDF)
      (fun x => by dsimp [frechetCDF]; split_ifs <;> positivity)
      (fun x => by
        dsimp [frechetCDF]; split_ifs with hx
        · norm_num
        · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (by
            push Not at hx; exact div_nonneg (sub_nonneg.mpr hx.le) hσ_pos.le) _)))
      (fun v hv x => ?_)⟩
    rw [h_v_iff v hv x]
    have h_hu : h (Real.log (-Real.log v)) = μ + σ * (-Real.log v) ^ γ := by
      have h1 := h_eq_u (Real.log (-Real.log v))
      have h_log_pos : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv.1 hv.2)
      have h_rpow : Real.exp (γ * Real.log (-Real.log v)) = (-Real.log v) ^ γ := by
        rw [mul_comm, Real.rpow_def_of_pos h_log_pos]
      rw [h_rpow] at h1
      dsimp [μ, σ]
      linarith
    rw [h_hu]
    dsimp [frechetCDF]
    by_cases hx : x ≤ μ
    · simp only [hx, ↓reduceIte]
      have h_not1 : ¬ (μ + σ * (-Real.log v) ^ γ ≤ x) := by
        have : 0 < σ * (-Real.log v) ^ γ :=
          mul_pos hσ_pos (Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hv.1 hv.2)) _)
        linarith
      have h_not2 : ¬ (v ≤ 0) := not_le.mpr hv.1
      simp [h_not1, h_not2]
    · push Not at hx
      simp only [hx.not_ge, ↓reduceIte]
      have h_log_pos : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv.1 hv.2)
      have hx_pos : 0 < (x - μ) / σ := div_pos (sub_pos.mpr hx) hσ_pos
      have h_iff_1 : μ + σ * (-Real.log v) ^ γ ≤ x ↔ (-Real.log v) ^ γ ≤ (x - μ) / σ := by
        rw [le_div_iff₀' hσ_pos]
        constructor <;> intro h <;> linarith
      rw [h_iff_1]
      constructor
      · intro h_le
        rw [← Real.log_le_iff_le_exp hv.1, ← neg_le_neg_iff, neg_neg]
        have h_pow : ((-Real.log v) ^ γ) ^ (-1 / γ) = (-Real.log v)⁻¹ := by
          rw [← Real.rpow_mul h_log_pos.le, mul_div_cancel₀ _ hγ_neg.ne, Real.rpow_neg_one]
        have h2 : (-Real.log v)⁻¹ ≤ ((x - μ) / σ) ^ (-1 / γ) := by
          rw [← h_pow]
          exact Real.rpow_le_rpow (Real.rpow_nonneg h_log_pos.le _) h_le hα_sh_pos.le
        have h_inv := inv_le_inv₀ (Real.rpow_pos_of_pos hx_pos _) (inv_pos.mpr h_log_pos) |>.mpr h2
        rw [inv_inv, ← Real.rpow_neg hx_pos.le, neg_div, neg_neg] at h_inv
        rwa [show -α_sh = 1 / γ by dsimp [α_sh]; ring]
      · intro h_le
        rw [← Real.log_le_iff_le_exp hv.1, ← neg_le_neg_iff, neg_neg] at h_le
        have h1 : (-Real.log v) ^ γ ≤ (((x - μ) / σ) ^ (-α_sh)) ^ γ :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx_pos _) h_le hγ_neg.le
        rw [← Real.rpow_mul hx_pos.le] at h1
        have h_exp_eq : -α_sh * γ = 1 := by
          dsimp [α_sh]; field_simp [hγ_neg.ne]
        rwa [h_exp_eq, Real.rpow_one] at h1
  · -- Case γ = 0: Gumbel
    left
    have h_add : ∀ u r : ℝ, h (u + r) - h 0 = (h u - h 0) + (h r - h 0) := by
      intro u r
      have h1 := h_ab r u
      have h2 := h_ab r 0
      rw [zero_add] at h2
      rw [hα_exp, hγ_0, zero_mul, Real.exp_zero, one_mul] at h1 h2
      linarith
    have h_lin : ∀ u : ℝ, h u - h 0 = u * (h 1 - h 0) :=
      antitone_additive_eq (fun u v huv => by linarith [h_anti huv]) h_add
    have h_h1_lt : h 1 < h 0 := by
      by_contra hle
      push Not at hle
      have h_le0 := h_anti (zero_le_one' ℝ)
      have h_eq0 : h 1 - h 0 = 0 := by linarith
      have h_const : ∀ u, h u = h 0 := fun u => by have := h_lin u; rw [h_eq0, mul_zero] at this; linarith
      linarith [h_const u₁, h_const u₂]
    let σ : ℝ := -(h 1 - h 0)
    have hσ_pos : 0 < σ := by linarith
    let μ : ℝ := h 0
    refine ⟨μ, σ, hσ_pos, eq_of_Ioo_le_iff (cdf_nonneg hCDF) (cdf_le_one hCDF)
      (fun x => by dsimp [gumbelCDF]; exact (Real.exp_pos _).le)
      (fun x => by dsimp [gumbelCDF]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le))
      (fun v hv x => ?_)⟩
    rw [h_v_iff v hv x]
    have h_hu : h (Real.log (-Real.log v)) = μ - σ * Real.log (-Real.log v) := by
      have := h_lin (Real.log (-Real.log v))
      dsimp [μ, σ] at *
      linarith
    rw [h_hu]
    dsimp [gumbelCDF]
    have h_log_pos : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv.1 hv.2)
    rw [← Real.log_le_iff_le_exp hv.1]
    calc μ - σ * Real.log (-Real.log v) ≤ x
        ↔ (μ - x) / σ ≤ Real.log (-Real.log v) := by
          rw [div_le_iff₀ hσ_pos]
          constructor <;> intro h <;> linarith
      _ ↔ Real.exp ((μ - x) / σ) ≤ -Real.log v := by
          rw [← Real.exp_le_exp, Real.exp_log h_log_pos]
      _ ↔ Real.log v ≤ -Real.exp (-((x - μ) / σ)) := by
          rw [show (μ - x) / σ = -((x - μ) / σ) by ring]
          exact ⟨fun h => by linarith, fun h => by linarith⟩
  · -- Case γ > 0: Weibull
    right; right
    have h_eq_u : ∀ u : ℝ, h u - h 0 =
        ((h 1 - h 0) / (Real.exp γ - 1)) * (Real.exp (γ * u) - 1) := by
      intro u
      have h_u1 := h_ab 1 u
      have h_1u := h_ab u 1
      have h_01 := h_ab 1 0
      have h_0u := h_ab u 0
      rw [zero_add, hα_exp] at h_01 h_0u
      rw [hα_exp] at h_u1 h_1u
      rw [add_comm u 1] at h_u1
      have h_lhs : h (1 + u) = Real.exp (γ * 1) * (h u - h 0) + h 1 := by linarith
      have h_rhs : h (1 + u) = Real.exp (γ * u) * (h 1 - h 0) + h u := by linarith
      have h_alg : (h u - h 0) * (Real.exp γ - 1) = (h 1 - h 0) * (Real.exp (γ * u) - 1) := by
        rw [mul_one] at h_lhs; linarith
      have h_ne : Real.exp γ - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hγ_pos).ne'
      rw [div_mul_eq_mul_div, eq_div_iff h_ne]
      exact h_alg
    have h_h1_lt : h 1 < h 0 := by
      by_contra hle
      push Not at hle
      have h_le0 := h_anti (zero_le_one' ℝ)
      have h_eq0 : h 1 - h 0 = 0 := by linarith
      have h_const : ∀ u, h u = h 0 := fun u => by
        have := h_eq_u u; rw [h_eq0, zero_div, zero_mul] at this; linarith
      linarith [h_const u₁, h_const u₂]
    let σ : ℝ := -((h 1 - h 0) / (Real.exp γ - 1))
    have hσ_pos : 0 < σ := by
      have : (h 1 - h 0) / (Real.exp γ - 1) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by linarith [Real.one_lt_exp_iff.mpr hγ_pos])
      linarith
    let μ : ℝ := h 0 + σ
    let α_sh : ℝ := 1 / γ
    have hα_sh_pos : 0 < α_sh := div_pos one_pos hγ_pos
    refine ⟨μ, σ, α_sh, hσ_pos, hα_sh_pos, eq_of_Ioo_le_iff (cdf_nonneg hCDF) (cdf_le_one hCDF)
      (fun x => by dsimp [weibullCDF]; split_ifs <;> positivity)
      (fun x => by
        dsimp [weibullCDF]; split_ifs with hx
        · exact le_rfl
        · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (by
            push Not at hx; exact div_nonneg (sub_nonneg.mpr hx.le) hσ_pos.le) _)))
      (fun v hv x => ?_)⟩
    rw [h_v_iff v hv x]
    have h_hu : h (Real.log (-Real.log v)) = μ - σ * (-Real.log v) ^ γ := by
      have h1 := h_eq_u (Real.log (-Real.log v))
      have h_log_pos : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv.1 hv.2)
      have h_rpow : Real.exp (γ * Real.log (-Real.log v)) = (-Real.log v) ^ γ := by
        rw [mul_comm, Real.rpow_def_of_pos h_log_pos]
      rw [h_rpow] at h1
      dsimp [μ, σ]
      linarith
    rw [h_hu]
    dsimp [weibullCDF]
    by_cases hx : μ ≤ x
    · simp only [hx, ↓reduceIte]
      have h_yes1 : μ - σ * (-Real.log v) ^ γ ≤ x := by
        have : 0 < σ * (-Real.log v) ^ γ :=
          mul_pos hσ_pos (Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hv.1 hv.2)) _)
        linarith
      have h_yes2 : v ≤ 1 := hv.2.le
      simp [h_yes1, h_yes2]
    · push Not at hx
      simp only [hx.not_ge, ↓reduceIte]
      have h_log_pos : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv.1 hv.2)
      have hx_pos : 0 < (μ - x) / σ := div_pos (sub_pos.mpr hx) hσ_pos
      rw [sub_le_iff_le_add', ← sub_le_iff_le_add, ← div_le_iff₀' hσ_pos]
      constructor
      · intro h_le
        rw [← Real.log_le_iff_le_exp hv.1, ← neg_le_neg_iff, neg_neg]
        have h1 : (((μ - x) / σ) ^ α_sh) ≤ ((-Real.log v) ^ γ) ^ α_sh :=
          Real.rpow_le_rpow hx_pos.le h_le hα_sh_pos.le
        have h_pow : ((-Real.log v) ^ γ) ^ α_sh = -Real.log v := by
          rw [← Real.rpow_mul h_log_pos.le]
          dsimp [α_sh]
          rw [mul_one_div_cancel hγ_pos.ne', Real.rpow_one]
        rwa [h_pow] at h1
      · intro h_le
        rw [← Real.log_le_iff_le_exp hv.1, ← neg_le_neg_iff, neg_neg] at h_le
        have h1 : (((μ - x) / σ) ^ α_sh) ^ γ ≤ (-Real.log v) ^ γ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) h_le hγ_pos.le
        rw [← Real.rpow_mul hx_pos.le] at h1
        have h_exp_eq : α_sh * γ = 1 := by
          dsimp [α_sh]; field_simp [hγ_pos.ne']
        rwa [h_exp_eq, Real.rpow_one] at h1

end FisherTippettGnedenko
