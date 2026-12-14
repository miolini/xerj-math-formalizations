/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Pickands-Balkema-de Haan Theorem

This file formalizes the Pickands-Balkema-de Haan theorem (1974/1975), the second theorem of
extreme value theory (peaks-over-threshold): for a cumulative distribution function `F` and
shape parameter `ξ : ℝ`, the conditional excess distribution `F_u(σ(u) y) = P(X - u ≤ σ(u) y | X > u)`
converges uniformly in `y ≥ 0` to the Generalized Pareto Distribution `H_{ξ, 1}(y)` as `u`
approaches the upper endpoint `x_F` from below if and only if `F` lies in the max-domain of
attraction of the Generalized Extreme Value distribution `G_ξ`.

## Main results
* `PickandsBalkemaDeHaan.pickands_balkema_de_haan`: Equivalence between uniform convergence of
  rescaled conditional excess distributions to `H_{ξ, 1}` and membership in `MDA(G_ξ)`.
-/

@[expose] public section

open Filter Topology

namespace PickandsBalkemaDeHaan

section DistributionDefs

/-- A cumulative distribution function on `ℝ`: monotone, right-continuous, with limits `0` at `-∞`
and `1` at `+∞`. -/
structure IsCdf (F : ℝ → ℝ) : Prop where
  monotone : Monotone F
  tendsto_atBot : Tendsto F atBot (𝓝 0)
  tendsto_atTop : Tendsto F atTop (𝓝 1)
  right_continuous : ∀ x : ℝ, ContinuousWithinAt F (Set.Ici x) x

/-- Upper endpoint `x_F = sup {x : ℝ | F x < 1}` in `EReal`. -/
noncomputable def upperEndpoint (F : ℝ → ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' {x : ℝ | F x < 1})

/-- The filter of thresholds `u → x_F⁻` approaching the upper endpoint from below. -/
noncomputable def approachEndpoint (F : ℝ → ℝ) : Filter ℝ :=
  if upperEndpoint F = ⊤ then atTop
  else if upperEndpoint F = ⊥ then ⊥
  else 𝓝[<] (upperEndpoint F).toReal

/-- Generalized Pareto Distribution (GPD) CDF with shape `ξ : ℝ` and scale `β > 0`. -/
noncomputable def gpdCdf (ξ β y : ℝ) : ℝ :=
  if y < 0 then 0
  else if ξ = 0 then 1 - Real.exp (-y / β)
  else if 0 < ξ then 1 - (1 + ξ * y / β) ^ (-(1 / ξ))
  else if y < -β / ξ then 1 - (1 + ξ * y / β) ^ (-(1 / ξ)) else 1

/-- Generalized Extreme Value (GEV) distribution CDF with shape `ξ : ℝ`. -/
noncomputable def gevCdf (ξ y : ℝ) : ℝ :=
  if ξ = 0 then Real.exp (-Real.exp (-y))
  else if 0 < 1 + ξ * y then Real.exp (-(1 + ξ * y) ^ (-(1 / ξ)))
  else if 0 < ξ then 0 else 1

/-- Conditional excess distribution `F_u(y) = (F(u + y) - F u) / (1 - F u)`. -/
noncomputable def excessCdf (F : ℝ → ℝ) (u y : ℝ) : ℝ :=
  (F (u + y) - F u) / (1 - F u)

/-- `F` lies in the max-domain of attraction of `G_ξ`. -/
def InMaxDomainOfAttraction (F : ℝ → ℝ) (ξ : ℝ) : Prop :=
  ∃ (a b : ℕ → ℝ), (∀ n, 0 < a n) ∧
    ∀ y : ℝ, Tendsto (fun n => (F (a n * y + b n)) ^ n) atTop (𝓝 (gevCdf ξ y))

/-- The rescaled conditional excess distribution `F_u(σ(u) y)` converges uniformly in `y ≥ 0`
to `gpdCdf ξ 1 y` as `u → x_F⁻`. -/
def ExcessConvergesToGPD (F : ℝ → ℝ) (ξ : ℝ) : Prop :=
  ∃ σ : ℝ → ℝ, (∀ u, 0 < σ u) ∧
    Tendsto (fun u => ⨆ y : Set.Ici (0 : ℝ), |excessCdf F u (σ u * y) - gpdCdf ξ 1 y|)
      (approachEndpoint F) (𝓝 0)

end DistributionDefs

section BasicProperties

private lemma isCdf_nonneg {F : ℝ → ℝ} (hF : IsCdf F) (x : ℝ) : 0 ≤ F x := by
  have h_le : ∀ y ≤ x, F y ≤ F x := fun y hy => hF.monotone hy
  exact le_of_tendsto hF.tendsto_atBot (eventually_atBot.mpr ⟨x, fun y hy => h_le y hy⟩)

private lemma isCdf_le_one {F : ℝ → ℝ} (hF : IsCdf F) (x : ℝ) : F x ≤ 1 := by
  have h_le : ∀ y ≥ x, F x ≤ F y := fun y hy => hF.monotone hy
  exact ge_of_tendsto hF.tendsto_atTop (eventually_atTop.mpr ⟨x, fun y hy => h_le y hy⟩)

private lemma isCdf_exists_lt_one {F : ℝ → ℝ} (hF : IsCdf F) : ∃ x : ℝ, F x < 1 := by
  have h_ev := hF.tendsto_atBot.eventually (Iio_mem_nhds one_pos)
  obtain ⟨x, hx⟩ := eventually_atBot.mp h_ev
  exact ⟨x, hx x le_rfl⟩

private lemma upperEndpoint_ne_bot {F : ℝ → ℝ} (hF : IsCdf F) : upperEndpoint F ≠ ⊥ := by
  obtain ⟨x, hx⟩ := isCdf_exists_lt_one hF
  intro h_bot
  have h_le : (x : EReal) ≤ upperEndpoint F :=
    le_sSup ⟨x, hx, rfl⟩
  rw [h_bot] at h_le
  exact EReal.coe_ne_bot x (le_bot_iff.mp h_le)

private lemma lt_upperEndpoint_iff {F : ℝ → ℝ} (hF : IsCdf F) (u : ℝ) :
    (u : EReal) < upperEndpoint F ↔ F u < 1 := by
  constructor
  · intro hu
    by_contra h_ge
    push Not at h_ge
    have h_ge1 : F u = 1 := le_antisymm (isCdf_le_one hF u) h_ge
    have h_ub : upperEndpoint F ≤ (u : EReal) := by
      apply sSup_le
      rintro _ ⟨x, hx, rfl⟩
      rw [EReal.coe_le_coe_iff]
      by_contra h_gt
      push Not at h_gt
      have : F u ≤ F x := hF.monotone h_gt.le
      have hx' : F x < 1 := hx
      linarith
    exact absurd (lt_of_lt_of_le hu h_ub) (lt_irrefl _)
  · intro hu
    have h_ev : ∀ᶠ x in 𝓝[≥] u, F x < 1 := hF.right_continuous u (Iio_mem_nhds hu)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
    obtain ⟨δ, hδ, h_ball⟩ := h_ev
    have h_lt1 : F (u + δ / 2) < 1 := by
      apply h_ball
      · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        linarith
      · exact Set.mem_Ici.mpr (by linarith)
    have h_le : ((u + δ / 2 : ℝ) : EReal) ≤ upperEndpoint F :=
      le_sSup ⟨u + δ / 2, h_lt1, rfl⟩
    have h_lt : (u : EReal) < ((u + δ / 2 : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]
      linarith
    exact lt_of_lt_of_le h_lt h_le

private lemma approachEndpoint_neBot {F : ℝ → ℝ} (hF : IsCdf F) :
    (approachEndpoint F).NeBot := by
  unfold approachEndpoint
  split_ifs with h1 h2
  · exact atTop_neBot
  · exact absurd h2 (upperEndpoint_ne_bot hF)
  · exact mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Iio])

private lemma eventually_lt_one_approachEndpoint {F : ℝ → ℝ} (hF : IsCdf F) :
    ∀ᶠ u in approachEndpoint F, F u < 1 := by
  unfold approachEndpoint
  split_ifs with h1 h2
  · rw [eventually_atTop]
    refine ⟨0, fun u _ => ?_⟩
    rw [← lt_upperEndpoint_iff hF, h1]
    exact EReal.coe_lt_top u
  · exact absurd h2 (upperEndpoint_ne_bot hF)
  · have h_ev : ∀ᶠ u in 𝓝[<] (upperEndpoint F).toReal, u < (upperEndpoint F).toReal :=
      eventually_nhdsWithin_of_forall fun _ h => h
    refine h_ev.mono fun u hu => ?_
    rw [← lt_upperEndpoint_iff hF]
    have h_eq : ((upperEndpoint F).toReal : EReal) = upperEndpoint F :=
      EReal.coe_toReal h1 h2
    rw [← h_eq, EReal.coe_lt_coe_iff]
    exact hu

private lemma approachEndpoint_mono_tendsto {F : ℝ → ℝ} (hF : IsCdf F)
    {x : ℕ → ℝ} (hx_lt : ∀ n, F (x n) < 1)
    (hx_lim : Tendsto (fun n => F (x n)) atTop (𝓝 1)) :
    Tendsto F (approachEndpoint F) (𝓝 1) := by
  unfold approachEndpoint
  split_ifs with h1 h2
  · exact hF.tendsto_atTop
  · exact absurd h2 (upperEndpoint_ne_bot hF)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1)))
    have hxN_lt : (x N : EReal) < upperEndpoint F := (lt_upperEndpoint_iff hF (x N)).mpr (hx_lt N)
    have h_eq : ((upperEndpoint F).toReal : EReal) = upperEndpoint F := EReal.coe_toReal h1 h2
    rw [← h_eq, EReal.coe_lt_coe_iff] at hxN_lt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨(upperEndpoint F).toReal - x N, sub_pos.mpr hxN_lt, fun u hu_ball hu_mem => ?_⟩
    rw [Set.mem_Iio] at hu_mem
    have hu_gt : x N < u := by
      rw [Real.dist_eq, abs_lt] at hu_ball
      linarith
    have hFu_ge : 1 - ε < F u := lt_of_lt_of_le (hN N le_rfl) (hF.monotone hu_gt.le)
    have hFu_le : F u ≤ 1 := isCdf_le_one hF u
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

private lemma tendsto_approachEndpoint_of_tendsto_one {F : ℝ → ℝ} (hF : IsCdf F)
    {u : ℕ → ℝ} (hu_lt : ∀ᶠ n in atTop, F (u n) < 1)
    (hu_lim : Tendsto (fun n => F (u n)) atTop (𝓝 1)) :
    Tendsto u atTop (approachEndpoint F) := by
  unfold approachEndpoint
  split_ifs with h1 h2
  · rw [tendsto_atTop]
    intro M
    have hFM_lt : F M < 1 := by
      rw [← lt_upperEndpoint_iff hF, h1]
      exact EReal.coe_lt_top M
    have h_ev := hu_lim.eventually (Ioi_mem_nhds hFM_lt)
    refine h_ev.mono fun n hn => ?_
    by_contra h_le
    push Not at h_le
    have := hF.monotone h_le.le
    linarith
  · exact absurd h2 (upperEndpoint_ne_bot hF)
  · have h_eq : ((upperEndpoint F).toReal : EReal) = upperEndpoint F := EReal.coe_toReal h1 h2
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      let v := (upperEndpoint F).toReal - ε
      have hv_lt : (v : EReal) < upperEndpoint F := by
        rw [← h_eq, EReal.coe_lt_coe_iff]
        linarith
      have hFv_lt : F v < 1 := (lt_upperEndpoint_iff hF v).mp hv_lt
      have h_ev := (hu_lim.eventually (Ioi_mem_nhds hFv_lt)).and hu_lt
      refine h_ev.mono fun n ⟨hn1, hn2⟩ => ?_
      have hun_gt : v < u n := by
        by_contra h_le
        push Not at h_le
        have := hF.monotone h_le
        linarith
      have hun_lt : u n < (upperEndpoint F).toReal := by
        have := (lt_upperEndpoint_iff hF (u n)).mpr hn2
        rwa [← h_eq, EReal.coe_lt_coe_iff] at this
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · refine hu_lt.mono fun n hn => ?_
      rw [Set.mem_Iio]
      have := (lt_upperEndpoint_iff hF (u n)).mpr hn
      rwa [← h_eq, EReal.coe_lt_coe_iff] at this

end BasicProperties

section GpdGevProps

private lemma gpdCdf_zero (ξ : ℝ) : gpdCdf ξ 1 0 = 0 := by
  unfold gpdCdf
  by_cases hξ0 : ξ = 0
  · simp [hξ0]
  · by_cases hξ_pos : 0 < ξ
    · simp [hξ0, hξ_pos]
    · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
      have h_pos : 0 < -1 / ξ := div_pos_of_neg_of_neg (by norm_num) hξ_neg
      simp [hξ0, hξ_pos, h_pos]

private lemma gpdCdf_nonneg (ξ y : ℝ) : 0 ≤ gpdCdf ξ 1 y := by
  unfold gpdCdf
  split_ifs with h1 h2 h3 h4
  · exact le_rfl
  · rw [sub_nonneg, Real.exp_le_one_iff]
    linarith
  · rw [sub_nonneg]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · have : 0 ≤ ξ * y := mul_nonneg h3.le (not_lt.mp h1)
      linarith
    · rw [neg_nonpos, one_div_nonneg]
      exact h3.le
  · rw [sub_nonneg]
    have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp h3) h2
    have h_pos : 0 < 1 + ξ * y / 1 := by
      rw [div_one]
      have : ξ * y > -1 := by
        have := (lt_div_iff_of_neg hξ_neg).mp h4
        linarith
      linarith
    have h_le1 : 1 + ξ * y / 1 ≤ 1 := by
      rw [div_one]
      have : ξ * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hξ_neg.le (not_lt.mp h1)
      linarith
    apply Real.rpow_le_one h_pos.le h_le1
    rw [neg_nonneg, one_div_nonpos]
    exact hξ_neg.le
  · exact zero_le_one

private lemma gpdCdf_le_one (ξ y : ℝ) : gpdCdf ξ 1 y ≤ 1 := by
  unfold gpdCdf
  split_ifs with h1 h2 h3 h4
  · exact zero_le_one
  · linarith [Real.exp_pos (-y / 1)]
  · have h_pos : 0 < 1 + ξ * y / 1 := by
      have : 0 ≤ ξ * y := mul_nonneg h3.le (not_lt.mp h1)
      linarith
    linarith [Real.rpow_pos_of_pos h_pos (-(1 / ξ))]
  · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp h3) h2
    have h_pos : 0 < 1 + ξ * y / 1 := by
      rw [div_one]
      have := (lt_div_iff_of_neg hξ_neg).mp h4
      linarith
    linarith [Real.rpow_pos_of_pos h_pos (-(1 / ξ))]
  · exact le_rfl

private lemma gpdCdf_mono (ξ : ℝ) : Monotone (gpdCdf ξ 1) := by
  intro y₁ y₂ hy
  by_cases hy₁ : y₁ < 0
  · unfold gpdCdf
    simp only [hy₁, ↓reduceIte]
    exact gpdCdf_nonneg ξ y₂
  · have hy₂ : ¬ y₂ < 0 := fun h => hy₁ (lt_of_le_of_lt hy h)
    have hy₁_nn : 0 ≤ y₁ := not_lt.mp hy₁
    have hy₂_nn : 0 ≤ y₂ := not_lt.mp hy₂
    by_cases hξ0 : ξ = 0
    · unfold gpdCdf
      simp only [hy₁, ↓reduceIte, hy₂, hξ0, div_one]
      linarith [Real.exp_le_exp.mpr (neg_le_neg hy)]
    · by_cases hξ_pos : 0 < ξ
      · unfold gpdCdf
        simp only [hy₁, ↓reduceIte, hy₂, hξ0, hξ_pos, div_one]
        rw [sub_le_sub_iff_left]
        have h_pos₁ : 0 < 1 + ξ * y₁ := by nlinarith
        apply Real.rpow_le_rpow_of_nonpos h_pos₁ (by nlinarith)
        rw [neg_nonpos, one_div_nonneg]
        exact hξ_pos.le
      · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
        unfold gpdCdf
        simp only [hy₁, ↓reduceIte, hy₂, hξ0, hξ_pos, div_one]
        by_cases h4 : y₁ < -1 / ξ <;> by_cases h5 : y₂ < -1 / ξ <;>
          simp only [h4, h5, ↓reduceIte]
        · rw [sub_le_sub_iff_left]
          have h_pos₂ : 0 < 1 + ξ * y₂ := by
            have := (lt_div_iff_of_neg hξ_neg).mp h5
            linarith
          apply Real.rpow_le_rpow h_pos₂.le (by nlinarith)
          rw [neg_nonneg, one_div_nonpos]
          exact hξ_neg.le
        · rw [sub_le_iff_le_add]
          have h_pos₁ : 0 < 1 + ξ * y₁ := by
            have := (lt_div_iff_of_neg hξ_neg).mp h4
            linarith
          have h_nn : 0 ≤ (1 + ξ * y₁) ^ (-(1 / ξ)) := Real.rpow_nonneg h_pos₁.le _
          linarith
        · exfalso
          exact h4 (lt_of_le_of_lt hy h5)
        · exact le_rfl

private lemma gpdCdf_strictMonoOn (ξ : ℝ) :
    StrictMonoOn (gpdCdf ξ 1) {y : ℝ | 0 ≤ y ∧ (ξ < 0 → y ≤ -1 / ξ)} := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hy₁_lt : ¬ y₁ < 0 := not_lt.mpr hy₁.1
  have hy₂_lt : ¬ y₂ < 0 := not_lt.mpr hy₂.1
  by_cases hξ0 : ξ = 0
  · unfold gpdCdf
    simp only [hy₁_lt, ↓reduceIte, hy₂_lt, hξ0, div_one]
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hy)]
  · by_cases hξ_pos : 0 < ξ
    · unfold gpdCdf
      simp only [hy₁_lt, ↓reduceIte, hy₂_lt, hξ0, hξ_pos, div_one]
      rw [sub_lt_sub_iff_left]
      have h_pos₁ : 0 < 1 + ξ * y₁ := by nlinarith [hy₁.1]
      apply Real.rpow_lt_rpow_of_neg h_pos₁ (by nlinarith)
      rw [neg_neg_iff_pos, one_div_pos]
      exact hξ_pos
    · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
      unfold gpdCdf
      simp only [hy₁_lt, ↓reduceIte, hy₂_lt, hξ0, hξ_pos, div_one]
      have h_lt1 : y₁ < -1 / ξ := lt_of_lt_of_le hy (hy₂.2 hξ_neg)
      simp only [h_lt1, ↓reduceIte]
      by_cases h_lt2 : y₂ < -1 / ξ
      · simp only [h_lt2, ↓reduceIte, sub_lt_sub_iff_left]
        have h_pos₂ : 0 < 1 + ξ * y₂ := by
          have := (lt_div_iff_of_neg hξ_neg).mp h_lt2
          linarith
        apply Real.rpow_lt_rpow h_pos₂.le (by nlinarith)
        rw [neg_pos, one_div_neg]
        exact hξ_neg
      · simp only [h_lt2, ↓reduceIte, sub_lt_self_iff]
        have h_pos₁ : 0 < 1 + ξ * y₁ := by
          have := (lt_div_iff_of_neg hξ_neg).mp h_lt1
          linarith
        exact Real.rpow_pos_of_pos h_pos₁ _

private lemma gpdCdf_continuousOn (ξ : ℝ) : ContinuousOn (gpdCdf ξ 1) (Set.Ici 0) := by
  intro y hy
  rw [Set.mem_Ici] at hy
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have h_eq : ∀ x ∈ Set.Ici (0 : ℝ), gpdCdf 0 1 x = 1 - Real.exp (-x) := by
      intro x hx
      unfold gpdCdf
      simp [not_lt.mpr (Set.mem_Ici.mp hx)]
    exact (Continuous.continuousWithinAt (by fun_prop)).congr
      (fun x hx => h_eq x hx) (h_eq y hy)
  · by_cases hξ_pos : 0 < ξ
    · have h_eq : ∀ x ∈ Set.Ici (0 : ℝ), gpdCdf ξ 1 x = 1 - (1 + ξ * x) ^ (-(1 / ξ)) := by
        intro x hx
        unfold gpdCdf
        simp [not_lt.mpr (Set.mem_Ici.mp hx), hξ0, hξ_pos]
      refine ContinuousWithinAt.congr ?_ (fun x hx => h_eq x hx) (h_eq y hy)
      have h_pos : 1 + ξ * y ≠ 0 := by nlinarith
      exact (continuousAt_const.sub ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow
        continuousAt_const (Or.inl h_pos))).continuousWithinAt
    · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
      have h_eq : ∀ x ∈ Set.Ici (0 : ℝ),
          gpdCdf ξ 1 x = 1 - (max (1 + ξ * x) 0) ^ (-(1 / ξ)) := by
        intro x hx
        unfold gpdCdf
        simp only [not_lt.mpr (Set.mem_Ici.mp hx), ↓reduceIte, hξ0, hξ_pos, div_one]
        split_ifs with h_lt
        · have h_pos : 0 < 1 + ξ * x := by
            have := (lt_div_iff_of_neg hξ_neg).mp h_lt
            linarith
          rw [max_eq_left h_pos.le]
        · have h_le : 1 + ξ * x ≤ 0 := by
            have h_ge : -1 / ξ ≤ x := not_lt.mp h_lt
            have := mul_le_mul_of_nonpos_left h_ge hξ_neg.le
            have h_eq : ξ * (-1 / ξ) = -1 := by field_simp
            linarith
          rw [max_eq_right h_le, Real.zero_rpow (by
            rw [neg_ne_zero]
            exact one_div_ne_zero hξ0), sub_zero]
      refine ContinuousWithinAt.congr ?_ (fun x hx => h_eq x hx) (h_eq y hy)
      have h_exp_pos : 0 < -(1 / ξ) := by
        rw [neg_pos, one_div_neg]
        exact hξ_neg
      exact (Continuous.continuousWithinAt (continuous_const.sub
        (((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const).rpow_const
          (fun _ => Or.inr h_exp_pos.le)))).mono (fun _ h => h)

private lemma gpdCdf_tendsto_one (ξ : ℝ) : Tendsto (gpdCdf ξ 1) atTop (𝓝 1) := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have h_ev : ∀ᶠ y in atTop, gpdCdf 0 1 y = 1 - Real.exp (-y) := by
      refine eventually_atTop.mpr ⟨0, fun y hy => ?_⟩
      unfold gpdCdf
      simp [not_lt.mpr hy]
    rw [tendsto_congr' h_ev]
    have h_exp : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using tendsto_const_nhds.sub h_exp
  · by_cases hξ_pos : 0 < ξ
    · have h_ev : ∀ᶠ y in atTop, gpdCdf ξ 1 y = 1 - (1 + ξ * y) ^ (-(1 / ξ)) := by
        refine eventually_atTop.mpr ⟨0, fun y hy => ?_⟩
        unfold gpdCdf
        simp [not_lt.mpr hy, hξ0, hξ_pos]
      rw [tendsto_congr' h_ev]
      have h_base : Tendsto (fun y : ℝ => 1 + ξ * y) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hξ_pos)
      have h_pow : Tendsto (fun y : ℝ => (1 + ξ * y) ^ (-(1 / ξ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (one_div_pos.mpr hξ_pos)).comp h_base
      simpa using tendsto_const_nhds.sub h_pow
    · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
      have h_ev : ∀ᶠ y in atTop, gpdCdf ξ 1 y = 1 := by
        refine eventually_atTop.mpr ⟨max 0 (-1 / ξ), fun y hy => ?_⟩
        have hy0 : ¬ y < 0 := not_lt.mpr (le_trans (le_max_left _ _) hy)
        have hy1 : ¬ y < -1 / ξ := not_lt.mpr (le_trans (le_max_right _ _) hy)
        unfold gpdCdf
        simp [hy0, hξ0, hξ_pos, hy1]
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h => h.symm)

private lemma gpdCdf_uniformContinuousOn (ξ : ℝ) :
    UniformContinuousOn (gpdCdf ξ 1) (Set.Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨K, hK_pos, hK⟩ : ∃ K > 0, 1 - gpdCdf ξ 1 K < ε / 2 := by
    have h_ev := (gpdCdf_tendsto_one ξ).eventually (Ioi_mem_nhds (by linarith : 1 - ε / 2 < 1))
    obtain ⟨K, hK⟩ := eventually_atTop.mp h_ev
    refine ⟨max K 1, by positivity, ?_⟩
    have := hK (max K 1) (le_max_left _ _)
    linarith
  have h_uc : UniformContinuousOn (gpdCdf ξ 1) (Set.Icc 0 (K + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((gpdCdf_continuousOn ξ).mono Set.Icc_subset_Ici_self)
  rw [Metric.uniformContinuousOn_iff] at h_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := h_uc (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun x hx y hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  by_cases h_both : x ≤ K + 1 ∧ y ≤ K + 1
  · have h_lt := hδ x ⟨hx, h_both.1⟩ y ⟨hy, h_both.2⟩ (by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le hxy (min_le_left _ _))
    rw [Real.dist_eq] at h_lt
    linarith
  · have h_ge_K : K ≤ x ∧ K ≤ y := by
      have h1 : |x - y| < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
      rw [abs_lt] at h1
      rcases not_and_or.mp h_both with hx_gt | hy_gt
      · push Not at hx_gt
        exact ⟨by linarith, by linarith⟩
      · push Not at hy_gt
        exact ⟨by linarith, by linarith⟩
    have hx1 : gpdCdf ξ 1 K ≤ gpdCdf ξ 1 x := gpdCdf_mono ξ h_ge_K.1
    have hy1 : gpdCdf ξ 1 K ≤ gpdCdf ξ 1 y := gpdCdf_mono ξ h_ge_K.2
    have hx2 : gpdCdf ξ 1 x ≤ 1 := gpdCdf_le_one ξ x
    have hy2 : gpdCdf ξ 1 y ≤ 1 := gpdCdf_le_one ξ y
    rw [abs_lt]
    constructor <;> linarith

private lemma gevCdf_zero (ξ : ℝ) : gevCdf ξ 0 = Real.exp (-1) := by
  unfold gevCdf
  by_cases hξ0 : ξ = 0 <;> simp [hξ0]

private lemma gevCdf_nonneg (ξ y : ℝ) : 0 ≤ gevCdf ξ y := by
  unfold gevCdf
  split_ifs
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le
  · exact le_rfl
  · exact zero_le_one

private lemma gevCdf_le_one (ξ y : ℝ) : gevCdf ξ y ≤ 1 := by
  unfold gevCdf
  split_ifs with h1 h2
  · rw [Real.exp_le_one_iff, neg_nonpos]
    exact (Real.exp_pos _).le
  · rw [Real.exp_le_one_iff, neg_nonpos]
    exact Real.rpow_nonneg h2.le _
  · exact zero_le_one
  · exact le_rfl

private lemma gevCdf_pos_of_nonneg {ξ y : ℝ} (hy : 0 ≤ y) : 0 < gevCdf ξ y := by
  unfold gevCdf
  split_ifs
  · exact Real.exp_pos _
  · exact Real.exp_pos _
  · exfalso; nlinarith
  · exact one_pos

private lemma neg_log_gevCdf_eq_one_sub_gpdCdf {ξ y : ℝ} (hy : 0 ≤ y) :
    -Real.log (gevCdf ξ y) = 1 - gpdCdf ξ 1 y := by
  have hy_lt : ¬ y < 0 := not_lt.mpr hy
  by_cases hξ0 : ξ = 0
  · subst hξ0
    unfold gevCdf gpdCdf
    simp [hy_lt, Real.log_exp]
  · by_cases hξ_pos : 0 < ξ
    · have h_pos : 0 < 1 + ξ * y := by nlinarith
      unfold gevCdf gpdCdf
      simp [hy_lt, hξ0, hξ_pos, h_pos, Real.log_exp]
    · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
      unfold gevCdf gpdCdf
      simp only [hy_lt, ↓reduceIte, hξ0, hξ_pos, div_one]
      by_cases h_lt : y < -1 / ξ
      · have h_pos : 0 < 1 + ξ * y := by
          have := (lt_div_iff_of_neg hξ_neg).mp h_lt
          linarith
        simp [h_pos, h_lt, Real.log_exp]
      · have h_le : 1 + ξ * y ≤ 0 := by
          have h_ge : -1 / ξ ≤ y := not_lt.mp h_lt
          have := mul_le_mul_of_nonpos_left h_ge hξ_neg.le
          have h_eq : ξ * (-1 / ξ) = -1 := by field_simp
          linarith
        simp [not_lt.mpr h_le, h_lt]

private lemma neg_log_gevCdf_eq_of_pos {ξ y : ℝ} (h_pos : 0 < 1 + ξ * y) :
    -Real.log (gevCdf ξ y) = if ξ = 0 then Real.exp (-y) else (1 + ξ * y) ^ (-(1 / ξ)) := by
  unfold gevCdf
  by_cases hξ0 : ξ = 0
  · simp [hξ0, Real.log_exp]
  · simp [hξ0, h_pos, Real.log_exp]

end GpdGevProps

section LogExpHelpers

private lemma log_one_sub_bounds {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    -q - 2 * q ^ 2 ≤ Real.log (1 - q) ∧ Real.log (1 - q) ≤ -q := by
  have h1mq_pos : 0 < 1 - q := by linarith
  refine ⟨?_, ?_⟩
  · have h_inv : Real.log ((1 - q)⁻¹) ≤ (1 - q)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1mq_pos)
    rw [Real.log_inv] at h_inv
    have h_alg : (1 - q)⁻¹ - 1 ≤ q + 2 * q ^ 2 := by
      rw [inv_eq_one_div, div_sub_one h1mq_pos.ne', div_le_iff₀ h1mq_pos]
      nlinarith [sq_nonneg q]
    linarith
  · linarith [Real.log_le_sub_one_of_pos h1mq_pos]

private lemma tendsto_pow_nat_of_mul_sub {p : ℕ → ℝ} {c : ℝ}
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hc : Tendsto (fun n : ℕ => (n : ℝ) * (1 - p n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (p n) ^ n) atTop (𝓝 (Real.exp (-c))) := by
  have hq_lim : Tendsto (fun n : ℕ => 1 - p n) atTop (𝓝 0) := by
    have h_div : Tendsto (fun n : ℕ => ((n : ℝ) * (1 - p n)) / (n : ℝ)) atTop (𝓝 (c * 0)) := by
      simpa [div_eq_mul_inv] using hc.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h_div
    refine h_div.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have h_log_lim : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (p n)) atTop (𝓝 (-c)) := by
    have h_ev : ∀ᶠ n : ℕ in atTop,
        -((n : ℝ) * (1 - p n)) - 2 * ((n : ℝ) * (1 - p n)) * (1 - p n) ≤
          (n : ℝ) * Real.log (p n) ∧
        (n : ℝ) * Real.log (p n) ≤ -((n : ℝ) * (1 - p n)) := by
      filter_upwards [hp, hq_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hq_le
      have hq0 : 0 ≤ 1 - p n := sub_nonneg.mpr hn.2
      have h_bds := log_one_sub_bounds hq0 hq_le
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : 1 - (1 - p n) = p n := by ring
      rw [h1] at h_bds
      constructor
      · have := mul_le_mul_of_nonneg_left h_bds.1 hn0
        linarith
      · have := mul_le_mul_of_nonneg_left h_bds.2 hn0
        linarith
    have h_lo : Tendsto (fun n : ℕ => -((n : ℝ) * (1 - p n)) - 2 * ((n : ℝ) * (1 - p n)) * (1 - p n))
        atTop (𝓝 (-c)) := by
      simpa using hc.neg.sub ((hc.const_mul 2).mul hq_lim)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo hc.neg
      (h_ev.mono fun _ h => h.1) (h_ev.mono fun _ h => h.2)
  have h_exp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (p n))) atTop (𝓝 (Real.exp (-c))) :=
    Real.continuous_exp.continuousAt.tendsto.comp h_log_lim
  refine h_exp.congr' ?_
  filter_upwards [hp, hq_lim.eventually (Iio_mem_nhds one_pos)] with n hn hq_lt
  have hp_pos : 0 < p n := by linarith
  rw [← Real.rpow_natCast (p n) n, Real.rpow_def_of_pos hp_pos, mul_comm]

private lemma tendsto_mul_sub_of_pow_nat {p : ℕ → ℝ} {L : ℝ}
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1) (hL_pos : 0 < L)
    (hL : Tendsto (fun n : ℕ => (p n) ^ n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - p n)) atTop (𝓝 (-Real.log L)) := by
  have hp_lim : Tendsto p atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := min ε (1 / 2)
    have hδ_pos : 0 < δ := lt_min hε (by norm_num)
    have hδ_lt1 : 1 - δ < 1 := by linarith
    have h_pow_zero : Tendsto (fun n : ℕ => (1 - δ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [min_le_right ε (1/2)]) hδ_lt1
    filter_upwards [hp, hL.eventually (Ioi_mem_nhds (by linarith : L / 2 < L)),
      h_pow_zero.eventually (Iio_mem_nhds (half_pos hL_pos))] with n hn h_gt h_lt
    have hpn_gt : 1 - δ < p n := by
      by_contra h_le
      push Not at h_le
      have : (p n) ^ n ≤ (1 - δ) ^ n := pow_le_pow_left₀ hn.1 h_le n
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left ε (1 / 2), hn.2]
  have hq_lim : Tendsto (fun n : ℕ => 1 - p n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim
  have h_log_lim : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (p n)) atTop (𝓝 (Real.log L)) := by
    have h_logL := (Real.continuousAt_log hL_pos.ne').tendsto.comp hL
    refine h_logL.congr' ?_
    filter_upwards [hp, hq_lim.eventually (Iio_mem_nhds one_pos)] with n _ hq_lt
    have _hp_pos : 0 < p n := by linarith
    dsimp only [Function.comp_apply]
    rw [Real.log_pow]
  have h_ev : ∀ᶠ n : ℕ in atTop,
      (-((n : ℝ) * Real.log (p n))) / (1 + 2 * (1 - p n)) ≤ (n : ℝ) * (1 - p n) ∧
      (n : ℝ) * (1 - p n) ≤ -((n : ℝ) * Real.log (p n)) := by
    filter_upwards [hp, hq_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hq_le
    have hq0 : 0 ≤ 1 - p n := sub_nonneg.mpr hn.2
    have h_bds := log_one_sub_bounds hq0 hq_le
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 1 - (1 - p n) = p n := by ring
    rw [h1] at h_bds
    have h_den_pos : 0 < 1 + 2 * (1 - p n) := by linarith
    constructor
    · rw [div_le_iff₀ h_den_pos]
      have := mul_le_mul_of_nonneg_left h_bds.1 hn0
      linarith
    · have := mul_le_mul_of_nonneg_left h_bds.2 hn0
      linarith
  have h_lo : Tendsto (fun n : ℕ => (-((n : ℝ) * Real.log (p n))) / (1 + 2 * (1 - p n)))
      atTop (𝓝 (-Real.log L)) := by
    have h_num : Tendsto (fun n : ℕ => -((n : ℝ) * Real.log (p n))) atTop (𝓝 (-Real.log L)) :=
      h_log_lim.neg
    have h_den : Tendsto (fun n : ℕ => 1 + 2 * (1 - p n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hq_lim.const_mul 2)
    simpa [Pi.div_def] using h_num.div h_den one_ne_zero
  have h_hi : Tendsto (fun n : ℕ => -((n : ℝ) * Real.log (p n))) atTop (𝓝 (-Real.log L)) :=
    h_log_lim.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_hi
    (h_ev.mono fun _ h => h.1) (h_ev.mono fun _ h => h.2)

private lemma tendsto_pow_nat_zero_of_mul_sub_tendsto_atTop {p : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (h_top : Tendsto (fun n : ℕ => (n : ℝ) * (1 - p n)) atTop atTop) :
    Tendsto (fun n : ℕ => (p n) ^ n) atTop (𝓝 0) := by
  have h_exp_zero : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * (1 - p n)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_zero ?_ ?_
  · exact hp.mono fun n hn => pow_nonneg hn.1 n
  · filter_upwards [hp, eventually_ge_atTop 1] with n hn hn1
    by_cases hp0 : p n = 0
    · rw [hp0, zero_pow (by omega)]
      exact (Real.exp_pos _).le
    · have h_le_exp : p n ≤ Real.exp (-(1 - p n)) := by
        linarith [Real.add_one_le_exp (-(1 - p n))]
      have h_pow := pow_le_pow_left₀ hn.1 h_le_exp n
      rw [← Real.exp_natCast_mul] at h_pow
      have h_eq : (n : ℝ) * -(1 - p n) = -((n : ℝ) * (1 - p n)) := by ring
      rwa [h_eq] at h_pow

private lemma tendsto_mul_sub_atTop_of_pow_nat_zero {p : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (h_zero : Tendsto (fun n : ℕ => (p n) ^ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - p n)) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  let M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let q : ℕ → ℝ := fun n => if (n : ℝ) ≥ M' then 1 - M' / (n : ℝ) else 0
  have hq_bounds : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 := by
    filter_upwards [eventually_ge_atTop (Nat.ceil M' + 1)] with n hn
    have hn_ge : (n : ℝ) ≥ M' := by
      have : M' ≤ (Nat.ceil M' : ℝ) := Nat.le_ceil M'
      have : (Nat.ceil M' : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    simp only [q, hn_ge, ↓reduceIte]
    have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM'_pos hn_ge
    refine ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one hn_pos]
      exact hn_ge
    · linarith [div_pos hM'_pos hn_pos]
  have hq_mul : Tendsto (fun n : ℕ => (n : ℝ) * (1 - q n)) atTop (𝓝 M') := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil M' + 1)] with n hn
    have hn_ge : (n : ℝ) ≥ M' := by
      have : M' ≤ (Nat.ceil M' : ℝ) := Nat.le_ceil M'
      have : (Nat.ceil M' : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hn_ne : (n : ℝ) ≠ 0 := (lt_of_lt_of_le hM'_pos hn_ge).ne'
    simp only [q, hn_ge, ↓reduceIte]
    field_simp
    ring
  have hq_pow := tendsto_pow_nat_of_mul_sub hq_bounds hq_mul
  have h_exp_pos : 0 < Real.exp (-M') := Real.exp_pos _
  filter_upwards [hp, eventually_ge_atTop (Nat.ceil M' + 1),
    hq_pow.eventually (Ioi_mem_nhds (half_lt_self h_exp_pos)),
    h_zero.eventually (Iio_mem_nhds (half_pos h_exp_pos))] with n hn hn_ge hq_gt hp_lt
  have hn_ge_M' : (n : ℝ) ≥ M' := by
    have : M' ≤ (Nat.ceil M' : ℝ) := Nat.le_ceil M'
    have : (Nat.ceil M' : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have h_pow_lt : (p n) ^ n < (1 - M' / (n : ℝ)) ^ n := by
    simp only [q, hn_ge_M', ↓reduceIte] at hq_gt
    linarith
  have hp_lt_q : p n < 1 - M' / (n : ℝ) := by
    by_contra h_ge
    push Not at h_ge
    have h_nn : 0 ≤ 1 - M' / (n : ℝ) := by
      rw [sub_nonneg, div_le_one (lt_of_lt_of_le hM'_pos hn_ge_M')]
      exact hn_ge_M'
    exact absurd (pow_le_pow_left₀ h_nn h_ge n) h_pow_lt.not_ge
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM'_pos hn_ge_M'
  have h_mul : M' < (n : ℝ) * (1 - p n) := by
    have : M' / (n : ℝ) < 1 - p n := by linarith
    have := mul_lt_mul_of_pos_left this hn_pos
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  exact le_trans (le_max_left M 1) h_mul.le

end LogExpHelpers

section Polya

private lemma polya_uniform_convergence {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → ℝ → ℝ} {g : ℝ → ℝ}
    (hf_mono : ∀ᶠ u in l, MonotoneOn (f u) (Set.Ici 0))
    (hf_bounds : ∀ᶠ u in l, ∀ y ≥ 0, 0 ≤ f u y ∧ f u y ≤ 1)
    (hf_lim : ∀ y ≥ 0, Tendsto (fun u => f u y) l (𝓝 (g y)))
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_top : Tendsto g atTop (𝓝 1))
    (hg_le1 : ∀ y ≥ 0, g y ≤ 1) :
    Tendsto (fun u => ⨆ y : Set.Ici (0 : ℝ), |f u y - g y|) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  let ε := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  obtain ⟨K, hK_pos, hK⟩ : ∃ K > 0, 1 - g K < ε / 2 := by
    have h_ev := hg_top.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 2 < 1))
    obtain ⟨K, hK⟩ := eventually_atTop.mp h_ev
    refine ⟨max K 1, by positivity, ?_⟩
    have := hK (max K 1) (le_max_left _ _)
    linarith
  have h_uc : UniformContinuousOn g (Set.Icc 0 K) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hg_cont.mono Set.Icc_subset_Ici_self)
  rw [Metric.uniformContinuousOn_iff] at h_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := h_uc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < N ∧ K / (N : ℝ) < δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (K / δ)
    refine ⟨max N 1, by positivity, ?_⟩
    have hN_pos : (0 : ℝ) < max N 1 := by positivity
    rw [div_lt_iff₀ hN_pos]
    have h1 : K / δ < ((max N 1 : ℕ) : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 1))
    rw [div_lt_iff₀ hδ_pos] at h1
    linarith
  let y : ℕ → ℝ := fun i => (i : ℝ) * (K / (N : ℝ))
  have hy_nn : ∀ i, 0 ≤ y i := fun i => mul_nonneg (Nat.cast_nonneg i) (div_nonneg hK_pos.le (Nat.cast_nonneg N))
  have hy_N : y N = K := by
    simp only [y]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.1.ne'
    field_simp
  have h_fin : ∀ᶠ u in l, ∀ i ∈ Finset.range (N + 1), |f u (y i) - g (y i)| < ε / 2 := by
    rw [eventually_all_finset]
    intro i _
    exact (hf_lim (y i) (hy_nn i)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hf_mono, hf_bounds, h_fin] with u hu_mono hu_bds hu_fin
  have h_pt_le : ∀ t : Set.Ici (0 : ℝ), |f u t - g t| ≤ ε := by
    rintro ⟨t, ht⟩
    rw [Set.mem_Ici] at ht
    by_cases htK : K ≤ t
    · have h1 : f u K ≤ f u t := hu_mono (Set.mem_Ici.mpr hK_pos.le) (Set.mem_Ici.mpr ht) htK
      have h2 : f u t ≤ 1 := (hu_bds t ht).2
      have h3 : g K ≤ g t := hg_mono (Set.mem_Ici.mpr hK_pos.le) (Set.mem_Ici.mpr ht) htK
      have h4 : g t ≤ 1 := hg_le1 t ht
      have h_uK : |f u K - g K| < ε / 2 := by
        rw [← hy_N]
        exact hu_fin N (Finset.mem_range.mpr (Nat.lt_succ_self N))
      rw [abs_lt] at h_uK
      rw [abs_le]
      constructor <;> linarith
    · push Not at htK
      let k := Nat.floor (t / (K / (N : ℝ)))
      have hk_lt : k < N := by
        rw [Nat.floor_lt (div_nonneg ht (div_nonneg hK_pos.le (Nat.cast_nonneg N)))]
        have hKN_pos : 0 < K / (N : ℝ) := div_pos hK_pos (Nat.cast_pos.mpr hN.1)
        rw [div_lt_iff₀ hKN_pos]
        simpa [hy_N, y] using htK
      have hy_k_le : y k ≤ t := by
        have hKN_pos : 0 < K / (N : ℝ) := div_pos hK_pos (Nat.cast_pos.mpr hN.1)
        have := Nat.floor_le (div_nonneg ht hKN_pos.le)
        calc y k = (k : ℝ) * (K / (N : ℝ)) := rfl
          _ ≤ (t / (K / (N : ℝ))) * (K / (N : ℝ)) := mul_le_mul_of_nonneg_right this hKN_pos.le
          _ = t := div_mul_cancel₀ t hKN_pos.ne'
      have ht_le_yk1 : t ≤ y (k + 1) := by
        have hKN_pos : 0 < K / (N : ℝ) := div_pos hK_pos (Nat.cast_pos.mpr hN.1)
        have := Nat.lt_floor_add_one (t / (K / (N : ℝ)))
        calc t = (t / (K / (N : ℝ))) * (K / (N : ℝ)) := (div_mul_cancel₀ t hKN_pos.ne').symm
          _ ≤ ((k : ℝ) + 1) * (K / (N : ℝ)) := mul_le_mul_of_nonneg_right this.le hKN_pos.le
          _ = y (k + 1) := by simp [y]
      have hy_k1_le_K : y (k + 1) ≤ K := by
        rw [← hy_N]
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hK_pos.le (Nat.cast_nonneg N))
        exact Nat.cast_le.mpr hk_lt
      have hf_lo : f u (y k) ≤ f u t := hu_mono (hy_nn k) ht hy_k_le
      have hf_hi : f u t ≤ f u (y (k + 1)) := hu_mono ht (hy_nn (k + 1)) ht_le_yk1
      have hg_lo : g (y k) ≤ g t := hg_mono (hy_nn k) ht hy_k_le
      have hg_hi : g t ≤ g (y (k + 1)) := hg_mono ht (hy_nn (k + 1)) ht_le_yk1
      have h_g_diff : |g (y (k + 1)) - g (y k)| < ε / 2 := by
        apply hδ (y (k + 1)) ⟨hy_nn (k + 1), hy_k1_le_K⟩ (y k) ⟨hy_nn k, le_trans hy_k_le htK.le⟩
        rw [Real.dist_eq]
        have h_diff : y (k + 1) - y k = K / (N : ℝ) := by
          simp only [y, Nat.cast_add, Nat.cast_one]
          ring
        rw [h_diff, abs_of_pos (div_pos hK_pos (Nat.cast_pos.mpr hN.1))]
        exact hN.2
      have h_uk := hu_fin k (Finset.mem_range.mpr (by omega))
      have h_uk1 := hu_fin (k + 1) (Finset.mem_range.mpr (by omega))
      rw [abs_lt] at h_g_diff h_uk h_uk1
      rw [abs_le]
      constructor <;> linarith
  have h_bdd : BddAbove (Set.range (fun t : Set.Ici (0 : ℝ) => |f u t - g t|)) :=
    ⟨ε, by rintro _ ⟨t, rfl⟩; exact h_pt_le t⟩
  have h_sup_le : (⨆ t : Set.Ici (0 : ℝ), |f u t - g t|) ≤ ε := ciSup_le h_pt_le
  have h_sup_nn : 0 ≤ ⨆ t : Set.Ici (0 : ℝ), |f u t - g t| :=
    le_ciSup_of_le h_bdd ⟨0, le_rfl⟩ (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_sup_nn]
  have hε_lt : ε < ε₀ := half_lt_self hε₀
  linarith

end Polya

section ForwardDirection

private lemma mda_mul_sub_tendsto {F : ℝ → ℝ} {ξ : ℝ} (hF : IsCdf F)
    {a b : ℕ → ℝ} (h_mda : ∀ y : ℝ, Tendsto (fun n => (F (a n * y + b n)) ^ n) atTop (𝓝 (gevCdf ξ y)))
    {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (a n * y + b n))) atTop (𝓝 (1 - gpdCdf ξ 1 y)) := by
  rw [← neg_log_gevCdf_eq_one_sub_gpdCdf hy]
  exact tendsto_mul_sub_of_pow_nat
    (Eventually.of_forall fun n => ⟨isCdf_nonneg hF _, isCdf_le_one hF _⟩)
    (gevCdf_pos_of_nonneg hy) (h_mda y)

private lemma mda_mul_sub_tendsto_of_pos {F : ℝ → ℝ} {ξ : ℝ} (hF : IsCdf F)
    {a b : ℕ → ℝ} (h_mda : ∀ y : ℝ, Tendsto (fun n => (F (a n * y + b n)) ^ n) atTop (𝓝 (gevCdf ξ y)))
    {y : ℝ} (h_pos : 0 < 1 + ξ * y) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (a n * y + b n))) atTop (𝓝 (-Real.log (gevCdf ξ y))) := by
  have hL_pos : 0 < gevCdf ξ y := by
    unfold gevCdf
    split_ifs <;> exact Real.exp_pos _
  exact tendsto_mul_sub_of_pow_nat
    (Eventually.of_forall fun n => ⟨isCdf_nonneg hF _, isCdf_le_one hF _⟩)
    hL_pos (h_mda y)

private lemma neg_log_gevCdf_gt_one_of_neg {ξ δ : ℝ} (hδ_pos : 0 < δ) (h_pos : 0 < 1 + ξ * (-δ)) :
    1 < -Real.log (gevCdf ξ (-δ)) := by
  rw [neg_log_gevCdf_eq_of_pos h_pos]
  split_ifs with hξ0
  · rw [neg_neg, Real.one_lt_exp_iff]
    exact hδ_pos
  · by_cases hξ_pos : 0 < ξ
    · have h_lt1 : 1 + ξ * (-δ) < 1 := by nlinarith
      have h_neg : -(1 / ξ) < 0 := by rw [neg_lt_zero, one_div_pos]; exact hξ_pos
      exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg h_pos h_lt1 h_neg
    · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
      have h_gt1 : 1 < 1 + ξ * (-δ) := by nlinarith
      have h_rpow_pos : 0 < -(1 / ξ) := by rw [neg_pos, one_div_neg]; exact hξ_neg
      exact Real.one_lt_rpow h_gt1 h_rpow_pos

private lemma neg_log_gevCdf_lt_one_of_pos {ξ δ : ℝ} (hδ_pos : 0 < δ) (h_pos : 0 < 1 + ξ * δ) :
    -Real.log (gevCdf ξ δ) < 1 := by
  rw [neg_log_gevCdf_eq_of_pos h_pos]
  split_ifs with hξ0
  · rw [Real.exp_lt_one_iff]
    linarith
  · by_cases hξ_pos : 0 < ξ
    · have h_gt1 : 1 < 1 + ξ * δ := by nlinarith
      have h_neg : -(1 / ξ) < 0 := by rw [neg_lt_zero, one_div_pos]; exact hξ_pos
      exact Real.rpow_lt_one_of_one_lt_of_neg h_gt1 h_neg
    · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
      have h_lt1 : 1 + ξ * δ < 1 := by nlinarith
      have h_rpow_pos : 0 < -(1 / ξ) := by rw [neg_pos, one_div_neg]; exact hξ_neg
      exact Real.rpow_lt_one h_pos.le h_lt1 h_rpow_pos

private lemma forward_direction {F : ℝ → ℝ} {ξ : ℝ} (hF : IsCdf F)
    (h_mda : InMaxDomainOfAttraction F ξ) : ExcessConvergesToGPD F ξ := by
  obtain ⟨a, b, ha_pos, h_mda⟩ := h_mda
  have hb_mul : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (b n))) atTop (𝓝 1) := by
    have h0 := mda_mul_sub_tendsto hF h_mda (le_refl 0)
    simpa [mul_zero, zero_add, gpdCdf_zero, sub_zero] using h0
  have hb_lim : Tendsto (fun n => F (b n)) atTop (𝓝 1) := by
    have h_div : Tendsto (fun n : ℕ => ((n : ℝ) * (1 - F (b n))) / (n : ℝ)) atTop (𝓝 (1 * 0)) := by
      simpa [div_eq_mul_inv] using hb_mul.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h_div
    have h_sub : Tendsto (fun n => 1 - F (b n)) atTop (𝓝 0) := by
      refine h_div.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_sub
  have hb_lt1 : ∀ᶠ n in atTop, F (b n) < 1 := by
    have h_pow0 := h_mda 0
    simp only [mul_zero, zero_add, gevCdf_zero] at h_pow0
    have h_lt : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    filter_upwards [h_pow0.eventually (Iio_mem_nhds h_lt), eventually_ge_atTop 1] with n hn hn1
    by_contra h_ge
    push Not at h_ge
    have h_eq1 : F (b n) = 1 := le_antisymm (isCdf_le_one hF _) h_ge
    rw [h_eq1, one_pow] at hn
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hb_lt1
  have hF_lim : Tendsto F (approachEndpoint F) (𝓝 1) := by
    refine approachEndpoint_mono_tendsto hF (fun n => hN₀ (n + N₀) (by omega)) ?_
    exact hb_lim.comp (tendsto_add_atTop_nat N₀)
  let nu : ℝ → ℕ := fun u => Nat.floor (1 / (1 - F u))
  let σ : ℝ → ℝ := fun u => if F u < 1 then a (nu u) else 1
  have hσ_pos : ∀ u, 0 < σ u := fun u => by
    unfold σ
    split_ifs
    · exact ha_pos _
    · exact one_pos
  refine ⟨σ, hσ_pos, ?_⟩
  have : (approachEndpoint F).NeBot := approachEndpoint_neBot hF
  have h_nu_top : Tendsto nu (approachEndpoint F) atTop := by
    rw [tendsto_atTop]
    intro M
    have h_ev : ∀ᶠ u in approachEndpoint F, F u < 1 ∧ 1 - 1 / ((M : ℝ) + 1) < F u :=
      (eventually_lt_one_approachEndpoint hF).and
        (hF_lim.eventually (Ioi_mem_nhds (by
          rw [sub_lt_self_iff]
          positivity)))
    refine h_ev.mono fun u ⟨hu1, hu2⟩ => ?_
    have h_sub_pos : 0 < 1 - F u := sub_pos.mpr hu1
    have h_div_gt : (M : ℝ) + 1 < 1 / (1 - F u) := by
      rw [lt_div_iff₀ h_sub_pos]
      have : 1 - F u < 1 / ((M : ℝ) + 1) := by linarith
      have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      calc ((M : ℝ) + 1) * (1 - F u) < ((M : ℝ) + 1) * (1 / ((M : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left this hM1_pos
        _ = 1 := mul_one_div_cancel hM1_pos.ne'
    exact Nat.le_floor (by linarith)
  have h_nu_mul : Tendsto (fun u => (nu u : ℝ) * (1 - F u)) (approachEndpoint F) (𝓝 1) := by
    have h_ev : ∀ᶠ u in approachEndpoint F,
        F u ≤ (nu u : ℝ) * (1 - F u) ∧ (nu u : ℝ) * (1 - F u) ≤ 1 := by
      filter_upwards [eventually_lt_one_approachEndpoint hF] with u hu
      have h_pos : 0 < 1 - F u := sub_pos.mpr hu
      have h1 : 1 / (1 - F u) - 1 < (nu u : ℝ) := by
        have := Nat.lt_floor_add_one (1 / (1 - F u))
        linarith
      have h2 : (nu u : ℝ) ≤ 1 / (1 - F u) := Nat.floor_le (div_nonneg zero_le_one h_pos.le)
      constructor
      · have := mul_le_mul_of_nonneg_right h1.le h_pos.le
        rwa [sub_mul, one_div_mul_cancel h_pos.ne', one_mul, sub_sub_cancel] at this
      · have := mul_le_mul_of_nonneg_right h2 h_pos.le
        rwa [one_div_mul_cancel h_pos.ne'] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hF_lim tendsto_const_nhds
      (h_ev.mono fun _ h => h.1) (h_ev.mono fun _ h => h.2)
  have h_excess_lim : ∀ y ≥ 0, Tendsto (fun u => excessCdf F u (σ u * y))
      (approachEndpoint F) (𝓝 (gpdCdf ξ 1 y)) := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      simp only [mul_zero, gpdCdf_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_one_approachEndpoint hF] with u _
      unfold excessCdf
      simp
    · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have h_tail : Tendsto (fun u => (1 - F (u + σ u * y)) / (1 - F u))
          (approachEndpoint F) (𝓝 (1 - gpdCdf ξ 1 y)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have h_cont := (gpdCdf_continuousOn ξ y (Set.mem_Ici.mpr hy))
        rw [Metric.continuousWithinAt_iff] at h_cont
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := h_cont (ε / 2) (half_pos hε)
        let δ := min (min (y / 2) (δ₀ / 2)) (1 / (2 * (|ξ| + 1)))
        have hδ_pos : 0 < δ := by positivity
        have hδ_le_y : δ ≤ y := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))
        have hδ_lt_δ₀ : δ < δ₀ := by
          have : δ ≤ δ₀ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith
        have h_pos_neg : 0 < 1 + ξ * (-δ) := by
          have h1 : δ ≤ 1 / (2 * (|ξ| + 1)) := min_le_right _ _
          have h2 : |ξ| * δ ≤ 1 / 2 := by
            have : |ξ| * δ ≤ |ξ| * (1 / (2 * (|ξ| + 1))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ)
            have : |ξ| * (1 / (2 * (|ξ| + 1))) < 1 / 2 := by
              rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
              linarith [abs_nonneg ξ]
            linarith
          have h_abs : |ξ * δ| = |ξ| * δ := by rw [abs_mul, abs_of_pos hδ_pos]
          have := le_abs_self (ξ * δ)
          linarith
        have h_pos_pos : 0 < 1 + ξ * δ := by
          have h1 : δ ≤ 1 / (2 * (|ξ| + 1)) := min_le_right _ _
          have h2 : |ξ| * δ ≤ 1 / 2 := by
            have : |ξ| * δ ≤ |ξ| * (1 / (2 * (|ξ| + 1))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ)
            have : |ξ| * (1 / (2 * (|ξ| + 1))) < 1 / 2 := by
              rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
              linarith [abs_nonneg ξ]
            linarith
          have h_abs : |ξ * δ| = |ξ| * δ := by rw [abs_mul, abs_of_pos hδ_pos]
          have := neg_abs_le (ξ * δ)
          linarith
        have h_gt1 := neg_log_gevCdf_gt_one_of_neg hδ_pos h_pos_neg
        have h_lt1 := neg_log_gevCdf_lt_one_of_pos hδ_pos h_pos_pos
        let c_neg := -Real.log (gevCdf ξ (-δ))
        let c_pos := -Real.log (gevCdf ξ δ)
        have h_neg_lim := (mda_mul_sub_tendsto_of_pos hF h_mda h_pos_neg).comp h_nu_top
        have h_pos_lim := (mda_mul_sub_tendsto_of_pos hF h_mda h_pos_pos).comp h_nu_top
        have h_ym_lim := (mda_mul_sub_tendsto hF h_mda (by linarith : 0 ≤ y - δ)).comp h_nu_top
        have h_yp_lim := (mda_mul_sub_tendsto hF h_mda (by linarith : 0 ≤ y + δ)).comp h_nu_top
        have h_ym_div : Tendsto (fun u => ((nu u : ℝ) * (1 - F (a (nu u) * (y - δ) + b (nu u)))) /
            ((nu u : ℝ) * (1 - F u))) (approachEndpoint F) (𝓝 (1 - gpdCdf ξ 1 (y - δ))) := by
          simpa [Pi.div_def] using h_ym_lim.div h_nu_mul one_ne_zero
        have h_yp_div : Tendsto (fun u => ((nu u : ℝ) * (1 - F (a (nu u) * (y + δ) + b (nu u)))) /
            ((nu u : ℝ) * (1 - F u))) (approachEndpoint F) (𝓝 (1 - gpdCdf ξ 1 (y + δ))) := by
          simpa [Pi.div_def] using h_yp_lim.div h_nu_mul one_ne_zero
        have h_g_ym : |gpdCdf ξ 1 (y - δ) - gpdCdf ξ 1 y| < ε / 2 := by
          have := hδ₀ (Set.mem_Ici.mpr (by linarith : 0 ≤ y - δ)) (by
            rw [Real.dist_eq, show y - δ - y = -δ by ring, abs_neg, abs_of_pos hδ_pos]
            exact hδ_lt_δ₀)
          simpa [Real.dist_eq] using this
        have h_g_yp : |gpdCdf ξ 1 (y + δ) - gpdCdf ξ 1 y| < ε / 2 := by
          have := hδ₀ (Set.mem_Ici.mpr (by linarith : 0 ≤ y + δ)) (by
            rw [Real.dist_eq, show y + δ - y = δ by ring, abs_of_pos hδ_pos]
            exact hδ_lt_δ₀)
          simpa [Real.dist_eq] using this
        filter_upwards [eventually_lt_one_approachEndpoint hF,
          h_nu_top.eventually (eventually_ge_atTop 1),
          h_nu_mul.eventually (Ioo_mem_nhds (by linarith : (1 + c_pos) / 2 < 1) (by linarith : 1 < (1 + c_neg) / 2)),
          h_neg_lim.eventually (Ioi_mem_nhds (by linarith : (1 + c_neg) / 2 < c_neg)),
          h_pos_lim.eventually (Iio_mem_nhds (by linarith : c_pos < (1 + c_pos) / 2)),
          h_ym_div.eventually (Iio_mem_nhds (by linarith : 1 - gpdCdf ξ 1 (y - δ) < 1 - gpdCdf ξ 1 (y - δ) + ε / 2)),
          h_yp_div.eventually (Ioi_mem_nhds (by linarith : 1 - gpdCdf ξ 1 (y + δ) - ε / 2 < 1 - gpdCdf ξ 1 (y + δ)))]
          with u hu_lt1 hnu1 h_nu_bds h_neg_gt h_pos_lt h_ym_hi h_yp_lo
        have h_F_neg : F (a (nu u) * (-δ) + b (nu u)) < F u := by
          have h_sub_lt : (nu u : ℝ) * (1 - F u) < (nu u : ℝ) * (1 - F (a (nu u) * (-δ) + b (nu u))) := by
            dsimp only [Function.comp_apply] at h_neg_gt
            linarith [h_nu_bds.2]
          have hnu_pos : (0 : ℝ) < nu u := Nat.cast_pos.mpr (by omega)
          have := lt_of_mul_lt_mul_left h_sub_lt hnu_pos.le
          linarith
        have h_F_pos : F u < F (a (nu u) * δ + b (nu u)) := by
          have h_sub_lt : (nu u : ℝ) * (1 - F (a (nu u) * δ + b (nu u))) < (nu u : ℝ) * (1 - F u) := by
            dsimp only [Function.comp_apply] at h_pos_lt
            linarith [h_nu_bds.1]
          have hnu_pos : (0 : ℝ) < nu u := Nat.cast_pos.mpr (by omega)
          have := lt_of_mul_lt_mul_left h_sub_lt hnu_pos.le
          linarith
        have hu_gt : a (nu u) * (-δ) + b (nu u) < u := by
          by_contra h_le
          push Not at h_le
          linarith [hF.monotone h_le]
        have hu_lt : u < a (nu u) * δ + b (nu u) := by
          by_contra h_ge
          push Not at h_ge
          linarith [hF.monotone h_ge]
        have hσ_eq : σ u = a (nu u) := by simp [σ, hu_lt1]
        have h_lo_arg : a (nu u) * (y - δ) + b (nu u) ≤ u + σ u * y := by
          rw [hσ_eq]
          linarith
        have h_hi_arg : u + σ u * y ≤ a (nu u) * (y + δ) + b (nu u) := by
          rw [hσ_eq]
          linarith
        have h_nu_pos : (0 : ℝ) < nu u := Nat.cast_pos.mpr (by omega)
        have h_1mF_pos : 0 < 1 - F u := sub_pos.mpr hu_lt1
        have h_ub : (1 - F (u + σ u * y)) / (1 - F u) ≤
            ((nu u : ℝ) * (1 - F (a (nu u) * (y - δ) + b (nu u)))) / ((nu u : ℝ) * (1 - F u)) := by
          rw [mul_div_mul_left _ _ h_nu_pos.ne']
          exact div_le_div_of_nonneg_right (sub_le_sub_left (hF.monotone h_lo_arg) 1) h_1mF_pos.le
        have h_lb : ((nu u : ℝ) * (1 - F (a (nu u) * (y + δ) + b (nu u)))) / ((nu u : ℝ) * (1 - F u)) ≤
            (1 - F (u + σ u * y)) / (1 - F u) := by
          rw [mul_div_mul_left _ _ h_nu_pos.ne']
          exact div_le_div_of_nonneg_right (sub_le_sub_left (hF.monotone h_hi_arg) 1) h_1mF_pos.le
        rw [abs_lt] at h_g_ym h_g_yp
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have h_eq_lim : Tendsto (fun u => 1 - (1 - F (u + σ u * y)) / (1 - F u))
          (approachEndpoint F) (𝓝 (gpdCdf ξ 1 y)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_tail
      refine h_eq_lim.congr' ?_
      filter_upwards [eventually_lt_one_approachEndpoint hF] with u hu
      have h_ne : 1 - F u ≠ 0 := (sub_pos.mpr hu).ne'
      unfold excessCdf
      field_simp
      ring
  refine polya_uniform_convergence ?_ ?_ h_excess_lim (gpdCdf_continuousOn ξ)
    ((gpdCdf_mono ξ).monotoneOn _)
    (gpdCdf_tendsto_one ξ) (fun y _ => gpdCdf_le_one ξ y)
  · filter_upwards [eventually_lt_one_approachEndpoint hF] with u hu
    intro y₁ hy₁ y₂ hy₂ hy
    unfold excessCdf
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hu).le
    rw [sub_le_sub_iff_right]
    exact hF.monotone (add_le_add_right (mul_le_mul_of_nonneg_left hy (hσ_pos u).le) u)
  · filter_upwards [eventually_lt_one_approachEndpoint hF] with u hu
    intro y hy
    have h_pos : 0 < 1 - F u := sub_pos.mpr hu
    unfold excessCdf
    refine ⟨div_nonneg ?_ h_pos.le, ?_⟩
    · rw [sub_nonneg]
      exact hF.monotone (le_add_of_nonneg_right (mul_nonneg (hσ_pos u).le hy))
    · rw [div_le_one h_pos, sub_le_sub_iff_right]
      exact isCdf_le_one hF _

end ForwardDirection

section BackwardDirection

private lemma excess_unif_tendsto {F : ℝ → ℝ} {ξ : ℝ} {σ : ℝ → ℝ} (hF : IsCdf F)
    (h_excess : Tendsto (fun u => ⨆ y : Set.Ici (0 : ℝ), |excessCdf F u (σ u * y) - gpdCdf ξ 1 y|)
      (approachEndpoint F) (𝓝 0))
    (hσ_pos : ∀ u, 0 < σ u) :
    ∀ ε > 0, ∀ᶠ u in approachEndpoint F, ∀ y ≥ 0, |excessCdf F u (σ u * y) - gpdCdf ξ 1 y| < ε := by
  intro ε hε
  filter_upwards [eventually_lt_one_approachEndpoint hF,
    h_excess.eventually (Iio_mem_nhds hε)] with u hu_lt h_sup y hy
  have h_pos : 0 < 1 - F u := sub_pos.mpr hu_lt
  have h_bdd : BddAbove (Set.range (fun t : Set.Ici (0 : ℝ) => |excessCdf F u (σ u * t) - gpdCdf ξ 1 t|)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    have h_ex0 : 0 ≤ excessCdf F u (σ u * t) := by
      unfold excessCdf
      exact div_nonneg (sub_nonneg.mpr (hF.monotone (le_add_of_nonneg_right (mul_nonneg (hσ_pos u).le ht)))) h_pos.le
    have h_ex1 : excessCdf F u (σ u * t) ≤ 1 := by
      unfold excessCdf
      rw [div_le_one h_pos, sub_le_sub_iff_right]
      exact isCdf_le_one hF _
    have h_g0 := gpdCdf_nonneg ξ t
    have h_g1 := gpdCdf_le_one ξ t
    rw [abs_le]
    constructor <;> linarith
  have h_le := le_ciSup_of_le h_bdd ⟨y, hy⟩ (le_refl _)
  exact lt_of_le_of_lt h_le h_sup

private lemma excess_pt_tendsto {F : ℝ → ℝ} {ξ : ℝ} {σ : ℝ → ℝ} (hF : IsCdf F)
    (h_excess : Tendsto (fun u => ⨆ y : Set.Ici (0 : ℝ), |excessCdf F u (σ u * y) - gpdCdf ξ 1 y|)
      (approachEndpoint F) (𝓝 0))
    (hσ_pos : ∀ u, 0 < σ u) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun u => excessCdf F u (σ u * y)) (approachEndpoint F) (𝓝 (gpdCdf ξ 1 y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [excess_unif_tendsto hF h_excess hσ_pos ε hε] with u hu
  rw [Real.dist_eq]
  exact hu y hy

private lemma tendsto_one_of_excess {F : ℝ → ℝ} {ξ : ℝ} (hF : IsCdf F)
    (h_ex : ExcessConvergesToGPD F ξ) : Tendsto F (approachEndpoint F) (𝓝 1) := by
  obtain ⟨σ, hσ_pos, h_excess⟩ := h_ex
  unfold approachEndpoint
  split_ifs with h1 h2
  · exact hF.tendsto_atTop
  · exact absurd h2 (upperEndpoint_ne_bot hF)
  · unfold approachEndpoint at h_excess
    simp only [h1, h2, ↓reduceIte] at h_excess
    let xF := (upperEndpoint F).toReal
    have h_eq : (xF : EReal) = upperEndpoint F := EReal.coe_toReal h1 h2
    have hxF_eq1 : F xF = 1 := by
      by_contra h_ne
      have h_lt1 : F xF < 1 := lt_of_le_of_ne (isCdf_le_one hF xF) h_ne
      have := (lt_upperEndpoint_iff hF xF).mpr h_lt1
      rw [← h_eq] at this
      exact lt_irrefl _ this
    let L := sSup (F '' Set.Iio xF)
    have hS_ne : (F '' Set.Iio xF).Nonempty := ⟨F (xF - 1), xF - 1, by simp, rfl⟩
    have hS_bdd : BddAbove (F '' Set.Iio xF) := ⟨1, by rintro _ ⟨_, _, rfl⟩; exact isCdf_le_one hF _⟩
    have hL_le1 : L ≤ 1 := csSup_le hS_ne (by rintro _ ⟨_, _, rfl⟩; exact isCdf_le_one hF _)
    have hF_lim_L : Tendsto F (𝓝[<] xF) (𝓝 L) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hFu₀⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : L - ε < L)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨xF - u₀, sub_pos.mpr hu₀, fun u hu_ball hu_mem => ?_⟩
      rw [Set.mem_Iio] at hu_mem
      have hu_gt : u₀ < u := by
        rw [Real.dist_eq, abs_lt] at hu_ball
        linarith
      have h1 : F u₀ ≤ F u := hF.monotone hu_gt.le
      have h2 : F u ≤ L := le_csSup hS_bdd ⟨u, hu_mem, rfl⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    by_cases hL1 : L = 1
    · rwa [← hL1]
    · exfalso
      have hL_lt1 : L < 1 := lt_of_le_of_ne hL_le1 hL1
      let y₁ : ℝ := if -1 < ξ then 1 else -1 / (2 * ξ)
      have hy₁_pos : 0 < y₁ := by
        unfold y₁
        split_ifs with hξ
        · exact one_pos
        · have hξ_neg : ξ < 0 := by linarith
          exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
      have hg_pos : 0 < gpdCdf ξ 1 y₁ := by
        by_cases hξ : -1 < ξ
        · have hy₁ : y₁ = 1 := by simp [y₁, hξ]
          rw [hy₁]
          unfold gpdCdf
          simp only [show ¬(1 : ℝ) < 0 by norm_num, ↓reduceIte, div_one]
          by_cases hξ0 : ξ = 0
          · simp [hξ0, Real.exp_lt_one_iff]
          · by_cases hξ_pos : 0 < ξ
            · simp only [hξ0, ↓reduceIte, hξ_pos, sub_pos]
              exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by rw [neg_lt_zero, one_div_pos]; exact hξ_pos)
            · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
              have h_lt : (1 : ℝ) < -1 / ξ := by
                rw [lt_div_iff_of_neg hξ_neg]
                linarith
              simp only [hξ0, ↓reduceIte, hξ_pos, h_lt, sub_pos]
              have h_pos : 0 < 1 + ξ * 1 := by linarith
              exact Real.rpow_lt_one h_pos.le (by linarith) (by rw [neg_pos, one_div_neg]; exact hξ_neg)
        · have hy₁ : y₁ = -1 / (2 * ξ) := by simp [y₁, hξ]
          rw [hy₁]
          have hξ_neg : ξ < 0 := by linarith
          have hξ_ne : ξ ≠ 0 := hξ_neg.ne
          have hξ_not_pos : ¬ 0 < ξ := not_lt.mpr hξ_neg.le
          have hy_nn : ¬ -1 / (2 * ξ) < 0 := not_lt.mpr (div_pos_of_neg_of_neg (by norm_num) (by linarith)).le
          have hy_lt : -1 / (2 * ξ) < -1 / ξ := by
            have h_eq1 : -1 / (2 * ξ) = (-2 * ξ)⁻¹ := by field_simp
            have h_eq2 : -1 / ξ = (-ξ)⁻¹ := by field_simp
            rw [h_eq1, h_eq2]
            exact inv_strictAnti₀ (by linarith) (by linarith)
          unfold gpdCdf
          simp only [hy_nn, ↓reduceIte, hξ_ne, hξ_not_pos, div_one, hy_lt, sub_pos]
          have h_pos : 0 < 1 + ξ * (-1 / (2 * ξ)) := by
            have : ξ * (-1 / (2 * ξ)) = -1 / 2 := by field_simp
            linarith
          have h_lt1 : 1 + ξ * (-1 / (2 * ξ)) < 1 := by
            have : ξ * (-1 / (2 * ξ)) = -1 / 2 := by field_simp
            linarith
          exact Real.rpow_lt_one h_pos.le h_lt1 (by rw [neg_pos, one_div_neg]; exact hξ_neg)
      have hg_lt1 : gpdCdf ξ 1 y₁ < 1 := by
        by_cases hξ : -1 < ξ
        · have hy₁ : y₁ = 1 := by simp [y₁, hξ]
          rw [hy₁]
          unfold gpdCdf
          simp only [show ¬(1 : ℝ) < 0 by norm_num, ↓reduceIte, div_one]
          by_cases hξ0 : ξ = 0
          · simp [hξ0, Real.exp_pos]
          · by_cases hξ_pos : 0 < ξ
            · simp only [hξ0, ↓reduceIte, hξ_pos]
              linarith [Real.rpow_pos_of_pos (by linarith : 0 < 1 + ξ * 1) (-(1 / ξ))]
            · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
              have h_lt : (1 : ℝ) < -1 / ξ := by
                rw [lt_div_iff_of_neg hξ_neg]
                linarith
              simp only [hξ0, ↓reduceIte, hξ_pos, h_lt]
              linarith [Real.rpow_pos_of_pos (by linarith : 0 < 1 + ξ * 1) (-(1 / ξ))]
        · have hy₁ : y₁ = -1 / (2 * ξ) := by simp [y₁, hξ]
          rw [hy₁]
          have hξ_neg : ξ < 0 := by linarith
          have hξ_ne : ξ ≠ 0 := hξ_neg.ne
          have hξ_not_pos : ¬ 0 < ξ := not_lt.mpr hξ_neg.le
          have hy_nn : ¬ -1 / (2 * ξ) < 0 := not_lt.mpr (div_pos_of_neg_of_neg (by norm_num) (by linarith)).le
          have hy_lt : -1 / (2 * ξ) < -1 / ξ := by
            have h_eq1 : -1 / (2 * ξ) = (-2 * ξ)⁻¹ := by field_simp
            have h_eq2 : -1 / ξ = (-ξ)⁻¹ := by field_simp
            rw [h_eq1, h_eq2]
            exact inv_strictAnti₀ (by linarith) (by linarith)
          unfold gpdCdf
          simp only [hy_nn, ↓reduceIte, hξ_ne, hξ_not_pos, div_one, hy_lt]
          have h_pos : 0 < 1 + ξ * (-1 / (2 * ξ)) := by
            have : ξ * (-1 / (2 * ξ)) = -1 / 2 := by field_simp
            linarith
          linarith [Real.rpow_pos_of_pos h_pos (-(1 / ξ))]
      let δ := min (gpdCdf ξ 1 y₁ / 2) ((1 - gpdCdf ξ 1 y₁) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hg_pos) (half_pos (sub_pos.mpr hg_lt1))
      have h_ratio_lim : Tendsto (fun u => (L - F u) / (1 - F u)) (𝓝[<] xF) (𝓝 0) := by
        have h_num : Tendsto (fun u => L - F u) (𝓝[<] xF) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := L)).sub hF_lim_L
        have h_den : Tendsto (fun u => 1 - F u) (𝓝[<] xF) (𝓝 (1 - L)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub hF_lim_L
        simpa [Pi.div_def] using h_num.div h_den (sub_pos.mpr hL_lt1).ne'
      have h_ev := (h_excess.eventually (Iio_mem_nhds hδ_pos)).and
        ((h_ratio_lim.eventually (Iio_mem_nhds (half_pos hg_pos))).and
        (eventually_nhdsWithin_of_forall fun _ h => h))
      obtain ⟨u, hu_sup, hu_rat, hu_lt_xF⟩ := h_ev.exists
      have hu_lt1 : F u < 1 := lt_of_le_of_lt (le_csSup hS_bdd ⟨u, hu_lt_xF, rfl⟩) hL_lt1
      have h_pos_1mF : 0 < 1 - F u := sub_pos.mpr hu_lt1
      have h_bdd : BddAbove (Set.range (fun t : Set.Ici (0 : ℝ) => |excessCdf F u (σ u * t) - gpdCdf ξ 1 t|)) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨⟨t, ht⟩, rfl⟩
        have h_ex0 : 0 ≤ excessCdf F u (σ u * t) := by
          unfold excessCdf
          exact div_nonneg (sub_nonneg.mpr (hF.monotone (le_add_of_nonneg_right (mul_nonneg (hσ_pos u).le ht)))) h_pos_1mF.le
        have h_ex1 : excessCdf F u (σ u * t) ≤ 1 := by
          unfold excessCdf
          rw [div_le_one h_pos_1mF, sub_le_sub_iff_right]
          exact isCdf_le_one hF _
        have h_g0 := gpdCdf_nonneg ξ t
        have h_g1 := gpdCdf_le_one ξ t
        rw [abs_le]
        constructor <;> linarith
      have h_pt_lt : |excessCdf F u (σ u * y₁) - gpdCdf ξ 1 y₁| < δ :=
        lt_of_le_of_lt (le_ciSup_of_le h_bdd ⟨y₁, hy₁_pos.le⟩ (le_refl _)) hu_sup
      rw [abs_lt] at h_pt_lt
      by_cases h_cmp : u + σ u * y₁ < xF
      · have h_le_L : F (u + σ u * y₁) ≤ L := le_csSup hS_bdd ⟨u + σ u * y₁, h_cmp, rfl⟩
        have h_ex_le : excessCdf F u (σ u * y₁) ≤ (L - F u) / (1 - F u) := by
          unfold excessCdf
          exact div_le_div_of_nonneg_right (sub_le_sub_right h_le_L _) h_pos_1mF.le
        linarith [min_le_left (gpdCdf ξ 1 y₁ / 2) ((1 - gpdCdf ξ 1 y₁) / 2)]
      · have h_ge_xF : xF ≤ u + σ u * y₁ := not_lt.mp h_cmp
        have h_eq1 : F (u + σ u * y₁) = 1 :=
          le_antisymm (isCdf_le_one hF _) (hxF_eq1 ▸ hF.monotone h_ge_xF)
        have h_ex_eq1 : excessCdf F u (σ u * y₁) = 1 := by
          unfold excessCdf
          rw [h_eq1, div_self h_pos_1mF.ne']
        linarith [min_le_right (gpdCdf ξ 1 y₁ / 2) ((1 - gpdCdf ξ 1 y₁) / 2)]

private noncomputable def quantileSeq (F : ℝ → ℝ) (n : ℕ) : ℝ :=
  sInf {x : ℝ | 1 - 1 / ((max n 2 : ℕ) : ℝ) ≤ F x}

private lemma quantileSeq_nonempty_bddBelow {F : ℝ → ℝ} (hF : IsCdf F)
    (hF_lim : Tendsto F (approachEndpoint F) (𝓝 1)) (n : ℕ) :
    {x : ℝ | 1 - 1 / ((max n 2 : ℕ) : ℝ) ≤ F x}.Nonempty ∧
    BddBelow {x : ℝ | 1 - 1 / ((max n 2 : ℕ) : ℝ) ≤ F x} := by
  have hm_ge2 : (2 : ℝ) ≤ (max n 2 : ℕ) := Nat.cast_le.mpr (le_max_right n 2)
  have hm_pos : (0 : ℝ) < (max n 2 : ℕ) := by linarith
  have h_lt1 : 1 - 1 / ((max n 2 : ℕ) : ℝ) < 1 := by
    rw [sub_lt_self_iff]
    positivity
  have h_pos_val : 0 < 1 - 1 / ((max n 2 : ℕ) : ℝ) := by
    have : 1 / ((max n 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm_ge2
    linarith
  have : (approachEndpoint F).NeBot := approachEndpoint_neBot hF
  have h_ev := (hF_lim.eventually (Ioi_mem_nhds h_lt1)).and (eventually_lt_one_approachEndpoint hF)
  obtain ⟨u, hu1, _⟩ := h_ev.exists
  refine ⟨⟨u, hu1.le⟩, ?_⟩
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hF.tendsto_atBot.eventually (Iio_mem_nhds h_pos_val))
  refine ⟨M, fun x hx => ?_⟩
  by_contra h_lt
  push Not at h_lt
  have := hM x h_lt.le
  have hx' : 1 - 1 / ((max n 2 : ℕ) : ℝ) ≤ F x := hx
  linarith

private lemma quantileSeq_ge {F : ℝ → ℝ} (hF : IsCdf F)
    (hF_lim : Tendsto F (approachEndpoint F) (𝓝 1)) (n : ℕ) :
    1 - 1 / ((max n 2 : ℕ) : ℝ) ≤ F (quantileSeq F n) := by
  obtain ⟨h_ne, h_bdd⟩ := quantileSeq_nonempty_bddBelow hF hF_lim n
  by_contra h_lt
  push Not at h_lt
  have h_ev : ∀ᶠ x in 𝓝[≥] (quantileSeq F n), F x < 1 - 1 / ((max n 2 : ℕ) : ℝ) :=
    hF.right_continuous (quantileSeq F n) (Iio_mem_nhds h_lt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨δ, hδ_pos, h_ball⟩ := h_ev
  have h_not_bdd : quantileSeq F n + δ / 2 ≤ quantileSeq F n := by
    apply le_csInf h_ne
    intro x hx
    by_contra h_x_lt
    push Not at h_x_lt
    have h_ge_inf : quantileSeq F n ≤ x := csInf_le h_bdd hx
    have h_in_ball : dist x (quantileSeq F n) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_ge_inf)]
      linarith
    have h_fx_lt := h_ball h_in_ball (Set.mem_Ici.mpr h_ge_inf)
    have hx' : 1 - 1 / ((max n 2 : ℕ) : ℝ) ≤ F x := hx
    linarith
  linarith

private lemma lt_quantileSeq_imp {F : ℝ → ℝ} (hF : IsCdf F)
    (hF_lim : Tendsto F (approachEndpoint F) (𝓝 1)) (n : ℕ) {x : ℝ}
    (hx : x < quantileSeq F n) :
    F x < 1 - 1 / ((max n 2 : ℕ) : ℝ) := by
  obtain ⟨_, h_bdd⟩ := quantileSeq_nonempty_bddBelow hF hF_lim n
  by_contra h_ge
  push Not at h_ge
  have h_le : quantileSeq F n ≤ x := csInf_le h_bdd h_ge
  linarith

private lemma quantileSeq_lt_one {F : ℝ → ℝ} (hF : IsCdf F)
    (hF_lim : Tendsto F (approachEndpoint F) (𝓝 1)) (n : ℕ) :
    F (quantileSeq F n) < 1 := by
  have hm_pos : (0 : ℝ) < (max n 2 : ℕ) := by positivity
  have h_lt1 : 1 - 1 / ((max n 2 : ℕ) : ℝ) < 1 := by
    rw [sub_lt_self_iff]
    positivity
  have : (approachEndpoint F).NeBot := approachEndpoint_neBot hF
  have h_ev := (hF_lim.eventually (Ioi_mem_nhds h_lt1)).and (eventually_lt_one_approachEndpoint hF)
  obtain ⟨u, hu1, hu_lt1⟩ := h_ev.exists
  obtain ⟨_, h_bdd⟩ := quantileSeq_nonempty_bddBelow hF hF_lim n
  have h_le : quantileSeq F n ≤ u := csInf_le h_bdd hu1.le
  exact lt_of_le_of_lt (hF.monotone h_le) hu_lt1

private lemma quantileSeq_tendsto_approachEndpoint {F : ℝ → ℝ} (hF : IsCdf F)
    (hF_lim : Tendsto F (approachEndpoint F) (𝓝 1)) :
    Tendsto (quantileSeq F) atTop (approachEndpoint F) := by
  refine tendsto_approachEndpoint_of_tendsto_one hF
    (Eventually.of_forall (quantileSeq_lt_one hF hF_lim)) ?_
  have h_inv : Tendsto (fun n : ℕ => 1 / ((max n 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h_max : Tendsto (fun n : ℕ => ((max n 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => le_max_left n 2) tendsto_id)
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h_max
  have h_lo : Tendsto (fun n : ℕ => 1 - 1 / ((max n 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_inv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo tendsto_const_nhds
    (Eventually.of_forall (quantileSeq_ge hF hF_lim))
    (Eventually.of_forall fun n => isCdf_le_one hF _)

private lemma quantileSeq_mul_sub_tendsto {F : ℝ → ℝ} {ξ : ℝ} {σ : ℝ → ℝ} (hF : IsCdf F)
    (hσ_pos : ∀ u, 0 < σ u)
    (h_excess : Tendsto (fun u => ⨆ y : Set.Ici (0 : ℝ), |excessCdf F u (σ u * y) - gpdCdf ξ 1 y|)
      (approachEndpoint F) (𝓝 0))
    (hF_lim : Tendsto F (approachEndpoint F) (𝓝 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (quantileSeq F n))) atTop (𝓝 1) := by
  have hb_lim := quantileSeq_tendsto_approachEndpoint hF hF_lim
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  let ε := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have h_uc := gpdCdf_uniformContinuousOn ξ
  rw [Metric.uniformContinuousOn_iff] at h_uc
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := h_uc (ε / 4) (by positivity)
  have h_unif := excess_unif_tendsto hF h_excess hσ_pos (ε / 4) (by positivity)
  -- For each n ≥ 2, choose u_n < b_n close to b_n and with F(u_n) close to F(b_n^-)
  have h_choose : ∀ n ≥ 2, ∃ u : ℝ, u < quantileSeq F n ∧
      quantileSeq F n - 1 / ((n : ℝ) + 1) ≤ u ∧
      sSup (F '' Set.Iio (quantileSeq F n)) - F u ≤
        (1 / ((n : ℝ) + 1)) * (1 - sSup (F '' Set.Iio (quantileSeq F n))) := by
    intro n hn
    let bn := quantileSeq F n
    let Ln := sSup (F '' Set.Iio bn)
    have hS_ne : (F '' Set.Iio bn).Nonempty := ⟨F (bn - 1), bn - 1, by simp, rfl⟩
    have hS_bdd : BddAbove (F '' Set.Iio bn) := ⟨1 - 1 / ((max n 2 : ℕ) : ℝ), by
      rintro _ ⟨x, hx, rfl⟩
      exact (lt_quantileSeq_imp hF hF_lim n hx).le⟩
    have hLn_le : Ln ≤ 1 - 1 / ((max n 2 : ℕ) : ℝ) :=
      csSup_le hS_ne (by rintro _ ⟨x, hx, rfl⟩; exact (lt_quantileSeq_imp hF hF_lim n hx).le)
    have h1mLn_pos : 0 < 1 - Ln := by
      have hm_pos : (0 : ℝ) < (max n 2 : ℕ) := by positivity
      linarith [show (0 : ℝ) < 1 / ((max n 2 : ℕ) : ℝ) by positivity]
    have h_err_pos : 0 < (1 / ((n : ℝ) + 1)) * (1 - Ln) := by positivity
    obtain ⟨_, ⟨u₀, hu₀_lt, rfl⟩, hu₀_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : Ln - (1 / ((n : ℝ) + 1)) * (1 - Ln) < Ln)
    let u := max u₀ (bn - 1 / ((n : ℝ) + 1))
    refine ⟨u, max_lt hu₀_lt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]), le_max_right _ _, ?_⟩
    have hFu_ge : F u₀ ≤ F u := hF.monotone (le_max_left _ _)
    linarith
  let u : ℕ → ℝ := fun n => if h : n ≥ 2 then Classical.choose (h_choose n h) else 0
  have hu_spec : ∀ n ≥ 2, u n < quantileSeq F n ∧
      quantileSeq F n - 1 / ((n : ℝ) + 1) ≤ u n ∧
      sSup (F '' Set.Iio (quantileSeq F n)) - F (u n) ≤
        (1 / ((n : ℝ) + 1)) * (1 - sSup (F '' Set.Iio (quantileSeq F n))) := by
    intro n hn
    simp only [u, hn, ↓reduceDIte]
    exact Classical.choose_spec (h_choose n hn)
  have hu_lim : Tendsto u atTop (approachEndpoint F) := by
    unfold approachEndpoint at hb_lim ⊢
    split_ifs with h1 h2
    · simp only [h1, ↓reduceIte] at hb_lim
      rw [tendsto_atTop] at hb_lim ⊢
      intro M
      filter_upwards [hb_lim (M + 1), eventually_ge_atTop 2] with n hn_ge hn2
      have h_ge := (hu_spec n hn2).2.1
      have h_le1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    · exact absurd h2 (upperEndpoint_ne_bot hF)
    · simp only [h1, h2, ↓reduceIte] at hb_lim
      rw [tendsto_nhdsWithin_iff] at hb_lim ⊢
      have h_inv0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
          (fun n => (one_div ((n : ℝ) + 1)).symm)
      refine ⟨?_, ?_⟩
      · have h_lo : Tendsto (fun n : ℕ => quantileSeq F n - 1 / ((n : ℝ) + 1)) atTop
            (𝓝 ((upperEndpoint F).toReal - 0)) := hb_lim.1.sub h_inv0
        rw [sub_zero] at h_lo
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo hb_lim.1
          (eventually_ge_atTop 2 |>.mono fun n hn => (hu_spec n hn).2.1)
          (eventually_ge_atTop 2 |>.mono fun n hn => (hu_spec n hn).1.le)
      · filter_upwards [hb_lim.2, eventually_ge_atTop 2] with n hn_lt hn2
        exact lt_trans (hu_spec n hn2).1 hn_lt
  have h_inv_n0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
      (fun n => (one_div ((n : ℝ) + 1)).symm)
  filter_upwards [hu_lim.eventually h_unif, eventually_ge_atTop 2,
    h_inv_n0.eventually (Iio_mem_nhds one_pos)] with n hn_unif hn2 hn_inv
  have h_max_eq : max n 2 = n := max_eq_left hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h_ub : (n : ℝ) * (1 - F (quantileSeq F n)) ≤ 1 := by
    have h_ge := quantileSeq_ge hF hF_lim n
    rw [h_max_eq] at h_ge
    have : 1 - F (quantileSeq F n) ≤ 1 / (n : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left this hn_pos.le
    rwa [mul_one_div_cancel hn_pos.ne'] at this
  have h_lb : 1 - ε₀ < (n : ℝ) * (1 - F (quantileSeq F n)) := by
    obtain ⟨hu_lt_bn, _, hu_L⟩ := hu_spec n hn2
    let bn := quantileSeq F n
    let Ln := sSup (F '' Set.Iio bn)
    have hS_ne : (F '' Set.Iio bn).Nonempty := ⟨F (bn - 1), bn - 1, by simp, rfl⟩
    have hS_bdd : BddAbove (F '' Set.Iio bn) := ⟨1 - 1 / ((max n 2 : ℕ) : ℝ), by
      rintro _ ⟨x, hx, rfl⟩
      exact (lt_quantileSeq_imp hF hF_lim n hx).le⟩
    have hLn_le : Ln ≤ 1 - 1 / (n : ℝ) := by
      have := csSup_le hS_ne (by rintro _ ⟨x, hx, rfl⟩; exact (lt_quantileSeq_imp hF hF_lim n hx).le)
      rwa [h_max_eq] at this
    have h1mLn_ge : 1 / (n : ℝ) ≤ 1 - Ln := by linarith
    have h1mLn_pos : 0 < 1 - Ln := lt_of_lt_of_le (by positivity) h1mLn_ge
    have hFu_lt1 : F (u n) < 1 := lt_of_le_of_lt (hF.monotone hu_lt_bn.le) (quantileSeq_lt_one hF hF_lim n)
    have h1mFu_pos : 0 < 1 - F (u n) := sub_pos.mpr hFu_lt1
    let yn := (bn - u n) / σ (u n)
    have hyn_pos : 0 < yn := div_pos (sub_pos.mpr hu_lt_bn) (hσ_pos (u n))
    let tn := max 0 (yn - δ_uc / 2)
    have htn_nn : 0 ≤ tn := le_max_left _ _
    have htn_lt_yn : tn < yn := max_lt hyn_pos (by linarith)
    have h_dist_yt : dist yn tn < δ_uc := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htn_lt_yn.le)]
      have : yn - tn ≤ δ_uc / 2 := by
        have : yn - δ_uc / 2 ≤ tn := le_max_right _ _
        linarith
      linarith
    have h_arg_tn : u n + σ (u n) * tn < bn := by
      have h_eq : u n + σ (u n) * yn = bn := by
        dsimp only [yn]
        rw [mul_div_cancel₀ _ (hσ_pos (u n)).ne']
        ring
      linarith [mul_lt_mul_of_pos_left htn_lt_yn (hσ_pos (u n))]
    have h_Ftn_le : F (u n + σ (u n) * tn) ≤ Ln :=
      le_csSup hS_bdd ⟨u n + σ (u n) * tn, h_arg_tn, rfl⟩
    have h_ex_yn := hn_unif yn hyn_pos.le
    have h_ex_tn := hn_unif tn htn_nn
    have h_g_diff := hδ_uc yn (Set.mem_Ici.mpr hyn_pos.le) tn (Set.mem_Ici.mpr htn_nn) h_dist_yt
    rw [abs_lt] at h_ex_yn h_ex_tn
    rw [Real.dist_eq, abs_lt] at h_g_diff
    have h_ex_diff : excessCdf F (u n) (σ (u n) * yn) - excessCdf F (u n) (σ (u n) * tn) < 3 * (ε / 4) := by
      linarith
    have h_ex_lb : (F bn - Ln) / (1 - F (u n)) ≤
        excessCdf F (u n) (σ (u n) * yn) - excessCdf F (u n) (σ (u n) * tn) := by
      have h_eq : u n + σ (u n) * yn = bn := by
        dsimp only [yn]
        rw [mul_div_cancel₀ _ (hσ_pos (u n)).ne']
        ring
      unfold excessCdf
      rw [h_eq, ← sub_div, sub_sub_sub_cancel_right]
      exact div_le_div_of_nonneg_right (sub_le_sub_left h_Ftn_le _) h1mFu_pos.le
    have h_rat_lt : (F bn - Ln) / (1 - F (u n)) < 3 * (ε / 4) := lt_of_le_of_lt h_ex_lb h_ex_diff
    have h_1mFu_le : 1 - F (u n) ≤ (1 + 1 / ((n : ℝ) + 1)) * (1 - Ln) := by
      dsimp only [Ln] at hu_L ⊢
      linarith
    have h_Fbn_Ln : 1 - Ln - (1 - F bn) = F bn - Ln := by ring
    have h_lt_prod : 1 - Ln - (1 - F bn) < (3 * (ε / 4)) * ((1 + 1 / ((n : ℝ) + 1)) * (1 - Ln)) := by
      rw [h_Fbn_Ln]
      have h1 : F bn - Ln < (3 * (ε / 4)) * (1 - F (u n)) := (div_lt_iff₀ h1mFu_pos).mp h_rat_lt
      have h2 : (3 * (ε / 4)) * (1 - F (u n)) ≤ (3 * (ε / 4)) * ((1 + 1 / ((n : ℝ) + 1)) * (1 - Ln)) :=
        mul_le_mul_of_nonneg_left h_1mFu_le (by positivity)
      linarith
    have h_2eps : (3 * (ε / 4)) * (1 + 1 / ((n : ℝ) + 1)) < 3 * (ε / 4) * 2 := by
      have : 1 + 1 / ((n : ℝ) + 1) < 2 := by linarith
      exact mul_lt_mul_of_pos_left this (by positivity)
    have h_1mFbn_gt : (1 - 3 * (ε / 4) * 2) * (1 - Ln) < 1 - F bn := by
      have : (3 * (ε / 4)) * ((1 + 1 / ((n : ℝ) + 1)) * (1 - Ln)) < (3 * (ε / 4) * 2) * (1 - Ln) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right h_2eps h1mLn_pos
      linarith
    have h_coef_nn : 0 ≤ 1 - 3 * (ε / 4) * 2 := by
      have : ε ≤ 1 / 2 := min_le_right _ _
      linarith
    have h_1mFbn_gt_n : (1 - 3 * (ε / 4) * 2) * (1 / (n : ℝ)) < 1 - F bn :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1mLn_ge h_coef_nn) h_1mFbn_gt
    have h_mul_gt : 1 - 3 * (ε / 4) * 2 < (n : ℝ) * (1 - F bn) := by
      have := mul_lt_mul_of_pos_left h_1mFbn_gt_n hn_pos
      rwa [← mul_assoc, mul_comm (n : ℝ) (1 - 3 * (ε / 4) * 2), mul_assoc,
        mul_one_div_cancel hn_pos.ne', mul_one] at this
    have : ε ≤ ε₀ / 2 := min_le_left _ _
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma gpdCdf_pos_of_small {ξ x : ℝ} (hx_pos : 0 < x)
    (hx_small : ξ < 0 → x < -1 / ξ) : 0 < gpdCdf ξ 1 x := by
  unfold gpdCdf
  have hx_nn : ¬ x < 0 := not_lt.mpr hx_pos.le
  simp only [hx_nn, ↓reduceIte, div_one]
  by_cases hξ0 : ξ = 0
  · simp [hξ0, Real.exp_lt_one_iff, hx_pos]
  · by_cases hξ_pos : 0 < ξ
    · simp only [hξ0, ↓reduceIte, hξ_pos, sub_pos]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by nlinarith) (by rw [neg_lt_zero, one_div_pos]; exact hξ_pos)
    · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
      have h_lt : x < -1 / ξ := hx_small hξ_neg
      simp only [hξ0, ↓reduceIte, hξ_pos, h_lt, sub_pos]
      have h_pos : 0 < 1 + ξ * x := by
        have := (lt_div_iff_of_neg hξ_neg).mp h_lt
        linarith
      exact Real.rpow_lt_one h_pos.le (by nlinarith) (by rw [neg_pos, one_div_neg]; exact hξ_neg)

private lemma sigma_ratio_of_tail_ratio {F : ℝ → ℝ} {ξ : ℝ} {σ : ℝ → ℝ} (hF : IsCdf F)
    (hσ_pos : ∀ u, 0 < σ u)
    (h_excess : Tendsto (fun u => ⨆ y : Set.Ici (0 : ℝ), |excessCdf F u (σ u * y) - gpdCdf ξ 1 y|)
      (approachEndpoint F) (𝓝 0))
    {u v : ℕ → ℝ} (hu_lim : Tendsto u atTop (approachEndpoint F))
    (hv_lim : Tendsto v atTop (approachEndpoint F))
    (huv_le : ∀ᶠ n in atTop, u n ≤ v n)
    (h_tail : Tendsto (fun n => (1 - F (v n)) / (1 - F (u n))) atTop (𝓝 1)) :
    Tendsto (fun n => (v n - u n) / σ (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => σ (v n) / σ (u n)) atTop (𝓝 1) := by
  have h_diff0 : Tendsto (fun n => (v n - u n) / σ (u n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε' := min ε (1 / (2 * (|ξ| + 1)))
    have hε'_pos : 0 < ε' := lt_min hε (by positivity)
    have hε'_small : ξ < 0 → ε' < -1 / ξ := by
      intro hξ_neg
      have h1 : ε' ≤ 1 / (2 * (|ξ| + 1)) := min_le_right _ _
      have h2 : |ξ| * ε' < 1 := by
        have : |ξ| * ε' ≤ |ξ| * (1 / (2 * (|ξ| + 1))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ)
        have : |ξ| * (1 / (2 * (|ξ| + 1))) < 1 / 2 := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith [abs_nonneg ξ]
        linarith
      rw [abs_of_neg hξ_neg] at h2
      rw [lt_div_iff_of_neg hξ_neg]
      linarith
    have hg_pos : 0 < gpdCdf ξ 1 ε' := gpdCdf_pos_of_small hε'_pos hε'_small
    have h_ex_lim := (excess_pt_tendsto hF h_excess hσ_pos hε'_pos.le).comp hu_lim
    have h_sub_lim : Tendsto (fun n => (1 - F (u n + σ (u n) * ε')) / (1 - F (u n)))
        atTop (𝓝 (1 - gpdCdf ξ 1 ε')) := by
      have h1 : Tendsto (fun n => 1 - excessCdf F (u n) (σ (u n) * ε')) atTop (𝓝 (1 - gpdCdf ξ 1 ε')) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub h_ex_lim
      refine h1.congr' ?_
      filter_upwards [hu_lim.eventually (eventually_lt_one_approachEndpoint hF)] with n hn
      have h_ne : 1 - F (u n) ≠ 0 := (sub_pos.mpr hn).ne'
      unfold excessCdf
      field_simp
      ring
    let mid := (1 + (1 - gpdCdf ξ 1 ε')) / 2
    have h_mid_lo : 1 - gpdCdf ξ 1 ε' < mid := by dsimp only [mid]; linarith
    have h_mid_hi : mid < 1 := by dsimp only [mid]; linarith
    filter_upwards [huv_le, hu_lim.eventually (eventually_lt_one_approachEndpoint hF),
      h_sub_lim.eventually (Iio_mem_nhds h_mid_lo),
      h_tail.eventually (Ioi_mem_nhds h_mid_hi)] with n h_le hFu_lt1 h_sub_lt h_tail_gt
    have h1mFu_pos : 0 < 1 - F (u n) := sub_pos.mpr hFu_lt1
    have h_F_lt : F (v n) < F (u n + σ (u n) * ε') := by
      have h_div_lt : (1 - F (u n + σ (u n) * ε')) / (1 - F (u n)) < (1 - F (v n)) / (1 - F (u n)) :=
        lt_trans h_sub_lt h_tail_gt
      have := (div_lt_div_iff_of_pos_right h1mFu_pos).mp h_div_lt
      linarith
    have h_v_lt : v n < u n + σ (u n) * ε' := by
      by_contra h_ge
      push Not at h_ge
      linarith [hF.monotone h_ge]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h_le) (hσ_pos (u n)).le)]
    rw [div_lt_iff₀ (hσ_pos (u n))]
    have h_le_eps : ε' ≤ ε := min_le_left _ _
    nlinarith [hσ_pos (u n)]
  refine ⟨h_diff0, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  let ε := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  let w := 1 / (4 * (|ξ| + 1))
  have hw_pos : 0 < w := by positivity
  have hw_small : ξ < 0 → 2 * w ≤ -1 / ξ := by
    intro hξ_neg
    have h1 : |ξ| * (2 * w) < 1 := by
      have : |ξ| * (2 * w) = |ξ| / (2 * (|ξ| + 1)) := by dsimp only [w]; field_simp; ring
      rw [this, div_lt_one (by positivity)]
      linarith [abs_nonneg ξ]
    rw [abs_of_neg hξ_neg] at h1
    rw [le_div_iff_of_neg hξ_neg]
    linarith
  let w_lo := (1 - ε / 2) * w
  let w_hi := (1 + ε) * w
  have hw_lo_nn : 0 ≤ w_lo := mul_nonneg (by linarith) hw_pos.le
  have hw_lo_lt_w : w_lo < w := by dsimp only [w_lo]; nlinarith
  have hw_lt_hi : w < w_hi := by dsimp only [w_hi]; nlinarith
  have hw_hi_le : w_hi ≤ 2 * w := by dsimp only [w_hi]; nlinarith
  have hg_lo_lt : gpdCdf ξ 1 w_lo < gpdCdf ξ 1 w := by
    apply gpdCdf_strictMonoOn ξ
    · exact ⟨hw_lo_nn, fun h => le_trans (le_trans hw_lo_lt_w.le hw_lt_hi.le) (le_trans hw_hi_le (hw_small h))⟩
    · exact ⟨hw_pos.le, fun h => le_trans hw_lt_hi.le (le_trans hw_hi_le (hw_small h))⟩
    · exact hw_lo_lt_w
  have hg_w_lt_hi : gpdCdf ξ 1 w < gpdCdf ξ 1 w_hi := by
    apply gpdCdf_strictMonoOn ξ
    · exact ⟨hw_pos.le, fun h => le_trans hw_lt_hi.le (le_trans hw_hi_le (hw_small h))⟩
    · exact ⟨by positivity, fun h => le_trans hw_hi_le (hw_small h)⟩
    · exact hw_lt_hi
  let η := min ((gpdCdf ξ 1 w - gpdCdf ξ 1 w_lo) / 3) ((gpdCdf ξ 1 w_hi - gpdCdf ξ 1 w) / 3)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have h_mid_lim : Tendsto (fun n => (F (v n + σ (v n) * w) - F (u n)) / (1 - F (u n)))
      atTop (𝓝 (gpdCdf ξ 1 w)) := by
    have h_v_ex := (excess_pt_tendsto hF h_excess hσ_pos hw_pos.le).comp hv_lim
    have h_prod : Tendsto (fun n => 1 - ((1 - F (v n)) / (1 - F (u n))) *
        (1 - excessCdf F (v n) (σ (v n) * w))) atTop (𝓝 (1 - 1 * (1 - gpdCdf ξ 1 w))) :=
      tendsto_const_nhds.sub (h_tail.mul (tendsto_const_nhds.sub h_v_ex))
    rw [one_mul, sub_sub_cancel] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [hu_lim.eventually (eventually_lt_one_approachEndpoint hF),
      hv_lim.eventually (eventually_lt_one_approachEndpoint hF)] with n hFu hFv
    have h1 : 1 - F (u n) ≠ 0 := (sub_pos.mpr hFu).ne'
    have h2 : 1 - F (v n) ≠ 0 := (sub_pos.mpr hFv).ne'
    unfold excessCdf
    field_simp
    ring
  have h_lo_lim := (excess_pt_tendsto hF h_excess hσ_pos hw_lo_nn).comp hu_lim
  have h_hi_lim := (excess_pt_tendsto hF h_excess hσ_pos (by positivity : 0 ≤ w_hi)).comp hu_lim
  filter_upwards [huv_le, hu_lim.eventually (eventually_lt_one_approachEndpoint hF),
    h_diff0.eventually (Iio_mem_nhds (by positivity : 0 < (ε / 2) * w)),
    h_mid_lim.eventually (Ioo_mem_nhds (by linarith : gpdCdf ξ 1 w - η < gpdCdf ξ 1 w)
      (by linarith : gpdCdf ξ 1 w < gpdCdf ξ 1 w + η)),
    h_lo_lim.eventually (Iio_mem_nhds (by linarith : gpdCdf ξ 1 w_lo < gpdCdf ξ 1 w_lo + η)),
    h_hi_lim.eventually (Ioi_mem_nhds (by linarith : gpdCdf ξ 1 w_hi - η < gpdCdf ξ 1 w_hi))]
    with n h_le hFu_lt1 h_diff_lt h_mid_bds h_lo_lt h_hi_gt
  have h1mFu_pos : 0 < 1 - F (u n) := sub_pos.mpr hFu_lt1
  have h_rho_lt : σ (v n) / σ (u n) < 1 + ε := by
    by_contra h_ge
    push Not at h_ge
    have h_arg : u n + σ (u n) * w_hi ≤ v n + σ (v n) * w := by
      have h1 : (1 + ε) * σ (u n) ≤ σ (v n) := (le_div_iff₀ (hσ_pos (u n))).mp h_ge
      have h2 : σ (u n) * w_hi ≤ σ (v n) * w := by
        dsimp only [w_hi]
        nlinarith [hw_pos]
      linarith
    have h_ex_le : excessCdf F (u n) (σ (u n) * w_hi) ≤
        (F (v n + σ (v n) * w) - F (u n)) / (1 - F (u n)) := by
      unfold excessCdf
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hF.monotone h_arg) _) h1mFu_pos.le
    dsimp only [Function.comp_apply] at h_hi_gt
    linarith [min_le_right ((gpdCdf ξ 1 w - gpdCdf ξ 1 w_lo) / 3) ((gpdCdf ξ 1 w_hi - gpdCdf ξ 1 w) / 3)]
  have h_rho_gt : 1 - ε < σ (v n) / σ (u n) := by
    by_contra h_le_rho
    push Not at h_le_rho
    have h_arg : v n + σ (v n) * w ≤ u n + σ (u n) * w_lo := by
      have h1 : σ (v n) ≤ (1 - ε) * σ (u n) := (div_le_iff₀ (hσ_pos (u n))).mp h_le_rho
      have h2 : v n - u n < (ε / 2 * w) * σ (u n) := (div_lt_iff₀ (hσ_pos (u n))).mp h_diff_lt
      have h3 : σ (v n) * w ≤ σ (u n) * ((1 - ε) * w) := by nlinarith [hw_pos]
      dsimp only [w_lo]
      linarith
    have h_ex_ge : (F (v n + σ (v n) * w) - F (u n)) / (1 - F (u n)) ≤
        excessCdf F (u n) (σ (u n) * w_lo) := by
      unfold excessCdf
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hF.monotone h_arg) _) h1mFu_pos.le
    dsimp only [Function.comp_apply] at h_lo_lt
    linarith [min_le_left ((gpdCdf ξ 1 w - gpdCdf ξ 1 w_lo) / 3) ((gpdCdf ξ 1 w_hi - gpdCdf ξ 1 w) / 3)]
  rw [Real.dist_eq, abs_lt]
  have : ε ≤ ε₀ / 2 := min_le_left _ _
  constructor <;> linarith

private lemma one_sub_gpdCdf_shift {ξ z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hz_pos : 0 < 1 + ξ * z) (hzw_pos : ξ < 0 → z + w < -1 / ξ) :
    1 - gpdCdf ξ 1 (z + w) = (1 - gpdCdf ξ 1 z) * (1 - gpdCdf ξ 1 (w / (1 + ξ * z))) := by
  have h1 : ¬ z + w < 0 := not_lt.mpr (add_nonneg hz hw)
  have h2 : ¬ z < 0 := not_lt.mpr hz
  have h3 : ¬ w / (1 + ξ * z) < 0 := not_lt.mpr (div_nonneg hw hz_pos.le)
  by_cases hξ0 : ξ = 0
  · subst hξ0
    unfold gpdCdf
    have h3' : ¬ w < 0 := not_lt.mpr hw
    simp [h1, h2, h3', Real.exp_add, mul_comm]
  · by_cases hξ_pos : 0 < ξ
    · unfold gpdCdf
      simp only [h1, ↓reduceIte, h2, h3, hξ0, hξ_pos, div_one]
      have h_eq : 1 + ξ * (z + w) = (1 + ξ * z) * (1 + ξ * (w / (1 + ξ * z))) := by
        field_simp
        ring
      have h_pos2 : 0 < 1 + ξ * (w / (1 + ξ * z)) := by positivity
      rw [sub_sub_cancel, sub_sub_cancel, sub_sub_cancel, h_eq,
        Real.mul_rpow hz_pos.le h_pos2.le]
    · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
      have h_lt_zw : z + w < -1 / ξ := hzw_pos hξ_neg
      have h_lt_z : z < -1 / ξ := by linarith
      have h_lt_w : w / (1 + ξ * z) < -1 / ξ := by
        rw [div_lt_iff₀ hz_pos]
        have h_eq : -1 / ξ * (1 + ξ * z) = -1 / ξ - z := by field_simp [hξ_neg.ne]; ring
        linarith
      unfold gpdCdf
      simp only [h1, ↓reduceIte, h2, h3, hξ0, hξ_pos, div_one, h_lt_zw, h_lt_z, h_lt_w]
      have h_eq : 1 + ξ * (z + w) = (1 + ξ * z) * (1 + ξ * (w / (1 + ξ * z))) := by
        field_simp
        ring
      have h_pos2 : 0 < 1 + ξ * (w / (1 + ξ * z)) := by
        have := (lt_div_iff_of_neg hξ_neg).mp h_lt_w
        linarith
      rw [sub_sub_cancel, sub_sub_cancel, sub_sub_cancel, h_eq,
        Real.mul_rpow hz_pos.le h_pos2.le]

private lemma sigma_shift_ratio {F : ℝ → ℝ} {ξ : ℝ} {σ : ℝ → ℝ} (hF : IsCdf F)
    (hσ_pos : ∀ u, 0 < σ u)
    (h_excess : Tendsto (fun u => ⨆ y : Set.Ici (0 : ℝ), |excessCdf F u (σ u * y) - gpdCdf ξ 1 y|)
      (approachEndpoint F) (𝓝 0))
    (hF_lim : Tendsto F (approachEndpoint F) (𝓝 1))
    {z : ℝ} (hz_pos : 0 < z) (hz_dom : 0 < 1 + ξ * z) (hz_neg : ξ < 0 → z < -1 / ξ) :
    Tendsto (fun k => σ (quantileSeq F k + σ (quantileSeq F k) * z) / σ (quantileSeq F k))
      atTop (𝓝 (1 + ξ * z)) := by
  let b := quantileSeq F
  let a := fun k => σ (b k)
  let u := fun k => b k + a k * z
  have hb_lim := quantileSeq_tendsto_approachEndpoint hF hF_lim
  have h_gz_lt1 : gpdCdf ξ 1 z < 1 := by
    rw [← sub_pos, ← neg_log_gevCdf_eq_one_sub_gpdCdf hz_pos.le, neg_log_gevCdf_eq_of_pos hz_dom]
    split_ifs
    · exact Real.exp_pos _
    · exact Real.rpow_pos_of_pos hz_dom _
  have h_tail_z : Tendsto (fun k => (1 - F (u k)) / (1 - F (b k))) atTop (𝓝 (1 - gpdCdf ξ 1 z)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((excess_pt_tendsto hF h_excess hσ_pos hz_pos.le).comp hb_lim)
    refine h1.congr' ?_
    filter_upwards with k
    have h_ne : 1 - F (quantileSeq F k) ≠ 0 := (sub_pos.mpr (quantileSeq_lt_one hF hF_lim k)).ne'
    dsimp only [Function.comp_apply, u, a, b]
    unfold excessCdf
    field_simp [h_ne]
    ring
  have hu_lim : Tendsto u atTop (approachEndpoint F) := by
    have hu_lt1 : ∀ᶠ k in atTop, F (u k) < 1 := by
      filter_upwards [h_tail_z.eventually (Ioi_mem_nhds (half_lt_self (sub_pos.mpr h_gz_lt1)))] with k hk
      have h1mFb_pos : 0 < 1 - F (b k) := sub_pos.mpr (quantileSeq_lt_one hF hF_lim k)
      have hk_pos : 0 < (1 - F (u k)) / (1 - F (b k)) :=
        lt_trans (half_pos (sub_pos.mpr h_gz_lt1)) hk
      have h_pos : 0 < 1 - F (u k) := by
        have := mul_pos hk_pos h1mFb_pos
        rwa [div_mul_cancel₀ _ h1mFb_pos.ne'] at this
      linarith
    have hu_F_lim : Tendsto (fun k => F (u k)) atTop (𝓝 1) := by
      have h_lo : Tendsto (fun k => F (b k)) atTop (𝓝 1) := hF_lim.comp hb_lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo tendsto_const_nhds
        (Eventually.of_forall fun k => hF.monotone (le_add_of_nonneg_right (mul_nonneg (hσ_pos (b k)).le hz_pos.le)))
        (Eventually.of_forall fun k => isCdf_le_one hF _)
    exact tendsto_approachEndpoint_of_tendsto_one hF hu_lt1 hu_F_lim
  -- Now prove σ(u k) / a k → 1 + ξ * z by showing a k / σ(u k) → 1 / (1 + ξ * z)
  have h_inv_lim : Tendsto (fun k => a k / σ (u k)) atTop (𝓝 (1 / (1 + ξ * z))) := by
    rw [Metric.tendsto_nhds]
    intro ε₀ hε₀
    let ε := min (ε₀ * (1 + ξ * z) / 2) (1 / 4)
    have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
    have hε_le : ε ≤ 1 / 4 := min_le_right _ _
    let w₀ : ℝ := if ξ < 0 then min ((1 + ξ * z) * (-1 / ξ - z) / 4) ((1 + ξ * z) / (4 * (|ξ| + 1)))
      else (1 + ξ * z) / (4 * (|ξ| + 1))
    have hw₀_pos : 0 < w₀ := by
      unfold w₀
      split_ifs with hξ_neg
      · have h_sub_pos : 0 < -1 / ξ - z := sub_pos.mpr (hz_neg hξ_neg)
        exact lt_min (by positivity) (by positivity)
      · positivity
    have hw₀_small : ξ < 0 → z + w₀ < -1 / ξ := by
      intro hξ_neg
      have h1 : w₀ ≤ (1 + ξ * z) * (-1 / ξ - z) / 4 := by
        simp only [w₀, hξ_neg, ↓reduceIte]
        exact min_le_left _ _
      have h2 : 1 + ξ * z < 2 := by
        have : ξ * z < 0 := mul_neg_of_neg_of_pos hξ_neg hz_pos
        linarith
      have h_sub_pos : 0 < -1 / ξ - z := sub_pos.mpr (hz_neg hξ_neg)
      nlinarith
    let t₀ := w₀ / (1 + ξ * z)
    have ht₀_pos : 0 < t₀ := div_pos hw₀_pos hz_dom
    have ht₀_small : ξ < 0 → 2 * t₀ < -1 / ξ := by
      intro hξ_neg
      have h1 : w₀ ≤ (1 + ξ * z) / (4 * (|ξ| + 1)) := by
        simp only [w₀, hξ_neg, ↓reduceIte]
        exact min_le_right _ _
      have ht_le : t₀ ≤ 1 / (4 * (|ξ| + 1)) := by
        dsimp only [t₀]
        rw [div_le_iff₀ hz_dom, one_div_mul_eq_div]
        exact h1
      have h_abs : |ξ| * (2 * t₀) < 1 := by
        have h_le2 : 2 * t₀ ≤ 2 / (4 * (|ξ| + 1)) := by
          rw [← mul_one_div (2 : ℝ) (4 * (|ξ| + 1))]
          exact mul_le_mul_of_nonneg_left ht_le (by norm_num)
        have : |ξ| * (2 * t₀) ≤ |ξ| * (2 / (4 * (|ξ| + 1))) :=
          mul_le_mul_of_nonneg_left h_le2 (abs_nonneg ξ)
        have : |ξ| * (2 / (4 * (|ξ| + 1))) < 1 := by
          rw [mul_div_assoc', div_lt_one (by positivity)]
          linarith [abs_nonneg ξ]
        linarith
      rw [abs_of_neg hξ_neg] at h_abs
      rw [lt_div_iff_of_neg hξ_neg]
      linarith
    let t_lo := (1 - ε) * t₀
    let t_hi := (1 + ε) * t₀
    have ht_lo_nn : 0 ≤ t_lo := mul_nonneg (by linarith) ht₀_pos.le
    have ht_lo_lt : t_lo < t₀ := by nlinarith
    have ht_lt_hi : t₀ < t_hi := by nlinarith
    have ht_hi_le : t_hi ≤ 2 * t₀ := by nlinarith
    have hg_lo_lt : gpdCdf ξ 1 t_lo < gpdCdf ξ 1 t₀ := by
      apply gpdCdf_strictMonoOn ξ
      · exact ⟨ht_lo_nn, fun h => le_trans (le_trans ht_lo_lt.le ht_lt_hi.le) (le_trans ht_hi_le (ht₀_small h).le)⟩
      · exact ⟨ht₀_pos.le, fun h => le_trans ht_lt_hi.le (le_trans ht_hi_le (ht₀_small h).le)⟩
      · exact ht_lo_lt
    have hg_lt_hi : gpdCdf ξ 1 t₀ < gpdCdf ξ 1 t_hi := by
      apply gpdCdf_strictMonoOn ξ
      · exact ⟨ht₀_pos.le, fun h => le_trans ht_lt_hi.le (le_trans ht_hi_le (ht₀_small h).le)⟩
      · exact ⟨by positivity, fun h => le_trans ht_hi_le (ht₀_small h).le⟩
      · exact ht_lt_hi
    let η := min ((gpdCdf ξ 1 t₀ - gpdCdf ξ 1 t_lo) / 3) ((gpdCdf ξ 1 t_hi - gpdCdf ξ 1 t₀) / 3)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    have h_zw_lim : Tendsto (fun k => excessCdf F (u k) (a k * w₀)) atTop (𝓝 (gpdCdf ξ 1 t₀)) := by
      have h1 : Tendsto (fun k => 1 - (1 - excessCdf F (b k) (a k * (z + w₀))) /
          (1 - excessCdf F (b k) (a k * z))) atTop
          (𝓝 (1 - (1 - gpdCdf ξ 1 (z + w₀)) / (1 - gpdCdf ξ 1 z))) := by
        refine tendsto_const_nhds.sub ?_
        refine (tendsto_const_nhds.sub ((excess_pt_tendsto hF h_excess hσ_pos (by positivity : 0 ≤ z + w₀)).comp hb_lim)).div
          (tendsto_const_nhds.sub ((excess_pt_tendsto hF h_excess hσ_pos hz_pos.le).comp hb_lim))
          (sub_pos.mpr h_gz_lt1).ne'
      have h_id_gpd : 1 - (1 - gpdCdf ξ 1 (z + w₀)) / (1 - gpdCdf ξ 1 z) = gpdCdf ξ 1 t₀ := by
        rw [one_sub_gpdCdf_shift hz_pos.le hw₀_pos.le hz_dom hw₀_small,
          mul_div_cancel_left₀ _ (sub_pos.mpr h_gz_lt1).ne', sub_sub_cancel]
      rw [h_id_gpd] at h1
      refine h1.congr' ?_
      filter_upwards [h_tail_z.eventually (Ioi_mem_nhds (half_lt_self (sub_pos.mpr h_gz_lt1)))] with k hk
      have h1mFb_pos : 0 < 1 - F (b k) := sub_pos.mpr (quantileSeq_lt_one hF hF_lim k)
      have hk_pos : 0 < (1 - F (u k)) / (1 - F (b k)) :=
        lt_trans (half_pos (sub_pos.mpr h_gz_lt1)) hk
      have h1mFu_pos : 0 < 1 - F (u k) := by
        have := mul_pos hk_pos h1mFb_pos
        rwa [div_mul_cancel₀ _ h1mFb_pos.ne'] at this
      have h_eq1 : 1 - excessCdf F (b k) (a k * z) = (1 - F (u k)) / (1 - F (b k)) := by
        dsimp only [u, a]
        unfold excessCdf
        field_simp [h1mFb_pos.ne']
        ring
      have h_eq2 : 1 - excessCdf F (b k) (a k * (z + w₀)) = (1 - F (u k + a k * w₀)) / (1 - F (b k)) := by
        have h_arg : b k + a k * (z + w₀) = u k + a k * w₀ := by dsimp only [u]; ring
        unfold excessCdf
        rw [h_arg]
        field_simp [h1mFb_pos.ne']
        ring
      change 1 - (1 - excessCdf F (b k) (a k * (z + w₀))) / (1 - excessCdf F (b k) (a k * z)) =
        excessCdf F (u k) (a k * w₀)
      rw [h_eq1, h_eq2]
      unfold excessCdf
      field_simp [h1mFb_pos.ne', h1mFu_pos.ne']
      ring
    have h_lo_lim := (excess_pt_tendsto hF h_excess hσ_pos ht_lo_nn).comp hu_lim
    have h_hi_lim := (excess_pt_tendsto hF h_excess hσ_pos (by positivity : 0 ≤ t_hi)).comp hu_lim
    filter_upwards [h_zw_lim.eventually (Ioo_mem_nhds (by linarith : gpdCdf ξ 1 t₀ - η < gpdCdf ξ 1 t₀)
        (by linarith : gpdCdf ξ 1 t₀ < gpdCdf ξ 1 t₀ + η)),
      h_lo_lim.eventually (Iio_mem_nhds (by linarith : gpdCdf ξ 1 t_lo < gpdCdf ξ 1 t_lo + η)),
      h_hi_lim.eventually (Ioi_mem_nhds (by linarith : gpdCdf ξ 1 t_hi - η < gpdCdf ξ 1 t_hi)),
      hu_lim.eventually (eventually_lt_one_approachEndpoint hF)]
      with k h_zw_bds h_lo_lt h_hi_gt hFu_lt1
    have h1mFu_pos : 0 < 1 - F (u k) := sub_pos.mpr hFu_lt1
    have h_lt_hi : w₀ * (a k / σ (u k)) < t_hi := by
      by_contra h_ge
      push Not at h_ge
      have h_arg : u k + σ (u k) * t_hi ≤ u k + a k * w₀ := by
        have := mul_le_mul_of_nonneg_left h_ge (hσ_pos (u k)).le
        have h_eq : σ (u k) * (w₀ * (a k / σ (u k))) = a k * w₀ := by
          field_simp [(hσ_pos (u k)).ne']
        linarith
      have h_ex_le : excessCdf F (u k) (σ (u k) * t_hi) ≤ excessCdf F (u k) (a k * w₀) := by
        unfold excessCdf
        exact div_le_div_of_nonneg_right (sub_le_sub_right (hF.monotone h_arg) _) h1mFu_pos.le
      dsimp only [Function.comp_apply] at h_hi_gt
      linarith [min_le_right ((gpdCdf ξ 1 t₀ - gpdCdf ξ 1 t_lo) / 3) ((gpdCdf ξ 1 t_hi - gpdCdf ξ 1 t₀) / 3)]
    have h_gt_lo : t_lo < w₀ * (a k / σ (u k)) := by
      by_contra h_le
      push Not at h_le
      have h_arg : u k + a k * w₀ ≤ u k + σ (u k) * t_lo := by
        have := mul_le_mul_of_nonneg_left h_le (hσ_pos (u k)).le
        have h_eq : σ (u k) * (w₀ * (a k / σ (u k))) = a k * w₀ := by
          field_simp [(hσ_pos (u k)).ne']
        linarith
      have h_ex_ge : excessCdf F (u k) (a k * w₀) ≤ excessCdf F (u k) (σ (u k) * t_lo) := by
        unfold excessCdf
        exact div_le_div_of_nonneg_right (sub_le_sub_right (hF.monotone h_arg) _) h1mFu_pos.le
      dsimp only [Function.comp_apply] at h_lo_lt
      linarith [min_le_left ((gpdCdf ξ 1 t₀ - gpdCdf ξ 1 t_lo) / 3) ((gpdCdf ξ 1 t_hi - gpdCdf ξ 1 t₀) / 3)]
    have h_lo_div : (1 - ε) / (1 + ξ * z) < a k / σ (u k) := by
      have : (1 - ε) * (w₀ / (1 + ξ * z)) < w₀ * (a k / σ (u k)) := h_gt_lo
      have h_eq : (1 - ε) * (w₀ / (1 + ξ * z)) = w₀ * ((1 - ε) / (1 + ξ * z)) := by ring
      rw [h_eq] at this
      exact lt_of_mul_lt_mul_left this hw₀_pos.le
    have h_hi_div : a k / σ (u k) < (1 + ε) / (1 + ξ * z) := by
      have : w₀ * (a k / σ (u k)) < (1 + ε) * (w₀ / (1 + ξ * z)) := h_lt_hi
      have h_eq : (1 + ε) * (w₀ / (1 + ξ * z)) = w₀ * ((1 + ε) / (1 + ξ * z)) := by ring
      rw [h_eq] at this
      exact lt_of_mul_lt_mul_left this hw₀_pos.le
    have h_err : ε / (1 + ξ * z) ≤ ε₀ / 2 := by
      have h1 : ε ≤ ε₀ * (1 + ξ * z) / 2 := min_le_left _ _
      rw [div_le_iff₀ hz_dom]
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : (1 - ε) / (1 + ξ * z) = 1 / (1 + ξ * z) - ε / (1 + ξ * z) := by ring
      linarith
    · have : (1 + ε) / (1 + ξ * z) = 1 / (1 + ξ * z) + ε / (1 + ξ * z) := by ring
      linarith
  have h_inv_inv : Tendsto (fun k => (a k / σ (u k))⁻¹) atTop (𝓝 (1 / (1 + ξ * z))⁻¹) :=
    h_inv_lim.inv₀ (one_div_ne_zero hz_dom.ne')
  rw [one_div, inv_inv] at h_inv_inv
  refine h_inv_inv.congr' ?_
  filter_upwards with k
  simp only [inv_div]
  dsimp only [u, a, b]

private lemma backward_direction {F : ℝ → ℝ} {ξ : ℝ} (hF : IsCdf F)
    (h_ex : ExcessConvergesToGPD F ξ) : InMaxDomainOfAttraction F ξ := by
  have hF_lim := tendsto_one_of_excess hF h_ex
  obtain ⟨σ, hσ_pos, h_excess⟩ := h_ex
  let b : ℕ → ℝ := quantileSeq F
  let a : ℕ → ℝ := fun n => σ (b n)
  have ha_pos : ∀ n, 0 < a n := fun n => hσ_pos (b n)
  have hb_lim := quantileSeq_tendsto_approachEndpoint hF hF_lim
  have hb_mul := quantileSeq_mul_sub_tendsto hF hσ_pos h_excess hF_lim
  refine ⟨a, b, ha_pos, fun y => ?_⟩
  have h_nonneg : ∀ {y' : ℝ}, 0 ≤ y' →
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (a n * y' + b n))) atTop (𝓝 (1 - gpdCdf ξ 1 y')) := by
    intro y' hy'
    have h_ex_lim : Tendsto (fun n => 1 - excessCdf F (b n) (σ (b n) * y'))
        atTop (𝓝 (1 - gpdCdf ξ 1 y')) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((excess_pt_tendsto hF h_excess hσ_pos hy').comp hb_lim)
    have h_prod := hb_mul.mul h_ex_lim
    rw [one_mul] at h_prod
    refine h_prod.congr' ?_
    filter_upwards with n
    have h_ne : 1 - F (b n) ≠ 0 := (sub_pos.mpr (quantileSeq_lt_one hF hF_lim n)).ne'
    dsimp only [Function.comp_apply, a, b]
    unfold excessCdf
    have h_arg : quantileSeq F n + σ (quantileSeq F n) * y' = y' * σ (quantileSeq F n) + quantileSeq F n := by ring
    rw [h_arg]
    have h_ne' : 1 - F (quantileSeq F n) ≠ 0 := h_ne
    field_simp [h_ne']
    ring
  by_cases hy_nn : 0 ≤ y
  · have h_mul := h_nonneg hy_nn
    rw [← neg_log_gevCdf_eq_one_sub_gpdCdf hy_nn] at h_mul
    have h_pow := tendsto_pow_nat_of_mul_sub
      (Eventually.of_forall fun n => ⟨isCdf_nonneg hF _, isCdf_le_one hF _⟩) h_mul
    simpa [Real.exp_neg, Real.exp_log (gevCdf_pos_of_nonneg hy_nn)] using h_pow
  · have hy_neg : y < 0 := not_le.mp hy_nn
    have h_neg_pos_case : ∀ {y₀ : ℝ}, y₀ < 0 → 0 < 1 + ξ * y₀ →
        Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (a n * y₀ + b n))) atTop (𝓝 (-Real.log (gevCdf ξ y₀))) := by
      intro y₀ hy₀_neg hy₀_dom
      -- Helper: for any y' < 0 with 1 + ξ * y' > 0, let r' = 1 / (-log (gevCdf ξ y')) ∈ (0, 1)
      -- and k(n) = Nat.floor (r' * n). Then ((b n + a n * y₀) - b (k n)) / a n → y₀ - y'.
      have h_shift_idx : ∀ {y' : ℝ}, y' < 0 → 0 < 1 + ξ * y' →
          ∃ r' : ℝ, 0 < r' ∧ r' < 1 ∧ 1 / r' = -Real.log (gevCdf ξ y') ∧
          Tendsto (fun n : ℕ => ((b n + a n * y₀) - b (Nat.floor (r' * (n : ℝ)))) / a n)
            atTop (𝓝 (y₀ - y')) := by
        intro y' hy'_neg hy'_dom
        let r' := 1 / (-Real.log (gevCdf ξ y'))
        have h_log_gt1 : 1 < -Real.log (gevCdf ξ y') := by
          rw [neg_log_gevCdf_eq_of_pos hy'_dom]
          split_ifs with hξ0
          · rw [Real.one_lt_exp_iff]; linarith
          · by_cases hξ_pos : 0 < ξ
            · have h_lt1 : 1 + ξ * y' < 1 := by nlinarith
              exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hy'_dom h_lt1 (by rw [neg_lt_zero, one_div_pos]; exact hξ_pos)
            · have hξ_neg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξ_pos) hξ0
              have h_gt1 : 1 < 1 + ξ * y' := by nlinarith
              exact Real.one_lt_rpow h_gt1 (by rw [neg_pos, one_div_neg]; exact hξ_neg)
        have hr'_pos : 0 < r' := by positivity
        have hr'_lt1 : r' < 1 := (div_lt_one (by linarith)).mpr h_log_gt1
        have h1_r' : 1 / r' = -Real.log (gevCdf ξ y') := one_div_one_div _
        refine ⟨r', hr'_pos, hr'_lt1, h1_r', ?_⟩
        let z' : ℝ := if ξ = 0 then -y' else -y' / (1 + ξ * y')
        have hz'_pos : 0 < z' := by
          unfold z'
          split_ifs
          · linarith
          · exact div_pos (by linarith) hy'_dom
        have hz'_dom : 0 < 1 + ξ * z' := by
          unfold z'
          split_ifs with hξ0
          · simp [hξ0]
          · have : 1 + ξ * (-y' / (1 + ξ * y')) = 1 / (1 + ξ * y') := by
              field_simp
              ring
            rw [this]
            exact one_div_pos.mpr hy'_dom
        have hz'_neg : ξ < 0 → z' < -1 / ξ := by
          intro hξ_neg
          have hξ0 : ξ ≠ 0 := hξ_neg.ne
          simp only [z', hξ0, ↓reduceIte]
          rw [div_lt_iff₀ hy'_dom]
          have h_eq : -1 / ξ * (1 + ξ * y') = -1 / ξ - y' := by field_simp [hξ_neg.ne]; ring
          have h_lt : -y' < -1 / ξ - y' := by
            have : 0 < -1 / ξ := div_pos_of_neg_of_neg (by norm_num) hξ_neg
            linarith
          linarith
        have h_1mz' : 1 - gpdCdf ξ 1 z' = r' := by
          rw [← neg_log_gevCdf_eq_one_sub_gpdCdf hz'_pos.le, neg_log_gevCdf_eq_of_pos hz'_dom]
          dsimp only [r']
          rw [neg_log_gevCdf_eq_of_pos hy'_dom]
          by_cases hξ0 : ξ = 0
          · simp [z', hξ0, Real.exp_neg]
          · simp only [z', hξ0, ↓reduceIte]
            have h_eq : 1 + ξ * (-y' / (1 + ξ * y')) = (1 + ξ * y')⁻¹ := by
              field_simp
              ring
            rw [h_eq, Real.inv_rpow hy'_dom.le, one_div]
            rw [one_div]
        let k : ℕ → ℕ := fun n => Nat.floor (r' * (n : ℝ))
        have hk_top : Tendsto k atTop atTop := by
          rw [tendsto_atTop]
          intro M
          obtain ⟨N, hN⟩ := exists_nat_gt (((M : ℝ) + 1) / r')
          refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
          have h1 : ((M : ℝ) + 1) / r' < n := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
          have h2 : (M : ℝ) + 1 < r' * n := by rwa [div_lt_iff₀ hr'_pos, mul_comm] at h1
          exact Nat.le_floor (by linarith)
        have hk_div : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 r') := by
          have h_inv0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have h_lo' : Tendsto (fun n : ℕ => r' - (n : ℝ)⁻¹) atTop (𝓝 r') := by
            simpa using (tendsto_const_nhds (x := r')).sub h_inv0
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo' tendsto_const_nhds ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have h1 : r' * n - 1 < (k n : ℝ) := by
              have := Nat.lt_floor_add_one (r' * (n : ℝ))
              linarith
            have := div_le_div_of_nonneg_right h1.le hn_pos.le
            rwa [sub_div, mul_div_cancel_right₀ _ hn_pos.ne', one_div] at this
          · filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have h1 : (k n : ℝ) ≤ r' * n := Nat.floor_le (by positivity)
            exact (div_le_iff₀ hn_pos).mpr h1
        let uk : ℕ → ℝ := fun n => b (k n) + a (k n) * z'
        have huk_tail : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (uk n))) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) / (k n : ℝ)) * ((k n : ℝ) * (1 - F (a (k n) * z' + b (k n)))))
              atTop (𝓝 ((1 / r') * (1 - gpdCdf ξ 1 z'))) := by
            have h_nk : Tendsto (fun n : ℕ => (n : ℝ) / (k n : ℝ)) atTop (𝓝 (1 / r')) := by
              have := hk_div.inv₀ hr'_pos.ne'
              simpa [one_div, inv_div] using this
            exact h_nk.mul ((h_nonneg hz'_pos.le).comp hk_top)
          rw [h_1mz', one_div_mul_cancel hr'_pos.ne'] at h1
          refine h1.congr' ?_
          filter_upwards [hk_top.eventually (eventually_ge_atTop 1)] with n hn
          have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          dsimp only [Function.comp_apply, uk]
          rw [add_comm (a (k n) * z') (b (k n))]
          field_simp
        have huk_lim : Tendsto uk atTop (approachEndpoint F) := by
          refine tendsto_approachEndpoint_of_tendsto_one hF ?_ ?_
          · filter_upwards [huk_tail.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
              eventually_ge_atTop 1] with n hn hn1
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have : 0 < 1 - F (uk n) := pos_of_mul_pos_right (by linarith) hn_pos.le
            linarith
          · have h_div : Tendsto (fun n : ℕ => ((n : ℝ) * (1 - F (uk n))) / (n : ℝ)) atTop (𝓝 (1 * 0)) := by
              simpa [div_eq_mul_inv] using huk_tail.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
            rw [mul_zero] at h_div
            have h_sub : Tendsto (fun n => 1 - F (uk n)) atTop (𝓝 0) := by
              refine h_div.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with n hn
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_sub
        have h_tail_ratio : Tendsto (fun n => (1 - F (max (uk n) (b n))) / (1 - F (min (uk n) (b n))))
            atTop (𝓝 1) := by
          have h_uk_div_bn : Tendsto (fun n => (1 - F (uk n)) / (1 - F (b n))) atTop (𝓝 1) := by
            have := huk_tail.div hb_mul one_ne_zero
            rw [div_one] at this
            refine this.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            dsimp only [Pi.div_def, b]
            rw [mul_div_mul_left _ _ hn_ne]
          have h_bn_div_uk : Tendsto (fun n => (1 - F (b n)) / (1 - F (uk n))) atTop (𝓝 1) := by
            have := hb_mul.div huk_tail one_ne_zero
            rw [div_one] at this
            refine this.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            dsimp only [Pi.div_def, b]
            rw [mul_div_mul_left _ _ hn_ne]
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [h_uk_div_bn.eventually (Metric.ball_mem_nhds 1 hε),
            h_bn_div_uk.eventually (Metric.ball_mem_nhds 1 hε)] with n hn1 hn2
          by_cases h_cmp : uk n ≤ b n
          · rw [max_eq_right h_cmp, min_eq_left h_cmp]
            exact hn2
          · push Not at h_cmp
            rw [max_eq_left h_cmp.le, min_eq_right h_cmp.le]
            exact hn1
        have h_min_lim : Tendsto (fun n => min (uk n) (b n)) atTop (approachEndpoint F) := by
          refine tendsto_approachEndpoint_of_tendsto_one hF ?_ ?_
          · filter_upwards [huk_lim.eventually (eventually_lt_one_approachEndpoint hF)] with n hn
            by_cases h_cmp : uk n ≤ b n
            · rwa [min_eq_left h_cmp]
            · rw [min_eq_right (not_le.mp h_cmp).le]
              exact quantileSeq_lt_one hF hF_lim n
          · have h1 := Metric.tendsto_nhds.mp (hF_lim.comp huk_lim)
            have h2 := Metric.tendsto_nhds.mp (hF_lim.comp hb_lim)
            rw [Metric.tendsto_nhds]
            intro ε hε
            filter_upwards [h1 ε hε, h2 ε hε] with n hn1 hn2
            by_cases h_cmp : uk n ≤ b n
            · rwa [min_eq_left h_cmp]
            · rwa [min_eq_right (not_le.mp h_cmp).le]
        have h_max_lim : Tendsto (fun n => max (uk n) (b n)) atTop (approachEndpoint F) := by
          refine tendsto_approachEndpoint_of_tendsto_one hF ?_ ?_
          · filter_upwards [huk_lim.eventually (eventually_lt_one_approachEndpoint hF)] with n hn
            by_cases h_cmp : uk n ≤ b n
            · rw [max_eq_right h_cmp]
              exact quantileSeq_lt_one hF hF_lim n
            · rwa [max_eq_left (not_le.mp h_cmp).le]
          · have h1 := Metric.tendsto_nhds.mp (hF_lim.comp huk_lim)
            have h2 := Metric.tendsto_nhds.mp (hF_lim.comp hb_lim)
            rw [Metric.tendsto_nhds]
            intro ε hε
            filter_upwards [h1 ε hε, h2 ε hε] with n hn1 hn2
            by_cases h_cmp : uk n ≤ b n
            · rwa [max_eq_right h_cmp]
            · rwa [max_eq_left (not_le.mp h_cmp).le]
        obtain ⟨h_diff_minmax, h_sig_minmax⟩ := sigma_ratio_of_tail_ratio hF hσ_pos h_excess
          h_min_lim h_max_lim (Eventually.of_forall fun n => min_le_max) h_tail_ratio
        have h_sig_uk_an : Tendsto (fun n => σ (uk n) / a n) atTop (𝓝 1) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          let δ := min (ε / 2) (1 / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
          filter_upwards [h_sig_minmax.eventually (Metric.ball_mem_nhds 1 hδ_pos)] with n hn
          rw [Real.dist_eq] at hn ⊢
          by_cases h_cmp : uk n ≤ b n
          · rw [max_eq_right h_cmp, min_eq_left h_cmp] at hn
            -- hn : |a n / σ (uk n) - 1| < δ
            have h_pos_r : 0 < a n / σ (uk n) := div_pos (ha_pos n) (hσ_pos (uk n))
            rw [abs_lt] at hn
            have h1 : 1 / 2 < a n / σ (uk n) := by linarith [min_le_right (ε / 2) (1 / 2)]
            have h2 : |σ (uk n) / a n - 1| = |1 - a n / σ (uk n)| / (a n / σ (uk n)) := by
              have h_ne1 : σ (uk n) ≠ 0 := (hσ_pos (uk n)).ne'
              have h_ne2 : a n ≠ 0 := (ha_pos n).ne'
              calc |σ (uk n) / a n - 1|
                _ = |(1 - a n / σ (uk n)) / (a n / σ (uk n))| := by
                      congr 1; field_simp [h_ne1, h_ne2]
                _ = |1 - a n / σ (uk n)| / |a n / σ (uk n)| := abs_div _ _
                _ = |1 - a n / σ (uk n)| / (a n / σ (uk n)) := by rw [abs_of_pos h_pos_r]
            rw [h2, div_lt_iff₀ h_pos_r]
            have h_abs1 : |1 - a n / σ (uk n)| < δ := by
              rw [abs_sub_comm]
              exact abs_lt.mpr hn
            have : δ ≤ ε / 2 := min_le_left _ _
            nlinarith
          · push Not at h_cmp
            rw [max_eq_left h_cmp.le, min_eq_right h_cmp.le] at hn
            have : δ ≤ ε := le_trans (min_le_left _ _) (by linarith)
            linarith [abs_lt.mp hn]
        have h_diff_uk_bn : Tendsto (fun n => (b n - uk n) / a n) atTop (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [h_diff_minmax.eventually (Metric.ball_mem_nhds 0 (half_pos hε)),
            h_sig_uk_an.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2))]
            with n hn hsig
          rw [Real.dist_eq, sub_zero] at hn ⊢
          by_cases h_cmp : uk n ≤ b n
          · rw [max_eq_right h_cmp, min_eq_left h_cmp] at hn
            have h_eq : (b n - uk n) / a n = ((b n - uk n) / σ (uk n)) * (σ (uk n) / a n) := by
              field_simp [(hσ_pos (uk n)).ne', (ha_pos n).ne']
            rw [h_eq, abs_mul, abs_of_pos (div_pos (hσ_pos (uk n)) (ha_pos n))]
            nlinarith [abs_nonneg ((b n - uk n) / σ (uk n))]
          · push Not at h_cmp
            rw [max_eq_left h_cmp.le, min_eq_right h_cmp.le] at hn
            have h_eq : (b n - uk n) / a n = -((uk n - b n) / σ (b n)) := by dsimp only [a]; ring
            rw [h_eq, abs_neg]
            linarith
        have h_shift := (sigma_shift_ratio hF hσ_pos h_excess hF_lim hz'_pos hz'_dom hz'_neg).comp hk_top
        have h_ak_an : Tendsto (fun n => a (k n) / a n) atTop (𝓝 (1 + ξ * y')) := by
          have h_div := h_sig_uk_an.div h_shift hz'_dom.ne'
          have h_eq_1 : 1 / (1 + ξ * z') = 1 + ξ * y' := by
            unfold z'
            split_ifs with hξ0
            · simp [hξ0]
            · field_simp
              ring
          rw [h_eq_1] at h_div
          refine h_div.congr' ?_
          filter_upwards with n
          dsimp only [Pi.div_def, Function.comp_apply, uk, a, b]
          have h_ne : σ (quantileSeq F (k n) + σ (quantileSeq F (k n)) * z') ≠ 0 := (hσ_pos _).ne'
          field_simp [h_ne, (hσ_pos (quantileSeq F (k n))).ne', (hσ_pos (quantileSeq F n)).ne']
        have h_final : Tendsto (fun n => (b n - uk n) / a n + (a (k n) / a n) * z' + y₀)
            atTop (𝓝 (0 + (1 + ξ * y') * z' + y₀)) :=
          (h_diff_uk_bn.add (h_ak_an.mul_const z')).add_const y₀
        have h_lim_eq : 0 + (1 + ξ * y') * z' + y₀ = y₀ - y' := by
          unfold z'
          split_ifs with hξ0
          · simp [hξ0]; ring
          · have h_ne : 1 + ξ * y' ≠ 0 := hy'_dom.ne'
            field_simp [h_ne]
            ring
        rw [h_lim_eq] at h_final
        refine h_final.congr' ?_
        filter_upwards with n
        dsimp only [uk]
        have h_ne : a n ≠ 0 := (ha_pos n).ne'
        field_simp [h_ne]
        ring
      rw [Metric.tendsto_nhds]
      intro ε hε
      let L := -Real.log (gevCdf ξ y₀)
      have h_cont_L : ContinuousAt (fun t => -Real.log (gevCdf ξ t)) y₀ := by
        have h_pos_y : 0 < 1 + ξ * y₀ := hy₀_dom
        have h_ev : ∀ᶠ t in 𝓝 y₀, 0 < 1 + ξ * t :=
          (Continuous.continuousAt (by fun_prop)).tendsto.eventually (Ioi_mem_nhds h_pos_y)
        have h_eq : ∀ᶠ t in 𝓝 y₀, -Real.log (gevCdf ξ t) =
            if ξ = 0 then Real.exp (-t) else (1 + ξ * t) ^ (-(1 / ξ)) :=
          h_ev.mono fun t ht => neg_log_gevCdf_eq_of_pos ht
        refine ContinuousAt.congr ?_ (EventuallyEq.symm h_eq)
        by_cases hξ0 : ξ = 0
        · simp only [hξ0, ↓reduceIte]
          fun_prop
        · simp only [hξ0, ↓reduceIte]
          exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow
            continuousAt_const (Or.inl hy₀_dom.ne'))
      rw [Metric.continuousAt_iff] at h_cont_L
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := h_cont_L (ε / 2) (half_pos hε)
      let δ := min (min (δ₀ / 2) (-y₀ / 2)) (if ξ ≤ 0 then 1 else (1 + ξ * y₀) / (2 * ξ))
      have hδ_pos : 0 < δ := by
        unfold δ
        split_ifs with hξ_le
        · exact lt_min (lt_min (half_pos hδ₀_pos) (half_pos (neg_pos.mpr hy₀_neg))) one_pos
        · have hξ_pos : 0 < ξ := not_le.mp hξ_le
          exact lt_min (lt_min (half_pos hδ₀_pos) (half_pos (neg_pos.mpr hy₀_neg))) (by positivity)
      let y₁ := y₀ - δ
      let y₂ := y₀ + δ
      have hy₁_neg : y₁ < 0 := by linarith [min_le_right (δ₀ / 2) (-y₀ / 2), min_le_left (min (δ₀ / 2) (-y₀ / 2)) (if ξ ≤ 0 then 1 else (1 + ξ * y₀) / (2 * ξ))]
      have hy₂_neg : y₂ < 0 := by linarith [min_le_right (δ₀ / 2) (-y₀ / 2), min_le_left (min (δ₀ / 2) (-y₀ / 2)) (if ξ ≤ 0 then 1 else (1 + ξ * y₀) / (2 * ξ))]
      have hy₁_dom : 0 < 1 + ξ * y₁ := by
        by_cases hξ_le : ξ ≤ 0
        · nlinarith
        · have hξ_pos : 0 < ξ := not_le.mp hξ_le
          have h1 : δ ≤ (1 + ξ * y₀) / (2 * ξ) := by
            simp only [δ, hξ_le, ↓reduceIte]
            exact min_le_right _ _
          have : ξ * δ ≤ (1 + ξ * y₀) / 2 := by
            have := mul_le_mul_of_nonneg_left h1 hξ_pos.le
            have h_eq : ξ * ((1 + ξ * y₀) / (2 * ξ)) = (1 + ξ * y₀) / 2 := by
              field_simp [hξ_pos.ne']
            linarith
          linarith
      have hy₂_dom : 0 < 1 + ξ * y₂ := by
        by_cases hξ_le : ξ ≤ 0
        · nlinarith
        · nlinarith [not_le.mp hξ_le]
      obtain ⟨r₁, hr₁_pos, hr₁_lt1, h1_r₁, h_shift₁⟩ := h_shift_idx hy₁_neg hy₁_dom
      obtain ⟨r₂, hr₂_pos, hr₂_lt1, h1_r₂, h_shift₂⟩ := h_shift_idx hy₂_neg hy₂_dom
      have h_dist₁ : |-Real.log (gevCdf ξ y₁) - L| < ε / 2 := by
        have : dist y₁ y₀ < δ₀ := by
          rw [Real.dist_eq, show y₁ - y₀ = -δ by ring, abs_neg, abs_of_pos hδ_pos]
          have : δ ≤ δ₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        dsimp only [L]
        have h_eq : |-Real.log (gevCdf ξ y₁) - -Real.log (gevCdf ξ y₀)| =
            |Real.log (gevCdf ξ y₁) - Real.log (gevCdf ξ y₀)| := by
          rw [← abs_neg]; congr 1; ring
        rw [h_eq]
        simpa [Real.dist_eq] using hδ₀ this
      have h_dist₂ : |-Real.log (gevCdf ξ y₂) - L| < ε / 2 := by
        have : dist y₂ y₀ < δ₀ := by
          rw [Real.dist_eq, show y₂ - y₀ = δ by ring, abs_of_pos hδ_pos]
          have : δ ≤ δ₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        dsimp only [L]
        have h_eq : |-Real.log (gevCdf ξ y₂) - -Real.log (gevCdf ξ y₀)| =
            |Real.log (gevCdf ξ y₂) - Real.log (gevCdf ξ y₀)| := by
          rw [← abs_neg]; congr 1; ring
        rw [h_eq]
        simpa [Real.dist_eq] using hδ₀ this
      have hk₁_top : Tendsto (fun n : ℕ => Nat.floor (r₁ * (n : ℝ))) atTop atTop := by
        rw [tendsto_atTop]
        intro M
        obtain ⟨N, hN⟩ := exists_nat_gt (((M : ℝ) + 1) / r₁)
        refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        have h1 : ((M : ℝ) + 1) / r₁ < n := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        have h2 : (M : ℝ) + 1 < r₁ * n := by rwa [div_lt_iff₀ hr₁_pos, mul_comm] at h1
        exact Nat.le_floor (by linarith)
      have hk₂_top : Tendsto (fun n : ℕ => Nat.floor (r₂ * (n : ℝ))) atTop atTop := by
        rw [tendsto_atTop]
        intro M
        obtain ⟨N, hN⟩ := exists_nat_gt (((M : ℝ) + 1) / r₂)
        refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        have h1 : ((M : ℝ) + 1) / r₂ < n := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        have h2 : (M : ℝ) + 1 < r₂ * n := by rwa [div_lt_iff₀ hr₂_pos, mul_comm] at h1
        exact Nat.le_floor (by linarith)
      have hk₁_div : Tendsto (fun n : ℕ => (n : ℝ) / (Nat.floor (r₁ * (n : ℝ)) : ℝ)) atTop (𝓝 (1 / r₁)) := by
        have h_inv0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h_div : Tendsto (fun n : ℕ => (Nat.floor (r₁ * (n : ℝ)) : ℝ) / (n : ℝ)) atTop (𝓝 r₁) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (by simpa using (tendsto_const_nhds (x := r₁)).sub h_inv0) tendsto_const_nhds ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have h1 : r₁ * n - 1 < (Nat.floor (r₁ * (n : ℝ)) : ℝ) := by
              have := Nat.lt_floor_add_one (r₁ * (n : ℝ))
              linarith
            have := div_le_div_of_nonneg_right h1.le hn_pos.le
            rwa [sub_div, mul_div_cancel_right₀ _ hn_pos.ne', one_div] at this
          · filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            exact (div_le_iff₀ hn_pos).mpr (Nat.floor_le (by positivity))
        simpa [one_div, inv_div] using h_div.inv₀ hr₁_pos.ne'
      have hk₂_div : Tendsto (fun n : ℕ => (n : ℝ) / (Nat.floor (r₂ * (n : ℝ)) : ℝ)) atTop (𝓝 (1 / r₂)) := by
        have h_inv0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h_div : Tendsto (fun n : ℕ => (Nat.floor (r₂ * (n : ℝ)) : ℝ) / (n : ℝ)) atTop (𝓝 r₂) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (by simpa using (tendsto_const_nhds (x := r₂)).sub h_inv0) tendsto_const_nhds ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have h1 : r₂ * n - 1 < (Nat.floor (r₂ * (n : ℝ)) : ℝ) := by
              have := Nat.lt_floor_add_one (r₂ * (n : ℝ))
              linarith
            have := div_le_div_of_nonneg_right h1.le hn_pos.le
            rwa [sub_div, mul_div_cancel_right₀ _ hn_pos.ne', one_div] at this
          · filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            exact (div_le_iff₀ hn_pos).mpr (Nat.floor_le (by positivity))
        simpa [one_div, inv_div] using h_div.inv₀ hr₂_pos.ne'
      have h_n_k₁ : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (b (Nat.floor (r₁ * (n : ℝ))))))
          atTop (𝓝 (1 / r₁)) := by
        have h1 := hk₁_div.mul (hb_mul.comp hk₁_top)
        rw [mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [hk₁_top.eventually (eventually_ge_atTop 1)] with n hn
        have hk_ne : (Nat.floor (r₁ * (n : ℝ)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [Function.comp_apply, b]
        rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hk_ne]
      have h_n_k₂ : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (b (Nat.floor (r₂ * (n : ℝ))))))
          atTop (𝓝 (1 / r₂)) := by
        have h1 := hk₂_div.mul (hb_mul.comp hk₂_top)
        rw [mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [hk₂_top.eventually (eventually_ge_atTop 1)] with n hn
        have hk_ne : (Nat.floor (r₂ * (n : ℝ)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [Function.comp_apply, b]
        rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hk_ne]
      filter_upwards [h_shift₁.eventually (Ioi_mem_nhds (by linarith : 0 < y₀ - y₁)),
        h_shift₂.eventually (Iio_mem_nhds (by linarith : y₀ - y₂ < 0)),
        h_n_k₁.eventually (Iio_mem_nhds (by linarith : 1 / r₁ < 1 / r₁ + ε / 2)),
        h_n_k₂.eventually (Ioi_mem_nhds (by linarith : 1 / r₂ - ε / 2 < 1 / r₂))]
        with n h_s1 h_s2 h_nk1 h_nk2
      have hb1_le : b (Nat.floor (r₁ * (n : ℝ))) ≤ b n + a n * y₀ := by
        have := mul_pos h_s1 (ha_pos n)
        rw [div_mul_cancel₀ _ (ha_pos n).ne'] at this
        linarith
      have hb2_ge : b n + a n * y₀ ≤ b (Nat.floor (r₂ * (n : ℝ))) := by
        have := mul_neg_of_neg_of_pos h_s2 (ha_pos n)
        rw [div_mul_cancel₀ _ (ha_pos n).ne'] at this
        linarith
      have h_ub : (n : ℝ) * (1 - F (a n * y₀ + b n)) ≤
          (n : ℝ) * (1 - F (b (Nat.floor (r₁ * (n : ℝ))))) := by
        rw [add_comm (a n * y₀) (b n)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hF.monotone hb1_le) 1) (Nat.cast_nonneg n)
      have h_lb : (n : ℝ) * (1 - F (b (Nat.floor (r₂ * (n : ℝ))))) ≤
          (n : ℝ) * (1 - F (a n * y₀ + b n)) := by
        rw [add_comm (a n * y₀) (b n)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hF.monotone hb2_ge) 1) (Nat.cast_nonneg n)
      rw [abs_lt] at h_dist₁ h_dist₂
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    by_cases hy_dom : 0 < 1 + ξ * y
    · have h_mul := h_neg_pos_case hy_neg hy_dom
      have h_pow := tendsto_pow_nat_of_mul_sub
        (Eventually.of_forall fun n => ⟨isCdf_nonneg hF _, isCdf_le_one hF _⟩) h_mul
      have hL_pos : 0 < gevCdf ξ y := by
        unfold gevCdf
        split_ifs <;> exact Real.exp_pos _
      simpa [Real.exp_neg, Real.exp_log hL_pos] using h_pow
    · -- Here `¬ 0 < 1 + ξ * y`, and `y < 0`, so `0 < ξ`!
      have hξ_pos : 0 < ξ := by
        by_contra h_le
        push Not at h_le
        have : 0 ≤ ξ * y := mul_nonneg_of_nonpos_of_nonpos h_le hy_neg.le
        linarith
      have h_gev0 : gevCdf ξ y = 0 := by
        unfold gevCdf
        simp [hξ_pos.ne', hy_dom, hξ_pos]
      rw [h_gev0]
      refine tendsto_pow_nat_zero_of_mul_sub_tendsto_atTop
        (Eventually.of_forall fun n => ⟨isCdf_nonneg hF _, isCdf_le_one hF _⟩) ?_
      rw [tendsto_atTop]
      intro M
      let M' := max (M + 1) 2
      have hM'_pos : 0 < M' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      let t := M' ^ (-ξ)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hM'_pos _
      have ht_lt1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg
        (by linarith [le_max_right (M + 1) 2]) (neg_lt_zero.mpr hξ_pos)
      let y₂ := (t - 1) / ξ
      have hy₂_neg : y₂ < 0 := div_neg_of_neg_of_pos (by linarith) hξ_pos
      have hy₂_dom : 0 < 1 + ξ * y₂ := by
        have : 1 + ξ * y₂ = t := by dsimp only [y₂]; field_simp; ring
        rwa [this]
      have hy_lt_y₂ : y < y₂ := by
        have h_le : 1 + ξ * y ≤ 0 := not_lt.mp hy_dom
        have : ξ * y < ξ * y₂ := by linarith
        exact lt_of_mul_lt_mul_left this hξ_pos.le
      have h_mul2 := h_neg_pos_case hy₂_neg hy₂_dom
      have h_val : -Real.log (gevCdf ξ y₂) = M' := by
        rw [neg_log_gevCdf_eq_of_pos hy₂_dom]
        simp only [hξ_pos.ne', ↓reduceIte]
        have h1 : 1 + ξ * y₂ = t := by dsimp only [y₂]; field_simp; ring
        rw [h1]
        dsimp only [t]
        rw [← Real.rpow_mul hM'_pos.le]
        have : (-ξ) * (-(1 / ξ)) = 1 := by field_simp
        rw [this, Real.rpow_one]
      rw [h_val] at h_mul2
      filter_upwards [h_mul2.eventually (Ioi_mem_nhds (by linarith : M' - 1 / 2 < M'))] with n hn
      have h_le_arg : a n * y + b n ≤ a n * y₂ + b n := by
        nlinarith [ha_pos n]
      have h_le_mul : (n : ℝ) * (1 - F (a n * y₂ + b n)) ≤ (n : ℝ) * (1 - F (a n * y + b n)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (hF.monotone h_le_arg) 1) (Nat.cast_nonneg n)
      linarith [le_max_left (M + 1) 2]

end BackwardDirection

section MainTheorem

/-- **Pickands-Balkema-de Haan theorem** (second theorem of extreme value theory):
For a cumulative distribution function `F` and shape parameter `ξ : ℝ`, the rescaled
conditional excess distribution `F_u(σ(u) y)` converges uniformly in `y ≥ 0` to the
Generalized Pareto Distribution `H_{ξ, 1}(y)` as `u` approaches the upper endpoint `x_F`
from below if and only if `F` lies in the max-domain of attraction of `G_ξ`. -/
theorem pickands_balkema_de_haan {F : ℝ → ℝ} (hF : IsCdf F) (ξ : ℝ) :
    ExcessConvergesToGPD F ξ ↔ InMaxDomainOfAttraction F ξ :=
  ⟨backward_direction hF, forward_direction hF⟩

end MainTheorem

end PickandsBalkemaDeHaan
