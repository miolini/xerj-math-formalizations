module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sklar's theorem

This file proves Sklar's theorem (`Q1131601` in the Xerj Math observatory / Mathlib 1000+ list)
for bivariate cumulative distribution functions and bivariate copulas:

* `Sklar.IsTwoIncreasing`: the 2-increasing (quasi-monotone / nonnegative rectangle volume)
  condition on a product `S × T ⊆ ℝ × ℝ`.
* `Sklar.IsUnivariateCDF`: a monotone, right-continuous function `F : ℝ → ℝ` with limits `0` at
  `-∞` and `1` at `+∞`.
* `Sklar.IsBivariateCDF` and `Sklar.HasMarginals`: a grounded, 2-increasing, right-continuous
  bivariate CDF `H : ℝ → ℝ → ℝ` with limit `1` at `(+∞, +∞)` and marginals `F₁, F₂`.
* `Sklar.IsCopula`: a 2-increasing function `C : ℝ → ℝ → ℝ` on `[0, 1]²` that is grounded
  (`C 0 v = 0`, `C u 0 = 0`) and has uniform marginals (`C u 1 = u`, `C 1 v = v`).
* `Sklar.copula_lipschitz`: every copula is 1-Lipschitz in the `ℓ¹` metric on `[0, 1]²`.
* `Sklar.sklar_converse`: composing a copula `C` with univariate CDFs `F₁, F₂` yields a
  bivariate CDF `H(x, y) = C(F₁(x), F₂(y))` with marginals `F₁, F₂`.
* `Sklar.sklar_exists`: every bivariate CDF `H` with continuous marginals `F₁, F₂` factors as
  `H(x, y) = C(F₁(x), F₂(y))` for some copula `C`.
* `Sklar.sklar_unique`: the copula representation is unique on `[0, 1]²` when `F₁, F₂` are
  continuous.
* `Sklar.sklar_theorem`: combined existence and uniqueness of the copula for continuous
  marginals.
-/

open Filter Set
open scoped Topology

namespace Sklar

public section

/-- A function `H : ℝ → ℝ → ℝ` is 2-increasing on `S × T` if every rectangle
`[x₁, x₂] × [y₁, y₂]` with endpoints in `S` and `T` has nonnegative `H`-volume. -/
def IsTwoIncreasing (H : ℝ → ℝ → ℝ) (S T : Set ℝ) : Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y₁ ∈ T, ∀ y₂ ∈ T, x₁ ≤ x₂ → y₁ ≤ y₂ →
    0 ≤ H x₂ y₂ - H x₂ y₁ - H x₁ y₂ + H x₁ y₁

/-- A univariate cumulative distribution function `F : ℝ → ℝ`. -/
structure IsUnivariateCDF (F : ℝ → ℝ) : Prop where
  monotone : Monotone F
  tendsto_atBot : Tendsto F atBot (𝓝 0)
  tendsto_atTop : Tendsto F atTop (𝓝 1)
  right_continuous : ∀ x : ℝ, ContinuousWithinAt F (Set.Ici x) x

/-- A bivariate cumulative distribution function `H : ℝ → ℝ → ℝ`. -/
structure IsBivariateCDF (H : ℝ → ℝ → ℝ) : Prop where
  twoIncreasing : IsTwoIncreasing H Set.univ Set.univ
  grounded_left : ∀ y : ℝ, Tendsto (fun x => H x y) atBot (𝓝 0)
  grounded_right : ∀ x : ℝ, Tendsto (fun y => H x y) atBot (𝓝 0)
  tendsto_top : Tendsto (fun p : ℝ × ℝ => H p.1 p.2) (atTop ×ˢ atTop) (𝓝 1)
  right_continuous_left : ∀ x y : ℝ, ContinuousWithinAt (fun t => H t y) (Set.Ici x) x
  right_continuous_right : ∀ x y : ℝ, ContinuousWithinAt (fun t => H x t) (Set.Ici y) y

/-- Marginals `F₁, F₂` of a bivariate function `H : ℝ → ℝ → ℝ`. -/
structure HasMarginals (H : ℝ → ℝ → ℝ) (F₁ F₂ : ℝ → ℝ) : Prop where
  marginal_fst : ∀ x : ℝ, Tendsto (fun y => H x y) atTop (𝓝 (F₁ x))
  marginal_snd : ∀ y : ℝ, Tendsto (fun x => H x y) atTop (𝓝 (F₂ y))

/-- A bivariate copula `C : ℝ → ℝ → ℝ` on `[0, 1]²`. -/
structure IsCopula (C : ℝ → ℝ → ℝ) : Prop where
  grounded_left : ∀ v ∈ Set.Icc (0 : ℝ) 1, C 0 v = 0
  grounded_right : ∀ u ∈ Set.Icc (0 : ℝ) 1, C u 0 = 0
  marginal_fst : ∀ u ∈ Set.Icc (0 : ℝ) 1, C u 1 = u
  marginal_snd : ∀ v ∈ Set.Icc (0 : ℝ) 1, C 1 v = v
  twoIncreasing : IsTwoIncreasing C (Set.Icc 0 1) (Set.Icc 0 1)

end

/-! ### Helper lemmas for univariate CDFs -/

private lemma univariateCDF_nonneg {F : ℝ → ℝ} (hF : IsUnivariateCDF F) (x : ℝ) : 0 ≤ F x := by
  have hle : ∀ᶠ t in atBot, F t ≤ F x :=
    (eventually_le_atBot x).mono fun _ ht => hF.monotone ht
  exact le_of_tendsto hF.tendsto_atBot hle

private lemma univariateCDF_le_one {F : ℝ → ℝ} (hF : IsUnivariateCDF F) (x : ℝ) : F x ≤ 1 := by
  have hle : ∀ᶠ t in atTop, F x ≤ F t :=
    (eventually_ge_atTop x).mono fun _ ht => hF.monotone ht
  exact ge_of_tendsto hF.tendsto_atTop hle

private lemma univariateCDF_mem_Icc {F : ℝ → ℝ} (hF : IsUnivariateCDF F) (x : ℝ) :
    F x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨univariateCDF_nonneg hF x, univariateCDF_le_one hF x⟩

/-! ### Helper lemmas for copulas -/

private lemma copula_sub_fst_bounds {C : ℝ → ℝ → ℝ} (hC : IsCopula C)
    {u₁ u₂ v : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (h12 : u₁ ≤ u₂) :
    0 ≤ C u₂ v - C u₁ v ∧ C u₂ v - C u₁ v ≤ u₂ - u₁ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlo := hC.twoIncreasing u₁ hu₁ u₂ hu₂ 0 h0 v hv h12 hv.1
  rw [hC.grounded_right u₁ hu₁, hC.grounded_right u₂ hu₂] at hlo
  have hhi := hC.twoIncreasing u₁ hu₁ u₂ hu₂ v hv 1 h1 h12 hv.2
  rw [hC.marginal_fst u₁ hu₁, hC.marginal_fst u₂ hu₂] at hhi
  exact ⟨by linarith, by linarith⟩

private lemma copula_sub_snd_bounds {C : ℝ → ℝ → ℝ} (hC : IsCopula C)
    {u v₁ v₂ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv₁ : v₁ ∈ Icc (0 : ℝ) 1)
    (hv₂ : v₂ ∈ Icc (0 : ℝ) 1) (h12 : v₁ ≤ v₂) :
    0 ≤ C u v₂ - C u v₁ ∧ C u v₂ - C u v₁ ≤ v₂ - v₁ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlo := hC.twoIncreasing 0 h0 u hu v₁ hv₁ v₂ hv₂ hu.1 h12
  rw [hC.grounded_left v₁ hv₁, hC.grounded_left v₂ hv₂] at hlo
  have hhi := hC.twoIncreasing u hu 1 h1 v₁ hv₁ v₂ hv₂ hu.2 h12
  rw [hC.marginal_snd v₁ hv₁, hC.marginal_snd v₂ hv₂] at hhi
  exact ⟨by linarith, by linarith⟩

private lemma copula_abs_sub_fst {C : ℝ → ℝ → ℝ} (hC : IsCopula C)
    {u₁ u₂ v : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    |C u₂ v - C u₁ v| ≤ |u₂ - u₁| := by
  rcases le_total u₁ u₂ with h | h
  · obtain ⟨hlo, hhi⟩ := copula_sub_fst_bounds hC hu₁ hu₂ hv h
    rw [abs_of_nonneg hlo, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hhi
  · obtain ⟨hlo, hhi⟩ := copula_sub_fst_bounds hC hu₂ hu₁ hv h
    rw [abs_sub_comm (C u₂ v), abs_sub_comm u₂,
      abs_of_nonneg hlo, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hhi

private lemma copula_abs_sub_snd {C : ℝ → ℝ → ℝ} (hC : IsCopula C)
    {u v₁ v₂ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv₁ : v₁ ∈ Icc (0 : ℝ) 1)
    (hv₂ : v₂ ∈ Icc (0 : ℝ) 1) :
    |C u v₂ - C u v₁| ≤ |v₂ - v₁| := by
  rcases le_total v₁ v₂ with h | h
  · obtain ⟨hlo, hhi⟩ := copula_sub_snd_bounds hC hu hv₁ hv₂ h
    rw [abs_of_nonneg hlo, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hhi
  · obtain ⟨hlo, hhi⟩ := copula_sub_snd_bounds hC hu hv₂ hv₁ h
    rw [abs_sub_comm (C u v₂), abs_sub_comm v₂,
      abs_of_nonneg hlo, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hhi

public section

/-- Every bivariate copula is 1-Lipschitz in the `ℓ¹` metric on `[0, 1]²`. -/
theorem copula_lipschitz {C : ℝ → ℝ → ℝ} (hC : IsCopula C)
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1)
    (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1) :
    |C u₂ v₂ - C u₁ v₁| ≤ |u₂ - u₁| + |v₂ - v₁| := by
  calc |C u₂ v₂ - C u₁ v₁|
      = |(C u₂ v₂ - C u₁ v₂) + (C u₁ v₂ - C u₁ v₁)| := by ring_nf
    _ ≤ |C u₂ v₂ - C u₁ v₂| + |C u₁ v₂ - C u₁ v₁| := abs_add_le _ _
    _ ≤ |u₂ - u₁| + |v₂ - v₁| :=
        add_le_add (copula_abs_sub_fst hC hu₁ hu₂ hv₂) (copula_abs_sub_snd hC hu₁ hv₁ hv₂)

/-- Converse of Sklar's theorem: for any copula `C` and univariate CDFs `F₁, F₂`,
`H(x, y) = C(F₁(x), F₂(y))` is a bivariate CDF with marginals `F₁` and `F₂`. -/
theorem sklar_converse {C : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hC : IsCopula C) (hF₁ : IsUnivariateCDF F₁) (hF₂ : IsUnivariateCDF F₂) :
    IsBivariateCDF (fun x y => C (F₁ x) (F₂ y)) ∧
      HasMarginals (fun x y => C (F₁ x) (F₂ y)) F₁ F₂ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x₁ _ x₂ _ y₁ _ y₂ _ hx hy
    exact hC.twoIncreasing (F₁ x₁) (univariateCDF_mem_Icc hF₁ x₁)
      (F₁ x₂) (univariateCDF_mem_Icc hF₁ x₂)
      (F₂ y₁) (univariateCDF_mem_Icc hF₂ y₁)
      (F₂ y₂) (univariateCDF_mem_Icc hF₂ y₂)
      (hF₁.monotone hx) (hF₂.monotone hy)
  · intro y
    refine squeeze_zero_norm (fun x => ?_) hF₁.tendsto_atBot
    rw [Real.norm_eq_abs]
    have h := copula_abs_sub_fst hC h0 (univariateCDF_mem_Icc hF₁ x) (univariateCDF_mem_Icc hF₂ y)
    rw [hC.grounded_left (F₂ y) (univariateCDF_mem_Icc hF₂ y), sub_zero, sub_zero,
      abs_of_nonneg (univariateCDF_nonneg hF₁ x)] at h
    exact h
  · intro x
    refine squeeze_zero_norm (fun y => ?_) hF₂.tendsto_atBot
    rw [Real.norm_eq_abs]
    have h := copula_abs_sub_snd hC (univariateCDF_mem_Icc hF₁ x) h0 (univariateCDF_mem_Icc hF₂ y)
    rw [hC.grounded_right (F₁ x) (univariateCDF_mem_Icc hF₁ x), sub_zero, sub_zero,
      abs_of_nonneg (univariateCDF_nonneg hF₂ y)] at h
    exact h
  · have hlim : Tendsto (fun p : ℝ × ℝ => (1 - F₁ p.1) + (1 - F₂ p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
      have h1' : Tendsto (fun p : ℝ × ℝ => 1 - F₁ p.1) (atTop ×ˢ atTop) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub (hF₁.tendsto_atTop.comp tendsto_fst)
      have h2' : Tendsto (fun p : ℝ × ℝ => 1 - F₂ p.2) (atTop ×ˢ atTop) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub (hF₂.tendsto_atTop.comp tendsto_snd)
      simpa using h1'.add h2'
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hlim
    rw [Real.norm_eq_abs]
    have h := copula_lipschitz hC h1 (univariateCDF_mem_Icc hF₁ p.1)
      h1 (univariateCDF_mem_Icc hF₂ p.2)
    rw [hC.marginal_fst 1 h1] at h
    have hab1 : |F₁ p.1 - 1| = 1 - F₁ p.1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (univariateCDF_le_one hF₁ p.1))]
    have hab2 : |F₂ p.2 - 1| = 1 - F₂ p.2 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (univariateCDF_le_one hF₂ p.2))]
    rw [hab1, hab2] at h
    exact h
  · intro x y
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t => |F₁ t - F₁ x|) (𝓝[Ici x] x) (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp (hF₁.right_continuous x))
      simpa [Real.norm_eq_abs] using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hlim
    rw [Real.norm_eq_abs]
    exact copula_abs_sub_fst hC (univariateCDF_mem_Icc hF₁ x)
      (univariateCDF_mem_Icc hF₁ t) (univariateCDF_mem_Icc hF₂ y)
  · intro x y
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t => |F₂ t - F₂ y|) (𝓝[Ici y] y) (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp (hF₂.right_continuous y))
      simpa [Real.norm_eq_abs] using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hlim
    rw [Real.norm_eq_abs]
    exact copula_abs_sub_snd hC (univariateCDF_mem_Icc hF₁ x)
      (univariateCDF_mem_Icc hF₂ y) (univariateCDF_mem_Icc hF₂ t)
  · intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun y => 1 - F₂ y) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hF₂.tendsto_atTop
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hlim
    rw [Real.norm_eq_abs]
    have h := copula_abs_sub_snd hC (univariateCDF_mem_Icc hF₁ x) h1 (univariateCDF_mem_Icc hF₂ y)
    rw [hC.marginal_fst (F₁ x) (univariateCDF_mem_Icc hF₁ x)] at h
    rw [abs_sub_comm (F₂ y), abs_of_nonneg (sub_nonneg.mpr (univariateCDF_le_one hF₂ y))] at h
    exact h
  · intro y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun x => 1 - F₁ x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hF₁.tendsto_atTop
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hlim
    rw [Real.norm_eq_abs]
    have h := copula_abs_sub_fst hC h1 (univariateCDF_mem_Icc hF₁ x) (univariateCDF_mem_Icc hF₂ y)
    rw [hC.marginal_snd (F₂ y) (univariateCDF_mem_Icc hF₂ y)] at h
    rw [abs_sub_comm (F₁ x), abs_of_nonneg (sub_nonneg.mpr (univariateCDF_le_one hF₁ x))] at h
    exact h

end

/-! ### Helper lemmas for bivariate CDFs -/

private lemma bivariateCDF_mono_fst {H : ℝ → ℝ → ℝ} (hH : IsBivariateCDF H)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (y : ℝ) : H x₁ y ≤ H x₂ y := by
  have hlim : Tendsto (fun y₀ => H x₁ y₀ - H x₂ y₀) atBot (𝓝 (0 - 0)) :=
    (hH.grounded_right x₁).sub (hH.grounded_right x₂)
  rw [sub_self] at hlim
  have hle : ∀ᶠ y₀ in atBot, H x₁ y - H x₂ y ≤ H x₁ y₀ - H x₂ y₀ :=
    (eventually_le_atBot y).mono fun y₀ hy₀ => by
      have h2 := hH.twoIncreasing x₁ trivial x₂ trivial y₀ trivial y trivial hx hy₀
      linarith
  have hsub : H x₁ y - H x₂ y ≤ 0 := ge_of_tendsto hlim hle
  linarith

private lemma bivariateCDF_mono_snd {H : ℝ → ℝ → ℝ} (hH : IsBivariateCDF H)
    (x : ℝ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) : H x y₁ ≤ H x y₂ := by
  have hlim : Tendsto (fun x₀ => H x₀ y₁ - H x₀ y₂) atBot (𝓝 (0 - 0)) :=
    (hH.grounded_left y₁).sub (hH.grounded_left y₂)
  rw [sub_self] at hlim
  have hle : ∀ᶠ x₀ in atBot, H x y₁ - H x y₂ ≤ H x₀ y₁ - H x₀ y₂ :=
    (eventually_le_atBot x).mono fun x₀ hx₀ => by
      have h2 := hH.twoIncreasing x₀ trivial x trivial y₁ trivial y₂ trivial hx₀ hy
      linarith
  have hsub : H x y₁ - H x y₂ ≤ 0 := ge_of_tendsto hlim hle
  linarith

private lemma bivariateCDF_nonneg {H : ℝ → ℝ → ℝ} (hH : IsBivariateCDF H) (x y : ℝ) :
    0 ≤ H x y := by
  have hle : ∀ᶠ t in atBot, H t y ≤ H x y :=
    (eventually_le_atBot x).mono fun _ ht => bivariateCDF_mono_fst hH ht y
  exact le_of_tendsto (hH.grounded_left y) hle

private lemma bivariateCDF_le_fst {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂) (x y : ℝ) :
    H x y ≤ F₁ x := by
  have hle : ∀ᶠ y' in atTop, H x y ≤ H x y' :=
    (eventually_ge_atTop y).mono fun _ hy' => bivariateCDF_mono_snd hH x hy'
  exact ge_of_tendsto (hM.marginal_fst x) hle

private lemma bivariateCDF_le_snd {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂) (x y : ℝ) :
    H x y ≤ F₂ y := by
  have hle : ∀ᶠ x' in atTop, H x y ≤ H x' y :=
    (eventually_ge_atTop x).mono fun _ hx' => bivariateCDF_mono_fst hH hx' y
  exact ge_of_tendsto (hM.marginal_snd y) hle

private lemma bivariateCDF_frechet_lower {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂) (x y : ℝ) :
    F₁ x + F₂ y - 1 ≤ H x y := by
  have hdiag : Tendsto (fun t : ℝ => (t, t)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk tendsto_id
  have hlim : Tendsto (fun t => H x t + H t y - H t t) atTop (𝓝 (F₁ x + F₂ y - 1)) :=
    ((hM.marginal_fst x).add (hM.marginal_snd y)).sub (hH.tendsto_top.comp hdiag)
  have hle : ∀ᶠ t in atTop, H x t + H t y - H t t ≤ H x y :=
    ((eventually_ge_atTop x).and (eventually_ge_atTop y)).mono fun t ⟨hx, hy⟩ => by
      have h2 := hH.twoIncreasing x trivial t trivial y trivial t trivial hx hy
      linarith
  exact le_of_tendsto hlim hle

private lemma bivariateCDF_sub_fst_le {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (y : ℝ) :
    H x₂ y - H x₁ y ≤ F₁ x₂ - F₁ x₁ := by
  have hlim : Tendsto (fun y' => H x₂ y' - H x₁ y') atTop (𝓝 (F₁ x₂ - F₁ x₁)) :=
    (hM.marginal_fst x₂).sub (hM.marginal_fst x₁)
  have hle : ∀ᶠ y' in atTop, H x₂ y - H x₁ y ≤ H x₂ y' - H x₁ y' :=
    (eventually_ge_atTop y).mono fun y' hy' => by
      have h2 := hH.twoIncreasing x₁ trivial x₂ trivial y trivial y' trivial hx hy'
      linarith
  exact ge_of_tendsto hlim hle

private lemma bivariateCDF_sub_snd_le {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂)
    (x : ℝ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    H x y₂ - H x y₁ ≤ F₂ y₂ - F₂ y₁ := by
  have hlim : Tendsto (fun x' => H x' y₂ - H x' y₁) atTop (𝓝 (F₂ y₂ - F₂ y₁)) :=
    (hM.marginal_snd y₂).sub (hM.marginal_snd y₁)
  have hle : ∀ᶠ x' in atTop, H x y₂ - H x y₁ ≤ H x' y₂ - H x' y₁ :=
    (eventually_ge_atTop x).mono fun x' hx' => by
      have h2 := hH.twoIncreasing x trivial x' trivial y₁ trivial y₂ trivial hx' hy
      linarith
  exact ge_of_tendsto hlim hle

private lemma bivariateCDF_lipschitz {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂)
    (x₁ x₂ y₁ y₂ : ℝ) :
    |H x₂ y₂ - H x₁ y₁| ≤ |F₁ x₂ - F₁ x₁| + |F₂ y₂ - F₂ y₁| := by
  have hfst : |H x₂ y₂ - H x₁ y₂| ≤ |F₁ x₂ - F₁ x₁| := by
    rcases le_total x₁ x₂ with h | h
    · have hlo : 0 ≤ H x₂ y₂ - H x₁ y₂ := sub_nonneg.mpr (bivariateCDF_mono_fst hH h y₂)
      have hhi := bivariateCDF_sub_fst_le hH hM h y₂
      rw [abs_of_nonneg hlo, abs_of_nonneg (by linarith)]
      exact hhi
    · have hlo : 0 ≤ H x₁ y₂ - H x₂ y₂ := sub_nonneg.mpr (bivariateCDF_mono_fst hH h y₂)
      have hhi := bivariateCDF_sub_fst_le hH hM h y₂
      rw [abs_sub_comm (H x₂ y₂), abs_sub_comm (F₁ x₂),
        abs_of_nonneg hlo, abs_of_nonneg (by linarith)]
      exact hhi
  have hsnd : |H x₁ y₂ - H x₁ y₁| ≤ |F₂ y₂ - F₂ y₁| := by
    rcases le_total y₁ y₂ with h | h
    · have hlo : 0 ≤ H x₁ y₂ - H x₁ y₁ := sub_nonneg.mpr (bivariateCDF_mono_snd hH x₁ h)
      have hhi := bivariateCDF_sub_snd_le hH hM x₁ h
      rw [abs_of_nonneg hlo, abs_of_nonneg (by linarith)]
      exact hhi
    · have hlo : 0 ≤ H x₁ y₁ - H x₁ y₂ := sub_nonneg.mpr (bivariateCDF_mono_snd hH x₁ h)
      have hhi := bivariateCDF_sub_snd_le hH hM x₁ h
      rw [abs_sub_comm (H x₁ y₂), abs_sub_comm (F₂ y₂),
        abs_of_nonneg hlo, abs_of_nonneg (by linarith)]
      exact hhi
  calc |H x₂ y₂ - H x₁ y₁|
      = |(H x₂ y₂ - H x₁ y₂) + (H x₁ y₂ - H x₁ y₁)| := by ring_nf
    _ ≤ |H x₂ y₂ - H x₁ y₂| + |H x₁ y₂ - H x₁ y₁| := abs_add_le _ _
    _ ≤ |F₁ x₂ - F₁ x₁| + |F₂ y₂ - F₂ y₁| := add_le_add hfst hsnd

/-! ### Generalized inverse (quantile function) -/

/-- Generalized inverse `F⁻¹(u) = inf {x ∈ ℝ | u ≤ F(x)}`. -/
private noncomputable def quantile (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {x : ℝ | u ≤ F x}

private lemma quantile_set_nonempty {F : ℝ → ℝ} (hF : IsUnivariateCDF F)
    {u : ℝ} (hu : u < 1) : ({x : ℝ | u ≤ F x}).Nonempty := by
  have hev : ∀ᶠ x in atTop, u < F x := hF.tendsto_atTop.eventually (Ioi_mem_nhds hu)
  obtain ⟨x, hx⟩ := hev.exists
  exact ⟨x, le_of_lt hx⟩

private lemma quantile_set_bddBelow {F : ℝ → ℝ} (hF : IsUnivariateCDF F)
    {u : ℝ} (hu : 0 < u) : BddBelow {x : ℝ | u ≤ F x} := by
  have hev : ∀ᶠ x in atBot, F x < u := hF.tendsto_atBot.eventually (Iio_mem_nhds hu)
  rw [Filter.eventually_atBot] at hev
  obtain ⟨a, ha⟩ := hev
  refine ⟨a, fun x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  have hFx : F x < u := ha x (le_of_lt hlt)
  exact not_lt_of_ge hx hFx

private lemma apply_quantile_eq {F : ℝ → ℝ} (hF : IsUnivariateCDF F) (hc : Continuous F)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : F (quantile F u) = u := by
  set S : Set ℝ := {x : ℝ | u ≤ F x}
  have hne : S.Nonempty := quantile_set_nonempty hF hu.2
  have hbd : BddBelow S := quantile_set_bddBelow hF hu.1
  have hclosed : IsClosed S := isClosed_Ici.preimage hc
  have hmem : quantile F u ∈ S := hclosed.csInf_mem hne hbd
  have hge : u ≤ F (quantile F u) := hmem
  have hle : F (quantile F u) ≤ u := by
    by_contra hlt
    push Not at hlt
    have hnhds : ∀ᶠ x in 𝓝 (quantile F u), u < F x :=
      hc.continuousAt.eventually (Ioi_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hball⟩ := hnhds
    have hlt_q : u < F (quantile F u - δ / 2) := by
      apply hball
      rw [Real.dist_eq]
      have : quantile F u - δ / 2 - quantile F u = -(δ / 2) := by ring
      rw [this, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have hle_q : quantile F u ≤ quantile F u - δ / 2 := csInf_le hbd (le_of_lt hlt_q)
    linarith
  exact le_antisymm hle hge

private lemma quantile_monoOn {F : ℝ → ℝ} (hF : IsUnivariateCDF F) :
    MonotoneOn (quantile F) (Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ h12
  exact csInf_le_csInf (quantile_set_bddBelow hF hu₁.1) (quantile_set_nonempty hF hu₂.2)
    (fun x hx => le_trans h12 hx)

/-! ### Construction of the Sklar copula -/

private noncomputable def sklarCopula (H : ℝ → ℝ → ℝ) (F₁ F₂ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if u ≤ 0 ∨ v ≤ 0 then 0
  else if 1 ≤ u then v
  else if 1 ≤ v then u
  else H (quantile F₁ u) (quantile F₂ v)

private lemma sklarCopula_Ioo {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    sklarCopula H F₁ F₂ u v = H (quantile F₁ u) (quantile F₂ v) := by
  unfold sklarCopula
  have h1 : ¬(u ≤ 0 ∨ v ≤ 0) := by push Not; exact ⟨hu.1, hv.1⟩
  have h2 : ¬(1 ≤ u) := not_le.mpr hu.2
  have h3 : ¬(1 ≤ v) := not_le.mpr hv.2
  simp only [h1, h2, h3, ↓reduceIte]

private noncomputable def interiorApprox (n : ℕ) (t : ℝ) : ℝ :=
  (1 - 1 / ((n : ℝ) + 2)) * t + (1 / ((n : ℝ) + 2)) * (1 / 2)

private lemma interiorApprox_mem_Ioo (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    interiorApprox n t ∈ Ioo (0 : ℝ) 1 := by
  unfold interiorApprox
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hinv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn (by norm_num : (0 : ℝ) < 2)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1m : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
  constructor
  · nlinarith [ht.1]
  · nlinarith [ht.2]

private lemma interiorApprox_mono (n : ℕ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    interiorApprox n t₁ ≤ interiorApprox n t₂ := by
  unfold interiorApprox
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hinv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn (by norm_num : (0 : ℝ) < 2)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1m : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
  nlinarith

private lemma tendsto_interiorApprox (t : ℝ) :
    Tendsto (fun n : ℕ => interiorApprox n t) atTop (𝓝 t) := by
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      h.comp (tendsto_add_atTop_nat 1)
    convert h2 using 1
    ext n; push_cast; ring
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
    (tendsto_const_nhds (x := t))).add (hinv.mul (tendsto_const_nhds (x := (1 / 2 : ℝ))))
  simpa [interiorApprox] using h

private lemma tendsto_sklarCopula_interiorApprox
    {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂)
    (hF₁ : IsUnivariateCDF F₁) (hF₂ : IsUnivariateCDF F₂)
    (hc₁ : Continuous F₁) (hc₂ : Continuous F₂)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => sklarCopula H F₁ F₂ (interiorApprox n u) (interiorApprox n v))
      atTop (𝓝 (sklarCopula H F₁ F₂ u v)) := by
  have hval : ∀ n, sklarCopula H F₁ F₂ (interiorApprox n u) (interiorApprox n v) =
      H (quantile F₁ (interiorApprox n u)) (quantile F₂ (interiorApprox n v)) := fun n =>
    sklarCopula_Ioo (interiorApprox_mem_Ioo n hu) (interiorApprox_mem_Ioo n hv)
  have hF₁q : ∀ n, F₁ (quantile F₁ (interiorApprox n u)) = interiorApprox n u := fun n =>
    apply_quantile_eq hF₁ hc₁ (interiorApprox_mem_Ioo n hu)
  have hF₂q : ∀ n, F₂ (quantile F₂ (interiorApprox n v)) = interiorApprox n v := fun n =>
    apply_quantile_eq hF₂ hc₂ (interiorApprox_mem_Ioo n hv)
  by_cases hu0 : u = 0
  · subst hu0
    have hC0 : sklarCopula H F₁ F₂ 0 v = 0 := by
      unfold sklarCopula; simp
    rw [hC0]
    refine squeeze_zero (fun n => ?_) (fun n => ?_) (tendsto_interiorApprox 0)
    · rw [hval]; exact bivariateCDF_nonneg hH _ _
    · rw [hval]
      exact (bivariateCDF_le_fst hH hM _ _).trans_eq (hF₁q n)
  · by_cases hv0 : v = 0
    · subst hv0
      have hC0 : sklarCopula H F₁ F₂ u 0 = 0 := by
        unfold sklarCopula; simp
      rw [hC0]
      refine squeeze_zero (fun n => ?_) (fun n => ?_) (tendsto_interiorApprox 0)
      · rw [hval]; exact bivariateCDF_nonneg hH _ _
      · rw [hval]
        exact (bivariateCDF_le_snd hH hM _ _).trans_eq (hF₂q n)
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
      by_cases hu1 : u = 1
      · subst hu1
        have hC1 : sklarCopula H F₁ F₂ 1 v = v := by
          unfold sklarCopula
          have h1 : ¬((1 : ℝ) ≤ 0 ∨ v ≤ 0) := by push Not; exact ⟨by norm_num, hv_pos⟩
          simp only [h1, le_refl, ↓reduceIte]
        rw [hC1]
        have hlo : Tendsto (fun n => interiorApprox n 1 + interiorApprox n v - 1) atTop (𝓝 v) := by
          simpa using ((tendsto_interiorApprox 1).add (tendsto_interiorApprox v)).sub
            (tendsto_const_nhds (x := (1 : ℝ)))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo (tendsto_interiorApprox v)
          (fun n => ?_) (fun n => ?_)
        · rw [hval]
          have := bivariateCDF_frechet_lower hH hM
            (quantile F₁ (interiorApprox n 1)) (quantile F₂ (interiorApprox n v))
          rwa [hF₁q n, hF₂q n] at this
        · rw [hval]
          exact (bivariateCDF_le_snd hH hM _ _).trans_eq (hF₂q n)
      · by_cases hv1 : v = 1
        · subst hv1
          have hC1 : sklarCopula H F₁ F₂ u 1 = u := by
            unfold sklarCopula
            have h1 : ¬(u ≤ 0 ∨ (1 : ℝ) ≤ 0) := by push Not; exact ⟨hu_pos, by norm_num⟩
            have h2 : ¬(1 ≤ u) := not_le.mpr (lt_of_le_of_ne hu.2 hu1)
            simp only [h1, h2, le_refl, ↓reduceIte]
          rw [hC1]
          have hlo : Tendsto (fun n => interiorApprox n u + interiorApprox n 1 - 1) atTop (𝓝 u) := by
            simpa using ((tendsto_interiorApprox u).add (tendsto_interiorApprox 1)).sub
              (tendsto_const_nhds (x := (1 : ℝ)))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo (tendsto_interiorApprox u)
            (fun n => ?_) (fun n => ?_)
          · rw [hval]
            have := bivariateCDF_frechet_lower hH hM
              (quantile F₁ (interiorApprox n u)) (quantile F₂ (interiorApprox n 1))
            rwa [hF₁q n, hF₂q n] at this
          · rw [hval]
            exact (bivariateCDF_le_fst hH hM _ _).trans_eq (hF₁q n)
        · have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, lt_of_le_of_ne hu.2 hu1⟩
          have hv_ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hv_pos, lt_of_le_of_ne hv.2 hv1⟩
          rw [sklarCopula_Ioo hu_ioo hv_ioo, tendsto_iff_norm_sub_tendsto_zero]
          have hlim : Tendsto (fun n => |interiorApprox n u - u| + |interiorApprox n v - v|)
              atTop (𝓝 0) := by
            have h1 : Tendsto (fun n => |interiorApprox n u - u|) atTop (𝓝 0) := by
              simpa [Real.norm_eq_abs] using
                tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_interiorApprox u)
            have h2 : Tendsto (fun n => |interiorApprox n v - v|) atTop (𝓝 0) := by
              simpa [Real.norm_eq_abs] using
                tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_interiorApprox v)
            simpa using h1.add h2
          refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
          rw [Real.norm_eq_abs, hval]
          have hlip := bivariateCDF_lipschitz hH hM
            (quantile F₁ u) (quantile F₁ (interiorApprox n u))
            (quantile F₂ v) (quantile F₂ (interiorApprox n v))
          rw [apply_quantile_eq hF₁ hc₁ hu_ioo, apply_quantile_eq hF₂ hc₂ hv_ioo,
            hF₁q n, hF₂q n] at hlip
          exact hlip

private lemma sklarCopula_isCopula
    {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂)
    (hF₁ : IsUnivariateCDF F₁) (hF₂ : IsUnivariateCDF F₂)
    (hc₁ : Continuous F₁) (hc₂ : Continuous F₂) :
    IsCopula (sklarCopula H F₁ F₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v _; unfold sklarCopula; simp
  · intro u _; unfold sklarCopula; simp
  · intro u hu
    unfold sklarCopula
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have h1 : ¬(u ≤ 0 ∨ (1 : ℝ) ≤ 0) := by push Not; exact ⟨hu_pos, by norm_num⟩
      by_cases hu1 : u = 1
      · subst hu1; simp only [h1, le_refl, ↓reduceIte]
      · have h2 : ¬(1 ≤ u) := not_le.mpr (lt_of_le_of_ne hu.2 hu1)
        simp only [h1, h2, le_refl, ↓reduceIte]
  · intro v hv
    unfold sklarCopula
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
      have h1 : ¬((1 : ℝ) ≤ 0 ∨ v ≤ 0) := by push Not; exact ⟨by norm_num, hv_pos⟩
      simp only [h1, le_refl, ↓reduceIte]
  · intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hu12 hv12
    set C := sklarCopula H F₁ F₂
    have hlim : Tendsto (fun n : ℕ =>
        C (interiorApprox n u₂) (interiorApprox n v₂) -
        C (interiorApprox n u₂) (interiorApprox n v₁) -
        C (interiorApprox n u₁) (interiorApprox n v₂) +
        C (interiorApprox n u₁) (interiorApprox n v₁)) atTop
        (𝓝 (C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁)) := by
      exact (((tendsto_sklarCopula_interiorApprox hH hM hF₁ hF₂ hc₁ hc₂ hu₂ hv₂).sub
        (tendsto_sklarCopula_interiorApprox hH hM hF₁ hF₂ hc₁ hc₂ hu₂ hv₁)).sub
        (tendsto_sklarCopula_interiorApprox hH hM hF₁ hF₂ hc₁ hc₂ hu₁ hv₂)).add
        (tendsto_sklarCopula_interiorApprox hH hM hF₁ hF₂ hc₁ hc₂ hu₁ hv₁)
    refine ge_of_tendsto' hlim fun n => ?_
    have hu₁' := interiorApprox_mem_Ioo n hu₁
    have hu₂' := interiorApprox_mem_Ioo n hu₂
    have hv₁' := interiorApprox_mem_Ioo n hv₁
    have hv₂' := interiorApprox_mem_Ioo n hv₂
    simp only [C, sklarCopula_Ioo hu₂' hv₂', sklarCopula_Ioo hu₂' hv₁',
      sklarCopula_Ioo hu₁' hv₂', sklarCopula_Ioo hu₁' hv₁']
    exact hH.twoIncreasing _ trivial _ trivial _ trivial _ trivial
      (quantile_monoOn hF₁ hu₁' hu₂' (interiorApprox_mono n hu12))
      (quantile_monoOn hF₂ hv₁' hv₂' (interiorApprox_mono n hv12))

private lemma sklarCopula_eq_cdf
    {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂)
    (hF₁ : IsUnivariateCDF F₁) (hF₂ : IsUnivariateCDF F₂)
    (hc₁ : Continuous F₁) (hc₂ : Continuous F₂) (x y : ℝ) :
    H x y = sklarCopula H F₁ F₂ (F₁ x) (F₂ y) := by
  have hu : F₁ x ∈ Icc (0 : ℝ) 1 := univariateCDF_mem_Icc hF₁ x
  have hv : F₂ y ∈ Icc (0 : ℝ) 1 := univariateCDF_mem_Icc hF₂ y
  by_cases hu0 : F₁ x = 0
  · rw [hu0]
    have hC0 : sklarCopula H F₁ F₂ 0 (F₂ y) = 0 := by unfold sklarCopula; simp
    rw [hC0]
    have hlo : 0 ≤ H x y := bivariateCDF_nonneg hH x y
    have hhi : H x y ≤ 0 := hu0 ▸ bivariateCDF_le_fst hH hM x y
    linarith
  · by_cases hv0 : F₂ y = 0
    · rw [hv0]
      have hC0 : sklarCopula H F₁ F₂ (F₁ x) 0 = 0 := by unfold sklarCopula; simp
      rw [hC0]
      have hlo : 0 ≤ H x y := bivariateCDF_nonneg hH x y
      have hhi : H x y ≤ 0 := hv0 ▸ bivariateCDF_le_snd hH hM x y
      linarith
    · have hu_pos : 0 < F₁ x := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hv_pos : 0 < F₂ y := lt_of_le_of_ne hv.1 (Ne.symm hv0)
      by_cases hu1 : F₁ x = 1
      · have hC1 : sklarCopula H F₁ F₂ (F₁ x) (F₂ y) = F₂ y := by
          rw [hu1]; unfold sklarCopula
          have h1 : ¬((1 : ℝ) ≤ 0 ∨ F₂ y ≤ 0) := by push Not; exact ⟨by norm_num, hv_pos⟩
          simp only [h1, le_refl, ↓reduceIte]
        rw [hC1]
        have hhi : H x y ≤ F₂ y := bivariateCDF_le_snd hH hM x y
        have hlo : F₂ y ≤ H x y := by
          have := bivariateCDF_frechet_lower hH hM x y
          linarith
        linarith
      · by_cases hv1 : F₂ y = 1
        · have hC1 : sklarCopula H F₁ F₂ (F₁ x) (F₂ y) = F₁ x := by
            rw [hv1]; unfold sklarCopula
            have h1 : ¬(F₁ x ≤ 0 ∨ (1 : ℝ) ≤ 0) := by push Not; exact ⟨hu_pos, by norm_num⟩
            have h2 : ¬(1 ≤ F₁ x) := not_le.mpr (lt_of_le_of_ne hu.2 hu1)
            simp only [h1, h2, le_refl, ↓reduceIte]
          rw [hC1]
          have hhi : H x y ≤ F₁ x := bivariateCDF_le_fst hH hM x y
          have hlo : F₁ x ≤ H x y := by
            have := bivariateCDF_frechet_lower hH hM x y
            linarith
          linarith
        · have hu_ioo : F₁ x ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, lt_of_le_of_ne hu.2 hu1⟩
          have hv_ioo : F₂ y ∈ Ioo (0 : ℝ) 1 := ⟨hv_pos, lt_of_le_of_ne hv.2 hv1⟩
          rw [sklarCopula_Ioo hu_ioo hv_ioo]
          have hlip := bivariateCDF_lipschitz hH hM
            (quantile F₁ (F₁ x)) x (quantile F₂ (F₂ y)) y
          rw [apply_quantile_eq hF₁ hc₁ hu_ioo, apply_quantile_eq hF₂ hc₂ hv_ioo,
            sub_self, sub_self, abs_zero, add_zero] at hlip
          exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)

public section

/-- Existence part of Sklar's theorem for continuous marginals: for any bivariate CDF `H` with
continuous univariate CDF marginals `F₁, F₂`, there exists a copula `C` such that
`H(x, y) = C(F₁(x), F₂(y))` for all `x, y ∈ ℝ`. -/
theorem sklar_exists {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂)
    (hF₁ : IsUnivariateCDF F₁) (hF₂ : IsUnivariateCDF F₂)
    (hc₁ : Continuous F₁) (hc₂ : Continuous F₂) :
    ∃ C : ℝ → ℝ → ℝ, IsCopula C ∧ ∀ x y : ℝ, H x y = C (F₁ x) (F₂ y) :=
  ⟨sklarCopula H F₁ F₂, sklarCopula_isCopula hH hM hF₁ hF₂ hc₁ hc₂,
    sklarCopula_eq_cdf hH hM hF₁ hF₂ hc₁ hc₂⟩

/-- Uniqueness part of Sklar's theorem for continuous marginals: if two copulas `C₁, C₂` satisfy
`C₁(F₁(x), F₂(y)) = C₂(F₁(x), F₂(y))` for all `x, y ∈ ℝ` with continuous univariate CDFs `F₁, F₂`,
then `C₁` and `C₂` agree on `[0, 1]²`. -/
theorem sklar_unique {C₁ C₂ : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hC₁ : IsCopula C₁) (hC₂ : IsCopula C₂)
    (hF₁ : IsUnivariateCDF F₁) (hF₂ : IsUnivariateCDF F₂)
    (hc₁ : Continuous F₁) (hc₂ : Continuous F₂)
    (hEq : ∀ x y : ℝ, C₁ (F₁ x) (F₂ y) = C₂ (F₁ x) (F₂ y)) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, C₁ u v = C₂ u v := by
  intro u hu v hv
  by_cases hu0 : u = 0
  · subst hu0; rw [hC₁.grounded_left v hv, hC₂.grounded_left v hv]
  · by_cases hv0 : v = 0
    · subst hv0; rw [hC₁.grounded_right u hu, hC₂.grounded_right u hu]
    · by_cases hu1 : u = 1
      · subst hu1; rw [hC₁.marginal_snd v hv, hC₂.marginal_snd v hv]
      · by_cases hv1 : v = 1
        · subst hv1; rw [hC₁.marginal_fst u hu, hC₂.marginal_fst u hu]
        · have hu_ioo : u ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
          have hv_ioo : v ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), lt_of_le_of_ne hv.2 hv1⟩
          have h := hEq (quantile F₁ u) (quantile F₂ v)
          rwa [apply_quantile_eq hF₁ hc₁ hu_ioo, apply_quantile_eq hF₂ hc₂ hv_ioo] at h

/-- **Sklar's theorem** (bivariate case with continuous marginals): for any bivariate CDF `H` with
continuous univariate CDF marginals `F₁, F₂`, there exists a copula `C` such that
`H(x, y) = C(F₁(x), F₂(y))` for all `x, y ∈ ℝ`, and `C` is unique on `[0, 1]²`. -/
theorem sklar_theorem {H : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hH : IsBivariateCDF H) (hM : HasMarginals H F₁ F₂)
    (hF₁ : IsUnivariateCDF F₁) (hF₂ : IsUnivariateCDF F₂)
    (hc₁ : Continuous F₁) (hc₂ : Continuous F₂) :
    ∃ C : ℝ → ℝ → ℝ, IsCopula C ∧
      (∀ x y : ℝ, H x y = C (F₁ x) (F₂ y)) ∧
      (∀ C' : ℝ → ℝ → ℝ, IsCopula C' →
        (∀ x y : ℝ, H x y = C' (F₁ x) (F₂ y)) →
        ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, C' u v = C u v) := by
  obtain ⟨C, hC, hrepr⟩ := sklar_exists hH hM hF₁ hF₂ hc₁ hc₂
  refine ⟨C, hC, hrepr, fun C' hC' hrepr' => ?_⟩
  exact sklar_unique hC' hC hF₁ hF₂ hc₁ hc₂ fun x y => by rw [← hrepr' x y, ← hrepr x y]

end

end Sklar
