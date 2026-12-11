module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lehmann–Scheffé theorem

This file proves the Lehmann–Scheffé theorem (`Q1129636` in the Xerj Math observatory /
Mathlib 1000+ list) on uniformly minimum-variance unbiased estimators (UMVUEs):

* `LehmannScheffe.IsComplete`: completeness of a statistic `T : Ω → S` for a family of probability
  measures `P : Θ → Measure Ω`.
* `LehmannScheffe.IsSufficient`: sufficiency of `T : Ω → S` for `P : Θ → Measure Ω` (conditional
  expectation of every integrable estimator given `comap T ‹_›` has a version `g ∘ T`
  independent of `θ`).
* `LehmannScheffe.uniqueness`: any two unbiased estimators of `τ : Θ → ℝ` that are measurable
  functions of a complete statistic `T` agree almost surely under every `P θ`.
* `LehmannScheffe.variance_decomposition`: Rao–Blackwell / Pythagorean MSE decomposition for an
  `L²` estimator `δ` and its conditional expectation `g ∘ T`.
* `LehmannScheffe.lehmann_scheffe_umvue`: **Lehmann–Scheffé theorem** — if `T` is complete and
  sufficient, then any `L²` unbiased estimator `g ∘ T` of `τ` has minimum mean squared error
  (variance) among all `L²` unbiased estimators `δ` of `τ`, simultaneously for all `θ : Θ`.
* `LehmannScheffe.lehmann_scheffe_eq_iff`: equality of variances holds for all `θ` if and only if
  `δ =ᵐ[P θ] g ∘ T` for all `θ`.
-/

open MeasureTheory

public section

namespace LehmannScheffe

/-- A statistic `T : Ω → S` is **complete** for a family of measures `P : Θ → Measure Ω` if every
measurable function `h : S → ℝ` whose composition `h ∘ T` is integrable with zero expectation
under every `P θ` vanishes almost surely under every `P θ`. -/
def IsComplete {Ω S Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Θ → Measure Ω) (T : Ω → S) : Prop :=
  ∀ h : S → ℝ, Measurable h →
    (∀ θ, Integrable (h ∘ T) (P θ)) →
    (∀ θ, ∫ ω, h (T ω) ∂(P θ) = 0) →
    ∀ θ, h ∘ T =ᵐ[P θ] 0

/-- A statistic `T : Ω → S` is **sufficient** for a family of measures `P : Θ → Measure Ω` if for
every estimator `δ : Ω → ℝ` integrable under all `P θ`, there exists a measurable `g : S → ℝ`
(independent of `θ`) such that `P θ[δ | MeasurableSpace.comap T ‹_›] =ᵐ[P θ] g ∘ T` for all `θ`. -/
def IsSufficient {Ω S Θ : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    (P : Θ → Measure Ω) (T : Ω → S) : Prop :=
  ∀ δ : Ω → ℝ, (∀ θ, Integrable δ (P θ)) →
    ∃ g : S → ℝ, Measurable g ∧ ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T

/-- **Uniqueness part of Lehmann–Scheffé**: any two unbiased estimators of `τ : Θ → ℝ` that are
measurable functions of a complete statistic `T` agree almost surely under every `P θ`. -/
theorem uniqueness {Ω S Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Θ → Measure Ω} {T : Ω → S} (hcomp : IsComplete P T)
    {τ : Θ → ℝ} {g₁ g₂ : S → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hint₁ : ∀ θ, Integrable (g₁ ∘ T) (P θ)) (hint₂ : ∀ θ, Integrable (g₂ ∘ T) (P θ))
    (hunb₁ : ∀ θ, ∫ ω, g₁ (T ω) ∂(P θ) = τ θ) (hunb₂ : ∀ θ, ∫ ω, g₂ (T ω) ∂(P θ) = τ θ) :
    ∀ θ, g₁ ∘ T =ᵐ[P θ] g₂ ∘ T := by
  have hzero : ∀ θ, (g₁ - g₂) ∘ T =ᵐ[P θ] 0 := by
    refine hcomp (g₁ - g₂) (hg₁.sub hg₂) (fun θ => (hint₁ θ).sub (hint₂ θ)) (fun θ => ?_)
    have hsub : (fun ω => (g₁ - g₂) (T ω)) = fun ω => g₁ (T ω) - g₂ (T ω) := rfl
    rw [hsub, integral_sub (f := fun ω => g₁ (T ω)) (g := fun ω => g₂ (T ω))
      (hint₁ θ) (hint₂ θ), hunb₁ θ, hunb₂ θ, sub_self]
  intro θ
  filter_upwards [hzero θ] with ω hω
  exact sub_eq_zero.mp hω

/-- **Pythagorean / Rao–Blackwell MSE decomposition**: if `g ∘ T =ᵐ[μ] μ[δ | comap T ‹_›]` with
both `δ` and `g ∘ T` in `L²(μ)` on a probability space, then for any constant `c : ℝ`,
`∫ (δ - c)^2 = ∫ (g ∘ T - c)^2 + ∫ (δ - g ∘ T)^2`. -/
theorem variance_decomposition {Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → S} (hT : Measurable T)
    {δ : Ω → ℝ} {g : S → ℝ} (hg : Measurable g)
    (hδ2 : MemLp δ 2 μ) (hg2 : MemLp (g ∘ T) 2 μ)
    (hce : μ[δ | MeasurableSpace.comap T mS] =ᵐ[μ] g ∘ T) (c : ℝ) :
    ∫ ω, (δ ω - c) ^ 2 ∂μ =
      (∫ ω, (g (T ω) - c) ^ 2 ∂μ) + ∫ ω, (δ ω - g (T ω)) ^ 2 ∂μ := by
  let mT : MeasurableSpace Ω := MeasurableSpace.comap T mS
  have hmT : mT ≤ m₀ := hT.comap_le
  have hδ1 : Integrable δ μ := hδ2.integrable one_le_two
  have hc2 : MemLp (fun _ : Ω => c) 2 μ := memLp_const c
  have hg_sub2 : MemLp (fun ω => g (T ω) - c) 2 μ := hg2.sub hc2
  have hδ_sub2 : MemLp (fun ω => δ ω - g (T ω)) 2 μ := hδ2.sub hg2
  -- Integrability of the three quadratic / bilinear terms.
  have hsq1 : Integrable (fun ω => (g (T ω) - c) ^ 2) μ := by
    have h := hg_sub2.integrable_mul hg_sub2
    simpa only [Pi.mul_def, sq] using h
  have hsq2 : Integrable (fun ω => (δ ω - g (T ω)) ^ 2) μ := by
    have h := hδ_sub2.integrable_mul hδ_sub2
    simpa only [Pi.mul_def, sq] using h
  have hsq12 : Integrable (fun ω => (g (T ω) - c) ^ 2 + (δ ω - g (T ω)) ^ 2) μ := hsq1.add hsq2
  have hmul_δ : Integrable (fun ω => (g (T ω) - c) * δ ω) μ := hg_sub2.integrable_mul hδ2
  have hmul_g : Integrable (fun ω => (g (T ω) - c) * g (T ω)) μ := hg_sub2.integrable_mul hg2
  have hcross_int : Integrable (fun ω => 2 * ((g (T ω) - c) * (δ ω - g (T ω)))) μ := by
    have : (fun ω => 2 * ((g (T ω) - c) * (δ ω - g (T ω)))) =
        fun ω => 2 * ((g (T ω) - c) * δ ω - (g (T ω) - c) * g (T ω)) := by
      ext ω; ring
    rw [this]
    exact (hmul_δ.sub hmul_g).const_mul 2
  -- Cross term vanishes by the pull-out property of conditional expectation.
  have hmeas_mT : StronglyMeasurable[mT] (fun ω => g (T ω) - c) := by
    have hgT : Measurable[mT] (g ∘ T) := hg.comp (comap_measurable T)
    exact (hgT.sub measurable_const).stronglyMeasurable
  have hpull : μ[(fun ω => (g (T ω) - c) * δ ω) | mT] =ᵐ[μ]
      fun ω => (g (T ω) - c) * g (T ω) := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hmeas_mT hmul_δ hδ1
    filter_upwards [h1, hce] with ω hω1 hω2
    simp only [Pi.mul_def, Function.comp_apply] at hω1 hω2 ⊢
    rw [hω1, hω2]
  have hint_eq : ∫ ω, (g (T ω) - c) * δ ω ∂μ = ∫ ω, (g (T ω) - c) * g (T ω) ∂μ := by
    calc ∫ ω, (g (T ω) - c) * δ ω ∂μ
        = ∫ ω, μ[(fun ω => (g (T ω) - c) * δ ω) | mT] ω ∂μ := (integral_condExp hmT).symm
      _ = ∫ ω, (g (T ω) - c) * g (T ω) ∂μ := integral_congr_ae hpull
  have hcross0 : ∫ ω, 2 * ((g (T ω) - c) * (δ ω - g (T ω))) ∂μ = 0 := by
    have hrew : (fun ω => 2 * ((g (T ω) - c) * (δ ω - g (T ω)))) =
        fun ω => 2 * ((g (T ω) - c) * δ ω - (g (T ω) - c) * g (T ω)) := by
      ext ω; ring
    rw [hrew, integral_const_mul, integral_sub hmul_δ hmul_g, hint_eq, sub_self, mul_zero]
  have hexpand : (fun ω => (δ ω - c) ^ 2) =
      fun ω => ((g (T ω) - c) ^ 2 + (δ ω - g (T ω)) ^ 2) +
        2 * ((g (T ω) - c) * (δ ω - g (T ω))) := by
    ext ω; ring
  rw [hexpand, integral_add hsq12 hcross_int, integral_add hsq1 hsq2, hcross0, add_zero]

/-- **Lehmann–Scheffé theorem (UMVUE optimality)**: if `T : Ω → S` is a complete sufficient
statistic for a family of probability measures `P : Θ → Measure Ω`, and `g ∘ T` is an `L²`
unbiased estimator of `τ : Θ → ℝ`, then `g ∘ T` has minimum variance (mean squared error) among
all `L²` unbiased estimators `δ` of `τ`, simultaneously for every `θ : Θ`. -/
theorem lehmann_scheffe_umvue {Ω S Θ : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    (hcomp : IsComplete P T) (hsuff : IsSufficient P T)
    {τ : Θ → ℝ} {g : S → ℝ} (hg : Measurable g)
    (hg2 : ∀ θ, MemLp (g ∘ T) 2 (P θ))
    (hgunb : ∀ θ, ∫ ω, g (T ω) ∂(P θ) = τ θ)
    {δ : Ω → ℝ} (hδ2 : ∀ θ, MemLp δ 2 (P θ))
    (hδunb : ∀ θ, ∫ ω, δ ω ∂(P θ) = τ θ) :
    ∀ θ, ∫ ω, (g (T ω) - τ θ) ^ 2 ∂(P θ) ≤ ∫ ω, (δ ω - τ θ) ^ 2 ∂(P θ) := by
  have hδ1 : ∀ θ, Integrable δ (P θ) := fun θ => (hδ2 θ).integrable one_le_two
  have hg1 : ∀ θ, Integrable (g ∘ T) (P θ) := fun θ => (hg2 θ).integrable one_le_two
  obtain ⟨g', hg', hce'⟩ := hsuff δ hδ1
  have hg'1 : ∀ θ, Integrable (g' ∘ T) (P θ) := fun θ =>
    integrable_condExp.congr (hce' θ)
  have hg'unb : ∀ θ, ∫ ω, g' (T ω) ∂(P θ) = τ θ := by
    intro θ
    calc ∫ ω, g' (T ω) ∂(P θ)
        = ∫ ω, (P θ)[δ | MeasurableSpace.comap T mS] ω ∂(P θ) := (integral_congr_ae (hce' θ)).symm
      _ = ∫ ω, δ ω ∂(P θ) := integral_condExp hT.comap_le
      _ = τ θ := hδunb θ
  have hg_eq : ∀ θ, g' ∘ T =ᵐ[P θ] g ∘ T :=
    uniqueness hcomp hg' hg hg'1 hg1 hg'unb hgunb
  intro θ
  have hce : (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T :=
    (hce' θ).trans (hg_eq θ)
  rw [variance_decomposition hT hg (hδ2 θ) (hg2 θ) hce (τ θ)]
  have hnn : 0 ≤ ∫ ω, (δ ω - g (T ω)) ^ 2 ∂(P θ) :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

/-- **Lehmann–Scheffé theorem (equality / uniqueness of UMVUE)**: under the hypotheses of
`lehmann_scheffe_umvue`, an `L²` unbiased estimator `δ` attains the same variance as `g ∘ T`
for all `θ : Θ` if and only if `δ =ᵐ[P θ] g ∘ T` for all `θ : Θ`. -/
theorem lehmann_scheffe_eq_iff {Ω S Θ : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    (hcomp : IsComplete P T) (hsuff : IsSufficient P T)
    {τ : Θ → ℝ} {g : S → ℝ} (hg : Measurable g)
    (hg2 : ∀ θ, MemLp (g ∘ T) 2 (P θ))
    (hgunb : ∀ θ, ∫ ω, g (T ω) ∂(P θ) = τ θ)
    {δ : Ω → ℝ} (hδ2 : ∀ θ, MemLp δ 2 (P θ))
    (hδunb : ∀ θ, ∫ ω, δ ω ∂(P θ) = τ θ) :
    (∀ θ, ∫ ω, (g (T ω) - τ θ) ^ 2 ∂(P θ) = ∫ ω, (δ ω - τ θ) ^ 2 ∂(P θ)) ↔
      ∀ θ, δ =ᵐ[P θ] g ∘ T := by
  have hδ1 : ∀ θ, Integrable δ (P θ) := fun θ => (hδ2 θ).integrable one_le_two
  have hg1 : ∀ θ, Integrable (g ∘ T) (P θ) := fun θ => (hg2 θ).integrable one_le_two
  obtain ⟨g', hg', hce'⟩ := hsuff δ hδ1
  have hg'1 : ∀ θ, Integrable (g' ∘ T) (P θ) := fun θ =>
    integrable_condExp.congr (hce' θ)
  have hg'unb : ∀ θ, ∫ ω, g' (T ω) ∂(P θ) = τ θ := by
    intro θ
    calc ∫ ω, g' (T ω) ∂(P θ)
        = ∫ ω, (P θ)[δ | MeasurableSpace.comap T mS] ω ∂(P θ) := (integral_congr_ae (hce' θ)).symm
      _ = ∫ ω, δ ω ∂(P θ) := integral_condExp hT.comap_le
      _ = τ θ := hδunb θ
  have hg_eq : ∀ θ, g' ∘ T =ᵐ[P θ] g ∘ T :=
    uniqueness hcomp hg' hg hg'1 hg1 hg'unb hgunb
  constructor
  · intro heq θ
    have hce : (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T :=
      (hce' θ).trans (hg_eq θ)
    have hdecomp := variance_decomposition hT hg (hδ2 θ) (hg2 θ) hce (τ θ)
    have hdiff0 : ∫ ω, (δ ω - g (T ω)) ^ 2 ∂(P θ) = 0 := by linarith [heq θ]
    have hsq_int : Integrable (fun ω => (δ ω - g (T ω)) ^ 2) (P θ) := by
      have hsub := (hδ2 θ).sub (hg2 θ)
      have h := hsub.integrable_mul hsub
      simpa only [Pi.mul_def, Pi.sub_apply, Function.comp_apply, sq] using h
    have hae0 : (fun ω => (δ ω - g (T ω)) ^ 2) =ᵐ[P θ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
        hsq_int).mp hdiff0
    filter_upwards [hae0] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  · intro hae θ
    refine integral_congr_ae ?_
    filter_upwards [hae θ] with ω hω
    simp [hω]

end LehmannScheffe

end
