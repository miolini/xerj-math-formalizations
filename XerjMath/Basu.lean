module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Basu's theorem

This file proves **Basu's theorem** (`Q791258` in the Xerj Math observatory):
in a statistical model `(Ω, m₀, {P_θ}_{θ ∈ Θ})`, any boundedly complete sufficient statistic `T`
is independent of every ancillary statistic `V` under every distribution `P_θ`.

* `Basu.basu_theorem_comap`: σ-algebra formulation where sufficiency and bounded completeness are
  expressed for `MeasurableSpace.comap T mS`-measurable functions `Ω → ℝ`.
* `Basu.basu_theorem`: factorized statistic formulation where sufficiency and bounded completeness
  are expressed for measurable functions `S → ℝ` composed with `T`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Basu

section Private

private lemma condExp_indicator_one_mem_Icc
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, 0 ≤ (μ[A.indicator (fun _ => (1 : ℝ)) | m]) ω ∧
      (μ[A.indicator (fun _ => (1 : ℝ)) | m]) ω ≤ 1 := by
  have hintA : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have h0 : 0 ≤ᵐ[μ] μ[A.indicator (fun _ => (1 : ℝ)) | m] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have h1 : μ[A.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    have hle : A.indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
      Filter.Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ A <;> simp [hω]
    have hmono := condExp_mono (m := m) hintA (integrable_const (1 : ℝ)) hle
    have hconst : μ[fun _ : Ω => (1 : ℝ) | m] = fun _ => (1 : ℝ) := condExp_const hm 1
    rwa [hconst] at hmono
  exact h0.and h1

private lemma measure_eq_mul_of_condExp_ae_const
    {Ω S U : Type*} {m₀ : MeasurableSpace Ω} {mS : MeasurableSpace S} {mU : MeasurableSpace U}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → S} (hT : Measurable T)
    {V : Ω → U} (hV : Measurable V)
    (hcond : ∀ B : Set U, MeasurableSet B →
      μ[(V ⁻¹' B).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[μ]
        fun _ => μ.real (V ⁻¹' B)) :
    IndepFun T V μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro E B hE hB
  have hTE_mT : MeasurableSet[MeasurableSpace.comap T mS] (T ⁻¹' E) := ⟨E, hE, rfl⟩
  have hTE : MeasurableSet (T ⁻¹' E) := hT hE
  have hVB : MeasurableSet (V ⁻¹' B) := hV hB
  have hintVB : Integrable ((V ⁻¹' B).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hVB
  have hreal_eq : μ.real (T ⁻¹' E ∩ V ⁻¹' B) = μ.real (T ⁻¹' E) * μ.real (V ⁻¹' B) := by
    calc
      μ.real (T ⁻¹' E ∩ V ⁻¹' B)
        = ∫ ω in T ⁻¹' E, (V ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
          rw [setIntegral_indicator hVB, setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ ω in T ⁻¹' E, (μ[(V ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
            MeasurableSpace.comap T mS]) ω ∂μ :=
          (setIntegral_condExp hT.comap_le hintVB hTE_mT).symm
      _ = ∫ _ω in T ⁻¹' E, μ.real (V ⁻¹' B) ∂μ :=
          setIntegral_congr_ae hTE ((hcond B hB).mono fun ω hω _ => hω)
      _ = μ.real (T ⁻¹' E) * μ.real (V ⁻¹' B) := by
          rw [setIntegral_const, smul_eq_mul]
  have hfin1 : μ (T ⁻¹' E ∩ V ⁻¹' B) ≠ ⊤ := measure_ne_top μ _
  have hfin2 : μ (T ⁻¹' E) * μ (V ⁻¹' B) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2, ENNReal.toReal_mul]
  exact hreal_eq

end Private

public section

/-- **Basu's theorem** (σ-algebra formulation): in a family of probability measures `P : Θ → Measure Ω`,
if a measurable statistic `T : Ω → S` is boundedly complete and sufficient, and `V : Ω → U` is an
ancillary statistic, then `T` and `V` are independent under `P θ` for every `θ : Θ`. -/
theorem basu_theorem_comap
    {Ω S U Θ : Type*} {m₀ : MeasurableSpace Ω} {mS : MeasurableSpace S} {mU : MeasurableSpace U}
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    {V : Ω → U} (hV : Measurable V)
    (hcomp : ∀ g : Ω → ℝ, Measurable[MeasurableSpace.comap T mS] g →
      (∃ C : ℝ, ∀ ω, |g ω| ≤ C) →
      (∀ θ, ∫ ω, g ω ∂(P θ) = 0) →
      ∀ θ, g =ᵐ[P θ] 0)
    (hsuff : ∀ A : Set Ω, MeasurableSet A →
      ∃ h : Ω → ℝ, Measurable[MeasurableSpace.comap T mS] h ∧
        ∀ θ, (P θ)[A.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[P θ] h)
    (hanc : ∀ B : Set U, MeasurableSet B → ∀ θ₁ θ₂ : Θ, P θ₁ (V ⁻¹' B) = P θ₂ (V ⁻¹' B))
    (θ₀ : Θ) :
    IndepFun T V (P θ₀) := by
  refine measure_eq_mul_of_condExp_ae_const (P θ₀) hT hV fun B hB => ?_
  have hVB : MeasurableSet (V ⁻¹' B) := hV hB
  obtain ⟨h, hh_meas, hh_eq⟩ := hsuff (V ⁻¹' B) hVB
  let h' : Ω → ℝ := fun ω => max 0 (min 1 (h ω))
  have hh'_meas : Measurable[MeasurableSpace.comap T mS] h' :=
    (measurable_const : Measurable[MeasurableSpace.comap T mS] (fun _ : Ω => (0 : ℝ))).max
      ((measurable_const : Measurable[MeasurableSpace.comap T mS] (fun _ : Ω => (1 : ℝ))).min
        hh_meas)
  have hh'_eq : ∀ θ,
      (P θ)[(V ⁻¹' B).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[P θ] h' := by
    intro θ
    filter_upwards [hh_eq θ, condExp_indicator_one_mem_Icc hT.comap_le (P θ) hVB] with ω hω hIcc
    rw [hω] at hIcc
    dsimp [h']
    rw [hω, min_eq_right hIcc.2, max_eq_right hIcc.1]
  set p : ℝ := (P θ₀).real (V ⁻¹' B)
  have hp_const : ∀ θ, (P θ).real (V ⁻¹' B) = p := fun θ => by
    dsimp [p, Measure.real]
    rw [hanc B hB θ θ₀]
  let g : Ω → ℝ := fun ω => h' ω - p
  have hg_meas : Measurable[MeasurableSpace.comap T mS] g :=
    hh'_meas.sub (measurable_const : Measurable[MeasurableSpace.comap T mS] (fun _ : Ω => p))
  have hg_bdd : ∃ C : ℝ, ∀ ω, |g ω| ≤ C := by
    refine ⟨1 + |p|, fun ω => ?_⟩
    have hh'_nn : 0 ≤ h' ω := le_max_left 0 _
    have hh'_le : h' ω ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    have h1 : |h' ω| ≤ 1 := by rw [abs_of_nonneg hh'_nn]; exact hh'_le
    exact (abs_sub (h' ω) p).trans (by linarith)
  have hg_int : ∀ θ, ∫ ω, g ω ∂(P θ) = 0 := by
    intro θ
    have hint_ind : Integrable ((V ⁻¹' B).indicator (fun _ => (1 : ℝ))) (P θ) :=
      (integrable_const (1 : ℝ)).indicator hVB
    have hint_h' : Integrable h' (P θ) :=
      integrable_condExp.congr (hh'_eq θ)
    have h1 : ∫ ω, h' ω ∂(P θ) = p := by
      calc
        ∫ ω, h' ω ∂(P θ)
          = ∫ ω, ((P θ)[(V ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
              MeasurableSpace.comap T mS]) ω ∂(P θ) :=
            (integral_congr_ae (hh'_eq θ)).symm
        _ = ∫ ω, (V ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂(P θ) :=
            integral_condExp hT.comap_le
        _ = (P θ).real (V ⁻¹' B) := by
            rw [integral_indicator hVB, setIntegral_const, smul_eq_mul, mul_one]
        _ = p := hp_const θ
    calc
      ∫ ω, g ω ∂(P θ) = (∫ ω, h' ω ∂(P θ)) - ∫ _ω, p ∂(P θ) :=
        integral_sub hint_h' (integrable_const p)
      _ = p - p := by rw [h1, integral_const, probReal_univ, one_smul]
      _ = 0 := sub_self p
  have hg0 : g =ᵐ[P θ₀] 0 := hcomp g hg_meas hg_bdd hg_int θ₀
  filter_upwards [hh'_eq θ₀, hg0] with ω hω1 hω2
  have hsub : h' ω - p = 0 := hω2
  rw [hω1]
  linarith

/-- **Basu's theorem** (factorized statistic formulation): in a family of probability measures
`P : Θ → Measure Ω`, if a measurable statistic `T : Ω → S` is boundedly complete (for bounded
measurable `g : S → ℝ`) and sufficient (conditional expectations of indicators factor as
`h ∘ T` for a measurable `h : S → ℝ` independent of `θ`), and `V : Ω → U` is ancillary, then
`T` and `V` are independent under `P θ` for every `θ : Θ`. -/
theorem basu_theorem
    {Ω S U Θ : Type*} {m₀ : MeasurableSpace Ω} {mS : MeasurableSpace S} {mU : MeasurableSpace U}
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    {V : Ω → U} (hV : Measurable V)
    (hcomp : ∀ g : S → ℝ, Measurable g →
      (∃ C : ℝ, ∀ s, |g s| ≤ C) →
      (∀ θ, ∫ ω, g (T ω) ∂(P θ) = 0) →
      ∀ θ, g ∘ T =ᵐ[P θ] 0)
    (hsuff : ∀ A : Set Ω, MeasurableSet A →
      ∃ h : S → ℝ, Measurable h ∧
        ∀ θ, (P θ)[A.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[P θ] h ∘ T)
    (hanc : ∀ B : Set U, MeasurableSet B → ∀ θ₁ θ₂ : Θ, P θ₁ (V ⁻¹' B) = P θ₂ (V ⁻¹' B))
    (θ₀ : Θ) :
    IndepFun T V (P θ₀) := by
  refine measure_eq_mul_of_condExp_ae_const (P θ₀) hT hV fun B hB => ?_
  have hVB : MeasurableSet (V ⁻¹' B) := hV hB
  obtain ⟨h, hh_meas, hh_eq⟩ := hsuff (V ⁻¹' B) hVB
  let h' : S → ℝ := fun s => max 0 (min 1 (h s))
  have hh'_meas : Measurable h' :=
    measurable_const.max (measurable_const.min hh_meas)
  have hh'_eq : ∀ θ,
      (P θ)[(V ⁻¹' B).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[P θ]
        h' ∘ T := by
    intro θ
    filter_upwards [hh_eq θ, condExp_indicator_one_mem_Icc hT.comap_le (P θ) hVB] with ω hω hIcc
    rw [hω] at hIcc ⊢
    simp only [Function.comp_apply] at hIcc ⊢
    dsimp [h']
    rw [min_eq_right hIcc.2, max_eq_right hIcc.1]
  set p : ℝ := (P θ₀).real (V ⁻¹' B)
  have hp_const : ∀ θ, (P θ).real (V ⁻¹' B) = p := fun θ => by
    dsimp [p, Measure.real]
    rw [hanc B hB θ θ₀]
  let g : S → ℝ := fun s => h' s - p
  have hg_meas : Measurable g := hh'_meas.sub measurable_const
  have hg_bdd : ∃ C : ℝ, ∀ s, |g s| ≤ C := by
    refine ⟨1 + |p|, fun s => ?_⟩
    have hh'_nn : 0 ≤ h' s := le_max_left 0 _
    have hh'_le : h' s ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    have h1 : |h' s| ≤ 1 := by rw [abs_of_nonneg hh'_nn]; exact hh'_le
    exact (abs_sub (h' s) p).trans (by linarith)
  have hg_int : ∀ θ, ∫ ω, g (T ω) ∂(P θ) = 0 := by
    intro θ
    have hint_h' : Integrable (h' ∘ T) (P θ) :=
      integrable_condExp.congr (hh'_eq θ)
    have h1 : ∫ ω, h' (T ω) ∂(P θ) = p := by
      calc
        ∫ ω, h' (T ω) ∂(P θ)
          = ∫ ω, ((P θ)[(V ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
              MeasurableSpace.comap T mS]) ω ∂(P θ) :=
            (integral_congr_ae (hh'_eq θ)).symm
        _ = ∫ ω, (V ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂(P θ) :=
            integral_condExp hT.comap_le
        _ = (P θ).real (V ⁻¹' B) := by
            rw [integral_indicator hVB, setIntegral_const, smul_eq_mul, mul_one]
        _ = p := hp_const θ
    calc
      ∫ ω, g (T ω) ∂(P θ) = (∫ ω, h' (T ω) ∂(P θ)) - ∫ _ω, p ∂(P θ) :=
        integral_sub hint_h' (integrable_const p)
      _ = p - p := by rw [h1, integral_const, probReal_univ, one_smul]
      _ = 0 := sub_self p
  have hg0 : g ∘ T =ᵐ[P θ₀] 0 := hcomp g hg_meas hg_bdd hg_int θ₀
  filter_upwards [hh'_eq θ₀, hg0] with ω hω1 hω2
  have hsub : h' (T ω) - p = 0 := hω2
  rw [hω1, Function.comp_apply]
  linarith

end

end Basu
