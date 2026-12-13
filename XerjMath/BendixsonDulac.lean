module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Bendixson-Dulac Theorem

This file formalizes the **Bendixson-Dulac theorem** (`Q737892`) for planar dynamical
systems `γ'(t) = (P(γ(t)), Q(γ(t)))` on `ℝ × ℝ`:

1. **Zero boundary flux along a periodic orbit (`periodicOrbit_flux_eq_zero`)**:
   Along any solution `γ : ℝ → ℝ × ℝ` of `(γ₁', γ₂') = (P ∘ γ, Q ∘ γ)`, the weighted
   normal flux `g(γ(t)) * (P(γ(t)) * γ₂'(t) - Q(γ(t)) * γ₁'(t))` vanishes identically,
   so its integral over `[0, T]` is `0`.
2. **2D Box Divergence / Green's Theorem (`divergence_box`)**:
   For `C¹` vector fields `(P, Q)` on `[a, b] × [c, d]`, the double integral of
   `∂_x P + ∂_y Q` equals the outward boundary flux integral.
3. **Bendixson-Dulac Theorem (`bendixson_dulac_pos`, `bendixson_dulac_neg`,
   `bendixson_dulac`)**:
   If a `C¹` Dulac function `g` satisfies `div(g P, g Q) > 0` (or `< 0`) everywhere on a
   domain `D`, then no periodic orbit `γ` can bound a region `Ω ⊆ D` (`0 < volume Ω < ∞`)
   satisfying Green's divergence identity on `Ω`.
4. **Bendixson's Criterion (`bendixson_criterion`)**:
   The `g = 1` specialization for `∂_x P + ∂_y Q > 0` (or `< 0`).
-/

@[expose] public section

namespace BendixsonDulac

open MeasureTheory

/-- A planar trajectory `γ : ℝ → ℝ × ℝ` is a **periodic orbit** of period `T > 0` for the
planar vector field `(P, Q)` if `γ'(t) = (P(γ(t)), Q(γ(t)))` for all `t` and `γ(T) = γ(0)`. -/
def IsPeriodicOrbit (P Q : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧
  (∀ t : ℝ, HasDerivAt (fun s => (γ s).1) (P (γ t)) t) ∧
  (∀ t : ℝ, HasDerivAt (fun s => (γ s).2) (Q (γ t)) t) ∧
  γ T = γ 0

/-- Along any periodic orbit of `(P, Q)`, the weighted normal flux
`g(γ t) * (P(γ t) * γ₂'(t) - Q(γ t) * γ₁'(t))` vanishes identically, so its integral over
`0..T` is `0`. -/
theorem periodicOrbit_flux_eq_zero {P Q g : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (_hγ : IsPeriodicOrbit P Q γ T) :
    (∫ t in (0 : ℝ)..T, g (γ t) * (P (γ t) * Q (γ t) - Q (γ t) * P (γ t))) = 0 := by
  have hzero : ∀ t : ℝ, g (γ t) * (P (γ t) * Q (γ t) - Q (γ t) * P (γ t)) = 0 := fun t => by
    ring
  simp_rw [hzero]
  exact intervalIntegral.integral_zero

/-- A measurable set `Ω ⊆ ℝ × ℝ` with a bounding curve `γ : ℝ → ℝ × ℝ` (`0 ≤ t ≤ T`)
satisfies **Green's divergence identity** for `(F₁, F₂)` with divergence `divF` if
`∫ p in Ω, divF p = ∫ t in 0..T, F₁(γ t) * γ₂'(t) - F₂(γ t) * γ₁'(t)`. -/
def SatisfiesGreensTheorem (Ω : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (T : ℝ)
    (F₁ F₂ divF : ℝ × ℝ → ℝ) (γ₁' γ₂' : ℝ → ℝ) : Prop :=
  (∫ p in Ω, divF p) = ∫ t in (0 : ℝ)..T, (F₁ (γ t) * γ₂' t - F₂ (γ t) * γ₁' t)

/-- **2D Box Divergence Theorem (Fubini + FTC)**:
For `a ≤ b`, `c ≤ d`, and functions `F₁, F₂ : ℝ × ℝ → ℝ` with continuous partial
derivatives `dF₁dx` and `dF₂dy` on `[a, b] × [c, d]`, the integral of `dF₁dx + dF₂dy`
over `Icc a b ×ˢ Icc c d` equals the outward boundary flux. -/
theorem divergence_box {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (F₁ F₂ dF₁dx dF₂dy : ℝ × ℝ → ℝ)
    (hcont1 : ContinuousOn dF₁dx (Set.Icc a b ×ˢ Set.Icc c d))
    (hcont2 : ContinuousOn dF₂dy (Set.Icc a b ×ˢ Set.Icc c d))
    (hd1 : ∀ y ∈ Set.Icc c d, ∀ x ∈ Set.Icc a b, HasDerivAt (fun x' => F₁ (x', y)) (dF₁dx (x, y)) x)
    (hd2 : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun y' => F₂ (x, y')) (dF₂dy (x, y)) y) :
    (∫ p in (Set.Icc a b ×ˢ Set.Icc c d), (dF₁dx p + dF₂dy p)) =
      (∫ y in c..d, (F₁ (b, y) - F₁ (a, y))) + (∫ x in a..b, (F₂ (x, d) - F₂ (x, c))) := by
  have hint1 : IntegrableOn dF₁dx (Set.Icc a b ×ˢ Set.Icc c d) :=
    hcont1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint2 : IntegrableOn dF₂dy (Set.Icc a b ×ˢ Set.Icc c d) :=
    hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_add hint1 hint2]
  have hpart1 : (∫ p in (Set.Icc a b ×ˢ Set.Icc c d), dF₁dx p) =
      ∫ y in c..d, (F₁ (b, y) - F₁ (a, y)) := by
    change (∫ p in (Set.Icc a b ×ˢ Set.Icc c d), dF₁dx p ∂(volume.prod volume)) = _
    rw [← setIntegral_prod_swap (s := Set.Icc a b) (t := Set.Icc c d) (f := dF₁dx),
      setIntegral_prod]
    · have hinner : ∀ y ∈ Set.Icc c d,
          (∫ x in Set.Icc a b, dF₁dx (x, y)) = F₁ (b, y) - F₁ (a, y) := by
        intro y hy
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
        have hint_x : IntervalIntegrable (fun x => dF₁dx (x, y)) volume a b := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hab]
          exact hcont1.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x hx => ⟨hx, hy⟩)
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
          rw [Set.uIcc_of_le hab] at hx
          exact hd1 y hy x hx) hint_x
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hcd] at hy
      exact hinner y hy
    · exact (hcont1.comp continuous_swap.continuousOn
        (fun p (hp : p ∈ Set.Icc c d ×ˢ Set.Icc a b) => ⟨hp.2, hp.1⟩)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  have hpart2 : (∫ p in (Set.Icc a b ×ˢ Set.Icc c d), dF₂dy p) =
      ∫ x in a..b, (F₂ (x, d) - F₂ (x, c)) := by
    change (∫ p in (Set.Icc a b ×ˢ Set.Icc c d), dF₂dy p ∂(volume.prod volume)) = _
    rw [setIntegral_prod _ hint2]
    have hinner : ∀ x ∈ Set.Icc a b,
        (∫ y in Set.Icc c d, dF₂dy (x, y)) = F₂ (x, d) - F₂ (x, c) := by
      intro x hx
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
      have hint_y : IntervalIntegrable (fun y => dF₂dy (x, y)) volume c d := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hcd]
        exact hcont2.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨hx, hy⟩)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => by
        rw [Set.uIcc_of_le hcd] at hy
        exact hd2 x hx y hy) hint_y
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    exact hinner x hx
  rw [hpart1, hpart2]

/-- Helper: if `f : ℝ × ℝ → ℝ` is integrable and strictly positive on a measurable set `Ω`
with `0 < volume Ω < ∞`, then `0 < ∫ p in Ω, f p`. -/
private lemma setIntegral_pos_of_pos_on {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) {f : ℝ × ℝ → ℝ}
    (hf_int : IntegrableOn f Ω) (hf_pos : ∀ p ∈ Ω, 0 < f p) :
    0 < ∫ p in Ω, f p := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hΩ_meas fun p hp => (hf_pos p hp).le) hf_int]
  have hsub : Ω ⊆ Function.support f ∩ Ω := fun p hp => ⟨ne_of_gt (hf_pos p hp), hp⟩
  exact lt_of_lt_of_le hΩ_pos (measure_mono hsub)

/-- **Bendixson-Dulac Theorem (Positive Divergence Case)** (`Q737892`):
Suppose `Ω ⊆ D` is a measurable set of positive measure (`0 < volume Ω`) on which `div(g P, g Q)`
is integrable and strictly positive (`∀ p ∈ D, 0 < divgF p`). Then no periodic orbit `γ` of
`(P, Q)` can bound `Ω` (i.e., satisfy Green's divergence identity on `Ω`). -/
theorem bendixson_dulac_pos {D Ω : Set (ℝ × ℝ)} (hΩ_sub : Ω ⊆ D)
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω)
    (P Q g divgF : ℝ × ℝ → ℝ)
    (hdiv_int : IntegrableOn divgF Ω)
    (hdiv_pos : ∀ p ∈ D, 0 < divgF p)
    (γ : ℝ → ℝ × ℝ) (T : ℝ) (hγ : IsPeriodicOrbit P Q γ T)
    (hgreen : SatisfiesGreensTheorem Ω γ T
      (fun p => g p * P p) (fun p => g p * Q p) divgF
      (fun t => P (γ t)) (fun t => Q (γ t))) :
    False := by
  have hint_pos : 0 < ∫ p in Ω, divgF p :=
    setIntegral_pos_of_pos_on hΩ_meas hΩ_pos hdiv_int (fun p hp => hdiv_pos p (hΩ_sub hp))
  have hflux_zero : (∫ t in (0 : ℝ)..T,
      (g (γ t) * P (γ t) * Q (γ t) - g (γ t) * Q (γ t) * P (γ t))) = 0 := by
    have h1 : ∀ t : ℝ, g (γ t) * P (γ t) * Q (γ t) - g (γ t) * Q (γ t) * P (γ t) =
        g (γ t) * (P (γ t) * Q (γ t) - Q (γ t) * P (γ t)) := fun t => by ring
    simp_rw [h1]
    exact periodicOrbit_flux_eq_zero hγ
  rw [hgreen, hflux_zero] at hint_pos
  exact lt_irrefl 0 hint_pos

/-- **Bendixson-Dulac Theorem (Negative Divergence Case)**:
Suppose `Ω ⊆ D` is a measurable set of positive measure on which `div(g P, g Q)` is
integrable and strictly negative (`∀ p ∈ D, divgF p < 0`). Then no periodic orbit `γ` of
`(P, Q)` can bound `Ω`. -/
theorem bendixson_dulac_neg {D Ω : Set (ℝ × ℝ)} (hΩ_sub : Ω ⊆ D)
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω)
    (P Q g divgF : ℝ × ℝ → ℝ)
    (hdiv_int : IntegrableOn divgF Ω)
    (hdiv_neg : ∀ p ∈ D, divgF p < 0)
    (γ : ℝ → ℝ × ℝ) (T : ℝ) (hγ : IsPeriodicOrbit P Q γ T)
    (hgreen : SatisfiesGreensTheorem Ω γ T
      (fun p => g p * P p) (fun p => g p * Q p) divgF
      (fun t => P (γ t)) (fun t => Q (γ t))) :
    False := by
  have hgreen_neg : SatisfiesGreensTheorem Ω γ T
      (fun p => (-g p) * P p) (fun p => (-g p) * Q p) (fun p => -divgF p)
      (fun t => P (γ t)) (fun t => Q (γ t)) := by
    unfold SatisfiesGreensTheorem at hgreen ⊢
    rw [integral_neg, hgreen, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  exact bendixson_dulac_pos hΩ_sub hΩ_meas hΩ_pos P Q (fun p => -g p) (fun p => -divgF p)
    hdiv_int.neg (fun p hp => neg_pos.mpr (hdiv_neg p hp)) γ T hγ hgreen_neg

/-- **Bendixson-Dulac Theorem (Combined)**:
If `div(g P, g Q)` has constant strict sign (`> 0` everywhere on `D` or `< 0` everywhere on `D`),
then no periodic orbit `γ` of `(P, Q)` can bound a measurable region `Ω ⊆ D` of positive
measure satisfying Green's divergence identity. -/
theorem bendixson_dulac {D Ω : Set (ℝ × ℝ)} (hΩ_sub : Ω ⊆ D)
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω)
    (P Q g divgF : ℝ × ℝ → ℝ)
    (hdiv_int : IntegrableOn divgF Ω)
    (hdiv_sign : (∀ p ∈ D, 0 < divgF p) ∨ (∀ p ∈ D, divgF p < 0))
    (γ : ℝ → ℝ × ℝ) (T : ℝ) (hγ : IsPeriodicOrbit P Q γ T)
    (hgreen : SatisfiesGreensTheorem Ω γ T
      (fun p => g p * P p) (fun p => g p * Q p) divgF
      (fun t => P (γ t)) (fun t => Q (γ t))) :
    False := by
  rcases hdiv_sign with hpos | hneg
  · exact bendixson_dulac_pos hΩ_sub hΩ_meas hΩ_pos P Q g divgF hdiv_int hpos γ T hγ hgreen
  · exact bendixson_dulac_neg hΩ_sub hΩ_meas hΩ_pos P Q g divgF hdiv_int hneg γ T hγ hgreen

/-- **Bendixson's Criterion** (`g = 1` specialization of Bendixson-Dulac):
If `∂_x P + ∂_y Q` has constant strict sign on `D`, then no periodic orbit `γ` of `(P, Q)`
can bound a measurable region `Ω ⊆ D` of positive measure satisfying Green's identity. -/
theorem bendixson_criterion {D Ω : Set (ℝ × ℝ)} (hΩ_sub : Ω ⊆ D)
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω)
    (P Q divF : ℝ × ℝ → ℝ)
    (hdiv_int : IntegrableOn divF Ω)
    (hdiv_sign : (∀ p ∈ D, 0 < divF p) ∨ (∀ p ∈ D, divF p < 0))
    (γ : ℝ → ℝ × ℝ) (T : ℝ) (hγ : IsPeriodicOrbit P Q γ T)
    (hgreen : SatisfiesGreensTheorem Ω γ T P Q divF (fun t => P (γ t)) (fun t => Q (γ t))) :
    False := by
  have hgreen' : SatisfiesGreensTheorem Ω γ T
      (fun p => (1 : ℝ) * P p) (fun p => (1 : ℝ) * Q p) divF
      (fun t => P (γ t)) (fun t => Q (γ t)) := by
    simpa only [one_mul] using hgreen
  exact bendixson_dulac hΩ_sub hΩ_meas hΩ_pos P Q (fun _ => 1) divF hdiv_int hdiv_sign
    γ T hγ hgreen'

end BendixsonDulac

end
