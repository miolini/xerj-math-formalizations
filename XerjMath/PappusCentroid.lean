module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pappus's centroid theorems

This file proves both of Pappus's centroid theorems (`Q845088` in the Xerj Math observatory /
Mathlib 1000+ list):

* `PappusCentroid.revSolid`: the solid of revolution in `EuclideanSpace ℝ (Fin 3)` obtained by
  revolving a subset `D ⊆ ℝ × ℝ` of the right half-plane around the `z`-axis.
* `PappusCentroid.volume_revSolid`: cylindrical-coordinate volume formula
  `volume (revSolid D) = ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in D, ENNReal.ofReal p.1`.
* `PappusCentroid.volume_real_revSolid_eq_integral`:
  `volume.real (revSolid D) = ∫ p in D, 2 * Real.pi * p.1`.
* `PappusCentroid.pappus_second_theorem`: **Pappus's second centroid theorem** (volume of
  revolution equals `2 * π * r_cm * volume.real D`, where `r_cm` is the centroid's distance to
  the axis of revolution).
* `PappusCentroid.pappus_first_theorem`: **Pappus's first centroid theorem** (surface area of
  revolution of a curve `γ : ℝ → ℝ × ℝ` on `[a, b]` equals `2 * π * r_cm * L`, where `L` is the
  arc length and `r_cm` is the curve centroid's distance to the axis of revolution).
-/

open MeasureTheory Set

namespace PappusCentroid

/-- The solid of revolution in `(ℝ × ℝ) × ℝ` obtained by revolving `D ⊆ ℝ × ℝ` around the
third axis. -/
private def revSolidProd (D : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {x : (ℝ × ℝ) × ℝ | (Real.sqrt (x.1.1 ^ 2 + x.1.2 ^ 2), x.2) ∈ D}

/-- The solid of revolution in `ℝ × (ℝ × ℝ)` with the axis coordinate first. -/
private def revSolidSwap (D : Set (ℝ × ℝ)) : Set (ℝ × (ℝ × ℝ)) :=
  {x : ℝ × (ℝ × ℝ) | (Real.sqrt (x.2.1 ^ 2 + x.2.2 ^ 2), x.1) ∈ D}

private lemma measurableSet_revSolidProd {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    MeasurableSet (revSolidProd D) := by
  have hmeas : Measurable (fun x : (ℝ × ℝ) × ℝ => (Real.sqrt (x.1.1 ^ 2 + x.1.2 ^ 2), x.2)) :=
    ((measurable_fst.comp measurable_fst).pow_const 2 |>.add
      ((measurable_snd.comp measurable_fst).pow_const 2) |>.sqrt).prodMk measurable_snd
  exact hmeas hD

/-- Cylindrical coordinate volume formula in `(ℝ × ℝ) × ℝ`. -/
private lemma volume_revSolidProd {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hD_nonneg : ∀ p ∈ D, 0 ≤ p.1) :
    volume (revSolidProd D) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in D, ENNReal.ofReal p.1 := by
  have hS : MeasurableSet (revSolidProd D) := measurableSet_revSolidProd hD
  rw [← lintegral_indicator_one hS]
  have hmeas_ind : Measurable ((revSolidProd D).indicator (1 : (ℝ × ℝ) × ℝ → ENNReal)) :=
    measurable_const.indicator hS
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_ind.aemeasurable]
  have hslice : ∀ z : ℝ,
      (∫⁻ xy : ℝ × ℝ, (revSolidProd D).indicator (1 : (ℝ × ℝ) × ℝ → ENNReal) (xy, z)) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r : ℝ, D.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (r, z) := by
    intro z
    rw [← lintegral_comp_polarCoord_symm]
    -- On `polarCoord.target = Ioi 0 ×ˢ Ioo (-π) π`, `polarCoord.symm (r, θ) = (r cos θ, r sin θ)`
    -- has Euclidean radius `r`.
    have hcongr : EqOn
        (fun p : ℝ × ℝ =>
          ENNReal.ofReal p.1 •
            (revSolidProd D).indicator (1 : (ℝ × ℝ) × ℝ → ENNReal) (polarCoord.symm p, z))
        (fun p : ℝ × ℝ =>
          D.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) (p.1, z))
        polarCoord.target := by
      intro p hp
      have hr : 0 < p.1 := hp.1
      have hrad : Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = p.1 := by
        simp only [polarCoord_symm_apply]
        have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
          have := Real.cos_sq_add_sin_sq p.2
          calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
              = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
            _ = p.1 ^ 2 * 1 := by rw [this]
            _ = p.1 ^ 2 := mul_one _
        rw [hcs, Real.sqrt_sq hr.le]
      have hmem : (polarCoord.symm p, z) ∈ revSolidProd D ↔ (p.1, z) ∈ D := by
        change (Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2), z) ∈ D ↔ _
        rw [hrad]
      dsimp only
      by_cases h : (p.1, z) ∈ D
      · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h, Pi.one_apply, smul_eq_mul,
          mul_one]
      · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h, smul_zero]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
      polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas_f : Measurable (fun p : ℝ × ℝ =>
        D.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) (p.1, z)) := by
      have h1 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1) :=
        ENNReal.measurable_ofReal.comp measurable_fst
      exact (h1.indicator hD).comp (measurable_fst.prodMk measurable_const)
    rw [lintegral_prod _ hmeas_f.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    rw [lintegral_mul_const _ (by
      have h1 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1) :=
        ENNReal.measurable_ofReal.comp measurable_fst
      exact (h1.indicator hD).comp (measurable_id.prodMk measurable_const)), mul_comm]
    congr 1
    -- Extend the `r`-integral from `Ioi 0` to all of `ℝ`: integrand vanishes for `r ≤ 0`.
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · simp [hr]
    · simp only [Set.mem_Ioi, hr, not_false_eq_true, Set.indicator_of_notMem]
      by_cases hrz : (r, z) ∈ D
      · have hr0 : r = 0 := le_antisymm (not_lt.mp hr) (hD_nonneg (r, z) hrz)
        subst hr0
        simp [hrz]
      · simp [hrz]
  simp_rw [hslice]
  rw [lintegral_const_mul _ (by
    have h1 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1) :=
      ENNReal.measurable_ofReal.comp measurable_fst
    exact (h1.indicator hD).lintegral_prod_left')]
  congr 1
  have h1 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1) :=
    ENNReal.measurable_ofReal.comp measurable_fst
  rw [← lintegral_prod_symm _ (h1.indicator hD).aemeasurable, ← Measure.volume_eq_prod,
    lintegral_indicator hD]

end PappusCentroid

public section

namespace PappusCentroid

/-- The solid of revolution in `EuclideanSpace ℝ (Fin 3)` obtained by revolving a subset
`D ⊆ ℝ × ℝ` around the third coordinate axis (`z`-axis). -/
def revSolid (D : Set (ℝ × ℝ)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) ∈ D}

/-- **Pappus's second centroid theorem** (measure / cylindrical-coordinate form): for any
measurable set `D ⊆ ℝ × ℝ` in the right half-plane (`∀ p ∈ D, 0 ≤ p.1`), the 3D Lebesgue volume
of its solid of revolution `revSolid D ⊆ EuclideanSpace ℝ (Fin 3)` equals
`ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in D, ENNReal.ofReal p.1`. -/
theorem volume_revSolid {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hD_nonneg : ∀ p ∈ D, 0 ≤ p.1) :
    volume (revSolid D) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in D, ENNReal.ofReal p.1 := by
  -- Transport volume from `EuclideanSpace ℝ (Fin 3)` to `(ℝ × ℝ) × ℝ` via measure-preserving maps.
  let e1 : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let e3 : ℝ × (Fin 2 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))
  let e4 : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ := MeasurableEquiv.prodComm
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ := e1.trans (e2.trans (e3.trans e4))
  have hmp1 : MeasurePreserving e1 volume volume :=
    MeasurePreserving.symm e1.symm (PiLp.volume_preserving_toLp (Fin 3))
  have hmp2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hmp3 : MeasurePreserving e3 volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  have hmp4 : MeasurePreserving e4 volume volume := Measure.measurePreserving_swap
  have hmp : MeasurePreserving e volume volume := hmp4.comp (hmp3.comp (hmp2.comp hmp1))
  have hpre : e ⁻¹' revSolidProd D = revSolid D := by
    ext x
    rfl
  rw [← hpre, hmp.measure_preimage (measurableSet_revSolidProd hD).nullMeasurableSet]
  exact volume_revSolidProd hD hD_nonneg

/-- **Pappus's second centroid theorem** (real volume = Bochner integral form): for any measurable
set `D ⊆ ℝ × ℝ` in the right half-plane with integrable `r`-coordinate,
`volume.real (revSolid D) = ∫ p in D, 2 * Real.pi * p.1`. -/
theorem volume_real_revSolid_eq_integral {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hD_nonneg : ∀ p ∈ D, 0 ≤ p.1)
    (hint : IntegrableOn (fun p : ℝ × ℝ => p.1) D volume) :
    volume.real (revSolid D) = ∫ p in D, 2 * Real.pi * p.1 := by
  have hvol := volume_revSolid hD hD_nonneg
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict D] fun p : ℝ × ℝ => p.1 :=
    (ae_restrict_iff' hD).mpr (Filter.Eventually.of_forall hD_nonneg)
  have hlint : ∫⁻ p in D, ENNReal.ofReal p.1 = ENNReal.ofReal (∫ p in D, p.1) :=
    (ofReal_integral_eq_lintegral_ofReal hint hnonneg_ae).symm
  rw [hlint, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hvol
  have hint_nonneg : 0 ≤ ∫ p in D, p.1 := integral_nonneg_of_ae hnonneg_ae
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity), integral_const_mul]

/-- **Pappus's second centroid theorem**: for a measurable set `D ⊆ ℝ × ℝ` in the right half-plane
with finite positive area (`0 < volume D`, `volume D ≠ ⊤`) and integrable `r`-coordinate, the 3D
Lebesgue volume of its solid of revolution equals `2 * π * r_cm * volume.real D`, where
`r_cm = (volume.real D)⁻¹ * ∫ p in D, p.1` is the distance from the centroid of `D` to the axis of
revolution. -/
theorem pappus_second_theorem {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hD_nonneg : ∀ p ∈ D, 0 ≤ p.1)
    (hD_pos : 0 < volume D) (hD_fin : volume D ≠ ⊤)
    (hint : IntegrableOn (fun p : ℝ × ℝ => p.1) D volume) :
    let r_cm := (volume.real D)⁻¹ * ∫ p in D, p.1
    volume.real (revSolid D) = 2 * Real.pi * r_cm * volume.real D := by
  intro r_cm
  rw [volume_real_revSolid_eq_integral hD hD_nonneg hint, integral_const_mul]
  have harea_pos : 0 < volume.real D := ENNReal.toReal_pos hD_pos.ne' hD_fin
  have harea_ne : volume.real D ≠ 0 := harea_pos.ne'
  dsimp only [r_cm]
  field_simp [harea_ne]

/-- **Pappus's first centroid theorem** (surface area of revolution): for a curve
`γ : ℝ → ℝ × ℝ` on `[a, b]` with nonzero arc length `L = ∫ t in a..b, ‖deriv γ t‖`, the surface
area of revolution `∫ t in a..b, 2 * Real.pi * (γ t).1 * ‖deriv γ t‖` equals `2 * π * r_cm * L`,
where `r_cm = L⁻¹ * ∫ t in a..b, (γ t).1 * ‖deriv γ t‖` is the centroid's distance to the axis of
revolution. -/
theorem pappus_first_theorem {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hL : ∫ t in a..b, ‖deriv γ t‖ ≠ 0) :
    let L := ∫ t in a..b, ‖deriv γ t‖
    let r_cm := L⁻¹ * ∫ t in a..b, (γ t).1 * ‖deriv γ t‖
    ∫ t in a..b, 2 * Real.pi * (γ t).1 * ‖deriv γ t‖ = 2 * Real.pi * r_cm * L := by
  intro L r_cm
  have hpull : ∫ t in a..b, 2 * Real.pi * (γ t).1 * ‖deriv γ t‖ =
      (2 * Real.pi) * ∫ t in a..b, (γ t).1 * ‖deriv γ t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    ring
  rw [hpull]
  dsimp only [r_cm, L]
  field_simp [hL]

end PappusCentroid

end
