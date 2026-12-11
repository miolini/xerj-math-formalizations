module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Map

/-!
# Cramér–Wold Theorem (Cramér–Wold Device)

This file proves the Cramér–Wold theorem (`Q966837` in the Xerj Math observatory / Mathlib 1000+
list): a finite Borel measure on a real Hilbert space (in particular `EuclideanSpace ℝ (Fin d)`
or `Fin d → ℝ`) — or more generally a separable real Banach space — is uniquely determined by its
one-dimensional linear projections.

## Main results

* `CramerWold.measure_eq_iff_map_inner`: for finite Borel measures `μ, ν` on a separable real
  Hilbert space `E`, `μ = ν ↔ ∀ t : E, μ.map (fun x => inner ℝ t x) = ν.map (fun x => inner ℝ t x)`.
* `CramerWold.measure_eq_iff_map_strongDual`: Banach-space version via `StrongDual ℝ E`.
* `CramerWold.cramer_wold_euclidean`: specialization to `EuclideanSpace ℝ (Fin d)`.
* `CramerWold.cramer_wold_fin`: coordinate `dotProduct` form on `Fin d → ℝ`.
* `CramerWold.map_eq_iff_map_inner`: random-vector form for measurable `X, Y : Ω → E`.
* `CramerWold.map_eq_iff_map_dotProduct`: random-vector `dotProduct` form for `X, Y : Ω → Fin d → ℝ`.
-/

open MeasureTheory

public section

namespace CramerWold

/-- **Cramér–Wold theorem (separable Hilbert space form)**: two finite Borel measures on a
complete second-countable real inner product space `E` are equal iff all their 1D projections
`x ↦ ⟪t, x⟫` have the same pushforward measure. -/
theorem measure_eq_iff_map_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ = ν ↔ ∀ t : E, μ.map (fun x => inner ℝ t x) = ν.map (fun x => inner ℝ t x) := by
  refine ⟨fun h t => by rw [h], fun h => ?_⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hmeas : Measurable (fun x : E => inner ℝ t x) :=
    (continuous_const.inner continuous_id).measurable
  have hcf : ∀ (ρ : Measure E),
      charFun ρ t = charFun (ρ.map (fun x => inner ℝ t x)) 1 := fun ρ => by
    rw [charFun_apply, charFun_apply]
    have hcont : Continuous (fun y : ℝ => Complex.exp ((inner ℝ y (1 : ℝ) : ℝ) * Complex.I)) := by
      fun_prop
    rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
    congr 1
    ext x
    simp [real_inner_comm]
  rw [hcf μ, hcf ν, h t]

/-- **Cramér–Wold theorem (separable Banach space form)**: two finite Borel measures on a
complete second-countable real Banach space `E` are equal iff all their continuous linear
functional pushforwards `μ.map L` (`L : StrongDual ℝ E`) coincide. -/
theorem measure_eq_iff_map_strongDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ = ν ↔ ∀ L : StrongDual ℝ E, μ.map L = ν.map L := by
  refine ⟨fun h L => by rw [h], fun h => ?_⟩
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hcf : ∀ (ρ : Measure E), charFunDual ρ L = charFun (ρ.map L) 1 := fun ρ => by
    rw [charFunDual_apply, charFun_apply]
    have hcont : Continuous (fun y : ℝ => Complex.exp ((inner ℝ y (1 : ℝ) : ℝ) * Complex.I)) := by
      fun_prop
    rw [integral_map L.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
    congr 1
    ext x
    simp
  rw [hcf μ, hcf ν, h L]

/-- **Cramér–Wold theorem (`EuclideanSpace ℝ (Fin d)` form)**. -/
theorem cramer_wold_euclidean {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ = ν ↔ ∀ t : EuclideanSpace ℝ (Fin d),
      μ.map (fun x => inner ℝ t x) = ν.map (fun x => inner ℝ t x) :=
  measure_eq_iff_map_inner

/-- **Cramér–Wold theorem (`Fin d → ℝ` `dotProduct` form)**. -/
theorem cramer_wold_fin {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ = ν ↔ ∀ t : Fin d → ℝ,
      μ.map (fun x => dotProduct t x) = ν.map (fun x => dotProduct t x) := by
  refine ⟨fun h t => by rw [h], fun h => ?_⟩
  rw [measure_eq_iff_map_strongDual]
  intro L
  let t : Fin d → ℝ := fun i => L (Pi.single i 1)
  have hL : (L : (Fin d → ℝ) → ℝ) = fun x => dotProduct t x := by
    ext x
    have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, t]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hL]
  exact h t

/-- **Cramér–Wold theorem (random-vector form)**: two measurable random vectors `X, Y : Ω → E`
on a finite measure space `(Ω, μ)` have the same distribution iff `⟪t, X⟫` and `⟪t, Y⟫` have the
same distribution for every `t : E`. -/
theorem map_eq_iff_map_inner {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → E}
    (hX : Measurable X) (hY : Measurable Y) :
    μ.map X = μ.map Y ↔
      ∀ t : E, μ.map (fun ω => inner ℝ t (X ω)) = μ.map (fun ω => inner ℝ t (Y ω)) := by
  have _ : IsFiniteMeasure (μ.map X) := Measure.isFiniteMeasure_map μ X
  have _ : IsFiniteMeasure (μ.map Y) := Measure.isFiniteMeasure_map μ Y
  rw [measure_eq_iff_map_inner]
  refine forall_congr' fun t => ?_
  have hmeas : Measurable (fun x : E => inner ℝ t x) :=
    (continuous_const.inner continuous_id).measurable
  rw [Measure.map_map hmeas hX, Measure.map_map hmeas hY]
  rfl

/-- **Cramér–Wold theorem (random-vector `dotProduct` form on `Fin d → ℝ`)**. -/
theorem map_eq_iff_map_dotProduct {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → Fin d → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    μ.map X = μ.map Y ↔
      ∀ t : Fin d → ℝ,
        μ.map (fun ω => dotProduct t (X ω)) = μ.map (fun ω => dotProduct t (Y ω)) := by
  have _ : IsFiniteMeasure (μ.map X) := Measure.isFiniteMeasure_map μ X
  have _ : IsFiniteMeasure (μ.map Y) := Measure.isFiniteMeasure_map μ Y
  rw [cramer_wold_fin]
  refine forall_congr' fun t => ?_
  have hmeas : Measurable (fun x : Fin d → ℝ => dotProduct t x) := by
    have hcont : Continuous (fun x : Fin d → ℝ => ∑ i : Fin d, t i * x i) := by fun_prop
    exact hcont.measurable
  rw [Measure.map_map hmeas hX, Measure.map_map hmeas hY]
  rfl

end CramerWold

end
