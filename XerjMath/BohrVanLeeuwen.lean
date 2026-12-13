module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic

/-!
# Bohr-van Leeuwen Theorem

This file formalizes the **Bohr-van Leeuwen theorem** (Q890875) in classical statistical
mechanics: the classical canonical partition function of a charged particle system in a
magnetic vector potential `A(q)` is independent of `A`, and hence the Helmholtz free energy
is independent of the magnetic field `B` and the equilibrium magnetization vanishes identically.

## Main results

- `BohrVanLeeuwen.partitionFunction`: classical canonical partition function
  `Z = ∫ q, (∫ p, exp(-β * (‖p - e • A q‖^2 / (2 * m) + V q)) ∂μP) ∂μQ` for any
  translation-invariant momentum measure `μP` (`μP.IsAddRightInvariant`).
- `BohrVanLeeuwen.helmholtzFreeEnergy`: `F(B) = -(1 / β) * log Z(B)`.
- `BohrVanLeeuwen.partitionFunction_eq_zeroField`: `Z(A) = Z(0)` by translation invariance
  of `μP` in momentum space.
- `BohrVanLeeuwen.helmholtzFreeEnergy_independent`: `F(B₁) = F(B₂)` for all `B₁, B₂ : ℝ`.
- `BohrVanLeeuwen.bohr_van_leeuwen`: `HasDerivAt F 0 B` and `-deriv F B = 0` for all `B : ℝ`.
- `BohrVanLeeuwen.bohr_van_leeuwen_lebesgue`: specialization to `P = Fin d → ℝ` with
  Lebesgue measure `volume` and Euclidean kinetic energy `∑ i, (p i - e * A q i) ^ 2 / (2 * m)`.
-/

namespace BohrVanLeeuwen

open MeasureTheory

public section

/-- Classical canonical partition function on configuration space `(Q, μQ)` and momentum
space `(P, μP)`:
`Z = ∫ q, (∫ p, exp(-β * (‖p - e • A q‖^2 / (2 * m) + V q)) ∂μP) ∂μQ`. -/
noncomputable def partitionFunction {Q P : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (μQ : Measure Q) (μP : Measure P) (β m e : ℝ) (V : Q → ℝ) (A : Q → P) : ℝ :=
  ∫ q, (∫ p : P, Real.exp (-β * (‖p - e • A q‖ ^ 2 / (2 * m) + V q)) ∂μP) ∂μQ

/-- Classical Helmholtz free energy `F(B) = -(1 / β) * log Z(B)` for a magnetic-field-dependent
vector potential `A : ℝ → Q → P`. -/
noncomputable def helmholtzFreeEnergy {Q P : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (μQ : Measure Q) (μP : Measure P) (β m e : ℝ) (V : Q → ℝ) (A : ℝ → Q → P) (B : ℝ) : ℝ :=
  -(1 / β) * Real.log (partitionFunction μQ μP β m e V (A B))

end

/-- **Momentum-shift invariance**: for any right-translation-invariant momentum measure `μP`
and any shift vector, the momentum-space Boltzmann integral is independent of the shift. -/
public theorem momentum_integral_eq_zeroField {P : Type*} [MeasurableSpace P]
    [NormedAddCommGroup P] [MeasurableAdd P] (μP : Measure P) [μP.IsAddRightInvariant]
    (β m v₀ : ℝ) (shift : P) :
    (∫ p : P, Real.exp (-β * (‖p - shift‖ ^ 2 / (2 * m) + v₀)) ∂μP) =
      ∫ p : P, Real.exp (-β * (‖p‖ ^ 2 / (2 * m) + v₀)) ∂μP := by
  exact integral_sub_right_eq_self
    (fun p : P => Real.exp (-β * (‖p‖ ^ 2 / (2 * m) + v₀))) shift

/-- **Partition function independence**: for any translation-invariant momentum measure `μP`,
the classical canonical partition function with vector potential `A` equals the zero-field
partition function (`A = 0`). -/
public theorem partitionFunction_eq_zeroField {Q P : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableAdd P]
    (μQ : Measure Q) (μP : Measure P) [μP.IsAddRightInvariant]
    (β m e : ℝ) (V : Q → ℝ) (A : Q → P) :
    partitionFunction μQ μP β m e V A =
      partitionFunction μQ μP β m 0 V (fun _ => 0) := by
  unfold partitionFunction
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simpa using momentum_integral_eq_zeroField μP β m (V q) (e • A q)

/-- **Helmholtz free energy independence**: `F(B₁) = F(B₂)` for any magnetic fields
`B₁, B₂ : ℝ` and any family of vector potentials `A : ℝ → Q → P`. -/
public theorem helmholtzFreeEnergy_independent {Q P : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableAdd P]
    (μQ : Measure Q) (μP : Measure P) [μP.IsAddRightInvariant]
    (β m e : ℝ) (V : Q → ℝ) (A : ℝ → Q → P) (B₁ B₂ : ℝ) :
    helmholtzFreeEnergy μQ μP β m e V A B₁ = helmholtzFreeEnergy μQ μP β m e V A B₂ := by
  unfold helmholtzFreeEnergy
  rw [partitionFunction_eq_zeroField μQ μP β m e V (A B₁),
    partitionFunction_eq_zeroField μQ μP β m e V (A B₂)]

/-- **Bohr-van Leeuwen theorem**: the Helmholtz free energy `F(B)` has zero derivative with
respect to `B`, so the classical equilibrium magnetization `M = -∂F/∂B` vanishes identically. -/
public theorem bohr_van_leeuwen {Q P : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableAdd P]
    (μQ : Measure Q) (μP : Measure P) [μP.IsAddRightInvariant]
    (β m e : ℝ) (V : Q → ℝ) (A : ℝ → Q → P) (B : ℝ) :
    HasDerivAt (helmholtzFreeEnergy μQ μP β m e V A) 0 B ∧
      -deriv (helmholtzFreeEnergy μQ μP β m e V A) B = 0 := by
  have hconst : helmholtzFreeEnergy μQ μP β m e V A =
      fun _ => helmholtzFreeEnergy μQ μP β m e V A 0 := by
    ext B'
    exact helmholtzFreeEnergy_independent μQ μP β m e V A B' 0
  have hderiv : HasDerivAt (helmholtzFreeEnergy μQ μP β m e V A) 0 B := by
    rw [hconst]
    exact hasDerivAt_const B (helmholtzFreeEnergy μQ μP β m e V A 0)
  exact ⟨hderiv, by rw [hderiv.deriv, neg_zero]⟩

/-- **Bohr-van Leeuwen theorem on `ℝ^d` with Lebesgue measure**: for Euclidean momentum space
`Fin d → ℝ` with Lebesgue measure `volume` and kinetic energy `∑ i, (p i - e * A B q i)^2 / (2 * m)`,
the canonical partition function and Helmholtz free energy are independent of `B`, and
`-deriv F B = 0`. -/
public theorem bohr_van_leeuwen_lebesgue {Q : Type*} [MeasurableSpace Q] (μQ : Measure Q)
    (d : ℕ) (β m e : ℝ) (V : Q → ℝ) (A : ℝ → Q → (Fin d → ℝ)) (B : ℝ) :
    let Z : ℝ → ℝ := fun B' =>
      ∫ q, (∫ p : Fin d → ℝ,
        Real.exp (-β * ((∑ i : Fin d, (p i - e * A B' q i) ^ 2) / (2 * m) + V q))) ∂μQ
    let F : ℝ → ℝ := fun B' => -(1 / β) * Real.log (Z B')
    (∀ B₁ B₂, Z B₁ = Z B₂) ∧ HasDerivAt F 0 B ∧ -deriv F B = 0 := by
  intro Z F
  have hZ : ∀ B', Z B' =
      ∫ q, (∫ p : Fin d → ℝ,
        Real.exp (-β * ((∑ i : Fin d, p i ^ 2) / (2 * m) + V q))) ∂μQ := by
    intro B'
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    have hshift := integral_sub_right_eq_self
      (fun p : Fin d → ℝ => Real.exp (-β * ((∑ i : Fin d, p i ^ 2) / (2 * m) + V q)))
      (e • A B' q) (μ := volume)
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hshift
  have hZ_indep : ∀ B₁ B₂, Z B₁ = Z B₂ := fun B₁ B₂ => by rw [hZ B₁, hZ B₂]
  have hF_const : F = fun _ => F 0 := by
    ext B'
    simp only [F, hZ_indep B' 0]
  have hderiv : HasDerivAt F 0 B := by
    rw [hF_const]
    exact hasDerivAt_const B (F 0)
  exact ⟨hZ_indep, hderiv, by rw [hderiv.deriv, neg_zero]⟩

end BohrVanLeeuwen
