module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clapeyron's Theorem (Linear Elasticity)

This file formalizes Clapeyron's theorem (`Q5125859`) in linear elasticity and continuum
mechanics, together with the principle of minimum total potential energy, Betti's reciprocity
theorem, and the discrete Hooke's law spring-network specialization.

## Main definitions and results

* `Clapeyron.IsSymmetric`: symmetry `∀ u v, ⟪C u, v⟫ = ⟪u, C v⟫` of a linear stiffness
  operator `C : E →ₗ[ℝ] E`.
* `Clapeyron.IsPosSemidef` / `Clapeyron.IsPosDef`: positive-semidefiniteness and
  positive-definiteness of `C`.
* `Clapeyron.strainEnergy`: stored elastic strain energy `U(u) = (1 / 2) * ⟪C u, u⟫`.
* `Clapeyron.potentialEnergy`: total potential energy `Π(v) = U(v) - ⟪f, v⟫`.
* `Clapeyron.clapeyron_theorem`: at static equilibrium `C u = f`, `U(u) = (1 / 2) * ⟪f, u⟫`.
* `Clapeyron.clapeyron_work_integral`: quasi-static loading work `∫ t in 0..1, ⟪C (t • u), u⟫ = U(u)`.
* `Clapeyron.potentialEnergy_diff`: `Π(v) - Π(u) = U(v - u)` when `C u = f` and `C` is symmetric.
* `Clapeyron.potentialEnergy_min`: minimum total potential energy principle.
* `Clapeyron.betti_reciprocity`: Betti's reciprocity theorem `⟪f₁, u₂⟫ = ⟪f₂, u₁⟫`.
* `Clapeyron.clapeyron_euclidean`: specialization to `EuclideanSpace ℝ (Fin n)`.
* `Clapeyron.clapeyron_spring_network`: discrete Hooke's law spring-network specialization.
-/

@[expose] public section

namespace Clapeyron

open scoped RealInnerProductSpace

section AbstractInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear operator `C : E →ₗ[ℝ] E` is symmetric with respect to the real inner product. -/
def IsSymmetric (C : E →ₗ[ℝ] E) : Prop :=
  ∀ u v : E, ⟪C u, v⟫ = ⟪u, C v⟫

/-- A linear operator `C : E →ₗ[ℝ] E` is positive-semidefinite. -/
def IsPosSemidef (C : E →ₗ[ℝ] E) : Prop :=
  ∀ u : E, 0 ≤ ⟪C u, u⟫

/-- A linear operator `C : E →ₗ[ℝ] E` is positive-definite. -/
def IsPosDef (C : E →ₗ[ℝ] E) : Prop :=
  ∀ u : E, u ≠ 0 → 0 < ⟪C u, u⟫

lemma IsPosDef.isPosSemidef {C : E →ₗ[ℝ] E} (hC : IsPosDef C) : IsPosSemidef C := by
  intro u
  by_cases hu : u = 0
  · subst hu; simp
  · exact (hC u hu).le

/-- Stored elastic strain energy `U(u) = (1 / 2) * ⟪C u, u⟫`. -/
noncomputable def strainEnergy (C : E →ₗ[ℝ] E) (u : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪C u, u⟫

/-- Total potential energy `Π(v) = U(v) - ⟪f, v⟫`. -/
noncomputable def potentialEnergy (C : E →ₗ[ℝ] E) (f v : E) : ℝ :=
  strainEnergy C v - ⟪f, v⟫

/-- **Clapeyron's Theorem** (`Q5125859`):
At static equilibrium `C u = f`, the stored elastic strain energy equals half the work done
by the external forces acting through the equilibrium displacement:
`strainEnergy C u = (1 / 2) * ⟪f, u⟫`. -/
theorem clapeyron_theorem (C : E →ₗ[ℝ] E) {u f : E} (heq : C u = f) :
    strainEnergy C u = (1 / 2 : ℝ) * ⟪f, u⟫ := by
  rw [strainEnergy, heq]

/-- **Quasi-static work integral**:
Along the linear loading path `t ↦ t • u` for `t ∈ [0, 1]`, the work done by the elastic
restoring force equals the stored strain energy:
`∫ t in (0 : ℝ)..1, ⟪C (t • u), u⟫ = strainEnergy C u`. -/
theorem clapeyron_work_integral (C : E →ₗ[ℝ] E) (u : E) :
    (∫ t in (0 : ℝ)..1, ⟪C (t • u), u⟫) = strainEnergy C u := by
  have hlin : ∀ t : ℝ, ⟪C (t • u), u⟫ = t * ⟪C u, u⟫ := fun t => by
    rw [map_smul, real_inner_smul_left]
  simp_rw [hlin, intervalIntegral.integral_mul_const, integral_id]
  rw [strainEnergy]
  ring

/-- Combined Clapeyron identity at equilibrium `C u = f`:
the quasi-static work integral equals `strainEnergy C u` equals `(1 / 2) * ⟪f, u⟫`. -/
theorem clapeyron_work_eq_half_external (C : E →ₗ[ℝ] E) {u f : E} (heq : C u = f) :
    (∫ t in (0 : ℝ)..1, ⟪C (t • u), u⟫) = (1 / 2 : ℝ) * ⟪f, u⟫ := by
  rw [clapeyron_work_integral, clapeyron_theorem C heq]

/-- Exact quadratic expansion of total potential energy around an equilibrium `C u = f`
for a symmetric stiffness operator `C`: `Π(v) - Π(u) = U(v - u)`. -/
theorem potentialEnergy_diff {C : E →ₗ[ℝ] E} (hSym : IsSymmetric C) {u f : E}
    (heq : C u = f) (v : E) :
    potentialEnergy C f v - potentialEnergy C f u = strainEnergy C (v - u) := by
  have hdiff : ⟪C (v - u), v - u⟫ = ⟪C v, v⟫ - 2 * ⟪C u, v⟫ + ⟪C u, u⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have hvu : ⟪C v, u⟫ = ⟪C u, v⟫ := by
      rw [hSym v u, real_inner_comm]
    linarith
  have hfu : ⟪f, u⟫ = ⟪C u, u⟫ := by rw [heq]
  have hfv : ⟪f, v⟫ = ⟪C u, v⟫ := by rw [heq]
  unfold potentialEnergy strainEnergy
  linarith

/-- **Minimum Total Potential Energy**:
If `C` is symmetric and positive-semidefinite and `C u = f`, then `u` minimizes the total
potential energy `potentialEnergy C f` over all `v : E`. -/
theorem potentialEnergy_min {C : E →ₗ[ℝ] E} (hSym : IsSymmetric C) (hPos : IsPosSemidef C)
    {u f : E} (heq : C u = f) (v : E) :
    potentialEnergy C f u ≤ potentialEnergy C f v := by
  have h1 : 0 ≤ strainEnergy C (v - u) := mul_nonneg (by norm_num) (hPos (v - u))
  linarith [potentialEnergy_diff hSym heq v]

/-- **Strict Minimum Total Potential Energy**:
If `C` is symmetric and positive-definite and `C u = f`, then `u` is the strict global
minimizer of `potentialEnergy C f`. -/
theorem potentialEnergy_strict_min {C : E →ₗ[ℝ] E} (hSym : IsSymmetric C) (hPos : IsPosDef C)
    {u f : E} (heq : C u = f) {v : E} (hne : v ≠ u) :
    potentialEnergy C f u < potentialEnergy C f v := by
  have hsub : v - u ≠ 0 := sub_ne_zero.mpr hne
  have h1 : 0 < strainEnergy C (v - u) := mul_pos (by norm_num) (hPos (v - u) hsub)
  linarith [potentialEnergy_diff hSym heq v]

/-- **Betti's Reciprocity Theorem**:
For a symmetric stiffness operator `C`, if `C u₁ = f₁` and `C u₂ = f₂`, then
`⟪f₁, u₂⟫ = ⟪f₂, u₁⟫`. -/
theorem betti_reciprocity {C : E →ₗ[ℝ] E} (hSym : IsSymmetric C) {u₁ u₂ f₁ f₂ : E}
    (heq₁ : C u₁ = f₁) (heq₂ : C u₂ = f₂) :
    ⟪f₁, u₂⟫ = ⟪f₂, u₁⟫ := by
  rw [← heq₁, ← heq₂, hSym u₁ u₂, real_inner_comm]

end AbstractInnerProduct

section Euclidean

/-- Specialization of Clapeyron's theorem to `EuclideanSpace ℝ (Fin n)`. -/
theorem clapeyron_euclidean {n : ℕ} (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hSym : IsSymmetric C) (hPos : IsPosSemidef C)
    {u f : EuclideanSpace ℝ (Fin n)} (heq : C u = f) :
    strainEnergy C u = (1 / 2 : ℝ) * ⟪f, u⟫ ∧
      (∫ t in (0 : ℝ)..1, ⟪C (t • u), u⟫) = strainEnergy C u ∧
      ∀ v : EuclideanSpace ℝ (Fin n), potentialEnergy C f u ≤ potentialEnergy C f v :=
  ⟨clapeyron_theorem C heq, clapeyron_work_integral C u, potentialEnergy_min hSym hPos heq⟩

/-- Specialization of Betti's reciprocity theorem to `EuclideanSpace ℝ (Fin n)`. -/
theorem betti_reciprocity_euclidean {n : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hSym : IsSymmetric C) {u₁ u₂ f₁ f₂ : EuclideanSpace ℝ (Fin n)}
    (heq₁ : C u₁ = f₁) (heq₂ : C u₂ = f₂) :
    ⟪f₁, u₂⟫ = ⟪f₂, u₁⟫ :=
  betti_reciprocity hSym heq₁ heq₂

end Euclidean

section SpringNetwork

/-- Total elastic energy of a discrete Hooke's law spring network with spring stiffnesses
`k : Fin m → ℝ` and linear spring extensions `ext : Fin m → V →ₗ[ℝ] ℝ`. -/
noncomputable def springEnergy {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : Fin m → ℝ) (ext : Fin m → V →ₗ[ℝ] ℝ) (u : V) : ℝ :=
  ∑ i : Fin m, (1 / 2 : ℝ) * k i * (ext i u) ^ 2

/-- **Clapeyron's Theorem for a Discrete Hooke's Law Spring Network**:
If virtual-work equilibrium `∑ i, k i * ext i u * ext i v = work f v` holds for all
virtual displacements `v` (where `work f` is linear), then the stored Hookean spring energy
equals half the external work `work f u`. -/
theorem clapeyron_spring_network {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : Fin m → ℝ) (ext : Fin m → V →ₗ[ℝ] ℝ) (work : V →ₗ[ℝ] ℝ) {u : V}
    (heq : ∀ v : V, (∑ i : Fin m, k i * ext i u * ext i v) = work v) :
    springEnergy k ext u = (1 / 2 : ℝ) * work u := by
  rw [← heq u, springEnergy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end SpringNetwork

end Clapeyron

end
