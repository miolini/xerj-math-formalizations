module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Tactic

/-!
# Gell-Mann and Low Theorem

This module formalizes the Gell-Mann and Low theorem of quantum perturbation theory:
1. **Finite-`ε` intertwining identity** (`gell_mann_low_finite_eps`):
   For `H(λ) = H₀ + λ V`, an unperturbed eigenstate `H₀ Φ₀ = E₀ Φ₀`, and adiabatic evolution
   `ψ_ε(λ) = U_ε(0, -∞) Φ₀` satisfying `[H₀, U_ε] Φ₀ = -λ V ψ_ε + i ε λ ∂_λ ψ_ε`, the
   normalized state `Ψ_ε(λ) = ψ_ε(λ) / ⟨Φ₀, ψ_ε(λ)⟩` satisfies
   `H(λ) Ψ_ε(λ) = (E₀ + ΔE_ε) Ψ_ε(λ) + i ε λ ∂_λ Ψ_ε(λ)`
   with `ΔE_ε = i ε λ (∂_λ ⟨Φ₀, ψ_ε(λ)⟩) / ⟨Φ₀, ψ_ε(λ)⟩`.
2. **Logarithmic derivative form** (`gell_mann_low_log_shift`):
   When `⟨Φ₀, ψ_ε(λ)⟩` lies in `Complex.slitPlane`, `ΔE_ε = i ε λ ∂_λ log ⟨Φ₀, ψ_ε(λ)⟩`.
3. **Adiabatic limit `ε → 0⁺`** (`gell_mann_low_theorem`):
   If `Ψ_ε(λ) → Ψ`, `ΔE_ε → ΔE`, and `(i ε λ) • ∂_λ Ψ_ε(λ) → 0` as `ε → 0⁺`, then `Ψ` is an
   eigenstate of `H(λ)` with eigenvalue `E₀ + ΔE`:
   `(H₀ + λ • V) Ψ = (E₀ + ΔE) • Ψ`.
-/

public section

namespace GellMannLow

open Filter Topology
open scoped InnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Adiabatic normalized state `Ψ_ε(λ) = ⟨Φ₀, ψ_ε(λ)⟩⁻¹ • ψ_ε(λ)`. -/
noncomputable def normalizedState (Φ₀ : H) (ψ : H) : H :=
  (⟪Φ₀, ψ⟫_ℂ)⁻¹ • ψ

/-- Finite-`ε` energy shift `ΔE_ε = i ε λ (∂_λ ⟨Φ₀, ψ_ε(λ)⟩) / ⟨Φ₀, ψ_ε(λ)⟩`. -/
noncomputable def energyShift (ε lam : ℝ) (c dc : ℂ) : ℂ :=
  Complex.I * (ε : ℂ) * (lam : ℂ) * dc / c

/-- **Finite-`ε` Gell-Mann and Low Identity**:
From the adiabatic intertwining relation
`H₀ (ψ lam) - U_H₀_Φ₀ = -(lam : ℂ) • V (ψ lam) + (i * ε * lam) • dψ` (where `U_H₀_Φ₀ = E₀ • ψ lam`)
and differentiability of `ψ` at `lam`, `Ψ_ε(λ) = normalizedState Φ₀ (ψ lam)` satisfies
`(H₀ + λ V) Ψ_ε(λ) = (E₀ + ΔE_ε) Ψ_ε(λ) + (i ε λ) • dΨ`. -/
theorem gell_mann_low_finite_eps
    (H₀ V : H →L[ℂ] H) (Φ₀ : H) (E₀ : ℂ) (ε lam : ℝ)
    (ψ : ℝ → H) (dψ : H)
    (h_deriv : HasDerivAt ψ dψ lam)
    (hc_ne : ⟪Φ₀, ψ lam⟫_ℂ ≠ 0)
    (h_intertwine : H₀ (ψ lam) - E₀ • ψ lam =
      -(lam : ℂ) • V (ψ lam) + (Complex.I * (ε : ℂ) * (lam : ℂ)) • dψ) :
    let c := ⟪Φ₀, ψ lam⟫_ℂ
    let dc := ⟪Φ₀, dψ⟫_ℂ
    let dΨ := (-(dc / c ^ 2)) • ψ lam + c⁻¹ • dψ
    HasDerivAt (fun t : ℝ => normalizedState Φ₀ (ψ t)) dΨ lam ∧
      (H₀ + (lam : ℂ) • V) (normalizedState Φ₀ (ψ lam)) =
        (E₀ + energyShift ε lam c dc) • normalizedState Φ₀ (ψ lam) +
          (Complex.I * (ε : ℂ) * (lam : ℂ)) • dΨ := by
  intro c dc dΨ
  have hc_deriv : HasDerivAt (fun t : ℝ => ⟪Φ₀, ψ t⟫_ℂ) dc lam := by
    let fL : H →L[ℝ] ℂ := LinearMap.mkContinuous
      { toFun := fun v => ⟪Φ₀, v⟫_ℂ
        map_add' := fun u v => inner_add_right _ _ _
        map_smul' := fun (r : ℝ) v => by
          change ⟪Φ₀, (r : ℂ) • v⟫_ℂ = (r : ℂ) * ⟪Φ₀, v⟫_ℂ
          rw [inner_smul_right] }
      ‖Φ₀‖ (fun v => norm_inner_le_norm Φ₀ v)
    exact fL.hasFDerivAt.comp_hasDerivAt lam h_deriv
  have hinv_deriv : HasDerivAt (fun t : ℝ => (⟪Φ₀, ψ t⟫_ℂ)⁻¹) (-(dc / c ^ 2)) lam := by
    convert hc_deriv.inv hc_ne using 1
    ring
  have hΨ_deriv : HasDerivAt (fun t : ℝ => normalizedState Φ₀ (ψ t)) dΨ lam := by
    unfold normalizedState
    convert hinv_deriv.smul h_deriv using 1
    rw [add_comm]
  refine ⟨hΨ_deriv, ?_⟩
  have hH_psi : (H₀ + (lam : ℂ) • V) (ψ lam) =
      E₀ • ψ lam + (Complex.I * (ε : ℂ) * (lam : ℂ)) • dψ := by
    change H₀ (ψ lam) + (lam : ℂ) • V (ψ lam) = E₀ • ψ lam + (Complex.I * (ε : ℂ) * (lam : ℂ)) • dψ
    calc H₀ (ψ lam) + (lam : ℂ) • V (ψ lam)
        = (H₀ (ψ lam) - E₀ • ψ lam) + E₀ • ψ lam + (lam : ℂ) • V (ψ lam) := by abel
      _ = (-(lam : ℂ) • V (ψ lam) + (Complex.I * (ε : ℂ) * (lam : ℂ)) • dψ) +
            E₀ • ψ lam + (lam : ℂ) • V (ψ lam) := by rw [h_intertwine]
      _ = E₀ • ψ lam + (Complex.I * (ε : ℂ) * (lam : ℂ)) • dψ := by
          rw [neg_smul]
          abel
  unfold normalizedState energyShift
  simp only [map_smul, hH_psi, smul_add, smul_smul]
  have hcancel : (Complex.I * (ε : ℂ) * (lam : ℂ)) * (-(dc / c ^ 2)) +
      (E₀ + Complex.I * (ε : ℂ) * (lam : ℂ) * dc / c) * c⁻¹ = c⁻¹ * E₀ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, sq c, mul_inv]
    ring
  calc (c⁻¹ * E₀) • ψ lam + (c⁻¹ * (Complex.I * (ε : ℂ) * (lam : ℂ))) • dψ
      = ((Complex.I * (ε : ℂ) * (lam : ℂ)) * (-(dc / c ^ 2)) +
          (E₀ + Complex.I * (ε : ℂ) * (lam : ℂ) * dc / c) * c⁻¹) • ψ lam +
          ((Complex.I * (ε : ℂ) * (lam : ℂ)) * c⁻¹) • dψ := by
          rw [hcancel, mul_comm c⁻¹ (Complex.I * (ε : ℂ) * (lam : ℂ))]
    _ = ((E₀ + Complex.I * (ε : ℂ) * (lam : ℂ) * dc / c) * c⁻¹) • ψ lam +
          (Complex.I * (ε : ℂ) * (lam : ℂ)) • dΨ := by
          simp only [dΨ, smul_add, smul_smul, add_smul]
          abel

/-- **Logarithmic Derivative Form of the Energy Shift**:
When `⟨Φ₀, ψ_ε(λ)⟩` lies in `Complex.slitPlane`, `ΔE_ε = i ε λ ∂_λ log ⟨Φ₀, ψ_ε(λ)⟩`. -/
theorem gell_mann_low_log_shift
    (Φ₀ : H) (ε lam : ℝ) (ψ : ℝ → H) (dψ : H)
    (h_deriv : HasDerivAt ψ dψ lam)
    (hc_slit : ⟪Φ₀, ψ lam⟫_ℂ ∈ Complex.slitPlane) :
    let c := ⟪Φ₀, ψ lam⟫_ℂ
    let dc := ⟪Φ₀, dψ⟫_ℂ
    HasDerivAt (fun t : ℝ => Complex.log ⟪Φ₀, ψ t⟫_ℂ) (dc / c) lam ∧
      energyShift ε lam c dc = Complex.I * (ε : ℂ) * (lam : ℂ) * (dc / c) := by
  intro c dc
  have hc_deriv : HasDerivAt (fun t : ℝ => ⟪Φ₀, ψ t⟫_ℂ) dc lam := by
    let fL : H →L[ℝ] ℂ := LinearMap.mkContinuous
      { toFun := fun v => ⟪Φ₀, v⟫_ℂ
        map_add' := fun u v => inner_add_right _ _ _
        map_smul' := fun (r : ℝ) v => by
          change ⟪Φ₀, (r : ℂ) • v⟫_ℂ = (r : ℂ) * ⟪Φ₀, v⟫_ℂ
          rw [inner_smul_right] }
      ‖Φ₀‖ (fun v => norm_inner_le_norm Φ₀ v)
    exact fL.hasFDerivAt.comp_hasDerivAt lam h_deriv
  refine ⟨?_, ?_⟩
  · have hlog := ((Complex.hasDerivAt_log hc_slit).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt lam hc_deriv
    change HasDerivAt (Complex.log ∘ fun t : ℝ => ⟪Φ₀, ψ t⟫_ℂ) (dc / c) lam
    rw [div_eq_mul_inv]
    exact hlog
  unfold energyShift
  ring

/-- **Gell-Mann and Low Theorem (Adiabatic Limit `ε → 0⁺`)**:
If `Ψ_ε(λ) → Ψ`, `ΔE_ε → ΔE`, and `(i ε λ) • ∂_λ Ψ_ε(λ) → 0` as `ε → 0⁺`, then `Ψ` is an
eigenstate of `H(λ) = H₀ + λ V` with eigenvalue `E₀ + ΔE`. -/
theorem gell_mann_low_theorem
    (H₀ V : H →L[ℂ] H) (Φ₀ : H) (E₀ ΔE : ℂ) (lam : ℝ)
    (ψ : ℝ → ℝ → H) (dψ : ℝ → H) (Ψ : H)
    (h_deriv : ∀ ε : ℝ, 0 < ε → HasDerivAt (ψ ε) (dψ ε) lam)
    (hc_ne : ∀ ε : ℝ, 0 < ε → ⟪Φ₀, ψ ε lam⟫_ℂ ≠ 0)
    (h_intertwine : ∀ ε : ℝ, 0 < ε →
      H₀ (ψ ε lam) - E₀ • ψ ε lam =
        -(lam : ℂ) • V (ψ ε lam) + (Complex.I * (ε : ℂ) * (lam : ℂ)) • dψ ε)
    (hΨ_tend : Tendsto (fun ε : ℝ => normalizedState Φ₀ (ψ ε lam)) (𝓝[>] 0) (𝓝 Ψ))
    (hΔE_tend : Tendsto (fun ε : ℝ => energyShift ε lam ⟪Φ₀, ψ ε lam⟫_ℂ ⟪Φ₀, dψ ε⟫_ℂ)
      (𝓝[>] 0) (𝓝 ΔE))
    (hdΨ_tend : Tendsto (fun ε : ℝ =>
      (Complex.I * (ε : ℂ) * (lam : ℂ)) •
        ((-(⟪Φ₀, dψ ε⟫_ℂ / ⟪Φ₀, ψ ε lam⟫_ℂ ^ 2)) • ψ ε lam +
          (⟪Φ₀, ψ ε lam⟫_ℂ)⁻¹ • dψ ε)) (𝓝[>] 0) (𝓝 0)) :
    (H₀ + (lam : ℂ) • V) Ψ = (E₀ + ΔE) • Ψ := by
  have h_lhs : Tendsto (fun ε : ℝ => (H₀ + (lam : ℂ) • V) (normalizedState Φ₀ (ψ ε lam)))
      (𝓝[>] 0) (𝓝 ((H₀ + (lam : ℂ) • V) Ψ)) :=
    (H₀ + (lam : ℂ) • V).continuous.continuousAt.tendsto.comp hΨ_tend
  have h_rhs : Tendsto (fun ε : ℝ =>
      (E₀ + energyShift ε lam ⟪Φ₀, ψ ε lam⟫_ℂ ⟪Φ₀, dψ ε⟫_ℂ) • normalizedState Φ₀ (ψ ε lam) +
        (Complex.I * (ε : ℂ) * (lam : ℂ)) •
          ((-(⟪Φ₀, dψ ε⟫_ℂ / ⟪Φ₀, ψ ε lam⟫_ℂ ^ 2)) • ψ ε lam +
            (⟪Φ₀, ψ ε lam⟫_ℂ)⁻¹ • dψ ε))
      (𝓝[>] 0) (𝓝 ((E₀ + ΔE) • Ψ)) := by
    have h1 : Tendsto (fun ε : ℝ =>
        (E₀ + energyShift ε lam ⟪Φ₀, ψ ε lam⟫_ℂ ⟪Φ₀, dψ ε⟫_ℂ) • normalizedState Φ₀ (ψ ε lam))
        (𝓝[>] 0) (𝓝 ((E₀ + ΔE) • Ψ)) :=
      (tendsto_const_nhds.add hΔE_tend).smul hΨ_tend
    simpa using h1.add hdΨ_tend
  have h_ev : (fun ε : ℝ => (H₀ + (lam : ℂ) • V) (normalizedState Φ₀ (ψ ε lam))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ =>
        (E₀ + energyShift ε lam ⟪Φ₀, ψ ε lam⟫_ℂ ⟪Φ₀, dψ ε⟫_ℂ) • normalizedState Φ₀ (ψ ε lam) +
          (Complex.I * (ε : ℂ) * (lam : ℂ)) •
            ((-(⟪Φ₀, dψ ε⟫_ℂ / ⟪Φ₀, ψ ε lam⟫_ℂ ^ 2)) • ψ ε lam +
              (⟪Φ₀, ψ ε lam⟫_ℂ)⁻¹ • dψ ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (gell_mann_low_finite_eps H₀ V Φ₀ E₀ ε lam (ψ ε) (dψ ε)
      (h_deriv ε hε) (hc_ne ε hε) (h_intertwine ε hε)).2
  exact tendsto_nhds_unique (h_lhs.congr' h_ev) h_rhs

end

end GellMannLow

end
