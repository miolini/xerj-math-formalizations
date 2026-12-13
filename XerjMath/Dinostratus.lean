module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dinostratus' Theorem (Quadratrix of Hippias)

This file formalizes **Dinostratus' theorem** (`Q1125462`) on the quadratrix of Hippias
associated with a square of side length `a > 0`:

* `Dinostratus.quadratrixX`: `x(θ) = (2 * a / π) * θ * (cos θ / sin θ)`.
* `Dinostratus.quadratrixY`: `y(θ) = (2 * a / π) * θ`.
* `Dinostratus.quadratrixR`: `r(θ) = (2 * a / π) * θ / sin θ`.
* `Dinostratus.quadratrix_endpoint`: at `θ = π / 2`, `(x, y) = (0, a)`.
* `Dinostratus.dinostratus_theorem`: as `θ → 0⁺`, `x(θ) → 2 * a / π`, `y(θ) → 0`, and
  `r(θ) → 2 * a / π`.
* `Dinostratus.dinostratus_proportion`: for `x₀ = 2 * a / π` and quarter-circle arc
  `arc = π * a / 2`, `arc / a = a / x₀` and `x₀ * arc = a ^ 2` (circle rectification).
-/

@[expose] public section

namespace Dinostratus

open Filter Topology Real

/-- The `x`-coordinate of the quadratrix of Hippias for a square of side `a`:
`x(θ) = (2 * a / π) * θ * cot(θ) = (2 * a / π) * θ * (cos θ / sin θ)`. -/
noncomputable def quadratrixX (a θ : ℝ) : ℝ :=
  (2 * a / π) * θ * (Real.cos θ / Real.sin θ)

/-- The `y`-coordinate of the quadratrix of Hippias for a square of side `a`:
`y(θ) = (2 * a / π) * θ`. -/
noncomputable def quadratrixY (a θ : ℝ) : ℝ :=
  (2 * a / π) * θ

/-- The polar radius of the quadratrix of Hippias:
`r(θ) = (2 * a / π) * θ / sin θ`. -/
noncomputable def quadratrixR (a θ : ℝ) : ℝ :=
  (2 * a / π) * θ / Real.sin θ

/-- The quadratrix curve `θ ↦ (x(θ), y(θ))` in `ℝ × ℝ`. -/
noncomputable def quadratrix (a θ : ℝ) : ℝ × ℝ :=
  (quadratrixX a θ, quadratrixY a θ)

/-- At `θ = π / 2`, the quadratrix starts at the top-left corner `(0, a)` of the square. -/
theorem quadratrix_endpoint (a : ℝ) :
    quadratrix a (π / 2) = (0, a) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [quadratrix, quadratrixX, quadratrixY, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_div, mul_zero, Prod.mk.injEq, true_and]
  field_simp [hpi]

/-- Polar coordinate representation of the quadratrix for `θ ∈ (0, π / 2]`. -/
theorem quadratrix_polar (a : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ π / 2) :
    quadratrixX a θ = quadratrixR a θ * Real.cos θ ∧
      quadratrixY a θ = quadratrixR a θ * Real.sin θ := by
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (lt_of_le_of_lt hθpi (by linarith [Real.pi_pos]))).ne'
  constructor
  · simp only [quadratrixX, quadratrixR]
    field_simp [hsin]
  · simp only [quadratrixY, quadratrixR]
    field_simp [hsin]

/-- Standard limit `sin θ / θ → 1` as `θ → 0` (via `HasDerivAt Real.sin 1 0`). -/
private lemma tendsto_sin_div_id :
    Tendsto (fun θ : ℝ => Real.sin θ / θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hderiv : HasDerivAt Real.sin 1 0 := by
    simpa only [Real.cos_zero] using Real.hasDerivAt_sin 0
  have ht := hderiv.tendsto_slope_zero
  have ht' := ht.mono_left (nhdsWithin_mono 0 (fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) => hx.ne'))
  simpa only [slope_def_field, Real.sin_zero, sub_zero, zero_add, smul_eq_mul,
    inv_mul_eq_div] using ht'

/-- Standard reciprocal limit `θ / sin θ → 1` as `θ → 0⁺`. -/
private lemma tendsto_id_div_sin :
    Tendsto (fun θ : ℝ => θ / Real.sin θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hinv := tendsto_sin_div_id.inv₀ one_ne_zero
  simp only [inv_one, inv_div] at hinv
  exact hinv

/-- **Dinostratus' Theorem** (`Q1125462`):
As `θ → 0⁺`, the quadratrix of Hippias for a square of side `a` approaches `(2 * a / π, 0)`
along the horizontal axis, and its polar radius `r(θ)` approaches `2 * a / π`. -/
theorem dinostratus_theorem (a : ℝ) :
    Tendsto (quadratrixX a) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * a / π)) ∧
      Tendsto (quadratrixY a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Tendsto (quadratrixR a) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * a / π)) := by
  have hR : Tendsto (quadratrixR a) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * a / π)) := by
    have hmul : Tendsto (fun θ : ℝ => (2 * a / π) * (θ / Real.sin θ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * a / π) * 1)) :=
      tendsto_const_nhds.mul tendsto_id_div_sin
    have heq : (fun θ : ℝ => (2 * a / π) * (θ / Real.sin θ)) = quadratrixR a := by
      ext θ; simp only [quadratrixR]; ring
    rw [heq, mul_one] at hmul
    exact hmul
  have hX : Tendsto (quadratrixX a) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * a / π)) := by
    have hcos : Tendsto Real.cos (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : Tendsto Real.cos (nhds 0) (nhds 1) := by
        simpa only [Real.cos_zero] using (Real.continuous_cos.continuousAt (x := 0)).tendsto
      exact hc.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun θ : ℝ => quadratrixR a θ * Real.cos θ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * a / π) * 1)) :=
      hR.mul hcos
    have heq : (fun θ : ℝ => quadratrixR a θ * Real.cos θ) = quadratrixX a := by
      ext θ; simp only [quadratrixR, quadratrixX]; ring
    rw [heq, mul_one] at hmul
    exact hmul
  have hY : Tendsto (quadratrixY a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hid : Tendsto (fun θ : ℝ => θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
    unfold quadratrixY
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * a / π)).mul hid
  exact ⟨hX, hY, hR⟩

/-- **Dinostratus' Proportion and Circle Rectification**:
For `x₀ = 2 * a / π` (`a ≠ 0`) and quarter-circle arc `arc = π * a / 2`, the side `a` is
the mean proportional between `arc` and `x₀`:
`arc / a = a / x₀` and `x₀ * arc = a ^ 2`. -/
theorem dinostratus_proportion {a : ℝ} (ha : a ≠ 0) :
    let x₀ := 2 * a / π
    let arc := π * a / 2
    arc / a = a / x₀ ∧ x₀ * arc = a ^ 2 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  constructor <;> field_simp [ha, hpi]

end Dinostratus

end
