module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard three-circle theorem

This file proves Hadamard's three-circle theorem (`Q729359` in the Xerj Math observatory /
Mathlib 1000+ list) by pulling back along `Complex.exp` to Hadamard's three-lines theorem
(`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`):

* `HadamardThreeCircle.maxModulus`: `M f ρ := sSup ((fun z : ℂ => ‖f z‖) '' Metric.sphere 0 ρ)`.
* `HadamardThreeCircle.hadamard_three_circle_rpow`:
  `M f r ≤ M f r₁ ^ θ * M f r₂ ^ (1 - θ)` where `θ = Real.log (r₂ / r) / Real.log (r₂ / r₁)`.
* `HadamardThreeCircle.hadamard_three_circle`: multiplicative form
  `M f r ^ Real.log (r₂ / r₁) ≤ M f r₁ ^ Real.log (r₂ / r) * M f r₂ ^ Real.log (r / r₁)`.
* `HadamardThreeCircle.hadamard_three_circle_log`: log-convexity form
  `Real.log (M f r) ≤ θ * Real.log (M f r₁) + (1 - θ) * Real.log (M f r₂)`.
-/

open Complex Metric Set

public section

namespace HadamardThreeCircle

/-- The maximum modulus of `f : ℂ → ℂ` on the circle `{z : ℂ | ‖z‖ = ρ}`. -/
noncomputable def maxModulus (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖f z‖) '' Metric.sphere (0 : ℂ) ρ)

/-- **Hadamard three-circle theorem (interpolated power form)**: for `0 < r₁ < r < r₂` and
`f : ℂ → ℂ` continuous on the closed annulus `{z | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}` and differentiable on the
open annulus `{z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`, with `θ = Real.log (r₂ / r) / Real.log (r₂ / r₁)`,
`maxModulus f r ≤ maxModulus f r₁ ^ θ * maxModulus f r₂ ^ (1 - θ)`. -/
theorem hadamard_three_circle_rpow {f : ℂ → ℂ} {r₁ r r₂ : ℝ}
    (hr₁ : 0 < r₁) (h₁ : r₁ < r) (h₂ : r < r₂)
    (hcont : ContinuousOn f {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}) :
    let θ := Real.log (r₂ / r) / Real.log (r₂ / r₁)
    maxModulus f r ≤ maxModulus f r₁ ^ θ * maxModulus f r₂ ^ (1 - θ) := by
  intro θ
  have hr : 0 < r := lt_trans hr₁ h₁
  have hr₂ : 0 < r₂ := lt_trans hr h₂
  have h₁₂ : r₁ < r₂ := lt_trans h₁ h₂
  set l : ℝ := Real.log r₁
  set u : ℝ := Real.log r₂
  have hul : l < u := Real.log_lt_log hr₁ h₁₂
  set A : Set ℂ := {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}
  set U : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  let g : ℂ → ℂ := fun w => f (Complex.exp w)
  have hmaps_open : Set.MapsTo Complex.exp (HadamardThreeLines.verticalStrip l u) U := by
    intro w hw
    change r₁ < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < r₂
    rw [Complex.norm_exp]
    exact ⟨by rw [← Real.exp_log hr₁]; exact Real.exp_lt_exp.mpr hw.1,
           by rw [← Real.exp_log hr₂]; exact Real.exp_lt_exp.mpr hw.2⟩
  have hmaps_closed : Set.MapsTo Complex.exp (HadamardThreeLines.verticalClosedStrip l u) A := by
    intro w hw
    change r₁ ≤ ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ ≤ r₂
    rw [Complex.norm_exp]
    exact ⟨by rw [← Real.exp_log hr₁]; exact Real.exp_le_exp.mpr hw.1,
           by rw [← Real.exp_log hr₂]; exact Real.exp_le_exp.mpr hw.2⟩
  have hcl_strip : closure (HadamardThreeLines.verticalStrip l u) =
      HadamardThreeLines.verticalClosedStrip l u := by
    change closure (Complex.re ⁻¹' Set.Ioo l u) = Complex.re ⁻¹' Set.Icc l u
    have hopen : IsOpenMap Complex.re := Complex.reCLM.isOpenMap (by
      intro y; exact ⟨(y : ℂ), by simp⟩)
    rw [← hopen.preimage_closure_eq_closure_preimage Complex.continuous_re, closure_Ioo (ne_of_lt hul)]
  have hdiff_g : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip l u) := by
    refine ⟨hdiff.comp Complex.differentiable_exp.differentiableOn hmaps_open, ?_⟩
    rw [hcl_strip]
    exact hcont.comp Complex.continuous_exp.continuousOn hmaps_closed
  have hA_compact : IsCompact A := by
    have hclosed : IsClosed A :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hsub : A ⊆ Metric.closedBall (0 : ℂ) r₂ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.2
    exact (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset hclosed hsub
  have hB_A : BddAbove ((norm ∘ f) '' A) :=
    (hA_compact.image_of_continuousOn hcont.norm).bddAbove
  have hB_g : BddAbove ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip l u) := by
    refine hB_A.mono ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨Complex.exp w, hmaps_closed hw, rfl⟩
  have hB_sphere : ∀ ρ, r₁ ≤ ρ → ρ ≤ r₂ →
      BddAbove ((fun z : ℂ => ‖f z‖) '' Metric.sphere (0 : ℂ) ρ) := by
    intro ρ hρ1 hρ2
    refine hB_A.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact ⟨z, ⟨hz ▸ hρ1, hz ▸ hρ2⟩, rfl⟩
  have hbound_l : ∀ w ∈ Complex.re ⁻¹' {l}, ‖g w‖ ≤ maxModulus f r₁ := by
    intro w hw
    have hw_re : w.re = l := hw
    have hexp_mem : Complex.exp w ∈ Metric.sphere (0 : ℂ) r₁ := by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp, hw_re, Real.exp_log hr₁]
    exact le_csSup (hB_sphere r₁ le_rfl (le_of_lt h₁₂)) ⟨Complex.exp w, hexp_mem, rfl⟩
  have hbound_u : ∀ w ∈ Complex.re ⁻¹' {u}, ‖g w‖ ≤ maxModulus f r₂ := by
    intro w hw
    have hw_re : w.re = u := hw
    have hexp_mem : Complex.exp w ∈ Metric.sphere (0 : ℂ) r₂ := by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp, hw_re, Real.exp_log hr₂]
    exact le_csSup (hB_sphere r₂ (le_of_lt h₁₂) le_rfl) ⟨Complex.exp w, hexp_mem, rfl⟩
  have hθ_eq : 1 - (Real.log r - l) / (u - l) = θ := by
    have hlog1 : u - l = Real.log (r₂ / r₁) := (Real.log_div (ne_of_gt hr₂) (ne_of_gt hr₁)).symm
    have hlog2 : u - Real.log r = Real.log (r₂ / r) :=
      (Real.log_div (ne_of_gt hr₂) (ne_of_gt hr)).symm
    have hne : u - l ≠ 0 := ne_of_gt (sub_pos.mpr hul)
    dsimp only [θ]
    rw [← hlog1, ← hlog2]
    field_simp
    ring
  have h1mθ_eq : (Real.log r - l) / (u - l) = 1 - θ := by linarith
  have hne_sphere : ((fun z : ℂ => ‖f z‖) '' Metric.sphere (0 : ℂ) r).Nonempty := by
    refine ⟨‖f (r : ℂ)‖, (r : ℂ), ?_, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
  refine csSup_le hne_sphere ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz; linarith
  let w : ℂ := Complex.log z
  have hw_re : w.re = Real.log r := by
    rw [Complex.log_re, hz]
  have hw_mem : w ∈ HadamardThreeLines.verticalClosedStrip l u := by
    change w.re ∈ Set.Icc l u
    rw [hw_re]
    exact ⟨le_of_lt (Real.log_lt_log hr₁ h₁), le_of_lt (Real.log_lt_log hr h₂)⟩
  have hgz : g w = f z := by
    dsimp only [g, w]
    rw [Complex.exp_log hz_ne]
  have hmain := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    hul hw_mem hdiff_g hB_g hbound_l hbound_u
  rw [hgz, hw_re, hθ_eq, h1mθ_eq] at hmain
  exact hmain

/-- **Hadamard three-circle theorem (multiplicative form)**: for `0 < r₁ < r < r₂` and
`f : ℂ → ℂ` continuous on the closed annulus `{z | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}` and differentiable on the
open annulus `{z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`,
`maxModulus f r ^ Real.log (r₂ / r₁) ≤ maxModulus f r₁ ^ Real.log (r₂ / r) * maxModulus f r₂ ^ Real.log (r / r₁)`. -/
theorem hadamard_three_circle {f : ℂ → ℂ} {r₁ r r₂ : ℝ}
    (hr₁ : 0 < r₁) (h₁ : r₁ < r) (h₂ : r < r₂)
    (hcont : ContinuousOn f {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}) :
    maxModulus f r ^ Real.log (r₂ / r₁) ≤
      maxModulus f r₁ ^ Real.log (r₂ / r) * maxModulus f r₂ ^ Real.log (r / r₁) := by
  have hr : 0 < r := lt_trans hr₁ h₁
  have hr₂ : 0 < r₂ := lt_trans hr h₂
  have h₁₂ : r₁ < r₂ := lt_trans h₁ h₂
  have hlog12_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr h₁₂)
  have hM_nonneg : ∀ ρ, 0 < ρ → r₁ ≤ ρ → ρ ≤ r₂ → 0 ≤ maxModulus f ρ := by
    intro ρ hρ hρ1 hρ2
    have hA_compact : IsCompact {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} :=
      (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2)
    have hB : BddAbove ((fun z : ℂ => ‖f z‖) '' Metric.sphere (0 : ℂ) ρ) := by
      refine (hA_compact.image_of_continuousOn hcont.norm).bddAbove.mono ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact ⟨z, ⟨hz ▸ hρ1, hz ▸ hρ2⟩, rfl⟩
    have hmem : (ρ : ℂ) ∈ Metric.sphere (0 : ℂ) ρ := by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ)]
    exact le_trans (norm_nonneg _) (le_csSup hB ⟨(ρ : ℂ), hmem, rfl⟩)
  have hM1 : 0 ≤ maxModulus f r₁ := hM_nonneg r₁ hr₁ le_rfl (le_of_lt h₁₂)
  have hMr : 0 ≤ maxModulus f r := hM_nonneg r hr (le_of_lt h₁) (le_of_lt h₂)
  have hM2 : 0 ≤ maxModulus f r₂ := hM_nonneg r₂ hr₂ (le_of_lt h₁₂) le_rfl
  have hbase := hadamard_three_circle_rpow hr₁ h₁ h₂ hcont hdiff
  have hpow := Real.rpow_le_rpow hMr hbase (le_of_lt hlog12_pos)
  rw [Real.mul_rpow (Real.rpow_nonneg hM1 _) (Real.rpow_nonneg hM2 _),
    ← Real.rpow_mul hM1, ← Real.rpow_mul hM2] at hpow
  have h1m : (1 - Real.log (r₂ / r) / Real.log (r₂ / r₁)) * Real.log (r₂ / r₁) =
      Real.log (r / r₁) := by
    have hne : Real.log (r₂ / r₁) ≠ 0 := ne_of_gt hlog12_pos
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hne,
      Real.log_div (ne_of_gt hr₂) (ne_of_gt hr₁),
      Real.log_div (ne_of_gt hr₂) (ne_of_gt hr),
      Real.log_div (ne_of_gt hr) (ne_of_gt hr₁)]
    ring
  rw [div_mul_cancel₀ _ (ne_of_gt hlog12_pos), h1m] at hpow
  exact hpow

/-- **Hadamard three-circle theorem (log-convexity form)**: when `maxModulus f` is strictly
positive on all three circles, `Real.log (maxModulus f r)` is a convex function of `Real.log r`:
`Real.log (maxModulus f r) ≤ θ * Real.log (maxModulus f r₁) + (1 - θ) * Real.log (maxModulus f r₂)`. -/
theorem hadamard_three_circle_log {f : ℂ → ℂ} {r₁ r r₂ : ℝ}
    (hr₁ : 0 < r₁) (h₁ : r₁ < r) (h₂ : r < r₂)
    (hcont : ContinuousOn f {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (hM1 : 0 < maxModulus f r₁) (hMr : 0 < maxModulus f r) (hM2 : 0 < maxModulus f r₂) :
    let θ := Real.log (r₂ / r) / Real.log (r₂ / r₁)
    Real.log (maxModulus f r) ≤
      θ * Real.log (maxModulus f r₁) + (1 - θ) * Real.log (maxModulus f r₂) := by
  intro θ
  have hbase := hadamard_three_circle_rpow hr₁ h₁ h₂ hcont hdiff
  have hlog := Real.log_le_log hMr hbase
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hM1 _)) (ne_of_gt (Real.rpow_pos_of_pos hM2 _)),
    Real.log_rpow hM1, Real.log_rpow hM2] at hlog
  exact hlog

end HadamardThreeCircle

end
