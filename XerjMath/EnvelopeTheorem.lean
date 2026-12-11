module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The Envelope Theorem

This file formalizes the **Envelope theorem** in optimization and economics, including both the
classical differentiable/constrained (Lagrangian) form and the general Milgrom–Segal (2002)
formulations that require no differentiability of the maximizer selection.

## Main results

* `EnvelopeTheorem.envelope_hasDerivAt`: **1D Envelope theorem (Milgrom–Segal)**: if `V α₀ = f x₀ α₀`
  and `f x₀ α ≤ V α` near `α₀`, and both `V` and `f x₀` are differentiable at `α₀`, then
  `V' = d` (no differentiability of `x₀` as a function of `α` is needed).
* `EnvelopeTheorem.envelope_hasDerivAt_min`: dual minimization form (`V α ≤ f x₀ α` near `α₀`).
* `EnvelopeTheorem.envelope_iSup_hasDerivAt`: value-function `V α = ⨆ x, f x α` form.
* `EnvelopeTheorem.envelope_hasFDerivAt`: **Fréchet-derivative Envelope theorem** on any real
  normed space `P` (`HasFDerivAt V V' α₀` and `HasFDerivAt (f x₀) d α₀` imply `V' = d`).
* `EnvelopeTheorem.envelope_iSup_hasFDerivAt`: Fréchet-derivative form for `V α = ⨆ x, f x α`.
* `EnvelopeTheorem.constrained_envelope_hasDerivAt` & `EnvelopeTheorem.constrained_envelope_deriv`:
  **Constrained Lagrangian Envelope theorem**: for `f, g : E → ℝ → ℝ` with constraint
  `g (x_star α) α = 0` near `α₀` and Lagrange multiplier `lam` satisfying the first-order condition
  `∂_x (f - lam * g)(x_star α₀, α₀) = 0`, we have
  `deriv (fun α => f (x_star α) α) α₀ = deriv (fun α => f (x_star α₀) α - lam * g (x_star α₀) α) α₀`.
* `EnvelopeTheorem.value_lipschitzWith`: if `f x` is equi-`K`-Lipschitz in `α`, then the value
  function `V` is `K`-Lipschitz.
* `EnvelopeTheorem.milgrom_segal_integral`: **Milgrom–Segal integral envelope formula (2002)**:
  under an equi-Lipschitz bound `∀ x, LipschitzWith K (f x)`,
  `V b - V a = ∫ α in a..b, deriv (fun t => f (x_star α) t) α`.
-/

public section

namespace EnvelopeTheorem

open Filter MeasureTheory intervalIntegral
open scoped Topology NNReal

section OneDim

variable {X : Type*}

/-- **Envelope theorem (1D, maximization form, Milgrom–Segal)**:
if `V α₀ = f x₀ α₀`, `f x₀ α ≤ V α` near `α₀`, `HasDerivAt V V' α₀`, and
`HasDerivAt (fun α => f x₀ α) d α₀`, then `V' = d`.
No differentiability of the maximizer `x₀` with respect to `α` is required. -/
theorem envelope_hasDerivAt {V : ℝ → ℝ} {f : X → ℝ → ℝ} {x₀ : X} {α₀ V' d : ℝ}
    (hmax : V α₀ = f x₀ α₀)
    (hle : ∀ᶠ α in 𝓝 α₀, f x₀ α ≤ V α)
    (hV : HasDerivAt V V' α₀)
    (hf : HasDerivAt (fun α => f x₀ α) d α₀) :
    V' = d := by
  have hmin : IsLocalMin (fun α => V α - f x₀ α) α₀ := by
    filter_upwards [hle] with α hα
    linarith
  have hdiff : HasDerivAt (fun α => V α - f x₀ α) (V' - d) α₀ := hV.sub hf
  have hzero : V' - d = 0 := hmin.hasDerivAt_eq_zero hdiff
  linarith

/-- **Envelope theorem (1D, minimization form)**:
if `V α₀ = f x₀ α₀`, `V α ≤ f x₀ α` near `α₀`, `HasDerivAt V V' α₀`, and
`HasDerivAt (fun α => f x₀ α) d α₀`, then `V' = d`. -/
theorem envelope_hasDerivAt_min {V : ℝ → ℝ} {f : X → ℝ → ℝ} {x₀ : X} {α₀ V' d : ℝ}
    (hmin_eq : V α₀ = f x₀ α₀)
    (hge : ∀ᶠ α in 𝓝 α₀, V α ≤ f x₀ α)
    (hV : HasDerivAt V V' α₀)
    (hf : HasDerivAt (fun α => f x₀ α) d α₀) :
    V' = d := by
  have hmax : IsLocalMax (fun α => V α - f x₀ α) α₀ := by
    filter_upwards [hge] with α hα
    linarith
  have hdiff : HasDerivAt (fun α => V α - f x₀ α) (V' - d) α₀ := hV.sub hf
  have hzero : V' - d = 0 := hmax.hasDerivAt_eq_zero hdiff
  linarith

/-- **Envelope theorem for `V α = ⨆ x, f x α` (1D)**:
if `x₀` maximizes `x ↦ f x α₀`, `f · α` is bounded above near `α₀`, and both `V` and `f x₀` are
differentiable at `α₀`, then `V' = d`. -/
theorem envelope_iSup_hasDerivAt {f : X → ℝ → ℝ} {x₀ : X} {α₀ V' d : ℝ}
    (hbdd : ∀ᶠ α in 𝓝 α₀, BddAbove (Set.range fun x => f x α))
    (hmax : IsGreatest (Set.range fun x => f x α₀) (f x₀ α₀))
    (hV : HasDerivAt (fun α => ⨆ x : X, f x α) V' α₀)
    (hf : HasDerivAt (fun α => f x₀ α) d α₀) :
    V' = d := by
  have hV_eq : (⨆ x : X, f x α₀) = f x₀ α₀ := hmax.csSup_eq
  have hle : ∀ᶠ α in 𝓝 α₀, f x₀ α ≤ ⨆ x : X, f x α := by
    filter_upwards [hbdd] with α hα
    exact le_ciSup hα x₀
  exact envelope_hasDerivAt hV_eq hle hV hf

end OneDim

section Frechet

variable {X P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Fréchet-derivative Envelope theorem** on an arbitrary real normed space `P`:
if `V α₀ = f x₀ α₀`, `f x₀ α ≤ V α` near `α₀`, `HasFDerivAt V V' α₀`, and
`HasFDerivAt (fun α => f x₀ α) d α₀`, then `V' = d`. -/
theorem envelope_hasFDerivAt {V : P → ℝ} {f : X → P → ℝ} {x₀ : X} {α₀ : P}
    {V' d : P →L[ℝ] ℝ}
    (hmax : V α₀ = f x₀ α₀)
    (hle : ∀ᶠ α in 𝓝 α₀, f x₀ α ≤ V α)
    (hV : HasFDerivAt V V' α₀)
    (hf : HasFDerivAt (fun α => f x₀ α) d α₀) :
    V' = d := by
  have hmin : IsLocalMin (fun α => V α - f x₀ α) α₀ := by
    filter_upwards [hle] with α hα
    linarith
  have hdiff : HasFDerivAt (fun α => V α - f x₀ α) (V' - d) α₀ := hV.sub hf
  have hzero : V' - d = 0 := hmin.hasFDerivAt_eq_zero hdiff
  exact sub_eq_zero.mp hzero

/-- **Fréchet-derivative Envelope theorem for `V α = ⨆ x, f x α`**:
if `x₀` maximizes `x ↦ f x α₀`, `f · α` is bounded above near `α₀`, and both `V` and `f x₀` are
Fréchet-differentiable at `α₀`, then `V' = d`. -/
theorem envelope_iSup_hasFDerivAt {f : X → P → ℝ} {x₀ : X} {α₀ : P}
    {V' d : P →L[ℝ] ℝ}
    (hbdd : ∀ᶠ α in 𝓝 α₀, BddAbove (Set.range fun x => f x α))
    (hmax : IsGreatest (Set.range fun x => f x α₀) (f x₀ α₀))
    (hV : HasFDerivAt (fun α => ⨆ x : X, f x α) V' α₀)
    (hf : HasFDerivAt (fun α => f x₀ α) d α₀) :
    V' = d := by
  have hV_eq : (⨆ x : X, f x α₀) = f x₀ α₀ := hmax.csSup_eq
  have hle : ∀ᶠ α in 𝓝 α₀, f x₀ α ≤ ⨆ x : X, f x α := by
    filter_upwards [hbdd] with α hα
    exact le_ciSup hα x₀
  exact envelope_hasFDerivAt hV_eq hle hV hf

end Frechet

section ConstrainedLagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Constrained Lagrangian Envelope theorem (`HasDerivAt` form)**:
for an objective `f : E → ℝ → ℝ` and constraint `g : E → ℝ → ℝ`, if `x_star : ℝ → E` satisfies
`g (x_star α) α = 0` near `α₀`, is differentiable at `α₀`, `f` and `g` are jointly Fréchet
differentiable at `(x_star α₀, α₀)`, and the Lagrange multiplier `lam : ℝ` satisfies the
first-order condition `∀ v, df (v, 0) - lam * dg (v, 0) = 0`, then the total derivative of
`α ↦ f (x_star α) α` at `α₀` equals the partial derivative `df (0, 1) - lam * dg (0, 1)` of the
Lagrangian `L(x, α, lam) = f x α - lam * g x α` with respect to `α`. -/
theorem constrained_envelope_hasDerivAt {f g : E → ℝ → ℝ} {x_star : ℝ → E}
    {α₀ lam : ℝ} {x' : E} {df dg : E × ℝ →L[ℝ] ℝ}
    (hx : HasDerivAt x_star x' α₀)
    (hf : HasFDerivAt (Function.uncurry f) df (x_star α₀, α₀))
    (hg : HasFDerivAt (Function.uncurry g) dg (x_star α₀, α₀))
    (hconstr : ∀ᶠ α in 𝓝 α₀, g (x_star α) α = 0)
    (hFOC : ∀ v : E, df (v, 0) - lam * dg (v, 0) = 0) :
    HasDerivAt (fun α => f (x_star α) α) (df (0, 1) - lam * dg (0, 1)) α₀ := by
  have hL_fderiv : HasFDerivAt (fun p : E × ℝ => f p.1 p.2 - lam * g p.1 p.2)
      (df - lam • dg) (x_star α₀, α₀) :=
    hf.sub (hg.const_smul lam)
  have hpath : HasDerivAt (fun α : ℝ => (x_star α, α)) (x', (1 : ℝ)) α₀ :=
    hx.prodMk (hasDerivAt_id α₀)
  have hL_comp : HasDerivAt (fun α : ℝ => f (x_star α) α - lam * g (x_star α) α)
      ((df - lam • dg) (x', (1 : ℝ))) α₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun α => (x_star α, α)) α₀ hL_fderiv hpath
  have hval : (df - lam • dg) (x', (1 : ℝ)) = df (0, 1) - lam * dg (0, 1) := by
    have hsplit : (x', (1 : ℝ)) = (x', (0 : ℝ)) + ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add]
    change (df (x', 0) - lam * dg (x', 0)) + (df (0, 1) - lam * dg (0, 1)) =
      df (0, 1) - lam * dg (0, 1)
    linarith [hFOC x']
  rw [hval] at hL_comp
  refine hL_comp.congr_of_eventuallyEq ?_
  filter_upwards [hconstr] with α hα
  simp [hα]

/-- **Constrained Lagrangian Envelope theorem (`deriv` form)**:
`deriv (fun α => f (x_star α) α) α₀ = deriv (fun α => f (x_star α₀) α - lam * g (x_star α₀) α) α₀`. -/
theorem constrained_envelope_deriv {f g : E → ℝ → ℝ} {x_star : ℝ → E}
    {α₀ lam : ℝ} {x' : E} {df dg : E × ℝ →L[ℝ] ℝ}
    (hx : HasDerivAt x_star x' α₀)
    (hf : HasFDerivAt (Function.uncurry f) df (x_star α₀, α₀))
    (hg : HasFDerivAt (Function.uncurry g) dg (x_star α₀, α₀))
    (hconstr : ∀ᶠ α in 𝓝 α₀, g (x_star α) α = 0)
    (hFOC : ∀ v : E, df (v, 0) - lam * dg (v, 0) = 0) :
    deriv (fun α => f (x_star α) α) α₀ =
      deriv (fun α => f (x_star α₀) α - lam * g (x_star α₀) α) α₀ := by
  have h1 := constrained_envelope_hasDerivAt hx hf hg hconstr hFOC
  have hL_fderiv : HasFDerivAt (fun p : E × ℝ => f p.1 p.2 - lam * g p.1 p.2)
      (df - lam • dg) (x_star α₀, α₀) :=
    hf.sub (hg.const_smul lam)
  have hconst_path : HasDerivAt (fun α : ℝ => (x_star α₀, α)) ((0 : E), (1 : ℝ)) α₀ :=
    (hasDerivAt_const α₀ (x_star α₀)).prodMk (hasDerivAt_id α₀)
  have h2 : HasDerivAt (fun α => f (x_star α₀) α - lam * g (x_star α₀) α)
      (df (0, 1) - lam * dg (0, 1)) α₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun α => (x_star α₀, α)) α₀ hL_fderiv hconst_path
  rw [h1.deriv, h2.deriv]

end ConstrainedLagrangian

section MilgromSegalIntegral

variable {X : Type*}

/-- If every `f x : ℝ → ℝ` is `K`-Lipschitz and `V α = f (x_star α) α` is the pointwise supremum
(`∀ x α, f x α ≤ V α`), then the value function `V` is `K`-Lipschitz. -/
theorem value_lipschitzWith {f : X → ℝ → ℝ} {V : ℝ → ℝ} {x_star : ℝ → X} {K : ℝ≥0}
    (hlip : ∀ x : X, LipschitzWith K (f x))
    (hmax : ∀ α : ℝ, V α = f (x_star α) α)
    (hle : ∀ (x : X) (α : ℝ), f x α ≤ V α) :
    LipschitzWith K V := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro α β
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  have h1 : V α - V β ≤ K * |α - β| := by
    calc V α - V β = f (x_star α) α - V β := by rw [hmax α]
      _ ≤ f (x_star α) α - f (x_star α) β := by linarith [hle (x_star α) β]
      _ ≤ |f (x_star α) α - f (x_star α) β| := le_abs_self _
      _ = dist (f (x_star α) α) (f (x_star α) β) := (Real.dist_eq _ _).symm
      _ ≤ K * dist α β := (hlip (x_star α)).dist_le_mul α β
      _ = K * |α - β| := by rw [Real.dist_eq]
  have h2 : V β - V α ≤ K * |α - β| := by
    calc V β - V α = f (x_star β) β - V α := by rw [hmax β]
      _ ≤ f (x_star β) β - f (x_star β) α := by linarith [hle (x_star β) α]
      _ ≤ |f (x_star β) β - f (x_star β) α| := le_abs_self _
      _ = dist (f (x_star β) β) (f (x_star β) α) := (Real.dist_eq _ _).symm
      _ ≤ K * dist β α := (hlip (x_star β)).dist_le_mul β α
      _ = K * |α - β| := by rw [dist_comm, Real.dist_eq]
  constructor <;> linarith

/-- **Milgrom–Segal integral envelope formula (2002, Theorem 2)**:
for any equi-Lipschitz family `f : X → ℝ → ℝ` (`∀ x, LipschitzWith K (f x)`) with value function
`V α = f (x_star α) α` (`∀ x α, f x α ≤ V α`) such that `t ↦ f (x_star α) t` is differentiable at
`α` for every `α ∈ [[a, b]]`, the value function satisfies the integral envelope identity:
`V b - V a = ∫ α in a..b, deriv (fun t => f (x_star α) t) α`. -/
theorem milgrom_segal_integral {f : X → ℝ → ℝ} {V : ℝ → ℝ} {x_star : ℝ → X}
    {K : ℝ≥0} {a b : ℝ}
    (hlip : ∀ x : X, LipschitzWith K (f x))
    (hmax : ∀ α : ℝ, V α = f (x_star α) α)
    (hle : ∀ (x : X) (α : ℝ), f x α ≤ V α)
    (hdiff : ∀ α ∈ Set.uIcc a b, DifferentiableAt ℝ (fun t => f (x_star α) t) α) :
    V b - V a = ∫ α in a..b, deriv (fun t => f (x_star α) t) α := by
  have hV_lip : LipschitzWith K V := value_lipschitzWith hlip hmax hle
  have hAC : AbsolutelyContinuousOnInterval V a b :=
    (hV_lip.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
  rw [← hAC.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hAC.ae_differentiableAt] with α hα_diff hα_mem
  have hα_uIcc : α ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hα_mem
  have hV_deriv : HasDerivAt V (deriv V α) α := (hα_diff hα_uIcc).hasDerivAt
  have hf_deriv : HasDerivAt (fun t => f (x_star α) t)
      (deriv (fun t => f (x_star α) t) α) α := (hdiff α hα_uIcc).hasDerivAt
  have hle_ev : ∀ᶠ t in 𝓝 α, f (x_star α) t ≤ V t :=
    Filter.Eventually.of_forall fun t => hle (x_star α) t
  exact envelope_hasDerivAt (hmax α) hle_ev hV_deriv hf_deriv

end MilgromSegalIntegral

end EnvelopeTheorem

end
