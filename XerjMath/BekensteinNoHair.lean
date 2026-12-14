module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bekenstein No-Scalar-Hair Theorem

Formalization of Bekenstein's no-scalar-hair theorem for a static exterior
black-hole scalar field `φ : [r₀, ∞) → ℝ` satisfying the radial elliptic ODE
`-(Δ(r) φ'(r))' + w(r) V'(φ(r)) = 0` with horizon condition `Δ(r₀) = 0`,
positivity `Δ(r) > 0` and `w(r) > 0` for `r > r₀`, potential condition
`φ · V'(φ) ≥ 0`, and asymptotic decay `Δ(r) φ(r) φ'(r) → 0` as `r → ∞`.

Multiplying the ODE by `φ(r)` gives `(Δ φ φ')' = Δ (φ')² + w φ V'(φ) ≥ 0`
on `(r₀, ∞)`. Since `Δ φ φ'` vanishes at `r₀`, is continuous on `[r₀, ∞)`,
and tends to `0` at `∞`, monotonicity forces `Δ φ φ' ≡ 0` on `[r₀, ∞)`,
hence its derivative vanishes on `(r₀, ∞)`, yielding `φ'(r) = 0` for all
`r > r₀` (and `φ ≡ 0` on `[r₀, ∞)` if `φ(r) → 0` at infinity).
-/

@[expose] public section

namespace BekensteinNoHair

open Filter Set

private lemma flux_hasDerivAt {r₀ : ℝ} {φ φ' Δ w V' : ℝ → ℝ}
    (hφ : ∀ r ∈ Ici r₀, HasDerivAt φ (φ' r) r)
    (hODE : ∀ r ∈ Ici r₀, HasDerivAt (fun x => Δ x * φ' x) (w r * V' (φ r)) r)
    {r : ℝ} (hr : r ∈ Ici r₀) :
    HasDerivAt (fun x => Δ x * φ x * φ' x)
      (Δ r * (φ' r) ^ 2 + w r * (φ r * V' (φ r))) r := by
  have hmul := (hφ r hr).mul (hODE r hr)
  convert hmul using 1
  · ext x; dsimp; ring
  · ring

/-- Bekenstein's energy-like flux `F(r) = Δ(r) φ(r) φ'(r)` is monotone increasing
on `[r₀, ∞)` whenever `-(Δ φ')' + w V'(φ) = 0`, `Δ ≥ 0` and `w ≥ 0` on `(r₀, ∞)`,
and `y V'(y) ≥ 0`. -/
lemma flux_monotoneOn {r₀ : ℝ} {φ φ' Δ w V' : ℝ → ℝ}
    (hφ : ∀ r ∈ Ici r₀, HasDerivAt φ (φ' r) r)
    (hODE : ∀ r ∈ Ici r₀, HasDerivAt (fun x => Δ x * φ' x) (w r * V' (φ r)) r)
    (hΔ : ∀ r > r₀, 0 ≤ Δ r)
    (hw : ∀ r > r₀, 0 ≤ w r)
    (hV : ∀ y : ℝ, 0 ≤ y * V' y) :
    MonotoneOn (fun r => Δ r * φ r * φ' r) (Ici r₀) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici r₀)
  · intro r hr
    exact (flux_hasDerivAt hφ hODE hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    exact (flux_hasDerivAt hφ hODE (Ioi_subset_Ici_self hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    rw [(flux_hasDerivAt hφ hODE (Ioi_subset_Ici_self hr)).deriv]
    exact add_nonneg (mul_nonneg (hΔ r hr) (sq_nonneg _)) (mul_nonneg (hw r hr) (hV (φ r)))

/-- Since the flux `Δ(r) φ(r) φ'(r)` is monotone on `[r₀, ∞)`, vanishes at `r₀`,
and decays to `0` at `∞`, it vanishes identically on `[r₀, ∞)`. -/
lemma flux_eq_zero {r₀ : ℝ} {φ φ' Δ w V' : ℝ → ℝ}
    (hφ : ∀ r ∈ Ici r₀, HasDerivAt φ (φ' r) r)
    (hODE : ∀ r ∈ Ici r₀, HasDerivAt (fun x => Δ x * φ' x) (w r * V' (φ r)) r)
    (hΔ0 : Δ r₀ = 0)
    (hΔ : ∀ r > r₀, 0 < Δ r)
    (hw : ∀ r > r₀, 0 < w r)
    (hV : ∀ y : ℝ, 0 ≤ y * V' y)
    (h_decay : Tendsto (fun r => Δ r * φ r * φ' r) atTop (nhds 0)) :
    ∀ r ∈ Ici r₀, Δ r * φ r * φ' r = 0 := by
  have hmono := flux_monotoneOn hφ hODE
    (fun r hr => (hΔ r hr).le) (fun r hr => (hw r hr).le) hV
  intro r hr
  have h_lower : 0 ≤ Δ r * φ r * φ' r := by
    have h0 := hmono self_mem_Ici hr hr
    simpa [hΔ0] using h0
  have h_upper : Δ r * φ r * φ' r ≤ 0 := by
    apply ge_of_tendsto h_decay
    filter_upwards [eventually_ge_atTop r] with R hR
    exact hmono hr (le_trans hr hR) hR
  exact le_antisymm h_upper h_lower

/-- Bekenstein's no-scalar-hair theorem (gradient vanishing):
for any `C²`-regular exterior scalar field `φ : [r₀, ∞) → ℝ` satisfying
`-(Δ φ')' + w V'(φ) = 0`, `Δ(r₀) = 0`, `Δ > 0` and `w > 0` on `(r₀, ∞)`,
`y V'(y) ≥ 0`, and `Δ(r) φ(r) φ'(r) → 0` as `r → ∞`, we have `φ'(r) = 0`
for all `r > r₀` (and `φ(r) V'(φ(r)) = 0` for all `r > r₀`). -/
theorem scalar_hair_deriv_eq_zero {r₀ : ℝ} {φ φ' Δ w V' : ℝ → ℝ}
    (hφ : ∀ r ∈ Ici r₀, HasDerivAt φ (φ' r) r)
    (hODE : ∀ r ∈ Ici r₀, HasDerivAt (fun x => Δ x * φ' x) (w r * V' (φ r)) r)
    (hΔ0 : Δ r₀ = 0)
    (hΔ : ∀ r > r₀, 0 < Δ r)
    (hw : ∀ r > r₀, 0 < w r)
    (hV : ∀ y : ℝ, 0 ≤ y * V' y)
    (h_decay : Tendsto (fun r => Δ r * φ r * φ' r) atTop (nhds 0)) :
    ∀ r > r₀, φ' r = 0 := by
  have hF0 := flux_eq_zero hφ hODE hΔ0 hΔ hw hV h_decay
  intro r hr
  have h_ev : (fun x => Δ x * φ x * φ' x) =ᶠ[nhds r] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact hF0 x (Ioi_subset_Ici_self hx)
  have h_deriv0 : HasDerivAt (fun x => Δ x * φ x * φ' x) 0 r :=
    (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev
  have h_sum0 : Δ r * (φ' r) ^ 2 + w r * (φ r * V' (φ r)) = 0 :=
    (flux_hasDerivAt hφ hODE (Ioi_subset_Ici_self hr)).unique h_deriv0
  have h1 : 0 ≤ Δ r * (φ' r) ^ 2 := mul_nonneg (hΔ r hr).le (sq_nonneg _)
  have h2 : 0 ≤ w r * (φ r * V' (φ r)) := mul_nonneg (hw r hr).le (hV (φ r))
  have h_term1 : Δ r * (φ' r) ^ 2 = 0 := by linarith
  have h_sq : (φ' r) ^ 2 = 0 := (mul_eq_zero.mp h_term1).resolve_left (hΔ r hr).ne'
  exact sq_eq_zero_iff.mp h_sq

/-- Bekenstein's no-scalar-hair theorem (field vanishing):
under the hypotheses of `scalar_hair_deriv_eq_zero`, if additionally `φ(r) → 0`
as `r → ∞`, then `φ(r) = 0` for all `r ≥ r₀`. -/
theorem scalar_hair_eq_zero {r₀ : ℝ} {φ φ' Δ w V' : ℝ → ℝ}
    (hφ : ∀ r ∈ Ici r₀, HasDerivAt φ (φ' r) r)
    (hODE : ∀ r ∈ Ici r₀, HasDerivAt (fun x => Δ x * φ' x) (w r * V' (φ r)) r)
    (hΔ0 : Δ r₀ = 0)
    (hΔ : ∀ r > r₀, 0 < Δ r)
    (hw : ∀ r > r₀, 0 < w r)
    (hV : ∀ y : ℝ, 0 ≤ y * V' y)
    (h_decay : Tendsto (fun r => Δ r * φ r * φ' r) atTop (nhds 0))
    (hφ_inf : Tendsto φ atTop (nhds 0)) :
    ∀ r ∈ Ici r₀, φ r = 0 := by
  have h_deriv_zero := scalar_hair_deriv_eq_zero hφ hODE hΔ0 hΔ hw hV h_decay
  have h_mono : MonotoneOn φ (Ici r₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici r₀)
    · exact fun r hr => (hφ r hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      exact (hφ r (Ioi_subset_Ici_self hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hφ r (Ioi_subset_Ici_self hr)).deriv, h_deriv_zero r hr]
  have h_anti : AntitoneOn φ (Ici r₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici r₀)
    · exact fun r hr => (hφ r hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      exact (hφ r (Ioi_subset_Ici_self hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hφ r (Ioi_subset_Ici_self hr)).deriv, h_deriv_zero r hr]
  have h_const : ∀ x ∈ Ici r₀, ∀ y ∈ Ici r₀, φ x = φ y := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · exact le_antisymm (h_mono hx hy hxy) (h_anti hx hy hxy)
    · exact le_antisymm (h_anti hy hx hyx) (h_mono hy hx hyx)
  intro r hr
  have h_ev : Tendsto (fun _ : ℝ => φ r) atTop (nhds (φ r)) := tendsto_const_nhds
  have h_eq : (fun x => φ r) =ᶠ[atTop] φ := by
    filter_upwards [eventually_ge_atTop r₀] with x hx
    exact h_const r hr x hx
  exact tendsto_nhds_unique (h_ev.congr' h_eq) hφ_inf

end BekensteinNoHair

end
