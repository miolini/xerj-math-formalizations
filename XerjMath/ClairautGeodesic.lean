module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace ClairautGeodesic

open Real Matrix

/-- Parameterization of a surface of revolution `X(u, θ) = (r(u) cos θ, r(u) sin θ, z(u))`. -/
noncomputable def surfRev (r z : ℝ → ℝ) (u θ : ℝ) : Fin 3 → ℝ :=
  ![r u * cos θ, r u * sin θ, z u]

/-- Partial derivative `∂X/∂u` along the meridian. -/
noncomputable def tangentU (r' z' : ℝ → ℝ) (u θ : ℝ) : Fin 3 → ℝ :=
  ![r' u * cos θ, r' u * sin θ, z' u]

/-- Partial derivative `∂X/∂θ` along the parallel. -/
noncomputable def tangentTheta (r : ℝ → ℝ) (u θ : ℝ) : Fin 3 → ℝ :=
  ![-r u * sin θ, r u * cos θ, 0]

lemma tangentU_dot_tangentTheta (r r' z' : ℝ → ℝ) (u θ : ℝ) :
    tangentU r' z' u θ ⬝ᵥ tangentTheta r u θ = 0 := by
  simp [tangentU, tangentTheta, dotProduct, Fin.sum_univ_three]
  ring

lemma tangentU_dot_self (r' z' : ℝ → ℝ) (u θ : ℝ)
    (h_arc : r' u ^ 2 + z' u ^ 2 = 1) :
    tangentU r' z' u θ ⬝ᵥ tangentU r' z' u θ = 1 := by
  calc tangentU r' z' u θ ⬝ᵥ tangentU r' z' u θ
      = r' u ^ 2 * (cos θ ^ 2 + sin θ ^ 2) + z' u ^ 2 := by
        simp only [tangentU, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
    _ = r' u ^ 2 * 1 + z' u ^ 2 := by rw [cos_sq_add_sin_sq]
    _ = 1 := by linarith

lemma tangentTheta_dot_self (r : ℝ → ℝ) (u θ : ℝ) :
    tangentTheta r u θ ⬝ᵥ tangentTheta r u θ = r u ^ 2 := by
  calc tangentTheta r u θ ⬝ᵥ tangentTheta r u θ
      = r u ^ 2 * (sin θ ^ 2 + cos θ ^ 2) := by
        simp only [tangentTheta, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
    _ = r u ^ 2 * 1 := by rw [sin_sq_add_cos_sq]
    _ = r u ^ 2 := mul_one _

/-- Velocity `γ'(s)` of `γ(s) = surfRev r z (u s) (θ s)` equals
`u'(s) • tangentU + θ'(s) • tangentTheta`. -/
lemma hasDerivAt_curve {r r' z z' u θ : ℝ → ℝ} {u' θ' s : ℝ}
    (hr : HasDerivAt r (r' (u s)) (u s)) (hz : HasDerivAt z (z' (u s)) (u s))
    (hu : HasDerivAt u u' s) (hθ : HasDerivAt θ θ' s) (i : Fin 3) :
    HasDerivAt (fun t => surfRev r z (u t) (θ t) i)
      ((u' • tangentU r' z' (u s) (θ s) + θ' • tangentTheta r (u s) (θ s)) i) s := by
  have hru := hr.comp s hu
  have hzu := hz.comp s hu
  have hcos := (hasDerivAt_cos (θ s)).comp s hθ
  have hsin := (hasDerivAt_sin (θ s)).comp s hθ
  fin_cases i
  · refine (hru.mul hcos).congr_deriv ?_
    simp [tangentU, tangentTheta]
    ring
  · refine (hru.mul hsin).congr_deriv ?_
    simp [tangentU, tangentTheta]
    ring
  · refine hzu.congr_deriv ?_
    simp [tangentU, tangentTheta, mul_comm]

/-- Clean ODE form of `d/ds (r(u(s))^2 * θ'(s)) = γ''(s) ⬝ᵥ tangentTheta(u(s), θ(s))`
given the second derivative `γ''(s)` of `γ(s) = surfRev r z (u s) (θ s)`. -/
lemma hasDerivAt_clairaut_qty_eq_accel_dot {r r' z' u θ : ℝ → ℝ}
    {γ' γ'' : ℝ → Fin 3 → ℝ} {u' θ' : ℝ → ℝ} {s : ℝ}
    (hr : ∀ t, HasDerivAt r (r' (u t)) (u t))
    (hu : ∀ t, HasDerivAt u (u' t) t)
    (hθ : ∀ t, HasDerivAt θ (θ' t) t)
    (hγ' : ∀ t i, γ' t i = (u' t • tangentU r' z' (u t) (θ t) +
      θ' t • tangentTheta r (u t) (θ t)) i)
    (hγ'' : ∀ i, HasDerivAt (fun t => γ' t i) (γ'' s i) s) :
    HasDerivAt (fun t => r (u t) ^ 2 * θ' t) (γ'' s ⬝ᵥ tangentTheta r (u s) (θ s)) s := by
  have heq : (fun t => r (u t) ^ 2 * θ' t) =
      fun t => γ' t ⬝ᵥ tangentTheta r (u t) (θ t) := by
    ext t
    rw [show γ' t = u' t • tangentU r' z' (u t) (θ t) + θ' t • tangentTheta r (u t) (θ t) from
      funext (hγ' t)]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, tangentU_dot_tangentTheta,
      tangentTheta_dot_self]
    ring
  rw [heq]
  have h_tθ : ∀ i : Fin 3, HasDerivAt (fun t => tangentTheta r (u t) (θ t) i)
      (![-(r' (u s) * u' s * sin (θ s) + r (u s) * (cos (θ s) * θ' s)),
        r' (u s) * u' s * cos (θ s) + r (u s) * (-sin (θ s) * θ' s), 0] i) s := by
    intro i
    have hru := (hr s).comp s (hu s)
    have hcos := (hasDerivAt_cos (θ s)).comp s (hθ s)
    have hsin := (hasDerivAt_sin (θ s)).comp s (hθ s)
    fin_cases i
    · refine ((hru.neg.mul hsin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · simp [tangentTheta]
      · simp; ring
    · refine ((hru.mul hcos).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · simp [tangentTheta]
      · simp
    · simpa [tangentTheta] using hasDerivAt_const s (0 : ℝ)
  have hdot : HasDerivAt (fun t => γ' t ⬝ᵥ tangentTheta r (u t) (θ t))
      (∑ i : Fin 3, (γ'' s i * tangentTheta r (u s) (θ s) i +
        γ' s i * (![-(r' (u s) * u' s * sin (θ s) + r (u s) * (cos (θ s) * θ' s)),
          r' (u s) * u' s * cos (θ s) + r (u s) * (-sin (θ s) * θ' s), 0] i))) s := by
    simp only [dotProduct]
    exact HasDerivAt.fun_sum fun i _ => (hγ'' i).mul (h_tθ i)
  refine hdot.congr_deriv ?_
  have h_orth : ∑ i : Fin 3, γ' s i *
      (![-(r' (u s) * u' s * sin (θ s) + r (u s) * (cos (θ s) * θ' s)),
        r' (u s) * u' s * cos (θ s) + r (u s) * (-sin (θ s) * θ' s), 0] i) = 0 := by
    simp only [Fin.sum_univ_three, hγ' s, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tangentU, tangentTheta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [Finset.sum_add_distrib, h_orth, add_zero]
  rfl

/-- **Clairaut's theorem (forward direction: geodesic implies constant `r² θ'`)**:
If `γ(s) = surfRev r z (u s) (θ s)` is a geodesic on the surface of revolution
(i.e. `γ''(s) ⊥ T_{γ(s)} S`, specifically `γ''(s) ⬝ᵥ tangentTheta(u(s), θ(s)) = 0` for all `s`),
then `r(u(s))^2 * θ'(s)` is constant along `γ`.
Moreover, if `sin ψ` is the sine of the angle between `γ'(s)` and the meridian `tangentU`
(so `γ'(s) ⬝ᵥ (r(u(s))⁻¹ • tangentTheta) = sin ψ`), then `r(u(s)) * sin ψ = r(u(s))^2 * θ'(s)`
is constant. -/
theorem clairaut_theorem_forward {r r' z' u θ : ℝ → ℝ}
    {γ' γ'' : ℝ → Fin 3 → ℝ} {u' θ' : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (r' (u t)) (u t))
    (hu : ∀ t, HasDerivAt u (u' t) t)
    (hθ : ∀ t, HasDerivAt θ (θ' t) t)
    (hγ' : ∀ t i, γ' t i = (u' t • tangentU r' z' (u t) (θ t) +
      θ' t • tangentTheta r (u t) (θ t)) i)
    (hγ'' : ∀ t i, HasDerivAt (fun s => γ' s i) (γ'' t i) t)
    (hgeod_θ : ∀ t, γ'' t ⬝ᵥ tangentTheta r (u t) (θ t) = 0)
    (s₁ s₂ : ℝ) :
    r (u s₁) ^ 2 * θ' s₁ = r (u s₂) ^ 2 * θ' s₂ := by
  have hderiv : ∀ t, HasDerivAt (fun s => r (u s) ^ 2 * θ' s) 0 t := by
    intro t
    have h := hasDerivAt_clairaut_qty_eq_accel_dot hr hu hθ hγ' (hγ'' t)
    rwa [hgeod_θ t] at h
  exact is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) s₁ s₂

/-- Relation between Clairaut's angle `ψ` (angle between `γ'` and the meridian `tangentU`)
and `r(u)^2 * θ'`: if `γ'(s) ⬝ᵥ tangentTheta = r(u(s)) * sin ψ`, then
`r(u(s)) * sin ψ = r(u(s))^2 * θ'(s)`. -/
theorem clairaut_angle_formula {r r' z' : ℝ → ℝ} {u θ u' θ' : ℝ → ℝ}
    {γ' : ℝ → Fin 3 → ℝ} {ψ : ℝ → ℝ} (s : ℝ)
    (hγ' : ∀ i, γ' s i = (u' s • tangentU r' z' (u s) (θ s) +
      θ' s • tangentTheta r (u s) (θ s)) i)
    (hψ : γ' s ⬝ᵥ tangentTheta r (u s) (θ s) = r (u s) * sin (ψ s)) :
    r (u s) * sin (ψ s) = r (u s) ^ 2 * θ' s := by
  rw [← hψ, show γ' s = u' s • tangentU r' z' (u s) (θ s) + θ' s • tangentTheta r (u s) (θ s)
    from funext hγ', add_dotProduct, smul_dotProduct, smul_dotProduct,
    tangentU_dot_tangentTheta, tangentTheta_dot_self]
  ring

/-- **Clairaut's theorem (converse for non-parallel unit-speed curves)**:
If `γ(s) = surfRev r z (u s) (θ s)` is unit-speed (`(u')^2 + r(u)^2 (θ')^2 = 1` with
`(r' u)^2 + (z' u)^2 = 1`), `r(u(s))^2 * θ'(s)` is constant, and `u'(s) ≠ 0` (the curve is
not along a parallel), then `γ''(s) ⊥ T_{γ(s)} S` (both `γ''(s) ⬝ᵥ tangentTheta = 0` and
`γ''(s) ⬝ᵥ tangentU = 0`). -/
theorem clairaut_theorem_converse {r r' z' u θ : ℝ → ℝ}
    {γ' γ'' : ℝ → Fin 3 → ℝ} {u' θ' : ℝ → ℝ} {c s : ℝ}
    (hr : ∀ t, HasDerivAt r (r' (u t)) (u t))
    (hu : ∀ t, HasDerivAt u (u' t) t)
    (hθ : ∀ t, HasDerivAt θ (θ' t) t)
    (hγ' : ∀ t i, γ' t i = (u' t • tangentU r' z' (u t) (θ t) +
      θ' t • tangentTheta r (u t) (θ t)) i)
    (hγ'' : ∀ i, HasDerivAt (fun t => γ' t i) (γ'' s i) s)
    (h_arc : ∀ t, r' (u t) ^ 2 + z' (u t) ^ 2 = 1)
    (h_unit : ∀ t, u' t ^ 2 + r (u t) ^ 2 * θ' t ^ 2 = 1)
    (h_const : ∀ t, r (u t) ^ 2 * θ' t = c)
    (hu_ne : u' s ≠ 0) :
    γ'' s ⬝ᵥ tangentTheta r (u s) (θ s) = 0 ∧
      γ'' s ⬝ᵥ tangentU r' z' (u s) (θ s) = 0 := by
  have hθ_deriv := hasDerivAt_clairaut_qty_eq_accel_dot hr hu hθ hγ' hγ''
  have h_const_deriv : HasDerivAt (fun t => r (u t) ^ 2 * θ' t) 0 s := by
    simpa [h_const] using hasDerivAt_const s c
  have h_geod_θ : γ'' s ⬝ᵥ tangentTheta r (u s) (θ s) = 0 :=
    hθ_deriv.unique h_const_deriv
  have h_speed_const : ∀ t, γ' t ⬝ᵥ γ' t = 1 := by
    intro t
    rw [show γ' t = u' t • tangentU r' z' (u t) (θ t) + θ' t • tangentTheta r (u t) (θ t)
      from funext (hγ' t)]
    have h_orth : tangentTheta r (u t) (θ t) ⬝ᵥ tangentU r' z' (u t) (θ t) = 0 := by
      rw [dotProduct_comm, tangentU_dot_tangentTheta]
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      tangentU_dot_self r' z' (u t) (θ t) (h_arc t), h_orth,
      tangentU_dot_tangentTheta r r' z' (u t) (θ t), tangentTheta_dot_self]
    nlinarith [h_unit t]
  have h_dot_deriv : HasDerivAt (fun t => γ' t ⬝ᵥ γ' t) (2 * (γ'' s ⬝ᵥ γ' s)) s := by
    have hd : HasDerivAt (fun t => ∑ i : Fin 3, γ' t i * γ' t i)
        (∑ i : Fin 3, (γ'' s i * γ' s i + γ' s i * γ'' s i)) s :=
      HasDerivAt.fun_sum fun i _ => (hγ'' i).mul (hγ'' i)
    refine hd.congr_deriv ?_
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have h_zero_deriv : HasDerivAt (fun t => γ' t ⬝ᵥ γ' t) 0 s := by
    simpa [h_speed_const] using hasDerivAt_const s (1 : ℝ)
  have h_accel_perp_vel : γ'' s ⬝ᵥ γ' s = 0 := by
    have := h_dot_deriv.unique h_zero_deriv
    linarith
  have h_expand : γ'' s ⬝ᵥ γ' s =
      u' s * (γ'' s ⬝ᵥ tangentU r' z' (u s) (θ s)) +
        θ' s * (γ'' s ⬝ᵥ tangentTheta r (u s) (θ s)) := by
    rw [show γ' s = u' s • tangentU r' z' (u s) (θ s) + θ' s • tangentTheta r (u s) (θ s)
      from funext (hγ' s), dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp [smul_eq_mul]
  rw [h_expand, h_geod_θ, mul_zero, add_zero] at h_accel_perp_vel
  have h_geod_u : γ'' s ⬝ᵥ tangentU r' z' (u s) (θ s) = 0 :=
    (mul_eq_zero.mp h_accel_perp_vel).resolve_left hu_ne
  exact ⟨h_geod_θ, h_geod_u⟩

end ClairautGeodesic
