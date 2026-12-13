module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lukacs's Proportion-Sum Independence Theorem

This file formalizes **Lukacs's theorem** (Eugene Lukacs, 1955) characterizing the Gamma
distribution via independence of the sum `X + Y` and the ratio `X / (X + Y)`:

1. **Forward direction (`lukacs_forward`)**: For independent `X ~ Gamma(α, β)` and
   `Y ~ Gamma(γ, β)` (`α, γ, β > 0`), the Jacobian change of variables `(u, v) ↦ (u v, u (1 - v))`
   factors the joint integral over `(0, ∞) × (0, ∞)` into the product of the `Gamma(α + γ, β)`
   integral for `U = X + Y` and the `Beta(α, γ)` integral for `V = X / (X + Y)`.
2. **Converse (`lukacs_converse`)**: If independent positive random variables `X, Y` have finite
   positive MGFs `φX, φY` on `(-δ, δ)` satisfying the MGF independence equations for `X + Y` and
   `X / (X + Y)` with `c = E[V] ∈ (0, 1)` and `c ^ 2 < d = E[V ^ 2] < c`, then `φX` and `φY` are
   the MGFs of `Gamma(α, β)` and `Gamma(γ, β)` with the **same** rate parameter `β > 0`.
-/

@[expose] public section

namespace LukacsIndependence

open Set MeasureTheory Real Topology

/-- Probability density function of `Gamma(α, β)` on `(0, ∞)` (shape `α > 0`, rate `β > 0`). -/
noncomputable def gammaPdf (α β x : ℝ) : ℝ :=
  β ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-β * x)

/-- Probability density function of `Beta(α, γ)` on `(0, 1)` (`α, γ > 0`). -/
noncomputable def betaPdf (α γ v : ℝ) : ℝ :=
  Real.Gamma (α + γ) / (Real.Gamma α * Real.Gamma γ) * v ^ (α - 1) * (1 - v) ^ (γ - 1)

/-- Pointwise Jacobian density factorization for `(u, v) ↦ (u * v, u * (1 - v))`:
`gammaPdf α β (u * v) * gammaPdf γ β (u * (1 - v)) * u = gammaPdf (α + γ) β u * betaPdf α γ v`. -/
theorem gamma_beta_density_factorization {α γ β u v : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β) (hu : 0 < u) (hv0 : 0 < v) (hv1 : v < 1) :
    gammaPdf α β (u * v) * gammaPdf γ β (u * (1 - v)) * u =
      gammaPdf (α + γ) β u * betaPdf α γ v := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  have hGα : Real.Gamma α ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  have hGγ : Real.Gamma γ ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hγ)
  have hGαγ : Real.Gamma (α + γ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (add_pos hα hγ))
  simp only [gammaPdf, betaPdf]
  rw [Real.mul_rpow (le_of_lt hu) (le_of_lt hv0),
    Real.mul_rpow (le_of_lt hu) (le_of_lt h1v),
    Real.rpow_add hβ]
  have hu_pow : u ^ (α - 1) * u ^ (γ - 1) * u = u ^ (α + γ - 1) := by
    calc
      u ^ (α - 1) * u ^ (γ - 1) * u
        = u ^ ((α - 1) + (γ - 1)) * u ^ (1 : ℝ) := by
            rw [Real.rpow_add hu, Real.rpow_one]
      _ = u ^ ((α - 1) + (γ - 1) + 1) := by rw [← Real.rpow_add hu]
      _ = u ^ (α + γ - 1) := by ring_nf
  have hexp : Real.exp (-β * (u * v)) * Real.exp (-β * (u * (1 - v))) = Real.exp (-β * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (β ^ α / Real.Gamma α * (u ^ (α - 1) * v ^ (α - 1)) * Real.exp (-β * (u * v))) *
        (β ^ γ / Real.Gamma γ * (u ^ (γ - 1) * (1 - v) ^ (γ - 1)) *
          Real.exp (-β * (u * (1 - v)))) * u
      = (β ^ α * β ^ γ) / (Real.Gamma α * Real.Gamma γ) *
          (u ^ (α - 1) * u ^ (γ - 1) * u) *
          (v ^ (α - 1) * (1 - v) ^ (γ - 1)) *
          (Real.exp (-β * (u * v)) * Real.exp (-β * (u * (1 - v)))) := by ring
    _ = (β ^ α * β ^ γ) / (Real.Gamma α * Real.Gamma γ) * u ^ (α + γ - 1) *
          (v ^ (α - 1) * (1 - v) ^ (γ - 1)) * Real.exp (-β * u) := by
          rw [hu_pow, hexp]
    _ = (β ^ α * β ^ γ / Real.Gamma (α + γ) * u ^ (α + γ - 1) * Real.exp (-β * u)) *
          (Real.Gamma (α + γ) / (Real.Gamma α * Real.Gamma γ) *
            v ^ (α - 1) * (1 - v) ^ (γ - 1)) := by
          field_simp [hGα, hGγ, hGαγ]

/-- **Lukacs's theorem (forward direction)**:
for `α, γ, β > 0` and any `h, k : ℝ → ℝ`, the 2D Lebesgue integral over `(0, ∞) × (0, ∞)`
of `h(x + y) * k(x / (x + y)) * f_{Gamma(α, β)}(x) * f_{Gamma(γ, β)}(y)` factors as the
product of the `Gamma(α + γ, β)` integral of `h` and the `Beta(α, γ)` integral of `k`. -/
theorem lukacs_forward {α γ β : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β)
    (h k : ℝ → ℝ) :
    (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        h (p.1 + p.2) * k (p.1 / (p.1 + p.2)) * gammaPdf α β p.1 * gammaPdf γ β p.2) =
      (∫ u in Ioi (0 : ℝ), h u * gammaPdf (α + γ) β u) *
        (∫ v in Ioo (0 : ℝ) 1, k v * betaPdf α γ v) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * p.2, p.1 * (1 - p.2))
  let s : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1
  have hs_meas : MeasurableSet s := measurableSet_Ioi.prod measurableSet_Ioo
  have h_img : Φ '' s = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo, Prod.exists, s, Φ]
    constructor
    · rintro ⟨u, v, ⟨hu, hv0, hv1⟩, hxy⟩
      have h1 : x = u * v := by simpa using congrArg Prod.fst hxy.symm
      have h2 : y = u * (1 - v) := by simpa using congrArg Prod.snd hxy.symm
      rw [h1, h2]
      exact ⟨mul_pos hu hv0, mul_pos hu (sub_pos.mpr hv1)⟩
    · rintro ⟨hx, hy⟩
      have hxy : 0 < x + y := add_pos hx hy
      refine ⟨x + y, x / (x + y), ⟨hxy, div_pos hx hxy, (div_lt_one hxy).mpr (by linarith)⟩, ?_⟩
      ext <;> dsimp
      · field_simp [ne_of_gt hxy]
      · field_simp [ne_of_gt hxy]; ring
  have h_inj : InjOn Φ s := by
    rintro ⟨u₁, v₁⟩ ⟨hu₁, _⟩ ⟨u₂, v₂⟩ ⟨hu₂, _⟩ heq
    have h1 : u₁ * v₁ = u₂ * v₂ := congrArg Prod.fst heq
    have h2 : u₁ * (1 - v₁) = u₂ * (1 - v₂) := congrArg Prod.snd heq
    have hu_eq : u₁ = u₂ := by linarith
    have hu₁_ne : u₁ ≠ 0 := ne_of_gt hu₁
    have hv_eq : v₁ = v₂ := mul_left_cancel₀ hu₁_ne (by rw [← hu_eq] at h1; exact h1)
    exact Prod.ext hu_eq hv_eq
  let Φ' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
    { toFun := fun d => (d.1 * p.2 + p.1 * d.2, d.1 * (1 - p.2) - p.1 * d.2)
      map_add' := fun d₁ d₂ => by ext <;> dsimp <;> ring
      map_smul' := fun c d => by ext <;> dsimp <;> ring
      cont := by fun_prop }
  have h_fderiv : ∀ p ∈ s, HasFDerivWithinAt Φ (Φ' p) s p := by
    intro ⟨u, v⟩ _
    let h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (u, v))).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (u, v)))
    let h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (u, v))).mul
      ((hasFDerivAt_const (1 : ℝ) (u, v)).sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (u, v))))
    have hprod := h1.prodMk h2
    refine hprod.hasFDerivWithinAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun d => Prod.ext ?_ ?_
    · simp [Φ', smul_eq_mul]; ring
    · simp [Φ', smul_eq_mul]; ring
  have h_det : ∀ p : ℝ × ℝ, (Φ' p).det = -p.1 := by
    intro ⟨u, v⟩
    rw [ContinuousLinearMap.det]
    have hmat : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (Φ' (u, v)).toLinearMap = !![v, u; 1 - v, -u] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
          Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr, Φ']
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), hmat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h_haar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    have hmp : (volume : Measure (Fin 2 → ℝ)).map e = volume :=
      (volume_preserving_finTwoArrow ℝ).map_eq
    rw [← hmp]
    infer_instance
  rw [← h_img]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs_meas h_fderiv h_inj]
  have h_congr : Set.EqOn
      (fun p : ℝ × ℝ => |(Φ' p).det| •
        (h ((Φ p).1 + (Φ p).2) * k ((Φ p).1 / ((Φ p).1 + (Φ p).2)) *
          gammaPdf α β (Φ p).1 * gammaPdf γ β (Φ p).2))
      (fun p : ℝ × ℝ => (h p.1 * gammaPdf (α + γ) β p.1) * (k p.2 * betaPdf α γ p.2)) s := by
    rintro ⟨u, v⟩ ⟨hu, hv0, hv1⟩
    dsimp only at hu hv0 hv1 ⊢
    have hu' : 0 < u := mem_Ioi.mp hu
    have h_abs : |(Φ' (u, v)).det| = u := by rw [h_det, abs_neg, abs_of_pos hu']
    have h_sum : (Φ (u, v)).1 + (Φ (u, v)).2 = u := by dsimp [Φ]; ring
    have h_rat : (Φ (u, v)).1 / ((Φ (u, v)).1 + (Φ (u, v)).2) = v := by
      rw [h_sum]; dsimp [Φ]; field_simp [ne_of_gt hu']
    have h_fac := gamma_beta_density_factorization hα hγ hβ hu' hv0 hv1
    rw [h_abs, h_rat, h_sum, smul_eq_mul]
    calc
      u * (h u * k v * gammaPdf α β (Φ (u, v)).1 * gammaPdf γ β (Φ (u, v)).2)
        = (h u * k v) * (gammaPdf α β (u * v) * gammaPdf γ β (u * (1 - v)) * u) := by
            dsimp [Φ]; ring
      _ = (h u * k v) * (gammaPdf (α + γ) β u * betaPdf α γ v) := by rw [h_fac]
      _ = (h u * gammaPdf (α + γ) β u) * (k v * betaPdf α γ v) := by ring
  rw [setIntegral_congr_fun hs_meas h_congr]
  exact setIntegral_prod_mul (fun u => h u * gammaPdf (α + γ) β u)
    (fun v => k v * betaPdf α γ v) (Ioi 0) (Ioo 0 1)

/-- **Lukacs's theorem (converse via MGFs / cumulant ODE)**:
suppose `φX, φY : ℝ → ℝ` are positive and twice differentiable on `Ioo (-δ) δ` (`δ > 0`) with
`φX 0 = 1`, `φY 0 = 1`, `0 < deriv φX t` on `Ioo (-δ) δ`, `0 < deriv φY 0`, and constants
`c ∈ (0, 1)` (`c = E[V]`) and `d : ℝ` with `c ^ 2 < d < c` (`d = E[V ^ 2]`) satisfying the
Lukacs MGF independence identities on `Ioo (-δ) δ`:
1. `deriv φX t * φY t = c * (deriv φX t * φY t + φX t * deriv φY t)`,
2. `deriv (deriv φX) t * φY t = d * (deriv (deriv φX) t * φY t + 2 * deriv φX t * deriv φY t + φX t * deriv (deriv φY) t)`.
Then there exist shape parameters `α, γ > 0` and a **common** rate parameter `β > 0` such that
for all `t ∈ Ioo (-δ) δ`, `t < β`, `φX t = (β / (β - t)) ^ α` and `φY t = (β / (β - t)) ^ γ`
(the MGFs of `Gamma(α, β)` and `Gamma(γ, β)`). -/
theorem lukacs_converse {δ c d : ℝ} (hδ : 0 < δ)
    (hc0 : 0 < c) (hc1 : c < 1) (hcd_lo : c ^ 2 < d) (hcd_hi : d < c)
    {φX φY : ℝ → ℝ}
    (hφX_pos : ∀ t ∈ Ioo (-δ) δ, 0 < φX t)
    (hφY_pos : ∀ t ∈ Ioo (-δ) δ, 0 < φY t)
    (hφX_0 : φX 0 = 1) (hφY_0 : φY 0 = 1)
    (hφX_diff : DifferentiableOn ℝ φX (Ioo (-δ) δ))
    (hφY_diff : DifferentiableOn ℝ φY (Ioo (-δ) δ))
    (hφX'_diff : DifferentiableOn ℝ (deriv φX) (Ioo (-δ) δ))
    (hφY'_diff : DifferentiableOn ℝ (deriv φY) (Ioo (-δ) δ))
    (hφX'_pos : ∀ t ∈ Ioo (-δ) δ, 0 < deriv φX t)
    (h_eq1 : ∀ t ∈ Ioo (-δ) δ,
      deriv φX t * φY t = c * (deriv φX t * φY t + φX t * deriv φY t))
    (h_eq2 : ∀ t ∈ Ioo (-δ) δ,
      deriv (deriv φX) t * φY t =
        d * (deriv (deriv φX) t * φY t + 2 * deriv φX t * deriv φY t +
          φX t * deriv (deriv φY) t)) :
    ∃ α γ β : ℝ, 0 < α ∧ 0 < γ ∧ 0 < β ∧
      ∀ t ∈ Ioo (-δ) δ, t < β ∧
        φX t = (β / (β - t)) ^ α ∧ φY t = (β / (β - t)) ^ γ := by
  let ψX : ℝ → ℝ := fun t => Real.log (φX t)
  let ψY : ℝ → ℝ := fun t => Real.log (φY t)
  let u : ℝ → ℝ := fun t => deriv φX t / φX t
  let v : ℝ → ℝ := fun t => deriv φY t / φY t
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have h_open : IsOpen (Ioo (-δ) δ) := isOpen_Ioo
  have h_pre : IsPreconnected (Ioo (-δ) δ) := (convex_Ioo (-δ) δ).isPreconnected
  have hu_pos : ∀ t ∈ Ioo (-δ) δ, 0 < u t :=
    fun t ht => div_pos (hφX'_pos t ht) (hφX_pos t ht)
  have hu_diff : DifferentiableOn ℝ u (Ioo (-δ) δ) := fun t ht =>
    ((hφX'_diff t ht).differentiableAt (h_open.mem_nhds ht)).div
      ((hφX_diff t ht).differentiableAt (h_open.mem_nhds ht)) (ne_of_gt (hφX_pos t ht)) |>.differentiableWithinAt
  have hv_diff : DifferentiableOn ℝ v (Ioo (-δ) δ) := fun t ht =>
    ((hφY'_diff t ht).differentiableAt (h_open.mem_nhds ht)).div
      ((hφY_diff t ht).differentiableAt (h_open.mem_nhds ht)) (ne_of_gt (hφY_pos t ht)) |>.differentiableWithinAt
  let κ : ℝ := (1 - c) / c
  have hκ_pos : 0 < κ := div_pos (sub_pos.mpr hc1) hc0
  have hv_eq : ∀ t ∈ Ioo (-δ) δ, v t = κ * u t := by
    intro t ht
    have h1 := h_eq1 t ht
    have hX : φX t ≠ 0 := ne_of_gt (hφX_pos t ht)
    have hY : φY t ≠ 0 := ne_of_gt (hφY_pos t ht)
    have hc_ne : c ≠ 0 := ne_of_gt hc0
    dsimp [u, v, κ]
    field_simp [hX, hY, hc_ne]
    linarith
  have hv'_eq : ∀ t ∈ Ioo (-δ) δ, deriv v t = κ * deriv u t := by
    intro t ht
    have h_ev : v =ᶠ[𝓝 t] fun s => κ * u s := by
      filter_upwards [h_open.mem_nhds ht] with s hs
      exact hv_eq s hs
    rw [h_ev.deriv_eq, deriv_const_mul _ ((hu_diff t ht).differentiableAt (h_open.mem_nhds ht))]
  have hu_deriv : ∀ t ∈ Ioo (-δ) δ,
      deriv u t = deriv (deriv φX) t / φX t - (u t) ^ 2 := by
    intro t ht
    have hX : φX t ≠ 0 := ne_of_gt (hφX_pos t ht)
    have h1 : HasDerivAt φX (deriv φX t) t :=
      ((hφX_diff t ht).differentiableAt (h_open.mem_nhds ht)).hasDerivAt
    have h2 : HasDerivAt (deriv φX) (deriv (deriv φX) t) t :=
      ((hφX'_diff t ht).differentiableAt (h_open.mem_nhds ht)).hasDerivAt
    have hd := (h2.div h1 hX).deriv
    change deriv u t = _ at hd
    rw [hd]
    dsimp [u]
    field_simp [hX]
  have hv_deriv : ∀ t ∈ Ioo (-δ) δ,
      deriv v t = deriv (deriv φY) t / φY t - (v t) ^ 2 := by
    intro t ht
    have hY : φY t ≠ 0 := ne_of_gt (hφY_pos t ht)
    have h1 : HasDerivAt φY (deriv φY t) t :=
      ((hφY_diff t ht).differentiableAt (h_open.mem_nhds ht)).hasDerivAt
    have h2 : HasDerivAt (deriv φY) (deriv (deriv φY) t) t :=
      ((hφY'_diff t ht).differentiableAt (h_open.mem_nhds ht)).hasDerivAt
    have hd := (h2.div h1 hY).deriv
    change deriv v t = _ at hd
    rw [hd]
    dsimp [v]
    field_simp [hY]
  let r : ℝ := (d - c ^ 2) / (c * (c - d))
  have hr_pos : 0 < r :=
    div_pos (sub_pos.mpr hcd_lo) (mul_pos hc0 (sub_pos.mpr hcd_hi))
  have hu_ode : ∀ t ∈ Ioo (-δ) δ, deriv u t = r * (u t) ^ 2 := by
    intro t ht
    have h2 := h_eq2 t ht
    have hX : φX t ≠ 0 := ne_of_gt (hφX_pos t ht)
    have hY : φY t ≠ 0 := ne_of_gt (hφY_pos t ht)
    have h_div : deriv (deriv φX) t / φX t =
        d * (deriv (deriv φX) t / φX t + 2 * (u t * v t) + deriv (deriv φY) t / φY t) := by
      have h_mul := congrArg (· / (φX t * φY t)) h2
      dsimp [u, v]
      field_simp [hX, hY] at h_mul ⊢
      linarith
    have hX2 : deriv (deriv φX) t / φX t = deriv u t + (u t) ^ 2 := by
      linarith [hu_deriv t ht]
    have hY2 : deriv (deriv φY) t / φY t = deriv v t + (v t) ^ 2 := by
      linarith [hv_deriv t ht]
    rw [hX2, hY2, hv_eq t ht, hv'_eq t ht] at h_div
    have hcd_ne : c - d ≠ 0 := ne_of_gt (sub_pos.mpr hcd_hi)
    have hc_ne : c ≠ 0 := ne_of_gt hc0
    dsimp [r, κ] at h_div ⊢
    field_simp [hc_ne, hcd_ne] at h_div ⊢
    linarith
  have hu_inv_const : ∀ t ∈ Ioo (-δ) δ, (u t)⁻¹ + r * t = (u 0)⁻¹ := by
    let g : ℝ → ℝ := fun t => (u t)⁻¹ + r * t
    have hg_diff : DifferentiableOn ℝ g (Ioo (-δ) δ) := fun t ht =>
      (((hu_diff t ht).differentiableAt (h_open.mem_nhds ht)).inv
        (ne_of_gt (hu_pos t ht))).add ((differentiableAt_id).const_mul r) |>.differentiableWithinAt
    have hg_deriv : ∀ t ∈ Ioo (-δ) δ, deriv g t = 0 := by
      intro t ht
      have hu_at : HasDerivAt u (deriv u t) t :=
        ((hu_diff t ht).differentiableAt (h_open.mem_nhds ht)).hasDerivAt
      have h_inv : HasDerivAt (fun s => (u s)⁻¹) (-(deriv u t) / (u t) ^ 2) t :=
        hu_at.inv (ne_of_gt (hu_pos t ht))
      have h_lin : HasDerivAt (fun s => r * s) r t := by
        simpa using (hasDerivAt_id t).const_mul r
      have hg_at := (h_inv.add h_lin).deriv
      change deriv g t = _ at hg_at
      rw [hg_at, hu_ode t ht]
      have hu_ne : u t ≠ 0 := ne_of_gt (hu_pos t ht)
      field_simp [hu_ne]
      ring
    intro t ht
    have h_const := h_open.is_const_of_deriv_eq_zero h_pre hg_diff hg_deriv ht h0_mem
    simpa [g] using h_const
  let α : ℝ := 1 / r
  let γ : ℝ := κ * α
  let β : ℝ := (r * u 0)⁻¹
  have hα_pos : 0 < α := one_div_pos.mpr hr_pos
  have hγ_pos : 0 < γ := mul_pos hκ_pos hα_pos
  have hu0_pos : 0 < u 0 := hu_pos 0 h0_mem
  have hβ_pos : 0 < β := inv_pos.mpr (mul_pos hr_pos hu0_pos)
  refine ⟨α, γ, β, hα_pos, hγ_pos, hβ_pos, fun t ht => ?_⟩
  have hinv := hu_inv_const t ht
  have hut_pos : 0 < u t := hu_pos t ht
  have h_sub_pos : 0 < (u 0)⁻¹ - r * t := by
    have : (u 0)⁻¹ - r * t = (u t)⁻¹ := by linarith
    rw [this]
    exact inv_pos.mpr hut_pos
  have ht_lt_β : t < β := by
    have h1 : r * t < (u 0)⁻¹ := sub_pos.mp h_sub_pos
    have h2 : t < (u 0)⁻¹ / r := (lt_div_iff₀' hr_pos).mpr h1
    simpa [β, div_eq_mul_inv, mul_inv_rev, mul_comm] using h2
  have hu_formula : ∀ s ∈ Ioo (-δ) δ, u s = α / (β - s) := by
    intro s hs
    have hinv_s := hu_inv_const s hs
    have hus_ne : u s ≠ 0 := ne_of_gt (hu_pos s hs)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hu0_ne : u 0 ≠ 0 := ne_of_gt hu0_pos
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    have h_pos_s : 0 < (u 0)⁻¹ - r * s := by
      have : (u 0)⁻¹ - r * s = (u s)⁻¹ := by linarith
      rw [this]
      exact inv_pos.mpr (hu_pos s hs)
    have hs_lt_β : s < β := by
      have h1 : r * s < (u 0)⁻¹ := sub_pos.mp h_pos_s
      have h2 : s < (u 0)⁻¹ / r := (lt_div_iff₀' hr_pos).mpr h1
      simpa [β, div_eq_mul_inv, mul_inv_rev, mul_comm] using h2
    have hβs_ne : β - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs_lt_β)
    have h_inv_eq : (u s)⁻¹ = (β - s) / α := by
      rw [show (u s)⁻¹ = (u 0)⁻¹ - r * s by linarith]
      dsimp [α, β]
      field_simp [hr_ne, hu0_ne]
    rw [← inv_inv (u s), h_inv_eq, inv_div]
  have hψX_eq : ψX t = -α * Real.log (1 - t / β) := by
    let F : ℝ → ℝ := fun s => ψX s + α * Real.log (1 - s / β)
    have hF_diff : DifferentiableOn ℝ F (Ioo (-δ) δ) := by
      intro s hs
      have hs_lt_β : s < β := by
        have hinv_s := hu_inv_const s hs
        have h_pos_s : 0 < (u 0)⁻¹ - r * s := by
          have : (u 0)⁻¹ - r * s = (u s)⁻¹ := by linarith
          rw [this]
          exact inv_pos.mpr (hu_pos s hs)
        have h1 : r * s < (u 0)⁻¹ := sub_pos.mp h_pos_s
        have h2 : s < (u 0)⁻¹ / r := (lt_div_iff₀' hr_pos).mpr h1
        simpa [β, div_eq_mul_inv, mul_inv_rev, mul_comm] using h2
      have h1s : 1 - s / β ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_one hβ_pos).mpr hs_lt_β))
      have hψs : DifferentiableAt ℝ ψX s :=
        ((hφX_diff s hs).differentiableAt (h_open.mem_nhds hs)).log (ne_of_gt (hφX_pos s hs))
      have hlogs : DifferentiableAt ℝ (fun x => Real.log (1 - x / β)) s :=
        ((differentiableAt_id.div_const β).const_sub 1).log h1s
      exact (hψs.add (hlogs.const_mul α)).differentiableWithinAt
    have hF_deriv : ∀ s ∈ Ioo (-δ) δ, deriv F s = 0 := by
      intro s hs
      have hs_lt_β : s < β := by
        have hinv_s := hu_inv_const s hs
        have h_pos_s : 0 < (u 0)⁻¹ - r * s := by
          have : (u 0)⁻¹ - r * s = (u s)⁻¹ := by linarith
          rw [this]
          exact inv_pos.mpr (hu_pos s hs)
        have h1 : r * s < (u 0)⁻¹ := sub_pos.mp h_pos_s
        have h2 : s < (u 0)⁻¹ / r := (lt_div_iff₀' hr_pos).mpr h1
        simpa [β, div_eq_mul_inv, mul_inv_rev, mul_comm] using h2
      have h1s : 1 - s / β ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_one hβ_pos).mpr hs_lt_β))
      have hφs : HasDerivAt φX (deriv φX s) s :=
        ((hφX_diff s hs).differentiableAt (h_open.mem_nhds hs)).hasDerivAt
      have hψs : HasDerivAt ψX (u s) s := hφs.log (ne_of_gt (hφX_pos s hs))
      have hlin : HasDerivAt (fun x => 1 - x / β) (-β⁻¹) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const β) using 1
        · ext x; simp [div_eq_mul_inv]
        · ring
      have hlog : HasDerivAt (fun x => Real.log (1 - x / β)) ((-β⁻¹) / (1 - s / β)) s :=
        hlin.log h1s
      have hFat := (hψs.add (hlog.const_mul α)).deriv
      change deriv F s = _ at hFat
      rw [hFat, hu_formula s hs]
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
      have hβs_ne : β - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs_lt_β)
      field_simp [hβ_ne, hβs_ne, h1s]
      ring
    have h_const := h_open.is_const_of_deriv_eq_zero h_pre hF_diff hF_deriv ht h0_mem
    have hF0 : F 0 = 0 := by simp [F, ψX, hφX_0]
    rw [hF0] at h_const
    linarith
  have hψY_eq : ψY t = -γ * Real.log (1 - t / β) := by
    let G : ℝ → ℝ := fun s => ψY s - κ * ψX s
    have hG_diff : DifferentiableOn ℝ G (Ioo (-δ) δ) := fun s hs =>
      (((hφY_diff s hs).differentiableAt (h_open.mem_nhds hs)).log
        (ne_of_gt (hφY_pos s hs))).sub
        ((((hφX_diff s hs).differentiableAt (h_open.mem_nhds hs)).log
          (ne_of_gt (hφX_pos s hs))).const_mul κ) |>.differentiableWithinAt
    have hG_deriv : ∀ s ∈ Ioo (-δ) δ, deriv G s = 0 := by
      intro s hs
      have hφXs : HasDerivAt φX (deriv φX s) s :=
        ((hφX_diff s hs).differentiableAt (h_open.mem_nhds hs)).hasDerivAt
      have hφYs : HasDerivAt φY (deriv φY s) s :=
        ((hφY_diff s hs).differentiableAt (h_open.mem_nhds hs)).hasDerivAt
      have hG_at := ((hφYs.log (ne_of_gt (hφY_pos s hs))).sub
        ((hφXs.log (ne_of_gt (hφX_pos s hs))).const_mul κ)).deriv
      change deriv G s = _ at hG_at
      rw [hG_at]
      change v s - κ * u s = 0
      rw [hv_eq s hs, sub_self]
    have h_const := h_open.is_const_of_deriv_eq_zero h_pre hG_diff hG_deriv ht h0_mem
    have hG0 : G 0 = 0 := by simp [G, ψX, ψY, hφX_0, hφY_0]
    rw [hG0] at h_const
    have hψY_κ : ψY t = κ * ψX t := sub_eq_zero.mp h_const
    rw [hψY_κ, hψX_eq]
    dsimp [γ]
    ring
  have h1t_pos : 0 < 1 - t / β := sub_pos.mpr ((div_lt_one hβ_pos).mpr ht_lt_β)
  have h_base : β / (β - t) = (1 - t / β)⁻¹ := by
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    have hβt_ne : β - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht_lt_β)
    field_simp [hβ_ne, hβt_ne]
  refine ⟨ht_lt_β, ?_, ?_⟩
  · calc
      φX t = Real.exp (ψX t) := (Real.exp_log (hφX_pos t ht)).symm
      _ = Real.exp (-α * Real.log (1 - t / β)) := by rw [hψX_eq]
      _ = (1 - t / β) ^ (-α) := by rw [Real.rpow_def_of_pos h1t_pos]; ring_nf
      _ = (β / (β - t)) ^ α := by rw [h_base, Real.inv_rpow (le_of_lt h1t_pos), Real.rpow_neg (le_of_lt h1t_pos)]
  · calc
      φY t = Real.exp (ψY t) := (Real.exp_log (hφY_pos t ht)).symm
      _ = Real.exp (-γ * Real.log (1 - t / β)) := by rw [hψY_eq]
      _ = (1 - t / β) ^ (-γ) := by rw [Real.rpow_def_of_pos h1t_pos]; ring_nf
      _ = (β / (β - t)) ^ γ := by rw [h_base, Real.inv_rpow (le_of_lt h1t_pos), Real.rpow_neg (le_of_lt h1t_pos)]

end LukacsIndependence
