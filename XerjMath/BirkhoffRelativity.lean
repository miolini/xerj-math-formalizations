module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace BirkhoffRelativity

open Real

/-- Partial derivative with respect to coordinate `k : Fin 4` (`0 ↦ t, 1 ↦ r, 2 ↦ θ, 3 ↦ φ`). -/
noncomputable def partialCoord (F : ℝ → ℝ → ℝ → ℝ → ℝ) (k : Fin 4) (t r θ φ : ℝ) : ℝ :=
  match k with
  | 0 => deriv (fun s => F s r θ φ) t
  | 1 => deriv (fun s => F t s θ φ) r
  | 2 => deriv (fun s => F t r s φ) θ
  | 3 => deriv (fun s => F t r θ s) φ

/-- General spherically symmetric 4D Lorentzian metric in curvature coordinates
`(t, r, θ, φ)`:
`ds² = -exp(2 α(t, r)) dt² + exp(2 β(t, r)) dr² + r² dθ² + r² sin²θ dφ²`. -/
noncomputable def metric (α β : ℝ → ℝ → ℝ) (μ ν : Fin 4) (t r θ _φ : ℝ) : ℝ :=
  if μ = ν then
    match μ with
    | 0 => -Real.exp (2 * α t r)
    | 1 => Real.exp (2 * β t r)
    | 2 => r ^ 2
    | 3 => r ^ 2 * (Real.sin θ) ^ 2
  else 0

/-- Inverse metric `g^{μν}` for the spherically symmetric metric. -/
noncomputable def invMetric (α β : ℝ → ℝ → ℝ) (μ ν : Fin 4) (t r θ _φ : ℝ) : ℝ :=
  if μ = ν then
    match μ with
    | 0 => -Real.exp (-2 * α t r)
    | 1 => Real.exp (-2 * β t r)
    | 2 => (r ^ 2)⁻¹
    | 3 => (r ^ 2 * (Real.sin θ) ^ 2)⁻¹
  else 0

/-- Christoffel symbols of the second kind `Γ^λ_{μν}` computed from `metric α β` and
`invMetric α β`. -/
noncomputable def christoffel (α β : ℝ → ℝ → ℝ) (lam μ ν : Fin 4) (t r θ φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ sig : Fin 4,
    invMetric α β lam sig t r θ φ *
      (partialCoord (metric α β ν sig) μ t r θ φ +
        partialCoord (metric α β μ sig) ν t r θ φ -
        partialCoord (metric α β μ ν) sig t r θ φ)

/-- Ricci curvature tensor `R_{μν}` computed from the Christoffel symbols. -/
noncomputable def ricci (α β : ℝ → ℝ → ℝ) (μ ν : Fin 4) (t r θ φ : ℝ) : ℝ :=
  (∑ lam : Fin 4,
    (partialCoord (christoffel α β lam μ ν) lam t r θ φ -
      partialCoord (christoffel α β lam μ lam) ν t r θ φ)) +
  ∑ lam : Fin 4, ∑ sig : Fin 4,
    (christoffel α β lam lam sig t r θ φ * christoffel α β sig μ ν t r θ φ -
      christoffel α β lam ν sig t r θ φ * christoffel α β sig μ lam t r θ φ)

/-- Ricci scalar `R = g^{μν} R_{μν}`. -/
noncomputable def ricciScalar (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, invMetric α β μ ν t r θ φ * ricci α β μ ν t r θ φ

/-- Einstein tensor `G_{μν} = R_{μν} - ½ R g_{μν}`. -/
noncomputable def einstein (α β : ℝ → ℝ → ℝ) (μ ν : Fin 4) (t r θ φ : ℝ) : ℝ :=
  ricci α β μ ν t r θ φ -
    (1 / 2 : ℝ) * ricciScalar α β t r θ φ * metric α β μ ν t r θ φ

/-- Time derivative `∂_t F(t, r)` of a two-variable function `F : ℝ → ℝ → ℝ`. -/
noncomputable def dt (F : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := deriv (fun s => F s r) t

/-- Radial derivative `∂_r F(t, r)` of a two-variable function `F : ℝ → ℝ → ℝ`. -/
noncomputable def dr (F : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := deriv (fun s => F t s) r

private lemma partialCoord_zero {k : Fin 4} {t r θ φ : ℝ} :
    partialCoord (fun _ _ _ _ => (0 : ℝ)) k t r θ φ = 0 := by
  fin_cases k <;> simp [partialCoord]

private lemma partialCoord_const_t {c : ℝ → ℝ → ℝ → ℝ} (k : Fin 4) (hk : k = 0)
    (t r θ φ : ℝ) :
    partialCoord (fun _ r' θ' φ' => c r' θ' φ') k t r θ φ = 0 := by
  subst hk; simp [partialCoord]

private lemma partialCoord_const_φ {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hφ : ∀ t r θ φ₁ φ₂, F t r θ φ₁ = F t r θ φ₂) (t r θ φ : ℝ) :
    partialCoord F 3 t r θ φ = 0 := by
  have h : (fun s => F t r θ s) = fun _ => F t r θ φ := funext fun s => hφ t r θ s φ
  dsimp [partialCoord]
  rw [h]
  simp

private lemma metric_independent_φ (α β : ℝ → ℝ → ℝ) (μ ν : Fin 4) (t r θ φ₁ φ₂ : ℝ) :
    metric α β μ ν t r θ φ₁ = metric α β μ ν t r θ φ₂ := rfl

private lemma partialCoord_metric_3 (α β : ℝ → ℝ → ℝ) (μ ν : Fin 4) (t r θ φ : ℝ) :
    partialCoord (metric α β μ ν) 3 t r θ φ = 0 :=
  partialCoord_const_φ (metric_independent_φ α β μ ν) t r θ φ

private lemma partialCoord_metric_offdiag (α β : ℝ → ℝ → ℝ) {μ ν : Fin 4} (h : μ ≠ ν)
    (k : Fin 4) (t r θ φ : ℝ) :
    partialCoord (metric α β μ ν) k t r θ φ = 0 := by
  have h0 : metric α β μ ν = fun _ _ _ _ => 0 := by
    funext t' r' θ' φ'; simp [metric, h]
  rw [h0]
  exact partialCoord_zero

private lemma deriv_exp_two {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun s => Real.exp (2 * f s)) x = 2 * deriv f x * Real.exp (2 * f x) := by
  have h1 : HasDerivAt (fun s => 2 * f s) (2 * deriv f x) x :=
    (hf.hasDerivAt).const_mul 2
  have h2 : HasDerivAt (fun s => Real.exp (2 * f s)) (Real.exp (2 * f x) * (2 * deriv f x)) x :=
    h1.exp
  rw [h2.deriv]
  ring

private lemma deriv_neg_exp_two {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun s => -Real.exp (2 * f s)) x = -(2 * deriv f x * Real.exp (2 * f x)) := by
  have h1 : HasDerivAt (fun s => 2 * f s) (2 * deriv f x) x :=
    (hf.hasDerivAt).const_mul 2
  have h2 : HasDerivAt (fun s => -Real.exp (2 * f s))
      (-(Real.exp (2 * f x) * (2 * deriv f x))) x :=
    h1.exp.neg
  rw [h2.deriv]
  ring

/-- Symmetry of mixed partial derivatives `∂_t ∂_r F = ∂_r ∂_t F` for `C^2` functions. -/
lemma mixed_partials_symm {F : ℝ → ℝ → ℝ} {t r : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, r)) :
    dt (dr F) t r = dr (dt F) t r := by
  have hsym := hF.isSymmSndFDerivAt (𝕜 := ℝ) (by simp)
  have heq := hsym.eq (1, 0) (0, 1)
  have h_near : ∀ᶠ p in nhds (t, r), ContDiffAt ℝ 2 (Function.uncurry F) p :=
    hF.eventually (by norm_num)
  have h_near_t : ∀ᶠ t' in nhds t, ContDiffAt ℝ 2 (Function.uncurry F) (t', r) :=
    (continuousAt_id.prodMk continuousAt_const).eventually h_near
  have h_near_r : ∀ᶠ r' in nhds r, ContDiffAt ℝ 2 (Function.uncurry F) (t, r') :=
    (continuousAt_const.prodMk continuousAt_id).eventually h_near
  have h_dr_eq : (fun t' => dr F t' r) =ᶠ[nhds t]
      fun t' => fderiv ℝ (Function.uncurry F) (t', r) (0, 1) := by
    filter_upwards [h_near_t] with t' ht'
    have hd : DifferentiableAt ℝ (Function.uncurry F) (t', r) :=
      ht'.differentiableAt (by norm_num)
    have h_aff : HasDerivAt (fun s : ℝ => (t', s)) (0, 1) r :=
      (hasDerivAt_const r t').prodMk (hasDerivAt_id' r)
    exact (hd.hasFDerivAt.comp_hasDerivAt r h_aff).deriv
  have h_dt_eq : (fun r' => dt F t r') =ᶠ[nhds r]
      fun r' => fderiv ℝ (Function.uncurry F) (t, r') (1, 0) := by
    filter_upwards [h_near_r] with r' hr'
    have hd : DifferentiableAt ℝ (Function.uncurry F) (t, r') :=
      hr'.differentiableAt (by norm_num)
    have h_aff : HasDerivAt (fun s : ℝ => (s, r')) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t r')
    exact (hd.hasFDerivAt.comp_hasDerivAt t h_aff).deriv
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (t, r) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : dt (dr F) t r = fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, r) (1, 0) (0, 1) := by
    dsimp [dt]
    rw [h_dr_eq.deriv_eq]
    have h_aff : HasDerivAt (fun s : ℝ => (s, r)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t r)
    have h_fderiv : HasDerivAt (fun s : ℝ => fderiv ℝ (Function.uncurry F) (s, r))
        (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, r) (1, 0)) t :=
      hf_diff.hasFDerivAt.comp_hasDerivAt t h_aff
    have h_eval : HasDerivAt (fun s : ℝ => fderiv ℝ (Function.uncurry F) (s, r) (0, 1))
        (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, r) (1, 0) (0, 1)) t :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 1) :
          ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h_fderiv
    exact h_eval.deriv
  have h2 : dr (dt F) t r = fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, r) (0, 1) (1, 0) := by
    dsimp [dr]
    rw [h_dt_eq.deriv_eq]
    have h_aff : HasDerivAt (fun s : ℝ => (t, s)) (0, 1) r :=
      (hasDerivAt_const r t).prodMk (hasDerivAt_id' r)
    have h_fderiv : HasDerivAt (fun s : ℝ => fderiv ℝ (Function.uncurry F) (t, s))
        (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, r) (0, 1)) r :=
      hf_diff.hasFDerivAt.comp_hasDerivAt r h_aff
    have h_eval : HasDerivAt (fun s : ℝ => fderiv ℝ (Function.uncurry F) (t, s) (1, 0))
        (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, r) (0, 1) (1, 0)) r :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0) :
          ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r h_fderiv
    exact h_eval.deriv
  rw [h1, h2, heq]

/-! ### Christoffel Symbols for the Spherically Symmetric Metric -/

private lemma christoffel_diag (α β : ℝ → ℝ → ℝ) (lam μ ν : Fin 4) (t r θ φ : ℝ) :
    christoffel α β lam μ ν t r θ φ =
      (1 / 2 : ℝ) * invMetric α β lam lam t r θ φ *
        (partialCoord (metric α β ν lam) μ t r θ φ +
          partialCoord (metric α β μ lam) ν t r θ φ -
          partialCoord (metric α β μ ν) lam t r θ φ) := by
  simp [christoffel, invMetric]
  ring

private lemma metric_symm (α β : ℝ → ℝ → ℝ) (μ ν : Fin 4) (t r θ φ : ℝ) :
    metric α β μ ν t r θ φ = metric α β ν μ t r θ φ := by
  fin_cases μ <;> fin_cases ν <;> simp [metric]

private lemma christoffel_symm (α β : ℝ → ℝ → ℝ) (lam μ ν : Fin 4) (t r θ φ : ℝ) :
    christoffel α β lam μ ν t r θ φ = christoffel α β lam ν μ t r θ φ := by
  rw [christoffel_diag, christoffel_diag]
  have h1 : metric α β μ ν = metric α β ν μ := by
    funext t' r' θ' φ'; exact metric_symm α β μ ν t' r' θ' φ'
  rw [h1]
  ring

private lemma christoffel_zero_of_ne (α β : ℝ → ℝ → ℝ) {lam μ ν : Fin 4}
    (h1 : lam ≠ μ) (h2 : lam ≠ ν) (h3 : μ ≠ ν) (t r θ φ : ℝ) :
    christoffel α β lam μ ν t r θ φ = 0 := by
  rw [christoffel_diag, partialCoord_metric_offdiag α β h2.symm,
    partialCoord_metric_offdiag α β h1.symm, partialCoord_metric_offdiag α β h3]
  simp

private lemma christoffel_000 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hαt : DifferentiableAt ℝ (fun s => α s r) t) :
    christoffel α β 0 0 0 t r θ φ = dt α t r := by
  rw [christoffel_diag]
  have h0 : partialCoord (metric α β 0 0) 0 t r θ φ =
      -(2 * dt α t r * Real.exp (2 * α t r)) := by
    dsimp [partialCoord, dt]
    have heq : (fun s => metric α β 0 0 s r θ φ) = fun s => -Real.exp (2 * α s r) := by
      funext s; simp [metric]
    rw [heq]
    exact deriv_neg_exp_two hαt
  simp [invMetric, h0, Real.exp_neg]
  field_simp

private lemma christoffel_001 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hαr : DifferentiableAt ℝ (fun s => α t s) r) :
    christoffel α β 0 0 1 t r θ φ = dr α t r := by
  rw [christoffel_diag]
  have h10 : partialCoord (metric α β 1 0) 0 t r θ φ = 0 :=
    partialCoord_metric_offdiag α β (by decide) 0 t r θ φ
  have h01 : partialCoord (metric α β 0 1) 0 t r θ φ = 0 :=
    partialCoord_metric_offdiag α β (by decide) 0 t r θ φ
  have h00 : partialCoord (metric α β 0 0) 1 t r θ φ =
      -(2 * dr α t r * Real.exp (2 * α t r)) := by
    dsimp [partialCoord, dr]
    have heq : (fun s => metric α β 0 0 t s θ φ) = fun s => -Real.exp (2 * α t s) := by
      funext s; simp [metric]
    rw [heq]
    exact deriv_neg_exp_two hαr
  simp [h00, partialCoord_metric_offdiag, invMetric, Real.exp_neg]
  field_simp

private lemma christoffel_011 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hβt : DifferentiableAt ℝ (fun s => β s r) t) :
    christoffel α β 0 1 1 t r θ φ = Real.exp (2 * (β t r - α t r)) * dt β t r := by
  rw [christoffel_diag]
  have h11 : partialCoord (metric α β 1 1) 0 t r θ φ =
      2 * dt β t r * Real.exp (2 * β t r) := by
    dsimp [partialCoord, dt]
    have heq : (fun s => metric α β 1 1 s r θ φ) = fun s => Real.exp (2 * β s r) := by
      funext s; simp [metric]
    rw [heq]
    exact deriv_exp_two hβt
  simp [h11, partialCoord_metric_offdiag, invMetric, Real.exp_neg, Real.exp_sub, mul_sub]
  field_simp

private lemma christoffel_100 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hαr : DifferentiableAt ℝ (fun s => α t s) r) :
    christoffel α β 1 0 0 t r θ φ = Real.exp (2 * (α t r - β t r)) * dr α t r := by
  rw [christoffel_diag]
  have h00 : partialCoord (metric α β 0 0) 1 t r θ φ =
      -(2 * dr α t r * Real.exp (2 * α t r)) := by
    dsimp [partialCoord, dr]
    have heq : (fun s => metric α β 0 0 t s θ φ) = fun s => -Real.exp (2 * α t s) := by
      funext s; simp [metric]
    rw [heq]
    exact deriv_neg_exp_two hαr
  simp [h00, partialCoord_metric_offdiag, invMetric, Real.exp_neg, Real.exp_sub, mul_sub]
  field_simp

private lemma christoffel_101 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hβt : DifferentiableAt ℝ (fun s => β s r) t) :
    christoffel α β 1 0 1 t r θ φ = dt β t r := by
  rw [christoffel_diag]
  have h11 : partialCoord (metric α β 1 1) 0 t r θ φ =
      2 * dt β t r * Real.exp (2 * β t r) := by
    dsimp [partialCoord, dt]
    have heq : (fun s => metric α β 1 1 s r θ φ) = fun s => Real.exp (2 * β s r) := by
      funext s; simp [metric]
    rw [heq]
    exact deriv_exp_two hβt
  simp [h11, partialCoord_metric_offdiag, invMetric, Real.exp_neg]
  field_simp

private lemma christoffel_111 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hβr : DifferentiableAt ℝ (fun s => β t s) r) :
    christoffel α β 1 1 1 t r θ φ = dr β t r := by
  rw [christoffel_diag]
  have h11 : partialCoord (metric α β 1 1) 1 t r θ φ =
      2 * dr β t r * Real.exp (2 * β t r) := by
    dsimp [partialCoord, dr]
    have heq : (fun s => metric α β 1 1 t s θ φ) = fun s => Real.exp (2 * β t s) := by
      funext s; simp [metric]
    rw [heq]
    exact deriv_exp_two hβr
  simp [invMetric, h11, Real.exp_neg]
  field_simp

private lemma christoffel_122 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 1 2 2 t r θ φ = -r * Real.exp (-2 * β t r) := by
  rw [christoffel_diag]
  have h22 : partialCoord (metric α β 2 2) 1 t r θ φ = 2 * r := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 2 2 t s θ φ) = fun s => s ^ 2 := by
      funext s; simp [metric]
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r ^ 1) r := hasDerivAt_pow 2 r
    simp [hd.deriv]
  rw [partialCoord_metric_offdiag α β (by decide) 2 t r θ φ, h22]
  simp [invMetric]
  ring

private lemma christoffel_133 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 1 3 3 t r θ φ = -r * (Real.sin θ) ^ 2 * Real.exp (-2 * β t r) := by
  rw [christoffel_diag]
  have h33 : partialCoord (metric α β 3 3) 1 t r θ φ = 2 * r * (Real.sin θ) ^ 2 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 3 3 t s θ φ) = fun s => s ^ 2 * (Real.sin θ) ^ 2 := by
      funext s; simp [metric]
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ => s ^ 2 * (Real.sin θ) ^ 2)
        ((2 * r ^ 1) * (Real.sin θ) ^ 2) r := (hasDerivAt_pow 2 r).mul_const ((Real.sin θ) ^ 2)
    simp [hd.deriv]
  rw [partialCoord_metric_offdiag α β (by decide) 3 t r θ φ, h33]
  simp [invMetric]
  ring

private lemma christoffel_212 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ} (hr : r ≠ 0) :
    christoffel α β 2 1 2 t r θ φ = r⁻¹ := by
  rw [christoffel_diag]
  have h22 : partialCoord (metric α β 2 2) 1 t r θ φ = 2 * r := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 2 2 t s θ φ) = fun s => s ^ 2 := by
      funext s; simp [metric]
    rw [heq]
    simp [(hasDerivAt_pow 2 r).deriv]
  simp [h22, partialCoord_metric_offdiag, invMetric]
  field_simp

private lemma christoffel_233 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ} (hr : r ≠ 0) :
    christoffel α β 2 3 3 t r θ φ = -Real.sin θ * Real.cos θ := by
  rw [christoffel_diag]
  have h33 : partialCoord (metric α β 3 3) 2 t r θ φ = r ^ 2 * (2 * Real.sin θ * Real.cos θ) := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 3 3 t r s φ) = fun s => r ^ 2 * (Real.sin s) ^ 2 := by
      funext s; simp [metric]
    rw [heq]
    have hs : HasDerivAt (fun s => (Real.sin s) ^ 2) (2 * (Real.sin θ) ^ 1 * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).pow 2
    have hmul := hs.const_mul (r ^ 2)
    simp [mul_assoc, (hs.const_mul (r ^ 2)).deriv]
  rw [partialCoord_metric_offdiag α β (by decide) 3 t r θ φ, h33]
  simp [invMetric]
  field_simp

private lemma christoffel_313 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ} (hr : r ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    christoffel α β 3 1 3 t r θ φ = r⁻¹ := by
  rw [christoffel_diag]
  have h33 : partialCoord (metric α β 3 3) 1 t r θ φ = 2 * r * (Real.sin θ) ^ 2 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 3 3 t s θ φ) = fun s => s ^ 2 * (Real.sin θ) ^ 2 := by
      funext s; simp [metric]
    rw [heq]
    simp [((hasDerivAt_pow 2 r).mul_const ((Real.sin θ) ^ 2)).deriv]
  simp [h33, partialCoord_metric_offdiag, invMetric]
  field_simp

private lemma christoffel_323 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ} (hr : r ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    christoffel α β 3 2 3 t r θ φ = Real.cos θ / Real.sin θ := by
  rw [christoffel_diag]
  have h33 : partialCoord (metric α β 3 3) 2 t r θ φ = r ^ 2 * (2 * Real.sin θ * Real.cos θ) := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 3 3 t r s φ) = fun s => r ^ 2 * (Real.sin s) ^ 2 := by
      funext s; simp [metric]
    rw [heq]
    have hs : HasDerivAt (fun s => (Real.sin s) ^ 2) (2 * (Real.sin θ) ^ 1 * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).pow 2
    simp [mul_assoc, (hs.const_mul (r ^ 2)).deriv]
  simp [h33, partialCoord_metric_offdiag, invMetric]
  field_simp

private lemma christoffel_002 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 0 0 2 t r θ φ = 0 := by
  rw [christoffel_diag]
  have h00 : partialCoord (metric α β 0 0) 2 t r θ φ = 0 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 0 0 t r s φ) = fun _ => -Real.exp (2 * α t r) := by
      funext s; simp [metric]
    rw [heq]; simp
  simp [h00, partialCoord_metric_offdiag]

private lemma christoffel_003 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 0 0 3 t r θ φ = 0 := by
  simp [christoffel_diag, partialCoord_metric_offdiag, partialCoord_metric_3]

private lemma christoffel_022 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 0 2 2 t r θ φ = 0 := by
  rw [christoffel_diag]
  have h22 : partialCoord (metric α β 2 2) 0 t r θ φ = 0 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 2 2 s r θ φ) = fun _ => r ^ 2 := by
      funext s; simp [metric]
    rw [heq]; simp
  simp [h22, partialCoord_metric_offdiag]

private lemma christoffel_033 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 0 3 3 t r θ φ = 0 := by
  rw [christoffel_diag]
  have h33 : partialCoord (metric α β 3 3) 0 t r θ φ = 0 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 3 3 s r θ φ) = fun _ => r ^ 2 * (Real.sin θ) ^ 2 := by
      funext s; simp [metric]
    rw [heq]; simp
  simp [h33, partialCoord_metric_offdiag]

private lemma christoffel_112 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 1 1 2 t r θ φ = 0 := by
  rw [christoffel_diag]
  have h11 : partialCoord (metric α β 1 1) 2 t r θ φ = 0 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 1 1 t r s φ) = fun _ => Real.exp (2 * β t r) := by
      funext s; simp [metric]
    rw [heq]; simp
  simp [h11, partialCoord_metric_offdiag]

private lemma christoffel_113 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 1 1 3 t r θ φ = 0 := by
  simp [christoffel_diag, partialCoord_metric_offdiag, partialCoord_metric_3]

private lemma christoffel_200 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 2 0 0 t r θ φ = 0 := by
  rw [christoffel_diag]
  have h00 : partialCoord (metric α β 0 0) 2 t r θ φ = 0 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 0 0 t r s φ) = fun _ => -Real.exp (2 * α t r) := by
      funext s; simp [metric]
    rw [heq]; simp
  simp [h00, partialCoord_metric_offdiag]

private lemma christoffel_202 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 2 0 2 t r θ φ = 0 := by
  rw [christoffel_diag]
  have h22 : partialCoord (metric α β 2 2) 0 t r θ φ = 0 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 2 2 s r θ φ) = fun _ => r ^ 2 := by
      funext s; simp [metric]
    rw [heq]; simp
  simp [h22, partialCoord_metric_offdiag]

private lemma christoffel_211 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 2 1 1 t r θ φ = 0 := by
  rw [christoffel_diag]
  have h11 : partialCoord (metric α β 1 1) 2 t r θ φ = 0 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 1 1 t r s φ) = fun _ => Real.exp (2 * β t r) := by
      funext s; simp [metric]
    rw [heq]; simp
  simp [h11, partialCoord_metric_offdiag]

private lemma christoffel_222 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 2 2 2 t r θ φ = 0 := by
  rw [christoffel_diag]
  have h22 : partialCoord (metric α β 2 2) 2 t r θ φ = 0 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 2 2 t r s φ) = fun _ => r ^ 2 := by
      funext s; simp [metric]
    rw [heq]; simp
  simp [h22]

private lemma christoffel_300 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 3 0 0 t r θ φ = 0 := by
  simp [christoffel_diag, partialCoord_metric_offdiag, partialCoord_metric_3]

private lemma christoffel_303 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 3 0 3 t r θ φ = 0 := by
  rw [christoffel_diag]
  have h33 : partialCoord (metric α β 3 3) 0 t r θ φ = 0 := by
    dsimp [partialCoord]
    have heq : (fun s => metric α β 3 3 s r θ φ) = fun _ => r ^ 2 * (Real.sin θ) ^ 2 := by
      funext s; simp [metric]
    rw [heq]; simp
  simp [h33, partialCoord_metric_offdiag]

private lemma christoffel_311 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 3 1 1 t r θ φ = 0 := by
  simp [christoffel_diag, partialCoord_metric_offdiag, partialCoord_metric_3]

private lemma christoffel_322 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 3 2 2 t r θ φ = 0 := by
  simp [christoffel_diag, partialCoord_metric_offdiag, partialCoord_metric_3]

private lemma christoffel_333 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 3 3 3 t r θ φ = 0 := by
  simp [christoffel_diag, partialCoord_metric_3]

private lemma christoffel_223 (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ) :
    christoffel α β 2 2 3 t r θ φ = 0 := by
  simp [christoffel_diag, partialCoord_metric_offdiag, partialCoord_metric_3]

private lemma christoffel_eval_0 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hαt : DifferentiableAt ℝ (fun s => α s r) t)
    (hαr : DifferentiableAt ℝ (fun s => α t s) r)
    (hβt : DifferentiableAt ℝ (fun s => β s r) t)
    (μ ν : Fin 4) :
    christoffel α β 0 μ ν t r θ φ =
      match μ, ν with
      | 0, 0 => dt α t r
      | 0, 1 => dr α t r
      | 1, 0 => dr α t r
      | 1, 1 => Real.exp (2 * (β t r - α t r)) * dt β t r
      | _, _ => 0 := by
  fin_cases μ <;> fin_cases ν
  · exact christoffel_000 α β hαt
  · exact christoffel_001 α β hαr
  · exact christoffel_002 α β t r θ φ
  · exact christoffel_003 α β t r θ φ
  · rw [christoffel_symm]; exact christoffel_001 α β hαr
  · exact christoffel_011 α β hβt
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · rw [christoffel_symm]; exact christoffel_002 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_022 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · rw [christoffel_symm]; exact christoffel_003 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_033 α β t r θ φ

private lemma christoffel_eval_1 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hαr : DifferentiableAt ℝ (fun s => α t s) r)
    (hβt : DifferentiableAt ℝ (fun s => β s r) t)
    (hβr : DifferentiableAt ℝ (fun s => β t s) r)
    (μ ν : Fin 4) :
    christoffel α β 1 μ ν t r θ φ =
      match μ, ν with
      | 0, 0 => Real.exp (2 * (α t r - β t r)) * dr α t r
      | 0, 1 => dt β t r
      | 1, 0 => dt β t r
      | 1, 1 => dr β t r
      | 2, 2 => -r * Real.exp (-2 * β t r)
      | 3, 3 => -r * (Real.sin θ) ^ 2 * Real.exp (-2 * β t r)
      | _, _ => 0 := by
  fin_cases μ <;> fin_cases ν
  · exact christoffel_100 α β hαr
  · exact christoffel_101 α β hβt
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · rw [christoffel_symm]; exact christoffel_101 α β hβt
  · exact christoffel_111 α β hβr
  · exact christoffel_112 α β t r θ φ
  · exact christoffel_113 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · rw [christoffel_symm]; exact christoffel_112 α β t r θ φ
  · exact christoffel_122 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · rw [christoffel_symm]; exact christoffel_113 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_133 α β t r θ φ

private lemma christoffel_eval_2 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ} (hr : r ≠ 0)
    (μ ν : Fin 4) :
    christoffel α β 2 μ ν t r θ φ =
      match μ, ν with
      | 1, 2 => r⁻¹
      | 2, 1 => r⁻¹
      | 3, 3 => -Real.sin θ * Real.cos θ
      | _, _ => 0 := by
  fin_cases μ <;> fin_cases ν
  · exact christoffel_200 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_202 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_211 α β t r θ φ
  · exact christoffel_212 α β hr
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · rw [christoffel_symm]; exact christoffel_202 α β t r θ φ
  · rw [christoffel_symm]; exact christoffel_212 α β hr
  · exact christoffel_222 α β t r θ φ
  · exact christoffel_223 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · rw [christoffel_symm]; exact christoffel_223 α β t r θ φ
  · exact christoffel_233 α β hr

private lemma christoffel_eval_3 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ} (hr : r ≠ 0)
    (hθ : Real.sin θ ≠ 0) (μ ν : Fin 4) :
    christoffel α β 3 μ ν t r θ φ =
      match μ, ν with
      | 1, 3 => r⁻¹
      | 3, 1 => r⁻¹
      | 2, 3 => Real.cos θ / Real.sin θ
      | 3, 2 => Real.cos θ / Real.sin θ
      | _, _ => 0 := by
  fin_cases μ <;> fin_cases ν
  · exact christoffel_300 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_303 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_311 α β t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_313 α β hr hθ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t r θ φ
  · exact christoffel_322 α β t r θ φ
  · exact christoffel_323 α β hr hθ
  · rw [christoffel_symm]; exact christoffel_303 α β t r θ φ
  · rw [christoffel_symm]; exact christoffel_313 α β hr hθ
  · rw [christoffel_symm]; exact christoffel_323 α β hr hθ
  · exact christoffel_333 α β t r θ φ

  -- christoffel_eval_0..3 used directly in Ricci proofs

/-! ### Differentiability Helpers from `C^2` Regularity -/

private lemma contDiffAt_slice_t {F : ℝ → ℝ → ℝ} {t r : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, r)) :
    ContDiffAt ℝ 2 (fun s => F s r) t :=
  hF.comp t (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_slice_r {F : ℝ → ℝ → ℝ} {t r : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, r)) :
    ContDiffAt ℝ 2 (fun s => F t s) r :=
  hF.comp r (contDiffAt_const.prodMk contDiffAt_id)

private lemma differentiableAt_dt_t {F : ℝ → ℝ → ℝ} {t r : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, r)) :
    DifferentiableAt ℝ (fun s => dt F s r) t := by
  have h1 : ContDiffAt ℝ 2 (fun s => F s r) t := contDiffAt_slice_t hF
  have hf : DifferentiableAt ℝ (fderiv ℝ (fun s => F s r)) t :=
    (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_eq : (fun s => dt F s r) = fun s => fderiv ℝ (fun u => F u r) s 1 := rfl
  rw [h_eq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).differentiableAt.comp t hf

private lemma differentiableAt_dr_r {F : ℝ → ℝ → ℝ} {t r : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, r)) :
    DifferentiableAt ℝ (fun s => dr F t s) r := by
  have h1 : ContDiffAt ℝ 2 (fun s => F t s) r := contDiffAt_slice_r hF
  have hf : DifferentiableAt ℝ (fderiv ℝ (fun s => F t s)) r :=
    (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_eq : (fun s => dr F t s) = fun s => fderiv ℝ (fun u => F t u) s 1 := rfl
  rw [h_eq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).differentiableAt.comp r hf

private lemma differentiableAt_dr_t {F : ℝ → ℝ → ℝ} {t r : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, r)) :
    DifferentiableAt ℝ (fun s => dr F s r) t := by
  have h_near : ∀ᶠ t' in nhds t, ContDiffAt ℝ 2 (Function.uncurry F) (t', r) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (hF.eventually (by norm_num))
  have h_eq : (fun t' => dr F t' r) =ᶠ[nhds t]
      fun t' => fderiv ℝ (Function.uncurry F) (t', r) (0, 1) := by
    filter_upwards [h_near] with t' ht'
    have hd : DifferentiableAt ℝ (Function.uncurry F) (t', r) :=
      ht'.differentiableAt (by norm_num)
    have h_aff : HasDerivAt (fun s : ℝ => (t', s)) (0, 1) r :=
      (hasDerivAt_const r t').prodMk (hasDerivAt_id' r)
    exact (hd.hasFDerivAt.comp_hasDerivAt r h_aff).deriv
  have hf_diff : DifferentiableAt ℝ (fun t' => fderiv ℝ (Function.uncurry F) (t', r) (0, 1)) t := by
    have hf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (t, r) :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h_aff : DifferentiableAt ℝ (fun t' : ℝ => (t', r)) t :=
      differentiableAt_id.prodMk (differentiableAt_const r)
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1) :
      ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).differentiableAt.comp t (hf.comp t h_aff)
  exact hf_diff.congr_of_eventuallyEq h_eq

private lemma differentiableAt_dt_r {F : ℝ → ℝ → ℝ} {t r : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, r)) :
    DifferentiableAt ℝ (fun s => dt F t s) r := by
  have h_near : ∀ᶠ r' in nhds r, ContDiffAt ℝ 2 (Function.uncurry F) (t, r') :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hF.eventually (by norm_num))
  have h_eq : (fun r' => dt F t r') =ᶠ[nhds r]
      fun r' => fderiv ℝ (Function.uncurry F) (t, r') (1, 0) := by
    filter_upwards [h_near] with r' hr'
    have hd : DifferentiableAt ℝ (Function.uncurry F) (t, r') :=
      hr'.differentiableAt (by norm_num)
    have h_aff : HasDerivAt (fun s : ℝ => (s, r')) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t r')
    exact (hd.hasFDerivAt.comp_hasDerivAt t h_aff).deriv
  have hf_diff : DifferentiableAt ℝ (fun r' => fderiv ℝ (Function.uncurry F) (t, r') (1, 0)) r := by
    have hf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (t, r) :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h_aff : DifferentiableAt ℝ (fun r' : ℝ => (t, r')) r :=
      (differentiableAt_const t).prodMk differentiableAt_id
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0) :
      ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).differentiableAt.comp r (hf.comp r h_aff)
  exact hf_diff.congr_of_eventuallyEq h_eq

/-! ### Ricci and Einstein Tensor Components -/

/-- The `R_{tr} = R_{01}` component of the Ricci tensor for the spherically symmetric metric is
`R_{01} = (2 / r) * ∂_t β`. -/
theorem ricci_01 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (t, r))
    (hβ : ContDiffAt ℝ 2 (Function.uncurry β) (t, r))
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    ricci α β 0 1 t r θ φ = (2 / r) * dt β t r := by
  have hα_near : ∀ᶠ p in nhds (t, r), ContDiffAt ℝ 2 (Function.uncurry α) p :=
    hα.eventually (by norm_num)
  have hβ_near : ∀ᶠ p in nhds (t, r), ContDiffAt ℝ 2 (Function.uncurry β) p :=
    hβ.eventually (by norm_num)
  have hα_t : ∀ᶠ s in nhds t, ContDiffAt ℝ 2 (Function.uncurry α) (s, r) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hα_near
  have hα_r : ∀ᶠ s in nhds r, ContDiffAt ℝ 2 (Function.uncurry α) (t, s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hα_near
  have hβ_r : ∀ᶠ s in nhds r, ContDiffAt ℝ 2 (Function.uncurry β) (t, s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hβ_near
  have hβ_t : ∀ᶠ s in nhds t, ContDiffAt ℝ 2 (Function.uncurry β) (s, r) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hβ_near
  have hr_near : ∀ᶠ s in nhds r, s ≠ 0 := isOpen_ne.mem_nhds hr
  have hd_001_0 : partialCoord (christoffel α β 0 0 1) 0 t r θ φ = dt (dr α) t r := by
    dsimp [partialCoord, dt]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hα_t] with s hs
    exact christoffel_001 α β ((contDiffAt_slice_r hs).differentiableAt (by norm_num))
  have hd_101_1 : partialCoord (christoffel α β 1 0 1) 1 t r θ φ = dr (dt β) t r := by
    dsimp [partialCoord, dr]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hβ_r] with s hs
    exact christoffel_101 α β ((contDiffAt_slice_t hs).differentiableAt (by norm_num))
  have hd_201_2 : partialCoord (christoffel α β 2 0 1) 2 t r θ φ = 0 := by
    have h0 : christoffel α β 2 0 1 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'
      exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_301_3 : partialCoord (christoffel α β 3 0 1) 3 t r θ φ = 0 := by
    have h0 : christoffel α β 3 0 1 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'
      exact christoffel_zero_of_ne α β (by decide) (by decide) (by decide) t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_000_1 : partialCoord (christoffel α β 0 0 0) 1 t r θ φ = dr (dt α) t r := by
    dsimp [partialCoord, dr]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hα_r] with s hs
    exact christoffel_000 α β ((contDiffAt_slice_t hs).differentiableAt (by norm_num))
  have hd_202_1 : partialCoord (christoffel α β 2 0 2) 1 t r θ φ = 0 := by
    have h0 : christoffel α β 2 0 2 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_202 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_303_1 : partialCoord (christoffel α β 3 0 3) 1 t r θ φ = 0 := by
    have h0 : christoffel α β 3 0 3 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_303 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hαt_d := (contDiffAt_slice_t hα).differentiableAt (by norm_num)
  have hαr_d := (contDiffAt_slice_r hα).differentiableAt (by norm_num)
  have hβt_d := (contDiffAt_slice_t hβ).differentiableAt (by norm_num)
  have hβr_d := (contDiffAt_slice_r hβ).differentiableAt (by norm_num)
  dsimp [ricci]
  simp only [Fin.sum_univ_four, Fin.isValue]
  rw [hd_001_0, hd_101_1, hd_201_2, hd_301_3, hd_000_1, hd_202_1, hd_303_1]
  simp only [christoffel_eval_0 α β (θ := θ) (φ := φ) hαt_d hαr_d hβt_d,
    christoffel_eval_1 α β (θ := θ) (φ := φ) hαr_d hβt_d hβr_d,
    christoffel_eval_2 α β (t := t) (φ := φ) hr,
    christoffel_eval_3 α β (t := t) (φ := φ) hr hθ]
  rw [mixed_partials_symm hα]
  have h_exp : Real.exp (β t r * 2 - α t r * 2) * Real.exp (-(β t r * 2) + α t r * 2) = 1 := by
    rw [← Real.exp_add]
    simp
  ring_nf
  rw [mul_assoc (dr α t r * dt β t r), h_exp]
  ring

private lemma ricci_00 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (t, r))
    (hβ : ContDiffAt ℝ 2 (Function.uncurry β) (t, r))
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    ricci α β 0 0 t r θ φ =
      Real.exp (2 * (α t r - β t r)) *
          (dr (dr α) t r + (dr α t r) ^ 2 - dr α t r * dr β t r + (2 / r) * dr α t r) -
        (dt (dt β) t r + (dt β t r) ^ 2 - dt α t r * dt β t r) := by
  have hα_near := hα.eventually (by norm_num)
  have hβ_near := hβ.eventually (by norm_num)
  have hα_t : ∀ᶠ s in nhds t, ContDiffAt ℝ 2 (Function.uncurry α) (s, r) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hα_near
  have hα_r : ∀ᶠ s in nhds r, ContDiffAt ℝ 2 (Function.uncurry α) (t, s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hα_near
  have hβ_t : ∀ᶠ s in nhds t, ContDiffAt ℝ 2 (Function.uncurry β) (s, r) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hβ_near
  have hd_000_0 : partialCoord (christoffel α β 0 0 0) 0 t r θ φ = dt (dt α) t r := by
    dsimp [partialCoord, dt]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hα_t] with s hs
    exact christoffel_000 α β ((contDiffAt_slice_t hs).differentiableAt (by norm_num))
  have hd_100_1 : partialCoord (christoffel α β 1 0 0) 1 t r θ φ =
      Real.exp (2 * (α t r - β t r)) * (dr (dr α) t r + 2 * (dr α t r - dr β t r) * dr α t r) := by
    dsimp [partialCoord]
    have heq : (fun s => christoffel α β 1 0 0 t s θ φ) =ᶠ[nhds r]
        fun s => Real.exp (2 * (α t s - β t s)) * dr α t s := by
      filter_upwards [hα_r] with s hs
      exact christoffel_100 α β ((contDiffAt_slice_r hs).differentiableAt (by norm_num))
    rw [heq.deriv_eq]
    have hαr_d := (contDiffAt_slice_r hα).differentiableAt (by norm_num)
    have hβr_d := (contDiffAt_slice_r hβ).differentiableAt (by norm_num)
    have h_exp : HasDerivAt (fun s => Real.exp (2 * (α t s - β t s)))
        (Real.exp (2 * (α t r - β t r)) * (2 * (dr α t r - dr β t r))) r := by
      have h1 : HasDerivAt (fun s => 2 * (α t s - β t s)) (2 * (dr α t r - dr β t r)) r :=
        (hαr_d.hasDerivAt.sub hβr_d.hasDerivAt).const_mul 2
      exact h1.exp
    have h_dr : HasDerivAt (fun s => dr α t s) (dr (dr α) t r) r :=
      (differentiableAt_dr_r hα).hasDerivAt
    have h_mul := (h_exp.mul h_dr).deriv
    exact h_mul.trans (by ring)
  have hd_200_2 : partialCoord (christoffel α β 2 0 0) 2 t r θ φ = 0 := by
    have h0 : christoffel α β 2 0 0 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_200 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_300_3 : partialCoord (christoffel α β 3 0 0) 3 t r θ φ = 0 := by
    have h0 : christoffel α β 3 0 0 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_300 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_101_0 : partialCoord (christoffel α β 1 0 1) 0 t r θ φ = dt (dt β) t r := by
    dsimp [partialCoord, dt]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hβ_t] with s hs
    exact christoffel_101 α β ((contDiffAt_slice_t hs).differentiableAt (by norm_num))
  have hd_202_0 : partialCoord (christoffel α β 2 0 2) 0 t r θ φ = 0 := by
    have h0 : christoffel α β 2 0 2 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_202 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_303_0 : partialCoord (christoffel α β 3 0 3) 0 t r θ φ = 0 := by
    have h0 : christoffel α β 3 0 3 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_303 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hαt_d := (contDiffAt_slice_t hα).differentiableAt (by norm_num)
  have hαr_d := (contDiffAt_slice_r hα).differentiableAt (by norm_num)
  have hβt_d := (contDiffAt_slice_t hβ).differentiableAt (by norm_num)
  have hβr_d := (contDiffAt_slice_r hβ).differentiableAt (by norm_num)
  dsimp [ricci]
  simp only [Fin.sum_univ_four, Fin.isValue]
  rw [hd_000_0, hd_100_1, hd_200_2, hd_300_3, hd_101_0, hd_202_0, hd_303_0]
  simp only [christoffel_eval_0 α β (θ := θ) (φ := φ) hαt_d hαr_d hβt_d,
    christoffel_eval_1 α β (θ := θ) (φ := φ) hαr_d hβt_d hβr_d,
    christoffel_eval_2 α β (t := t) (φ := φ) hr,
    christoffel_eval_3 α β (t := t) (φ := φ) hr hθ]
  ring_nf

private lemma ricci_11 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (t, r))
    (hβ : ContDiffAt ℝ 2 (Function.uncurry β) (t, r))
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    ricci α β 1 1 t r θ φ =
      -(dr (dr α) t r + (dr α t r) ^ 2 - dr α t r * dr β t r - (2 / r) * dr β t r) +
        Real.exp (2 * (β t r - α t r)) *
          (dt (dt β) t r + (dt β t r) ^ 2 - dt α t r * dt β t r) := by
  have hα_near := hα.eventually (by norm_num)
  have hβ_near := hβ.eventually (by norm_num)
  have hα_r : ∀ᶠ s in nhds r, ContDiffAt ℝ 2 (Function.uncurry α) (t, s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hα_near
  have hβ_t : ∀ᶠ s in nhds t, ContDiffAt ℝ 2 (Function.uncurry β) (s, r) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hβ_near
  have hβ_r : ∀ᶠ s in nhds r, ContDiffAt ℝ 2 (Function.uncurry β) (t, s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hβ_near
  have hr_near : ∀ᶠ s in nhds r, s ≠ 0 := isOpen_ne.mem_nhds hr
  have hd_011_0 : partialCoord (christoffel α β 0 1 1) 0 t r θ φ =
      Real.exp (2 * (β t r - α t r)) * (dt (dt β) t r + 2 * (dt β t r - dt α t r) * dt β t r) := by
    dsimp [partialCoord]
    have heq : (fun s => christoffel α β 0 1 1 s r θ φ) =ᶠ[nhds t]
        fun s => Real.exp (2 * (β s r - α s r)) * dt β s r := by
      filter_upwards [hβ_t] with s hs
      exact christoffel_011 α β ((contDiffAt_slice_t hs).differentiableAt (by norm_num))
    rw [heq.deriv_eq]
    have hαt_d := (contDiffAt_slice_t hα).differentiableAt (by norm_num)
    have hβt_d := (contDiffAt_slice_t hβ).differentiableAt (by norm_num)
    have h_exp : HasDerivAt (fun s => Real.exp (2 * (β s r - α s r)))
        (Real.exp (2 * (β t r - α t r)) * (2 * (dt β t r - dt α t r))) t := by
      have h1 : HasDerivAt (fun s => 2 * (β s r - α s r)) (2 * (dt β t r - dt α t r)) t :=
        (hβt_d.hasDerivAt.sub hαt_d.hasDerivAt).const_mul 2
      exact h1.exp
    have h_dt : HasDerivAt (fun s => dt β s r) (dt (dt β) t r) t :=
      (differentiableAt_dt_t hβ).hasDerivAt
    have h_mul := (h_exp.mul h_dt).deriv
    exact h_mul.trans (by ring)
  have hd_111_1 : partialCoord (christoffel α β 1 1 1) 1 t r θ φ = dr (dr β) t r := by
    dsimp [partialCoord, dr]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hβ_r] with s hs
    exact christoffel_111 α β ((contDiffAt_slice_r hs).differentiableAt (by norm_num))
  have hd_211_2 : partialCoord (christoffel α β 2 1 1) 2 t r θ φ = 0 := by
    have h0 : christoffel α β 2 1 1 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_211 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_311_3 : partialCoord (christoffel α β 3 1 1) 3 t r θ φ = 0 := by
    have h0 : christoffel α β 3 1 1 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_311 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_010_1 : partialCoord (christoffel α β 0 1 0) 1 t r θ φ = dr (dr α) t r := by
    dsimp [partialCoord, dr]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hα_r] with s hs
    rw [christoffel_symm]
    exact christoffel_001 α β ((contDiffAt_slice_r hs).differentiableAt (by norm_num))
  have hd_212_1 : partialCoord (christoffel α β 2 1 2) 1 t r θ φ = -(r ^ 2)⁻¹ := by
    dsimp [partialCoord]
    have heq : (fun s => christoffel α β 2 1 2 t s θ φ) =ᶠ[nhds r] fun s => s⁻¹ := by
      filter_upwards [hr_near] with s hs
      exact christoffel_212 α β hs
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ => s⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
    exact hd.deriv
  have hd_313_1 : partialCoord (christoffel α β 3 1 3) 1 t r θ φ = -(r ^ 2)⁻¹ := by
    dsimp [partialCoord]
    have heq : (fun s => christoffel α β 3 1 3 t s θ φ) =ᶠ[nhds r] fun s => s⁻¹ := by
      filter_upwards [hr_near] with s hs
      exact christoffel_313 α β hs hθ
    rw [heq.deriv_eq]
    exact (hasDerivAt_inv hr).deriv
  have hαt_d := (contDiffAt_slice_t hα).differentiableAt (by norm_num)
  have hαr_d := (contDiffAt_slice_r hα).differentiableAt (by norm_num)
  have hβt_d := (contDiffAt_slice_t hβ).differentiableAt (by norm_num)
  have hβr_d := (contDiffAt_slice_r hβ).differentiableAt (by norm_num)
  dsimp [ricci]
  simp only [Fin.sum_univ_four, Fin.isValue]
  rw [hd_011_0, hd_111_1, hd_211_2, hd_311_3, hd_010_1, hd_212_1, hd_313_1]
  simp only [christoffel_eval_0 α β (θ := θ) (φ := φ) hαt_d hαr_d hβt_d,
    christoffel_eval_1 α β (θ := θ) (φ := φ) hαr_d hβt_d hβr_d,
    christoffel_eval_2 α β (t := t) (φ := φ) hr,
    christoffel_eval_3 α β (t := t) (φ := φ) hr hθ]
  ring_nf

private lemma ricci_22 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (t, r))
    (hβ : ContDiffAt ℝ 2 (Function.uncurry β) (t, r))
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    ricci α β 2 2 t r θ φ =
      1 + Real.exp (-2 * β t r) * (r * (dr β t r - dr α t r) - 1) := by
  have hθ_near : ∀ᶠ s in nhds θ, Real.sin s ≠ 0 :=
    continuous_sin.continuousAt.eventually_ne hθ
  have hd_022_0 : partialCoord (christoffel α β 0 2 2) 0 t r θ φ = 0 := by
    have h0 : christoffel α β 0 2 2 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_022 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_122_1 : partialCoord (christoffel α β 1 2 2) 1 t r θ φ =
      Real.exp (-2 * β t r) * (2 * r * dr β t r - 1) := by
    dsimp [partialCoord]
    have heq : (fun s => christoffel α β 1 2 2 t s θ φ) =
        fun s => -s * Real.exp (-2 * β t s) := by
      funext s; exact christoffel_122 α β t s θ φ
    rw [heq]
    have hβr_d := (contDiffAt_slice_r hβ).differentiableAt (by norm_num)
    have h_s : HasDerivAt (fun s : ℝ => -s) (-1) r := (hasDerivAt_id' r).neg
    have h_exp : HasDerivAt (fun s => Real.exp (-2 * β t s))
        (Real.exp (-2 * β t r) * (-2 * dr β t r)) r :=
      ((hβr_d.hasDerivAt).const_mul (-2)).exp
    exact (h_s.mul h_exp).deriv.trans (by ring)
  have hd_222_2 : partialCoord (christoffel α β 2 2 2) 2 t r θ φ = 0 := by
    have h0 : christoffel α β 2 2 2 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_222 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_322_3 : partialCoord (christoffel α β 3 2 2) 3 t r θ φ = 0 := by
    have h0 : christoffel α β 3 2 2 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_322 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_020_2 : partialCoord (christoffel α β 0 2 0) 2 t r θ φ = 0 := by
    have h0 : christoffel α β 0 2 0 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; rw [christoffel_symm]; exact christoffel_002 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_121_2 : partialCoord (christoffel α β 1 2 1) 2 t r θ φ = 0 := by
    have h0 : christoffel α β 1 2 1 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; rw [christoffel_symm]; exact christoffel_112 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_323_2 : partialCoord (christoffel α β 3 2 3) 2 t r θ φ = -((Real.sin θ) ^ 2)⁻¹ := by
    dsimp [partialCoord]
    have heq : (fun s => christoffel α β 3 2 3 t r s φ) =ᶠ[nhds θ]
        fun s => Real.cos s / Real.sin s := by
      filter_upwards [hθ_near] with s hs
      exact christoffel_323 α β hr hs
    rw [heq.deriv_eq]
    have hd := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hθ
    have hsc : -Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ = -1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    exact hd.deriv.trans (by rw [hsc]; ring)
  have hαt_d := (contDiffAt_slice_t hα).differentiableAt (by norm_num)
  have hαr_d := (contDiffAt_slice_r hα).differentiableAt (by norm_num)
  have hβt_d := (contDiffAt_slice_t hβ).differentiableAt (by norm_num)
  have hβr_d := (contDiffAt_slice_r hβ).differentiableAt (by norm_num)
  dsimp [ricci]
  simp only [Fin.sum_univ_four, Fin.isValue]
  rw [hd_022_0, hd_122_1, hd_222_2, hd_322_3, hd_020_2, hd_121_2, hd_323_2]
  simp only [christoffel_eval_0 α β (θ := θ) (φ := φ) hαt_d hαr_d hβt_d,
    christoffel_eval_1 α β (θ := θ) (φ := φ) hαr_d hβt_d hβr_d,
    christoffel_eval_2 α β (t := t) (φ := φ) hr,
    christoffel_eval_3 α β (t := t) (φ := φ) hr hθ]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma ricci_33 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (t, r))
    (hβ : ContDiffAt ℝ 2 (Function.uncurry β) (t, r))
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    ricci α β 3 3 t r θ φ =
      (Real.sin θ) ^ 2 * (1 + Real.exp (-2 * β t r) * (r * (dr β t r - dr α t r) - 1)) := by
  have hd_033_0 : partialCoord (christoffel α β 0 3 3) 0 t r θ φ = 0 := by
    have h0 : christoffel α β 0 3 3 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_033 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_133_1 : partialCoord (christoffel α β 1 3 3) 1 t r θ φ =
      (Real.sin θ) ^ 2 * (Real.exp (-2 * β t r) * (2 * r * dr β t r - 1)) := by
    dsimp [partialCoord]
    have heq : (fun s => christoffel α β 1 3 3 t s θ φ) =
        fun s => -s * (Real.sin θ) ^ 2 * Real.exp (-2 * β t s) := by
      funext s; exact christoffel_133 α β t s θ φ
    rw [heq]
    have hβr_d := (contDiffAt_slice_r hβ).differentiableAt (by norm_num)
    have h_s : HasDerivAt (fun s : ℝ => -s * (Real.sin θ) ^ 2) (-(Real.sin θ) ^ 2) r := by
      simpa using (hasDerivAt_id' r).neg.mul_const ((Real.sin θ) ^ 2)
    have h_exp : HasDerivAt (fun s => Real.exp (-2 * β t s))
        (Real.exp (-2 * β t r) * (-2 * dr β t r)) r :=
      ((hβr_d.hasDerivAt).const_mul (-2)).exp
    exact (h_s.mul h_exp).deriv.trans (by ring)
  have hd_233_2 : partialCoord (christoffel α β 2 3 3) 2 t r θ φ =
      (Real.sin θ) ^ 2 - (Real.cos θ) ^ 2 := by
    dsimp [partialCoord]
    have heq : (fun s => christoffel α β 2 3 3 t r s φ) =
        fun s => -Real.sin s * Real.cos s := by
      funext s; exact christoffel_233 α β hr
    rw [heq]
    have hd := (Real.hasDerivAt_sin θ).neg.mul (Real.hasDerivAt_cos θ)
    exact hd.deriv.trans (by simp; ring)
  have hd_333_3 : partialCoord (christoffel α β 3 3 3) 3 t r θ φ = 0 := by
    have h0 : christoffel α β 3 3 3 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; exact christoffel_333 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_030_3 : partialCoord (christoffel α β 0 3 0) 3 t r θ φ = 0 := by
    have h0 : christoffel α β 0 3 0 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; rw [christoffel_symm]; exact christoffel_003 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_131_3 : partialCoord (christoffel α β 1 3 1) 3 t r θ φ = 0 := by
    have h0 : christoffel α β 1 3 1 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; rw [christoffel_symm]; exact christoffel_113 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hd_232_3 : partialCoord (christoffel α β 2 3 2) 3 t r θ φ = 0 := by
    have h0 : christoffel α β 2 3 2 = fun _ _ _ _ => 0 := by
      funext t' r' θ' φ'; rw [christoffel_symm]; exact christoffel_223 α β t' r' θ' φ'
    rw [h0]; exact partialCoord_zero
  have hαt_d := (contDiffAt_slice_t hα).differentiableAt (by norm_num)
  have hαr_d := (contDiffAt_slice_r hα).differentiableAt (by norm_num)
  have hβt_d := (contDiffAt_slice_t hβ).differentiableAt (by norm_num)
  have hβr_d := (contDiffAt_slice_r hβ).differentiableAt (by norm_num)
  dsimp [ricci]
  simp only [Fin.sum_univ_four, Fin.isValue]
  rw [hd_033_0, hd_133_1, hd_233_2, hd_333_3, hd_030_3, hd_131_3, hd_232_3]
  simp only [christoffel_eval_0 α β (θ := θ) (φ := φ) hαt_d hαr_d hβt_d,
    christoffel_eval_1 α β (θ := θ) (φ := φ) hαr_d hβt_d hβr_d,
    christoffel_eval_2 α β (t := t) (φ := φ) hr,
    christoffel_eval_3 α β (t := t) (φ := φ) hr hθ]
  field_simp
  ring

/-- The `G_{tt} = G_{00}` component of the Einstein tensor:
`G_{00} = (exp(2(α - β)) / r²) * (2 r ∂_r β + exp(2β) - 1)`. -/
theorem einstein_00 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (t, r))
    (hβ : ContDiffAt ℝ 2 (Function.uncurry β) (t, r))
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    einstein α β 0 0 t r θ φ =
      (Real.exp (2 * (α t r - β t r)) / r ^ 2) *
        (2 * r * dr β t r + Real.exp (2 * β t r) - 1) := by
  dsimp [einstein, ricciScalar]
  simp only [Fin.sum_univ_four, Fin.isValue, invMetric, metric]
  norm_num
  rw [ricci_00 α β hα hβ hr hθ, ricci_11 α β hα hβ hr hθ,
    ricci_22 α β hα hβ hr hθ, ricci_33 α β hα hβ hr hθ]
  have hA_ne : Real.exp (α t r) ≠ 0 := Real.exp_ne_zero _
  have hB_ne : Real.exp (β t r) ≠ 0 := Real.exp_ne_zero _
  have h_e1 : Real.exp (2 * α t r) = Real.exp (α t r) ^ 2 := by rw [two_mul, Real.exp_add]; ring
  have h_e2 : Real.exp (-(2 * α t r)) = (Real.exp (α t r) ^ 2)⁻¹ := by
    rw [Real.exp_neg, h_e1]
  have h_e3 : Real.exp (2 * β t r) = Real.exp (β t r) ^ 2 := by rw [two_mul, Real.exp_add]; ring
  have h_e4 : Real.exp (-(2 * β t r)) = (Real.exp (β t r) ^ 2)⁻¹ := by
    rw [Real.exp_neg, h_e3]
  have h_e4' : Real.exp (-2 * β t r) = (Real.exp (β t r) ^ 2)⁻¹ := by
    rw [neg_mul, h_e4]
  have h_e5 : Real.exp (2 * (α t r - β t r)) = Real.exp (α t r) ^ 2 / Real.exp (β t r) ^ 2 := by
    rw [mul_sub, Real.exp_sub, h_e1, h_e3]
  have h_e6 : Real.exp (2 * (β t r - α t r)) = Real.exp (β t r) ^ 2 / Real.exp (α t r) ^ 2 := by
    rw [mul_sub, Real.exp_sub, h_e1, h_e3]
  rw [h_e1, h_e2, h_e3, h_e4, h_e4', h_e5, h_e6]
  field_simp
  ring

/-- The `G_{rr} = G_{11}` component of the Einstein tensor:
`G_{11} = (1 / r²) * (2 r ∂_r α + 1 - exp(2β))`. -/
theorem einstein_11 (α β : ℝ → ℝ → ℝ) {t r θ φ : ℝ}
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (t, r))
    (hβ : ContDiffAt ℝ 2 (Function.uncurry β) (t, r))
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    einstein α β 1 1 t r θ φ =
      (1 / r ^ 2) * (2 * r * dr α t r + 1 - Real.exp (2 * β t r)) := by
  dsimp [einstein, ricciScalar]
  simp only [Fin.sum_univ_four, Fin.isValue, invMetric, metric]
  norm_num
  rw [ricci_00 α β hα hβ hr hθ, ricci_11 α β hα hβ hr hθ,
    ricci_22 α β hα hβ hr hθ, ricci_33 α β hα hβ hr hθ]
  have hA_ne : Real.exp (α t r) ≠ 0 := Real.exp_ne_zero _
  have hB_ne : Real.exp (β t r) ≠ 0 := Real.exp_ne_zero _
  have h_e1 : Real.exp (2 * α t r) = Real.exp (α t r) ^ 2 := by rw [two_mul, Real.exp_add]; ring
  have h_e2 : Real.exp (-(2 * α t r)) = (Real.exp (α t r) ^ 2)⁻¹ := by
    rw [Real.exp_neg, h_e1]
  have h_e3 : Real.exp (2 * β t r) = Real.exp (β t r) ^ 2 := by rw [two_mul, Real.exp_add]; ring
  have h_e4 : Real.exp (-(2 * β t r)) = (Real.exp (β t r) ^ 2)⁻¹ := by
    rw [Real.exp_neg, h_e3]
  have h_e4' : Real.exp (-2 * β t r) = (Real.exp (β t r) ^ 2)⁻¹ := by
    rw [neg_mul, h_e4]
  have h_e5 : Real.exp (2 * (α t r - β t r)) = Real.exp (α t r) ^ 2 / Real.exp (β t r) ^ 2 := by
    rw [mul_sub, Real.exp_sub, h_e1, h_e3]
  have h_e6 : Real.exp (2 * (β t r - α t r)) = Real.exp (β t r) ^ 2 / Real.exp (α t r) ^ 2 := by
    rw [mul_sub, Real.exp_sub, h_e1, h_e3]
  rw [h_e2, h_e3, h_e4, h_e4', h_e5, h_e6]
  field_simp
  ring

/-- In vacuum (`R_{μν} = 0`), the Einstein tensor vanishes identically: `G_{μν} = 0`. -/
lemma einstein_eq_zero_of_ricci_eq_zero (α β : ℝ → ℝ → ℝ) (t r θ φ : ℝ)
    (hvac : ∀ μ ν : Fin 4, ricci α β μ ν t r θ φ = 0) (μ ν : Fin 4) :
    einstein α β μ ν t r θ φ = 0 := by
  simp [einstein, ricciScalar, hvac]

private lemma const_on_Ioi_of_deriv_eq_zero {r₀ : ℝ} {g : ℝ → ℝ}
    (hg_diff : ∀ r, r₀ < r → DifferentiableAt ℝ g r)
    (hg_zero : ∀ r, r₀ < r → deriv g r = 0)
    {r₁ r₂ : ℝ} (hr₁ : r₀ < r₁) (hr₂ : r₀ < r₂) : g r₁ = g r₂ := by
  refine (convex_Ioi r₀).is_const_of_fderivWithin_eq_zero
    (fun r hr => (hg_diff r hr).differentiableWithinAt) (fun r hr => ?_) hr₁ hr₂
  rw [(hg_diff r hr).fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hr)]
  ext
  simp [smul_eq_mul, hg_zero r hr]

/-- **Birkhoff's theorem (general relativity)**:
Any `C^2` spherically symmetric Lorentzian metric `ds² = -e^{2α(t,r)} dt² + e^{2β(t,r)} dr² + r² dΩ²`
on `ℝ × (r₀, ∞)` (`r₀ ≥ 0`) satisfying the vacuum Einstein equations `R_{μν} = 0` is
necessarily static and isometric (via a pure time reparameterization `dτ = e^{f(t)} dt`)
to the Schwarzschild metric:
1. `β` is time-independent: `β(t, r) = β(0, r)` for all `t` and `r > r₀`.
2. There exists a Schwarzschild radius constant `r_s` such that
   `exp(-2 β(t, r)) = 1 - r_s / r` for all `t` and `r > r₀`.
3. There exists a function `f : ℝ → ℝ` such that `α(t, r) = -β(0, r) + f(t)` for all `t`
   and `r > r₀`, so `metric α β 0 0 t r θ φ = -(1 - r_s / r) * exp(2 f(t))` and
   `metric α β 1 1 t r θ φ = (1 - r_s / r)⁻¹`. -/
theorem birkhoff_theorem (α β : ℝ → ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hα : ContDiffOn ℝ 2 (Function.uncurry α) (Set.univ ×ˢ Set.Ioi r₀))
    (hβ : ContDiffOn ℝ 2 (Function.uncurry β) (Set.univ ×ˢ Set.Ioi r₀))
    (hvac : ∀ (μ ν : Fin 4) (t : ℝ) (r : ℝ), r₀ < r →
      ricci α β μ ν t r (Real.pi / 2) 0 = 0) :
    (∀ t r, r₀ < r → β t r = β 0 r) ∧
      (∃ r_s : ℝ,
        (∀ t r, r₀ < r → Real.exp (-2 * β t r) = 1 - r_s / r) ∧
        (∃ f : ℝ → ℝ,
          (∀ t r, r₀ < r → α t r = -β 0 r + f t) ∧
          (∀ t r θ φ, r₀ < r →
            metric α β 0 0 t r θ φ = -(1 - r_s / r) * Real.exp (2 * f t) ∧
            metric α β 1 1 t r θ φ = (1 - r_s / r)⁻¹))) := by
  have h_open : IsOpen (Set.univ ×ˢ Set.Ioi r₀) :=
    (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioi
  have hα_at : ∀ t r, r₀ < r → ContDiffAt ℝ 2 (Function.uncurry α) (t, r) := fun t r hr =>
    hα.contDiffAt (h_open.mem_nhds ⟨trivial, hr⟩)
  have hβ_at : ∀ t r, r₀ < r → ContDiffAt ℝ 2 (Function.uncurry β) (t, r) := fun t r hr =>
    hβ.contDiffAt (h_open.mem_nhds ⟨trivial, hr⟩)
  have hθ_ne : Real.sin (Real.pi / 2) ≠ 0 := by simp
  -- 1. Time-independence of β from R_{01} = 0
  have h_dt_β : ∀ t r, r₀ < r → dt β t r = 0 := by
    intro t r hr
    have hr_ne : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have h01 := ricci_01 α β (hα_at t r hr) (hβ_at t r hr) hr_ne hθ_ne (φ := 0)
    rw [hvac 0 1 t r hr] at h01
    have h2r : (2 / r) ≠ 0 := div_ne_zero two_ne_zero hr_ne
    exact (mul_eq_zero.mp h01.symm).resolve_left h2r
  have hβ_indep : ∀ t r, r₀ < r → β t r = β 0 r := by
    intro t r hr
    have h_diff : ∀ s, DifferentiableAt ℝ (fun u => β u r) s := fun s =>
      (contDiffAt_slice_t (hβ_at s r hr)).differentiableAt (by norm_num)
    exact is_const_of_deriv_eq_zero h_diff (fun s => h_dt_β s r hr) t 0
  -- 2. Radial Schwarzschild form of β from G_{00} = 0
  have hG00 : ∀ t r, r₀ < r → 2 * r * dr β t r + Real.exp (2 * β t r) - 1 = 0 := by
    intro t r hr
    have hr_ne : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have h00 := einstein_00 α β (hα_at t r hr) (hβ_at t r hr) hr_ne hθ_ne (φ := 0)
    rw [einstein_eq_zero_of_ricci_eq_zero α β t r (Real.pi / 2) 0 (fun μ ν => hvac μ ν t r hr) 0 0] at h00
    have h_fac : Real.exp (2 * (α t r - β t r)) / r ^ 2 ≠ 0 :=
      div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hr_ne)
    exact (mul_eq_zero.mp h00.symm).resolve_left h_fac
  let g_mass : ℝ → ℝ := fun r => r * Real.exp (-2 * β 0 r) - r
  have hg_diff : ∀ r, r₀ < r → DifferentiableAt ℝ g_mass r := fun r hr =>
    ((differentiableAt_id.mul
      (((contDiffAt_slice_r (hβ_at 0 r hr)).differentiableAt (by norm_num)).const_mul (-2)).exp).sub
      differentiableAt_id)
  have hg_zero : ∀ r, r₀ < r → deriv g_mass r = 0 := by
    intro r hr
    have hβr := (contDiffAt_slice_r (hβ_at 0 r hr)).differentiableAt (by norm_num)
    have h_exp : HasDerivAt (fun s => Real.exp (-2 * β 0 s))
        (Real.exp (-2 * β 0 r) * (-2 * dr β 0 r)) r :=
      ((hβr.hasDerivAt).const_mul (-2)).exp
    have h_mul : HasDerivAt (fun s => s * Real.exp (-2 * β 0 s))
        (1 * Real.exp (-2 * β 0 r) + r * (Real.exp (-2 * β 0 r) * (-2 * dr β 0 r))) r :=
      (hasDerivAt_id' r).mul h_exp
    have hg : HasDerivAt g_mass
        (1 * Real.exp (-2 * β 0 r) + r * (Real.exp (-2 * β 0 r) * (-2 * dr β 0 r)) - 1) r :=
      h_mul.sub (hasDerivAt_id' r)
    rw [hg.deriv]
    have h00 := hG00 0 r hr
    have h_e : Real.exp (-2 * β 0 r) * Real.exp (2 * β 0 r) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      1 * Real.exp (-2 * β 0 r) + r * (Real.exp (-2 * β 0 r) * (-2 * dr β 0 r)) - 1
          = Real.exp (-2 * β 0 r) * (1 - 2 * r * dr β 0 r - Real.exp (2 * β 0 r)) := by
            rw [mul_sub, mul_sub, h_e]; ring
      _ = Real.exp (-2 * β 0 r) * (-(2 * r * dr β 0 r + Real.exp (2 * β 0 r) - 1)) := by ring
      _ = 0 := by rw [h00]; simp
  let r_ref : ℝ := r₀ + 1
  have hr_ref : r₀ < r_ref := by dsimp [r_ref]; linarith
  let r_s : ℝ := -g_mass r_ref
  have hβ_schwarz : ∀ t r, r₀ < r → Real.exp (-2 * β t r) = 1 - r_s / r := by
    intro t r hr
    have hr_ne : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have h_const : g_mass r = g_mass r_ref := const_on_Ioi_of_deriv_eq_zero hg_diff hg_zero hr hr_ref
    rw [hβ_indep t r hr]
    have h_eq : r * Real.exp (-2 * β 0 r) - r = -r_s := by
      simpa [r_s, g_mass] using h_const
    rw [neg_mul] at h_eq
    field_simp
    linarith
  -- 3. Separability of α from G_{00} and G_{11} = 0
  have hG11 : ∀ t r, r₀ < r → 2 * r * dr α t r + 1 - Real.exp (2 * β t r) = 0 := by
    intro t r hr
    have hr_ne : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have h11 := einstein_11 α β (hα_at t r hr) (hβ_at t r hr) hr_ne hθ_ne (φ := 0)
    rw [einstein_eq_zero_of_ricci_eq_zero α β t r (Real.pi / 2) 0 (fun μ ν => hvac μ ν t r hr) 1 1] at h11
    have h_fac : (1 / r ^ 2 : ℝ) ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero 2 hr_ne)
    exact (mul_eq_zero.mp h11.symm).resolve_left h_fac
  have h_dr_sum : ∀ t r, r₀ < r → dr α t r + dr β t r = 0 := by
    intro t r hr
    have hr_ne : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have h00 := hG00 t r hr
    have h11 := hG11 t r hr
    have h_sum : 2 * r * (dr α t r + dr β t r) = 0 := by linarith
    exact (mul_eq_zero.mp h_sum).resolve_left (mul_ne_zero two_ne_zero hr_ne)
  let f : ℝ → ℝ := fun t => α t r_ref + β 0 r_ref
  have hα_sep : ∀ t r, r₀ < r → α t r = -β 0 r + f t := by
    intro t r hr
    let h_sum : ℝ → ℝ := fun s => α t s + β 0 s
    have hh_diff : ∀ s, r₀ < s → DifferentiableAt ℝ h_sum s := fun s hs =>
      ((contDiffAt_slice_r (hα_at t s hs)).differentiableAt (by norm_num)).add
        ((contDiffAt_slice_r (hβ_at 0 s hs)).differentiableAt (by norm_num))
    have hh_zero : ∀ s, r₀ < s → deriv h_sum s = 0 := by
      intro s hs
      have hαs := (contDiffAt_slice_r (hα_at t s hs)).differentiableAt (by norm_num)
      have hβs := (contDiffAt_slice_r (hβ_at 0 s hs)).differentiableAt (by norm_num)
      have hd : HasDerivAt h_sum (dr α t s + dr β 0 s) s := hαs.hasDerivAt.add hβs.hasDerivAt
      rw [hd.deriv]
      have hβ_eq : (fun u => β t u) =ᶠ[nhds s] fun u => β 0 u := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
        exact hβ_indep t u hu
      have hdr_eq : dr β t s = dr β 0 s := hβ_eq.deriv_eq
      rw [← hdr_eq]
      exact h_dr_sum t s hs
    have h_const : h_sum r = h_sum r_ref := const_on_Ioi_of_deriv_eq_zero hh_diff hh_zero hr hr_ref
    dsimp [h_sum, f] at h_const ⊢
    linarith
  refine ⟨hβ_indep, r_s, hβ_schwarz, f, hα_sep, ?_⟩
  intro t r θ φ hr
  have h1 : Real.exp (2 * α t r) = (1 - r_s / r) * Real.exp (2 * f t) := by
    rw [hα_sep t r hr]
    have h_add : 2 * (-β 0 r + f t) = (-2 * β 0 r) + 2 * f t := by ring
    rw [h_add, Real.exp_add, ← hβ_indep t r hr, hβ_schwarz t r hr]
  have h2 : Real.exp (2 * β t r) = (1 - r_s / r)⁻¹ := by
    rw [← hβ_schwarz t r hr, ← Real.exp_neg]
    congr 1
    ring
  simp [metric, h1, h2]
  ring

end BirkhoffRelativity
