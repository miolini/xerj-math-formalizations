module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Cheng's Eigenvalue Comparison Theorem

This file formalizes the **Dirichlet Rayleigh-quotient comparison** underlying
**Cheng's eigenvalue comparison theorem** in Riemannian geometry:

Given radial Laplace-Beltrami volume-density weight functions `w₁, w₂` on `(0, R]` (`R > 0`),
if the Bishop-Gromov Ricci lower bound `w₁'(r) / w₁(r) ≤ w₂'(r) / w₂(r)` holds for all
`r ∈ (0, R]`, and `φ` is a non-negative, non-increasing first Dirichlet eigenfunction of the
model space `-((w₂ φ')') / w₂ = lam₂ φ` with `φ(R) = 0` and boundary regularity `w₁(0) φ(0) φ'(0) = 0`
(which holds whenever `w₁(0) = 0` or `φ'(0) = 0`), then:
`∫ r in 0..R, w₁ r * (φ' r)^2 ≤ lam₂ * ∫ r in 0..R, w₁ r * (φ r)^2`,
and hence the Rayleigh quotient `R_{w₁}(φ) ≤ lam₂ = λ₁(B_R^{model})`.

We provide:
- `cheng_rayleigh_comparison_Icc`: comparison on `[a, b]` with `w₁, w₂ > 0`,
- `cheng_eigenvalue_comparison`: full `(0, R]` comparison passing to the `ε → 0⁺` limit,
- `cheng_rayleigh_quotient_le`: Rayleigh quotient bound `(∫ w₁ (φ')²) / (∫ w₁ φ²) ≤ lam₂`.
-/

public section

namespace ChengEigenvalueComparison

open MeasureTheory Set Filter

/-- **Cheng's Rayleigh-Quotient Comparison on `[a, b]`** (`a ≤ b`, `w₁, w₂ > 0` on `[a, b]`):
If `w₁' / w₁ ≤ w₂' / w₂` on `[a, b]` and `(w₂ * φ')' = -lam₂ * w₂ * φ` with `φ ≥ 0`, `φ' ≤ 0`,
and `φ b = 0`, then
`∫ r in a..b, (w₁ r * (φ' r) ^ 2 - lam₂ * w₁ r * (φ r) ^ 2) ≤ -(w₁ a * φ a * φ' a)`. -/
theorem cheng_rayleigh_comparison_Icc {a b lam₂ : ℝ} (hab : a ≤ b)
    {w₁ w₁' w₂ w₂' φ φ' : ℝ → ℝ}
    (hw₁_deriv : ∀ r ∈ Icc a b, HasDerivAt w₁ (w₁' r) r)
    (hw₂_deriv : ∀ r ∈ Icc a b, HasDerivAt w₂ (w₂' r) r)
    (hφ_deriv : ∀ r ∈ Icc a b, HasDerivAt φ (φ' r) r)
    (hw₂φ'_deriv : ∀ r ∈ Icc a b, HasDerivAt (fun t => w₂ t * φ' t) (-lam₂ * w₂ r * φ r) r)
    (hw₁'_cont : ContinuousOn w₁' (Icc a b))
    (hw₂'_cont : ContinuousOn w₂' (Icc a b))
    (hw₁_pos : ∀ r ∈ Icc a b, 0 < w₁ r)
    (hw₂_pos : ∀ r ∈ Icc a b, 0 < w₂ r)
    (h_bg : ∀ r ∈ Icc a b, w₁' r / w₁ r ≤ w₂' r / w₂ r)
    (hφ_nonneg : ∀ r ∈ Icc a b, 0 ≤ φ r)
    (hφ'_nonpos : ∀ r ∈ Icc a b, φ' r ≤ 0)
    (hφ_b : φ b = 0) :
    (∫ r in a..b, (w₁ r * (φ' r) ^ 2 - lam₂ * w₁ r * (φ r) ^ 2)) ≤ -(w₁ a * φ a * φ' a) := by
  have hw₁_cont : ContinuousOn w₁ (Icc a b) := fun r hr =>
    (hw₁_deriv r hr).continuousAt.continuousWithinAt
  have hw₂_cont : ContinuousOn w₂ (Icc a b) := fun r hr =>
    (hw₂_deriv r hr).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc a b) := fun r hr =>
    (hφ_deriv r hr).continuousAt.continuousWithinAt
  have hw₂φ'_cont : ContinuousOn (fun r => w₂ r * φ' r) (Icc a b) := fun r hr =>
    (hw₂φ'_deriv r hr).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Icc a b) := by
    have h_eq : EqOn φ' (fun r => (w₂ r * φ' r) / w₂ r) (Icc a b) := fun r hr => by
      field_simp [(hw₂_pos r hr).ne']
    exact (hw₂φ'_cont.div hw₂_cont (fun r hr => (hw₂_pos r hr).ne')).congr h_eq
  let F : ℝ → ℝ := fun r => w₁ r * φ r * φ' r
  let R : ℝ → ℝ := fun r => ((w₁' r * w₂ r - w₁ r * w₂' r) / w₂ r) * φ r * φ' r
  let F' : ℝ → ℝ := fun r => R r + (w₁ r * (φ' r) ^ 2 - lam₂ * w₁ r * (φ r) ^ 2)
  have hF_deriv : ∀ r ∈ Icc a b, HasDerivAt F (F' r) r := by
    intro r hr
    have hw₂_ne : w₂ r ≠ 0 := (hw₂_pos r hr).ne'
    have h_ratio : HasDerivAt (fun t => w₁ t / w₂ t)
        ((w₁' r * w₂ r - w₁ r * w₂' r) / (w₂ r) ^ 2) r :=
      (hw₁_deriv r hr).div (hw₂_deriv r hr) hw₂_ne
    have h_prod1 : HasDerivAt (fun t => (w₁ t / w₂ t) * φ t)
        (((w₁' r * w₂ r - w₁ r * w₂' r) / (w₂ r) ^ 2) * φ r + (w₁ r / w₂ r) * φ' r) r :=
      h_ratio.mul (hφ_deriv r hr)
    have h_prod2 : HasDerivAt (fun t => ((w₁ t / w₂ t) * φ t) * (w₂ t * φ' t))
        ((((w₁' r * w₂ r - w₁ r * w₂' r) / (w₂ r) ^ 2) * φ r + (w₁ r / w₂ r) * φ' r) *
          (w₂ r * φ' r) + ((w₁ r / w₂ r) * φ r) * (-lam₂ * w₂ r * φ r)) r :=
      h_prod1.mul (hw₂φ'_deriv r hr)
    have hF_eq : ∀ᶠ t in nhds r,
        ((w₁ t / w₂ t) * φ t) * (w₂ t * φ' t) = F t := by
      have h_nhds : ∀ᶠ t in nhds r, w₂ t ≠ 0 :=
        (hw₂_deriv r hr).continuousAt.eventually_ne hw₂_ne
      filter_upwards [h_nhds] with t ht
      dsimp only [F]
      field_simp [ht]
    have hF_deriv_eq := h_prod2.congr_of_eventuallyEq (hF_eq.mono fun _ h => h.symm)
    convert hF_deriv_eq using 1
    dsimp only [F', R]
    field_simp [hw₂_ne]
    ring
  have hR_cont : ContinuousOn R (Icc a b) := by
    have h1 : ContinuousOn (fun r => (w₁' r * w₂ r - w₁ r * w₂' r) / w₂ r) (Icc a b) :=
      ((hw₁'_cont.mul hw₂_cont).sub (hw₁_cont.mul hw₂'_cont)).div hw₂_cont
        (fun r hr => (hw₂_pos r hr).ne')
    exact (h1.mul hφ_cont).mul hφ'_cont
  have h_diff_cont : ContinuousOn (fun r => w₁ r * (φ' r) ^ 2 - lam₂ * w₁ r * (φ r) ^ 2) (Icc a b) :=
    (hw₁_cont.mul (hφ'_cont.pow 2)).sub ((continuousOn_const.mul hw₁_cont).mul (hφ_cont.pow 2))
  have hF'_cont : ContinuousOn F' (Icc a b) := hR_cont.add h_diff_cont
  have hF'_int : IntervalIntegrable F' volume a b := by
    refine hF'_cont.intervalIntegrable_of_Icc hab
  have h_diff_int : IntervalIntegrable (fun r => w₁ r * (φ' r) ^ 2 - lam₂ * w₁ r * (φ r) ^ 2)
      volume a b :=
    h_diff_cont.intervalIntegrable_of_Icc hab
  have h_ftc : ∫ r in a..b, F' r = F b - F a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) ?_ hF'_int
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    exact hF_deriv r hr
  have h_le : ∀ r ∈ Set.uIcc a b,
      w₁ r * (φ' r) ^ 2 - lam₂ * w₁ r * (φ r) ^ 2 ≤ F' r := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    have h_bg_r : w₁' r * w₂ r ≤ w₂' r * w₁ r := by
      have h := h_bg r hr
      rw [div_le_div_iff₀ (hw₁_pos r hr) (hw₂_pos r hr)] at h
      linarith
    have h_num_nonpos : (w₁' r * w₂ r - w₁ r * w₂' r) / w₂ r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (hw₂_pos r hr).le
    have h_prod_nonpos : φ r * φ' r ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hφ_nonneg r hr) (hφ'_nonpos r hr)
    have hR_nonneg : 0 ≤ R r := by
      dsimp only [R]
      rw [mul_assoc]
      exact mul_nonneg_of_nonpos_of_nonpos h_num_nonpos h_prod_nonpos
    dsimp only [F']
    linarith
  have h_int_le := intervalIntegral.integral_mono_on hab h_diff_int hF'_int fun r hr =>
    h_le r (by rw [Set.uIcc_of_le hab]; exact hr)
  rw [h_ftc] at h_int_le
  have hFb : F b = 0 := by
    dsimp only [F]
    rw [hφ_b, mul_zero, zero_mul]
  rw [hFb, zero_sub] at h_int_le
  exact h_int_le

/-- **Cheng's Eigenvalue Comparison Theorem** (on `(0, R]` with `r → 0⁺` limit):
Under the Bishop-Gromov Ricci lower bound `w₁' / w₁ ≤ w₂' / w₂` on `(0, R]`, if `φ` satisfies
`-((w₂ φ')') / w₂ = lam₂ φ` on `(0, R]` with `φ ≥ 0`, `φ' ≤ 0`, `φ R = 0`, and `w₁ 0 * φ 0 * φ' 0 = 0`
(which holds whenever `w₁ 0 = 0` or `φ' 0 = 0`), then
`∫ r in 0..R, w₁ r * (φ' r) ^ 2 ≤ lam₂ * ∫ r in 0..R, w₁ r * (φ r) ^ 2`. -/
theorem cheng_eigenvalue_comparison {R lam₂ : ℝ} (hR : 0 < R)
    {w₁ w₁' w₂ w₂' φ φ' : ℝ → ℝ}
    (hw₁_deriv : ∀ r ∈ Ioc 0 R, HasDerivAt w₁ (w₁' r) r)
    (hw₂_deriv : ∀ r ∈ Ioc 0 R, HasDerivAt w₂ (w₂' r) r)
    (hφ_deriv : ∀ r ∈ Ioc 0 R, HasDerivAt φ (φ' r) r)
    (hw₂φ'_deriv : ∀ r ∈ Ioc 0 R, HasDerivAt (fun t => w₂ t * φ' t) (-lam₂ * w₂ r * φ r) r)
    (hw₁'_cont : ContinuousOn w₁' (Ioc 0 R))
    (hw₂'_cont : ContinuousOn w₂' (Ioc 0 R))
    (hw₁_cont0 : ContinuousOn w₁ (Icc 0 R))
    (hφ_cont0 : ContinuousOn φ (Icc 0 R))
    (hφ'_cont0 : ContinuousOn φ' (Icc 0 R))
    (hw₁_pos : ∀ r ∈ Ioc 0 R, 0 < w₁ r)
    (hw₂_pos : ∀ r ∈ Ioc 0 R, 0 < w₂ r)
    (h_bg : ∀ r ∈ Ioc 0 R, w₁' r / w₁ r ≤ w₂' r / w₂ r)
    (hφ_nonneg : ∀ r ∈ Ioc 0 R, 0 ≤ φ r)
    (hφ'_nonpos : ∀ r ∈ Ioc 0 R, φ' r ≤ 0)
    (hφ_R : φ R = 0)
    (h_bdry0 : w₁ 0 * φ 0 * φ' 0 = 0) :
    (∫ r in 0..R, w₁ r * (φ' r) ^ 2) ≤ lam₂ * (∫ r in 0..R, w₁ r * (φ r) ^ 2) := by
  let g : ℝ → ℝ := fun r => w₁ r * (φ' r) ^ 2 - lam₂ * w₁ r * (φ r) ^ 2
  have hg_cont : ContinuousOn g (Icc 0 R) :=
    (hw₁_cont0.mul (hφ'_cont0.pow 2)).sub ((continuousOn_const.mul hw₁_cont0).mul (hφ_cont0.pow 2))
  have hg_int : IntervalIntegrable g volume 0 R := hg_cont.intervalIntegrable_of_Icc hR.le
  have h_le_eps : ∀ ε ∈ Ioo 0 R, (∫ r in ε..R, g r) ≤ -(w₁ ε * φ ε * φ' ε) := by
    intro ε hε
    have hsub : Icc ε R ⊆ Ioc 0 R := fun r hr => ⟨lt_of_lt_of_le hε.1 hr.1, hr.2⟩
    exact cheng_rayleigh_comparison_Icc hε.2.le
      (fun r hr => hw₁_deriv r (hsub hr))
      (fun r hr => hw₂_deriv r (hsub hr))
      (fun r hr => hφ_deriv r (hsub hr))
      (fun r hr => hw₂φ'_deriv r (hsub hr))
      (hw₁'_cont.mono hsub)
      (hw₂'_cont.mono hsub)
      (fun r hr => hw₁_pos r (hsub hr))
      (fun r hr => hw₂_pos r (hsub hr))
      (fun r hr => h_bg r (hsub hr))
      (fun r hr => hφ_nonneg r (hsub hr))
      (fun r hr => hφ'_nonpos r (hsub hr))
      hφ_R
  have h_lhs_tendsto : Tendsto (fun ε => ∫ r in ε..R, g r) (nhdsWithin 0 (Ioo 0 R))
      (nhds (∫ r in 0..R, g r)) := by
    have h_prim : ContinuousOn (fun ε => ∫ r in 0..ε, g r) (Icc 0 R) := by
      rw [← Set.uIcc_of_le hR.le]
      exact intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
    have h_eq : ∀ ε ∈ Icc 0 R, (∫ r in ε..R, g r) = (∫ r in 0..R, g r) - ∫ r in 0..ε, g r := by
      intro ε hε
      have h0ε : IntervalIntegrable g volume 0 ε :=
        (hg_cont.mono (Set.Icc_subset_Icc_right hε.2)).intervalIntegrable_of_Icc hε.1
      have hεR : IntervalIntegrable g volume ε R :=
        (hg_cont.mono (Set.Icc_subset_Icc_left hε.1)).intervalIntegrable_of_Icc hε.2
      have h_add := intervalIntegral.integral_add_adjacent_intervals h0ε hεR
      linarith
    have h_cont_sub : ContinuousOn (fun ε => (∫ r in 0..R, g r) - ∫ r in 0..ε, g r) (Icc 0 R) :=
      continuousOn_const.sub h_prim
    have h_t0 : Tendsto (fun ε => (∫ r in 0..R, g r) - ∫ r in 0..ε, g r)
        (nhdsWithin 0 (Ioo 0 R)) (nhds ((∫ r in 0..R, g r) - ∫ r in 0..0, g r)) :=
      (h_cont_sub 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    rw [intervalIntegral.integral_same, sub_zero] at h_t0
    exact h_t0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (h_eq ε (Ioo_subset_Icc_self hε)).symm)
  have h_rhs_tendsto : Tendsto (fun ε => -(w₁ ε * φ ε * φ' ε)) (nhdsWithin 0 (Ioo 0 R))
      (nhds 0) := by
    have h_cont : ContinuousOn (fun ε => -(w₁ ε * φ ε * φ' ε)) (Icc 0 R) :=
      ((hw₁_cont0.mul hφ_cont0).mul hφ'_cont0).neg
    have h_t0 := (h_cont 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    dsimp only at h_t0
    rwa [h_bdry0, neg_zero] at h_t0
  have h_neBot : (nhdsWithin (0 : ℝ) (Ioo 0 R)).NeBot :=
    left_nhdsWithin_Ioo_neBot hR
  have h_int_le : (∫ r in 0..R, g r) ≤ 0 :=
    le_of_tendsto_of_tendsto h_lhs_tendsto h_rhs_tendsto (eventually_nhdsWithin_of_forall h_le_eps)
  have h1 : IntervalIntegrable (fun r => w₁ r * (φ' r) ^ 2) volume 0 R :=
    (hw₁_cont0.mul (hφ'_cont0.pow 2)).intervalIntegrable_of_Icc hR.le
  have h2 : IntervalIntegrable (fun r => lam₂ * w₁ r * (φ r) ^ 2) volume 0 R :=
    ((continuousOn_const.mul hw₁_cont0).mul (hφ_cont0.pow 2)).intervalIntegrable_of_Icc hR.le
  have h_sub : (∫ r in 0..R, g r) =
      (∫ r in 0..R, w₁ r * (φ' r) ^ 2) - ∫ r in 0..R, lam₂ * w₁ r * (φ r) ^ 2 :=
    intervalIntegral.integral_sub h1 h2
  have h_const : (∫ r in 0..R, lam₂ * w₁ r * (φ r) ^ 2) = lam₂ * ∫ r in 0..R, w₁ r * (φ r) ^ 2 := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul lam₂ (fun r => w₁ r * (φ r) ^ 2)
  linarith

/-- **Rayleigh Quotient Bound (Cheng's Eigenvalue Comparison)**:
If in addition `0 < ∫ r in 0..R, w₁ r * (φ r) ^ 2`, then the Rayleigh quotient of `φ` with respect
to `w₁` is bounded above by `lam₂`:
`(∫ r in 0..R, w₁ r * (φ' r) ^ 2) / (∫ r in 0..R, w₁ r * (φ r) ^ 2) ≤ lam₂`. -/
theorem cheng_rayleigh_quotient_le {R lam₂ : ℝ} (hR : 0 < R)
    {w₁ w₁' w₂ w₂' φ φ' : ℝ → ℝ}
    (hw₁_deriv : ∀ r ∈ Ioc 0 R, HasDerivAt w₁ (w₁' r) r)
    (hw₂_deriv : ∀ r ∈ Ioc 0 R, HasDerivAt w₂ (w₂' r) r)
    (hφ_deriv : ∀ r ∈ Ioc 0 R, HasDerivAt φ (φ' r) r)
    (hw₂φ'_deriv : ∀ r ∈ Ioc 0 R, HasDerivAt (fun t => w₂ t * φ' t) (-lam₂ * w₂ r * φ r) r)
    (hw₁'_cont : ContinuousOn w₁' (Ioc 0 R))
    (hw₂'_cont : ContinuousOn w₂' (Ioc 0 R))
    (hw₁_cont0 : ContinuousOn w₁ (Icc 0 R))
    (hφ_cont0 : ContinuousOn φ (Icc 0 R))
    (hφ'_cont0 : ContinuousOn φ' (Icc 0 R))
    (hw₁_pos : ∀ r ∈ Ioc 0 R, 0 < w₁ r)
    (hw₂_pos : ∀ r ∈ Ioc 0 R, 0 < w₂ r)
    (h_bg : ∀ r ∈ Ioc 0 R, w₁' r / w₁ r ≤ w₂' r / w₂ r)
    (hφ_nonneg : ∀ r ∈ Ioc 0 R, 0 ≤ φ r)
    (hφ'_nonpos : ∀ r ∈ Ioc 0 R, φ' r ≤ 0)
    (hφ_R : φ R = 0)
    (h_bdry0 : w₁ 0 * φ 0 * φ' 0 = 0)
    (h_den_pos : 0 < ∫ r in 0..R, w₁ r * (φ r) ^ 2) :
    (∫ r in 0..R, w₁ r * (φ' r) ^ 2) / (∫ r in 0..R, w₁ r * (φ r) ^ 2) ≤ lam₂ := by
  rw [div_le_iff₀ h_den_pos]
  exact cheng_eigenvalue_comparison hR hw₁_deriv hw₂_deriv hφ_deriv hw₂φ'_deriv
    hw₁'_cont hw₂'_cont hw₁_cont0 hφ_cont0 hφ'_cont0 hw₁_pos hw₂_pos h_bg
    hφ_nonneg hφ'_nonpos hφ_R h_bdry0

end ChengEigenvalueComparison
