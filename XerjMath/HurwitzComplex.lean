module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hurwitz's theorem (complex analysis)

This file proves Hurwitz's theorem (`Q1136043` in the Xerj Math observatory / Mathlib 1000+ list)
for sequences of holomorphic functions converging locally uniformly on a connected open subset
`U ⊆ ℂ`:

* `HurwitzComplex.hurwitz_eq_zero_or_ne_zero`: **Hurwitz's theorem (non-vanishing form)** — if
  `F : ℕ → ℂ → ℂ` are holomorphic and non-vanishing on a connected open set `U ⊆ ℂ` and converge
  locally uniformly on `U` to `f`, then either `∀ z ∈ U, f z = 0` or `∀ z ∈ U, f z ≠ 0`.
* `HurwitzComplex.hurwitz_injective_or_const`: **Hurwitz's theorem (univalent / injective form)** —
  if each `F n` is holomorphic and injective on a connected open set `U ⊆ ℂ` and `F → f` locally
  uniformly on `U`, then either `f` is injective on `U` or `f` is constant on `U`.
-/

open Filter Topology Metric Complex

namespace HurwitzComplex

private lemma tendsto_circleIntegral_of_tendstoUniformlyOn {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hunif : TendstoUniformlyOn F f atTop (Metric.sphere c R))
    (hF_int : ∀ᶠ n in atTop, CircleIntegrable (F n) c R)
    (hf_int : CircleIntegrable f c R) :
    Tendsto (fun n => ∮ z in C(c, R), F n z) atTop (𝓝 (∮ z in C(c, R), f z)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h4piR : 0 < 4 * Real.pi * R := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hunif (ε / (4 * Real.pi * R)) (div_pos hε h4piR))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hF_int
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hFn_int : CircleIntegrable (F n) c R := hN₂ n (le_trans (le_max_right _ _) hn)
  have hbound : ∀ z ∈ Metric.sphere c R, ‖F n z - f z‖ ≤ ε / (4 * Real.pi * R) := fun z hz => by
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn) z hz
    rw [dist_comm, dist_eq_norm] at h1
    exact le_of_lt h1
  have hsub : (∮ z in C(c, R), F n z) - (∮ z in C(c, R), f z) =
      ∮ z in C(c, R), (F n z - f z) :=
    (circleIntegral.integral_sub hFn_int hf_int).symm
  rw [dist_eq_norm, hsub]
  have hle := circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hR)
    (fun z hz => hbound z (by simpa [abs_of_pos hR] using hz))
  have hcalc : 2 * Real.pi * R * (ε / (4 * Real.pi * R)) = ε / 2 := by
    field_simp
    ring
  linarith

private lemma tendstoUniformlyOn_div_of_compact {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf_ne : ∀ z ∈ K, f z ≠ 0)
    (hF : TendstoUniformlyOn F f atTop K) (hG : TendstoUniformlyOn G g atTop K) :
    TendstoUniformlyOn (fun n z => G n z / F n z) (fun z => g z / f z) atTop K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨z_min, hz_min, hmin⟩ := hK.exists_isMinOn hKne hf_cont.norm
    obtain ⟨z_max, hz_max, hmax⟩ := hK.exists_isMaxOn hKne hg_cont.norm
    set m : ℝ := ‖f z_min‖
    set M : ℝ := ‖g z_max‖ + 1
    have hm_pos : 0 < m := norm_pos_iff.mpr (hf_ne z_min hz_min)
    have hM_pos : 0 < M := by positivity
    have hf_ge : ∀ z ∈ K, m ≤ ‖f z‖ := fun z hz => hmin hz
    have hg_le : ∀ z ∈ K, ‖g z‖ ≤ M := fun z hz => by
      have hle : ‖g z‖ ≤ ‖g z_max‖ := hmax hz
      dsimp only [M]
      linarith
    rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
    intro ε hε
    let δ₁ : ℝ := min (m / 2) (ε * m ^ 2 / (4 * M))
    let δ₂ : ℝ := ε * m / 4
    have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hm_pos) (by positivity)
    have hδ₂_pos : 0 < δ₂ := by positivity
    filter_upwards [hF δ₁ hδ₁_pos, hG δ₂ hδ₂_pos] with n hFn hGn z hz
    have hFz_dist : ‖F n z - f z‖ < δ₁ := by
      have h1 := hFn z hz; rw [dist_comm, dist_eq_norm] at h1; exact h1
    have hGz_dist : ‖G n z - g z‖ < δ₂ := by
      have h1 := hGn z hz; rw [dist_comm, dist_eq_norm] at h1; exact h1
    have hfz_ge : m ≤ ‖f z‖ := hf_ge z hz
    have hFz_ge : m / 2 ≤ ‖F n z‖ := by
      have h1 : ‖f z‖ - ‖F n z‖ ≤ ‖f z - F n z‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev] at h1
      have h2 : ‖F n z - f z‖ < m / 2 := lt_of_lt_of_le hFz_dist (min_le_left _ _)
      linarith
    have hFz_ne : F n z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hfz_ne : f z ≠ 0 := hf_ne z hz
    have hdiff : g z / f z - G n z / F n z =
        ((g z - G n z) * f z + g z * (F n z - f z)) / (f z * F n z) := by
      field_simp
      ring
    rw [dist_eq_norm, hdiff, norm_div, norm_mul]
    have hden_ge : m * (m / 2) ≤ ‖f z‖ * ‖F n z‖ :=
      mul_le_mul hfz_ge hFz_ge (by positivity) (norm_nonneg _)
    have hden_pos : 0 < ‖f z‖ * ‖F n z‖ := mul_pos (by linarith) (by linarith)
    rw [div_lt_iff₀ hden_pos]
    have hterm1 : ‖(g z - G n z) * f z‖ < (ε / 2) * (‖f z‖ * ‖F n z‖) := by
      rw [norm_mul, norm_sub_rev]
      have h1 : ‖G n z - g z‖ < (ε / 2) * ‖F n z‖ := by
        have h2 : δ₂ = (ε / 2) * (m / 2) := by dsimp only [δ₂]; ring
        have h3 : (ε / 2) * (m / 2) ≤ (ε / 2) * ‖F n z‖ :=
          mul_le_mul_of_nonneg_left hFz_ge (by positivity)
        linarith
      have h2 := mul_lt_mul_of_pos_right h1 (lt_of_lt_of_le hm_pos hfz_ge)
      linarith
    have hterm2 : ‖g z * (F n z - f z)‖ < (ε / 2) * (‖f z‖ * ‖F n z‖) := by
      rw [norm_mul]
      have h1 : ‖F n z - f z‖ < ε * m ^ 2 / (4 * M) :=
        lt_of_lt_of_le hFz_dist (min_le_right _ _)
      have h2 : ‖g z‖ * ‖F n z - f z‖ < M * (ε * m ^ 2 / (4 * M)) := by
        calc
          ‖g z‖ * ‖F n z - f z‖
            ≤ M * ‖F n z - f z‖ := mul_le_mul_of_nonneg_right (hg_le z hz) (norm_nonneg _)
          _ < M * (ε * m ^ 2 / (4 * M)) := mul_lt_mul_of_pos_left h1 hM_pos
      have h3 : M * (ε * m ^ 2 / (4 * M)) = (ε / 2) * (m * (m / 2)) := by
        field_simp
        ring
      have h4 : (ε / 2) * (m * (m / 2)) ≤ (ε / 2) * (‖f z‖ * ‖F n z‖) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)
      linarith
    have htri := norm_add_le ((g z - G n z) * f z) (g z * (F n z - f z))
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε _
    exact Filter.Eventually.of_forall fun _ _ hz => hz.elim

end HurwitzComplex

public section

namespace HurwitzComplex

/-- **Hurwitz's theorem (non-vanishing form)**: if `U ⊆ ℂ` is open and connected, and a sequence
`F : ℕ → ℂ → ℂ` of non-vanishing holomorphic functions on `U` converges locally uniformly on `U`
to `f : ℂ → ℂ`, then either `f` is identically zero on `U` or `f` never vanishes on `U`. -/
theorem hurwitz_eq_zero_or_ne_zero {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (F n) U)
    (hne : ∀ n, ∀ z ∈ U, F n z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop U) :
    (∀ z ∈ U, f z = 0) ∨ (∀ z ∈ U, f z ≠ 0) := by
  have hf_diff : DifferentiableOn ℂ f U :=
    hconv.differentiableOn (Filter.Eventually.of_forall hdiff) hU_open
  have hf_anal : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU_open
  have hderiv_conv : TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) atTop U :=
    hconv.deriv (Filter.Eventually.of_forall hdiff) hU_open
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨z₁, hz₁, hfz₁⟩, ⟨z₀, hz₀, hfz₀⟩⟩ := hboth
  have hf_anal_z0 : AnalyticAt ℂ f z₀ := hf_anal z₀ hz₀
  have hnot_ev0 : ¬ (f =ᶠ[𝓝 z₀] 0) := by
    intro hev
    have hzero_on : Set.EqOn f 0 U :=
      hf_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn.isPreconnected hz₀ hev
    exact hfz₁ (hzero_on hz₁)
  obtain ⟨k, g, hg_anal, hg_ne, hfg_ev⟩ :=
    (hf_anal_z0.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hnot_ev0
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have hval := hfg_ev.self_of_nhds
    simp only [hk_eq, pow_zero, one_smul] at hval
    exact hg_ne (hval.symm.trans hfz₀)
  -- Pick `r > 0` such that `ball z₀ (2 * r) ⊆ U`, `f = (· - z₀)^k • g`, `g` is analytic and
  -- non-vanishing on `ball z₀ (2 * r)`.
  have hnhds_all : ∀ᶠ z in 𝓝 z₀,
      z ∈ U ∧ f z = (z - z₀) ^ k * g z ∧ AnalyticAt ℂ g z ∧ g z ≠ 0 := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ U := hU_open.mem_nhds hz₀
    have h2 : ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ k * g z := by
      filter_upwards [hfg_ev] with z hz
      simpa [smul_eq_mul] using hz
    have h3 : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ g z := hg_anal.eventually_analyticAt
    have h4 : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hg_anal.continuousAt.eventually_ne hg_ne
    filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, hz4⟩
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.eventually_nhds_iff.mp hnhds_all
  let r : ℝ := ρ / 2
  have hr_pos : 0 < r := half_pos hρ_pos
  have hcl_sub_ball : Metric.closedBall z₀ r ⊆ Metric.ball z₀ ρ := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    dsimp only [r] at hz
    linarith
  have hcl_sub_U : Metric.closedBall z₀ r ⊆ U := fun z hz => (hρ_ball (hcl_sub_ball hz)).1
  have hsph_sub_cl : Metric.sphere z₀ r ⊆ Metric.closedBall z₀ r := Metric.sphere_subset_closedBall
  have hsph_sub_U : Metric.sphere z₀ r ⊆ U := hsph_sub_cl.trans hcl_sub_U
  -- 1. Uniform convergence of `deriv (F n) / F n` to `deriv f / f` on `sphere z₀ r`.
  have hF_unif : TendstoUniformlyOn F f atTop (Metric.sphere z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open).mp hconv
      (Metric.sphere z₀ r) hsph_sub_U (isCompact_sphere z₀ r)
  have hG_unif : TendstoUniformlyOn (deriv ∘ F) (deriv f) atTop (Metric.sphere z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open).mp hderiv_conv
      (Metric.sphere z₀ r) hsph_sub_U (isCompact_sphere z₀ r)
  have hf_ne_sph : ∀ z ∈ Metric.sphere z₀ r, f z ≠ 0 := by
    intro z hz
    have hprops := hρ_ball (hcl_sub_ball (hsph_sub_cl hz))
    rw [hprops.2.1]
    have hz_ne : z - z₀ ≠ 0 := by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      exact norm_pos_iff.mp (by linarith)
    exact mul_ne_zero (pow_ne_zero k hz_ne) hprops.2.2.2
  have hf_cont_sph : ContinuousOn f (Metric.sphere z₀ r) :=
    (hf_diff.continuousOn).mono hsph_sub_U
  have hderiv_f_cont_sph : ContinuousOn (deriv f) (Metric.sphere z₀ r) :=
    ((hf_diff.deriv hU_open).continuousOn).mono hsph_sub_U
  have hlogderiv_unif :
      TendstoUniformlyOn (fun n z => deriv (F n) z / F n z) (fun z => deriv f z / f z)
        atTop (Metric.sphere z₀ r) :=
    tendstoUniformlyOn_div_of_compact (isCompact_sphere z₀ r) hf_cont_sph hderiv_f_cont_sph
      hf_ne_sph hF_unif hG_unif
  -- 2. For every `n`, `∮ (deriv (F n) / F n) = 0`.
  have hFn_int_zero : ∀ n, ∮ z in C(z₀, r), deriv (F n) z / F n z = 0 := by
    intro n
    have hdiff_ld : DifferentiableOn ℂ (fun z => deriv (F n) z / F n z) U :=
      ((hdiff n).deriv hU_open).div (hdiff n) (hne n)
    have hdc : DiffContOnCl ℂ (fun z => deriv (F n) z / F n z) (Metric.ball z₀ r) :=
      hdiff_ld.diffContOnCl_ball hcl_sub_U
    exact hdc.circleIntegral_eq_zero (le_of_lt hr_pos)
  -- 3. `∮ (deriv (F n) / F n) → ∮ (deriv f / f)`, so `∮ (deriv f / f) = 0`.
  have hFn_cint : ∀ n, CircleIntegrable (fun z => deriv (F n) z / F n z) z₀ r := by
    intro n
    have hcont : ContinuousOn (fun z => deriv (F n) z / F n z) (Metric.sphere z₀ r) :=
      ((((hdiff n).deriv hU_open).div (hdiff n) (hne n)).continuousOn).mono hsph_sub_U
    exact hcont.circleIntegrable (le_of_lt hr_pos)
  have hf_cint : CircleIntegrable (fun z => deriv f z / f z) z₀ r :=
    (hderiv_f_cont_sph.div hf_cont_sph hf_ne_sph).circleIntegrable (le_of_lt hr_pos)
  have htend : Tendsto (fun n => ∮ z in C(z₀, r), deriv (F n) z / F n z)
      atTop (𝓝 (∮ z in C(z₀, r), deriv f z / f z)) :=
    tendsto_circleIntegral_of_tendstoUniformlyOn hr_pos hlogderiv_unif
      (Filter.Eventually.of_forall hFn_cint) hf_cint
  have hf_int_zero : ∮ z in C(z₀, r), deriv f z / f z = 0 := by
    have h0 : Tendsto (fun n => ∮ z in C(z₀, r), deriv (F n) z / F n z) atTop (𝓝 0) := by
      simp_rw [hFn_int_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique htend h0
  -- 4. On `sphere z₀ r`, `deriv f z / f z = k * (z - z₀)⁻¹ + deriv g z / g z`,
  --    whose circle integral is `2 * π * I * k ≠ 0`, contradiction!
  have hld_eq : Set.EqOn (fun z => deriv f z / f z)
      (fun z => (k : ℂ) * (z - z₀)⁻¹ + deriv g z / g z) (Metric.sphere z₀ r) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball z₀ ρ := hcl_sub_ball (hsph_sub_cl hz)
    have hprops := hρ_ball hz_ball
    have hfev_z : f =ᶠ[𝓝 z] fun w => (w - z₀) ^ k * g w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
      exact (hρ_ball hw).2.1
    have hg_diff_z : DifferentiableAt ℂ g z := hprops.2.2.1.differentiableAt
    have hpow_deriv : HasDerivAt (fun w : ℂ => (w - z₀) ^ k) ((k : ℂ) * (z - z₀) ^ (k - 1)) z := by
      have h1 : HasDerivAt (fun w : ℂ => w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
      simpa [Function.comp_def] using (hasDerivAt_pow k (z - z₀)).comp z h1
    have hmul_deriv : HasDerivAt (fun w : ℂ => (w - z₀) ^ k * g w)
        (((k : ℂ) * (z - z₀) ^ (k - 1)) * g z + (z - z₀) ^ k * deriv g z) z :=
      hpow_deriv.mul hg_diff_z.hasDerivAt
    have hderiv_f_z : deriv f z = ((k : ℂ) * (z - z₀) ^ (k - 1)) * g z + (z - z₀) ^ k * deriv g z := by
      rw [hfev_z.deriv_eq, hmul_deriv.deriv]
    have hz_ne : z - z₀ ≠ 0 := by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      exact norm_pos_iff.mp (by linarith)
    have hgz_ne : g z ≠ 0 := hprops.2.2.2
    have hpow_split : (z - z₀) ^ k = (z - z₀) ^ (k - 1) * (z - z₀) := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ]
    dsimp only
    rw [hderiv_f_z, hprops.2.1, hpow_split]
    have hpow_ne : (z - z₀) ^ (k - 1) ≠ 0 := pow_ne_zero _ hz_ne
    field_simp
  have hg_diff_ball : DifferentiableOn ℂ g (Metric.ball z₀ ρ) := fun z hz =>
    (hρ_ball hz).2.2.1.differentiableAt.differentiableWithinAt
  have hg_ld_diff : DifferentiableOn ℂ (fun z => deriv g z / g z) (Metric.ball z₀ ρ) :=
    (hg_diff_ball.deriv Metric.isOpen_ball).div hg_diff_ball fun z hz => (hρ_ball hz).2.2.2
  have hg_int_zero : ∮ z in C(z₀, r), deriv g z / g z = 0 :=
    (hg_ld_diff.diffContOnCl_ball hcl_sub_ball).circleIntegral_eq_zero (le_of_lt hr_pos)
  have h1_cint : CircleIntegrable (fun z : ℂ => (k : ℂ) * (z - z₀)⁻¹) z₀ r := by
    have hcont : ContinuousOn (fun z : ℂ => (k : ℂ) * (z - z₀)⁻¹) (Metric.sphere z₀ r) := by
      refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_)
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      change z - z₀ ≠ 0
      exact norm_pos_iff.mp (by linarith)
    exact hcont.circleIntegrable (le_of_lt hr_pos)
  have h2_cint : CircleIntegrable (fun z => deriv g z / g z) z₀ r :=
    ((hg_ld_diff.continuousOn).mono (hsph_sub_cl.trans hcl_sub_ball)).circleIntegrable (le_of_lt hr_pos)
  have hcalc : ∮ z in C(z₀, r), deriv f z / f z = (k : ℂ) * (2 * Real.pi * I) := by
    rw [circleIntegral.integral_congr (le_of_lt hr_pos) hld_eq,
      circleIntegral.integral_add h1_cint h2_cint, hg_int_zero, add_zero,
      circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr_pos)]
  have hnonzero : (k : ℂ) * (2 * Real.pi * I) ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk_pos)) ?_
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
      Complex.I_ne_zero
  exact hnonzero (hcalc.symm.trans hf_int_zero)

/-- **Hurwitz's theorem (univalent / injective form)**: if `U ⊆ ℂ` is open and connected, and a
sequence `F : ℕ → ℂ → ℂ` of injective holomorphic functions on `U` converges locally uniformly on
`U` to `f : ℂ → ℂ`, then either `f` is injective on `U` or `f` is constant on `U`. -/
theorem hurwitz_injective_or_const {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (F n) U)
    (hinj : ∀ n, Set.InjOn (F n) U)
    (hconv : TendstoLocallyUniformlyOn F f atTop U) :
    Set.InjOn f U ∨ ∃ c : ℂ, ∀ z ∈ U, f z = c := by
  by_cases h : Set.InjOn f U
  · exact Or.inl h
  · right
    have hf_diff : DifferentiableOn ℂ f U :=
      hconv.differentiableOn (Filter.Eventually.of_forall hdiff) hU_open
    have hf_anal : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU_open
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨z₁, hz₁, z₂, hz₂, hfeq, hne12⟩ := h
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open z₂ hz₂
    let r : ℝ := min r₀ (dist z₁ z₂ / 2)
    have hr_pos : 0 < r := lt_min hr₀_pos (half_pos (dist_pos.mpr hne12))
    let B : Set ℂ := Metric.ball z₂ r
    have hB_sub : B ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hB_conn : IsConnected B :=
      ⟨⟨z₂, Metric.mem_ball_self hr_pos⟩, (convex_ball z₂ r).isPreconnected⟩
    let G : ℕ → ℂ → ℂ := fun n z => F n z - F n z₁
    let g : ℂ → ℂ := fun z => f z - f z₁
    have hG_diff : ∀ n, DifferentiableOn ℂ (G n) B := fun n =>
      ((hdiff n).mono hB_sub).sub (differentiableOn_const _)
    have hG_ne : ∀ n, ∀ z ∈ B, G n z ≠ 0 := by
      intro n z hz h0
      have hFz : F n z = F n z₁ := sub_eq_zero.mp h0
      have hzz1 : z = z₁ := hinj n (hB_sub hz) hz₁ hFz
      rw [hzz1, Metric.mem_ball] at hz
      have hle : r ≤ dist z₁ z₂ / 2 := min_le_right _ _
      linarith [dist_pos.mpr hne12]
    have hFz1_tend : Tendsto (fun n => F n z₁) atTop (𝓝 (f z₁)) :=
      hconv.tendsto_at hz₁
    have hG_conv : TendstoLocallyUniformlyOn G g atTop B := by
      have h1 : TendstoLocallyUniformlyOn F f atTop B := hconv.mono hB_sub
      have h2 : TendstoLocallyUniformlyOn (fun n (_ : ℂ) => F n z₁) (fun _ => f z₁) atTop B := by
        refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hFz1_tend ε hε
        filter_upwards [Filter.eventually_ge_atTop N] with n hn _ _
        rw [dist_comm]
        exact hN n hn
      exact h1.sub h2
    rcases hurwitz_eq_zero_or_ne_zero hB_open hB_conn hG_diff hG_ne hG_conv with hg0 | hgne
    · refine ⟨f z₁, ?_⟩
      have hev : f =ᶠ[𝓝 z₂] fun _ => f z₁ := by
        filter_upwards [hB_open.mem_nhds (Metric.mem_ball_self hr_pos)] with z hz
        exact sub_eq_zero.mp (hg0 z hz)
      exact hf_anal.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const)
        hU_conn.isPreconnected hz₂ hev
    · exact (hgne z₂ (Metric.mem_ball_self hr_pos) (sub_eq_zero.mpr hfeq.symm)).elim

end HurwitzComplex

end
