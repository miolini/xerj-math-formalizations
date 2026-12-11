module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harnack's inequality and Harnack's convergence theorem

This file proves Harnack's inequality and Harnack's convergence theorem (`Q1135706` in the Xerj Math
observatory / Mathlib 1000+ list) for harmonic functions `InnerProductSpace.HarmonicOnNhd` on open
subsets of `ℂ`:

* `Harnack.harnack_inequality_closedBall` and `Harnack.harnack_inequality`: **Harnack's inequality**
  for nonnegative harmonic functions on closed and open disks `Metric.ball c R`.
* `Harnack.harmonicOnNhd_of_tendstoLocallyUniformlyOn`: locally uniform limits of harmonic functions
  on an open set `U ⊆ ℂ` are harmonic on `U`.
* `Harnack.harnack_convergence`: **Harnack's convergence theorem** — a pointwise monotone increasing
  sequence of harmonic functions on a connected open set `U ⊆ ℂ` either diverges to `+∞` everywhere
  on `U` or converges locally uniformly on `U` to a harmonic function.
-/

open Filter Topology Metric Complex InnerProductSpace Real

namespace Harnack

/-- The circle average of `(herglotzRieszKernel c w z) * (u z : ℂ)` expressed in terms of the
Cauchy integral `∮ z in C(c, R), (z - w)⁻¹ • (u z : ℂ)` and `Real.circleAverage u c R`. -/
private lemma circleAverage_herglotzRieszKernel_mul_ofReal {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : w ∈ Metric.ball c R) {u : ℂ → ℝ} (hu : ContinuousOn u (Metric.sphere c R)) :
    Real.circleAverage (fun z => herglotzRieszKernel c w z * (u z : ℂ)) c R =
      2 * ((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), (z - w)⁻¹ • (u z : ℂ)) -
        ((Real.circleAverage u c R : ℝ) : ℂ) := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hne_w : ∀ θ : ℝ, circleMap c R θ - w ≠ 0 := fun θ h => by
    have hmem : circleMap c R θ ∈ Metric.sphere c R := circleMap_mem_sphere c (le_of_lt hR) θ
    rw [sub_eq_zero.mp h] at hmem
    rw [Metric.mem_sphere] at hmem
    rw [Metric.mem_ball] at hw
    linarith
  have hkernel_split : ∀ θ : ℝ,
      herglotzRieszKernel c w (circleMap c R θ) * (u (circleMap c R θ) : ℂ) =
        2 * ((2 * Real.pi * Complex.I)⁻¹ * (2 * Real.pi) *
          (deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • (u (circleMap c R θ) : ℂ)))) -
          (u (circleMap c R θ) : ℂ) := fun θ => by
    rw [herglotzRieszKernel_def, deriv_circleMap, smul_eq_mul, smul_eq_mul]
    have hcm : circleMap c R θ - c = circleMap 0 R θ := by simp [circleMap]
    rw [hcm]
    have hden : circleMap 0 R θ - (w - c) = circleMap c R θ - w := by simp [circleMap]; ring
    rw [hden]
    have hne : circleMap c R θ - w ≠ 0 := hne_w θ
    have hnum : circleMap 0 R θ + (w - c) = 2 * circleMap 0 R θ - (circleMap c R θ - w) := by
      simp [circleMap]; ring
    rw [hnum]
    field_simp [hne, h2pi_ne, hI_ne]
  have hint_u : IntervalIntegrable (fun θ => (u (circleMap c R θ) : ℂ)) MeasureTheory.volume 0 (2 * Real.pi) := by
    have hcont : Continuous (fun θ : ℝ => (u (circleMap c R θ) : ℂ)) := by
      refine Complex.continuous_ofReal.comp ?_
      exact hu.comp_continuous (continuous_circleMap c R) fun θ =>
        circleMap_mem_sphere c (le_of_lt hR) θ
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hint_cauchy : IntervalIntegrable
      (fun θ => deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • (u (circleMap c R θ) : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hcont : Continuous (fun θ : ℝ =>
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • (u (circleMap c R θ) : ℂ))) := by
      have h1 : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) := by
        simp_rw [deriv_circleMap]
        exact (continuous_circleMap 0 R).mul continuous_const
      have h2 : Continuous (fun θ : ℝ => (circleMap c R θ - w)⁻¹) :=
        Continuous.inv₀ ((continuous_circleMap c R).sub continuous_const) hne_w
      have h3 : Continuous (fun θ : ℝ => (u (circleMap c R θ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (hu.comp_continuous (continuous_circleMap c R) fun θ =>
            circleMap_mem_sphere c (le_of_lt hR) θ)
      exact h1.smul (h2.smul h3)
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  -- Express both sides as `intervalIntegral` over `0..2*π`.
  rw [Real.circleAverage_def, Real.circleAverage_def, circleIntegral]
  have hcast_int : (((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, u (circleMap c R θ) : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..2 * Real.pi, (u (circleMap c R θ) : ℂ) := by
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat, intervalIntegral.integral_ofReal]
  rw [hcast_int]
  simp_rw [hkernel_split]
  rw [intervalIntegral.integral_sub ((hint_cauchy.const_mul _).const_mul _) hint_u,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, Complex.real_smul]
  push_cast
  field_simp [h2pi_ne, hI_ne]

/-- Passing a uniform limit on `sphere c R` inside `Real.circleAverage`. -/
private lemma tendsto_circleAverage_of_tendstoUniformlyOn {F : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hunif : TendstoUniformlyOn F f atTop (Metric.sphere c R))
    (hF_int : ∀ n, CircleIntegrable (F n) c R)
    (hf_int : CircleIntegrable f c R) :
    Tendsto (fun n => Real.circleAverage (F n) c R) atTop (𝓝 (Real.circleAverage f c R)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, ← Real.circleAverage_sub (hF_int n) hf_int]
  have hle_hi : ∀ z ∈ Metric.sphere c |R|, (F n - f) z ≤ ε / 2 := fun z hz => by
    rw [abs_of_pos hR] at hz
    have h1 := hN n hn z hz
    rw [dist_comm, Real.dist_eq] at h1
    change F n z - f z ≤ ε / 2
    linarith [(abs_lt.mp h1).2]
  have hle_lo : ∀ z ∈ Metric.sphere c |R|, -(ε / 2) ≤ (F n - f) z := fun z hz => by
    rw [abs_of_pos hR] at hz
    have h1 := hN n hn z hz
    rw [dist_comm, Real.dist_eq] at h1
    change -(ε / 2) ≤ F n z - f z
    linarith [(abs_lt.mp h1).1]
  have hhi : Real.circleAverage (F n - f) c R ≤ ε / 2 := by
    have h1 := Real.circleAverage_mono ((hF_int n).sub hf_int) (circleIntegrable_const _ _ _) hle_hi
    rwa [Real.circleAverage_const] at h1
  have hlo : -(ε / 2) ≤ Real.circleAverage (F n - f) c R := by
    have h1 := Real.circleAverage_mono (circleIntegrable_const _ _ _) ((hF_int n).sub hf_int) hle_lo
    rwa [Real.circleAverage_const] at h1
  rw [abs_lt]
  constructor <;> linarith

end Harnack

public section

namespace Harnack

/-- **Harnack's inequality (closed-ball form)**: if `u : ℂ → ℝ` is harmonic on a neighborhood of
`Metric.closedBall c R` (`0 < R`) and nonnegative on `Metric.sphere c R`, then for every
`w ∈ Metric.ball c R`,
`((R - dist w c) / (R + dist w c)) * u c ≤ u w ≤ ((R + dist w c) / (R - dist w c)) * u c`. -/
theorem harnack_inequality_closedBall {u : ℂ → ℝ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (Metric.closedBall c R))
    (hnn : ∀ z ∈ Metric.sphere c R, 0 ≤ u z)
    (hw : w ∈ Metric.ball c R) :
    ((R - dist w c) / (R + dist w c)) * u c ≤ u w ∧
      u w ≤ ((R + dist w c) / (R - dist w c)) * u c := by
  have hu_cont : ContinuousOn u (Metric.sphere c |R|) :=
    hu.continuousOn.mono (by rw [abs_of_pos hR]; exact Metric.sphere_subset_closedBall)
  have hu_int : CircleIntegrable u c R := hu_cont.circleIntegrable'
  have hk_cont : ContinuousOn (Complex.re ∘ herglotzRieszKernel c w) (Metric.sphere c |R|) := by
    have hw_not : w ∉ Metric.sphere c |R| := by
      rw [abs_of_pos hR, Metric.mem_sphere]
      rw [Metric.mem_ball] at hw
      exact ne_of_lt hw
    exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw_not)
  have hku_int : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel c w) • u) c R :=
    (hk_cont.smul hu_cont).circleIntegrable'
  have hpois : Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w) • u) c R = u w :=
    hu.circleAverage_re_herglotzRieszKernel_smul hw
  have hmean : Real.circleAverage u c R = u c := by
    have hu' : HarmonicOnNhd u (Metric.closedBall c |R|) := by rwa [abs_of_pos hR]
    exact hu'.circleAverage_eq
  constructor
  · have hle : ∀ z ∈ Metric.sphere c |R|,
        (((R - dist w c) / (R + dist w c)) • u) z ≤
          ((Complex.re ∘ herglotzRieszKernel c w) • u) z := by
      intro z hz
      rw [abs_of_pos hR] at hz
      change ((R - dist w c) / (R + dist w c)) * u z ≤ (herglotzRieszKernel c w z).re * u z
      rw [herglotzRieszKernel_def]
      have hk := le_re_herglotzRieszKernel hz hw
      rw [← dist_eq_norm] at hk
      exact mul_le_mul_of_nonneg_right hk (hnn z hz)
    have hmono := Real.circleAverage_mono hu_int.const_smul hku_int hle
    rw [Real.circleAverage_smul, hmean, hpois, smul_eq_mul] at hmono
    exact hmono
  · have hle : ∀ z ∈ Metric.sphere c |R|,
        ((Complex.re ∘ herglotzRieszKernel c w) • u) z ≤
          (((R + dist w c) / (R - dist w c)) • u) z := by
      intro z hz
      rw [abs_of_pos hR] at hz
      change (herglotzRieszKernel c w z).re * u z ≤ ((R + dist w c) / (R - dist w c)) * u z
      rw [herglotzRieszKernel_def]
      have hk := re_herglotzRieszKernel_le hz hw
      rw [← dist_eq_norm] at hk
      exact mul_le_mul_of_nonneg_right hk (hnn z hz)
    have hmono := Real.circleAverage_mono hku_int hu_int.const_smul hle
    rw [Real.circleAverage_smul, hmean, hpois, smul_eq_mul] at hmono
    exact hmono

/-- **Harnack's inequality**: if `u : ℂ → ℝ` is harmonic and nonnegative on `Metric.ball c R`
(`0 < R`), then for every `w ∈ Metric.ball c R`,
`((R - dist w c) / (R + dist w c)) * u c ≤ u w ≤ ((R + dist w c) / (R - dist w c)) * u c`. -/
theorem harnack_inequality {u : ℂ → ℝ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (Metric.ball c R))
    (hnn : ∀ z ∈ Metric.ball c R, 0 ≤ u z)
    (hw : w ∈ Metric.ball c R) :
    ((R - dist w c) / (R + dist w c)) * u c ≤ u w ∧
      u w ≤ ((R + dist w c) / (R - dist w c)) * u c := by
  have hr_lt : dist w c < R := Metric.mem_ball.mp hw
  have hIoo_mem : Set.Ioo (dist w c) R ∈ 𝓝[<] R := Ioo_mem_nhdsLT hr_lt
  have hbound : ∀ ρ ∈ Set.Ioo (dist w c) R,
      ((ρ - dist w c) / (ρ + dist w c)) * u c ≤ u w ∧
        u w ≤ ((ρ + dist w c) / (ρ - dist w c)) * u c := fun ρ hρ => by
    have hρ_pos : 0 < ρ := lt_of_le_of_lt dist_nonneg hρ.1
    have hsub : Metric.closedBall c ρ ⊆ Metric.ball c R := Metric.closedBall_subset_ball hρ.2
    exact harnack_inequality_closedBall hρ_pos (hu.mono hsub)
      (fun z hz => hnn z (hsub (Metric.sphere_subset_closedBall hz)))
      (Metric.mem_ball.mpr hρ.1)
  have hden_add : R + dist w c ≠ 0 := by linarith [dist_nonneg (x := w) (y := c)]
  have hden_sub : R - dist w c ≠ 0 := by linarith
  have htend_lo : Tendsto (fun ρ : ℝ => ((ρ - dist w c) / (ρ + dist w c)) * u c) (𝓝[<] R)
      (𝓝 (((R - dist w c) / (R + dist w c)) * u c)) := by
    have hcont : ContinuousAt (fun ρ : ℝ => ((ρ - dist w c) / (ρ + dist w c)) * u c) R :=
      (((continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.add continuousAt_const) hden_add).mul continuousAt_const)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_hi : Tendsto (fun ρ : ℝ => ((ρ + dist w c) / (ρ - dist w c)) * u c) (𝓝[<] R)
      (𝓝 (((R + dist w c) / (R - dist w c)) * u c)) := by
    have hcont : ContinuousAt (fun ρ : ℝ => ((ρ + dist w c) / (ρ - dist w c)) * u c) R :=
      (((continuousAt_id.add continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) hden_sub).mul continuousAt_const)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · exact le_of_tendsto htend_lo (Filter.eventually_of_mem hIoo_mem fun ρ hρ => (hbound ρ hρ).1)
  · exact ge_of_tendsto htend_hi (Filter.eventually_of_mem hIoo_mem fun ρ hρ => (hbound ρ hρ).2)

/-- A locally uniform limit of harmonic functions on an open set `U ⊆ ℂ` is harmonic on `U`. -/
theorem harmonicOnNhd_of_tendstoLocallyUniformlyOn {U : Set ℂ} (hU : IsOpen U)
    {u : ℕ → ℂ → ℝ} {u_lim : ℂ → ℝ}
    (hu : ∀ n, HarmonicOnNhd (u n) U)
    (hconv : TendstoLocallyUniformlyOn u u_lim atTop U) :
    HarmonicOnNhd u_lim U := by
  intro c hc
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU c hc
  let R : ℝ := ρ / 2
  have hR_pos : 0 < R := half_pos hρ_pos
  have hcl_U : Metric.closedBall c R ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [R]; linarith)).trans hρ_sub
  have hunif_cl : TendstoUniformlyOn u u_lim atTop (Metric.closedBall c R) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv
      (Metric.closedBall c R) hcl_U (isCompact_closedBall c R)
  have hunif_sph : TendstoUniformlyOn u u_lim atTop (Metric.sphere c R) :=
    hunif_cl.mono Metric.sphere_subset_closedBall
  have hu_lim_cont_cl : ContinuousOn u_lim (Metric.closedBall c R) :=
    hunif_cl.continuousOn
      ((Filter.Eventually.of_forall fun n => (hu n).continuousOn.mono hcl_U).frequently)
  have hu_lim_cont_sph : ContinuousOn u_lim (Metric.sphere c R) :=
    hu_lim_cont_cl.mono Metric.sphere_subset_closedBall
  -- Define the holomorphic Herglotz–Riesz integral `F` on `ball c R`.
  let F : ℂ → ℂ := fun w =>
    2 * ((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), (z - w)⁻¹ • (u_lim z : ℂ)) -
      ((Real.circleAverage u_lim c R : ℝ) : ℂ)
  have hu_lim_cint : CircleIntegrable (fun z => (u_lim z : ℂ)) c R := by
    have hcont : ContinuousOn (fun z => (u_lim z : ℂ)) (Metric.sphere c |R|) := by
      rw [abs_of_pos hR_pos]
      exact Complex.continuous_ofReal.comp_continuousOn hu_lim_cont_sph
    exact hcont.circleIntegrable'
  have hF_diff : DifferentiableOn ℂ F (Metric.ball c R) := by
    intro w hw
    have hw_not : w ∉ Metric.sphere c |R| := by
      rw [abs_of_pos hR_pos, Metric.mem_sphere]
      rw [Metric.mem_ball] at hw
      exact ne_of_lt hw
    have hd_int : DifferentiableAt ℂ
        (fun x => ∮ z in C(c, R), (z - x)⁻¹ • (u_lim z : ℂ)) w :=
      (Complex.hasDerivAt_circleIntegral_sub_inv_smul hu_lim_cint hw_not).differentiableAt
    exact (((hd_int.const_mul _).const_mul _).sub_const _).differentiableWithinAt
  have hF_an : AnalyticAt ℂ F c :=
    (hF_diff.analyticOnNhd Metric.isOpen_ball) c (Metric.mem_ball_self hR_pos)
  -- Show `(F w).re = u_lim w` for all `w ∈ ball c R`.
  have hF_re : ∀ w ∈ Metric.ball c R, (F w).re = u_lim w := by
    intro w hw
    have hF_eq : F w = Real.circleAverage (fun z => herglotzRieszKernel c w z * (u_lim z : ℂ)) c R :=
      (circleAverage_herglotzRieszKernel_mul_ofReal hR_pos hw hu_lim_cont_sph).symm
    rw [hF_eq]
    have hw_not : w ∉ Metric.sphere c |R| := by
      rw [abs_of_pos hR_pos, Metric.mem_sphere]
      rw [Metric.mem_ball] at hw
      exact ne_of_lt hw
    have hker_cont : ContinuousOn (herglotzRieszKernel c w) (Metric.sphere c |R|) :=
      continuousOn_herglotzRieszKernel_sphere hw_not
    have hprod_int : CircleIntegrable (fun z => herglotzRieszKernel c w z * (u_lim z : ℂ)) c R := by
      refine (hker_cont.mul ?_).circleIntegrable'
      rw [abs_of_pos hR_pos]
      exact Complex.continuous_ofReal.comp_continuousOn hu_lim_cont_sph
    have hre_comm : (Real.circleAverage (fun z => herglotzRieszKernel c w z * (u_lim z : ℂ)) c R).re =
        Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w) • u_lim) c R := by
      have hcomm := Complex.reCLM.circleAverage_comp_comm hprod_int
      have hfun : (Complex.reCLM ∘ fun z => herglotzRieszKernel c w z * (u_lim z : ℂ)) =
          ((Complex.re ∘ herglotzRieszKernel c w) • u_lim) := by
        ext z
        simp [Complex.reCLM_apply, Complex.mul_re]
      rw [← hfun]
      exact hcomm.symm
    rw [hre_comm]
    -- Show `u n w → Real.circleAverage ((re ∘ herglotzRieszKernel c w) • u_lim) c R` and `u n w → u_lim w`.
    have hlim1 : Tendsto (fun n => u n w) atTop (𝓝 (u_lim w)) :=
      hunif_cl.tendsto_at (Metric.ball_subset_closedBall hw)
    have hre_ker_cont : ContinuousOn (Complex.re ∘ herglotzRieszKernel c w) (Metric.sphere c R) := by
      rw [← abs_of_pos hR_pos]
      exact Complex.continuous_re.comp_continuousOn hker_cont
    have hker_bdd : ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Metric.sphere c R,
        |(herglotzRieszKernel c w z).re| ≤ K := by
      have hsph_ne : (Metric.sphere c R).Nonempty := ⟨c + (R : ℂ), by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hR_pos)]⟩
      obtain ⟨z_max, _, hmax⟩ := (isCompact_sphere c R).exists_isMaxOn hsph_ne hre_ker_cont.norm
      refine ⟨‖(herglotzRieszKernel c w z_max).re‖ + 1, by positivity, fun z hz => ?_⟩
      have hle : ‖(herglotzRieszKernel c w z).re‖ ≤ ‖(herglotzRieszKernel c w z_max).re‖ := hmax hz
      rw [Real.norm_eq_abs] at hle
      linarith
    obtain ⟨K, hK_pos, hK_le⟩ := hker_bdd
    have hunif_prod : TendstoUniformlyOn
        (fun n => (Complex.re ∘ herglotzRieszKernel c w) • u n)
        ((Complex.re ∘ herglotzRieszKernel c w) • u_lim) atTop (Metric.sphere c R) := by
      rw [Metric.tendstoUniformlyOn_iff] at hunif_sph ⊢
      intro ε hε
      filter_upwards [hunif_sph (ε / K) (div_pos hε hK_pos)] with n hn z hz
      have h1 := hn z hz
      rw [Real.dist_eq] at h1 ⊢
      change |(herglotzRieszKernel c w z).re * u_lim z - (herglotzRieszKernel c w z).re * u n z| < ε
      rw [← mul_sub, abs_mul]
      calc
        |(herglotzRieszKernel c w z).re| * |u_lim z - u n z|
          ≤ K * |u_lim z - u n z| := mul_le_mul_of_nonneg_right (hK_le z hz) (abs_nonneg _)
        _ < K * (ε / K) := mul_lt_mul_of_pos_left h1 hK_pos
        _ = ε := mul_div_cancel₀ _ (ne_of_gt hK_pos)
    have hlim2 : Tendsto (fun n => u n w) atTop
        (𝓝 (Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w) • u_lim) c R)) := by
      have havg_eq : (fun n => u n w) =
          fun n => Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w) • u n) c R := by
        ext n
        exact ((hu n).mono hcl_U).circleAverage_re_herglotzRieszKernel_smul hw |>.symm
      rw [havg_eq]
      refine tendsto_circleAverage_of_tendstoUniformlyOn hR_pos hunif_prod ?_ ?_
      · intro n
        refine ((Complex.continuous_re.comp_continuousOn hker_cont).smul ?_).circleIntegrable'
        rw [abs_of_pos hR_pos]
        exact (hu n).continuousOn.mono (Metric.sphere_subset_closedBall.trans hcl_U)
      · refine ((Complex.continuous_re.comp_continuousOn hker_cont).smul ?_).circleIntegrable'
        rw [abs_of_pos hR_pos]
        exact hu_lim_cont_sph
    exact tendsto_nhds_unique hlim2 hlim1
  -- Since `u_lim =ᶠ[𝓝 c] fun w => (F w).re` and `F` is analytic at `c`, `u_lim` is harmonic at `c`.
  have hev : u_lim =ᶠ[𝓝 c] fun w => (F w).re := by
    filter_upwards [Metric.ball_mem_nhds c hR_pos] with w hw
    exact (hF_re w hw).symm
  exact (harmonicAt_congr_nhds hev).mpr hF_an.harmonicAt_re

/-- **Harnack's convergence theorem**: let `U ⊆ ℂ` be open and connected, and let `u : ℕ → ℂ → ℝ`
be a pointwise monotone increasing sequence of harmonic functions on `U`. Then either
`u n z → +∞` for every `z ∈ U`, or there exists a harmonic function `u_lim` on `U` such that
`u n → u_lim` locally uniformly on `U`. -/
theorem harnack_convergence {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {u : ℕ → ℂ → ℝ}
    (hu_harm : ∀ n, HarmonicOnNhd (u n) U)
    (hu_mono : ∀ n, ∀ z ∈ U, u n z ≤ u (n + 1) z) :
    (∀ z ∈ U, Tendsto (fun n => u n z) atTop atTop) ∨
      ∃ u_lim : ℂ → ℝ, HarmonicOnNhd u_lim U ∧ TendstoLocallyUniformlyOn u u_lim atTop U := by
  have hmono_le : ∀ {m n : ℕ}, m ≤ n → ∀ z ∈ U, u m z ≤ u n z := by
    intro m n hmn z hz
    exact monotone_nat_of_le_succ (fun k => hu_mono k z hz) hmn
  let S : Set ℂ := {z ∈ U | BddAbove (Set.range (fun n => u n z))}
  let T : Set ℂ := {z ∈ U | Tendsto (fun n => u n z) atTop atTop}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z₀ hz₀
    obtain ⟨hz₀U, M, hM⟩ := hz₀
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀U
    refine ⟨R / 2, half_pos hR_pos, fun w hw => ?_⟩
    have hw_ball : w ∈ Metric.ball z₀ R :=
      Metric.ball_subset_ball (by linarith) hw
    have hwU : w ∈ U := hR_sub hw_ball
    refine ⟨hwU, u 0 w + 3 * (M - u 0 z₀), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hv_harm : HarmonicOnNhd (fun z => u n z - u 0 z) (Metric.ball z₀ R) :=
      ((hu_harm n).sub (hu_harm 0)).mono hR_sub
    have hv_nn : ∀ z ∈ Metric.ball z₀ R, 0 ≤ u n z - u 0 z := fun z hz =>
      sub_nonneg.mpr (hmono_le (Nat.zero_le n) z (hR_sub hz))
    have hhi := (harnack_inequality hR_pos hv_harm hv_nn hw_ball).2
    have hdist_le : dist w z₀ ≤ R / 2 := le_of_lt (Metric.mem_ball.mp hw)
    have hfac_le : (R + dist w z₀) / (R - dist w z₀) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hun0 : u n z₀ ≤ M := hM ⟨n, rfl⟩
    have hdiff_nn : 0 ≤ u n z₀ - u 0 z₀ := hv_nn z₀ (Metric.mem_ball_self hR_pos)
    have hstep1 : ((R + dist w z₀) / (R - dist w z₀)) * (u n z₀ - u 0 z₀) ≤
        3 * (u n z₀ - u 0 z₀) := mul_le_mul_of_nonneg_right hfac_le hdiff_nn
    linarith
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro z₀ hz₀
    obtain ⟨hz₀U, hz₀_tend⟩ := hz₀
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀U
    refine ⟨R / 2, half_pos hR_pos, fun w hw => ?_⟩
    have hw_ball : w ∈ Metric.ball z₀ R := Metric.ball_subset_ball (by linarith) hw
    have hwU : w ∈ U := hR_sub hw_ball
    refine ⟨hwU, ?_⟩
    rw [Filter.tendsto_atTop_atTop] at hz₀_tend ⊢
    intro b
    obtain ⟨N, hN⟩ := hz₀_tend (u 0 z₀ + 3 * max (b - u 0 w) 0)
    refine ⟨N, fun n hn => ?_⟩
    have hv_harm : HarmonicOnNhd (fun z => u n z - u 0 z) (Metric.ball z₀ R) :=
      ((hu_harm n).sub (hu_harm 0)).mono hR_sub
    have hv_nn : ∀ z ∈ Metric.ball z₀ R, 0 ≤ u n z - u 0 z := fun z hz =>
      sub_nonneg.mpr (hmono_le (Nat.zero_le n) z (hR_sub hz))
    have hlo := (harnack_inequality hR_pos hv_harm hv_nn hw_ball).1
    have hdist_le : dist w z₀ ≤ R / 2 := le_of_lt (Metric.mem_ball.mp hw)
    have hfac_ge : (1 / 3 : ℝ) ≤ (R - dist w z₀) / (R + dist w z₀) := by
      rw [le_div_iff₀ (by linarith [dist_nonneg (x := w) (y := z₀)])]
      linarith
    have hdiff_nn : 0 ≤ u n z₀ - u 0 z₀ := hv_nn z₀ (Metric.mem_ball_self hR_pos)
    have hstep1 : (1 / 3 : ℝ) * (u n z₀ - u 0 z₀) ≤
        ((R - dist w z₀) / (R + dist w z₀)) * (u n z₀ - u 0 z₀) :=
      mul_le_mul_of_nonneg_right hfac_ge hdiff_nn
    have hNz := hN n hn
    have hmax_le : b - u 0 w ≤ max (b - u 0 w) 0 := le_max_left _ _
    linarith
  have hcover : U ⊆ S ∪ T := by
    intro z hz
    by_cases hbdd : BddAbove (Set.range (fun n => u n z))
    · exact Or.inl ⟨hz, hbdd⟩
    · refine Or.inr ⟨hz, ?_⟩
      rw [Filter.tendsto_atTop_atTop]
      intro b
      have hnot_ub : ¬ (∀ n, u n z ≤ b) := fun h =>
        hbdd ⟨b, by rintro _ ⟨n, rfl⟩; exact h n⟩
      push Not at hnot_ub
      obtain ⟨N, hN⟩ := hnot_ub
      exact ⟨N, fun n hn => le_trans (le_of_lt hN) (hmono_le hn z hz)⟩
  have hdisj : U ∩ (S ∩ T) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨_, M, hM⟩ ⟨_, htend⟩
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htend (M + 1)
    have h1 : u N z ≤ M := hM ⟨N, rfl⟩
    have h2 : M + 1 ≤ u N z := hN N (le_refl N)
    linarith
  -- By connectedness of `U`, either `U ∩ S = ∅` (so `U ⊆ T`) or `U ∩ T = ∅` (so `U ⊆ S`).
  have hsplit := hU_conn.isPreconnected S T hS_open hT_open hcover
  by_cases hUS : (U ∩ S).Nonempty
  · right
    have hUT_empty : ¬ (U ∩ T).Nonempty := fun hUT => by
      obtain ⟨z, hz⟩ := hsplit hUS hUT
      rw [hdisj] at hz
      exact hz
    have hU_sub_S : U ⊆ S := fun z hz => by
      rcases hcover hz with hS | hT
      · exact hS
      · exact absurd ⟨z, hz, hT⟩ hUT_empty
    let u_lim : ℂ → ℝ := fun z => ⨆ n : ℕ, u n z
    have hpt_tend : ∀ z ∈ U, Tendsto (fun n => u n z) atTop (𝓝 (u_lim z)) := fun z hz =>
      tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => hu_mono k z hz) (hU_sub_S hz).2
    have hloc_unif : TendstoLocallyUniformlyOn u u_lim atTop U := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε c hc
      obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_open c hc
      have hnhds : Metric.closedBall c (R / 2) ∈ 𝓝[U] c :=
        mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds c (half_pos hR_pos))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt_tend c hc) (ε / 4) (by positivity)
      refine ⟨Metric.closedBall c (R / 2), hnhds, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop N] with m hm w hw
      have hw_ball : w ∈ Metric.ball c R :=
        Metric.closedBall_subset_ball (by linarith) hw
      have hwU : w ∈ U := hR_sub hw_ball
      have hdiff_le : ∀ n, m ≤ n → u n w - u m w ≤ 3 * (u n c - u m c) := fun n hmn => by
        have hv_harm : HarmonicOnNhd (fun z => u n z - u m z) (Metric.ball c R) :=
          ((hu_harm n).sub (hu_harm m)).mono hR_sub
        have hv_nn : ∀ z ∈ Metric.ball c R, 0 ≤ u n z - u m z := fun z hz =>
          sub_nonneg.mpr (hmono_le hmn z (hR_sub hz))
        have hhi := (harnack_inequality hR_pos hv_harm hv_nn hw_ball).2
        have hdist_le : dist w c ≤ R / 2 := Metric.mem_closedBall.mp hw
        have hfac_le : (R + dist w c) / (R - dist w c) ≤ 3 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have hstep := mul_le_mul_of_nonneg_right hfac_le (hv_nn c (Metric.mem_ball_self hR_pos))
        linarith
      have hlim_sub : Tendsto (fun n => u n w - u m w) atTop (𝓝 (u_lim w - u m w)) :=
        (hpt_tend w hwU).sub tendsto_const_nhds
      have hlim_rhs : Tendsto (fun n => 3 * (u n c - u m c)) atTop (𝓝 (3 * (u_lim c - u m c))) :=
        tendsto_const_nhds.mul ((hpt_tend c hc).sub tendsto_const_nhds)
      have hlim_le : u_lim w - u m w ≤ 3 * (u_lim c - u m c) :=
        le_of_tendsto_of_tendsto hlim_sub hlim_rhs
          (Filter.eventually_atTop.mpr ⟨m, hdiff_le⟩)
      have hlim_ge : 0 ≤ u_lim w - u m w :=
        ge_of_tendsto hlim_sub (Filter.eventually_atTop.mpr ⟨m, fun n hmn =>
          sub_nonneg.mpr (hmono_le hmn w hwU)⟩)
      have hmc : |u m c - u_lim c| < ε / 4 := by
        simpa [Real.dist_eq] using hN m hm
      have hmc' : u_lim c - u m c < ε / 4 := by linarith [(abs_lt.mp hmc).1]
      rw [Real.dist_eq, abs_of_nonneg hlim_ge]
      linarith
    exact ⟨u_lim, harmonicOnNhd_of_tendstoLocallyUniformlyOn hU_open hu_harm hloc_unif, hloc_unif⟩
  · left
    intro z hz
    rcases hcover hz with hS | hT
    · exact absurd ⟨z, hz, hS⟩ hUS
    · exact hT.2

end Harnack

end
