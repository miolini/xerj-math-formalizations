/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Rado's Theorem

We formalize **Rado's theorem** (`rado_theorem`):
If `U : Set ℂ` is open, `f : ℂ → ℂ` is continuous on `U`, and `f` is holomorphic on
`{z ∈ U | f z ≠ 0}`, then `f` is holomorphic on all of `U`.

## Proof Outline

1. By translation and scaling, it suffices to show `f` is holomorphic on `ball 0 1`
   when `f` is continuous on `closedBall 0 1`, holomorphic on `Ω := {z ∈ ball 0 1 | f z ≠ 0}`,
   and `‖f z‖ ≤ 1` on `closedBall 0 1`.
2. Let `g` be the Poisson integral of `f|_{sphere 0 1}` on `ball 0 1`, extended by `f` on
   `sphere 0 1`. We prove `g` is continuous on `closedBall 0 1` and `g = Re H₁ + I * Re H₂`
   on `ball 0 1` for holomorphic functions `H₁, H₂`.
3. For any `ε > 0` and `θ : ℝ`, the function
   `φ_ε(z) = (exp (θ * I) * (f z - g z)).re + ε * Real.log ‖f z‖`
   satisfies the local mean value property on `Ω`, has `lim sup ≤ 0` at `sphere 0 1`, and
   tends to `-∞` at `{z ∈ ball 0 1 | f z = 0}`. By the maximum principle, `φ_ε ≤ 0` on `Ω`.
   Letting `ε → 0⁺` gives `f = g` on `Ω`.
4. Since `g = Re H₁ + I * Re H₂`, `conj (∂g/∂z̄)` is holomorphic on `ball 0 1` and vanishes
   on `Ω`. By the identity principle, `g` is holomorphic on all of `ball 0 1`.
5. Finally, if `Ω` is dense in `ball 0 1`, then `f = g` on `ball 0 1` by continuity;
   otherwise `{z ∈ ball 0 1 | f z = 0}` has nonempty interior, so `frontier Ω ∩ ball 0 1`
   is uncountable (by parallel line segments) and `g` vanishes on `frontier Ω ∩ ball 0 1`,
   forcing `g ≡ 0` by the identity principle, contradicting `g = f ≠ 0` on `Ω`.

## Main Results

- `RadoTheorem.rado_theorem`: Rado's removable singularity theorem for zero sets.
- `RadoTheorem.rado_theorem_ball`: Rado's theorem on an open ball `Metric.ball c r`.
-/

@[expose] public section

namespace RadoTheorem

open Complex Metric Set Filter Topology

section PoissonBoundary

open Classical

private noncomputable def poissonExt (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w ∈ ball (0 : ℂ) 1 then
    Real.circleAverage (fun z => poissonKernel 0 w z • f z) 0 1
  else
    f w

private lemma poissonKernel_nonneg_of_mem_ball {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ sphere (0 : ℂ) 1) : 0 ≤ poissonKernel 0 w z := by
  rw [poissonKernel_def]
  simp only [sub_zero, mem_sphere_zero_iff_norm.mp hz, one_pow]
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hnum : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  exact div_nonneg hnum (sq_nonneg _)

private lemma circleAverage_poissonKernel_eq_one {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Real.circleAverage (poissonKernel 0 w) 0 1 = 1 := by
  have h1 : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).diffContOnCl
  have h2 := h1.circleAverage_poissonKernel_smul hw
  have hre := congrArg Complex.re h2
  have hi : CircleIntegrable (fun z => (poissonKernel 0 w • fun _ : ℂ => (1 : ℂ)) z) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact ((continuousOn_poissonKernel_sphere (by
      rw [abs_of_pos zero_lt_one]; exact fun hm =>
        (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hm))).mono (by
      rw [abs_of_pos zero_lt_one])).smul continuousOn_const
  have hre2 := Complex.reCLM.circleAverage_comp_comm hi
  dsimp only [Function.comp_def, Complex.reCLM_apply, Pi.smul_apply, real_smul, smul_eq_mul,
    mul_one] at hre2
  rw [← hre2] at hre
  simpa using hre

private lemma continuousOn_poissonExt {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) :
    ContinuousOn (poissonExt f) (closedBall 0 1) := by
  have h_sphere_cont : ContinuousOn f (sphere 0 1) := hf.mono sphere_subset_closedBall
  have h_ball_cont : ContinuousOn (poissonExt f) (ball 0 1) := by
    have h_herg1 : AnalyticOnNhd ℂ
        (fun w => Real.circleAverage (fun z => herglotzRieszKernel 0 w z • ((f z).re : ℂ)) 0 1)
        (ball 0 1) := by
      refine (analyticOnNhd_circleAverage_herglotzRieszKernel_smul ?_).mono (fun w hw => ?_)
      · apply ContinuousOn.circleIntegrable zero_le_one
        exact continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn h_sphere_cont)
      · rw [mem_compl_iff, abs_of_pos zero_lt_one]
        exact fun hm => (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hm)
    have h_herg2 : AnalyticOnNhd ℂ
        (fun w => Real.circleAverage (fun z => herglotzRieszKernel 0 w z • ((f z).im : ℂ)) 0 1)
        (ball 0 1) := by
      refine (analyticOnNhd_circleAverage_herglotzRieszKernel_smul ?_).mono (fun w hw => ?_)
      · apply ContinuousOn.circleIntegrable zero_le_one
        exact continuous_ofReal.comp_continuousOn (continuous_im.comp_continuousOn h_sphere_cont)
      · rw [mem_compl_iff, abs_of_pos zero_lt_one]
        exact fun hm => (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hm)
    have h_eq : EqOn (poissonExt f)
        (fun w =>
          ((Real.circleAverage (fun z => herglotzRieszKernel 0 w z • ((f z).re : ℂ)) 0 1).re : ℂ) +
          I * ((Real.circleAverage (fun z => herglotzRieszKernel 0 w z • ((f z).im : ℂ)) 0 1).re : ℂ))
        (ball 0 1) := by
      intro w hw
      dsimp only [poissonExt]
      rw [ite_eq_left_iff.mpr (fun h => absurd hw h)]
      have hw_not : w ∉ sphere (0 : ℂ) |1| := by
        rw [abs_of_pos zero_lt_one]; exact fun hm =>
          (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hm)
      have hk_int : ContinuousOn (fun z => herglotzRieszKernel 0 w z) (sphere 0 1) := by
        intro z hz
        refine ContinuousAt.continuousWithinAt ?_
        simp only [herglotzRieszKernel_def, sub_zero]
        have hzw : z - w ≠ 0 := sub_ne_zero.mpr (fun h => hw_not (by
          rw [abs_of_pos zero_lt_one, ← h]; exact hz))
        exact (continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const) hzw
      have h_pk : Real.circleAverage (fun z => poissonKernel 0 w z • f z) 0 1 =
          Real.circleAverage (fun z =>
            (poissonKernel 0 w z * (f z).re : ℂ) + I * (poissonKernel 0 w z * (f z).im : ℂ)) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z _
        apply Complex.ext <;> simp [real_smul]
      rw [h_pk]
      have h_re_smul : ∀ (g : ℂ → ℝ), ContinuousOn g (sphere 0 1) →
          ((Real.circleAverage (fun z => herglotzRieszKernel 0 w z • (g z : ℂ)) 0 1).re : ℂ) =
          Real.circleAverage (fun z => (poissonKernel 0 w z * g z : ℂ)) 0 1 := by
        intro g hg
        have hi : CircleIntegrable (fun z => herglotzRieszKernel 0 w z • (g z : ℂ)) 0 1 := by
          apply ContinuousOn.circleIntegrable zero_le_one
          exact hk_int.smul (continuous_ofReal.comp_continuousOn hg)
        have hre := Complex.reCLM.circleAverage_comp_comm hi
        dsimp only [Function.comp_def, Complex.reCLM_apply] at hre
        simp only [smul_eq_mul, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hre
        have hi_r : CircleIntegrable (fun z => poissonKernel 0 w z * g z) 0 1 := by
          apply ContinuousOn.circleIntegrable zero_le_one
          exact ((continuousOn_poissonKernel_sphere hw_not).mono (by
            rw [abs_of_pos zero_lt_one])).mul hg
        have hof := Complex.ofRealCLM.circleAverage_comp_comm hi_r
        dsimp only [Function.comp_def, Complex.ofRealCLM_apply] at hof
        simp_rw [smul_eq_mul]
        rw [← hre]
        have h_eq_ofReal : Real.circleAverage (fun z => (poissonKernel 0 w z : ℂ) * (g z : ℂ)) 0 1 =
            Real.circleAverage (fun z => ((poissonKernel 0 w z * g z : ℝ) : ℂ)) 0 1 := by
          apply Real.circleAverage_congr_sphere; intro z _; simp
        rw [h_eq_ofReal, hof]
        congr 1
        apply Real.circleAverage_congr_sphere
        intro z _; simp [poissonKernel_eq_re_herglotzRieszKernel]
      have h_pk_cont : ContinuousOn (fun z => (poissonKernel 0 w z : ℂ)) (sphere 0 1) :=
        continuous_ofReal.comp_continuousOn ((continuousOn_poissonKernel_sphere hw_not).mono (by
          rw [abs_of_pos zero_lt_one]))
      have hi_a : CircleIntegrable (fun z => (poissonKernel 0 w z : ℂ) * ((f z).re : ℂ)) 0 1 := by
        apply ContinuousOn.circleIntegrable zero_le_one
        exact h_pk_cont.mul (continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn h_sphere_cont))
      have hi_b : CircleIntegrable (fun z => I * ((poissonKernel 0 w z : ℂ) * ((f z).im : ℂ))) 0 1 := by
        apply ContinuousOn.circleIntegrable zero_le_one
        exact continuousOn_const.mul
          (h_pk_cont.mul (continuous_ofReal.comp_continuousOn (continuous_im.comp_continuousOn h_sphere_cont)))
      have hi_b0 : CircleIntegrable (fun z => (poissonKernel 0 w z : ℂ) * ((f z).im : ℂ)) 0 1 := by
        apply ContinuousOn.circleIntegrable zero_le_one
        exact h_pk_cont.mul (continuous_ofReal.comp_continuousOn (continuous_im.comp_continuousOn h_sphere_cont))
      have h_pk2 : Real.circleAverage (fun z => poissonKernel 0 w z • f z) 0 1 =
          Real.circleAverage (fun z =>
            ((poissonKernel 0 w z : ℂ) * ((f z).re : ℂ)) +
            I * ((poissonKernel 0 w z : ℂ) * ((f z).im : ℂ))) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z _
        apply Complex.ext <;> simp [real_smul]
      rw [Real.circleAverage_fun_add hi_a hi_b]
      have hre1 := h_re_smul (fun z => (f z).re) (continuous_re.comp_continuousOn h_sphere_cont)
      have hre2 := h_re_smul (fun z => (f z).im) (continuous_im.comp_continuousOn h_sphere_cont)
      have h_mul_I := ((ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ).circleAverage_comp_comm hi_b0
      change Real.circleAverage (fun z => I * ((poissonKernel 0 w z : ℂ) * ((f z).im : ℂ))) 0 1 =
        I * Real.circleAverage (fun z => (poissonKernel 0 w z : ℂ) * ((f z).im : ℂ)) 0 1 at h_mul_I
      rw [h_mul_I]
      have hre1' : Real.circleAverage (fun z => (poissonKernel 0 w z : ℂ) * ↑(f z).re) 0 1 =
          Real.circleAverage (fun z => ↑(poissonKernel 0 w z * (f z).re)) 0 1 := by
        apply Real.circleAverage_congr_sphere; intro z _; simp
      have hre2' : Real.circleAverage (fun z => (poissonKernel 0 w z : ℂ) * ↑(f z).im) 0 1 =
          Real.circleAverage (fun z => ↑(poissonKernel 0 w z * (f z).im)) 0 1 := by
        apply Real.circleAverage_congr_sphere; intro z _; simp
      rw [← hre1, ← hre2]
    refine ContinuousOn.congr ?_ h_eq
    exact (continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn h_herg1.continuousOn)).add
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
        (continuous_re.comp_continuousOn h_herg2.continuousOn)))
  -- Now prove continuity at every point of closedBall 0 1
  intro z₀ hz₀
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz₀) with hz₀_eq | hz₀_lt
  · -- z₀ ∈ sphere 0 1: boundary continuity
    have hz₀_sph : z₀ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hz₀_eq
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have h_f_cont : ContinuousWithinAt f (closedBall 0 1) z₀ := hf z₀ hz₀
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at h_f_cont
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := h_f_cont (ε / 2) (half_pos hε)
    have h_bd : ∃ M : ℝ, 0 < M ∧ ∀ z ∈ sphere (0 : ℂ) 1, ‖f z - f z₀‖ ≤ M := by
      have h_comp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
      obtain ⟨z_m, _, hz_m⟩ := h_comp.exists_isMaxOn ⟨z₀, hz₀_sph⟩
        (h_sphere_cont.sub continuousOn_const).norm
      refine ⟨‖f z_m - f z₀‖ + 1, by positivity, fun z hz => ?_⟩
      have hz' : ‖f z - f z₀‖ ≤ ‖f z_m - f z₀‖ := hz_m hz
      linarith
    obtain ⟨M, hM_pos, hM_le⟩ := h_bd
    let η := min (δ / 2) (ε * (δ / 2) ^ 2 / (4 * M))
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by positivity)
    refine ⟨η, hη_pos, fun w hw_cl hw_dist => ?_⟩
    have hw_dist' : ‖w - z₀‖ < η := by simpa [Complex.dist_eq] using hw_dist
    have h_ext_sph : poissonExt f z₀ = f z₀ := by
      dsimp only [poissonExt]
      split_ifs with hz0
      · exact absurd hz₀_eq (mem_ball_zero_iff.mp hz0).ne
      · rfl
    rw [h_ext_sph, Complex.dist_eq]
    by_cases hw_ball : w ∈ ball (0 : ℂ) 1
    · dsimp only [poissonExt]
      rw [ite_eq_left_iff.mpr (fun h => absurd hw_ball h)]
      have hw_not : w ∉ sphere (0 : ℂ) |1| := by
        rw [abs_of_pos zero_lt_one]; exact fun hm =>
          (mem_ball_zero_iff.mp hw_ball).ne (mem_sphere_zero_iff_norm.mp hm)
      have h_pk_one : Real.circleAverage (poissonKernel 0 w) 0 1 = 1 :=
        circleAverage_poissonKernel_eq_one hw_ball
      have h_const_avg : Real.circleAverage (fun z => poissonKernel 0 w z • f z₀) 0 1 = f z₀ := by
        have h_eq_fn : (fun z => poissonKernel 0 w z • f z₀) =
            (fun z => (poissonKernel 0 w z : ℂ) * f z₀) := by
          ext z; simp [real_smul]
        have hi_pk : CircleIntegrable (poissonKernel 0 w) 0 1 := by
          apply ContinuousOn.circleIntegrable zero_le_one
          exact (continuousOn_poissonKernel_sphere hw_not).mono (by rw [abs_of_pos zero_lt_one])
        have h_smul_right :=
          (((ContinuousLinearMap.mul ℝ ℂ).flip (f z₀)).comp Complex.ofRealCLM).circleAverage_comp_comm hi_pk
        dsimp only [Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
          Complex.ofRealCLM_apply] at h_smul_right
        rw [h_eq_fn, h_smul_right, h_pk_one, ofReal_one, one_mul]
      have hi1 : CircleIntegrable (fun z => poissonKernel 0 w z • f z) 0 1 := by
        apply ContinuousOn.circleIntegrable zero_le_one
        exact ((continuousOn_poissonKernel_sphere hw_not).mono (by
          rw [abs_of_pos zero_lt_one])).smul h_sphere_cont
      have hi2 : CircleIntegrable (fun z => poissonKernel 0 w z • f z₀) 0 1 := by
        apply ContinuousOn.circleIntegrable zero_le_one
        exact ((continuousOn_poissonKernel_sphere hw_not).mono (by
          rw [abs_of_pos zero_lt_one])).smul continuousOn_const
      rw [← h_const_avg, ← Real.circleAverage_fun_sub hi1 hi2]
      have h_bound_fn : ∀ z ∈ sphere (0 : ℂ) 1,
          ‖poissonKernel 0 w z • f z - poissonKernel 0 w z • f z₀‖ ≤
          poissonKernel 0 w z * (ε / 2) +
            (2 * ‖w - z₀‖ / (δ / 2) ^ 2) * M := by
        intro z hz
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg_of_mem_ball hw_ball hz)]
        by_cases hzz₀ : ‖z - z₀‖ < δ
        · have hf_lt : ‖f z - f z₀‖ < ε / 2 := by
            have := hδ_spec (sphere_subset_closedBall hz) (by simpa [Complex.dist_eq] using hzz₀)
            simpa [Complex.dist_eq] using this
          have h1 : poissonKernel 0 w z * ‖f z - f z₀‖ ≤ poissonKernel 0 w z * (ε / 2) :=
            mul_le_mul_of_nonneg_left (le_of_lt hf_lt) (poissonKernel_nonneg_of_mem_ball hw_ball hz)
          have h2 : 0 ≤ (2 * ‖w - z₀‖ / (δ / 2) ^ 2) * M := by positivity
          linarith
        · push Not at hzz₀
          have hzw_ge : δ / 2 ≤ ‖z - w‖ := by
            have h1 : ‖z - z₀‖ ≤ ‖z - w‖ + ‖w - z₀‖ := by
              calc ‖z - z₀‖ = ‖(z - w) + (w - z₀)‖ := by ring_nf
                _ ≤ ‖z - w‖ + ‖w - z₀‖ := norm_add_le _ _
            have h2 : ‖w - z₀‖ < δ / 2 := lt_of_lt_of_le hw_dist' (min_le_left _ _)
            linarith
          have h_pk_le : poissonKernel 0 w z ≤ 2 * ‖w - z₀‖ / (δ / 2) ^ 2 := by
            rw [poissonKernel_def]
            simp only [sub_zero, mem_sphere_zero_iff_norm.mp hz, one_pow]
            have hnum : 1 - ‖w‖ ^ 2 ≤ 2 * ‖w - z₀‖ := by
              have h1w : 1 - ‖w‖ ≤ ‖w - z₀‖ := by
                have := norm_sub_norm_le z₀ w
                rw [hz₀_eq, norm_sub_rev] at this
                exact this
              have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
              have h1pw : 1 + ‖w‖ ≤ 2 := by linarith
              calc 1 - ‖w‖ ^ 2 = (1 + ‖w‖) * (1 - ‖w‖) := by ring
                _ ≤ 2 * (1 - ‖w‖) := mul_le_mul_of_nonneg_right h1pw (by linarith)
                _ ≤ 2 * ‖w - z₀‖ := mul_le_mul_of_nonneg_left h1w zero_le_two
            have hden : (δ / 2) ^ 2 ≤ ‖z - w‖ ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (z - w)]) hzw_ge
            calc (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2
                ≤ (1 - ‖w‖ ^ 2) / (δ / 2) ^ 2 :=
                  div_le_div_of_nonneg_left (by nlinarith [mem_ball_zero_iff.mp hw_ball, norm_nonneg w])
                    (sq_pos_of_pos (half_pos hδ_pos)) hden
              _ ≤ 2 * ‖w - z₀‖ / (δ / 2) ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg _)
          have h1 : poissonKernel 0 w z * ‖f z - f z₀‖ ≤ (2 * ‖w - z₀‖ / (δ / 2) ^ 2) * M :=
            mul_le_mul h_pk_le (hM_le z hz) (norm_nonneg _) (by positivity)
          have h2 : 0 ≤ poissonKernel 0 w z * (ε / 2) :=
            mul_nonneg (poissonKernel_nonneg_of_mem_ball hw_ball hz) (le_of_lt (half_pos hε))
          linarith
      have h_norm_le : ‖Real.circleAverage (fun z => poissonKernel 0 w z • f z - poissonKernel 0 w z • f z₀) 0 1‖ ≤
          Real.circleAverage (fun z => poissonKernel 0 w z * (ε / 2) +
            (2 * ‖w - z₀‖ / (δ / 2) ^ 2) * M) 0 1 := by
        refine le_trans Real.norm_circleAverage_le_circleAverage_norm ?_
        apply Real.circleAverage_mono
        · apply ContinuousOn.circleIntegrable zero_le_one
          exact ((((continuousOn_poissonKernel_sphere hw_not).mono (by
            rw [abs_of_pos zero_lt_one])).smul h_sphere_cont).sub
            (((continuousOn_poissonKernel_sphere hw_not).mono (by
              rw [abs_of_pos zero_lt_one])).smul continuousOn_const)).norm
        · apply ContinuousOn.circleIntegrable zero_le_one
          exact (((continuousOn_poissonKernel_sphere hw_not).mono (by
            rw [abs_of_pos zero_lt_one])).mul continuousOn_const).add continuousOn_const
        · intro z hz
          rw [abs_of_pos zero_lt_one] at hz
          exact h_bound_fn z hz
      have h_rhs : Real.circleAverage (fun z => poissonKernel 0 w z * (ε / 2) +
          (2 * ‖w - z₀‖ / (δ / 2) ^ 2) * M) 0 1 =
          ε / 2 + (2 * ‖w - z₀‖ / (δ / 2) ^ 2) * M := by
        have hi_a : CircleIntegrable (fun z => poissonKernel 0 w z * (ε / 2)) 0 1 := by
          apply ContinuousOn.circleIntegrable zero_le_one
          exact ((continuousOn_poissonKernel_sphere hw_not).mono (by
            rw [abs_of_pos zero_lt_one])).mul continuousOn_const
        have hi_b : CircleIntegrable (fun _ : ℂ => (2 * ‖w - z₀‖ / (δ / 2) ^ 2) * M) 0 1 :=
          continuousOn_const.circleIntegrable zero_le_one
        have h_mul_r : Real.circleAverage (fun z => poissonKernel 0 w z * (ε / 2)) 0 1 =
            Real.circleAverage (poissonKernel 0 w) 0 1 * (ε / 2) := by
          simp_rw [mul_comm (poissonKernel 0 w _) (ε / 2), ← smul_eq_mul]
          rw [Real.circleAverage_fun_smul, smul_eq_mul, smul_eq_mul, mul_comm]
        rw [Real.circleAverage_fun_add hi_a hi_b, h_mul_r, h_pk_one, one_mul,
          Real.circleAverage_const]
      have h_lt : (2 * ‖w - z₀‖ / (δ / 2) ^ 2) * M < ε / 2 := by
        have hw2 : ‖w - z₀‖ < ε * (δ / 2) ^ 2 / (4 * M) := lt_of_lt_of_le hw_dist' (min_le_right _ _)
        have hden : 0 < (δ / 2) ^ 2 := sq_pos_of_pos (half_pos hδ_pos)
        calc (2 * ‖w - z₀‖ / (δ / 2) ^ 2) * M
            < (2 * (ε * (δ / 2) ^ 2 / (4 * M)) / (δ / 2) ^ 2) * M := by
              gcongr
          _ = ε / 2 := by field_simp; ring
      linarith
    · dsimp only [poissonExt]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hw_ball)]
      have h_w_lt : ‖w - z₀‖ < δ :=
        lt_trans (lt_of_lt_of_le hw_dist' (min_le_left _ _)) (half_lt_self hδ_pos)
      have := hδ_spec hw_cl (by simpa [Complex.dist_eq] using h_w_lt)
      simpa [Complex.dist_eq] using lt_trans this (half_lt_self hε)
  · -- z₀ ∈ ball 0 1: interior continuity
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz₀_lt
    exact (h_ball_cont z₀ hz₀_ball).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz₀_ball))

private noncomputable def poissonHerg1 (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun z => herglotzRieszKernel 0 w z • ((f z).re : ℂ)) 0 1

private noncomputable def poissonHerg2 (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun z => herglotzRieszKernel 0 w z • ((f z).im : ℂ)) 0 1

private lemma analyticOnNhd_poissonHerg1 {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) :
    AnalyticOnNhd ℂ (poissonHerg1 f) (ball 0 1) := by
  refine (analyticOnNhd_circleAverage_herglotzRieszKernel_smul ?_).mono (fun w hw => ?_)
  · apply ContinuousOn.circleIntegrable zero_le_one
    exact continuous_ofReal.comp_continuousOn
      (continuous_re.comp_continuousOn (hf.mono sphere_subset_closedBall))
  · rw [mem_compl_iff, abs_of_pos zero_lt_one]
    exact fun hm => (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hm)

private lemma analyticOnNhd_poissonHerg2 {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) :
    AnalyticOnNhd ℂ (poissonHerg2 f) (ball 0 1) := by
  refine (analyticOnNhd_circleAverage_herglotzRieszKernel_smul ?_).mono (fun w hw => ?_)
  · apply ContinuousOn.circleIntegrable zero_le_one
    exact continuous_ofReal.comp_continuousOn
      (continuous_im.comp_continuousOn (hf.mono sphere_subset_closedBall))
  · rw [mem_compl_iff, abs_of_pos zero_lt_one]
    exact fun hm => (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hm)

private lemma poissonExt_eq_herg {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) :
    EqOn (poissonExt f)
      (fun w => ((poissonHerg1 f w).re : ℂ) + I * ((poissonHerg2 f w).re : ℂ))
      (ball 0 1) := by
  have h_sphere_cont : ContinuousOn f (sphere 0 1) := hf.mono sphere_subset_closedBall
  intro w hw
  dsimp only [poissonExt, poissonHerg1, poissonHerg2]
  rw [ite_eq_left_iff.mpr (fun h => absurd hw h)]
  have hw_not : w ∉ sphere (0 : ℂ) |1| := by
    rw [abs_of_pos zero_lt_one]; exact fun hm =>
      (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hm)
  have hk_int : ContinuousOn (fun z => herglotzRieszKernel 0 w z) (sphere 0 1) := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    simp only [herglotzRieszKernel_def, sub_zero]
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr (fun h => hw_not (by
      rw [abs_of_pos zero_lt_one, ← h]; exact hz))
    exact (continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const) hzw
  have h_pk : Real.circleAverage (fun z => poissonKernel 0 w z • f z) 0 1 =
      Real.circleAverage (fun z =>
        (poissonKernel 0 w z * (f z).re : ℂ) + I * (poissonKernel 0 w z * (f z).im : ℂ)) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro z _
    apply Complex.ext <;> simp [real_smul]
  rw [h_pk]
  have h_re_smul : ∀ (g : ℂ → ℝ), ContinuousOn g (sphere 0 1) →
      ((Real.circleAverage (fun z => herglotzRieszKernel 0 w z • (g z : ℂ)) 0 1).re : ℂ) =
      Real.circleAverage (fun z => (poissonKernel 0 w z * g z : ℂ)) 0 1 := by
    intro g hg
    have hi : CircleIntegrable (fun z => herglotzRieszKernel 0 w z • (g z : ℂ)) 0 1 := by
      apply ContinuousOn.circleIntegrable zero_le_one
      exact hk_int.smul (continuous_ofReal.comp_continuousOn hg)
    have hre := Complex.reCLM.circleAverage_comp_comm hi
    dsimp only [Function.comp_def, Complex.reCLM_apply] at hre
    simp only [smul_eq_mul, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hre
    have hi_r : CircleIntegrable (fun z => poissonKernel 0 w z * g z) 0 1 := by
      apply ContinuousOn.circleIntegrable zero_le_one
      exact ((continuousOn_poissonKernel_sphere hw_not).mono (by
        rw [abs_of_pos zero_lt_one])).mul hg
    have hof := Complex.ofRealCLM.circleAverage_comp_comm hi_r
    dsimp only [Function.comp_def, Complex.ofRealCLM_apply] at hof
    simp_rw [smul_eq_mul]
    rw [← hre]
    have h_eq_ofReal : Real.circleAverage (fun z => (poissonKernel 0 w z : ℂ) * (g z : ℂ)) 0 1 =
        Real.circleAverage (fun z => ((poissonKernel 0 w z * g z : ℝ) : ℂ)) 0 1 := by
      apply Real.circleAverage_congr_sphere; intro z _; simp
    rw [h_eq_ofReal, hof]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z _; simp [poissonKernel_eq_re_herglotzRieszKernel]
  have h_pk_cont : ContinuousOn (fun z => (poissonKernel 0 w z : ℂ)) (sphere 0 1) :=
    continuous_ofReal.comp_continuousOn ((continuousOn_poissonKernel_sphere hw_not).mono (by
      rw [abs_of_pos zero_lt_one]))
  have hi_a : CircleIntegrable (fun z => (poissonKernel 0 w z : ℂ) * ((f z).re : ℂ)) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact h_pk_cont.mul (continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn h_sphere_cont))
  have hi_b : CircleIntegrable (fun z => I * ((poissonKernel 0 w z : ℂ) * ((f z).im : ℂ))) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact continuousOn_const.mul
      (h_pk_cont.mul (continuous_ofReal.comp_continuousOn (continuous_im.comp_continuousOn h_sphere_cont)))
  have hi_b0 : CircleIntegrable (fun z => (poissonKernel 0 w z : ℂ) * ((f z).im : ℂ)) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact h_pk_cont.mul (continuous_ofReal.comp_continuousOn (continuous_im.comp_continuousOn h_sphere_cont))
  rw [Real.circleAverage_fun_add hi_a hi_b]
  have hre1 := h_re_smul (fun z => (f z).re) (continuous_re.comp_continuousOn h_sphere_cont)
  have hre2 := h_re_smul (fun z => (f z).im) (continuous_im.comp_continuousOn h_sphere_cont)
  have h_mul_I := ((ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ).circleAverage_comp_comm hi_b0
  change Real.circleAverage (fun z => I * ((poissonKernel 0 w z : ℂ) * ((f z).im : ℂ))) 0 1 =
    I * Real.circleAverage (fun z => (poissonKernel 0 w z : ℂ) * ((f z).im : ℂ)) 0 1 at h_mul_I
  rw [h_mul_I, ← hre1, ← hre2]

end PoissonBoundary

section MaxPrinciple

open Classical

private lemma eq_zero_on_sphere_of_circleAverage_zero {h : ℂ → ℝ} {w : ℂ} {r : ℝ} (hr : 0 < r)
    (h_cont : ContinuousOn h (sphere w r)) (h_nonneg : ∀ z ∈ sphere w r, 0 ≤ h z)
    (h_avg : Real.circleAverage h w r = 0) :
    ∀ z ∈ sphere w r, h z = 0 := by
  have h_int_zero : ∫ θ in (0 : ℝ)..2 * Real.pi, h (circleMap w r θ) = 0 := by
    rw [Real.circleAverage_def, smul_eq_mul] at h_avg
    have h2pi : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact (mul_eq_zero.mp h_avg).resolve_left h2pi
  have h_cont_θ : Continuous (fun θ => h (circleMap w r θ)) :=
    h_cont.comp_continuous (continuous_circleMap w r) (fun θ => circleMap_mem_sphere w hr.le θ)
  have h_all_zero : ∀ θ : ℝ, h (circleMap w r θ) = 0 := by
    intro θ₀
    by_contra h_ne
    have h_pos : 0 < h (circleMap w r θ₀) :=
      lt_of_le_of_ne (h_nonneg _ (circleMap_mem_sphere w hr.le θ₀)) (Ne.symm h_ne)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ₀ - k * (2 * Real.pi) ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      refine ⟨⌊θ₀ / (2 * Real.pi)⌋, ?_⟩
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have h1 := Int.floor_le (θ₀ / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (θ₀ / (2 * Real.pi))
      constructor
      · have : (⌊θ₀ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ θ₀ := (le_div_iff₀ h2pi_pos).mp h1
        linarith
      · have : θ₀ < ((⌊θ₀ / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp h2
        linarith
    let θ₁ := θ₀ - k * (2 * Real.pi)
    have h_per : circleMap w r θ₁ = circleMap w r θ₀ := by
      dsimp only [θ₁, circleMap]
      congr 2
      have h_per_k : Complex.exp ((k : ℂ) * (2 * Real.pi * I)) = 1 :=
        Complex.exp_int_mul_two_pi_mul_I k
      have h_eq : (↑(θ₀ - ↑k * (2 * Real.pi)) : ℂ) * I = ↑θ₀ * I - (k : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [h_eq, Complex.exp_sub, h_per_k, div_one]
    have h_pos₁ : 0 < h (circleMap w r θ₁) := by rw [h_per]; exact h_pos
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp h_cont_θ.continuousAt
      (h (circleMap w r θ₁) / 2) (half_pos h_pos₁)
    let a := max 0 (θ₁ - δ / 2)
    let b := min (2 * Real.pi) (θ₁ + δ / 2)
    have hab : a < b := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      simp only [a, b, lt_min_iff, max_lt_iff]
      refine ⟨⟨h2pi_pos, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hk.1, hk.2]
    have h_ge_c : ∀ x ∈ Icc a b, h (circleMap w r θ₁) / 2 ≤ h (circleMap w r x) := by
      intro x hx
      have h_dist : dist x θ₁ < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : θ₁ - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
        have h2 : x ≤ θ₁ + δ / 2 := le_trans hx.2 (min_le_right _ _)
        constructor <;> linarith
      have h_fdist := hδ_spec h_dist
      rw [Real.dist_eq, abs_lt] at h_fdist
      linarith
    have h_int_ab : 0 < ∫ x in a..b, h (circleMap w r x) := by
      have h1 : ∫ x in a..b, (h (circleMap w r θ₁) / 2) ≤ ∫ x in a..b, h (circleMap w r x) :=
        intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
          (h_cont_θ.intervalIntegrable a b) (fun x hx => h_ge_c x hx)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have h2 : 0 < (b - a) * (h (circleMap w r θ₁) / 2) := mul_pos (sub_pos.mpr hab) (half_pos h_pos₁)
      linarith
    have h_int_split1 : ∫ x in (0 : ℝ)..2 * Real.pi, h (circleMap w r x) =
        (∫ x in (0 : ℝ)..a, h (circleMap w r x)) + (∫ x in a..2 * Real.pi, h (circleMap w r x)) :=
      (intervalIntegral.integral_add_adjacent_intervals (h_cont_θ.intervalIntegrable 0 a)
        (h_cont_θ.intervalIntegrable a (2 * Real.pi))).symm
    have h_int_split2 : ∫ x in a..2 * Real.pi, h (circleMap w r x) =
        (∫ x in a..b, h (circleMap w r x)) + (∫ x in b..2 * Real.pi, h (circleMap w r x)) :=
      (intervalIntegral.integral_add_adjacent_intervals (h_cont_θ.intervalIntegrable a b)
        (h_cont_θ.intervalIntegrable b (2 * Real.pi))).symm
    have h_nonneg1 : 0 ≤ ∫ x in (0 : ℝ)..a, h (circleMap w r x) :=
      intervalIntegral.integral_nonneg (le_max_left _ _)
        (fun x _ => h_nonneg _ (circleMap_mem_sphere w hr.le x))
    have h_nonneg2 : 0 ≤ ∫ x in b..2 * Real.pi, h (circleMap w r x) :=
      intervalIntegral.integral_nonneg (min_le_left _ _)
        (fun x _ => h_nonneg _ (circleMap_mem_sphere w hr.le x))
    linarith
  intro z hz
  have hz_eq : circleMap w r (Complex.arg (z - w)) = z := by
    have hnorm : ‖z - w‖ = r := by simpa [dist_eq_norm] using mem_sphere.mp hz
    rw [circleMap, ← hnorm, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  rw [← hz_eq]
  exact h_all_zero _

private lemma max_principle_of_local_mean_value {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Ω ⊆ ball 0 1) {φ : ℂ → ℝ} (hφ_cont : ContinuousOn φ Ω)
    (h_mvp : ∀ w ∈ Ω, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, closedBall w r ⊆ Ω ∧ Real.circleAverage φ w r = φ w)
    (h_bd : ∀ z₀ ∈ frontier Ω, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ Ω, dist w z₀ < δ → φ w < ε) :
    ∀ w ∈ Ω, φ w ≤ 0 := by
  by_contra h_pos
  push Not at h_pos
  obtain ⟨w₁, hw₁_mem, hw₁_pos⟩ := h_pos
  let a : ℝ := φ w₁ / 2
  have ha_pos : 0 < a := half_pos hw₁_pos
  let S : Set ℂ := {w ∈ Ω | a ≤ φ w}
  have hS_ne : S.Nonempty := ⟨w₁, hw₁_mem, show φ w₁ / 2 ≤ φ w₁ by linarith⟩
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hz_cl : z ∈ closure Ω := by
      refine closure_mono ?_ hz
      intro w hw; exact hw.1
    have hz_not_fr : z ∉ frontier Ω := by
      intro hfr
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := h_bd z hfr a ha_pos
      obtain ⟨w, hwS, hw_dist⟩ := Metric.mem_closure_iff.mp hz δ hδ_pos
      have h_lt := hδ_spec w hwS.1 (by simpa [dist_comm] using hw_dist)
      have h_ge : a ≤ φ w := hwS.2
      exact absurd h_lt (not_lt.mpr h_ge)
    have hz_mem : z ∈ Ω := by
      by_contra h_not
      exact hz_not_fr ⟨hz_cl, fun h_int => h_not (by rwa [hΩ_open.interior_eq] at h_int)⟩
    refine ⟨hz_mem, ?_⟩
    have h_tend : Tendsto φ (𝓝[S] z) (𝓝 (φ z)) :=
      (hφ_cont z hz_mem).tendsto.mono_left (nhdsWithin_mono z (fun _ h => h.1))
    have : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    exact ge_of_tendsto h_tend (eventually_nhdsWithin_of_forall fun _ hw => hw.2)
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hS_closed
      (fun w hw => ball_subset_closedBall (hΩ_sub hw.1))
  obtain ⟨w₀, hw₀_S, hw₀_max⟩ := hS_compact.exists_isMaxOn hS_ne
    (hφ_cont.mono (fun _ h => h.1))
  let M : ℝ := φ w₀
  have hM_ge : a ≤ M := hw₀_S.2
  have hM_max : ∀ w ∈ Ω, φ w ≤ M := fun w hw => by
    by_cases hwS : w ∈ S
    · exact hw₀_max hwS
    · have : φ w < a := by
        by_contra h_le
        exact hwS ⟨hw, not_lt.mp h_le⟩
      linarith
  let C : Set ℂ := connectedComponentIn Ω w₀
  have hC_open : IsOpen C := hΩ_open.connectedComponentIn
  have hC_conn : IsConnected C :=
    ⟨⟨w₀, mem_connectedComponentIn hw₀_S.1⟩, isPreconnected_connectedComponentIn⟩
  have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω w₀
  let E : Set ℂ := {w ∈ C | φ w = M}
  have hE_ne : E.Nonempty := ⟨w₀, mem_connectedComponentIn hw₀_S.1, rfl⟩
  have hE_open : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwC, hw_eq⟩
    obtain ⟨r₀, hr₀_pos, hr₀_spec⟩ := h_mvp w (hC_sub hwC)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hC_open w hwC
    let r₂ := min r₀ r₁
    have hr₂_pos : 0 < r₂ := lt_min hr₀_pos hr₁_pos
    refine mem_of_superset (ball_mem_nhds w hr₂_pos) fun z hz => ?_
    refine ⟨hr₁_sub (lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _)), ?_⟩
    by_cases hzw : z = w
    · subst hzw; exact hw_eq
    · let r := dist z w
      have hr_pos : 0 < r := dist_pos.mpr hzw
      have hr_lt : r < r₀ := lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _)
      obtain ⟨hcb_sub, h_avg⟩ := hr₀_spec r ⟨hr_pos, hr_lt⟩
      have h_avg0 : Real.circleAverage (fun u => M - φ u) w r = 0 := by
        have hi1 : CircleIntegrable (fun _ : ℂ => M) w r := continuousOn_const.circleIntegrable hr_pos.le
        have hi2 : CircleIntegrable φ w r :=
          (hφ_cont.mono hcb_sub).mono sphere_subset_closedBall |>.circleIntegrable hr_pos.le
        rw [Real.circleAverage_fun_sub hi1 hi2, Real.circleAverage_const, h_avg, hw_eq, sub_self]
      have h_zero_sph := eq_zero_on_sphere_of_circleAverage_zero hr_pos
        (continuousOn_const.sub (hφ_cont.mono hcb_sub |>.mono sphere_subset_closedBall))
        (fun u hu => sub_nonneg.mpr (hM_max u (hcb_sub (sphere_subset_closedBall hu))))
        h_avg0
      have hz_sph : z ∈ sphere w r := mem_sphere.mpr rfl
      have hz_sub : M - φ z = 0 := h_zero_sph z hz_sph
      linarith
  have hCE_open : IsOpen (C \ E) := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwC, hw_nE⟩
    have hw_ne : φ w ≠ M := fun h => hw_nE ⟨hwC, h⟩
    have h_cont_w : ContinuousAt (fun z => if z ∈ C then φ z else M) w := by
      have h_ev : (fun z => if z ∈ C then φ z else M) =ᶠ[𝓝 w] φ :=
        Filter.eventually_of_mem (hC_open.mem_nhds hwC) (fun z hz => ite_eq_left_iff.mpr (fun h => absurd hz h))
      exact (hφ_cont.continuousAt (hΩ_open.mem_nhds (hC_sub hwC))).congr h_ev.symm
    have h_nhds : {z | φ z ≠ M} ∈ 𝓝 w := by
      have h_open_ne : IsOpen {y : ℝ | y ≠ M} := isOpen_ne
      have hw_ne' : (if w ∈ C then φ w else M) ≠ M := by simpa [hwC] using hw_ne
      have := h_cont_w.preimage_mem_nhds (h_open_ne.mem_nhds hw_ne')
      filter_upwards [this, hC_open.mem_nhds hwC] with z hz hzc
      simpa [hzc] using hz
    filter_upwards [h_nhds, hC_open.mem_nhds hwC] with z hz hzc
    exact ⟨hzc, fun h => hz h.2⟩
  have hC_eq_E : C ⊆ E := by
    exact hC_conn.isPreconnected.subset_left_of_subset_union hE_open hCE_open
      disjoint_sdiff_self_right
      (by intro z hz; by_cases h : z ∈ E <;> [exact Or.inl h; exact Or.inr ⟨hz, h⟩])
      ⟨w₀, mem_connectedComponentIn hw₀_S.1, mem_connectedComponentIn hw₀_S.1, rfl⟩
  have h_fr_ne : (frontier C).Nonempty := by
    by_contra h_emp
    rw [not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at h_emp
    have h_eq : C = univ := h_emp.resolve_left
      (Set.Nonempty.ne_empty ⟨w₀, mem_connectedComponentIn hw₀_S.1⟩)
    have h2 : (2 : ℂ) ∈ C := by rw [h_eq]; trivial
    have h2_ball := hΩ_sub (hC_sub h2)
    rw [mem_ball_zero_iff] at h2_ball
    norm_num at h2_ball
  obtain ⟨z₀, hz₀_fr⟩ := h_fr_ne
  have hz₀_fr_Ω : z₀ ∈ frontier Ω := by
    refine ⟨closure_mono hC_sub hz₀_fr.1, fun h_int => ?_⟩
    have hz₀_Ω : z₀ ∈ Ω := by rw [hΩ_open.interior_eq] at h_int; exact h_int
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀_Ω
    obtain ⟨w, hwC, hw_dist⟩ := Metric.mem_closure_iff.mp hz₀_fr.1 r hr_pos
    have h_ball_conn : ball z₀ r ⊆ C := by
      have h_cc_eq : connectedComponentIn Ω w = C := (connectedComponentIn_eq hwC).symm
      rw [← h_cc_eq]
      exact IsPreconnected.subset_connectedComponentIn (convex_ball z₀ r).isPreconnected
        (by simpa [dist_comm] using hw_dist) hr_sub
    exact hz₀_fr.2 (by rw [hC_open.interior_eq]; exact h_ball_conn (mem_ball_self hr_pos))
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := h_bd z₀ hz₀_fr_Ω a ha_pos
  obtain ⟨w, hwC, hw_dist⟩ := Metric.mem_closure_iff.mp hz₀_fr.1 δ hδ_pos
  have hw_lt : φ w < a := hδ_spec w (hC_sub hwC) (by simpa [dist_comm] using hw_dist)
  have hw_eq : φ w = M := (hC_eq_E hwC).2
  linarith

end MaxPrinciple

section DbarAndMain

open Classical

private lemma differentiableAt_of_re_im_dbar_zero {H₁ H₂ f : ℂ → ℂ} {w : ℂ}
    (hH₁ : DifferentiableAt ℂ H₁ w) (hH₂ : DifferentiableAt ℂ H₂ w)
    (hf : DifferentiableAt ℂ f w)
    (h_ev : (fun z => ((H₁ z).re : ℂ) + I * ((H₂ z).re : ℂ)) =ᶠ[𝓝 w] f) :
    deriv H₁ w - I * deriv H₂ w = 0 := by
  have hg_fderiv : HasFDerivAt (fun z => ((H₁ z).re : ℂ) + I * ((H₂ z).re : ℂ))
      ((fderiv ℂ f w).restrictScalars ℝ) w :=
    (hf.hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq h_ev
  have h1_r : HasFDerivAt (fun z => ((H₁ z).re : ℂ))
      ((Complex.ofRealCLM.comp Complex.reCLM).comp ((fderiv ℂ H₁ w).restrictScalars ℝ)) w :=
    (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp w (hH₁.hasFDerivAt.restrictScalars ℝ)
  have h2_r : HasFDerivAt (fun z => I * ((H₂ z).re : ℂ))
      (((ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ).comp
        ((Complex.ofRealCLM.comp Complex.reCLM).comp ((fderiv ℂ H₂ w).restrictScalars ℝ))) w :=
    ((ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ).hasFDerivAt.comp w
      ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp w
        (hH₂.hasFDerivAt.restrictScalars ℝ))
  have h_sum := h1_r.add h2_r
  have h_eq_L := hg_fderiv.unique h_sum
  have h_val1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h_eq_L
  have h_valI := congrArg (fun L : ℂ →L[ℝ] ℂ => L I) h_eq_L
  change ((fderiv ℂ f w) 1) =
      (((Complex.ofRealCLM.comp Complex.reCLM) ((fderiv ℂ H₁ w) 1)) +
        I * ((Complex.ofRealCLM.comp Complex.reCLM) ((fderiv ℂ H₂ w) 1))) at h_val1
  change ((fderiv ℂ f w) I) =
      (((Complex.ofRealCLM.comp Complex.reCLM) ((fderiv ℂ H₁ w) I)) +
        I * ((Complex.ofRealCLM.comp Complex.reCLM) ((fderiv ℂ H₂ w) I))) at h_valI
  have h_zero : (fderiv ℂ f w) 1 + I * (fderiv ℂ f w) I = 0 := by
    have : (fderiv ℂ f w) I = I * (fderiv ℂ f w) 1 := by
      simp
    rw [this]; ring_nf; simp [I_sq]
  rw [h_val1, h_valI] at h_zero
  have h_d1_eq : ∀ z : ℂ, (fderiv ℂ H₁ w) z = deriv H₁ w * z := fun z => by
    have hL := (hH₁.hasDerivAt.hasFDerivAt).unique hH₁.hasFDerivAt
    rw [← hL]; simp [smul_eq_mul, mul_comm]
  have h_d2_eq : ∀ z : ℂ, (fderiv ℂ H₂ w) z = deriv H₂ w * z := fun z => by
    have hL := (hH₂.hasDerivAt.hasFDerivAt).unique hH₂.hasFDerivAt
    rw [← hL]; simp [smul_eq_mul, mul_comm]
  rw [h_d1_eq 1, h_d1_eq I, h_d2_eq 1, h_d2_eq I, mul_one, mul_one] at h_zero
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply] at h_zero
  have h_c1 : ((deriv H₁ w).re : ℂ) + I * ((deriv H₂ w).re : ℂ) +
      I * (((deriv H₁ w * I).re : ℂ) + I * ((deriv H₂ w * I).re : ℂ)) =
      starRingEnd ℂ (deriv H₁ w - I * deriv H₂ w) := by
    apply Complex.ext <;> simp; ring
  rw [h_c1] at h_zero
  have := congrArg (starRingEnd ℂ) h_zero
  rw [map_zero, Complex.conj_conj] at this
  exact this

private lemma differentiableAt_of_dbar_eq_zero {H₁ H₂ : ℂ → ℂ} {w : ℂ}
    (hH₁ : DifferentiableAt ℂ H₁ w) (hH₂ : DifferentiableAt ℂ H₂ w)
    (h_dbar : deriv H₁ w - I * deriv H₂ w = 0) :
    DifferentiableAt ℂ (fun z => ((H₁ z).re : ℂ) + I * ((H₂ z).re : ℂ)) w := by
  have h1_r : HasFDerivAt (fun z => ((H₁ z).re : ℂ))
      ((Complex.ofRealCLM.comp Complex.reCLM).comp ((fderiv ℂ H₁ w).restrictScalars ℝ)) w :=
    (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp w (hH₁.hasFDerivAt.restrictScalars ℝ)
  have h2_r : HasFDerivAt (fun z => I * ((H₂ z).re : ℂ))
      (((ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ).comp
        ((Complex.ofRealCLM.comp Complex.reCLM).comp ((fderiv ℂ H₂ w).restrictScalars ℝ))) w :=
    ((ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ).hasFDerivAt.comp w
      ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp w
        (hH₂.hasFDerivAt.restrictScalars ℝ))
  have h_sum := h1_r.add h2_r
  have h_eq_d : deriv H₁ w = I * deriv H₂ w := sub_eq_zero.mp h_dbar
  have h_d1_eq : ∀ z : ℂ, (fderiv ℂ H₁ w) z = deriv H₁ w * z := fun z => by
    have hL := (hH₁.hasDerivAt.hasFDerivAt).unique hH₁.hasFDerivAt
    rw [← hL]; simp [smul_eq_mul, mul_comm]
  have h_d2_eq : ∀ z : ℂ, (fderiv ℂ H₂ w) z = deriv H₂ w * z := fun z => by
    have hL := (hH₂.hasDerivAt.hasFDerivAt).unique hH₂.hasFDerivAt
    rw [← hL]; simp [smul_eq_mul, mul_comm]
  let c : ℂ := ((deriv H₁ w).re : ℂ) + I * ((deriv H₂ w).re : ℂ)
  let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c
  have h_eq_L : L.restrictScalars ℝ =
      ((Complex.ofRealCLM.comp Complex.reCLM).comp ((fderiv ℂ H₁ w).restrictScalars ℝ)) +
      (((ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ).comp
        ((Complex.ofRealCLM.comp Complex.reCLM).comp ((fderiv ℂ H₂ w).restrictScalars ℝ))) := by
    ext1 z
    have hz : z = z.re • (1 : ℂ) + z.im • I := by
      apply Complex.ext <;> simp
    rw [hz]
    simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
    change z.re • (1 * c) + z.im • (I * c) =
      z.re • ((((fderiv ℂ H₁ w) 1).re : ℂ) + I * (((fderiv ℂ H₂ w) 1).re : ℂ)) +
      z.im • ((((fderiv ℂ H₁ w) I).re : ℂ) + I * (((fderiv ℂ H₂ w) I).re : ℂ))
    rw [h_d1_eq 1, h_d1_eq I, h_d2_eq 1, h_d2_eq I, mul_one, mul_one]
    dsimp only [c]
    rw [h_eq_d]
    simp only [real_smul]
    apply Complex.ext <;> simp
  exact ⟨L, hasFDerivAt_iff_isLittleO_nhds_zero.mpr
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp (h_sum.congr_fderiv h_eq_L.symm))⟩

private lemma rado_unit_ball {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closedBall 0 1))
    (hf_diff : DifferentiableOn ℂ f {z ∈ ball 0 1 | f z ≠ 0})
    (hf_bd : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ 1) :
    DifferentiableOn ℂ f (ball 0 1) := by
  let Ω : Set ℂ := {z ∈ ball 0 1 | f z ≠ 0}
  by_cases hΩ_emp : Ω = ∅
  · have hf_zero : EqOn f 0 (ball 0 1) := fun z hz => by
      by_contra hnz
      have : z ∈ Ω := ⟨hz, hnz⟩
      rw [hΩ_emp] at this
      exact this
    exact (differentiableOn_const (0 : ℂ)).congr hf_zero
  have hΩ_ne : Ω.Nonempty := Set.ne_empty_iff_nonempty.mp hΩ_emp
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_ball, hz_nz⟩
    have h_cont_z : ContinuousAt f z := hf_cont.continuousAt (closedBall_mem_nhds_of_mem hz_ball)
    have h_nhds : {w | f w ≠ 0} ∈ 𝓝 z := h_cont_z.preimage_mem_nhds (isOpen_ne.mem_nhds hz_nz)
    exact Filter.inter_mem (isOpen_ball.mem_nhds hz_ball) h_nhds
  have hΩ_sub : Ω ⊆ ball 0 1 := fun _ h => h.1
  let g := poissonExt f
  have hg_cont : ContinuousOn g (closedBall 0 1) := continuousOn_poissonExt hf_cont
  have hg_sph : EqOn g f (sphere 0 1) := fun z hz => by
    dsimp only [g, poissonExt]
    rw [ite_eq_right_iff.mpr (fun h => absurd (mem_sphere_zero_iff_norm.mp hz) (mem_ball_zero_iff.mp h).ne)]
  have hH₁ : AnalyticOnNhd ℂ (poissonHerg1 f) (ball 0 1) := analyticOnNhd_poissonHerg1 hf_cont
  have hH₂ : AnalyticOnNhd ℂ (poissonHerg2 f) (ball 0 1) := analyticOnNhd_poissonHerg2 hf_cont
  have hg_herg : EqOn g (fun w => ((poissonHerg1 f w).re : ℂ) + I * ((poissonHerg2 f w).re : ℂ)) (ball 0 1) :=
    poissonExt_eq_herg hf_cont
  -- Step 3: f = g on Ω via maximum principle for φ_ε
  have hf_eq_g_Ω : EqOn f g Ω := by
    have h_re_le : ∀ (θ : ℝ) (w : ℂ), w ∈ Ω → (exp (θ * I) * (f w - g w)).re ≤ 0 := by
      intro θ w₀ hw₀
      by_contra h_gt
      push Not at h_gt
      have h_pos_re : 0 < (exp (θ * I) * (f w₀ - g w₀)).re := h_gt
      have h_log_le : Real.log ‖f w₀‖ ≤ 0 :=
        Real.log_nonpos (norm_nonneg _) (hf_bd w₀ (ball_subset_closedBall (hΩ_sub hw₀)))
      obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε > 0, 0 < (exp (θ * I) * (f w₀ - g w₀)).re + ε * Real.log ‖f w₀‖ := by
        let ε := (exp (θ * I) * (f w₀ - g w₀)).re / (2 * (|Real.log ‖f w₀‖| + 1))
        have hε_pos : 0 < ε := by positivity
        refine ⟨ε, hε_pos, ?_⟩
        have h_abs : -Real.log ‖f w₀‖ ≤ |Real.log ‖f w₀‖| := neg_le_abs _
        have h_mul : ε * (-Real.log ‖f w₀‖) ≤ ε * (|Real.log ‖f w₀‖| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        have h_val : ε * (|Real.log ‖f w₀‖| + 1) = (exp (θ * I) * (f w₀ - g w₀)).re / 2 := by
          dsimp only [ε]; field_simp
        linarith
      let φ : ℂ → ℝ := fun z => (exp (θ * I) * (f z - g z)).re + ε * Real.log ‖f z‖
      have hφ_cont : ContinuousOn φ Ω := by
        refine (continuous_re.comp_continuousOn
          (continuousOn_const.mul ((hf_cont.mono (hΩ_sub.trans ball_subset_closedBall)).sub
            (hg_cont.mono (hΩ_sub.trans ball_subset_closedBall))))).add ?_
        refine continuousOn_const.mul ((hf_cont.mono (hΩ_sub.trans ball_subset_closedBall)).norm.log ?_)
        intro z hz
        exact norm_ne_zero_iff.mpr hz.2
      have h_mvp : ∀ w ∈ Ω, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, closedBall w r ⊆ Ω ∧ Real.circleAverage φ w r = φ w := by
        intro w hw
        obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hΩ_open w hw
        have hf_cont_w : ContinuousAt f w :=
          hf_cont.continuousAt (Filter.mem_of_superset (isOpen_ball.mem_nhds (hΩ_sub hw)) ball_subset_closedBall)
        have hfw_pos : 0 < ‖f w‖ / 2 := half_pos (norm_pos_iff.mpr hw.2)
        obtain ⟨r₂, hr₂_pos, hr₂_spec⟩ := Metric.continuousAt_iff.mp hf_cont_w (‖f w‖ / 2) hfw_pos
        let r₀ := min r₁ r₂
        refine ⟨r₀, lt_min hr₁_pos hr₂_pos, fun r ⟨hr_pos, hr_lt⟩ => ?_⟩
        have hcb_sub : closedBall w r ⊆ Ω := fun z hz =>
          hr₁_sub (lt_of_le_of_lt (mem_closedBall.mp hz) (lt_of_lt_of_le hr_lt (min_le_left _ _)))
        refine ⟨hcb_sub, ?_⟩
        let F : ℂ → ℂ := fun z =>
          exp (θ * I) * f z - (Real.cos θ * poissonHerg1 f z - Real.sin θ * poissonHerg2 f z) +
          (ε : ℂ) * Complex.log (f z / f w)
        have hF_diff : DiffContOnCl ℂ F (ball w r) := by
          have h_ball_sub : ball w r ⊆ Ω := ball_subset_closedBall.trans hcb_sub
          have h_ball_unit : ball w r ⊆ ball 0 1 := h_ball_sub.trans hΩ_sub
          have hf_on : DifferentiableOn ℂ f (ball w r) := hf_diff.mono h_ball_sub
          have h1_on : DifferentiableOn ℂ (poissonHerg1 f) (ball w r) :=
            (hH₁.differentiableOn).mono h_ball_unit
          have h2_on : DifferentiableOn ℂ (poissonHerg2 f) (ball w r) :=
            (hH₂.differentiableOn).mono h_ball_unit
          have hlog_on : DifferentiableOn ℂ (fun z => Complex.log (f z / f w)) (ball w r) := by
            intro z hz
            have h_dist_w : dist z w < r₂ := lt_of_lt_of_le (lt_trans (mem_ball.mp hz) hr_lt) (min_le_right _ _)
            have h_df : ‖f z - f w‖ < ‖f w‖ / 2 := by simpa [Complex.dist_eq] using hr₂_spec h_dist_w
            have h_slit : f z / f w ∈ slitPlane := by
              rw [Complex.mem_slitPlane_iff]
              left
              have h_re_1 : ‖f z / f w - 1‖ < 1 / 2 := by
                rw [div_sub_one hw.2, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hw.2)]
                linarith
              have h_abs : |(f z / f w - 1).re| < 1 / 2 := lt_of_le_of_lt (abs_re_le_norm _) h_re_1
              rw [sub_re, one_re, abs_lt] at h_abs
              linarith
            exact ((Complex.differentiableAt_log h_slit).comp z
              ((hf_on z hz).differentiableAt (isOpen_ball.mem_nhds hz) |>.div_const _)).differentiableWithinAt
          have hF_diff_ball : DifferentiableOn ℂ F (ball w r) :=
            ((differentiableOn_const _ |>.mul hf_on).sub ((differentiableOn_const _ |>.mul h1_on).sub
              (differentiableOn_const _ |>.mul h2_on))).add
              (differentiableOn_const _ |>.mul hlog_on)
          have hF_cont_cl : ContinuousOn F (closedBall w r) := by
            have hf_cl : ContinuousOn f (closedBall w r) :=
              hf_cont.mono (hcb_sub.trans (hΩ_sub.trans ball_subset_closedBall))
            have h1_cl : ContinuousOn (poissonHerg1 f) (closedBall w r) :=
              hH₁.continuousOn.mono (hcb_sub.trans hΩ_sub)
            have h2_cl : ContinuousOn (poissonHerg2 f) (closedBall w r) :=
              hH₂.continuousOn.mono (hcb_sub.trans hΩ_sub)
            have hlog_cl : ContinuousOn (fun z => Complex.log (f z / f w)) (closedBall w r) := by
              intro z hz
              have h_dist_w : dist z w < r₂ :=
                lt_of_le_of_lt (mem_closedBall.mp hz) (lt_of_lt_of_le hr_lt (min_le_right _ _))
              have h_df : ‖f z - f w‖ < ‖f w‖ / 2 := by simpa [Complex.dist_eq] using hr₂_spec h_dist_w
              have h_slit : f z / f w ∈ slitPlane := by
                rw [Complex.mem_slitPlane_iff]
                left
                have h_re_1 : ‖f z / f w - 1‖ < 1 / 2 := by
                  rw [div_sub_one hw.2, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hw.2)]
                  linarith
                have h_abs : |(f z / f w - 1).re| < 1 / 2 := lt_of_le_of_lt (abs_re_le_norm _) h_re_1
                rw [Complex.sub_re, Complex.one_re, abs_lt] at h_abs
                linarith
              exact ((hf_cont.continuousAt
                (Filter.mem_of_superset (isOpen_ball.mem_nhds (hΩ_sub (hcb_sub hz)))
                  ball_subset_closedBall)).div_const _).clog h_slit |>.continuousWithinAt
            exact ((continuousOn_const.mul hf_cl).sub ((continuousOn_const.mul h1_cl).sub
              (continuousOn_const.mul h2_cl))).add (continuousOn_const.mul hlog_cl)
          exact ⟨hF_diff_ball, hF_cont_cl.mono closure_ball_subset_closedBall⟩
        have hF_avg : Real.circleAverage F w r = F w := by
          have hF_diff_abs : DiffContOnCl ℂ F (ball w |r|) := by rw [abs_of_pos hr_pos]; exact hF_diff
          exact hF_diff_abs.circleAverage
        have hF_re_eq : ∀ z ∈ closedBall w r, φ z = (F z).re + ε * Real.log ‖f w‖ := by
          intro z hz
          have hz_ball : z ∈ ball (0 : ℂ) 1 := hΩ_sub (hcb_sub hz)
          have hgz : g z = ((poissonHerg1 f z).re : ℂ) + I * ((poissonHerg2 f z).re : ℂ) := hg_herg hz_ball
          have h_exp : exp (θ * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
            rw [Complex.exp_mul_I]; simp
          have h_re_part : (exp (θ * I) * (f z - g z)).re =
              (exp (θ * I) * f z - (Real.cos θ * poissonHerg1 f z - Real.sin θ * poissonHerg2 f z)).re := by
            rw [hgz, h_exp]
            simp only [mul_sub, sub_re, add_re, mul_re, add_im, mul_im, I_re, I_im,
              ofReal_re, ofReal_im]
            ring
          have h_log_part : Real.log ‖f z‖ = (Complex.log (f z / f w)).re + Real.log ‖f w‖ := by
            rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr (hcb_sub hz).2)
              (norm_ne_zero_iff.mpr hw.2)]
            ring
          have h_eps_re : ((ε : ℂ) * Complex.log (f z / f w)).re = ε * (Complex.log (f z / f w)).re := by
            simp [mul_re]
          dsimp only [φ, F]
          rw [h_re_part, add_re, h_eps_re, h_log_part]
          ring
        have hF_cont_cb : ContinuousOn F (closedBall w r) := by
          rw [← closure_ball w hr_pos.ne']
          exact hF_diff.continuousOn
        have hiF : CircleIntegrable F w r :=
          (hF_cont_cb.mono sphere_subset_closedBall).circleIntegrable hr_pos.le
        have h_re_avg := Complex.reCLM.circleAverage_comp_comm hiF
        dsimp only [Function.comp_def, Complex.reCLM_apply] at h_re_avg
        have h_avg_congr : Real.circleAverage φ w r =
            Real.circleAverage (fun z => (F z).re + ε * Real.log ‖f w‖) w r :=
          Real.circleAverage_congr_sphere (fun z hz => by
            rw [abs_of_pos hr_pos] at hz
            exact hF_re_eq z (sphere_subset_closedBall hz))
        have hi_reF : CircleIntegrable (fun z => (F z).re) w r :=
          (continuous_re.comp_continuousOn (hF_cont_cb.mono sphere_subset_closedBall)).circleIntegrable hr_pos.le
        have hi_c : CircleIntegrable (fun _ : ℂ => ε * Real.log ‖f w‖) w r :=
          continuousOn_const.circleIntegrable hr_pos.le
        rw [h_avg_congr, Real.circleAverage_fun_add hi_reF hi_c, Real.circleAverage_const, h_re_avg, hF_avg]
        exact (hF_re_eq w (mem_closedBall_self hr_pos.le)).symm
      have h_bd : ∀ z₀ ∈ frontier Ω, ∀ η > 0, ∃ δ > 0, ∀ w ∈ Ω, dist w z₀ < δ → φ w < η := by
        intro z₀ hz₀ η hη
        have hz₀_cl : z₀ ∈ closedBall (0 : ℂ) 1 := by
          simpa only [isClosed_closedBall.closure_eq] using
            closure_mono (hΩ_sub.trans ball_subset_closedBall) hz₀.1
        by_cases hfz₀ : f z₀ = 0
        · have h_fg_bd : ∃ M : ℝ, ∀ w ∈ closedBall (0 : ℂ) 1, (exp (θ * I) * (f w - g w)).re ≤ M := by
            have h_comp : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
            have h_re_c : ContinuousOn (fun w => (exp (θ * I) * (f w - g w)).re) (closedBall 0 1) :=
              continuous_re.comp_continuousOn (continuousOn_const.mul (hf_cont.sub hg_cont))
            obtain ⟨wm, _, hwm⟩ := h_comp.exists_isMaxOn ⟨0, mem_closedBall_self zero_le_one⟩ h_re_c
            exact ⟨(exp (θ * I) * (f wm - g wm)).re, fun w hw => hwm hw⟩
          obtain ⟨M, hM⟩ := h_fg_bd
          have hf_cont_z₀ : ContinuousWithinAt f (closedBall 0 1) z₀ := hf_cont z₀ hz₀_cl
          rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hf_cont_z₀
          let R := Real.exp ((η - M - 1) / ε)
          have hR_pos : 0 < R := Real.exp_pos _
          obtain ⟨δ, hδ_pos, hδ_spec⟩ := hf_cont_z₀ R hR_pos
          refine ⟨δ, hδ_pos, fun w hw h_dist => ?_⟩
          have hw_cl : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (hΩ_sub hw)
          have hfw_lt : ‖f w‖ < R := by
            simpa [Complex.dist_eq, hfz₀] using hδ_spec hw_cl h_dist
          have h_log_lt : Real.log ‖f w‖ < (η - M - 1) / ε := by
            calc Real.log ‖f w‖ < Real.log R := Real.log_lt_log (norm_pos_iff.mpr hw.2) hfw_lt
              _ = (η - M - 1) / ε := Real.log_exp _
          have h1 : (exp (θ * I) * (f w - g w)).re ≤ M := hM w hw_cl
          have h2 : ε * Real.log ‖f w‖ < η - M - 1 := by
            calc ε * Real.log ‖f w‖ < ε * ((η - M - 1) / ε) := mul_lt_mul_of_pos_left h_log_lt hε_pos
              _ = η - M - 1 := mul_div_cancel₀ _ (ne_of_gt hε_pos)
          dsimp only [φ]
          linarith
        · have hz₀_sph : z₀ ∈ sphere (0 : ℂ) 1 := by
            rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz₀_cl) with h_eq | h_lt
            · exact mem_sphere_zero_iff_norm.mpr h_eq
            · exfalso
              have hz₀_Ω : z₀ ∈ Ω := ⟨mem_ball_zero_iff.mpr h_lt, hfz₀⟩
              exact hz₀.2 (by rw [hΩ_open.interior_eq]; exact hz₀_Ω)
          have h_fg_cont : ContinuousWithinAt (fun w => (exp (θ * I) * (f w - g w)).re)
              (closedBall 0 1) z₀ :=
            (continuous_re.comp_continuousOn (continuousOn_const.mul (hf_cont.sub hg_cont))) z₀ hz₀_cl
          have h_fg_z₀ : (exp (θ * I) * (f z₀ - g z₀)).re = 0 := by
            rw [hg_sph hz₀_sph, sub_self, mul_zero, zero_re]
          rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at h_fg_cont
          obtain ⟨δ, hδ_pos, hδ_spec⟩ := h_fg_cont η hη
          refine ⟨δ, hδ_pos, fun w hw h_dist => ?_⟩
          have hw_cl : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (hΩ_sub hw)
          have h1 : (exp (θ * I) * (f w - g w)).re < η := by
            have := hδ_spec hw_cl h_dist
            rw [h_fg_z₀, Real.dist_eq, sub_zero, abs_lt] at this
            exact this.2
          have h2 : Real.log ‖f w‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (hf_bd w hw_cl)
          have h3 : ε * Real.log ‖f w‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le h2
          dsimp only [φ]
          linarith
      have h_le0 := max_principle_of_local_mean_value hΩ_open hΩ_sub hφ_cont h_mvp h_bd w₀ hw₀
      linarith
    intro w hw
    have h1 := h_re_le 0 w hw
    have h2 := h_re_le Real.pi w hw
    have h3 := h_re_le (Real.pi / 2) w hw
    have h4 := h_re_le (-Real.pi / 2) w hw
    simp only [Complex.exp_pi_mul_I, neg_one_mul, neg_re] at h2
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h1
    have h_exp3 : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
      push_cast; exact Complex.exp_pi_div_two_mul_I
    have h_exp4 : exp (((-Real.pi / 2 : ℝ) : ℂ) * I) = -I := by
      have h_eq : ((-Real.pi / 2 : ℝ) : ℂ) * I = -(((Real.pi / 2 : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [h_eq, Complex.exp_neg, h_exp3, inv_I]
    rw [h_exp3] at h3
    rw [h_exp4] at h4
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_re, neg_mul] at h3 h4
    have h3' : -(f w - g w).im ≤ 0 := by simpa using h3
    have h4' : (f w - g w).im ≤ 0 := by simpa using h4
    apply Complex.ext
    · rw [← sub_eq_zero, ← sub_re]; linarith
    · rw [← sub_eq_zero, ← sub_im]; linarith
  -- Step 4: g is holomorphic on all of ball 0 1
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := by
    let dbar : ℂ → ℂ := fun w => deriv (poissonHerg1 f) w - I * deriv (poissonHerg2 f) w
    have hdbar_an : AnalyticOnNhd ℂ dbar (ball 0 1) :=
      hH₁.deriv.sub (analyticOnNhd_const.mul hH₂.deriv)
    have hdbar_zero_Ω : ∀ w ∈ Ω, dbar w = 0 := fun w hw => by
      have hw_ball : w ∈ ball (0 : ℂ) 1 := hΩ_sub hw
      have h_ev : (fun z => ((poissonHerg1 f z).re : ℂ) + I * ((poissonHerg2 f z).re : ℂ)) =ᶠ[𝓝 w] f := by
        filter_upwards [hΩ_open.mem_nhds hw] with z hz
        have hgz := hg_herg (hΩ_sub hz)
        dsimp only [g] at hgz
        rw [← hgz, hf_eq_g_Ω hz]
      exact differentiableAt_of_re_im_dbar_zero
        (hH₁.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw_ball))
        (hH₂.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw_ball))
        (hf_diff.differentiableAt (hΩ_open.mem_nhds hw)) h_ev
    obtain ⟨w₀, hw₀⟩ := hΩ_ne
    have hdbar_zero_ball : EqOn dbar 0 (ball 0 1) :=
      hdbar_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
        (hΩ_sub hw₀) (Filter.eventually_of_mem (hΩ_open.mem_nhds hw₀) hdbar_zero_Ω)
    intro w hw
    have hg_at := differentiableAt_of_dbar_eq_zero
      (hH₁.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
      (hH₂.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
      (hdbar_zero_ball hw)
    exact (hg_at.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
      (fun z hz => hg_herg hz))).differentiableWithinAt
  -- Step 5: Either Ω is dense in ball 0 1, or Z has nonempty interior -> contradiction
  by_cases h_dense : ball (0 : ℂ) 1 ⊆ closure Ω
  · have hf_eq_g_ball : EqOn f g (ball 0 1) := fun w hw => by
      have h_tend_f : Tendsto f (𝓝[Ω] w) (𝓝 (f w)) :=
        (hf_cont.continuousAt (closedBall_mem_nhds_of_mem hw)).tendsto.mono_left nhdsWithin_le_nhds
      have h_tend_g : Tendsto g (𝓝[Ω] w) (𝓝 (g w)) :=
        (hg_cont.continuousAt (closedBall_mem_nhds_of_mem hw)).tendsto.mono_left nhdsWithin_le_nhds
      have : NeBot (𝓝[Ω] w) := mem_closure_iff_nhdsWithin_neBot.mp (h_dense hw)
      exact tendsto_nhds_unique h_tend_f (h_tend_g.congr' (eventually_nhdsWithin_of_forall fun _ hz =>
        (hf_eq_g_Ω hz).symm))
    exact hg_diff.congr hf_eq_g_ball
  · exfalso
    rw [not_subset] at h_dense
    obtain ⟨z₀, hz₀_ball, hz₀_ncl⟩ := h_dense
    obtain ⟨w₀, hw₀_Ω⟩ := hΩ_ne
    let V : Set ℂ := ball 0 1 \ closure Ω
    have hV_open : IsOpen V := isOpen_ball.sdiff isClosed_closure
    have hz₀_V : z₀ ∈ V := ⟨hz₀_ball, hz₀_ncl⟩
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀_V
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hΩ_open w₀ hw₀_Ω
    let δ := min (min r₁ r₂) ((1 - max ‖z₀‖ ‖w₀‖) / 2)
    have hδ_pos : 0 < δ := by
      refine lt_min (lt_min hr₁_pos hr₂_pos) ?_
      have hz_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀_ball
      have hw_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hΩ_sub hw₀_Ω)
      linarith [max_lt hz_lt hw_lt]
    have hR_lt1 : max (‖z₀‖ + δ) (‖w₀‖ + δ) < 1 := by
      have hz_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀_ball
      have hw_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hΩ_sub hw₀_Ω)
      have hδ_le : δ ≤ (1 - max ‖z₀‖ ‖w₀‖) / 2 := min_le_right _ _
      have h1 : ‖z₀‖ + δ < 1 := by linarith [le_max_left ‖z₀‖ ‖w₀‖, max_lt hz_lt hw_lt]
      have h2 : ‖w₀‖ + δ < 1 := by linarith [le_max_right ‖z₀‖ ‖w₀‖, max_lt hz_lt hw_lt]
      exact max_lt h1 h2
    have hzw_ne : w₀ - z₀ ≠ 0 := sub_ne_zero.mpr fun h => by
      subst h; exact hz₀_ncl (subset_closure hw₀_Ω)
    let u : ℂ := I * (w₀ - z₀) / ‖w₀ - z₀‖
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hzw_ne)]
    let p_seq : ℕ → ℂ := fun n =>
      let s : ℝ := δ / (n + 2)
      let zs : ℂ := z₀ + s * u
      let ws : ℂ := w₀ + s * u
      let t : ℝ := sInf {t ∈ Icc (0 : ℝ) 1 | (1 - t) • zs + t • ws ∈ Ω}
      (1 - t) • zs + t • ws
    have hp_props : ∀ n : ℕ, p_seq n ∈ ball 0 1 ∧ p_seq n ∉ Ω ∧ p_seq n ∈ closure Ω ∧
        ‖p_seq n‖ ≤ max (‖z₀‖ + δ) (‖w₀‖ + δ) ∧
        inner ℝ (p_seq n - z₀) u = δ / (n + 2) := by
      intro n
      let s : ℝ := δ / (n + 2)
      have hs_pos : 0 < s := by positivity
      have hs_lt : s < δ := div_lt_self hδ_pos (by exact_mod_cast (by omega : 1 < n + 2))
      let zs : ℂ := z₀ + s * u
      let ws : ℂ := w₀ + s * u
      have hzs_V : zs ∈ V := hr₁_sub (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs_pos.le, hu_norm, mul_one]
        exact lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_left _ _)))
      have hws_Ω : ws ∈ Ω := hr₂_sub (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs_pos.le, hu_norm, mul_one]
        exact lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_right _ _)))
      let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (1 - t) • zs + t • ws ∈ Ω}
      have h1_T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simpa using hws_Ω⟩
      have hT_ne : T.Nonempty := ⟨1, h1_T⟩
      have hT_bdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
      let t : ℝ := sInf T
      have ht_ge0 : 0 ≤ t := le_csInf hT_ne (fun x hx => hx.1.1)
      have ht_le1 : t ≤ 1 := csInf_le hT_bdd h1_T
      let p := (1 - t) • zs + t • ws
      have hp_ball : p ∈ ball (0 : ℂ) 1 := (convex_ball 0 1) hzs_V.1 (hΩ_sub hws_Ω) (by linarith) ht_ge0 (by ring)
      have hp_cl : p ∈ closure Ω := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have h_seg_cont : Continuous (fun r : ℝ => (1 - r) • zs + r • ws) := by fun_prop
        obtain ⟨η, hη_pos, hη_spec⟩ := Metric.continuousAt_iff.mp h_seg_cont.continuousAt ε hε
        obtain ⟨r, hrT, hr_lt⟩ := exists_lt_of_csInf_lt hT_ne (lt_add_of_pos_right t hη_pos)
        have hr_dist : dist r t < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hT_bdd hrT))]
          linarith
        exact ⟨_, hrT.2, by dsimp only [p]; simpa [dist_comm] using hη_spec hr_dist⟩
      have hp_not_Ω : p ∉ Ω := by
        intro hp_Ω
        have ht_pos : 0 < t := by
          by_contra ht0
          have ht_eq0 : t = 0 := le_antisymm (not_lt.mp ht0) ht_ge0
          have hp_eq : p = zs := by simp [p, ht_eq0]
          rw [hp_eq] at hp_Ω
          exact hzs_V.2 (subset_closure hp_Ω)
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open p hp_Ω
        have h_seg_cont : Continuous (fun r : ℝ => (1 - r) • zs + r • ws) := by fun_prop
        obtain ⟨η, hη_pos, hη_spec⟩ := Metric.continuousAt_iff.mp h_seg_cont.continuousAt r hr_pos
        let t' := max 0 (t - min (η / 2) (t / 2))
        have ht'_lt : t' < t := max_lt ht_pos (sub_lt_self t (lt_min (half_pos hη_pos) (half_pos ht_pos)))
        have ht'_mem : t' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, le_trans ht'_lt.le ht_le1⟩
        have ht'_dist : dist t' t < η := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt), neg_sub]
          have : t - min (η / 2) (t / 2) ≤ t' := le_max_right _ _
          linarith [min_le_left (η / 2) (t / 2)]
        have ht'_Ω : (1 - t') • zs + t' • ws ∈ Ω := hr_sub (hη_spec ht'_dist)
        exact absurd (csInf_le hT_bdd ⟨ht'_mem, ht'_Ω⟩) (not_le.mpr ht'_lt)
      have hp_norm : ‖p‖ ≤ max (‖z₀‖ + δ) (‖w₀‖ + δ) := by
        have hzs_n : ‖zs‖ ≤ ‖z₀‖ + δ := by
          calc ‖z₀ + s * u‖ ≤ ‖z₀‖ + ‖(s : ℂ) * u‖ := norm_add_le _ _
            _ = ‖z₀‖ + s := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hu_norm, mul_one]
            _ ≤ ‖z₀‖ + δ := by linarith
        have hws_n : ‖ws‖ ≤ ‖w₀‖ + δ := by
          calc ‖w₀ + s * u‖ ≤ ‖w₀‖ + ‖(s : ℂ) * u‖ := norm_add_le _ _
            _ = ‖w₀‖ + s := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hu_norm, mul_one]
            _ ≤ ‖w₀‖ + δ := by linarith
        calc ‖(1 - t) • zs + t • ws‖ ≤ ‖(1 - t) • zs‖ + ‖t • ws‖ := norm_add_le _ _
          _ = (1 - t) * ‖zs‖ + t * ‖ws‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht_ge0]
          _ ≤ (1 - t) * max (‖z₀‖ + δ) (‖w₀‖ + δ) + t * max (‖z₀‖ + δ) (‖w₀‖ + δ) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left (le_trans hzs_n (le_max_left _ _)) (by linarith))
              (mul_le_mul_of_nonneg_left (le_trans hws_n (le_max_right _ _)) ht_ge0)
          _ = max (‖z₀‖ + δ) (‖w₀‖ + δ) := by ring
      have hp_inner : inner ℝ (p - z₀) u = s := by
        have hp_sub : p - z₀ = t • (w₀ - z₀) + s • u := by
          dsimp only [p, zs, ws]
          simp only [real_smul, ofReal_sub, ofReal_one]
          ring
        rw [hp_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have h_orth : inner ℝ (w₀ - z₀) u = 0 := by
          rw [Complex.inner]
          dsimp only [u]
          have h_prod : I * (w₀ - z₀) / (‖w₀ - z₀‖ : ℂ) * starRingEnd ℂ (w₀ - z₀) =
              (‖w₀ - z₀‖ : ℂ) * I := by
            have hnz : (‖w₀ - z₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzw_ne)
            calc I * (w₀ - z₀) / (‖w₀ - z₀‖ : ℂ) * starRingEnd ℂ (w₀ - z₀)
                = ((w₀ - z₀) * starRingEnd ℂ (w₀ - z₀)) * I / ‖w₀ - z₀‖ := by ring
              _ = (‖w₀ - z₀‖ : ℂ) ^ 2 * I / ‖w₀ - z₀‖ := by
                  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
              _ = (‖w₀ - z₀‖ : ℂ) * I := by field_simp
          rw [h_prod, mul_re, ofReal_re, ofReal_im, I_re, I_im]
          ring
        rw [h_orth, mul_zero, zero_add, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      exact ⟨hp_ball, hp_not_Ω, hp_cl, hp_norm, hp_inner⟩
    let R := max (‖z₀‖ + δ) (‖w₀‖ + δ)
    have hp_mem_cl : ∀ n, p_seq n ∈ closedBall (0 : ℂ) R := fun n =>
      mem_closedBall_zero_iff.mpr (hp_props n).2.2.2.1
    obtain ⟨z_acc, hz_acc_cl, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hp_mem_cl
    have hz_acc_ball : z_acc ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz_acc_cl) hR_lt1)
    have hp_inj : Function.Injective p_seq := by
      intro m n hmn
      have h_in := congrArg (fun z => inner ℝ (z - z₀) u) hmn
      rw [(hp_props m).2.2.2.2, (hp_props n).2.2.2.2] at h_in
      have h_eq : ((m : ℝ) + 2) = (n : ℝ) + 2 := by
        have h1 : δ / ((m : ℝ) + 2) = δ / ((n : ℝ) + 2) := h_in
        field_simp [ne_of_gt hδ_pos] at h1
        linarith
      exact_mod_cast (by linarith : (m : ℝ) = n)
    have hg_p_zero : ∀ n, g (p_seq n) = 0 := fun n => by
      have hp_ball := (hp_props n).1
      have hp_not_Ω := (hp_props n).2.1
      have hp_cl := (hp_props n).2.2.1
      have hf_zero : f (p_seq n) = 0 := by
        by_contra hnz
        exact hp_not_Ω ⟨hp_ball, hnz⟩
      have h_tend_f : Tendsto f (𝓝[Ω] p_seq n) (𝓝 (f (p_seq n))) :=
        (hf_cont.continuousAt (closedBall_mem_nhds_of_mem hp_ball)).tendsto.mono_left nhdsWithin_le_nhds
      have h_tend_g : Tendsto g (𝓝[Ω] p_seq n) (𝓝 (g (p_seq n))) :=
        (hg_cont.continuousAt (closedBall_mem_nhds_of_mem hp_ball)).tendsto.mono_left nhdsWithin_le_nhds
      have : NeBot (𝓝[Ω] p_seq n) := mem_closure_iff_nhdsWithin_neBot.mp hp_cl
      rw [tendsto_nhds_unique h_tend_g (h_tend_f.congr' (eventually_nhdsWithin_of_forall fun _ hz =>
        hf_eq_g_Ω hz)), hf_zero]
    have hg_an : AnalyticOnNhd ℂ g (ball 0 1) := hg_diff.analyticOnNhd isOpen_ball
    have h_freq : ∃ᶠ z in 𝓝[≠] z_acc, g z = 0 := by
      rw [Filter.frequently_iff]
      intro s hs
      rw [mem_nhdsWithin] at hs
      obtain ⟨U_s, hU_open, hz_U, hU_sub⟩ := hs
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hφ_tend (hU_open.mem_nhds hz_U))
      by_cases hN_eq : p_seq (φ N) = z_acc
      · have h_ne : p_seq (φ (N + 1)) ≠ z_acc := fun h_eq => by
          have : φ (N + 1) = φ N := hp_inj (h_eq.trans hN_eq.symm)
          exact (hφ_mono (Nat.lt_succ_self N)).ne' (hp_inj (h_eq.trans hN_eq.symm))
        exact ⟨p_seq (φ (N + 1)), hU_sub ⟨hN (N + 1) (Nat.le_succ N), h_ne⟩, hg_p_zero (φ (N + 1))⟩
      · exact ⟨p_seq (φ N), hU_sub ⟨hN N le_rfl, hN_eq⟩, hg_p_zero (φ N)⟩
    have hg_zero_ball : EqOn g 0 (ball 0 1) :=
      hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 1).isPreconnected
        hz_acc_ball h_freq
    have h_contra : f w₀ = 0 := by
      rw [hf_eq_g_Ω hw₀_Ω]
      exact hg_zero_ball (hΩ_sub hw₀_Ω)
    exact hw₀_Ω.2 h_contra

/-- **Rado's Theorem** on an open ball:
If `f : ℂ → ℂ` is continuous on `Metric.ball c r` and holomorphic on
`{z ∈ Metric.ball c r | f z ≠ 0}`, then `f` is holomorphic on `Metric.ball c r`. -/
theorem rado_theorem_ball {c : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (ball c r))
    (hf_diff : DifferentiableOn ℂ f {z ∈ ball c r | f z ≠ 0}) :
    DifferentiableOn ℂ f (ball c r) := by
  intro z₀ hz₀
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z₀ hz₀
  let ρ := r' / 2
  have hρ_pos : 0 < ρ := half_pos hr'_pos
  have hcb_sub : closedBall z₀ ρ ⊆ ball c r := fun z hz =>
    hr'_sub (lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hr'_pos))
  have h_comp : IsCompact (closedBall z₀ ρ) := isCompact_closedBall z₀ ρ
  obtain ⟨zm, _, hzm⟩ := h_comp.exists_isMaxOn ⟨z₀, mem_closedBall_self hρ_pos.le⟩
    (hf_cont.mono hcb_sub).norm
  let M : ℝ := ‖f zm‖ + 1
  have hM_pos : 0 < M := by positivity
  let f₀ : ℂ → ℂ := fun w => (M : ℂ)⁻¹ * f (z₀ + (ρ : ℂ) * w)
  have hf₀_cont : ContinuousOn f₀ (closedBall 0 1) := by
    refine continuousOn_const.mul (hf_cont.comp (by fun_prop) fun w hw => hcb_sub ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le]
    have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    nlinarith
  have hf₀_diff : DifferentiableOn ℂ f₀ {w ∈ ball 0 1 | f₀ w ≠ 0} := by
    intro w ⟨hw_ball, hw_nz⟩
    have hz_ball : z₀ + (ρ : ℂ) * w ∈ ball z₀ ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le]
      have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
      nlinarith
    have hz_nz : f (z₀ + (ρ : ℂ) * w) ≠ 0 := fun h0 => hw_nz (by simp [f₀, h0])
    have h_f_at : DifferentiableAt ℂ f (z₀ + (ρ : ℂ) * w) := by
      refine hf_diff.differentiableAt ?_
      have h_open_nz : IsOpen {z ∈ ball c r | f z ≠ 0} := by
        rw [isOpen_iff_mem_nhds]
        intro z ⟨hzb, hzn⟩
        exact Filter.inter_mem (isOpen_ball.mem_nhds hzb)
          ((hf_cont.continuousAt (isOpen_ball.mem_nhds hzb)).preimage_mem_nhds (isOpen_ne.mem_nhds hzn))
      exact h_open_nz.mem_nhds ⟨hcb_sub (ball_subset_closedBall hz_ball), hz_nz⟩
    exact ((h_f_at.comp w ((differentiableAt_const z₀).add
      ((differentiableAt_const (ρ : ℂ)).mul differentiableAt_id))).const_mul _).differentiableWithinAt
  have hf₀_bd : ∀ w ∈ closedBall 0 1, ‖f₀ w‖ ≤ 1 := fun w hw => by
    have hz_cb : z₀ + (ρ : ℂ) * w ∈ closedBall z₀ ρ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le]
      have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
      nlinarith
    have h_le : ‖f (z₀ + (ρ : ℂ) * w)‖ ≤ M := le_trans (hzm hz_cb) (by linarith)
    dsimp only [f₀]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      inv_mul_le_iff₀ hM_pos, mul_one]
    exact h_le
  have hf₀_ball := rado_unit_ball hf₀_cont hf₀_diff hf₀_bd
  have hf₀_at0 : DifferentiableAt ℂ f₀ 0 :=
    hf₀_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have h_eq : ∀ᶠ z in 𝓝 z₀, f z = (M : ℂ) * f₀ ((ρ : ℂ)⁻¹ * (z - z₀)) := by
    refine Filter.Eventually.of_forall fun z => ?_
    have hM_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hM_pos)
    have hρ_ne : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
    dsimp only [f₀]
    have h_arg : z₀ + (ρ : ℂ) * ((ρ : ℂ)⁻¹ * (z - z₀)) = z := by field_simp; ring
    rw [h_arg]
    field_simp
  have h_diff_z₀ : DifferentiableAt ℂ (fun z => (M : ℂ) * f₀ ((ρ : ℂ)⁻¹ * (z - z₀))) z₀ := by
    have h_lin : DifferentiableAt ℂ (fun z => (ρ : ℂ)⁻¹ * (z - z₀)) z₀ :=
      (differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const z₀))
    have h0 : (ρ : ℂ)⁻¹ * (z₀ - z₀) = 0 := by simp
    have hf₀_at0' : DifferentiableAt ℂ f₀ ((ρ : ℂ)⁻¹ * (z₀ - z₀)) := by simpa [h0] using hf₀_at0
    exact (hf₀_at0'.comp z₀ h_lin).const_mul (M : ℂ)
  exact (h_diff_z₀.congr_of_eventuallyEq h_eq).differentiableWithinAt

/-- **Rado's Theorem**:
If `U : Set ℂ` is open, `f : ℂ → ℂ` is continuous on `U`, and `f` is holomorphic on
`{z ∈ U | f z ≠ 0}`, then `f` is holomorphic on all of `U`. -/
theorem rado_theorem {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f U)
    (hf_diff : DifferentiableOn ℂ f {z ∈ U | f z ≠ 0}) :
    DifferentiableOn ℂ f U := by
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have h_ball := rado_theorem_ball (hf_cont.mono hr_sub)
    (hf_diff.mono (fun z hz => ⟨hr_sub hz.1, hz.2⟩))
  exact (h_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).differentiableWithinAt

end DbarAndMain

end RadoTheorem
