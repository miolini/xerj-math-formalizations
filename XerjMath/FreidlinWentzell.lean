/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib
public import XerjMath.SchilderTheorem

@[expose] public section

/-!
# Freidlin-Wentzell Theorem (Small-Noise SDE Large Deviations)

This file formalizes the Freidlin-Wentzell large deviation principle for additive-noise
stochastic differential equations
`X_ε(t) = x₀ + ∫₀^t b(X_ε(s)) ds + √ε B(t)` on `C([0, 1], ℝ)`:

* `driftIntegral`, `sdeResidual`, `IsAdditiveSdeSol`: The deterministic integral equation
  `x(t) = x₀ + ∫₀^t b(x(s)) ds + w(t)` on `[0, 1]`.
* `sdeSolMap`, `sdeSolMap_spec`, `sdeSolMap_unique`, `sdeSolMap_lipschitz`: Existence,
  uniqueness, and global Lipschitz continuity of the solution map
  `Φ : C([0, 1], ℝ) → C([0, 1], ℝ)` for globally Lipschitz drift `b`, proved via the Bielecki
  weighted norm.
* `freidlinWentzellRate`, `freidlinWentzellRate_compact_sublevel`, `freidlinWentzellRate_lsc`,
  `freidlinWentzell_ldp_lower`, `freidlinWentzell_ldp_upper`: The good rate function
  `I(φ) = cameronMartinEnergy (φ - x₀ - ∫ b(φ))` and the Freidlin-Wentzell LDP lower and upper
  bounds via the contraction principle applied to `XerjMath.SchilderTheorem`.
-/

namespace FreidlinWentzell

open MeasureTheory ProbabilityTheory Filter SchilderTheorem
open scoped Topology ENNReal NNReal

/-! ### Section 1: Drift Integral, Residual, and Bielecki Weighted Metric -/

/-- The drift integral `t ↦ ∫₀^t b(x(s)) ds` for a continuous drift `b` and path
`x : C([0, 1], ℝ)`. -/
noncomputable def driftIntegral {b : ℝ → ℝ} (hb : Continuous b)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), b (x (Set.projIcc 0 1 zero_le_one s))
  continuous_toFun := by
    have h_cont_g : Continuous fun s : ℝ => b (x (Set.projIcc 0 1 zero_le_one s)) :=
      hb.comp (x.continuous.comp continuous_projIcc)
    have h_int_cont : Continuous fun r : ℝ =>
        ∫ s in (0 : ℝ)..r, b (x (Set.projIcc 0 1 zero_le_one s)) :=
      intervalIntegral.continuous_primitive
        (fun a b' => h_cont_g.intervalIntegrable a b') 0
    exact h_int_cont.comp continuous_subtypeVal

/-- The residual map `Ψ(φ)(t) = φ(t) - x₀ - ∫₀^t b(φ(s)) ds`, recovering the driving path
`w` from a solution `φ`. -/
noncomputable def sdeResidual {b : ℝ → ℝ} (hb : Continuous b) (x₀ : ℝ)
    (φ : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  φ - ContinuousMap.const _ x₀ - driftIntegral hb φ

/-- A path `x : C([0, 1], ℝ)` solves the additive-noise integral equation with drift `b`,
initial condition `x₀`, and driving path `w` if `x(t) = x₀ + ∫₀^t b(x(s)) ds + w(t)` for all
`t ∈ [0, 1]`. -/
def IsAdditiveSdeSol (b : ℝ → ℝ) (x₀ : ℝ) (w x : C(Set.Icc (0 : ℝ) 1, ℝ)) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) 1,
    x t = x₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (x (Set.projIcc 0 1 zero_le_one s))) + w t

lemma isAdditiveSdeSol_iff_sdeResidual {b : ℝ → ℝ} (hb : Continuous b) (x₀ : ℝ)
    (w φ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsAdditiveSdeSol b x₀ w φ ↔ sdeResidual hb x₀ φ = w := by
  constructor
  · intro h
    ext t
    simp only [sdeResidual, FunLike.coe_sub, Pi.sub_apply, ContinuousMap.const_apply,
      driftIntegral, ContinuousMap.coe_mk]
    linarith [h t]
  · intro h t
    have ht := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f t) h
    simp only [sdeResidual, FunLike.coe_sub, Pi.sub_apply, ContinuousMap.const_apply,
      driftIntegral, ContinuousMap.coe_mk] at ht
    linarith

/-- The Picard iteration step `T_w(x)(t) = x₀ + ∫₀^t b(x(s)) ds + w(t)`. -/
noncomputable def picardStep {b : ℝ → ℝ} (hb : Continuous b) (x₀ : ℝ)
    (w x : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ContinuousMap.const _ x₀ + driftIntegral hb x + w

lemma isAdditiveSdeSol_iff_fixedPoint {b : ℝ → ℝ} (hb : Continuous b) (x₀ : ℝ)
    (w x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsAdditiveSdeSol b x₀ w x ↔ picardStep hb x₀ w x = x := by
  constructor
  · intro h
    ext t
    simp only [picardStep, FunLike.coe_add, Pi.add_apply, ContinuousMap.const_apply,
      driftIntegral, ContinuousMap.coe_mk]
    exact (h t).symm
  · intro h t
    have ht := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f t) h
    simp only [picardStep, FunLike.coe_add, Pi.add_apply, ContinuousMap.const_apply,
      driftIntegral, ContinuousMap.coe_mk] at ht
    exact ht.symm

/-- Bielecki weighted supremum distance `d_μ(x, y) = sup_{t ∈ [0, 1]} e^{-μ t} |x(t) - y(t)|`. -/
noncomputable def bieleckiDist (μ : ℝ) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, Real.exp (-μ * (t : ℝ)) * |x t - y t|

lemma bieleckiDist_bddAbove (μ : ℝ) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 =>
      Real.exp (-μ * (t : ℝ)) * |x t - y t|) := by
  have h_cont : Continuous fun t : Set.Icc (0 : ℝ) 1 =>
      Real.exp (-μ * (t : ℝ)) * |x t - y t| :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).mul
      ((x.continuous.sub y.continuous).abs)
  exact isCompact_range h_cont |>.bddAbove

lemma bieleckiDist_nonneg (μ : ℝ) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    0 ≤ bieleckiDist μ x y := by
  refine le_ciSup_of_le (bieleckiDist_bddAbove μ x y) ⟨0, by norm_num⟩ ?_
  positivity

lemma bieleckiDist_le_dist {μ : ℝ} (hμ : 0 ≤ μ) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    bieleckiDist μ x y ≤ dist x y := by
  refine ciSup_le fun t => ?_
  have h_exp : Real.exp (-μ * (t : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) t.2.1
  calc Real.exp (-μ * (t : ℝ)) * |x t - y t|
      ≤ 1 * |x t - y t| := mul_le_mul_of_nonneg_right h_exp (abs_nonneg _)
    _ = dist (x t) (y t) := by rw [one_mul, Real.dist_eq]
    _ ≤ dist x y := ContinuousMap.dist_apply_le_dist t

lemma exp_neg_mul_dist_le_bieleckiDist {μ : ℝ} (hμ : 0 ≤ μ)
    (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Real.exp (-μ) * dist x y ≤ bieleckiDist μ x y := by
  rw [ContinuousMap.dist_eq_iSup]
  have h_eq : Real.exp (-μ) * (⨆ t : Set.Icc (0 : ℝ) 1, dist (x t) (y t)) =
      ⨆ t : Set.Icc (0 : ℝ) 1, Real.exp (-μ) * dist (x t) (y t) := by
    rw [Real.mul_iSup_of_nonneg (Real.exp_pos (-μ)).le]
  rw [h_eq]
  refine ciSup_le fun t => ?_
  have h_exp : Real.exp (-μ) ≤ Real.exp (-μ * (t : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [t.2.1, t.2.2, hμ]
  calc Real.exp (-μ) * dist (x t) (y t)
      = Real.exp (-μ) * |x t - y t| := by rw [Real.dist_eq]
    _ ≤ Real.exp (-μ * (t : ℝ)) * |x t - y t| :=
        mul_le_mul_of_nonneg_right h_exp (abs_nonneg _)
    _ ≤ bieleckiDist μ x y := le_ciSup (bieleckiDist_bddAbove μ x y) t

lemma bieleckiDist_triangle (μ : ℝ) (x y z : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    bieleckiDist μ x z ≤ bieleckiDist μ x y + bieleckiDist μ y z := by
  refine ciSup_le fun t => ?_
  have h1 : Real.exp (-μ * (t : ℝ)) * |x t - y t| ≤ bieleckiDist μ x y :=
    le_ciSup (bieleckiDist_bddAbove μ x y) t
  have h2 : Real.exp (-μ * (t : ℝ)) * |y t - z t| ≤ bieleckiDist μ y z :=
    le_ciSup (bieleckiDist_bddAbove μ y z) t
  calc Real.exp (-μ * (t : ℝ)) * |x t - z t|
      ≤ Real.exp (-μ * (t : ℝ)) * (|x t - y t| + |y t - z t|) := by
        apply mul_le_mul_of_nonneg_left (abs_sub_le (x t) (y t) (z t)) (Real.exp_pos _).le
    _ = Real.exp (-μ * (t : ℝ)) * |x t - y t| + Real.exp (-μ * (t : ℝ)) * |y t - z t| := by ring
    _ ≤ bieleckiDist μ x y + bieleckiDist μ y z := add_le_add h1 h2

/-- Bielecki contraction estimate for the drift integral:
for `K`-Lipschitz `b` and `μ = 2 * K + 1`,
`d_μ(∫₀^· b(x), ∫₀^· b(y)) ≤ (1/2) * d_μ(x, y)`. -/
lemma bieleckiDist_driftIntegral_le {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    bieleckiDist (2 * (K : ℝ) + 1) (driftIntegral hb.continuous x) (driftIntegral hb.continuous y) ≤
      (1 / 2 : ℝ) * bieleckiDist (2 * (K : ℝ) + 1) x y := by
  let μ : ℝ := 2 * (K : ℝ) + 1
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  refine ciSup_le fun t => ?_
  have h_sub : (driftIntegral hb.continuous x t) - (driftIntegral hb.continuous y t) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (b (x (Set.projIcc 0 1 zero_le_one s)) - b (y (Set.projIcc 0 1 zero_le_one s))) := by
    simp only [driftIntegral, ContinuousMap.coe_mk]
    rw [← intervalIntegral.integral_sub]
    · exact (hb.continuous.comp (x.continuous.comp continuous_projIcc)).intervalIntegrable 0 t
    · exact (hb.continuous.comp (y.continuous.comp continuous_projIcc)).intervalIntegrable 0 t
  have h_norm : |driftIntegral hb.continuous x t - driftIntegral hb.continuous y t| ≤
      ∫ s in (0 : ℝ)..(t : ℝ),
        |b (x (Set.projIcc 0 1 zero_le_one s)) - b (y (Set.projIcc 0 1 zero_le_one s))| := by
    rw [h_sub, ← Real.norm_eq_abs]
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := (t : ℝ))
        (f := fun s => b (x (Set.projIcc 0 1 zero_le_one s)) -
          b (y (Set.projIcc 0 1 zero_le_one s))) t.2.1
  have h_lip_int : ∫ s in (0 : ℝ)..(t : ℝ),
        |b (x (Set.projIcc 0 1 zero_le_one s)) - b (y (Set.projIcc 0 1 zero_le_one s))| ≤
      ∫ s in (0 : ℝ)..(t : ℝ),
        (K : ℝ) * (Real.exp (μ * s) * bieleckiDist μ x y) := by
    refine intervalIntegral.integral_mono_on t.2.1 ?_ ?_ fun s hs => ?_
    · exact ((hb.continuous.comp (x.continuous.comp continuous_projIcc)).sub
        (hb.continuous.comp (y.continuous.comp continuous_projIcc))).abs.intervalIntegrable 0 t
    · exact (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).intervalIntegrable 0 t
    · have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans t.2.2⟩
      have h_proj_val : ((Set.projIcc 0 1 zero_le_one s : Set.Icc (0 : ℝ) 1) : ℝ) = s := by
        rw [Set.projIcc_of_mem zero_le_one hs01]
      have h_lip : |b (x (Set.projIcc 0 1 zero_le_one s)) -
          b (y (Set.projIcc 0 1 zero_le_one s))| ≤
          (K : ℝ) * |x (Set.projIcc 0 1 zero_le_one s) - y (Set.projIcc 0 1 zero_le_one s)| := by
        simpa [Real.dist_eq] using hb.dist_le_mul
          (x (Set.projIcc 0 1 zero_le_one s)) (y (Set.projIcc 0 1 zero_le_one s))
      have h_biel : Real.exp (-μ * s) *
          |x (Set.projIcc 0 1 zero_le_one s) - y (Set.projIcc 0 1 zero_le_one s)| ≤
          bieleckiDist μ x y := by
        have h0 := le_ciSup (bieleckiDist_bddAbove μ x y) (Set.projIcc 0 1 zero_le_one s)
        rwa [h_proj_val] at h0
      have h_mul_exp : |x (Set.projIcc 0 1 zero_le_one s) - y (Set.projIcc 0 1 zero_le_one s)| ≤
          Real.exp (μ * s) * bieleckiDist μ x y := by
        have h_eq : Real.exp (μ * s) * (Real.exp (-μ * s) *
            |x (Set.projIcc 0 1 zero_le_one s) - y (Set.projIcc 0 1 zero_le_one s)|) =
            |x (Set.projIcc 0 1 zero_le_one s) - y (Set.projIcc 0 1 zero_le_one s)| := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
        rw [← h_eq]
        exact mul_le_mul_of_nonneg_left h_biel (Real.exp_pos _).le
      exact h_lip.trans (mul_le_mul_of_nonneg_left h_mul_exp K.coe_nonneg)
  have h_eval_int : ∫ s in (0 : ℝ)..(t : ℝ),
        (K : ℝ) * (Real.exp (μ * s) * bieleckiDist μ x y) =
      (K : ℝ) * bieleckiDist μ x y * ((Real.exp (μ * (t : ℝ)) - 1) / μ) := by
    have h_mul : (fun s : ℝ => (K : ℝ) * (Real.exp (μ * s) * bieleckiDist μ x y)) =
        fun s => ((K : ℝ) * bieleckiDist μ x y) * Real.exp (μ * s) := by
      ext s; ring
    rw [h_mul, intervalIntegral.integral_const_mul]
    have h_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => Real.exp (μ * r) / μ) (Real.exp (μ * s)) s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ => μ * r) μ s := by
        simpa using (hasDerivAt_id s).const_mul μ
      simpa [mul_div_cancel_right₀ _ hμ_pos.ne'] using (h1.exp).div_const μ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h_deriv s)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero, sub_div]
  have h_final : Real.exp (-μ * (t : ℝ)) *
      |driftIntegral hb.continuous x t - driftIntegral hb.continuous y t| ≤
      (1 / 2 : ℝ) * bieleckiDist μ x y := by
    have h1 := (h_norm.trans h_lip_int).trans_eq h_eval_int
    have h_exp_sub : Real.exp (μ * (t : ℝ)) - 1 ≤ Real.exp (μ * (t : ℝ)) := by linarith
    have h_le_exp : |driftIntegral hb.continuous x t - driftIntegral hb.continuous y t| ≤
        ((K : ℝ) / μ) * bieleckiDist μ x y * Real.exp (μ * (t : ℝ)) := by
      calc |driftIntegral hb.continuous x t - driftIntegral hb.continuous y t|
          ≤ (K : ℝ) * bieleckiDist μ x y * ((Real.exp (μ * (t : ℝ)) - 1) / μ) := h1
        _ ≤ (K : ℝ) * bieleckiDist μ x y * (Real.exp (μ * (t : ℝ)) / μ) := by
            apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_exp_sub hμ_pos.le)
            exact mul_nonneg K.coe_nonneg (bieleckiDist_nonneg μ x y)
        _ = ((K : ℝ) / μ) * bieleckiDist μ x y * Real.exp (μ * (t : ℝ)) := by ring
    have h_mul_neg := mul_le_mul_of_nonneg_left h_le_exp (Real.exp_pos (-μ * (t : ℝ))).le
    have h_cancel : Real.exp (-μ * (t : ℝ)) *
        (((K : ℝ) / μ) * bieleckiDist μ x y * Real.exp (μ * (t : ℝ))) =
        ((K : ℝ) / μ) * bieleckiDist μ x y := by
      calc Real.exp (-μ * (t : ℝ)) *
              (((K : ℝ) / μ) * bieleckiDist μ x y * Real.exp (μ * (t : ℝ)))
          = ((K : ℝ) / μ) * bieleckiDist μ x y *
              (Real.exp (-μ * (t : ℝ)) * Real.exp (μ * (t : ℝ))) := by ring
        _ = ((K : ℝ) / μ) * bieleckiDist μ x y := by
            rw [← Real.exp_add]; simp
    rw [h_cancel] at h_mul_neg
    refine h_mul_neg.trans (mul_le_mul_of_nonneg_right ?_ (bieleckiDist_nonneg μ x y))
    rw [div_le_iff₀ hμ_pos]
    dsimp [μ]
    linarith [K.coe_nonneg]
  exact h_final

/-! ### Section 2: Existence, Uniqueness, and Global Lipschitz Continuity of the Solution Map -/

/-- The Picard iteration sequence starting from the constant path `x₀`. -/
noncomputable def picardIter {b : ℝ → ℝ} (hb : Continuous b) (x₀ : ℝ)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)
  | 0 => ContinuousMap.const _ x₀
  | n + 1 => picardStep hb x₀ w (picardIter hb x₀ w n)

lemma bieleckiDist_picardStep {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    (w₁ w₂ x₁ x₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    bieleckiDist (2 * (K : ℝ) + 1)
      (picardStep hb.continuous x₀ w₁ x₁) (picardStep hb.continuous x₀ w₂ x₂) ≤
      (1 / 2 : ℝ) * bieleckiDist (2 * (K : ℝ) + 1) x₁ x₂ + dist w₁ w₂ := by
  let μ : ℝ := 2 * (K : ℝ) + 1
  have hμ_nonneg : 0 ≤ μ := by dsimp [μ]; positivity
  have h_drift := bieleckiDist_driftIntegral_le hb x₁ x₂
  have h_w : bieleckiDist μ (picardStep hb.continuous x₀ w₁ x₂)
      (picardStep hb.continuous x₀ w₂ x₂) ≤ dist w₁ w₂ := by
    refine (bieleckiDist_le_dist hμ_nonneg _ _).trans ?_
    refine (ContinuousMap.dist_le dist_nonneg).mpr fun t => ?_
    simp only [picardStep, FunLike.coe_add, Pi.add_apply, ContinuousMap.const_apply]
    rw [Real.dist_eq]
    have h_eq : (x₀ + driftIntegral hb.continuous x₂ t + w₁ t) -
        (x₀ + driftIntegral hb.continuous x₂ t + w₂ t) = w₁ t - w₂ t := by ring
    rw [h_eq, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist t
  have h_x : bieleckiDist μ (picardStep hb.continuous x₀ w₁ x₁)
      (picardStep hb.continuous x₀ w₁ x₂) ≤ (1 / 2 : ℝ) * bieleckiDist μ x₁ x₂ := by
    have h_eq : ∀ t, picardStep hb.continuous x₀ w₁ x₁ t - picardStep hb.continuous x₀ w₁ x₂ t =
        driftIntegral hb.continuous x₁ t - driftIntegral hb.continuous x₂ t := fun t => by
      simp only [picardStep, FunLike.coe_add, Pi.add_apply, ContinuousMap.const_apply]
      ring
    refine le_trans ?_ h_drift
    refine ciSup_le fun t => ?_
    rw [h_eq t]
    exact le_ciSup (bieleckiDist_bddAbove μ (driftIntegral hb.continuous x₁)
      (driftIntegral hb.continuous x₂)) t
  exact (bieleckiDist_triangle μ _ (picardStep hb.continuous x₀ w₁ x₂) _).trans
    (add_le_add h_x h_w)

lemma picardIter_cauchy {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    CauchySeq (picardIter hb.continuous x₀ w) := by
  let μ : ℝ := 2 * (K : ℝ) + 1
  have hμ_nonneg : 0 ≤ μ := by dsimp [μ]; positivity
  let C : ℝ := bieleckiDist μ (picardIter hb.continuous x₀ w 1) (picardIter hb.continuous x₀ w 0)
  have h_biel_step : ∀ n : ℕ,
      bieleckiDist μ (picardIter hb.continuous x₀ w (n + 1)) (picardIter hb.continuous x₀ w n) ≤
        C * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [C]
    | succ n ih =>
      have h_step := bieleckiDist_picardStep hb x₀ w w
        (picardIter hb.continuous x₀ w (n + 1)) (picardIter hb.continuous x₀ w n)
      rw [dist_self, add_zero] at h_step
      calc bieleckiDist μ (picardIter hb.continuous x₀ w (n + 2))
              (picardIter hb.continuous x₀ w (n + 1))
          ≤ (1 / 2 : ℝ) * bieleckiDist μ (picardIter hb.continuous x₀ w (n + 1))
              (picardIter hb.continuous x₀ w n) := h_step
        _ ≤ (1 / 2 : ℝ) * (C * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = C * (1 / 2 : ℝ) ^ (n + 1) := by ring
  refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (Real.exp μ * C) (by norm_num) fun n => ?_
  have h_dist := exp_neg_mul_dist_le_bieleckiDist hμ_nonneg
    (picardIter hb.continuous x₀ w n) (picardIter hb.continuous x₀ w (n + 1))
  have h_mul := mul_le_mul_of_nonneg_left h_dist (Real.exp_pos μ).le
  have h_cancel : Real.exp μ * (Real.exp (-μ) *
      dist (picardIter hb.continuous x₀ w n) (picardIter hb.continuous x₀ w (n + 1))) =
      dist (picardIter hb.continuous x₀ w n) (picardIter hb.continuous x₀ w (n + 1)) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [h_cancel] at h_mul
  have h_symm : bieleckiDist μ (picardIter hb.continuous x₀ w n)
      (picardIter hb.continuous x₀ w (n + 1)) =
      bieleckiDist μ (picardIter hb.continuous x₀ w (n + 1))
        (picardIter hb.continuous x₀ w n) := by
    simp only [bieleckiDist, abs_sub_comm]
  rw [h_symm] at h_mul
  exact h_mul.trans (by
    calc Real.exp μ * bieleckiDist μ (picardIter hb.continuous x₀ w (n + 1))
            (picardIter hb.continuous x₀ w n)
        ≤ Real.exp μ * (C * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (h_biel_step n) (Real.exp_pos μ).le
      _ = Real.exp μ * C * (1 / 2 : ℝ) ^ n := by ring)

/-- The SDE solution map `Φ : C([0, 1], ℝ) → C([0, 1], ℝ)` sending a driving path `w` to
the unique continuous solution of `x(t) = x₀ + ∫₀^t b(x(s)) ds + w(t)`. -/
noncomputable def sdeSolMap {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  Classical.choose (cauchySeq_tendsto_of_complete (picardIter_cauchy hb x₀ w))

/-- `sdeSolMap hb x₀ w` solves the additive-noise integral equation `IsAdditiveSdeSol b x₀ w`. -/
theorem sdeSolMap_spec {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsAdditiveSdeSol b x₀ w (sdeSolMap hb x₀ w) := by
  have h_lim : Tendsto (picardIter hb.continuous x₀ w) atTop (𝓝 (sdeSolMap hb x₀ w)) :=
    Classical.choose_spec (cauchySeq_tendsto_of_complete (picardIter_cauchy hb x₀ w))
  have h_step_cont : Continuous (picardStep hb.continuous x₀ w) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let μ : ℝ := 2 * (K : ℝ) + 1
    have hμ_nonneg : 0 ≤ μ := by dsimp [μ]; positivity
    refine ⟨ε / Real.exp μ, div_pos hε (Real.exp_pos μ), fun y hy => ?_⟩
    have h1 := exp_neg_mul_dist_le_bieleckiDist hμ_nonneg
      (picardStep hb.continuous x₀ w y) (picardStep hb.continuous x₀ w x)
    have h2 := bieleckiDist_picardStep hb x₀ w w y x
    rw [dist_self, add_zero] at h2
    have h3 := bieleckiDist_le_dist hμ_nonneg y x
    have h_dist_le : dist (picardStep hb.continuous x₀ w y) (picardStep hb.continuous x₀ w x) ≤
        Real.exp μ * ((1 / 2 : ℝ) * dist y x) := by
      have h_mul := mul_le_mul_of_nonneg_left
        (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))))
        (Real.exp_pos μ).le
      have h_cancel : Real.exp μ * (Real.exp (-μ) *
          dist (picardStep hb.continuous x₀ w y) (picardStep hb.continuous x₀ w x)) =
          dist (picardStep hb.continuous x₀ w y) (picardStep hb.continuous x₀ w x) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      rwa [h_cancel] at h_mul
    calc dist (picardStep hb.continuous x₀ w y) (picardStep hb.continuous x₀ w x)
        ≤ Real.exp μ * ((1 / 2 : ℝ) * dist y x) := h_dist_le
      _ < Real.exp μ * (1 * (ε / Real.exp μ)) := by
          apply mul_lt_mul_of_pos_left _ (Real.exp_pos μ)
          nlinarith [dist_nonneg (x := y) (y := x)]
      _ = ε := by field_simp [(Real.exp_pos μ).ne']
  have h_lim_succ : Tendsto (fun n => picardStep hb.continuous x₀ w (picardIter hb.continuous x₀ w n))
      atTop (𝓝 (picardStep hb.continuous x₀ w (sdeSolMap hb x₀ w))) :=
    h_step_cont.continuousAt.tendsto.comp h_lim
  have h_lim_shift : Tendsto (fun n => picardIter hb.continuous x₀ w (n + 1))
      atTop (𝓝 (sdeSolMap hb x₀ w)) :=
    h_lim.comp (tendsto_add_atTop_nat 1)
  have h_fp : picardStep hb.continuous x₀ w (sdeSolMap hb x₀ w) = sdeSolMap hb x₀ w :=
    tendsto_nhds_unique h_lim_succ h_lim_shift
  exact (isAdditiveSdeSol_iff_fixedPoint hb.continuous x₀ w (sdeSolMap hb x₀ w)).mpr h_fp

/-- Stability (Gronwall-type) estimate for any two solutions `x₁, x₂` driven by `w₁, w₂`:
`dist x₁ x₂ ≤ 2 * exp (2 * K + 1) * dist w₁ w₂`. -/
theorem sdeSol_stability {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    {w₁ w₂ x₁ x₂ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx₁ : IsAdditiveSdeSol b x₀ w₁ x₁) (hx₂ : IsAdditiveSdeSol b x₀ w₂ x₂) :
    dist x₁ x₂ ≤ 2 * Real.exp (2 * (K : ℝ) + 1) * dist w₁ w₂ := by
  let μ : ℝ := 2 * (K : ℝ) + 1
  have hμ_nonneg : 0 ≤ μ := by dsimp [μ]; positivity
  have h_fp₁ := (isAdditiveSdeSol_iff_fixedPoint hb.continuous x₀ w₁ x₁).mp hx₁
  have h_fp₂ := (isAdditiveSdeSol_iff_fixedPoint hb.continuous x₀ w₂ x₂).mp hx₂
  have h_step := bieleckiDist_picardStep hb x₀ w₁ w₂ x₁ x₂
  rw [h_fp₁, h_fp₂] at h_step
  have h_biel : bieleckiDist μ x₁ x₂ ≤ 2 * dist w₁ w₂ := by linarith
  have h_dist := exp_neg_mul_dist_le_bieleckiDist hμ_nonneg x₁ x₂
  have h_mul := mul_le_mul_of_nonneg_left (h_dist.trans h_biel) (Real.exp_pos μ).le
  have h_cancel : Real.exp μ * (Real.exp (-μ) * dist x₁ x₂) = dist x₁ x₂ := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [h_cancel] at h_mul
  calc dist x₁ x₂ ≤ Real.exp μ * (2 * dist w₁ w₂) := h_mul
    _ = 2 * Real.exp (2 * (K : ℝ) + 1) * dist w₁ w₂ := by ring

/-- Uniqueness of solutions to `IsAdditiveSdeSol b x₀ w`: any solution equals `sdeSolMap hb x₀ w`. -/
theorem sdeSolMap_unique {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    {w x : C(Set.Icc (0 : ℝ) 1, ℝ)} (hx : IsAdditiveSdeSol b x₀ w x) :
    x = sdeSolMap hb x₀ w := by
  have h_stab := sdeSol_stability hb x₀ hx (sdeSolMap_spec hb x₀ w)
  rw [dist_self, mul_zero] at h_stab
  exact dist_le_zero.mp h_stab

/-- Global Lipschitz continuity (hence uniform continuity) of `sdeSolMap hb x₀`. -/
theorem sdeSolMap_lipschitz {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ) :
    ∀ w₁ w₂ : C(Set.Icc (0 : ℝ) 1, ℝ),
      dist (sdeSolMap hb x₀ w₁) (sdeSolMap hb x₀ w₂) ≤
        2 * Real.exp (2 * (K : ℝ) + 1) * dist w₁ w₂ := fun w₁ w₂ =>
  sdeSol_stability hb x₀ (sdeSolMap_spec hb x₀ w₁) (sdeSolMap_spec hb x₀ w₂)

theorem sdeSolMap_continuous {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ) :
    Continuous (sdeSolMap hb x₀) := by
  rw [Metric.continuous_iff]
  intro w ε hε
  let C : ℝ := 2 * Real.exp (2 * (K : ℝ) + 1)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun w' hw' => ?_⟩
  calc dist (sdeSolMap hb x₀ w') (sdeSolMap hb x₀ w)
      ≤ C * dist w' w := sdeSolMap_lipschitz hb x₀ w' w
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hw' hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

lemma sdeSolMap_sdeResidual {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    (φ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    sdeSolMap hb x₀ (sdeResidual hb.continuous x₀ φ) = φ :=
  (sdeSolMap_unique hb x₀
    ((isAdditiveSdeSol_iff_sdeResidual hb.continuous x₀ _ φ).mpr rfl)).symm

lemma sdeResidual_sdeSolMap {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    sdeResidual hb.continuous x₀ (sdeSolMap hb x₀ w) = w :=
  (isAdditiveSdeSol_iff_sdeResidual hb.continuous x₀ w (sdeSolMap hb x₀ w)).mp
    (sdeSolMap_spec hb x₀ w)

/-! ### Section 3: Freidlin-Wentzell Rate Function and LDP via Contraction Principle -/

/-- The Freidlin-Wentzell action functional (rate function) for `x(t) = x₀ + ∫₀^t b(x(s)) ds + w(t)`:
`I(φ) = cameronMartinEnergy (φ - x₀ - ∫₀^· b(φ(s)) ds)`. -/
noncomputable def freidlinWentzellRate {b : ℝ → ℝ} (hb : Continuous b) (x₀ : ℝ)
    (φ : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ≥0∞ :=
  cameronMartinEnergy (sdeResidual hb x₀ φ)

lemma freidlinWentzellRate_sdeSolMap {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    freidlinWentzellRate hb.continuous x₀ (sdeSolMap hb x₀ w) = cameronMartinEnergy w := by
  simp only [freidlinWentzellRate, sdeResidual_sdeSolMap hb x₀ w]

/-- Sublevel sets of the Freidlin-Wentzell rate function are compact (good rate function),
by continuity of `sdeSolMap` and compactness of Cameron-Martin sublevel sets. -/
theorem freidlinWentzellRate_compact_sublevel {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x₀ : ℝ) (α : ℝ) :
    IsCompact {φ : C(Set.Icc (0 : ℝ) 1, ℝ) |
      freidlinWentzellRate hb.continuous x₀ φ ≤ ENNReal.ofReal α} := by
  have h_eq : {φ : C(Set.Icc (0 : ℝ) 1, ℝ) |
      freidlinWentzellRate hb.continuous x₀ φ ≤ ENNReal.ofReal α} =
      sdeSolMap hb x₀ '' {w : C(Set.Icc (0 : ℝ) 1, ℝ) |
        cameronMartinEnergy w ≤ ENNReal.ofReal α} := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_image, freidlinWentzellRate]
    constructor
    · intro hφ
      refine ⟨sdeResidual hb.continuous x₀ φ, hφ, sdeSolMap_sdeResidual hb x₀ φ⟩
    · rintro ⟨w, hw, rfl⟩
      simpa [sdeResidual_sdeSolMap hb x₀ w] using hw
  rw [h_eq]
  exact (cameronMartinEnergy_compact_sublevel α).image (sdeSolMap_continuous hb x₀)

/-- Sublevel sets of the Freidlin-Wentzell rate function are closed (lower semicontinuity). -/
theorem freidlinWentzellRate_lsc {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    (α : ℝ) :
    IsClosed {φ : C(Set.Icc (0 : ℝ) 1, ℝ) |
      freidlinWentzellRate hb.continuous x₀ φ ≤ ENNReal.ofReal α} :=
  (freidlinWentzellRate_compact_sublevel hb x₀ α).isClosed

/-- Freidlin-Wentzell theorem (LDP lower bound):
for a globally Lipschitz drift `b`, initial point `x₀`, Brownian motion `B`, any open set
`U ⊆ C([0, 1], ℝ)`, any `φ ∈ U` with finite action `I(φ) < ⊤`, and any `R > I(φ).toReal`,
eventually as `ε → 0⁺`, `ε * log P(Φ(√ε • B) ∈ U) ≥ -R`. -/
theorem freidlinWentzell_ldp_lower {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hB : IsBrownianMotion P B) {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    {U : Set C(Set.Icc (0 : ℝ) 1, ℝ)} (hU : IsOpen U)
    {φ : C(Set.Icc (0 : ℝ) 1, ℝ)} (hφ : φ ∈ U)
    (hφ_fin : freidlinWentzellRate hb.continuous x₀ φ < ⊤)
    {R : ℝ} (hR : (freidlinWentzellRate hb.continuous x₀ φ).toReal < R) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      -R ≤ ε * Real.log (P.real {ω | sdeSolMap hb x₀ (Real.sqrt ε • B ω) ∈ U}) := by
  let w : C(Set.Icc (0 : ℝ) 1, ℝ) := sdeResidual hb.continuous x₀ φ
  have hU' : IsOpen (sdeSolMap hb x₀ ⁻¹' U) := hU.preimage (sdeSolMap_continuous hb x₀)
  have hw' : w ∈ sdeSolMap hb x₀ ⁻¹' U := by
    simp only [Set.mem_preimage, w, sdeSolMap_sdeResidual hb x₀ φ]
    exact hφ
  exact schilder_ldp_lower hB hU' hw' hφ_fin hR

/-- Freidlin-Wentzell theorem (LDP upper bound):
for a globally Lipschitz drift `b`, initial point `x₀`, Brownian motion `B`, any closed set
`F ⊆ C([0, 1], ℝ)`, and any `α : ℝ` with `∀ φ ∈ F, ENNReal.ofReal α < I(φ)`,
eventually as `ε → 0⁺`, `P(Φ(√ε • B) ∈ F) ≤ exp (-α / ε)`. -/
theorem freidlinWentzell_ldp_upper {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hB : IsBrownianMotion P B) {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    {F : Set C(Set.Icc (0 : ℝ) 1, ℝ)} (hF : IsClosed F)
    {α : ℝ} (hα : ∀ φ ∈ F, ENNReal.ofReal α < freidlinWentzellRate hb.continuous x₀ φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      P.real {ω | sdeSolMap hb x₀ (Real.sqrt ε • B ω) ∈ F} ≤ Real.exp (-α / ε) := by
  have hF' : IsClosed (sdeSolMap hb x₀ ⁻¹' F) := hF.preimage (sdeSolMap_continuous hb x₀)
  have hα' : ∀ w ∈ sdeSolMap hb x₀ ⁻¹' F, ENNReal.ofReal α < cameronMartinEnergy w := by
    intro w hw
    rw [← freidlinWentzellRate_sdeSolMap hb x₀ w]
    exact hα (sdeSolMap hb x₀ w) hw
  exact schilder_ldp_upper hB hF' hα'

end FreidlinWentzell
