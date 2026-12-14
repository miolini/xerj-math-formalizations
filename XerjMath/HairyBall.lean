/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The Hairy Ball Theorem

We formalize the **Hairy Ball Theorem** (`hairy_ball`) for every odd dimension `n`
(i.e. even-dimensional sphere `S^{n-1} ⊆ ℝⁿ`): every continuous tangent vector field
on the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` has a zero.

We follow Milnor's elementary analytic proof for `C¹` tangent vector fields via
volume scaling of a spherical shell under `x ↦ x + t w(x)`, and deduce the general
continuous case by polynomial approximation (Stone-Weierstrass) and tangent projection.

## Main Results
- `HairyBall.hairy_ball_smooth`: Every `C¹` tangent vector field on `S^{n-1}` (`Odd n`) vanishes
  at some point.
- `HairyBall.hairy_ball`: Every continuous tangent vector field on `S^{n-1}` (`Odd n`) vanishes
  at some point.
-/

noncomputable section

namespace HairyBall

open Polynomial MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Topology Pointwise

/-! ### Part 1: Polynomial obstruction for odd-dimensional shell volume -/

private lemma odd_power_one_add_sq_ne_sq (n : ℕ) (hn : Odd n) (V : ℝ) (hV : V ≠ 0)
    (P : ℝ[X]) : P ^ 2 ≠ C (V ^ 2) * (1 + X ^ 2) ^ n := by
  intro h
  let φ : ℝ[X] →+* ℂ[X] := Polynomial.mapRingHom (algebraMap ℝ ℂ)
  have hC : φ (P ^ 2) = φ (C (V ^ 2) * (1 + X ^ 2) ^ n) := congrArg φ h
  let Q : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hQ_sq : Q ^ 2 = C ((V : ℂ) ^ 2) * (1 + X ^ 2) ^ n := by
    simpa [Q, φ, Complex.ofReal_pow] using hC
  have hV_c : (V : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hV)
  have h_fac : (1 + X ^ 2 : ℂ[X]) = (X - C Complex.I) * (X + C Complex.I) := by
    calc (1 + X ^ 2 : ℂ[X]) = X ^ 2 - C (Complex.I ^ 2) := by
          rw [Complex.I_sq, map_neg, map_one]; ring
      _ = X ^ 2 - (C Complex.I) ^ 2 := by rw [map_pow]
      _ = (X - C Complex.I) * (X + C Complex.I) := by ring
  have h_one_add_ne : (1 + X ^ 2 : ℂ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℂ[X] => p.eval 0) h0
    simp at this
  have h_rhs_ne : C ((V : ℂ) ^ 2) * (1 + X ^ 2) ^ n ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hV_c) (pow_ne_zero n h_one_add_ne)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hQ_sq
    exact h_rhs_ne hQ_sq.symm
  have h_lhs_mult : (Q ^ 2).rootMultiplicity Complex.I = 2 * Q.rootMultiplicity Complex.I := by
    rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hQ_ne hQ_ne)]
    ring
  have h_plus_pow_ne : (X + C Complex.I : ℂ[X]) ^ n ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have := congrArg (fun p : ℂ[X] => p.eval 0) h0
    simp [Complex.I_ne_zero] at this
  have h_plus_pow_mult : ((X + C Complex.I : ℂ[X]) ^ n).rootMultiplicity Complex.I = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp [Polynomial.IsRoot, Complex.I_ne_zero]
  have h_rhs_mult :
      (C ((V : ℂ) ^ 2) * (1 + X ^ 2) ^ n).rootMultiplicity Complex.I = n := by
    rw [h_fac, mul_pow, Polynomial.rootMultiplicity_C_mul hV_c,
      mul_comm ((X - C Complex.I) ^ n),
      Polynomial.rootMultiplicity_mul_X_sub_C_pow h_plus_pow_ne,
      h_plus_pow_mult, zero_add]
  have h_eq := congrArg (fun p : ℂ[X] => p.rootMultiplicity Complex.I) hQ_sq
  rw [h_lhs_mult, h_rhs_mult] at h_eq
  obtain ⟨k, hk⟩ := hn
  omega

/-! ### Part 2: Connectedness of open spherical shells -/

private lemma isConnected_shell {n : ℕ} (hn : 1 < n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsConnected {x : EuclideanSpace ℝ (Fin n) | a < ‖x‖ ∧ ‖x‖ < b} := by
  let E := EuclideanSpace ℝ (Fin n)
  let U : Set E := {x | a < ‖x‖ ∧ ‖x‖ < b}
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  let i0 : Fin n := ⟨0, hn0⟩
  let e0 : E := EuclideanSpace.basisFun (Fin n) ℝ i0
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i0
  have h_ne : U.Nonempty := by
    refine ⟨((a + b) / 2) • e0, ?_⟩
    show a < ‖((a + b) / 2) • e0‖ ∧ ‖((a + b) / 2) • e0‖ < b
    rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have h_path : IsPathConnected U := by
    refine ⟨h_ne.some, h_ne.some_mem, fun y hy => ?_⟩
    set x := h_ne.some
    have hx : x ∈ U := h_ne.some_mem
    have hx_pos : 0 < ‖x‖ := lt_trans ha hx.1
    have hy_pos : 0 < ‖y‖ := lt_trans ha hy.1
    let x' : E := (‖y‖ / ‖x‖) • x
    have hx'_norm : ‖x'‖ = ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hy_pos.le hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne']
    let γ₁ : Path x x' :=
      { toFun := fun t => ((1 - (t : ℝ)) + (t : ℝ) * (‖y‖ / ‖x‖)) • x
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp [x'] }
    have hγ₁ : ∀ t : unitInterval, γ₁ t ∈ U := by
      intro t
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have h_coeff : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * (‖y‖ / ‖x‖) :=
        add_nonneg (sub_nonneg.mpr ht1) (mul_nonneg ht0 (div_nonneg hy_pos.le hx_pos.le))
      have h_norm : ‖γ₁ t‖ = (1 - (t : ℝ)) * ‖x‖ + (t : ℝ) * ‖y‖ := by
        simp only [γ₁, Path.coe_mk_mk, norm_smul, Real.norm_of_nonneg h_coeff]
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hx_pos.ne']
      rw [Set.mem_ofPred_eq, h_norm]
      by_cases ht : (t : ℝ) = 0
      · simp [ht, hx.1, hx.2]
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
        constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2, ht_pos, ht1]
    have h_rank : 1 < Module.rank ℝ E := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hn
    have h_sph : IsPathConnected (Metric.sphere (0 : E) ‖y‖) :=
      isPathConnected_sphere h_rank 0 hy_pos.le
    have hx'_sph : x' ∈ Metric.sphere (0 : E) ‖y‖ := by
      simp [hx'_norm]
    have hy_sph : y ∈ Metric.sphere (0 : E) ‖y‖ := by
      simp
    obtain ⟨γ₂, hγ₂⟩ := h_sph.joinedIn x' hx'_sph y hy_sph
    refine ⟨γ₁.trans γ₂, fun t => ?_⟩
    simp only [Path.trans_apply]
    split_ifs with h
    · exact hγ₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith [h]⟩⟩
    · have hmem := hγ₂ ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.1, t.2.2]⟩
      rw [mem_sphere_zero_iff_norm] at hmem
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact h_path.isConnected

/-! ### Part 3: Smooth Hairy Ball Theorem via Milnor's volume argument -/

private lemma isOpen_shell {E : Type*} [NormedAddCommGroup E] (a b : ℝ) :
    IsOpen {x : E | a < ‖x‖ ∧ ‖x‖ < b} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma isCompact_closed_shell {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (a b : ℝ) : IsCompact {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E) b)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun _ hx => by simp [hx.2])

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} {K : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_coeff_prod {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f g : ι → α → ℝ} {K : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) K) (hg : ∀ i ∈ s, ContinuousOn (g i) K) (k : ℕ) :
    ContinuousOn (fun x => (∏ i ∈ s, (C (f i x) + C (g i x) * X)).coeff k) K := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    exact continuousOn_const
  | @insert a s ha ih =>
    have hf_a : ContinuousOn (f a) K := hf a (Finset.mem_insert_self a s)
    have hg_a : ContinuousOn (g a) K := hg a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, ContinuousOn (f i) K := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg_s : ∀ i ∈ s, ContinuousOn (g i) K := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h_eq : (fun x => (∏ i ∈ insert a s, (C (f i x) + C (g i x) * X)).coeff k) =
        fun x => ∑ ab ∈ Finset.antidiagonal k,
          (C (f a x) + C (g a x) * X).coeff ab.1 *
            (∏ i ∈ s, (C (f i x) + C (g i x) * X)).coeff ab.2 := by
      ext x
      rw [Finset.prod_insert ha, coeff_mul]
    rw [h_eq]
    refine continuousOn_sum fun ab _ => ContinuousOn.mul ?_ (ih hf_s hg_s ab.2)
    have h_lin : (fun x => (C (f a x) + C (g a x) * X).coeff ab.1) =
        if ab.1 = 0 then f a else if ab.1 = 1 then g a else fun _ => 0 := by
      ext x
      rcases ab.1 with _ | _ | m
      · simp
      · simp
      · simp
    rw [h_lin]
    split_ifs
    · exact hf_a
    · exact hg_a
    · exact continuousOn_const

private def continuousLinearEquivOfInjective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : E →L[ℝ] E)
    (hL : Function.Injective L) : { e : E ≃L[ℝ] E // (e : E →L[ℝ] E) = L } :=
  let hbij : Function.Bijective L :=
    ⟨hL, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hL⟩
  let e : E ≃L[ℝ] E :=
    { toLinearEquiv := LinearEquiv.ofBijective L.toLinearMap hbij
      continuous_toFun := L.continuous
      continuous_invFun := LinearMap.continuous_of_finiteDimensional
        (LinearEquiv.ofBijective L.toLinearMap hbij).symm.toLinearMap }
  ⟨e, rfl⟩

private lemma shell_image_eq {n : ℕ} (hn_gt1 : 1 < n)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hw_prop : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | (1 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 3},
      inner ℝ x (w x) = 0 ∧ ‖w x‖ = ‖x‖)
    (hw_diffAt : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | (1 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 3},
      ContDiffAt ℝ 1 w x)
    {M0 : ℝ} (_hM0_pos : 0 < M0)
    (hM0_bound : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 2},
      ‖fderiv ℝ w x‖ ≤ M0)
    {t : ℝ} (ht_8 : |t| < 1 / 8) (ht_M : |t| * M0 < 1 / 2) :
    InjOn (fun x => x + t • w x) {x | (1 : ℝ) < ‖x‖ ∧ ‖x‖ < 2} ∧
    (fun x => x + t • w x) '' {x | (1 : ℝ) < ‖x‖ ∧ ‖x‖ < 2} =
      {y | Real.sqrt (1 + t ^ 2) < ‖y‖ ∧ ‖y‖ < 2 * Real.sqrt (1 + t ^ 2)} := by
  let E := EuclideanSpace ℝ (Fin n)
  let S_open : Set E := {x | (1 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 3}
  let K' : Set E := {x | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 2}
  let A : Set E := {x | (1 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let U : Set E := {x | (1 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}
  have hU_open : IsOpen U := isOpen_shell 1 2
  have hA_compact : IsCompact A := isCompact_closed_shell 1 2
  have hK'_sub_S : K' ⊆ S_open := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hA_sub_K' : A ⊆ K' := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  let ft : E → E := fun x => x + t • w x
  have hft_norm : ∀ x ∈ S_open, ‖ft x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    intro x hx
    obtain ⟨h_orth, h_wnorm⟩ := hw_prop x hx
    have h_sq : ‖ft x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      calc ‖x + t • w x‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (t • w x) + ‖t • w x‖ ^ 2 := by
            rw [norm_add_sq_real]
        _ = ‖x‖ ^ 2 + 2 * (t * inner ℝ x (w x)) + (|t| * ‖w x‖) ^ 2 := by
            rw [inner_smul_right, norm_smul, Real.norm_eq_abs]
        _ = (1 + t ^ 2) * ‖x‖ ^ 2 := by
            rw [h_orth, h_wnorm, mul_zero, mul_zero, add_zero, mul_pow, sq_abs]; ring
        _ = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h_rhs_nn : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by positivity
    nlinarith [norm_nonneg (ft x), h_rhs_nn, h_sq]
  have h_inj : InjOn ft U := by
    intro x hx y hy hxy
    by_contra hne
    by_cases h_far : 1 / 2 ≤ ‖x - y‖
    · have hwx : ‖w x‖ ≤ 2 := by
        rw [(hw_prop x (hK'_sub_S (hA_sub_K' (hU_sub_A hx)))).2]; exact hx.2.le
      have hwy : ‖w y‖ ≤ 2 := by
        rw [(hw_prop y (hK'_sub_S (hA_sub_K' (hU_sub_A hy)))).2]; exact hy.2.le
      have h_diff : ‖ft x - ft y‖ ≥ ‖x - y‖ - |t| * ‖w x - w y‖ := by
        have h_eq : ft x - ft y = (x - y) + t • (w x - w y) := by
          simp [ft, smul_sub]; abel
        calc ‖ft x - ft y‖ = ‖(x - y) + t • (w x - w y)‖ := by rw [h_eq]
          _ ≥ ‖x - y‖ - ‖t • (w x - w y)‖ := norm_sub_le_norm_add _ _
          _ = ‖x - y‖ - |t| * ‖w x - w y‖ := by rw [norm_smul, Real.norm_eq_abs]
      have h_wdiff : ‖w x - w y‖ ≤ 4 := le_trans (norm_sub_le _ _) (by linarith)
      have h_pos : 0 < ‖ft x - ft y‖ := by
        have : |t| * ‖w x - w y‖ ≤ |t| * 4 := mul_le_mul_of_nonneg_left h_wdiff (abs_nonneg t)
        linarith
      rw [hxy, sub_self, norm_zero] at h_pos
      exact lt_irrefl 0 h_pos
    · push Not at h_far
      have h_ball_sub : closedBall x (1 / 2) ⊆ K' := by
        intro z hz
        rw [mem_closedBall, dist_eq_norm] at hz
        constructor
        · have h1 : ‖x‖ - ‖z - x‖ ≤ ‖z‖ := by
            rw [sub_le_iff_le_add]
            calc ‖x‖ = ‖z + (x - z)‖ := by abel_nf
              _ ≤ ‖z‖ + ‖x - z‖ := norm_add_le _ _
              _ = ‖z‖ + ‖z - x‖ := by rw [norm_sub_rev]
          linarith [hx.1, hz]
        · calc ‖z‖ = ‖x + (z - x)‖ := by abel_nf
            _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
            _ ≤ 2 + 1 / 2 := add_le_add hx.2.le hz
            _ = 5 / 2 := by norm_num
      have h_lip : ‖w x - w y‖ ≤ M0 * ‖x - y‖ := by
        have h_mvt := (convex_closedBall x (1 / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z hz => (hw_diffAt z (hK'_sub_S (h_ball_sub hz))).differentiableAt one_ne_zero |>.hasFDerivAt.hasFDerivWithinAt)
          (fun z hz => hM0_bound z (h_ball_sub hz))
          (mem_closedBall_self (by norm_num))
          (by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h_far.le)
        simpa [norm_sub_rev] using h_mvt
      have h_diff : ‖ft x - ft y‖ ≥ (1 - |t| * M0) * ‖x - y‖ := by
        have h_eq : ft x - ft y = (x - y) + t • (w x - w y) := by
          simp [ft, smul_sub]; abel
        calc ‖ft x - ft y‖ = ‖(x - y) + t • (w x - w y)‖ := by rw [h_eq]
          _ ≥ ‖x - y‖ - ‖t • (w x - w y)‖ := norm_sub_le_norm_add _ _
          _ = ‖x - y‖ - |t| * ‖w x - w y‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≥ ‖x - y‖ - |t| * (M0 * ‖x - y‖) :=
              sub_le_sub_left (mul_le_mul_of_nonneg_left h_lip (abs_nonneg t)) _
          _ = (1 - |t| * M0) * ‖x - y‖ := by ring
      have h_pos : 0 < ‖ft x - ft y‖ :=
        lt_of_lt_of_le (mul_pos (by linarith only [ht_M]) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) h_diff
      rw [hxy, sub_self, norm_zero] at h_pos
      exact lt_irrefl 0 h_pos
  let r_t : ℝ := Real.sqrt (1 + t ^ 2)
  have hr_pos : 0 < r_t := Real.sqrt_pos.mpr (by positivity)
  let U_t : Set E := {y : E | r_t < ‖y‖ ∧ ‖y‖ < 2 * r_t}
  have h_sub : ft '' U ⊆ U_t := by
    rintro y ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, hft_norm x (hK'_sub_S (hA_sub_K' (hU_sub_A hx)))]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have h_open_img : IsOpen (ft '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have h_strict : HasStrictFDerivAt ft (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x) x := by
      have h_cd : ContDiffAt ℝ 1 ft x :=
        contDiffAt_id.add ((hw_diffAt x (hK'_sub_S (hA_sub_K' (hU_sub_A hx)))).const_smul t)
      have h_s := (ContDiffAt.hasStrictFDerivAt_fderiv h_cd one_ne_zero)
      have h_fderiv : fderiv ℝ ft x = ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x := by
        have h1 : HasFDerivAt ft (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x) x :=
          (hasFDerivAt_id x).add
            (((hw_diffAt x (hK'_sub_S (hA_sub_K' (hU_sub_A hx)))).differentiableAt one_ne_zero).hasFDerivAt.const_smul t)
        exact h1.fderiv
      rwa [h_fderiv] at h_s
    let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x
    have hL_inj : Function.Injective L := by
      intro v₁ v₂ hv
      rw [← sub_eq_zero]
      rw [← sub_eq_zero, ← map_sub] at hv
      by_contra hne
      have h_norm : ‖L (v₁ - v₂)‖ ≥ (1 - |t| * M0) * ‖v₁ - v₂‖ := by
        have h1 : ‖(t • fderiv ℝ w x) (v₁ - v₂)‖ ≤ |t| * M0 * ‖v₁ - v₂‖ := by
          calc ‖t • fderiv ℝ w x (v₁ - v₂)‖ = |t| * ‖fderiv ℝ w x (v₁ - v₂)‖ := by
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ |t| * (‖fderiv ℝ w x‖ * ‖v₁ - v₂‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg t)
            _ ≤ |t| * (M0 * ‖v₁ - v₂‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hM0_bound x (hA_sub_K' (hU_sub_A hx))) (norm_nonneg _))
                  (abs_nonneg t)
            _ = |t| * M0 * ‖v₁ - v₂‖ := by ring
        calc ‖L (v₁ - v₂)‖ = ‖(v₁ - v₂) + (t • fderiv ℝ w x) (v₁ - v₂)‖ := rfl
          _ ≥ ‖v₁ - v₂‖ - ‖(t • fderiv ℝ w x) (v₁ - v₂)‖ := norm_sub_le_norm_add _ _
          _ ≥ ‖v₁ - v₂‖ - |t| * M0 * ‖v₁ - v₂‖ := sub_le_sub_left h1 _
          _ = (1 - |t| * M0) * ‖v₁ - v₂‖ := by ring
      have h_pos : 0 < ‖L (v₁ - v₂)‖ :=
        lt_of_lt_of_le (mul_pos (by linarith only [ht_M]) (norm_pos_iff.mpr hne)) h_norm
      rw [hv, norm_zero] at h_pos
      exact lt_irrefl 0 h_pos
    obtain ⟨e, he_coe⟩ := continuousLinearEquivOfInjective L hL_inj
    have h_strict' : HasStrictFDerivAt ft (e : E →L[ℝ] E) x := by
      rw [he_coe]; exact h_strict
    have h_map := h_strict'.map_nhds_eq_of_equiv
    rw [← h_map]
    exact Filter.image_mem_map (hU_open.mem_nhds hx)
  have h_conn_Ut : IsConnected U_t := isConnected_shell hn_gt1 hr_pos (lt_two_mul_self hr_pos)
  have h_img_ne : (U_t ∩ (ft '' U)).Nonempty := by
    obtain ⟨x0, hx0⟩ := (isConnected_shell hn_gt1 zero_lt_one one_lt_two).nonempty
    exact ⟨ft x0, h_sub ⟨x0, hx0, rfl⟩, ⟨x0, hx0, rfl⟩⟩
  have h_eq_AU : (ft '' A) ∩ U_t = ft '' U := by
    ext y
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hyU⟩
      refine ⟨x, ?_, rfl⟩
      have hnorm := hft_norm x (hK'_sub_S (hA_sub_K' hxA))
      rw [Set.mem_ofPred_eq, hnorm] at hyU
      exact ⟨lt_of_mul_lt_mul_left (by linarith only [hyU.1] : r_t * 1 < r_t * ‖x‖) hr_pos.le,
        lt_of_mul_lt_mul_left (by linarith only [hyU.2] : r_t * ‖x‖ < r_t * 2) hr_pos.le⟩
    · rintro ⟨x, hxU, rfl⟩
      exact ⟨⟨x, hU_sub_A hxU, rfl⟩, h_sub ⟨x, hxU, rfl⟩⟩
  have h_ftA_closed : IsClosed (ft '' A) :=
    (hA_compact.image_of_continuousOn (fun x hx =>
      (contDiffAt_id.add ((hw_diffAt x (hK'_sub_S (hA_sub_K' hx))).const_smul t)).continuousAt.continuousWithinAt)).isClosed
  have h_cover : U_t ⊆ (ft '' U) ∪ (ft '' A)ᶜ := by
    intro y hy
    by_cases hy_img : y ∈ ft '' U
    · exact Or.inl hy_img
    · refine Or.inr fun hyA => hy_img ?_
      rw [← h_eq_AU]
      exact ⟨hyA, hy⟩
  have h_disj : Disjoint (ft '' U) (ft '' A)ᶜ :=
    Set.disjoint_compl_right_iff_subset.mpr (image_mono hU_sub_A)
  have h_sup : U_t ⊆ ft '' U :=
    h_conn_Ut.isPreconnected.subset_left_of_subset_union h_open_img h_ftA_closed.isOpen_compl
      h_disj h_cover h_img_ne
  exact ⟨h_inj, Subset.antisymm h_sub h_sup⟩

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Hairy Ball Theorem (`C¹` version)**: Every `C¹` tangent vector field on the unit sphere
`S^{n-1} ⊆ ℝⁿ` vanishes at some point whenever `n` is odd. -/
public theorem hairy_ball_smooth {n : ℕ} (hn : Odd n)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_diff : ContDiff ℝ 1 v)
    (hv_tan : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, inner ℝ x (v x) = 0) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v x = 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    let e0 : Euc 1 := EuclideanSpace.basisFun (Fin 1) ℝ 0
    have he0 : e0 ∈ Metric.sphere (0 : Euc 1) 1 :=
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0)
    refine ⟨e0, he0, ?_⟩
    have h_tan := hv_tan e0 he0
    ext i
    fin_cases i
    simpa [e0, EuclideanSpace.basisFun_apply, PiLp.inner_apply] using h_tan
  have hn_pos : 0 < n := hn.pos
  have hn_gt1 : 1 < n := lt_of_le_of_ne hn_pos (Ne.symm hn1)
  by_contra h_no_zero
  push Not at h_no_zero
  let S_open : Set (Euc n) := {x | (1 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 3}
  let K' : Set (Euc n) := {x | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 2}
  let A : Set (Euc n) := {x | (1 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let U : Set (Euc n) := {x | (1 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}
  have hS_open : IsOpen S_open := isOpen_shell (1 / 4) 3
  have hU_open : IsOpen U := isOpen_shell 1 2
  have hK'_compact : IsCompact K' := isCompact_closed_shell (1 / 2) (5 / 2)
  have hA_compact : IsCompact A := isCompact_closed_shell 1 2
  have hK'_sub_S : K' ⊆ S_open := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hA_sub_K' : A ⊆ K' := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  let u : Euc n → Euc n := fun x => ‖v x‖⁻¹ • v x
  let w : Euc n → Euc n := fun x => ‖x‖ • u (‖x‖⁻¹ • x)
  have hw_prop : ∀ x ∈ S_open, inner ℝ x (w x) = 0 ∧ ‖w x‖ = ‖x‖ := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := by linarith [hx.1]
    let y : Euc n := ‖x‖⁻¹ • x
    have hy_sph : y ∈ Metric.sphere (0 : Euc n) 1 := by
      simp [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    have hvy_ne : v y ≠ 0 := h_no_zero y hy_sph
    have hvy_pos : 0 < ‖v y‖ := norm_pos_iff.mpr hvy_ne
    have huy_norm : ‖u y‖ = 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvy_pos.le),
        inv_mul_cancel₀ hvy_pos.ne']
    have huy_tan : inner ℝ y (u y) = 0 := by
      simp [u, inner_smul_right, hv_tan y hy_sph]
    constructor
    · simp only [w, inner_smul_right]
      have : inner ℝ x (u y) = ‖x‖ * inner ℝ y (u y) := by
        have hy_in : inner ℝ y (u y) = ‖x‖⁻¹ * inner ℝ x (u y) := by
          simp [y, real_inner_smul_left]
        rw [hy_in, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
      rw [this, huy_tan, mul_zero, mul_zero]
    · simp only [w, norm_smul, Real.norm_of_nonneg hx_pos.le]
      change ‖x‖ * ‖u y‖ = ‖x‖
      rw [huy_norm, mul_one]
  have hw_contDiff : ContDiffOn ℝ 1 w S_open := by
    have hnorm : ContDiffOn ℝ 1 (fun x : Euc n => ‖x‖) S_open := fun x hx =>
      (contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith [hx.1]))).contDiffWithinAt
    have hinv_norm : ContDiffOn ℝ 1 (fun x : Euc n => ‖x‖⁻¹) S_open :=
      hnorm.inv (fun x hx => by linarith [hx.1])
    have hray : ContDiffOn ℝ 1 (fun x : Euc n => ‖x‖⁻¹ • x) S_open :=
      hinv_norm.smul contDiff_id.contDiffOn
    have hv_ray : ContDiffOn ℝ 1 (fun x : Euc n => v (‖x‖⁻¹ • x)) S_open :=
      hv_diff.contDiffOn.comp hray (fun _ _ => mem_univ _)
    have hv_ray_ne : ∀ x ∈ S_open, v (‖x‖⁻¹ • x) ≠ 0 := by
      intro x hx
      have hx_pos : 0 < ‖x‖ := by linarith [hx.1]
      apply h_no_zero
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    have hu_ray : ContDiffOn ℝ 1 (fun x : Euc n => u (‖x‖⁻¹ • x)) S_open :=
      ((hv_ray.norm ℝ hv_ray_ne).inv (fun x hx => norm_ne_zero_iff.mpr (hv_ray_ne x hx))).smul
        hv_ray
    exact hnorm.smul hu_ray
  have hw_diffAt : ∀ x ∈ S_open, ContDiffAt ℝ 1 w x := fun x hx =>
    hw_contDiff.contDiffAt (hS_open.mem_nhds hx)
  have hfderiv_cont : ContinuousOn (fderiv ℝ w) K' := fun x hx =>
    ((hw_diffAt x (hK'_sub_S hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hK'_ne : K'.Nonempty := by
    have h_e0 : ‖EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn_pos⟩‖ = 1 :=
      (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn_pos⟩
    refine ⟨EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn_pos⟩, ?_⟩
    rw [Set.mem_ofPred_eq, h_e0]
    constructor <;> norm_num
  obtain ⟨x_max, _, hx_max⟩ := hK'_compact.exists_isMaxOn hK'_ne hfderiv_cont.norm
  let M0 : ℝ := max (‖fderiv ℝ w x_max‖) 1
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM0_bound : ∀ x ∈ K', ‖fderiv ℝ w x‖ ≤ M0 := fun x hx =>
    le_trans (hx_max hx) (le_max_left _ _)
  let f : ℝ → Euc n → Euc n := fun t x => x + t • w x
  have hf_norm : ∀ t : ℝ, ∀ x ∈ S_open, ‖f t x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    intro t x hx
    obtain ⟨h_orth, h_wnorm⟩ := hw_prop x hx
    have h_sq : ‖f t x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      calc ‖x + t • w x‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (t • w x) + ‖t • w x‖ ^ 2 := by
            rw [norm_add_sq_real]
        _ = ‖x‖ ^ 2 + 2 * (t * inner ℝ x (w x)) + (|t| * ‖w x‖) ^ 2 := by
            rw [inner_smul_right, norm_smul, Real.norm_eq_abs]
        _ = (1 + t ^ 2) * ‖x‖ ^ 2 := by
            rw [h_orth, h_wnorm, mul_zero, mul_zero, add_zero, mul_pow, sq_abs]; ring
        _ = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h_rhs_nn : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by positivity
    nlinarith [norm_nonneg (f t x), h_rhs_nn, h_sq]
  -- Polynomial representation of det(I + t • Df_w(x)) and uniform positivity near t = 0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M : Euc n → Matrix (Fin n) (Fin n) ℝ := fun x => LinearMap.toMatrix b b (fderiv ℝ w x).toLinearMap
  let Px : Euc n → ℝ[X] := fun x =>
    ∑ σ : Equiv.Perm (Fin n),
      C (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n,
        (C ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) + C (M x (σ i) i) * X)
  have hPx_eval : ∀ t : ℝ, ∀ x : Euc n,
      (Px x).eval t = (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ w x).det := by
    intro t x
    have h_mat : (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ w x).det =
        (1 + t • M x).det := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
      congr 1
      ext i j
      simp [M, map_add, map_smul]
    rw [h_mat, Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    let ev : ℝ[X] →+* ℝ := Polynomial.evalRingHom t
    change ev (Px x) = _
    simp only [Px, map_sum, map_mul, map_prod, map_add, ev, Polynomial.coe_evalRingHom,
      eval_C, eval_X]
    simp_rw [mul_comm _ t]
  have hPx_deg : ∀ x, (Px x).natDegree ≤ n := by
    intro x
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine le_trans natDegree_mul_le ?_
    rw [natDegree_C, zero_add]
    have h_term : ∀ i : Fin n,
        (C ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) + C (M x (σ i) i) * X).natDegree ≤ 1 := by
      intro i
      refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans natDegree_mul_le (by simp)
    refine le_trans (natDegree_prod_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun i _ => h_term i) ?_
    simp
  have hM_cont : ContinuousOn M A := by
    have hfderiv_A : ContinuousOn (fderiv ℝ w) A := hfderiv_cont.mono hA_sub_K'
    have h_toLin : Continuous (fun L : Euc n →L[ℝ] Euc n => LinearMap.toMatrix b b L.toLinearMap) := by
      apply continuous_pi; intro i; apply continuous_pi; intro j
      change Continuous (fun L : Euc n →L[ℝ] Euc n => (LinearMap.toMatrix b b L.toLinearMap) i j)
      simp_rw [LinearMap.toMatrix_apply]
      exact (b.coord i).continuous_of_finiteDimensional.comp ((ContinuousLinearMap.apply ℝ (Euc n) (b j)).continuous)
    exact h_toLin.comp_continuousOn hfderiv_A
  have hc_cont : ∀ k : ℕ, ContinuousOn (fun x => (Px x).coeff k) A := by
    intro k
    have h_eq : (fun x => (Px x).coeff k) = fun x =>
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          (∏ i : Fin n, (C ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) + C (M x (σ i) i) * X)).coeff k := by
      ext x
      simp [Px]
    rw [h_eq]
    refine continuousOn_sum fun σ _ => ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_coeff_prod (fun i _ => continuousOn_const) (fun i _ => ?_) k
    exact (continuous_apply i).comp_continuousOn ((continuous_apply (σ i)).comp_continuousOn hM_cont)
  have h_pos_det : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ t ∈ Ioo (-ε₁) ε₁, ∀ x ∈ A,
      0 < (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ w x).det := by
    have hA_ne : A.Nonempty := by
      have h_e0 : ‖EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn_pos⟩‖ = 1 :=
        (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn_pos⟩
      refine ⟨EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn_pos⟩, ?_⟩
      rw [Set.mem_ofPred_eq, h_e0]
      constructor <;> norm_num
    have h_coeff_bd : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ x ∈ A, |(Px x).coeff k| ≤ Ck := by
      intro k
      obtain ⟨xk, _, hxk⟩ := hA_compact.exists_isMaxOn hA_ne (hc_cont k).abs
      exact ⟨|(Px xk).coeff k|, abs_nonneg _, fun x hx => hxk hx⟩
    choose Ck hCk_nn hCk_bd using h_coeff_bd
    let S_bd : ℝ := ∑ k ∈ Finset.Ico 1 (n + 1), Ck k
    have hS_nn : 0 ≤ S_bd := Finset.sum_nonneg fun k _ => hCk_nn k
    let ε₁ : ℝ := min 1 (1 / (2 * (S_bd + 1)))
    have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (by positivity)
    refine ⟨ε₁, hε₁_pos, fun t ht x hx => ?_⟩
    have ht_abs : |t| < ε₁ := abs_lt.mpr ht
    have ht_lt1 : |t| < 1 := lt_of_lt_of_le ht_abs (min_le_left _ _)
    have ht_bd : |t| * S_bd < 1 / 2 := by
      have h1 : |t| < 1 / (2 * (S_bd + 1)) := lt_of_lt_of_le ht_abs (min_le_right _ _)
      calc |t| * S_bd ≤ |t| * (S_bd + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        _ < (1 / (2 * (S_bd + 1))) * (S_bd + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 1 / 2 := by field_simp
    have hc0 : (Px x).coeff 0 = 1 := by
      have h0 := hPx_eval 0 x
      rw [Polynomial.coeff_zero_eq_eval_zero, h0]
      simp [ContinuousLinearMap.det]
    have h_sum : (Px x).eval t - 1 = ∑ k ∈ Finset.Ico 1 (n + 1), (Px x).coeff k * t ^ k := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hPx_deg x)),
        Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), hc0, pow_zero, mul_one]
      ring
    rw [← hPx_eval t x]
    have h_err : |(Px x).eval t - 1| ≤ |t| * S_bd := by
      rw [h_sum]
      calc |∑ k ∈ Finset.Ico 1 (n + 1), (Px x).coeff k * t ^ k|
          ≤ ∑ k ∈ Finset.Ico 1 (n + 1), |(Px x).coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.Ico 1 (n + 1), |(Px x).coeff k| * |t| ^ k := by
            simp only [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.Ico 1 (n + 1), Ck k * |t| := by
            refine Finset.sum_le_sum fun k hk => mul_le_mul (hCk_bd k x hx) ?_ (by positivity) (hCk_nn k)
            have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            exact pow_le_of_le_one (abs_nonneg t) ht_lt1.le (Nat.ne_of_gt hk1)
        _ = |t| * S_bd := by rw [← Finset.sum_mul, mul_comm]
    linarith [abs_sub_lt_iff.mp (lt_of_le_of_lt h_err ht_bd)]
  obtain ⟨ε₁, hε₁_pos, hε₁_det⟩ := h_pos_det
  let ε : ℝ := min ε₁ (min (1 / 8) (1 / (2 * M0)))
  have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min (by norm_num) (by positivity))
  -- For every t ∈ (-ε, ε): f t is injective on U, f t '' U = √(1+t^2) • U
  have hf_img : ∀ t ∈ Ioo (-ε) ε,
      InjOn (f t) U ∧
      f t '' U = {y : Euc n | Real.sqrt (1 + t ^ 2) < ‖y‖ ∧ ‖y‖ < 2 * Real.sqrt (1 + t ^ 2)} := by
    intro t ht
    have ht_abs : |t| < ε := abs_lt.mpr ht
    have ht_8 : |t| < 1 / 8 := lt_of_lt_of_le ht_abs (le_trans (min_le_right _ _) (min_le_left _ _))
    have ht_M : |t| * M0 < 1 / 2 := by
      have h1 : |t| < 1 / (2 * M0) :=
        lt_of_lt_of_le ht_abs (le_trans (min_le_right _ _) (min_le_right _ _))
      calc |t| * M0 < (1 / (2 * M0)) * M0 := mul_lt_mul_of_pos_right h1 hM0_pos
        _ = 1 / 2 := by field_simp
    exact shell_image_eq hn_gt1 w hw_prop hw_diffAt hM0_pos hM0_bound ht_8 ht_M
  let V : ℝ := volume.real U
  have hU_ne : U.Nonempty := (isConnected_shell hn_gt1 zero_lt_one one_lt_two).nonempty
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hU_lt_top : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ hx => mem_closedBall_zero_iff.mpr hx.2.le))
      measure_closedBall_lt_top
  have hV_pos : 0 < V := ENNReal.toReal_pos hU_pos.ne' hU_lt_top.ne
  let P : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (∫ x in U, (Px x).coeff k ∂volume) * X ^ k
  have h_poly_eq : ∀ t ∈ Ioo (-ε) ε, P.eval t = Real.sqrt (1 + t ^ 2) ^ n * V := by
    intro t ht
    have ht1 : t ∈ Ioo (-ε₁) ε₁ := ⟨by linarith [ht.1, min_le_left ε₁ (min (1 / 8) (1 / (2 * M0)))],
      by linarith [ht.2, min_le_left ε₁ (min (1 / 8) (1 / (2 * M0)))]⟩
    obtain ⟨h_inj, h_img⟩ := hf_img t ht
    let r_t : ℝ := Real.sqrt (1 + t ^ 2)
    have hr_pos : 0 < r_t := Real.sqrt_pos.mpr (by positivity)
    have h_smul_eq : f t '' U = r_t • U := by
      rw [h_img]
      ext y
      simp only [Set.mem_smul_set, Set.mem_ofPred_eq, U]
      constructor
      · intro hy
        refine ⟨r_t⁻¹ • y, ⟨?_, ?_⟩, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
          exact (lt_inv_mul_iff₀ hr_pos).mpr (by linarith [hy.1])
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
          exact (inv_mul_lt_iff₀ hr_pos).mpr (by linarith [hy.2])
        · rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      · rintro ⟨x, hx, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    have h_vol_lhs : volume.real (f t '' U) = r_t ^ n * V := by
      rw [h_smul_eq, measureReal_def, Measure.addHaar_smul volume r_t U,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr_pos n)]
      rfl
    have h_fderiv : ∀ x ∈ U, HasFDerivWithinAt (f t)
        (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ w x) U x := by
      intro x hx
      exact ((hasFDerivAt_id x).add
        (((hw_diffAt x (hK'_sub_S (hA_sub_K' (hU_sub_A hx)))).differentiableAt one_ne_zero).hasFDerivAt.const_smul t)).hasFDerivWithinAt
    have h_vol_rhs : volume.real (f t '' U) = ∫ x in U, (Px x).eval t ∂volume := by
      have h_int := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
        hU_open.measurableSet h_fderiv h_inj (fun _ => (1 : ℝ))
      simp only [smul_eq_mul, mul_one, setIntegral_const] at h_int
      rw [h_int]
      refine setIntegral_congr_fun hU_open.measurableSet fun x hx => ?_
      have h_det_pos : 0 < (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ w x).det :=
        hε₁_det t ht1 x (hU_sub_A hx)
      rw [abs_of_pos h_det_pos, hPx_eval t x]
    have h_int_poly : ∫ x in U, (Px x).eval t ∂volume = P.eval t := by
      have h_sum_eval : ∀ x ∈ U, (Px x).eval t =
          ∑ k ∈ Finset.range (n + 1), (Px x).coeff k * t ^ k := by
        intro x _
        exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hPx_deg x)) t
      have h_congr : ∫ x in U, (Px x).eval t ∂volume =
          ∫ x in U, (∑ k ∈ Finset.range (n + 1), (Px x).coeff k * t ^ k) ∂volume :=
        setIntegral_congr_fun hU_open.measurableSet h_sum_eval
      have h_sum_int : ∀ s : Finset ℕ,
          (∀ k ∈ s, IntegrableOn (fun x => (Px x).coeff k * t ^ k) U volume) →
          (∫ x in U, (∑ k ∈ s, (Px x).coeff k * t ^ k) ∂volume =
            ∑ k ∈ s, ∫ x in U, (Px x).coeff k * t ^ k ∂volume) ∧
          IntegrableOn (fun x => ∑ k ∈ s, (Px x).coeff k * t ^ k) U volume := by
        intro s hs
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, integral_zero, integrableOn_zero, and_self]
        | @insert a s ha ih =>
          have ha_int := hs a (Finset.mem_insert_self a s)
          obtain ⟨ih_eq, ih_int⟩ := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
          have h_fun_eq : (fun x => ∑ k ∈ insert a s, (Px x).coeff k * t ^ k) =
              (fun x => (Px x).coeff a * t ^ a + ∑ k ∈ s, (Px x).coeff k * t ^ k) := by
            ext x; exact Finset.sum_insert ha
          refine ⟨?_, ?_⟩
          · rw [h_fun_eq, integral_add ha_int ih_int, ih_eq, Finset.sum_insert ha]
          · rw [h_fun_eq]; exact ha_int.add ih_int
      rw [h_congr, (h_sum_int _ fun k _ =>
          ((hc_cont k).integrableOn_compact hA_compact |>.mono_set hU_sub_A).mul_const (t ^ k)).1]
      let ev : ℝ[X] →+* ℝ := Polynomial.evalRingHom t
      change _ = ev P
      simp only [P, map_sum, map_mul, map_pow, ev, Polynomial.coe_evalRingHom,
        eval_C, eval_X, integral_mul_const]
    linarith
  have h_sq_eq : ∀ t ∈ Ioo (-ε) ε,
      (P ^ 2 - C (V ^ 2) * (1 + X ^ 2) ^ n).eval t = 0 := by
    intro t ht
    simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_add, eval_one, eval_X]
    rw [h_poly_eq t ht, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  have h_Q_zero : P ^ 2 - C (V ^ 2) * (1 + X ^ 2) ^ n = 0 := by
    by_contra hQ
    have h_sub : Ioo (-ε) ε ⊆ (P ^ 2 - C (V ^ 2) * (1 + X ^ 2) ^ n).roots.toFinset := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ]
      exact h_sq_eq t ht
    exact (Set.Ioo_infinite (by linarith only [hε_pos])).elim ((Finset.finite_toSet _).subset h_sub)
  exact odd_power_one_add_sq_ne_sq n hn V hV_pos.ne' P (sub_eq_zero.mp h_Q_zero)

/-! ### Part 4: Continuous Hairy Ball Theorem via Stone-Weierstrass -/

/-- **Hairy Ball Theorem**: Every continuous tangent vector field on the unit sphere
`S^{n-1} ⊆ ℝⁿ` vanishes at some point whenever `n` is odd. -/
public theorem hairy_ball {n : ℕ} (hn : Odd n)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_cont : ContinuousOn v (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hv_tan : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, inner ℝ x (v x) = 0) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v x = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set E := Metric.sphere (0 : E) 1
  by_contra h_no_zero
  push Not at h_no_zero
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let A₀ : Subalgebra ℝ C(E, ℝ) :=
    Algebra.adjoin ℝ (Set.range fun i : Fin n => (EuclideanSpace.proj i : E →L[ℝ] ℝ).toContinuousMap)
  have hA₀_smooth : ∀ g ∈ A₀, ContDiff ℝ 1 (g : E → ℝ) := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      exact (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.of_le le_top
    | algebraMap r =>
      exact contDiff_const
    | add f₁ f₂ _ _ hf₁ hf₂ =>
      exact hf₁.add hf₂
    | mul f₁ f₂ _ _ hf₁ hf₂ =>
      exact hf₁.mul hf₂
  let restrictS : C(E, ℝ) →⋆ₐ[ℝ] C(S, ℝ) :=
    ContinuousMap.compStarAlgHom' ℝ ℝ ⟨Subtype.val, continuous_subtypeVal⟩
  let AS : Subalgebra ℝ C(S, ℝ) := Subalgebra.map restrictS A₀
  have hAS_sep : AS.SeparatesPoints := by
    intro x y hxy
    have hxy' : (x : E) ≠ (y : E) := Subtype.coe_ne_coe.mpr hxy
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (x : E) i ≠ (y : E) i := by
      by_contra h
      push Not at h
      exact hxy' (WithLp.equiv 2 (Fin n → ℝ) |>.injective (funext h))
    let f : C(E, ℝ) := (EuclideanSpace.proj i : E →L[ℝ] ℝ).toContinuousMap
    refine ⟨restrictS f, ⟨restrictS f, Subalgebra.mem_map.mpr ⟨f, Algebra.subset_adjoin (Set.mem_range.mpr ⟨i, rfl⟩), rfl⟩, rfl⟩, hi⟩
  let u : E → E := fun x => ‖v x‖⁻¹ • v x
  have hu_cont : ContinuousOn u S := by
    have hnorm_pos : ∀ x ∈ S, ‖v x‖ ≠ 0 := fun x hx => norm_ne_zero_iff.mpr (h_no_zero x hx)
    exact ((hv_cont.norm.inv₀ hnorm_pos).smul hv_cont)
  have hu_norm : ∀ x ∈ S, ‖u x‖ = 1 := fun x hx => by
    have hpos : 0 < ‖v x‖ := norm_pos_iff.mpr (h_no_zero x hx)
    simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hu_tan : ∀ x ∈ S, inner ℝ x (u x) = 0 := fun x hx => by
    simp [u, inner_smul_right, hv_tan x hx]
  let ε : ℝ := 1 / (4 * (n + 1 : ℝ))
  have hε_pos : 0 < ε := by positivity
  have h_approx : ∀ i : Fin n, ∃ g ∈ A₀, ∀ x ∈ S, |g x - (u x) i| < ε := by
    intro i
    let fi : C(S, ℝ) :=
      ⟨fun x => (u (x : E)) i,
        continuousOn_iff_continuous_domRestrict.mp
          ((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp_continuousOn hu_cont)⟩
    obtain ⟨⟨gS, hgS_mem⟩, hgS_near⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints AS hAS_sep fi ε hε_pos
    obtain ⟨g, hgA₀, rfl⟩ := Subalgebra.mem_map.mp hgS_mem
    refine ⟨g, hgA₀, fun x hx => ?_⟩
    have h1 : ‖(restrictS g) ⟨x, hx⟩ - fi ⟨x, hx⟩‖ ≤ ‖restrictS g - fi‖ :=
      ContinuousMap.norm_coe_le_norm (restrictS g - fi) ⟨x, hx⟩
    have h2 : ‖(restrictS g) ⟨x, hx⟩ - fi ⟨x, hx⟩‖ < ε := lt_of_le_of_lt h1 hgS_near
    dsimp only [fi, restrictS, ContinuousMap.compStarAlgHom'_apply, ContinuousMap.coe_mk,
      ContinuousMap.comp_apply, Function.comp_apply] at h2
    rw [Real.norm_eq_abs] at h2
    exact h2
  choose p hp_mem hp_near using h_approx
  let P : E → E := fun x => ∑ i : Fin n, p i x • EuclideanSpace.basisFun (Fin n) ℝ i
  have hP_diff : ContDiff ℝ 1 P :=
    ContDiff.sum fun i _ => (hA₀_smooth (p i) (hp_mem i)).smul contDiff_const
  have hP_near : ∀ x ∈ S, ‖P x - u x‖ < 1 / 4 := by
    intro x hx
    have hu_eq : u x = ∑ i : Fin n, (u x) i • EuclideanSpace.basisFun (Fin n) ℝ i := by
      simpa [EuclideanSpace.basisFun_apply, PiLp.inner_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' (u x)).symm
    calc ‖P x - u x‖ =
          ‖∑ i : Fin n, p i x • EuclideanSpace.basisFun (Fin n) ℝ i -
            ∑ i : Fin n, (u x) i • EuclideanSpace.basisFun (Fin n) ℝ i‖ := by rw [← hu_eq]
      _ = ‖∑ i : Fin n, (p i x - (u x) i) • EuclideanSpace.basisFun (Fin n) ℝ i‖ := by
          rw [← Finset.sum_sub_distrib]
          congr 2; ext i; rw [sub_smul]
      _ ≤ ∑ i : Fin n, ‖(p i x - (u x) i) • EuclideanSpace.basisFun (Fin n) ℝ i‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin n, |p i x - (u x) i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i,
            mul_one]
      _ < ∑ _i : Fin n, ε := Finset.sum_lt_sum (fun i _ => (hp_near i x hx).le)
          ⟨⟨0, hn.pos⟩, Finset.mem_univ _, hp_near ⟨0, hn.pos⟩ x hx⟩
      _ = (n : ℝ) * ε := by simp
      _ < 1 / 4 := by
          simp only [ε]
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
  let v₁ : E → E := fun x => P x - inner ℝ x (P x) • x
  have hv₁_diff : ContDiff ℝ 1 v₁ :=
    hP_diff.sub ((contDiff_id.inner ℝ hP_diff).smul contDiff_id)
  have hv₁_tan : ∀ x ∈ S, inner ℝ x (v₁ x) = 0 := by
    intro x hx
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hxx : inner ℝ x x = 1 := by
      rw [real_inner_self_eq_norm_sq, hx_norm, one_pow]
    simp only [v₁, inner_sub_right, inner_smul_right]
    rw [hxx, mul_one, sub_self]
  obtain ⟨x, hxS, hv₁_zero⟩ := hairy_ball_smooth hn hv₁_diff hv₁_tan
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hxS
  have h_err : ‖v₁ x - u x‖ < 1 / 2 := by
    have h_eq : v₁ x - u x = (P x - u x) - inner ℝ x (P x - u x) • x := by
      simp only [v₁, inner_sub_right, hu_tan x hxS, sub_zero]
      abel
    calc ‖v₁ x - u x‖ ≤ ‖P x - u x‖ + ‖inner ℝ x (P x - u x) • x‖ := by
          rw [h_eq]; exact norm_sub_le _ _
      _ = ‖P x - u x‖ + |inner ℝ x (P x - u x)| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖P x - u x‖ + ‖x‖ * ‖P x - u x‖ * ‖x‖ := by
          gcongr; exact abs_real_inner_le_norm x (P x - u x)
      _ = 2 * ‖P x - u x‖ := by rw [hx_norm]; ring
      _ < 2 * (1 / 4) := by linarith [hP_near x hxS]
      _ = 1 / 2 := by norm_num
  rw [hv₁_zero, zero_sub, norm_neg, hu_norm x hxS] at h_err
  linarith

end HairyBall
