/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Milman–Pettis Theorem

This file formalizes the **Milman–Pettis theorem** (Xerj Math `Q6860180`, MSC 46B10):
every uniformly convex Banach space `E` over `ℝ` is reflexive, i.e., the canonical
evaluation map `NormedSpace.inclusionInDoubleDual ℝ E : E →L[ℝ] StrongDual ℝ (StrongDual ℝ E)`
is surjective (and hence a linear isometry equivalence).

## Main results

- `MilmanPettis.IsUniformlyConvex`: explicit midpoint characterization of uniform convexity
  on the closed unit ball of a real normed space.
- `MilmanPettis.isUniformlyConvex_iff_uniformConvexSpace`: equivalence between
  `IsUniformlyConvex E` and Mathlib's `UniformConvexSpace E`.
- `MilmanPettis.milman_pettis`: for a complete `UniformConvexSpace E`,
  `NormedSpace.inclusionInDoubleDual ℝ E` is surjective.
- `MilmanPettis.milman_pettis_exists`: every `Φ : StrongDual ℝ (StrongDual ℝ E)` lies in
  the range of `NormedSpace.inclusionInDoubleDual ℝ E`.
- `MilmanPettis.milman_pettis_of_isUniformlyConvex`: version assuming `IsUniformlyConvex E`.
- `MilmanPettis.milman_pettis_equiv`: canonical linear isometry equivalence
  `E ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E)`.
-/

open Filter Metric Set
open scoped Topology

namespace MilmanPettis

/-! ### Auxiliary lemmas -/

/-- **Finite-set Goldstine / Helly lemma**: for any `Φ : E**` with `‖Φ‖ ≤ 1`,
any finite set `F` of functionals in `E*`, and any `ε > 0`, there exists `x : E`
with `‖x‖ ≤ 1` such that `|f x - Φ f| < ε` for all `f ∈ F`. -/
private lemma exists_norm_le_one_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : StrongDual ℝ (StrongDual ℝ E)) (hΦ : ‖Φ‖ ≤ 1)
    (F : Finset (StrongDual ℝ E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ f ∈ F, |f x - Φ f| < ε := by
  classical
  let T : E →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun x f => f.val x
      map_add' := fun x y => by ext f; exact map_add f.val x y
      map_smul' := fun r x => by ext f; exact map_smul f.val r x }
  let K : Set (F → ℝ) := T '' closedBall (0 : E) 1
  let v : F → ℝ := fun f => Φ f.val
  have hv : v ∈ closure K := by
    by_contra hv_not
    have hK_conv : Convex ℝ (closure K) :=
      ((convex_closedBall (0 : E) 1).linear_image T).closure
    obtain ⟨L, u, hLu, huLv⟩ :=
      geometric_hahn_banach_closed_point hK_conv isClosed_closure hv_not
    let c : F → ℝ := fun f => L (Pi.single f (1 : ℝ))
    have hL_eq : ∀ w : F → ℝ, L w = ∑ f : F, w f * c f := by
      intro w
      have hw : w = ∑ f : F, w f • Pi.single f (1 : ℝ) := by
        ext f
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_smul, smul_eq_mul]
    let g : StrongDual ℝ E := ∑ f : F, c f • f.val
    have h0_mem : (0 : F → ℝ) ∈ closure K := by
      refine subset_closure ⟨0, mem_closedBall_self zero_le_one, ?_⟩
      ext f
      simp [T]
    have hu_pos : 0 < u := by
      have := hLu 0 h0_mem
      simpa using this
    have hg_ball : ∀ x : E, ‖x‖ ≤ 1 → |g x| ≤ u := by
      intro x hx
      have hpos : g x < u := by
        have hmem : T x ∈ closure K := subset_closure ⟨x, by simpa using hx, rfl⟩
        have h1 := hLu (T x) hmem
        rw [hL_eq] at h1
        have hgx : g x = ∑ f : F, T x f * c f := by
          simp [g, T, mul_comm]
        linarith
      have hneg : -g x < u := by
        have hmem : T (-x) ∈ closure K :=
          subset_closure ⟨-x, by simpa [norm_neg] using hx, rfl⟩
        have h1 := hLu (T (-x)) hmem
        rw [hL_eq] at h1
        have hgx : g (-x) = ∑ f : F, T (-x) f * c f := by
          simp [g, T, mul_comm]
        rw [map_neg] at hgx
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hg_norm : ‖g‖ ≤ u := by
      refine ContinuousLinearMap.opNorm_le_bound g (le_of_lt hu_pos) fun x => ?_
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
        have h1 := hg_ball (‖x‖⁻¹ • x) hunit
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hnx)] at h1
        rw [Real.norm_eq_abs]
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hnx)
        rwa [← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul, mul_comm] at h2
    have hΦg : Φ g = L v := by
      rw [hL_eq]
      simp only [g, map_sum, map_smul, smul_eq_mul, v]
      refine Finset.sum_congr rfl fun f _ => mul_comm _ _
    have hΦg_le : Φ g ≤ u := by
      calc Φ g ≤ |Φ g| := le_abs_self _
        _ = ‖Φ g‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Φ‖ * ‖g‖ := Φ.le_opNorm g
        _ ≤ 1 * u := mul_le_mul hΦ hg_norm (norm_nonneg g) zero_le_one
        _ = u := one_mul u
    linarith
  rw [Metric.mem_closure_iff] at hv
  obtain ⟨y, ⟨x, hx, rfl⟩, hdist⟩ := hv ε hε
  refine ⟨x, by simpa using hx, fun f hf => ?_⟩
  have h1 : dist (v ⟨f, hf⟩) (T x ⟨f, hf⟩) ≤ dist v (T x) := dist_le_pi_dist v (T x) ⟨f, hf⟩
  have h2 : |f x - Φ f| = dist (v ⟨f, hf⟩) (T x ⟨f, hf⟩) := by
    rw [Real.dist_eq, abs_sub_comm]
    rfl
  linarith

/-- If `‖Φ‖ = 1`, for every `η > 0` there exists `f : E*` with `‖f‖ ≤ 1` and `1 - η < Φ f`. -/
private lemma exists_dual_norm_le_one_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : StrongDual ℝ (StrongDual ℝ E)) (hΦ : ‖Φ‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ 1 - η < Φ f := by
  by_cases h1 : 0 ≤ 1 - η
  · have hnot : ¬ (‖Φ‖ ≤ 1 - η) := by linarith
    have hex : ∃ h : StrongDual ℝ E, (1 - η) * ‖h‖ < ‖Φ h‖ := by
      by_contra hall
      push Not at hall
      exact hnot (ContinuousLinearMap.opNorm_le_bound Φ h1 hall)
    obtain ⟨h, hh⟩ := hex
    have hh_ne : h ≠ 0 := by
      intro h0
      subst h0
      simp at hh
    have hnh : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
    let s : ℝ := if 0 ≤ Φ h then 1 else -1
    have hs_abs : |s| = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    have hs_mul : s * Φ h = |Φ h| := by
      dsimp only [s]
      split_ifs with hpos
      · rw [one_mul, abs_of_nonneg hpos]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hpos)]
    refine ⟨(s * ‖h‖⁻¹) • h, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
        abs_of_pos (inv_pos.mpr hnh), inv_mul_cancel₀ hnh.ne']
    · rw [map_smul, smul_eq_mul, mul_assoc, mul_comm ‖h‖⁻¹, ← mul_assoc, hs_mul]
      rw [Real.norm_eq_abs] at hh
      have hdiv : 1 - η < |Φ h| / ‖h‖ := (lt_div_iff₀ hnh).mpr hh
      simpa [div_eq_mul_inv] using hdiv
  · exact ⟨0, by simp, by rw [map_zero]; linarith⟩

/-! ### Main definitions and theorems -/

public section

/-- Explicit midpoint characterization of uniform convexity on the closed unit ball
of a real normed space `E`. -/
def IsUniformlyConvex (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖(2 : ℝ)⁻¹ • (x + y)‖ ≤ 1 - δ

/-- Equivalence between `IsUniformlyConvex E` and Mathlib's `UniformConvexSpace E`. -/
theorem isUniformlyConvex_iff_uniformConvexSpace (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsUniformlyConvex E ↔ UniformConvexSpace E := by
  constructor
  · intro h
    refine ⟨fun ε hε => ?_⟩
    obtain ⟨δ, hδ, huc⟩ := h ε hε
    refine ⟨2 * δ, by positivity, fun x hx y hy hxy => ?_⟩
    have h1 := huc x y (le_of_eq hx) (le_of_eq hy) hxy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h1
    linarith
  · intro _ ε hε
    obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
    refine ⟨δ / 2, by positivity, fun x y hx hy hxy => ?_⟩
    have h1 := huc hx hy hxy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith

/-- **Milman–Pettis theorem**: every element of the bidual `StrongDual ℝ (StrongDual ℝ E)`
of a uniformly convex real Banach space `E` lies in the range of the canonical evaluation map
`NormedSpace.inclusionInDoubleDual ℝ E`. -/
theorem milman_pettis_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [UniformConvexSpace E]
    (Φ : StrongDual ℝ (StrongDual ℝ E)) :
    ∃ x : E, NormedSpace.inclusionInDoubleDual ℝ E x = Φ := by
  classical
  by_cases hΦ0 : Φ = 0
  · subst hΦ0
    exact ⟨0, map_zero _⟩
  -- Rescale to a unit vector Ψ = ‖Φ‖⁻¹ • Φ in E**.
  have hΦ_pos : 0 < ‖Φ‖ := by
    refine lt_of_le_of_ne (norm_nonneg Φ) (Ne.symm fun h => hΦ0 ?_)
    ext f
    have h1 := Φ.le_opNorm f
    rw [h, zero_mul] at h1
    exact norm_le_zero_iff.mp h1
  let Ψ : StrongDual ℝ (StrongDual ℝ E) := ‖Φ‖⁻¹ • Φ
  have hΨ_norm : ‖Ψ‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound Ψ zero_le_one fun g => ?_
      change |‖Φ‖⁻¹ * Φ g| ≤ 1 * ‖g‖
      rw [abs_mul, abs_of_pos (inv_pos.mpr hΦ_pos), one_mul]
      have h1 : |Φ g| ≤ ‖Φ‖ * ‖g‖ := by simpa [Real.norm_eq_abs] using Φ.le_opNorm g
      calc ‖Φ‖⁻¹ * |Φ g| ≤ ‖Φ‖⁻¹ * (‖Φ‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hΦ_pos))
        _ = ‖g‖ := by rw [← mul_assoc, inv_mul_cancel₀ hΦ_pos.ne', one_mul]
    · have hle : ‖Φ‖ ≤ ‖Φ‖ * ‖Ψ‖ := by
        refine ContinuousLinearMap.opNorm_le_bound Φ (mul_nonneg (le_of_lt hΦ_pos) (norm_nonneg Ψ)) fun g => ?_
        have h1 : |Ψ g| ≤ ‖Ψ‖ * ‖g‖ := by simpa [Real.norm_eq_abs] using Ψ.le_opNorm g
        have h2 : Φ g = ‖Φ‖ * Ψ g := by
          change Φ g = ‖Φ‖ * (‖Φ‖⁻¹ * Φ g)
          rw [← mul_assoc, mul_inv_cancel₀ hΦ_pos.ne', one_mul]
        rw [Real.norm_eq_abs, h2, abs_mul, abs_of_pos hΦ_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (le_of_lt hΦ_pos)
      nlinarith
  -- Step 1: Pick f n ∈ E* with ‖f n‖ ≤ 1 and Ψ (f n) > 1 - 1 / (n + 2).
  have hf_ex : ∀ n : ℕ, ∃ f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ 1 - 1 / ((n : ℝ) + 2) < Ψ f := fun n =>
    exists_dual_norm_le_one_gt Ψ hΨ_norm (by positivity)
  choose f hf_norm hf_val using hf_ex
  -- Step 2: For any g ∈ E* and n : ℕ, pick y g n ∈ closedBall 0 1 approximating Ψ on {g, f 0, ..., f n}.
  have hy_ex : ∀ (g : StrongDual ℝ E) (n : ℕ),
      ∃ x : E, ‖x‖ ≤ 1 ∧
        |g x - Ψ g| < 1 / ((n : ℝ) + 2) ∧
        ∀ k ≤ n, |f k x - Ψ (f k)| < 1 / ((n : ℝ) + 2) := by
    intro g n
    let F : Finset (StrongDual ℝ E) := insert g ((Finset.range (n + 1)).image f)
    obtain ⟨x, hx_norm, hx_approx⟩ :=
      exists_norm_le_one_approx Ψ (le_of_eq hΨ_norm) F (show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity)
    refine ⟨x, hx_norm, hx_approx g (Finset.mem_insert_self g _), fun k hk => ?_⟩
    exact hx_approx (f k) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩))
  choose y hy_norm hy_g hy_f using hy_ex
  -- Step 3: Uniform closeness of y g₁ m and y g₂ n for any g₁, g₂ ∈ E*.
  have hy_close : ∀ (g₁ g₂ : StrongDual ℝ E) {ε : ℝ}, 0 < ε →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖y g₁ m - y g₂ n‖ < ε := by
    intro g₁ g₂ ε hε
    obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
    have h4 : 4 / ((N : ℝ) + 2) < δ := by
      have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hδ] at hN
      nlinarith
    refine ⟨N, fun m hm n hn => ?_⟩
    by_contra hge
    push Not at hge
    have hsum_le : ‖y g₁ m + y g₂ n‖ ≤ 2 - δ :=
      huc (hy_norm g₁ m) (hy_norm g₂ n) hge
    have hm_inv : 1 / ((m : ℝ) + 2) ≤ 1 / ((N : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 2)
    have hn_inv : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 2)
    have h2div : 2 / ((N : ℝ) + 2) = 1 / ((N : ℝ) + 2) + 1 / ((N : ℝ) + 2) := by ring
    have h4div : 4 / ((N : ℝ) + 2) = 2 / ((N : ℝ) + 2) + 2 / ((N : ℝ) + 2) := by ring
    have hf_m : 1 - 2 / ((N : ℝ) + 2) < f N (y g₁ m) := by
      have h1 := abs_lt.mp (hy_f g₁ m N hm)
      have h2 := hf_val N
      linarith
    have hf_n : 1 - 2 / ((N : ℝ) + 2) < f N (y g₂ n) := by
      have h1 := abs_lt.mp (hy_f g₂ n N hn)
      have h2 := hf_val N
      linarith
    have hf_sum : 2 - 4 / ((N : ℝ) + 2) < f N (y g₁ m + y g₂ n) := by
      rw [map_add]
      linarith
    have hf_le_norm : f N (y g₁ m + y g₂ n) ≤ ‖y g₁ m + y g₂ n‖ := by
      calc f N (y g₁ m + y g₂ n)
          ≤ |f N (y g₁ m + y g₂ n)| := le_abs_self _
        _ = ‖f N (y g₁ m + y g₂ n)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f N‖ * ‖y g₁ m + y g₂ n‖ := (f N).le_opNorm _
        _ ≤ 1 * ‖y g₁ m + y g₂ n‖ := mul_le_mul_of_nonneg_right (hf_norm N) (norm_nonneg _)
        _ = ‖y g₁ m + y g₂ n‖ := one_mul _
    linarith
  -- Step 4: y 0 is Cauchy in E, hence converges to some x₀ ∈ E.
  have hcauchy : CauchySeq (y 0) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hy_close 0 0 hε
    exact ⟨N, fun m hm n hn => by simpa [dist_eq_norm] using hN m hm n hn⟩
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Step 5: For every g ∈ E*, y g n → x₀, hence g x₀ = Ψ g.
  have hΨ_eq : NormedSpace.inclusionInDoubleDual ℝ E x₀ = Ψ := by
    ext g
    rw [NormedSpace.dual_def]
    have hyg_tend : Tendsto (y g) atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop] at hx₀ ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hx₀ (ε / 2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hy_close g 0 (show 0 < ε / 2 by positivity)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      calc dist (y g n) x₀
          ≤ dist (y g n) (y 0 n) + dist (y 0 n) x₀ := dist_triangle _ _ _
        _ = ‖y g n - y 0 n‖ + dist (y 0 n) x₀ := by rw [dist_eq_norm]
        _ < ε / 2 + ε / 2 := add_lt_add
            (hN₂ n (le_trans (le_max_right _ _) hn) n (le_trans (le_max_right _ _) hn))
            (hN₁ n (le_trans (le_max_left _ _) hn))
        _ = ε := add_halves ε
    have h1 : Tendsto (fun n => g (y g n)) atTop (𝓝 (g x₀)) :=
      (g.continuous.tendsto x₀).comp hyg_tend
    have h2 : Tendsto (fun n => g (y g n)) atTop (𝓝 (Ψ g)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hlt : 1 / ((n : ℝ) + 2) < ε := by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [div_lt_iff₀ hn_pos]
        rw [div_lt_iff₀ hε] at hN
        have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      exact lt_trans (hy_g g n) hlt
    exact tendsto_nhds_unique h1 h2
  -- Step 6: Undo the rescaling: ‖Φ‖ • x₀ maps to Φ.
  refine ⟨‖Φ‖ • x₀, ?_⟩
  rw [map_smul, hΨ_eq]
  simp only [Ψ, smul_smul, mul_inv_cancel₀ hΦ_pos.ne', one_smul]

/-- **Milman–Pettis theorem**: the canonical evaluation map
`NormedSpace.inclusionInDoubleDual ℝ E : E →L[ℝ] StrongDual ℝ (StrongDual ℝ E)`
is surjective for every uniformly convex real Banach space `E`. -/
theorem milman_pettis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [UniformConvexSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
  fun Φ => milman_pettis_exists Φ

/-- **Milman–Pettis theorem** assuming the explicit midpoint condition `IsUniformlyConvex E`. -/
theorem milman_pettis_of_isUniformlyConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (huc : IsUniformlyConvex E) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  have : UniformConvexSpace E := (isUniformlyConvex_iff_uniformConvexSpace E).mp huc
  exact milman_pettis

/-- Canonical linear isometry equivalence `E ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E)`
for a uniformly convex real Banach space `E`, induced by the Milman–Pettis theorem. -/
noncomputable def milman_pettis_equiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [UniformConvexSpace E] :
    E ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ) milman_pettis

end

end MilmanPettis
