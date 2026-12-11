module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Banach's closed range theorem

This file proves Banach's closed range theorem (`Q631561` in the Xerj Math observatory / Mathlib
1000+ list) for continuous linear maps `T : E →L[ℝ] F` between real Banach spaces:

* `ClosedRange.dualOp`: the Banach space adjoint / dual operator
  `T* : StrongDual ℝ F →L[ℝ] StrongDual ℝ E`, `T* φ = φ.comp T`.
* `ClosedRange.range_dualOp_eq_annihilator_of_isClosed_range`: if `Set.range T` is closed, then
  `Set.range (dualOp T) = {ψ : StrongDual ℝ E | ∀ x ∈ LinearMap.ker T, ψ x = 0}` (and hence
  `Set.range (dualOp T)` is closed).
* `ClosedRange.isClosed_range_of_isClosed_range_dualOp`: converse — if `Set.range (dualOp T)` is
  closed, then `Set.range T` is closed.
* `ClosedRange.isClosed_range_iff_isClosed_range_dualOp`: **Banach's closed range theorem**,
  `IsClosed (Set.range T) ↔ IsClosed (Set.range (dualOp T))`.
-/

open Filter Topology

public section

namespace ClosedRange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Banach space adjoint (dual map) `T* : StrongDual ℝ F →L[ℝ] StrongDual ℝ E`,
given by `T* φ = φ.comp T`. -/
noncomputable def dualOp (T : E →L[ℝ] F) : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun φ => φ.comp T
      map_add' := fun φ₁ φ₂ => by ext x; simp
      map_smul' := fun c φ => by ext x; simp }
    ‖T‖
    (fun φ => by
      change ‖φ.comp T‖ ≤ ‖T‖ * ‖φ‖
      have h := ContinuousLinearMap.opNorm_comp_le φ T
      linarith [mul_comm ‖φ‖ ‖T‖])

@[simp]
theorem dualOp_apply (T : E →L[ℝ] F) (φ : StrongDual ℝ F) : dualOp T φ = φ.comp T := by
  unfold dualOp
  rfl

end ClosedRange

end

namespace ClosedRange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private lemma surjective_of_closedBall_subset_closure_image {T : E →L[ℝ] F} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : F) r ⊆ closure (T '' Metric.closedBall (0 : E) 1)) :
    Function.Surjective T := by
  have hstep : ∀ (y : F) (s : ℝ), 0 < s → ‖y‖ ≤ s * r →
      ∃ x : E, ‖x‖ ≤ s ∧ ‖y - T x‖ ≤ (s / 2) * r := by
    intro y s hs hy
    have hscaled : s⁻¹ • y ∈ Metric.closedBall (0 : F) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hs))]
      rw [inv_mul_le_iff₀ hs]
      linarith
    have hmem_cl : s⁻¹ • y ∈ closure (T '' Metric.closedBall (0 : E) 1) := hsub hscaled
    rw [Metric.mem_closure_iff] at hmem_cl
    obtain ⟨w, ⟨x₀, hx₀, rfl⟩, hdist⟩ := hmem_cl (r / 2) (half_pos hr)
    refine ⟨s • x₀, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hx₀
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs)]
      nlinarith
    · have hnorm1 : ‖s⁻¹ • y - T x₀‖ < r / 2 := by
        simpa [dist_eq_norm] using hdist
      have hmul : s • (s⁻¹ • y - T x₀) = y - T (s • x₀) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hs), one_smul, map_smul]
      rw [← hmul, norm_smul, Real.norm_of_nonneg (le_of_lt hs)]
      nlinarith
  intro y
  let s₀ : ℝ := (‖y‖ + 1) / r
  have hs₀_pos : 0 < s₀ := div_pos (by linarith [norm_nonneg y]) hr
  have hy_le : ‖y‖ ≤ s₀ * r := by
    dsimp only [s₀]
    rw [div_mul_cancel₀ _ (ne_of_gt hr)]
    linarith
  -- Recursively construct `(z_k, x_k)` with `z_0 = y`, `z_{k+1} = z_k - T x_k`,
  -- `‖z_k‖ ≤ (s₀ / 2^k) * r`, and `‖x_k‖ ≤ s₀ / 2^k`.
  have hex_seq : ∃ (z : ℕ → F) (x : ℕ → E),
      z 0 = y ∧
      (∀ k, z (k + 1) = z k - T (x k)) ∧
      (∀ k, ‖z k‖ ≤ (s₀ / 2 ^ k) * r) ∧
      (∀ k, ‖x k‖ ≤ s₀ / 2 ^ k) := by
    let stepFn : ∀ (k : ℕ) (z : {w : F // ‖w‖ ≤ (s₀ / 2 ^ k) * r}),
        {p : {w : F // ‖w‖ ≤ (s₀ / 2 ^ (k + 1)) * r} × E //
          p.1.1 = z.1 - T p.2 ∧ ‖p.2‖ ≤ s₀ / 2 ^ k} := fun k z => by
      have hs_pos : 0 < s₀ / 2 ^ k := by positivity
      have h := hstep z.1 (s₀ / 2 ^ k) hs_pos z.2
      let x := Classical.choose h
      have hx := Classical.choose_spec h
      have hle : ‖z.1 - T x‖ ≤ (s₀ / 2 ^ (k + 1)) * r := by
        have hpow : s₀ / 2 ^ k / 2 = s₀ / 2 ^ (k + 1) := by rw [pow_succ, div_div]
        rw [← hpow]
        exact hx.2
      exact ⟨(⟨z.1 - T x, hle⟩, x), rfl, hx.1⟩
    let Z : ∀ k : ℕ, {z : F // ‖z‖ ≤ (s₀ / 2 ^ k) * r} :=
      Nat.rec ⟨y, by simpa using hy_le⟩ (fun k zk => (stepFn k zk).1.1)
    let x : ℕ → E := fun k => (stepFn k (Z k)).1.2
    refine ⟨fun k => (Z k).1, x, rfl, fun k => (stepFn k (Z k)).2.1,
      fun k => (Z k).2, fun k => (stepFn k (Z k)).2.2⟩
  obtain ⟨z, x, hz0, hz_succ, hz_bound, hx_bound⟩ := hex_seq
  have hgeom : Summable (fun k : ℕ => s₀ * ((1 / 2 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left s₀
  have hx_summable : Summable x := by
    refine Summable.of_norm_bounded hgeom fun k => ?_
    have hpow : s₀ / 2 ^ k = s₀ * (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [← hpow]
    exact hx_bound k
  have hx_hasSum : HasSum x (∑' k, x k) := hx_summable.hasSum
  have hT_tendsto : Tendsto (fun n => ∑ k ∈ Finset.range n, T (x k)) atTop (𝓝 (T (∑' k, x k))) := by
    have h1 := (T.continuous.tendsto (∑' k, x k)).comp hx_hasSum.tendsto_sum_nat
    refine h1.congr fun n => ?_
    simp [map_sum]
  have htele : ∀ n, ∑ k ∈ Finset.range n, T (x k) = y - z n := by
    intro n
    induction n with
    | zero => simp [hz0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hz_succ n]
      abel
  have hz_zero : Tendsto z atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => (s₀ * r) * (1 / 2 : ℝ) ^ k) (fun k => ?_) ?_
    · have hpow : (s₀ / 2 ^ k) * r = (s₀ * r) * (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow]; ring
      rw [← hpow]
      exact hz_bound k
    · have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (s₀ * r)
      simpa using h1
  have hy_tendsto : Tendsto (fun n => ∑ k ∈ Finset.range n, T (x k)) atTop (𝓝 y) := by
    have h1 : Tendsto (fun n => y - z n) atTop (𝓝 (y - 0)) := tendsto_const_nhds.sub hz_zero
    rw [sub_zero] at h1
    exact h1.congr fun n => (htele n).symm
  exact ⟨∑' k, x k, tendsto_nhds_unique hT_tendsto hy_tendsto⟩

end ClosedRange

public section

namespace ClosedRange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Banach's closed range theorem (forward direction)**: if `T : E →L[ℝ] F` between Banach spaces
has closed range, then the range of its adjoint `dualOp T` equals the annihilator of `ker T`:
`Set.range (dualOp T) = {ψ : StrongDual ℝ E | ∀ x ∈ LinearMap.ker T, ψ x = 0}`. -/
theorem range_dualOp_eq_annihilator_of_isClosed_range (T : E →L[ℝ] F)
    (hclosed : IsClosed (Set.range T)) :
    Set.range (dualOp T) = {ψ : StrongDual ℝ E | ∀ x ∈ LinearMap.ker T.toLinearMap, ψ x = 0} := by
  ext ψ
  constructor
  · rintro ⟨φ, rfl⟩ x hx
    change φ (T x) = 0
    have hTx : T x = 0 := hx
    rw [hTx, map_zero]
  · intro hψ
    let R : Submodule ℝ F := LinearMap.range T.toLinearMap
    have hR_closed : IsClosed (R : Set F) := hclosed
    have : CompleteSpace R := hR_closed.completeSpace_coe
    let T₀ : E →L[ℝ] R := T.codRestrict R (fun x => ⟨x, rfl⟩)
    have hT₀_surj : Function.Surjective T₀ := by
      rintro ⟨_, ⟨x, rfl⟩⟩
      exact ⟨x, rfl⟩
    obtain ⟨C, hC_pos, hpre⟩ := T₀.exists_preimage_norm_le hT₀_surj
    have hwell : ∀ x₁ x₂ : E, T x₁ = T x₂ → ψ x₁ = ψ x₂ := fun x₁ x₂ heq => by
      have hker : x₁ - x₂ ∈ LinearMap.ker T.toLinearMap := by
        show T (x₁ - x₂) = 0
        rw [map_sub, heq, sub_self]
      have h0 : ψ (x₁ - x₂) = 0 := hψ (x₁ - x₂) hker
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    let φ₀_lin : R →ₗ[ℝ] ℝ :=
      { toFun := fun y => ψ (Classical.choose y.2)
        map_add' := fun y₁ y₂ => by
          have hx1 : T (Classical.choose y₁.2) = y₁.1 := Classical.choose_spec y₁.2
          have hx2 : T (Classical.choose y₂.2) = y₂.1 := Classical.choose_spec y₂.2
          have hx12 : T (Classical.choose (y₁ + y₂).2) = y₁.1 + y₂.1 :=
            Classical.choose_spec (y₁ + y₂).2
          have hsum : T (Classical.choose (y₁ + y₂).2) =
              T (Classical.choose y₁.2 + Classical.choose y₂.2) := by
            rw [map_add, hx1, hx2, hx12]
          rw [hwell _ _ hsum, map_add]
        map_smul' := fun c y => by
          have hx : T (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
          have hcx : T (Classical.choose (c • y).2) = c • y.1 := Classical.choose_spec (c • y).2
          have hsm : T (Classical.choose (c • y).2) = T (c • Classical.choose y.2) := by
            rw [map_smul, hx, hcx]
          rw [hwell _ _ hsm, map_smul, RingHom.id_apply] }
    let φ₀ : StrongDual ℝ R :=
      φ₀_lin.mkContinuous (‖ψ‖ * C) fun y => by
        obtain ⟨x, hx_eq, hx_norm⟩ := hpre y
        have hTx : T (Classical.choose y.2) = T x := by
          have h1 : T (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
          rw [h1]
          exact (congrArg Subtype.val hx_eq).symm
        change ‖ψ (Classical.choose y.2)‖ ≤ ‖ψ‖ * C * ‖y‖
        rw [hwell _ _ hTx]
        calc
          ‖ψ x‖ ≤ ‖ψ‖ * ‖x‖ := ψ.le_opNorm x
          _ ≤ ‖ψ‖ * (C * ‖y‖) := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg ψ)
          _ = ‖ψ‖ * C * ‖y‖ := by ring
    obtain ⟨φ, hφ_ext, _⟩ := exists_extension_norm_eq R φ₀
    refine ⟨φ, ?_⟩
    ext x
    change φ (T x) = ψ x
    have hmem : T x ∈ R := ⟨x, rfl⟩
    have h1 : φ (T x) = φ₀ ⟨T x, hmem⟩ := hφ_ext ⟨T x, hmem⟩
    rw [h1]
    exact hwell _ _ (Classical.choose_spec hmem)

/-- If `Set.range T` is closed, then `Set.range (dualOp T)` is closed. -/
theorem isClosed_range_dualOp_of_isClosed_range (T : E →L[ℝ] F)
    (hclosed : IsClosed (Set.range T)) :
    IsClosed (Set.range (dualOp T)) := by
  rw [range_dualOp_eq_annihilator_of_isClosed_range T hclosed]
  have heq : {ψ : StrongDual ℝ E | ∀ x ∈ LinearMap.ker T.toLinearMap, ψ x = 0} =
      ⋂ x ∈ (LinearMap.ker T.toLinearMap : Set E), {ψ : StrongDual ℝ E | ψ x = 0} := by
    ext ψ; simp
  rw [heq]
  exact isClosed_biInter fun x _ =>
    isClosed_eq (ContinuousLinearMap.apply ℝ ℝ x).continuous continuous_const

/-- **Banach's closed range theorem (converse direction)**: if `T : E →L[ℝ] F` between Banach
spaces has closed dual range `Set.range (dualOp T)`, then `Set.range T` is closed. -/
theorem isClosed_range_of_isClosed_range_dualOp (T : E →L[ℝ] F)
    (hclosed_adj : IsClosed (Set.range (dualOp T))) :
    IsClosed (Set.range T) := by
  let Y : Submodule ℝ F := (LinearMap.range T.toLinearMap).topologicalClosure
  have hY_closed : IsClosed (Y : Set F) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace Y := hY_closed.completeSpace_coe
  let T₀ : E →L[ℝ] Y :=
    T.codRestrict Y (fun x => Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
  have hrange_eq : Set.range (dualOp T₀) = Set.range (dualOp T) := by
    ext ψ
    constructor
    · rintro ⟨φ₀, rfl⟩
      obtain ⟨φ, hφ_ext, _⟩ := exists_extension_norm_eq Y φ₀
      refine ⟨φ, ?_⟩
      ext x
      exact hφ_ext (T₀ x)
    · rintro ⟨φ, rfl⟩
      refine ⟨φ.comp Y.subtypeL, ?_⟩
      ext x
      rfl
  have hT₀_adj_inj : Function.Injective (dualOp T₀) := by
    intro φ₁ φ₂ hφ
    have hsub : φ₁ - φ₂ = 0 := by
      have hcomp : (φ₁ - φ₂).comp T₀ = 0 := by
        ext x
        have h1 := congrFun (congrArg DFunLike.coe hφ) x
        change φ₁ (T₀ x) - φ₂ (T₀ x) = 0
        exact sub_eq_zero.mpr h1
      have hker_dense : Dense (Set.range T₀) := by
        intro y
        have hy_cl : y.1 ∈ closure (Set.range T) := y.2
        rw [Metric.mem_closure_iff] at hy_cl ⊢
        intro ε hε
        obtain ⟨_, ⟨x, rfl⟩, hdist⟩ := hy_cl ε hε
        exact ⟨T₀ x, ⟨x, rfl⟩, hdist⟩
      ext y
      have heq_on : Set.EqOn (φ₁ - φ₂) (fun _ => (0 : ℝ)) (Set.range T₀) := by
        rintro _ ⟨x, rfl⟩
        exact congrFun (congrArg DFunLike.coe hcomp) x
      exact (heq_on.closure (φ₁ - φ₂).continuous continuous_const) (hker_dense y)
    exact sub_eq_zero.mp hsub
  have hT₀_adj_closed : IsClosed (Set.range (dualOp T₀)) := hrange_eq ▸ hclosed_adj
  obtain ⟨c, hc_anti⟩ :=
    (dualOp T₀).antilipschitz_of_injective_of_isClosed_range hT₀_adj_inj hT₀_adj_closed
  let C : ℝ := (c : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  have hnorm_le : ∀ φ₀ : StrongDual ℝ Y, ‖φ₀‖ ≤ C * ‖dualOp T₀ φ₀‖ := fun φ₀ => by
    have h1 := hc_anti.le_mul_dist φ₀ 0
    simp only [dist_zero_right, map_zero] at h1
    have h2 : (c : ℝ) * ‖dualOp T₀ φ₀‖ ≤ C * ‖dualOp T₀ φ₀‖ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _)
    exact le_trans h1 h2
  -- Show `closedBall 0 (1 / C) ⊆ closure (T₀ '' closedBall 0 1)` via Hahn–Banach separation.
  have hball_sub : Metric.closedBall (0 : Y) (1 / C) ⊆
      closure (T₀ '' Metric.closedBall (0 : E) 1) := by
    let B : Set Y := closure (T₀ '' Metric.closedBall (0 : E) 1)
    have hB_conv : Convex ℝ B :=
      ((convex_closedBall (0 : E) 1).linear_image T₀.toLinearMap).closure
    have h0_mem : (0 : Y) ∈ B := subset_closure ⟨0, by simp, map_zero T₀⟩
    intro y₀ hy₀
    by_contra hnotmem
    obtain ⟨φ₀, u, hφ_B, hφ_y0⟩ :=
      geometric_hahn_banach_closed_point hB_conv isClosed_closure hnotmem
    have hu_pos : 0 < u := by
      have h0 := hφ_B 0 h0_mem
      rwa [map_zero] at h0
    have hdual_le : ‖dualOp T₀ φ₀‖ ≤ u := by
      refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hu_pos) fun x => ?_
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let x₁ : E := ‖x‖⁻¹ • x
        have hx1_mem : x₁ ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hx_pos)),
            inv_mul_cancel₀ (ne_of_gt hx_pos)]
        have hnx1_mem : -x₁ ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
          rw [Metric.mem_closedBall, dist_zero_right] at hx1_mem
          exact hx1_mem
        have hpos_lt : φ₀ (T₀ x₁) < u := hφ_B _ (subset_closure ⟨x₁, hx1_mem, rfl⟩)
        have hneg_lt : -φ₀ (T₀ x₁) < u := by
          have h1 := hφ_B _ (subset_closure ⟨-x₁, hnx1_mem, rfl⟩)
          rwa [map_neg, map_neg] at h1
        have habs_le : |φ₀ (T₀ x₁)| ≤ u := abs_le.mpr ⟨by linarith, le_of_lt hpos_lt⟩
        have hscale : φ₀ (T₀ x) = ‖x‖ * φ₀ (T₀ x₁) := by
          dsimp only [x₁]
          rw [map_smul, map_smul, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (ne_of_gt hx_pos), one_mul]
        change |φ₀ (T₀ x)| ≤ u * ‖x‖
        rw [hscale, abs_mul, abs_of_pos hx_pos, mul_comm u ‖x‖]
        exact mul_le_mul_of_nonneg_left habs_le (le_of_lt hx_pos)
    have hφ_norm : ‖φ₀‖ ≤ C * u :=
      le_trans (hnorm_le φ₀) (mul_le_mul_of_nonneg_left hdual_le (le_of_lt hC_pos))
    have hy0_norm : ‖y₀‖ ≤ 1 / C := by
      rwa [Metric.mem_closedBall, dist_zero_right] at hy₀
    have hle_u : φ₀ y₀ ≤ u := by
      calc
        φ₀ y₀ ≤ ‖φ₀ y₀‖ := le_abs_self _
        _ ≤ ‖φ₀‖ * ‖y₀‖ := φ₀.le_opNorm y₀
        _ ≤ (C * u) * (1 / C) :=
            mul_le_mul hφ_norm hy0_norm (norm_nonneg y₀) (by positivity)
        _ = u := by field_simp
    linarith
  have hT₀_surj : Function.Surjective T₀ :=
    surjective_of_closedBall_subset_closure_image (one_div_pos.mpr hC_pos) hball_sub
  have hrange_eq_Y : Set.range T = (Y : Set F) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    · intro hy
      obtain ⟨x, hx⟩ := hT₀_surj ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  rw [hrange_eq_Y]
  exact hY_closed

/-- **Banach's closed range theorem**: for a continuous linear map `T : E →L[ℝ] F` between real
Banach spaces, `Set.range T` is closed if and only if `Set.range (dualOp T)` is closed. -/
theorem isClosed_range_iff_isClosed_range_dualOp (T : E →L[ℝ] F) :
    IsClosed (Set.range T) ↔ IsClosed (Set.range (dualOp T)) :=
  ⟨isClosed_range_dualOp_of_isClosed_range T, isClosed_range_of_isClosed_range_dualOp T⟩

end ClosedRange

end
