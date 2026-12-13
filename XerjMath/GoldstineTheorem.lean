module

public import Mathlib

/-!
# Goldstine's Theorem

For any real normed space `E`, the canonical image of the closed unit ball `B_E` under the
evaluation map `J : E →L[ℝ] E^{**}` is weak*-dense in the closed unit ball `B_{E^{**}}` of the
bidual `E^{**} = StrongDual ℝ (StrongDual ℝ E)`.

We prove:
1. `weakDual_continuous_linear_eq_eval`: Every continuous linear functional on `WeakDual ℝ F`
   is evaluation at some `f : F`.
2. `goldstine`: `B_{E^{**}} ⊆ closure (J '' B_E)` in `WeakDual ℝ (StrongDual ℝ E)`, proved via
   geometric Hahn-Banach separation (`geometric_hahn_banach_point_closed`).
3. `goldstine_sot_form`: Explicit weak*-neighborhood formulation: for any `Φ₀ : E^{**}` with
   `‖Φ₀‖ ≤ 1`, finite `s : Finset (StrongDual ℝ E)`, and `ε > 0`, there exists `x : E` with
   `‖x‖ ≤ 1` such that `∀ f ∈ s, |f x - Φ₀ f| < ε`.
-/

@[expose]
public section

namespace GoldstineTheorem

open scoped Topology

/-- Every continuous linear functional on `WeakDual ℝ F` is evaluation at some `f : F`. -/
theorem weakDual_continuous_linear_eq_eval {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (L : WeakDual ℝ F →L[ℝ] ℝ) :
    ∃ f : F, ∀ Φ : WeakDual ℝ F, L Φ = Φ f := by
  classical
  have h_nhds : (L ⁻¹' Metric.ball 0 1) ∈ 𝓝 (0 : WeakDual ℝ F) :=
    L.continuous.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds 0 zero_lt_one)
  change (L ⁻¹' Metric.ball 0 1) ∈
    @nhds (WeakDual ℝ F)
      (TopologicalSpace.induced (fun Φ : WeakDual ℝ F => fun f : F => Φ f) inferInstance) 0
    at h_nhds
  rw [nhds_induced, Filter.mem_comap] at h_nhds
  obtain ⟨U, hU_nhds, hU_sub⟩ := h_nhds
  rw [nhds_pi, Filter.mem_pi] at hU_nhds
  obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hU_nhds
  have h_ker : ∀ Φ : WeakDual ℝ F, (∀ f ∈ I, Φ f = 0) → L Φ = 0 := by
    intro Φ hΦ
    by_contra h_ne
    have h_scale_mem : ∀ c : ℝ, (c • Φ) ∈ L ⁻¹' Metric.ball 0 1 := by
      intro c
      apply hU_sub
      apply ht_sub
      intro f hf
      have hcf : (c • Φ) f = 0 := by simp [hΦ f hf]
      dsimp only
      rw [hcf]
      exact mem_of_mem_nhds (ht_nhds f)
    have h_bound : ∀ c : ℝ, |c| * |L Φ| < 1 := by
      intro c
      have hmem := h_scale_mem c
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, smul_eq_mul,
        Real.norm_eq_abs, abs_mul] at hmem
      exact hmem
    have h_pos : 0 < |L Φ| := abs_pos.mpr h_ne
    have h_contra := h_bound (1 / |L Φ|)
    rw [abs_of_pos (one_div_pos.mpr h_pos), one_div_mul_cancel h_pos.ne'] at h_contra
    exact lt_irrefl 1 h_contra
  let s : Finset F := hI_fin.toFinset
  let T : WeakDual ℝ F →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun Φ i => Φ i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h_ker_le : LinearMap.ker T ≤ LinearMap.ker L.toLinearMap := by
    intro Φ hΦ
    rw [LinearMap.mem_ker] at hΦ ⊢
    apply h_ker Φ
    intro f hf
    exact congrFun hΦ ⟨f, hI_fin.mem_toFinset.mpr hf⟩
  let q : (WeakDual ℝ F ⧸ LinearMap.ker T) →ₗ[ℝ] ℝ :=
    (LinearMap.ker T).liftQ L.toLinearMap h_ker_le
  let e : (WeakDual ℝ F ⧸ LinearMap.ker T) ≃ₗ[ℝ] LinearMap.range T :=
    T.quotKerEquivRange
  let g₀ : LinearMap.range T →ₗ[ℝ] ℝ := q.comp e.symm.toLinearMap
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl (LinearMap.range T)
  let proj : (s → ℝ) →ₗ[ℝ] LinearMap.range T :=
    LinearMap.linearProjOfIsCompl p (LinearMap.range T).subtype (Submodule.injective_subtype _)
      (by simpa using hp)
  let G : (s → ℝ) →ₗ[ℝ] ℝ := g₀.comp proj
  have h_factor : ∀ Φ : WeakDual ℝ F, L Φ = G (T Φ) := by
    intro Φ
    have h1 : proj (T.rangeRestrict Φ) = T.rangeRestrict Φ :=
      LinearMap.linearProjOfIsCompl_apply_left p (LinearMap.range T).subtype
        (Submodule.injective_subtype _) (by simpa using hp) (T.rangeRestrict Φ)
    have h2 : e.symm (T.rangeRestrict Φ) = Submodule.Quotient.mk Φ := by
      rw [← LinearEquiv.eq_symm_apply]
      rfl
    change L.toLinearMap Φ = g₀ (proj (T.rangeRestrict Φ))
    rw [h1]
    change L.toLinearMap Φ = q (e.symm (T.rangeRestrict Φ))
    rw [h2]
    rfl
  refine ⟨∑ i : s, G (Pi.single i 1) • i.1, fun Φ => ?_⟩
  rw [h_factor Φ]
  have hT_decomp : T Φ = ∑ i : s, T Φ i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    G (T Φ) = G (∑ i : s, T Φ i • Pi.single i (1 : ℝ)) := by rw [← hT_decomp]
    _ = ∑ i : s, T Φ i * G (Pi.single i 1) := by
      simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i : s, G (Pi.single i 1) * Φ i.1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change Φ i.1 * G (Pi.single i 1) = G (Pi.single i 1) * Φ i.1
      ring
    _ = Φ (∑ i : s, G (Pi.single i 1) • i.1) := by
      simp [map_sum, map_smul, smul_eq_mul]

/-- **Goldstine's theorem**: For any real normed space `E`, the image of the closed unit ball
of `E` under the canonical embedding `J : E →L[ℝ] E^{**}` is weak*-dense in the closed unit
ball of `E^{**}`. -/
theorem goldstine (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1 :
      Set (WeakDual ℝ (StrongDual ℝ E))) ⊆
      closure ((StrongDual.toWeakDual ∘ NormedSpace.inclusionInDoubleDual ℝ E) ''
        Metric.closedBall (0 : E) 1) := by
  let J := NormedSpace.inclusionInDoubleDual ℝ E
  let B_E : Set (WeakDual ℝ (StrongDual ℝ E)) :=
    (StrongDual.toWeakDual ∘ J) '' Metric.closedBall (0 : E) 1
  intro Φ₀ hΦ₀
  by_contra h_not_mem
  have hB_conv : Convex ℝ B_E := by
    have h_lin : StrongDual.toWeakDual ∘ J =
        ⇑(StrongDual.toWeakDual.toLinearMap.comp J.toLinearMap) := rfl
    rw [show B_E = (StrongDual.toWeakDual.toLinearMap.comp J.toLinearMap) ''
        Metric.closedBall (0 : E) 1 from rfl]
    exact (convex_closedBall (0 : E) 1).linear_image _
  have : LocallyConvexSpace ℝ (WeakDual ℝ (StrongDual ℝ E)) :=
    WeakBilin.locallyConvexSpace (𝕜 := ℝ) (E := WeakDual ℝ (StrongDual ℝ E))
  obtain ⟨L, α, hL_lt, hL_gt⟩ :=
    geometric_hahn_banach_point_closed hB_conv.closure isClosed_closure h_not_mem
  obtain ⟨f₀, hf₀⟩ := weakDual_continuous_linear_eq_eval L
  let f : StrongDual ℝ E := -f₀
  let β : ℝ := -α
  have h_lt : ∀ Ψ ∈ closure B_E, Ψ f < β := by
    intro Ψ hΨ
    have h := hL_gt Ψ hΨ
    rw [hf₀] at h
    simpa [f, β] using neg_lt_neg h
  have h_gt : β < Φ₀ f := by
    rw [hf₀] at hL_lt
    simpa [f, β] using neg_lt_neg hL_lt
  have h_β_pos : 0 < β := by
    have h0_mem : (0 : WeakDual ℝ (StrongDual ℝ E)) ∈ closure B_E := by
      apply subset_closure
      refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      simp
    have h0 := h_lt 0 h0_mem
    rwa [show (0 : WeakDual ℝ (StrongDual ℝ E)) f = 0 from rfl] at h0
  have h_norm_le : ‖f‖ ≤ β := by
    refine ContinuousLinearMap.opNorm_le_bound f h_β_pos.le fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h_unit : (‖x‖⁻¹ • x) ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hx_pos.ne']
    have h_unit_neg : (-(‖x‖⁻¹ • x)) ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hx_pos.ne']
    have h1 : f (‖x‖⁻¹ • x) < β := by
      have hmem : (StrongDual.toWeakDual (J (‖x‖⁻¹ • x))) ∈ closure B_E :=
        subset_closure ⟨‖x‖⁻¹ • x, h_unit, rfl⟩
      have hlt := h_lt _ hmem
      rwa [StrongDual.toWeakDual_apply, NormedSpace.dual_def] at hlt
    have h2 : f (-(‖x‖⁻¹ • x)) < β := by
      have hmem : (StrongDual.toWeakDual (J (-(‖x‖⁻¹ • x)))) ∈ closure B_E :=
        subset_closure ⟨-(‖x‖⁻¹ • x), h_unit_neg, rfl⟩
      have hlt := h_lt _ hmem
      rwa [StrongDual.toWeakDual_apply, NormedSpace.dual_def] at hlt
    rw [map_neg] at h2
    have h_abs : |f (‖x‖⁻¹ • x)| < β := abs_lt.mpr ⟨by linarith, h1⟩
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)] at h_abs
    rw [Real.norm_eq_abs, mul_comm β ‖x‖]
    exact ((inv_mul_lt_iff₀ hx_pos).mp h_abs).le
  have hΦ₀_norm : ‖WeakDual.toStrongDual Φ₀‖ ≤ 1 := by
    convert (mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))).mp
      (Set.mem_preimage.mp hΦ₀)
  have h_gt' : β < (WeakDual.toStrongDual Φ₀) f := h_gt
  have h_le : (WeakDual.toStrongDual Φ₀) f ≤ β := by
    calc
      (WeakDual.toStrongDual Φ₀) f ≤ ‖(WeakDual.toStrongDual Φ₀) f‖ := Real.le_norm_self _
      _ ≤ ‖WeakDual.toStrongDual Φ₀‖ * ‖f‖ := (WeakDual.toStrongDual Φ₀).le_opNorm f
      _ ≤ 1 * β := mul_le_mul hΦ₀_norm h_norm_le (norm_nonneg f) zero_le_one
      _ = β := one_mul β
  linarith

/-- Explicit weak*-neighborhood formulation of Goldstine's theorem. -/
theorem goldstine_sot_form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ₀ : StrongDual ℝ (StrongDual ℝ E)) (hΦ₀ : ‖Φ₀‖ ≤ 1)
    (s : Finset (StrongDual ℝ E)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ f ∈ s, |f x - Φ₀ f| < ε := by
  let Φ₀_w : WeakDual ℝ (StrongDual ℝ E) := Φ₀.toWeakDual
  have hΦ₀_mem : Φ₀_w ∈
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1 :
        Set (WeakDual ℝ (StrongDual ℝ E))) := by
    have h_norm : ‖WeakDual.toStrongDual Φ₀_w‖ ≤ 1 := by
      simpa [Φ₀_w, Φ₀.toStrongDual_toWeakDual] using hΦ₀
    change WeakDual.toStrongDual Φ₀_w ∈ Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1
    convert (mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))).mpr h_norm
  have h_clos := goldstine E hΦ₀_mem
  rw [mem_closure_iff_nhds] at h_clos
  let U : Set (WeakDual ℝ (StrongDual ℝ E)) := ⋂ f ∈ s, {Ψ | |Ψ f - Φ₀_w f| < ε}
  have hU_open : IsOpen U := isOpen_biInter_finset fun f _ =>
    isOpen_lt ((WeakDual.continuous_eval continuous_id f).sub continuous_const).abs continuous_const
  have hU_mem : Φ₀_w ∈ U := by
    simp [U, hε]
  obtain ⟨Ψ, hΨ_U, x, hx_ball, rfl⟩ := h_clos U (hU_open.mem_nhds hU_mem)
  refine ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball, fun f hf => ?_⟩
  have hf_mem := Set.mem_iInter₂.mp hΨ_U f hf
  simpa [Φ₀_w, StrongDual.toWeakDual_apply, NormedSpace.dual_def] using hf_mem

end GoldstineTheorem
