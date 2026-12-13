/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Eberlein-Smulian theorem (weakly compact implies weakly sequentially compact)

We prove that in any real normed space `E`, every weakly compact subset `K : Set (WeakSpace ℝ E)`
is weakly sequentially compact (`IsSeqCompact K`).
-/

@[expose] public section

namespace EberleinSmulian

open Filter Topology

private lemma exists_dense_seq_of_topologicalClosure_span {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℕ → E) :
    ∃ y : ℕ → (Submodule.span ℝ (Set.range u)).topologicalClosure, DenseRange y := by
  let Y : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  let Ybar : Submodule ℝ E := Y.topologicalClosure
  let evalQ : (ℕ →₀ ℚ) → E := fun q => q.sum fun n c => (c : ℝ) • u n
  have evalQ_mem : ∀ q : ℕ →₀ ℚ, evalQ q ∈ Ybar := fun q => by
    refine Y.le_topologicalClosure ?_
    refine Submodule.sum_mem Y fun n _ => ?_
    exact Submodule.smul_mem Y (q n : ℝ) (Submodule.subset_span ⟨n, rfl⟩)
  have h_surj : ∃ e : ℕ → (ℕ →₀ ℚ), Function.Surjective e :=
    exists_surjective_nat (ℕ →₀ ℚ)
  obtain ⟨e, he⟩ := h_surj
  refine ⟨fun n => ⟨evalQ (e n), evalQ_mem (e n)⟩, ?_⟩
  rw [denseRange_iff_closure_range]
  ext ⟨z, hz⟩
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro ε hε
  have hz_cl : z ∈ closure (Y : Set E) := hz
  obtain ⟨w, hwY, hzw⟩ := Metric.mem_closure_iff.mp hz_cl (ε / 2) (by positivity)
  dsimp only [Y] at hwY
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hwY
  obtain ⟨c, rfl⟩ := hwY
  let S : Finset ℕ := c.support
  by_cases hS : S = ∅
  · have hc0 : c = 0 := Finsupp.support_eq_empty.mp hS
    obtain ⟨n₀, hn₀⟩ := he 0
    refine ⟨⟨evalQ (e n₀), evalQ_mem (e n₀)⟩, ⟨n₀, rfl⟩, ?_⟩
    change dist z (evalQ (e n₀)) < ε
    rw [hn₀]
    have h0 : evalQ 0 = 0 := by simp [evalQ]
    rw [h0]
    simp only [hc0, Finsupp.sum_zero_index] at hzw
    linarith
  · have hS_pos : (0 : ℝ) < S.card := by
      rw [Nat.cast_pos]
      exact (Finset.ne_empty_iff_nonempty.mp hS).card_pos
    have h_rat : ∀ n : ℕ, ∃ q : ℚ,
        |(q : ℝ) - c n| < ε / (2 * (S.card : ℝ) * (‖u n‖ + 1)) := fun n => by
      have hδ : 0 < ε / (2 * (S.card : ℝ) * (‖u n‖ + 1)) := by positivity
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c n - ε / (2 * (S.card : ℝ) * (‖u n‖ + 1)) <
        c n + ε / (2 * (S.card : ℝ) * (‖u n‖ + 1)) by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q_fn hq_fn using h_rat
    let q : ℕ →₀ ℚ := Finsupp.onFinset S (fun n => if n ∈ S then q_fn n else 0) (fun n hn => by
      by_contra h
      simp [h] at hn)
    obtain ⟨n₀, hn₀⟩ := he q
    refine ⟨⟨evalQ (e n₀), evalQ_mem (e n₀)⟩, ⟨n₀, rfl⟩, ?_⟩
    change dist z (evalQ (e n₀)) < ε
    rw [hn₀]
    have h_eval_q : evalQ q = ∑ n ∈ S, (q_fn n : ℝ) • u n := by
      dsimp only [evalQ]
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ => by simp)]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [hn]
    have h_sum_c : (c.sum fun n a => a • u n) = ∑ n ∈ S, c n • u n := rfl
    have h_diff : dist (c.sum fun n a => a • u n) (evalQ q) < ε / 2 := by
      rw [h_sum_c, h_eval_q, dist_eq_norm, ← Finset.sum_sub_distrib]
      have h_le : ‖∑ n ∈ S, (c n • u n - (q_fn n : ℝ) • u n)‖ ≤
          ∑ n ∈ S, ‖c n • u n - (q_fn n : ℝ) • u n‖ := norm_sum_le _ _
      have h_lt : ∑ n ∈ S, ‖c n • u n - (q_fn n : ℝ) • u n‖ < ε / 2 := by
        calc ∑ n ∈ S, ‖c n • u n - (q_fn n : ℝ) • u n‖
            = ∑ n ∈ S, |(q_fn n : ℝ) - c n| * ‖u n‖ := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
          _ < ∑ _n ∈ S, ε / (2 * (S.card : ℝ)) := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.ne_empty_iff_nonempty.mp hS) fun n _ => ?_
              have h1 : |(q_fn n : ℝ) - c n| * ‖u n‖ ≤
                  |(q_fn n : ℝ) - c n| * (‖u n‖ + 1) := by gcongr; linarith
              have h2 : |(q_fn n : ℝ) - c n| * (‖u n‖ + 1) <
                  (ε / (2 * (S.card : ℝ) * (‖u n‖ + 1))) * (‖u n‖ + 1) := by
                gcongr
                exact hq_fn n
              have h3 : (ε / (2 * (S.card : ℝ) * (‖u n‖ + 1))) * (‖u n‖ + 1) =
                  ε / (2 * (S.card : ℝ)) := by
                have : (‖u n‖ + 1) ≠ 0 := by positivity
                field_simp
              linarith
          _ = ε / 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              field_simp
      linarith
    exact (dist_triangle z (c.sum fun n a => a • u n) (evalQ q)).trans_lt (by linarith)

private lemma exists_countable_separating_dual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Ybar : Submodule ℝ E)
    (hy : ∃ y : ℕ → Ybar, DenseRange y) :
    ∃ G : ℕ → StrongDual ℝ E, ∀ a ∈ Ybar, ∀ b ∈ Ybar, (∀ m, G m a = G m b) → a = b := by
  obtain ⟨y, hy_dense⟩ := hy
  have hG_ex : ∀ m : ℕ, ∃ g : StrongDual ℝ E,
      ((y m).1 ≠ 0 → ‖g‖ = 1 ∧ g (y m).1 = ‖(y m).1‖) := fun m => by
    by_cases h0 : (y m).1 = 0
    · exact ⟨0, fun h => absurd h0 h⟩
    · obtain ⟨g, hg1, hg2⟩ := exists_dual_vector ℝ (y m).1 (norm_ne_zero_iff.mpr h0)
      exact ⟨g, fun _ => ⟨hg1, hg2⟩⟩
  choose G hG using hG_ex
  refine ⟨G, fun a ha b hb hab => ?_⟩
  by_contra h_ne
  let v : E := a - b
  have hv_mem : v ∈ Ybar := Ybar.sub_mem ha hb
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr h_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hGv : ∀ m, G m v = 0 := fun m => by
    simp only [v, map_sub, hab m, sub_self]
  have h_ball : ∃ m : ℕ, dist (y m) ⟨v, hv_mem⟩ < ‖v‖ / 3 := by
    have h_mem : (⟨v, hv_mem⟩ : Ybar) ∈ closure (Set.range y) := by
      rw [hy_dense.closure_range]
      exact Set.mem_univ _
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp h_mem (‖v‖ / 3) (by positivity)
    exact ⟨m, by rwa [dist_comm]⟩
  obtain ⟨m, hm⟩ := h_ball
  have hm_norm : ‖(y m).1 - v‖ < ‖v‖ / 3 := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hm
  have hym_ge : 2 * ‖v‖ / 3 < ‖(y m).1‖ := by
    have := norm_sub_norm_le v (y m).1
    rw [norm_sub_rev v (y m).1] at this
    linarith
  have hym_ne : (y m).1 ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨hG_norm, hG_val⟩ := hG m hym_ne
  have h_bound : |G m ((y m).1 - v)| ≤ ‖(y m).1 - v‖ := by
    simpa [hG_norm] using (G m).le_opNorm ((y m).1 - v)
  have h_eq : G m ((y m).1 - v) = G m (y m).1 := by
    rw [map_sub, hGv m, sub_zero]
  rw [h_eq, hG_val, abs_of_pos (by linarith)] at h_bound
  linarith

private lemma isClosed_toWeakSpace_image_submodule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Ybar : Submodule ℝ E)
    (hY_closed : IsClosed (Ybar : Set E)) :
    IsClosed (toWeakSpace ℝ E '' (Ybar : Set E)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro w hw
  let z : E := (toWeakSpace ℝ E).symm w
  have hz_not : z ∉ (Ybar : Set E) := fun hzY =>
    hw ⟨z, hzY, by simp [z]⟩
  obtain ⟨f, α, hf_lt, hfz⟩ :=
    geometric_hahn_banach_closed_point Ybar.convex hY_closed hz_not
  let U : Set (WeakSpace ℝ E) := {v | α < WeakSpace.pairing ℝ E v f}
  refine ⟨U, fun v hv ⟨y, hy, hyv⟩ => ?_, ?_, hfz⟩
  · have hfv : WeakSpace.pairing ℝ E v f = f y := by
      rw [← hyv, WeakSpace.pairing_apply_toWeakSpace_apply]
    have hv' : α < WeakSpace.pairing ℝ E v f := hv
    rw [hfv] at hv'
    exact absurd (hf_lt y hy) (not_lt.mpr hv'.le)
  · have h_cont : Continuous (fun v : WeakSpace ℝ E => WeakSpace.pairing ℝ E v f) := by
      fun_prop
    exact isOpen_lt continuous_const h_cont

/-- **Eberlein-Smulian theorem (weakly compact implies weakly sequentially compact)**:
in a real normed space `E`, every compact subset of `WeakSpace ℝ E` is sequentially compact. -/
theorem eberlein_smulian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (WeakSpace ℝ E)} (hK : IsCompact K) : IsSeqCompact K := by
  intro x hx
  let u : ℕ → E := fun n => (toWeakSpace ℝ E).symm (x n)
  let Y : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  let Ybar : Submodule ℝ E := Y.topologicalClosure
  obtain ⟨G, hG_sep⟩ :=
    exists_countable_separating_dual Ybar (exists_dense_seq_of_topologicalClosure_span u)
  have hM_ex : ∀ m : ℕ, ∃ M : ℝ, ∀ z ∈ K, G m ((toWeakSpace ℝ E).symm z) ∈ Set.Icc (-M) M := by
    intro m
    have h_cont : Continuous (fun z : WeakSpace ℝ E => WeakSpace.pairing ℝ E z (G m)) := by
      fun_prop
    have h_img_comp : IsCompact ((fun z : WeakSpace ℝ E => WeakSpace.pairing ℝ E z (G m)) '' K) :=
      hK.image h_cont
    obtain ⟨R, hR⟩ := h_img_comp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max R 0, fun z hz => ?_⟩
    have h_mem := hR ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h_mem
    have h_eq : WeakSpace.pairing ℝ E z (G m) = G m ((toWeakSpace ℝ E).symm z) := rfl
    rw [← h_eq]
    exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
  choose M hM using hM_ex
  let box : Set (ℕ → ℝ) := Set.pi Set.univ fun m => Set.Icc (-M m) (M m)
  have hbox_comp : IsCompact box := isCompact_univ_pi fun m => isCompact_Icc
  have h_seq_in_box : ∀ n : ℕ, (fun m => G m (u n)) ∈ box := fun n m _ => hM m (x n) (hx n)
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := hbox_comp.tendsto_subseq h_seq_in_box
  have h_coord_lim : ∀ m : ℕ, Tendsto (fun k => G m (u (φ k))) atTop (𝓝 (L m)) := fun m =>
    (continuous_apply m).continuousAt.tendsto.comp hφ_lim
  let S_Y : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' (Ybar : Set E)
  have hS_closed : IsClosed S_Y :=
    isClosed_toWeakSpace_image_submodule Ybar Y.isClosed_topologicalClosure
  let K₀ : Set (WeakSpace ℝ E) := K ∩ S_Y
  have hK₀_comp : IsCompact K₀ := hK.inter_right hS_closed
  have h_subseq_K₀ : ∀ k, x (φ k) ∈ K₀ := fun k =>
    ⟨hx (φ k), u (φ k), Y.le_topologicalClosure (Submodule.subset_span ⟨φ k, rfl⟩), by simp [u]⟩
  have h_cluster : ∃ x₀ ∈ K₀, MapClusterPt x₀ atTop (x ∘ φ) :=
    hK₀_comp (tendsto_principal.mpr (Eventually.of_forall h_subseq_K₀))
  obtain ⟨x₀, hx₀_K₀, hx₀_cl⟩ := h_cluster
  have h_unique_cl : ∀ x₁ ∈ K₀, ∀ F : Filter ℕ, F.NeBot → F ≤ atTop →
      MapClusterPt x₁ F (x ∘ φ) → x₁ = x₀ := by
    have hx₀_L : ∀ m : ℕ, G m ((toWeakSpace ℝ E).symm x₀) = L m := fun m => by
      have h_cont : Continuous (fun z : WeakSpace ℝ E => WeakSpace.pairing ℝ E z (G m)) := by
        fun_prop
      have hx₀_map : MapClusterPt (G m ((toWeakSpace ℝ E).symm x₀)) atTop (fun k => G m (u (φ k))) :=
        hx₀_cl.map h_cont.continuousAt le_rfl
      by_contra h_ne
      obtain ⟨U, V, hU, hV, hU_mem, hV_mem, hUV⟩ := t2_separation h_ne
      have h1 := hx₀_map.frequently (hU.mem_nhds hU_mem)
      have h2 := (h_coord_lim m) (hV.mem_nhds hV_mem)
      obtain ⟨k, hk1, hk2⟩ := (h1.and_eventually h2).exists
      exact hUV.le_bot ⟨hk1, hk2⟩
    intro x₁ hx₁_K₀ F hF_ne hF_le hx₁_cl
    have hx₁_L : ∀ m : ℕ, G m ((toWeakSpace ℝ E).symm x₁) = L m := fun m => by
      have h_cont : Continuous (fun z : WeakSpace ℝ E => WeakSpace.pairing ℝ E z (G m)) := by
        fun_prop
      have hx₁_map : MapClusterPt (G m ((toWeakSpace ℝ E).symm x₁)) F (fun k => G m (u (φ k))) :=
        hx₁_cl.map h_cont.continuousAt le_rfl
      have h_lim_F : Tendsto (fun k => G m (u (φ k))) F (𝓝 (L m)) :=
        (h_coord_lim m).mono_left hF_le
      by_contra h_ne
      obtain ⟨U, V, hU, hV, hU_mem, hV_mem, hUV⟩ := t2_separation h_ne
      have h1 := hx₁_map.frequently (hU.mem_nhds hU_mem)
      have h2 := h_lim_F (hV.mem_nhds hV_mem)
      obtain ⟨k, hk1, hk2⟩ := (h1.and_eventually h2).exists
      exact hUV.le_bot ⟨hk1, hk2⟩
    obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := hx₁_K₀.2
    obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hx₀_K₀.2
    have hy_eq : y₁ = y₀ := hG_sep y₁ hy₁_mem y₀ hy₀_mem fun m => by
      have h1 : G m y₁ = G m ((toWeakSpace ℝ E).symm x₁) := by rw [← hy₁_eq]; rfl
      have h0 : G m y₀ = G m ((toWeakSpace ℝ E).symm x₀) := by rw [← hy₀_eq]; rfl
      rw [h1, h0, hx₁_L m, hx₀_L m]
    rw [← hy₁_eq, ← hy₀_eq, hy_eq]
  refine ⟨x₀, hx₀_K₀.1, φ, hφ_mono, ?_⟩
  rw [tendsto_nhds]
  intro U hU_open hx₀_U
  by_contra h_not
  change ¬ ∀ᶠ k in atTop, x (φ k) ∈ U at h_not
  rw [Filter.not_eventually] at h_not
  let F : Filter ℕ := atTop ⊓ 𝓟 {k | x (φ k) ∉ U}
  have hF_ne : F.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs => by
    obtain ⟨k, hk_not, hk_s⟩ := (h_not.and_eventually hs).exists
    exact ⟨k, hk_s, hk_not⟩
  have hF_le : F ≤ atTop := inf_le_left
  have h_map_le : map (x ∘ φ) F ≤ 𝓟 (K₀ \ U) := by
    change Tendsto (x ∘ φ) F (𝓟 (K₀ \ U))
    rw [tendsto_principal]
    refine Filter.mem_inf_of_right ?_
    intro k hk
    exact ⟨h_subseq_K₀ k, hk⟩
  obtain ⟨x₁, hx₁_mem, hx₁_cl⟩ := (hK₀_comp.diff hU_open) h_map_le
  have hx₁_eq : x₁ = x₀ := h_unique_cl x₁ hx₁_mem.1 F hF_ne hF_le hx₁_cl
  exact hx₁_mem.2 (hx₁_eq ▸ hx₀_U)

end EberleinSmulian
