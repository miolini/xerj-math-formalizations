/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Minkowski's Second Theorem

This file formalizes Minkowski's second theorem on the successive minima of a
symmetric convex body `K` with respect to a full-rank discrete lattice `L` in a
finite-dimensional real normed space `E`.

## Main Definitions

* `MinkowskiSecond.successiveMin`: the `(i + 1)`-th successive minimum `λ_{i+1}(K, L)`,
  defined as the infimum of `r > 0` such that `r • K` contains `i + 1` linearly
  independent vectors of `L`.

## Main Results

* `MinkowskiSecond.successiveMin_pos`: `0 < successiveMin K L i` for every `i`.
* `MinkowskiSecond.successiveMin_mono`: `i ≤ j → successiveMin K L i ≤ successiveMin K L j`.
* `MinkowskiSecond.exists_successiveMin_basis`: existence of a basis `v : Basis (Fin n) ℝ E`
  with `v i ∈ L`, `v i ∈ (successiveMin K L i) • K`, and such that for any `r < successiveMin K L i`,
  every `x ∈ L ∩ (r • K)` lies in `Submodule.span ℝ (Set.range (fun j : Fin i => v ⟨j, ...⟩))`.
* `MinkowskiSecond.minkowski_second`:
  `ENNReal.ofReal (∏ i : Fin (Module.finrank ℝ E), successiveMin K L i) * μ K ≤ 2 ^ Module.finrank ℝ E * μ F`.
-/

namespace MinkowskiSecond

open MeasureTheory Filter
open scoped Pointwise Topology ENNReal

/-- The `(i + 1)`-th successive minimum of `K ⊆ E` with respect to `L : AddSubgroup E`. -/
noncomputable def successiveMin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) (L : AddSubgroup E) {n : ℕ} (i : Fin n) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ v : Fin (i.1 + 1) → E,
    LinearIndependent ℝ v ∧ ∀ j, v j ∈ L ∧ v j ∈ r • K}

/-- The Minkowski gauge `inf {r > 0 | x ∈ r • K}` of `x` with respect to `K`. -/
noncomputable def gauge {E : Type*} [SMul ℝ E] (K : Set E) (x : E) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ x ∈ r • K}

lemma gauge_nonneg {E : Type*} [SMul ℝ E] (K : Set E) (x : E) : 0 ≤ gauge K x :=
  Real.sInf_nonneg fun _ hr => hr.1.le

lemma mem_smul_of_gauge_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (h_conv : Convex ℝ K) (h0 : (0 : E) ∈ K)
    {x : E} {r : ℝ} (hr : gauge K x < r) (hne : {t : ℝ | 0 < t ∧ x ∈ t • K}.Nonempty) :
    x ∈ r • K := by
  obtain ⟨t, ⟨ht_pos, ht_mem⟩, htr⟩ := exists_lt_of_csInf_lt hne hr
  have hr_pos : 0 < r := lt_trans ht_pos htr
  rcases ht_mem with ⟨y, hy, rfl⟩
  refine ⟨(t / r) • y, ?_, ?_⟩
  · have h_eq : (t / r) • y = (1 - t / r) • (0 : E) + (t / r) • y := by simp
    rw [h_eq]
    exact h_conv h0 hy (by rw [sub_nonneg, div_le_one hr_pos]; exact htr.le) (by positivity) (by ring)
  · dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']

lemma mem_gauge_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (h_conv : Convex ℝ K) (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    {x : E} (hx : x ≠ 0) :
    0 < gauge K x ∧ x ∈ gauge K x • K := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hne : {t : ℝ | 0 < t ∧ x ∈ t • K}.Nonempty := by
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨2 * ‖x‖ / ε, by positivity, ?_⟩
    refine ⟨(ε / (2 * ‖x‖)) • x, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp [hx_pos.ne']
        _ < ε := half_lt_self hε
    · dsimp only
      rw [smul_smul]
      have : (2 * ‖x‖ / ε) * (ε / (2 * ‖x‖)) = 1 := by field_simp [hx_pos.ne', hε.ne']
      rw [this, one_smul]
  obtain ⟨R, hR⟩ := h_cpt.isBounded.subset_closedBall (0 : E)
  have h_pos : 0 < gauge K x := by
    have h_bdd : ‖x‖ / (R + 1) ≤ gauge K x := by
      refine le_csInf hne fun t ⟨ht_pos, y, hyK, hyx⟩ => ?_
      have hy_le : ‖y‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hyK
      have hR1 : 0 < R + 1 := by
        have h0R : 0 ≤ R := (norm_nonneg (0 : E)).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (interior_subset h0))
        linarith
      rw [← hyx, norm_smul, Real.norm_of_nonneg ht_pos.le]
      rw [div_le_iff₀ hR1]
      calc t * ‖y‖ ≤ t * R := mul_le_mul_of_nonneg_left hy_le ht_pos.le
        _ ≤ t * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
    have hR1 : 0 < R + 1 := by
      have h0R : 0 ≤ R := (norm_nonneg (0 : E)).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (interior_subset h0))
      linarith
    exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hx) hR1) h_bdd
  refine ⟨h_pos, ?_⟩
  have h_seq : Tendsto (fun m : ℕ => gauge K x + 1 / ((m : ℝ) + 1)) atTop (𝓝 (gauge K x)) := by
    have h1 := tendsto_const_nhds (x := gauge K x) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h1
  have h_mem_seq : ∀ m : ℕ, ∃ y ∈ K, (gauge K x + 1 / ((m : ℝ) + 1)) • y = x := fun m =>
    mem_smul_of_gauge_lt h_conv (interior_subset h0) (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]) hne
  choose y hyK hyx using h_mem_seq
  obtain ⟨y₀, hy₀K, φ, hφ_mono, hφ_lim⟩ := h_cpt.tendsto_subseq hyK
  have h_lim_smul : Tendsto (fun m => (gauge K x + 1 / ((φ m : ℝ) + 1)) • y (φ m)) atTop
      (𝓝 (gauge K x • y₀)) :=
    (h_seq.comp hφ_mono.tendsto_atTop).smul hφ_lim
  have h_const : (fun m => (gauge K x + 1 / ((φ m : ℝ) + 1)) • y (φ m)) = fun _ => x := by
    ext m; exact hyx (φ m)
  rw [h_const] at h_lim_smul
  exact ⟨y₀, hy₀K, (tendsto_const_nhds_iff.mp h_lim_smul).symm⟩

lemma gauge_le_of_mem_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ r • K) :
    gauge K x ≤ r :=
  csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨hr, hx⟩

lemma finite_inter_lattice_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : AddSubgroup E} [DiscreteTopology L] {K : Set E} (h_cpt : IsCompact K) (r : ℝ) :
    ((r • K) ∩ (L : Set E)).Finite := by
  have h_cpt_r : IsCompact (r • K) := h_cpt.smul r
  have h_disc : IsDiscrete ((L : Set E)) := by
    rw [isDiscrete_iff_discreteTopology]
    infer_instance
  exact (h_cpt_r.inter_right L.isClosed_of_discreteTopology).finite
    (h_disc.mono Set.inter_subset_right)

lemma smul_subset_smul_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (h_conv : Convex ℝ K) (h0 : (0 : E) ∈ K)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    r • K ⊆ s • K := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  refine ⟨(r / s) • y, ?_, ?_⟩
  · have h_eq : (r / s) • y = (1 - r / s) • (0 : E) + (r / s) • y := by simp
    rw [h_eq]
    exact h_conv h0 hy (by rw [sub_nonneg, div_le_one hs]; exact hrs) (by positivity) (by ring)
  · dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hs.ne']

lemma exists_min_gauge_outside_subspace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {L : AddSubgroup E} [DiscreteTopology L]
    (h_conv : Convex ℝ K) (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    (hL_span : Submodule.span ℝ (L : Set E) = ⊤)
    {V : Submodule ℝ E} (hV : V ≠ ⊤) :
    ∃ v ∈ L, v ∉ V ∧ ∀ w ∈ L, w ∉ V → gauge K v ≤ gauge K w := by
  have hw₀ : ∃ w₀ ∈ L, w₀ ∉ V := by
    by_contra h_all
    push Not at h_all
    have h_le : Submodule.span ℝ (L : Set E) ≤ V := Submodule.span_le.mpr h_all
    rw [hL_span] at h_le
    exact hV (top_unique h_le)
  obtain ⟨w₀, hw₀L, hw₀V⟩ := hw₀
  have hw₀_ne : w₀ ≠ 0 := fun h => hw₀V (h ▸ V.zero_mem)
  obtain ⟨hg₀_pos, hw₀_mem⟩ := mem_gauge_smul h_conv h_cpt h0 hw₀_ne
  let S : Set E := ((gauge K w₀ • K) ∩ (L : Set E)) ∩ (V : Set E)ᶜ
  have hS_fin : S.Finite :=
    (finite_inter_lattice_smul h_cpt (gauge K w₀)).inter_of_left _
  have hS_ne : S.Nonempty := ⟨w₀, ⟨hw₀_mem, hw₀L⟩, hw₀V⟩
  obtain ⟨v, hvS, hv_min⟩ := hS_fin.toFinset.exists_min_image (gauge K)
    (by simpa [Set.Finite.mem_toFinset] using hS_ne)
  rw [Set.Finite.mem_toFinset] at hvS
  refine ⟨v, hvS.1.2, hvS.2, fun w hwL hwV => ?_⟩
  by_cases hw_mem : w ∈ gauge K w₀ • K
  · exact hv_min w (hS_fin.mem_toFinset.mpr ⟨⟨hw_mem, hwL⟩, hwV⟩)
  · have hw_ne : w ≠ 0 := fun h => hwV (h ▸ V.zero_mem)
    obtain ⟨hgw_pos, hw_smul⟩ := mem_gauge_smul h_conv h_cpt h0 hw_ne
    have h_le : gauge K w₀ ≤ gauge K w := by
      by_contra h_lt
      push Not at h_lt
      exact hw_mem (smul_subset_smul_of_le h_conv (interior_subset h0) hgw_pos h_lt.le hw_smul)
    exact (hv_min w₀ (hS_fin.mem_toFinset.mpr ⟨⟨hw₀_mem, hw₀L⟩, hw₀V⟩)).trans h_le

noncomputable def greedyVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (L : AddSubgroup E) [DiscreteTopology L]
    (h_conv : Convex ℝ K) (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    (hL_span : Submodule.span ℝ (L : Set E) = ⊤) : ℕ → E
  | k =>
    let V := Submodule.span ℝ (Set.range fun j : Fin k =>
      greedyVec K L h_conv h_cpt h0 hL_span j.1)
    if hV : V = ⊤ then 0
    else Classical.choose (exists_min_gauge_outside_subspace h_conv h_cpt h0 hL_span hV)

lemma greedyVec_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K : Set E} {L : AddSubgroup E} [DiscreteTopology L]
    (h_conv : Convex ℝ K) (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    (hL_span : Submodule.span ℝ (L : Set E) = ⊤)
    {k : ℕ} (hk : k < Module.finrank ℝ E) :
    let v := greedyVec K L h_conv h_cpt h0 hL_span
    let V := Submodule.span ℝ (Set.range fun j : Fin k => v j.1)
    v k ∈ L ∧ v k ∉ V ∧ ∀ w ∈ L, w ∉ V → gauge K (v k) ≤ gauge K w := by
  dsimp only
  set v := greedyVec K L h_conv h_cpt h0 hL_span
  set V := Submodule.span ℝ (Set.range fun j : Fin k => v j.1)
  have hV_ne : V ≠ ⊤ := by
    intro htop
    have h_le : Module.finrank ℝ ↥V ≤ k := by
      have h1 : (Set.range fun j : Fin k => v j.1).finrank ℝ ≤ k := by
        simpa using finrank_range_le_card (R := ℝ) (fun j : Fin k => v j.1)
      exact h1
    rw [htop, finrank_top] at h_le
    omega
  have h_def : v k = Classical.choose
      (exists_min_gauge_outside_subspace h_conv h_cpt h0 hL_span hV_ne) := by
    change greedyVec K L h_conv h_cpt h0 hL_span k = _
    rw [greedyVec]
    exact dite_eq_right_of_eq_false (eq_false hV_ne)
  rw [h_def]
  exact Classical.choose_spec (exists_min_gauge_outside_subspace h_conv h_cpt h0 hL_span hV_ne)

lemma greedyVec_linearIndependent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K : Set E} {L : AddSubgroup E} [DiscreteTopology L]
    (h_conv : Convex ℝ K) (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    (hL_span : Submodule.span ℝ (L : Set E) = ⊤) :
    ∀ k ≤ Module.finrank ℝ E,
      LinearIndependent ℝ (fun j : Fin k => greedyVec K L h_conv h_cpt h0 hL_span j.1) := by
  intro k hk
  induction k with
  | zero => exact linearIndependent_empty_type
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    have hk_lt : k < Module.finrank ℝ E := hk
    have h_spec := greedyVec_spec h_conv h_cpt h0 hL_span hk_lt
    have h_eq : (fun j : Fin (k + 1) => greedyVec K L h_conv h_cpt h0 hL_span j.1) =
        Fin.snoc (fun j : Fin k => greedyVec K L h_conv h_cpt h0 hL_span j.1)
          (greedyVec K L h_conv h_cpt h0 hL_span k) := by
      ext j
      refine Fin.lastCases (by simp) (fun j => by simp) j
    rw [h_eq, linearIndependent_finSnoc]
    exact ⟨ih', h_spec.2.1⟩

lemma gauge_greedyVec_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K : Set E} {L : AddSubgroup E} [DiscreteTopology L]
    (h_conv : Convex ℝ K) (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    (hL_span : Submodule.span ℝ (L : Set E) = ⊤)
    {i j : ℕ} (hij : i ≤ j) (hj : j < Module.finrank ℝ E) :
    gauge K (greedyVec K L h_conv h_cpt h0 hL_span i) ≤
      gauge K (greedyVec K L h_conv h_cpt h0 hL_span j) := by
  have hi_spec := greedyVec_spec h_conv h_cpt h0 hL_span (lt_of_le_of_lt hij hj)
  have hj_spec := greedyVec_spec h_conv h_cpt h0 hL_span hj
  refine hi_spec.2.2 _ hj_spec.1 ?_
  intro hmem
  apply hj_spec.2.1
  have h_le : Submodule.span ℝ (Set.range fun m : Fin i =>
      greedyVec K L h_conv h_cpt h0 hL_span m.1) ≤
      Submodule.span ℝ (Set.range fun m : Fin j =>
      greedyVec K L h_conv h_cpt h0 hL_span m.1) := by
    refine Submodule.span_mono ?_
    rintro x ⟨m, rfl⟩
    exact ⟨⟨m.1, lt_of_lt_of_le m.2 hij⟩, rfl⟩
  exact h_le hmem

lemma gauge_greedyVec_eq_successiveMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K : Set E} {L : AddSubgroup E} [DiscreteTopology L]
    (h_conv : Convex ℝ K) (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    (hL_span : Submodule.span ℝ (L : Set E) = ⊤)
    (i : Fin (Module.finrank ℝ E)) :
    gauge K (greedyVec K L h_conv h_cpt h0 hL_span i.1) = successiveMin K L i := by
  set v := greedyVec K L h_conv h_cpt h0 hL_span
  set r := gauge K (v i.1)
  have hi_spec := greedyVec_spec h_conv h_cpt h0 hL_span i.2
  have hi_ne : v i.1 ≠ 0 := fun h => hi_spec.2.1 (by dsimp only [v] at h; rw [h]; exact Submodule.zero_mem _)
  obtain ⟨hr_pos, hvi_mem⟩ := mem_gauge_smul h_conv h_cpt h0 hi_ne
  have hr_in_set : r ∈ {t : ℝ | 0 < t ∧ ∃ w : Fin (i.1 + 1) → E,
      LinearIndependent ℝ w ∧ ∀ j, w j ∈ L ∧ w j ∈ t • K} := by
    refine ⟨hr_pos, fun j : Fin (i.1 + 1) => v j.1, ?_, fun j => ?_⟩
    · exact greedyVec_linearIndependent h_conv h_cpt h0 hL_span (i.1 + 1) i.2
    · have hj_lt : j.1 < Module.finrank ℝ E := lt_of_lt_of_le j.2 i.2
      have hj_spec := greedyVec_spec h_conv h_cpt h0 hL_span hj_lt
      have hj_ne : v j.1 ≠ 0 := fun h => hj_spec.2.1 (by dsimp only [v] at h; rw [h]; exact Submodule.zero_mem _)
      obtain ⟨hgj_pos, hvj_mem⟩ := mem_gauge_smul h_conv h_cpt h0 hj_ne
      have h_le : gauge K (v j.1) ≤ r :=
        gauge_greedyVec_mono h_conv h_cpt h0 hL_span (Nat.lt_succ_iff.mp j.2) i.2
      exact ⟨hj_spec.1, smul_subset_smul_of_le h_conv (interior_subset h0) hgj_pos h_le hvj_mem⟩
  refine le_antisymm ?_ (csInf_le ⟨0, fun _ h => h.1.le⟩ hr_in_set)
  refine le_csInf ⟨r, hr_in_set⟩ ?_
  rintro t ⟨ht_pos, w, hw_indep, hw_mem⟩
  have h_exists_not_mem : ∃ j : Fin (i.1 + 1),
      w j ∉ Submodule.span ℝ (Set.range fun m : Fin i.1 => v m.1) := by
    by_contra h_all
    push Not at h_all
    have h_le : Submodule.span ℝ (Set.range w) ≤
        Submodule.span ℝ (Set.range fun m : Fin i.1 => v m.1) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr h_all)
    have h_fr1 : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = i.1 + 1 := by
      rw [finrank_span_eq_card hw_indep, Fintype.card_fin]
    have h_fr2 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun m : Fin i.1 => v m.1)) ≤ i.1 := by
      have h1 : (Set.range fun m : Fin i.1 => v m.1).finrank ℝ ≤ i.1 := by
        simpa using finrank_range_le_card (R := ℝ) (fun m : Fin i.1 => v m.1)
      exact h1
    have h_fr_le := Submodule.finrank_mono h_le
    omega
  obtain ⟨j, hj_not_mem⟩ := h_exists_not_mem
  have h_le_gj : r ≤ gauge K (w j) := hi_spec.2.2 (w j) (hw_mem j).1 hj_not_mem
  exact h_le_gj.trans (gauge_le_of_mem_smul ht_pos (hw_mem j).2)

lemma successiveMin_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K : Set E} {L : AddSubgroup E} [DiscreteTopology L]
    (h_conv : Convex ℝ K) (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    (hL_span : Submodule.span ℝ (L : Set E) = ⊤)
    (i : Fin (Module.finrank ℝ E)) :
    0 < successiveMin K L i := by
  rw [← gauge_greedyVec_eq_successiveMin h_conv h_cpt h0 hL_span i]
  have hi_spec := greedyVec_spec h_conv h_cpt h0 hL_span i.2
  have hi_ne : greedyVec K L h_conv h_cpt h0 hL_span i.1 ≠ 0 :=
    fun h => hi_spec.2.1 (h ▸ Submodule.zero_mem _)
  exact (mem_gauge_smul h_conv h_cpt h0 hi_ne).1

lemma successiveMin_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K : Set E} {L : AddSubgroup E} [DiscreteTopology L]
    (h_conv : Convex ℝ K) (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    (hL_span : Submodule.span ℝ (L : Set E) = ⊤)
    {i j : Fin (Module.finrank ℝ E)} (hij : i ≤ j) :
    successiveMin K L i ≤ successiveMin K L j := by
  rw [← gauge_greedyVec_eq_successiveMin h_conv h_cpt h0 hL_span i,
    ← gauge_greedyVec_eq_successiveMin h_conv h_cpt h0 hL_span j]
  exact gauge_greedyVec_mono h_conv h_cpt h0 hL_span hij j.2

lemma exists_successiveMin_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K : Set E} {L : AddSubgroup E} [DiscreteTopology L]
    (h_conv : Convex ℝ K) (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    (hL_span : Submodule.span ℝ (L : Set E) = ⊤) :
    ∃ v : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      (∀ i, v i ∈ L) ∧
      (∀ i, v i ∈ successiveMin K L i • K) ∧
      (∀ i (r : ℝ), 0 ≤ r → r < successiveMin K L i → ∀ x ∈ L, x ∈ r • K →
        x ∈ Submodule.span ℝ (Set.range fun j : Fin i.1 =>
          v ⟨j.1, lt_trans j.2 i.2⟩)) := by
  set n := Module.finrank ℝ E
  set g := greedyVec K L h_conv h_cpt h0 hL_span
  have h_indep : LinearIndependent ℝ (fun i : Fin n => g i.1) :=
    greedyVec_linearIndependent h_conv h_cpt h0 hL_span n le_rfl
  have h_span : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin n => g i.1) := by
    rw [top_le_iff]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card h_indep, Fintype.card_fin]
  refine ⟨Module.Basis.mk h_indep h_span, ?_, ?_, ?_⟩
  · intro i
    simpa [Module.Basis.coe_mk] using (greedyVec_spec h_conv h_cpt h0 hL_span i.2).1
  · intro i
    have hi_spec := greedyVec_spec h_conv h_cpt h0 hL_span i.2
    have hi_ne : g i.1 ≠ 0 := fun h => hi_spec.2.1 (by dsimp only [g] at h; rw [h]; exact Submodule.zero_mem _)
    have h_mem := (mem_gauge_smul h_conv h_cpt h0 hi_ne).2
    rw [gauge_greedyVec_eq_successiveMin h_conv h_cpt h0 hL_span i] at h_mem
    simpa [Module.Basis.coe_mk] using h_mem
  · intro i r hr0 hr x hxL hxK
    by_contra hx_not
    have hi_spec := greedyVec_spec h_conv h_cpt h0 hL_span i.2
    have hx_not' : x ∉ Submodule.span ℝ (Set.range fun j : Fin i.1 => g j.1) := by
      simpa [Module.Basis.coe_mk] using hx_not
    have h_le := hi_spec.2.2 x hxL hx_not'
    rw [gauge_greedyVec_eq_successiveMin h_conv h_cpt h0 hL_span i] at h_le
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · have hx_ne : x ≠ 0 := fun h => hx_not' (h ▸ Submodule.zero_mem _)
      rcases hxK with ⟨y, _, hyx⟩
      exact hx_ne (by simpa using hyx.symm)
    · exact not_le_of_gt hr (h_le.trans (gauge_le_of_mem_smul hr_pos hxK))

section VolumeLemmas

lemma convex_smul_subset_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (h_conv : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r • K ⊆ interior K := by
  rintro _ ⟨x, hxK, rfl⟩
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  let f : E → E := fun z => (1 - r) • z + r • x
  have hf_open : IsOpenMap f := by
    have h_eq : f = (fun y => y + r • x) ∘ (fun z => (1 - r) • z) := rfl
    rw [h_eq]
    exact (Homeomorph.addRight (r • x)).isOpenMap.comp
      ((Homeomorph.smulOfNeZero (1 - r) h1r).isOpenMap)
  have hU_open : IsOpen (f '' interior K) := hf_open _ isOpen_interior
  have hU_sub : f '' interior K ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact h_conv (interior_subset hz) hxK (by linarith) hr0.le (by ring)
  have h_mem : r • x ∈ f '' interior K := ⟨0, h0, by simp [f]⟩
  exact interior_maximal hU_sub hU_open h_mem

lemma measure_interior_eq_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {K : Set E} (h_conv : Convex ℝ K) (h0 : (0 : E) ∈ interior K) :
    μ (interior K) = μ K := by
  refine le_antisymm (measure_mono interior_subset) ?_
  have h_le : ∀ m : ℕ, ENNReal.ofReal ((1 - 1 / ((m : ℝ) + 2)) ^ Module.finrank ℝ E) * μ K ≤
      μ (interior K) := by
    intro m
    set r : ℝ := 1 - 1 / ((m : ℝ) + 2)
    have hr0 : 0 < r := by
      have : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    have hr1 : r < 1 := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    have h_sub : r • K ⊆ interior K := convex_smul_subset_interior h_conv h0 hr0 hr1
    calc ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ K
        = μ (r • K) := (Measure.addHaar_smul_of_nonneg μ hr0.le K).symm
      _ ≤ μ (interior K) := measure_mono h_sub
  have h_lim : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 - 1 / ((m : ℝ) + 2)) ^ Module.finrank ℝ E) * μ K)
      atTop (𝓝 (1 * μ K)) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [sub_zero] at h1
    have h2 : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 - 1 / ((m : ℝ) + 2)) ^ Module.finrank ℝ E))
        atTop (𝓝 1) := by
      have h_pow : Tendsto (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2)) ^ Module.finrank ℝ E)
          atTop (𝓝 (1 ^ Module.finrank ℝ E)) := h1.pow (Module.finrank ℝ E)
      rw [one_pow] at h_pow
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_pow
    by_cases htop : μ K = ⊤
    · simp only [htop]
      have h_ev : ∀ᶠ m : ℕ in atTop,
          ENNReal.ofReal ((1 - 1 / ((m : ℝ) + 2)) ^ Module.finrank ℝ E) ≠ 0 := by
        filter_upwards with m
        have hr0 : 0 < 1 - 1 / ((m : ℝ) + 2) := by
          have : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        exact (ENNReal.ofReal_pos.mpr (pow_pos hr0 _)).ne'
      have h_const : ∀ᶠ m : ℕ in atTop,
          ENNReal.ofReal ((1 - 1 / ((m : ℝ) + 2)) ^ Module.finrank ℝ E) * ⊤ = ⊤ := by
        filter_upwards [h_ev] with m hm
        exact ENNReal.mul_top hm
      rw [ENNReal.mul_top one_ne_zero]
      exact tendsto_const_nhds.congr' (h_const.mono fun m hm => hm.symm)
    · exact ENNReal.Tendsto.mul_const h2 (Or.inr htop)
  rw [one_mul] at h_lim
  exact le_of_tendsto h_lim (Eventually.of_forall h_le)

noncomputable def splitEquiv (n k : ℕ) (hk : k ≤ n) :
    (Fin n → ℝ) ≃L[ℝ] (Fin k → ℝ) × (Fin (n - k) → ℝ) where
  toFun x := (fun i => x ⟨i.1, lt_of_lt_of_le i.2 hk⟩, fun j => x ⟨k + j.1, by omega⟩)
  invFun p i := if hi : i.1 < k then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k, by have := i.2; omega⟩
  map_add' x y := by ext <;> rfl
  map_smul' c x := by ext <;> rfl
  left_inv x := by
    ext i
    dsimp only
    split_ifs with hi
    · rfl
    · apply congrArg x; ext; dsimp; have := i.2; omega
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [i.2]
    · dsimp only
      have h_not : ¬ (k + j.1 < k) := by omega
      rw [dite_eq_right_of_eq_false (eq_false h_not)]
      apply congrArg p.2; ext; dsimp; omega
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun i => by
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceDIte]; fun_prop
    · simp only [hi, ↓reduceDIte]; fun_prop

lemma splitEquiv_measurePreserving (n k : ℕ) (hk : k ≤ n) :
    MeasurePreserving (splitEquiv n k hk) volume volume := by
  let eL : {i : Fin n // i.1 < k} ≃ Fin k :=
    ⟨fun i => ⟨i.1.1, i.2⟩,
     fun i => ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, i.2⟩,
     fun i => by ext; rfl,
     fun i => by ext; rfl⟩
  let eR : {i : Fin n // ¬ i.1 < k} ≃ Fin (n - k) :=
    ⟨fun j => ⟨j.1.1 - k, by have := j.1.2; have := j.2; omega⟩,
     fun j => ⟨⟨k + j.1, by omega⟩, by dsimp; omega⟩,
     fun j => by ext; dsimp; have := j.2; omega,
     fun j => by ext; dsimp; omega⟩
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun i => i.1 < k))
      volume (volume.prod volume) :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun i => i.1 < k)
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) eL)
      volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) eL
  have h3 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (n - k) => ℝ) eR)
      volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (n - k) => ℝ) eR
  have h_comp : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR) ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun i => i.1 < k))
      volume volume :=
    (h2.prod h3).comp h1
  convert h_comp using 1
  ext x j
  · simp [splitEquiv, eL, MeasurableEquiv.prodCongr, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft, Equiv.piCongrLeft', eq_rec_constant]
  · simp [splitEquiv, eR, MeasurableEquiv.prodCongr, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft, Equiv.piCongrLeft', eq_rec_constant]

noncomputable def quotSet {n : ℕ} (K : Set (Fin n → ℝ)) (L : AddSubgroup (Fin n → ℝ)) (t : ℝ) :
    Set (Fin n → ℝ) :=
  ⋃ l : L, (fun x => (l : Fin n → ℝ) + x) '' (t • interior K)

lemma isOpen_quotSet {n : ℕ} (K : Set (Fin n → ℝ)) (L : AddSubgroup (Fin n → ℝ))
    {t : ℝ} (ht : t ≠ 0) :
    IsOpen (quotSet K L t) := by
  refine isOpen_iUnion fun l => ?_
  exact (Homeomorph.addLeft (l : Fin n → ℝ)).isOpenMap _
    ((Homeomorph.smulOfNeZero t ht).isOpenMap _ isOpen_interior)

lemma quotSet_invariant {n : ℕ} (K : Set (Fin n → ℝ)) (L : AddSubgroup (Fin n → ℝ)) (t : ℝ)
    (l : L) :
    (fun x => l +ᵥ x) ⁻¹' quotSet K L t = quotSet K L t := by
  ext x
  change (l : Fin n → ℝ) + x ∈ quotSet K L t ↔ x ∈ quotSet K L t
  simp only [quotSet, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨l', y, hy, h_eq⟩
    refine ⟨l' - l, y, hy, ?_⟩
    simp only [AddSubgroup.coe_sub]
    calc (l' : Fin n → ℝ) - (l : Fin n → ℝ) + y
        = ((l' : Fin n → ℝ) + y) - (l : Fin n → ℝ) := by abel
      _ = ((l : Fin n → ℝ) + x) - (l : Fin n → ℝ) := by rw [h_eq]
      _ = x := by abel
  · rintro ⟨l', y, hy, h_eq⟩
    refine ⟨l + l', y, hy, ?_⟩
    simp only [AddSubgroup.coe_add]
    rw [← h_eq]
    abel

noncomputable def quotVol {n : ℕ} (K : Set (Fin n → ℝ)) (L : AddSubgroup (Fin n → ℝ))
    (F : Set (Fin n → ℝ)) (t : ℝ) : ℝ≥0∞ :=
  volume (quotSet K L t ∩ F)

lemma quotVol_le_volume {n : ℕ} (K : Set (Fin n → ℝ)) (L : AddSubgroup (Fin n → ℝ))
    (F : Set (Fin n → ℝ)) (t : ℝ) :
    quotVol K L F t ≤ volume F :=
  measure_mono Set.inter_subset_right

lemma quotVol_mono {n : ℕ} {K : Set (Fin n → ℝ)} (h_conv : Convex ℝ K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) (L : AddSubgroup (Fin n → ℝ)) (F : Set (Fin n → ℝ))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    quotVol K L F s ≤ quotVol K L F t := by
  refine measure_mono (Set.inter_subset_inter_left F ?_)
  refine Set.iUnion_mono fun l => Set.image_mono ?_
  exact smul_subset_smul_of_le h_conv.interior h0 hs hst

lemma quotVol_tendsto_left {n : ℕ} {K : Set (Fin n → ℝ)} (h_conv : Convex ℝ K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) (L : AddSubgroup (Fin n → ℝ)) (F : Set (Fin n → ℝ))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ => quotVol K L F (t * (1 - 1 / ((m : ℝ) + 2)))) atTop
      (𝓝 (quotVol K L F t)) := by
  have h_eq : quotSet K L t ∩ F =
      ⋃ m : ℕ, quotSet K L (t * (1 - 1 / ((m : ℝ) + 2))) ∩ F := by
    refine le_antisymm ?_ ?_
    · rintro p ⟨hp, hpF⟩
      simp only [quotSet, Set.mem_iUnion, Set.mem_image] at hp
      obtain ⟨l, x, ⟨y, hy_int, rfl⟩, rfl⟩ := hp
      have h_lim : Tendsto (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2))⁻¹ • y) atTop (𝓝 y) := by
        have h1 : Tendsto (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2))⁻¹) atTop (𝓝 ((1 : ℝ) - 0)⁻¹) := by
          refine Tendsto.inv₀ (tendsto_const_nhds.sub ?_) (by norm_num)
          exact tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.smul (tendsto_const_nhds (x := y))
      obtain ⟨m, hm⟩ := (h_lim.eventually (isOpen_interior.mem_nhds hy_int)).exists
      refine Set.mem_iUnion.mpr ⟨m, ⟨?_, hpF⟩⟩
      simp only [quotSet, Set.mem_iUnion, Set.mem_image]
      refine ⟨l, (t * (1 - 1 / ((m : ℝ) + 2))) • ((1 - 1 / ((m : ℝ) + 2))⁻¹ • y),
        ⟨_, hm, rfl⟩, ?_⟩
      have hr0 : (1 - 1 / ((m : ℝ) + 2)) ≠ 0 := by
        have : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hr0, mul_one]
    · refine Set.iUnion_subset fun m => Set.inter_subset_inter_left F ?_
      refine Set.iUnion_mono fun l => Set.image_mono ?_
      have hr0 : 0 < 1 - 1 / ((m : ℝ) + 2) := by
        have : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      have hr1 : 1 - 1 / ((m : ℝ) + 2) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
        linarith
      exact smul_subset_smul_of_le h_conv.interior h0 (mul_pos ht hr0)
        (mul_le_of_le_one_right ht.le hr1)
  rw [quotVol, h_eq]
  refine tendsto_measure_iUnion_atTop ?_
  intro m₁ m₂ hm
  refine Set.inter_subset_inter_left F (Set.iUnion_mono fun l => Set.image_mono ?_)
  have hr1 : 0 < 1 - 1 / ((m₁ : ℝ) + 2) := by
    have : (1 : ℝ) / ((m₁ : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hle : 1 - 1 / ((m₁ : ℝ) + 2) ≤ 1 - 1 / ((m₂ : ℝ) + 2) := by
    gcongr
  exact smul_subset_smul_of_le h_conv.interior h0 (mul_pos ht hr1) (mul_le_mul_of_nonneg_left hle ht.le)

lemma quotVol_eq_of_k_zero {n : ℕ} {K : Set (Fin n → ℝ)}
    {L : AddSubgroup (Fin n → ℝ)} [Countable L] {F : Set (Fin n → ℝ)}
    (fund : IsAddFundamentalDomain L F volume)
    {t : ℝ} (ht : 0 < t)
    (h_sep : ∀ p ∈ t • interior K, ∀ q ∈ t • interior K, p - q ∈ L → p = q) :
    quotVol K L F t = ENNReal.ofReal (t ^ n) * volume (interior K) := by
  have h_disj : Pairwise fun l₁ l₂ : L => Disjoint
      (l₁ +ᵥ (t • interior K)) (l₂ +ᵥ (t • interior K)) := by
    intro l₁ l₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
    apply hne
    change (l₁ : Fin n → ℝ) + p = x at hpx
    change (l₂ : Fin n → ℝ) + q = x at hqx
    have hpq : p - q = (l₂ : Fin n → ℝ) - (l₁ : Fin n → ℝ) := by
      calc p - q = ((l₁ : Fin n → ℝ) + p) - ((l₂ : Fin n → ℝ) + q) +
            ((l₂ : Fin n → ℝ) - (l₁ : Fin n → ℝ)) := by abel
        _ = x - x + ((l₂ : Fin n → ℝ) - (l₁ : Fin n → ℝ)) := by rw [hpx, hqx]
        _ = (l₂ : Fin n → ℝ) - (l₁ : Fin n → ℝ) := by abel
    have hL : p - q ∈ L := by rw [hpq]; exact L.sub_mem l₂.2 l₁.2
    have heq := h_sep p hp q hq hL
    have : (l₂ : Fin n → ℝ) - (l₁ : Fin n → ℝ) = 0 := by rw [← hpq, heq, sub_self]
    exact Subtype.ext (sub_eq_zero.mp this).symm
  have h_union : quotSet K L t = ⋃ l : L, (l +ᵥ (t • interior K)) := by
    ext x
    simp only [quotSet, Set.mem_iUnion, Set.mem_image, Set.mem_vadd_set]
    rfl
  have h_null_piece : ∀ l : L,
      NullMeasurableSet ((l +ᵥ (t • interior K)) ∩ F) volume :=
    fun l =>
      ((Homeomorph.addLeft (l : Fin n → ℝ)).isOpenMap _
        ((Homeomorph.smulOfNeZero t ht.ne').isOpenMap _ isOpen_interior)).measurableSet.nullMeasurableSet.inter
        fund.nullMeasurableSet
  have h_aedisj : Pairwise fun l₁ l₂ : L => AEDisjoint volume
      ((l₁ +ᵥ (t • interior K)) ∩ F) ((l₂ +ᵥ (t • interior K)) ∩ F) :=
    fun _ _ hne => (h_disj hne).mono Set.inter_subset_left Set.inter_subset_left |>.aedisjoint
  have h_sum : quotVol K L F t = ∑' l : L, volume ((l +ᵥ (t • interior K)) ∩ F) := by
    rw [quotVol, h_union, Set.iUnion_inter]
    exact measure_iUnion₀ h_aedisj h_null_piece
  rw [h_sum, ← fund.measure_eq_tsum (t • interior K)]
  have h_vol := Measure.addHaar_smul_of_nonneg (volume : Measure (Fin n → ℝ)) ht.le (interior K)
  simpa [Module.finrank_fin_fun] using h_vol

lemma quotVol_scaling {n : ℕ} {K : Set (Fin n → ℝ)} (h_conv : Convex ℝ K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {L : AddSubgroup (Fin n → ℝ)} [DiscreteTopology L] [Countable L]
    (hL_basis : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ L)
    {F : Set (Fin n → ℝ)} (fund : IsAddFundamentalDomain L F volume)
    {k : ℕ} (hk : k ≤ n) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (h_sep : ∀ p ∈ t • interior K, ∀ q ∈ t • interior K, p - q ∈ L →
      ∀ j : Fin n, k ≤ j.1 → (p - q) j = 0) :
    ENNReal.ofReal ((t / s) ^ (n - k)) * quotVol K L F s ≤ quotVol K L F t := by
  let e := splitEquiv n k hk
  have he_mp : MeasurePreserving e volume volume := splitEquiv_measurePreserving n k hk
  let Lk : Submodule ℤ (Fin k → ℝ) :=
    { carrier := {x : Fin k → ℝ | e.symm (x, 0) ∈ L}
      zero_mem' := by
        change e.symm (0, 0) ∈ L
        rw [show ((0 : Fin k → ℝ), (0 : Fin (n - k) → ℝ)) = 0 from rfl, map_zero]
        exact L.zero_mem
      add_mem' := fun {a b} ha hb => by
        change e.symm (a + b, 0) ∈ L
        rw [show (a + b, (0 : Fin (n - k) → ℝ)) = (a, 0) + (b, 0) by simp, map_add]
        exact L.add_mem ha hb
      smul_mem' := fun c {x} hx => by
        change e.symm (c • x, 0) ∈ L
        rw [show (c • x, (0 : Fin (n - k) → ℝ)) = c • (x, 0) by simp, map_zsmul]
        exact L.zsmul_mem hx c }
  have hLk_disc : DiscreteTopology Lk := by
    let f : Lk → L := fun x => ⟨e.symm (x.1, 0), x.2⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 : e.symm (a.1, 0) = e.symm (b.1, 0) := congrArg Subtype.val hab
      exact Subtype.ext (congrArg Prod.fst (e.symm.injective h1))
    have hf_cont : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      exact e.symm.continuous.comp (Continuous.prodMk continuous_subtypeVal continuous_const)
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    convert (isOpen_discrete {f a}).preimage hf_cont
    ext b
    simp [hf_inj.eq_iff]
  have hLk_span : Submodule.span ℝ (Lk : Set (Fin k → ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = ∑ i : Fin k, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    change e.symm (Pi.single i (1 : ℝ), 0) ∈ L
    have h_eq : e.symm (Pi.single i (1 : ℝ), 0) = Pi.single ⟨i.1, lt_of_lt_of_le i.2 hk⟩ (1 : ℝ) := by
      ext j
      change (if hj : j.1 < k then Pi.single (M := fun _ => ℝ) i (1 : ℝ) ⟨j.1, hj⟩ else 0) =
        Pi.single (M := fun _ => ℝ) ⟨i.1, lt_of_lt_of_le i.2 hk⟩ (1 : ℝ) j
      split_ifs with hj
      · simp [Pi.single_apply, Fin.ext_iff]
      · simp [Pi.single_apply, Fin.ext_iff]
        omega
    rw [h_eq]
    exact hL_basis _
  have : DiscreteTopology Lk := hLk_disc
  have : IsZLattice ℝ Lk := ⟨hLk_span⟩
  let bk := Module.Free.chooseBasis ℤ Lk
  let Dk := ZSpan.fundamentalDomain (bk.ofZLatticeBasis ℝ)
  have fund_k : IsAddFundamentalDomain Lk Dk volume := ZLattice.isAddFundamentalDomain bk volume
  have hDk_meas : MeasurableSet Dk := ZSpan.fundamentalDomain_measurableSet (bk.ofZLatticeBasis ℝ)
  let B : ℝ → Set ((Fin k → ℝ) × (Fin (n - k) → ℝ)) :=
    fun r => {p | p.1 ∈ Dk ∧ ∃ l : Lk, e.symm (p.1 + l.1, p.2) ∈ r • interior K}
  have hB_meas : ∀ r : ℝ, r ≠ 0 → MeasurableSet (B r) := by
    intro r hr
    have h_eq : B r = (Dk ×ˢ Set.univ) ∩
        ⋃ l : Lk, (fun p : (Fin k → ℝ) × (Fin (n - k) → ℝ) => e.symm (p.1 + l.1, p.2)) ⁻¹'
          (r • interior K) := by
      ext p; simp [B]
    rw [h_eq]
    refine (hDk_meas.prod MeasurableSet.univ).inter (MeasurableSet.iUnion fun l => ?_)
    refine IsOpen.measurableSet ?_
    exact ((Homeomorph.smulOfNeZero r hr).isOpenMap _ isOpen_interior).preimage
      (e.symm.continuous.comp (Continuous.prodMk (continuous_fst.add continuous_const) continuous_snd))
  have h_vol_B : ∀ r : ℝ, 0 < r → r ≤ t → quotVol K L F r = volume (B r) := by
    intro r hr hrt
    let B' : Set (Fin n → ℝ) := e ⁻¹' B r
    have hB'_meas : MeasurableSet B' := (hB_meas r hr.ne').preimage e.continuous.measurable
    have h_pre_B : volume (B r) = volume B' :=
      (he_mp.measure_preimage (hB_meas r hr.ne').nullMeasurableSet).symm
    have h_tsum : volume B' = ∑' l : L, volume ((l +ᵥ B') ∩ F) := fund.measure_eq_tsum B'
    have h_aedisj : Pairwise fun l₁ l₂ : L => AEDisjoint volume
        ((l₁ +ᵥ B') ∩ F) ((l₂ +ᵥ B') ∩ F) := by
      intro l₁ l₂ hne
      rw [AEDisjoint]
      have h_sub_inter : (l₁ +ᵥ B') ∩ F ∩ ((l₂ +ᵥ B') ∩ F) ⊆ (l₁ +ᵥ B') ∩ (l₂ +ᵥ B') :=
        fun _ h => ⟨h.1.1, h.2.1⟩
      refine measure_mono_null h_sub_inter ?_
      by_cases hm : ∃ m : Lk, (l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ) = e.symm (m.1, 0)
      · obtain ⟨m, hm_eq⟩ := hm
        have hm_ne : (-m : Lk) ≠ 0 := by
          intro h0m
          have hm0 : m = 0 := neg_eq_zero.mp h0m
          rw [hm0, ZeroMemClass.coe_zero] at hm_eq
          have h_diff0 : (l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ) = 0 := by
            rw [hm_eq]; change e.symm 0 = 0; exact map_zero e.symm
          exact hne (Subtype.ext (sub_eq_zero.mp h_diff0))
        have h_sub_D : (l₁ +ᵥ B') ∩ (l₂ +ᵥ B') ⊆
            (l₁ : Fin n → ℝ) +ᵥ (e ⁻¹' ((Dk ∩ ((-m) +ᵥ Dk)) ×ˢ Set.univ)) := by
          intro p ⟨hp1, hp2⟩
          rcases hp1 with ⟨q₁, hq1, hq1_eq⟩
          rcases hp2 with ⟨q₂, hq2, hq2_eq⟩
          change p ∈ (l₁ : Fin n → ℝ) +ᵥ _
          refine ⟨q₁, ?_, hq1_eq⟩
          change e q₁ ∈ (Dk ∩ ((-m) +ᵥ Dk)) ×ˢ Set.univ
          refine ⟨⟨hq1.1, ?_⟩, Set.mem_univ _⟩
          refine ⟨(e q₂).1, hq2.1, ?_⟩
          change (-m : Fin k → ℝ) + (e q₂).1 = (e q₁).1
          have hq_diff : q₁ - q₂ = -((l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ)) := by
            have : (l₂ : Fin n → ℝ) + q₂ = (l₁ : Fin n → ℝ) + q₁ := hq2_eq.trans hq1_eq.symm
            calc q₁ - q₂ = ((l₁ : Fin n → ℝ) + q₁) - ((l₂ : Fin n → ℝ) + q₂) -
                  ((l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ)) := by abel
              _ = -((l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ)) := by rw [this, sub_self, zero_sub]
          have he_diff : e q₁ - e q₂ = (-m.1, 0) := by
            rw [← map_sub, hq_diff, hm_eq, ← map_neg]
            simp
          have he1 : (e q₁).1 - (e q₂).1 = -m.1 := congrArg Prod.fst he_diff
          calc (-m : Fin k → ℝ) + (e q₂).1 = (e q₂).1 + (-m.1) := by abel
            _ = (e q₁).1 := by rw [← he1]; abel
        refine measure_mono_null h_sub_D ?_
        have h_vadd_eq : (l₁ : Fin n → ℝ) +ᵥ (e ⁻¹' ((Dk ∩ ((-m) +ᵥ Dk)) ×ˢ Set.univ)) =
            (fun x => -(l₁ : Fin n → ℝ) + x) ⁻¹' (e ⁻¹' ((Dk ∩ ((-m) +ᵥ Dk)) ×ˢ Set.univ)) := by
          ext x; simp only [Set.mem_vadd_set, Set.mem_preimage]
          constructor
          · rintro ⟨y, hy, h_eq⟩
            exact (show -(l₁ : Fin n → ℝ) + x = y by
              change (l₁ : Fin n → ℝ) + y = x at h_eq; rw [← h_eq]; abel) ▸ hy
          · intro hx
            exact ⟨-(l₁ : Fin n → ℝ) + x, hx, by change (l₁ : Fin n → ℝ) + (-(l₁ : Fin n → ℝ) + x) = x; abel⟩
        rw [h_vadd_eq, measure_preimage_add]
        have h_pre_null : volume (e ⁻¹' ((Dk ∩ ((-m) +ᵥ Dk)) ×ˢ Set.univ)) =
            volume ((Dk ∩ ((-m) +ᵥ Dk)) ×ˢ Set.univ) :=
          he_mp.measure_preimage
            ((hDk_meas.inter (hDk_meas.const_vadd _)).prod MeasurableSet.univ).nullMeasurableSet
        rw [h_pre_null, Measure.volume_eq_prod, Measure.prod_prod]
        have h_disj_k : volume (Dk ∩ ((-m) +ᵥ Dk)) = 0 := by
          have h_ae_disj : AEDisjoint volume ((0 : Lk) +ᵥ Dk) ((-m : Lk) +ᵥ Dk) :=
            fund_k.pairwise_aedisjoint_of_ac Measure.AbsolutelyContinuous.rfl hm_ne.symm
          rw [zero_vadd] at h_ae_disj
          exact h_ae_disj.eq
        rw [h_disj_k, zero_mul]
      · have h_empty : (l₁ +ᵥ B') ∩ (l₂ +ᵥ B') = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro p ⟨⟨q₁, hq1, hq1_eq⟩, ⟨q₂, hq2, hq2_eq⟩⟩
          obtain ⟨m₁, hm₁⟩ := hq1.2
          obtain ⟨m₂, hm₂⟩ := hq2.2
          let r₁ := e.symm ((e q₁).1 + m₁.1, (e q₁).2)
          let r₂ := e.symm ((e q₂).1 + m₂.1, (e q₂).2)
          have hr₁_t : r₁ ∈ t • interior K :=
            smul_subset_smul_of_le h_conv.interior h0 hr hrt hm₁
          have hr₂_t : r₂ ∈ t • interior K :=
            smul_subset_smul_of_le h_conv.interior h0 hr hrt hm₂
          have h_diff_L : r₁ - r₂ ∈ L := by
            have h1 : r₁ = q₁ + e.symm (m₁.1, 0) := by
              apply e.injective
              rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
              ext i <;> simp
            have h2 : r₂ = q₂ + e.symm (m₂.1, 0) := by
              apply e.injective
              rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
              ext i <;> simp
            have hq_diff : q₁ - q₂ = (l₂ : Fin n → ℝ) - (l₁ : Fin n → ℝ) := by
              have h_eq : (l₁ : Fin n → ℝ) + q₁ = (l₂ : Fin n → ℝ) + q₂ := hq1_eq.trans hq2_eq.symm
              calc q₁ - q₂ = ((l₁ : Fin n → ℝ) + q₁) - ((l₂ : Fin n → ℝ) + q₂) +
                    ((l₂ : Fin n → ℝ) - (l₁ : Fin n → ℝ)) := by abel
                _ = (l₂ : Fin n → ℝ) - (l₁ : Fin n → ℝ) := by rw [h_eq, sub_self, zero_add]
            have h_eq_r : r₁ - r₂ = ((l₂ : Fin n → ℝ) - (l₁ : Fin n → ℝ)) +
                (e.symm (m₁.1, 0) - e.symm (m₂.1, 0)) := by
              rw [h1, h2, ← hq_diff]; abel
            rw [h_eq_r]
            exact L.add_mem (L.sub_mem l₂.2 l₁.2) (L.sub_mem m₁.2 m₂.2)
          have h_zero_tail := h_sep r₁ hr₁_t r₂ hr₂_t h_diff_L
          have hy_eq : (e q₁).2 = (e q₂).2 := by
            ext j
            have hj := h_zero_tail ⟨k + j.1, by omega⟩ (by simp)
            have hj1 : (e r₁).2 j = r₁ ⟨k + j.1, by omega⟩ := rfl
            have hj2 : (e r₂).2 j = r₂ ⟨k + j.1, by omega⟩ := rfl
            have he1 : (e r₁).2 = (e q₁).2 := by simp [r₁]
            have he2 : (e r₂).2 = (e q₂).2 := by simp [r₂]
            rw [← he1, ← he2, hj1, hj2]
            exact sub_eq_zero.mp hj
          have hl_mem : (e q₂).1 - (e q₁).1 ∈ Lk := by
            change e.symm ((e q₂).1 - (e q₁).1, 0) ∈ L
            have h_eq_l : e.symm ((e q₂).1 - (e q₁).1, 0) = (l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ) := by
              apply e.injective
              have hq_diff : q₂ - q₁ = (l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ) := by
                have h_eq : (l₁ : Fin n → ℝ) + q₁ = (l₂ : Fin n → ℝ) + q₂ := hq1_eq.trans hq2_eq.symm
                calc q₂ - q₁ = ((l₂ : Fin n → ℝ) + q₂) - ((l₁ : Fin n → ℝ) + q₁) +
                      ((l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ)) := by abel
                  _ = (l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ) := by rw [h_eq, sub_self, zero_add]
              rw [e.apply_symm_apply, ← hq_diff, map_sub]
              ext i
              · simp
              · simp [hy_eq]
            rw [h_eq_l]
            exact L.sub_mem l₁.2 l₂.2
          apply hm
          refine ⟨⟨(e q₂).1 - (e q₁).1, hl_mem⟩, ?_⟩
          apply e.injective
          have hq_diff : q₂ - q₁ = (l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ) := by
            have h_eq : (l₁ : Fin n → ℝ) + q₁ = (l₂ : Fin n → ℝ) + q₂ := hq1_eq.trans hq2_eq.symm
            calc q₂ - q₁ = ((l₂ : Fin n → ℝ) + q₂) - ((l₁ : Fin n → ℝ) + q₁) +
                  ((l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ)) := by abel
              _ = (l₁ : Fin n → ℝ) - (l₂ : Fin n → ℝ) := by rw [h_eq, sub_self, zero_add]
          rw [e.apply_symm_apply, ← hq_diff, map_sub]
          ext i <;> simp [hy_eq]
        rw [h_empty, measure_empty]
    have h_ae_union : (⋃ l : L, l +ᵥ B') =ᵐ[volume] quotSet K L r := by
      have h_sub : (⋃ l : L, l +ᵥ B') ⊆ quotSet K L r := by
        rintro p hp
        simp only [Set.mem_iUnion, Set.mem_vadd_set] at hp
        obtain ⟨l, q, hq, rfl⟩ := hp
        obtain ⟨m, hm⟩ := hq.2
        simp only [quotSet, Set.mem_iUnion, Set.mem_image]
        refine ⟨l - ⟨e.symm (m.1, 0), m.2⟩, e.symm ((e q).1 + m.1, (e q).2), hm, ?_⟩
        have hm_eq : e.symm ((e q).1 + m.1, (e q).2) = q + e.symm (m.1, 0) := by
          apply e.injective; rw [map_add, e.apply_symm_apply, e.apply_symm_apply]; ext i <;> simp
        simp only [AddSubgroup.coe_sub]
        rw [hm_eq]
        change ((l : Fin n → ℝ) - e.symm (m.1, 0)) + (q + e.symm (m.1, 0)) = (l : Fin n → ℝ) + q
        abel
      have h_null_diff : volume (quotSet K L r \ ⋃ l : L, l +ᵥ B') = 0 := by
        let N : Set (Fin k → ℝ) := Set.univ \ ⋃ m : Lk, m +ᵥ Dk
        have hN_null : volume N = 0 := by
          have h_ae : (⋃ m : Lk, m +ᵥ Dk) =ᵐ[volume] Set.univ := fund_k.iUnion_vadd_ae_eq
          have h_ae' : volume {x | ¬ (x ∈ ⋃ m : Lk, m +ᵥ Dk ↔ x ∈ (Set.univ : Set (Fin k → ℝ)))} = 0 :=
            ae_iff.mp h_ae
          refine measure_mono_null (fun x hx => ?_) h_ae'
          simp [N] at hx
          simp [hx]
        have h_diff_sub : quotSet K L r \ ⋃ l : L, l +ᵥ B' ⊆
            ⋃ l : L, l +ᵥ (e ⁻¹' (N ×ˢ Set.univ)) := by
          intro p ⟨hp_q, hp_not⟩
          simp only [quotSet, Set.mem_iUnion, Set.mem_image] at hp_q
          obtain ⟨l₀, q, hq, hq_eq⟩ := hp_q
          by_cases hx : (e q).1 ∈ ⋃ m : Lk, m +ᵥ Dk
          · exfalso; apply hp_not
            simp only [Set.mem_iUnion, Set.mem_vadd_set] at hx ⊢
            obtain ⟨m, d, hd, hmd⟩ := hx
            change (m : Fin k → ℝ) + d = (e q).1 at hmd
            refine ⟨l₀ + ⟨e.symm (m.1, 0), m.2⟩, e.symm (d, (e q).2), ?_, ?_⟩
            · refine ⟨by simpa using hd, ⟨m, ?_⟩⟩
              have h_eq_d : (d + m.1, (e q).2) = e q := by
                ext i
                · change d i + m.1 i = (e q).1 i
                  rw [add_comm, ← hmd]; rfl
                · rfl
              simpa [h_eq_d] using hq
            · change (l₀ : Fin n → ℝ) + e.symm (m.1, 0) + e.symm (d, (e q).2) = p
              have h_eq_q : e.symm (m.1, 0) + e.symm (d, (e q).2) = q := by
                rw [← map_add]; apply e.injective; rw [e.apply_symm_apply]
                ext i
                · change m.1 i + d i = (e q).1 i
                  rw [← hmd]; rfl
                · simp
              rw [add_assoc, h_eq_q, hq_eq]
          · simp only [Set.mem_iUnion, Set.mem_vadd_set]
            refine ⟨l₀, q, ?_, hq_eq⟩
            exact ⟨⟨Set.mem_univ _, hx⟩, Set.mem_univ _⟩
        refine measure_mono_null h_diff_sub (measure_iUnion_null fun l => ?_)
        have h_vadd_eq : l +ᵥ (e ⁻¹' (N ×ˢ Set.univ)) =
            (fun x => -(l : Fin n → ℝ) + x) ⁻¹' (e ⁻¹' (N ×ˢ Set.univ)) := by
          ext x; simp only [Set.mem_vadd_set, Set.mem_preimage]
          constructor
          · rintro ⟨y, hy, h_eq⟩
            exact (show -(l : Fin n → ℝ) + x = y by
              change (l : Fin n → ℝ) + y = x at h_eq; rw [← h_eq]; abel) ▸ hy
          · intro hx
            exact ⟨-(l : Fin n → ℝ) + x, hx, by change (l : Fin n → ℝ) + (-(l : Fin n → ℝ) + x) = x; abel⟩
        rw [h_vadd_eq, measure_preimage_add]
        have h_pre_null : volume (e ⁻¹' (N ×ˢ Set.univ)) = volume (N ×ˢ Set.univ) :=
          he_mp.measure_preimage
            ((MeasurableSet.univ.diff (MeasurableSet.iUnion fun m => hDk_meas.const_vadd _)).prod
              MeasurableSet.univ).nullMeasurableSet
        rw [h_pre_null, Measure.volume_eq_prod, Measure.prod_prod, hN_null, zero_mul]
      refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) h_null_diff)
      simp only [Set.mem_ofPred_eq] at hx
      by_cases h1 : x ∈ quotSet K L r
      · refine ⟨h1, fun h2 => hx ⟨fun _ => h1, fun _ => h2⟩⟩
      · exfalso; apply hx; constructor <;> intro h
        · exact absurd (h_sub h) h1
        · exact absurd h h1
    rw [h_pre_B, h_tsum]
    have h_union_eq : volume ((⋃ l : L, l +ᵥ B') ∩ F) = volume (quotSet K L r ∩ F) :=
      measure_congr (h_ae_union.mono fun x hx => by simp only [Set.mem_inter_iff]; rw [hx])
    rw [Set.iUnion_inter] at h_union_eq
    rw [quotVol, ← h_union_eq]
    exact measure_iUnion₀ h_aedisj fun l =>
      (hB'_meas.const_vadd _).nullMeasurableSet.inter fund.nullMeasurableSet
  -- Now Tonelli + fiber scaling!
  have h_tonelli : ∀ r : ℝ, 0 < r → r ≤ t →
      quotVol K L F r = ∫⁻ y : Fin (n - k) → ℝ,
        volume {x : Fin k → ℝ | (x, y) ∈ B r} ∂volume := by
    intro r hr hrt
    rw [h_vol_B r hr hrt, Measure.volume_eq_prod, Measure.prod_apply_symm (hB_meas r hr.ne')]
    rfl
  rw [h_tonelli s hs hst, h_tonelli t (lt_of_lt_of_le hs hst) le_rfl]
  have h_fiber : ∀ y : Fin (n - k) → ℝ,
      volume {x : Fin k → ℝ | (x, y) ∈ B s} ≤
      volume {x : Fin k → ℝ | (x, (t / s) • y) ∈ B t} := by
    intro y
    let Sy : Set (Fin k → ℝ) := {x | e.symm (x, y) ∈ s • interior K}
    let Ty : Set (Fin k → ℝ) := {x | e.symm (x, (t / s) • y) ∈ t • interior K}
    by_cases hSy_ne : Sy.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hSy_ne
      let v₀ : Fin k → ℝ := (t / s - 1) • x₀
      have h_sub_fib : (fun x => v₀ + x) '' Sy ⊆ Ty := by
        rintro _ ⟨x, hx, rfl⟩
        change e.symm (v₀ + x, (t / s) • y) ∈ t • interior K
        have ht_pos : 0 < t := lt_of_lt_of_le hs hst
        rcases hx with ⟨a, ha, hax⟩
        rcases hx₀ with ⟨a₀, ha₀, ha₀x⟩
        have h_comb : (s / t) • a + (1 - s / t) • a₀ ∈ interior K :=
          h_conv.interior ha ha₀ (by positivity) (by rw [sub_nonneg, div_le_one ht_pos]; exact hst)
            (by ring)
        refine ⟨(s / t) • a + (1 - s / t) • a₀, h_comb, ?_⟩
        apply e.injective
        have ha_eq : e a = s⁻¹ • (x, y) := by
          have : s • a = e.symm (x, y) := hax
          calc e a = e (s⁻¹ • (s • a)) := by rw [inv_smul_smul₀ hs.ne']
            _ = s⁻¹ • e (e.symm (x, y)) := by rw [map_smul, this]
            _ = s⁻¹ • (x, y) := by rw [e.apply_symm_apply]
        have ha₀_eq : e a₀ = s⁻¹ • (x₀, y) := by
          have : s • a₀ = e.symm (x₀, y) := ha₀x
          calc e a₀ = e (s⁻¹ • (s • a₀)) := by rw [inv_smul_smul₀ hs.ne']
            _ = s⁻¹ • e (e.symm (x₀, y)) := by rw [map_smul, this]
            _ = s⁻¹ • (x₀, y) := by rw [e.apply_symm_apply]
        rw [map_smul, map_add, map_smul, map_smul, ha_eq, ha₀_eq, e.apply_symm_apply]
        ext i
        · simp [v₀]; field_simp [hs.ne', ht_pos.ne']; ring
        · simp; field_simp [hs.ne', ht_pos.ne']
      have h_Bs_eq : {x : Fin k → ℝ | (x, y) ∈ B s} =
          (⋃ l : Lk, (-l : Lk) +ᵥ Sy) ∩ Dk := by
        ext x
        simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_vadd_set, Sy]
        constructor
        · rintro ⟨hxD, l, hl⟩
          refine ⟨⟨l, x + l.1, hl, ?_⟩, hxD⟩
          change -(l : Fin k → ℝ) + (x + l.1) = x; abel
        · rintro ⟨⟨l, x', hx', h_eq⟩, hxD⟩
          refine ⟨hxD, l, ?_⟩
          change -(l : Fin k → ℝ) + x' = x at h_eq
          have : x + l.1 = x' := by
            calc x + l.1 = (-(l : Fin k → ℝ) + x') + l.1 := by rw [h_eq]
              _ = x' := by abel
          rwa [this]
      have h_Bt_eq : {x : Fin k → ℝ | (x, (t / s) • y) ∈ B t} =
          (⋃ l : Lk, (-l : Lk) +ᵥ Ty) ∩ Dk := by
        ext x
        simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_vadd_set, Ty]
        constructor
        · rintro ⟨hxD, l, hl⟩
          refine ⟨⟨l, x + l.1, hl, ?_⟩, hxD⟩
          change -(l : Fin k → ℝ) + (x + l.1) = x; abel
        · rintro ⟨⟨l, x', hx', h_eq⟩, hxD⟩
          refine ⟨hxD, l, ?_⟩
          change -(l : Fin k → ℝ) + x' = x at h_eq
          have : x + l.1 = x' := by
            calc x + l.1 = (-(l : Fin k → ℝ) + x') + l.1 := by rw [h_eq]
              _ = x' := by abel
          rwa [this]
      rw [h_Bs_eq, h_Bt_eq]
      let U := ⋃ l : Lk, (-l : Lk) +ᵥ Sy
      have hU_meas : MeasurableSet U := by
        refine MeasurableSet.iUnion fun l => IsOpen.measurableSet ?_
        exact (Homeomorph.addLeft (-l : Fin k → ℝ)).isOpenMap _
          (((Homeomorph.smulOfNeZero s hs.ne').isOpenMap _ isOpen_interior).preimage
            (e.symm.continuous.comp (Continuous.prodMk continuous_id continuous_const)))
      have hU_inv : ∀ l : Lk, (fun x => l +ᵥ x) ⁻¹' U = U := by
        intro l
        ext x
        simp only [U, Set.mem_preimage, Set.mem_iUnion, Set.mem_vadd_set]
        constructor
        · rintro ⟨l', x', hx', h_eq⟩
          refine ⟨l' + l, x', hx', ?_⟩
          change -(l'.1 + l.1) + x' = x
          change -l'.1 + x' = l.1 + x at h_eq
          calc -(l'.1 + l.1) + x' = (-l'.1 + x') - l.1 := by abel
            _ = (l.1 + x) - l.1 := by rw [h_eq]
            _ = x := by abel
        · rintro ⟨l', x', hx', h_eq⟩
          refine ⟨l' - l, x', hx', ?_⟩
          change -(l'.1 - l.1) + x' = l.1 + x
          change -l'.1 + x' = x at h_eq
          calc -(l'.1 - l.1) + x' = (-l'.1 + x') + l.1 := by abel
            _ = x + l.1 := by rw [h_eq]
            _ = l.1 + x := by abel
      have fund_k_shift : IsAddFundamentalDomain Lk ((-v₀) +ᵥ Dk) volume := by
        have h_pre_Dk : (fun x : Fin k → ℝ => v₀ + x) ⁻¹' Dk = (-v₀) +ᵥ Dk := by
          ext x; simp only [Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add]
          constructor
          · intro hx; exact ⟨v₀ + x, hx, by abel⟩
          · rintro ⟨y, hy, hyx⟩; exact (show v₀ + x = y by rw [← hyx]; abel) ▸ hy
        rw [← h_pre_Dk]
        exact fund_k.preimage_of_equiv (measurePreserving_add_left volume v₀).quasiMeasurePreserving
          Function.bijective_id (fun l x => by change v₀ + (l.1 + x) = l.1 + (v₀ + x); abel)
      have : VAddInvariantMeasure Lk (Fin k → ℝ) volume :=
        ⟨fun c s _ => measure_preimage_add volume (c : Fin k → ℝ) s⟩
      have h_eq1 : volume (U ∩ Dk) = volume (U ∩ ((-v₀) +ᵥ Dk)) :=
        fund_k.measure_set_eq fund_k_shift hU_meas hU_inv
      have h_eq2 : volume (U ∩ ((-v₀) +ᵥ Dk)) = volume ((v₀ +ᵥ U) ∩ Dk) := by
        have h_pre : (fun x : Fin k → ℝ => v₀ + x) ⁻¹' ((v₀ +ᵥ U) ∩ Dk) = U ∩ ((-v₀) +ᵥ Dk) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_vadd_set, vadd_eq_add]
          constructor
          · rintro ⟨⟨u, hu, hu_eq⟩, hxD⟩
            exact ⟨(add_left_cancel hu_eq) ▸ hu, v₀ + x, hxD, by abel⟩
          · rintro ⟨hxU, d, hd, hd_eq⟩
            refine ⟨⟨x, hxU, rfl⟩, ?_⟩
            have h_eq_d : v₀ + x = d := by
              calc v₀ + x = v₀ + (-v₀ + d) := by rw [hd_eq]
                _ = d := by abel
            rwa [h_eq_d]
        rw [← h_pre, measure_preimage_add]
      have h_sub_U : v₀ +ᵥ U ⊆ ⋃ l : Lk, (-l : Lk) +ᵥ Ty := by
        rintro _ ⟨x, hx, rfl⟩
        simp only [U, Set.mem_iUnion, Set.mem_vadd_set] at hx ⊢
        obtain ⟨l, x', hx', rfl⟩ := hx
        refine ⟨l, v₀ + x', h_sub_fib ⟨x', hx', rfl⟩, ?_⟩
        change -l.1 + (v₀ + x') = v₀ + (-l.1 + x')
        abel
      rw [h_eq1, h_eq2]
      exact measure_mono (Set.inter_subset_inter_left Dk h_sub_U)
    · have h_empty : {x : Fin k → ℝ | (x, y) ∈ B s} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨_, l, hl⟩
        exact hSy_ne ⟨x + l.1, hl⟩
      rw [h_empty, measure_empty]
      exact bot_le
  have ht_pos : 0 < t := lt_of_lt_of_le hs hst
  have h_le_int : ∫⁻ y : Fin (n - k) → ℝ, volume {x : Fin k → ℝ | (x, y) ∈ B s} ∂volume ≤
      ∫⁻ y : Fin (n - k) → ℝ, volume {x : Fin k → ℝ | (x, (t / s) • y) ∈ B t} ∂volume :=
    lintegral_mono h_fiber
  have h_map : Measure.map (fun y : Fin (n - k) → ℝ => (t / s) • y) volume =
      ENNReal.ofReal ((s / t) ^ (n - k)) • volume := by
    ext S hS
    rw [Measure.map_apply (by fun_prop) hS, smul_apply, smul_eq_mul]
    have h_pre : (fun y : Fin (n - k) → ℝ => (t / s) • y) ⁻¹' S = (s / t) • S := by
      rw [Set.preimage_smul₀ (div_pos ht_pos hs).ne', inv_div]
    rw [h_pre, Measure.addHaar_smul_of_nonneg (volume : Measure (Fin (n - k) → ℝ)) (by positivity)]
    simp
  have h_meas_g : Measurable fun y : Fin (n - k) → ℝ => volume {x : Fin k → ℝ | (x, y) ∈ B t} :=
    measurable_measure_prodMk_right (hB_meas t ht_pos.ne')
  have h_change : ∫⁻ y : Fin (n - k) → ℝ, volume {x : Fin k → ℝ | (x, (t / s) • y) ∈ B t} ∂volume =
      ENNReal.ofReal ((s / t) ^ (n - k)) *
        ∫⁻ y' : Fin (n - k) → ℝ, volume {x : Fin k → ℝ | (x, y') ∈ B t} ∂volume := by
    rw [← lintegral_map h_meas_g (by fun_prop), h_map, lintegral_smul_measure, smul_eq_mul]
  calc ENNReal.ofReal ((t / s) ^ (n - k)) *
        ∫⁻ y : Fin (n - k) → ℝ, volume {x : Fin k → ℝ | (x, y) ∈ B s} ∂volume
      ≤ ENNReal.ofReal ((t / s) ^ (n - k)) *
          (ENNReal.ofReal ((s / t) ^ (n - k)) *
            ∫⁻ y' : Fin (n - k) → ℝ, volume {x : Fin k → ℝ | (x, y') ∈ B t} ∂volume) := by
        gcongr; exact h_le_int.trans_eq h_change
    _ = (ENNReal.ofReal ((t / s) ^ (n - k)) * ENNReal.ofReal ((s / t) ^ (n - k))) *
          ∫⁻ y' : Fin (n - k) → ℝ, volume {x : Fin k → ℝ | (x, y') ∈ B t} ∂volume := by
        rw [mul_assoc]
    _ = ∫⁻ y' : Fin (n - k) → ℝ, volume {x : Fin k → ℝ | (x, y') ∈ B t} ∂volume := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
          show (t / s) * (s / t) = 1 by field_simp [ht_pos.ne', hs.ne'],
          one_pow, ENNReal.ofReal_one, one_mul]

lemma diff_mem_two_mul_K {n : ℕ} {K : Set (Fin n → ℝ)}
    (h_symm : ∀ x ∈ K, -x ∈ K) (h_conv : Convex ℝ K)
    {t : ℝ} (_ht : 0 < t) {p q : Fin n → ℝ}
    (hp : p ∈ t • interior K) (hq : q ∈ t • interior K) :
    p - q ∈ (2 * t) • K := by
  rcases hp with ⟨a, ha, rfl⟩
  rcases hq with ⟨b, hb, rfl⟩
  refine ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-b),
    h_conv (interior_subset ha) (h_symm b (interior_subset hb)) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  dsimp only
  rw [smul_add, smul_smul, smul_smul, smul_neg]
  have h_half : 2 * t * (1 / 2) = t := by ring
  rw [h_half]
  abel

lemma minkowski_second_pi {n : ℕ}
    {K : Set (Fin n → ℝ)} (h_symm : ∀ x ∈ K, -x ∈ K) (h_conv : Convex ℝ K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {L : AddSubgroup (Fin n → ℝ)} [DiscreteTopology L] [Countable L]
    (hL_basis : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ L)
    {F : Set (Fin n → ℝ)} (fund : IsAddFundamentalDomain L F volume)
    (lam : Fin n → ℝ) (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : Monotone lam)
    (hlam_sep : ∀ (i : Fin n) (r : ℝ), 0 ≤ r → r < lam i → ∀ x ∈ L, x ∈ r • K →
      ∀ j : Fin n, i.1 ≤ j.1 → x j = 0) :
    ENNReal.ofReal (∏ i : Fin n, lam i) * volume K ≤ 2 ^ n * volume F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul, pow_zero]
    have h_sub : Subsingleton L := by
      refine ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
    have h_univ : volume (Set.univ : Set (Fin 0 → ℝ)) = volume F := by
      have h_tsum := fund.measure_eq_tsum (Set.univ : Set (Fin 0 → ℝ))
      rw [tsum_eq_single (0 : L) (fun b hb => absurd (Subsingleton.elim b 0) hb)] at h_tsum
      simpa using h_tsum
    exact (measure_mono (Set.subset_univ K)).trans_eq h_univ
  · have h_ind : ∀ (k : ℕ) (hk : k < n),
        ENNReal.ofReal ((∏ i : Fin (k + 1), (lam ⟨i.1, by omega⟩ / 2)) *
          (lam ⟨k, hk⟩ / 2) ^ (n - (k + 1))) * volume (interior K) ≤
          quotVol K L F (lam ⟨k, hk⟩ / 2) := by
      intro k hk
      induction k with
      | zero =>
        have h_approx : ∀ m : ℕ,
            ENNReal.ofReal ((lam ⟨0, hk⟩ / 2 * (1 - 1 / ((m : ℝ) + 2))) ^ n) * volume (interior K) ≤
              quotVol K L F (lam ⟨0, hk⟩ / 2) := by
          intro m
          set r : ℝ := lam ⟨0, hk⟩ / 2 * (1 - 1 / ((m : ℝ) + 2))
          have hr_pos : 0 < r := by
            have h1 : (0 : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by
              have : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
              linarith
            exact mul_pos (half_pos (hlam_pos ⟨0, hk⟩)) h1
          have hr_le : r ≤ lam ⟨0, hk⟩ / 2 := by
            have h1 : 1 - 1 / ((m : ℝ) + 2) ≤ 1 := by
              have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
              linarith
            exact mul_le_of_le_one_right (half_pos (hlam_pos ⟨0, hk⟩)).le h1
          have h_sep : ∀ p ∈ r • interior K, ∀ q ∈ r • interior K, p - q ∈ L → p = q := by
            intro p hp q hq hpq
            have h2r : 2 * r < lam ⟨0, hk⟩ := by
              have h1 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
                have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
                linarith
              calc 2 * r = lam ⟨0, hk⟩ * (1 - 1 / ((m : ℝ) + 2)) := by dsimp [r]; ring
                _ < lam ⟨0, hk⟩ * 1 := mul_lt_mul_of_pos_left h1 (hlam_pos ⟨0, hk⟩)
                _ = lam ⟨0, hk⟩ := mul_one _
            have h_mem := diff_mem_two_mul_K h_symm h_conv hr_pos hp hq
            have h_zero := hlam_sep ⟨0, hk⟩ (2 * r) (by positivity) h2r (p - q) hpq h_mem
            exact sub_eq_zero.mp (funext fun j => h_zero j (Nat.zero_le _))
          rw [← quotVol_eq_of_k_zero fund hr_pos h_sep]
          exact quotVol_mono h_conv h0 L F hr_pos hr_le
        have h_lim : Tendsto (fun m : ℕ =>
            ENNReal.ofReal ((lam ⟨0, hk⟩ / 2 * (1 - 1 / ((m : ℝ) + 2))) ^ n) * volume (interior K))
            atTop (𝓝 (ENNReal.ofReal ((lam ⟨0, hk⟩ / 2) ^ n) * volume (interior K))) := by
          have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
            simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
          have h2 : Tendsto (fun m : ℕ => (lam ⟨0, hk⟩ / 2 * (1 - 1 / ((m : ℝ) + 2))) ^ n)
              atTop (𝓝 ((lam ⟨0, hk⟩ / 2) ^ n)) := by
            simpa using (tendsto_const_nhds.mul h1).pow n
          have h3 : Tendsto (fun m : ℕ =>
              ENNReal.ofReal ((lam ⟨0, hk⟩ / 2 * (1 - 1 / ((m : ℝ) + 2))) ^ n))
              atTop (𝓝 (ENNReal.ofReal ((lam ⟨0, hk⟩ / 2) ^ n))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
          by_cases htop : volume (interior K) = ⊤
          · simp only [htop]
            have h_ev : ∀ᶠ m : ℕ in atTop,
                ENNReal.ofReal ((lam ⟨0, hk⟩ / 2 * (1 - 1 / ((m : ℝ) + 2))) ^ n) ≠ 0 := by
              filter_upwards with m
              have h1' : (0 : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by
                have : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
                linarith
              exact (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos (half_pos (hlam_pos ⟨0, hk⟩)) h1') _)).ne'
            have h_ne0 : ENNReal.ofReal ((lam ⟨0, hk⟩ / 2) ^ n) ≠ 0 :=
              (ENNReal.ofReal_pos.mpr (pow_pos (half_pos (hlam_pos ⟨0, hk⟩)) _)).ne'
            rw [ENNReal.mul_top h_ne0]
            exact tendsto_const_nhds.congr' (h_ev.mono fun m hm => (ENNReal.mul_top hm).symm)
          · exact ENNReal.Tendsto.mul_const h3 (Or.inr htop)
        have h_le_n : ENNReal.ofReal ((lam ⟨0, hk⟩ / 2) ^ n) * volume (interior K) ≤
            quotVol K L F (lam ⟨0, hk⟩ / 2) :=
          le_of_tendsto h_lim (Eventually.of_forall h_approx)
        have h_pow_eq : (∏ i : Fin 1, lam ⟨i.1, by omega⟩ / 2) * (lam ⟨0, hk⟩ / 2) ^ (n - 1) =
            (lam ⟨0, hk⟩ / 2) ^ n := by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, Finset.prod_singleton]
          rw [← pow_succ']
          congr 1; omega
        simpa only [Nat.zero_add, h_pow_eq] using h_le_n
      | succ k ih =>
        have hk_lt : k < n := by omega
        have ih' := ih hk_lt
        set s : ℝ := lam ⟨k, hk_lt⟩ / 2
        set t : ℝ := lam ⟨k + 1, hk⟩ / 2
        have hs_pos : 0 < s := half_pos (hlam_pos ⟨k, hk_lt⟩)
        have ht_pos : 0 < t := half_pos (hlam_pos ⟨k + 1, hk⟩)
        have hst : s ≤ t := by
          dsimp [s, t]
          gcongr
          exact hlam_mono (Fin.mk_le_mk.mpr (Nat.le_succ k))
        have h_scale : ENNReal.ofReal ((t / s) ^ (n - (k + 1))) * quotVol K L F s ≤
            quotVol K L F t := by
          rcases eq_or_lt_of_le hst with h_eq | h_lt
          · rw [h_eq, div_self ht_pos.ne', one_pow, ENNReal.ofReal_one, one_mul]
          · have h_approx : ∀ᶠ m : ℕ in atTop,
                ENNReal.ofReal (((t * (1 - 1 / ((m : ℝ) + 2))) / s) ^ (n - (k + 1))) *
                  quotVol K L F s ≤ quotVol K L F t := by
              have h_lim_m : Tendsto (fun m : ℕ => t * (1 - 1 / ((m : ℝ) + 2))) atTop (𝓝 t) := by
                have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
                  simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
                    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
                simpa using tendsto_const_nhds.mul h1
              filter_upwards [h_lim_m.eventually (Ioi_mem_nhds h_lt)] with m hm
              set r : ℝ := t * (1 - 1 / ((m : ℝ) + 2))
              have hsr : s ≤ r := hm.le
              have hr_lt : r < t := by
                have h1 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
                  have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
                  linarith
                calc r = t * (1 - 1 / ((m : ℝ) + 2)) := rfl
                  _ < t * 1 := mul_lt_mul_of_pos_left h1 ht_pos
                  _ = t := mul_one _
              have h_sep : ∀ p ∈ r • interior K, ∀ q ∈ r • interior K, p - q ∈ L →
                  ∀ j : Fin n, k + 1 ≤ j.1 → (p - q) j = 0 := by
                intro p hp q hq hpq j hj
                have h2r : 2 * r < lam ⟨k + 1, hk⟩ := by
                  dsimp [t] at hr_lt; linarith
                have h_mem := diff_mem_two_mul_K h_symm h_conv (lt_of_lt_of_le hs_pos hsr) hp hq
                exact hlam_sep ⟨k + 1, hk⟩ (2 * r) (mul_nonneg (by norm_num) (lt_of_lt_of_le hs_pos hsr).le)
                  h2r (p - q) hpq h_mem j hj
              have h_sc := quotVol_scaling h_conv h0 hL_basis fund (Nat.le_of_lt hk) hs_pos hsr h_sep
              exact h_sc.trans (quotVol_mono h_conv h0 L F (lt_of_lt_of_le hs_pos hsr) hr_lt.le)
            have h_lim : Tendsto (fun m : ℕ =>
                ENNReal.ofReal (((t * (1 - 1 / ((m : ℝ) + 2))) / s) ^ (n - (k + 1))) *
                  quotVol K L F s)
                atTop (𝓝 (ENNReal.ofReal ((t / s) ^ (n - (k + 1))) * quotVol K L F s)) := by
              have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
                simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
                  ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
              have h2 : Tendsto (fun m : ℕ => ((t * (1 - 1 / ((m : ℝ) + 2))) / s) ^ (n - (k + 1)))
                  atTop (𝓝 ((t / s) ^ (n - (k + 1)))) := by
                simpa using (((tendsto_const_nhds.mul h1).div_const s)).pow (n - (k + 1))
              have h3 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
              by_cases htop : quotVol K L F s = ⊤
              · simp only [htop]
                have h_ev : ∀ᶠ m : ℕ in atTop,
                    ENNReal.ofReal (((t * (1 - 1 / ((m : ℝ) + 2))) / s) ^ (n - (k + 1))) ≠ 0 := by
                  filter_upwards with m
                  have h1' : (0 : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by
                    have : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
                    linarith
                  exact (ENNReal.ofReal_pos.mpr
                    (pow_pos (div_pos (mul_pos ht_pos h1') hs_pos) _)).ne'
                have h_ne0 : ENNReal.ofReal ((t / s) ^ (n - (k + 1))) ≠ 0 :=
                  (ENNReal.ofReal_pos.mpr (pow_pos (div_pos ht_pos hs_pos) _)).ne'
                rw [ENNReal.mul_top h_ne0]
                exact tendsto_const_nhds.congr' (h_ev.mono fun m hm => (ENNReal.mul_top hm).symm)
              · exact ENNReal.Tendsto.mul_const h3 (Or.inr htop)
            exact le_of_tendsto h_lim h_approx
        have h_alg : ((t / s) ^ (n - (k + 1))) *
            ((∏ i : Fin (k + 1), (lam ⟨i.1, by omega⟩ / 2)) * s ^ (n - (k + 1))) =
            (∏ i : Fin (k + 1 + 1), (lam ⟨i.1, by omega⟩ / 2)) * t ^ (n - (k + 1 + 1)) := by
          have h_div : (t / s) ^ (n - (k + 1)) * s ^ (n - (k + 1)) = t ^ (n - (k + 1)) := by
            rw [← mul_pow, div_mul_cancel₀ _ hs_pos.ne']
          have h_prod : ∏ i : Fin (k + 1 + 1), (lam ⟨i.1, by omega⟩ / 2) =
              (∏ i : Fin (k + 1), (lam ⟨i.1, by omega⟩ / 2)) * t := by
            rw [Fin.prod_univ_castSucc]
            rfl
          have h_pow : t ^ (n - (k + 1)) = t * t ^ (n - (k + 1 + 1)) := by
            rw [← pow_succ']
            congr 1; omega
          calc ((t / s) ^ (n - (k + 1))) *
                ((∏ i : Fin (k + 1), (lam ⟨i.1, by omega⟩ / 2)) * s ^ (n - (k + 1)))
              = (∏ i : Fin (k + 1), (lam ⟨i.1, by omega⟩ / 2)) *
                  ((t / s) ^ (n - (k + 1)) * s ^ (n - (k + 1))) := by ring
            _ = (∏ i : Fin (k + 1), (lam ⟨i.1, by omega⟩ / 2)) * t ^ (n - (k + 1)) := by rw [h_div]
            _ = (∏ i : Fin (k + 1), (lam ⟨i.1, by omega⟩ / 2)) * (t * t ^ (n - (k + 1 + 1))) := by rw [h_pow]
            _ = (∏ i : Fin (k + 1 + 1), (lam ⟨i.1, by omega⟩ / 2)) * t ^ (n - (k + 1 + 1)) := by
              rw [h_prod]; ring
        calc ENNReal.ofReal ((∏ i : Fin (k + 1 + 1), (lam ⟨i.1, by omega⟩ / 2)) *
              t ^ (n - (k + 1 + 1))) * volume (interior K)
            = ENNReal.ofReal ((t / s) ^ (n - (k + 1))) *
                (ENNReal.ofReal ((∏ i : Fin (k + 1), (lam ⟨i.1, by omega⟩ / 2)) *
                  s ^ (n - (k + 1))) * volume (interior K)) := by
              rw [← h_alg, ENNReal.ofReal_mul (by positivity), mul_assoc]
          _ ≤ ENNReal.ofReal ((t / s) ^ (n - (k + 1))) * quotVol K L F s := by
              gcongr
          _ ≤ quotVol K L F t := h_scale
    have h_last := h_ind (n - 1) (Nat.sub_lt hn Nat.one_pos)
    have h_sub0 : n - (n - 1 + 1) = 0 := by omega
    rw [h_sub0, pow_zero, mul_one] at h_last
    have h_prod_eq : ∏ i : Fin (n - 1 + 1), (lam ⟨i.1, by omega⟩ / 2) =
        (∏ i : Fin n, lam i) / 2 ^ n := by
      have h_cast : (n - 1 + 1) = n := by omega
      have h_eq : (∏ i : Fin (n - 1 + 1), (lam ⟨i.1, by omega⟩ / 2)) = ∏ i : Fin n, (lam i / 2) := by
        refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [h_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    rw [h_prod_eq] at h_last
    have h_le_F := h_last.trans (quotVol_le_volume K L F _)
    rw [measure_interior_eq_of_convex h_conv h0] at h_le_F
    calc ENNReal.ofReal (∏ i : Fin n, lam i) * volume K
        = 2 ^ n * (ENNReal.ofReal ((∏ i : Fin n, lam i) / 2 ^ n) * volume K) := by
          rw [← mul_assoc, show (2 : ENNReal) ^ n = ENNReal.ofReal (2 ^ n) by norm_cast,
            ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
      _ ≤ 2 ^ n * volume F := by gcongr

end VolumeLemmas

/-- **Minkowski's second theorem**: For a symmetric compact convex body `K` with `0 ∈ interior K`
and a full-rank discrete lattice `L` with fundamental domain `F` in a finite-dimensional real
normed space `E`, the product of the successive minima satisfies
`λ₁ ⋯ λₙ μ(K) ≤ 2ⁿ μ(F)`. -/
theorem minkowski_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {K : Set E} (h_symm : ∀ x ∈ K, -x ∈ K) (h_conv : Convex ℝ K)
    (h_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K)
    {L : AddSubgroup E} [DiscreteTopology L]
    (hL_span : Submodule.span ℝ (L : Set E) = ⊤)
    {F : Set E} (fund : IsAddFundamentalDomain L F μ) :
    ENNReal.ofReal (∏ i : Fin (Module.finrank ℝ E), successiveMin K L i) * μ K ≤
      2 ^ Module.finrank ℝ E * μ F := by
  set n := Module.finrank ℝ E
  obtain ⟨v, hvL, _, hv_sep⟩ := exists_successiveMin_basis h_conv h_cpt h0 hL_span
  let e : E ≃L[ℝ] (Fin n → ℝ) := v.equivFun.toContinuousLinearEquiv
  have he_haar : (Measure.map e μ).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have h_uniq := Measure.addHaarMeasure_unique (Measure.map e μ)
    (TopologicalSpace.PositiveCompacts.piIcc01 (Fin n))
  rw [addHaarMeasure_eq_volume_pi] at h_uniq
  set c : ENNReal := (Measure.map e μ) (TopologicalSpace.PositiveCompacts.piIcc01 (Fin n))
  have hc_top : c ≠ ⊤ := (TopologicalSpace.PositiveCompacts.piIcc01 (Fin n)).isCompact.measure_ne_top
  have hc_pos : 0 < c := by
    let I₀ : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1
    have hI₀_open : IsOpen I₀ := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hI₀_ne : I₀.Nonempty := ⟨fun _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
    exact lt_of_lt_of_le (hI₀_open.measure_pos _ hI₀_ne)
      (measure_mono (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self))
  let K' : Set (Fin n → ℝ) := e '' K
  let L' : AddSubgroup (Fin n → ℝ) := L.map e.toAddMonoidHom
  let F' : Set (Fin n → ℝ) := e '' F
  have hK'_symm : ∀ x ∈ K', -x ∈ K' := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, h_symm y hy, map_neg e y⟩
  have hK'_conv : Convex ℝ K' := h_conv.linear_image e.toLinearMap
  have hK'_0 : (0 : Fin n → ℝ) ∈ interior K' := by
    have h_int : e '' interior K = interior K' := e.toHomeomorph.image_interior K
    rw [← h_int]
    exact ⟨0, h0, map_zero e⟩
  have hL'_disc : DiscreteTopology L' := by
    let g : L' → L := fun x => ⟨e.symm x.1, by
      rcases x.2 with ⟨y, hy, hyx⟩
      simpa [← hyx] using hy⟩
    have hg_inj : Function.Injective g := fun a b hab =>
      Subtype.ext (e.symm.injective (congrArg Subtype.val hab))
    have hg_cont : Continuous g :=
      Continuous.subtype_mk (e.symm.continuous.comp continuous_subtypeVal) _
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    convert (isOpen_discrete {g a}).preimage hg_cont
    ext b; simp [hg_inj.eq_iff]
  have hL'_count : Countable L' := by
    have : DiscreteTopology L.toIntSubmodule := ‹DiscreteTopology L›
    have : IsZLattice ℝ L.toIntSubmodule := ⟨by simpa using hL_span⟩
    have : Countable L := by
      change Countable L.toIntSubmodule
      infer_instance
    let g : L → L' := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
    have hg_surj : Function.Surjective g := by
      rintro ⟨y, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    exact hg_surj.countable
  have hL'_basis : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ L' := by
    intro i
    refine ⟨v i, hvL i, ?_⟩
    ext j
    simp [e, Pi.single_apply, eq_comm]
  have h_mp_symm : MeasurePreserving e.symm (Measure.map e μ) μ := by
    refine ⟨e.symm.continuous.measurable, ?_⟩
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    have h_id : (e.symm : (Fin n → ℝ) → E) ∘ e = id := by ext x; simp
    rw [h_id, Measure.map_id]
  have h_fund_map : IsAddFundamentalDomain L' F' (Measure.map e μ) := by
    have h_pre_F : e.symm ⁻¹' F = F' := by
      ext x
      simp only [Set.mem_preimage, F', Set.mem_image]
      constructor
      · intro hx; exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [← h_pre_F]
    refine fund.preimage_of_equiv h_mp_symm.quasiMeasurePreserving
      (e := fun x : L => (⟨e x.1, ⟨x.1, x.2, rfl⟩⟩ : L')) ?_ ?_
    · refine ⟨fun a b hab => ?_, fun b => ?_⟩
      · exact Subtype.ext (e.injective (congrArg Subtype.val hab))
      · refine ⟨⟨e.symm b.1, by rcases b.2 with ⟨y, hy, hyb⟩; simpa [← hyb] using hy⟩,
          Subtype.ext (e.apply_symm_apply b.1)⟩
    · intro g x
      change e.symm (e g.1 + x) = g.1 + e.symm x
      rw [map_add, e.symm_apply_apply]
  have h_fund' : IsAddFundamentalDomain L' F' volume := by
    rw [h_uniq] at h_fund_map
    exact h_fund_map.mono (Measure.absolutelyContinuous_smul hc_pos.ne')
  have h_lam_pos : ∀ i : Fin n, 0 < successiveMin K L i :=
    successiveMin_pos h_conv h_cpt h0 hL_span
  have h_lam_mono : Monotone (successiveMin K L) :=
    fun _ _ hij => successiveMin_mono h_conv h_cpt h0 hL_span hij
  have h_lam_sep : ∀ (i : Fin n) (r : ℝ), 0 ≤ r → r < successiveMin K L i →
      ∀ x ∈ L', x ∈ r • K' → ∀ j : Fin n, i.1 ≤ j.1 → x j = 0 := by
    intro i r hr0 hr x hxL hxK j hj
    rcases hxL with ⟨y, hyL, rfl⟩
    have hyK : y ∈ r • K := by
      rcases hxK with ⟨z, ⟨w, hwK, rfl⟩, hzw⟩
      refine ⟨w, hwK, e.injective ?_⟩
      simpa [map_smul] using hzw
    have hy_span := hv_sep i r hr0 hr y hyL hyK
    rw [Submodule.mem_span_range_iff_exists_fun] at hy_span
    obtain ⟨d, hd⟩ := hy_span
    have h_eq : e y = ∑ m : Fin i.1, d m • Pi.single ⟨m.1, lt_trans m.2 i.2⟩ (1 : ℝ) := by
      rw [← hd, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul]
      congr 1
      ext a
      change (v.repr (v ⟨m.1, lt_trans m.2 i.2⟩)) a = _
      rw [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
      by_cases h1 : a = ⟨m.1, lt_trans m.2 i.2⟩ <;> simp [h1, eq_comm]
    change e y j = 0
    rw [h_eq, Finset.sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [Pi.single_apply]
    intro h_eq_fin
    have : j.1 = m.1 := congrArg Fin.val h_eq_fin
    omega
  have h_pi := minkowski_second_pi hK'_symm hK'_conv hK'_0 hL'_basis h_fund'
    (successiveMin K L) h_lam_pos h_lam_mono h_lam_sep
  have h_mul : c * (ENNReal.ofReal (∏ i : Fin n, successiveMin K L i) * volume K') ≤
      c * (2 ^ n * volume F') := by gcongr
  have h_cK : c * volume K' = μ K := by
    have h1 : (Measure.map e μ) K' = c * volume K' := by rw [h_uniq, smul_apply, smul_eq_mul]
    rw [← h1, Measure.map_apply e.continuous.measurable (h_cpt.image e.continuous).measurableSet]
    congr 1
    exact e.toEquiv.preimage_image K
  have h_cF : c * volume F' = μ F := by
    have h1 : (Measure.map e μ) F' = c * volume F' := by rw [h_uniq, smul_apply, smul_eq_mul]
    have h_pre_F : e.symm ⁻¹' F = F' := by
      ext x
      simp only [Set.mem_preimage, F', Set.mem_image]
      constructor
      · intro hx; exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [← h1, ← h_pre_F]
    exact h_mp_symm.measure_preimage fund.nullMeasurableSet
  rw [mul_left_comm, h_cK] at h_mul
  rw [mul_left_comm, h_cF] at h_mul
  exact h_mul

end MinkowskiSecond
