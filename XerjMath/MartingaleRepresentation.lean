/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib

@[expose] public section

/-!
# Martingale Representation Theorem (Binary / Rademacher Filtration)

This file formalizes the predictable martingale representation theorem and discrete Itô
`L²`-isometry for the binary (Rademacher) filtration:

* `MartingaleRepresentation.IsRademacherSeq`: A sequence `ξ : ℕ → Ω → ℝ` of `±1`-valued random
  variables generating a filtration `ℱ` (`ℱ (k + 1) = ℱ k ⊔ σ(ξ k)`) with `P[ξ k | ℱ k] =ᵐ[P] 0`.
* `MartingaleRepresentation.rademacher_decomp`: Every `ℱ (k + 1)`-measurable function `Y : Ω → ℝ`
  decomposes as `Y = U + V * ξ k` for `ℱ k`-measurable functions `U, V`.
* `MartingaleRepresentation.martingale_representation_rademacher`: Every martingale `M` adapted to
  `ℱ` admits a predictable process `H` (`∀ k, StronglyMeasurable[ℱ k] (H k)`) such that
  `M n =ᵐ[P] M 0 + ∑ k ∈ Finset.range n, H k * ξ k` for all `n`, and `H` is a.s. unique.
* `MartingaleRepresentation.discrete_ito_isometry`: For any `L²`-martingale `M` adapted to `ℱ`,
  `∫ ω, (M n ω - M 0 ω) ^ 2 ∂P = ∑ k ∈ Finset.range n, ∫ ω, (H k ω) ^ 2 ∂P`.
-/

namespace MartingaleRepresentation

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- A Rademacher sequence generating a filtration `ℱ`: each `ξ k` is `±1`-valued, generates
`ℱ (k + 1)` over `ℱ k`, and has conditional expectation `0` given `ℱ k`. -/
structure IsRademacherSeq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) : Prop where
  pm_one : ∀ k ω, ξ k ω = 1 ∨ ξ k ω = -1
  indep_condExp : ∀ k, P[ξ k | ℱ k] =ᵐ[P] 0
  filtration_eq_sup : ∀ k, ℱ (k + 1) = ℱ k ⊔ MeasurableSpace.comap (ξ k) inferInstance

lemma IsRademacherSeq.sq_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} (hξ : IsRademacherSeq P ℱ ξ) (k : ℕ) (ω : Ω) :
    (ξ k ω) ^ 2 = 1 := by
  rcases hξ.pm_one k ω with h | h <;> simp [h]

lemma IsRademacherSeq.measurable_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} (hξ : IsRademacherSeq P ℱ ξ) (k : ℕ) :
    @Measurable Ω ℝ (ℱ (k + 1)) _ (ξ k) := by
  rw [hξ.filtration_eq_sup k]
  exact comap_measurable (ξ k) |>.mono le_sup_right le_rfl

lemma IsRademacherSeq.stronglyMeasurable_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} (hξ : IsRademacherSeq P ℱ ξ) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (ξ k) :=
  (hξ.measurable_succ k).stronglyMeasurable

/-- Any `ℱ (k + 1)`-measurable set splits into `ℱ k`-measurable pieces on `{ξ k = 1}` and
`{ξ k = -1}`. -/
lemma rademacher_measurableSet_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} (hξ : IsRademacherSeq P ℱ ξ) (k : ℕ)
    {E : Set Ω} (hE : MeasurableSet[ℱ (k + 1)] E) :
    ∃ E₁ E₂ : Set Ω, MeasurableSet[ℱ k] E₁ ∧ MeasurableSet[ℱ k] E₂ ∧
      E = (E₁ ∩ {ω | ξ k ω = 1}) ∪ (E₂ ∩ {ω | ξ k ω = -1}) := by
  classical
  let A : Set Ω := {ω | ξ k ω = 1}
  let B : Set Ω := {ω | ξ k ω = -1}
  have hAB : ∀ ω, ω ∈ A ∨ ω ∈ B := hξ.pm_one k
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_iff]
    intro ω ⟨h1, h2⟩
    simp only [A, B, Set.mem_ofPred_eq] at h1 h2
    linarith
  let 𝒞 : MeasurableSpace Ω :=
    { MeasurableSet' := fun S => ∃ S₁ S₂ : Set Ω, MeasurableSet[ℱ k] S₁ ∧ MeasurableSet[ℱ k] S₂ ∧
        S = (S₁ ∩ A) ∪ (S₂ ∩ B)
      measurableSet_empty := ⟨∅, ∅, @MeasurableSet.empty _ (ℱ k), @MeasurableSet.empty _ (ℱ k),
        by simp⟩
      measurableSet_compl := by
        rintro S ⟨S₁, S₂, hS₁, hS₂, rfl⟩
        refine ⟨S₁ᶜ, S₂ᶜ, MeasurableSet.compl (m := ℱ k) hS₁,
          MeasurableSet.compl (m := ℱ k) hS₂, ?_⟩
        ext ω
        rcases hAB ω with hA | hB
        · have hB' : ω ∉ B := fun hb => Set.disjoint_left.mp hAB_disj hA hb
          simp [hA, hB']
        · have hA' : ω ∉ A := fun ha => Set.disjoint_right.mp hAB_disj hB ha
          simp [hA', hB]
      measurableSet_iUnion := by
        intro f hf
        choose S₁ S₂ hS₁ hS₂ h_eq using hf
        refine ⟨⋃ i, S₁ i, ⋃ i, S₂ i, @MeasurableSet.iUnion _ _ (ℱ k) _ _ hS₁,
          @MeasurableSet.iUnion _ _ (ℱ k) _ _ hS₂, ?_⟩
        ext ω
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff]
        constructor
        · rintro ⟨i, hi⟩
          rw [h_eq i] at hi
          rcases hi with ⟨h1, hA⟩ | ⟨h2, hB⟩
          · left; exact ⟨⟨i, h1⟩, hA⟩
          · right; exact ⟨⟨i, h2⟩, hB⟩
        · rintro (⟨⟨i, h1⟩, hA⟩ | ⟨⟨i, h2⟩, hB⟩)
          · exact ⟨i, by rw [h_eq i]; left; exact ⟨h1, hA⟩⟩
          · exact ⟨i, by rw [h_eq i]; right; exact ⟨h2, hB⟩⟩ }
  have h_sup : ℱ (k + 1) ≤ 𝒞 := by
    rw [hξ.filtration_eq_sup k]
    refine sup_le ?_ ?_
    · intro S hS
      refine ⟨S, S, hS, hS, ?_⟩
      ext ω
      rcases hAB ω with hA | hB
      · have hB' : ω ∉ B := fun hb => Set.disjoint_left.mp hAB_disj hA hb
        simp [hA, hB']
      · have hA' : ω ∉ A := fun ha => Set.disjoint_right.mp hAB_disj hB ha
        simp [hA', hB]
    · rintro S ⟨s, _, rfl⟩
      refine ⟨if (1 : ℝ) ∈ s then Set.univ else ∅,
        if (-1 : ℝ) ∈ s then Set.univ else ∅, ?_, ?_, ?_⟩
      · split_ifs
        · exact @MeasurableSet.univ _ (ℱ k)
        · exact @MeasurableSet.empty _ (ℱ k)
      · split_ifs
        · exact @MeasurableSet.univ _ (ℱ k)
        · exact @MeasurableSet.empty _ (ℱ k)
      · ext ω
        rcases hAB ω with hA | hB
        · have hB' : ω ∉ B := fun hb => Set.disjoint_left.mp hAB_disj hA hb
          have hξ1 : ξ k ω = 1 := hA
          by_cases h1 : (1 : ℝ) ∈ s <;> simp [hA, hB', hξ1, h1]
        · have hA' : ω ∉ A := fun ha => Set.disjoint_right.mp hAB_disj hB ha
          have hξm1 : ξ k ω = -1 := hB
          by_cases hm1 : (-1 : ℝ) ∈ s <;> simp [hA', hB, hξm1, hm1]
  exact h_sup E hE

private lemma measurable_finset_sum_k {Ω : Type*} (m : MeasurableSpace Ω) (s : Finset ℝ)
    (E : ℝ → Set Ω) (hE : ∀ y, @MeasurableSet Ω m (E y)) :
    @Measurable Ω ℝ m _ (fun ω => ∑ y ∈ s, (E y).indicator (fun _ => y) ω) :=
  Finset.measurable_sum _ fun y _ => measurable_const.indicator (hE y)

private lemma measurable_er_limsup_k {Ω : Type*} (m : MeasurableSpace Ω) (s : ℕ → Ω → ℝ)
    (hs : ∀ n, @Measurable Ω ℝ m _ (s n)) :
    @Measurable Ω ℝ m _ (fun ω => (⨅ k : ℕ, ⨆ n : {n : ℕ // k ≤ n}, (s n.1 ω : EReal)).toReal) :=
  measurable_ereal_toReal.comp
    (Measurable.iInf fun _ => Measurable.iSup fun n =>
      continuous_coe_real_ereal.measurable.comp (hs n.1))

private lemma measurable_min_const_abs_k {Ω : Type*} (m : MeasurableSpace Ω) (R : ℝ)
    {f : Ω → ℝ} (hf : @Measurable Ω ℝ m _ f) :
    @Measurable Ω ℝ m _ (fun ω => min R |f ω|) :=
  measurable_const.min hf.abs

private lemma rademacher_decomp_aux {Ω : Type*} (mFk : MeasurableSpace Ω) [mFk1 : MeasurableSpace Ω]
    (ξ_k : Ω → ℝ) (h_pm : ∀ ω, ξ_k ω = 1 ∨ ξ_k ω = -1)
    (h_set_decomp : ∀ E : Set Ω, MeasurableSet[mFk1] E →
      ∃ E₁ E₂ : Set Ω, MeasurableSet[mFk] E₁ ∧ MeasurableSet[mFk] E₂ ∧
        E = (E₁ ∩ {ω | ξ_k ω = 1}) ∪ (E₂ ∩ {ω | ξ_k ω = -1}))
    {Y : Ω → ℝ} (hY : StronglyMeasurable[mFk1] Y) :
    ∃ U V : Ω → ℝ, StronglyMeasurable[mFk] U ∧ StronglyMeasurable[mFk] V ∧
      ∀ ω, Y ω = U ω + V ω * ξ_k ω := by
  classical
  have hY_meas : Measurable Y := hY.measurable
  let s : ℕ → SimpleFunc Ω ℝ := SimpleFunc.approxOn Y hY_meas Set.univ 0 trivial
  have hs_tend : ∀ ω, Tendsto (fun n => s n ω) atTop (𝓝 (Y ω)) := fun ω =>
    SimpleFunc.tendsto_approxOn hY_meas (by simp) (by simp)
  have hs_split : ∀ n : ℕ, ∃ s₁ s₂ : Ω → ℝ,
      @Measurable Ω ℝ mFk _ s₁ ∧ @Measurable Ω ℝ mFk _ s₂ ∧
        (∀ ω, ξ_k ω = 1 → s₁ ω = s n ω) ∧ (∀ ω, ξ_k ω = -1 → s₂ ω = s n ω) := by
    intro n
    have h_sets : ∀ y ∈ (s n).range, ∃ E₁ E₂ : Set Ω,
        MeasurableSet[mFk] E₁ ∧ MeasurableSet[mFk] E₂ ∧
          ((s n) ⁻¹' {y}) = (E₁ ∩ {ω | ξ_k ω = 1}) ∪ (E₂ ∩ {ω | ξ_k ω = -1}) :=
      fun y _ => h_set_decomp ((s n) ⁻¹' {y}) ((s n).measurableSet_preimage {y})
    let E₁ : ℝ → Set Ω := fun y => if hy : y ∈ (s n).range then (h_sets y hy).choose else ∅
    let E₂ : ℝ → Set Ω := fun y =>
      if hy : y ∈ (s n).range then (h_sets y hy).choose_spec.choose else ∅
    have hE₁ : ∀ y, MeasurableSet[mFk] (E₁ y) := fun y => by
      dsimp [E₁]
      split_ifs with hy
      · exact (h_sets y hy).choose_spec.choose_spec.1
      · exact @MeasurableSet.empty _ mFk
    have hE₂ : ∀ y, MeasurableSet[mFk] (E₂ y) := fun y => by
      dsimp [E₂]
      split_ifs with hy
      · exact (h_sets y hy).choose_spec.choose_spec.2.1
      · exact @MeasurableSet.empty _ mFk
    have hE_eq : ∀ y (hy : y ∈ (s n).range),
        (s n) ⁻¹' {y} = (E₁ y ∩ {ω | ξ_k ω = 1}) ∪ (E₂ y ∩ {ω | ξ_k ω = -1}) := by
      intro y hy
      dsimp [E₁, E₂]
      simp only [hy, ↓reduceDIte]
      exact (h_sets y hy).choose_spec.choose_spec.2.2
    refine ⟨fun ω => ∑ y ∈ (s n).range, (E₁ y).indicator (fun _ => y) ω,
      fun ω => ∑ y ∈ (s n).range, (E₂ y).indicator (fun _ => y) ω, ?_, ?_, ?_, ?_⟩
    · exact measurable_finset_sum_k mFk (s n).range E₁ hE₁
    · exact measurable_finset_sum_k mFk (s n).range E₂ hE₂
    · intro ω hω1
      dsimp only
      have h_mem : s n ω ∈ (s n).range := (s n).mem_range_self ω
      have h_sum : ∑ y ∈ (s n).range, (E₁ y).indicator (fun _ => y) ω =
          (E₁ (s n ω)).indicator (fun _ => s n ω) ω := by
        refine Finset.sum_eq_single (s n ω) ?_ (fun h_abs => absurd h_mem h_abs)
        intro y hy hne
        have h_not : ω ∉ (s n) ⁻¹' {y} := fun h => hne (by simpa using h.symm)
        have h_n1 : ω ∉ E₁ y := fun h1 => h_not (by
          have h_mem' : ω ∈ (E₁ y ∩ {ω | ξ_k ω = 1}) ∪ (E₂ y ∩ {ω | ξ_k ω = -1}) := by
            left; exact ⟨h1, hω1⟩
          rwa [← hE_eq y hy] at h_mem')
        simp [h_n1]
      rw [h_sum]
      have h_in : ω ∈ (s n) ⁻¹' {s n ω} := rfl
      rw [hE_eq (s n ω) h_mem] at h_in
      rcases h_in with ⟨h1, _⟩ | ⟨_, hm1⟩
      · simp [h1]
      · exfalso; simp only [Set.mem_ofPred_eq] at hm1; linarith
    · intro ω hωm1
      dsimp only
      have h_mem : s n ω ∈ (s n).range := (s n).mem_range_self ω
      have h_sum : ∑ y ∈ (s n).range, (E₂ y).indicator (fun _ => y) ω =
          (E₂ (s n ω)).indicator (fun _ => s n ω) ω := by
        refine Finset.sum_eq_single (s n ω) ?_ (fun h_abs => absurd h_mem h_abs)
        intro y hy hne
        have h_not : ω ∉ (s n) ⁻¹' {y} := fun h => hne (by simpa using h.symm)
        have h_n2 : ω ∉ E₂ y := fun h2 => h_not (by
          have h_mem' : ω ∈ (E₁ y ∩ {ω | ξ_k ω = 1}) ∪ (E₂ y ∩ {ω | ξ_k ω = -1}) := by
            right; exact ⟨h2, hωm1⟩
          rwa [← hE_eq y hy] at h_mem')
        simp [h_n2]
      rw [h_sum]
      have h_in : ω ∈ (s n) ⁻¹' {s n ω} := rfl
      rw [hE_eq (s n ω) h_mem] at h_in
      rcases h_in with ⟨_, h1⟩ | ⟨h2, _⟩
      · exfalso; simp only [Set.mem_ofPred_eq] at h1; linarith
      · simp [h2]
  choose s₁ s₂ hs₁_m hs₂_m hs₁_eq hs₂_eq using hs_split
  let Y₁ : Ω → ℝ := fun ω => (⨅ m : ℕ, ⨆ n : {n : ℕ // m ≤ n}, (s₁ n.1 ω : EReal)).toReal
  let Y₂ : Ω → ℝ := fun ω => (⨅ m : ℕ, ⨆ n : {n : ℕ // m ≤ n}, (s₂ n.1 ω : EReal)).toReal
  have hY₁_meas : @Measurable Ω ℝ mFk _ Y₁ := measurable_er_limsup_k mFk s₁ hs₁_m
  have hY₂_meas : @Measurable Ω ℝ mFk _ Y₂ := measurable_er_limsup_k mFk s₂ hs₂_m
  have hY₁_eq : ∀ ω, ξ_k ω = 1 → Y₁ ω = Y ω := by
    intro ω hω1
    have h_tend_er : Tendsto (fun n => (s₁ n ω : EReal)) atTop (𝓝 (Y ω : EReal)) := by
      have h_eq : (fun n => (s₁ n ω : EReal)) = fun n => (s n ω : EReal) := by
        ext n; rw [hs₁_eq n ω hω1]
      rw [h_eq]
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp (hs_tend ω)
    have h_sup_lim : (⨅ m : ℕ, ⨆ n : {n : ℕ // m ≤ n}, (s₁ n.1 ω : EReal)) = (Y ω : EReal) := by
      refine le_antisymm ?_ ?_
      · refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
        have h_ev := h_tend_er.eventually (gt_mem_nhds hb)
        rw [eventually_atTop] at h_ev
        obtain ⟨m, hm⟩ := h_ev
        exact iInf_le_of_le m (iSup_le fun n => (hm n.1 n.2).le)
      · refine le_iInf fun m => ?_
        refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
        have h_ev := h_tend_er.eventually (lt_mem_nhds ha)
        rw [eventually_atTop] at h_ev
        obtain ⟨N, hN⟩ := h_ev
        exact le_iSup_of_le ⟨max m N, le_max_left _ _⟩ (hN (max m N) (le_max_right _ _)).le
    simp [Y₁, h_sup_lim]
  have hY₂_eq : ∀ ω, ξ_k ω = -1 → Y₂ ω = Y ω := by
    intro ω hωm1
    have h_tend_er : Tendsto (fun n => (s₂ n ω : EReal)) atTop (𝓝 (Y ω : EReal)) := by
      have h_eq : (fun n => (s₂ n ω : EReal)) = fun n => (s n ω : EReal) := by
        ext n; rw [hs₂_eq n ω hωm1]
      rw [h_eq]
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp (hs_tend ω)
    have h_sup_lim : (⨅ m : ℕ, ⨆ n : {n : ℕ // m ≤ n}, (s₂ n.1 ω : EReal)) = (Y ω : EReal) := by
      refine le_antisymm ?_ ?_
      · refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
        have h_ev := h_tend_er.eventually (gt_mem_nhds hb)
        rw [eventually_atTop] at h_ev
        obtain ⟨m, hm⟩ := h_ev
        exact iInf_le_of_le m (iSup_le fun n => (hm n.1 n.2).le)
      · refine le_iInf fun m => ?_
        refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
        have h_ev := h_tend_er.eventually (lt_mem_nhds ha)
        rw [eventually_atTop] at h_ev
        obtain ⟨N, hN⟩ := h_ev
        exact le_iSup_of_le ⟨max m N, le_max_left _ _⟩ (hN (max m N) (le_max_right _ _)).le
    simp [Y₂, h_sup_lim]
  refine ⟨fun ω => (Y₁ ω + Y₂ ω) / 2, fun ω => (Y₁ ω - Y₂ ω) / 2, ?_, ?_, ?_⟩
  · exact ((hY₁_meas.add hY₂_meas).div_const 2).stronglyMeasurable
  · exact ((hY₁_meas.sub hY₂_meas).div_const 2).stronglyMeasurable
  · intro ω
    rcases h_pm ω with h1 | hm1
    · rw [h1, mul_one, ← hY₁_eq ω h1]; ring
    · rw [hm1, ← hY₂_eq ω hm1]; ring

/-- Every `ℱ (k + 1)`-measurable real function decomposes as `U + V * ξ k` for `ℱ k`-measurable
functions `U, V`. -/
lemma rademacher_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} (hξ : IsRademacherSeq P ℱ ξ) (k : ℕ)
    {Y : Ω → ℝ} (hY : StronglyMeasurable[ℱ (k + 1)] Y) :
    ∃ U V : Ω → ℝ, StronglyMeasurable[ℱ k] U ∧ StronglyMeasurable[ℱ k] V ∧
      ∀ ω, Y ω = U ω + V ω * ξ k ω :=
  @rademacher_decomp_aux Ω (ℱ k) (ℱ (k + 1)) (ξ k) (hξ.pm_one k)
    (fun _ hE => rademacher_measurableSet_decomp hξ k hE) Y hY

private lemma rademacher_piece_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} (hξ : IsRademacherSeq P ℱ ξ)
    (k : ℕ) {f g : Ω → ℝ} (hf : StronglyMeasurable[ℱ k] f)
    (hg_m : StronglyMeasurable g) (hg : Integrable g P)
    (h_eq : ∀ ω, ξ k ω = 1 → f ω = g ω) :
    Integrable f P := by
  have hf_m : StronglyMeasurable f := hf.mono (ℱ.le k)
  refine ⟨hf_m.aestronglyMeasurable, ?_⟩
  have h_bound : ∫⁻ ω, ‖f ω‖ₑ ∂P ≤ 2 * ∫⁻ ω, ‖g ω‖ₑ ∂P := by
    have h_step1 : ∀ R : ℝ, 0 ≤ R →
        ∫⁻ ω, min (ENNReal.ofReal R) (ENNReal.ofReal |f ω|) ∂P =
          ∫⁻ ω, min (ENNReal.ofReal R) (ENNReal.ofReal |f ω|) * ENNReal.ofReal (1 + ξ k ω) ∂P := by
      intro R hR
      let φ : Ω → ℝ := fun ω => min R |f ω|
      have hφ_sm : StronglyMeasurable[ℱ k] φ :=
        (measurable_min_const_abs_k (ℱ k) R hf.measurable).stronglyMeasurable
      have hφ_int : Integrable φ P := by
        refine Integrable.of_bound (hφ_sm.mono (ℱ.le k)).aestronglyMeasurable R
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hR (abs_nonneg _))]
        exact min_le_left _ _
      have hξ_int : Integrable (fun ω => 1 + ξ k ω) P := by
        refine Integrable.of_bound
          ((stronglyMeasurable_const.add (hξ.stronglyMeasurable_succ k)).mono (ℱ.le (k + 1))).aestronglyMeasurable
          2 (Eventually.of_forall fun ω => ?_)
        rcases hξ.pm_one k ω with h | h <;> rw [h] <;> norm_num
      have hφξ_int : Integrable (fun ω => φ ω * (1 + ξ k ω)) P := by
        refine Integrable.of_bound
          ((hφ_sm.mono (ℱ.le k)).mul
            ((stronglyMeasurable_const.add (hξ.stronglyMeasurable_succ k)).mono (ℱ.le (k + 1)))).aestronglyMeasurable
          (2 * R) (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min hR (abs_nonneg _))]
        have h1 : min R |f ω| ≤ R := min_le_left _ _
        have h2 : |1 + ξ k ω| ≤ 2 := by
          rcases hξ.pm_one k ω with h | h <;> rw [h] <;> norm_num
        linarith [mul_le_mul h1 h2 (abs_nonneg _) hR]
      have h_ce1 : P[fun ω => 1 + ξ k ω | ℱ k] =ᵐ[P] 1 := by
        have h_add := condExp_add (integrable_const (1 : ℝ) : Integrable _ P)
          (Integrable.of_bound ((hξ.stronglyMeasurable_succ k).mono (ℱ.le _)).aestronglyMeasurable 1
            (Eventually.of_forall fun ω => by rcases hξ.pm_one k ω with h | h <;> simp [h])) (ℱ k)
        have h_c1 := condExp_const (ℱ.le k) (1 : ℝ) (μ := P)
        have h_ind := hξ.indep_condExp k
        filter_upwards [h_add, h_ind] with ω ha hi
        change P[(fun _ => (1 : ℝ)) + ξ k | ℱ k] ω = 1
        rw [ha, Pi.add_apply, h_c1, hi]
        simp
      have h_pull := condExp_mul_of_stronglyMeasurable_left hφ_sm hφξ_int hξ_int
      have h_int_eq : ∫ ω, φ ω ∂P = ∫ ω, φ ω * (1 + ξ k ω) ∂P := by
        calc ∫ ω, φ ω ∂P
            = ∫ ω, φ ω * P[fun ω => 1 + ξ k ω | ℱ k] ω ∂P := by
              refine integral_congr_ae ?_
              filter_upwards [h_ce1] with ω hω
              simp only [Pi.one_apply] at hω
              rw [hω, mul_one]
          _ = ∫ ω, P[fun ω => φ ω * (1 + ξ k ω) | ℱ k] ω ∂P := by
              refine integral_congr_ae ?_
              filter_upwards [h_pull] with ω hp
              exact hp.symm
          _ = ∫ ω, φ ω * (1 + ξ k ω) ∂P := integral_condExp (ℱ.le k)
      have h_nonneg1 : ∀ ω, 0 ≤ φ ω := fun ω => le_min hR (abs_nonneg _)
      have h_nonneg2 : ∀ ω, 0 ≤ φ ω * (1 + ξ k ω) := fun ω => by
        refine mul_nonneg (h_nonneg1 ω) ?_
        rcases hξ.pm_one k ω with h | h <;> linarith
      have h_ofReal1 := ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall h_nonneg1)
      have h_ofReal2 := ofReal_integral_eq_lintegral_ofReal hφξ_int (Eventually.of_forall h_nonneg2)
      have h_lint_eq : ∫⁻ ω, ENNReal.ofReal (φ ω) ∂P =
          ∫⁻ ω, ENNReal.ofReal (φ ω * (1 + ξ k ω)) ∂P := by
        rw [← h_ofReal1, h_int_eq, h_ofReal2]
      have h_lhs : (fun ω => min (ENNReal.ofReal R) (ENNReal.ofReal |f ω|)) =
          fun ω => ENNReal.ofReal (φ ω) := by
        ext ω; rw [ENNReal.ofReal_min]
      have h_rhs : (fun ω => min (ENNReal.ofReal R) (ENNReal.ofReal |f ω|) * ENNReal.ofReal (1 + ξ k ω)) =
          fun ω => ENNReal.ofReal (φ ω * (1 + ξ k ω)) := by
        ext ω
        rw [← ENNReal.ofReal_min, ← ENNReal.ofReal_mul (h_nonneg1 ω)]
      rw [h_lhs, h_rhs]
      exact h_lint_eq
    have h_sup : ∫⁻ ω, ENNReal.ofReal |f ω| ∂P =
        ⨆ n : ℕ, ∫⁻ ω, min (ENNReal.ofReal (n : ℝ)) (ENNReal.ofReal |f ω|) ∂P := by
      rw [← lintegral_iSup]
      · refine lintegral_congr fun ω => ?_
        refine le_antisymm ?_ (iSup_le fun n => min_le_right _ _)
        obtain ⟨n, hn⟩ := exists_nat_ge |f ω|
        exact le_iSup_of_le n (le_min (ENNReal.ofReal_le_ofReal hn) le_rfl)
      · exact fun n => measurable_const.min (ENNReal.measurable_ofReal.comp hf_m.measurable.abs)
      · intro n m hnm ω
        exact min_le_min (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hnm)) le_rfl
    have h_le_2g : ∀ n : ℕ,
        ∫⁻ ω, min (ENNReal.ofReal (n : ℝ)) (ENNReal.ofReal |f ω|) * ENNReal.ofReal (1 + ξ k ω) ∂P ≤
          2 * ∫⁻ ω, ENNReal.ofReal |g ω| ∂P := by
      intro n
      calc ∫⁻ ω, min (ENNReal.ofReal (n : ℝ)) (ENNReal.ofReal |f ω|) * ENNReal.ofReal (1 + ξ k ω) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal |g ω| * 2 ∂P := by
            refine lintegral_mono fun ω => ?_
            rcases hξ.pm_one k ω with h1 | hm1
            · rw [h1, h_eq ω h1]
              have h2 : ENNReal.ofReal (1 + (1 : ℝ)) = 2 := by norm_num
              rw [h2]
              exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            · rw [hm1]
              simp
        _ = 2 * ∫⁻ ω, ENNReal.ofReal |g ω| ∂P := by
            rw [lintegral_mul_const _ (by exact ENNReal.measurable_ofReal.comp hg_m.measurable.abs :
              Measurable fun ω => ENNReal.ofReal |g ω|), mul_comm]
    have h_le : ∫⁻ ω, ENNReal.ofReal |f ω| ∂P ≤ 2 * ∫⁻ ω, ENNReal.ofReal |g ω| ∂P := by
      rw [h_sup]
      refine iSup_le fun n => ?_
      rw [h_step1 (n : ℝ) (Nat.cast_nonneg n)]
      exact h_le_2g n
    have h_norm_f : (fun ω => ‖f ω‖ₑ) = fun ω => ENNReal.ofReal |f ω| := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs]
    have h_norm_g : (fun ω => ‖g ω‖ₑ) = fun ω => ENNReal.ofReal |g ω| := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs]
    rw [h_norm_f, h_norm_g]
    exact h_le
  exact lt_of_le_of_lt h_bound (ENNReal.mul_lt_top (by norm_num) hg.2)

/-- **Martingale Representation Theorem** (Binary / Rademacher Filtration):
For any martingale `M` adapted to a Rademacher filtration `(ℱ, ξ)`, there exists a predictable
process `H` (`∀ k, StronglyMeasurable[ℱ k] (H k)`) such that for every `n : ℕ`,
`M n =ᵐ[P] fun ω => M 0 ω + ∑ k ∈ Finset.range n, H k ω * ξ k ω`.
Moreover, `H` is almost surely unique among predictable processes with this representation. -/
theorem martingale_representation_rademacher {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ}
    (hξ : IsRademacherSeq P ℱ ξ) {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P) :
    ∃ H : ℕ → Ω → ℝ, (∀ k, StronglyMeasurable[ℱ k] (H k)) ∧
      (∀ n, M n =ᵐ[P] fun ω => M 0 ω + ∑ k ∈ Finset.range n, H k ω * ξ k ω) ∧
      (∀ H' : ℕ → Ω → ℝ, (∀ k, StronglyMeasurable[ℱ k] (H' k)) →
        (∀ n, M n =ᵐ[P] fun ω => M 0 ω + ∑ k ∈ Finset.range n, H' k ω * ξ k ω) →
        ∀ k, H' k =ᵐ[P] H k) := by
  have h_decomp_step : ∀ k, ∃ Hk : Ω → ℝ, StronglyMeasurable[ℱ k] Hk ∧
      Integrable Hk P ∧ (fun ω => M (k + 1) ω - M k ω) =ᵐ[P] fun ω => Hk ω * ξ k ω := by
    intro k
    let ΔM : Ω → ℝ := fun ω => M (k + 1) ω - M k ω
    have hΔM_sm : StronglyMeasurable[ℱ (k + 1)] ΔM :=
      (hM.stronglyAdapted (k + 1)).sub ((hM.stronglyAdapted k).mono (ℱ.mono k.le_succ))
    have hΔM_int : Integrable ΔM P := (hM.integrable (k + 1)).sub (hM.integrable k)
    obtain ⟨U, V, hU_sm, hV_sm, hUV⟩ := rademacher_decomp hξ k hΔM_sm
    -- Show U + V = ΔM on {ξ k = 1} and U - V = ΔM on {ξ k = -1}, hence both are integrable
    have hUV_eq1 : ∀ ω, ξ k ω = 1 → U ω + V ω = ΔM ω := fun ω h1 => by
      rw [hUV ω, h1, mul_one]
    have hUV_eq2 : ∀ ω, (-ξ k) ω = 1 → U ω - V ω = ΔM ω := fun ω hm1 => by
      have hm1' : ξ k ω = -1 := by simp only [Pi.neg_apply] at hm1; linarith
      rw [hUV ω, hm1']; ring
    have hξ_neg : IsRademacherSeq P ℱ (fun n ω => -ξ n ω) := by
      refine ⟨fun n ω => ?_, fun n => ?_, fun n => ?_⟩
      · rcases hξ.pm_one n ω with h | h <;> [right; left] <;> simp [h]
      · have h_eq : (fun ω => -ξ n ω) = -ξ n := rfl
        rw [h_eq]
        filter_upwards [condExp_neg (ξ n) (ℱ n), hξ.indep_condExp n] with ω h1 h2
        simp only [Pi.zero_apply] at h2 ⊢
        rw [h1, Pi.neg_apply, h2, neg_zero]
      · have h_comap : MeasurableSpace.comap (fun ω => -ξ n ω) inferInstance =
            MeasurableSpace.comap (ξ n) inferInstance := by
          refine le_antisymm ?_ ?_
          · rintro s ⟨t, ht, rfl⟩
            exact ⟨Neg.neg ⁻¹' t, measurable_neg ht, rfl⟩
          · rintro s ⟨t, ht, rfl⟩
            refine ⟨Neg.neg ⁻¹' t, measurable_neg ht, ?_⟩
            ext ω; simp
        rw [h_comap, hξ.filtration_eq_sup n]
    have h_int_plus : Integrable (fun ω => U ω + V ω) P :=
      rademacher_piece_integrable hξ k (hU_sm.add hV_sm) (hΔM_sm.mono (ℱ.le _)) hΔM_int hUV_eq1
    have h_int_minus : Integrable (fun ω => U ω - V ω) P :=
      rademacher_piece_integrable hξ_neg k (hU_sm.sub hV_sm) (hΔM_sm.mono (ℱ.le _)) hΔM_int hUV_eq2
    have hU_int : Integrable U P := by
      have h_eq : U = fun ω => (U ω + V ω + (U ω - V ω)) / 2 := by ext ω; ring
      rw [h_eq]
      exact (h_int_plus.add h_int_minus).div_const 2
    have hV_int : Integrable V P := by
      have hV_eq : V = fun ω => (U ω + V ω - (U ω - V ω)) / 2 := by ext ω; ring
      exact hV_eq ▸ (h_int_plus.sub h_int_minus).div_const 2
    have hVξ_int : Integrable (fun ω => V ω * ξ k ω) P := by
      refine Integrable.mono' hV_int.norm
        ((hV_sm.mono (ℱ.le k)).mul ((hξ.stronglyMeasurable_succ k).mono (ℱ.le _))).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      rcases hξ.pm_one k ω with h | h <;> simp [h]
    have h_ce_ΔM : P[ΔM | ℱ k] =ᵐ[P] 0 := by
      have h_sub_eq : ΔM = M (k + 1) - M k := rfl
      have h_sub := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
      have h_mg : P[M (k + 1) | ℱ k] =ᵐ[P] M k := hM.condExp_ae_eq (Nat.le_succ k)
      have h_self := condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyAdapted k) (hM.integrable k)
      rw [h_sub_eq]
      filter_upwards [h_sub, h_mg] with ω h1 h2
      simp only [Pi.zero_apply]
      rw [h1, Pi.sub_apply, h2, h_self, sub_self]
    have h_ce_UV : P[ΔM | ℱ k] =ᵐ[P] U := by
      have h_eq : ΔM = fun ω => U ω + V ω * ξ k ω := funext hUV
      have h_add := condExp_add hU_int hVξ_int (ℱ k)
      have h_selfU := condExp_of_stronglyMeasurable (ℱ.le k) hU_sm hU_int
      have hξ_int : Integrable (ξ k) P :=
        Integrable.of_bound ((hξ.stronglyMeasurable_succ k).mono (ℱ.le _)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω => by rcases hξ.pm_one k ω with h | h <;> simp [h])
      have h_pull := condExp_mul_of_stronglyMeasurable_left hV_sm hVξ_int hξ_int
      rw [h_eq]
      filter_upwards [h_add, h_pull, hξ.indep_condExp k] with ω ha hp hi
      change P[(fun ω => U ω) + (fun ω => V ω * ξ k ω) | ℱ k] ω = U ω
      rw [ha, Pi.add_apply, h_selfU]
      have hp' : P[fun ω => V ω * ξ k ω | ℱ k] ω = V ω * P[ξ k | ℱ k] ω := hp
      rw [hp', hi, Pi.zero_apply, mul_zero, add_zero]
    have hU_zero : U =ᵐ[P] 0 := h_ce_UV.symm.trans h_ce_ΔM
    refine ⟨V, hV_sm, hV_int, ?_⟩
    filter_upwards [hU_zero] with ω hω
    simp only [Pi.zero_apply] at hω
    change ΔM ω = V ω * ξ k ω
    rw [hUV ω, hω, zero_add]
  choose H hH_sm _ hH_diff using h_decomp_step
  refine ⟨H, hH_sm, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [ih, hH_diff n] with ω hn hd
      rw [Finset.sum_range_succ]
      linarith
  · intro H' hH'_sm h_rep k
    have h_eq1 := h_rep (k + 1)
    have h_eq0 := h_rep k
    have h_diff_H' : (fun ω => H' k ω * ξ k ω) =ᵐ[P] fun ω => H k ω * ξ k ω := by
      filter_upwards [h_eq1, h_eq0, hH_diff k] with ω h1 h0 hd
      rw [Finset.sum_range_succ] at h1
      linarith
    filter_upwards [h_diff_H'] with ω hω
    have hsq := hξ.sq_eq_one k ω
    calc H' k ω = (H' k ω * ξ k ω) * ξ k ω := by rw [mul_assoc, ← sq, hsq, mul_one]
      _ = (H k ω * ξ k ω) * ξ k ω := by rw [hω]
      _ = H k ω := by rw [mul_assoc, ← sq, hsq, mul_one]

/-- **Discrete Itô `L²`-Isometry** for a square-integrable martingale `M` adapted to a Rademacher
filtration `(ℱ, ξ)`: if `M n =ᵐ[P] M 0 + ∑ k < n, H k * ξ k` with `H` predictable, then
`E[(M n - M 0)²] = ∑ k < n, E[H k ^ 2]`. -/
theorem discrete_ito_isometry {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ}
    (hξ : IsRademacherSeq P ℱ ξ) {M H : ℕ → Ω → ℝ}
    (hM_memLp : ∀ n, MemLp (M n) 2 P)
    (hH_sm : ∀ k, StronglyMeasurable[ℱ k] (H k))
    (h_rep : ∀ n, M n =ᵐ[P] fun ω => M 0 ω + ∑ k ∈ Finset.range n, H k ω * ξ k ω) :
    ∀ n, (∀ k < n, MemLp (H k) 2 P) ∧
      ∫ ω, (M n ω - M 0 ω) ^ 2 ∂P = ∑ k ∈ Finset.range n, ∫ ω, (H k ω) ^ 2 ∂P := by
  have hH_memLp : ∀ k, MemLp (H k) 2 P := by
    intro k
    have hΔM_memLp : MemLp (fun ω => M (k + 1) ω - M k ω) 2 P :=
      (hM_memLp (k + 1)).sub (hM_memLp k)
    have h_eq : (fun ω => H k ω * ξ k ω) =ᵐ[P] fun ω => M (k + 1) ω - M k ω := by
      filter_upwards [h_rep (k + 1), h_rep k] with ω h1 h0
      rw [Finset.sum_range_succ] at h1
      linarith
    have hHξ_memLp : MemLp (fun ω => H k ω * ξ k ω) 2 P := hΔM_memLp.ae_eq h_eq.symm
    have h_abs : (fun ω => H k ω) = fun ω => (H k ω * ξ k ω) * ξ k ω := by
      ext ω; rw [mul_assoc, ← sq, hξ.sq_eq_one k ω, mul_one]
    refine MemLp.mono' (hHξ_memLp.norm) ((hH_sm k).mono (ℱ.le k)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    rcases hξ.pm_one k ω with h | h <;> simp [h]
  have h_orth : ∀ j k, j < k → ∫ ω, (H j ω * ξ j ω) * (H k ω * ξ k ω) ∂P = 0 := by
    intro j k hjk
    have h_sm_left : StronglyMeasurable[ℱ k] (fun ω => H j ω * ξ j ω * H k ω) := by
      have hj1 : StronglyMeasurable[ℱ k] (H j) := (hH_sm j).mono (ℱ.mono hjk.le)
      have hj2 : StronglyMeasurable[ℱ k] (ξ j) :=
        (hξ.stronglyMeasurable_succ j).mono (ℱ.mono (Nat.succ_le_of_lt hjk))
      exact (hj1.mul hj2).mul (hH_sm k)
    have hHjξ_memLp : MemLp (fun ω => H j ω * ξ j ω) 2 P := by
      refine MemLp.mono' ((hH_memLp j).norm)
        (((hH_sm j).mono (ℱ.le j)).mul ((hξ.stronglyMeasurable_succ j).mono (ℱ.le _))).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      rcases hξ.pm_one j ω with h | h <;> simp [h]
    have h_prod_int : Integrable (fun ω => (H j ω * ξ j ω * H k ω) * ξ k ω) P := by
      have h_eq : (fun ω => (H j ω * ξ j ω * H k ω) * ξ k ω) =
          fun ω => (H j ω * ξ j ω) * (H k ω * ξ k ω) := by ext ω; ring
      rw [h_eq]
      have hHkξ_memLp : MemLp (fun ω => H k ω * ξ k ω) 2 P := by
        refine MemLp.mono' ((hH_memLp k).norm)
          (((hH_sm k).mono (ℱ.le k)).mul ((hξ.stronglyMeasurable_succ k).mono (ℱ.le _))).aestronglyMeasurable
          (Eventually.of_forall fun ω => ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        rcases hξ.pm_one k ω with h | h <;> simp [h]
      exact hHjξ_memLp.integrable_mul hHkξ_memLp
    have hξ_int : Integrable (ξ k) P :=
      Integrable.of_bound ((hξ.stronglyMeasurable_succ k).mono (ℱ.le _)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by rcases hξ.pm_one k ω with h | h <;> simp [h])
    have h_pull := condExp_mul_of_stronglyMeasurable_left h_sm_left h_prod_int hξ_int
    calc ∫ ω, (H j ω * ξ j ω) * (H k ω * ξ k ω) ∂P
        = ∫ ω, (H j ω * ξ j ω * H k ω) * ξ k ω ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
      _ = ∫ ω, P[fun ω => (H j ω * ξ j ω * H k ω) * ξ k ω | ℱ k] ω ∂P := (integral_condExp (ℱ.le k)).symm
      _ = ∫ ω, (H j ω * ξ j ω * H k ω) * P[ξ k | ℱ k] ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [h_pull] with ω hp
          exact hp
      _ = ∫ _, (0 : ℝ) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hξ.indep_condExp k] with ω hi
          simp only [Pi.zero_apply] at hi
          rw [hi, mul_zero]
      _ = 0 := by simp
  intro n
  refine ⟨fun k _ => hH_memLp k, ?_⟩
  have h_diff_eq : (fun ω => (M n ω - M 0 ω) ^ 2) =ᵐ[P]
      fun ω => (∑ k ∈ Finset.range n, H k ω * ξ k ω) ^ 2 := by
    filter_upwards [h_rep n] with ω hn
    rw [hn]
    ring
  rw [integral_congr_ae h_diff_eq]
  clear h_diff_eq
  induction n with
  | zero => simp
  | succ n ih =>
    have h_sq_split : (fun ω => (∑ k ∈ Finset.range (n + 1), H k ω * ξ k ω) ^ 2) =
        fun ω => (∑ k ∈ Finset.range n, H k ω * ξ k ω) ^ 2 +
          2 * ∑ k ∈ Finset.range n, (H k ω * ξ k ω) * (H n ω * ξ n ω) +
          (H n ω * ξ n ω) ^ 2 := by
      ext ω
      rw [Finset.sum_range_succ, add_sq, mul_assoc 2, Finset.sum_mul]
    have h_int_sum : Integrable (fun ω => (∑ k ∈ Finset.range n, H k ω * ξ k ω) ^ 2) P := by
      have h_mem : ∀ m : ℕ, MemLp (fun ω => ∑ k ∈ Finset.range m, H k ω * ξ k ω) 2 P := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have h_eq_s : (fun ω => ∑ k ∈ Finset.range (m + 1), H k ω * ξ k ω) =
              (fun ω => ∑ k ∈ Finset.range m, H k ω * ξ k ω) + fun ω => H m ω * ξ m ω := by
            ext ω; simp [Finset.sum_range_succ]
          rw [h_eq_s]
          refine ihm.add (MemLp.mono' ((hH_memLp m).norm)
            (((hH_sm m).mono (ℱ.le m)).mul ((hξ.stronglyMeasurable_succ m).mono (ℱ.le _))).aestronglyMeasurable
            (Eventually.of_forall fun ω => ?_))
          simp only [Real.norm_eq_abs, abs_mul]
          rcases hξ.pm_one m ω with h | h <;> simp [h]
      exact (h_mem n).integrable_sq
    have h_int_cross : ∀ k ∈ Finset.range n,
        Integrable (fun ω => (H k ω * ξ k ω) * (H n ω * ξ n ω)) P := by
      intro k hk
      have h1 : MemLp (fun ω => H k ω * ξ k ω) 2 P := MemLp.mono' ((hH_memLp k).norm)
        (((hH_sm k).mono (ℱ.le k)).mul ((hξ.stronglyMeasurable_succ k).mono (ℱ.le _))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [Real.norm_eq_abs, abs_mul]
          rcases hξ.pm_one k ω with h | h <;> simp [h])
      have h2 : MemLp (fun ω => H n ω * ξ n ω) 2 P := MemLp.mono' ((hH_memLp n).norm)
        (((hH_sm n).mono (ℱ.le n)).mul ((hξ.stronglyMeasurable_succ n).mono (ℱ.le _))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [Real.norm_eq_abs, abs_mul]
          rcases hξ.pm_one n ω with h | h <;> simp [h])
      exact h1.integrable_mul h2
    have h_gen_int : ∀ (s : Finset ℕ) (g : ℕ → Ω → ℝ), (∀ k ∈ s, Integrable (g k) P) →
        Integrable (fun ω => ∑ k ∈ s, g k ω) P := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ihs =>
        have h_eq_ins : (fun ω => ∑ k ∈ insert a s, g k ω) =
            g a + fun ω => ∑ k ∈ s, g k ω := by
          ext ω; simp [Finset.sum_insert has]
        rw [h_eq_ins]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ihs fun k hk => hg k (Finset.mem_insert_of_mem hk))
    have h_int_cross_sum : Integrable (fun ω => ∑ k ∈ Finset.range n, (H k ω * ξ k ω) * (H n ω * ξ n ω)) P :=
      h_gen_int (Finset.range n) (fun k ω => (H k ω * ξ k ω) * (H n ω * ξ n ω)) h_int_cross
    have h_int_last : Integrable (fun ω => (H n ω * ξ n ω) ^ 2) P := by
      have h_eq : (fun ω => (H n ω * ξ n ω) ^ 2) = fun ω => (H n ω) ^ 2 := by
        ext ω; rw [mul_pow, hξ.sq_eq_one n ω, mul_one]
      rw [h_eq]
      exact (hH_memLp n).integrable_sq
    have h_int_sum_eq : ∫ ω, (∑ k ∈ Finset.range n, (H k ω * ξ k ω) * (H n ω * ξ n ω)) ∂P =
        ∑ k ∈ Finset.range n, ∫ ω, (H k ω * ξ k ω) * (H n ω * ξ n ω) ∂P := by
      have h_gen : ∀ (s : Finset ℕ) (g : ℕ → Ω → ℝ), (∀ k ∈ s, Integrable (g k) P) →
          ∫ ω, (∑ k ∈ s, g k ω) ∂P = ∑ k ∈ s, ∫ ω, g k ω ∂P := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ihs =>
          have h_eq_ins : (fun ω => ∑ k ∈ insert a s, g k ω) =
              fun ω => g a ω + ∑ k ∈ s, g k ω := by
            ext ω; simp [Finset.sum_insert has]
          have h_int_s : Integrable (fun ω => ∑ k ∈ s, g k ω) P :=
            h_gen_int s g fun k hk => hg k (Finset.mem_insert_of_mem hk)
          rw [h_eq_ins, integral_add (hg a (Finset.mem_insert_self a s)) h_int_s,
            ihs fun k hk => hg k (Finset.mem_insert_of_mem hk), Finset.sum_insert has]
      exact h_gen (Finset.range n) (fun k ω => (H k ω * ξ k ω) * (H n ω * ξ n ω)) h_int_cross
    rw [h_sq_split,
      integral_add (f := fun ω => (∑ k ∈ Finset.range n, H k ω * ξ k ω) ^ 2 +
          2 * ∑ k ∈ Finset.range n, (H k ω * ξ k ω) * (H n ω * ξ n ω))
        (g := fun ω => (H n ω * ξ n ω) ^ 2)
        (h_int_sum.add (h_int_cross_sum.const_mul 2)) h_int_last,
      integral_add (f := fun ω => (∑ k ∈ Finset.range n, H k ω * ξ k ω) ^ 2)
        (g := fun ω => 2 * ∑ k ∈ Finset.range n, (H k ω * ξ k ω) * (H n ω * ξ n ω))
        h_int_sum (h_int_cross_sum.const_mul 2),
      integral_const_mul, h_int_sum_eq]
    have h_cross_zero : ∑ k ∈ Finset.range n, ∫ ω, (H k ω * ξ k ω) * (H n ω * ξ n ω) ∂P = 0 :=
      Finset.sum_eq_zero fun k hk => h_orth k n (Finset.mem_range.mp hk)
    have h_last_eq : ∫ ω, (H n ω * ξ n ω) ^ 2 ∂P = ∫ ω, (H n ω) ^ 2 ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [mul_pow, hξ.sq_eq_one n ω, mul_one]
    rw [h_cross_zero, mul_zero, add_zero, h_last_eq, Finset.sum_range_succ, ih]
