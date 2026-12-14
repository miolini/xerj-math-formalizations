/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Nagata-Smirnov Metrization Theorem

This file formalizes the Nagata-Smirnov metrization theorem: a topological space `X` is metrizable
if and only if it is regular Hausdorff (`T3Space X`) and admits a sigma-locally finite topological
basis `ℬ : ℕ → Set (Set X)`.

## Main results
* `NagataSmirnov.normalSpace_of_t3_sigmaLocallyFiniteBasis`: A `T3Space` with a sigma-locally
  finite basis is `NormalSpace`.
* `NagataSmirnov.metrizableSpace_of_t3_sigmaLocallyFiniteBasis`: A `T3Space` with a sigma-locally
  finite basis is `MetrizableSpace` (via Urysohn's lemma and a weighted `ℓ^∞` pseudometric).
* `NagataSmirnov.nagata_smirnov`: Full characterization `MetrizableSpace X ↔ T3Space X ∧ ...`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace NagataSmirnov

section NormalFromSigmaLocallyFinite

private lemma closure_sUnion_subset_of_locallyFinite {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (h_lf : LocallyFinite (fun U : ℬ => (U : Set X)))
    {P : Set X → Prop} {K : Set X} (hP : ∀ U ∈ ℬ, P U → closure U ⊆ K) :
    closure (⋃₀ {U ∈ ℬ | P U}) ⊆ K := by
  let S : Set ℬ := {U : ℬ | P U.1}
  have h_eq : ⋃₀ {U ∈ ℬ | P U} = ⋃ U : S, (U.1 : Set X) := by
    ext x
    simp only [mem_sUnion, mem_iUnion, Subtype.exists, S]
    constructor
    · rintro ⟨U, ⟨hU, hPU⟩, hx⟩
      exact ⟨U, hU, hPU, hx⟩
    · rintro ⟨U, hU, hPU, hx⟩
      exact ⟨U, ⟨hU, hPU⟩, hx⟩
  rw [h_eq]
  have h_lf_S : LocallyFinite (fun U : S => (U.1 : Set X)) :=
    h_lf.comp_injective Subtype.coe_injective
  rw [h_lf_S.closure_iUnion]
  refine iUnion_subset fun U => ?_
  exact hP U.1.1 U.1.2 U.2

/-- A `T3Space` with a sigma-locally finite topological basis is `NormalSpace`. -/
theorem normalSpace_of_t3_sigmaLocallyFiniteBasis {X : Type*} [TopologicalSpace X]
    [T3Space X] (ℬ : ℕ → Set (Set X))
    (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (h_basis : TopologicalSpace.IsTopologicalBasis (⋃ n, ℬ n)) :
    NormalSpace X := by
  refine ⟨fun s t hs ht hst => ?_⟩
  let U_set : ℕ → Set X := fun n => ⋃₀ {U ∈ ℬ n | closure U ⊆ tᶜ}
  let V_set : ℕ → Set X := fun n => ⋃₀ {V ∈ ℬ n | closure V ⊆ sᶜ}
  have hU_open : ∀ n, IsOpen (U_set n) := fun n =>
    isOpen_sUnion fun U hU => h_open n U hU.1
  have hV_open : ∀ n, IsOpen (V_set n) := fun n =>
    isOpen_sUnion fun V hV => h_open n V hV.1
  have hU_cl : ∀ n, closure (U_set n) ⊆ tᶜ := fun n =>
    closure_sUnion_subset_of_locallyFinite (h_lf n) fun _ _ h => h
  have hV_cl : ∀ n, closure (V_set n) ⊆ sᶜ := fun n =>
    closure_sUnion_subset_of_locallyFinite (h_lf n) fun _ _ h => h
  have hs_cov : s ⊆ ⋃ n, U_set n := by
    intro x hx
    have hxt : tᶜ ∈ 𝓝 x := ht.isOpen_compl.mem_nhds (hst.notMem_of_mem_left hx)
    obtain ⟨K, hK_mem, hK_cl, hK_sub⟩ := exists_mem_nhds_isClosed_subset hxt
    obtain ⟨B, hB_mem, hxB, hBK⟩ := h_basis.mem_nhds_iff.mp hK_mem
    rcases mem_iUnion.mp hB_mem with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨B, ⟨hn, ?_⟩, hxB⟩⟩
    exact (closure_minimal hBK hK_cl).trans hK_sub
  have ht_cov : t ⊆ ⋃ n, V_set n := by
    intro x hx
    have hxs : sᶜ ∈ 𝓝 x := hs.isOpen_compl.mem_nhds (hst.notMem_of_mem_right hx)
    obtain ⟨K, hK_mem, hK_cl, hK_sub⟩ := exists_mem_nhds_isClosed_subset hxs
    obtain ⟨B, hB_mem, hxB, hBK⟩ := h_basis.mem_nhds_iff.mp hK_mem
    rcases mem_iUnion.mp hB_mem with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨B, ⟨hn, ?_⟩, hxB⟩⟩
    exact (closure_minimal hBK hK_cl).trans hK_sub
  let U' : ℕ → Set X := fun n => U_set n \ ⋃ k ≤ n, closure (V_set k)
  let V' : ℕ → Set X := fun n => V_set n \ ⋃ k ≤ n, closure (U_set k)
  have hU'_open : ∀ n, IsOpen (U' n) := fun n =>
    (hU_open n).sdiff ((Set.finite_le_nat n).isClosed_biUnion fun _ _ => isClosed_closure)
  have hV'_open : ∀ n, IsOpen (V' n) := fun n =>
    (hV_open n).sdiff ((Set.finite_le_nat n).isClosed_biUnion fun _ _ => isClosed_closure)
  refine ⟨⋃ n, U' n, ⋃ n, V' n, isOpen_iUnion hU'_open, isOpen_iUnion hV'_open, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_iUnion.mp (hs_cov hx) with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, hn, ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro k _ hxk
    exact hV_cl k hxk hx
  · intro x hx
    rcases mem_iUnion.mp (ht_cov hx) with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, hn, ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro k _ hxk
    exact hU_cl k hxk hx
  · rw [disjoint_left]
    rintro x hxU hxV
    rcases mem_iUnion.mp hxU with ⟨n, hnU, hn_not⟩
    rcases mem_iUnion.mp hxV with ⟨m, hmV, hm_not⟩
    rcases le_total m n with hmn | hnm
    · exact hn_not (mem_iUnion₂.mpr ⟨m, hmn, subset_closure hmV⟩)
    · exact hm_not (mem_iUnion₂.mpr ⟨n, hnm, subset_closure hnU⟩)

end NormalFromSigmaLocallyFinite

section BackwardDirection

private lemma urysohnPair_disjoint {X : Type*} [TopologicalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (U : ℬ n) :
    Disjoint (U : Set X)ᶜ (closure (⋃₀ {V ∈ ℬ m | closure V ⊆ (U : Set X)})) :=
  disjoint_compl_left.mono_right
    (closure_sUnion_subset_of_locallyFinite (h_lf m) fun _ _ h => h)

private noncomputable def urysohnPair {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (U : ℬ n) : C(X, ℝ) :=
  (exists_continuous_zero_one_of_isClosed
    (h_open n U.1 U.2).isClosed_compl isClosed_closure
    (urysohnPair_disjoint ℬ h_lf n m U)).choose

private lemma urysohnPair_range {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (U : ℬ n) (x : X) :
    urysohnPair ℬ h_open h_lf n m U x ∈ Set.Icc 0 1 := by
  dsimp [urysohnPair]
  exact (exists_continuous_zero_one_of_isClosed (h_open n U.1 U.2).isClosed_compl
    isClosed_closure (urysohnPair_disjoint ℬ h_lf n m U)).choose_spec.2.2 x

private lemma urysohnPair_zero_of_notMem {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (U : ℬ n) {x : X} (hx : x ∉ (U : Set X)) :
    urysohnPair ℬ h_open h_lf n m U x = 0 := by
  dsimp [urysohnPair]
  exact (exists_continuous_zero_one_of_isClosed (h_open n U.1 U.2).isClosed_compl
    isClosed_closure (urysohnPair_disjoint ℬ h_lf n m U)).choose_spec.1 hx

private lemma urysohnPair_one_of_mem {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (U : ℬ n) {V : Set X} (hV : V ∈ ℬ m) (hV_sub : closure V ⊆ (U : Set X))
    {x : X} (hx : x ∈ V) :
    urysohnPair ℬ h_open h_lf n m U x = 1 := by
  dsimp [urysohnPair]
  apply (exists_continuous_zero_one_of_isClosed (h_open n U.1 U.2).isClosed_compl
    isClosed_closure (urysohnPair_disjoint ℬ h_lf n m U)).choose_spec.2.1
  exact subset_closure (mem_sUnion.mpr ⟨V, ⟨hV, hV_sub⟩, hx⟩)

private noncomputable def levelDist {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (x y : X) : ℝ :=
  ⨆ U : ℬ n, |urysohnPair ℬ h_open h_lf n m U x - urysohnPair ℬ h_open h_lf n m U y|

private lemma levelDist_nonneg {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (x y : X) : 0 ≤ levelDist ℬ h_open h_lf n m x y :=
  Real.iSup_nonneg fun _ => abs_nonneg _

private lemma levelDist_le_one {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (x y : X) : levelDist ℬ h_open h_lf n m x y ≤ 1 := by
  refine Real.iSup_le (fun U => ?_) (by positivity)
  have hx := urysohnPair_range ℬ h_open h_lf n m U x
  have hy := urysohnPair_range ℬ h_open h_lf n m U y
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma levelDist_bddAbove {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (x y : X) :
    BddAbove (range fun U : ℬ n =>
      |urysohnPair ℬ h_open h_lf n m U x - urysohnPair ℬ h_open h_lf n m U y|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨U, rfl⟩
  have hx := urysohnPair_range ℬ h_open h_lf n m U x
  have hy := urysohnPair_range ℬ h_open h_lf n m U y
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma levelDist_self {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (x : X) : levelDist ℬ h_open h_lf n m x x = 0 := by
  simp [levelDist]

private lemma levelDist_comm {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (x y : X) :
    levelDist ℬ h_open h_lf n m x y = levelDist ℬ h_open h_lf n m y x := by
  simp only [levelDist, abs_sub_comm]

private lemma levelDist_triangle {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (x y z : X) :
    levelDist ℬ h_open h_lf n m x z ≤
      levelDist ℬ h_open h_lf n m x y + levelDist ℬ h_open h_lf n m y z := by
  refine Real.iSup_le (fun U => ?_)
    (add_nonneg (levelDist_nonneg ℬ h_open h_lf n m x y) (levelDist_nonneg ℬ h_open h_lf n m y z))
  have h1 : |urysohnPair ℬ h_open h_lf n m U x - urysohnPair ℬ h_open h_lf n m U z| ≤
      |urysohnPair ℬ h_open h_lf n m U x - urysohnPair ℬ h_open h_lf n m U y| +
      |urysohnPair ℬ h_open h_lf n m U y - urysohnPair ℬ h_open h_lf n m U z| :=
    abs_sub_le _ _ _
  have h2 : |urysohnPair ℬ h_open h_lf n m U x - urysohnPair ℬ h_open h_lf n m U y| ≤
      levelDist ℬ h_open h_lf n m x y :=
    le_ciSup (levelDist_bddAbove ℬ h_open h_lf n m x y) U
  have h3 : |urysohnPair ℬ h_open h_lf n m U y - urysohnPair ℬ h_open h_lf n m U z| ≤
      levelDist ℬ h_open h_lf n m y z :=
    le_ciSup (levelDist_bddAbove ℬ h_open h_lf n m y z) U
  linarith

private lemma levelDist_nhds {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (n m : ℕ) (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    {y : X | levelDist ℬ h_open h_lf n m x₀ y < ε} ∈ 𝓝 x₀ := by
  obtain ⟨N₀, hN₀_mem, hN₀_fin⟩ := h_lf n x₀
  have h_cont : ∀ U ∈ {U : ℬ n | ((U : Set X) ∩ N₀).Nonempty},
      {y : X | |urysohnPair ℬ h_open h_lf n m U x₀ - urysohnPair ℬ h_open h_lf n m U y| < ε / 2} ∈
        𝓝 x₀ := by
    intro U _
    have hc := (urysohnPair ℬ h_open h_lf n m U).continuous.continuousAt (x := x₀)
    have h_ball : Metric.ball (urysohnPair ℬ h_open h_lf n m U x₀) (ε / 2) ∈
        𝓝 (urysohnPair ℬ h_open h_lf n m U x₀) :=
      Metric.ball_mem_nhds _ (half_pos hε)
    filter_upwards [hc h_ball] with y hy
    simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hy
  have h_inter : (⋂ U ∈ {U : ℬ n | ((U : Set X) ∩ N₀).Nonempty},
      {y : X | |urysohnPair ℬ h_open h_lf n m U x₀ - urysohnPair ℬ h_open h_lf n m U y| < ε / 2}) ∈
        𝓝 x₀ :=
    (Filter.biInter_mem hN₀_fin).mpr h_cont
  filter_upwards [hN₀_mem, h_inter] with y hyN₀ hy_inter
  have h_le : levelDist ℬ h_open h_lf n m x₀ y ≤ ε / 2 := by
    refine Real.iSup_le (fun U => ?_) (by positivity)
    by_cases hU : ((U : Set X) ∩ N₀).Nonempty
    · exact (mem_iInter₂.mp hy_inter U hU).le
    · rw [not_nonempty_iff_eq_empty] at hU
      have hx₀_out : x₀ ∉ (U : Set X) := fun h => by
        have : x₀ ∈ (U : Set X) ∩ N₀ := ⟨h, mem_of_mem_nhds hN₀_mem⟩
        rw [hU] at this; exact this
      have hy_out : y ∉ (U : Set X) := fun h => by
        have : y ∈ (U : Set X) ∩ N₀ := ⟨h, hyN₀⟩
        rw [hU] at this; exact this
      rw [urysohnPair_zero_of_notMem ℬ h_open h_lf n m U hx₀_out,
        urysohnPair_zero_of_notMem ℬ h_open h_lf n m U hy_out, sub_self, abs_zero]
      positivity
  linarith

private noncomputable def levelWeight (p : ℕ × ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (p.1 + p.2 + 2)

private lemma levelWeight_pos (p : ℕ × ℕ) : 0 < levelWeight p := by
  dsimp [levelWeight]
  positivity

private lemma summable_levelWeight : Summable levelWeight := by
  have h_eq : levelWeight = fun p : ℕ × ℕ => ((1 / 2 : ℝ) ^ (p.1 + 1)) * ((1 / 2 : ℝ) ^ (p.2 + 1)) := by
    ext p
    dsimp [levelWeight]
    rw [← pow_add]
    ring_nf
  rw [h_eq]
  have h1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (1 / 2 : ℝ)
  exact h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)

private noncomputable def nagataDist {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (x y : X) : ℝ :=
  ∑' p : ℕ × ℕ, levelWeight p * levelDist ℬ h_open h_lf p.1 p.2 x y

private lemma nagataDist_summable {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (ℬ : ℕ → Set (Set X)) (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (x y : X) :
    Summable (fun p : ℕ × ℕ => levelWeight p * levelDist ℬ h_open h_lf p.1 p.2 x y) := by
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (levelWeight_pos p).le
    (levelDist_nonneg ℬ h_open h_lf p.1 p.2 x y)) (fun p => ?_) summable_levelWeight
  exact mul_le_of_le_one_right (levelWeight_pos p).le (levelDist_le_one ℬ h_open h_lf p.1 p.2 x y)

/-- A `T3Space` with a sigma-locally finite topological basis is `MetrizableSpace`. -/
theorem metrizableSpace_of_t3_sigmaLocallyFiniteBasis {X : Type*} [TopologicalSpace X]
    [T3Space X] (ℬ : ℕ → Set (Set X))
    (h_open : ∀ n, ∀ U ∈ ℬ n, IsOpen U)
    (h_lf : ∀ n, LocallyFinite (fun U : ℬ n => (U : Set X)))
    (h_basis : TopologicalSpace.IsTopologicalBasis (⋃ n, ℬ n)) :
    TopologicalSpace.MetrizableSpace X := by
  have : NormalSpace X := normalSpace_of_t3_sigmaLocallyFiniteBasis ℬ h_open h_lf h_basis
  let d : X → X → ℝ := nagataDist ℬ h_open h_lf
  have hd_self : ∀ x, d x x = 0 := fun x => by
    simp [d, nagataDist, levelDist_self]
  have hd_comm : ∀ x y, d x y = d y x := fun x y => by
    simp only [d, nagataDist, levelDist_comm]
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z => by
    dsimp [d, nagataDist]
    rw [← (nagataDist_summable ℬ h_open h_lf x y).tsum_add (nagataDist_summable ℬ h_open h_lf y z)]
    refine Summable.tsum_le_tsum (fun p => ?_)
      (nagataDist_summable ℬ h_open h_lf x z)
      ((nagataDist_summable ℬ h_open h_lf x y).add (nagataDist_summable ℬ h_open h_lf y z))
    have h_w : 0 ≤ levelWeight p := (levelWeight_pos p).le
    calc levelWeight p * levelDist ℬ h_open h_lf p.1 p.2 x z
        ≤ levelWeight p * (levelDist ℬ h_open h_lf p.1 p.2 x y +
            levelDist ℬ h_open h_lf p.1 p.2 y z) :=
          mul_le_mul_of_nonneg_left (levelDist_triangle ℬ h_open h_lf p.1 p.2 x y z) h_w
      _ = levelWeight p * levelDist ℬ h_open h_lf p.1 p.2 x y +
            levelWeight p * levelDist ℬ h_open h_lf p.1 p.2 y z := mul_add _ _ _
  have hd_top : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
    intro s
    constructor
    · intro hs x hx
      obtain ⟨B, hB_mem, hxB, hBs⟩ := h_basis.mem_nhds_iff.mp (hs.mem_nhds hx)
      rcases mem_iUnion.mp hB_mem with ⟨n, hn⟩
      obtain ⟨K, hK_mem, hK_cl, hK_sub⟩ :=
        exists_mem_nhds_isClosed_subset ((h_open n B hn).mem_nhds hxB)
      obtain ⟨V, hV_mem, hxV, hVK⟩ := h_basis.mem_nhds_iff.mp hK_mem
      rcases mem_iUnion.mp hV_mem with ⟨m, hm⟩
      have hV_cl : closure V ⊆ B := (closure_minimal hVK hK_cl).trans hK_sub
      refine ⟨levelWeight (n, m), levelWeight_pos (n, m), fun y hy => ?_⟩
      apply hBs
      by_contra hyB
      have h1 : urysohnPair ℬ h_open h_lf n m ⟨B, hn⟩ x = 1 :=
        urysohnPair_one_of_mem ℬ h_open h_lf n m ⟨B, hn⟩ hm hV_cl hxV
      have h0 : urysohnPair ℬ h_open h_lf n m ⟨B, hn⟩ y = 0 :=
        urysohnPair_zero_of_notMem ℬ h_open h_lf n m ⟨B, hn⟩ hyB
      have h_lvl : 1 ≤ levelDist ℬ h_open h_lf n m x y := by
        calc (1 : ℝ) = |1 - 0| := by norm_num
          _ = |urysohnPair ℬ h_open h_lf n m ⟨B, hn⟩ x -
                urysohnPair ℬ h_open h_lf n m ⟨B, hn⟩ y| := by rw [h1, h0]
          _ ≤ levelDist ℬ h_open h_lf n m x y :=
            le_ciSup (levelDist_bddAbove ℬ h_open h_lf n m x y) ⟨B, hn⟩
      have h_term : levelWeight (n, m) ≤
          levelWeight (n, m) * levelDist ℬ h_open h_lf n m x y :=
        le_mul_of_one_le_right (levelWeight_pos (n, m)).le h_lvl
      have h_le_d : levelWeight (n, m) * levelDist ℬ h_open h_lf n m x y ≤ d x y :=
        Summable.le_tsum (nagataDist_summable ℬ h_open h_lf x y) (n, m) fun p _ =>
          mul_nonneg (levelWeight_pos p).le (levelDist_nonneg ℬ h_open h_lf p.1 p.2 x y)
      linarith
    · intro hs
      rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨ε, hε, hy_sub⟩ := hs x hx
      have h_tail : ∃ F : Finset (ℕ × ℕ),
          ∑' p : ℕ × ℕ, levelWeight p - ∑ p ∈ F, levelWeight p < ε / 2 := by
        obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp summable_levelWeight.hasSum (ε / 2) (half_pos hε)
        refine ⟨F, ?_⟩
        have hF' := hF F Subset.rfl
        rw [Real.dist_eq, abs_sub_comm] at hF'
        exact lt_of_le_of_lt (le_abs_self _) hF'
      obtain ⟨F, hF⟩ := h_tail
      let W : ℝ := ∑ p ∈ F, levelWeight p + 1
      have hW_pos : 0 < W := by
        have h_sum_nn : 0 ≤ ∑ p ∈ F, levelWeight p :=
          Finset.sum_nonneg fun p _ => (levelWeight_pos p).le
        linarith
      have h_F_mem : (⋂ p ∈ F, {y : X | levelDist ℬ h_open h_lf p.1 p.2 x y < ε / (2 * W)}) ∈ 𝓝 x :=
        (Filter.biInter_finset_mem F).mpr fun p _ =>
          levelDist_nhds ℬ h_open h_lf p.1 p.2 x (by positivity)
      filter_upwards [h_F_mem] with y hy
      apply hy_sub
      have h_split : d x y ≤ (∑ p ∈ F, levelWeight p * levelDist ℬ h_open h_lf p.1 p.2 x y) +
          (∑' p : ℕ × ℕ, levelWeight p - ∑ p ∈ F, levelWeight p) := by
        dsimp [d, nagataDist]
        have h_s := nagataDist_summable ℬ h_open h_lf x y
        rw [← h_s.sum_add_tsum_compl (s := F)]
        have h_w := summable_levelWeight
        rw [← h_w.sum_add_tsum_compl (s := F)]
        have h_compl : ∑' p : ↑(F : Set (ℕ × ℕ))ᶜ,
            levelWeight p.1 * levelDist ℬ h_open h_lf p.1.1 p.1.2 x y ≤
            ∑' p : ↑(F : Set (ℕ × ℕ))ᶜ, levelWeight p.1 := by
          refine Summable.tsum_le_tsum (fun p => ?_)
            (h_s.subtype _) (h_w.subtype _)
          exact mul_le_of_le_one_right (levelWeight_pos p.1).le
            (levelDist_le_one ℬ h_open h_lf p.1.1 p.1.2 x y)
        linarith
      have h_F_sum : ∑ p ∈ F, levelWeight p * levelDist ℬ h_open h_lf p.1 p.2 x y < ε / 2 := by
        calc ∑ p ∈ F, levelWeight p * levelDist ℬ h_open h_lf p.1 p.2 x y
            ≤ ∑ p ∈ F, levelWeight p * (ε / (2 * W)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              exact mul_le_mul_of_nonneg_left (mem_iInter₂.mp hy p hp).le (levelWeight_pos p).le
          _ = (∑ p ∈ F, levelWeight p) * (ε / (2 * W)) := (Finset.sum_mul _ _ _).symm
          _ < W * (ε / (2 * W)) := by
              gcongr
              linarith
          _ = ε / 2 := by field_simp [hW_pos.ne']
      linarith
  let _ : PseudoMetricSpace X := PseudoMetricSpace.ofDistTopology d hd_self hd_comm hd_tri hd_top
  exact TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace

end BackwardDirection

/-- **Nagata-Smirnov Metrization Theorem**:
A topological space `X` is metrizable if and only if it is regular Hausdorff (`T3Space X`) and
admits a sigma-locally finite topological basis. -/
theorem nagata_smirnov (X : Type*) [TopologicalSpace X] :
    TopologicalSpace.MetrizableSpace X ↔
      T3Space X ∧
        ∃ ℬ : ℕ → Set (Set X),
          (∀ n, ∀ U ∈ ℬ n, IsOpen U) ∧
          (∀ n, LocallyFinite (fun U : ℬ n => (U : Set X))) ∧
          TopologicalSpace.IsTopologicalBasis (⋃ n, ℬ n) := by
  constructor
  · intro h_met
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    refine ⟨inferInstance, ?_⟩
    have h_ref : ∀ n : ℕ, ∃ v : X → Set X,
        (∀ x, IsOpen (v x)) ∧ ⋃ x, v x = univ ∧ LocallyFinite v ∧
        (∀ x, v x ⊆ ball x (1 / ((n : ℝ) + 1))) := fun n =>
      precise_refinement (fun x => ball x (1 / ((n : ℝ) + 1)))
        (fun x => isOpen_ball)
        (eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨x, mem_ball_self (by positivity)⟩)
    choose v hv_open hv_cov hv_lf hv_sub using h_ref
    refine ⟨fun n => range (v n), ?_, ?_, ?_⟩
    · rintro n _ ⟨x, rfl⟩
      exact hv_open n x
    · intro n x
      obtain ⟨t, ht_nhds, ht_fin⟩ := hv_lf n x
      refine ⟨t, ht_nhds, ?_⟩
      have h_sub : {U : range (v n) | ((U : Set X) ∩ t).Nonempty} ⊆
          (fun y : X => ⟨v n y, y, rfl⟩) '' {y : X | (v n y ∩ t).Nonempty} := by
        rintro ⟨_, y, rfl⟩ hy
        exact ⟨y, hy, rfl⟩
      exact (ht_fin.image _).subset h_sub
    · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · intro u hu
        rcases mem_iUnion.mp hu with ⟨n, x, rfl⟩
        exact hv_open n x
      · intro x s hx hs
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hs x hx
        obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
        rcases mem_iUnion.mp ((hv_cov n).symm ▸ mem_univ x) with ⟨y, hxy⟩
        refine ⟨v n y, mem_iUnion.mpr ⟨n, y, rfl⟩, hxy, ?_⟩
        refine (hv_sub n y).trans (fun z hz => hr_sub ?_)
        have h_lt : 2 / ((n : ℝ) + 1) < r := by
          rw [div_lt_iff₀ (by positivity)] at hn ⊢
          nlinarith
        have h_xy : dist x y < 1 / ((n : ℝ) + 1) := mem_ball.mp (hv_sub n y hxy)
        have h_yz : dist y z < 1 / ((n : ℝ) + 1) := by
          rw [dist_comm]
          exact mem_ball.mp hz
        calc dist z x = dist x z := dist_comm z x
          _ ≤ dist x y + dist y z := dist_triangle x y z
          _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add h_xy h_yz
          _ = 2 / ((n : ℝ) + 1) := by ring
          _ < r := h_lt
  · rintro ⟨_, ℬ, h_open, h_lf, h_basis⟩
    exact metrizableSpace_of_t3_sigmaLocallyFiniteBasis ℬ h_open h_lf h_basis

end NagataSmirnov
