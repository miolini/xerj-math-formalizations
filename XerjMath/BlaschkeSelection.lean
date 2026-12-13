/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Blaschke Selection Theorem

We prove the Blaschke selection theorem: any uniformly bounded sequence of nonempty compact convex
sets in a finite-dimensional real normed space (in particular `EuclideanSpace ℝ (Fin d)`) admits
a subsequence converging in Hausdorff distance (`Metric.hausdorffDist`) to a nonempty compact
convex set.

## Main results

- `BlaschkeSelection.isCompact_subsets_of_isCompact`: For a compact subset `t` of a complete
  metric space `α`, the collection `{K : NonemptyCompacts α | (K : Set α) ⊆ t}` is compact in
  the Hausdorff metric.
- `BlaschkeSelection.convex_of_tendsto_hausdorffDist`: The Hausdorff limit of a sequence of
  nonempty compact convex sets is convex.
- `BlaschkeSelection.blaschke_selection`: Blaschke selection theorem for `NonemptyCompacts E`
  in a finite-dimensional real normed space `E`.
- `BlaschkeSelection.blaschke_selection_set`: Set-valued version of the Blaschke selection theorem.
- `BlaschkeSelection.blaschke_selection_euclidean`: Specialized version for
  `EuclideanSpace ℝ (Fin d)`.
-/

@[expose] public section

open Filter Metric TopologicalSpace
open scoped Topology

namespace BlaschkeSelection

/-- For any compact subset `t` of a complete metric space `α`, the set of nonempty compact subsets
of `t` is compact in `NonemptyCompacts α` (equipped with the Hausdorff metric). -/
theorem isCompact_subsets_of_isCompact {α : Type*} [MetricSpace α] [CompleteSpace α]
    {t : Set α} (ht : IsCompact t) :
    IsCompact {K : NonemptyCompacts α | (K : Set α) ⊆ t} := by
  let S : Set (NonemptyCompacts α) := {K : NonemptyCompacts α | (K : Set α) ⊆ t}
  have hS_tb : TotallyBounded S :=
    NonemptyCompacts.totallyBounded_subsets_of_totallyBounded ht.totallyBounded
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro K L hKS hKL x hx
    rw [← ht.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hKL
    obtain ⟨N, hN⟩ := hKL ε hε
    have hdist : hausdorffDist (L : Set α) (K N : Set α) < ε := by
      rw [hausdorffDist_comm, ← TopologicalSpace.NonemptyCompacts.dist_eq]
      exact hN N le_rfl
    have hinf : infDist x (K N : Set α) < ε := by
      have hfin : hausdorffEDist (L : Set α) (K N : Set α) ≠ ⊤ :=
        hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty (K N).nonempty
          L.isCompact.isBounded (K N).isCompact.isBounded
      exact (infDist_le_hausdorffDist_of_mem hx hfin).trans_lt hdist
    obtain ⟨y, hyKN, hxy⟩ := (infDist_lt_iff (K N).nonempty).mp hinf
    exact ⟨y, hKS N hyKN, hxy⟩
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨hS_tb, hS_closed.isComplete⟩

/-- The Hausdorff limit of a sequence of nonempty compact convex sets is convex. -/
theorem convex_of_tendsto_hausdorffDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ → NonemptyCompacts E) (L : NonemptyCompacts E)
    (hconv : ∀ n, Convex ℝ (K n : Set E))
    (htend : Tendsto (fun n => hausdorffDist (K n : Set E) (L : Set E)) atTop (nhds 0)) :
    Convex ℝ (L : Set E) := by
  intro x hx y hy a b ha hb hab
  rw [← L.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
  have hdist : hausdorffDist (K N : Set E) (L : Set E) < ε / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg] at h
    exact h
  have hfin_LK : hausdorffEDist (L : Set E) (K N : Set E) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty (K N).nonempty
      L.isCompact.isBounded (K N).isCompact.isBounded
  have hfin_KL : hausdorffEDist (K N : Set E) (L : Set E) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (K N).nonempty L.nonempty
      (K N).isCompact.isBounded L.isCompact.isBounded
  have hdist_LK : hausdorffDist (L : Set E) (K N : Set E) < ε / 2 := by
    rwa [hausdorffDist_comm]
  obtain ⟨xN, hxN, hxxN⟩ := (infDist_lt_iff (K N).nonempty).mp
    ((infDist_le_hausdorffDist_of_mem hx hfin_LK).trans_lt hdist_LK)
  obtain ⟨yN, hyN, hyyN⟩ := (infDist_lt_iff (K N).nonempty).mp
    ((infDist_le_hausdorffDist_of_mem hy hfin_LK).trans_lt hdist_LK)
  let wN : E := a • xN + b • yN
  have hwN : wN ∈ (K N : Set E) := hconv N hxN hyN ha hb hab
  obtain ⟨z, hz, hwNz⟩ := (infDist_lt_iff L.nonempty).mp
    ((infDist_le_hausdorffDist_of_mem hwN hfin_KL).trans_lt hdist)
  refine ⟨z, hz, ?_⟩
  have hw_dist : dist (a • x + b • y) wN < ε / 2 := by
    rw [dist_eq_norm]
    have hdiff : (a • x + b • y) - wN = a • (x - xN) + b • (y - yN) := by
      dsimp only [wN]
      rw [smul_sub, smul_sub]
      abel
    rw [hdiff]
    calc
      ‖a • (x - xN) + b • (y - yN)‖
          ≤ ‖a • (x - xN)‖ + ‖b • (y - yN)‖ := norm_add_le _ _
      _ = a * ‖x - xN‖ + b * ‖y - yN‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * dist x xN + b * dist y yN := by rw [dist_eq_norm, dist_eq_norm]
      _ < a * (ε / 2) + b * (ε / 2) := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb_pos : 0 < b := by linarith
            simp only [zero_mul, zero_add]
            exact mul_lt_mul_of_pos_left hyyN hb_pos
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxxN ha_pos)
              (mul_le_mul_of_nonneg_left hyyN.le hb)
      _ = (a + b) * (ε / 2) := by ring
      _ = ε / 2 := by rw [hab, one_mul]
  calc
    dist (a • x + b • y) z ≤ dist (a • x + b • y) wN + dist wN z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hw_dist hwNz
    _ = ε := add_halves ε

/-- **Blaschke Selection Theorem** (for `NonemptyCompacts E`): any uniformly bounded sequence of
nonempty compact convex sets in a finite-dimensional real normed space `E` has a subsequence
converging in Hausdorff distance to a nonempty compact convex set. -/
theorem blaschke_selection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ℕ → NonemptyCompacts E)
    (hconv : ∀ n, Convex ℝ (K n : Set E))
    (hbdd : ∃ R : ℝ, ∀ n, (K n : Set E) ⊆ closedBall (0 : E) R) :
    ∃ L : NonemptyCompacts E, Convex ℝ (L : Set E) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => hausdorffDist (K (φ n) : Set E) (L : Set E)) atTop (nhds 0) := by
  obtain ⟨R, hR⟩ := hbdd
  have hS_comp : IsCompact {L : NonemptyCompacts E | (L : Set E) ⊆ closedBall (0 : E) R} :=
    isCompact_subsets_of_isCompact (isCompact_closedBall (0 : E) R)
  obtain ⟨L, _, φ, hφ_mono, hφ_tend⟩ := hS_comp.tendsto_subseq hR
  have hL_conv : Convex ℝ (L : Set E) := by
    refine convex_of_tendsto_hausdorffDist (fun n => K (φ n)) L (fun n => hconv (φ n)) ?_
    rw [Metric.tendsto_atTop] at hφ_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hφ_tend ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [TopologicalSpace.NonemptyCompacts.dist_eq] at h
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using h
  refine ⟨L, hL_conv, φ, hφ_mono, ?_⟩
  rw [Metric.tendsto_atTop] at hφ_tend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hφ_tend ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at h
  simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using h

/-- **Blaschke Selection Theorem** (set-valued version): any uniformly bounded sequence of
nonempty compact convex subsets `K_n ⊆ E` of a finite-dimensional real normed space `E` has a
subsequence converging in Hausdorff distance to a nonempty compact convex set `L ⊆ E`. -/
theorem blaschke_selection_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ℕ → Set E)
    (hne : ∀ n, (K n).Nonempty) (hcomp : ∀ n, IsCompact (K n))
    (hconv : ∀ n, Convex ℝ (K n))
    (hbdd : ∃ R : ℝ, ∀ n, K n ⊆ closedBall (0 : E) R) :
    ∃ L : Set E, L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => hausdorffDist (K (φ n)) L) atTop (nhds 0) := by
  let Kc : ℕ → NonemptyCompacts E := fun n => ⟨⟨K n, hcomp n⟩, hne n⟩
  obtain ⟨L, hL_conv, φ, hφ_mono, hφ_tend⟩ := blaschke_selection Kc hconv hbdd
  exact ⟨L, L.nonempty, L.isCompact, hL_conv, φ, hφ_mono, hφ_tend⟩

/-- **Blaschke Selection Theorem** in `EuclideanSpace ℝ (Fin d)`. -/
theorem blaschke_selection_euclidean (d : ℕ) (K : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ n, (K n).Nonempty) (hcomp : ∀ n, IsCompact (K n))
    (hconv : ∀ n, Convex ℝ (K n))
    (hbdd : ∃ R : ℝ, ∀ n, K n ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∃ L : Set (EuclideanSpace ℝ (Fin d)), L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => hausdorffDist (K (φ n)) L) atTop (nhds 0) :=
  blaschke_selection_set K hne hcomp hconv hbdd

end BlaschkeSelection
