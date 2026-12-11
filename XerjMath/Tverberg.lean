module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Tverberg's theorem

This file proves Tverberg's theorem (`Q7857350` in the Xerj Math observatory / Mathlib 1000+ list)
via Sarkaria's tensor-product reduction to Bárány's colorful Carathéodory theorem:

* `Convex.colorful_caratheodory`: Bárány's colorful Carathéodory theorem in `EuclideanSpace ℝ ι`.
* `Convex.tverberg`: for any `d, r : ℕ` with `1 ≤ r` and any `(r - 1) * (d + 1) + 1` points
  in `Fin d → ℝ`, there exists a partition into `r` parts whose convex hulls have a common point.
* `Convex.tverberg_finset`: equivalent statement returning pairwise disjoint `Finset` parts
  covering `Fin ((r - 1) * (d + 1) + 1)`.
-/

open Finset

namespace Tverberg

section ColorfulCaratheodory

private def simplex (k : ℕ) : Set (Fin k → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private lemma isCompact_simplex (k : ℕ) : IsCompact (simplex k) := by
  have hsub : simplex k ⊆ Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
    intro w ⟨hw0, hw1⟩ i _
    refine ⟨hw0 i, ?_⟩
    calc
      w i ≤ ∑ j : Fin k, w j :=
        Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      _ = 1 := hw1
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed (simplex k) := by
    have h1 : IsClosed {w : Fin k → ℝ | ∀ i, 0 ≤ w i} := by
      rw [show {w : Fin k → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin k, {w | 0 ≤ w i} by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : Fin k → ℝ | ∑ i : Fin k, w i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

private lemma simplex_nonempty {k : ℕ} (hk : 0 < k) : (simplex k).Nonempty := by
  refine ⟨Pi.single ⟨0, hk⟩ 1, fun i => ?_, by simp⟩
  by_cases h : i = ⟨0, hk⟩
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- If `p₀ ≠ 0` is a convex combination of `m + 1` vectors `v : Fin (m + 1) → E` in an
`m`-dimensional Euclidean space `E`, and every `v i` with positive weight satisfies
`inner ℝ p₀ (v i) = ‖p₀‖ ^ 2`, then one vertex can be dropped while still representing `p₀` as a
convex combination. -/
private lemma exists_zero_weight_of_hyperplane {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Fin (Fintype.card ι + 1) → EuclideanSpace ℝ ι}
    {w : Fin (Fintype.card ι + 1) → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {p₀ : EuclideanSpace ℝ ι} (hp₀_eq : ∑ i, w i • v i = p₀) (hp₀_ne : p₀ ≠ 0)
    (hhyper : ∀ i, w i ≠ 0 → inner ℝ p₀ (v i) = inner ℝ p₀ p₀) :
    ∃ (i₀ : Fin (Fintype.card ι + 1)) (w' : Fin (Fintype.card ι + 1) → ℝ),
      (∀ i, 0 ≤ w' i) ∧ ∑ i, w' i = 1 ∧ w' i₀ = 0 ∧ ∑ i, w' i • v i = p₀ := by
  classical
  let m := Fintype.card ι
  by_cases hzero : ∃ i₀, w i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    exact ⟨i₀, w, hw0, hw1, hi₀, hp₀_eq⟩
  · push Not at hzero
    have hw_pos : ∀ i, 0 < w i := fun i => lt_of_le_of_ne (hw0 i) (Ne.symm (hzero i))
    have hall_hyper : ∀ i, inner ℝ p₀ (v i) = inner ℝ p₀ p₀ := fun i => hhyper i (hzero i)
    -- Construct a nonzero affine dependence c : Fin (m + 1) → ℝ with ∑ c i = 0 and ∑ c i • v i = 0
    let φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
      Fintype.linearCombination ℝ (fun _ : Fin (m + 1) => (1 : ℝ))
    let S₀ : Submodule ℝ (Fin (m + 1) → ℝ) := LinearMap.ker φ
    let ψ : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ := (innerSL ℝ p₀).toLinearMap
    let H₀ : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.ker ψ
    have hS₀_dim : Module.finrank ℝ S₀ = m := by
      have hsurj : Function.Surjective φ := by
        intro r
        refine ⟨Pi.single 0 r, ?_⟩
        simp [φ, Fintype.linearCombination_apply]
      have hrank := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_fin_fun] at hrank
      change 1 + Module.finrank ℝ S₀ = m + 1 at hrank
      omega
    have hH₀_dim : Module.finrank ℝ H₀ < m := by
      have hsurj : Function.Surjective ψ := by
        intro r
        have hpos : inner ℝ p₀ p₀ ≠ 0 := inner_self_ne_zero.mpr hp₀_ne
        refine ⟨(r / inner ℝ p₀ p₀) • p₀, ?_⟩
        change inner ℝ p₀ ((r / inner ℝ p₀ p₀) • p₀) = r
        rw [inner_smul_right, div_mul_cancel₀ _ hpos]
      have hrank := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        finrank_euclideanSpace] at hrank
      change 1 + Module.finrank ℝ H₀ = m at hrank
      omega
    let L : S₀ →ₗ[ℝ] H₀ :=
      { toFun := fun c =>
          ⟨∑ i, c.1 i • v i, by
            change inner ℝ p₀ (∑ i, c.1 i • v i) = 0
            rw [inner_sum]
            have hsum_c : ∑ i, c.1 i = 0 := by
              have hc : φ c.1 = 0 := LinearMap.mem_ker.mp c.2
              simp only [φ, Fintype.linearCombination_apply, smul_eq_mul, mul_one] at hc
              exact hc
            calc
              ∑ i, inner ℝ p₀ (c.1 i • v i)
                = ∑ i, c.1 i * inner ℝ p₀ (v i) := by
                    refine Finset.sum_congr rfl fun i _ => inner_smul_right _ _ _
              _ = ∑ i, c.1 i * inner ℝ p₀ p₀ := by
                    refine Finset.sum_congr rfl fun i _ => by rw [hall_hyper i]
              _ = (∑ i, c.1 i) * inner ℝ p₀ p₀ := (Finset.sum_mul _ _ _).symm
              _ = 0 := by rw [hsum_c, zero_mul]⟩
        map_add' := fun a b => by
          ext k
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          ext k
          simp [mul_smul, Finset.smul_sum] }
    have hnot_inj : ¬ Function.Injective L := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨⟨c, hcS⟩, hLc, hc_ne⟩ := hnot_inj
    have hc_ne' : c ≠ 0 := fun h => hc_ne (Subtype.ext h)
    have hsum_c : ∑ i, c i = 0 := by
      have hc : φ c = 0 := LinearMap.mem_ker.mp hcS
      simpa [φ, Fintype.linearCombination_apply] using hc
    have hsum_cv : ∑ i, c i • v i = 0 := congrArg Subtype.val hLc
    -- There must exist some i with 0 < c i
    have hpos_ex : (Finset.univ.filter (fun i => 0 < c i)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle0 : ∀ i, c i ≤ 0 := by
        intro i
        by_contra hgt
        push Not at hgt
        have : i ∈ Finset.univ.filter (fun i => 0 < c i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
        rw [hemp] at this
        exact Finset.notMem_empty i this
      have hall0 : ∀ i, c i = 0 := fun i => by
        have hsum_neg : ∑ j : Fin (m + 1), (-c j) = 0 := by
          rw [Finset.sum_neg_distrib, hsum_c, neg_zero]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => neg_nonneg.mpr (hle0 j)).mp
          hsum_neg i (Finset.mem_univ i)
        linarith
      exact hc_ne' (funext hall0)
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
      Finset.exists_min_image _ (fun i => w i / c i) hpos_ex
    have hci₀ : 0 < c i₀ := (Finset.mem_filter.mp hi₀_mem).2
    let t : ℝ := w i₀ / c i₀
    have ht_pos : 0 < t := div_pos (hw_pos i₀) hci₀
    let w' : Fin (m + 1) → ℝ := fun i => w i - t * c i
    refine ⟨i₀, w', ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hci : 0 < c i
      · have hle : t ≤ w i / c i := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
        have hmul : t * c i ≤ w i := (le_div_iff₀ hci).mp hle
        dsimp [w']
        linarith
      · push Not at hci
        have hmul : t * c i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hci
        dsimp [w']
        linarith [hw0 i]
    · dsimp [w']
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hsum_c, mul_zero, sub_zero]
    · dsimp [w', t]
      rw [div_mul_cancel₀ _ (ne_of_gt hci₀), sub_self]
    · dsimp [w']
      simp_rw [sub_smul, mul_smul]
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hp₀_eq, hsum_cv, smul_zero, sub_zero]

end ColorfulCaratheodory

end Tverberg

public section

namespace Convex

/-- **Bárány's colorful Carathéodory theorem**: given `m + 1` finite subsets `C i` of an
`m`-dimensional Euclidean space `EuclideanSpace ℝ ι` (`m = Fintype.card ι`) such that `0` lies in
the convex hull of each `C i`, there exists a colorful selection `f i ∈ C i` whose convex hull
contains `0`. -/
theorem colorful_caratheodory {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Fin (Fintype.card ι + 1) → Finset (EuclideanSpace ℝ ι))
    (h0 : ∀ i, (0 : EuclideanSpace ℝ ι) ∈ convexHull ℝ (C i : Set (EuclideanSpace ℝ ι))) :
    ∃ (f : Fin (Fintype.card ι + 1) → EuclideanSpace ℝ ι)
      (w : Fin (Fintype.card ι + 1) → ℝ),
      (∀ i, f i ∈ C i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • f i = 0 := by
  classical
  let m := Fintype.card ι
  -- Each C i is nonempty since 0 ∈ convexHull ℝ (C i)
  have hne : ∀ i, (C i).Nonempty := by
    intro i
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := h0 i
    rw [hemp, Finset.coe_empty, convexHull_empty] at this
    exact this
  -- Type of colorful selections (finite and nonempty)
  let Sel := {f : Fin (m + 1) → EuclideanSpace ℝ ι // ∀ i, f i ∈ C i}
  have : Fintype Sel := by
    let e : Sel ≃ ∀ i : Fin (m + 1), {x : EuclideanSpace ℝ ι // x ∈ C i} :=
      { toFun := fun f i => ⟨f.1 i, f.2 i⟩
        invFun := fun g => ⟨fun i => (g i).1, fun i => (g i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  have hSel_ne : Nonempty Sel := ⟨⟨fun i => (hne i).choose, fun i => (hne i).choose_spec⟩⟩
  -- For each selection f, minimize ‖∑ i, w i • f i‖ ^ 2 over the compact simplex
  have hmin_w : ∀ f : Sel, ∃ w ∈ Tverberg.simplex (m + 1),
      ∀ w' ∈ Tverberg.simplex (m + 1),
        ‖∑ i, w i • f.1 i‖ ^ 2 ≤ ‖∑ i, w' i • f.1 i‖ ^ 2 := by
    intro f
    let g : Fin (m + 1) → EuclideanSpace ℝ ι := f.1
    have hcont : Continuous (fun w : Fin (m + 1) → ℝ => ‖∑ i, w i • g i‖ ^ 2) := by
      fun_prop
    obtain ⟨w, hw, hmin⟩ :=
      (Tverberg.isCompact_simplex (m + 1)).exists_isMinOn
        (Tverberg.simplex_nonempty (Nat.succ_pos m)) hcont.continuousOn
    exact ⟨w, hw, fun w' hw' => hmin hw'⟩
  -- Pick the selection f₀ minimizing this minimum norm squared
  let bestW : Sel → (Fin (m + 1) → ℝ) := fun f => (hmin_w f).choose
  have hbestW_mem : ∀ f : Sel, bestW f ∈ Tverberg.simplex (m + 1) :=
    fun f => (hmin_w f).choose_spec.1
  have hbestW_min : ∀ (f : Sel) (w' : Fin (m + 1) → ℝ), w' ∈ Tverberg.simplex (m + 1) →
      ‖∑ i, bestW f i • f.1 i‖ ^ 2 ≤ ‖∑ i, w' i • f.1 i‖ ^ 2 :=
    fun f => (hmin_w f).choose_spec.2
  obtain ⟨f₀, _, hf₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset Sel)
      (fun f => ‖∑ i, bestW f i • f.1 i‖ ^ 2) Finset.univ_nonempty
  let w₀ := bestW f₀
  let p₀ : EuclideanSpace ℝ ι := ∑ i, w₀ i • f₀.1 i
  have hw₀_mem : w₀ ∈ Tverberg.simplex (m + 1) := hbestW_mem f₀
  -- Show p₀ = 0 by contradiction
  have hp₀_zero : p₀ = 0 := by
    by_contra hp₀_ne
    -- Every vertex f₀.1 i satisfies inner ℝ p₀ (f₀.1 i) ≥ inner ℝ p₀ p₀
    have hinner_ge : ∀ i : Fin (m + 1), inner ℝ p₀ p₀ ≤ inner ℝ p₀ (f₀.1 i) := by
      intro i
      by_contra hlt
      push Not at hlt
      let d : EuclideanSpace ℝ ι := f₀.1 i - p₀
      have hdp : inner ℝ p₀ d < 0 := by
        rw [inner_sub_right]
        linarith
      let t : ℝ := min 1 ((-inner ℝ p₀ d) / (‖d‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le_div : t ≤ (-inner ℝ p₀ d) / (‖d‖ ^ 2 + 1) := min_le_right _ _
      let w' : Fin (m + 1) → ℝ := fun j => (1 - t) * w₀ j + if j = i then t else 0
      have hw'_mem : w' ∈ Tverberg.simplex (m + 1) := by
        refine ⟨fun j => ?_, ?_⟩
        · have h1 : 0 ≤ (1 - t) * w₀ j := mul_nonneg (by linarith) (hw₀_mem.1 j)
          dsimp [w']
          split_ifs <;> linarith
        · simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hw₀_mem.2, mul_one,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
      have hcomb : ∑ j, w' j • f₀.1 j = p₀ + t • d := by
        have h1 : ∑ j, w' j • f₀.1 j = (1 - t) • p₀ + t • f₀.1 i := by
          simp only [w', add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, p₀]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [h1]
        dsimp [d]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hlt_norm : ‖p₀ + t • d‖ ^ 2 < ‖p₀‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), mul_pow,
          real_inner_smul_right]
        have hmul : t * (‖d‖ ^ 2 + 1) ≤ -inner ℝ p₀ d :=
          (le_div_iff₀ (by positivity : 0 < ‖d‖ ^ 2 + 1)).mp ht_le_div
        have hsq : t ^ 2 * ‖d‖ ^ 2 < -2 * t * inner ℝ p₀ d := by
          nlinarith
        linarith
      have hle_norm := hbestW_min f₀ w' hw'_mem
      rw [hcomb] at hle_norm
      linarith
    -- Every vertex with w₀ i ≠ 0 satisfies inner ℝ p₀ (f₀.1 i) = inner ℝ p₀ p₀
    have hhyper : ∀ i, w₀ i ≠ 0 → inner ℝ p₀ (f₀.1 i) = inner ℝ p₀ p₀ := by
      intro i hi
      apply le_antisymm _ (hinner_ge i)
      by_contra hgt
      push Not at hgt
      have hsum_gt : inner ℝ p₀ p₀ < ∑ j, w₀ j * inner ℝ p₀ (f₀.1 j) := by
        calc
          inner ℝ p₀ p₀ = ∑ j, w₀ j * inner ℝ p₀ p₀ := by
              rw [← Finset.sum_mul, hw₀_mem.2, one_mul]
          _ < ∑ j, w₀ j * inner ℝ p₀ (f₀.1 j) := by
              refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hinner_ge j) (hw₀_mem.1 j)) ?_
              refine ⟨i, Finset.mem_univ i, ?_⟩
              exact mul_lt_mul_of_pos_left hgt (lt_of_le_of_ne (hw₀_mem.1 i) (Ne.symm hi))
      have hsum_eq : ∑ j, w₀ j * inner ℝ p₀ (f₀.1 j) = inner ℝ p₀ p₀ := by
        calc
          ∑ j, w₀ j * inner ℝ p₀ (f₀.1 j) = ∑ j, inner ℝ p₀ (w₀ j • f₀.1 j) := by
              refine Finset.sum_congr rfl fun j _ => (inner_smul_right _ _ _).symm
          _ = inner ℝ p₀ p₀ := by rw [← inner_sum]
      linarith
    -- Drop one vertex i₀
    obtain ⟨i₀, w₁, hw₁0, hw₁1, hw₁i₀, hw₁p₀⟩ :=
      Tverberg.exists_zero_weight_of_hyperplane hw₀_mem.1 hw₀_mem.2 rfl hp₀_ne hhyper
    -- Pick q₀ ∈ C i₀ with inner ℝ p₀ q₀ ≤ 0 (since 0 ∈ convexHull ℝ (C i₀))
    have hq₀_ex : ∃ q₀ ∈ C i₀, inner ℝ p₀ q₀ ≤ 0 := by
      by_contra hall_pos
      push Not at hall_pos
      have hsub : (C i₀ : Set (EuclideanSpace ℝ ι)) ⊆ {q | 0 < inner ℝ p₀ q} := by
        intro q hq
        exact hall_pos q hq
      have hconv : Convex ℝ {q : EuclideanSpace ℝ ι | 0 < inner ℝ p₀ q} := by
        intro x hx y hy a b ha hb hab
        change 0 < inner ℝ p₀ (a • x + b • y)
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have hx' : 0 < inner ℝ p₀ x := hx
        have hy' : 0 < inner ℝ p₀ y := hy
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy'
        · nlinarith
      have h0_mem := convexHull_min hsub hconv (h0 i₀)
      simp at h0_mem
    obtain ⟨q₀, hq₀_mem, hq₀_inner⟩ := hq₀_ex
    -- Replace f₀.1 i₀ with q₀
    let f₁ : Sel :=
      ⟨Function.update f₀.1 i₀ q₀, fun j => by
        by_cases hji : j = i₀
        · subst hji; simpa using hq₀_mem
        · rw [Function.update_of_ne hji]; exact f₀.2 j⟩
    -- Note ∑ j, w₁ j • f₁.1 j = p₀ since w₁ i₀ = 0
    have hw₁_f₁ : ∑ j, w₁ j • f₁.1 j = p₀ := by
      change ∑ j, w₁ j • f₁.1 j = ∑ i, w₀ i • f₀.1 i
      rw [← hw₁p₀]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i₀
      · subst hji; simp [hw₁i₀]
      · simp [f₁, Function.update_of_ne hji]
    -- Move slightly from p₀ toward q₀ = f₁.1 i₀
    let d : EuclideanSpace ℝ ι := q₀ - p₀
    have hdp : inner ℝ p₀ d < 0 := by
      rw [inner_sub_right]
      have hpos : 0 < inner ℝ p₀ p₀ := real_inner_self_pos.mpr hp₀_ne
      linarith
    let t : ℝ := min 1 ((-inner ℝ p₀ d) / (‖d‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ (-inner ℝ p₀ d) / (‖d‖ ^ 2 + 1) := min_le_right _ _
    let w₂ : Fin (m + 1) → ℝ := fun j => (1 - t) * w₁ j + if j = i₀ then t else 0
    have hw₂_mem : w₂ ∈ Tverberg.simplex (m + 1) := by
      refine ⟨fun j => ?_, ?_⟩
      · have h1 : 0 ≤ (1 - t) * w₁ j := mul_nonneg (by linarith) (hw₁0 j)
        dsimp [w₂]
        split_ifs <;> linarith
      · simp only [w₂, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [hw₁1]
        ring
    have hcomb : ∑ j, w₂ j • f₁.1 j = p₀ + t • d := by
      have h1 : ∑ j, w₂ j • f₁.1 j = (1 - t) • p₀ + t • q₀ := by
        simp only [w₂, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [hw₁_f₁]
        congr 1
        rw [Finset.sum_eq_single i₀]
        · simp [f₁]
        · intro j _ hji; simp [hji]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [h1]
      dsimp [d]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hlt_norm : ‖p₀ + t • d‖ ^ 2 < ‖p₀‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), mul_pow,
        real_inner_smul_right]
      have hmul : t * (‖d‖ ^ 2 + 1) ≤ -inner ℝ p₀ d :=
        (le_div_iff₀ (by positivity : 0 < ‖d‖ ^ 2 + 1)).mp ht_le_div
      have hsq : t ^ 2 * ‖d‖ ^ 2 < -2 * t * inner ℝ p₀ d := by
        nlinarith
      linarith
    have hmin_f₁ : ‖∑ i, bestW f₁ i • f₁.1 i‖ ^ 2 ≤ ‖p₀ + t • d‖ ^ 2 := by
      rw [← hcomb]
      exact hbestW_min f₁ w₂ hw₂_mem
    have hmin_f₀ : ‖p₀‖ ^ 2 ≤ ‖∑ i, bestW f₁ i • f₁.1 i‖ ^ 2 :=
      hf₀_min f₁ (Finset.mem_univ f₁)
    linarith
  exact ⟨f₀.1, w₀, f₀.2, hw₀_mem.1, hw₀_mem.2, hp₀_zero⟩

/-- **Tverberg's theorem** (coloring form): for any `d r : ℕ` with `1 ≤ r` and any family of
`(r - 1) * (d + 1) + 1` points in `Fin d → ℝ`, there exists a coloring `c : Fin N → Fin r` and a
point `z : Fin d → ℝ` lying in the convex hull of every color class `{x i | c i = j}`. -/
theorem tverberg (d r : ℕ) (hr : 1 ≤ r)
    (x : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) :
    ∃ (c : Fin ((r - 1) * (d + 1) + 1) → Fin r) (z : Fin d → ℝ),
      ∀ j : Fin r, z ∈ convexHull ℝ (x '' {i | c i = j}) := by
  classical
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨fun _ => 0, x 0, fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact subset_convexHull ℝ _ ⟨0, rfl, rfl⟩
  · have hr2 : 2 ≤ r := by omega
    let ι := Fin (d + 1) × Fin (r - 1)
    have hcard_ι : Fintype.card ι = (r - 1) * (d + 1) := by
      simp [ι, mul_comm]
    let eIdx : Fin ((r - 1) * (d + 1) + 1) ≃ Fin (Fintype.card ι + 1) :=
      finCongr (by omega)
    -- Lift x to y ∈ ℝ^(d+1) with last coordinate 1
    let y : Fin (Fintype.card ι + 1) → (Fin (d + 1) → ℝ) := fun i k =>
      if hk : k.1 < d then x (eIdx.symm i) ⟨k.1, hk⟩ else 1
    -- Balanced simplex vectors v : Fin r → (Fin (r - 1) → ℝ)
    let v : Fin r → (Fin (r - 1) → ℝ) := fun j l =>
      if j.1 = r - 1 then -1 else if j.1 = l.1 then 1 else 0
    have hv_sum : ∀ l : Fin (r - 1), ∑ j : Fin r, v j l = 0 := by
      intro l
      let jl : Fin r := ⟨l.1, by omega⟩
      let jlast : Fin r := ⟨r - 1, by omega⟩
      have hne : jl ≠ jlast := by
        intro h; have := congrArg Fin.val h; dsimp [jl, jlast] at this; omega
      have hsum : ∑ j : Fin r, v j l = v jl l + v jlast l := by
        rw [← Finset.sum_subset (Finset.subset_univ {jl, jlast})]
        · rw [Finset.sum_pair hne]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h1 : j.1 ≠ r - 1 := fun h => hj.2 (Fin.ext h)
          have h2 : j.1 ≠ l.1 := fun h => hj.1 (Fin.ext h)
          simp [v, h1, h2]
      rw [hsum]
      have hjl : jl.1 ≠ r - 1 := by dsimp [jl]; omega
      simp [v, jl, jlast, hjl]
    have hv_rel : ∀ (a : Fin r → ℝ), (∀ l : Fin (r - 1), ∑ j : Fin r, a j * v j l = 0) →
        ∀ j : Fin r, a j = a ⟨r - 1, by omega⟩ := by
      intro a ha j
      by_cases hj : j.1 = r - 1
      · congr 1; exact Fin.ext hj
      · let l : Fin (r - 1) := ⟨j.1, by omega⟩
        have hl := ha l
        let jlast : Fin r := ⟨r - 1, by omega⟩
        have hne : j ≠ jlast := fun h => hj (congrArg Fin.val h)
        have hsum : ∑ j' : Fin r, a j' * v j' l = a j * v j l + a jlast * v jlast l := by
          rw [← Finset.sum_subset (Finset.subset_univ {j, jlast})]
          · rw [Finset.sum_pair hne]
          · intro j' _ hj'
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj'
            have h1 : j'.1 ≠ r - 1 := fun h => hj'.2 (Fin.ext h)
            have h2 : j'.1 ≠ l.1 := fun h => hj'.1 (Fin.ext h)
            simp [v, h1, h2]
        rw [hsum] at hl
        simp only [v, l, jlast, hj, ↓reduceIte, mul_one, mul_neg] at hl
        linarith
    -- Tensor product vectors z i j ∈ EuclideanSpace ℝ ι
    let z : Fin (Fintype.card ι + 1) → Fin r → EuclideanSpace ℝ ι := fun i j =>
      WithLp.toLp 2 (fun p : ι => y i p.1 * v j p.2)
    let C : Fin (Fintype.card ι + 1) → Finset (EuclideanSpace ℝ ι) :=
      fun i => Finset.univ.image (z i)
    have h0 : ∀ i, (0 : EuclideanSpace ℝ ι) ∈ convexHull ℝ (C i : Set (EuclideanSpace ℝ ι)) := by
      intro i
      have hcomb : ∑ j : Fin r, ((r : ℝ)⁻¹) • z i j = 0 := by
        ext p
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, z]
        calc
          ∑ j : Fin r, (r : ℝ)⁻¹ * (y i p.1 * v j p.2)
            = (r : ℝ)⁻¹ * y i p.1 * ∑ j : Fin r, v j p.2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hv_sum p.2, mul_zero]
      rw [← hcomb]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hsum_w : ∑ _ : Fin r, (r : ℝ)⁻¹ = 1 := by
        simp [mul_inv_cancel₀ (ne_of_gt hr_pos)]
      have hcenter : Finset.univ.centerMass (fun _ : Fin r => (r : ℝ)⁻¹) (z i) ∈
          convexHull ℝ (C i : Set (EuclideanSpace ℝ ι)) :=
        Finset.univ.centerMass_mem_convexHull (fun _ _ => by positivity)
          (by rw [hsum_w]; exact zero_lt_one) (fun j _ => by simp [C])
      simpa [Finset.centerMass, hsum_w] using hcenter
    -- Apply Bárány's colorful Carathéodory theorem
    obtain ⟨f, w, hf_mem, hw0, hw1, hsum_wf⟩ := colorful_caratheodory C h0
    -- Extract the color choice c' : Fin (Fintype.card ι + 1) → Fin r
    have hc'_ex : ∀ i, ∃ j : Fin r, z i j = f i := fun i =>
      let ⟨j, _, hj⟩ := Finset.mem_image.mp (hf_mem i)
      ⟨j, hj⟩
    let c' : Fin (Fintype.card ι + 1) → Fin r := fun i => (hc'_ex i).choose
    have hc'_eq : ∀ i, z i (c' i) = f i := fun i => (hc'_ex i).choose_spec
    -- For every coordinate k : Fin (d + 1), the sum ∑_{c' i = j} w i * y i k is independent of j
    have hW_eq : ∀ (k : Fin (d + 1)) (j : Fin r),
        ∑ i ∈ Finset.univ.filter (fun i => c' i = j), w i * y i k =
          ∑ i ∈ Finset.univ.filter (fun i => c' i = ⟨r - 1, by omega⟩), w i * y i k := by
      intro k
      refine hv_rel (fun j => ∑ i ∈ Finset.univ.filter (fun i => c' i = j), w i * y i k) ?_
      intro l
      have hcoord := congrArg (fun p : EuclideanSpace ℝ ι => p (k, l)) hsum_wf
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
      have hgroup :
          ∑ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i => c' i = j), w i * y i k) * v j l =
            ∑ i : Fin (Fintype.card ι + 1), w i * (f i).ofLp (k, l) := by
        calc
          ∑ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i => c' i = j), w i * y i k) * v j l
            = ∑ j : Fin r, ∑ i ∈ Finset.univ.filter (fun i => c' i = j),
                w i * (y i k * v (c' i) l) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i hi => ?_
                have hij : c' i = j := (Finset.mem_filter.mp hi).2
                rw [hij]; ring
          _ = ∑ i : Fin (Fintype.card ι + 1), w i * (y i k * v (c' i) l) :=
                Finset.sum_fiberwise_of_maps_to (g := c') (fun _ _ => Finset.mem_univ _) _
          _ = ∑ i : Fin (Fintype.card ι + 1), w i * (f i).ofLp (k, l) := by
                refine Finset.sum_congr rfl fun i _ => by rw [← hc'_eq i]
      rw [hgroup, hcoord]
    -- The weight sum in each color class is equal to 1 / r > 0
    let jlast : Fin r := ⟨r - 1, by omega⟩
    let W₀ : ℝ := ∑ i ∈ Finset.univ.filter (fun i => c' i = jlast), w i
    have hweight_eq : ∀ j : Fin r,
        ∑ i ∈ Finset.univ.filter (fun i => c' i = j), w i = W₀ := by
      intro j
      have h := hW_eq ⟨d, Nat.lt_succ_self d⟩ j
      simpa [y, W₀, jlast] using h
    have hW₀_pos : 0 < W₀ := by
      have htot : (r : ℝ) * W₀ = 1 := by
        calc
          (r : ℝ) * W₀ = ∑ _ : Fin r, W₀ := by simp
          _ = ∑ j : Fin r, ∑ i ∈ Finset.univ.filter (fun i => c' i = j), w i := by
                refine Finset.sum_congr rfl fun j _ => (hweight_eq j).symm
          _ = ∑ i : Fin (Fintype.card ι + 1), w i :=
                Finset.sum_fiberwise_of_maps_to (g := c') (fun _ _ => Finset.mem_univ _) _
          _ = 1 := hw1
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      nlinarith
    -- Define the common point z₀ and coloring c
    let c : Fin ((r - 1) * (d + 1) + 1) → Fin r := fun i => c' (eIdx i)
    let z₀ : Fin d → ℝ := fun k =>
      W₀⁻¹ * ∑ i ∈ Finset.univ.filter (fun i => c' i = jlast), w i * x (eIdx.symm i) k
    refine ⟨c, z₀, fun j => ?_⟩
    let Sj : Finset (Fin ((r - 1) * (d + 1) + 1)) := Finset.univ.filter (fun i => c i = j)
    let Sj' : Finset (Fin (Fintype.card ι + 1)) := Finset.univ.filter (fun i => c' i = j)
    have hbij : ∀ (g : Fin (Fintype.card ι + 1) → ℝ),
        ∑ i ∈ Sj, g (eIdx i) = ∑ i ∈ Sj', g i := by
      intro g
      refine Finset.sum_bij (fun i _ => eIdx i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Sj, Sj', c, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro a _ b _ hab; exact eIdx.injective hab
      · intro i' hi'
        refine ⟨eIdx.symm i', ?_, eIdx.apply_symm_apply i'⟩
        simp only [Sj, Sj', c, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        simpa using hi'
      · intro _ _; rfl
    have hsum_wSj : ∑ i ∈ Sj, w (eIdx i) = W₀ := by
      rw [hbij w, hweight_eq j]
    have hcenter_eq : Sj.centerMass (fun i => w (eIdx i)) x = z₀ := by
      ext k
      simp only [Finset.centerMass, hsum_wSj, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, z₀]
      have hcoord : ∑ i ∈ Sj, w (eIdx i) * x i k =
          ∑ i ∈ Sj', w i * y i ⟨k.1, by omega⟩ := by
        rw [← hbij (fun i => w i * y i ⟨k.1, by omega⟩)]
        refine Finset.sum_congr rfl fun i _ => by simp [y, k.2]
      rw [hcoord, hW_eq ⟨k.1, by omega⟩ j]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by simp [y, k.2]
    rw [← hcenter_eq]
    refine Sj.centerMass_mem_convexHull (fun i _ => hw0 (eIdx i)) (by linarith) ?_
    intro i hi
    exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩

/-- **Tverberg's theorem** (partition form): for any `d r : ℕ` with `1 ≤ r` and any family of
`(r - 1) * (d + 1) + 1` points in `Fin d → ℝ`, there exist `r` pairwise disjoint `Finset` parts
`S : Fin r → Finset (Fin N)` whose union is `Finset.univ` and whose convex hulls have a common
point `z`. -/
theorem tverberg_finset (d r : ℕ) (hr : 1 ≤ r)
    (x : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) :
    ∃ (S : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (z : Fin d → ℝ),
      Pairwise (fun j₁ j₂ => Disjoint (S j₁) (S j₂)) ∧
      (Finset.univ.biUnion S = Finset.univ) ∧
      ∀ j : Fin r, z ∈ convexHull ℝ (x '' (S j : Set (Fin ((r - 1) * (d + 1) + 1)))) := by
  classical
  obtain ⟨c, z, hz⟩ := tverberg d r hr x
  let S : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)) :=
    fun j => Finset.univ.filter (fun i => c i = j)
  refine ⟨S, z, ?_, ?_, ?_⟩
  · intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  · ext i
    simp [S]
  · intro j
    have heq : (S j : Set (Fin ((r - 1) * (d + 1) + 1))) = {i | c i = j} := by
      ext i; simp [S]
    rw [heq]
    exact hz j

end Convex

end
