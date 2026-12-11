module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

/-!
# Kirchberger's theorem

This file proves **Kirchberger's theorem** (`Q31838822` in the Xerj Math observatory):
two finite sets `P` and `Q` in `ℝ^d` can be strictly separated by a hyperplane if and only if for
every `P' ⊆ P` and `Q' ⊆ Q` with `P'.card + Q'.card ≤ d + 2`, `P'` and `Q'` can be strictly
separated by a hyperplane.

* `Kirchberger.disjoint_convexHull_iff_forall_card_le`: convex-hull disjointness form in an
  arbitrary finite-dimensional real vector space `E`.
* `Kirchberger.exists_strict_sep_iff_forall_card_le`: strict hyperplane separation form in an
  arbitrary finite-dimensional real normed space `E` using continuous linear functionals
  `f : E →L[ℝ] ℝ`.
* `Kirchberger.kirchberger`: the classical Euclidean form in `EuclideanSpace ℝ (Fin d)` using
  inner products `inner ℝ w x < c < inner ℝ w y`.
-/

namespace Kirchberger

section Private

private lemma strict_sep_iff_disjoint_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (P Q : Finset E) :
    (∃ (f : E →L[ℝ] ℝ) (c : ℝ), (∀ x ∈ P, f x < c) ∧ (∀ y ∈ Q, c < f y)) ↔
      Disjoint (convexHull ℝ (P : Set E)) (convexHull ℝ (Q : Set E)) := by
  constructor
  · rintro ⟨f, c, hP, hQ⟩
    have hconvP : Convex ℝ {x : E | f x < c} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have h1 : a * f x < a * c := mul_lt_mul_of_pos_left hx ha'
        have h2 : b * f y ≤ b * c := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
        have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith
    have hconvQ : Convex ℝ {y : E | c < f y} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have h1 : a * c < a * f x := mul_lt_mul_of_pos_left hx ha'
        have h2 : b * c ≤ b * f y := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
        have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith
    have hsubP : convexHull ℝ (P : Set E) ⊆ {x : E | f x < c} :=
      convexHull_min (fun x hx => hP x hx) hconvP
    have hsubQ : convexHull ℝ (Q : Set E) ⊆ {y : E | c < f y} :=
      convexHull_min (fun y hy => hQ y hy) hconvQ
    rw [Set.disjoint_left]
    intro z hzP hzQ
    have h1 : f z < c := hsubP hzP
    have h2 : c < f z := hsubQ hzQ
    linarith
  · intro hdisj
    have hcompP : IsCompact (convexHull ℝ (P : Set E)) := P.finite_toSet.isCompact_convexHull ℝ
    have hclosedQ : IsClosed (convexHull ℝ (Q : Set E)) :=
      (Q.finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, v, hP, huv, hQ⟩ :=
      geometric_hahn_banach_compact_closed (convex_convexHull ℝ _) hcompP
        (convex_convexHull ℝ _) hclosedQ hdisj
    refine ⟨f, (u + v) / 2, fun x hx => ?_, fun y hy => ?_⟩
    · have := hP x (subset_convexHull ℝ _ hx)
      linarith
    · have := hQ y (subset_convexHull ℝ _ hy)
      linarith

private lemma strict_sep_inner_iff_continuousLinearMap {d : ℕ}
    (P Q : Finset (EuclideanSpace ℝ (Fin d))) :
    (∃ (w : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        (∀ x ∈ P, inner ℝ w x < c) ∧ (∀ y ∈ Q, c < inner ℝ w y)) ↔
      (∃ (f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ),
        (∀ x ∈ P, f x < c) ∧ (∀ y ∈ Q, c < f y)) := by
  constructor
  · rintro ⟨w, c, hP, hQ⟩
    exact ⟨InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w, c,
      fun x hx => by simpa using hP x hx, fun y hy => by simpa using hQ y hy⟩
  · rintro ⟨f, c, hP, hQ⟩
    let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    refine ⟨w, c, fun x hx => ?_, fun y hy => ?_⟩
    · have hfx : inner ℝ w x = f x := by
        change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w) x = f x
        simp [w]
      rw [hfx]
      exact hP x hx
    · have hfy : inner ℝ w y = f y := by
        change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w) y = f y
        simp [w]
      rw [hfy]
      exact hQ y hy

private lemma mem_convexHull_image_affine {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (φ : E →ᵃ[ℝ] F) {s : Set E} {z : E}
    (hz : z ∈ convexHull ℝ s) : φ z ∈ convexHull ℝ (φ '' s) := by
  rw [← AffineMap.image_convexHull]
  exact Set.mem_image_of_mem φ hz

end Private

public section

/-- **Kirchberger's theorem** (convex-hull form): in a finite-dimensional real vector space `E`,
the convex hulls of two finite sets `P` and `Q` are disjoint if and only if for every `P' ⊆ P`
and `Q' ⊆ Q` with `P'.card + Q'.card ≤ Module.finrank ℝ E + 2`, the convex hulls of `P'` and
`Q'` are disjoint. -/
theorem disjoint_convexHull_iff_forall_card_le
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (P Q : Finset E) :
    Disjoint (convexHull ℝ (P : Set E)) (convexHull ℝ (Q : Set E)) ↔
      ∀ P' ⊆ P, ∀ Q' ⊆ Q, P'.card + Q'.card ≤ Module.finrank ℝ E + 2 →
        Disjoint (convexHull ℝ (P' : Set E)) (convexHull ℝ (Q' : Set E)) := by
  classical
  constructor
  · intro hdisj P' hP' Q' hQ' _
    exact hdisj.mono (convexHull_mono (Finset.coe_subset.mpr hP'))
      (convexHull_mono (Finset.coe_subset.mpr hQ'))
  · intro hall
    by_contra hndisj
    rw [Set.not_disjoint_iff] at hndisj
    obtain ⟨z, hzP, hzQ⟩ := hndisj
    let φ₁ : E →ᵃ[ℝ] E × ℝ :=
      { toFun := fun x => (x, (1 : ℝ))
        linear := LinearMap.inl ℝ E ℝ
        map_vadd' := fun p v => by ext <;> simp }
    let φ₂ : E →ᵃ[ℝ] E × ℝ :=
      { toFun := fun y => (-y, (-1 : ℝ))
        linear := -(LinearMap.inl ℝ E ℝ)
        map_vadd' := fun p v => by ext <;> simp [add_comm] }
    let S : Set (E × ℝ) := (φ₁ '' (P : Set E)) ∪ (φ₂ '' (Q : Set E))
    have h1 : (z, (1 : ℝ)) ∈ convexHull ℝ S :=
      convexHull_mono Set.subset_union_left (mem_convexHull_image_affine φ₁ hzP)
    have h2 : (-z, (-1 : ℝ)) ∈ convexHull ℝ S :=
      convexHull_mono Set.subset_union_right (mem_convexHull_image_affine φ₂ hzQ)
    have h0 : ((0 : E), (0 : ℝ)) ∈ convexHull ℝ S := by
      have hmid := (convex_convexHull ℝ S) h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert hmid using 1
      ext
      · simp [smul_neg]
      · norm_num
    obtain ⟨ι, _, u, w, huS, haff, hw_pos, hw_sum, hw_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull h0
    have hcard_le : Fintype.card ι ≤ Module.finrank ℝ E + 2 := by
      have h1 := haff.card_le_finrank_succ
      have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range u))
      rw [Module.finrank_prod, Module.finrank_self] at h2
      omega
    let ι₁ : Finset ι := Finset.univ.filter (fun i => (u i).2 = 1)
    let ι₂ : Finset ι := Finset.univ.filter (fun i => (u i).2 = -1)
    have hu_dich : ∀ i : ι, ((u i).2 = 1 ∧ (u i).1 ∈ P) ∨ ((u i).2 = -1 ∧ -(u i).1 ∈ Q) := by
      intro i
      have hi : u i ∈ S := huS ⟨i, rfl⟩
      rcases hi with ⟨x, hx, hux⟩ | ⟨y, hy, huy⟩
      · left
        rw [← hux]
        exact ⟨rfl, hx⟩
      · right
        rw [← huy]
        exact ⟨rfl, by simpa [φ₂] using hy⟩
    have hdisj_ι : Disjoint ι₁ ι₂ := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [ι₁, ι₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      linarith
    have hunion_ι : ι₁ ∪ ι₂ = Finset.univ := by
      ext i
      simp only [ι₁, ι₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hu_dich i with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have hsum_w_eq : ∑ i ∈ ι₁, w i = ∑ i ∈ ι₂, w i := by
      have h2nd := congrArg Prod.snd hw_eq
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h2nd
      rw [← hunion_ι, Finset.sum_union hdisj_ι] at h2nd
      have hs1 : ∑ i ∈ ι₁, w i * (u i).2 = ∑ i ∈ ι₁, w i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [ι₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hi, mul_one]
      have hs2 : ∑ i ∈ ι₂, w i * (u i).2 = -(∑ i ∈ ι₂, w i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [ι₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hi, mul_neg_one]
      rw [hs1, hs2] at h2nd
      linarith
    have hsum_split : ∑ i ∈ ι₁, w i + ∑ i ∈ ι₂, w i = 1 := by
      rw [← Finset.sum_union hdisj_ι, hunion_ι]
      exact hw_sum
    have hw1 : ∑ i ∈ ι₁, w i = 1 / 2 := by linarith
    have hw2 : ∑ i ∈ ι₂, w i = 1 / 2 := by linarith
    let P' : Finset E := ι₁.image (fun i => (u i).1)
    let Q' : Finset E := ι₂.image (fun i => -(u i).1)
    have hP'_sub : P' ⊆ P := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      simp only [ι₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hu_dich i with ⟨_, h⟩ | ⟨hneg, _⟩
      · exact h
      · linarith
    have hQ'_sub : Q' ⊆ Q := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      simp only [ι₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hu_dich i with ⟨hpos, _⟩ | ⟨_, h⟩
      · linarith
      · exact h
    have hcard_P'Q' : P'.card + Q'.card ≤ Module.finrank ℝ E + 2 := by
      have hc1 : P'.card ≤ ι₁.card := Finset.card_image_le
      have hc2 : Q'.card ≤ ι₂.card := Finset.card_image_le
      have hc3 : ι₁.card + ι₂.card = Fintype.card ι := by
        rw [← Finset.card_union_of_disjoint hdisj_ι, hunion_ι, Finset.card_univ]
      omega
    let z' : E := ∑ i ∈ ι₁, (2 * w i) • (u i).1
    have hz'P' : z' ∈ convexHull ℝ (P' : Set E) := by
      have hsum1 : ∑ i ∈ ι₁, 2 * w i = 1 := by rw [← Finset.mul_sum, hw1]; norm_num
      have hmem := Finset.centerMass_mem_convexHull (s := (P' : Set E)) (t := ι₁)
        (w := fun i => 2 * w i) (z := fun i => (u i).1)
        (fun i _ => by linarith [hw_pos i]) (by linarith [hsum1])
        (fun i hi => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
      rw [ι₁.centerMass_eq_of_sum_1 (fun i => (u i).1) hsum1] at hmem
      exact hmem
    have hz'Q' : z' ∈ convexHull ℝ (Q' : Set E) := by
      have h1st := congrArg Prod.fst hw_eq
      simp only [Prod.fst_sum, Prod.smul_fst] at h1st
      rw [← hunion_ι, Finset.sum_union hdisj_ι] at h1st
      have hz'_eq : z' = ∑ i ∈ ι₂, (2 * w i) • (-(u i).1) := by
        have h1 : ∑ i ∈ ι₁, w i • (u i).1 = -(∑ i ∈ ι₂, w i • (u i).1) :=
          eq_neg_of_add_eq_zero_left h1st
        calc
          z' = (2 : ℝ) • ∑ i ∈ ι₁, w i • (u i).1 := by
            dsimp [z']
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
          _ = (2 : ℝ) • (-(∑ i ∈ ι₂, w i • (u i).1)) := by rw [h1]
          _ = ∑ i ∈ ι₂, (2 * w i) • (-(u i).1) := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by rw [mul_smul, smul_neg, smul_neg]
      rw [hz'_eq]
      have hsum2 : ∑ i ∈ ι₂, 2 * w i = 1 := by rw [← Finset.mul_sum, hw2]; norm_num
      have hmem := Finset.centerMass_mem_convexHull (s := (Q' : Set E)) (t := ι₂)
        (w := fun i => 2 * w i) (z := fun i => -(u i).1)
        (fun i _ => by linarith [hw_pos i]) (by linarith [hsum2])
        (fun i hi => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
      rw [ι₂.centerMass_eq_of_sum_1 (fun i => -(u i).1) hsum2] at hmem
      exact hmem
    exact Set.disjoint_left.mp (hall P' hP'_sub Q' hQ'_sub hcard_P'Q') hz'P' hz'Q'

/-- **Kirchberger's theorem** (normed space / continuous linear functional form): two finite sets
`P` and `Q` in a finite-dimensional real normed space `E` can be strictly separated by a continuous
linear functional if and only if every pair of subsets `P' ⊆ P`, `Q' ⊆ Q` with
`P'.card + Q'.card ≤ Module.finrank ℝ E + 2` can be strictly separated. -/
theorem exists_strict_sep_iff_forall_card_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (P Q : Finset E) :
    (∃ (f : E →L[ℝ] ℝ) (c : ℝ), (∀ x ∈ P, f x < c) ∧ (∀ y ∈ Q, c < f y)) ↔
      ∀ P' ⊆ P, ∀ Q' ⊆ Q, P'.card + Q'.card ≤ Module.finrank ℝ E + 2 →
        ∃ (f : E →L[ℝ] ℝ) (c : ℝ), (∀ x ∈ P', f x < c) ∧ (∀ y ∈ Q', c < f y) := by
  simp_rw [strict_sep_iff_disjoint_convexHull]
  exact disjoint_convexHull_iff_forall_card_le P Q

/-- **Kirchberger's theorem** (Euclidean space form): two finite sets `P` and `Q` in
`EuclideanSpace ℝ (Fin d)` can be strictly separated by a hyperplane
`{x | inner ℝ w x = c}` if and only if every pair of subsets `P' ⊆ P`, `Q' ⊆ Q` with
`P'.card + Q'.card ≤ d + 2` can be strictly separated by a hyperplane. -/
theorem kirchberger {d : ℕ} (P Q : Finset (EuclideanSpace ℝ (Fin d))) :
    (∃ (w : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        (∀ x ∈ P, inner ℝ w x < c) ∧ (∀ y ∈ Q, c < inner ℝ w y)) ↔
      ∀ P' ⊆ P, ∀ Q' ⊆ Q, P'.card + Q'.card ≤ d + 2 →
        ∃ (w : EuclideanSpace ℝ (Fin d)) (c : ℝ),
          (∀ x ∈ P', inner ℝ w x < c) ∧ (∀ y ∈ Q', c < inner ℝ w y) := by
  simp_rw [strict_sep_inner_iff_continuousLinearMap]
  simpa [finrank_euclideanSpace_fin] using exists_strict_sep_iff_forall_card_le P Q

end

end Kirchberger
