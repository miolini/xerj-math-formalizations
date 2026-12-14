/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Pasch's Theorem and Polygon Crossing Parity

This file formalizes Pasch's theorem (Pasch's axiom in affine spaces over `ℝ` and in `ℝ²`)
together with its generalization to the Jordan crossing parity theorem for closed polygons.

## Main results

* `PaschTheorem.openSegment_inter_zero_iff`: for `A, B` not on `{x | f x = 0}`, the open segment
  `openSegment ℝ A B` meets `{x | f x = 0}` if and only if `f A * f B < 0`.
* `PaschTheorem.pasch_theorem`: if `A, B, C` do not lie on the hyperplane `f = 0` and
  `openSegment ℝ A B` meets `f = 0`, then **exactly one** of `openSegment ℝ A C` and
  `openSegment ℝ B C` meets `f = 0`.
* `PaschTheorem.polygon_crossing_even`: any hyperplane `f = 0` avoiding all vertices of a
  closed `n`-gon crosses its open edges an even number of times.
* `PaschTheorem.pasch_theorem_plane` and `PaschTheorem.polygon_crossing_even_plane`:
  specializations to lines in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`).
-/

@[expose] public section

namespace PaschTheorem

noncomputable section

section AffineSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An open segment `openSegment ℝ A B` intersects the zero locus `{x | f x = 0}` of an
affine functional `f : E →ᵃ[ℝ] ℝ` (with `f A ≠ 0`, `f B ≠ 0`) if and only if
`f A * f B < 0`. -/
theorem openSegment_inter_zero_iff (f : E →ᵃ[ℝ] ℝ) {A B : E}
    (hA : f A ≠ 0) (hB : f B ≠ 0) :
    (∃ P ∈ openSegment ℝ A B, f P = 0) ↔ f A * f B < 0 := by
  constructor
  · rintro ⟨P, ⟨a, b, ha, hb, hab, rfl⟩, hP⟩
    have h1 : a • A + b • B = AffineMap.lineMap A B b := by
      rw [AffineMap.lineMap_apply_module]
      have ha' : a = 1 - b := by linarith
      rw [ha']
    rw [h1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module] at hP
    have ha' : 1 - b = a := by linarith
    simp only [smul_eq_mul] at hP
    have hP' : a * f A + b * f B = 0 := by linear_combination hP - (f A) * ha'
    have hAB : a * f A = -(b * f B) := by linarith
    have h_prod : a * b * (f A * f B) < 0 := by
      have h_eq : a * b * (f A * f B) = - (b * f B) ^ 2 := by
        calc a * b * (f A * f B) = (a * f A) * (b * f B) := by ring
          _ = -(b * f B) * (b * f B) := by rw [hAB]
          _ = -(b * f B) ^ 2 := by ring
      rw [h_eq]
      exact neg_lt_zero.mpr (sq_pos_of_ne_zero (mul_ne_zero hb.ne' hB))
    by_contra h_nn
    push Not at h_nn
    have : 0 ≤ a * b * (f A * f B) := mul_nonneg (mul_pos ha hb).le h_nn
    linarith
  · intro h_neg
    have h_ne : f A - f B ≠ 0 := by
      intro h0
      have heq : f A = f B := sub_eq_zero.mp h0
      rw [heq] at h_neg
      linarith [sq_nonneg (f B)]
    let t : ℝ := f A / (f A - f B)
    have ht_pos : 0 < t := by
      dsimp [t]
      rcases lt_or_gt_of_ne hA with hA_neg | hA_pos
      · have hB_pos : 0 < f B := by nlinarith
        exact div_pos_of_neg_of_neg hA_neg (by linarith)
      · have hB_neg : f B < 0 := by nlinarith
        exact div_pos hA_pos (by linarith)
    have ht_lt : t < 1 := by
      dsimp [t]
      rcases lt_or_gt_of_ne hA with hA_neg | hA_pos
      · have hB_pos : 0 < f B := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]
        linarith
      · have hB_neg : f B < 0 := by nlinarith
        rw [div_lt_one (by linarith)]
        linarith
    refine ⟨(1 - t) • A + t • B, ⟨1 - t, t, by linarith, ht_pos, by ring, rfl⟩, ?_⟩
    have h1 : (1 - t) • A + t • B = AffineMap.lineMap A B t := by
      rw [AffineMap.lineMap_apply_module]
    rw [h1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul, t]
    field_simp [h_ne]
    ring

/-- **Pasch's theorem**: if `A, B, C : E` do not lie on the hyperplane `{x | f x = 0}` and
the open segment `openSegment ℝ A B` intersects `{x | f x = 0}`, then **exactly one** of
`openSegment ℝ A C` and `openSegment ℝ B C` intersects `{x | f x = 0}`. -/
theorem pasch_theorem (f : E →ᵃ[ℝ] ℝ) {A B C : E}
    (hA : f A ≠ 0) (hB : f B ≠ 0) (hC : f C ≠ 0)
    (hAB : ∃ P ∈ openSegment ℝ A B, f P = 0) :
    (∃ Q ∈ openSegment ℝ A C, f Q = 0) ↔ ¬ (∃ R ∈ openSegment ℝ B C, f R = 0) := by
  have hAB_neg : f A * f B < 0 := (openSegment_inter_zero_iff f hA hB).mp hAB
  rw [openSegment_inter_zero_iff f hA hC, openSegment_inter_zero_iff f hB hC]
  have hC_sq : 0 < f C ^ 2 := sq_pos_of_ne_zero hC
  have h_prod : (f A * f C) * (f B * f C) < 0 := by
    have : (f A * f C) * (f B * f C) = (f A * f B) * f C ^ 2 := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos hAB_neg hC_sq
  constructor
  · intro hAC hBC
    have : 0 < (f A * f C) * (f B * f C) := mul_pos_of_neg_of_neg hAC hBC
    linarith
  · intro hBC
    have hBC' : 0 < f B * f C := lt_of_le_of_ne (not_lt.mp hBC) (mul_ne_zero hB hC).symm
    nlinarith

open Classical in
/-- **Polygon crossing parity (Jordan parity)**: for any closed `(m + 1)`-gon with vertices
`v : Fin (m + 1) → E` avoiding `{x | f x = 0}`, the number of open edges
`openSegment ℝ (v i) (v (i + 1))` crossed by `{x | f x = 0}` is even. -/
theorem polygon_crossing_even (f : E →ᵃ[ℝ] ℝ) {m : ℕ} (v : Fin (m + 1) → E)
    (hv : ∀ i : Fin (m + 1), f (v i) ≠ 0) :
    Even (Finset.univ.filter (fun i : Fin (m + 1) =>
      ∃ P ∈ openSegment ℝ (v i) (v (i + 1)), f P = 0)).card := by
  let s : Fin (m + 1) → ℤ := fun i => if 0 < f (v i) then 1 else -1
  have hs_sq : ∀ i, s i * s i = 1 := fun i => by
    dsimp [s]; split_ifs <;> norm_num
  have h_edge : ∀ i : Fin (m + 1),
      (if ∃ P ∈ openSegment ℝ (v i) (v (i + 1)), f P = 0 then (-1 : ℤ) else 1) =
        s i * s (i + 1) := by
    intro i
    rw [openSegment_inter_zero_iff f (hv i) (hv (i + 1))]
    dsimp [s]
    rcases lt_or_gt_of_ne (hv i) with hi_neg | hi_pos <;>
      rcases lt_or_gt_of_ne (hv (i + 1)) with hi1_neg | hi1_pos
    · have hnn : ¬ f (v i) * f (v (i + 1)) < 0 :=
        not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hi_neg.le hi1_neg.le)
      simp [hnn, not_lt.mpr hi_neg.le, not_lt.mpr hi1_neg.le]
    · have hneg : f (v i) * f (v (i + 1)) < 0 := mul_neg_of_neg_of_pos hi_neg hi1_pos
      simp [hneg, not_lt.mpr hi_neg.le, hi1_pos]
    · have hneg : f (v i) * f (v (i + 1)) < 0 := mul_neg_of_pos_of_neg hi_pos hi1_neg
      simp [hneg, hi_pos, not_lt.mpr hi1_neg.le]
    · have hnn : ¬ f (v i) * f (v (i + 1)) < 0 :=
        not_lt.mpr (mul_nonneg hi_pos.le hi1_pos.le)
      simp [hnn, hi_pos, hi1_pos]
  let crossSet := Finset.univ.filter (fun i : Fin (m + 1) =>
    ∃ P ∈ openSegment ℝ (v i) (v (i + 1)), f P = 0)
  have h_prod : (-1 : ℤ) ^ crossSet.card = 1 := by
    calc (-1 : ℤ) ^ crossSet.card
        = ∏ i : Fin (m + 1),
            if ∃ P ∈ openSegment ℝ (v i) (v (i + 1)), f P = 0 then (-1 : ℤ) else 1 := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      _ = ∏ i : Fin (m + 1), s i * s (i + 1) := Finset.prod_congr rfl fun i _ => h_edge i
      _ = (∏ i : Fin (m + 1), s i) * ∏ i : Fin (m + 1), s (i + 1) := Finset.prod_mul_distrib
      _ = (∏ i : Fin (m + 1), s i) * ∏ i : Fin (m + 1), s i := by
          congr 1
          exact Equiv.prod_comp (Equiv.addRight (1 : Fin (m + 1))) s
      _ = ∏ i : Fin (m + 1), s i * s i := Finset.prod_mul_distrib.symm
      _ = 1 := by simp [hs_sq]
  exact neg_one_pow_eq_one_iff_even (by norm_num) |>.mp h_prod

end AffineSpace

section Plane

open scoped InnerProductSpace RealInnerProductSpace

/-- The Euclidean plane `ℝ²`. -/
abbrev P2 := EuclideanSpace ℝ (Fin 2)

/-- Affine functional `x ↦ ⟪n, x⟫ - c` defining a line in `ℝ²`. -/
def lineFunctional (n : P2) (c : ℝ) : P2 →ᵃ[ℝ] ℝ where
  toFun x := ⟪n, x⟫_ℝ - c
  linear := innerSL ℝ n
  map_vadd' p v := by
    simp [vadd_eq_add, inner_add_right]
    ring

/-- **Pasch's theorem in `ℝ²`**: for a line `L = {x | ⟪n, x⟫ = c}` avoiding `A, B, C : ℝ²`,
if `L` intersects `openSegment ℝ A B`, then `L` intersects **exactly one** of
`openSegment ℝ A C` and `openSegment ℝ B C`. -/
theorem pasch_theorem_plane (n : P2) (c : ℝ) {A B C : P2}
    (hA : ⟪n, A⟫_ℝ ≠ c) (hB : ⟪n, B⟫_ℝ ≠ c) (hC : ⟪n, C⟫_ℝ ≠ c)
    (hAB : ∃ P ∈ openSegment ℝ A B, ⟪n, P⟫_ℝ = c) :
    (∃ Q ∈ openSegment ℝ A C, ⟪n, Q⟫_ℝ = c) ↔
      ¬ (∃ R ∈ openSegment ℝ B C, ⟪n, R⟫_ℝ = c) := by
  have hf := pasch_theorem (lineFunctional n c)
    (sub_ne_zero.mpr hA) (sub_ne_zero.mpr hB) (sub_ne_zero.mpr hC)
    (by
      rcases hAB with ⟨P, hP_mem, hP_eq⟩
      exact ⟨P, hP_mem, sub_eq_zero.mpr hP_eq⟩)
  simpa [lineFunctional, sub_eq_zero] using hf

open Classical in
/-- **Polygon crossing parity in `ℝ²`**: a line `L = {x | ⟪n, x⟫ = c}` avoiding all
vertices of a closed `(m + 1)`-gon crosses its open edges an even number of times. -/
theorem polygon_crossing_even_plane (n : P2) (c : ℝ) {m : ℕ} (v : Fin (m + 1) → P2)
    (hv : ∀ i : Fin (m + 1), ⟪n, v i⟫_ℝ ≠ c) :
    Even (Finset.univ.filter (fun i : Fin (m + 1) =>
      ∃ P ∈ openSegment ℝ (v i) (v (i + 1)), ⟪n, P⟫_ℝ = c)).card := by
  have hp := polygon_crossing_even (lineFunctional n c) v (fun i => sub_ne_zero.mpr (hv i))
  simpa [lineFunctional, sub_eq_zero] using hp

end Plane

end

end PaschTheorem
