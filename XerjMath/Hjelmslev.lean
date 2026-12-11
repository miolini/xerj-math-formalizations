module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Between
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Hjelmslev's Theorem

This file formalizes **Hjelmslev's theorem** (1907) in Euclidean geometry: if `f` is an isometry
mapping a line `ℓ` to a line `ℓ'`, then the midpoints of segments `x (f x)` for `x ∈ ℓ` are
collinear — in fact, either they are all distinct and form a line (with affine ratios preserved),
or they all coincide at a single point.

## Main results

In any real inner product space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`, covering
`EuclideanSpace ℝ (Fin 2)`, `ℂ`, and arbitrary finite- or infinite-dimensional Euclidean spaces):

* `Hjelmslev.lineMap_of_dist_eq`: if `B = AffineMap.lineMap A C t` and
  `dist A B = dist A' B'`, `dist B C = dist B' C'`, `dist C A = dist C' A'`, then
  `B' = AffineMap.lineMap A' C' t`.
* `Hjelmslev.midpoint_lineMap_of_dist_eq`: under the same distance hypotheses,
  `midpoint ℝ B B' = AffineMap.lineMap (midpoint ℝ A A') (midpoint ℝ C C') t`.
* `Hjelmslev.collinear_midpoints_of_dist_eq`: **Hjelmslev's theorem (distance-preserving triple
  form)**: if `Sbtw ℝ A B C` and `dist A B = dist A' B'`, `dist B C = dist B' C'`,
  `dist C A = dist C' A'`, then `{midpoint ℝ A A', midpoint ℝ B B', midpoint ℝ C C'}` is
  collinear.
* `Hjelmslev.isometry_lineMap`: every isometry `f : E → E` preserves `AffineMap.lineMap`.
* `Hjelmslev.midpoint_lineMap_isometry`: ratio preservation for midpoints under an isometry:
  `midpoint ℝ (lineMap A C t) (f (lineMap A C t)) = lineMap (midpoint ℝ A (f A)) (midpoint ℝ C (f C)) t`.
* `Hjelmslev.hjelmslev_isometry`: **Hjelmslev's theorem (general isometry)**: for any isometry
  `f : E → E` and any collinear set `S : Set E`, the image `(fun x => midpoint ℝ x (f x)) '' S`
  is collinear.
* `Hjelmslev.hjelmslev_isometry_triple`: triple form for any isometry `f : E → E`.
* `Hjelmslev.hjelmslev_isometric`: form for a surjective isometry `f : E ≃ᵢ E`.
* `Hjelmslev.hjelmslev_dichotomy`: **distinctness / coincidence dichotomy**: for any line
  `line[ℝ, A, C]` (`A ≠ C`) and isometry `f : E → E`, either all midpoints `midpoint ℝ x (f x)`
  for `x ∈ line[ℝ, A, C]` coincide at a single point, or they are pairwise distinct.
-/

public section

namespace Hjelmslev

open AffineMap
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distance-preserving maps on a real inner product space preserve affine combinations along a
line: if `B = AffineMap.lineMap A C t` and the pairwise distances of `(A, B, C)` match those of
`(A', B', C')`, then `B' = AffineMap.lineMap A' C' t`. -/
theorem lineMap_of_dist_eq {A B C A' B' C' : E} {t : ℝ}
    (hB : B = lineMap A C t)
    (hAB : dist A B = dist A' B')
    (hBC : dist B C = dist B' C')
    (hCA : dist C A = dist C' A') :
    B' = lineMap A' C' t := by
  have hu : B - A = t • (C - A) := by
    rw [hB, lineMap_apply_module']
    abel
  have hBC_vec : B - C = (t - 1) • (C - A) := by
    rw [hB, lineMap_apply_module']
    module
  have hv_norm : ‖C' - A'‖ = ‖C - A‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, hCA]
  have hw_norm : ‖B' - A'‖ = |t| * ‖C - A‖ := by
    rw [← dist_eq_norm, dist_comm, ← hAB, dist_comm, dist_eq_norm, hu, norm_smul, Real.norm_eq_abs]
  have hwv_norm : ‖(B' - A') - (C' - A')‖ = |t - 1| * ‖C - A‖ := by
    have hsub : (B' - A') - (C' - A') = B' - C' := by abel
    rw [hsub, ← dist_eq_norm, ← hBC, dist_eq_norm, hBC_vec, norm_smul, Real.norm_eq_abs]
  set w : E := B' - A'
  set v : E := C' - A'
  have hinner : ⟪w, v⟫ = t * ‖v‖ ^ 2 := by
    have hsub_sq := norm_sub_sq_real w v
    rw [hwv_norm, hw_norm, ← hv_norm, mul_pow, mul_pow, sq_abs, sq_abs] at hsub_sq
    linarith
  have hdiff_sq : ‖w - t • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      hw_norm, ← hv_norm, mul_pow, sq_abs, hinner]
    ring
  have hdiff : w - t • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  have hw_eq : B' - A' = t • (C' - A') := sub_eq_zero.mp hdiff
  rw [lineMap_apply_module']
  calc B' = (B' - A') + A' := (sub_add_cancel B' A').symm
    _ = t • (C' - A') + A' := by rw [hw_eq]

/-- **Ratio preservation for midpoints**: if `B = lineMap A C t` and `(A', B', C')` has the same
pairwise distances as `(A, B, C)`, then `midpoint ℝ B B'` divides the segment from
`midpoint ℝ A A'` to `midpoint ℝ C C'` in the exact same affine ratio `t`. -/
theorem midpoint_lineMap_of_dist_eq {A B C A' B' C' : E} {t : ℝ}
    (hB : B = lineMap A C t)
    (hAB : dist A B = dist A' B')
    (hBC : dist B C = dist B' C')
    (hCA : dist C A = dist C' A') :
    midpoint ℝ B B' = lineMap (midpoint ℝ A A') (midpoint ℝ C C') t := by
  have hB' : B' = lineMap A' C' t := lineMap_of_dist_eq hB hAB hBC hCA
  rw [hB, hB', lineMap_apply_module, lineMap_apply_module, lineMap_apply_module,
    midpoint_eq_smul_add, midpoint_eq_smul_add, midpoint_eq_smul_add]
  module

/-- **Hjelmslev's theorem (distance-preserving triple form)**:
given three collinear points `A, B, C` with `Sbtw ℝ A B C` and three points `A', B', C'` with
matching pairwise distances `dist A B = dist A' B'`, `dist B C = dist B' C'`,
`dist C A = dist C' A'`, the midpoints `midpoint ℝ A A'`, `midpoint ℝ B B'`, `midpoint ℝ C C'`
are collinear. -/
theorem collinear_midpoints_of_dist_eq {A B C A' B' C' : E}
    (hbtw : Sbtw ℝ A B C)
    (hAB : dist A B = dist A' B')
    (hBC : dist B C = dist B' C')
    (hCA : dist C A = dist C' A') :
    Collinear ℝ ({midpoint ℝ A A', midpoint ℝ B B', midpoint ℝ C C'} : Set E) := by
  obtain ⟨t, _, hB⟩ := hbtw.1
  have hmid : midpoint ℝ B B' = lineMap (midpoint ℝ A A') (midpoint ℝ C C') t :=
    midpoint_lineMap_of_dist_eq hB.symm hAB hBC hCA
  rw [collinear_iff_of_mem (Set.mem_insert (midpoint ℝ A A') _)]
  refine ⟨midpoint ℝ C C' - midpoint ℝ A A', ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · refine ⟨t, ?_⟩
    rw [hmid, lineMap_apply_module', vadd_eq_add]
  · exact ⟨1, by simp [vadd_eq_add]⟩

/-- Every isometry `f : E → E` on a real inner product space preserves `AffineMap.lineMap`. -/
theorem isometry_lineMap {f : E → E} (hf : Isometry f) (A C : E) (t : ℝ) :
    f (lineMap A C t) = lineMap (f A) (f C) t :=
  lineMap_of_dist_eq rfl (hf.dist_eq _ _).symm (hf.dist_eq _ _).symm (hf.dist_eq _ _).symm

/-- For any isometry `f : E → E`, the midpoint map `x ↦ midpoint ℝ x (f x)` commutes with
`AffineMap.lineMap`. -/
theorem midpoint_lineMap_isometry {f : E → E} (hf : Isometry f) (A C : E) (t : ℝ) :
    midpoint ℝ (lineMap A C t) (f (lineMap A C t)) =
      lineMap (midpoint ℝ A (f A)) (midpoint ℝ C (f C)) t :=
  midpoint_lineMap_of_dist_eq rfl (hf.dist_eq _ _).symm (hf.dist_eq _ _).symm
    (hf.dist_eq _ _).symm

private lemma exists_lineMap_of_mem_line {A C x : E} (hx : x ∈ line[ℝ, A, C]) :
    ∃ t : ℝ, lineMap A C t = x := by
  have hv : x -ᵥ A ∈ vectorSpan ℝ ({A, C} : Set E) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx (left_mem_affineSpan_pair ℝ A C)
  rw [vectorSpan_pair_rev, Submodule.mem_span_singleton] at hv
  obtain ⟨t, ht⟩ := hv
  refine ⟨t, ?_⟩
  rw [lineMap_apply_module']
  rw [vsub_eq_sub, vsub_eq_sub] at ht
  rw [ht, sub_add_cancel]

/-- **Hjelmslev's theorem (general isometry)**:
if `f : E → E` is an isometry and `S : Set E` is collinear, then the set of midpoints
`{midpoint ℝ x (f x) | x ∈ S}` is collinear. -/
theorem hjelmslev_isometry {f : E → E} (hf : Isometry f) {S : Set E} (hS : Collinear ℝ S) :
    Collinear ℝ ((fun x => midpoint ℝ x (f x)) '' S) := by
  by_cases hsub : S.Subsingleton
  · rcases (hsub.image (fun x => midpoint ℝ x (f x))).eq_empty_or_singleton with h | ⟨p, h⟩
    · rw [h]; exact collinear_empty ℝ E
    · rw [h]; exact collinear_singleton ℝ p
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨A, hA, C, hC, hAC⟩ := hsub
    have hS_line : S ⊆ (line[ℝ, A, C] : Set E) := by
      have hspan : affineSpan ℝ S ≤ line[ℝ, A, C] := by
        rw [hS.affineSpan_eq_of_ne hA hC hAC]
      exact (subset_affineSpan ℝ S).trans hspan
    rw [collinear_iff_of_mem (Set.mem_image_of_mem _ hA)]
    refine ⟨midpoint ℝ C (f C) - midpoint ℝ A (f A), ?_⟩
    rintro _ ⟨x, hxS, rfl⟩
    obtain ⟨t, rfl⟩ := exists_lineMap_of_mem_line (hS_line hxS)
    refine ⟨t, ?_⟩
    dsimp only
    rw [midpoint_lineMap_isometry hf A C t, lineMap_apply_module', vadd_eq_add]

/-- **Hjelmslev's theorem (triple form for an isometry)**:
if `A, B, C` are collinear and `f : E → E` is an isometry, then
`midpoint ℝ A (f A)`, `midpoint ℝ B (f B)`, `midpoint ℝ C (f C)` are collinear. -/
theorem hjelmslev_isometry_triple {f : E → E} (hf : Isometry f) {A B C : E}
    (hABC : Collinear ℝ ({A, B, C} : Set E)) :
    Collinear ℝ ({midpoint ℝ A (f A), midpoint ℝ B (f B), midpoint ℝ C (f C)} : Set E) := by
  have himg : (fun x => midpoint ℝ x (f x)) '' ({A, B, C} : Set E) =
      {midpoint ℝ A (f A), midpoint ℝ B (f B), midpoint ℝ C (f C)} := by
    simp [Set.image_insert_eq, Set.image_singleton]
  rw [← himg]
  exact hjelmslev_isometry hf hABC

/-- **Hjelmslev's theorem** for a surjective isometry `f : E ≃ᵢ E`. -/
theorem hjelmslev_isometric (f : E ≃ᵢ E) {S : Set E} (hS : Collinear ℝ S) :
    Collinear ℝ ((fun x => midpoint ℝ x (f x)) '' S) :=
  hjelmslev_isometry f.isometry hS

/-- **Distinctness / coincidence dichotomy of Hjelmslev's theorem**:
for any isometry `f : E → E` and any line `line[ℝ, A, C]` (`A ≠ C`), either all midpoints
`midpoint ℝ x (f x)` for `x ∈ line[ℝ, A, C]` coincide at a single point, or they are all
pairwise distinct (`Set.InjOn`). -/
theorem hjelmslev_dichotomy {f : E → E} (hf : Isometry f) (A C : E) :
    (∃ p : E, ∀ x ∈ line[ℝ, A, C], midpoint ℝ x (f x) = p) ∨
      Set.InjOn (fun x => midpoint ℝ x (f x)) (line[ℝ, A, C] : Set E) := by
  by_cases hmid : midpoint ℝ A (f A) = midpoint ℝ C (f C)
  · left
    refine ⟨midpoint ℝ A (f A), fun x hx => ?_⟩
    obtain ⟨t, rfl⟩ := exists_lineMap_of_mem_line hx
    rw [midpoint_lineMap_isometry hf A C t, hmid, lineMap_same]
    rfl
  · right
    intro x hx y hy hxy
    obtain ⟨tx, rfl⟩ := exists_lineMap_of_mem_line hx
    obtain ⟨ty, rfl⟩ := exists_lineMap_of_mem_line hy
    dsimp only at hxy
    rw [midpoint_lineMap_isometry hf A C tx, midpoint_lineMap_isometry hf A C ty] at hxy
    have htxy : tx = ty := (lineMap_injective ℝ hmid) hxy
    rw [htxy]

/-- Characterization of the degenerate (coincident-midpoint) case in Hjelmslev's theorem:
all midpoints along `line[ℝ, A, C]` coincide if and only if `f C - f A = -(C - A)`. -/
theorem hjelmslev_coincide_iff {f : E → E} (hf : Isometry f) {A C : E} :
    (∀ x ∈ line[ℝ, A, C], midpoint ℝ x (f x) = midpoint ℝ A (f A)) ↔
      f C - f A = -(C - A) := by
  constructor
  · intro hall
    have hC : midpoint ℝ C (f C) = midpoint ℝ A (f A) :=
      hall C (right_mem_affineSpan_pair ℝ A C)
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add] at hC
    have hadd : C + f C = A + f A := by
      have h2 := congrArg (fun v : E => (2 : ℝ) • v) hC
      rwa [smul_smul, smul_smul, mul_invOf_self, one_smul, one_smul] at h2
    calc f C - f A = (C + f C) - (A + f A) - (C - A) := by abel
      _ = -(C - A) := by rw [hadd, sub_self, zero_sub]
  · intro hrev x hx
    have hmid : midpoint ℝ A (f A) = midpoint ℝ C (f C) := by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add]
      congr 1
      calc A + f A = C + f C - ((C - A) + (f C - f A)) := by abel
        _ = C + f C := by rw [hrev, add_neg_cancel, sub_zero]
    obtain ⟨t, rfl⟩ := exists_lineMap_of_mem_line hx
    rw [midpoint_lineMap_isometry hf A C t, ← hmid, lineMap_same]
    rfl

end Hjelmslev

end
