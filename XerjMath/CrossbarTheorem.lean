module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossbar Theorem

This file formalizes the **Crossbar theorem** (`Q5188510`) in plane geometry, both in an
arbitrary real vector space (via the positive-cone characterization of the interior of an
angle) and in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` (via the classical open
half-plane / same-side characterization), including uniqueness, the exact barycentric
parameter `t / (s + t)`, and the converse.

## Main Definitions

* `CrossbarTheorem.openRay A D`: the open ray starting at `A` in the direction of `D`, i.e.
  `{P | ∃ r : ℝ, 0 < r ∧ P = A + r • (D - A)}`.
* `CrossbarTheorem.InAngleInterior A B C D`: `D` lies in the interior of angle `∠BAC`, i.e.
  `∃ s t : ℝ, 0 < s ∧ 0 < t ∧ D = A + s • (B - A) + t • (C - A)`.
* `CrossbarTheorem.orient2D P Q R`: the signed 2D area determinant `(Q - P) × (R - P)` in
  `EuclideanSpace ℝ (Fin 2)`.
* `CrossbarTheorem.SameSide P Q X Y`: `X` and `Y` lie strictly on the same side of line `PQ`,
  i.e. `0 < orient2D P Q X * orient2D P Q Y`.

## Main Results

* `CrossbarTheorem.crossbar_point`: if `D = A + s • (B - A) + t • (C - A)` with `s > 0, t > 0`,
  then `E = AffineMap.lineMap B C (t / (s + t))` lies in `openRay A D ∩ openSegment ℝ B C`.
* `CrossbarTheorem.crossbar_theorem`: for a non-degenerate triangle `A B C`
  (`LinearIndependent ℝ ![B - A, C - A]`) and `D` in the interior of `∠BAC`, there exists a
  **unique** point `E ∈ openRay A D ∩ openSegment ℝ B C`.
* `CrossbarTheorem.crossbar_converse`: if `E ∈ openSegment ℝ B C` and `D ∈ openRay A E`, then
  `D` lies in the interior of `∠BAC`.
* `CrossbarTheorem.crossbar_iff`: equivalence between `InAngleInterior A B C D` and
  `(openRay A D ∩ openSegment ℝ B C).Nonempty`.
* `CrossbarTheorem.inAngleInterior_iff_sameSide`: in `EuclideanSpace ℝ (Fin 2)` with
  `orient2D A B C ≠ 0`, `InAngleInterior A B C D ↔ SameSide A B C D ∧ SameSide A C B D`.
* `CrossbarTheorem.crossbar_euclidean` and `CrossbarTheorem.crossbar_euclidean_iff`:
  half-plane Crossbar theorem and its converse in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace CrossbarTheorem

section VectorSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The open ray starting at `A` and passing through `D`. -/
def openRay (A D : V) : Set V :=
  {P : V | ∃ r : ℝ, 0 < r ∧ P = A + r • (D - A)}

/-- `D` lies in the interior of angle `∠BAC`: `D - A` is a strictly positive linear
combination of `B - A` and `C - A`. -/
def InAngleInterior (A B C D : V) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ D = A + s • (B - A) + t • (C - A)

/-- Explicit barycentric point lemma: if `D = A + s • (B - A) + t • (C - A)` with `s > 0`
and `t > 0`, then `E = AffineMap.lineMap B C (t / (s + t))` lies on both `openRay A D`
(with ray parameter `(s + t)⁻¹`) and `openSegment ℝ B C` (with barycentric parameter
`t / (s + t)`). -/
theorem crossbar_point {A B C D : V} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hD : D = A + s • (B - A) + t • (C - A)) :
    let E := AffineMap.lineMap B C (t / (s + t))
    E ∈ openRay A D ∧ E ∈ openSegment ℝ B C ∧
    E = A + (s + t)⁻¹ • (D - A) := by
  have hst : 0 < s + t := add_pos hs ht
  have hst_ne : s + t ≠ 0 := ne_of_gt hst
  have hE_eq : AffineMap.lineMap B C (t / (s + t)) = A + (s + t)⁻¹ • (D - A) := by
    rw [AffineMap.lineMap_apply_module, hD]
    have hDA : A + s • (B - A) + t • (C - A) - A = s • (B - A) + t • (C - A) := by abel
    rw [hDA, smul_add, smul_smul, smul_smul]
    have h1 : 1 - t / (s + t) = s / (s + t) := by field_simp; ring
    have h2 : (s + t)⁻¹ * s = s / (s + t) := by ring
    have h3 : (s + t)⁻¹ * t = t / (s + t) := by ring
    rw [h1, h2, h3, smul_sub, smul_sub]
    have h4 : (s / (s + t)) • A + (t / (s + t)) • A = A := by
      rw [← add_smul]
      have : s / (s + t) + t / (s + t) = 1 := by field_simp
      rw [this, one_smul]
    calc (s / (s + t)) • B + (t / (s + t)) • C
        = ((s / (s + t)) • A + (t / (s + t)) • A) +
            ((s / (s + t)) • B - (s / (s + t)) • A + ((t / (s + t)) • C - (t / (s + t)) • A)) := by
            abel
      _ = A + ((s / (s + t)) • B - (s / (s + t)) • A +
            ((t / (s + t)) • C - (t / (s + t)) • A)) := by rw [h4]
  refine ⟨⟨(s + t)⁻¹, inv_pos.mpr hst, hE_eq⟩, ?_, hE_eq⟩
  rw [openSegment_eq_image_lineMap]
  refine ⟨t / (s + t), ⟨div_pos ht hst, (div_lt_one hst).mpr (by linarith)⟩, rfl⟩

/-- **Crossbar Theorem (general real vector space)**:
Given a non-degenerate triangle `A B C` (i.e. `B - A` and `C - A` are linearly independent)
and a point `D` in the interior of angle `∠BAC`, the open ray from `A` through `D` intersects
the open segment `BC` at a **unique** point `E`. -/
theorem crossbar_theorem {A B C D : V}
    (hnd : LinearIndependent ℝ ![B - A, C - A])
    (hD : InAngleInterior A B C D) :
    ∃! E : V, E ∈ openRay A D ∧ E ∈ openSegment ℝ B C := by
  obtain ⟨s, t, hs, ht, hDeq⟩ := hD
  obtain ⟨hray, hseg, _⟩ := crossbar_point hs ht hDeq
  refine ⟨AffineMap.lineMap B C (t / (s + t)), ⟨hray, hseg⟩, ?_⟩
  rintro E ⟨⟨r, hr, hEr⟩, hEseg⟩
  rw [openSegment_eq_image_lineMap] at hEseg
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hEseg
  -- Express `lineMap B C u - A` in the basis `{B - A, C - A}` in two ways.
  have h1 : AffineMap.lineMap B C u - A = (1 - u) • (B - A) + u • (C - A) := by
    rw [AffineMap.lineMap_apply_module, smul_sub, smul_sub]
    have hA : (1 - u) • A + u • A = A := by rw [← add_smul]; simp
    calc (1 - u) • B + u • C - A
        = (1 - u) • B + u • C - ((1 - u) • A + u • A) := by rw [hA]
      _ = (1 - u) • B - (1 - u) • A + (u • C - u • A) := by abel
  have h2 : AffineMap.lineMap B C u - A = (r * s) • (B - A) + (r * t) • (C - A) := by
    rw [hEr, hDeq]
    have hDA : A + s • (B - A) + t • (C - A) - A = s • (B - A) + t • (C - A) := by abel
    rw [hDA, smul_add, smul_smul, smul_smul]
    abel
  have hzero : (1 - u - r * s) • (B - A) + (u - r * t) • (C - A) = 0 := by
    have h12 : (1 - u) • (B - A) + u • (C - A) = (r * s) • (B - A) + (r * t) • (C - A) :=
      h1.symm.trans h2
    calc (1 - u - r * s) • (B - A) + (u - r * t) • (C - A)
        = ((1 - u) • (B - A) + u • (C - A)) - ((r * s) • (B - A) + (r * t) • (C - A)) := by
            module
      _ = 0 := sub_eq_zero.mpr h12
  have hlin := Fintype.linearIndependent_iff.mp hnd ![1 - u - r * s, u - r * t]
    (by simpa [Fin.sum_univ_two] using hzero)
  have hc0 : 1 - u - r * s = 0 := hlin 0
  have hc1 : u - r * t = 0 := hlin 1
  have hu_eq : u = t / (s + t) := by
    have hst : s + t ≠ 0 := ne_of_gt (add_pos hs ht)
    have hr_eq : r * (s + t) = 1 := by linarith
    have hu_rt : u = r * t := by linarith
    rw [hu_rt]
    field_simp
    linarith
  rw [hu_eq]

/-- **Converse of the Crossbar Theorem**: if `E ∈ openSegment ℝ B C` and `D ∈ openRay A E`,
then `D` lies in the interior of angle `∠BAC`. -/
theorem crossbar_converse {A B C D E : V}
    (hE : E ∈ openSegment ℝ B C) (hD : D ∈ openRay A E) :
    InAngleInterior A B C D := by
  rw [openSegment_eq_image_lineMap] at hE
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hE
  obtain ⟨r, hr, hDeq⟩ := hD
  refine ⟨r * (1 - u), r * u, mul_pos hr (by linarith), mul_pos hr hu0, ?_⟩
  rw [hDeq, AffineMap.lineMap_apply_module]
  have hA : (1 - u) • A + u • A = A := by rw [← add_smul]; simp
  have hEA : (1 - u) • B + u • C - A = (1 - u) • (B - A) + u • (C - A) := by
    rw [smul_sub, smul_sub]
    calc (1 - u) • B + u • C - A
        = (1 - u) • B + u • C - ((1 - u) • A + u • A) := by rw [hA]
      _ = (1 - u) • B - (1 - u) • A + (u • C - u • A) := by abel
  rw [hEA, smul_add, smul_smul, smul_smul, add_assoc]

/-- **Crossbar Characterization (iff form)**: for a non-degenerate triangle `A B C`,
`D` lies in the interior of `∠BAC` if and only if the open ray from `A` through `D` meets
the open segment `BC`. -/
theorem crossbar_iff {A B C D : V} (hnd : LinearIndependent ℝ ![B - A, C - A]) :
    InAngleInterior A B C D ↔ (openRay A D ∩ openSegment ℝ B C).Nonempty := by
  constructor
  · intro hD
    obtain ⟨E, ⟨hray, hseg⟩, _⟩ := crossbar_theorem hnd hD
    exact ⟨E, hray, hseg⟩
  · rintro ⟨E, ⟨r, hr, hEr⟩, hEseg⟩
    have hD_ray : D ∈ openRay A E := by
      refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
      rw [hEr]
      have hEA : A + r • (D - A) - A = r • (D - A) := by abel
      rw [hEA, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
      abel
    exact crossbar_converse hEseg hD_ray

end VectorSpace

section EuclideanPlane

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The 2D cross product (determinant) of two vectors in `ℝ²`. -/
def cross2D (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The signed area orientation determinant `det(Q - P, R - P)` in `ℝ²`. -/
def orient2D (P Q R : Plane) : ℝ :=
  cross2D (Q - P) (R - P)

/-- `X` and `Y` lie strictly on the same side of the line through `P` and `Q`. -/
def SameSide (P Q X Y : Plane) : Prop :=
  0 < orient2D P Q X * orient2D P Q Y

/-- Non-zero orientation determinant implies linear independence of `B - A` and `C - A`. -/
lemma linearIndependent_of_orient2D_ne_zero {A B C : Plane} (h : orient2D A B C ≠ 0) :
    LinearIndependent ℝ ![B - A, C - A] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • (B - A) + g 1 • (C - A) = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have h0 : g 0 * (B - A) 0 + g 1 * (C - A) 0 = 0 := by
    have := congr_arg (fun v : Plane => v 0) hsum
    simpa using this
  have h1 : g 0 * (B - A) 1 + g 1 * (C - A) 1 = 0 := by
    have := congr_arg (fun v : Plane => v 1) hsum
    simpa using this
  have hdet : (B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0 ≠ 0 := h
  have hg0 : g 0 * ((B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0) = 0 := by
    linear_combination (C - A) 1 * h0 - (C - A) 0 * h1
  have hg1 : g 1 * ((B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0) = 0 := by
    linear_combination -(B - A) 1 * h0 + (B - A) 0 * h1
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet

/-- **Half-plane characterization of the angle interior in `ℝ²`**:
For a non-degenerate triangle `A B C` (`orient2D A B C ≠ 0`), `D` lies in the interior of
`∠BAC` if and only if `D` lies on the same side of line `AB` as `C` AND on the same side of
line `AC` as `B`. -/
theorem inAngleInterior_iff_sameSide {A B C D : Plane} (h : orient2D A B C ≠ 0) :
    InAngleInterior A B C D ↔ SameSide A B C D ∧ SameSide A C B D := by
  have hdet : (B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0 ≠ 0 := h
  constructor
  · rintro ⟨s, t, hs, ht, hDeq⟩
    have hD0 : (D - A) 0 = s * (B - A) 0 + t * (C - A) 0 := by
      rw [hDeq]; simp; ring
    have hD1 : (D - A) 1 = s * (B - A) 1 + t * (C - A) 1 := by
      rw [hDeq]; simp; ring
    have hoAB : orient2D A B D = t * orient2D A B C := by
      simp only [orient2D, cross2D, hD0, hD1]; ring
    have hoAC : orient2D A C D = s * orient2D A C B := by
      simp only [orient2D, cross2D, hD0, hD1]; ring
    have hACB_ne : orient2D A C B ≠ 0 := by
      intro h0
      apply hdet
      simp only [orient2D, cross2D] at h0
      linarith
    refine ⟨?_, ?_⟩
    · show 0 < orient2D A B C * orient2D A B D
      rw [hoAB]
      have : orient2D A B C * (t * orient2D A B C) = t * (orient2D A B C) ^ 2 := by ring
      rw [this]
      exact mul_pos ht (sq_pos_of_ne_zero h)
    · show 0 < orient2D A C B * orient2D A C D
      rw [hoAC]
      have : orient2D A C B * (s * orient2D A C B) = s * (orient2D A C B) ^ 2 := by ring
      rw [this]
      exact mul_pos hs (sq_pos_of_ne_zero hACB_ne)
  · rintro ⟨hAB, hAC⟩
    have hACB : orient2D A C B = -orient2D A B C := by
      simp only [orient2D, cross2D]; ring
    let s : ℝ := orient2D A C D / orient2D A C B
    let t : ℝ := orient2D A B D / orient2D A B C
    have hACB_ne : orient2D A C B ≠ 0 := by rw [hACB]; exact neg_ne_zero.mpr h
    have hs : 0 < s := by
      show 0 < orient2D A C D / orient2D A C B
      rcases mul_pos_iff.mp hAC with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos h2 h1
      · exact div_pos_of_neg_of_neg h2 h1
    have ht : 0 < t := by
      show 0 < orient2D A B D / orient2D A B C
      rcases mul_pos_iff.mp hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos h2 h1
      · exact div_pos_of_neg_of_neg h2 h1
    refine ⟨s, t, hs, ht, ?_⟩
    ext i
    fin_cases i
    · change D 0 = (A + s • (B - A) + t • (C - A)) 0
      apply mul_right_cancel₀ h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      dsimp only [s, t]
      rw [hACB, div_neg]
      have hne : orient2D A B C ≠ 0 := h
      field_simp [hne]
      simp only [orient2D, cross2D, PiLp.sub_apply]
      ring
    · change D 1 = (A + s • (B - A) + t • (C - A)) 1
      apply mul_right_cancel₀ h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      dsimp only [s, t]
      rw [hACB, div_neg]
      have hne : orient2D A B C ≠ 0 := h
      field_simp [hne]
      simp only [orient2D, cross2D, PiLp.sub_apply]
      ring

/-- **Crossbar Theorem (Euclidean plane half-plane form)**:
For a non-degenerate triangle `A B C` in `ℝ²` (`orient2D A B C ≠ 0`), if `D` lies on the
same side of `AB` as `C` and on the same side of `AC` as `B`, then the open ray from `A`
through `D` intersects the open segment `BC` at a **unique** point `E`. -/
theorem crossbar_euclidean {A B C D : Plane} (h : orient2D A B C ≠ 0)
    (hAB : SameSide A B C D) (hAC : SameSide A C B D) :
    ∃! E : Plane, E ∈ openRay A D ∧ E ∈ openSegment ℝ B C :=
  crossbar_theorem (linearIndependent_of_orient2D_ne_zero h)
    ((inAngleInterior_iff_sameSide h).mpr ⟨hAB, hAC⟩)

/-- **Crossbar Theorem (Euclidean plane iff form)**:
For a non-degenerate triangle `A B C` in `ℝ²`, `D` lies on the same side of `AB` as `C` and
on the same side of `AC` as `B` if and only if the open ray from `A` through `D` meets the
open segment `BC`. -/
theorem crossbar_euclidean_iff {A B C D : Plane} (h : orient2D A B C ≠ 0) :
    (SameSide A B C D ∧ SameSide A C B D) ↔ (openRay A D ∩ openSegment ℝ B C).Nonempty := by
  rw [← inAngleInterior_iff_sameSide h, crossbar_iff (linearIndependent_of_orient2D_ne_zero h)]

end EuclideanPlane

end CrossbarTheorem
