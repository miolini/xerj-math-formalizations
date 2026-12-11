/-
Descartes's theorem on total angular defect (c. 1630):
1. General Euler-characteristic form: for any finite polyhedral surface with `V` vertices,
   `E` edges, `F` faces, and `2 * E` corners equipped with Euclidean polygon angles, the sum
   of the angular defects at all vertices equals `2 * π * (V - E + F)`.
2. Spherical / convex polyhedron form (`V - E + F = 2`): the total angular defect equals `4 * π`.
3. Integration with `XerjMath.EulerPolyhedron`: every planar combinatorial map (`M.IsPlanar`)
   equipped with Euclidean face angles has total angular defect `4 * π`.
4. Explicit verification on all 5 Platonic solids (tetrahedron, cube, octahedron, dodecahedron,
   icosahedron).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import XerjMath.EulerPolyhedron

import all XerjMath.EulerPolyhedron
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace DescartesDefect

open Finset

/-- The number of corners (sides) incident to a face `f : F`. -/
def faceDegree {C F : Type*} [Fintype C] [DecidableEq F] (face : C → F) (f : F) : ℕ :=
  (Finset.univ.filter (fun c : C => face c = f)).card

/-- The angular defect at a vertex `v : V`: `2 * π` minus the sum of all corner angles incident
to `v`. -/
noncomputable def angularDefect {C V : Type*} [Fintype C] [DecidableEq V]
    (vertex : C → V) (θ : C → ℝ) (v : V) : ℝ :=
  2 * Real.pi - ∑ c ∈ Finset.univ.filter (fun c : C => vertex c = v), θ c

/-- **Descartes's theorem on total angular defect (general Euler-characteristic form)**:
for any finite polyhedral complex with `V` vertices, `E` edges, `F` faces, and `2 * E` corners
whose interior angles satisfy the Euclidean polygon angle-sum law on every face,
`∑ v : V, angularDefect vertex θ v = 2 * π * (V - E + F)`. -/
theorem descartes_total_angular_defect {V E F C : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype F] [DecidableEq F] [Fintype C]
    (vertex : C → V) (face : C → F) (θ : C → ℝ)
    (hC : Fintype.card C = 2 * Fintype.card E)
    (hface : ∀ f : F,
      ∑ c ∈ Finset.univ.filter (fun c : C => face c = f), θ c =
        ((faceDegree face f : ℝ) - 2) * Real.pi) :
    ∑ v : V, angularDefect vertex θ v =
      2 * Real.pi * ((Fintype.card V : ℝ) - (Fintype.card E : ℝ) + (Fintype.card F : ℝ)) := by
  have hsum_v : ∑ v : V, ∑ c ∈ Finset.univ.filter (fun c : C => vertex c = v), θ c =
      ∑ c : C, θ c :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) θ
  have hsum_f : ∑ f : F, ∑ c ∈ Finset.univ.filter (fun c : C => face c = f), θ c =
      ∑ c : C, θ c :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) θ
  have hsum_deg : ∑ f : F, (faceDegree face f : ℝ) = 2 * (Fintype.card E : ℝ) := by
    have hnat : ∑ f : F, faceDegree face f = Fintype.card C := by
      unfold faceDegree
      have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := face) (fun _ _ => Finset.mem_univ _) (fun _ : C => (1 : ℕ))
      simpa [Finset.sum_const, smul_eq_mul, mul_one] using h
    rw [hC] at hnat
    exact_mod_cast hnat
  have hsum_θ : ∑ c : C, θ c =
      2 * Real.pi * (Fintype.card E : ℝ) - 2 * Real.pi * (Fintype.card F : ℝ) := by
    rw [← hsum_f]
    simp_rw [hface, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_deg,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  unfold angularDefect
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_v, hsum_θ]
  ring

/-- **Descartes's theorem (spherical / convex polyhedron form)**: when `V - E + F = 2`, the
total angular defect over all vertices equals `4 * π`. -/
theorem descartes_spherical_defect {V E F C : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype F] [DecidableEq F] [Fintype C]
    (vertex : C → V) (face : C → F) (θ : C → ℝ)
    (hC : Fintype.card C = 2 * Fintype.card E)
    (heuler : (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (Fintype.card F : ℤ) = 2)
    (hface : ∀ f : F,
      ∑ c ∈ Finset.univ.filter (fun c : C => face c = f), θ c =
        ((faceDegree face f : ℝ) - 2) * Real.pi) :
    ∑ v : V, angularDefect vertex θ v = 4 * Real.pi := by
  rw [descartes_total_angular_defect vertex face θ hC hface]
  have heuler_real : (Fintype.card V : ℝ) - (Fintype.card E : ℝ) + (Fintype.card F : ℝ) = 2 := by
    exact_mod_cast heuler
  rw [heuler_real]
  ring

/-- **Descartes's theorem for planar combinatorial maps**: every planar combinatorial map
`M : CombinatorialMap.Map D` (`M.IsPlanar`, from `XerjMath.EulerPolyhedron`) equipped with
Euclidean polygon angles on its faces has total angular defect `4 * π`. -/
theorem descartes_planar_map {D : Type} [Fintype D] {M : CombinatorialMap.Map D}
    (hplanar : M.IsPlanar) (θ : D → ℝ)
    [DecidableEq (Quotient (CombinatorialMap.sameCycleSetoid M.σ))]
    [DecidableEq (Quotient (CombinatorialMap.sameCycleSetoid M.face))]
    [Fintype (Quotient (CombinatorialMap.sameCycleSetoid M.σ))]
    [Fintype (Quotient (CombinatorialMap.sameCycleSetoid M.face))]
    (hface : ∀ f : Quotient (CombinatorialMap.sameCycleSetoid M.face),
      ∑ d ∈ Finset.univ.filter (fun d : D => Quotient.mk (CombinatorialMap.sameCycleSetoid M.face) d = f),
        θ d =
        ((faceDegree (Quotient.mk (CombinatorialMap.sameCycleSetoid M.face)) f : ℝ) - 2) * Real.pi) :
    ∑ v : Quotient (CombinatorialMap.sameCycleSetoid M.σ),
      angularDefect (Quotient.mk (CombinatorialMap.sameCycleSetoid M.σ)) θ v = 4 * Real.pi := by
  classical
  let : Fintype (Quotient (CombinatorialMap.sameCycleSetoid M.α)) := inferInstance
  have hV_eq : Fintype.card (Quotient (CombinatorialMap.sameCycleSetoid M.σ)) = M.numVertices := by
    unfold CombinatorialMap.Map.numVertices CombinatorialMap.numOrbits
    convert Fintype.card_congr (Equiv.refl _)
  have hE_eq : Fintype.card (Quotient (CombinatorialMap.sameCycleSetoid M.α)) = M.numEdges := by
    unfold CombinatorialMap.Map.numEdges CombinatorialMap.numOrbits
    convert Fintype.card_congr (Equiv.refl _)
  have hF_eq : Fintype.card (Quotient (CombinatorialMap.sameCycleSetoid M.face)) = M.numFaces := by
    unfold CombinatorialMap.Map.numFaces CombinatorialMap.numOrbits
    convert Fintype.card_congr (Equiv.refl _)
  have hC : Fintype.card D = 2 * Fintype.card (Quotient (CombinatorialMap.sameCycleSetoid M.α)) := by
    rw [hE_eq, M.two_mul_numEdges_eq_card]
  have heuler : (Fintype.card (Quotient (CombinatorialMap.sameCycleSetoid M.σ)) : ℤ) -
      (Fintype.card (Quotient (CombinatorialMap.sameCycleSetoid M.α)) : ℤ) +
      (Fintype.card (Quotient (CombinatorialMap.sameCycleSetoid M.face)) : ℤ) = 2 := by
    rw [hV_eq, hE_eq, hF_eq]
    exact hplanar.euler_formula
  exact descartes_spherical_defect
    (E := Quotient (CombinatorialMap.sameCycleSetoid M.α))
    (Quotient.mk (CombinatorialMap.sameCycleSetoid M.σ))
    (Quotient.mk (CombinatorialMap.sameCycleSetoid M.face))
    θ hC heuler hface

/-- **Regular polyhedron (Schläfli `{p, q}`) angular defect**: for any regular spherical
polyhedron with `V` vertices, `E` edges, `F` faces, `p`-gonal faces (`p ≥ 3`), and `q` faces per
vertex (`p * F = 2 * E`, `q * V = 2 * E`, `V - E + F = 2`), the total angular defect
`V * (2 * π - q * ((p - 2) * π / p))` equals `4 * π`. -/
theorem descartes_regular_polyhedron {V E F p q : ℕ} (hp : 0 < p)
    (hpF : p * F = 2 * E) (hqV : q * V = 2 * E)
    (heuler : (V : ℤ) - (E : ℤ) + (F : ℤ) = 2) :
    (V : ℝ) * (2 * Real.pi - (q : ℝ) * (((p : ℝ) - 2) * Real.pi / (p : ℝ))) = 4 * Real.pi := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hpF' : (p : ℝ) * (F : ℝ) = 2 * (E : ℝ) := by exact_mod_cast hpF
  have hqV' : (q : ℝ) * (V : ℝ) = 2 * (E : ℝ) := by exact_mod_cast hqV
  have heuler' : (V : ℝ) - (E : ℝ) + (F : ℝ) = 2 := by exact_mod_cast heuler
  field_simp [hp0]
  nlinarith

/-- Regular tetrahedron (`V = 4, E = 6, F = 4, {3, 3}`): total angular defect is `4 * π`. -/
theorem platonic_tetrahedron_defect :
    (4 : ℝ) * (2 * Real.pi - 3 * ((3 - 2 : ℝ) * Real.pi / 3)) = 4 * Real.pi :=
  descartes_regular_polyhedron (V := 4) (E := 6) (F := 4) (p := 3) (q := 3)
    (by decide) (by decide) (by decide) (by decide)

/-- Cube / regular hexahedron (`V = 8, E = 12, F = 6, {4, 3}`): total angular defect is `4 * π`. -/
theorem platonic_cube_defect :
    (8 : ℝ) * (2 * Real.pi - 3 * ((4 - 2 : ℝ) * Real.pi / 4)) = 4 * Real.pi :=
  descartes_regular_polyhedron (V := 8) (E := 12) (F := 6) (p := 4) (q := 3)
    (by decide) (by decide) (by decide) (by decide)

/-- Regular octahedron (`V = 6, E = 12, F = 8, {3, 4}`): total angular defect is `4 * π`. -/
theorem platonic_octahedron_defect :
    (6 : ℝ) * (2 * Real.pi - 4 * ((3 - 2 : ℝ) * Real.pi / 3)) = 4 * Real.pi :=
  descartes_regular_polyhedron (V := 6) (E := 12) (F := 8) (p := 3) (q := 4)
    (by decide) (by decide) (by decide) (by decide)

/-- Regular dodecahedron (`V = 20, E = 30, F = 12, {5, 3}`): total angular defect is `4 * π`. -/
theorem platonic_dodecahedron_defect :
    (20 : ℝ) * (2 * Real.pi - 3 * ((5 - 2 : ℝ) * Real.pi / 5)) = 4 * Real.pi :=
  descartes_regular_polyhedron (V := 20) (E := 30) (F := 12) (p := 5) (q := 3)
    (by decide) (by decide) (by decide) (by decide)

/-- Regular icosahedron (`V = 12, E = 30, F = 20, {3, 5}`): total angular defect is `4 * π`. -/
theorem platonic_icosahedron_defect :
    (12 : ℝ) * (2 * Real.pi - 5 * ((3 - 2 : ℝ) * Real.pi / 3)) = 4 * Real.pi :=
  descartes_regular_polyhedron (V := 12) (E := 30) (F := 20) (p := 3) (q := 5)
    (by decide) (by decide) (by decide) (by decide)

end DescartesDefect

end
