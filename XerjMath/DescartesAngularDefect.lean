module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Descartes's Theorem on Total Angular Defect

This file formalizes Descartes's theorem on the total angular defect of a polyhedron:
for a combinatorial polyhedron with Euler characteristic `χ = V - E + F`, polygonal faces
having `k_f` sides (`∑ f, k_f = 2 * E`), and interior face angles at each face `f` summing
to `(k_f - 2) * π`, the total angular defect `∑ v, (2 * π - ∑ c at v, θ_c)` equals
`2 * π * χ`. In particular, for a convex polyhedron (`V - E + F = 2`), the total angular
defect is `4 * π`.
-/

public section

namespace DescartesAngularDefect

open scoped BigOperators

/-- A combinatorial polyhedron with finite vertex set `V`, face set `F`, and corner
(face-vertex incidence) set `C`, together with interior angles at each corner. -/
structure CombinatorialPolyhedron where
  /-- Vertex set. -/
  V : Type*
  /-- Face set. -/
  F : Type*
  /-- Corner (vertex-face incidence) set. -/
  C : Type*
  [fintypeV : Fintype V]
  [fintypeF : Fintype F]
  [fintypeC : Fintype C]
  [decV : DecidableEq V]
  [decF : DecidableEq F]
  /-- Number of edges. -/
  numEdges : ℕ
  /-- Vertex incident to a corner. -/
  vertexOf : C → V
  /-- Face containing a corner. -/
  faceOf : C → F
  /-- Interior angle at a corner. -/
  angle : C → ℝ
  /-- Handshaking / face-degree sum identity: the total number of corners equals `2 * E`. -/
  card_corners_eq_two_mul_edges : Fintype.card C = 2 * numEdges
  /-- Polygon interior angle sum: the angles at corners of face `f` sum to `(deg(f) - 2) * π`. -/
  face_angle_sum : ∀ f : F,
    ∑ c ∈ Finset.univ.filter (fun c => faceOf c = f), angle c =
      (((Finset.univ.filter (fun c => faceOf c = f)).card : ℝ) - 2) * Real.pi

attribute [instance] CombinatorialPolyhedron.fintypeV CombinatorialPolyhedron.fintypeF
  CombinatorialPolyhedron.fintypeC CombinatorialPolyhedron.decV CombinatorialPolyhedron.decF

/-- The angular defect at a vertex `v` of a combinatorial polyhedron `P`, defined as
`2 * π` minus the sum of all interior face angles meeting at `v`. -/
noncomputable def angularDefect (P : CombinatorialPolyhedron) (v : P.V) : ℝ :=
  2 * Real.pi - ∑ c ∈ Finset.univ.filter (fun c => P.vertexOf c = v), P.angle c

/-- The total angular defect of a combinatorial polyhedron `P`, summed over all vertices. -/
noncomputable def totalAngularDefect (P : CombinatorialPolyhedron) : ℝ :=
  ∑ v : P.V, angularDefect P v

/-- General **Descartes's theorem** relating total angular defect to the Euler characteristic
`V - E + F`: `totalAngularDefect P = 2 * π * (V - E + F)`. -/
theorem descartes_euler_characteristic (P : CombinatorialPolyhedron) :
    totalAngularDefect P =
      2 * Real.pi * ((Fintype.card P.V : ℝ) - (P.numEdges : ℝ) + (Fintype.card P.F : ℝ)) := by
  have hsum_v :
      ∑ v : P.V, ∑ c ∈ Finset.univ.filter (fun c => P.vertexOf c = v), P.angle c =
        ∑ c : P.C, P.angle c := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset P.C) P.vertexOf P.angle]
  have hsum_f :
      ∑ f : P.F, ∑ c ∈ Finset.univ.filter (fun c => P.faceOf c = f), P.angle c =
        ∑ c : P.C, P.angle c := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset P.C) P.faceOf P.angle]
  have hcard_f :
      ∑ f : P.F, ((Finset.univ.filter (fun c => P.faceOf c = f)).card : ℝ) =
        (Fintype.card P.C : ℝ) := by
    have hnat : ∑ f : P.F, (Finset.univ.filter (fun c => P.faceOf c = f)).card = Fintype.card P.C := by
      simpa using (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset P.C)
        (Finset.univ : Finset P.F) P.faceOf)
    exact_mod_cast hnat
  have hC : (Fintype.card P.C : ℝ) = 2 * (P.numEdges : ℝ) := by
    exact_mod_cast P.card_corners_eq_two_mul_edges
  have htotal_angles : ∑ c : P.C, P.angle c =
      (2 * (P.numEdges : ℝ) - 2 * (Fintype.card P.F : ℝ)) * Real.pi := by
    rw [← hsum_f]
    simp_rw [P.face_angle_sum, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hcard_f, hC]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  unfold totalAngularDefect angularDefect
  rw [Finset.sum_sub_distrib, hsum_v, htotal_angles]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Descartes's theorem on total angular defect**: for any combinatorial polyhedron satisfying
Euler's formula `V - E + F = 2`, the total angular defect equals `4 * π`. -/
theorem descartes_total_angular_defect (P : CombinatorialPolyhedron)
    (heuler : (Fintype.card P.V : ℤ) - (P.numEdges : ℤ) + (Fintype.card P.F : ℤ) = 2) :
    totalAngularDefect P = 4 * Real.pi := by
  rw [descartes_euler_characteristic]
  have hreal : (Fintype.card P.V : ℝ) - (P.numEdges : ℝ) + (Fintype.card P.F : ℝ) = 2 := by
    exact_mod_cast heuler
  rw [hreal]
  ring

end DescartesAngularDefect
