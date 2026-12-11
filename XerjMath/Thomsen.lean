module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Thomsen's Theorem

This file formalizes **Thomsen's theorem** (`Q19779530`) in affine/Euclidean geometry over any
vector space `V` over a field `k`, and specializes it to the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`.

Given a non-degenerate triangle `A B C : V` and a starting point `P₁` on the affine line `BC`,
construct the 6-step parallel zig-zag:
1. `P₁P₂ ∥ AC` with `P₂` on line `AB`,
2. `P₂P₃ ∥ BC` with `P₃` on line `AC`,
3. `P₃P₄ ∥ AB` with `P₄` on line `BC`,
4. `P₄P₅ ∥ AC` with `P₅` on line `AB`,
5. `P₅P₆ ∥ BC` with `P₆` on line `AC`,
6. `P₆P₇ ∥ AB` with `P₇` on line `BC`.

Then `P₇ = P₁` (the 6-segment parallel path always closes up). Moreover, if
`P₁ = (1 - t) • B + t • C`, the vertices have explicit barycentric coordinates:
* `P₂ = t • A + (1 - t) • B`,
* `P₃ = t • A + (1 - t) • C`,
* `P₄ = t • B + (1 - t) • C`,
* `P₅ = (1 - t) • A + t • B`,
* `P₆ = (1 - t) • A + t • C`,
* `P₇ = (1 - t) • B + t • C = P₁`.

## Main Results

* `Thomsen.thomsen_barycentric`: explicit barycentric coordinates and closure `P₇ = P₁` for any
  6-step parallel path in a vector space over a field `k`.
* `Thomsen.thomsen_exists_unique`: existence and uniqueness of the 6-step parallel path and
  `P₇ = P₁` starting from any point `P₁` on line `BC`.
* `Thomsen.thomsen_euclidean`: specialization to `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace Thomsen

section VectorSpace

variable (k : Type*) {V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A triangle `A B C : V` is non-degenerate if `B - A` and `C - A` are linearly independent
over `k`. -/
def NonDegenerateTriangle (A B C : V) : Prop :=
  LinearIndependent k ![B - A, C - A]

/-- `P` lies on the affine line through `X` and `Y` if `P = (1 - t) • X + t • Y` for some
scalar `t : k`. -/
def OnLine (X Y P : V) : Prop :=
  ∃ t : k, P = (1 - t) • X + t • Y

/-- The segment `P Q` is parallel to `X Y` if `Q - P` is a scalar multiple of `Y - X`. -/
def Parallel (P Q X Y : V) : Prop :=
  ∃ s : k, Q - P = s • (Y - X)

/-- A 6-step Thomsen parallel path `(P₁, P₂, P₃, P₄, P₅, P₆, P₇)` for triangle `A B C`. -/
structure IsThomsenPath (A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇ : V) : Prop where
  p1_on_BC : OnLine k B C P₁
  p12_par_AC : Parallel k P₁ P₂ A C
  p2_on_AB : OnLine k A B P₂
  p23_par_BC : Parallel k P₂ P₃ B C
  p3_on_AC : OnLine k A C P₃
  p34_par_AB : Parallel k P₃ P₄ A B
  p4_on_BC : OnLine k B C P₄
  p45_par_AC : Parallel k P₄ P₅ A C
  p5_on_AB : OnLine k A B P₅
  p56_par_BC : Parallel k P₅ P₆ B C
  p6_on_AC : OnLine k A C P₆
  p67_par_AB : Parallel k P₆ P₇ A B
  p7_on_BC : OnLine k B C P₇

variable {k}

private lemma basis_coeff_eq_zero {A B C : V} (h : NonDegenerateTriangle k A B C)
    {a b : k} (hab : a • (B - A) + b • (C - A) = 0) : a = 0 ∧ b = 0 := by
  have hlin := (Fintype.linearIndependent_iff.mp h) ![a, b]
  have hsum : (∑ i : Fin 2, ![a, b] i • ![B - A, C - A] i) = 0 := by
    simpa [Fin.sum_univ_two] using hab
  have h0 := hlin hsum
  exact ⟨by simpa using h0 0, by simpa using h0 1⟩

private lemma step_BC_to_AB {A B C : V} (h : NonDegenerateTriangle k A B C) {t : k}
    {P Q : V} (hP : P = (1 - t) • B + t • C) (hQ : OnLine k A B Q) (hpar : Parallel k P Q A C) :
    Q = t • A + (1 - t) • B := by
  obtain ⟨u, rfl⟩ := hQ
  obtain ⟨s, hs⟩ := hpar
  have heq : (u - (1 - t)) • (B - A) + (-t - s) • (C - A) = 0 := by
    have h1 : ((1 - u) • A + u • B) - ((1 - t) • B + t • C) = s • (C - A) := by
      rw [← hP]; exact hs
    have h2 : (((1 - u) • A + u • B) - ((1 - t) • B + t • C)) - s • (C - A) = 0 :=
      sub_eq_zero.mpr h1
    rw [← h2]
    module
  obtain ⟨hu, _⟩ := basis_coeff_eq_zero h heq
  have hu' : u = 1 - t := sub_eq_zero.mp hu
  rw [hu']
  module

private lemma step_AB_to_AC {A B C : V} (h : NonDegenerateTriangle k A B C) {t : k}
    {Q R : V} (hQ : Q = t • A + (1 - t) • B) (hR : OnLine k A C R) (hpar : Parallel k Q R B C) :
    R = t • A + (1 - t) • C := by
  obtain ⟨u, rfl⟩ := hR
  obtain ⟨s, hs⟩ := hpar
  have heq : (s - (1 - t)) • (B - A) + (u - s) • (C - A) = 0 := by
    have h1 : ((1 - u) • A + u • C) - (t • A + (1 - t) • B) = s • (C - B) := by
      rw [← hQ]; exact hs
    have h2 : (((1 - u) • A + u • C) - (t • A + (1 - t) • B)) - s • (C - B) = 0 :=
      sub_eq_zero.mpr h1
    rw [← h2]
    module
  obtain ⟨hs_eq, hu_eq⟩ := basis_coeff_eq_zero h heq
  have hs' : s = 1 - t := sub_eq_zero.mp hs_eq
  have hu' : u = s := sub_eq_zero.mp hu_eq
  rw [hu', hs']
  module

private lemma step_AC_to_BC {A B C : V} (h : NonDegenerateTriangle k A B C) {t : k}
    {R S : V} (hR : R = t • A + (1 - t) • C) (hS : OnLine k B C S) (hpar : Parallel k R S A B) :
    S = t • B + (1 - t) • C := by
  obtain ⟨u, rfl⟩ := hS
  obtain ⟨s, hs⟩ := hpar
  have heq : ((1 - u) - s) • (B - A) + (u - (1 - t)) • (C - A) = 0 := by
    have h1 : ((1 - u) • B + u • C) - (t • A + (1 - t) • C) = s • (B - A) := by
      rw [← hR]; exact hs
    have h2 : (((1 - u) • B + u • C) - (t • A + (1 - t) • C)) - s • (B - A) = 0 :=
      sub_eq_zero.mpr h1
    rw [← h2]
    module
  obtain ⟨_, hu_eq⟩ := basis_coeff_eq_zero h heq
  have hu' : u = 1 - t := sub_eq_zero.mp hu_eq
  rw [hu']
  module

/-- **Thomsen's Theorem (Barycentric Coordinates & Closure)**:
In any vector space `V` over a field `k`, for any non-degenerate triangle `A B C` and any
6-step Thomsen parallel path `(P₁, P₂, P₃, P₄, P₅, P₆, P₇)` with `P₁ = (1 - t) • B + t • C`,
the intermediate points have exact barycentric coordinates and `P₇ = P₁`. -/
theorem thomsen_barycentric {A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇ : V}
    (h : NonDegenerateTriangle k A B C) (hp : IsThomsenPath k A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇)
    {t : k} (ht : P₁ = (1 - t) • B + t • C) :
    P₂ = t • A + (1 - t) • B ∧
    P₃ = t • A + (1 - t) • C ∧
    P₄ = t • B + (1 - t) • C ∧
    P₅ = (1 - t) • A + t • B ∧
    P₆ = (1 - t) • A + t • C ∧
    P₇ = P₁ := by
  have h2 : P₂ = t • A + (1 - t) • B := step_BC_to_AB h ht hp.p2_on_AB hp.p12_par_AC
  have h3 : P₃ = t • A + (1 - t) • C := step_AB_to_AC h h2 hp.p3_on_AC hp.p23_par_BC
  have h4 : P₄ = t • B + (1 - t) • C := step_AC_to_BC h h3 hp.p4_on_BC hp.p34_par_AB
  have h4' : P₄ = (1 - (1 - t)) • B + (1 - t) • C := by rw [h4]; module
  have h5 : P₅ = (1 - t) • A + t • B := by
    have := step_BC_to_AB h h4' hp.p5_on_AB hp.p45_par_AC
    rw [this]; module
  have h6 : P₆ = (1 - t) • A + t • C := by
    have h5' : P₅ = (1 - t) • A + (1 - (1 - t)) • B := by rw [h5]; module
    have := step_AB_to_AC h h5' hp.p6_on_AC hp.p56_par_BC
    rw [this]; module
  have h7 : P₇ = P₁ := by
    have h6' : P₆ = (1 - t) • A + (1 - (1 - t)) • C := by rw [h6]; module
    have := step_AC_to_BC h h6' hp.p7_on_BC hp.p67_par_AB
    rw [this, ht]; module
  exact ⟨h2, h3, h4, h5, h6, h7⟩

/-- **Thomsen's Theorem (Closure)**:
Every 6-step Thomsen parallel path on a non-degenerate triangle closes up (`P₇ = P₁`). -/
theorem thomsen {A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇ : V}
    (h : NonDegenerateTriangle k A B C) (hp : IsThomsenPath k A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇) :
    P₇ = P₁ := by
  obtain ⟨t, ht⟩ := hp.p1_on_BC
  exact (thomsen_barycentric h hp ht).2.2.2.2.2

/-- **Existence and Uniqueness of the Thomsen Path**:
For any starting point `P₁` on line `BC` of a non-degenerate triangle `A B C`, there exists a
unique 6-step Thomsen parallel path `(P₁, P₂, P₃, P₄, P₅, P₆, P₇)`, and it satisfies `P₇ = P₁`. -/
theorem thomsen_exists_unique {A B C P₁ : V} (h : NonDegenerateTriangle k A B C)
    (hP₁ : OnLine k B C P₁) :
    ∃! x : V × V × V × V × V × V,
      IsThomsenPath k A B C P₁ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 ∧
      x.2.2.2.2.2 = P₁ := by
  obtain ⟨t, ht⟩ := hP₁
  refine ⟨(t • A + (1 - t) • B, t • A + (1 - t) • C, t • B + (1 - t) • C,
      (1 - t) • A + t • B, (1 - t) • A + t • C, P₁), ⟨?_, rfl⟩, ?_⟩
  · refine ⟨⟨t, ht⟩, ?_, ⟨1 - t, by module⟩, ?_, ⟨1 - t, by module⟩, ?_, ⟨1 - t, by module⟩,
      ?_, ⟨t, by module⟩, ?_, ⟨t, by module⟩, ?_, ⟨t, ht⟩⟩
    · exact ⟨-t, by rw [ht]; module⟩
    · exact ⟨1 - t, by module⟩
    · exact ⟨t, by module⟩
    · exact ⟨-(1 - t), by module⟩
    · exact ⟨t, by module⟩
    · exact ⟨1 - t, by rw [ht]; module⟩
  · rintro ⟨P₂, P₃, P₄, P₅, P₆, P₇⟩ ⟨hp, _⟩
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := thomsen_barycentric h hp ht
    subst h2 h3 h4 h5 h6 h7
    rfl

end VectorSpace

section Euclidean

/-- **Thomsen's Theorem in the Euclidean Plane `EuclideanSpace ℝ (Fin 2)`**:
If `A B C` are affinely independent in `ℝ²` and `(P₁, ..., P₇)` is a 6-step Thomsen parallel
path, then `P₇ = P₁`. -/
theorem thomsen_euclidean {A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇ : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C])
    (hp : IsThomsenPath ℝ A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇) :
    P₇ = P₁ := by
  have hnd : NonDegenerateTriangle ℝ A B C := by
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] 0).mp h
    let e : {i : Fin 3 // i ≠ 0} ≃ Fin 2 :=
      ⟨fun i => ⟨i.1 - 1, by omega⟩, fun j => ⟨j.succ, Fin.succ_ne_zero j⟩,
        fun ⟨i, hi⟩ => by ext; simp; omega, fun j => by ext; simp⟩
    have hli' : LinearIndependent ℝ (fun j : Fin 2 => ![B - A, C - A] j) := by
      have hcomp := hli.comp (fun j : Fin 2 => e.symm j) e.symm.injective
      convert hcomp using 1
      ext j
      fin_cases j <;> rfl
    exact hli'
  exact thomsen hnd hp

end Euclidean

end Thomsen
