module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maxwell's Theorem (Geometry)

This file formalizes **Maxwell's theorem in geometry** (`Q6796056`), named after James Clerk
Maxwell (1864, in connection with reciprocal force diagrams):

Given two triangles `ABC` and `A'B'C'` in the Euclidean plane `ℝ²` and a point `P` such that
the sides of `A'B'C'` are parallel to the cevians from `P` to `A, B, C` (`B'C' ∥ AP`,
`C'A' ∥ BP`, and `A'B' ∥ CP`), the three lines through `A'` parallel to `BC`, through `B'`
parallel to `CA`, and through `C'` parallel to `AB` are concurrent at a point `P'`.
Moreover, the relationship is reciprocal between `(ABC, P)` and `(A'B'C', P')`.

## Main Definitions

* `MaxwellGeometry.Plane`: `EuclideanSpace ℝ (Fin 2)`.
* `MaxwellGeometry.cross2D`: 2D cross product (determinant) `u 0 * v 1 - u 1 * v 0`.
* `MaxwellGeometry.Parallel`: two vectors `u, v` are parallel (`cross2D u v = 0`).
* `MaxwellGeometry.OnParallelLine Q u X`: `X` lies on the line through `Q` in direction `u`
  (`cross2D (X - Q) u = 0`).

## Main Results

* `MaxwellGeometry.maxwell_identity`: the fundamental 6-point determinant identity
  `cross2D (C - B) A' + cross2D (A - C) B' + cross2D (B - A) C' =
   cross2D (A - P) (B' - C') + cross2D (B - P) (C' - A') + cross2D (C - P) (A' - B')`.
* `MaxwellGeometry.maxwell_theorem`: **Maxwell's theorem** (unique concurrency point `P'`).
* `MaxwellGeometry.maxwell_theorem_parametric`: parametric form `P' = A' + t₁ • (C - B) = ...`.
* `MaxwellGeometry.maxwell_theorem_reciprocal`: reciprocal symmetry between `(ABC, P)` and
  `(A'B'C', P')`.
-/

public section

namespace MaxwellGeometry

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The 2D cross product (signed area determinant) of two vectors in `ℝ²`. -/
def cross2D (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Two vectors in `ℝ²` are parallel if their 2D cross product vanishes. -/
def Parallel (u v : Plane) : Prop :=
  cross2D u v = 0

/-- `X` lies on the line through `Q` parallel to `u`. -/
def OnParallelLine (Q u X : Plane) : Prop :=
  cross2D (X - Q) u = 0

lemma parallel_of_smul_left {u v : Plane} {r : ℝ} (h : u = r • v) : Parallel u v := by
  simp [Parallel, cross2D, h]
  ring

lemma parallel_of_smul_right {u v : Plane} {r : ℝ} (h : v = r • u) : Parallel u v := by
  simp [Parallel, cross2D, h]
  ring

lemma onParallelLine_of_exists_smul {Q u X : Plane} (h : ∃ t : ℝ, X = Q + t • u) :
    OnParallelLine Q u X := by
  obtain ⟨t, rfl⟩ := h
  simp [OnParallelLine, cross2D]
  ring

lemma onParallelLine_iff_exists_smul {Q u X : Plane} (hu : u ≠ 0) :
    OnParallelLine Q u X ↔ ∃ t : ℝ, X = Q + t • u := by
  refine ⟨fun h => ?_, onParallelLine_of_exists_smul⟩
  have hcross : (X 0 - Q 0) * u 1 - (X 1 - Q 1) * u 0 = 0 := h
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨(X 0 - Q 0) / u 0, ?_⟩
    ext i
    fin_cases i
    · change X 0 = Q 0 + ((X 0 - Q 0) / u 0) * u 0
      field_simp [hu0]; ring
    · change X 1 = Q 1 + ((X 0 - Q 0) / u 0) * u 1
      apply mul_right_cancel₀ hu0
      field_simp [hu0]; linarith
  · push Not at hu0
    have hu1 : u 1 ≠ 0 := by
      intro hu1
      apply hu
      ext i
      fin_cases i <;> assumption
    refine ⟨(X 1 - Q 1) / u 1, ?_⟩
    ext i
    fin_cases i
    · change X 0 = Q 0 + ((X 1 - Q 1) / u 1) * u 0
      rw [hu0, mul_zero, add_zero]
      rw [hu0] at hcross
      apply mul_right_cancel₀ hu1
      linarith
    · change X 1 = Q 1 + ((X 1 - Q 1) / u 1) * u 1
      field_simp [hu1]; ring

/-- **Maxwell's Determinant Identity**:
For any seven points `A, B, C, A', B', C', P` in `ℝ²`,
`cross2D (C - B) A' + cross2D (A - C) B' + cross2D (B - A) C' =
 cross2D (A - P) (B' - C') + cross2D (B - P) (C' - A') + cross2D (C - P) (A' - B')`. -/
theorem maxwell_identity (A B C A' B' C' P : Plane) :
    cross2D (C - B) A' + cross2D (A - C) B' + cross2D (B - A) C' =
    cross2D (A - P) (B' - C') + cross2D (B - P) (C' - A') + cross2D (C - P) (A' - B') := by
  simp only [cross2D, PiLp.sub_apply]
  ring

private lemma cross2D_sides_ne_zero {A B C : Plane}
    (hABC : cross2D (B - A) (C - A) ≠ 0) :
    cross2D (C - B) (A - C) ≠ 0 := by
  intro h
  apply hABC
  simp only [cross2D, PiLp.sub_apply] at h ⊢
  linarith

/-- Two non-parallel lines in `ℝ²` intersect at a unique point. -/
private lemma existsUnique_intersection {Q₁ u₁ Q₂ u₂ : Plane} (h : cross2D u₁ u₂ ≠ 0) :
    ∃! X : Plane, OnParallelLine Q₁ u₁ X ∧ OnParallelLine Q₂ u₂ X := by
  let d : ℝ := cross2D u₁ u₂
  let r₁ : ℝ := cross2D u₁ Q₁
  let r₂ : ℝ := cross2D u₂ Q₂
  let X : Plane := !₂[(u₂ 0 * r₁ - u₁ 0 * r₂) / d, (u₂ 1 * r₁ - u₁ 1 * r₂) / d]
  have hX1 : OnParallelLine Q₁ u₁ X := by
    simp only [OnParallelLine, cross2D, PiLp.sub_apply]
    change ((u₂ 0 * r₁ - u₁ 0 * r₂) / d - Q₁ 0) * u₁ 1 -
      ((u₂ 1 * r₁ - u₁ 1 * r₂) / d - Q₁ 1) * u₁ 0 = 0
    apply mul_right_cancel₀ h
    calc (((u₂ 0 * r₁ - u₁ 0 * r₂) / d - Q₁ 0) * u₁ 1 -
          ((u₂ 1 * r₁ - u₁ 1 * r₂) / d - Q₁ 1) * u₁ 0) * d
        = ((u₂ 0 * r₁ - u₁ 0 * r₂) / d * d - Q₁ 0 * d) * u₁ 1 -
          ((u₂ 1 * r₁ - u₁ 1 * r₂) / d * d - Q₁ 1 * d) * u₁ 0 := by ring
      _ = ((u₂ 0 * r₁ - u₁ 0 * r₂) - Q₁ 0 * d) * u₁ 1 -
          ((u₂ 1 * r₁ - u₁ 1 * r₂) - Q₁ 1 * d) * u₁ 0 := by
          rw [div_mul_cancel₀ _ h, div_mul_cancel₀ _ h]
      _ = 0 := by dsimp only [d, r₁, r₂, cross2D]; ring
      _ = 0 * d := (zero_mul d).symm
  have hX2 : OnParallelLine Q₂ u₂ X := by
    simp only [OnParallelLine, cross2D, PiLp.sub_apply]
    change ((u₂ 0 * r₁ - u₁ 0 * r₂) / d - Q₂ 0) * u₂ 1 -
      ((u₂ 1 * r₁ - u₁ 1 * r₂) / d - Q₂ 1) * u₂ 0 = 0
    apply mul_right_cancel₀ h
    calc (((u₂ 0 * r₁ - u₁ 0 * r₂) / d - Q₂ 0) * u₂ 1 -
          ((u₂ 1 * r₁ - u₁ 1 * r₂) / d - Q₂ 1) * u₂ 0) * d
        = ((u₂ 0 * r₁ - u₁ 0 * r₂) / d * d - Q₂ 0 * d) * u₂ 1 -
          ((u₂ 1 * r₁ - u₁ 1 * r₂) / d * d - Q₂ 1 * d) * u₂ 0 := by ring
      _ = ((u₂ 0 * r₁ - u₁ 0 * r₂) - Q₂ 0 * d) * u₂ 1 -
          ((u₂ 1 * r₁ - u₁ 1 * r₂) - Q₂ 1 * d) * u₂ 0 := by
          rw [div_mul_cancel₀ _ h, div_mul_cancel₀ _ h]
      _ = 0 := by dsimp only [d, r₁, r₂, cross2D]; ring
      _ = 0 * d := (zero_mul d).symm
  refine ⟨X, ⟨hX1, hX2⟩, fun Y ⟨hY1, hY2⟩ => ?_⟩
  have h1 : cross2D (Y - X) u₁ = 0 := by
    have h1a : cross2D (Y - Q₁) u₁ = 0 := hY1
    have h1b : cross2D (X - Q₁) u₁ = 0 := hX1
    simp only [cross2D, PiLp.sub_apply] at h1a h1b ⊢
    linarith
  have h2 : cross2D (Y - X) u₂ = 0 := by
    have h2a : cross2D (Y - Q₂) u₂ = 0 := hY2
    have h2b : cross2D (X - Q₂) u₂ = 0 := hX2
    simp only [cross2D, PiLp.sub_apply] at h2a h2b ⊢
    linarith
  ext i
  fin_cases i
  · change Y 0 = X 0
    apply mul_right_cancel₀ h
    simp only [cross2D, PiLp.sub_apply] at h1 h2 ⊢
    linear_combination u₁ 0 * h2 - u₂ 0 * h1
  · change Y 1 = X 1
    apply mul_right_cancel₀ h
    simp only [cross2D, PiLp.sub_apply] at h1 h2 ⊢
    linear_combination u₁ 1 * h2 - u₂ 1 * h1

/-- **Maxwell's Theorem (Geometry)**:
Given a non-degenerate triangle `A B C` (`cross2D (B - A) (C - A) ≠ 0`), another triangle
`A' B' C'`, and a point `P` such that `B'C' ∥ AP`, `C'A' ∥ BP`, and `A'B' ∥ CP`, the three
lines through `A'` parallel to `BC`, through `B'` parallel to `CA`, and through `C'` parallel
to `AB` are concurrent at a unique point `P'`. -/
theorem maxwell_theorem {A B C A' B' C' P : Plane}
    (hABC : cross2D (B - A) (C - A) ≠ 0)
    (hA : Parallel (C' - B') (P - A))
    (hB : Parallel (A' - C') (P - B))
    (hC : Parallel (B' - A') (P - C)) :
    ∃! P' : Plane,
      OnParallelLine A' (C - B) P' ∧
      OnParallelLine B' (A - C) P' ∧
      OnParallelLine C' (B - A) P' := by
  have hdir : cross2D (C - B) (A - C) ≠ 0 := cross2D_sides_ne_zero hABC
  obtain ⟨P', ⟨h1, h2⟩, huniq⟩ := existsUnique_intersection (Q₁ := A') (Q₂ := B') hdir
  have hA' : cross2D (A - P) (B' - C') = 0 := by
    have h0 : cross2D (C' - B') (P - A) = 0 := hA
    simp only [cross2D, PiLp.sub_apply] at h0 ⊢; linarith
  have hB' : cross2D (B - P) (C' - A') = 0 := by
    have h0 : cross2D (A' - C') (P - B) = 0 := hB
    simp only [cross2D, PiLp.sub_apply] at h0 ⊢; linarith
  have hC' : cross2D (C - P) (A' - B') = 0 := by
    have h0 : cross2D (B' - A') (P - C) = 0 := hC
    simp only [cross2D, PiLp.sub_apply] at h0 ⊢; linarith
  have hid := maxwell_identity A B C A' B' C' P
  rw [hA', hB', hC', add_zero, add_zero] at hid
  have h3 : OnParallelLine C' (B - A) P' := by
    have h1' : cross2D (C - B) (P' - A') = 0 := by
      have h0 : cross2D (P' - A') (C - B) = 0 := h1
      simp only [cross2D] at h0 ⊢; linarith
    have h2' : cross2D (A - C) (P' - B') = 0 := by
      have h0 : cross2D (P' - B') (A - C) = 0 := h2
      simp only [cross2D] at h0 ⊢; linarith
    have hsum : cross2D (C - B) (P' - A') + cross2D (A - C) (P' - B') +
        cross2D (B - A) (P' - C') =
        -(cross2D (C - B) A' + cross2D (A - C) B' + cross2D (B - A) C') := by
      simp only [cross2D, PiLp.sub_apply]; ring
    rw [h1', h2', hid, zero_add, zero_add, neg_zero] at hsum
    have h0 : cross2D (B - A) (P' - C') = 0 := hsum
    simp only [OnParallelLine, cross2D] at h0 ⊢; linarith
  exact ⟨P', ⟨h1, h2, h3⟩, fun Y ⟨hY1, hY2, _⟩ => huniq Y ⟨hY1, hY2⟩⟩

/-- **Maxwell's Theorem (Parametric Form)**:
Under the hypotheses of `maxwell_theorem`, there exists a unique point `P'` and scalars
`t₁, t₂, t₃ : ℝ` such that `P' = A' + t₁ • (C - B) = B' + t₂ • (A - C) = C' + t₃ • (B - A)`. -/
theorem maxwell_theorem_parametric {A B C A' B' C' P : Plane}
    (hABC : cross2D (B - A) (C - A) ≠ 0)
    (hA : Parallel (C' - B') (P - A))
    (hB : Parallel (A' - C') (P - B))
    (hC : Parallel (B' - A') (P - C)) :
    ∃! P' : Plane,
      (∃ t₁ : ℝ, P' = A' + t₁ • (C - B)) ∧
      (∃ t₂ : ℝ, P' = B' + t₂ • (A - C)) ∧
      (∃ t₃ : ℝ, P' = C' + t₃ • (B - A)) := by
  have hBC : C - B ≠ 0 := by
    intro h0; apply hABC
    have heq : C = B := sub_eq_zero.mp h0
    subst heq; simp only [cross2D, PiLp.sub_apply]; ring
  have hCA : A - C ≠ 0 := by
    intro h0; apply hABC
    have heq : A = C := sub_eq_zero.mp h0
    subst heq; simp only [cross2D, PiLp.sub_apply]; ring
  have hAB : B - A ≠ 0 := by
    intro h0; apply hABC
    have heq : B = A := sub_eq_zero.mp h0
    subst heq; simp only [cross2D, PiLp.sub_apply]; ring
  obtain ⟨P', hP', huniq⟩ := maxwell_theorem hABC hA hB hC
  refine ⟨P', ?_, fun Y hY => huniq Y ?_⟩
  · exact ⟨(onParallelLine_iff_exists_smul hBC).mp hP'.1,
      (onParallelLine_iff_exists_smul hCA).mp hP'.2.1,
      (onParallelLine_iff_exists_smul hAB).mp hP'.2.2⟩
  · exact ⟨(onParallelLine_iff_exists_smul hBC).mpr hY.1,
      (onParallelLine_iff_exists_smul hCA).mpr hY.2.1,
      (onParallelLine_iff_exists_smul hAB).mpr hY.2.2⟩

/-- **Reciprocal Symmetry of Maxwell's Theorem**:
If both `ABC` and `A'B'C'` are non-degenerate, then `P'` is the unique concurrency point
for the lines through `A', B', C'` parallel to `BC, CA, AB`, and reciprocally `P` is the
unique concurrency point for the lines through `A, B, C` parallel to `B'C', C'A', A'B'`. -/
theorem maxwell_theorem_reciprocal {A B C A' B' C' P : Plane}
    (hABC : cross2D (B - A) (C - A) ≠ 0)
    (hA'B'C' : cross2D (B' - A') (C' - A') ≠ 0)
    (hA : Parallel (C' - B') (P - A))
    (hB : Parallel (A' - C') (P - B))
    (hC : Parallel (B' - A') (P - C)) :
    ∃! P' : Plane,
      (OnParallelLine A' (C - B) P' ∧
       OnParallelLine B' (A - C) P' ∧
       OnParallelLine C' (B - A) P') ∧
      (∀ Q : Plane,
        (OnParallelLine A (C' - B') Q ∧
         OnParallelLine B (A' - C') Q ∧
         OnParallelLine C (B' - A') Q) ↔ Q = P) := by
  obtain ⟨P', hP', huniq⟩ := maxwell_theorem hABC hA hB hC
  have hP_lines : OnParallelLine A (C' - B') P ∧
      OnParallelLine B (A' - C') P ∧
      OnParallelLine C (B' - A') P := by
    refine ⟨?_, ?_, ?_⟩
    · have h0 : cross2D (C' - B') (P - A) = 0 := hA
      simp only [OnParallelLine, cross2D] at h0 ⊢; linarith
    · have h0 : cross2D (A' - C') (P - B) = 0 := hB
      simp only [OnParallelLine, cross2D] at h0 ⊢; linarith
    · have h0 : cross2D (B' - A') (P - C) = 0 := hC
      simp only [OnParallelLine, cross2D] at h0 ⊢; linarith
  have hP_rec : ∀ Q : Plane,
      (OnParallelLine A (C' - B') Q ∧
       OnParallelLine B (A' - C') Q ∧
       OnParallelLine C (B' - A') Q) ↔ Q = P := by
    intro Q
    constructor
    · intro hQ
      have hdir' : cross2D (C' - B') (A' - C') ≠ 0 := cross2D_sides_ne_zero hA'B'C'
      obtain ⟨_, _, huniq'⟩ := existsUnique_intersection (Q₁ := A) (Q₂ := B) hdir'
      exact (huniq' Q ⟨hQ.1, hQ.2.1⟩).trans (huniq' P ⟨hP_lines.1, hP_lines.2.1⟩).symm
    · rintro rfl; exact hP_lines
  exact ⟨P', ⟨hP', hP_rec⟩, fun Y ⟨hY, _⟩ => huniq Y hY⟩

end MaxwellGeometry
