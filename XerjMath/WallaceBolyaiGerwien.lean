module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wallace-Bolyai-Gerwien theorem

This file proves the Wallace-Bolyai-Gerwien theorem (`Q834211`): two planar polygons
(represented as finite unions of non-degenerate triangles with pairwise disjoint interiors)
are equidecomposable (scissors-congruent via Euclidean rigid motions) if and only if they have
the same total area.

Main declarations:
* `WallaceBolyaiGerwien.Triangle`: non-degenerate triangle in `ℝ × ℝ`.
* `WallaceBolyaiGerwien.RigidMotion`: 2D Euclidean rigid motion (isometry of `ℝ × ℝ`).
* `WallaceBolyaiGerwien.Polygon`: finite collection of triangles with pairwise disjoint interiors.
* `WallaceBolyaiGerwien.Equidecomposable`: scissors congruence relation on `Polygon`.
* `WallaceBolyaiGerwien.equidecomposable_area_eq`: equidecomposable polygons have equal area.
* `WallaceBolyaiGerwien.wallace_bolyai_gerwien`:
  `Equidecomposable P Q ↔ P.area = Q.area`.
-/

namespace WallaceBolyaiGerwien

@[expose] public section
noncomputable section

open MeasureTheory

/-! ### 1. Planar triangles and signed area -/

/-- 2D determinant of two vectors in `ℝ × ℝ`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

lemma det2_self (u : ℝ × ℝ) : det2 u u = 0 := by
  unfold det2; ring

lemma det2_antisymm (u v : ℝ × ℝ) : det2 u v = -det2 v u := by
  unfold det2; ring

/-- Signed area of triangle `(A, B, C)` in `ℝ × ℝ`. -/
def signedTriArea (A B C : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * det2 (B - A) (C - A)

/-- Unsigned area of triangle `(A, B, C)` in `ℝ × ℝ`. -/
def triArea (A B C : ℝ × ℝ) : ℝ :=
  |signedTriArea A B C|

lemma triArea_nonneg (A B C : ℝ × ℝ) : 0 ≤ triArea A B C := abs_nonneg _

lemma triArea_cycle (A B C : ℝ × ℝ) : triArea B C A = triArea A B C := by
  unfold triArea signedTriArea det2
  have h : (C.1 - B.1) * (A.2 - B.2) - (C.2 - B.2) * (A.1 - B.1) =
      (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := by ring
  simp only [Prod.fst_sub, Prod.snd_sub, h]

lemma triArea_swap (A B C : ℝ × ℝ) : triArea A C B = triArea A B C := by
  unfold triArea signedTriArea det2
  have h : (C.1 - A.1) * (B.2 - A.2) - (C.2 - A.2) * (B.1 - A.1) =
      -((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) := by ring
  simp only [Prod.fst_sub, Prod.snd_sub, h, mul_neg, abs_neg]

/-- A non-degenerate triangle in `ℝ × ℝ`. -/
@[ext] structure Triangle where
  A : ℝ × ℝ
  B : ℝ × ℝ
  C : ℝ × ℝ
  area_pos : 0 < triArea A B C

/-- Area of a `Triangle`. -/
def Triangle.area (T : Triangle) : ℝ := triArea T.A T.B T.C

lemma Triangle.area_pos' (T : Triangle) : 0 < T.area := T.area_pos

/-- Closed triangular region (convex hull of its three vertices). -/
def Triangle.closedSet (T : Triangle) : Set (ℝ × ℝ) :=
  {p | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
    p = α • T.A + β • T.B + γ • T.C}

/-- Open interior of a `Triangle` (strictly positive barycentric coordinates). -/
def Triangle.interior (T : Triangle) : Set (ℝ × ℝ) :=
  {p | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
    p = α • T.A + β • T.B + γ • T.C}

lemma Triangle.interior_subset_closedSet (T : Triangle) : T.interior ⊆ T.closedSet := by
  rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
  exact ⟨α, β, γ, hα.le, hβ.le, hγ.le, hsum, hp⟩

lemma Triangle.interior_nonempty (T : Triangle) : T.interior.Nonempty :=
  ⟨(1 / 3 : ℝ) • T.A + (1 / 3 : ℝ) • T.B + (1 / 3 : ℝ) • T.C,
    1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

/-- Rotate vertices of a triangle cyclically `(A, B, C) ↦ (B, C, A)`. -/
def Triangle.rotLeft (T : Triangle) : Triangle where
  A := T.B
  B := T.C
  C := T.A
  area_pos := by rw [triArea_cycle]; exact T.area_pos

lemma Triangle.rotLeft_closedSet (T : Triangle) : T.rotLeft.closedSet = T.closedSet := by
  ext p
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
    refine ⟨γ, α, β, hγ, hα, hβ, by linarith, ?_⟩
    rw [hp]; dsimp [Triangle.rotLeft]; ext <;> simp <;> ring
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
    refine ⟨β, γ, α, hβ, hγ, hα, by linarith, ?_⟩
    rw [hp]; dsimp [Triangle.rotLeft]; ext <;> simp <;> ring

lemma Triangle.rotLeft_interior (T : Triangle) : T.rotLeft.interior = T.interior := by
  ext p
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
    refine ⟨γ, α, β, hγ, hα, hβ, by linarith, ?_⟩
    rw [hp]; dsimp [Triangle.rotLeft]; ext <;> simp <;> ring
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
    refine ⟨β, γ, α, hβ, hγ, hα, by linarith, ?_⟩
    rw [hp]; dsimp [Triangle.rotLeft]; ext <;> simp <;> ring

/-! ### 2. 2D Euclidean rigid motions -/

/-- A Euclidean rigid motion (isometry) of `ℝ × ℝ`. -/
structure RigidMotion where
  c : ℝ
  s : ℝ
  σ : ℝ
  tx : ℝ
  ty : ℝ
  hc : c ^ 2 + s ^ 2 = 1
  hσ : σ = 1 ∨ σ = -1

/-- Apply a rigid motion to a point in `ℝ × ℝ`. -/
def RigidMotion.apply (g : RigidMotion) (p : ℝ × ℝ) : ℝ × ℝ :=
  (g.c * p.1 - g.s * p.2 + g.tx, g.σ * (g.s * p.1 + g.c * p.2) + g.ty)

lemma RigidMotion.sq_σ (g : RigidMotion) : g.σ ^ 2 = 1 := by
  rcases g.hσ with h | h <;> rw [h] <;> norm_num

/-- Identity rigid motion. -/
def RigidMotion.id : RigidMotion where
  c := 1
  s := 0
  σ := 1
  tx := 0
  ty := 0
  hc := by norm_num
  hσ := Or.inl rfl

@[simp]
lemma RigidMotion.apply_id (p : ℝ × ℝ) : RigidMotion.id.apply p = p := by
  ext <;> simp [RigidMotion.apply, RigidMotion.id]

/-- Pure translation by `(dx, dy)`. -/
def RigidMotion.trans (dx dy : ℝ) : RigidMotion where
  c := 1
  s := 0
  σ := 1
  tx := dx
  ty := dy
  hc := by norm_num
  hσ := Or.inl rfl

@[simp]
lemma RigidMotion.apply_trans (dx dy : ℝ) (p : ℝ × ℝ) :
    (RigidMotion.trans dx dy).apply p = (p.1 + dx, p.2 + dy) := by
  ext <;> simp [RigidMotion.apply, RigidMotion.trans]

/-- 180-degree rotation (half-turn) around point `O`. -/
def RigidMotion.halfTurn (O : ℝ × ℝ) : RigidMotion where
  c := -1
  s := 0
  σ := 1
  tx := 2 * O.1
  ty := 2 * O.2
  hc := by norm_num
  hσ := Or.inl rfl

@[simp]
lemma RigidMotion.apply_halfTurn (O p : ℝ × ℝ) :
    (RigidMotion.halfTurn O).apply p = (2 * O.1 - p.1, 2 * O.2 - p.2) := by
  ext <;> simp [RigidMotion.apply, RigidMotion.halfTurn] <;> ring

/-- Composition of two rigid motions. -/
def RigidMotion.comp (g₁ g₂ : RigidMotion) : RigidMotion where
  c := g₁.c * g₂.c - g₂.σ * g₁.s * g₂.s
  s := g₁.c * g₂.s + g₂.σ * g₁.s * g₂.c
  σ := g₁.σ * g₂.σ
  tx := g₁.c * g₂.tx - g₁.s * g₂.ty + g₁.tx
  ty := g₁.σ * (g₁.s * g₂.tx + g₁.c * g₂.ty) + g₁.ty
  hc := by
    have h1 := g₁.hc
    have h2 := g₂.hc
    have hσ2 := g₂.sq_σ
    calc (g₁.c * g₂.c - g₂.σ * g₁.s * g₂.s) ^ 2 + (g₁.c * g₂.s + g₂.σ * g₁.s * g₂.c) ^ 2
        = (g₁.c ^ 2 + g₂.σ ^ 2 * g₁.s ^ 2) * (g₂.c ^ 2 + g₂.s ^ 2) := by ring
      _ = (g₁.c ^ 2 + 1 * g₁.s ^ 2) * 1 := by rw [hσ2, h2]
      _ = 1 := by linarith
  hσ := by
    rcases g₁.hσ with h1 | h1 <;> rcases g₂.hσ with h2 | h2 <;>
      simp [h1, h2]

@[simp]
lemma RigidMotion.apply_comp (g₁ g₂ : RigidMotion) (p : ℝ × ℝ) :
    (g₁.comp g₂).apply p = g₁.apply (g₂.apply p) := by
  have hσ2 := g₂.sq_σ
  ext <;> dsimp [RigidMotion.apply, RigidMotion.comp]
  · ring
  · calc g₁.σ * g₂.σ * ((g₁.c * g₂.s + g₂.σ * g₁.s * g₂.c) * p.1 +
          (g₁.c * g₂.c - g₂.σ * g₁.s * g₂.s) * p.2) +
          (g₁.σ * (g₁.s * g₂.tx + g₁.c * g₂.ty) + g₁.ty)
        = g₁.σ * (g₁.s * (g₂.c * p.1 - g₂.s * p.2 + g₂.tx) +
          g₁.c * (g₂.σ * (g₂.s * p.1 + g₂.c * p.2) + g₂.ty)) + g₁.ty +
          g₁.σ * (g₂.σ ^ 2 - 1) * (g₁.s * g₂.c * p.1 - g₁.s * g₂.s * p.2) := by ring
      _ = g₁.σ * (g₁.s * (g₂.c * p.1 - g₂.s * p.2 + g₂.tx) +
          g₁.c * (g₂.σ * (g₂.s * p.1 + g₂.c * p.2) + g₂.ty)) + g₁.ty := by
          rw [hσ2]; ring

/-- Inverse of a rigid motion. -/
def RigidMotion.inv (g : RigidMotion) : RigidMotion where
  c := g.c
  s := -g.σ * g.s
  σ := g.σ
  tx := -(g.c * g.tx + g.σ * g.s * g.ty)
  ty := g.s * g.tx - g.σ * g.c * g.ty
  hc := by
    have hσ := g.sq_σ
    calc g.c ^ 2 + (-g.σ * g.s) ^ 2 = g.c ^ 2 + g.σ ^ 2 * g.s ^ 2 := by ring
      _ = g.c ^ 2 + 1 * g.s ^ 2 := by rw [hσ]
      _ = 1 := by linarith [g.hc]
  hσ := g.hσ

@[simp]
lemma RigidMotion.apply_inv_apply (g : RigidMotion) (p : ℝ × ℝ) :
    g.inv.apply (g.apply p) = p := by
  have hc := g.hc
  rcases g.hσ with hσ | hσ <;>
    ext <;> dsimp [RigidMotion.apply, RigidMotion.inv] <;> rw [hσ]
  · linear_combination p.1 * hc
  · linear_combination p.2 * hc
  · linear_combination p.1 * hc
  · linear_combination p.2 * hc

@[simp]
lemma RigidMotion.apply_apply_inv (g : RigidMotion) (p : ℝ × ℝ) :
    g.apply (g.inv.apply p) = p := by
  have hc := g.hc
  rcases g.hσ with hσ | hσ <;>
    ext <;> dsimp [RigidMotion.apply, RigidMotion.inv] <;> rw [hσ]
  · linear_combination (p.1 - g.tx) * hc
  · linear_combination (p.2 - g.ty) * hc
  · linear_combination (p.1 - g.tx) * hc
  · linear_combination (p.2 - g.ty) * hc

lemma RigidMotion.injective (g : RigidMotion) : Function.Injective g.apply :=
  fun _ _ h => by simpa using congrArg g.inv.apply h

lemma RigidMotion.surjective (g : RigidMotion) : Function.Surjective g.apply :=
  fun y => ⟨g.inv.apply y, g.apply_apply_inv y⟩

lemma RigidMotion.bijective (g : RigidMotion) : Function.Bijective g.apply :=
  ⟨g.injective, g.surjective⟩

/-- Rigid motions preserve squared Euclidean distance. -/
lemma RigidMotion.dist_sq_eq (g : RigidMotion) (p q : ℝ × ℝ) :
    (g.apply p).1 - (g.apply q).1 = g.c * (p.1 - q.1) - g.s * (p.2 - q.2) ∧
    (g.apply p).2 - (g.apply q).2 = g.σ * (g.s * (p.1 - q.1) + g.c * (p.2 - q.2)) := by
  constructor <;> dsimp [RigidMotion.apply] <;> ring

lemma RigidMotion.preserves_sq_norm (g : RigidMotion) (p q : ℝ × ℝ) :
    ((g.apply p).1 - (g.apply q).1) ^ 2 + ((g.apply p).2 - (g.apply q).2) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  have ⟨h1, h2⟩ := g.dist_sq_eq p q
  rw [h1, h2]
  have hc := g.hc
  have hσ := g.sq_σ
  calc (g.c * (p.1 - q.1) - g.s * (p.2 - q.2)) ^ 2 +
        (g.σ * (g.s * (p.1 - q.1) + g.c * (p.2 - q.2))) ^ 2
      = (g.c ^ 2 + g.σ ^ 2 * g.s ^ 2) * (p.1 - q.1) ^ 2 +
        (g.s ^ 2 + g.σ ^ 2 * g.c ^ 2) * (p.2 - q.2) ^ 2 +
        2 * (g.σ ^ 2 - 1) * g.c * g.s * (p.1 - q.1) * (p.2 - q.2) := by ring
    _ = (g.c ^ 2 + 1 * g.s ^ 2) * (p.1 - q.1) ^ 2 +
        (g.s ^ 2 + 1 * g.c ^ 2) * (p.2 - q.2) ^ 2 +
        2 * (1 - 1) * g.c * g.s * (p.1 - q.1) * (p.2 - q.2) := by rw [hσ]
    _ = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
        linear_combination (p.1 - q.1) ^ 2 * hc + (p.2 - q.2) ^ 2 * hc

/-- Rigid motions preserve `triArea`. -/
lemma RigidMotion.triArea_eq (g : RigidMotion) (A B C : ℝ × ℝ) :
    triArea (g.apply A) (g.apply B) (g.apply C) = triArea A B C := by
  unfold triArea signedTriArea det2
  have ⟨hx1, hy1⟩ := g.dist_sq_eq B A
  have ⟨hx2, hy2⟩ := g.dist_sq_eq C A
  simp only [Prod.fst_sub, Prod.snd_sub] at hx1 hy1 hx2 hy2 ⊢
  rw [hx1, hy1, hx2, hy2]
  have hdet : (g.c * (B.1 - A.1) - g.s * (B.2 - A.2)) *
        (g.σ * (g.s * (C.1 - A.1) + g.c * (C.2 - A.2))) -
      g.σ * (g.s * (B.1 - A.1) + g.c * (B.2 - A.2)) *
        (g.c * (C.1 - A.1) - g.s * (C.2 - A.2)) =
      g.σ * (g.c ^ 2 + g.s ^ 2) *
        ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) := by ring
  rw [hdet, g.hc, mul_one]
  rcases g.hσ with hσ | hσ <;> simp [hσ, abs_sub_comm]

/-- Map a `Triangle` by a `RigidMotion`. -/
def RigidMotion.mapTriangle (g : RigidMotion) (T : Triangle) : Triangle where
  A := g.apply T.A
  B := g.apply T.B
  C := g.apply T.C
  area_pos := by rw [g.triArea_eq]; exact T.area_pos

@[simp]
lemma RigidMotion.mapTriangle_area (g : RigidMotion) (T : Triangle) :
    (g.mapTriangle T).area = T.area :=
  g.triArea_eq T.A T.B T.C

lemma RigidMotion.apply_affine (g : RigidMotion) (α β γ : ℝ) (hsum : α + β + γ = 1)
    (A B C : ℝ × ℝ) :
    g.apply (α • A + β • B + γ • C) = α • g.apply A + β • g.apply B + γ • g.apply C := by
  ext <;> dsimp [RigidMotion.apply]
  · calc g.c * (α * A.1 + β * B.1 + γ * C.1) - g.s * (α * A.2 + β * B.2 + γ * C.2) + g.tx
        = α * (g.c * A.1 - g.s * A.2 + g.tx) + β * (g.c * B.1 - g.s * B.2 + g.tx) +
          γ * (g.c * C.1 - g.s * C.2 + g.tx) + (1 - (α + β + γ)) * g.tx := by ring
      _ = α * (g.c * A.1 - g.s * A.2 + g.tx) + β * (g.c * B.1 - g.s * B.2 + g.tx) +
          γ * (g.c * C.1 - g.s * C.2 + g.tx) := by rw [hsum]; ring
  · calc g.σ * (g.s * (α * A.1 + β * B.1 + γ * C.1) +
          g.c * (α * A.2 + β * B.2 + γ * C.2)) + g.ty
        = α * (g.σ * (g.s * A.1 + g.c * A.2) + g.ty) +
          β * (g.σ * (g.s * B.1 + g.c * B.2) + g.ty) +
          γ * (g.σ * (g.s * C.1 + g.c * C.2) + g.ty) + (1 - (α + β + γ)) * g.ty := by ring
      _ = α * (g.σ * (g.s * A.1 + g.c * A.2) + g.ty) +
          β * (g.σ * (g.s * B.1 + g.c * B.2) + g.ty) +
          γ * (g.σ * (g.s * C.1 + g.c * C.2) + g.ty) := by rw [hsum]; ring

lemma RigidMotion.mapTriangle_closedSet (g : RigidMotion) (T : Triangle) :
    (g.mapTriangle T).closedSet = g.apply '' T.closedSet := by
  ext q
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hq⟩
    refine ⟨α • T.A + β • T.B + γ • T.C, ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩, ?_⟩
    rw [hq, g.apply_affine α β γ hsum]; rfl
  · rintro ⟨p, ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩, rfl⟩
    refine ⟨α, β, γ, hα, hβ, hγ, hsum, ?_⟩
    rw [hp, g.apply_affine α β γ hsum]; rfl

lemma RigidMotion.mapTriangle_interior (g : RigidMotion) (T : Triangle) :
    (g.mapTriangle T).interior = g.apply '' T.interior := by
  ext q
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hq⟩
    refine ⟨α • T.A + β • T.B + γ • T.C, ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩, ?_⟩
    rw [hq, g.apply_affine α β γ hsum]; rfl
  · rintro ⟨p, ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩, rfl⟩
    refine ⟨α, β, γ, hα, hβ, hγ, hsum, ?_⟩
    rw [hp, g.apply_affine α β γ hsum]; rfl

/-! ### 3. Topology and Lebesgue measure of triangles -/

/-- The standard right triangle with vertices `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
def stdTriangle : Triangle where
  A := (0, 0)
  B := (1, 0)
  C := (0, 1)
  area_pos := by unfold triArea signedTriArea det2; norm_num

lemma stdTriangle_closedSet_eq :
    stdTriangle.closedSet = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
    have hx : x = β := by
      have := congrArg Prod.fst hp; simpa [stdTriangle] using this
    have hy : y = γ := by
      have := congrArg Prod.snd hp; simpa [stdTriangle] using this
    subst hx; subst hy
    exact ⟨hβ, hγ, by linarith⟩
  · rintro ⟨hx, hy, hxy⟩
    refine ⟨1 - x - y, x, y, by linarith, hx, hy, by ring, ?_⟩
    ext <;> simp [stdTriangle]

lemma stdTriangle_interior_eq :
    stdTriangle.interior = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
    have hx : x = β := by
      have := congrArg Prod.fst hp; simpa [stdTriangle] using this
    have hy : y = γ := by
      have := congrArg Prod.snd hp; simpa [stdTriangle] using this
    subst hx; subst hy
    exact ⟨hβ, hγ, by linarith⟩
  · rintro ⟨hx, hy, hxy⟩
    refine ⟨1 - x - y, x, y, by linarith, hx, hy, by ring, ?_⟩
    ext <;> simp [stdTriangle]

/-- Linear part of the affine map sending `stdTriangle` to `T`. -/
def Triangle.linearMap (T : Triangle) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := p.1 • (T.B - T.A) + p.2 • (T.C - T.A)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring

lemma Triangle.linearMap_det (T : Triangle) :
    LinearMap.det T.linearMap = 2 * signedTriArea T.A T.B T.C := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) T.linearMap, Matrix.det_fin_two]
  unfold signedTriArea det2
  simp [LinearMap.toMatrix_apply, Triangle.linearMap, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one]
  ring

lemma Triangle.linearMap_det_ne_zero (T : Triangle) :
    LinearMap.det T.linearMap ≠ 0 := by
  rw [T.linearMap_det]
  have h := T.area_pos
  unfold triArea at h
  intro h0
  rw [show signedTriArea T.A T.B T.C = 0 by linarith] at h
  simp at h

lemma Triangle.closedSet_eq_image (T : Triangle) :
    T.closedSet = (fun p => T.A + T.linearMap p) '' stdTriangle.closedSet := by
  ext q
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hq⟩
    refine ⟨(β, γ), ?_, ?_⟩
    · rw [stdTriangle_closedSet_eq]
      exact ⟨hβ, hγ, by linarith⟩
    · rw [hq]
      have hαeq : α = 1 - β - γ := by linarith
      rw [hαeq]
      ext <;> simp [Triangle.linearMap] <;> ring
  · rintro ⟨⟨β, γ⟩, hp, rfl⟩
    rw [stdTriangle_closedSet_eq] at hp
    refine ⟨1 - β - γ, β, γ, by linarith [hp.1, hp.2.1, hp.2.2], hp.1, hp.2.1, by ring, ?_⟩
    ext <;> simp [Triangle.linearMap] <;> ring

lemma Triangle.interior_eq_image (T : Triangle) :
    T.interior = (fun p => T.A + T.linearMap p) '' stdTriangle.interior := by
  ext q
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hq⟩
    refine ⟨(β, γ), ?_, ?_⟩
    · rw [stdTriangle_interior_eq]
      exact ⟨hβ, hγ, by linarith⟩
    · rw [hq]
      have hαeq : α = 1 - β - γ := by linarith
      rw [hαeq]
      ext <;> simp [Triangle.linearMap] <;> ring
  · rintro ⟨⟨β, γ⟩, hp, rfl⟩
    rw [stdTriangle_interior_eq] at hp
    refine ⟨1 - β - γ, β, γ, by linarith [hp.1, hp.2.1, hp.2.2], hp.1, hp.2.1, by ring, ?_⟩
    ext <;> simp [Triangle.linearMap] <;> ring

lemma Triangle.isOpen_interior (T : Triangle) : IsOpen T.interior := by
  rw [T.interior_eq_image]
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (T.linearMap.equivOfDetNeZero T.linearMap_det_ne_zero).toContinuousLinearEquiv
  have himg : (fun p => T.A + T.linearMap p) '' stdTriangle.interior =
      (Homeomorph.addLeft T.A) '' (e.toHomeomorph '' stdTriangle.interior) := by
    ext q
    simp only [Set.mem_image, Homeomorph.coe_addLeft, ContinuousLinearEquiv.coe_toHomeomorph]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨e p, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  rw [himg, (Homeomorph.addLeft T.A).isOpen_image, e.toHomeomorph.isOpen_image,
    stdTriangle_interior_eq]
  simp only [Set.ofPred_and]
  refine IsOpen.inter (isOpen_lt continuous_const continuous_fst) ?_
  exact IsOpen.inter (isOpen_lt continuous_const continuous_snd)
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)

lemma Triangle.isClosed_closedSet (T : Triangle) : IsClosed T.closedSet := by
  rw [T.closedSet_eq_image]
  have hcomp : IsCompact stdTriangle.closedSet := by
    rw [stdTriangle_closedSet_eq]
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).prod
        (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))) ?_ ?_
    · simp only [Set.ofPred_and]
      refine IsClosed.inter (isClosed_le continuous_const continuous_fst) ?_
      exact IsClosed.inter (isClosed_le continuous_const continuous_snd)
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
    · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
  exact (hcomp.image (continuous_const.add T.linearMap.continuous_of_finiteDimensional)).isClosed

lemma Triangle.closure_interior_eq (T : Triangle) : closure T.interior = T.closedSet := by
  apply Set.Subset.antisymm
  · exact closure_minimal T.interior_subset_closedSet T.isClosed_closedSet
  · intro p hp
    rw [mem_closure_iff_seq_limit]
    rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    let c : ℝ × ℝ := (1 / 3 : ℝ) • T.A + (1 / 3 : ℝ) • T.B + (1 / 3 : ℝ) • T.C
    refine ⟨fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • (α • T.A + β • T.B + γ • T.C) +
        (1 / ((n : ℝ) + 2)) • c, ?_, ?_⟩
    · intro n
      let ε : ℝ := 1 / ((n : ℝ) + 2)
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 := by
        dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
      have h1ε : 0 ≤ 1 - ε := by linarith
      refine ⟨(1 - ε) * α + ε / 3, (1 - ε) * β + ε / 3, (1 - ε) * γ + ε / 3,
        by positivity, by positivity, by positivity, by linear_combination (1 - ε) * hsum, ?_⟩
      ext <;> simp [c, ε] <;> ring
    · have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
          Filter.atTop (nhds (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
      have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2))
          Filter.atTop (nhds (0 : ℝ)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hlim := ((h1.smul_const (α • T.A + β • T.B + γ • T.C)).add (h2.smul_const c))
      simpa using hlim

private lemma volume_prod_isAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  let e : (Fin 2 → ℝ) ≃+ (ℝ × ℝ) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl }
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))
  have hmap : Measure.map e (volume : Measure (Fin 2 → ℝ)) = volume := by
    rw [Measure.volume_eq_prod]
    exact hmp.map_eq
  rw [← hmap]
  refine e.isAddHaarMeasure_map volume ?_ ?_
  · exact (continuous_apply 0).prodMk (continuous_apply 1)
  · refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

private lemma volume_image_add_left (a : ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    volume ((a + ·) '' S) = volume S := by
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => (-a) + p) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_left volume (-a.1)).prod
      (measurePreserving_add_left volume (-a.2))
  rw [Set.image_add_left]
  exact hmp.measure_preimage_emb (MeasurableEquiv.addLeft (-a)).measurableEmbedding S

private lemma volume_line_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  have := volume_prod_isAddHaarMeasure
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => a * p.1 + b * p.2
      map_add' := fun p q => by simp; ring
      map_smul' := fun r p => by simp; ring }
  let K : Submodule ℝ (ℝ × ℝ) := LinearMap.ker L
  have hK : K ≠ ⊤ := by
    intro htop
    rcases hab with ha | hb
    · have hmem : ((1, 0) : ℝ × ℝ) ∈ K := htop ▸ Submodule.mem_top
      simp [K, L] at hmem; exact ha hmem
    · have hmem : ((0, 1) : ℝ × ℝ) ∈ K := htop ▸ Submodule.mem_top
      simp [K, L] at hmem; exact hb hmem
  have hK0 : volume (K : Set (ℝ × ℝ)) = 0 := Measure.addHaar_submodule volume K hK
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ × ℝ, L p₀ = c := by
    rcases hab with ha | hb
    · exact ⟨(c / a, 0), by simp [L]; field_simp⟩
    · exact ⟨(0, c / b), by simp [L]; field_simp⟩
  have hset : {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = (p₀ + ·) '' (K : Set (ℝ × ℝ)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hp
      refine ⟨p - p₀, ?_, by simp⟩
      change L (p - p₀) = 0
      rw [map_sub, hp₀]
      change a * p.1 + b * p.2 - c = 0
      linarith
    · rintro ⟨q, hq, rfl⟩
      change a * (p₀.1 + q.1) + b * (p₀.2 + q.2) = c
      have hL₀ : a * p₀.1 + b * p₀.2 = c := hp₀
      have hLq : a * q.1 + b * q.2 = 0 := hq
      linarith
  rw [hset, volume_image_add_left]
  exact hK0

lemma volume_stdTriangle_closedSet :
    volume stdTriangle.closedSet = ENNReal.ofReal (1 / 2 : ℝ) := by
  have := volume_prod_isAddHaarMeasure
  let S₀ := stdTriangle.closedSet
  let S₁ : Set (ℝ × ℝ) := {p | p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ 1 ≤ p.1 + p.2}
  have hS₀ : S₀ = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := stdTriangle_closedSet_eq
  have hS₁_img : S₁ = ((1, 1) + ·) '' ((-LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' S₀) := by
    ext ⟨x, y⟩
    rw [hS₀]
    simp only [S₁, Set.mem_ofPred_eq, Set.mem_image, LinearMap.neg_apply,
      LinearMap.id_coe, id_eq]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      refine ⟨(- (1 - x), - (1 - y)), ⟨(1 - x, 1 - y), ⟨by linarith, by linarith, by linarith⟩,
        by ext <;> simp⟩, by ext <;> simp⟩
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩, hxy⟩
      have hx : x = 1 + -u := (congrArg Prod.fst hxy).symm
      have hy : y = 1 + -v := (congrArg Prod.snd hxy).symm
      exact ⟨by linarith, by linarith, by linarith⟩
  have hvol_S₁ : volume S₁ = volume S₀ := by
    rw [hS₁_img, volume_image_add_left, volume.addHaar_image_linearMap]
    have hdet : LinearMap.det (-LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
      rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
      simp
    rw [hdet]
    simp
  have hunion : S₀ ∪ S₁ = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨x, y⟩
    rw [hS₀]
    simp only [S₁, Set.mem_union, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro (⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩)
      · exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
      · exact ⟨⟨by linarith, hx⟩, ⟨by linarith, hy⟩⟩
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rcases le_or_gt (x + y) 1 with h | h
      · exact Or.inl ⟨hx0, hy0, h⟩
      · exact Or.inr ⟨hx1, hy1, h.le⟩
  have hinter : volume (S₀ ∩ S₁) = 0 := by
    refine measure_mono_null (fun p hp => ?_) (volume_line_zero 1 1 1 (Or.inl one_ne_zero))
    rw [hS₀] at hp
    change 1 * p.1 + 1 * p.2 = 1
    linarith [hp.1.2.2, hp.2.2.2]
  have hvol_sq : volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hS₁_closed : IsClosed S₁ := by
    simp only [S₁, Set.ofPred_and]
    refine IsClosed.inter (isClosed_le continuous_fst continuous_const) ?_
    exact IsClosed.inter (isClosed_le continuous_snd continuous_const)
      (isClosed_le continuous_const (continuous_fst.add continuous_snd))
  have hadd := measure_union_add_inter (μ := volume) S₀ hS₁_closed.measurableSet
  rw [hunion, hvol_sq, hinter, add_zero, hvol_S₁, ← two_mul] at hadd
  have h2 : (2 : ENNReal) * volume S₀ = 2 * ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← hadd, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2

lemma volume_triangle_closedSet (T : Triangle) :
    volume T.closedSet = ENNReal.ofReal T.area := by
  have := volume_prod_isAddHaarMeasure
  rw [T.closedSet_eq_image]
  have himg : (fun p => T.A + T.linearMap p) '' stdTriangle.closedSet =
      (T.A + ·) '' (T.linearMap '' stdTriangle.closedSet) := by
    ext q
    simp only [Set.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨T.linearMap p, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  rw [himg, volume_image_add_left,
    volume.addHaar_image_linearMap, T.linearMap_det,
    volume_stdTriangle_closedSet, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  unfold Triangle.area triArea
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

lemma volume_stdTriangle_diff :
    volume (stdTriangle.closedSet \ stdTriangle.interior) = 0 := by
  have hsub : stdTriangle.closedSet \ stdTriangle.interior ⊆
      {p : ℝ × ℝ | 1 * p.1 + 0 * p.2 = 0} ∪
      {p : ℝ × ℝ | 0 * p.1 + 1 * p.2 = 0} ∪
      {p : ℝ × ℝ | 1 * p.1 + 1 * p.2 = 1} := by
    intro p ⟨hp1, hp2⟩
    rw [stdTriangle_closedSet_eq] at hp1
    rw [stdTriangle_interior_eq] at hp2
    simp only [Set.mem_union, Set.mem_ofPred_eq, one_mul, zero_mul, add_zero, zero_add]
    by_contra h
    push Not at h
    apply hp2
    exact ⟨lt_of_le_of_ne hp1.1 (Ne.symm h.1.1), lt_of_le_of_ne hp1.2.1 (Ne.symm h.1.2),
      lt_of_le_of_ne hp1.2.2 h.2⟩
  refine measure_mono_null hsub ?_
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · exact volume_line_zero 1 0 0 (Or.inl one_ne_zero)
  · exact volume_line_zero 0 1 0 (Or.inr one_ne_zero)
  · exact volume_line_zero 1 1 1 (Or.inl one_ne_zero)

lemma volume_triangle_diff (T : Triangle) :
    volume (T.closedSet \ T.interior) = 0 := by
  have := volume_prod_isAddHaarMeasure
  have himg : T.closedSet \ T.interior =
      (T.A + ·) '' (T.linearMap '' (stdTriangle.closedSet \ stdTriangle.interior)) := by
    rw [T.closedSet_eq_image, T.interior_eq_image]
    ext q
    simp only [Set.mem_sdiff, Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      refine ⟨p, ⟨hp, fun hp' => hq ⟨p, hp', rfl⟩⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, fun ⟨p', hp'', heq⟩ => ?_⟩
      have hinj : Function.Injective T.linearMap :=
        (T.linearMap.equivOfDetNeZero T.linearMap_det_ne_zero).injective
      have : p = p' := hinj (by simpa using heq.symm)
      subst this; exact hp' hp''
  rw [himg, volume_image_add_left, volume.addHaar_image_linearMap,
    volume_stdTriangle_diff, mul_zero]

lemma volume_triangle_interior (T : Triangle) :
    volume T.interior = ENNReal.ofReal T.area := by
  have h := measure_sdiff_null (s := T.closedSet) (volume_triangle_diff T)
  rw [Set.sdiff_sdiff_cancel_left T.interior_subset_closedSet] at h
  rw [h, volume_triangle_closedSet T]

/-! ### 4. Polygons, equidecomposability, and area invariance -/

/-- Pairwise disjointness of interiors of a list of triangles. -/
def DisjointInteriors (L : List Triangle) : Prop :=
  L.Pairwise (fun T₁ T₂ => Disjoint T₁.interior T₂.interior)

/-- Closed union of a list of triangles. -/
def polySupport (L : List Triangle) : Set (ℝ × ℝ) :=
  ⋃ T ∈ L, T.closedSet

/-- Open union of interiors of a list of triangles. -/
def polyInteriorUnion (L : List Triangle) : Set (ℝ × ℝ) :=
  ⋃ T ∈ L, T.interior

/-- Total area of a list of triangles. -/
def polyArea (L : List Triangle) : ℝ :=
  (L.map Triangle.area).sum

lemma polyArea_nonneg (L : List Triangle) : 0 ≤ polyArea L := by
  induction L with
  | nil => simp [polyArea]
  | cons T ts ih =>
    simp only [polyArea, List.map_cons, List.sum_cons]
    exact add_nonneg T.area_pos.le ih

lemma volume_polyInteriorUnion (L : List Triangle) (hL : DisjointInteriors L) :
    volume (polyInteriorUnion L) = ENNReal.ofReal (polyArea L) := by
  induction L with
  | nil => simp [polyInteriorUnion, polyArea]
  | cons T ts ih =>
    rw [DisjointInteriors, List.pairwise_cons] at hL
    have hdisj : Disjoint T.interior (polyInteriorUnion ts) := by
      rw [Set.disjoint_left]
      intro p hpT hpts
      simp only [polyInteriorUnion, Set.mem_iUnion, exists_prop] at hpts
      rcases hpts with ⟨T', hT', hpT'⟩
      exact (Set.disjoint_left.mp (hL.1 T' hT')) hpT hpT'
    have hmeas : MeasurableSet (polyInteriorUnion ts) := by
      clear hdisj ih hL
      induction ts with
      | nil => simp [polyInteriorUnion]
      | cons T' ts' ih' =>
        have hun : polyInteriorUnion (T' :: ts') = T'.interior ∪ polyInteriorUnion ts' := by
          ext p; simp [polyInteriorUnion]
        rw [hun]
        exact T'.isOpen_interior.measurableSet.union ih'
    have hunion : polyInteriorUnion (T :: ts) = T.interior ∪ polyInteriorUnion ts := by
      ext p; simp [polyInteriorUnion]
    have hadd := ENNReal.ofReal_add T.area_pos'.le (polyArea_nonneg ts)
    rw [hunion, measure_union hdisj hmeas, volume_triangle_interior, ih hL.2, ← hadd]
    simp only [polyArea, List.map_cons, List.sum_cons, Triangle.area]

lemma volume_polySupport (L : List Triangle) (hL : DisjointInteriors L) :
    volume (polySupport L) = ENNReal.ofReal (polyArea L) := by
  have hsub : polyInteriorUnion L ⊆ polySupport L := by
    intro p hp
    simp only [polyInteriorUnion, polySupport, Set.mem_iUnion, exists_prop] at hp ⊢
    rcases hp with ⟨T, hT, hpT⟩
    exact ⟨T, hT, T.interior_subset_closedSet hpT⟩
  have hdiff : volume (polySupport L \ polyInteriorUnion L) = 0 := by
    have hdiff_sub : polySupport L \ polyInteriorUnion L ⊆
        ⋃ T ∈ L, (T.closedSet \ T.interior) := by
      intro p ⟨hp1, hp2⟩
      simp only [polySupport, polyInteriorUnion, Set.mem_iUnion, exists_prop] at hp1 hp2 ⊢
      rcases hp1 with ⟨T, hT, hpT⟩
      exact ⟨T, hT, hpT, fun h => hp2 ⟨T, hT, h⟩⟩
    refine measure_mono_null hdiff_sub ?_
    clear hsub hL hdiff_sub
    induction L with
    | nil => simp
    | cons T ts ih =>
      have hun : (⋃ T' ∈ (T :: ts), T'.closedSet \ T'.interior) =
          (T.closedSet \ T.interior) ∪ (⋃ T' ∈ ts, T'.closedSet \ T'.interior) := by
        ext p; simp
      rw [hun]
      exact measure_union_null (volume_triangle_diff T) ih
  have h := measure_sdiff_null (s := polySupport L) hdiff
  rw [Set.sdiff_sdiff_cancel_left hsub] at h
  rw [← h, volume_polyInteriorUnion L hL]

/-- A planar polygon represented as a finite collection of non-degenerate triangles
with pairwise disjoint interiors. -/
structure Polygon where
  pieces : List Triangle
  disjoint : DisjointInteriors pieces

/-- The closed geometric region of a `Polygon`. -/
def Polygon.support (P : Polygon) : Set (ℝ × ℝ) := polySupport P.pieces

/-- The total area of a `Polygon`. -/
def Polygon.area (P : Polygon) : ℝ := polyArea P.pieces

lemma Polygon.area_nonneg (P : Polygon) : 0 ≤ P.area := polyArea_nonneg P.pieces

/-- Two polygons are equidecomposable (scissors-congruent) if there is a finite list of
triangles and rigid motions whose source triangles partition `P` (with disjoint interiors)
and whose transformed triangles partition `Q` (with disjoint interiors). -/
def Equidecomposable (P Q : Polygon) : Prop :=
  ∃ pieces : List (Triangle × RigidMotion),
    DisjointInteriors (pieces.map Prod.fst) ∧
    DisjointInteriors (pieces.map (fun p => p.2.mapTriangle p.1)) ∧
    polySupport (pieces.map Prod.fst) = P.support ∧
    polySupport (pieces.map (fun p => p.2.mapTriangle p.1)) = Q.support

/-- Equidecomposable polygons have equal area. -/
theorem equidecomposable_area_eq {P Q : Polygon} (h : Equidecomposable P Q) :
    P.area = Q.area := by
  rcases h with ⟨pieces, hD1, hD2, hS1, hS2⟩
  have h1 : ENNReal.ofReal P.area = ENNReal.ofReal (polyArea (pieces.map Prod.fst)) := by
    change ENNReal.ofReal (polyArea P.pieces) = _
    rw [← volume_polySupport P.pieces P.disjoint]
    change volume P.support = _
    rw [← hS1, volume_polySupport _ hD1]
  have h2 : ENNReal.ofReal Q.area =
      ENNReal.ofReal (polyArea (pieces.map (fun p => p.2.mapTriangle p.1))) := by
    change ENNReal.ofReal (polyArea Q.pieces) = _
    rw [← volume_polySupport Q.pieces Q.disjoint]
    change volume Q.support = _
    rw [← hS2, volume_polySupport _ hD2]
  have harea : polyArea (pieces.map (fun p => p.2.mapTriangle p.1)) =
      polyArea (pieces.map Prod.fst) := by
    unfold polyArea
    congr 1
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro p _; exact p.2.mapTriangle_area p.1
  have heq : ENNReal.ofReal P.area = ENNReal.ofReal Q.area := by
    rw [h1, h2, harea]
  exact (ENNReal.ofReal_eq_ofReal_iff P.area_nonneg Q.area_nonneg).mp heq

theorem equidecomposable_refl (P : Polygon) : Equidecomposable P P := by
  refine ⟨P.pieces.map (·, RigidMotion.id), ?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using P.disjoint
  · have hmap : (P.pieces.map (fun T => (T, RigidMotion.id))).map
        (fun p => p.2.mapTriangle p.1) = P.pieces := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id P.pieces]
      apply List.map_congr_left
      intro T _; simp [RigidMotion.mapTriangle]
    rw [hmap]; exact P.disjoint
  · simp [Function.comp_def, Polygon.support]
  · have hmap : (P.pieces.map (fun T => (T, RigidMotion.id))).map
        (fun p => p.2.mapTriangle p.1) = P.pieces := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id P.pieces]
      apply List.map_congr_left
      intro T _; simp [RigidMotion.mapTriangle]
    rw [hmap]; rfl

theorem equidecomposable_symm {P Q : Polygon} (h : Equidecomposable P Q) :
    Equidecomposable Q P := by
  rcases h with ⟨pieces, hD1, hD2, hS1, hS2⟩
  refine ⟨pieces.map (fun p => (p.2.mapTriangle p.1, p.2.inv)), ?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using hD2
  · have hmap : (pieces.map (fun p => (p.2.mapTriangle p.1, p.2.inv))).map
        (fun p => p.2.mapTriangle p.1) = pieces.map Prod.fst := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p _; simp [RigidMotion.mapTriangle]
    rw [hmap]; exact hD1
  · simpa [Function.comp_def] using hS2
  · have hmap : (pieces.map (fun p => (p.2.mapTriangle p.1, p.2.inv))).map
        (fun p => p.2.mapTriangle p.1) = pieces.map Prod.fst := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p _; simp [RigidMotion.mapTriangle]
    rw [hmap]; exact hS1

/-! ### 5. Half-plane clipping and transitivity of equidecomposability -/

/-- An affine function `a * x + b * y + c` on `ℝ × ℝ` defining a half-plane `{p | eval p ≤ 0}`. -/
structure AffineFn where
  a : ℝ
  b : ℝ
  c : ℝ

/-- Evaluate an `AffineFn` at `p : ℝ × ℝ`. -/
def AffineFn.eval (f : AffineFn) (p : ℝ × ℝ) : ℝ :=
  f.a * p.1 + f.b * p.2 + f.c

lemma AffineFn.eval_affine (f : AffineFn) (α β γ : ℝ) (hsum : α + β + γ = 1)
    (A B C : ℝ × ℝ) :
    f.eval (α • A + β • B + γ • C) = α * f.eval A + β * f.eval B + γ * f.eval C := by
  dsimp [AffineFn.eval]
  calc f.a * (α * A.1 + β * B.1 + γ * C.1) + f.b * (α * A.2 + β * B.2 + γ * C.2) + f.c
      = α * (f.a * A.1 + f.b * A.2 + f.c) + β * (f.a * B.1 + f.b * B.2 + f.c) +
        γ * (f.a * C.1 + f.b * C.2 + f.c) + (1 - (α + β + γ)) * f.c := by ring
    _ = α * (f.a * A.1 + f.b * A.2 + f.c) + β * (f.a * B.1 + f.b * B.2 + f.c) +
        γ * (f.a * C.1 + f.b * C.2 + f.c) := by rw [hsum]; ring

/-- Signed affine function vanishing on `P` and `Q`, strictly negative at `R` when `triArea P Q R > 0`. -/
def edgeHalfPlane (P Q R : ℝ × ℝ) : AffineFn :=
  let s : ℝ := if 0 < det2 (Q - P) (R - P) then -1 else 1
  { a := s * -(Q.2 - P.2)
    b := s * (Q.1 - P.1)
    c := s * ((Q.2 - P.2) * P.1 - (Q.1 - P.1) * P.2) }

lemma edgeHalfPlane_eval_fst (P Q R : ℝ × ℝ) : (edgeHalfPlane P Q R).eval P = 0 := by
  dsimp [edgeHalfPlane, AffineFn.eval]; ring

lemma edgeHalfPlane_eval_snd (P Q R : ℝ × ℝ) : (edgeHalfPlane P Q R).eval Q = 0 := by
  dsimp [edgeHalfPlane, AffineFn.eval]; ring

lemma edgeHalfPlane_eval_thd (P Q R : ℝ × ℝ) (h : 0 < triArea P Q R) :
    (edgeHalfPlane P Q R).eval R < 0 := by
  dsimp [edgeHalfPlane, AffineFn.eval]
  have hdet : det2 (Q - P) (R - P) ≠ 0 := by
    unfold triArea signedTriArea at h
    intro h0; rw [h0] at h; simp at h
  have hcalc : -(Q.2 - P.2) * R.1 + (Q.1 - P.1) * R.2 +
      ((Q.2 - P.2) * P.1 - (Q.1 - P.1) * P.2) = det2 (Q - P) (R - P) := by
    unfold det2; simp; ring
  split_ifs with hpos
  · linarith
  · have hneg : det2 (Q - P) (R - P) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hdet
    linarith

lemma Triangle.mem_closedSet_iff_halfPlanes (T : Triangle) (p : ℝ × ℝ) :
    p ∈ T.closedSet ↔
      (edgeHalfPlane T.B T.C T.A).eval p ≤ 0 ∧
      (edgeHalfPlane T.C T.A T.B).eval p ≤ 0 ∧
      (edgeHalfPlane T.A T.B T.C).eval p ≤ 0 := by
  let fA := edgeHalfPlane T.B T.C T.A
  let fB := edgeHalfPlane T.C T.A T.B
  let fC := edgeHalfPlane T.A T.B T.C
  have hA0 : fA.eval T.A < 0 := edgeHalfPlane_eval_thd T.B T.C T.A (by rw [triArea_cycle]; exact T.area_pos)
  have hB0 : fB.eval T.B < 0 := edgeHalfPlane_eval_thd T.C T.A T.B (by rw [triArea_cycle, triArea_cycle]; exact T.area_pos)
  have hC0 : fC.eval T.C < 0 := edgeHalfPlane_eval_thd T.A T.B T.C T.area_pos
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [fA.eval_affine α β γ hsum, edgeHalfPlane_eval_fst, edgeHalfPlane_eval_snd]
      nlinarith
    · rw [fB.eval_affine α β γ hsum, edgeHalfPlane_eval_snd, edgeHalfPlane_eval_fst]
      nlinarith
    · rw [fC.eval_affine α β γ hsum, edgeHalfPlane_eval_fst, edgeHalfPlane_eval_snd]
      nlinarith
  · rintro ⟨hpA, hpB, hpC⟩
    -- Express `p` in barycentric coordinates using `T.linearMap`.
    let e := T.linearMap.equivOfDetNeZero T.linearMap_det_ne_zero
    let uv := e.symm (p - T.A)
    have hp_eq : p = (1 - uv.1 - uv.2) • T.A + uv.1 • T.B + uv.2 • T.C := by
      have h1 : T.linearMap uv = p - T.A := e.apply_symm_apply (p - T.A)
      have h2 : p = T.A + T.linearMap uv := by rw [h1]; abel
      rw [h2]
      ext <;> simp [Triangle.linearMap] <;> ring
    let α := 1 - uv.1 - uv.2
    let β := uv.1
    let γ := uv.2
    have hsum : α + β + γ = 1 := by dsimp [α, β, γ]; ring
    have hfA : fA.eval p = α * fA.eval T.A := by
      rw [hp_eq, fA.eval_affine α β γ hsum, edgeHalfPlane_eval_fst, edgeHalfPlane_eval_snd]; ring
    have hfB : fB.eval p = β * fB.eval T.B := by
      rw [hp_eq, fB.eval_affine α β γ hsum, edgeHalfPlane_eval_snd, edgeHalfPlane_eval_fst]; ring
    have hfC : fC.eval p = γ * fC.eval T.C := by
      rw [hp_eq, fC.eval_affine α β γ hsum, edgeHalfPlane_eval_fst, edgeHalfPlane_eval_snd]; ring
    have hα : 0 ≤ α := nonneg_of_mul_nonpos_left (hfA ▸ hpA) hA0
    have hβ : 0 ≤ β := nonneg_of_mul_nonpos_left (hfB ▸ hpB) hB0
    have hγ : 0 ≤ γ := nonneg_of_mul_nonpos_left (hfC ▸ hpC) hC0
    exact ⟨α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩

lemma Triangle.interior_halfPlanes (T : Triangle) {p : ℝ × ℝ} (hp : p ∈ T.interior) :
    (edgeHalfPlane T.B T.C T.A).eval p < 0 ∧
    (edgeHalfPlane T.C T.A T.B).eval p < 0 ∧
    (edgeHalfPlane T.A T.B T.C).eval p < 0 := by
  rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  have hA0 := edgeHalfPlane_eval_thd T.B T.C T.A (by rw [triArea_cycle]; exact T.area_pos)
  have hB0 := edgeHalfPlane_eval_thd T.C T.A T.B (by rw [triArea_cycle, triArea_cycle]; exact T.area_pos)
  have hC0 := edgeHalfPlane_eval_thd T.A T.B T.C T.area_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [AffineFn.eval_affine _ α β γ hsum, edgeHalfPlane_eval_fst, edgeHalfPlane_eval_snd]
    nlinarith
  · rw [AffineFn.eval_affine _ α β γ hsum, edgeHalfPlane_eval_snd, edgeHalfPlane_eval_fst]
    nlinarith
  · rw [AffineFn.eval_affine _ α β γ hsum, edgeHalfPlane_eval_fst, edgeHalfPlane_eval_snd]
    nlinarith

/-- Point on segment `P Q` where `f` vanishes (when `f P < 0 ≤ f Q`). -/
def segZero (f : AffineFn) (P Q : ℝ × ℝ) : ℝ × ℝ :=
  (f.eval Q / (f.eval Q - f.eval P)) • P + (-f.eval P / (f.eval Q - f.eval P)) • Q

lemma segZero_eval (f : AffineFn) (P Q : ℝ × ℝ) (hne : f.eval Q - f.eval P ≠ 0) :
    f.eval (segZero f P Q) = 0 := by
  have hsum : f.eval Q / (f.eval Q - f.eval P) + (-f.eval P / (f.eval Q - f.eval P)) + 0 = 1 := by
    field_simp [hne]; ring
  have h0 : segZero f P Q = (f.eval Q / (f.eval Q - f.eval P)) • P +
      (-f.eval P / (f.eval Q - f.eval P)) • Q + (0 : ℝ) • P := by
    simp [segZero]
  rw [h0, f.eval_affine _ _ 0 hsum]
  field_simp [hne]; ring

lemma triArea_segZero_left (T : Triangle) (f : AffineFn)
    (hA : f.eval T.A < 0) (hB : 0 ≤ f.eval T.B) (hC : 0 ≤ f.eval T.C) :
    0 < triArea T.A (segZero f T.A T.B) (segZero f T.A T.C) := by
  let tB := -f.eval T.A / (f.eval T.B - f.eval T.A)
  let tC := -f.eval T.A / (f.eval T.C - f.eval T.A)
  have htB : 0 < tB := div_pos (by linarith) (by linarith)
  have htC : 0 < tC := div_pos (by linarith) (by linarith)
  have hB_eq : segZero f T.A T.B - T.A = tB • (T.B - T.A) := by
    have hden : f.eval T.B - f.eval T.A ≠ 0 := by linarith
    ext <;> dsimp [segZero, tB] <;> field_simp [hden] <;> ring
  have hC_eq : segZero f T.A T.C - T.A = tC • (T.C - T.A) := by
    have hden : f.eval T.C - f.eval T.A ≠ 0 := by linarith
    ext <;> dsimp [segZero, tC] <;> field_simp [hden] <;> ring
  unfold triArea signedTriArea det2
  rw [hB_eq, hC_eq]
  have hdet : (tB • (T.B - T.A)).1 * (tC • (T.C - T.A)).2 -
      (tB • (T.B - T.A)).2 * (tC • (T.C - T.A)).1 =
      (tB * tC) * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) - (T.B.2 - T.A.2) * (T.C.1 - T.A.1)) := by
    simp; ring
  rw [hdet]
  have hpos := T.area_pos
  unfold triArea signedTriArea det2 at hpos
  have hmul : |(1 / 2 : ℝ) * (tB * tC * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) -
      (T.B.2 - T.A.2) * (T.C.1 - T.A.1)))| =
      (tB * tC) * |(1 / 2 : ℝ) * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) -
      (T.B.2 - T.A.2) * (T.C.1 - T.A.1))| := by
    rw [show (1 / 2 : ℝ) * (tB * tC * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) -
        (T.B.2 - T.A.2) * (T.C.1 - T.A.1))) =
        (tB * tC) * ((1 / 2 : ℝ) * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) -
        (T.B.2 - T.A.2) * (T.C.1 - T.A.1))) by ring, abs_mul, abs_of_pos (mul_pos htB htC)]
  rw [hmul]
  exact mul_pos (mul_pos htB htC) (by simpa using hpos)

lemma triArea_segZero_quad₁ (T : Triangle) (f : AffineFn)
    (hB : f.eval T.B < 0) (hC : 0 < f.eval T.C) :
    0 < triArea T.A T.B (segZero f T.B T.C) := by
  let s := f.eval T.C / (f.eval T.C - f.eval T.B)
  have hs : 0 < s := div_pos hC (by linarith)
  have hden : f.eval T.C - f.eval T.B ≠ 0 := by linarith
  have hP_eq : segZero f T.B T.C - T.A = s • (T.B - T.A) + (1 - s) • (T.C - T.A) := by
    ext <;> dsimp [segZero, s] <;> field_simp [hden] <;> ring
  unfold triArea signedTriArea det2
  rw [hP_eq]
  have hdet : (T.B - T.A).1 * (s • (T.B - T.A) + (1 - s) • (T.C - T.A)).2 -
      (T.B - T.A).2 * (s • (T.B - T.A) + (1 - s) • (T.C - T.A)).1 =
      (1 - s) * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) - (T.B.2 - T.A.2) * (T.C.1 - T.A.1)) := by
    simp; ring
  rw [hdet]
  have h1s : 0 < 1 - s := by dsimp [s]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hpos := T.area_pos
  unfold triArea signedTriArea det2 at hpos
  rw [show (1 / 2 : ℝ) * ((1 - s) * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) -
      (T.B.2 - T.A.2) * (T.C.1 - T.A.1))) =
      (1 - s) * ((1 / 2 : ℝ) * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) -
      (T.B.2 - T.A.2) * (T.C.1 - T.A.1))) by ring, abs_mul, abs_of_pos h1s]
  exact mul_pos h1s (by simpa using hpos)

lemma triArea_segZero_quad₂ (T : Triangle) (f : AffineFn)
    (hA : f.eval T.A < 0) (hB : f.eval T.B < 0) (hC : 0 < f.eval T.C) :
    0 < triArea T.A (segZero f T.B T.C) (segZero f T.A T.C) := by
  let sB := f.eval T.C / (f.eval T.C - f.eval T.B)
  let sA := f.eval T.C / (f.eval T.C - f.eval T.A)
  have hsB : 0 < sB := div_pos hC (by linarith)
  have h1sA : 0 < 1 - sA := by dsimp [sA]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hdenB : f.eval T.C - f.eval T.B ≠ 0 := by linarith
  have hdenA : f.eval T.C - f.eval T.A ≠ 0 := by linarith
  have hPB : segZero f T.B T.C - T.A = sB • (T.B - T.A) + (1 - sB) • (T.C - T.A) := by
    ext <;> dsimp [segZero, sB] <;> field_simp [hdenB] <;> ring
  have hPA : segZero f T.A T.C - T.A = (1 - sA) • (T.C - T.A) := by
    ext <;> dsimp [segZero, sA] <;> field_simp [hdenA] <;> ring
  unfold triArea signedTriArea det2
  rw [hPB, hPA]
  have hdet : (sB • (T.B - T.A) + (1 - sB) • (T.C - T.A)).1 * ((1 - sA) • (T.C - T.A)).2 -
      (sB • (T.B - T.A) + (1 - sB) • (T.C - T.A)).2 * ((1 - sA) • (T.C - T.A)).1 =
      (sB * (1 - sA)) * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) - (T.B.2 - T.A.2) * (T.C.1 - T.A.1)) := by
    simp; ring
  rw [hdet]
  have hpos := T.area_pos
  unfold triArea signedTriArea det2 at hpos
  rw [show (1 / 2 : ℝ) * (sB * (1 - sA) * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) -
      (T.B.2 - T.A.2) * (T.C.1 - T.A.1))) =
      (sB * (1 - sA)) * ((1 / 2 : ℝ) * ((T.B.1 - T.A.1) * (T.C.2 - T.A.2) -
      (T.B.2 - T.A.2) * (T.C.1 - T.A.1))) by ring,
    abs_mul, abs_of_pos (mul_pos hsB h1sA)]
  exact mul_pos (mul_pos hsB h1sA) (by simpa using hpos)

/-- Clip a triangle `T` against `{p | f.eval p ≤ 0}` in the canonical orientation where
either `f(A) < 0 ≤ f(B), f(C)` or `f(A), f(B) < 0 < f(C)`. -/
def clipTriangleCanon (T : Triangle) (f : AffineFn) : List Triangle :=
  if h1 : f.eval T.A < 0 ∧ 0 ≤ f.eval T.B ∧ 0 ≤ f.eval T.C then
    [⟨T.A, segZero f T.A T.B, segZero f T.A T.C, triArea_segZero_left T f h1.1 h1.2.1 h1.2.2⟩]
  else if h2 : f.eval T.A < 0 ∧ f.eval T.B < 0 ∧ 0 < f.eval T.C then
    [⟨T.A, T.B, segZero f T.B T.C, triArea_segZero_quad₁ T f h2.2.1 h2.2.2⟩,
     ⟨T.A, segZero f T.B T.C, segZero f T.A T.C, triArea_segZero_quad₂ T f h2.1 h2.2.1 h2.2.2⟩]
  else []

/-- Clip a triangle `T` against the half-plane `{p | f.eval p ≤ 0}`. -/
def clipTriangle (T : Triangle) (f : AffineFn) : List Triangle :=
  if f.eval T.A ≤ 0 ∧ f.eval T.B ≤ 0 ∧ f.eval T.C ≤ 0 then [T]
  else if 0 ≤ f.eval T.A ∧ 0 ≤ f.eval T.B ∧ 0 ≤ f.eval T.C then []
  else if (f.eval T.A < 0 ∧ 0 ≤ f.eval T.B ∧ 0 ≤ f.eval T.C) ∨
      (f.eval T.A < 0 ∧ f.eval T.B < 0 ∧ 0 < f.eval T.C) then clipTriangleCanon T f
  else if (f.eval T.rotLeft.A < 0 ∧ 0 ≤ f.eval T.rotLeft.B ∧ 0 ≤ f.eval T.rotLeft.C) ∨
      (f.eval T.rotLeft.A < 0 ∧ f.eval T.rotLeft.B < 0 ∧ 0 < f.eval T.rotLeft.C) then
    clipTriangleCanon T.rotLeft f
  else clipTriangleCanon T.rotLeft.rotLeft f

private lemma clipTriangleCanon_props (T : Triangle) (f : AffineFn)
    (hcase : (f.eval T.A < 0 ∧ 0 ≤ f.eval T.B ∧ 0 ≤ f.eval T.C) ∨
             (f.eval T.A < 0 ∧ f.eval T.B < 0 ∧ 0 < f.eval T.C)) :
    DisjointInteriors (clipTriangleCanon T f) ∧
    (∀ T' ∈ clipTriangleCanon T f, T'.closedSet ⊆ T.closedSet ∩ {p | f.eval p ≤ 0}) ∧
    (T.closedSet ∩ {p | f.eval p < 0} ⊆ polySupport (clipTriangleCanon T f)) := by
  rcases hcase with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
  · have hdef : clipTriangleCanon T f =
        [⟨T.A, segZero f T.A T.B, segZero f T.A T.C, triArea_segZero_left T f hA hB hC⟩] := by
      simp [clipTriangleCanon, hA, hB, hC]
    rw [hdef]
    refine ⟨by simp [DisjointInteriors], ?_, ?_⟩
    · intro T' hT' p hp
      simp only [List.mem_singleton] at hT'
      subst hT'
      rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hdenB : f.eval T.B - f.eval T.A ≠ 0 := by linarith
      have hdenC : f.eval T.C - f.eval T.A ≠ 0 := by linarith
      have hsub1 : α • T.A + β • segZero f T.A T.B + γ • segZero f T.A T.C ∈ T.closedSet := by
        let wB := β * (-f.eval T.A / (f.eval T.B - f.eval T.A))
        let wC := γ * (-f.eval T.A / (f.eval T.C - f.eval T.A))
        let wA := α + β * (f.eval T.B / (f.eval T.B - f.eval T.A)) +
          γ * (f.eval T.C / (f.eval T.C - f.eval T.A))
        refine ⟨wA, wB, wC, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [wA]
          have h1 : 0 ≤ f.eval T.B / (f.eval T.B - f.eval T.A) := div_nonneg hB (by linarith)
          have h2 : 0 ≤ f.eval T.C / (f.eval T.C - f.eval T.A) := div_nonneg hC (by linarith)
          positivity
        · exact mul_nonneg hβ (div_nonneg (by linarith) (by linarith))
        · exact mul_nonneg hγ (div_nonneg (by linarith) (by linarith))
        · dsimp [wA, wB, wC]
          have hb : f.eval T.B / (f.eval T.B - f.eval T.A) +
              -f.eval T.A / (f.eval T.B - f.eval T.A) = 1 := by field_simp [hdenB]; ring
          have hc : f.eval T.C / (f.eval T.C - f.eval T.A) +
              -f.eval T.A / (f.eval T.C - f.eval T.A) = 1 := by field_simp [hdenC]; ring
          linear_combination hsum + β * hb + γ * hc
        · ext <;> dsimp [wA, wB, wC, segZero] <;> field_simp [hdenB, hdenC] <;> ring
      have hsub2 : f.eval (α • T.A + β • segZero f T.A T.B + γ • segZero f T.A T.C) ≤ 0 := by
        rw [f.eval_affine α β γ hsum, segZero_eval f T.A T.B hdenB,
          segZero_eval f T.A T.C hdenC]
        nlinarith
      exact ⟨hsub1, hsub2⟩
    · intro p ⟨⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩, hfp⟩
      change f.eval p < 0 at hfp
      rw [hp, f.eval_affine α β γ hsum] at hfp
      have hdenB : f.eval T.B - f.eval T.A ≠ 0 := by linarith
      have hdenC : f.eval T.C - f.eval T.A ≠ 0 := by linarith
      let β' := β * (f.eval T.B - f.eval T.A) / (-f.eval T.A)
      let γ' := γ * (f.eval T.C - f.eval T.A) / (-f.eval T.A)
      let α' := 1 - β' - γ'
      have hβ' : 0 ≤ β' := div_nonneg (mul_nonneg hβ (by linarith)) (by linarith)
      have hγ' : 0 ≤ γ' := div_nonneg (mul_nonneg hγ (by linarith)) (by linarith)
      have hα' : 0 ≤ α' := by
        dsimp [α', β', γ']
        rw [sub_sub, sub_nonneg, ← add_div, div_le_one (by linarith)]
        nlinarith
      simp only [polySupport, Set.mem_iUnion, List.mem_singleton, exists_prop, exists_eq_left]
      refine ⟨α', β', γ', hα', hβ', hγ', by dsimp [α']; ring, ?_⟩
      rw [hp, show α = 1 - β - γ by linarith]
      have hdenA : f.eval T.A ≠ 0 := by linarith
      ext <;> (dsimp [α', β', γ', segZero]; field_simp [hdenB, hdenC, hdenA]; ring)
  · have hdef : clipTriangleCanon T f =
        [⟨T.A, T.B, segZero f T.B T.C, triArea_segZero_quad₁ T f hB hC⟩,
         ⟨T.A, segZero f T.B T.C, segZero f T.A T.C, triArea_segZero_quad₂ T f hA hB hC⟩] := by
      simp [clipTriangleCanon, hA, hB, hC]
    rw [hdef]
    have hdenBC : f.eval T.C - f.eval T.B ≠ 0 := by linarith
    have hdenAC : f.eval T.C - f.eval T.A ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · -- DisjointInteriors of the two pieces (separated by the line through `T.A` and `segZero f T.B T.C`)
      simp only [DisjointInteriors, List.pairwise_cons, List.mem_singleton, List.not_mem_nil,
        false_implies, forall_eq, List.Pairwise.nil, and_true, Set.disjoint_left]
      refine ⟨fun p hp1 hp2 => ?_, fun _ => trivial⟩
      let L := edgeHalfPlane T.A (segZero f T.B T.C) T.B
      have hL_lt : L.eval T.B < 0 :=
        edgeHalfPlane_eval_thd T.A (segZero f T.B T.C) T.B
          (by rw [triArea_swap]; exact triArea_segZero_quad₁ T f hB hC)
      have hL_gt : 0 < L.eval (segZero f T.A T.C) := by
        -- `T.B`, `segZero f T.B T.C`, `T.C` are collinear; `segZero f T.A T.C` is on the `T.C` side!
        let sB := f.eval T.C / (f.eval T.C - f.eval T.B)
        let sA := f.eval T.C / (f.eval T.C - f.eval T.A)
        have hsB : 0 < sB := div_pos hC (by linarith)
        have h1sA : 0 < 1 - sA := by dsimp [sA]; rw [sub_pos, div_lt_one (by linarith)]; linarith
        have h1sB : 0 < 1 - sB := by dsimp [sB]; rw [sub_pos, div_lt_one (by linarith)]; linarith
        -- `L.eval (segZero f T.B T.C) = 0`, `L.eval T.A = 0`.
        have hL0 : L.eval T.A = 0 := edgeHalfPlane_eval_fst _ _ _
        have hL1 : L.eval (segZero f T.B T.C) = 0 := edgeHalfPlane_eval_snd _ _ _
        -- Express `segZero f T.B T.C` as `sB • T.B + (1 - sB) • T.C`:
        have hC_pos : 0 < L.eval T.C := by
          have hP : segZero f T.B T.C = sB • T.B + (1 - sB) • T.C := by
            ext <;> dsimp [segZero, sB] <;> field_simp [hdenBC] <;> ring
          have hev : L.eval (segZero f T.B T.C) = 0 * L.eval T.A + sB * L.eval T.B + (1 - sB) * L.eval T.C := by
            rw [hP, ← L.eval_affine 0 sB (1 - sB) (by ring)]
            simp
          rw [hL1, zero_mul, zero_add] at hev
          nlinarith
        have hPA : segZero f T.A T.C = sA • T.A + (1 - sA) • T.C := by
          ext <;> dsimp [segZero, sA] <;> field_simp [hdenAC] <;> ring
        rw [hPA, show sA • T.A + (1 - sA) • T.C = sA • T.A + (0 : ℝ) • T.B + (1 - sA) • T.C by simp,
          L.eval_affine sA 0 (1 - sA) (by ring), hL0]
        nlinarith
      rcases hp1 with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
      rcases hp2 with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hp2⟩
      have h1 : L.eval (α₁ • T.A + β₁ • T.B + γ₁ • segZero f T.B T.C) < 0 := by
        rw [L.eval_affine α₁ β₁ γ₁ hsum₁, edgeHalfPlane_eval_fst, edgeHalfPlane_eval_snd]
        nlinarith
      have h2 : 0 < L.eval (α₂ • T.A + β₂ • segZero f T.B T.C + γ₂ • segZero f T.A T.C) := by
        rw [L.eval_affine α₂ β₂ γ₂ hsum₂, edgeHalfPlane_eval_fst, edgeHalfPlane_eval_snd]
        nlinarith
      rw [← hp2] at h2
      linarith
    · intro T' hT' p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT'
      rcases hT' with rfl | rfl
      · rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        refine ⟨⟨α, β + γ * (f.eval T.C / (f.eval T.C - f.eval T.B)),
            γ * (-f.eval T.B / (f.eval T.C - f.eval T.B)), hα,
            by exact add_nonneg hβ (mul_nonneg hγ (div_nonneg hC.le (by linarith))),
            mul_nonneg hγ (div_nonneg (by linarith) (by linarith)), ?_, ?_⟩, ?_⟩
        · have hb : f.eval T.C / (f.eval T.C - f.eval T.B) +
              -f.eval T.B / (f.eval T.C - f.eval T.B) = 1 := by field_simp [hdenBC]; ring
          linear_combination hsum + γ * hb
        · ext <;> dsimp [segZero] <;> field_simp [hdenBC] <;> ring
        · change f.eval (α • T.A + β • T.B + γ • segZero f T.B T.C) ≤ 0
          rw [f.eval_affine α β γ hsum, segZero_eval f T.B T.C hdenBC]
          nlinarith
      · rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        refine ⟨⟨α + γ * (f.eval T.C / (f.eval T.C - f.eval T.A)),
            β * (f.eval T.C / (f.eval T.C - f.eval T.B)),
            β * (-f.eval T.B / (f.eval T.C - f.eval T.B)) +
              γ * (-f.eval T.A / (f.eval T.C - f.eval T.A)),
            add_nonneg hα (mul_nonneg hγ (div_nonneg hC.le (by linarith))),
            mul_nonneg hβ (div_nonneg hC.le (by linarith)),
            add_nonneg (mul_nonneg hβ (div_nonneg (by linarith) (by linarith)))
              (mul_nonneg hγ (div_nonneg (by linarith) (by linarith))), ?_, ?_⟩, ?_⟩
        · have hb : f.eval T.C / (f.eval T.C - f.eval T.B) +
              -f.eval T.B / (f.eval T.C - f.eval T.B) = 1 := by field_simp [hdenBC]; ring
          have ha : f.eval T.C / (f.eval T.C - f.eval T.A) +
              -f.eval T.A / (f.eval T.C - f.eval T.A) = 1 := by field_simp [hdenAC]; ring
          linear_combination hsum + β * hb + γ * ha
        · ext <;> dsimp [segZero] <;> field_simp [hdenBC, hdenAC] <;> ring
        · change f.eval (α • T.A + β • segZero f T.B T.C + γ • segZero f T.A T.C) ≤ 0
          rw [f.eval_affine α β γ hsum, segZero_eval f T.B T.C hdenBC,
            segZero_eval f T.A T.C hdenAC]
          nlinarith
    · intro p ⟨⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩, hfp⟩
      change f.eval p < 0 at hfp
      rw [hp, f.eval_affine α β γ hsum] at hfp
      simp only [polySupport, Set.mem_iUnion, List.mem_cons, exists_prop]
      by_cases hcmp : γ * f.eval T.C ≤ β * (-f.eval T.B)
      · refine ⟨_, Or.inl rfl, α, β - γ * f.eval T.C / (-f.eval T.B),
            γ * (f.eval T.C - f.eval T.B) / (-f.eval T.B), hα, ?_, ?_, ?_, ?_⟩
        · rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith
        · exact div_nonneg (mul_nonneg hγ (by linarith)) (by linarith)
        · have hB0 : f.eval T.B ≠ 0 := by linarith
          rw [show α = 1 - β - γ by linarith]
          field_simp [hB0]; ring
        · rw [hp]; ext <;> dsimp [segZero] <;>
            field_simp [hdenBC, show f.eval T.B ≠ 0 by linarith] <;> ring
      · have hcmp' : β * (-f.eval T.B) < γ * f.eval T.C := lt_of_not_ge hcmp
        let w2 := β * (f.eval T.C - f.eval T.B) / f.eval T.C
        let w3 := (γ * f.eval T.C - β * (-f.eval T.B)) * (f.eval T.C - f.eval T.A) /
          (f.eval T.C * (-f.eval T.A))
        let w1 := α - (γ * f.eval T.C - β * (-f.eval T.B)) / (-f.eval T.A)
        have hw1 : 0 ≤ w1 := by
          dsimp [w1]; rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith
        have hw2 : 0 ≤ w2 := div_nonneg (mul_nonneg hβ (by linarith)) hC.le
        have hw3 : 0 ≤ w3 := div_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg hC.le (by linarith))
        refine ⟨_, Or.inr (Or.inl rfl), w1, w2, w3, hw1, hw2, hw3, ?_, ?_⟩
        · dsimp [w1, w2, w3]
          have hA0 : f.eval T.A ≠ 0 := by linarith
          have hC0 : f.eval T.C ≠ 0 := by linarith
          rw [show α = 1 - β - γ by linarith]
          field_simp [hA0, hC0]; ring
        · rw [hp]; ext <;> dsimp [w1, w2, w3, segZero] <;>
            field_simp [hdenBC, hdenAC, show f.eval T.A ≠ 0 by linarith,
              show f.eval T.C ≠ 0 by linarith] <;> ring

private lemma disjoint_interiors_of_closedSet_subset {T₁ T₂ W₁ W₂ : Triangle}
    (h1 : W₁.closedSet ⊆ T₁.closedSet) (h2 : W₂.closedSet ⊆ T₂.closedSet)
    (hdisj : Disjoint T₁.interior T₂.interior) :
    Disjoint W₁.interior W₂.interior := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have hopen : IsOpen (W₁.interior ∩ W₂.interior) :=
    W₁.isOpen_interior.inter W₂.isOpen_interior
  have hpT₁ : p ∈ closure T₁.interior := by
    rw [T₁.closure_interior_eq]; exact h1 (W₁.interior_subset_closedSet hp1)
  obtain ⟨q, hq_int, hqT₁⟩ := mem_closure_iff.mp hpT₁ _ hopen ⟨hp1, hp2⟩
  have hqT₂ : q ∈ closure T₂.interior := by
    rw [T₂.closure_interior_eq]; exact h2 (W₂.interior_subset_closedSet hq_int.2)
  obtain ⟨r, hr_int, hrT₂⟩ := mem_closure_iff.mp hqT₂ _
    (hopen.inter T₁.isOpen_interior) ⟨hq_int, hqT₁⟩
  exact (Set.disjoint_left.mp hdisj) hr_int.2 hrT₂

lemma clipTriangle_props (T : Triangle) (f : AffineFn) :
    DisjointInteriors (clipTriangle T f) ∧
    (∀ T' ∈ clipTriangle T f, T'.closedSet ⊆ T.closedSet ∩ {p | f.eval p ≤ 0}) ∧
    (T.closedSet ∩ {p | f.eval p < 0} ⊆ polySupport (clipTriangle T f)) := by
  unfold clipTriangle
  split_ifs with h1 h2 h3 h4
  · refine ⟨by simp [DisjointInteriors], ?_, ?_⟩
    · intro T' hT' p hp
      simp only [List.mem_singleton] at hT'; subst hT'
      refine ⟨hp, ?_⟩
      rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      change f.eval (α • T'.A + β • T'.B + γ • T'.C) ≤ 0
      rw [f.eval_affine α β γ hsum]
      nlinarith [h1.1, h1.2.1, h1.2.2]
    · intro p ⟨hp, _⟩
      simp only [polySupport, Set.mem_iUnion, List.mem_singleton, exists_prop, exists_eq_left]
      exact hp
  · refine ⟨by simp [DisjointInteriors], by simp, ?_⟩
    intro p ⟨⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩, hfp⟩
    change f.eval p < 0 at hfp
    rw [hp, f.eval_affine α β γ hsum] at hfp
    exfalso; nlinarith [h2.1, h2.2.1, h2.2.2]
  · exact clipTriangleCanon_props T f h3
  · have h := clipTriangleCanon_props T.rotLeft f h4
    rwa [T.rotLeft_closedSet] at h
  · have hcase : (f.eval T.rotLeft.rotLeft.A < 0 ∧ 0 ≤ f.eval T.rotLeft.rotLeft.B ∧
        0 ≤ f.eval T.rotLeft.rotLeft.C) ∨
        (f.eval T.rotLeft.rotLeft.A < 0 ∧ f.eval T.rotLeft.rotLeft.B < 0 ∧
        0 < f.eval T.rotLeft.rotLeft.C) := by
      dsimp [Triangle.rotLeft] at h4 ⊢
      rcases lt_or_ge (f.eval T.A) 0 with hA | hA <;>
        rcases lt_or_ge (f.eval T.B) 0 with hB | hB <;>
        rcases lt_or_ge (f.eval T.C) 0 with hC | hC
      · exfalso; exact h1 ⟨hA.le, hB.le, hC.le⟩
      · exfalso
        rcases eq_or_lt_of_le hC with hC0 | hC0
        · exact h1 ⟨hA.le, hB.le, hC0.symm.le⟩
        · exact h3 (Or.inr ⟨hA, hB, hC0⟩)
      · rcases eq_or_lt_of_le hB with hB0 | hB0
        · exfalso; exact h1 ⟨hA.le, hB0.symm.le, hC.le⟩
        · exact Or.inr ⟨hC, hA, hB0⟩
      · exfalso; exact h3 (Or.inl ⟨hA, hB, hC⟩)
      · exfalso
        rcases eq_or_lt_of_le hA with hA0 | hA0
        · exact h1 ⟨hA0.symm.le, hB.le, hC.le⟩
        · exact h4 (Or.inr ⟨hB, hC, hA0⟩)
      · exfalso; exact h4 (Or.inl ⟨hB, hC, hA⟩)
      · exact Or.inl ⟨hC, hA, hB⟩
      · exfalso; exact h2 ⟨hA, hB, hC⟩
    have h := clipTriangleCanon_props T.rotLeft.rotLeft f hcase
    rwa [T.rotLeft.rotLeft_closedSet, T.rotLeft_closedSet] at h

/-- Clip a list of triangles against `{p | f.eval p ≤ 0}`. -/
def clipList (L : List Triangle) (f : AffineFn) : List Triangle :=
  L.flatMap (fun T => clipTriangle T f)

lemma clipList_props (L : List Triangle) (hL : DisjointInteriors L) (f : AffineFn) :
    DisjointInteriors (clipList L f) ∧
    (∀ T' ∈ clipList L f, T'.closedSet ⊆ polySupport L ∩ {p | f.eval p ≤ 0}) ∧
    (polySupport L ∩ {p | f.eval p < 0} ⊆ polySupport (clipList L f)) := by
  induction L with
  | nil => simp [clipList, DisjointInteriors, polySupport]
  | cons T ts ih =>
    rw [DisjointInteriors, List.pairwise_cons] at hL
    have ⟨ihD, ihSub, ihCov⟩ := ih hL.2
    have ⟨cD, cSub, cCov⟩ := clipTriangle_props T f
    refine ⟨?_, ?_, ?_⟩
    · simp only [clipList, List.flatMap_cons, DisjointInteriors, List.pairwise_append]
      refine ⟨cD, ihD, ?_⟩
      intro T₁ hT₁ T₂ hT₂
      simp only [List.mem_flatMap] at hT₂
      rcases hT₂ with ⟨T', hT'ts, hT₂⟩
      exact disjoint_interiors_of_closedSet_subset
        (fun _ hp => (cSub T₁ hT₁ hp).1)
        (fun _ hp => ((clipTriangle_props T' f).2.1 T₂ hT₂ hp).1)
        (hL.1 T' hT'ts)
    · intro T' hT' p hp
      simp only [clipList, List.flatMap_cons, List.mem_append] at hT'
      rcases hT' with hT' | hT'
      · have hp' := cSub T' hT' hp
        refine ⟨?_, hp'.2⟩
        simp only [polySupport, Set.mem_iUnion, List.mem_cons, exists_prop]
        exact ⟨T, Or.inl rfl, hp'.1⟩
      · have hp' := ihSub T' hT' hp
        refine ⟨?_, hp'.2⟩
        have hp1 := hp'.1
        simp only [polySupport, Set.mem_iUnion, exists_prop] at hp1 ⊢
        rcases hp1 with ⟨T'', hT'', hp''⟩
        exact ⟨T'', List.mem_cons_of_mem T hT'', hp''⟩
    · intro p ⟨hpL, hfp⟩
      simp only [polySupport, Set.mem_iUnion, List.mem_cons, exists_prop] at hpL
      simp only [clipList, List.flatMap_cons, polySupport, Set.mem_iUnion, List.mem_append,
        exists_prop]
      rcases hpL with ⟨T', rfl | hT', hpT'⟩
      · have h := cCov ⟨hpT', hfp⟩
        simp only [polySupport, Set.mem_iUnion, exists_prop] at h
        rcases h with ⟨W, hW, hpW⟩
        exact ⟨W, Or.inl hW, hpW⟩
      · have hpL' : p ∈ polySupport ts := by
          simp only [polySupport, Set.mem_iUnion, exists_prop]
          exact ⟨T', hT', hpT'⟩
        have h := ihCov ⟨hpL', hfp⟩
        simp only [polySupport, Set.mem_iUnion, exists_prop] at h
        rcases h with ⟨W, hW, hpW⟩
        exact ⟨W, Or.inr hW, hpW⟩

/-- Clip triangle `U` against triangle `V`, producing pairwise interior-disjoint triangles
whose union lies in `U.closedSet ∩ V.closedSet` and covers `U.interior ∩ V.interior`. -/
def clipAgainstTriangle (U V : Triangle) : List Triangle :=
  let L₁ := clipList [U] (edgeHalfPlane V.B V.C V.A)
  let L₂ := clipList L₁ (edgeHalfPlane V.C V.A V.B)
  clipList L₂ (edgeHalfPlane V.A V.B V.C)

lemma clipAgainstTriangle_props (U V : Triangle) :
    DisjointInteriors (clipAgainstTriangle U V) ∧
    (∀ W ∈ clipAgainstTriangle U V, W.closedSet ⊆ U.closedSet ∩ V.closedSet) ∧
    (U.interior ∩ V.interior ⊆ polySupport (clipAgainstTriangle U V)) := by
  let fA := edgeHalfPlane V.B V.C V.A
  let fB := edgeHalfPlane V.C V.A V.B
  let fC := edgeHalfPlane V.A V.B V.C
  have h0 : DisjointInteriors [U] := by simp [DisjointInteriors]
  have ⟨d1, s1, c1⟩ := clipList_props [U] h0 fA
  have ⟨d2, s2, c2⟩ := clipList_props _ d1 fB
  have ⟨d3, s3, c3⟩ := clipList_props _ d2 fC
  refine ⟨d3, ?_, ?_⟩
  · intro W hW p hp
    have ⟨hp3L, hp3R⟩ := s3 W hW hp
    have hp2 : p ∈ polySupport (clipList [U] fA) ∧ fB.eval p ≤ 0 := by
      simp only [polySupport, Set.mem_iUnion, exists_prop] at hp3L
      rcases hp3L with ⟨W₂, hW₂, hpW₂⟩
      exact s2 W₂ hW₂ hpW₂
    have hp1 : p ∈ polySupport [U] ∧ fA.eval p ≤ 0 := by
      have hp2L := hp2.1
      simp only [polySupport, Set.mem_iUnion, exists_prop] at hp2L
      rcases hp2L with ⟨W₁, hW₁, hpW₁⟩
      exact s1 W₁ hW₁ hpW₁
    have hpU : p ∈ U.closedSet := by simpa [polySupport] using hp1.1
    have hpV : p ∈ V.closedSet := (V.mem_closedSet_iff_halfPlanes p).mpr ⟨hp1.2, hp2.2, hp3R⟩
    exact ⟨hpU, hpV⟩
  · intro p ⟨hpU, hpV⟩
    have ⟨hfA, hfB, hfC⟩ := V.interior_halfPlanes hpV
    have hpU' : p ∈ polySupport [U] := by simp [polySupport, U.interior_subset_closedSet hpU]
    have hp1 : p ∈ polySupport (clipList [U] fA) := c1 ⟨hpU', hfA⟩
    have hp2 : p ∈ polySupport (clipList (clipList [U] fA) fB) := c2 ⟨hp1, hfB⟩
    exact c3 ⟨hp2, hfC⟩

private lemma polySupport_isClosed (L : List Triangle) : IsClosed (polySupport L) := by
  induction L with
  | nil => simp [polySupport]
  | cons T ts ih =>
    have hun : polySupport (T :: ts) = T.closedSet ∪ polySupport ts := by
      ext p; simp [polySupport]
    rw [hun]
    exact T.isClosed_closedSet.union ih

private lemma polySupport_eq_of_dense_inter {L₁ L₂ L : List Triangle}
    (hsub : ∀ W ∈ L, W.closedSet ⊆ polySupport L₁ ∧ W.closedSet ⊆ polySupport L₂)
    (hcov : ∀ T₁ ∈ L₁, ∀ T₂ ∈ L₂, T₁.interior ∩ T₂.interior ⊆ polySupport L)
    (hL₁₂ : polySupport L₁ = polySupport L₂) :
    polySupport L = polySupport L₁ := by
  apply Set.Subset.antisymm
  · intro p hp
    simp only [polySupport, Set.mem_iUnion, exists_prop] at hp
    rcases hp with ⟨W, hW, hpW⟩
    exact (hsub W hW).1 hpW
  · intro p hp
    have hcl : p ∈ closure (polySupport L) := by
      rw [mem_closure_iff]
      intro U hU hpU
      simp only [polySupport, Set.mem_iUnion, exists_prop] at hp
      rcases hp with ⟨T₁, hT₁, hpT₁⟩
      rw [← T₁.closure_interior_eq, mem_closure_iff] at hpT₁
      obtain ⟨q, hqU, hqT₁⟩ := hpT₁ U hU hpU
      have hqL₂ : q ∈ polySupport L₂ := by
        rw [← hL₁₂]
        simp only [polySupport, Set.mem_iUnion, exists_prop]
        exact ⟨T₁, hT₁, T₁.interior_subset_closedSet hqT₁⟩
      simp only [polySupport, Set.mem_iUnion, exists_prop] at hqL₂
      rcases hqL₂ with ⟨T₂, hT₂, hqT₂⟩
      rw [← T₂.closure_interior_eq, mem_closure_iff] at hqT₂
      obtain ⟨r, hr_int, hrT₂⟩ := hqT₂ (U ∩ T₁.interior) (hU.inter T₁.isOpen_interior) ⟨hqU, hqT₁⟩
      exact ⟨r, hr_int.1, hcov T₁ hT₁ T₂ hT₂ ⟨hr_int.2, hrT₂⟩⟩
    exact (polySupport_isClosed L).closure_eq ▸ hcl

private lemma disjointInteriors_map_rigid (g : RigidMotion) (L : List Triangle)
    (hL : DisjointInteriors L) : DisjointInteriors (L.map g.mapTriangle) := by
  induction L with
  | nil => simp [DisjointInteriors]
  | cons T ts ih =>
    rw [DisjointInteriors, List.pairwise_cons] at hL
    rw [DisjointInteriors, List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hL.2⟩
    intro T' hT'
    simp only [List.mem_map] at hT'
    rcases hT' with ⟨T₀, hT₀, rfl⟩
    rw [g.mapTriangle_interior, g.mapTriangle_interior, Set.disjoint_image_iff g.injective]
    exact hL.1 T₀ hT₀

private lemma disjointInteriors_flatMap {α : Type*} (L : List α) (f : α → List Triangle)
    (hT : α → Triangle)
    (hL : DisjointInteriors (L.map hT))
    (hf_disj : ∀ a ∈ L, DisjointInteriors (f a))
    (hf_sub : ∀ a ∈ L, ∀ W ∈ f a, W.closedSet ⊆ (hT a).closedSet) :
    DisjointInteriors (L.flatMap f) := by
  induction L with
  | nil => simp [DisjointInteriors]
  | cons a as ih =>
    rw [List.map_cons, DisjointInteriors, List.pairwise_cons] at hL
    simp only [List.flatMap_cons, DisjointInteriors, List.pairwise_append]
    refine ⟨hf_disj a (by simp),
      ih hL.2 (fun b hb => hf_disj b (by simp [hb])) (fun b hb => hf_sub b (by simp [hb])), ?_⟩
    intro W₁ hW₁ W₂ hW₂
    simp only [List.mem_flatMap] at hW₂
    rcases hW₂ with ⟨b, hb, hW₂⟩
    exact disjoint_interiors_of_closedSet_subset
      (hf_sub a (by simp) W₁ hW₁)
      (hf_sub b (by simp [hb]) W₂ hW₂)
      (hL.1 (hT b) (List.mem_map_of_mem hb))

private lemma list_perm_flatMap_comm {α β γ : Type*} (L₁ : List α) (L₂ : List β) (f : α → β → List γ) :
    (L₁.flatMap fun a => L₂.flatMap fun b => f a b).Perm
      (L₂.flatMap fun b => L₁.flatMap fun a => f a b) := by
  induction L₁ with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons]
    refine List.Perm.trans (List.Perm.append_left _ ih) ?_
    clear ih
    induction L₂ with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.flatMap_cons, List.append_assoc]
      refine List.Perm.append_left _ ?_
      refine List.Perm.trans ?_ (List.Perm.append_left _ ihb)
      simp only [← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

private lemma polySupport_map_rigid (g : RigidMotion) (L : List Triangle) :
    polySupport (L.map g.mapTriangle) = g.apply '' polySupport L := by
  ext q
  simp only [polySupport, Set.mem_iUnion, List.mem_map, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, hq⟩
    rw [g.mapTriangle_closedSet] at hq
    rcases hq with ⟨p, hp, rfl⟩
    exact ⟨p, ⟨T, hT, hp⟩, rfl⟩
  · rintro ⟨p, ⟨T, hT, hp⟩, rfl⟩
    refine ⟨g.mapTriangle T, ⟨T, hT, rfl⟩, ?_⟩
    rw [g.mapTriangle_closedSet]
    exact ⟨p, hp, rfl⟩

private lemma polySupport_perm {L₁ L₂ : List Triangle} (h : L₁.Perm L₂) :
    polySupport L₁ = polySupport L₂ := by
  ext p
  simp only [polySupport, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨T, hT, hp⟩ => ⟨T, h.mem_iff.mp hT, hp⟩,
    fun ⟨T, hT, hp⟩ => ⟨T, h.mem_iff.mpr hT, hp⟩⟩

private lemma polySupport_clip_cover_left (U : Triangle) (L₂ : List Triangle)
    (hsub : U.closedSet ⊆ polySupport L₂) :
    polySupport (L₂.flatMap (clipAgainstTriangle U)) = U.closedSet := by
  let L := L₂.flatMap (clipAgainstTriangle U)
  apply Set.Subset.antisymm
  · intro p hp
    simp only [polySupport, Set.mem_iUnion, List.mem_flatMap, exists_prop] at hp
    rcases hp with ⟨W, ⟨V, _, hW⟩, hpW⟩
    exact ((clipAgainstTriangle_props U V).2.1 W hW hpW).1
  · intro p hp
    have hcl : p ∈ closure (polySupport L) := by
      rw [mem_closure_iff]
      intro O hO hpO
      rw [← U.closure_interior_eq, mem_closure_iff] at hp
      obtain ⟨q, hqO, hqU⟩ := hp O hO hpO
      have hqL₂ : q ∈ polySupport L₂ := hsub (U.interior_subset_closedSet hqU)
      simp only [polySupport, Set.mem_iUnion, exists_prop] at hqL₂
      rcases hqL₂ with ⟨V, hV, hqV⟩
      rw [← V.closure_interior_eq, mem_closure_iff] at hqV
      obtain ⟨r, hr_int, hrV⟩ := hqV (O ∩ U.interior) (hO.inter U.isOpen_interior) ⟨hqO, hqU⟩
      have hrW := (clipAgainstTriangle_props U V).2.2 ⟨hr_int.2, hrV⟩
      simp only [polySupport, Set.mem_iUnion, exists_prop] at hrW
      rcases hrW with ⟨W, hW, hrW⟩
      refine ⟨r, hr_int.1, ?_⟩
      simp only [L, polySupport, Set.mem_iUnion, List.mem_flatMap, exists_prop]
      exact ⟨W, ⟨V, hV, hW⟩, hrW⟩
    exact (polySupport_isClosed L).closure_eq ▸ hcl

private lemma polySupport_clip_cover_right (L₁ : List Triangle) (V : Triangle)
    (hsub : V.closedSet ⊆ polySupport L₁) :
    polySupport (L₁.flatMap (fun U => clipAgainstTriangle U V)) = V.closedSet := by
  let L := L₁.flatMap (fun U => clipAgainstTriangle U V)
  apply Set.Subset.antisymm
  · intro p hp
    simp only [polySupport, Set.mem_iUnion, List.mem_flatMap, exists_prop] at hp
    rcases hp with ⟨W, ⟨U, _, hW⟩, hpW⟩
    exact ((clipAgainstTriangle_props U V).2.1 W hW hpW).2
  · intro p hp
    have hcl : p ∈ closure (polySupport L) := by
      rw [mem_closure_iff]
      intro O hO hpO
      rw [← V.closure_interior_eq, mem_closure_iff] at hp
      obtain ⟨q, hqO, hqV⟩ := hp O hO hpO
      have hqL₁ : q ∈ polySupport L₁ := hsub (V.interior_subset_closedSet hqV)
      simp only [polySupport, Set.mem_iUnion, exists_prop] at hqL₁
      rcases hqL₁ with ⟨U, hU, hqU⟩
      rw [← U.closure_interior_eq, mem_closure_iff] at hqU
      obtain ⟨r, hr_int, hrU⟩ := hqU (O ∩ V.interior) (hO.inter V.isOpen_interior) ⟨hqO, hqV⟩
      have hrW := (clipAgainstTriangle_props U V).2.2 ⟨hrU, hr_int.2⟩
      simp only [polySupport, Set.mem_iUnion, exists_prop] at hrW
      rcases hrW with ⟨W, hW, hrW⟩
      refine ⟨r, hr_int.1, ?_⟩
      simp only [L, polySupport, Set.mem_iUnion, List.mem_flatMap, exists_prop]
      exact ⟨W, ⟨U, hU, hW⟩, hrW⟩
    exact (polySupport_isClosed L).closure_eq ▸ hcl

theorem equidecomposable_trans {P Q R : Polygon}
    (hPQ : Equidecomposable P Q) (hQR : Equidecomposable Q R) :
    Equidecomposable P R := by
  rcases hPQ with ⟨ps₁, hD1₁, hD2₁, hS1₁, hS2₁⟩
  rcases hQR with ⟨ps₂, hD1₂, hD2₂, hS1₂, hS2₂⟩
  let pieces : List (Triangle × RigidMotion) :=
    ps₁.flatMap fun p₁ =>
      ps₂.flatMap fun p₂ =>
        (clipAgainstTriangle (p₁.2.mapTriangle p₁.1) p₂.1).map fun W =>
          (p₁.2.inv.mapTriangle W, p₂.2.comp p₁.2)
  have hD_src : DisjointInteriors (pieces.map Prod.fst) := by
    have hmap : pieces.map Prod.fst =
        ps₁.flatMap fun p₁ =>
          (ps₂.flatMap fun p₂ => clipAgainstTriangle (p₁.2.mapTriangle p₁.1) p₂.1).map
            p₁.2.inv.mapTriangle := by
      simp only [pieces, List.map_flatMap, List.map_map]; rfl
    rw [hmap]
    refine disjointInteriors_flatMap ps₁ _ Prod.fst hD1₁ ?_ ?_
    · intro p₁ _
      refine disjointInteriors_map_rigid p₁.2.inv _ ?_
      refine disjointInteriors_flatMap ps₂ _ Prod.fst hD1₂ ?_ ?_
      · intro p₂ _; exact (clipAgainstTriangle_props _ _).1
      · intro p₂ _ W hW; exact fun _ hp => ((clipAgainstTriangle_props _ _).2.1 W hW hp).2
    · intro p₁ _ W hW p hp
      simp only [List.mem_map, List.mem_flatMap] at hW
      rcases hW with ⟨W₀, ⟨p₂, _, hW₀⟩, rfl⟩
      rw [p₁.2.inv.mapTriangle_closedSet] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hqU : q ∈ (p₁.2.mapTriangle p₁.1).closedSet :=
        ((clipAgainstTriangle_props _ _).2.1 W₀ hW₀ hq).1
      rw [p₁.2.mapTriangle_closedSet] at hqU
      rcases hqU with ⟨r, hr, hqr⟩
      have : p₁.2.inv.apply q = r := by rw [← hqr, p₁.2.apply_inv_apply]
      rwa [this]
  have hD_dst : DisjointInteriors (pieces.map (fun p => p.2.mapTriangle p.1)) := by
    have hmap : pieces.map (fun p => p.2.mapTriangle p.1) =
        ps₁.flatMap fun p₁ =>
          ps₂.flatMap fun p₂ =>
            (clipAgainstTriangle (p₁.2.mapTriangle p₁.1) p₂.1).map p₂.2.mapTriangle := by
      simp only [pieces, List.map_flatMap, List.map_map]
      congr 1; funext p₁; congr 1; funext p₂
      apply List.map_congr_left
      intro W _
      ext <;> simp [RigidMotion.mapTriangle]
    rw [hmap]
    have hperm := list_perm_flatMap_comm ps₁ ps₂
      (fun p₁ p₂ => (clipAgainstTriangle (p₁.2.mapTriangle p₁.1) p₂.1).map p₂.2.mapTriangle)
    refine (hperm.symm.pairwise_iff (fun h => h.symm)).mp ?_
    refine disjointInteriors_flatMap ps₂ _ (fun p => p.2.mapTriangle p.1) hD2₂ ?_ ?_
    · intro p₂ _
      have hflat : (ps₁.flatMap fun p₁ =>
          (clipAgainstTriangle (p₁.2.mapTriangle p₁.1) p₂.1).map p₂.2.mapTriangle) =
          (ps₁.flatMap fun p₁ =>
            clipAgainstTriangle (p₁.2.mapTriangle p₁.1) p₂.1).map p₂.2.mapTriangle := by
        simp [List.map_flatMap]
      rw [hflat]
      refine disjointInteriors_map_rigid p₂.2 _ ?_
      refine disjointInteriors_flatMap ps₁ _ (fun p => p.2.mapTriangle p.1) hD2₁ ?_ ?_
      · intro p₁ _; exact (clipAgainstTriangle_props _ _).1
      · intro p₁ _ W hW; exact fun _ hp => ((clipAgainstTriangle_props _ _).2.1 W hW hp).1
    · intro p₂ _ W hW p hp
      simp only [List.mem_flatMap, List.mem_map] at hW
      rcases hW with ⟨p₁, _, W₀, hW₀, rfl⟩
      rw [p₂.2.mapTriangle_closedSet] at hp ⊢
      rcases hp with ⟨q, hq, rfl⟩
      exact ⟨q, ((clipAgainstTriangle_props _ _).2.1 W₀ hW₀ hq).2, rfl⟩
  have hS_src : polySupport (pieces.map Prod.fst) = P.support := by
    rw [← hS1₁]
    ext p
    simp only [pieces, List.map_flatMap, List.map_map, polySupport, Set.mem_iUnion,
      List.mem_flatMap, List.mem_map, exists_prop]
    constructor
    · rintro ⟨_, ⟨p₁, hp₁, p₂, _, W₀, hW₀, rfl⟩, hp⟩
      refine ⟨p₁.1, ⟨p₁, hp₁, rfl⟩, ?_⟩
      change p ∈ (p₁.2.inv.mapTriangle W₀).closedSet at hp
      rw [p₁.2.inv.mapTriangle_closedSet] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hqU : q ∈ (p₁.2.mapTriangle p₁.1).closedSet :=
        ((clipAgainstTriangle_props _ _).2.1 W₀ hW₀ hq).1
      rw [p₁.2.mapTriangle_closedSet] at hqU
      rcases hqU with ⟨r, hr, hqr⟩
      rwa [← hqr, p₁.2.apply_inv_apply]
    · rintro ⟨_, ⟨p₁, hp₁, rfl⟩, hp⟩
      have hsub : (p₁.2.mapTriangle p₁.1).closedSet ⊆ polySupport (ps₂.map Prod.fst) := by
        rw [hS1₂, ← hS2₁]
        intro q hq
        simp only [polySupport, Set.mem_iUnion, List.mem_map, exists_prop]
        exact ⟨_, ⟨p₁, hp₁, rfl⟩, hq⟩
      have hcov := polySupport_clip_cover_left (p₁.2.mapTriangle p₁.1) (ps₂.map Prod.fst) hsub
      have hqp : p₁.2.apply p ∈ (p₁.2.mapTriangle p₁.1).closedSet := by
        rw [p₁.2.mapTriangle_closedSet]; exact ⟨p, hp, rfl⟩
      rw [← hcov] at hqp
      simp only [polySupport, Set.mem_iUnion, List.mem_flatMap, List.mem_map, exists_prop] at hqp
      rcases hqp with ⟨W₀, ⟨_, ⟨p₂, hp₂, rfl⟩, hW₀⟩, hqW₀⟩
      refine ⟨p₁.2.inv.mapTriangle W₀, ⟨p₁, hp₁, p₂, hp₂, W₀, hW₀, rfl⟩, ?_⟩
      rw [p₁.2.inv.mapTriangle_closedSet]
      exact ⟨p₁.2.apply p, hqW₀, p₁.2.apply_inv_apply p⟩
  have hS_dst : polySupport (pieces.map (fun p => p.2.mapTriangle p.1)) = R.support := by
    rw [← hS2₂]
    have hmap : pieces.map (fun p => p.2.mapTriangle p.1) =
        ps₁.flatMap fun p₁ =>
          ps₂.flatMap fun p₂ =>
            (clipAgainstTriangle (p₁.2.mapTriangle p₁.1) p₂.1).map p₂.2.mapTriangle := by
      simp only [pieces, List.map_flatMap, List.map_map]
      congr 1; funext p₁; congr 1; funext p₂
      apply List.map_congr_left
      intro W _
      ext <;> simp [RigidMotion.mapTriangle]
    rw [hmap]
    ext p
    simp only [polySupport, Set.mem_iUnion, List.mem_flatMap, List.mem_map, exists_prop]
    constructor
    · rintro ⟨_, ⟨p₁, _, p₂, hp₂, W₀, hW₀, rfl⟩, hp⟩
      refine ⟨p₂.2.mapTriangle p₂.1, ⟨p₂, hp₂, rfl⟩, ?_⟩
      rw [p₂.2.mapTriangle_closedSet] at hp ⊢
      rcases hp with ⟨q, hq, rfl⟩
      exact ⟨q, ((clipAgainstTriangle_props _ _).2.1 W₀ hW₀ hq).2, rfl⟩
    · rintro ⟨_, ⟨p₂, hp₂, rfl⟩, hp⟩
      rw [p₂.2.mapTriangle_closedSet] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hsub : p₂.1.closedSet ⊆ polySupport (ps₁.map (fun p => p.2.mapTriangle p.1)) := by
        rw [hS2₁, ← hS1₂]
        intro r hr
        simp only [polySupport, Set.mem_iUnion, List.mem_map, exists_prop]
        exact ⟨p₂.1, ⟨p₂, hp₂, rfl⟩, hr⟩
      have hcov := polySupport_clip_cover_right (ps₁.map (fun p => p.2.mapTriangle p.1)) p₂.1 hsub
      rw [← hcov] at hq
      simp only [polySupport, Set.mem_iUnion, List.mem_flatMap, List.mem_map, exists_prop] at hq
      rcases hq with ⟨W₀, ⟨_, ⟨p₁, hp₁, rfl⟩, hW₀⟩, hqW₀⟩
      refine ⟨p₂.2.mapTriangle W₀, ⟨p₁, hp₁, p₂, hp₂, W₀, hW₀, rfl⟩, ?_⟩
      rw [p₂.2.mapTriangle_closedSet]
      exact ⟨q, hqW₀, rfl⟩
  exact ⟨pieces, hD_src, hD_dst, hS_src, hS_dst⟩

/-! ### 6. Rectangles and rectangle-to-rectangle dissection -/

/-- Axis-aligned rectangle `[0, w] × [0, h]` represented as two triangles. -/
def axisRect (w h : ℝ) (hw : 0 < w) (hh : 0 < h) : Polygon where
  pieces :=
    [⟨(0, 0), (w, 0), (w, h), by unfold triArea signedTriArea det2; simp; positivity⟩,
     ⟨(0, 0), (w, h), (0, h), by unfold triArea signedTriArea det2; simp; positivity⟩]
  disjoint := by
    simp only [DisjointInteriors, List.pairwise_cons, List.mem_singleton, List.not_mem_nil,
      false_implies, forall_eq, List.Pairwise.nil, and_true, Set.disjoint_left]
    refine ⟨fun p hp1 hp2 => ?_, fun _ => trivial⟩
    rcases hp1 with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
    rcases hp2 with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hp2⟩
    have hx := congrArg Prod.fst hp2
    have hy := congrArg Prod.snd hp2
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero,
      Prod.snd_add, Prod.smul_snd, zero_add] at hx hy
    -- `h * x - w * y`: positive on `T₁.interior`, negative on `T₂.interior`.
    have h1 : 0 < h * (β₁ * w + γ₁ * w) - w * (γ₁ * h) := by
      rw [show h * (β₁ * w + γ₁ * w) - w * (γ₁ * h) = β₁ * w * h by ring]
      positivity
    have h2 : h * (β₂ * w) - w * (β₂ * h + γ₂ * h) < 0 := by
      rw [show h * (β₂ * w) - w * (β₂ * h + γ₂ * h) = -(γ₂ * w * h) by ring]
      nlinarith [mul_pos hγ₂ (mul_pos hw hh)]
    have heq : h * (β₁ * w + γ₁ * w) - w * (γ₁ * h) = h * (β₂ * w) - w * (β₂ * h + γ₂ * h) := by
      rw [hx, hy]
    linarith

lemma axisRect_support (w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    (axisRect w h hw hh).support = Set.Icc (0 : ℝ) w ×ˢ Set.Icc (0 : ℝ) h := by
  ext ⟨x, y⟩
  simp only [Polygon.support, polySupport, axisRect, Set.mem_iUnion, List.mem_cons,
    List.not_mem_nil, or_false, exists_prop, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨T, rfl | rfl, α, β, γ, hα, hβ, hγ, hsum, hxy⟩
    · have hx : x = β * w + γ * w := by simpa using (congrArg Prod.fst hxy)
      have hy : y = γ * h := by simpa using (congrArg Prod.snd hxy)
      subst hx; subst hy
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · have hx : x = β * w := by simpa using (congrArg Prod.fst hxy)
      have hy : y = β * h + γ * h := by simpa using (congrArg Prod.snd hxy)
      subst hx; subst hy
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    by_cases hdiag : y * w ≤ x * h
    · refine ⟨_, Or.inl rfl, 1 - x / w, x / w - y / h, y / h, ?_, ?_, ?_, ?_, ?_⟩
      · rw [sub_nonneg, div_le_one hw]; exact hx1
      · rw [sub_nonneg, div_le_div_iff₀ hh hw]; exact hdiag
      · exact div_nonneg hy0 hh.le
      · ring
      · ext <;> (simp; field_simp [hw.ne', hh.ne']; first | done | ring)
    · have hdiag' : x * h ≤ y * w := le_of_not_ge hdiag
      refine ⟨_, Or.inr rfl, 1 - y / h, x / w, y / h - x / w, ?_, ?_, ?_, ?_, ?_⟩
      · rw [sub_nonneg, div_le_one hh]; exact hy1
      · exact div_nonneg hx0 hw.le
      · rw [sub_nonneg, div_le_div_iff₀ hw hh]; exact hdiag'
      · ring
      · ext <;> (simp; field_simp [hw.ne', hh.ne']; first | done | ring)

lemma axisRect_area (w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    (axisRect w h hw hh).area = w * h := by
  simp only [Polygon.area, polyArea, axisRect, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Triangle.area, triArea, signedTriArea, det2]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
  rw [abs_of_pos (by nlinarith), abs_of_pos (by nlinarith)]
  ring

private lemma polySupport_translate_rect (dx dy w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    polySupport ((axisRect w h hw hh).pieces.map (RigidMotion.trans dx dy).mapTriangle) =
      Set.Icc dx (dx + w) ×ˢ Set.Icc dy (dy + h) := by
  rw [polySupport_map_rigid]
  change (RigidMotion.trans dx dy).apply '' (axisRect w h hw hh).support = _
  rw [axisRect_support]
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, RigidMotion.apply_trans]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, hxy⟩
    have hx := congrArg Prod.fst hxy
    have hy := congrArg Prod.snd hxy
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    exact ⟨(x - dx, y - dy), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      by ext <;> simp⟩

private lemma disjoint_interiors_of_disjoint_closedSet {L₁ L₂ : List Triangle}
    (h1 : DisjointInteriors L₁) (h2 : DisjointInteriors L₂)
    (hdisj : ∀ T₁ ∈ L₁, ∀ T₂ ∈ L₂, Disjoint T₁.interior T₂.interior) :
    DisjointInteriors (L₁ ++ L₂) := by
  simp only [DisjointInteriors, List.pairwise_append]
  exact ⟨h1, h2, hdisj⟩

private lemma disjoint_interiors_rect_split_y (w h₁ h₂ : ℝ)
    (hw : 0 < w) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    ∀ T₁ ∈ (axisRect w h₁ hw hh₁).pieces,
    ∀ T₂ ∈ ((axisRect w h₂ hw hh₂).pieces.map (RigidMotion.trans 0 h₁).mapTriangle),
    Disjoint T₁.interior T₂.interior := by
  intro T₁ hT₁ T₂ hT₂
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have hp1' : p ∈ Set.Icc 0 w ×ˢ Set.Icc 0 h₁ := by
    have := T₁.interior_subset_closedSet hp1
    rw [← axisRect_support w h₁ hw hh₁]
    simp only [Polygon.support, polySupport, Set.mem_iUnion, exists_prop]
    exact ⟨T₁, hT₁, this⟩
  have hp2' : p ∈ Set.Icc 0 (0 + w) ×ˢ Set.Icc h₁ (h₁ + h₂) := by
    have := T₂.interior_subset_closedSet hp2
    rw [← polySupport_translate_rect 0 h₁ w h₂ hw hh₂]
    simp only [polySupport, Set.mem_iUnion, exists_prop]
    exact ⟨T₂, hT₂, this⟩
  -- Since `T₁.interior` and `T₂.interior` are open and `⊆ {p.2 ≤ h₁}` and `{p.2 ≥ h₁}`,
  -- wait: `T₁.interior` is open, so `p.2 < h₁`! Let's prove `p.2 < h₁` directly from `T₁.interior`!
  have hp1_lt : p.2 < h₁ := by
    simp only [axisRect, List.mem_cons, List.not_mem_nil, or_false] at hT₁
    rcases hT₁ with rfl | rfl <;> rcases hp1 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, zero_add]
      have hγ1 : γ < 1 := by linarith
      nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
      have hα1 : β + γ < 1 := by linarith
      nlinarith
  linarith [hp2'.2.1]

private lemma disjoint_interiors_rect_split_x (w₁ w₂ h : ℝ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hh : 0 < h) :
    ∀ T₁ ∈ (axisRect w₁ h hw₁ hh).pieces,
    ∀ T₂ ∈ ((axisRect w₂ h hw₂ hh).pieces.map (RigidMotion.trans w₁ 0).mapTriangle),
    Disjoint T₁.interior T₂.interior := by
  intro T₁ hT₁ T₂ hT₂
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have hp2' : p ∈ Set.Icc w₁ (w₁ + w₂) ×ˢ Set.Icc 0 (0 + h) := by
    have := T₂.interior_subset_closedSet hp2
    rw [← polySupport_translate_rect w₁ 0 w₂ h hw₂ hh]
    simp only [polySupport, Set.mem_iUnion, exists_prop]
    exact ⟨T₂, hT₂, this⟩
  have hp1_lt : p.1 < w₁ := by
    simp only [axisRect, List.mem_cons, List.not_mem_nil, or_false] at hT₁
    rcases hT₁ with rfl | rfl <;> rcases hp1 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ <;>
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, zero_add]
    · have : β + γ < 1 := by linarith
      nlinarith
    · have : β < 1 := by linarith
      nlinarith
  linarith [hp2'.1.1]

/-- Two vertically stacked rectangles of the same width `w` form `[0, w] × [0, h₁ + h₂]`. -/
lemma rect_stack_y (w h₁ h₂ : ℝ) (hw : 0 < w) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    let bot := (axisRect w h₁ hw hh₁).pieces
    let top := (axisRect w h₂ hw hh₂).pieces.map (RigidMotion.trans 0 h₁).mapTriangle
    DisjointInteriors (bot ++ top) ∧
    polySupport (bot ++ top) = (axisRect w (h₁ + h₂) hw (add_pos hh₁ hh₂)).support := by
  refine ⟨disjoint_interiors_of_disjoint_closedSet (axisRect w h₁ hw hh₁).disjoint
    (disjointInteriors_map_rigid _ _ (axisRect w h₂ hw hh₂).disjoint)
    (disjoint_interiors_rect_split_y w h₁ h₂ hw hh₁ hh₂), ?_⟩
  rw [axisRect_support]
  ext ⟨x, y⟩
  have hun : polySupport ((axisRect w h₁ hw hh₁).pieces ++
      (axisRect w h₂ hw hh₂).pieces.map (RigidMotion.trans 0 h₁).mapTriangle) =
      (axisRect w h₁ hw hh₁).support ∪
      polySupport ((axisRect w h₂ hw hh₂).pieces.map (RigidMotion.trans 0 h₁).mapTriangle) := by
    ext q
    simp only [Polygon.support, polySupport, Set.mem_union, Set.mem_iUnion, List.mem_append,
      exists_prop]
    exact ⟨fun ⟨T, hT, hq⟩ => hT.elim (fun h => Or.inl ⟨T, h, hq⟩) (fun h => Or.inr ⟨T, h, hq⟩),
      fun h => h.elim (fun ⟨T, hT, hq⟩ => ⟨T, Or.inl hT, hq⟩) (fun ⟨T, hT, hq⟩ => ⟨T, Or.inr hT, hq⟩)⟩
  rw [hun, axisRect_support, polySupport_translate_rect]
  simp only [Set.mem_union, Set.mem_prod, Set.mem_Icc, zero_add]
  constructor
  · rintro (⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩)
    · exact ⟨⟨hx0, hx1⟩, ⟨hy0, by linarith⟩⟩
    · exact ⟨⟨hx0, hx1⟩, ⟨by linarith, hy1⟩⟩
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rcases le_or_gt y h₁ with hy | hy
    · exact Or.inl ⟨⟨hx0, hx1⟩, ⟨hy0, hy⟩⟩
    · exact Or.inr ⟨⟨hx0, hx1⟩, ⟨hy.le, hy1⟩⟩

/-- Two horizontally adjacent rectangles of the same height `h` form `[0, w₁ + w₂] × [0, h]`. -/
lemma rect_stack_x (w₁ w₂ h : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hh : 0 < h) :
    let left := (axisRect w₁ h hw₁ hh).pieces
    let right := (axisRect w₂ h hw₂ hh).pieces.map (RigidMotion.trans w₁ 0).mapTriangle
    DisjointInteriors (left ++ right) ∧
    polySupport (left ++ right) = (axisRect (w₁ + w₂) h (add_pos hw₁ hw₂) hh).support := by
  refine ⟨disjoint_interiors_of_disjoint_closedSet (axisRect w₁ h hw₁ hh).disjoint
    (disjointInteriors_map_rigid _ _ (axisRect w₂ h hw₂ hh).disjoint)
    (disjoint_interiors_rect_split_x w₁ w₂ h hw₁ hw₂ hh), ?_⟩
  rw [axisRect_support]
  ext ⟨x, y⟩
  have hun : polySupport ((axisRect w₁ h hw₁ hh).pieces ++
      (axisRect w₂ h hw₂ hh).pieces.map (RigidMotion.trans w₁ 0).mapTriangle) =
      (axisRect w₁ h hw₁ hh).support ∪
      polySupport ((axisRect w₂ h hw₂ hh).pieces.map (RigidMotion.trans w₁ 0).mapTriangle) := by
    ext q
    simp only [Polygon.support, polySupport, Set.mem_union, Set.mem_iUnion, List.mem_append,
      exists_prop]
    exact ⟨fun ⟨T, hT, hq⟩ => hT.elim (fun h => Or.inl ⟨T, h, hq⟩) (fun h => Or.inr ⟨T, h, hq⟩),
      fun h => h.elim (fun ⟨T, hT, hq⟩ => ⟨T, Or.inl hT, hq⟩) (fun ⟨T, hT, hq⟩ => ⟨T, Or.inr hT, hq⟩)⟩
  rw [hun, axisRect_support, polySupport_translate_rect]
  simp only [Set.mem_union, Set.mem_prod, Set.mem_Icc, zero_add]
  constructor
  · rintro (⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩)
    · exact ⟨⟨hx0, by linarith⟩, ⟨hy0, hy1⟩⟩
    · exact ⟨⟨by linarith, hx1⟩, ⟨hy0, hy1⟩⟩
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rcases le_or_gt x w₁ with hx | hx
    · exact Or.inl ⟨⟨hx0, hx⟩, ⟨hy0, hy1⟩⟩
    · exact Or.inr ⟨⟨hx.le, hx1⟩, ⟨hy0, hy1⟩⟩

/-- Doubling the width and halving the height of a rectangle preserves equidecomposability. -/
lemma rect_double_width (w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    Equidecomposable (axisRect w h hw hh)
      (axisRect (2 * w) (h / 2) (by positivity) (by positivity)) := by
  have hh2 : 0 < h / 2 := by positivity
  let bot := (axisRect w (h / 2) hw hh2).pieces
  let top := (axisRect w (h / 2) hw hh2).pieces.map (RigidMotion.trans 0 (h / 2)).mapTriangle
  let pieces := bot.map (·, RigidMotion.id) ++ top.map (·, RigidMotion.trans w (-(h / 2)))
  have hstackY := rect_stack_y w (h / 2) (h / 2) hw hh2 hh2
  have hstackX := rect_stack_x w w (h / 2) hw hw hh2
  refine ⟨pieces, ?_, ?_, ?_, ?_⟩
  · have hmap : pieces.map Prod.fst = bot ++ top := by
      simp [pieces, List.map_append, List.map_map, Function.comp_def]
    rw [hmap]; exact hstackY.1
  · have hmap : pieces.map (fun p => p.2.mapTriangle p.1) =
        (axisRect w (h / 2) hw hh2).pieces ++
        (axisRect w (h / 2) hw hh2).pieces.map (RigidMotion.trans w 0).mapTriangle := by
      simp only [pieces, List.map_append, List.map_map]
      congr 1
      · conv_rhs => rw [← List.map_id (axisRect w (h / 2) hw hh2).pieces]
        apply List.map_congr_left; intro T _; ext <;> simp [RigidMotion.mapTriangle]
      · simp only [top, List.map_map]
        apply List.map_congr_left
        intro T _; ext <;> simp [RigidMotion.mapTriangle]
    rw [hmap]; exact hstackX.1
  · have hmap : pieces.map Prod.fst = bot ++ top := by
      simp [pieces, List.map_append, List.map_map, Function.comp_def]
    rw [hmap, hstackY.2, axisRect_support, axisRect_support, show h / 2 + h / 2 = h by ring]
  · have hmap : pieces.map (fun p => p.2.mapTriangle p.1) =
        (axisRect w (h / 2) hw hh2).pieces ++
        (axisRect w (h / 2) hw hh2).pieces.map (RigidMotion.trans w 0).mapTriangle := by
      simp only [pieces, List.map_append, List.map_map]
      congr 1
      · conv_rhs => rw [← List.map_id (axisRect w (h / 2) hw hh2).pieces]
        apply List.map_congr_left; intro T _; ext <;> simp [RigidMotion.mapTriangle]
      · simp only [top, List.map_map]
        apply List.map_congr_left
        intro T _; ext <;> simp [RigidMotion.mapTriangle]
    rw [hmap, hstackX.2, axisRect_support, axisRect_support, show w + w = 2 * w by ring]

private lemma polySupport_eq_of_subset_of_area_eq {L R : List Triangle}
    (hL : DisjointInteriors L) (hR : DisjointInteriors R)
    (hsub : polySupport L ⊆ polySupport R)
    (harea : polyArea L = polyArea R) :
    polySupport L = polySupport R := by
  apply Set.Subset.antisymm hsub
  have hvolL : volume (polySupport L) = ENNReal.ofReal (polyArea L) := volume_polySupport L hL
  have hvolR : volume (polySupport R) = ENNReal.ofReal (polyArea R) := volume_polySupport R hR
  have hdiff : volume (polySupport R \ polySupport L) = 0 := by
    rw [measure_sdiff hsub (polySupport_isClosed L).measurableSet.nullMeasurableSet
      (by rw [hvolL]; exact ENNReal.ofReal_ne_top), hvolR, hvolL, harea, tsub_self]
  intro p hpR
  by_contra hpL
  simp only [polySupport, Set.mem_iUnion, exists_prop] at hpR
  rcases hpR with ⟨T, hT, hpT⟩
  let O := T.interior ∩ (polySupport L)ᶜ
  have hO_open : IsOpen O := T.isOpen_interior.inter (polySupport_isClosed L).isOpen_compl
  have hO_ne : O.Nonempty := by
    rw [← T.closure_interior_eq, mem_closure_iff] at hpT
    obtain ⟨q, hq1, hq2⟩ := hpT (polySupport L)ᶜ (polySupport_isClosed L).isOpen_compl hpL
    exact ⟨q, hq2, hq1⟩
  have hO_sub : O ⊆ polySupport R \ polySupport L := by
    rintro q ⟨hqT, hqL⟩
    refine ⟨?_, hqL⟩
    simp only [polySupport, Set.mem_iUnion, exists_prop]
    exact ⟨T, hT, T.interior_subset_closedSet hqT⟩
  have hO_pos : 0 < volume O := hO_open.measure_pos volume hO_ne
  exact hO_pos.ne' (measure_mono_null hO_sub hdiff)

private lemma tri_mem_rect_of_vertices {T : Triangle} {w h : ℝ}
    (hA : (0 ≤ T.A.1 ∧ T.A.1 ≤ w) ∧ (0 ≤ T.A.2 ∧ T.A.2 ≤ h))
    (hB : (0 ≤ T.B.1 ∧ T.B.1 ≤ w) ∧ (0 ≤ T.B.2 ∧ T.B.2 ≤ h))
    (hC : (0 ≤ T.C.1 ∧ T.C.1 ≤ w) ∧ (0 ≤ T.C.2 ∧ T.C.2 ≤ h)) :
    T.closedSet ⊆ Set.Icc (0 : ℝ) w ×ˢ Set.Icc (0 : ℝ) h := by
  rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul]
  · nlinarith [hA.1.1, hB.1.1, hC.1.1]
  · calc α * T.A.1 + β * T.B.1 + γ * T.C.1 ≤ α * w + β * w + γ * w := by
          nlinarith [hA.1.2, hB.1.2, hC.1.2]
      _ = w := by linear_combination hsum * w
  · nlinarith [hA.2.1, hB.2.1, hC.2.1]
  · calc α * T.A.2 + β * T.B.2 + γ * T.C.2 ≤ α * h + β * h + γ * h := by
          nlinarith [hA.2.2, hB.2.2, hC.2.2]
      _ = h := by linear_combination hsum * h

set_option maxHeartbeats 800000 in
private lemma rect_step (w h w' h' : ℝ) (hw : 0 < w) (hh : 0 < h) (hw' : w < w')
    (hw'' : w' < 2 * w) (hh' : 0 < h') (heq : w * h = w' * h') :
    Equidecomposable (axisRect w h hw hh) (axisRect w' h' (lt_trans hw hw') hh') := by
  have hh'_lt : h' < h := by nlinarith
  have h2h' : h - h' < h' := by nlinarith
  let A : ℝ × ℝ := (0, 0)
  let B : ℝ × ℝ := (w, 0)
  let C : ℝ × ℝ := (w, h)
  let D : ℝ × ℝ := (0, h)
  let E : ℝ × ℝ := (w, h - h')
  let K : ℝ × ℝ := (w' - w, h')
  let L : ℝ × ℝ := (0, h')
  let T₁ : Triangle := ⟨A, B, E, by
    unfold triArea signedTriArea det2; simp [A, B, E]
    rw [abs_of_pos (by nlinarith)]; positivity⟩
  let T₂ : Triangle := ⟨A, E, K, by
    unfold triArea signedTriArea det2
    exact abs_pos.mpr (by dsimp [A, E, K]; nlinarith)⟩
  let T₃ : Triangle := ⟨A, K, L, by
    unfold triArea signedTriArea det2; simp [A, K, L]
    rw [abs_of_pos (by nlinarith)]; positivity⟩
  let T₄ : Triangle := ⟨L, K, D, by
    unfold triArea signedTriArea det2; simp [L, K, D]
    rw [abs_of_pos (by nlinarith)]; positivity⟩
  let T₅ : Triangle := ⟨D, C, E, by
    unfold triArea signedTriArea det2
    exact abs_pos.mpr (by dsimp [D, C, E]; nlinarith)⟩
  let g₄ := RigidMotion.trans w (-h')
  let g₅ := RigidMotion.trans (w' - w) (-(h - h'))
  let pieces : List (Triangle × RigidMotion) :=
    [(T₁, RigidMotion.id), (T₂, RigidMotion.id), (T₃, RigidMotion.id), (T₄, g₄), (T₅, g₅)]
  -- Helper: check `Disjoint T.interior T'.interior` via a linear functional `a*x + b*y + c`!
  have hsep : ∀ {U V : Triangle} (a b c : ℝ),
      (a * U.A.1 + b * U.A.2 + c ≤ 0 ∧ a * U.B.1 + b * U.B.2 + c ≤ 0 ∧
        a * U.C.1 + b * U.C.2 + c ≤ 0) →
      (0 ≤ a * V.A.1 + b * V.A.2 + c ∧ 0 ≤ a * V.B.1 + b * V.B.2 + c ∧
        0 ≤ a * V.C.1 + b * V.C.2 + c) →
      (a * U.A.1 + b * U.A.2 + c < 0 ∨ a * U.B.1 + b * U.B.2 + c < 0 ∨
        a * U.C.1 + b * U.C.2 + c < 0) →
      (0 < a * V.A.1 + b * V.A.2 + c ∨ 0 < a * V.B.1 + b * V.B.2 + c ∨
        0 < a * V.C.1 + b * V.C.2 + c) →
      Disjoint U.interior V.interior := by
    intro U V a b c hU hV hU' hV'
    let f : AffineFn := ⟨a, b, c⟩
    rw [Set.disjoint_left]
    intro p hpU hpV
    have h1 : f.eval p < 0 := by
      rcases hpU with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      rw [f.eval_affine α β γ hsum]
      dsimp [f, AffineFn.eval] at *
      rcases hU' with hU' | hU' | hU' <;> nlinarith [hU.1, hU.2.1, hU.2.2]
    have h2 : 0 < f.eval p := by
      rcases hpV with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      rw [f.eval_affine α β γ hsum]
      dsimp [f, AffineFn.eval] at *
      rcases hV' with hV' | hV' | hV' <;> nlinarith [hV.1, hV.2.1, hV.2.2]
    linarith
  have hD_src : DisjointInteriors (pieces.map Prod.fst) := by
    simp only [pieces, List.map_cons, List.map_nil, DisjointInteriors, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, fun _ h => False.elim h⟩
    · rintro U (rfl | rfl | rfl | rfl)
      · exact hsep (-(h - h')) w 0 (by simp only [T₁, A, B, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₂, A, E, K]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inr (Or.inl (by simp only [T₁, B]; nlinarith)))
          (Or.inr (Or.inr (by simp only [T₂, K]; nlinarith)))
      · exact hsep (-(h - h')) w 0 (by simp only [T₁, A, B, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₃, A, K, L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inr (Or.inl (by simp only [T₁, B]; nlinarith)))
          (Or.inr (Or.inr (by simp only [T₃, L]; nlinarith)))
      · exact hsep 0 1 (-h') (by simp only [T₁, A, B, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₄, L, K, D]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₁, A]; linarith)) (Or.inr (Or.inr (by simp only [T₄, D]; linarith)))
      · exact hsep h' w (-(w * h))
          (by simp only [T₁, A, B, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₅, D, C, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₁, A]; nlinarith)) (Or.inr (Or.inl (by simp only [T₅, C]; nlinarith)))
    · rintro U (rfl | rfl | rfl)
      · exact hsep (-h') (w' - w) 0
          (by simp only [T₂, A, E, K]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₃, A, K, L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inr (Or.inl (by simp only [T₂, E]; nlinarith)))
          (Or.inr (Or.inr (by simp only [T₃, L]; nlinarith)))
      · exact hsep 0 1 (-h') (by simp only [T₂, A, E, K]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₄, L, K, D]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₂, A]; linarith)) (Or.inr (Or.inr (by simp only [T₄, D]; linarith)))
      · exact hsep h' w (-(w * h))
          (by simp only [T₂, A, E, K]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₅, D, C, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₂, A]; nlinarith)) (Or.inr (Or.inl (by simp only [T₅, C]; nlinarith)))
    · rintro U (rfl | rfl)
      · exact hsep 0 1 (-h') (by simp only [T₃, A, K, L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₄, L, K, D]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₃, A]; linarith)) (Or.inr (Or.inr (by simp only [T₄, D]; linarith)))
      · exact hsep h' w (-(w * h))
          (by simp only [T₃, A, K, L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₅, D, C, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₃, A]; nlinarith)) (Or.inr (Or.inl (by simp only [T₅, C]; nlinarith)))
    · rintro U rfl
      exact hsep h' w (-(w * h))
        (by simp only [T₄, L, K, D]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
        (by simp only [T₅, D, C, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
        (Or.inl (by simp only [T₄, L]; nlinarith)) (Or.inr (Or.inl (by simp only [T₅, C]; nlinarith)))
  have hD_dst : DisjointInteriors (pieces.map (fun p => p.2.mapTriangle p.1)) := by
    simp only [pieces, List.map_cons, List.map_nil, DisjointInteriors, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
    have hT₁ : RigidMotion.id.mapTriangle T₁ = T₁ := by ext <;> simp [RigidMotion.mapTriangle]
    have hT₂ : RigidMotion.id.mapTriangle T₂ = T₂ := by ext <;> simp [RigidMotion.mapTriangle]
    have hT₃ : RigidMotion.id.mapTriangle T₃ = T₃ := by ext <;> simp [RigidMotion.mapTriangle]
    rw [hT₁, hT₂, hT₃]
    refine ⟨?_, ?_, ?_, ?_, fun _ h => False.elim h⟩
    · rintro U (rfl | rfl | rfl | rfl)
      · exact hsep (-(h - h')) w 0 (by simp only [T₁, A, B, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₂, A, E, K]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inr (Or.inl (by simp only [T₁, B]; nlinarith)))
          (Or.inr (Or.inr (by simp only [T₂, K]; nlinarith)))
      · exact hsep (-(h - h')) w 0 (by simp only [T₁, A, B, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₃, A, K, L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inr (Or.inl (by simp only [T₁, B]; nlinarith)))
          (Or.inr (Or.inr (by simp only [T₃, L]; nlinarith)))
      · exact hsep 1 0 (-w) (by simp only [T₁, A, B, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [RigidMotion.mapTriangle, T₄, g₄, L, K, D, RigidMotion.apply_trans]
              exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₁, A]; linarith))
          (Or.inr (Or.inl (by simp only [RigidMotion.mapTriangle, T₄, g₄, K, RigidMotion.apply_trans]; linarith)))
      · exact hsep h' w (-(w * h))
          (by simp only [T₁, A, B, E]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [RigidMotion.mapTriangle, T₅, g₅, D, C, E, RigidMotion.apply_trans]
              exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₁, A]; nlinarith))
          (Or.inr (Or.inl (by simp only [RigidMotion.mapTriangle, T₅, g₅, C, RigidMotion.apply_trans]; nlinarith)))
    · rintro U (rfl | rfl | rfl)
      · exact hsep (-h') (w' - w) 0
          (by simp only [T₂, A, E, K]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [T₃, A, K, L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inr (Or.inl (by simp only [T₂, E]; nlinarith)))
          (Or.inr (Or.inr (by simp only [T₃, L]; nlinarith)))
      · exact hsep 1 0 (-w) (by simp only [T₂, A, E, K]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [RigidMotion.mapTriangle, T₄, g₄, L, K, D, RigidMotion.apply_trans]
              exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₂, A]; linarith))
          (Or.inr (Or.inl (by simp only [RigidMotion.mapTriangle, T₄, g₄, K, RigidMotion.apply_trans]; linarith)))
      · exact hsep h' w (-(w * h))
          (by simp only [T₂, A, E, K]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [RigidMotion.mapTriangle, T₅, g₅, D, C, E, RigidMotion.apply_trans]
              exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₂, A]; nlinarith))
          (Or.inr (Or.inl (by simp only [RigidMotion.mapTriangle, T₅, g₅, C, RigidMotion.apply_trans]; nlinarith)))
    · rintro U (rfl | rfl)
      · exact hsep 1 0 (-w) (by simp only [T₃, A, K, L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [RigidMotion.mapTriangle, T₄, g₄, L, K, D, RigidMotion.apply_trans]
              exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₃, A]; linarith))
          (Or.inr (Or.inl (by simp only [RigidMotion.mapTriangle, T₄, g₄, K, RigidMotion.apply_trans]; linarith)))
      · exact hsep h' w (-(w * h))
          (by simp only [T₃, A, K, L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [RigidMotion.mapTriangle, T₅, g₅, D, C, E, RigidMotion.apply_trans]
              exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [T₃, A]; nlinarith))
          (Or.inr (Or.inl (by simp only [RigidMotion.mapTriangle, T₅, g₅, C, RigidMotion.apply_trans]; nlinarith)))
    · rintro U rfl
      exact hsep h' w (-(w * h))
        (by simp only [RigidMotion.mapTriangle, T₄, g₄, L, K, D, RigidMotion.apply_trans]
            exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
        (by simp only [RigidMotion.mapTriangle, T₅, g₅, D, C, E, RigidMotion.apply_trans]
            exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
        (Or.inl (by simp only [RigidMotion.mapTriangle, T₄, g₄, L, RigidMotion.apply_trans]; nlinarith))
        (Or.inr (Or.inl (by simp only [RigidMotion.mapTriangle, T₅, g₅, C, RigidMotion.apply_trans]; nlinarith)))
  have harea_src : polyArea (pieces.map Prod.fst) = (axisRect w h hw hh).area := by
    rw [axisRect_area]
    simp only [pieces, List.map_cons, List.map_nil, polyArea, List.sum_cons, List.sum_nil,
      add_zero, Triangle.area, triArea, signedTriArea, det2, T₁, T₂, T₃, T₄, T₅, A, B, C, D, E, K, L]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    rw [abs_of_pos (by nlinarith),
      abs_of_pos (by nlinarith),
      abs_of_pos (by nlinarith),
      abs_of_pos (by nlinarith),
      show (1 / 2 : ℝ) * (w * (h - h' - h) - (h - h) * w) = -((1 / 2 : ℝ) * (w * h')) by ring,
      abs_neg, abs_of_pos (by positivity)]
    linarith
  have hS_src : polySupport (pieces.map Prod.fst) = (axisRect w h hw hh).support := by
    refine polySupport_eq_of_subset_of_area_eq hD_src (axisRect w h hw hh).disjoint ?_ harea_src
    change polySupport (pieces.map Prod.fst) ⊆ (axisRect w h hw hh).support
    rw [axisRect_support]
    intro p hp
    simp only [pieces, List.map_cons, List.map_nil, polySupport, Set.mem_iUnion, List.mem_cons,
      List.not_mem_nil, or_false, exists_prop] at hp
    rcases hp with ⟨U, rfl | rfl | rfl | rfl | rfl, hpU⟩ <;>
      exact tri_mem_rect_of_vertices
        (by simp only [T₁, T₂, T₃, T₄, T₅, A, D]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [T₁, T₂, T₃, T₄, T₅, B, C, E, K]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [T₁, T₂, T₃, T₄, T₅, L]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩) hpU
  have harea_dst : polyArea (pieces.map (fun p => p.2.mapTriangle p.1)) =
      (axisRect w' h' (lt_trans hw hw') hh').area := by
    have hmap : polyArea (pieces.map (fun p => p.2.mapTriangle p.1)) =
        polyArea (pieces.map Prod.fst) := by
      unfold polyArea; congr 1; rw [List.map_map, List.map_map]
      exact List.map_congr_left (fun p _ => p.2.mapTriangle_area p.1)
    rw [hmap, harea_src, axisRect_area, axisRect_area, heq]
  have hS_dst : polySupport (pieces.map (fun p => p.2.mapTriangle p.1)) =
      (axisRect w' h' (lt_trans hw hw') hh').support := by
    refine polySupport_eq_of_subset_of_area_eq hD_dst (axisRect w' h' (lt_trans hw hw') hh').disjoint
      ?_ harea_dst
    change polySupport (pieces.map (fun p => p.2.mapTriangle p.1)) ⊆
      (axisRect w' h' (lt_trans hw hw') hh').support
    rw [axisRect_support]
    intro p hp
    simp only [pieces, List.map_cons, List.map_nil, polySupport, Set.mem_iUnion, List.mem_cons,
      List.not_mem_nil, or_false, exists_prop] at hp
    rcases hp with ⟨U, rfl | rfl | rfl | rfl | rfl, hpU⟩
    · exact tri_mem_rect_of_vertices
        (by simp only [RigidMotion.mapTriangle, T₁, A, RigidMotion.apply_id]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [RigidMotion.mapTriangle, T₁, B, RigidMotion.apply_id]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [RigidMotion.mapTriangle, T₁, E, RigidMotion.apply_id]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩) hpU
    · exact tri_mem_rect_of_vertices
        (by simp only [RigidMotion.mapTriangle, T₂, A, RigidMotion.apply_id]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [RigidMotion.mapTriangle, T₂, E, RigidMotion.apply_id]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [RigidMotion.mapTriangle, T₂, K, RigidMotion.apply_id]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩) hpU
    · exact tri_mem_rect_of_vertices
        (by simp only [RigidMotion.mapTriangle, T₃, A, RigidMotion.apply_id]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [RigidMotion.mapTriangle, T₃, K, RigidMotion.apply_id]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [RigidMotion.mapTriangle, T₃, L, RigidMotion.apply_id]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩) hpU
    · exact tri_mem_rect_of_vertices
        (by simp only [RigidMotion.mapTriangle, T₄, g₄, L, RigidMotion.apply_trans]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [RigidMotion.mapTriangle, T₄, g₄, K, RigidMotion.apply_trans]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [RigidMotion.mapTriangle, T₄, g₄, D, RigidMotion.apply_trans]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩) hpU
    · exact tri_mem_rect_of_vertices
        (by simp only [RigidMotion.mapTriangle, T₅, g₅, D, RigidMotion.apply_trans]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [RigidMotion.mapTriangle, T₅, g₅, C, RigidMotion.apply_trans]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (by simp only [RigidMotion.mapTriangle, T₅, g₅, E, RigidMotion.apply_trans]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩) hpU
  exact ⟨pieces, hD_src, hD_dst, hS_src, hS_dst⟩

private lemma rect_pow2_width (k : ℕ) (w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    Equidecomposable (axisRect w h hw hh)
      (axisRect (2 ^ k * w) (h / 2 ^ k) (by positivity) (by positivity)) := by
  induction k generalizing w h with
  | zero =>
    simp only [pow_zero, one_mul, div_one]
    exact equidecomposable_refl _
  | succ k ih =>
    have h1 := rect_double_width w h hw hh
    have h2 := ih (2 * w) (h / 2) (by positivity) (by positivity)
    have heq : axisRect (2 ^ k * (2 * w)) (h / 2 / 2 ^ k) (by positivity) (by positivity) =
        axisRect (2 ^ (k + 1) * w) (h / 2 ^ (k + 1)) (by positivity) (by positivity) := by
      congr 1 <;> ring
    rw [heq] at h2
    exact equidecomposable_trans h1 h2

lemma rect_to_rect (w h w' h' : ℝ) (hw : 0 < w) (hh : 0 < h) (hw' : 0 < w') (hh' : 0 < h')
    (heq : w * h = w' * h') :
    Equidecomposable (axisRect w h hw hh) (axisRect w' h' hw' hh') := by
  suffices hle : ∀ (a ha_h b hb_h : ℝ) (ha : 0 < a) (hah : 0 < ha_h) (hb : 0 < b) (hbh : 0 < hb_h),
      a ≤ b → a * ha_h = b * hb_h →
      Equidecomposable (axisRect a ha_h ha hah) (axisRect b hb_h hb hbh) by
    rcases le_or_gt w w' with hww' | hw'w
    · exact hle w h w' h' hw hh hw' hh' hww' heq
    · exact equidecomposable_symm (hle w' h' w h hw' hh' hw hh hw'w.le heq.symm)
  intro a ha_h b hb_h ha hah hb hbh hab heq_ab
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b < 2 ^ k * a := by
    obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
    refine ⟨n, ?_⟩
    have hn' : (b / a : ℝ) < (2 ^ n : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast Nat.lt_two_pow_self.le)
    rwa [div_lt_iff₀ ha] at hn'
  -- Find the largest `m < k` with `2^m * a ≤ b`.
  have h0 : 2 ^ 0 * a ≤ b := by simpa using hab
  -- By induction on `k`:
  clear hk
  have hex : ∃ m : ℕ, 2 ^ m * a ≤ b ∧ b < 2 ^ (m + 1) * a := by
    obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
    have hn' : b < 2 ^ n * a := by
      have : b / a < (2 ^ n : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast Nat.lt_two_pow_self.le)
      rwa [div_lt_iff₀ ha] at this
    clear k hn
    induction n with
    | zero => exfalso; simp at hn'; linarith
    | succ n ihn =>
      by_cases hle' : 2 ^ n * a ≤ b
      · exact ⟨n, hle', hn'⟩
      · exact ihn (lt_of_not_ge hle')
  rcases hex with ⟨m, hm1, hm2⟩
  have hpow := rect_pow2_width m a ha_h ha hah
  rcases eq_or_lt_of_le hm1 with hmeq | hmlt
  · have hhh : ha_h / 2 ^ m = hb_h := by
      have : (2 ^ m * a) * (ha_h / 2 ^ m) = b * hb_h := by
        rw [← heq_ab]; field_simp
      rw [hmeq] at this
      exact mul_left_cancel₀ hb.ne' this
    have har : axisRect (2 ^ m * a) (ha_h / 2 ^ m) (by positivity) (by positivity) =
        axisRect b hb_h hb hbh := by
      congr 1
    rwa [har] at hpow
  · have hstep := rect_step (2 ^ m * a) (ha_h / 2 ^ m) b hb_h (by positivity) (by positivity)
      hmlt (by linarith [show 2 * (2 ^ m * a) = 2 ^ (m + 1) * a by ring]) hbh
      (by rw [← heq_ab]; field_simp)
    exact equidecomposable_trans hpow hstep

/-! ### 7. Triangle-to-rectangle and polygon-to-unit-rectangle dissections -/

private def sqDist (P Q : ℝ × ℝ) : ℝ :=
  (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

set_option maxHeartbeats 800000 in
private lemma tri_canon_to_rect (b x₀ y₀ : ℝ) (hb : 0 < b) (hx₀ : 0 < x₀) (hx₀b : x₀ < b)
    (hy₀ : 0 < y₀) :
    let T : Triangle := ⟨(x₀, y₀), (0, 0), (b, 0), by
      unfold triArea signedTriArea det2; simp
      rw [show x₀ * y₀ + y₀ * (b - x₀) = b * y₀ by ring]
      exact (mul_pos hb hy₀).ne'⟩
    Equidecomposable ⟨[T], by simp [DisjointInteriors]⟩
      (axisRect b (y₀ / 2) hb (by positivity)) := by
  intro T
  let h := y₀ / 2
  have hh : 0 < h := by positivity
  let M_L : ℝ × ℝ := (x₀ / 2, h)
  let M_R : ℝ × ℝ := ((b + x₀) / 2, h)
  let H_M : ℝ × ℝ := (x₀, h)
  let Q₁ : Triangle := ⟨(0, 0), (b, 0), M_R, by
    unfold triArea signedTriArea det2; simp [M_R]
    exact mul_pos (abs_pos.mpr hb.ne') (abs_pos.mpr hh.ne')⟩
  let Q₂ : Triangle := ⟨(0, 0), M_R, M_L, by
    unfold triArea signedTriArea det2
    simp only [M_R, M_L, Prod.fst_sub, Prod.snd_sub, sub_zero]
    rw [show (b + x₀) / 2 * h - h * (x₀ / 2) = b * h / 2 by ring,
      abs_of_pos (by positivity)]; positivity⟩
  let Q₃ : Triangle := ⟨M_L, H_M, (x₀, y₀), by
    unfold triArea signedTriArea det2; simp [M_L, H_M, h]
    exact mul_pos (abs_pos.mpr (by linarith)) (abs_pos.mpr (by linarith))⟩
  let Q₄ : Triangle := ⟨H_M, M_R, (x₀, y₀), by
    unfold triArea signedTriArea det2; simp [H_M, M_R, h]
    exact mul_pos (abs_pos.mpr (by linarith)) (abs_pos.mpr (by linarith))⟩
  let g₃ := RigidMotion.halfTurn M_L
  let g₄ := RigidMotion.halfTurn M_R
  let pieces : List (Triangle × RigidMotion) :=
    [(Q₁, RigidMotion.id), (Q₂, RigidMotion.id), (Q₃, g₃), (Q₄, g₄)]
  have hsep : ∀ {U V : Triangle} (a b c : ℝ),
      (a * U.A.1 + b * U.A.2 + c ≤ 0 ∧ a * U.B.1 + b * U.B.2 + c ≤ 0 ∧
        a * U.C.1 + b * U.C.2 + c ≤ 0) →
      (0 ≤ a * V.A.1 + b * V.A.2 + c ∧ 0 ≤ a * V.B.1 + b * V.B.2 + c ∧
        0 ≤ a * V.C.1 + b * V.C.2 + c) →
      (a * U.A.1 + b * U.A.2 + c < 0 ∨ a * U.B.1 + b * U.B.2 + c < 0 ∨
        a * U.C.1 + b * U.C.2 + c < 0) →
      (0 < a * V.A.1 + b * V.A.2 + c ∨ 0 < a * V.B.1 + b * V.B.2 + c ∨
        0 < a * V.C.1 + b * V.C.2 + c) →
      Disjoint U.interior V.interior := by
    intro U V a' b' c' hU hV hU' hV'
    let f : AffineFn := ⟨a', b', c'⟩
    rw [Set.disjoint_left]
    intro p hpU hpV
    have h1 : f.eval p < 0 := by
      rcases hpU with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      rw [f.eval_affine α β γ hsum]
      dsimp [f, AffineFn.eval]
      rcases hU' with hU' | hU' | hU' <;> nlinarith [hU.1, hU.2.1, hU.2.2]
    have h2 : 0 < f.eval p := by
      rcases hpV with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      rw [f.eval_affine α β γ hsum]
      dsimp [f, AffineFn.eval]
      rcases hV' with hV' | hV' | hV' <;> nlinarith [hV.1, hV.2.1, hV.2.2]
    linarith
  have hD_src : DisjointInteriors (pieces.map Prod.fst) := by
    simp only [pieces, List.map_cons, List.map_nil, DisjointInteriors, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
    refine ⟨?_, ?_, ?_, fun _ h => False.elim h⟩
    · rintro U (rfl | rfl | rfl)
      · exact hsep (-h) ((b + x₀) / 2) 0
          (by simp only [Q₁, M_R]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [Q₂, M_R, M_L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inr (Or.inl (by simp only [Q₁]; nlinarith)))
          (Or.inr (Or.inr (by simp only [Q₂, M_L]; nlinarith)))
      · exact hsep 0 1 (-h) (by simp only [Q₁, M_R]; exact ⟨by linarith, by linarith, by linarith⟩)
          (by simp only [Q₃, M_L, H_M, h]; exact ⟨by linarith, by linarith, by linarith⟩)
          (Or.inl (by simp only [Q₁]; linarith)) (Or.inr (Or.inr (by simp only [Q₃, h]; linarith)))
      · exact hsep 0 1 (-h) (by simp only [Q₁, M_R]; exact ⟨by linarith, by linarith, by linarith⟩)
          (by simp only [Q₄, H_M, M_R, h]; exact ⟨by linarith, by linarith, by linarith⟩)
          (Or.inl (by simp only [Q₁]; linarith)) (Or.inr (Or.inr (by simp only [Q₄, h]; linarith)))
    · rintro U (rfl | rfl)
      · exact hsep 0 1 (-h) (by simp only [Q₂, M_R, M_L]; exact ⟨by linarith, by linarith, by linarith⟩)
          (by simp only [Q₃, M_L, H_M, h]; exact ⟨by linarith, by linarith, by linarith⟩)
          (Or.inl (by simp only [Q₂]; linarith)) (Or.inr (Or.inr (by simp only [Q₃, h]; linarith)))
      · exact hsep 0 1 (-h) (by simp only [Q₂, M_R, M_L]; exact ⟨by linarith, by linarith, by linarith⟩)
          (by simp only [Q₄, H_M, M_R, h]; exact ⟨by linarith, by linarith, by linarith⟩)
          (Or.inl (by simp only [Q₂]; linarith)) (Or.inr (Or.inr (by simp only [Q₄, h]; linarith)))
    · rintro U rfl
      exact hsep 1 0 (-x₀) (by simp only [Q₃, M_L, H_M]; exact ⟨by linarith, by linarith, by linarith⟩)
        (by simp only [Q₄, H_M, M_R]; exact ⟨by linarith, by linarith, by linarith⟩)
        (Or.inl (by simp only [Q₃, M_L]; linarith)) (Or.inr (Or.inl (by simp only [Q₄, M_R]; linarith)))
  have hD_dst : DisjointInteriors (pieces.map (fun p => p.2.mapTriangle p.1)) := by
    simp only [pieces, List.map_cons, List.map_nil, DisjointInteriors, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
    have hQ₁ : RigidMotion.id.mapTriangle Q₁ = Q₁ := by ext <;> simp [RigidMotion.mapTriangle]
    have hQ₂ : RigidMotion.id.mapTriangle Q₂ = Q₂ := by ext <;> simp [RigidMotion.mapTriangle]
    rw [hQ₁, hQ₂]
    refine ⟨?_, ?_, ?_, fun _ h => False.elim h⟩
    · rintro U (rfl | rfl | rfl)
      · exact hsep (-h) ((b + x₀) / 2) 0
          (by simp only [Q₁, M_R]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [Q₂, M_R, M_L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inr (Or.inl (by simp only [Q₁]; nlinarith)))
          (Or.inr (Or.inr (by simp only [Q₂, M_L]; nlinarith)))
      · exact hsep (-h) ((b + x₀) / 2) 0
          (by simp only [Q₁, M_R]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [RigidMotion.mapTriangle, Q₃, g₃, M_L, H_M, h, RigidMotion.apply_halfTurn]
              exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inr (Or.inl (by simp only [Q₁]; nlinarith)))
          (Or.inr (Or.inl (by simp only [RigidMotion.mapTriangle, Q₃, g₃, M_L, H_M, h, RigidMotion.apply_halfTurn]; nlinarith)))
      · exact hsep h (-((x₀ - b) / 2)) (-(b * h))
          (by simp only [Q₁, M_R]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [RigidMotion.mapTriangle, Q₄, g₄, H_M, M_R, h, RigidMotion.apply_halfTurn]
              exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [Q₁]; nlinarith))
          (Or.inl (by simp only [RigidMotion.mapTriangle, Q₄, g₄, H_M, M_R, h, RigidMotion.apply_halfTurn]; nlinarith))
    · rintro U (rfl | rfl)
      · exact hsep (-h) (x₀ / 2) 0
          (by simp only [Q₂, M_R, M_L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [RigidMotion.mapTriangle, Q₃, g₃, M_L, H_M, h, RigidMotion.apply_halfTurn]
              exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inr (Or.inl (by simp only [Q₂, M_R]; nlinarith)))
          (Or.inr (Or.inl (by simp only [RigidMotion.mapTriangle, Q₃, g₃, M_L, H_M, h, RigidMotion.apply_halfTurn]; nlinarith)))
      · exact hsep h (-((x₀ - b) / 2)) (-(b * h))
          (by simp only [Q₂, M_R, M_L]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (by simp only [RigidMotion.mapTriangle, Q₄, g₄, H_M, M_R, h, RigidMotion.apply_halfTurn]
              exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
          (Or.inl (by simp only [Q₂]; nlinarith))
          (Or.inl (by simp only [RigidMotion.mapTriangle, Q₄, g₄, H_M, M_R, h, RigidMotion.apply_halfTurn]; nlinarith))
    · rintro U rfl
      exact hsep h (-((x₀ - b) / 2)) (-(b * h))
        (by simp only [RigidMotion.mapTriangle, Q₃, g₃, M_L, H_M, h, RigidMotion.apply_halfTurn]
            exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
        (by simp only [RigidMotion.mapTriangle, Q₄, g₄, H_M, M_R, h, RigidMotion.apply_halfTurn]
            exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
        (Or.inr (Or.inl (by simp only [RigidMotion.mapTriangle, Q₃, g₃, M_L, H_M, h, RigidMotion.apply_halfTurn]; nlinarith)))
        (Or.inl (by simp only [RigidMotion.mapTriangle, Q₄, g₄, H_M, M_R, h, RigidMotion.apply_halfTurn]; nlinarith))
  have harea_src : polyArea (pieces.map Prod.fst) = T.area := by
    simp only [pieces, List.map_cons, List.map_nil, polyArea, List.sum_cons, List.sum_nil,
      add_zero, Triangle.area, triArea, signedTriArea, det2, Q₁, Q₂, Q₃, Q₄, T, M_L, M_R, H_M, h]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    rw [abs_of_pos (by nlinarith),
      abs_of_pos (by nlinarith),
      abs_of_pos (by nlinarith),
      abs_of_pos (by nlinarith),
      show (0 - x₀) * (0 - y₀) - (0 - y₀) * (b - x₀) = b * y₀ by ring,
      abs_of_pos (by positivity)]
    ring
  have hS_src : polySupport (pieces.map Prod.fst) = (⟨[T], by simp [DisjointInteriors]⟩ : Polygon).support := by
    refine polySupport_eq_of_subset_of_area_eq hD_src (by simp [DisjointInteriors]) ?_
      (by simpa [polyArea] using harea_src)
    have hv : ∀ P ∈ [(0, 0), (b, 0), (x₀, y₀), M_L, M_R, H_M], P ∈ T.closedSet := by
      intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp [T]⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp [T]⟩
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp [T]⟩
      · exact ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, le_rfl, by norm_num,
          by ext <;> simp [T, M_L, h] <;> ring⟩
      · exact ⟨1 / 2, 0, 1 / 2, by norm_num, le_rfl, by norm_num, by norm_num,
          by ext <;> simp [T, M_R, h] <;> ring⟩
      · refine ⟨1 / 2, (b - x₀) / (2 * b), x₀ / (2 * b), by norm_num,
          div_nonneg (by linarith) (by positivity), div_nonneg hx₀.le (by positivity), ?_, ?_⟩
        · field_simp [hb.ne']; ring
        · ext <;> dsimp [T, H_M, h] <;> field_simp [hb.ne'] <;> ring
    have htri_T : ∀ (U : Triangle), U.A ∈ T.closedSet → U.B ∈ T.closedSet → U.C ∈ T.closedSet →
        U.closedSet ⊆ T.closedSet := by
      intro U hA hB hC p ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
      subst hp
      rcases hA with ⟨a1, b1, c1, ha1, hb1, hc1, hs1, hAe⟩
      rcases hB with ⟨a2, b2, c2, ha2, hb2, hc2, hs2, hBe⟩
      rcases hC with ⟨a3, b3, c3, ha3, hb3, hc3, hs3, hCe⟩
      refine ⟨α * a1 + β * a2 + γ * a3, α * b1 + β * b2 + γ * b3, α * c1 + β * c2 + γ * c3,
        by positivity, by positivity, by positivity,
        by linear_combination α * hs1 + β * hs2 + γ * hs3 + hsum, ?_⟩
      rw [hAe, hBe, hCe]
      ext <;> simp <;> ring
    intro p hp
    have hp' : p ∈ T.closedSet := by
      simp only [pieces, List.map_cons, List.map_nil, polySupport, Set.mem_iUnion, List.mem_cons,
        List.not_mem_nil, or_false, exists_prop] at hp
      rcases hp with ⟨U, rfl | rfl | rfl | rfl, hpU⟩
      · exact htri_T Q₁ (hv _ (by simp [Q₁])) (hv _ (by simp [Q₁])) (hv _ (by simp [Q₁])) hpU
      · exact htri_T Q₂ (hv _ (by simp [Q₂])) (hv _ (by simp [Q₂])) (hv _ (by simp [Q₂])) hpU
      · exact htri_T Q₃ (hv _ (by simp [Q₃])) (hv _ (by simp [Q₃])) (hv _ (by simp [Q₃])) hpU
      · exact htri_T Q₄ (hv _ (by simp [Q₄])) (hv _ (by simp [Q₄])) (hv _ (by simp [Q₄])) hpU
    simp only [polySupport, Set.mem_iUnion, List.mem_singleton, exists_prop, exists_eq_left]
    exact hp'
  have harea_dst : polyArea (pieces.map (fun p => p.2.mapTriangle p.1)) =
      (axisRect b h hb hh).area := by
    have hmap : polyArea (pieces.map (fun p => p.2.mapTriangle p.1)) =
        polyArea (pieces.map Prod.fst) := by
      unfold polyArea; congr 1; rw [List.map_map, List.map_map]
      exact List.map_congr_left (fun p _ => p.2.mapTriangle_area p.1)
    rw [hmap, harea_src, axisRect_area]
    simp only [Triangle.area, triArea, signedTriArea, det2, T, h, Prod.fst_sub, Prod.snd_sub]
    rw [show (1 / 2 : ℝ) * ((0 - x₀) * (0 - y₀) - (0 - y₀) * (b - x₀)) = (1 / 2 : ℝ) * (b * y₀) by ring,
      abs_of_pos (by positivity)]
    ring
  have hS_dst : polySupport (pieces.map (fun p => p.2.mapTriangle p.1)) =
      (axisRect b h hb hh).support := by
    refine polySupport_eq_of_subset_of_area_eq hD_dst (axisRect b h hb hh).disjoint ?_ harea_dst
    change polySupport (pieces.map (fun p => p.2.mapTriangle p.1)) ⊆ (axisRect b h hb hh).support
    rw [axisRect_support]
    clear T hD_src harea_src hS_src
    have hmem1 : (RigidMotion.id.mapTriangle Q₁).closedSet ⊆ Set.Icc (0 : ℝ) b ×ˢ Set.Icc (0 : ℝ) (y₀ / 2) :=
      tri_mem_rect_of_vertices
        (by simp only [RigidMotion.mapTriangle, Q₁, RigidMotion.apply_id]
            exact ⟨⟨le_rfl, hb.le⟩, ⟨le_rfl, by positivity⟩⟩)
        (by simp only [RigidMotion.mapTriangle, Q₁, RigidMotion.apply_id]
            exact ⟨⟨hb.le, le_rfl⟩, ⟨le_rfl, by positivity⟩⟩)
        (by simp only [RigidMotion.mapTriangle, Q₁, M_R, h, RigidMotion.apply_id]
            exact ⟨⟨by linarith only [hb, hx₀], by linarith only [hb, hx₀b]⟩, ⟨by positivity, le_rfl⟩⟩)
    have hmem2 : (RigidMotion.id.mapTriangle Q₂).closedSet ⊆ Set.Icc (0 : ℝ) b ×ˢ Set.Icc (0 : ℝ) (y₀ / 2) :=
      tri_mem_rect_of_vertices
        (by simp only [RigidMotion.mapTriangle, Q₂, RigidMotion.apply_id]
            exact ⟨⟨le_rfl, hb.le⟩, ⟨le_rfl, by positivity⟩⟩)
        (by simp only [RigidMotion.mapTriangle, Q₂, M_R, h, RigidMotion.apply_id]
            exact ⟨⟨by linarith only [hb, hx₀], by linarith only [hb, hx₀b]⟩, ⟨by positivity, le_rfl⟩⟩)
        (by simp only [RigidMotion.mapTriangle, Q₂, M_L, h, RigidMotion.apply_id]
            exact ⟨⟨by linarith only [hx₀], by linarith only [hx₀b, hb]⟩, ⟨by positivity, le_rfl⟩⟩)
    have hmem3 : (g₃.mapTriangle Q₃).closedSet ⊆ Set.Icc (0 : ℝ) b ×ˢ Set.Icc (0 : ℝ) (y₀ / 2) :=
      tri_mem_rect_of_vertices
        (by simp only [RigidMotion.mapTriangle, Q₃, g₃, M_L, h, RigidMotion.apply_halfTurn]
            exact ⟨⟨by linarith only [hx₀], by linarith only [hx₀b, hb]⟩, ⟨by linarith only [hy₀], by linarith only [hy₀]⟩⟩)
        (by simp only [RigidMotion.mapTriangle, Q₃, g₃, M_L, H_M, h, RigidMotion.apply_halfTurn]
            exact ⟨⟨by linarith only, by linarith only [hb]⟩, ⟨by linarith only [hy₀], by linarith only [hy₀]⟩⟩)
        (by simp only [RigidMotion.mapTriangle, Q₃, g₃, M_L, h, RigidMotion.apply_halfTurn]
            exact ⟨⟨by linarith only, by linarith only [hb]⟩, ⟨by linarith only, by linarith only [hy₀]⟩⟩)
    have hmem4 : (g₄.mapTriangle Q₄).closedSet ⊆ Set.Icc (0 : ℝ) b ×ˢ Set.Icc (0 : ℝ) (y₀ / 2) :=
      tri_mem_rect_of_vertices
        (by simp only [RigidMotion.mapTriangle, Q₄, g₄, M_R, H_M, h, RigidMotion.apply_halfTurn]
            exact ⟨⟨by linarith only [hb], by linarith only [hb]⟩, ⟨by linarith only [hy₀], by linarith only [hy₀]⟩⟩)
        (by simp only [RigidMotion.mapTriangle, Q₄, g₄, M_R, h, RigidMotion.apply_halfTurn]
            exact ⟨⟨by linarith only [hb, hx₀], by linarith only [hb, hx₀b]⟩, ⟨by linarith only [hy₀], by linarith only [hy₀]⟩⟩)
        (by simp only [RigidMotion.mapTriangle, Q₄, g₄, M_R, h, RigidMotion.apply_halfTurn]
            exact ⟨⟨by linarith only [hb], by linarith only [hb]⟩, ⟨by linarith only, by linarith only [hy₀]⟩⟩)
    intro p hp
    simp only [pieces, List.map_cons, List.map_nil, polySupport, Set.mem_iUnion, List.mem_cons,
      List.not_mem_nil, or_false, exists_prop] at hp
    rcases hp with ⟨U, hU, hpU⟩
    rcases hU with hU | hU | hU | hU
    · exact hmem1 (hU ▸ hpU)
    · exact hmem2 (hU ▸ hpU)
    · exact hmem3 (hU ▸ hpU)
    · exact hmem4 (hU ▸ hpU)
  exact ⟨pieces, hD_src, hD_dst, hS_src, hS_dst⟩

lemma triangle_to_unit_rect (T : Triangle) :
    Equidecomposable ⟨[T], by simp [DisjointInteriors]⟩
      (axisRect 1 T.area zero_lt_one T.area_pos) := by
  -- Rotate `T` so `T₀.B T₀.C` is the longest side.
  have hrot : ∃ T₀ : Triangle, T₀.closedSet = T.closedSet ∧ T₀.area = T.area ∧
      sqDist T₀.A T₀.B ≤ sqDist T₀.B T₀.C ∧ sqDist T₀.A T₀.C ≤ sqDist T₀.B T₀.C := by
    have hsym : ∀ P Q : ℝ × ℝ, sqDist P Q = sqDist Q P := fun P Q => by unfold sqDist; ring
    rcases le_total (sqDist T.A T.B) (sqDist T.B T.C) with h1 | h1 <;>
      rcases le_total (sqDist T.A T.C) (sqDist T.B T.C) with h2 | h2
    · exact ⟨T, rfl, rfl, h1, h2⟩
    · refine ⟨T.rotLeft, T.rotLeft_closedSet, by simp [Triangle.area, Triangle.rotLeft, triArea_cycle], ?_⟩
      dsimp [Triangle.rotLeft]
      rw [hsym T.C T.A, hsym T.B T.A]
      exact ⟨h2, h1.trans h2⟩
    · refine ⟨T.rotLeft.rotLeft, T.rotLeft.rotLeft_closedSet.trans T.rotLeft_closedSet,
        by simp [Triangle.area, Triangle.rotLeft, triArea_cycle], ?_⟩
      dsimp [Triangle.rotLeft]
      rw [hsym T.C T.A, hsym T.C T.B]
      exact ⟨h2.trans h1, h1⟩
    · rcases le_total (sqDist T.A T.B) (sqDist T.A T.C) with h3 | h3
      · refine ⟨T.rotLeft, T.rotLeft_closedSet, by simp [Triangle.area, Triangle.rotLeft, triArea_cycle], ?_⟩
        dsimp [Triangle.rotLeft]
        rw [hsym T.C T.A, hsym T.B T.A]
        exact ⟨h2, h3⟩
      · refine ⟨T.rotLeft.rotLeft, T.rotLeft.rotLeft_closedSet.trans T.rotLeft_closedSet,
          by simp [Triangle.area, Triangle.rotLeft, triArea_cycle], ?_⟩
        dsimp [Triangle.rotLeft]
        rw [hsym T.C T.A, hsym T.C T.B]
        exact ⟨h3, h1⟩
  rcases hrot with ⟨T₀, hT₀_set, hT₀_area, hmax₁, hmax₂⟩
  have hPT : Equidecomposable ⟨[T], by simp [DisjointInteriors]⟩ ⟨[T₀], by simp [DisjointInteriors]⟩ := by
    refine ⟨[(T, RigidMotion.id)], by simp [DisjointInteriors], by simp [DisjointInteriors], ?_, ?_⟩
    · simp [Polygon.support, polySupport]
    · simp [Polygon.support, polySupport, RigidMotion.mapTriangle, hT₀_set]
  have hb_sq : 0 < sqDist T₀.B T₀.C := by
    by_contra hle
    have h0 : sqDist T₀.B T₀.C = 0 := le_antisymm (le_of_not_gt hle) (by unfold sqDist; positivity)
    have hBC : T₀.B = T₀.C := by
      ext <;> unfold sqDist at h0 <;> nlinarith
    have h0a := T₀.area_pos
    unfold triArea signedTriArea det2 at h0a
    rw [hBC] at h0a
    simp only [Prod.fst_sub, Prod.snd_sub] at h0a
    rw [show (T₀.C.1 - T₀.A.1) * (T₀.C.2 - T₀.A.2) - (T₀.C.2 - T₀.A.2) * (T₀.C.1 - T₀.A.1) = 0 by ring] at h0a
    simp at h0a
  let b := Real.sqrt (sqDist T₀.B T₀.C)
  have hb : 0 < b := Real.sqrt_pos.mpr hb_sq
  have hb2 : b ^ 2 = sqDist T₀.B T₀.C := Real.sq_sqrt hb_sq.le
  let c := (T₀.C.1 - T₀.B.1) / b
  let s := -(T₀.C.2 - T₀.B.2) / b
  have hc : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
    unfold sqDist at hb2
    nlinarith
  let y_raw := s * (T₀.A.1 - T₀.B.1) + c * (T₀.A.2 - T₀.B.2)
  have hy_ne : y_raw ≠ 0 := by
    intro hy0
    have hdet : (T₀.B.1 - T₀.A.1) * (T₀.C.2 - T₀.A.2) - (T₀.B.2 - T₀.A.2) * (T₀.C.1 - T₀.A.1) =
        b * y_raw := by
      dsimp [y_raw, c, s]; field_simp [hb.ne']; ring
    have h0a := T₀.area_pos
    unfold triArea signedTriArea det2 at h0a
    simp only [Prod.fst_sub, Prod.snd_sub] at h0a
    rw [hdet, hy0] at h0a; simp at h0a
  let σ : ℝ := if 0 < y_raw then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  let g₀ : RigidMotion :=
    { c := c
      s := s
      σ := σ
      tx := -(c * T₀.B.1 - s * T₀.B.2)
      ty := -σ * (s * T₀.B.1 + c * T₀.B.2)
      hc := hc
      hσ := hσ }
  have hgB : g₀.apply T₀.B = (0, 0) := by
    ext <;> dsimp [RigidMotion.apply, g₀] <;> ring
  have hgC : g₀.apply T₀.C = (b, 0) := by
    ext <;> dsimp [RigidMotion.apply, g₀]
    · calc c * T₀.C.1 - s * T₀.C.2 - (c * T₀.B.1 - s * T₀.B.2)
          = c * (T₀.C.1 - T₀.B.1) - s * (T₀.C.2 - T₀.B.2) := by ring
        _ = ((T₀.C.1 - T₀.B.1) ^ 2 + (T₀.C.2 - T₀.B.2) ^ 2) / b := by dsimp [c, s]; ring
        _ = b ^ 2 / b := by rw [← sqDist, show sqDist T₀.C T₀.B = sqDist T₀.B T₀.C by unfold sqDist; ring, ← hb2]
        _ = b := by field_simp [hb.ne']
    · calc σ * (s * T₀.C.1 + c * T₀.C.2) + -σ * (s * T₀.B.1 + c * T₀.B.2)
          = σ * (s * (T₀.C.1 - T₀.B.1) + c * (T₀.C.2 - T₀.B.2)) := by ring
        _ = 0 := by dsimp [c, s]; ring
  let x₀ := (g₀.apply T₀.A).1
  let y₀ := (g₀.apply T₀.A).2
  have hy₀ : 0 < y₀ := by
    change 0 < σ * (s * T₀.A.1 + c * T₀.A.2) + -σ * (s * T₀.B.1 + c * T₀.B.2)
    have : σ * (s * T₀.A.1 + c * T₀.A.2) + -σ * (s * T₀.B.1 + c * T₀.B.2) = σ * y_raw := by
      dsimp [y_raw]; ring
    rw [this]
    dsimp [σ]
    split_ifs with h
    · linarith
    · have : y_raw < 0 := lt_of_le_of_ne (le_of_not_gt h) hy_ne
      linarith
  have hd1 : x₀ ^ 2 + y₀ ^ 2 ≤ b ^ 2 := by
    have h := g₀.preserves_sq_norm T₀.A T₀.B
    rw [hgB] at h
    simp only [sub_zero] at h
    unfold sqDist at hmax₁
    rw [hb2]; exact h.le.trans hmax₁
  have hd2 : (x₀ - b) ^ 2 + y₀ ^ 2 ≤ b ^ 2 := by
    have h := g₀.preserves_sq_norm T₀.A T₀.C
    rw [hgC] at h
    simp only [sub_zero] at h
    unfold sqDist at hmax₂
    rw [hb2]; exact h.le.trans hmax₂
  have hx₀ : 0 < x₀ := by nlinarith [sq_nonneg x₀]
  have hx₀b : x₀ < b := by nlinarith [sq_nonneg (b - x₀)]
  have hg₀T : g₀.mapTriangle T₀ = ⟨(x₀, y₀), (0, 0), (b, 0), by
      unfold triArea signedTriArea det2; simp
      rw [show x₀ * y₀ + y₀ * (b - x₀) = b * y₀ by ring]
      exact (mul_pos hb hy₀).ne'⟩ := by
    ext <;> simp [RigidMotion.mapTriangle, hgB, hgC, x₀, y₀]
  have hT₀_g : Equidecomposable ⟨[T₀], by simp [DisjointInteriors]⟩
      ⟨[g₀.mapTriangle T₀], by simp [DisjointInteriors]⟩ := by
    refine ⟨[(T₀, g₀)], by simp [DisjointInteriors], by simp [DisjointInteriors],
      by simp [Polygon.support, polySupport], by simp [Polygon.support, polySupport]⟩
  rw [hg₀T] at hT₀_g
  have hcanon := tri_canon_to_rect b x₀ y₀ hb hx₀ hx₀b hy₀
  have harea_eq : b * (y₀ / 2) = 1 * T.area := by
    have := g₀.triArea_eq T₀.A T₀.B T₀.C
    rw [hgB, hgC] at this
    change triArea (x₀, y₀) (0, 0) (b, 0) = T₀.area at this
    rw [hT₀_area] at this
    unfold triArea signedTriArea det2 at this
    simp at this
    rw [show x₀ * y₀ + y₀ * (b - x₀) = b * y₀ by ring,
      abs_of_pos (mul_pos hb hy₀)] at this
    linarith
  have hrect := rect_to_rect b (y₀ / 2) 1 T.area hb (by positivity) zero_lt_one T.area_pos harea_eq
  exact equidecomposable_trans hPT (equidecomposable_trans hT₀_g (equidecomposable_trans hcanon hrect))

private lemma polySupport_append (L₁ L₂ : List Triangle) :
    polySupport (L₁ ++ L₂) = polySupport L₁ ∪ polySupport L₂ := by
  ext q
  simp only [polySupport, List.mem_append, Set.mem_iUnion, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨T, hT | hT, hq⟩
    · exact Or.inl ⟨T, hT, hq⟩
    · exact Or.inr ⟨T, hT, hq⟩
  · rintro (⟨T, hT, hq⟩ | ⟨T, hT, hq⟩)
    · exact ⟨T, Or.inl hT, hq⟩
    · exact ⟨T, Or.inr hT, hq⟩

private lemma equidecomposable_append_unit_rect {L₁ L₂ : List Triangle}
    (h1 : DisjointInteriors L₁) (h2 : DisjointInteriors L₂)
    (h12 : ∀ T₁ ∈ L₁, ∀ T₂ ∈ L₂, Disjoint T₁.interior T₂.interior)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (he₁ : Equidecomposable ⟨L₁, h1⟩ (axisRect 1 h₁ zero_lt_one hh₁))
    (he₂ : Equidecomposable ⟨L₂, h2⟩ (axisRect 1 h₂ zero_lt_one hh₂)) :
    Equidecomposable ⟨L₁ ++ L₂, disjoint_interiors_of_disjoint_closedSet h1 h2 h12⟩
      (axisRect 1 (h₁ + h₂) zero_lt_one (add_pos hh₁ hh₂)) := by
  rcases he₁ with ⟨ps₁, hD1₁, hD2₁, hS1₁, hS2₁⟩
  rcases he₂ with ⟨ps₂, hD1₂, hD2₂, hS1₂, hS2₂⟩
  let g := RigidMotion.trans 0 h₁
  let ps₂' := ps₂.map (fun p => (p.1, g.comp p.2))
  let pieces := ps₁ ++ ps₂'
  have hD_src : DisjointInteriors (pieces.map Prod.fst) := by
    have hmap : pieces.map Prod.fst = ps₁.map Prod.fst ++ ps₂.map Prod.fst := by
      simp [pieces, ps₂', List.map_append, List.map_map, Function.comp_def]
    rw [hmap]
    refine disjoint_interiors_of_disjoint_closedSet hD1₁ hD1₂ ?_
    intro T₁ hT₁ T₂ hT₂
    have hsub₁ : T₁.closedSet ⊆ polySupport L₁ := by
      rw [← show polySupport (ps₁.map Prod.fst) = polySupport L₁ from hS1₁]
      intro p hp; simp only [polySupport, Set.mem_iUnion, exists_prop]; exact ⟨T₁, hT₁, hp⟩
    have hsub₂ : T₂.closedSet ⊆ polySupport L₂ := by
      rw [← show polySupport (ps₂.map Prod.fst) = polySupport L₂ from hS1₂]
      intro p hp; simp only [polySupport, Set.mem_iUnion, exists_prop]; exact ⟨T₂, hT₂, hp⟩
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have hopen : IsOpen (T₁.interior ∩ T₂.interior) := T₁.isOpen_interior.inter T₂.isOpen_interior
    have h1_mem : p ∈ polySupport L₁ := hsub₁ (T₁.interior_subset_closedSet hp1)
    simp only [polySupport, Set.mem_iUnion, exists_prop] at h1_mem
    rcases h1_mem with ⟨U₁, hU₁, hpU₁⟩
    rw [← U₁.closure_interior_eq, mem_closure_iff] at hpU₁
    obtain ⟨q, hq_int, hqU₁⟩ := hpU₁ _ hopen ⟨hp1, hp2⟩
    have h2_mem : q ∈ polySupport L₂ := hsub₂ (T₂.interior_subset_closedSet hq_int.2)
    simp only [polySupport, Set.mem_iUnion, exists_prop] at h2_mem
    rcases h2_mem with ⟨U₂, hU₂, hqU₂⟩
    rw [← U₂.closure_interior_eq, mem_closure_iff] at hqU₂
    obtain ⟨r, hr_int, hrU₂⟩ := hqU₂ (T₁.interior ∩ T₂.interior ∩ U₁.interior)
      (hopen.inter U₁.isOpen_interior) ⟨hq_int, hqU₁⟩
    exact (Set.disjoint_left.mp (h12 U₁ hU₁ U₂ hU₂)) hr_int.2 hrU₂
  have hmap_dst : pieces.map (fun p => p.2.mapTriangle p.1) =
      ps₁.map (fun p => p.2.mapTriangle p.1) ++
      (ps₂.map (fun p => p.2.mapTriangle p.1)).map g.mapTriangle := by
    simp only [pieces, ps₂', List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _; ext <;> simp [RigidMotion.mapTriangle]
  have hD_dst : DisjointInteriors (pieces.map (fun p => p.2.mapTriangle p.1)) := by
    rw [hmap_dst]
    refine disjoint_interiors_of_disjoint_closedSet hD2₁ (disjointInteriors_map_rigid g _ hD2₂) ?_
    intro T₁ hT₁ T₂ hT₂
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have hp1' : p.2 ≤ h₁ := by
      have hmem : p ∈ (axisRect 1 h₁ zero_lt_one hh₁).support := by
        rw [← hS2₁]
        simp only [polySupport, Set.mem_iUnion, exists_prop]
        exact ⟨T₁, hT₁, T₁.interior_subset_closedSet hp1⟩
      rw [axisRect_support] at hmem
      exact hmem.2.2
    have hT₁_lt : p.2 < h₁ := by
      -- Since `T₁.interior` is open and `T₁.interior ⊆ {q | q.2 ≤ h₁}`, `p.2 < h₁`!
      by_contra hge
      have hpeq : p.2 = h₁ := le_antisymm hp1' (le_of_not_gt hge)
      have hopen : IsOpen T₁.interior := T₁.isOpen_interior
      rw [Metric.isOpen_iff] at hopen
      obtain ⟨ε, hε, hball⟩ := hopen p hp1
      have hmem' : (p.1, p.2 + ε / 2) ∈ T₁.interior := by
        apply hball
        simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
          show p.2 + ε / 2 - p.2 = ε / 2 by ring, abs_of_pos (by positivity)]
        linarith
      have hle' : (p.1, p.2 + ε / 2).2 ≤ h₁ := by
        have hmem : (p.1, p.2 + ε / 2) ∈ (axisRect 1 h₁ zero_lt_one hh₁).support := by
          rw [← hS2₁]
          simp only [polySupport, Set.mem_iUnion, exists_prop]
          exact ⟨T₁, hT₁, T₁.interior_subset_closedSet hmem'⟩
        rw [axisRect_support] at hmem
        exact hmem.2.2
      simp at hle'; linarith
    have hp2' : h₁ ≤ p.2 := by
      have hmem : p ∈ g.apply '' (axisRect 1 h₂ zero_lt_one hh₂).support := by
        rw [← hS2₂, ← polySupport_map_rigid]
        simp only [polySupport, Set.mem_iUnion, exists_prop]
        exact ⟨T₂, hT₂, T₂.interior_subset_closedSet hp2⟩
      rw [axisRect_support] at hmem
      rcases hmem with ⟨⟨u, v⟩, ⟨_, hv⟩, rfl⟩
      simp [g, RigidMotion.apply_trans]; exact hv.1
    linarith
  have hS_src : polySupport (pieces.map Prod.fst) =
      (⟨L₁ ++ L₂, disjoint_interiors_of_disjoint_closedSet h1 h2 h12⟩ : Polygon).support := by
    have hmap : pieces.map Prod.fst = ps₁.map Prod.fst ++ ps₂.map Prod.fst := by
      simp [pieces, ps₂', List.map_append, List.map_map, Function.comp_def]
    rw [hmap, polySupport_append]
    change polySupport (ps₁.map Prod.fst) ∪ polySupport (ps₂.map Prod.fst) =
      polySupport (L₁ ++ L₂)
    rw [polySupport_append]
    have h1' : polySupport (ps₁.map Prod.fst) = polySupport L₁ := hS1₁
    have h2' : polySupport (ps₂.map Prod.fst) = polySupport L₂ := hS1₂
    rw [h1', h2']
  have hS_dst : polySupport (pieces.map (fun p => p.2.mapTriangle p.1)) =
      (axisRect 1 (h₁ + h₂) zero_lt_one (add_pos hh₁ hh₂)).support := by
    rw [hmap_dst]
    have hun : polySupport (ps₁.map (fun p => p.2.mapTriangle p.1) ++
        (ps₂.map (fun p => p.2.mapTriangle p.1)).map g.mapTriangle) =
        polySupport (ps₁.map (fun p => p.2.mapTriangle p.1)) ∪
        g.apply '' polySupport (ps₂.map (fun p => p.2.mapTriangle p.1)) := by
      rw [← polySupport_map_rigid g, polySupport_append]
    rw [hun, hS2₁, hS2₂, axisRect_support, axisRect_support, axisRect_support]
    ext ⟨x, y⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_image, g, RigidMotion.apply_trans]
    constructor
    · rintro (⟨hx, hy⟩ | ⟨⟨u, v⟩, ⟨hu, hv⟩, hxy⟩)
      · exact ⟨hx, hy.1, by linarith⟩
      · have hx := congrArg Prod.fst hxy
        have hy := congrArg Prod.snd hxy
        simp only [add_zero] at hx hy
        subst hx; subst hy
        exact ⟨hu, by linarith, by linarith⟩
    · rintro ⟨hx, hy0, hy12⟩
      rcases le_or_gt y h₁ with hy | hy
      · exact Or.inl ⟨hx, hy0, hy⟩
      · exact Or.inr ⟨(x, y - h₁), ⟨hx, by linarith, by linarith⟩, by ext <;> simp⟩
  exact ⟨pieces, hD_src, hD_dst, hS_src, hS_dst⟩

/-- Every polygon of positive area is equidecomposable to a unit-width rectangle `[0, 1] × [0, P.area]`. -/
theorem polygon_to_unit_rect (P : Polygon) (hP : 0 < P.area) :
    Equidecomposable P (axisRect 1 P.area zero_lt_one hP) := by
  rcases P with ⟨L, hL⟩
  induction L with
  | nil => simp [Polygon.area, polyArea] at hP
  | cons T ts ih =>
    rw [DisjointInteriors, List.pairwise_cons] at hL
    cases ts with
    | nil =>
      have harea : (⟨[T], by simp [DisjointInteriors]⟩ : Polygon).area = T.area := by
        simp [Polygon.area, polyArea]
      have htr := triangle_to_unit_rect T
      have hrect : axisRect 1 T.area zero_lt_one T.area_pos =
          axisRect 1 (⟨[T], by simp [DisjointInteriors]⟩ : Polygon).area zero_lt_one hP := by
        congr 1; exact harea.symm
      rw [hrect] at htr; exact htr
    | cons T₂ ts₂ =>
      have hts2_nonneg : 0 ≤ (List.map Triangle.area ts₂).sum := polyArea_nonneg ts₂
      have hts_pos : 0 < polyArea (T₂ :: ts₂) := by
        simp only [polyArea, List.map_cons, List.sum_cons]
        linarith [T₂.area_pos', hts2_nonneg]
      have h1 := triangle_to_unit_rect T
      have h2 := ih hL.2 hts_pos
      have happ := equidecomposable_append_unit_rect (by simp [DisjointInteriors]) hL.2
        (fun _ hmem T' hT' => by simp at hmem; subst hmem; exact hL.1 T' hT')
        (h₁ := T.area) T.area_pos' hts_pos h1 h2
      have harea_eq : T.area + polyArea (T₂ :: ts₂) =
          (⟨T :: T₂ :: ts₂, by rw [DisjointInteriors, List.pairwise_cons]; exact hL⟩ : Polygon).area := by
        simp [Polygon.area, polyArea]
      have hrect : axisRect 1 (T.area + polyArea (T₂ :: ts₂)) zero_lt_one (add_pos T.area_pos' hts_pos) =
          axisRect 1 (⟨T :: T₂ :: ts₂, by rw [DisjointInteriors, List.pairwise_cons]; exact hL⟩ : Polygon).area
            zero_lt_one hP := by
        congr 1
      rw [hrect] at happ; exact happ

/-- **Wallace-Bolyai-Gerwien theorem**: Two planar polygons are equidecomposable (scissors-congruent)
if and only if they have the same total area. -/
theorem wallace_bolyai_gerwien (P Q : Polygon) :
    Equidecomposable P Q ↔ P.area = Q.area := by
  constructor
  · exact equidecomposable_area_eq
  · intro harea
    rcases eq_or_lt_of_le P.area_nonneg with hP0 | hPpos
    · have hQ0 : Q.area = 0 := by linarith
      have hPnil : P.pieces = [] := by
        cases h : P.pieces with
        | nil => rfl
        | cons T ts =>
          exfalso
          have hts_nonneg : 0 ≤ (List.map Triangle.area ts).sum := polyArea_nonneg ts
          have hpos : 0 < P.area := by
            rw [Polygon.area, h, polyArea, List.map_cons, List.sum_cons]
            linarith [T.area_pos', hts_nonneg]
          linarith
      have hQnil : Q.pieces = [] := by
        cases h : Q.pieces with
        | nil => rfl
        | cons T ts =>
          exfalso
          have hts_nonneg : 0 ≤ (List.map Triangle.area ts).sum := polyArea_nonneg ts
          have hpos : 0 < Q.area := by
            rw [Polygon.area, h, polyArea, List.map_cons, List.sum_cons]
            linarith [T.area_pos', hts_nonneg]
          linarith
      refine ⟨[], by simp [DisjointInteriors], by simp [DisjointInteriors], ?_, ?_⟩
      · simp [Polygon.support, polySupport, hPnil]
      · simp [Polygon.support, polySupport, hQnil]
    · have hQpos : 0 < Q.area := by linarith
      have hPrect := polygon_to_unit_rect P hPpos
      have hQrect := polygon_to_unit_rect Q hQpos
      have hrect_eq : axisRect 1 Q.area zero_lt_one hQpos =
          axisRect 1 P.area zero_lt_one hPpos := by
        congr 1; exact harea.symm
      rw [hrect_eq] at hQrect
      exact equidecomposable_trans hPrect (equidecomposable_symm hQrect)

end
end

end WallaceBolyaiGerwien
