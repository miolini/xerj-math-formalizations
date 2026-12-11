module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice

import Mathlib.Tactic.Linarith

/-!
# Topkis's Monotonicity Theorem

This file formalizes **Topkis's theorem** (`Q7824894`, Donald M. Topkis 1978) on monotone
comparative statics in lattices:

If `X` is a lattice, `T` is a preorder, `f : X → T → ℝ` is supermodular in `x` and has
increasing differences in `(x, t)`, and `S₁, S₂ ⊆ X` satisfy the strong set order
`S₁ ≤_strong S₂`, then for any `t₁ ≤ t₂`, the argmax sets satisfy
`argmax (f · t₁) S₁ ≤_strong argmax (f · t₂) S₂`.

## Main Definitions

* `Topkis.StrongSetLe A B`: the strong set order on subsets `A, B : Set X` of a lattice `X`,
  meaning `∀ a ∈ A, ∀ b ∈ B, a ⊓ b ∈ A ∧ a ⊔ b ∈ B`.
* `Topkis.IsSupermodular g`: `∀ x y : X, g x + g y ≤ g (x ⊔ y) + g (x ⊓ y)`.
* `Topkis.HasIncreasingDifferences f`:
  `∀ x₁ x₂ : X, ∀ t₁ t₂ : T, x₁ ≤ x₂ → t₁ ≤ t₂ → f x₂ t₁ - f x₁ t₁ ≤ f x₂ t₂ - f x₁ t₂`.
* `Topkis.HasStrictIncreasingDifferences f`:
  `∀ x₁ x₂ : X, ∀ t₁ t₂ : T, x₁ < x₂ → t₁ < t₂ → f x₂ t₁ - f x₁ t₁ < f x₂ t₂ - f x₁ t₂`.
* `Topkis.argmax g S`: `{x ∈ S | ∀ y ∈ S, g y ≤ g x}`.

## Main Results

* `Topkis.topkis_theorem`: **Topkis's monotonicity theorem** —
  `StrongSetLe (argmax (fun x => f x t₁) S₁) (argmax (fun x => f x t₂) S₂)`.
* `Topkis.topkis_unique_maximizer`: if `x₁` is the unique maximizer of `f · t₁` on `S₁` and
  `x₂` is the unique maximizer of `f · t₂` on `S₂`, then `x₁ ≤ x₂`.
* `Topkis.topkis_strict`: under strict increasing differences, every maximizer at `t₁` on
  `S₁` is `≤` every maximizer at `t₂` on `S₂` for `t₁ < t₂`.
* `Topkis.topkis_sublattice_fixed`: specialization to a fixed sublattice `S₁ = S₂ = S`.
-/

public section

namespace Topkis

section Definitions

variable {X T : Type*} [Lattice X] [Preorder T]

/-- **Strong set order** on subsets of a lattice `X`: `A ≤_strong B` iff for every `a ∈ A`
and `b ∈ B`, `a ⊓ b ∈ A` and `a ⊔ b ∈ B`. -/
def StrongSetLe (A B : Set X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ⊓ b ∈ A ∧ a ⊔ b ∈ B

/-- A subset `S ⊆ X` is a **sublattice** iff `StrongSetLe S S`. -/
def IsSublattice (S : Set X) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S ∧ a ⊔ b ∈ S

lemma isSublattice_iff_strongSetLe (S : Set X) : IsSublattice S ↔ StrongSetLe S S :=
  Iff.rfl

lemma strongSetLe_singleton_iff (a b : X) :
    StrongSetLe ({a} : Set X) ({b} : Set X) ↔ a ≤ b := by
  constructor
  · intro h
    have ⟨hinf, _⟩ := h a rfl b rfl
    have heq : a ⊓ b = a := hinf
    exact inf_eq_left.mp heq
  · intro hab x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    exact ⟨inf_eq_left.mpr hab, sup_eq_right.mpr hab⟩

/-- A function `g : X → ℝ` on a lattice is **supermodular** if
`g x + g y ≤ g (x ⊔ y) + g (x ⊓ y)` for all `x, y : X`. -/
def IsSupermodular (g : X → ℝ) : Prop :=
  ∀ x y : X, g x + g y ≤ g (x ⊔ y) + g (x ⊓ y)

/-- A function `f : X → T → ℝ` has **increasing differences** if `f x₂ t - f x₁ t` is
nondecreasing in `t` whenever `x₁ ≤ x₂`. -/
def HasIncreasingDifferences (f : X → T → ℝ) : Prop :=
  ∀ x₁ x₂ : X, ∀ t₁ t₂ : T, x₁ ≤ x₂ → t₁ ≤ t₂ → f x₂ t₁ - f x₁ t₁ ≤ f x₂ t₂ - f x₁ t₂

/-- A function `f : X → T → ℝ` has **strictly increasing differences** if `f x₂ t - f x₁ t`
is strictly increasing in `t` whenever `x₁ < x₂`. -/
def HasStrictIncreasingDifferences (f : X → T → ℝ) : Prop :=
  ∀ x₁ x₂ : X, ∀ t₁ t₂ : T, x₁ < x₂ → t₁ < t₂ → f x₂ t₁ - f x₁ t₁ < f x₂ t₂ - f x₁ t₂

/-- The set of maximizers of `g : X → ℝ` on `S : Set X`. -/
def argmax (g : X → ℝ) (S : Set X) : Set X :=
  {x ∈ S | ∀ y ∈ S, g y ≤ g x}

end Definitions

section Theorems

variable {X T : Type*} [Lattice X] [Preorder T]

/-- **Topkis's Monotonicity Theorem**:
Suppose `f : X → T → ℝ` is supermodular in `x` (at `t₁`) and has increasing differences in
`(x, t)`. If `t₁ ≤ t₂` and `S₁ ≤_strong S₂`, then
`argmax (f · t₁) S₁ ≤_strong argmax (f · t₂) S₂`. -/
theorem topkis_theorem {f : X → T → ℝ}
    (hsuper : ∀ t : T, IsSupermodular (fun x => f x t))
    (hid : HasIncreasingDifferences f)
    {S₁ S₂ : Set X} (hS : StrongSetLe S₁ S₂)
    {t₁ t₂ : T} (ht : t₁ ≤ t₂) :
    StrongSetLe (argmax (fun x => f x t₁) S₁) (argmax (fun x => f x t₂) S₂) := by
  rintro x₁ ⟨hx₁S, hx₁max⟩ x₂ ⟨hx₂S, hx₂max⟩
  obtain ⟨hinfS, hsupS⟩ := hS x₁ hx₁S x₂ hx₂S
  have h1 : f (x₁ ⊓ x₂) t₁ ≤ f x₁ t₁ := hx₁max (x₁ ⊓ x₂) hinfS
  have h2 : f (x₁ ⊔ x₂) t₂ ≤ f x₂ t₂ := hx₂max (x₁ ⊔ x₂) hsupS
  have hsm : f x₁ t₁ + f x₂ t₁ ≤ f (x₁ ⊔ x₂) t₁ + f (x₁ ⊓ x₂) t₁ :=
    hsuper t₁ x₁ x₂
  have hinc : f (x₁ ⊔ x₂) t₁ - f x₂ t₁ ≤ f (x₁ ⊔ x₂) t₂ - f x₂ t₂ :=
    hid x₂ (x₁ ⊔ x₂) t₁ t₂ le_sup_right ht
  refine ⟨⟨hinfS, fun y hy => ?_⟩, ⟨hsupS, fun y hy => ?_⟩⟩
  · have hy1 : f y t₁ ≤ f x₁ t₁ := hx₁max y hy
    linarith
  · have hy2 : f y t₂ ≤ f x₂ t₂ := hx₂max y hy
    linarith

/-- **Topkis's Theorem (Fixed Sublattice Form)**:
If `S ⊆ X` is a sublattice, `f` is supermodular in `x` and has increasing differences, and
`t₁ ≤ t₂`, then `argmax (f · t₁) S ≤_strong argmax (f · t₂) S`. -/
theorem topkis_sublattice_fixed {f : X → T → ℝ}
    (hsuper : ∀ t : T, IsSupermodular (fun x => f x t))
    (hid : HasIncreasingDifferences f)
    {S : Set X} (hS : IsSublattice S)
    {t₁ t₂ : T} (ht : t₁ ≤ t₂) :
    StrongSetLe (argmax (fun x => f x t₁) S) (argmax (fun x => f x t₂) S) :=
  topkis_theorem hsuper hid hS ht

/-- **Topkis's Theorem (Unique Maximizer Form)**:
If `x₁` is the unique maximizer of `f · t₁` on `S₁`, `x₂` is the unique maximizer of
`f · t₂` on `S₂`, `S₁ ≤_strong S₂`, and `t₁ ≤ t₂`, then `x₁ ≤ x₂`. -/
theorem topkis_unique_maximizer {f : X → T → ℝ}
    (hsuper : ∀ t : T, IsSupermodular (fun x => f x t))
    (hid : HasIncreasingDifferences f)
    {S₁ S₂ : Set X} (hS : StrongSetLe S₁ S₂)
    {t₁ t₂ : T} (ht : t₁ ≤ t₂)
    {x₁ x₂ : X}
    (hmax₁ : argmax (fun x => f x t₁) S₁ = {x₁})
    (hmax₂ : argmax (fun x => f x t₂) S₂ = {x₂}) :
    x₁ ≤ x₂ := by
  have hstrong := topkis_theorem hsuper hid hS ht
  rw [hmax₁, hmax₂, strongSetLe_singleton_iff] at hstrong
  exact hstrong

/-- **Topkis's Theorem (Selection / Pointwise Monotonicity under Strict Increasing Differences)**:
If `f` is supermodular in `x` and has strictly increasing differences, `S₁ ≤_strong S₂`,
and `t₁ < t₂`, then every maximizer `x₁ ∈ argmax (f · t₁) S₁` satisfies `x₁ ≤ x₂` for
every maximizer `x₂ ∈ argmax (f · t₂) S₂`. -/
theorem topkis_strict {f : X → T → ℝ}
    (hsuper : ∀ t : T, IsSupermodular (fun x => f x t))
    (hsid : HasStrictIncreasingDifferences f)
    {S₁ S₂ : Set X} (hS : StrongSetLe S₁ S₂)
    {t₁ t₂ : T} (ht : t₁ < t₂)
    {x₁ x₂ : X}
    (hx₁ : x₁ ∈ argmax (fun x => f x t₁) S₁)
    (hx₂ : x₂ ∈ argmax (fun x => f x t₂) S₂) :
    x₁ ≤ x₂ := by
  by_contra hnot
  have hlt : x₂ < x₁ ⊔ x₂ := lt_of_le_of_ne le_sup_right (fun h => hnot (h ▸ le_sup_left))
  obtain ⟨hinfS, hsupS⟩ := hS x₁ hx₁.1 x₂ hx₂.1
  have h1 : f (x₁ ⊓ x₂) t₁ ≤ f x₁ t₁ := hx₁.2 (x₁ ⊓ x₂) hinfS
  have h2 : f (x₁ ⊔ x₂) t₂ ≤ f x₂ t₂ := hx₂.2 (x₁ ⊔ x₂) hsupS
  have hsm : f x₁ t₁ + f x₂ t₁ ≤ f (x₁ ⊔ x₂) t₁ + f (x₁ ⊓ x₂) t₁ := hsuper t₁ x₁ x₂
  have hinc : f (x₁ ⊔ x₂) t₁ - f x₂ t₁ < f (x₁ ⊔ x₂) t₂ - f x₂ t₂ :=
    hsid x₂ (x₁ ⊔ x₂) t₁ t₂ hlt ht
  linarith

/-- **Order-Preserving Selection**: under the hypotheses of `topkis_theorem`, if `x*(t)`
is any selection of maximizers (`x*(t) ∈ argmax (f · t) S(t)`) and `f` has strictly
increasing differences, then `x*` is monotone (`t₁ < t₂ → x*(t₁) ≤ x*(t₂)`). -/
theorem topkis_selection_monotone {X T : Type*} [Lattice X] [PartialOrder T]
    {f : X → T → ℝ}
    (hsuper : ∀ t : T, IsSupermodular (fun x => f x t))
    (hsid : HasStrictIncreasingDifferences f)
    {S : T → Set X} (hS : ∀ t₁ t₂ : T, t₁ ≤ t₂ → StrongSetLe (S t₁) (S t₂))
    {xstar : T → X} (hx : ∀ t : T, xstar t ∈ argmax (fun x => f x t) (S t)) :
    Monotone xstar := by
  intro t₁ t₂ ht
  rcases eq_or_lt_of_le ht with h | hlt
  · exact (congr_arg xstar h).le
  · exact topkis_strict hsuper hsid (hS t₁ t₂ ht) hlt (hx t₁) (hx t₂)

end Theorems

end Topkis
