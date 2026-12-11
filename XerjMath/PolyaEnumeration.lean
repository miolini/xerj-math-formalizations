module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Pólya Enumeration Theorem

This file proves the Pólya enumeration theorem (`Q1037559` in the Xerj Math observatory /
Mathlib 1000+ list) over an arbitrary commutative ring `R`, together with its `Field` (`CharZero`)
form and unweighted counting specialization:

Given a finite group `G` acting on a finite set `X`, a finite set of colors `C`, and a weight
function `w : C → R`:
* `G` acts on colorings `f : X → C` via `(g • f) x = f (g⁻¹ • x)` (`PolyaEnumeration.coloringAction`).
* The coloring weight `W f = ∏ x : X, w (f x)` is `G`-invariant, descending to a well-defined
  weight `PolyaEnumeration.orbitWeight` on coloring orbits.
* For each `g : G`, the cycles of `π = MulAction.toPerm g` are the equivalence classes
  `Quotient (Equiv.Perm.SameCycle.setoid π)`, with cycle lengths
  `PolyaEnumeration.cycleLen π c`.

## Main results

* `PolyaEnumeration.weighted_burnside`: weighted Burnside's lemma for any finite group action and
  invariant weight function.
* `PolyaEnumeration.polya_enumeration`:
  `(Fintype.card G : R) * ∑ orb, orbitWeight G w orb =`
  `  ∑ g : G, ∏ c : Quotient (Equiv.Perm.SameCycle.setoid (MulAction.toPerm g)),`
  `    ∑ a : C, w a ^ cycleLen (MulAction.toPerm g) c`
* `PolyaEnumeration.polya_enumeration_field`: `Field` (`CharZero`) form dividing by `Fintype.card G`.
* `PolyaEnumeration.polya_enumeration_unweighted`: unweighted counting specialization (`w ≡ 1`).
-/

open Finset

public section

namespace PolyaEnumeration

/-- **Weighted Burnside's lemma**: for a finite group `G` acting on a finite type `α` and a
`G`-invariant weight function `W : α → R` into a commutative ring `R`,
`|G| * ∑ orb, W(orb) = ∑ g : G, ∑_{a : g • a = a} W(a)`. -/
theorem weighted_burnside {G α R : Type*} [Group G] [Fintype G] [Fintype α] [DecidableEq α]
    [MulAction G α] [CommRing R] (W : α → R) (hW : ∀ (g : G) (a : α), W (g • a) = W a) :
    letI := Classical.decRel (MulAction.orbitRel G α).r
    (Fintype.card G : R) *
      ∑ orb : MulAction.orbitRel.Quotient G α,
        Quotient.liftOn' orb W (fun a b h => by
          obtain ⟨g, rfl⟩ := h
          exact hW g b) =
      ∑ g : G, ∑ a ∈ Finset.univ.filter (fun a : α => g • a = a), W a := by
  classical
  -- Step 1: Swap the sum on the RHS to group by `a : α`.
  have hrhs :
      ∑ g : G, ∑ a ∈ Finset.univ.filter (fun a : α => g • a = a), W a =
        ∑ a : α, (Fintype.card (MulAction.stabilizer G a) : R) * W a := by
    have h1 : ∀ g : G,
        ∑ a ∈ Finset.univ.filter (fun a : α => g • a = a), W a =
          ∑ a : α, if g • a = a then W a else 0 := fun g => by
      rw [Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : ∑ g : G, (if g • a = a then W a else 0) =
        (∑ g : G, if g • a = a then (1 : R) else 0) * W a := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
    rw [h2, Finset.sum_boole]
    congr 2
    rw [Fintype.card_subtype]
    rfl
  rw [hrhs, Finset.mul_sum]
  -- Step 2: Fiber `∑ a : α` over `MulAction.orbitRel.Quotient G α`.
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (MulAction.orbitRel.Quotient G α)))
    (g := fun a : α => (Quotient.mk'' a : MulAction.orbitRel.Quotient G α))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun orb _ => ?_
  induction orb using Quotient.inductionOn with
  | h a₀ =>
    simp only [Quotient.liftOn'_mk'']
    -- Every `a` in the fiber has `W a = W a₀` and `|stab a| = |stab a₀|`.
    have hfiber_term : ∀ a ∈ Finset.univ.filter
        (fun a : α => (Quotient.mk'' a : MulAction.orbitRel.Quotient G α) = Quotient.mk'' a₀),
        (Fintype.card (MulAction.stabilizer G a) : R) * W a =
          (Fintype.card (MulAction.stabilizer G a₀) : R) * W a₀ := by
      intro a ha
      have hrel : (MulAction.orbitRel G α).r a a₀ :=
        Quotient.exact' (Finset.mem_filter.mp ha).2
      obtain ⟨h, hh⟩ := hrel
      have hh' : h • a₀ = a := hh
      have hWa : W a = W a₀ := by rw [← hh', hW]
      have hstab : Fintype.card (MulAction.stabilizer G a) =
          Fintype.card (MulAction.stabilizer G a₀) := by
        refine Fintype.card_congr
          { toFun := fun g => ⟨h⁻¹ * g.1 * h, by
              show (h⁻¹ * g.1 * h) • a₀ = a₀
              rw [mul_smul, mul_smul, hh', g.2, ← hh', inv_smul_smul]⟩
            invFun := fun g => ⟨h * g.1 * h⁻¹, by
              show (h * g.1 * h⁻¹) • a = a
              rw [mul_smul, mul_smul, ← hh', inv_smul_smul, g.2]⟩
            left_inv := fun g => by ext; group
            right_inv := fun g => by ext; group }
      rw [hWa, hstab]
    rw [Finset.sum_congr rfl hfiber_term, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 1
    -- The fiber size equals `Fintype.card (MulAction.orbit G a₀)`.
    have hfiber_card :
        (Finset.univ.filter
          (fun a : α => (Quotient.mk'' a : MulAction.orbitRel.Quotient G α) = Quotient.mk'' a₀)).card =
          Fintype.card (MulAction.orbit G a₀) := by
      rw [Fintype.card_subtype]
      congr 1
    rw [hfiber_card]
    have horb_stab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G a₀
    rw [← Nat.cast_mul, horb_stab]

/-- The induced left `G`-action on colorings `X → C` defined by `(g • f) x = f (g⁻¹ • x)`. -/
@[instance_reducible]
def coloringAction (G : Type*) {X C : Type*} [Group G] [MulAction G X] :
    MulAction G (X → C) where
  smul g f x := f (g⁻¹ • x)
  one_smul f := by ext x; change f ((1 : G)⁻¹ • x) = f x; simp
  mul_smul g₁ g₂ f := by
    ext x
    change f ((g₁ * g₂)⁻¹ • x) = f (g₂⁻¹ • g₁⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

/-- The weight of a coloring `f : X → C` under `w : C → R` is `∏ x : X, w (f x)`. -/
def coloringWeight {X C R : Type*} [Fintype X] [CommRing R] (w : C → R) (f : X → C) : R :=
  ∏ x : X, w (f x)

/-- The coloring weight is invariant under `coloringAction`. -/
theorem coloringWeight_smul {G X C R : Type*} [Group G] [Fintype X] [MulAction G X] [CommRing R]
    (w : C → R) (g : G) (f : X → C) :
    coloringWeight w (@HSMul.hSMul G (X → C) (X → C) (@instHSMul G (X → C) (coloringAction G).toSMul) g f) =
      coloringWeight w f := by
  unfold coloringWeight
  exact Fintype.prod_equiv (MulAction.toPerm (β := X) g⁻¹) _ _ fun _ => rfl

/-- The well-defined weight of a coloring orbit under `coloringAction`. -/
def orbitWeight (G : Type*) {X C R : Type*} [Group G] [Fintype X] [MulAction G X] [CommRing R]
    (w : C → R) :
    @MulAction.orbitRel.Quotient G (X → C) _ (coloringAction G) → R :=
  letI : MulAction G (X → C) := coloringAction G
  fun orb => Quotient.liftOn' orb (coloringWeight w) (fun f₁ f₂ h => by
    obtain ⟨g, rfl⟩ := h
    exact coloringWeight_smul w g f₂)

/-- The length of a cycle `c` of a permutation `π : Equiv.Perm X`. -/
noncomputable def cycleLen {X : Type*} [Fintype X] (π : Equiv.Perm X)
    (c : Quotient (Equiv.Perm.SameCycle.setoid π)) : ℕ :=
  letI := Classical.decEq (Quotient (Equiv.Perm.SameCycle.setoid π))
  (Finset.univ.filter fun x : X => Quotient.mk (Equiv.Perm.SameCycle.setoid π) x = c).card

/-- **Pólya enumeration theorem** (`CommRing` form):
`|G| * ∑ orb, orbitWeight G w orb = ∑ g : G, ∏ c : Cycles(g), ∑ a : C, w a ^ cycleLen g c`. -/
theorem polya_enumeration {G X C R : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [MulAction G X] [Fintype C] [DecidableEq C] [CommRing R]
    (w : C → R) :
    letI : MulAction G (X → C) := coloringAction G
    letI := Classical.decRel (MulAction.orbitRel G (X → C)).r
    (Fintype.card G : R) *
      ∑ orb : MulAction.orbitRel.Quotient G (X → C), orbitWeight G w orb =
      ∑ g : G,
        letI := Classical.decRel (Equiv.Perm.SameCycle.setoid (MulAction.toPerm (β := X) g)).r
        ∏ c : Quotient (Equiv.Perm.SameCycle.setoid (MulAction.toPerm (β := X) g)),
          ∑ a : C, w a ^ cycleLen (MulAction.toPerm (β := X) g) c := by
  classical
  let _ : MulAction G (X → C) := coloringAction G
  have hburn := weighted_burnside (G := G) (α := X → C) (W := coloringWeight w)
    (coloringWeight_smul w)
  refine hburn.trans (Finset.sum_congr rfl fun g _ => ?_)
  -- For a fixed `g : G`, biject `g`-fixed colorings with functions `Quotient (SameCycle π) → C`.
  set π : Equiv.Perm X := MulAction.toPerm (β := X) g
  set Q := Quotient (Equiv.Perm.SameCycle.setoid π)
  let mk : X → Q := Quotient.mk (Equiv.Perm.SameCycle.setoid π)
  -- `g • f = f` iff `f` is constant on `π`-cycles.
  have hfixed_iff : ∀ f : X → C, g • f = f ↔ ∀ x y : X, π.SameCycle x y → f x = f y := by
    intro f
    constructor
    · intro hf x y hxy
      have hstep : ∀ x : X, f (π x) = f x := fun x => by
        have h := congrFun hf (g • x)
        change f (g⁻¹ • (g • x)) = f (g • x) at h
        rw [inv_smul_smul] at h
        exact h.symm
      obtain ⟨k, rfl⟩ := hxy
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have hpow : π ^ ((n : ℤ) + 1) = π * π ^ (n : ℤ) := by
          rw [add_comm, zpow_add, zpow_one]
        rw [hpow, Equiv.Perm.mul_apply, hstep]
        exact ih
      | pred n ih =>
        have hinv : ∀ z : X, f (π⁻¹ z) = f z := fun z => by
          have := hstep (π⁻¹ z)
          simpa using this.symm
        have hpow : π ^ (-(n : ℤ) - 1) = π⁻¹ * π ^ (-(n : ℤ)) := by
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
        rw [hpow, Equiv.Perm.mul_apply, hinv]
        exact ih
    · intro hconst
      ext x
      change f (g⁻¹ • x) = f x
      refine hconst (g⁻¹ • x) x ⟨1, ?_⟩
      simp [π]
  -- Biject `Finset.univ.filter (fun f => g • f = f)` with `Q → C`.
  have hsum_fixed :
      ∑ f ∈ Finset.univ.filter (fun f : X → C => g • f = f), coloringWeight w f =
        ∑ φ : Q → C, ∏ c : Q, w (φ c) ^ cycleLen π c := by
    symm
    refine Finset.sum_bij (fun φ _ => fun x => φ (mk x)) ?_ ?_ ?_ ?_
    · intro φ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hfixed_iff _).mpr fun x y hxy => ?_⟩
      exact congrArg φ (Quotient.sound hxy)
    · intro φ₁ _ φ₂ _ h
      ext c
      induction c using Quotient.inductionOn with
      | h x => exact congrFun h x
    · intro f hf
      have hconst := (hfixed_iff f).mp (Finset.mem_filter.mp hf).2
      refine ⟨Quotient.lift f hconst, Finset.mem_univ _, ?_⟩
      ext x
      rfl
    · intro φ _
      unfold coloringWeight
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset Q))
        (g := mk) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun c _ => ?_
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : X => mk x = c),
          w (φ (mk x)) = w (φ c) := fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      congr 1
      unfold cycleLen
      congr 1
      ext x
      simp [mk]
  rw [hsum_fixed, Fintype.prod_sum]

/-- **Pólya enumeration theorem** (`Field` of characteristic `0` form):
`∑ orb, orbitWeight G w orb = (|G|)⁻¹ * ∑ g : G, ∏ c : Cycles(g), ∑ a : C, w a ^ cycleLen g c`. -/
theorem polya_enumeration_field {G X C K : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [MulAction G X] [Fintype C] [DecidableEq C] [Field K] [CharZero K]
    (w : C → K) :
    letI : MulAction G (X → C) := coloringAction G
    letI := Classical.decRel (MulAction.orbitRel G (X → C)).r
    ∑ orb : MulAction.orbitRel.Quotient G (X → C), orbitWeight G w orb =
      (Fintype.card G : K)⁻¹ *
        ∑ g : G,
          letI := Classical.decRel (Equiv.Perm.SameCycle.setoid (MulAction.toPerm (β := X) g)).r
          ∏ c : Quotient (Equiv.Perm.SameCycle.setoid (MulAction.toPerm (β := X) g)),
            ∑ a : C, w a ^ cycleLen (MulAction.toPerm (β := X) g) c := by
  have h := polya_enumeration (G := G) (X := X) (C := C) (R := K) w
  have hG : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← h, inv_mul_cancel_left₀ hG]

/-- **Pólya enumeration theorem** (unweighted counting specialization):
`|G| * |Orbits(X → C)| = ∑ g : G, |C| ^ (numCycles g)`. -/
theorem polya_enumeration_unweighted {G X C : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [MulAction G X] [Fintype C] [DecidableEq C] :
    letI : MulAction G (X → C) := coloringAction G
    letI := Classical.decRel (MulAction.orbitRel G (X → C)).r
    Fintype.card G * Fintype.card (MulAction.orbitRel.Quotient G (X → C)) =
      ∑ g : G,
        letI := Classical.decRel (Equiv.Perm.SameCycle.setoid (MulAction.toPerm (β := X) g)).r
        Fintype.card C ^ Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (MulAction.toPerm (β := X) g))) := by
  classical
  let _ : MulAction G (X → C) := coloringAction G
  have h := polya_enumeration (G := G) (X := X) (C := C) (R := ℤ) (fun _ : C => (1 : ℤ))
  have hlhs :
      ∑ orb : MulAction.orbitRel.Quotient G (X → C), orbitWeight G (fun _ : C => (1 : ℤ)) orb =
        (Fintype.card (MulAction.orbitRel.Quotient G (X → C)) : ℤ) := by
    have h1 : ∀ orb : MulAction.orbitRel.Quotient G (X → C),
        orbitWeight G (fun _ : C => (1 : ℤ)) orb = 1 := fun orb => by
      induction orb using Quotient.inductionOn with
      | h f => simp [orbitWeight, coloringWeight]
    simp [h1]
  have hrhs : ∀ g : G,
      (∏ c : Quotient (Equiv.Perm.SameCycle.setoid (MulAction.toPerm (β := X) g)),
        ∑ _a : C, (1 : ℤ) ^ cycleLen (MulAction.toPerm (β := X) g) c) =
      ((Fintype.card C ^
        Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (MulAction.toPerm (β := X) g))) : ℕ) : ℤ) := by
    intro g
    simp [Finset.prod_const]
  rw [hlhs] at h
  simp_rw [hrhs] at h
  exact_mod_cast h

end PolyaEnumeration

end
