/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Stone's Representation Theorem for Boolean Algebras

This file formalizes **Stone's representation theorem for Boolean algebras** (`Q1166774`):

1. **Stone space (`StoneSpace B`)**: the space of Boolean algebra homomorphisms `B → Bool`
   (equivalently, ultrafilters on `B`), equipped with the subspace topology inherited from the
   product topology `B → Bool`.
2. **Stone space properties**: `StoneSpace B` is compact (`CompactSpace`), Hausdorff
   (`T2Space`), and totally disconnected (`TotallyDisconnectedSpace`), proved by showing
   `StoneSpace B` is a closed subset of the compact Hausdorff totally disconnected product
   space `B → Bool`.
3. **Stone's representation theorem (`stone_representation`)**: every `BooleanAlgebra B` is
   order-isomorphic (`OrderIso`) to `TopologicalSpace.Clopens (StoneSpace B)`, the Boolean
   algebra of clopen subsets of its Stone space.
-/

public section

namespace StoneBoolean

open Set TopologicalSpace
open Classical

/-- The Stone space of a Boolean algebra `B`, realized as the set of Boolean homomorphisms
`U : B → Bool` (characterizing ultrafilters via `U a = true ↔ a ∈ U`). -/
abbrev StoneSpace (B : Type*) [BooleanAlgebra B] : Type _ :=
  { U : B → Bool //
    U ⊤ = true ∧ U ⊥ = false ∧
      (∀ a b : B, U (a ⊓ b) = (U a && U b)) ∧
      (∀ a : B, U aᶜ = !(U a)) }

namespace StoneSpace

variable {B : Type*} [BooleanAlgebra B]

/-- The defining predicate of `StoneSpace B` inside `B → Bool` is closed. -/
theorem isClosed_stoneSet :
    IsClosed { U : B → Bool |
      U ⊤ = true ∧ U ⊥ = false ∧
        (∀ a b : B, U (a ⊓ b) = (U a && U b)) ∧
        (∀ a : B, U aᶜ = !(U a)) } := by
  have htop : IsClosed { U : B → Bool | U ⊤ = true } :=
    isClosed_eq (continuous_apply ⊤) continuous_const
  have hbot : IsClosed { U : B → Bool | U ⊥ = false } :=
    isClosed_eq (continuous_apply ⊥) continuous_const
  have hinf : IsClosed (⋂ a : B, ⋂ b : B, { U : B → Bool | U (a ⊓ b) = (U a && U b) }) := by
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    have h1 : Continuous (fun p : Bool × Bool => p.1 && p.2) := continuous_of_discreteTopology
    have h2 : Continuous (fun U : B → Bool => (U a, U b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (h1.comp h2)
  have hcompl : IsClosed (⋂ a : B, { U : B → Bool | U aᶜ = !(U a) }) := by
    refine isClosed_iInter fun a => ?_
    exact isClosed_eq (continuous_apply aᶜ)
      (continuous_of_discreteTopology.comp (continuous_apply a))
  have heq : { U : B → Bool |
      U ⊤ = true ∧ U ⊥ = false ∧
        (∀ a b : B, U (a ⊓ b) = (U a && U b)) ∧
        (∀ a : B, U aᶜ = !(U a)) } =
      { U | U ⊤ = true } ∩ { U | U ⊥ = false } ∩
        (⋂ a : B, ⋂ b : B, { U | U (a ⊓ b) = (U a && U b) }) ∩
        (⋂ a : B, { U | U aᶜ = !(U a) }) := by
    ext U
    simp [and_assoc]
  rw [heq]
  exact ((htop.inter hbot).inter hinf).inter hcompl

instance : CompactSpace (StoneSpace B) :=
  isCompact_iff_compactSpace.mp isClosed_stoneSet.isCompact

theorem map_top (U : StoneSpace B) : U.1 ⊤ = true := U.2.1
theorem map_bot (U : StoneSpace B) : U.1 ⊥ = false := U.2.2.1
theorem map_inf (U : StoneSpace B) (a b : B) : U.1 (a ⊓ b) = (U.1 a && U.1 b) := U.2.2.2.1 a b
theorem map_compl (U : StoneSpace B) (a : B) : U.1 aᶜ = !(U.1 a) := U.2.2.2.2 a

theorem map_sup (U : StoneSpace B) (a b : B) : U.1 (a ⊔ b) = (U.1 a || U.1 b) := by
  have h : a ⊔ b = (aᶜ ⊓ bᶜ)ᶜ := by rw [compl_inf, compl_compl, compl_compl]
  rw [h, map_compl, map_inf, map_compl, map_compl]
  cases U.1 a <;> cases U.1 b <;> rfl

theorem map_mono (U : StoneSpace B) {a b : B} (hab : a ≤ b) : U.1 a = true → U.1 b = true := by
  intro ha
  have h : a ⊓ b = a := inf_eq_left.mpr hab
  have := U.map_inf a b
  rw [h, ha] at this
  cases hb : U.1 b
  · rw [hb] at this; simp at this
  · rfl

end StoneSpace

/-- The basic clopen set `{ U : StoneSpace B | U.1 a = true }` associated with `a : B`. -/
@[expose] def stoneClopen {B : Type*} [BooleanAlgebra B] (a : B) : Clopens (StoneSpace B) where
  carrier := { U : StoneSpace B | U.1 a = true }
  isClopen' := by
    have hcont : Continuous (fun U : StoneSpace B => U.1 a) :=
      (continuous_apply a).comp continuous_subtypeVal
    exact (isClopen_discrete {true}).preimage hcont

@[simp]
theorem mem_stoneClopen {B : Type*} [BooleanAlgebra B] (a : B) (U : StoneSpace B) :
    U ∈ stoneClopen a ↔ U.1 a = true := Iff.rfl

theorem stoneClopen_top {B : Type*} [BooleanAlgebra B] :
    stoneClopen (⊤ : B) = ⊤ := by
  ext U; simp [StoneSpace.map_top]

theorem stoneClopen_bot {B : Type*} [BooleanAlgebra B] :
    stoneClopen (⊥ : B) = ⊥ := by
  ext U; simp [StoneSpace.map_bot]

theorem stoneClopen_inf {B : Type*} [BooleanAlgebra B] (a b : B) :
    stoneClopen (a ⊓ b) = stoneClopen a ⊓ stoneClopen b := by
  ext U; simp [StoneSpace.map_inf]

theorem stoneClopen_sup {B : Type*} [BooleanAlgebra B] (a b : B) :
    stoneClopen (a ⊔ b) = stoneClopen a ⊔ stoneClopen b := by
  ext U; simp [StoneSpace.map_sup]

theorem stoneClopen_compl {B : Type*} [BooleanAlgebra B] (a : B) :
    stoneClopen aᶜ = (stoneClopen a)ᶜ := by
  ext U; simp [StoneSpace.map_compl]

/-- Existence of a separating ultrafilter: if `¬ (a ≤ b)`, then there exists
`U : StoneSpace B` with `U.1 a = true` and `U.1 b = false`. -/
theorem exists_stoneSpace_sep {B : Type*} [BooleanAlgebra B] {a b : B} (h : ¬ a ≤ b) :
    ∃ U : StoneSpace B, U.1 a = true ∧ U.1 b = false := by
  let F : Order.PFilter B := Order.PFilter.principal a
  let I : Order.Ideal B := Order.Ideal.principal b
  have hdisj : Disjoint (F : Set B) (I : Set B) := by
    rw [Set.disjoint_left]
    intro x hxF hxI
    exact h ((Order.PFilter.mem_principal.mp hxF).trans (Order.Ideal.mem_principal.mp hxI))
  obtain ⟨P, hP_prime, hIP, hPF⟩ :=
    DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  have ha_not : a ∉ P := fun haP =>
    (Set.disjoint_left.mp hPF) (Order.PFilter.mem_principal.mpr le_rfl) haP
  have hb_mem : b ∈ P := hIP (Order.Ideal.mem_principal.mpr le_rfl)
  have htop_not : (⊤ : B) ∉ P := fun htop =>
    ha_not (P.lower le_top htop)
  let Ufun : B → Bool := fun x => decide (x ∉ P)
  have hU_inf : ∀ x y : B, Ufun (x ⊓ y) = (Ufun x && Ufun y) := by
    intro x y
    dsimp [Ufun]
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · have : x ⊓ y ∈ P := P.lower inf_le_left hx
      simp [hx, hy, this]
    · have : x ⊓ y ∈ P := P.lower inf_le_left hx
      simp [hx, hy, this]
    · have : x ⊓ y ∈ P := P.lower inf_le_right hy
      simp [hx, hy, this]
    · have : x ⊓ y ∉ P := fun hxy => (hP_prime.mem_or_mem hxy).elim hx hy
      simp [hx, hy, this]
  have hU_compl : ∀ x : B, Ufun xᶜ = !(Ufun x) := by
    intro x
    dsimp [Ufun]
    by_cases hx : x ∈ P
    · have hxc : xᶜ ∉ P := fun hxc =>
        htop_not ((sup_compl_eq_top (x := x)) ▸ P.sup_mem hx hxc)
      simp [hx, hxc]
    · have hxc : xᶜ ∈ P := by
        have hbot : x ⊓ xᶜ ∈ P := by rw [inf_compl_eq_bot]; exact P.bot_mem
        exact (hP_prime.mem_or_mem hbot).elim (fun h => absurd h hx) id
      simp [hx, hxc]
  refine ⟨⟨Ufun, by simp [Ufun, htop_not], by simp [Ufun, P.bot_mem], hU_inf, hU_compl⟩, ?_, ?_⟩
  · simp [Ufun, ha_not]
  · simp [Ufun, hb_mem]

/-- Order-embedding property: `a ≤ b ↔ stoneClopen a ≤ stoneClopen b`. -/
theorem stoneClopen_le_iff {B : Type*} [BooleanAlgebra B] (a b : B) :
    stoneClopen a ≤ stoneClopen b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hnot
    obtain ⟨U, ha, hb⟩ := exists_stoneSpace_sep hnot
    have := h ha
    rw [this] at hb
    exact Bool.noConfusion hb
  · intro hab U hU
    exact U.map_mono hab hU

/-- Surjectivity of `stoneClopen`: every clopen subset of `StoneSpace B` is of the form
`stoneClopen a` for some `a : B`. -/
theorem stoneClopen_surjective {B : Type*} [BooleanAlgebra B] :
    Function.Surjective (stoneClopen (B := B)) := by
  intro K
  have hopen_sub : IsOpen (K : Set (StoneSpace B)) := K.isClopen.isOpen
  rw [isOpen_induced_iff] at hopen_sub
  obtain ⟨V, hV_open, hV_eq⟩ := hopen_sub
  have hcov : ∀ U ∈ K, ∃ a : B, U ∈ (stoneClopen a : Set (StoneSpace B)) ∧
      (stoneClopen a : Set (StoneSpace B)) ⊆ K := by
    intro U hUK
    have hUV : U.1 ∈ V := by change U ∈ Subtype.val ⁻¹' V; rw [hV_eq]; exact hUK
    obtain ⟨I, t, hIt, htV⟩ := isOpen_pi_iff.mp hV_open U.1 hUV
    let a : B := I.inf fun b => if true ∈ t b then (if false ∈ t b then ⊤ else b) else
      (if false ∈ t b then bᶜ else ⊥)
    have ha_mem : ∀ W : StoneSpace B, W ∈ (stoneClopen a : Set (StoneSpace B)) ↔
        ∀ b ∈ I, W.1 b ∈ t b := by
      intro W
      simp only [SetLike.mem_coe, mem_stoneClopen, a]
      have hinf_iff : ∀ (S : Finset B) (f : B → B),
          W.1 (S.inf f) = true ↔ ∀ b ∈ S, W.1 (f b) = true := by
        intro S f
        induction S using Finset.induction with
        | empty => simp [StoneSpace.map_top]
        | @insert b S _ ih => simp [StoneSpace.map_inf, ih]
      rw [hinf_iff]
      refine forall₂_congr fun b _ => ?_
      cases hbW : W.1 b <;> cases htT : decide (true ∈ t b) <;> cases htF : decide (false ∈ t b) <;>
        simp_all [StoneSpace.map_top, StoneSpace.map_bot, StoneSpace.map_compl]
    refine ⟨a, (ha_mem U).mpr fun b hb => (hIt b hb).2, fun W hW => ?_⟩
    rw [← hV_eq]
    exact htV (fun b hb => (ha_mem W).mp hW b hb)
  choose a_of ha_mem ha_sub using hcov
  have hK_compact : IsCompact (K : Set (StoneSpace B)) := K.isClopen.isClosed.isCompact
  have hcover : (K : Set (StoneSpace B)) ⊆ ⋃ U : K, (stoneClopen (a_of U.1 U.2) : Set (StoneSpace B)) :=
    fun U hU => Set.mem_iUnion.mpr ⟨⟨U, hU⟩, ha_mem U hU⟩
  obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover
    (fun U : K => (stoneClopen (a_of U.1 U.2) : Set (StoneSpace B)))
    (fun U => (stoneClopen _).isClopen.isOpen) hcover
  refine ⟨s.sup (fun U => a_of U.1 U.2), ?_⟩
  ext U
  have hsup_mem : ∀ (t : Finset K),
      U ∈ (stoneClopen (t.sup fun U => a_of U.1 U.2) : Set (StoneSpace B)) ↔
        ∃ x ∈ t, U ∈ (stoneClopen (a_of x.1 x.2) : Set (StoneSpace B)) := by
    intro t
    induction t using Finset.induction with
    | empty => simp [stoneClopen_bot]
    | @insert x t _ ih =>
      simp only [Finset.sup_insert, stoneClopen_sup, Clopens.coe_sup, Set.mem_union,
        Finset.mem_insert, exists_eq_or_imp, ih]
  change U ∈ (stoneClopen (s.sup fun U => a_of U.1 U.2) : Set (StoneSpace B)) ↔
    U ∈ (K : Set (StoneSpace B))
  rw [hsup_mem s]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ha_sub x.1 x.2 hx
  · intro hU
    have := hs hU
    simpa using this

/-- **Stone's Representation Theorem for Boolean Algebras**:
every Boolean algebra `B` is order-isomorphic (`OrderIso`) to the Boolean algebra
`Clopens (StoneSpace B)` of clopen subsets of its compact Hausdorff totally disconnected
Stone space `StoneSpace B`. -/
noncomputable def stone_representation (B : Type*) [BooleanAlgebra B] :
    B ≃o Clopens (StoneSpace B) where
  toFun := stoneClopen
  invFun K := Classical.choose (stoneClopen_surjective K)
  left_inv a := by
    have h := Classical.choose_spec (stoneClopen_surjective (stoneClopen a))
    exact le_antisymm ((stoneClopen_le_iff _ _).mp h.le) ((stoneClopen_le_iff _ _).mp h.ge)
  right_inv K := Classical.choose_spec (stoneClopen_surjective K)
  map_rel_iff' {a b} := stoneClopen_le_iff a b

end StoneBoolean

end
