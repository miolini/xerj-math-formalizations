/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Erdős-Rado Theorem

This file formalizes the Erdős-Rado partition theorem (1956) for pairs: for any infinite
cardinal `κ`, `(2^κ)^+ → (κ^+)^2_κ`. That is, every `κ`-coloring of the unordered pairs of a
set of cardinality strictly greater than `2^κ` (equivalently, at least `(2^κ)^+`) admits a
monochromatic subset of cardinality strictly greater than `κ` (at least `κ^+`).

The proof constructs the canonical Erdős-Rado branching tree of height `θ = (κ^+).ord`:
nodes at level `α < θ` are indexed by `α`-sequences of colors `g : Set.Iio α → C`, each
choosing at most one witness in `V` consistent with all proper prefixes of `g`. The union `T`
of all chosen witnesses has cardinality at most `2^κ < #V`, so some `z ∈ V \ T` exists.
Following `z` down the tree produces an injective `θ`-sequence in `V` whose induced `κ`-coloring
by `z` has a monochromatic fiber of cardinality `κ^+` by the infinite pigeonhole principle.

Main definitions and theorems:

- `IsMonochromatic c H γ`: Every pair of distinct elements of `H : Set V` has color `γ`.
- `erdos_rado`: If `ℵ₀ ≤ κ`, `#C ≤ κ`, and `2 ^ κ < #V`, then any `c : Sym2 V → C` admits
  `H : Set V` and `γ : C` with `κ < #H` and `IsMonochromatic c H γ`.
- `erdos_rado_succ`: Equivalent `(2^κ)^+ → (κ^+)^2_κ` formulation with `Order.succ`.
- `erdos_rado_symm`: Formulation for a symmetric binary coloring `f : V → V → C`.
-/

public section

namespace ErdosRado

open Cardinal Classical

universe u

/-- A subset `H : Set V` is monochromatic of color `γ` under `c : Sym2 V → C` if all pairs
of distinct elements in `H` receive color `γ`. -/
def IsMonochromatic {V C : Type*} (c : Sym2 V → C) (H : Set V) (γ : C) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c s(x, y) = γ

section TreeConstruction

variable {V C : Type u} (c : Sym2 V → C)

/-- A branch of length `α` in the Erdős-Rado tree is a function `Set.Iio α → C`. -/
private abbrev Branch (C : Type u) (α : Ordinal.{u}) := Set.Iio α → C

/-- Restriction of a branch of length `α` to a smaller ordinal `β < α`. -/
private def restrictBranch {α β : Ordinal.{u}} (hβα : β < α) (g : Branch C α) : Branch C β :=
  fun ⟨δ, hδ⟩ => g ⟨δ, hδ.trans hβα⟩

/-- Transfinite recursive construction of the Erdős-Rado tree: `treeNode c α g` picks
an element of `V` (if one exists) that is distinct from all ancestors `treeNode c β (g|_{<β})`
and has the prescribed color `g β` with each ancestor. -/
private noncomputable def treeNode : (α : Ordinal.{u}) → Branch C α → Option V :=
  WellFounded.fix Ordinal.lt_wf fun α rec g =>
    let candidates : Set V :=
      { v : V | ∀ (β : Ordinal.{u}) (hβ : β < α) (x : V),
        rec β hβ (restrictBranch hβ g) = some x → v ≠ x ∧ c s(x, v) = g ⟨β, hβ⟩ }
    if h : candidates.Nonempty then some h.choose else none

private lemma treeNode_spec {α : Ordinal.{u}} {g : Branch C α} {x : V}
    (hx : treeNode c α g = some x) :
    ∀ (β : Ordinal.{u}) (hβ : β < α) (y : V),
      treeNode c β (restrictBranch hβ g) = some y → x ≠ y ∧ c s(y, x) = g ⟨β, hβ⟩ := by
  dsimp only [treeNode] at hx
  rw [WellFounded.fix_eq] at hx
  dsimp only at hx
  split_ifs at hx with hne
  obtain rfl : hne.choose = x := Option.some.inj hx
  exact hne.choose_spec

private lemma treeNode_eq_some_of_nonempty {α : Ordinal.{u}} {g : Branch C α}
    (hne : { v : V | ∀ (β : Ordinal.{u}) (hβ : β < α) (y : V),
      treeNode c β (restrictBranch hβ g) = some y → v ≠ y ∧ c s(y, v) = g ⟨β, hβ⟩ }.Nonempty) :
    ∃ x : V, treeNode c α g = some x := by
  dsimp only [treeNode]
  rw [WellFounded.fix_eq]
  dsimp only
  split_ifs with h_non
  · exact ⟨_, rfl⟩
  · exact absurd hne h_non

/-- The set of all elements of `V` appearing at levels `< θ` in the Erdős-Rado tree. -/
private def treeRange (θ : Ordinal.{u}) : Set V :=
  { x : V | ∃ (α : Set.Iio θ) (g : Branch C α.1), treeNode c α.1 g = some x }

private lemma mk_treeRange_le {κ : Cardinal.{u}} (hκ : aleph0 ≤ κ) (hC : #C ≤ κ) :
    #(treeRange c (Order.succ κ).ord) ≤ 2 ^ κ := by
  let θ := (Order.succ κ).ord
  let idx := Σ (α : Set.Iio θ), Branch C α.1
  let f : treeRange c θ → idx := fun y =>
    ⟨Classical.choose y.2, Classical.choose (Classical.choose_spec y.2)⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ heq
    have hs₁ : treeNode c (Classical.choose h₁).1 (Classical.choose (Classical.choose_spec h₁)) = some x₁ :=
      Classical.choose_spec (Classical.choose_spec h₁)
    have hs₂ : treeNode c (Classical.choose h₂).1 (Classical.choose (Classical.choose_spec h₂)) = some x₂ :=
      Classical.choose_spec (Classical.choose_spec h₂)
    have hfn : ∀ (p q : idx), p = q → treeNode c p.1.1 p.2 = treeNode c q.1.1 q.2 := by
      intro p q h; rw [h]
    exact Subtype.ext (Option.some.inj (hs₁.symm.trans ((hfn _ _ heq).trans hs₂)))
  have h_lift_le : Cardinal.lift.{u + 1, u} #(treeRange c θ) ≤ #idx := by
    have hinj : Function.Injective (fun y : ULift.{u + 1, u} (treeRange c θ) => f y.down) :=
      fun y₁ y₂ heq => congrArg ULift.up (hf_inj heq)
    simpa [Cardinal.mk_uLift] using Cardinal.mk_le_of_injective hinj
  have h_branch_le : ∀ α : Set.Iio θ, #(Branch C α.1) ≤ Cardinal.lift.{u + 1, u} (2 ^ κ) := by
    intro ⟨α, hα⟩
    have hα_lt : α.card < Order.succ κ := Cardinal.lt_ord.mp hα
    have hα_le : α.card ≤ κ := Order.lt_succ_iff.mp hα_lt
    have hpi : #(Branch C α) = Cardinal.lift.{u + 1, u} (#C ^ α.card) := by
      unfold Branch
      rw [Cardinal.mk_pi, Cardinal.prod_const, Ordinal.cardinalMk_Iio, Cardinal.lift_power]
      simp only [Cardinal.lift_lift]
    rw [hpi]
    refine Cardinal.lift_le.mpr ?_
    have h1 : #C ^ α.card ≤ κ ^ κ := by
      refine le_trans (Cardinal.power_le_power_right hC) ?_
      by_cases hκ0 : κ = 0
      · exfalso; rw [hκ0] at hκ; exact absurd hκ (by simp)
      · exact Cardinal.power_le_power_left hκ0 hα_le
    rwa [Cardinal.power_self_eq hκ] at h1
  have h_idx_le : #idx ≤ Cardinal.lift.{u + 1, u} (2 ^ κ) := by
    unfold idx
    rw [Cardinal.mk_sigma]
    have hsum : (Cardinal.sum fun α : Set.Iio θ => #(Branch C α.1)) ≤
        Cardinal.sum (fun _ : Set.Iio θ => Cardinal.lift.{u + 1, u} (2 ^ κ)) :=
      Cardinal.sum_le_sum _ _ h_branch_le
    rw [Cardinal.sum_const, Ordinal.cardinalMk_Iio, Cardinal.card_ord] at hsum
    simp only [Cardinal.lift_lift] at hsum
    have hsucc_le : Order.succ κ ≤ 2 ^ κ := Order.succ_le_of_lt (Cardinal.cantor κ)
    have h2k_inf : aleph0 ≤ (2 : Cardinal.{u}) ^ κ := hκ.trans (le_of_lt (Cardinal.cantor κ))
    have hmul : Cardinal.lift.{u + 1, u} (Order.succ κ) * Cardinal.lift.{u + 1, u} (2 ^ κ) ≤
        Cardinal.lift.{u + 1, u} (2 ^ κ) := by
      rw [← Cardinal.lift_mul]
      refine Cardinal.lift_le.mpr ?_
      calc Order.succ κ * (2 : Cardinal.{u}) ^ κ
          ≤ 2 ^ κ * 2 ^ κ := by gcongr
        _ = 2 ^ κ := by rw [Cardinal.mul_eq_max h2k_inf h2k_inf, max_self]
    exact hsum.trans hmul
  exact Cardinal.lift_le.mp (h_lift_le.trans h_idx_le)

end TreeConstruction

/-- **Erdős-Rado Theorem** (`(2^κ)^+ → (κ^+)^2_κ`): For any infinite cardinal `κ`,
if `#C ≤ κ` and `2^κ < #V`, then any coloring `c : Sym2 V → C` admits a monochromatic
subset `H : Set V` of cardinality `> κ`. -/
theorem erdos_rado {V C : Type u} {κ : Cardinal.{u}} (hκ : aleph0 ≤ κ)
    (hV : (2 : Cardinal.{u}) ^ κ < #V) (hC : #C ≤ κ) (c : Sym2 V → C) :
    ∃ (H : Set V) (γ : C), κ < #H ∧ IsMonochromatic c H γ := by
  let θ := (Order.succ κ).ord
  have hT_lt : #(treeRange c θ) < #V := lt_of_le_of_lt (mk_treeRange_le c hκ hC) hV
  have hz_ex : ∃ z : V, z ∉ treeRange c θ := by
    by_contra h_all
    push Not at h_all
    have h_univ : treeRange c θ = Set.univ := Set.eq_univ_iff_forall.mpr h_all
    have h_eq : #(treeRange c θ) = #V := by rw [h_univ, Cardinal.mk_univ]
    exact hT_lt.ne h_eq
  rcases hz_ex with ⟨z, hz⟩
  have : Nonempty C := by
    by_contra hC_empty
    rw [not_nonempty_iff] at hC_empty
    have hV_empty : IsEmpty V := ⟨fun v => hC_empty.false (c s(v, v))⟩
    have hV0 : #V = 0 := Cardinal.mk_eq_zero V
    rw [hV0] at hV
    exact not_lt_of_ge bot_le hV
  let branchColor : Ordinal.{u} → C :=
    WellFounded.fix Ordinal.lt_wf fun α rec =>
      let g : Branch C α := fun ⟨β, hβ⟩ => rec β hβ
      if h : ∃ x : V, treeNode c α g = some x then c s(h.choose, z)
      else Classical.arbitrary C
  let branchAt (α : Ordinal.{u}) : Branch C α := fun ⟨β, _⟩ => branchColor β
  have h_branch : ∀ α : Ordinal.{u}, α < θ →
      ∃ x : V, treeNode c α (branchAt α) = some x ∧ c s(x, z) = branchColor α := by
    intro α
    induction α using Ordinal.lt_wf.induction with
    | ind α ih =>
      intro hα
      have hne : { v : V | ∀ (β : Ordinal.{u}) (hβ : β < α) (y : V),
          treeNode c β (restrictBranch hβ (branchAt α)) = some y →
          v ≠ y ∧ c s(y, v) = branchAt α ⟨β, hβ⟩ }.Nonempty := by
        refine ⟨z, fun β hβ y hy => ?_⟩
        have h_restr : restrictBranch hβ (branchAt α) = branchAt β := rfl
        rw [h_restr] at hy
        obtain ⟨y', hy', hcol⟩ := ih β hβ (hβ.trans hα)
        have hy_eq : y' = y := Option.some.inj (hy'.symm.trans hy)
        subst hy_eq
        refine ⟨?_, hcol⟩
        intro hzy
        apply hz
        rw [hzy]
        exact ⟨⟨β, hβ.trans hα⟩, branchAt β, hy'⟩
      obtain ⟨x, hx⟩ := treeNode_eq_some_of_nonempty c hne
      refine ⟨x, hx, ?_⟩
      have hfix : branchColor α =
          let g : Branch C α := fun ⟨β, hβ⟩ => branchColor β
          if h : ∃ x : V, treeNode c α g = some x then c s(h.choose, z)
          else Classical.arbitrary C :=
        WellFounded.fix_eq Ordinal.lt_wf _ α
      rw [hfix]
      dsimp only
      have hex : ∃ x' : V, treeNode c α (branchAt α) = some x' := ⟨x, hx⟩
      split_ifs with h_non
      · have hx_eq : h_non.choose = x := Option.some.inj (h_non.choose_spec.symm.trans hx)
        rw [hx_eq]
      · exact absurd hex h_non
  let xSeq : Set.Iio θ → V := fun α => (h_branch α.1 α.2).choose
  have hxSeq_spec : ∀ α : Set.Iio θ,
      treeNode c α.1 (branchAt α.1) = some (xSeq α) ∧ c s(xSeq α, z) = branchColor α.1 :=
    fun α => (h_branch α.1 α.2).choose_spec
  have hxSeq_rel : ∀ α β : Set.Iio θ, β.1 < α.1 →
      xSeq α ≠ xSeq β ∧ c s(xSeq β, xSeq α) = branchColor β.1 := by
    intro α β hβα
    have hsp := treeNode_spec c (hxSeq_spec α).1 β.1 hβα (xSeq β)
    have h_restr : restrictBranch hβα (branchAt α.1) = branchAt β.1 := rfl
    rw [h_restr] at hsp
    exact hsp (hxSeq_spec β).1
  have hxSeq_inj : Function.Injective xSeq := by
    intro α β heq
    rcases lt_trichotomy α.1 β.1 with hlt | heq' | hgt
    · exact absurd heq.symm (hxSeq_rel β α hlt).1
    · exact Subtype.ext heq'
    · exact absurd heq (hxSeq_rel α β hgt).1
  -- Infinite pigeonhole principle on `fun α : Set.Iio θ => branchColor α.1`
  have hpigeon : ∃ γ : C, Cardinal.lift.{u + 1, u} κ < #{ α : Set.Iio θ | branchColor α.1 = γ } := by
    by_contra hno
    push Not at hno
    have h_sum_le : #(Set.Iio θ) ≤ Cardinal.lift.{u + 1, u} κ := by
      let fib : Set.Iio θ → Σ γ : C, { α : Set.Iio θ // branchColor α.1 = γ } :=
        fun α => ⟨branchColor α.1, α, rfl⟩
      have hfib_inj : Function.Injective fib := by
        intro α₁ α₂ heq
        exact congrArg (fun p : (Σ γ : C, { α : Set.Iio θ // branchColor α.1 = γ }) => p.2.1) heq
      have h1 := Cardinal.mk_le_of_injective hfib_inj
      rw [Cardinal.mk_sigma] at h1
      have h2 : (Cardinal.sum fun γ : C => #{ α : Set.Iio θ // branchColor α.1 = γ }) ≤
          Cardinal.sum fun _ : C => Cardinal.lift.{u + 1, u} κ :=
        Cardinal.sum_le_sum _ _ fun γ => hno γ
      rw [Cardinal.sum_const] at h2
      simp only [Cardinal.lift_lift] at h2
      have h3 : Cardinal.lift.{u + 1, u} #C * Cardinal.lift.{u + 1, u} κ ≤
          Cardinal.lift.{u + 1, u} κ := by
        rw [← Cardinal.lift_mul]
        refine Cardinal.lift_le.mpr ?_
        calc #C * κ ≤ κ * κ := by gcongr
          _ = κ := by rw [Cardinal.mul_eq_max hκ hκ, max_self]
      exact h1.trans (h2.trans h3)
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord] at h_sum_le
    have hlt := Cardinal.lift_le.mp h_sum_le
    exact (Order.lt_succ κ).not_ge hlt
  rcases hpigeon with ⟨γ, hγ⟩
  let F : Set (Set.Iio θ) := { α : Set.Iio θ | branchColor α.1 = γ }
  let H : Set V := xSeq '' F
  refine ⟨H, γ, ?_, ?_⟩
  · have hm := Cardinal.mk_image_eq_lift xSeq F hxSeq_inj
    have hγ' := Cardinal.lift_lt.{u + 1, u}.mpr hγ
    rw [Cardinal.lift_lift, ← hm] at hγ'
    exact Cardinal.lift_lt.mp hγ'
  · rintro u ⟨α, hαF, rfl⟩ v ⟨β, hβF, rfl⟩ huv
    have hne : α.1 ≠ β.1 := fun h => huv (congrArg xSeq (Subtype.ext h))
    rcases lt_or_gt_of_ne hne with hαβ | hβα
    · have hcol := (hxSeq_rel β α hαβ).2
      exact hcol.trans hαF
    · have hcol := (hxSeq_rel α β hβα).2
      rw [Sym2.eq_swap]
      exact hcol.trans hβF

/-- Equivalent `(2^κ)^+ → (κ^+)^2_κ` formulation using `Order.succ`. -/
theorem erdos_rado_succ {V C : Type u} {κ : Cardinal.{u}} (hκ : aleph0 ≤ κ)
    (hV : Order.succ ((2 : Cardinal.{u}) ^ κ) ≤ #V) (hC : #C ≤ κ) (c : Sym2 V → C) :
    ∃ (H : Set V) (γ : C), Order.succ κ ≤ #H ∧ IsMonochromatic c H γ := by
  have hV' : (2 : Cardinal.{u}) ^ κ < #V := Order.succ_le_iff.mp hV
  obtain ⟨H, γ, hH, hmono⟩ := erdos_rado hκ hV' hC c
  exact ⟨H, γ, Order.succ_le_of_lt hH, hmono⟩

/-- Symmetric binary function formulation of the Erdős-Rado theorem: for any symmetric
coloring `f : V → V → C` with `#C ≤ κ`, `ℵ₀ ≤ κ`, and `2^κ < #V`, there exists `H : Set V`
with `κ < #H` and `γ : C` such that `f x y = γ` for all distinct `x, y ∈ H`. -/
theorem erdos_rado_symm {V C : Type u} {κ : Cardinal.{u}} (hκ : aleph0 ≤ κ)
    (hV : (2 : Cardinal.{u}) ^ κ < #V) (hC : #C ≤ κ) (f : V → V → C)
    (hf : ∀ x y, f x y = f y x) :
    ∃ (H : Set V) (γ : C), κ < #H ∧ ∀ x ∈ H, ∀ y ∈ H, x ≠ y → f x y = γ := by
  let c : Sym2 V → C := Sym2.lift ⟨f, hf⟩
  obtain ⟨H, γ, hH, hmono⟩ := erdos_rado hκ hV hC c
  exact ⟨H, γ, hH, fun x hx y hy hxy => hmono x hx y hy hxy⟩

end ErdosRado
