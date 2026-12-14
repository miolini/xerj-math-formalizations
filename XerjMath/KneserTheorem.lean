/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Additive.ETransform
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# Kneser's Theorem

This file formalizes Kneser's addition theorem in additive combinatorics:
for any finite nonempty subsets `A, B` of an abelian group `G`, let
`H = {g ∈ G | g +ᵥ (A + B) = A + B}` be the stabilizer of the sumset `A + B`.
Then:
- Strong form: `#(A + B) ≥ #(A + H) + #(B + H) - #H`
- Weak form: `#(A + B) ≥ #A + #B - #H`

## Main Declarations
- `KneserTheorem.stabilizerSubgroup`: the stabilizer subgroup `H(S) = {g ∈ G | g +ᵥ S = S}`.
- `KneserTheorem.stabilizerFinset`: the finite set of elements of `H(S)` when `S` is nonempty.
- `KneserTheorem.kneser_strong`: `#(A + B) ≥ #(A + H) + #(B + H) - #H`.
- `KneserTheorem.kneser_weak`: `#(A + B) ≥ #A + #B - #H`.
-/

public section

namespace KneserTheorem

open Finset
open scoped Pointwise

section Stabilizer

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The stabilizer subgroup of a finite subset `S : Finset G`. -/
@[expose] def stabilizerSubgroup (S : Finset G) : AddSubgroup G where
  carrier := {g : G | g +ᵥ S = S}
  zero_mem' := zero_vadd G S
  add_mem' {a b} ha hb := by
    change (a + b) +ᵥ S = S
    rw [add_vadd, hb, ha]
  neg_mem' {a} ha := by
    change (-a) +ᵥ S = S
    calc
      (-a) +ᵥ S = (-a) +ᵥ (a +ᵥ S) := by rw [ha]
      _ = (-a + a) +ᵥ S := (add_vadd (-a) a S).symm
      _ = S := by simp

theorem mem_stabilizerSubgroup {S : Finset G} {g : G} :
    g ∈ stabilizerSubgroup S ↔ g +ᵥ S = S := Iff.rfl

/-- For a finite set `S`, the stabilizer subgroup `stabilizerSubgroup S` as a `Finset G`. -/
@[expose] noncomputable def stabilizerFinset (S : Finset G) : Finset G :=
  ((S - S) ∪ {0}).filter (fun g => g +ᵥ S = S)

theorem mem_stabilizerFinset {S : Finset G} (hS : S.Nonempty) {g : G} :
    g ∈ stabilizerFinset S ↔ g ∈ stabilizerSubgroup S := by
  simp only [stabilizerFinset, mem_filter, mem_union, mem_sub, mem_singleton, mem_stabilizerSubgroup]
  constructor
  · rintro ⟨_, hg⟩
    exact hg
  · intro hg
    refine ⟨Or.inl ?_, hg⟩
    obtain ⟨s₀, hs₀⟩ := hS
    refine ⟨g + s₀, ?_, s₀, hs₀, add_sub_cancel_right g s₀⟩
    rw [← hg]
    exact vadd_mem_vadd_finset hs₀

theorem stabilizerFinset_nonempty (S : Finset G) : (stabilizerFinset S).Nonempty :=
  ⟨0, by simp [stabilizerFinset]⟩

theorem zero_mem_stabilizerFinset (S : Finset G) : (0 : G) ∈ stabilizerFinset S := by
  simp [stabilizerFinset]

theorem stabilizerFinset_add_eq {S : Finset G} (hS : S.Nonempty) :
    S + stabilizerFinset S = S := by
  ext x
  simp only [mem_add, mem_stabilizerFinset hS, mem_stabilizerSubgroup]
  constructor
  · rintro ⟨s, hs, g, hg, rfl⟩
    rw [← hg, add_comm]
    exact vadd_mem_vadd_finset hs
  · intro hx
    exact ⟨x, hx, 0, zero_vadd G S, add_zero x⟩

theorem subset_add_stabilizerFinset (A S : Finset G) :
    A ⊆ A + stabilizerFinset S := by
  intro a ha
  exact mem_add.mpr ⟨a, ha, 0, zero_mem_stabilizerFinset S, add_zero a⟩

theorem card_le_card_add_stabilizerFinset (A S : Finset G) :
    #A ≤ #(A + stabilizerFinset S) :=
  card_le_card (subset_add_stabilizerFinset A S)

theorem stabilizerFinset_vadd {S : Finset G} (hS : S.Nonempty) (e : G) :
    stabilizerFinset (e +ᵥ S) = stabilizerFinset S := by
  ext g
  rw [mem_stabilizerFinset (hS.vadd_finset), mem_stabilizerFinset hS,
    mem_stabilizerSubgroup, mem_stabilizerSubgroup]
  rw [vadd_comm g e S]
  constructor
  · intro h
    have := congrArg ((-e) +ᵥ ·) h
    simpa [← add_vadd] using this
  · intro h
    rw [h]

theorem stabilizerFinset_add_comm_left {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    A + stabilizerFinset (A + B) + B = A + B := by
  rw [add_right_comm, stabilizerFinset_add_eq (hA.add hB)]

theorem stabilizerFinset_add_stabilizer (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    stabilizerFinset (A + stabilizerFinset (A + B) + (B + stabilizerFinset (A + B))) =
      stabilizerFinset (A + B) := by
  have h_eq : A + stabilizerFinset (A + B) + (B + stabilizerFinset (A + B)) = A + B := by
    rw [add_assoc, add_left_comm (stabilizerFinset (A + B)) B,
      ← add_assoc A B, ← add_assoc (A + B), stabilizerFinset_add_eq (hA.add hB),
      stabilizerFinset_add_eq (hA.add hB)]
  rw [h_eq]

end Stabilizer

section QuotientScaling

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

open Classical in
/-- If `K = stabilizerSubgroup S`, then `#(A + stabilizerFinset S) = #(q(A)) * #(stabilizerFinset S)`. -/
theorem card_add_stabilizer_eq_card_image_mul {S : Finset G} (hS : S.Nonempty)
    (A : Finset G) :
    #(A + stabilizerFinset S) =
      #(A.image (QuotientAddGroup.mk' (stabilizerSubgroup S))) * #(stabilizerFinset S) := by
  let K := stabilizerSubgroup S
  let H := stabilizerFinset S
  let q := QuotientAddGroup.mk' K
  have h_img : (A + H).image q = A.image q := by
    ext y
    simp only [mem_image, mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, g, hg, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      change g ∈ stabilizerFinset S at hg
      rw [mem_stabilizerFinset hS] at hg
      rw [map_add, show q g = 0 from (QuotientAddGroup.eq_zero_iff g).mpr hg, add_zero]
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ⟨a, ha, 0, zero_mem_stabilizerFinset S, add_zero a⟩, rfl⟩
  have h_fiber : ∀ y ∈ (A + H).image q,
      ((A + H).filter (fun x => q x = y)).card = #H := by
    intro y hy
    rw [h_img, mem_image] at hy
    rcases hy with ⟨a, ha, rfl⟩
    have h_eq : (A + H).filter (fun x => q x = q a) = a +ᵥ H := by
      ext x
      simp only [mem_filter, mem_add, mem_vadd_finset, vadd_eq_add]
      constructor
      · rintro ⟨_, hqa⟩
        refine ⟨x - a, ?_, add_sub_cancel a x⟩
        change x - a ∈ stabilizerFinset S
        rw [mem_stabilizerFinset hS, ← QuotientAddGroup.eq_zero_iff]
        change q (x - a) = 0
        rw [map_sub, hqa, sub_self]
      · rintro ⟨g, hg, rfl⟩
        refine ⟨⟨a, ha, g, hg, rfl⟩, ?_⟩
        change g ∈ stabilizerFinset S at hg
        rw [mem_stabilizerFinset hS] at hg
        rw [map_add, show q g = 0 from (QuotientAddGroup.eq_zero_iff g).mpr hg, add_zero]
    rw [h_eq, card_vadd_finset]
  have h_sum := sum_card_fiberwise_eq_card_filter (A + H) ((A + H).image q) q
  rw [Finset.filter_true_of_mem (fun x hx => mem_image_of_mem q hx)] at h_sum
  rw [← h_sum, Finset.sum_congr rfl h_fiber, sum_const, h_img, smul_eq_mul]

end QuotientScaling

section KneserProof

open Classical

/-- Well-founded relation `(#(A + B), #A)` for induction in Kneser's theorem. -/
private def kneserRel {G : Type*} [AddCommGroup G] [DecidableEq G]
    (x y : Finset G × Finset G) : Prop :=
  #(x.1 + x.2) + #x.1 < #(y.1 + y.2) + #y.1

private lemma wellFounded_kneserRel {G : Type*} [AddCommGroup G] [DecidableEq G] :
    WellFounded (kneserRel (G := G)) :=
  InvImage.wf (fun p : Finset G × Finset G => #(p.1 + p.2) + #p.1) wellFounded_lt

private lemma stabilizerSubgroup_quotient_eq_bot {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (_hS : S.Nonempty) :
    stabilizerSubgroup (S.image (QuotientAddGroup.mk' (stabilizerSubgroup S))) = ⊥ := by
  let K := stabilizerSubgroup S
  let q := QuotientAddGroup.mk' K
  rw [eq_bot_iff]
  rintro y hy
  rw [mem_stabilizerSubgroup] at hy
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K y
  change q g ∈ (⊥ : AddSubgroup (G ⧸ K))
  rw [AddSubgroup.mem_bot, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  change g +ᵥ S = S
  ext x
  constructor
  · intro hx
    rw [mem_vadd_finset] at hx
    rcases hx with ⟨s, hs, rfl⟩
    have hq : q (g + s) ∈ (q g) +ᵥ S.image q := by
      rw [map_add]
      exact vadd_mem_vadd_finset (mem_image_of_mem q hs)
    rw [hy, mem_image] at hq
    rcases hq with ⟨s', hs', hss'⟩
    have hdiff : g + s - s' ∈ K := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change q (g + s - s') = 0
      rw [map_sub, hss', sub_self]
    change (g + s - s') +ᵥ S = S at hdiff
    have hx' : g + s ∈ (g + s - s') +ᵥ S := by
      rw [mem_vadd_finset]
      exact ⟨s', hs', by simp [vadd_eq_add]⟩
    rwa [hdiff] at hx'
  · intro hx
    rw [mem_vadd_finset]
    have hq : q x ∈ S.image q := mem_image_of_mem q hx
    rw [← hy, mem_vadd_finset] at hq
    rcases hq with ⟨y', hy', hy'x⟩
    rw [mem_image] at hy'
    rcases hy' with ⟨s, hs, rfl⟩
    have hdiff : x - (g + s) ∈ K := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change q (x - (g + s)) = 0
      rw [map_sub, map_add, ← hy'x, vadd_eq_add]
      simp [q, K]
    change (x - (g + s)) +ᵥ S = S at hdiff
    have h_mem : (-g) + x ∈ (x - (g + s)) +ᵥ S := by
      rw [mem_vadd_finset]
      exact ⟨s, hs, by simp [vadd_eq_add]; abel⟩
    rw [hdiff] at h_mem
    exact ⟨(-g) + x, h_mem, by simp [vadd_eq_add]⟩

private lemma exists_translate_proper_inter {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (_hA : A.Nonempty) (_hB : B.Nonempty) (hA_card : 2 ≤ #A)
    (hK : stabilizerSubgroup (A + B) = ⊥) :
    ∃ e : G, (A ∩ (e +ᵥ B)).Nonempty ∧ #(A ∩ (e +ᵥ B)) < #A := by
  by_contra h_none
  push Not at h_none
  have h_sub : ∀ a ∈ A, ∀ b ∈ B, A ⊆ (a - b) +ᵥ B := by
    intro a ha b hb
    have h_ne : (A ∩ ((a - b) +ᵥ B)).Nonempty := by
      refine ⟨a, mem_inter.mpr ⟨ha, mem_vadd_finset.mpr ⟨b, hb, by simp [vadd_eq_add]⟩⟩⟩
    have h_ge := h_none (a - b) h_ne
    exact eq_of_subset_of_card_le inter_subset_left h_ge ▸ inter_subset_right
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := one_lt_card.mp (lt_of_lt_of_le (by omega) hA_card)
  have h_stab : a₂ - a₁ ∈ stabilizerSubgroup (A + B) := by
    rw [mem_stabilizerSubgroup]
    refine eq_of_subset_of_card_le ?_ (card_vadd_finset (a₂ - a₁) (A + B)).ge
    rintro x hx
    rw [mem_vadd_finset] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [mem_add] at hy ⊢
    rcases hy with ⟨a, ha, b, hb, rfl⟩
    have h_mem := h_sub a₁ ha₁ b hb ha₂
    rw [mem_vadd_finset] at h_mem
    rcases h_mem with ⟨b', hb', hb'eq⟩
    refine ⟨a, ha, b', hb', ?_⟩
    simp only [vadd_eq_add] at hb'eq ⊢
    rw [← hb'eq]
    abel
  rw [hK, AddSubgroup.mem_bot] at h_stab
  exact hne (sub_eq_zero.mp h_stab).symm

/-- If `C` is `H`-periodic, `S` is a nonempty proper subset of a coset `c +ᵥ H` disjoint from `C`,
then `stabilizerSubgroup (C ∪ S) = stabilizerSubgroup S` and `stabilizerSubgroup S < stabilizerSubgroup C`. -/
private lemma stabilizer_union_coset_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {C S : Finset G} (hC : C.Nonempty) (hS : S.Nonempty) (c : G)
    (hS_sub : S ⊆ c +ᵥ stabilizerFinset C) (hS_ssub : ¬ (c +ᵥ stabilizerFinset C ⊆ S))
    (h_disj : Disjoint C (c +ᵥ stabilizerFinset C)) :
    stabilizerSubgroup (C ∪ S) = stabilizerSubgroup S ∧
      stabilizerSubgroup S < stabilizerSubgroup C := by
  let H := stabilizerFinset C
  let HC := stabilizerSubgroup C
  have h_sub_HC : stabilizerSubgroup S ≤ HC := by
    intro g hg
    rw [mem_stabilizerSubgroup] at hg
    obtain ⟨s, hs⟩ := hS
    have hgs : g + s ∈ S := by rw [← hg]; exact vadd_mem_vadd_finset hs
    have h1 := hS_sub hs
    have h2 := hS_sub hgs
    rw [mem_vadd_finset] at h1 h2
    rcases h1 with ⟨h₁, hh₁, rfl⟩
    rcases h2 with ⟨h₂, hh₂, h_eq⟩
    rw [mem_stabilizerFinset hC] at hh₁ hh₂
    have hg_eq : g = h₂ - h₁ := by
      simp only [vadd_eq_add] at h_eq
      calc
        g = g + (c + h₁) - (c + h₁) := by abel
        _ = (c + h₂) - (c + h₁) := by rw [← h_eq]
        _ = h₂ - h₁ := by abel
    rw [hg_eq]
    exact HC.sub_mem hh₂ hh₁
  have h_lt_HC : stabilizerSubgroup S < HC := by
    refine lt_of_le_of_ne h_sub_HC ?_
    intro h_eq
    apply hS_ssub
    intro x hx
    rw [mem_vadd_finset] at hx
    rcases hx with ⟨h, hh, rfl⟩
    obtain ⟨s, hs⟩ := hS
    have hs_mem := hS_sub hs
    rw [mem_vadd_finset] at hs_mem
    rcases hs_mem with ⟨h₀, hh₀, hs_eq⟩
    rw [mem_stabilizerFinset hC] at hh hh₀
    have hdiff : h - h₀ ∈ HC := HC.sub_mem hh hh₀
    rw [← h_eq, mem_stabilizerSubgroup] at hdiff
    have h_mem : (h - h₀) +ᵥ s ∈ S := by rw [← hdiff]; exact vadd_mem_vadd_finset hs
    simpa [← hs_eq, vadd_eq_add, add_assoc, add_comm c h] using h_mem
  have h_eq_S : stabilizerSubgroup (C ∪ S) = stabilizerSubgroup S := by
    apply le_antisymm
    · intro g hg
      rw [mem_stabilizerSubgroup] at hg ⊢
      have hg_HC : g ∈ HC := by
        by_contra hg_not
        have h_coset_disj : Disjoint (g +ᵥ (c +ᵥ H)) (c +ᵥ H) := by
          rw [disjoint_left]
          intro x hx1 hx2
          rw [mem_vadd_finset] at hx1 hx2
          rcases hx1 with ⟨y, hy, rfl⟩
          rcases hx2 with ⟨h₂, hh₂, h_eq⟩
          rw [mem_vadd_finset] at hy
          rcases hy with ⟨h₁, hh₁, rfl⟩
          rw [mem_stabilizerFinset hC] at hh₁ hh₂
          apply hg_not
          have : g = h₂ - h₁ := by
            simp only [vadd_eq_add] at h_eq
            calc
              g = (g + (c + h₁)) - c - h₁ := by abel
              _ = (c + h₂) - c - h₁ := by rw [h_eq]
              _ = h₂ - h₁ := by abel
          rw [this]
          exact HC.sub_mem hh₂ hh₁
        have h_gS_sub : g +ᵥ S ⊆ C := by
          intro x hx
          have hx_union : x ∈ C ∪ S := by
            rw [← hg, vadd_finset_union]
            exact mem_union_right _ hx
          rcases mem_union.mp hx_union with hxC | hxS
          · exact hxC
          · exfalso
            have hx1 : x ∈ g +ᵥ (c +ᵥ H) := vadd_finset_subset_vadd_finset hS_sub hx
            have hx2 : x ∈ c +ᵥ H := hS_sub hxS
            exact Finset.disjoint_left.mp h_coset_disj hx1 hx2
        obtain ⟨s, hs⟩ := hS
        have hgsC : g + s ∈ C := h_gS_sub (mem_vadd_finset.mpr ⟨s, hs, rfl⟩)
        have h_coset_C : g +ᵥ (c +ᵥ H) ⊆ C := by
          intro x hx
          rw [mem_vadd_finset] at hx
          rcases hx with ⟨y, hy, rfl⟩
          rw [mem_vadd_finset] at hy
          rcases hy with ⟨h, hh, rfl⟩
          have hs_mem := hS_sub hs
          rw [mem_vadd_finset] at hs_mem
          rcases hs_mem with ⟨h₀, hh₀, hs_eq⟩
          rw [mem_stabilizerFinset hC] at hh hh₀
          have hdiff : h - h₀ ∈ HC := HC.sub_mem hh hh₀
          rw [mem_stabilizerSubgroup] at hdiff
          have h_mem : (h - h₀) + (g + s) ∈ C := by
            rw [← hdiff]
            exact vadd_mem_vadd_finset hgsC
          simpa [← hs_eq, vadd_eq_add, add_assoc, add_left_comm, add_comm] using h_mem
        have h_neg_C : c +ᵥ H ⊆ (-g) +ᵥ C := by
          intro x hx
          rw [mem_vadd_finset]
          exact ⟨g + x, h_coset_C (mem_vadd_finset.mpr ⟨x, hx, rfl⟩), by simp [vadd_eq_add]⟩
        have h_neg_sub : (-g) +ᵥ C ⊆ C ∪ S := by
          intro x hx
          rw [mem_vadd_finset] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have hy' : y ∈ g +ᵥ (C ∪ S) := by rw [hg]; exact mem_union_left S hy
          rw [mem_vadd_finset] at hy'
          rcases hy' with ⟨z, hz, rfl⟩
          simpa [vadd_eq_add] using hz
        exfalso
        apply hS_ssub
        intro x hx
        rcases mem_union.mp (h_neg_sub (h_neg_C hx)) with hxC | hxS
        · exact absurd hx (Finset.disjoint_left.mp h_disj hxC)
        · exact hxS
      have hg_C : g +ᵥ C = C := hg_HC
      ext x
      constructor
      · intro hx
        have hx_union : x ∈ C ∪ S := by
          rw [← hg, vadd_finset_union]
          exact mem_union_right _ hx
        rcases mem_union.mp hx_union with hxC | hxS
        · exfalso
          have hx1 : x ∈ g +ᵥ (c +ᵥ H) := vadd_finset_subset_vadd_finset hS_sub hx
          have h_eq_coset : g +ᵥ (c +ᵥ H) = c +ᵥ H := by
            rw [vadd_comm g c H]
            have hgH : g ∈ HC := hg_HC
            congr 1
            ext y
            simp only [mem_vadd_finset, vadd_eq_add]
            constructor
            · rintro ⟨h, hh, rfl⟩
              rw [mem_stabilizerFinset hC] at hh ⊢
              exact HC.add_mem hgH hh
            · intro hy
              rw [mem_stabilizerFinset hC] at hy
              refine ⟨y - g, ?_, add_sub_cancel g y⟩
              rw [mem_stabilizerFinset hC]
              exact HC.sub_mem hy hgH
          rw [h_eq_coset] at hx1
          exact Finset.disjoint_left.mp h_disj hxC hx1
        · exact hxS
      · intro hx
        have hx_union : x ∈ g +ᵥ (C ∪ S) := by rw [hg]; exact mem_union_right C hx
        rw [vadd_finset_union, hg_C] at hx_union
        rcases mem_union.mp hx_union with hxC | hxgS
        · exfalso
          exact Finset.disjoint_left.mp h_disj hxC (hS_sub hx)
        · exact hxgS
    · intro g hg
      have hg_HC : g ∈ HC := h_sub_HC hg
      rw [mem_stabilizerSubgroup] at hg hg_HC ⊢
      rw [vadd_finset_union, hg_HC, hg]
  exact ⟨h_eq_S, h_lt_HC⟩

private lemma coset_inter_add_stabilizer {G : Type*} [AddCommGroup G] [DecidableEq G]
    {C S : Finset G} (hC : C.Nonempty) (hS : S.Nonempty)
    (h_sub : stabilizerSubgroup S ≤ stabilizerSubgroup C) (U : Finset G) (y : G) :
    (U + stabilizerFinset S) ∩ (y +ᵥ stabilizerFinset C) =
      (U ∩ (y +ᵥ stabilizerFinset C)) + stabilizerFinset S := by
  let H := stabilizerFinset C
  let H' := stabilizerFinset S
  ext z
  simp only [mem_inter, mem_add, mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨⟨u, hu, h', hh', h_eq₁⟩, h, hh, h_eq₂⟩
    refine ⟨u, ⟨hu, h - h', ?_, ?_⟩, h', hh', h_eq₁⟩
    · rw [mem_stabilizerFinset hC] at hh ⊢
      rw [mem_stabilizerFinset hS] at hh'
      exact (stabilizerSubgroup C).sub_mem hh (h_sub hh')
    · calc
        y + (h - h') = (y + h) - h' := by abel
        _ = (u + h') - h' := by rw [h_eq₂, ← h_eq₁]
        _ = u := by abel
  · rintro ⟨u, ⟨hu, h, hh, h_eq₁⟩, h', hh', h_eq₂⟩
    refine ⟨⟨u, hu, h', hh', h_eq₂⟩, h + h', ?_, ?_⟩
    · rw [mem_stabilizerFinset hC] at hh ⊢
      rw [mem_stabilizerFinset hS] at hh'
      exact (stabilizerSubgroup C).add_mem hh (h_sub hh')
    · rw [← h_eq₂, ← h_eq₁]; abel

private lemma coset_card_diff_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    {C S : Finset G} (hC : C.Nonempty) (hS : S.Nonempty)
    (h_sub : stabilizerSubgroup S ≤ stabilizerSubgroup C) (U : Finset G)
    {y : G} (hy : y ∈ U) :
    #(stabilizerFinset C) - #((U ∩ (y +ᵥ stabilizerFinset C)) + stabilizerFinset S) ≤
      #(U + stabilizerFinset C) - #(U + stabilizerFinset S) := by
  let H := stabilizerFinset C
  let H' := stabilizerFinset S
  have hH'_sub_H : H' ⊆ H := fun g hg => by
    rw [mem_stabilizerFinset hS] at hg
    rw [mem_stabilizerFinset hC]
    exact h_sub hg
  have hU_sub : U + H' ⊆ U + H := add_subset_add_left hH'_sub_H
  rw [← Finset.inter_eq_left.mpr hU_sub, ← Finset.card_sdiff]
  have h_coset_sub : (U ∩ (y +ᵥ H)) + H' ⊆ y +ᵥ H := by
    intro z hz
    rw [← coset_inter_add_stabilizer hC hS h_sub U y] at hz
    exact (mem_inter.mp hz).2
  have h_sdiff_sub : (y +ᵥ H) \ ((U ∩ (y +ᵥ H)) + H') ⊆ (U + H) \ (U + H') := by
    intro z hz
    rw [mem_sdiff] at hz ⊢
    refine ⟨?_, ?_⟩
    · rcases mem_vadd_finset.mp hz.1 with ⟨h, hh, rfl⟩
      exact mem_add.mpr ⟨y, hy, h, hh, rfl⟩
    · intro hzU
      apply hz.2
      rw [← coset_inter_add_stabilizer hC hS h_sub U y]
      exact mem_inter.mpr ⟨hzU, hz.1⟩
  have h_card := Finset.card_le_card h_sdiff_sub
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_coset_sub, card_vadd_finset] at h_card
  exact h_card

private lemma coset_card_diff_two {G : Type*} [AddCommGroup G] [DecidableEq G]
    {C S : Finset G} (hC : C.Nonempty) (hS : S.Nonempty)
    (h_sub : stabilizerSubgroup S ≤ stabilizerSubgroup C) (U : Finset G)
    {y₁ y₂ : G} (hy₁ : y₁ ∈ U) (hy₂ : y₂ ∈ U) (h_disj_coset : y₁ - y₂ ∉ stabilizerSubgroup C) :
    (#(stabilizerFinset C) - #((U ∩ (y₁ +ᵥ stabilizerFinset C)) + stabilizerFinset S)) +
      (#(stabilizerFinset C) - #((U ∩ (y₂ +ᵥ stabilizerFinset C)) + stabilizerFinset S)) ≤
      #(U + stabilizerFinset C) - #(U + stabilizerFinset S) := by
  let H := stabilizerFinset C
  let H' := stabilizerFinset S
  have hH'_sub_H : H' ⊆ H := fun g hg => by
    rw [mem_stabilizerFinset hS] at hg
    rw [mem_stabilizerFinset hC]
    exact h_sub hg
  have hU_sub : U + H' ⊆ U + H := add_subset_add_left hH'_sub_H
  rw [← Finset.inter_eq_left.mpr hU_sub, ← Finset.card_sdiff]
  have h_sub₁ : (U ∩ (y₁ +ᵥ H)) + H' ⊆ y₁ +ᵥ H := fun z hz => by
    rw [← coset_inter_add_stabilizer hC hS h_sub U y₁] at hz
    exact (mem_inter.mp hz).2
  have h_sub₂ : (U ∩ (y₂ +ᵥ H)) + H' ⊆ y₂ +ᵥ H := fun z hz => by
    rw [← coset_inter_add_stabilizer hC hS h_sub U y₂] at hz
    exact (mem_inter.mp hz).2
  have h_sdiff₁ : (y₁ +ᵥ H) \ ((U ∩ (y₁ +ᵥ H)) + H') ⊆ (U + H) \ (U + H') := fun z hz => by
    rw [mem_sdiff] at hz ⊢
    refine ⟨?_, fun hzU => hz.2 ?_⟩
    · rcases mem_vadd_finset.mp hz.1 with ⟨h, hh, rfl⟩
      exact mem_add.mpr ⟨y₁, hy₁, h, hh, rfl⟩
    · rw [← coset_inter_add_stabilizer hC hS h_sub U y₁]
      exact mem_inter.mpr ⟨hzU, hz.1⟩
  have h_sdiff₂ : (y₂ +ᵥ H) \ ((U ∩ (y₂ +ᵥ H)) + H') ⊆ (U + H) \ (U + H') := fun z hz => by
    rw [mem_sdiff] at hz ⊢
    refine ⟨?_, fun hzU => hz.2 ?_⟩
    · rcases mem_vadd_finset.mp hz.1 with ⟨h, hh, rfl⟩
      exact mem_add.mpr ⟨y₂, hy₂, h, hh, rfl⟩
    · rw [← coset_inter_add_stabilizer hC hS h_sub U y₂]
      exact mem_inter.mpr ⟨hzU, hz.1⟩
  have h_disj : Disjoint ((y₁ +ᵥ H) \ ((U ∩ (y₁ +ᵥ H)) + H'))
      ((y₂ +ᵥ H) \ ((U ∩ (y₂ +ᵥ H)) + H')) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [mem_sdiff, mem_vadd_finset] at hz₁ hz₂
    rcases hz₁.1 with ⟨h₁, hh₁, rfl⟩
    rcases hz₂.1 with ⟨h₂, hh₂, h_eq⟩
    rw [mem_stabilizerFinset hC] at hh₁ hh₂
    apply h_disj_coset
    have h_diff : y₁ - y₂ = h₂ - h₁ := by
      simp only [vadd_eq_add] at h_eq
      calc
        y₁ - y₂ = (y₁ + h₁) - h₁ - y₂ := by abel
        _ = (y₂ + h₂) - h₁ - y₂ := by rw [← h_eq]
        _ = h₂ - h₁ := by abel
    rw [h_diff]
    exact (stabilizerSubgroup C).sub_mem hh₂ hh₁
  have h_card := Finset.card_le_card (Finset.union_subset h_sdiff₁ h_sdiff₂)
  rw [Finset.card_union_of_disjoint h_disj, Finset.card_sdiff, Finset.card_sdiff,
    Finset.inter_eq_left.mpr h_sub₁, Finset.inter_eq_left.mpr h_sub₂,
    card_vadd_finset, card_vadd_finset] at h_card
  dsimp only [H, H'] at h_card ⊢
  exact h_card

private lemma kneser_coset_pair_bound {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (X₁ Y₁ X₂ Y₂ : Finset K) (hX₁ : X₁.Nonempty) (hY₁ : Y₁.Nonempty)
    (h_ih₁ : #(X₁ + stabilizerFinset (X₁ + Y₁)) + #(Y₁ + stabilizerFinset (X₁ + Y₁)) -
      #(stabilizerFinset (X₁ + Y₁)) ≤ #(X₁ + Y₁))
    (h_ih₂ : X₂.Nonempty → Y₂.Nonempty →
      #(X₂ + stabilizerFinset (X₂ + Y₂)) + #(Y₂ + stabilizerFinset (X₂ + Y₂)) -
        #(stabilizerFinset (X₂ + Y₂)) ≤ #(X₂ + Y₂))
    (hZ_ne_univ : (X₁ + Y₁) ∪ (X₂ + Y₂) ≠ Finset.univ)
    (hZ_stab : stabilizerSubgroup ((X₁ + Y₁) ∪ (X₂ + Y₂)) = ⊥) :
    #(X₁ ∪ Y₂) + #(X₂ ∪ Y₁) ≤ Fintype.card K + #((X₁ + Y₁) ∪ (X₂ + Y₂)) + 1 := by
  let Z := (X₁ + Y₁) ∪ (X₂ + Y₂)
  by_cases hX₂ : X₂.Nonempty
  · by_cases hY₂ : Y₂.Nonempty
    · let H₁ := stabilizerFinset (X₁ + Y₁)
      let H₂ := stabilizerFinset (X₂ + Y₂)
      have h_le₁ : #X₁ + #Y₁ ≤ #(X₁ + Y₁) + #H₁ := by
        have h1 := card_le_card_add_stabilizerFinset X₁ (X₁ + Y₁)
        have h2 := card_le_card_add_stabilizerFinset Y₁ (X₁ + Y₁)
        dsimp only [H₁]
        omega
      have h_le₂ : #X₂ + #Y₂ ≤ #(X₂ + Y₂) + #H₂ := by
        have h1 := card_le_card_add_stabilizerFinset X₂ (X₂ + Y₂)
        have h2 := card_le_card_add_stabilizerFinset Y₂ (X₂ + Y₂)
        have h_ih₂' := h_ih₂ hX₂ hY₂
        dsimp only [H₂]
        omega
      have h_exists_out : ∃ g : K, g ∉ Z := by
        by_contra h_all
        push Not at h_all
        apply hZ_ne_univ
        ext g
        simp only [Finset.mem_univ, iff_true]
        exact h_all g
      rcases h_exists_out with ⟨g, hgZ⟩
      let I := (X₁ + Y₁) ∩ (X₂ + Y₂)
      have h_disj₁ : Disjoint I (g +ᵥ H₁) := by
        rw [Finset.disjoint_left]
        intro z hzI hzg
        rw [mem_inter] at hzI
        rw [mem_vadd_finset] at hzg
        rcases hzg with ⟨h, hh, rfl⟩
        rw [mem_stabilizerFinset (hX₁.add hY₁), mem_stabilizerSubgroup] at hh
        have hg_mem : g ∈ X₁ + Y₁ := by
          have : (-h) +ᵥ (X₁ + Y₁) = X₁ + Y₁ := (stabilizerSubgroup (X₁ + Y₁)).neg_mem
            (mem_stabilizerSubgroup.mpr hh)
          rw [← this, mem_vadd_finset]
          exact ⟨g + h, hzI.1, by simp [vadd_eq_add]⟩
        exact hgZ (mem_union_left _ hg_mem)
      have h_disj₂ : Disjoint I (g +ᵥ H₂) := by
        rw [Finset.disjoint_left]
        intro z hzI hzg
        rw [mem_inter] at hzI
        rw [mem_vadd_finset] at hzg
        rcases hzg with ⟨h, hh, rfl⟩
        rw [mem_stabilizerFinset (hX₂.add hY₂), mem_stabilizerSubgroup] at hh
        have hg_mem : g ∈ X₂ + Y₂ := by
          have : (-h) +ᵥ (X₂ + Y₂) = X₂ + Y₂ := (stabilizerSubgroup (X₂ + Y₂)).neg_mem
            (mem_stabilizerSubgroup.mpr hh)
          rw [← this, mem_vadd_finset]
          exact ⟨g + h, hzI.2, by simp [vadd_eq_add]⟩
        exact hgZ (mem_union_right _ hg_mem)
      have h_inter_H : (g +ᵥ H₁) ∩ (g +ᵥ H₂) = {g} := by
        ext x
        simp only [mem_inter, mem_vadd_finset, vadd_eq_add, mem_singleton]
        constructor
        · rintro ⟨⟨h₁, hh₁, rfl⟩, ⟨h₂, hh₂, h_eq⟩⟩
          have hh_eq : h₂ = h₁ := add_left_cancel h_eq
          have hh_bot : h₁ ∈ stabilizerSubgroup Z := by
            rw [mem_stabilizerFinset (hX₁.add hY₁)] at hh₁
            rw [mem_stabilizerFinset (hX₂.add hY₂)] at hh₂
            rw [mem_stabilizerSubgroup] at hh₁ hh₂ ⊢
            rw [vadd_finset_union, hh₁, ← hh_eq, hh₂]
          rw [hZ_stab, AddSubgroup.mem_bot] at hh_bot
          simp [hh_bot]
        · rintro rfl
          exact ⟨⟨0, zero_mem_stabilizerFinset _, add_zero x⟩,
            ⟨0, zero_mem_stabilizerFinset _, add_zero x⟩⟩
      have h_union_H : #((g +ᵥ H₁) ∪ (g +ᵥ H₂)) = #H₁ + #H₂ - 1 := by
        have h_cu := Finset.card_union_add_card_inter (g +ᵥ H₁) (g +ᵥ H₂)
        rw [h_inter_H, card_singleton, card_vadd_finset, card_vadd_finset] at h_cu
        omega
      have h_disj_all : Disjoint I ((g +ᵥ H₁) ∪ (g +ᵥ H₂)) :=
        Finset.disjoint_union_right.mpr ⟨h_disj₁, h_disj₂⟩
      have h_le_univ : #I + (#H₁ + #H₂ - 1) ≤ Fintype.card K := by
        rw [← h_union_H, ← Finset.card_union_of_disjoint h_disj_all]
        exact Finset.card_le_univ _
      have h_pos₁ : 1 ≤ #H₁ := Finset.card_pos.mpr (stabilizerFinset_nonempty _)
      have h_pos₂ : 1 ≤ #H₂ := Finset.card_pos.mpr (stabilizerFinset_nonempty _)
      have h_cu_Z := Finset.card_union_add_card_inter (X₁ + Y₁) (X₂ + Y₂)
      have h_u₁ : #(X₁ ∪ Y₂) ≤ #X₁ + #Y₂ := Finset.card_union_le _ _
      have h_u₂ : #(X₂ ∪ Y₁) ≤ #X₂ + #Y₁ := Finset.card_union_le _ _
      dsimp only [I, Z, H₁, H₂] at h_le₁ h_le₂ h_le_univ h_pos₁ h_pos₂
      omega
    · have h_empty : X₂ + Y₂ = ∅ := by
        rw [Finset.not_nonempty_iff_eq_empty] at hY₂
        simp [hY₂]
      have hZ_eq : Z = X₁ + Y₁ := by simp [Z, h_empty]
      have hH₁ : stabilizerFinset (X₁ + Y₁) = {0} := by
        ext g
        rw [mem_stabilizerFinset (hX₁.add hY₁), ← hZ_eq, hZ_stab, AddSubgroup.mem_bot, mem_singleton]
      rw [hH₁] at h_ih₁
      have h_add_zero : ∀ S : Finset K, S + ({0} : Finset K) = S := fun S => by
        ext x; simp [mem_add]
      simp only [h_add_zero, card_singleton] at h_ih₁
      have h_u₁ : #(X₁ ∪ Y₂) ≤ #X₁ := by
        rw [Finset.not_nonempty_iff_eq_empty] at hY₂
        simp [hY₂]
      have h_u₂ : #(X₂ ∪ Y₁) ≤ Fintype.card K := Finset.card_le_univ _
      have h_pos₁ : 1 ≤ #X₁ := Finset.card_pos.mpr hX₁
      change #(X₁ ∪ Y₂) + #(X₂ ∪ Y₁) ≤ Fintype.card K + #Z + 1
      rw [hZ_eq]
      omega
  · have h_empty : X₂ + Y₂ = ∅ := by
      rw [Finset.not_nonempty_iff_eq_empty] at hX₂
      simp [hX₂]
    have hZ_eq : Z = X₁ + Y₁ := by simp [Z, h_empty]
    have hH₁ : stabilizerFinset (X₁ + Y₁) = {0} := by
      ext g
      rw [mem_stabilizerFinset (hX₁.add hY₁), ← hZ_eq, hZ_stab, AddSubgroup.mem_bot, mem_singleton]
    rw [hH₁] at h_ih₁
    have h_add_zero : ∀ S : Finset K, S + ({0} : Finset K) = S := fun S => by
      ext x; simp [mem_add]
    simp only [h_add_zero, card_singleton] at h_ih₁
    have h_u₁ : #(X₁ ∪ Y₂) ≤ Fintype.card K := Finset.card_le_univ _
    have h_u₂ : #(X₂ ∪ Y₁) ≤ #Y₁ := by
      rw [Finset.not_nonempty_iff_eq_empty] at hX₂
      simp [hX₂]
    have h_pos₁ : 1 ≤ #Y₁ := Finset.card_pos.mpr hY₁
    change #(X₁ ∪ Y₂) + #(X₂ ∪ Y₁) ≤ Fintype.card K + #Z + 1
    rw [hZ_eq]
    omega

/-- **Kneser's Theorem (Strong Form)**:
For any finite nonempty subsets `A, B` of an abelian group `G`, let
`H = stabilizerFinset (A + B)` be the stabilizer of `A + B`. Then:
`#(A + B) ≥ #(A + H) + #(B + H) - #H`. -/
theorem kneser_strong :
    ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G),
      A.Nonempty → B.Nonempty →
      #(A + stabilizerFinset (A + B)) + #(B + stabilizerFinset (A + B)) -
        #(stabilizerFinset (A + B)) ≤ #(A + B) := by
  intro G _ _ A B hA hB
  suffices h_ind : ∀ (N : ℕ) {G : Type _} [AddCommGroup G] [DecidableEq G] (A B : Finset G),
      A.Nonempty → B.Nonempty → #(A + B) + #A ≤ N →
      #(A + stabilizerFinset (A + B)) + #(B + stabilizerFinset (A + B)) -
        #(stabilizerFinset (A + B)) ≤ #(A + B) from
    h_ind (#(A + B) + #A) A B hA hB le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ A B hA hB hN
    -- Base case: `#A = 1`
    obtain ⟨a, rfl⟩ | hA2 := hA.exists_eq_singleton_or_nontrivial
    · have hAB_eq : {a} + B = a +ᵥ B := by ext x; simp [mem_add, mem_vadd_finset, vadd_eq_add]
      rw [hAB_eq, stabilizerFinset_vadd hB a, card_vadd_finset]
      have h_sing : #({a} + stabilizerFinset B) = #(stabilizerFinset B) := by
        have : {a} + stabilizerFinset B = a +ᵥ stabilizerFinset B := by
          ext x; simp [mem_add, mem_vadd_finset, vadd_eq_add]
        rw [this, card_vadd_finset]
      -- Note: `{a} + H` has card `#H`, and `B + H = B`
      rw [show {a} + stabilizerFinset B = a +ᵥ stabilizerFinset B from by
        ext x; simp [mem_add, mem_vadd_finset, vadd_eq_add], card_vadd_finset,
        stabilizerFinset_add_eq hB, add_tsub_cancel_left]
    -- `2 ≤ #A`
    have hA_card : 2 ≤ #A := one_lt_card.mpr hA2
    -- Case 1: `stabilizerSubgroup (A + B) ≠ ⊥` -> quotient by `K = stabilizerSubgroup (A + B)`
    by_cases hK : stabilizerSubgroup (A + B) = ⊥
    · -- Case 2: `stabilizerSubgroup (A + B) = ⊥`
      have hH_card : #(stabilizerFinset (A + B)) = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨0, ?_⟩
        ext g
        rw [mem_stabilizerFinset (hA.add hB), hK, AddSubgroup.mem_bot, mem_singleton]
      rw [hH_card]
      have hAH : #(A + stabilizerFinset (A + B)) = #A := by
        have h_eq : stabilizerFinset (A + B) = {0} := by
          rw [Finset.card_eq_one] at hH_card
          rcases hH_card with ⟨x, hx⟩
          have h0 : (0 : G) ∈ stabilizerFinset (A + B) := zero_mem_stabilizerFinset (A + B)
          rw [hx, mem_singleton] at h0
          rw [hx, h0]
        rw [h_eq]
        simp
      have hBH : #(B + stabilizerFinset (A + B)) = #B := by
        have h_eq : stabilizerFinset (A + B) = {0} := by
          rw [Finset.card_eq_one] at hH_card
          rcases hH_card with ⟨x, hx⟩
          have h0 : (0 : G) ∈ stabilizerFinset (A + B) := zero_mem_stabilizerFinset (A + B)
          rw [hx, mem_singleton] at h0
          rw [hx, h0]
        rw [h_eq]
        simp
      rw [hAH, hBH]
      -- Translate `B` so `0 < #(A ∩ B) < #A`
      obtain ⟨e, h_ne, h_lt⟩ := exists_translate_proper_inter hA hB hA_card hK
      have hB_eq : #(e +ᵥ B) = #B := card_vadd_finset e B
      have hAB_eq : #(A + (e +ᵥ B)) = #(A + B) := by
        rw [add_comm A (e +ᵥ B), vadd_add_assoc, add_comm B A, card_vadd_finset]
      have hK_eq : stabilizerSubgroup (A + (e +ᵥ B)) = ⊥ := by
        rw [add_comm A (e +ᵥ B), vadd_add_assoc, add_comm B A]
        ext g
        rw [mem_stabilizerSubgroup, AddSubgroup.mem_bot]
        constructor
        · intro hg
          have : g ∈ stabilizerSubgroup (A + B) := by
            rw [mem_stabilizerSubgroup]
            have h1 := congrArg ((-e) +ᵥ ·) hg
            simpa [vadd_comm g e (A + B), ← add_vadd] using h1
          rwa [hK, AddSubgroup.mem_bot] at this
        · intro hg; subst hg; simp
      rw [← hB_eq, ← hAB_eq]
      let B' := e +ᵥ B
      have hB' : B'.Nonempty := hB.vadd_finset
      -- Now `0 < #(A ∩ B') < #A` and `stabilizerSubgroup (A + B') = ⊥`.
      -- Consider `C₀ = (A ∩ B') + (A ∪ B') ⊆ A + B'`.
      have hC0_sub : (A ∩ B') + (A ∪ B') ⊆ A + B' := by
        rintro x hx
        rw [mem_add] at hx ⊢
        rcases hx with ⟨u, hu, v, hv, rfl⟩
        rw [mem_inter] at hu
        rw [mem_union] at hv
        rcases hv with hv | hv
        · exact ⟨v, hv, u, hu.2, add_comm v u⟩
        · exact ⟨u, hu.1, v, hv, rfl⟩
      have h_ih0 : #((A ∩ B') + stabilizerFinset ((A ∩ B') + (A ∪ B'))) +
          #((A ∪ B') + stabilizerFinset ((A ∩ B') + (A ∪ B'))) -
          #(stabilizerFinset ((A ∩ B') + (A ∪ B'))) ≤ #((A ∩ B') + (A ∪ B')) := by
        refine ih (#((A ∩ B') + (A ∪ B')) + #(A ∩ B')) ?_ (A ∩ B') (A ∪ B') h_ne
          (hA.mono subset_union_left) le_rfl
        have h1 : #((A ∩ B') + (A ∪ B')) ≤ #(A + B') := card_le_card hC0_sub
        have h2 : #(A ∩ B') < #A := h_lt
        have h3 : #(A + B') = #(A + B) := hAB_eq
        omega
      -- Hence `C₀` is a convergent: `#C₀ + #H₀ ≥ #(A ∩ B') + #((A ∪ B') + H₀)`.
      -- Choose a convergent `C ⊆ A + B'` with minimal `#(stabilizerFinset C)`.
      have h_conv_exists : ∃ C : Finset G, C.Nonempty ∧ C ⊆ A + B' ∧
          #(A ∩ B') + #((A ∪ B') + stabilizerFinset C) ≤ #C + #(stabilizerFinset C) := by
        refine ⟨(A ∩ B') + (A ∪ B'), h_ne.add (hA.mono subset_union_left), hC0_sub, ?_⟩
        have h_le : #(A ∩ B') ≤ #((A ∩ B') + stabilizerFinset ((A ∩ B') + (A ∪ B'))) :=
          card_le_card_add_stabilizerFinset _ _
        have h_nonneg : #(stabilizerFinset ((A ∩ B') + (A ∪ B'))) ≤
            #((A ∩ B') + stabilizerFinset ((A ∩ B') + (A ∪ B'))) +
            #((A ∪ B') + stabilizerFinset ((A ∩ B') + (A ∪ B'))) := by
          have : 1 ≤ #((A ∩ B') + stabilizerFinset ((A ∩ B') + (A ∪ B'))) :=
            Finset.card_pos.mpr (h_ne.add (stabilizerFinset_nonempty _))
          have : #(stabilizerFinset ((A ∩ B') + (A ∪ B'))) ≤
              #((A ∪ B') + stabilizerFinset ((A ∩ B') + (A ∪ B'))) := by
            obtain ⟨x, hx⟩ := hA.mono subset_union_left
            calc
              #(stabilizerFinset _) = #(x +ᵥ stabilizerFinset _) := (card_vadd_finset _ _).symm
              _ ≤ #((A ∪ B') + stabilizerFinset _) := card_le_card (fun y hy => by
                rw [mem_vadd_finset] at hy
                rcases hy with ⟨g, hg, rfl⟩
                exact mem_add.mpr ⟨x, hx, g, hg, rfl⟩)
          omega
        omega
      -- Pick a convergent `C` minimizing `#(stabilizerFinset C)`:
      let convs := (A + B').powerset.filter (fun C =>
        C.Nonempty ∧ #(A ∩ B') + #((A ∪ B') + stabilizerFinset C) ≤ #C + #(stabilizerFinset C))
      have h_convs_ne : convs.Nonempty := by
        rcases h_conv_exists with ⟨C₀, hC₀_ne, hC₀_sub, hC₀_ineq⟩
        exact ⟨C₀, mem_filter.mpr ⟨mem_powerset.mpr hC₀_sub, hC₀_ne, hC₀_ineq⟩⟩
      obtain ⟨C, hC_mem, hC_min⟩ :=
        Finset.exists_min_image convs (fun C => #(stabilizerFinset C)) h_convs_ne
      rw [mem_filter, mem_powerset] at hC_mem
      rcases hC_mem with ⟨hC_sub, hC_ne, hC_ineq⟩
      let H := stabilizerFinset C
      let HC := stabilizerSubgroup C
      by_cases hH_one : #H = 1
      · have hH_eq_zero : H = {0} := by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hH_one
          have h0 : (0 : G) ∈ H := zero_mem_stabilizerFinset C
          rw [hx, mem_singleton] at h0
          rw [hx, ← h0]
        have hU_add_H : (A ∪ B') + H = A ∪ B' := by
          rw [hH_eq_zero]
          ext z; simp [mem_add]
        rw [show stabilizerFinset C = H from rfl, hU_add_H, hH_one] at hC_ineq
        have hC_le : #C ≤ #(A + B') := card_le_card hC_sub
        have h_iu := Finset.card_inter_add_card_union A B'
        have hB'_card : #B' = #B := card_vadd_finset e B
        rw [hAB_eq] at hC_le
        omega
      · exfalso
        have hH_pos : 1 ≤ #H := Finset.card_pos.mpr (stabilizerFinset_nonempty C)
        have hH_ge : 2 ≤ #H := by omega
        have hH_le_C : #H ≤ #C := by
          obtain ⟨c, hc⟩ := hC_ne
          rw [← card_vadd_finset c H]
          refine card_le_card fun z hz => ?_
          rw [mem_vadd_finset] at hz
          rcases hz with ⟨h, hh, rfl⟩
          rw [mem_stabilizerFinset ⟨c, hc⟩, mem_stabilizerSubgroup] at hh
          rw [← hh, mem_vadd_finset]
          exact ⟨c, hc, by simp [vadd_eq_add, add_comm]⟩
        have hC_le_AB' : #C ≤ #(A + B') := card_le_card hC_sub
        -- Helper to finish once we construct a smaller convergent `C'`
        have finish_with : ∀ C' : Finset G, C'.Nonempty → C' ⊆ A + B' →
            #(A ∩ B') + #((A ∪ B') + stabilizerFinset C') ≤ #C' + #(stabilizerFinset C') →
            #(stabilizerFinset C') < #H → False := by
          intro C' hC'_ne hC'_sub hC'_ineq hC'_lt
          have hC'_mem : C' ∈ convs :=
            mem_filter.mpr ⟨mem_powerset.mpr hC'_sub, hC'_ne, hC'_ineq⟩
          have h_min' := hC_min C' hC'_mem
          exact Nat.lt_irrefl #H (lt_of_le_of_lt h_min' hC'_lt)
        by_cases h_stab_IU : ∀ x ∈ A ∩ B', ∀ y ∈ A ∪ B', (x + y) +ᵥ H ⊆ A + B'
        · -- Subcase 2b: `(A ∩ B') + (A ∪ B')` is `H`-invariant inside `A + B'`
          have h_exists_bad : ∃ a ∈ A, ∃ b ∈ B', ¬ ((a + b) +ᵥ H ⊆ A + B') := by
            have h_ne_bot : ∃ g ∈ HC, g ≠ 0 := by
              by_contra h_all
              push Not at h_all
              have h_sub_one : #H ≤ 1 := by
                have hH_sub_zero : H ⊆ {0} := fun g hg => by
                  rw [mem_stabilizerFinset hC_ne] at hg
                  rw [mem_singleton]
                  exact h_all g hg
                exact (card_le_card hH_sub_zero).trans (by simp)
              omega
            rcases h_ne_bot with ⟨g, hgHC, hgn0⟩
            have hg_not : g ∉ stabilizerSubgroup (A + B') := by
              rw [hK_eq, AddSubgroup.mem_bot]; exact hgn0
            have h_not_sub : ¬ (g +ᵥ (A + B') ⊆ A + B') := by
              intro h_sub
              apply hg_not
              rw [mem_stabilizerSubgroup]
              exact Finset.eq_of_subset_of_card_le h_sub (by rw [card_vadd_finset])
            rw [Finset.not_subset] at h_not_sub
            rcases h_not_sub with ⟨w, hw_vadd, hw_not⟩
            rw [mem_vadd_finset] at hw_vadd
            rcases hw_vadd with ⟨z, hz, rfl⟩
            rw [mem_add] at hz
            rcases hz with ⟨a, ha, b, hb, rfl⟩
            refine ⟨a, ha, b, hb, fun h_sub => hw_not (h_sub ?_)⟩
            rw [mem_vadd_finset]
            exact ⟨g, (mem_stabilizerFinset hC_ne).mpr hgHC, by simp [vadd_eq_add, add_comm g]⟩
          rcases h_exists_bad with ⟨a, ha, b, hb, h_bad⟩
          by_cases h_same : a - b ∈ HC
          · -- Subcase 2b(i): `a` and `b` lie in the same `HC`-coset
            have h_coset_eq : b +ᵥ H = a +ᵥ H := by
              ext x
              simp only [mem_vadd_finset, vadd_eq_add]
              constructor
              · rintro ⟨h, hh, rfl⟩
                rw [mem_stabilizerFinset hC_ne] at hh
                exact ⟨h - (a - b), (mem_stabilizerFinset hC_ne).mpr (HC.sub_mem hh h_same), by abel⟩
              · rintro ⟨h, hh, rfl⟩
                rw [mem_stabilizerFinset hC_ne] at hh
                exact ⟨h + (a - b), (mem_stabilizerFinset hC_ne).mpr (HC.add_mem hh h_same), by abel⟩
            let A₁ := A ∩ (a +ᵥ H)
            let B₁ := B' ∩ (a +ᵥ H)
            have hA₁ : A₁.Nonempty := ⟨a, mem_inter.mpr ⟨ha, by
              rw [mem_vadd_finset]
              exact ⟨0, zero_mem_stabilizerFinset C, by simp⟩⟩⟩
            have hB₁ : B₁.Nonempty := ⟨b, mem_inter.mpr ⟨hb, by
              rw [← h_coset_eq, mem_vadd_finset]
              exact ⟨0, zero_mem_stabilizerFinset C, by simp⟩⟩⟩
            let S := A₁ + B₁
            have hS_ne : S.Nonempty := hA₁.add hB₁
            have hS_coset : S ⊆ (a + b) +ᵥ H := by
              intro z hz
              rcases mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
              have hu' := (mem_inter.mp hu).2
              have hv' := (mem_inter.mp hv).2
              rw [← h_coset_eq] at hv'
              rcases mem_vadd_finset.mp hu' with ⟨h₁, hh₁, rfl⟩
              rcases mem_vadd_finset.mp hv' with ⟨h₂, hh₂, rfl⟩
              rw [mem_stabilizerFinset hC_ne] at hh₁ hh₂
              rw [mem_vadd_finset]
              exact ⟨h₁ + h₂, (mem_stabilizerFinset hC_ne).mpr (HC.add_mem hh₁ hh₂),
                by simp only [vadd_eq_add]; abel⟩
            have hS_sub : S ⊆ A + B' :=
              add_subset_add inter_subset_left inter_subset_left
            have hS_ssub : ¬ ((a + b) +ᵥ H ⊆ S) := fun h => h_bad (h.trans hS_sub)
            have h_disj_C : Disjoint C ((a + b) +ᵥ H) := by
              rw [Finset.disjoint_left]
              intro c hc hcv
              rcases mem_vadd_finset.mp hcv with ⟨h, hh, h_eq⟩
              rw [mem_stabilizerFinset hC_ne] at hh
              apply h_bad
              intro z hz
              rcases mem_vadd_finset.mp hz with ⟨h', hh', h_eq'⟩
              rw [mem_stabilizerFinset hC_ne] at hh'
              have hzc : z - c ∈ HC := by
                have h_diff : z - c = h' - h := by
                  simp only [vadd_eq_add] at h_eq h_eq'
                  calc
                    z - c = (a + b + h') - c := by rw [← h_eq']
                    _ = (a + b + h') - (a + b + h) := by rw [← h_eq]
                    _ = h' - h := by abel
                rw [h_diff]
                exact HC.sub_mem hh' hh
              rw [mem_stabilizerSubgroup] at hzc
              have hzC : z ∈ C := by
                rw [← hzc, mem_vadd_finset]
                exact ⟨c, hc, by simp [vadd_eq_add]⟩
              exact hC_sub hzC
            obtain ⟨h_stab_eq, h_stab_lt⟩ :=
              stabilizer_union_coset_subset hC_ne hS_ne (a + b) hS_coset hS_ssub h_disj_C
            let H' := stabilizerFinset S
            have hH'_eq : stabilizerFinset (C ∪ S) = H' := by
              ext g
              rw [mem_stabilizerFinset (hC_ne.mono subset_union_left), h_stab_eq,
                mem_stabilizerFinset hS_ne]
            have hH'_lt : #H' < #H := by
              have h_sub_H : H' ⊆ H := fun g hg => by
                rw [mem_stabilizerFinset hS_ne] at hg
                rw [mem_stabilizerFinset hC_ne]
                exact h_stab_lt.le hg
              have h_not_sub : ¬ (H ⊆ H') := by
                intro h_sub
                apply h_stab_lt.ne
                exact le_antisymm h_stab_lt.le fun g hg => by
                  rw [← mem_stabilizerFinset hS_ne]
                  exact h_sub ((mem_stabilizerFinset hC_ne).mpr hg)
              rw [Finset.not_subset] at h_not_sub
              rcases h_not_sub with ⟨g, hgH, hgH'⟩
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨h_sub_H, fun h_eq => hgH' (h_eq ▸ hgH)⟩)
            have hS_lt_H : #S < #H := by
              rw [← card_vadd_finset (a + b) H]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hS_coset, fun h_eq => hS_ssub (h_eq ▸ subset_rfl)⟩)
            have h_ih_S := ih (#S + #A₁) (by
              have hA₁_le : #A₁ ≤ #A := card_le_card inter_subset_left
              have h_S_lt : #S < #(A + B') := lt_of_lt_of_le hS_lt_H (hH_le_C.trans hC_le_AB')
              have hN' : #(A + B') + #A ≤ N := by dsimp only [B']; rw [hAB_eq]; exact hN
              omega) A₁ B₁ hA₁ hB₁ le_rfl
            have h_diff := coset_card_diff_one hC_ne hS_ne h_stab_lt.le (A ∪ B')
              (mem_union_left B' ha)
            have h_inter_eq : ((A ∪ B') ∩ (a +ᵥ H)) = A₁ ∪ B₁ := by
              ext x; simp only [A₁, B₁, mem_inter, mem_union]; tauto
            have h_add_union : (A₁ ∪ B₁) + H' = (A₁ + H') ∪ (B₁ + H') := by
              ext x; simp only [mem_add, mem_union]
              constructor
              · rintro ⟨u, hu | hu, h', hh', rfl⟩
                · left; exact ⟨u, hu, h', hh', rfl⟩
                · right; exact ⟨u, hu, h', hh', rfl⟩
              · rintro (⟨u, hu, h', hh', rfl⟩ | ⟨u, hu, h', hh', rfl⟩)
                · exact ⟨u, Or.inl hu, h', hh', rfl⟩
                · exact ⟨u, Or.inr hu, h', hh', rfl⟩
            rw [h_inter_eq, h_add_union] at h_diff
            have h_union_le : #((A₁ + H') ∪ (B₁ + H')) ≤ #(A₁ + H') + #(B₁ + H') :=
              Finset.card_union_le _ _
            have h_sub_H' : (A₁ + H') ∪ (B₁ + H') ⊆ a +ᵥ H := by
              rw [← h_add_union, ← h_inter_eq, ← coset_inter_add_stabilizer hC_ne hS_ne h_stab_lt.le]
              exact inter_subset_right
            have h_le_H : #((A₁ + H') ∪ (B₁ + H')) ≤ #H := by
              rw [← card_vadd_finset a H]; exact card_le_card h_sub_H'
            have h_U_le : #(A ∪ B' + H') ≤ #(A ∪ B' + H) :=
              card_le_card (add_subset_add_left fun g hg => by
                rw [mem_stabilizerFinset hS_ne] at hg
                rw [mem_stabilizerFinset hC_ne]
                exact h_stab_lt.le hg)
            have h_disj_CS : Disjoint C S := Disjoint.mono_right hS_coset h_disj_C
            have hC'_card : #(C ∪ S) = #C + #S := Finset.card_union_of_disjoint h_disj_CS
            have hH'_pos : 1 ≤ #H' := Finset.card_pos.mpr (stabilizerFinset_nonempty S)
            have h_le_A₁H' : #H' ≤ #(A₁ + H') := by
              obtain ⟨x, hx⟩ := hA₁
              rw [← card_vadd_finset x H']
              exact card_le_card fun z hz => by
                rcases mem_vadd_finset.mp hz with ⟨g, hg, rfl⟩
                exact mem_add.mpr ⟨x, hx, g, hg, rfl⟩
            refine finish_with (C ∪ S) (hC_ne.mono subset_union_left)
              (Finset.union_subset hC_sub hS_sub) ?_ (by rw [hH'_eq]; exact hH'_lt)
            rw [hH'_eq, hC'_card]
            have h_sum_le : #(A₁ + H') + #(B₁ + H') ≤ #S + #H' := by
              dsimp only [H', S] at h_ih_S h_le_A₁H' ⊢
              omega
            dsimp only [H, H', S] at hC_ineq h_diff h_union_le h_le_H h_U_le hH'_pos h_sum_le ⊢
            omega
          · -- Subcase 2b(ii): `a` and `b` lie in disjoint `HC`-cosets
            let A₁ := A ∩ (a +ᵥ H)
            let B₁ := B' ∩ (b +ᵥ H)
            let A₂ := A ∩ (b +ᵥ H)
            let B₂ := B' ∩ (a +ᵥ H)
            have hA₁ : A₁.Nonempty := ⟨a, mem_inter.mpr ⟨ha, by
              rw [mem_vadd_finset]
              exact ⟨0, zero_mem_stabilizerFinset C, by simp⟩⟩⟩
            have hB₁ : B₁.Nonempty := ⟨b, mem_inter.mpr ⟨hb, by
              rw [mem_vadd_finset]
              exact ⟨0, zero_mem_stabilizerFinset C, by simp⟩⟩⟩
            let S := (A₁ + B₁) ∪ (A₂ + B₂)
            have hS_ne : S.Nonempty := (hA₁.add hB₁).mono subset_union_left
            have hAB₁_coset : A₁ + B₁ ⊆ (a + b) +ᵥ H := by
              intro z hz
              rcases mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
              rcases mem_vadd_finset.mp (mem_inter.mp hu).2 with ⟨h₁, hh₁, rfl⟩
              rcases mem_vadd_finset.mp (mem_inter.mp hv).2 with ⟨h₂, hh₂, rfl⟩
              rw [mem_stabilizerFinset hC_ne] at hh₁ hh₂
              rw [mem_vadd_finset]
              exact ⟨h₁ + h₂, (mem_stabilizerFinset hC_ne).mpr (HC.add_mem hh₁ hh₂),
                by simp only [vadd_eq_add]; abel⟩
            have hAB₂_coset : A₂ + B₂ ⊆ (a + b) +ᵥ H := by
              intro z hz
              rcases mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
              rcases mem_vadd_finset.mp (mem_inter.mp hu).2 with ⟨h₁, hh₁, rfl⟩
              rcases mem_vadd_finset.mp (mem_inter.mp hv).2 with ⟨h₂, hh₂, rfl⟩
              rw [mem_stabilizerFinset hC_ne] at hh₁ hh₂
              rw [mem_vadd_finset]
              exact ⟨h₁ + h₂, (mem_stabilizerFinset hC_ne).mpr (HC.add_mem hh₁ hh₂),
                by simp only [vadd_eq_add]; abel⟩
            have hS_coset : S ⊆ (a + b) +ᵥ H := Finset.union_subset hAB₁_coset hAB₂_coset
            have hS_sub : S ⊆ A + B' := Finset.union_subset
              (add_subset_add inter_subset_left inter_subset_left)
              (add_subset_add inter_subset_left inter_subset_left)
            have hS_ssub : ¬ ((a + b) +ᵥ H ⊆ S) := fun h => h_bad (h.trans hS_sub)
            have h_disj_C : Disjoint C ((a + b) +ᵥ H) := by
              rw [Finset.disjoint_left]
              intro c hc hcv
              rcases mem_vadd_finset.mp hcv with ⟨h, hh, h_eq⟩
              rw [mem_stabilizerFinset hC_ne] at hh
              apply h_bad
              intro z hz
              rcases mem_vadd_finset.mp hz with ⟨h', hh', h_eq'⟩
              rw [mem_stabilizerFinset hC_ne] at hh'
              have hzc : z - c ∈ HC := by
                have h_diff : z - c = h' - h := by
                  simp only [vadd_eq_add] at h_eq h_eq'
                  calc
                    z - c = (a + b + h') - c := by rw [← h_eq']
                    _ = (a + b + h') - (a + b + h) := by rw [← h_eq]
                    _ = h' - h := by abel
                rw [h_diff]
                exact HC.sub_mem hh' hh
              rw [mem_stabilizerSubgroup] at hzc
              have hzC : z ∈ C := by
                rw [← hzc, mem_vadd_finset]
                exact ⟨c, hc, by simp [vadd_eq_add]⟩
              exact hC_sub hzC
            obtain ⟨h_stab_eq, h_stab_lt⟩ :=
              stabilizer_union_coset_subset hC_ne hS_ne (a + b) hS_coset hS_ssub h_disj_C
            let H' := stabilizerFinset S
            have hH'_eq : stabilizerFinset (C ∪ S) = H' := by
              ext g
              rw [mem_stabilizerFinset (hC_ne.mono subset_union_left), h_stab_eq,
                mem_stabilizerFinset hS_ne]
            have hH'_lt : #H' < #H := by
              have h_sub_H : H' ⊆ H := fun g hg => by
                rw [mem_stabilizerFinset hS_ne] at hg
                rw [mem_stabilizerFinset hC_ne]
                exact h_stab_lt.le hg
              have h_not_sub : ¬ (H ⊆ H') := by
                intro h_sub
                apply h_stab_lt.ne
                exact le_antisymm h_stab_lt.le fun g hg => by
                  rw [← mem_stabilizerFinset hS_ne]
                  exact h_sub ((mem_stabilizerFinset hC_ne).mpr hg)
              rw [Finset.not_subset] at h_not_sub
              rcases h_not_sub with ⟨g, hgH, hgH'⟩
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨h_sub_H, fun h_eq => hgH' (h_eq ▸ hgH)⟩)
            have hS_lt_H : #S < #H := by
              rw [← card_vadd_finset (a + b) H]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hS_coset, fun h_eq => hS_ssub (h_eq ▸ subset_rfl)⟩)
            -- Quotient by `HC' = stabilizerSubgroup S`
            let HC' := stabilizerSubgroup S
            let q' := QuotientAddGroup.mk' HC'
            let K₀ : AddSubgroup (G ⧸ HC') := HC.map q'
            have hK₀_mem : ∀ x : G ⧸ HC', x ∈ K₀ ↔ x ∈ H.image q' := fun x => by
              simp only [K₀, AddSubgroup.mem_map, mem_image]
              constructor
              · rintro ⟨g, hg, rfl⟩
                exact ⟨g, (mem_stabilizerFinset hC_ne).mpr hg, rfl⟩
              · rintro ⟨g, hg, rfl⟩
                exact ⟨g, (mem_stabilizerFinset hC_ne).mp hg, rfl⟩
            let : Fintype K₀ := Fintype.ofFinset (H.image q') (fun x => (hK₀_mem x).symm)
            have hK₀_card : Fintype.card K₀ = #(H.image q') :=
              Fintype.card_ofFinset (H.image q') (fun x => (hK₀_mem x).symm)
            have hH_mul : #H = #(H.image q') * #H' := by
              have hH_add : H + H' = H := by
                ext z
                simp only [mem_add]
                constructor
                · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩
                  rw [mem_stabilizerFinset hC_ne] at hh₁ ⊢
                  rw [mem_stabilizerFinset hS_ne] at hh₂
                  exact HC.add_mem hh₁ (h_stab_lt.le hh₂)
                · intro hz
                  exact ⟨z, hz, 0, zero_mem_stabilizerFinset S, add_zero z⟩
              have h1 := card_add_stabilizer_eq_card_image_mul hS_ne H
              dsimp only [HC', H'] at *
              rwa [hH_add] at h1
            have hS_mul : #S = #(S.image q') * #H' := by
              have h1 := card_add_stabilizer_eq_card_image_mul hS_ne S
              dsimp only [HC', H'] at *
              rwa [stabilizerFinset_add_eq hS_ne] at h1
            -- Embed shifted subsets into `K₀`
            let toK₀ (T : Finset G) (c : G) : Finset K₀ :=
              (T.image (fun x => q' (x - c))).subtype (fun x => x ∈ K₀)
            have h_toK₀_mem : ∀ (T : Finset G) (c : G) (y : K₀),
                y ∈ toK₀ T c ↔ (y : G ⧸ HC') ∈ T.image (fun x => q' (x - c)) := by
              intro T c y
              simp only [toK₀, Finset.mem_subtype]
            have h_toK₀_sub : ∀ (T : Finset G) (c : G), T ⊆ c +ᵥ H → ∀ (z : G ⧸ HC'),
                z ∈ T.image (fun x => q' (x - c)) → z ∈ K₀ := by
              intro T c hT z hz
              rcases mem_image.mp hz with ⟨x, hx, rfl⟩
              rcases mem_vadd_finset.mp (hT hx) with ⟨h, hh, h_eq⟩
              rw [mem_stabilizerFinset hC_ne] at hh
              have hxc : x - c = h := by
                simp only [vadd_eq_add] at h_eq; rw [← h_eq]; abel
              rw [hxc]
              exact ⟨h, hh, rfl⟩
            have h_toK₀_card : ∀ (T : Finset G) (c : G), T ⊆ c +ᵥ H →
                #(toK₀ T c) = #(T.image q') := by
              intro T c hT
              dsimp only [toK₀]
              rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => h_toK₀_sub T c hT x hx)]
              have h_inj : Function.Injective (fun y : G ⧸ HC' => y - q' c) :=
                fun u v huv => sub_left_inj.mp huv
              have h_eq_img : T.image (fun x => q' (x - c)) =
                  (T.image q').image (fun y => y - q' c) := by
                ext z; simp only [mem_image]
                constructor
                · rintro ⟨x, hx, rfl⟩; exact ⟨q' x, ⟨x, hx, rfl⟩, map_sub q' x c⟩
                · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (map_sub q' x c).symm⟩
              rw [h_eq_img, Finset.card_image_of_injective _ h_inj]
            let X₁ := toK₀ A₁ a
            let Y₂ := toK₀ B₂ a
            let X₂ := toK₀ A₂ b
            let Y₁ := toK₀ B₁ b
            have hX₁_ne : X₁.Nonempty := by
              obtain ⟨x, hx⟩ := hA₁
              refine ⟨⟨q' (x - a), h_toK₀_sub A₁ a inter_subset_right _ (mem_image_of_mem _ hx)⟩, ?_⟩
              rw [h_toK₀_mem]; exact mem_image_of_mem _ hx
            have hY₁_ne : Y₁.Nonempty := by
              obtain ⟨x, hx⟩ := hB₁
              refine ⟨⟨q' (x - b), h_toK₀_sub B₁ b inter_subset_right _ (mem_image_of_mem _ hx)⟩, ?_⟩
              rw [h_toK₀_mem]; exact mem_image_of_mem _ hx
            have h_add_img : ∀ (T₁ T₂ : Finset G) (c₁ c₂ : G)
                (hT₁ : T₁ ⊆ c₁ +ᵥ H) (hT₂ : T₂ ⊆ c₂ +ᵥ H) (y : K₀),
                y ∈ toK₀ T₁ c₁ + toK₀ T₂ c₂ ↔
                  (y : G ⧸ HC') ∈ (T₁ + T₂).image (fun x => q' (x - (c₁ + c₂))) := by
              intro T₁ T₂ c₁ c₂ hT₁ hT₂ y
              rw [mem_add]
              simp only [h_toK₀_mem, mem_image, mem_add]
              constructor
              · rintro ⟨u, ⟨x₁, hx₁, hu⟩, v, ⟨x₂, hx₂, hv⟩, rfl⟩
                refine ⟨x₁ + x₂, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, ?_⟩
                simp only [AddSubgroup.coe_add, ← hu, ← hv, map_sub, map_add]
                abel
              · rintro ⟨_, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, h_eq⟩
                refine ⟨⟨q' (x₁ - c₁), h_toK₀_sub T₁ c₁ hT₁ _ (mem_image_of_mem _ hx₁)⟩,
                  ⟨x₁, hx₁, rfl⟩,
                  ⟨q' (x₂ - c₂), h_toK₀_sub T₂ c₂ hT₂ _ (mem_image_of_mem _ hx₂)⟩,
                  ⟨x₂, hx₂, rfl⟩, ?_⟩
                ext
                simp only [AddSubgroup.coe_add, ← h_eq, map_sub, map_add]
                abel
            have h_Z_card : #((X₁ + Y₁) ∪ (X₂ + Y₂)) = #(S.image q') := by
              have h_sub_Z : ∀ y : K₀, y ∈ (X₁ + Y₁) ∪ (X₂ + Y₂) ↔
                  (y : G ⧸ HC') ∈ S.image (fun x => q' (x - (a + b))) := by
                intro y
                rw [mem_union, h_add_img A₁ B₁ a b inter_subset_right inter_subset_right,
                  h_add_img A₂ B₂ b a inter_subset_right inter_subset_right]
                simp only [S, mem_image, mem_union, add_comm b a]
                constructor
                · rintro (⟨x, hx, h_eq⟩ | ⟨x, hx, h_eq⟩)
                  · exact ⟨x, Or.inl hx, h_eq⟩
                  · exact ⟨x, Or.inr hx, h_eq⟩
                · rintro ⟨x, hx | hx, h_eq⟩
                  · left; exact ⟨x, hx, h_eq⟩
                  · right; exact ⟨x, hx, h_eq⟩
              have h_eq_sub : (X₁ + Y₁) ∪ (X₂ + Y₂) =
                  (S.image (fun x => q' (x - (a + b)))).subtype (fun x => x ∈ K₀) := by
                ext y; rw [Finset.mem_subtype]; exact h_sub_Z y
              rw [h_eq_sub, Finset.card_subtype,
                Finset.filter_true_of_mem (fun x hx => h_toK₀_sub S (a + b) hS_coset x hx)]
              have h_inj : Function.Injective (fun y : G ⧸ HC' => y - q' (a + b)) :=
                fun u v huv => sub_left_inj.mp huv
              have h_eq_img : S.image (fun x => q' (x - (a + b))) =
                  (S.image q').image (fun y => y - q' (a + b)) := by
                ext z; simp only [mem_image]
                constructor
                · rintro ⟨x, hx, rfl⟩; exact ⟨q' x, ⟨x, hx, rfl⟩, map_sub q' x (a + b)⟩
                · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (map_sub q' x (a + b)).symm⟩
              rw [h_eq_img, Finset.card_image_of_injective _ h_inj]
            have h_Z_ne_univ : (X₁ + Y₁) ∪ (X₂ + Y₂) ≠ Finset.univ := by
              intro h_eq
              have h_c := congrArg Finset.card h_eq
              rw [h_Z_card, Finset.card_univ, hK₀_card] at h_c
              have h_eq_SH : #S = #H := by rw [hS_mul, hH_mul, h_c]
              omega
            have h_Z_stab : stabilizerSubgroup ((X₁ + Y₁) ∪ (X₂ + Y₂)) = ⊥ := by
              rw [eq_bot_iff]
              intro g hg
              rw [AddSubgroup.mem_bot]
              rw [mem_stabilizerSubgroup] at hg
              have hg_S : (g : G ⧸ HC') ∈ stabilizerSubgroup (S.image q') := by
                rw [mem_stabilizerSubgroup]
                ext z
                have h_mem_q' : ∀ w : G ⧸ HC', w ∈ S.image q' ↔
                    ∃ y : K₀, (y : G ⧸ HC') = w - q' (a + b) ∧ y ∈ (X₁ + Y₁) ∪ (X₂ + Y₂) := by
                  intro w
                  have h_sub_Z : ∀ y : K₀, y ∈ (X₁ + Y₁) ∪ (X₂ + Y₂) ↔
                      (y : G ⧸ HC') ∈ S.image (fun x => q' (x - (a + b))) := by
                    intro y
                    rw [mem_union, h_add_img A₁ B₁ a b inter_subset_right inter_subset_right,
                      h_add_img A₂ B₂ b a inter_subset_right inter_subset_right]
                    simp only [S, mem_image, mem_union, add_comm b a]
                    constructor
                    · rintro (⟨x, hx, h_eq⟩ | ⟨x, hx, h_eq⟩)
                      · exact ⟨x, Or.inl hx, h_eq⟩
                      · exact ⟨x, Or.inr hx, h_eq⟩
                    · rintro ⟨x, hx | hx, h_eq⟩
                      · left; exact ⟨x, hx, h_eq⟩
                      · right; exact ⟨x, hx, h_eq⟩
                  constructor
                  · intro hw
                    rcases mem_image.mp hw with ⟨x, hx, rfl⟩
                    have hx_mem : q' (x - (a + b)) ∈ K₀ :=
                      h_toK₀_sub S (a + b) hS_coset _ (mem_image_of_mem _ hx)
                    refine ⟨⟨q' (x - (a + b)), hx_mem⟩, map_sub q' x (a + b), ?_⟩
                    rw [h_sub_Z]
                    exact mem_image_of_mem _ hx
                  · rintro ⟨y, hy_eq, hy_mem⟩
                    rw [h_sub_Z] at hy_mem
                    rcases mem_image.mp hy_mem with ⟨x, hx, hx_eq⟩
                    have h_w : w = q' x := by
                      have : q' x - q' (a + b) = w - q' (a + b) := by
                        rw [← map_sub q' x (a + b), hx_eq, hy_eq]
                      exact (sub_left_inj.mp this).symm
                    rw [h_w]
                    exact mem_image_of_mem _ hx
                simp only [mem_vadd_finset, vadd_eq_add]
                constructor
                · rintro ⟨w, hw, rfl⟩
                  rw [h_mem_q'] at hw ⊢
                  rcases hw with ⟨y, hy_eq, hy_mem⟩
                  refine ⟨g + y, ?_, ?_⟩
                  · simp only [AddSubgroup.coe_add, hy_eq]; abel
                  · rw [← hg, mem_vadd_finset]; exact ⟨y, hy_mem, rfl⟩
                · intro hz
                  rw [h_mem_q'] at hz
                  rcases hz with ⟨y, hy_eq, hy_mem⟩
                  have hy_mem' : -g + y ∈ (X₁ + Y₁) ∪ (X₂ + Y₂) := by
                    have h_neg : (-g) +ᵥ ((X₁ + Y₁) ∪ (X₂ + Y₂)) = (X₁ + Y₁) ∪ (X₂ + Y₂) :=
                      (stabilizerSubgroup ((X₁ + Y₁) ∪ (X₂ + Y₂))).neg_mem
                        (mem_stabilizerSubgroup.mpr hg)
                    rw [← h_neg, mem_vadd_finset]
                    exact ⟨y, hy_mem, rfl⟩
                  refine ⟨z - (g : G ⧸ HC'), ?_, by abel⟩
                  rw [h_mem_q']
                  refine ⟨-g + y, ?_, hy_mem'⟩
                  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, hy_eq]; abel
              rw [stabilizerSubgroup_quotient_eq_bot hS_ne, AddSubgroup.mem_bot] at hg_S
              exact Subtype.ext hg_S
            have h_ih₁ : #(X₁ + stabilizerFinset (X₁ + Y₁)) +
                #(Y₁ + stabilizerFinset (X₁ + Y₁)) - #(stabilizerFinset (X₁ + Y₁)) ≤
                #(X₁ + Y₁) := by
              have h_lt_N : #(X₁ + Y₁) + #X₁ < N := by
                have h1 : #(X₁ + Y₁) ≤ #((X₁ + Y₁) ∪ (X₂ + Y₂)) := card_le_card subset_union_left
                have h2 : #((X₁ + Y₁) ∪ (X₂ + Y₂)) ≤ #S := by
                  rw [h_Z_card, hS_mul]
                  exact Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr (stabilizerFinset_nonempty S))
                have h3 : #X₁ ≤ #A₁ := by
                  rw [h_toK₀_card A₁ a inter_subset_right]; exact card_image_le
                have h4 : #A₁ ≤ #A := card_le_card inter_subset_left
                have hN' : #(A + B') + #A ≤ N := by dsimp only [B']; rw [hAB_eq]; exact hN
                have h_S_lt : #S < #(A + B') := lt_of_lt_of_le hS_lt_H (hH_le_C.trans hC_le_AB')
                omega
              exact ih (#(X₁ + Y₁) + #X₁) (lt_of_lt_of_le h_lt_N (le_refl _)) X₁ Y₁ hX₁_ne hY₁_ne le_rfl
            have h_ih₂ : X₂.Nonempty → Y₂.Nonempty →
                #(X₂ + stabilizerFinset (X₂ + Y₂)) +
                #(Y₂ + stabilizerFinset (X₂ + Y₂)) - #(stabilizerFinset (X₂ + Y₂)) ≤
                #(X₂ + Y₂) := by
              intro hX₂_ne hY₂_ne
              have h_lt_N : #(X₂ + Y₂) + #X₂ < N := by
                have h1 : #(X₂ + Y₂) ≤ #((X₁ + Y₁) ∪ (X₂ + Y₂)) := card_le_card subset_union_right
                have h2 : #((X₁ + Y₁) ∪ (X₂ + Y₂)) ≤ #S := by
                  rw [h_Z_card, hS_mul]
                  exact Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr (stabilizerFinset_nonempty S))
                have h3 : #X₂ ≤ #A₂ := by
                  rw [h_toK₀_card A₂ b inter_subset_right]; exact card_image_le
                have h4 : #A₂ ≤ #A := card_le_card inter_subset_left
                have hN' : #(A + B') + #A ≤ N := by dsimp only [B']; rw [hAB_eq]; exact hN
                have h_S_lt : #S < #(A + B') := lt_of_lt_of_le hS_lt_H (hH_le_C.trans hC_le_AB')
                omega
              exact ih (#(X₂ + Y₂) + #X₂) (lt_of_lt_of_le h_lt_N (le_refl _)) X₂ Y₂ hX₂_ne hY₂_ne le_rfl
            have h_pair := kneser_coset_pair_bound X₁ Y₁ X₂ Y₂ hX₁_ne hY₁_ne h_ih₁ h_ih₂
              h_Z_ne_univ h_Z_stab
            have h_u₁_card : #(X₁ ∪ Y₂) = #((A₁ ∪ B₂).image q') := by
              have h_eq_u : X₁ ∪ Y₂ = toK₀ (A₁ ∪ B₂) a := by
                ext y
                rw [mem_union, h_toK₀_mem, h_toK₀_mem, h_toK₀_mem]
                simp only [mem_image, mem_union]
                constructor
                · rintro (⟨x, hx, hx_eq⟩ | ⟨x, hx, hx_eq⟩)
                  · exact ⟨x, Or.inl hx, hx_eq⟩
                  · exact ⟨x, Or.inr hx, hx_eq⟩
                · rintro ⟨x, hx | hx, hx_eq⟩
                  · left; exact ⟨x, hx, hx_eq⟩
                  · right; exact ⟨x, hx, hx_eq⟩
              rw [h_eq_u, h_toK₀_card (A₁ ∪ B₂) a (Finset.union_subset
                (fun x hx => (mem_inter.mp hx).2) (fun x hx => (mem_inter.mp hx).2))]
            have h_u₂_card : #(X₂ ∪ Y₁) = #((A₂ ∪ B₁).image q') := by
              have h_eq_u : X₂ ∪ Y₁ = toK₀ (A₂ ∪ B₁) b := by
                ext y
                rw [mem_union, h_toK₀_mem, h_toK₀_mem, h_toK₀_mem]
                simp only [mem_image, mem_union]
                constructor
                · rintro (⟨x, hx, hx_eq⟩ | ⟨x, hx, hx_eq⟩)
                  · exact ⟨x, Or.inl hx, hx_eq⟩
                  · exact ⟨x, Or.inr hx, hx_eq⟩
                · rintro ⟨x, hx | hx, hx_eq⟩
                  · left; exact ⟨x, hx, hx_eq⟩
                  · right; exact ⟨x, hx, hx_eq⟩
              rw [h_eq_u, h_toK₀_card (A₂ ∪ B₁) b (Finset.union_subset
                (fun x hx => (mem_inter.mp hx).2) (fun x hx => (mem_inter.mp hx).2))]
            have h_mul_bound : #((A₁ ∪ B₂) + H') + #((A₂ ∪ B₁) + H') ≤ #H + #S + #H' := by
              rw [card_add_stabilizer_eq_card_image_mul hS_ne (A₁ ∪ B₂),
                card_add_stabilizer_eq_card_image_mul hS_ne (A₂ ∪ B₁),
                ← h_u₁_card, ← h_u₂_card, hH_mul, hS_mul, ← h_Z_card, ← hK₀_card]
              have h_mul := Nat.mul_le_mul_right #H' h_pair
              calc
                #(X₁ ∪ Y₂) * #H' + #(X₂ ∪ Y₁) * #H' = (#(X₁ ∪ Y₂) + #(X₂ ∪ Y₁)) * #H' := by ring
                _ ≤ (Fintype.card K₀ + #((X₁ + Y₁) ∪ (X₂ + Y₂)) + 1) * #H' := h_mul
                _ = Fintype.card K₀ * #H' + #((X₁ + Y₁) ∪ (X₂ + Y₂)) * #H' + #H' := by ring
            have h_diff := coset_card_diff_two hC_ne hS_ne h_stab_lt.le (A ∪ B')
              (mem_union_left B' ha) (mem_union_right A hb) h_same
            have h_inter₁ : ((A ∪ B') ∩ (a +ᵥ H)) = A₁ ∪ B₂ :=
              Finset.union_inter_distrib_right A B' (a +ᵥ H)
            have h_inter₂ : ((A ∪ B') ∩ (b +ᵥ H)) = A₂ ∪ B₁ :=
              Finset.union_inter_distrib_right A B' (b +ᵥ H)
            rw [h_inter₁, h_inter₂] at h_diff
            have h_le_H₁ : #((A₁ ∪ B₂) + H') ≤ #H := by
              rw [← card_vadd_finset a H]
              apply card_le_card
              rw [← h_inter₁, ← coset_inter_add_stabilizer hC_ne hS_ne h_stab_lt.le]
              exact inter_subset_right
            have h_le_H₂ : #((A₂ ∪ B₁) + H') ≤ #H := by
              rw [← card_vadd_finset b H]
              apply card_le_card
              rw [← h_inter₂, ← coset_inter_add_stabilizer hC_ne hS_ne h_stab_lt.le]
              exact inter_subset_right
            have h_U_le : #(A ∪ B' + H') ≤ #(A ∪ B' + H) :=
              card_le_card (add_subset_add_left fun g hg => by
                rw [mem_stabilizerFinset hS_ne] at hg
                rw [mem_stabilizerFinset hC_ne]
                exact h_stab_lt.le hg)
            have h_disj_CS : Disjoint C S := Disjoint.mono_right hS_coset h_disj_C
            have hC'_card : #(C ∪ S) = #C + #S := Finset.card_union_of_disjoint h_disj_CS
            refine finish_with (C ∪ S) (hC_ne.mono subset_union_left)
              (Finset.union_subset hC_sub hS_sub) ?_ (by rw [hH'_eq]; exact hH'_lt)
            rw [hH'_eq, hC'_card]
            dsimp only [H, H', S] at hC_ineq h_diff h_mul_bound h_le_H₁ h_le_H₂ h_U_le ⊢
            omega
        · -- Subcase 2a: `∃ x ∈ A ∩ B', ∃ y ∈ A ∪ B', ¬ ((x + y) +ᵥ H ⊆ A + B')`
          push Not at h_stab_IU
          rcases h_stab_IU with ⟨x, hx, y, hy, h_bad⟩
          let X := (A ∩ B') ∩ (x +ᵥ H)
          let Y := (A ∪ B') ∩ (y +ᵥ H)
          have hX_ne : X.Nonempty := ⟨x, mem_inter.mpr ⟨hx, by
            rw [mem_vadd_finset]
            exact ⟨0, zero_mem_stabilizerFinset C, by simp⟩⟩⟩
          have hY_ne : Y.Nonempty := ⟨y, mem_inter.mpr ⟨hy, by
            rw [mem_vadd_finset]
            exact ⟨0, zero_mem_stabilizerFinset C, by simp⟩⟩⟩
          let S := X + Y
          have hS_ne : S.Nonempty := hX_ne.add hY_ne
          have hS_coset : S ⊆ (x + y) +ᵥ H := by
            intro z hz
            rcases mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
            rcases mem_vadd_finset.mp (mem_inter.mp hu).2 with ⟨h₁, hh₁, rfl⟩
            rcases mem_vadd_finset.mp (mem_inter.mp hv).2 with ⟨h₂, hh₂, rfl⟩
            rw [mem_stabilizerFinset hC_ne] at hh₁ hh₂
            rw [mem_vadd_finset]
            exact ⟨h₁ + h₂, (mem_stabilizerFinset hC_ne).mpr (HC.add_mem hh₁ hh₂),
              by simp only [vadd_eq_add]; abel⟩
          have hS_sub : S ⊆ A + B' :=
            (add_subset_add inter_subset_left inter_subset_left).trans hC0_sub
          have hS_ssub : ¬ ((x + y) +ᵥ H ⊆ S) := fun h => h_bad (h.trans hS_sub)
          have h_disj_C : Disjoint C ((x + y) +ᵥ H) := by
            rw [Finset.disjoint_left]
            intro c hc hcv
            rcases mem_vadd_finset.mp hcv with ⟨h, hh, h_eq⟩
            rw [mem_stabilizerFinset hC_ne] at hh
            apply h_bad
            intro z hz
            rcases mem_vadd_finset.mp hz with ⟨h', hh', h_eq'⟩
            rw [mem_stabilizerFinset hC_ne] at hh'
            have hzc : z - c ∈ HC := by
              have h_diff : z - c = h' - h := by
                simp only [vadd_eq_add] at h_eq h_eq'
                calc
                  z - c = (x + y + h') - c := by rw [← h_eq']
                  _ = (x + y + h') - (x + y + h) := by rw [← h_eq]
                  _ = h' - h := by abel
              rw [h_diff]
              exact HC.sub_mem hh' hh
            rw [mem_stabilizerSubgroup] at hzc
            have hzC : z ∈ C := by
              rw [← hzc, mem_vadd_finset]
              exact ⟨c, hc, by simp [vadd_eq_add]⟩
            exact hC_sub hzC
          obtain ⟨h_stab_eq, h_stab_lt⟩ :=
            stabilizer_union_coset_subset hC_ne hS_ne (x + y) hS_coset hS_ssub h_disj_C
          let H' := stabilizerFinset S
          have hH'_eq : stabilizerFinset (C ∪ S) = H' := by
            ext g
            rw [mem_stabilizerFinset (hC_ne.mono subset_union_left), h_stab_eq,
              mem_stabilizerFinset hS_ne]
          have hH'_lt : #H' < #H := by
            have h_sub_H : H' ⊆ H := fun g hg => by
              rw [mem_stabilizerFinset hS_ne] at hg
              rw [mem_stabilizerFinset hC_ne]
              exact h_stab_lt.le hg
            have h_not_sub : ¬ (H ⊆ H') := by
              intro h_sub
              apply h_stab_lt.ne
              exact le_antisymm h_stab_lt.le fun g hg => by
                rw [← mem_stabilizerFinset hS_ne]
                exact h_sub ((mem_stabilizerFinset hC_ne).mpr hg)
            rw [Finset.not_subset] at h_not_sub
            rcases h_not_sub with ⟨g, hgH, hgH'⟩
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨h_sub_H, fun h_eq => hgH' (h_eq ▸ hgH)⟩)
          have hS_lt_H : #S < #H := by
            rw [← card_vadd_finset (x + y) H]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hS_coset, fun h_eq => hS_ssub (h_eq ▸ subset_rfl)⟩)
          have h_ih_S := ih (#S + #X) (by
            have hX_le : #X ≤ #(A ∩ B') := card_le_card inter_subset_left
            have h_lt' : #(A ∩ B') < #A := h_lt
            have hN' : #(A + B') + #A ≤ N := by dsimp only [B']; rw [hAB_eq]; exact hN
            have h_S_lt : #S < #(A + B') := lt_of_lt_of_le hS_lt_H (hH_le_C.trans hC_le_AB')
            omega) X Y hX_ne hY_ne le_rfl
          have h_le_XH' : #H' ≤ #(X + H') := by
            obtain ⟨u, hu⟩ := hX_ne
            rw [← card_vadd_finset u H']
            exact card_le_card fun z hz => by
              rcases mem_vadd_finset.mp hz with ⟨g, hg, rfl⟩
              exact mem_add.mpr ⟨u, hu, g, hg, rfl⟩
          have h_diff := coset_card_diff_one hC_ne hS_ne h_stab_lt.le (A ∪ B') hy
          have h_sub_H' : Y + H' ⊆ y +ᵥ H := by
            rw [← coset_inter_add_stabilizer hC_ne hS_ne h_stab_lt.le]
            exact inter_subset_right
          have h_le_H : #(Y + H') ≤ #H := by
            rw [← card_vadd_finset y H]; exact card_le_card h_sub_H'
          have h_U_le : #(A ∪ B' + H') ≤ #(A ∪ B' + H) :=
            card_le_card (add_subset_add_left fun g hg => by
              rw [mem_stabilizerFinset hS_ne] at hg
              rw [mem_stabilizerFinset hC_ne]
              exact h_stab_lt.le hg)
          have h_disj_CS : Disjoint C S := Disjoint.mono_right hS_coset h_disj_C
          have hC'_card : #(C ∪ S) = #C + #S := Finset.card_union_of_disjoint h_disj_CS
          have hH'_pos : 1 ≤ #H' := Finset.card_pos.mpr (stabilizerFinset_nonempty S)
          refine finish_with (C ∪ S) (hC_ne.mono subset_union_left)
            (Finset.union_subset hC_sub hS_sub) ?_ (by rw [hH'_eq]; exact hH'_lt)
          rw [hH'_eq, hC'_card]
          dsimp only [H, H', S, Y] at *
          omega
    · -- Quotient reduction when `stabilizerSubgroup (A + B) ≠ ⊥`
      let K := stabilizerSubgroup (A + B)
      let H := stabilizerFinset (A + B)
      let q := QuotientAddGroup.mk' K
      have hH_ge : 2 ≤ #H := by
        have hne_bot : ∃ g ∈ K, g ≠ 0 := by
          by_contra h_all
          push Not at h_all
          exact hK (eq_bot_iff.mpr fun g hg => AddSubgroup.mem_bot.mpr (h_all g hg))
        rcases hne_bot with ⟨g, hg, hgn0⟩
        have h0 : (0 : G) ∈ H := zero_mem_stabilizerFinset (A + B)
        have hgH : g ∈ H := (mem_stabilizerFinset (hA.add hB)).mpr hg
        exact one_lt_card.mpr ⟨0, h0, g, hgH, hgn0.symm⟩
      have h_q_lt : #((A.image q) + (B.image q)) + #(A.image q) < #(A + B) + #A := by
        have h_img_add : (A.image q) + (B.image q) = (A + B).image q := by
          ext y
          simp only [mem_add, mem_image]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
            exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add q a b⟩
          · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
            exact ⟨q a, ⟨a, ha, rfl⟩, q b, ⟨b, hb, rfl⟩, (map_add q a b).symm⟩
        rw [h_img_add]
        have h_sum_eq : #(A + B) = #((A + B).image q) * #H := by
          have h1 := card_add_stabilizer_eq_card_image_mul (hA.add hB) (A + B)
          rwa [stabilizerFinset_add_eq (hA.add hB)] at h1
        have h_pos : 1 ≤ #((A + B).image q) :=
          Finset.card_pos.mpr ((hA.add hB).image q)
        have h_lt_sum : #((A + B).image q) < #(A + B) := by
          rw [h_sum_eq]
          nlinarith
        have h_le_A : #(A.image q) ≤ #A := card_image_le
        omega
      have h_ih := ih (#((A.image q) + (B.image q)) + #(A.image q)) (lt_of_lt_of_le h_q_lt hN)
        (A.image q) (B.image q) (hA.image q) (hB.image q) le_rfl
      have h_q_stab : stabilizerFinset ((A.image q) + (B.image q)) = {0} := by
        have h_img_add : (A.image q) + (B.image q) = (A + B).image q := by
          ext y
          simp only [mem_add, mem_image]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
            exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add q a b⟩
          · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
            exact ⟨q a, ⟨a, ha, rfl⟩, q b, ⟨b, hb, rfl⟩, (map_add q a b).symm⟩
        rw [h_img_add]
        ext y
        rw [mem_stabilizerFinset ((hA.add hB).image q), stabilizerSubgroup_quotient_eq_bot (hA.add hB),
          AddSubgroup.mem_bot, mem_singleton]
      rw [h_q_stab] at h_ih
      have h_q_add_zero : ∀ X : Finset (G ⧸ K), X + ({0} : Finset (G ⧸ K)) = X := by
        intro X; ext x; simp [mem_add]
      simp only [h_q_add_zero, card_singleton] at h_ih
      have h_img_add : (A.image q) + (B.image q) = (A + B).image q := by
        ext y
        simp only [mem_add, mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add q a b⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨q a, ⟨a, ha, rfl⟩, q b, ⟨b, hb, rfl⟩, (map_add q a b).symm⟩
      rw [h_img_add] at h_ih
      rw [card_add_stabilizer_eq_card_image_mul (hA.add hB) A,
        card_add_stabilizer_eq_card_image_mul (hA.add hB) B]
      have h_sum_eq : #(A + B) = #((A + B).image q) * #H := by
        have h1 := card_add_stabilizer_eq_card_image_mul (hA.add hB) (A + B)
        rwa [stabilizerFinset_add_eq (hA.add hB)] at h1
      rw [h_sum_eq]
      have h_ih_mul : (#(A.image q) + #(B.image q) - 1) * #H ≤ #((A + B).image q) * #H :=
        Nat.mul_le_mul_right #H h_ih
      have h_pos_A : 1 ≤ #(A.image q) := Finset.card_pos.mpr (hA.image q)
      have h_pos_B : 1 ≤ #(B.image q) := Finset.card_pos.mpr (hB.image q)
      have h_pos_sum : 1 ≤ #(A.image q) + #(B.image q) := by omega
      have h_pos_H : 1 ≤ #H := Finset.card_pos.mpr (stabilizerFinset_nonempty _)
      have h_pos_prod : #H ≤ #(A.image q) * #H + #(B.image q) * #H := by nlinarith
      change #(A.image q) * #H + #(B.image q) * #H - #H ≤ #((A + B).image q) * #H
      zify [h_pos_sum, h_pos_prod] at h_ih_mul ⊢
      nlinarith

/-- **Kneser's Theorem (Weak Form)**:
For any finite nonempty subsets `A, B` of an abelian group `G`,
`#(A + B) ≥ #A + #B - #(stabilizerFinset (A + B))`. -/
theorem kneser_weak {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B - #(stabilizerFinset (A + B)) ≤ #(A + B) := by
  have h_strong := kneser_strong A B hA hB
  have hA_le : #A ≤ #(A + stabilizerFinset (A + B)) :=
    card_le_card_add_stabilizerFinset A (A + B)
  have hB_le : #B ≤ #(B + stabilizerFinset (A + B)) :=
    card_le_card_add_stabilizerFinset B (A + B)
  omega

end KneserProof

end KneserTheorem
