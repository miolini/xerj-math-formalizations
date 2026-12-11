/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Erdős–Dushnik–Miller Theorem

This file formalizes the **Erdős–Dushnik–Miller partition theorem** (`κ → (κ, ω)²`,
Xerj Math `Q96377355`, MSC 05D10 / 03E02):

For every infinite type `α` (`κ = #α`) and every simple graph `G : SimpleGraph α`:
- either `G` contains an infinite clique (`∃ f : ℕ ↪ α, ∀ i j, i ≠ j → G.Adj (f i) (f j)`),
- or `G` contains an independent set of cardinality `κ`
  (`∃ S : Set α, #S = #α ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y`).

We prove:
1. `ErdosDushnikMiller.infinite_ramsey`: the countable case (`ℕ`, `ℵ₀ → (ℵ₀, ℵ₀)²`).
2. `ErdosDushnikMiller.erdos_dushnik_miller_regular`: the regular-cardinal case.
3. `ErdosDushnikMiller.erdos_dushnik_miller_singular`: the singular-cardinal case
   (via degree-bounded decomposition and cofinality recursion reducing to the regular case).
4. `ErdosDushnikMiller.erdos_dushnik_miller`: the full theorem for every `Infinite α`.
-/

public section

namespace ErdosDushnikMiller

open Cardinal Set

section Helpers

/-- Predicate stating that `S : Set α` is an independent set in `G`. -/
def IsIndepSet {α : Type*} (G : SimpleGraph α) (S : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

/-- Predicate stating that `f : ℕ ↪ α` is an infinite clique in `G`. -/
def IsInfClique {α : Type*} (G : SimpleGraph α) (f : ℕ ↪ α) : Prop :=
  ∀ i j : ℕ, i ≠ j → G.Adj (f i) (f j)

private lemma infinite_clique_of_forall_deg_eq {α : Type*} {G : SimpleGraph α} {κ : Cardinal}
    (hκ : #α = κ)
    (h_dense : ∀ A : Set α, #A = κ → ∃ x ∈ A, #{y ∈ A | G.Adj x y} = κ) :
    ∃ f : ℕ ↪ α, IsInfClique G f := by
  classical
  let next : (Σ' (A : Set α), #A = κ) → Σ' (x : α) (A' : Set α), #A' = κ := fun s =>
    let x := Classical.choose (h_dense s.1 s.2)
    ⟨x, {y ∈ s.1 | G.Adj x y}, (Classical.choose_spec (h_dense s.1 s.2)).2⟩
  let seq : ℕ → Σ' (A : Set α), #A = κ := Nat.rec
    ⟨Set.univ, by simpa using hκ⟩
    (fun _ s => ⟨(next s).2.1, (next s).2.2⟩)
  let x : ℕ → α := fun n => (next (seq n)).1
  have hx_mem : ∀ n, x n ∈ (seq n).1 := fun n =>
    (Classical.choose_spec (h_dense (seq n).1 (seq n).2)).1
  have hseq_sub : ∀ n, (seq (n + 1)).1 ⊆ (seq n).1 := fun _ _ hy => hy.1
  have h_adj_step : ∀ n, ∀ y ∈ (seq (n + 1)).1, G.Adj (x n) y := fun _ _ hy => hy.2
  have hseq_mono : ∀ m n, m ≤ n → (seq n).1 ⊆ (seq m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact (hseq_sub _).trans ih
  have h_lt_adj : ∀ m n, m < n → G.Adj (x m) (x n) := by
    intro m n hmn
    exact h_adj_step m (x n) (hseq_mono (m + 1) n hmn (hx_mem n))
  have hx_inj : Function.Injective x := by
    intro m n hmn
    rcases lt_trichotomy m n with h | rfl | h
    · exfalso; exact G.loopless.irrefl (x m) (hmn ▸ h_lt_adj m n h)
    · rfl
    · exfalso; exact G.loopless.irrefl (x n) (hmn ▸ h_lt_adj n m h)
  refine ⟨⟨x, hx_inj⟩, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact h_lt_adj i j h
  · exact (h_lt_adj j i h).symm

private lemma mk_diff_eq_of_lt {α : Type*} {A B : Set α} {κ : Cardinal}
    (hκ : ℵ₀ ≤ κ) (hA : #A = κ) (hB : #B < κ) : #(A \ B : Set α) = κ := by
  refine le_antisymm ((mk_le_mk_of_subset sdiff_subset).trans_eq hA) ?_
  by_contra h_lt
  push Not at h_lt
  have h_sub : A ⊆ (A \ B) ∪ B := fun x hx => by
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · exact Or.inl ⟨hx, hxB⟩
  have h_le : #A ≤ #(A \ B : Set α) + #B :=
    (mk_le_mk_of_subset h_sub).trans (mk_union_le _ _)
  have h_sum_lt : #(A \ B : Set α) + #B < κ := add_lt_of_lt hκ h_lt hB
  exact not_lt_of_ge (hA ▸ h_le) h_sum_lt

end Helpers

section InfiniteRamsey

/-- **Infinite Ramsey's theorem** for `SimpleGraph ℕ`: every graph on `ℕ` contains either
an infinite clique or an infinite independent set. -/
theorem infinite_ramsey (G : SimpleGraph ℕ) :
    (∃ f : ℕ ↪ ℕ, IsInfClique G f) ∨ (∃ f : ℕ ↪ ℕ, IsIndepSet G (Set.range f)) := by
  classical
  let step (s : Σ' (x : ℕ) (A : Set ℕ), x ∈ A ∧ A.Infinite) :
      Σ' (c : Bool) (x' : ℕ) (A' : Set ℕ),
        x' ∈ A' ∧ A'.Infinite ∧ A' ⊆ s.2.1 \ {s.1} ∧
          ∀ y ∈ A', (if c then G.Adj s.1 y else ¬ G.Adj s.1 y) := by
    rcases s with ⟨x, A, _, hA⟩
    have hA' : (A \ {x}).Infinite := hA.sdiff (finite_singleton x)
    by_cases h_adj : ({y ∈ A \ {x} | G.Adj x y}).Infinite
    · let A' := {y ∈ A \ {x} | G.Adj x y}
      have h_ne : A'.Nonempty := h_adj.nonempty
      exact ⟨true, Classical.choose h_ne, A', Classical.choose_spec h_ne, h_adj,
        fun _ hy => hy.1, fun _ hy => by simpa using hy.2⟩
    · let A' := {y ∈ A \ {x} | ¬ G.Adj x y}
      have h_nadj : A'.Infinite := by
        have h_eq : A \ {x} = {y ∈ A \ {x} | G.Adj x y} ∪ A' := by
          ext y
          simp only [mem_sdiff, mem_singleton_iff, mem_union, mem_ofPred_eq, A']
          tauto
        rw [h_eq] at hA'
        exact (infinite_union.mp hA').resolve_left h_adj
      have h_ne : A'.Nonempty := h_nadj.nonempty
      exact ⟨false, Classical.choose h_ne, A', Classical.choose_spec h_ne, h_nadj,
        fun _ hy => hy.1, fun _ hy => by simpa using hy.2⟩
  let seq : ℕ → Σ' (x : ℕ) (A : Set ℕ), x ∈ A ∧ A.Infinite :=
    Nat.rec ⟨0, Set.univ, mem_univ 0, infinite_univ⟩
      (fun _ s => ⟨(step s).2.1, (step s).2.2.1, (step s).2.2.2.1, (step s).2.2.2.2.1⟩)
  let x : ℕ → ℕ := fun n => (seq n).1
  let c : ℕ → Bool := fun n => (step (seq n)).1
  have hx_mem : ∀ n, x n ∈ (seq n).2.1 := fun n => (seq n).2.2.1
  have hseq_sub : ∀ n, (seq (n + 1)).2.1 ⊆ (seq n).2.1 \ {x n} :=
    fun n => (step (seq n)).2.2.2.2.2.1
  have h_adj_step : ∀ n, ∀ y ∈ (seq (n + 1)).2.1,
      (if c n then G.Adj (x n) y else ¬ G.Adj (x n) y) :=
    fun n => (step (seq n)).2.2.2.2.2.2
  have hseq_mono : ∀ m n, m ≤ n → (seq n).2.1 ⊆ (seq m).2.1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ((hseq_sub _).trans sdiff_subset).trans ih
  have hx_in_next : ∀ m n, m < n → x n ∈ (seq (m + 1)).2.1 :=
    fun m n hmn => hseq_mono (m + 1) n hmn (hx_mem n)
  have hx_inj : Function.Injective x := by
    intro m n hmn
    rcases lt_trichotomy m n with h | rfl | h
    · exfalso
      have h1 := hseq_mono (m + 1) n h (hx_mem n)
      have h2 := hseq_sub m h1
      exact h2.2 (by simp [x, hmn])
    · rfl
    · exfalso
      have h1 := hseq_mono (n + 1) m h (hx_mem m)
      have h2 := hseq_sub n h1
      exact h2.2 (by simp [x, hmn])
  by_cases h_true : ({n : ℕ | c n = true}).Infinite
  · left
    let idx : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | c n = true})
    have h_mono : StrictMono idx := Nat.nth_strictMono h_true
    have h_mem : ∀ k, c (idx k) = true := fun k => Nat.nth_mem_of_infinite h_true k
    refine ⟨⟨x ∘ idx, hx_inj.comp h_mono.injective⟩, fun i j hij => ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have h1 := h_adj_step (idx i) (x (idx j)) (hx_in_next _ _ (h_mono h))
      simpa [h_mem i] using h1
    · have h1 := h_adj_step (idx j) (x (idx i)) (hx_in_next _ _ (h_mono h))
      exact (by simpa [h_mem j] using h1 : G.Adj (x (idx j)) (x (idx i))).symm
  · right
    have h_false : ({n : ℕ | c n = false}).Infinite := by
      have h_eq : (Set.univ : Set ℕ) = {n | c n = true} ∪ {n | c n = false} := by
        ext n; cases c n <;> simp
      have h_u : ({n : ℕ | c n = true} ∪ {n | c n = false}).Infinite := h_eq ▸ infinite_univ
      exact (infinite_union.mp h_u).resolve_left h_true
    let idx : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | c n = false})
    have h_mono : StrictMono idx := Nat.nth_strictMono h_false
    have h_mem : ∀ k, c (idx k) = false := fun k => Nat.nth_mem_of_infinite h_false k
    refine ⟨⟨x ∘ idx, hx_inj.comp h_mono.injective⟩, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rcases lt_trichotomy i j with h | rfl | h
    · have h1 := h_adj_step (idx i) (x (idx j)) (hx_in_next _ _ (h_mono h))
      simpa [h_mem i] using h1
    · exact G.loopless.irrefl _
    · have h1 := h_adj_step (idx j) (x (idx i)) (hx_in_next _ _ (h_mono h))
      intro hadj
      exact (by simpa [h_mem j] using h1 : ¬ G.Adj (x (idx j)) (x (idx i))) hadj.symm

end InfiniteRamsey

section RegularAndSingular

/-- **Erdős–Dushnik–Miller theorem (regular cardinal case)**:
if `#α` is an infinite regular cardinal, every graph on `α` contains either
an infinite clique or an independent set of cardinality `#α`. -/
theorem erdos_dushnik_miller_regular {α : Type*} (hreg : (#α).IsRegular) (G : SimpleGraph α) :
    (∃ f : ℕ ↪ α, IsInfClique G f) ∨ (∃ S : Set α, #S = #α ∧ IsIndepSet G S) := by
  classical
  by_cases h_clique : ∃ f : ℕ ↪ α, IsInfClique G f
  · exact Or.inl h_clique
  right
  have h_not_dense : ¬ ∀ A : Set α, #A = #α → ∃ x ∈ A, #{y ∈ A | G.Adj x y} = #α :=
    fun h => h_clique (infinite_clique_of_forall_deg_eq rfl h)
  push Not at h_not_dense
  obtain ⟨A, hA_card, hA_deg⟩ := h_not_dense
  have hA_deg_lt : ∀ x ∈ A, #{y ∈ A | G.Adj x y} < #α := fun x hx =>
    lt_of_le_of_ne ((mk_le_mk_of_subset fun _ (hy : _ ∈ {y ∈ A | G.Adj x y}) => hy.1).trans_eq hA_card)
      (hA_deg x hx)
  let T := (#α).ord.ToType
  have hT_card : #T = #α := by simp [T]
  have hT_type : (#α).ord = Ordinal.type (· < · : T → T → Prop) := by simp [T]
  have hT_ord : ord #T = Ordinal.type (· < · : T → T → Prop) := by simp [T]
  have h_stepReg : ∀ (o : T) (rec : ∀ j : T, j < o → A),
      ∃ x : A, ∀ j : Set.Iio o, x ≠ rec j.1 j.2 ∧ ¬ G.Adj (rec j.1 j.2).1 x.1 := by
    intro o rec
    let used : Set A := Set.range fun j : Set.Iio o => rec j.1 j.2
    let bad : Set A := used ∪ ⋃ j : Set.Iio o, {y : A | G.Adj (rec j.1 j.2).1 y.1}
    have h_iio_card : #(Set.Iio o) < #α := (mk_Iio_lt o hT_ord).trans_eq hT_card
    have h_used_lt : #used < #α := mk_range_le.trans_lt h_iio_card
    have h_adj_lt : ∀ j : Set.Iio o, #{y : A | G.Adj (rec j.1 j.2).1 y.1} < #α := by
      intro j
      have h_sub_eq : #{y : A | G.Adj (rec j.1 j.2).1 y.1} = #{y ∈ A | G.Adj (rec j.1 j.2).1 y} :=
        mk_congr ⟨fun y => ⟨y.1.1, y.1.2, y.2⟩, fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
          fun _ => rfl, fun _ => rfl⟩
      rw [h_sub_eq]
      exact hA_deg_lt _ (rec j.1 j.2).2
    have h_union_lt : #(⋃ j : Set.Iio o, {y : A | G.Adj (rec j.1 j.2).1 y.1}) < #α :=
      (card_iUnion_lt_iff_forall_of_isRegular hreg h_iio_card).mpr h_adj_lt
    have h_bad_lt : #bad < #α :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt hreg.aleph0_le h_used_lt h_union_lt)
    have h_diff_ne : (Set.univ \ bad : Set A).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at h_empty
      have h_le : #A ≤ #bad := by simpa using mk_le_mk_of_subset h_empty
      exact not_lt_of_ge (hA_card ▸ h_le) h_bad_lt
    obtain ⟨x, hx⟩ := h_diff_ne
    refine ⟨x, ?_⟩
    simp only [mem_sdiff, mem_univ, true_and] at hx
    intro j
    exact ⟨fun heq => hx (Or.inl ⟨j, heq.symm⟩), fun hadj => hx (Or.inr (mem_iUnion.mpr ⟨j, hadj⟩))⟩
  let seq : T → A := WellFounded.fix wellFounded_lt fun o rec => Classical.choose (h_stepReg o rec)
  have h_seq_spec : ∀ o : T, ∀ j : Set.Iio o, seq o ≠ seq j.1 ∧ ¬ G.Adj (seq j.1).1 (seq o).1 := by
    intro o j
    have h_fix : seq o = Classical.choose (h_stepReg o (fun j _ => seq j)) :=
      WellFounded.fix_eq wellFounded_lt _ o
    rw [h_fix]
    exact Classical.choose_spec (h_stepReg o (fun j _ => seq j)) j
  let f_dom : T → α := fun i => (seq i).1
  have hf_inj : Function.Injective f_dom := by
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exfalso; exact (h_seq_spec j ⟨i, h⟩).1 (Subtype.ext hij.symm)
    · rfl
    · exfalso; exact (h_seq_spec i ⟨j, h⟩).1 (Subtype.ext hij)
  refine ⟨Set.range f_dom, ?_, ?_⟩
  · rw [mk_range_eq f_dom hf_inj, hT_card]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact (h_seq_spec j ⟨i, h⟩).2
    · exact G.loopless.irrefl _
    · intro hadj; exact (h_seq_spec i ⟨j, h⟩).2 hadj.symm

/-- **Erdős–Dushnik–Miller theorem (singular cardinal case)**:
if `#α` is a singular cardinal, every graph on `α` contains either
an infinite clique or an independent set of cardinality `#α`. -/
theorem erdos_dushnik_miller_singular {α : Type*} (hsing : (#α).IsSingular) (G : SimpleGraph α) :
    (∃ f : ℕ ↪ α, IsInfClique G f) ∨ (∃ S : Set α, #S = #α ∧ IsIndepSet G S) := by
  classical
  by_cases h_clique : ∃ f : ℕ ↪ α, IsInfClique G f
  · exact Or.inl h_clique
  right
  set κ := #α
  have hκ_aleph0 : ℵ₀ < κ :=
    hsing.aleph0_le.lt_of_ne (fun h => not_isSingular_aleph0 (h ▸ hsing))
  have h_not_dense : ¬ ∀ A : Set α, #A = κ → ∃ x ∈ A, #{y ∈ A | G.Adj x y} = κ :=
    fun h => h_clique (infinite_clique_of_forall_deg_eq rfl h)
  push Not at h_not_dense
  obtain ⟨A, hA_card, hA_deg⟩ := h_not_dense
  have hA_deg_lt : ∀ x ∈ A, #{y ∈ A | G.Adj x y} < κ := fun x hx =>
    lt_of_le_of_ne ((mk_le_mk_of_subset fun _ (hy : _ ∈ {y ∈ A | G.Adj x y}) => hy.1).trans_eq hA_card)
      (hA_deg x hx)
  obtain ⟨s, hs_cof, hs_type⟩ := Ordinal.exists_ord_cof_eq κ.ord.ToType
  have h_cof_lt : κ.ord.cof < κ := hsing.cof_ord_lt
  have h_cof_eq : Order.cof κ.ord.ToType = κ.ord.cof := Ordinal.cof_toType κ.ord
  have hs_card : #s = κ.ord.cof := by
    have h1 := congr_arg Ordinal.card hs_type
    rw [Ordinal.card_type, card_ord, h_cof_eq] at h1
    exact h1
  have hs_ord : ord #s = Ordinal.type (· < · : s → s → Prop) := by rw [hs_card, hs_type, h_cof_eq]
  have h_κ_ord_pos : 0 < κ.ord := ord_pos.mpr hsing.pos
  have hT_ne : Nonempty κ.ord.ToType := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : #κ.ord.ToType = 0 := mk_eq_zero _
    rw [mk_toType, card_ord] at h0
    exact hsing.pos.ne' h0
  have hs_ne : Nonempty s := by
    obtain ⟨y, hy, _⟩ := hs_cof (Classical.arbitrary κ.ord.ToType)
    exact ⟨⟨y, hy⟩⟩
  let idxCard : κ.ord.ToType → Cardinal := fun x =>
    (Ordinal.typein (α := κ.ord.ToType) (· < ·) x).card
  have h_idx_lt : ∀ x : κ.ord.ToType, idxCard x < κ := fun x =>
    lt_ord.mp (Ordinal.typein_lt_self x)
  let μ : s → Cardinal := fun i => Order.succ (max ℵ₀ (idxCard i.1))
  have hμ_reg : ∀ i : s, (μ i).IsRegular := fun i => isRegular_succ (le_max_left _ _)
  have hμ_lt : ∀ i : s, μ i < κ := fun i =>
    hsing.isSuccLimit.succ_lt (max_lt hκ_aleph0 (h_idx_lt i.1))
  have h_exists_ge : ∀ ν : Cardinal, ν < κ → ∃ i : s, ν < μ i := by
    intro ν hν
    let x₀ : κ.ord.ToType := Ordinal.enum (α := κ.ord.ToType) (· < ·) ⟨ν.ord, by simpa using ord_lt_ord.mpr hν⟩
    obtain ⟨y, hy_mem, hy_le⟩ := hs_cof x₀
    refine ⟨⟨y, hy_mem⟩, ?_⟩
    have h_typein_le : ν.ord ≤ Ordinal.typein (α := κ.ord.ToType) (· < ·) y := by
      have h1 : Ordinal.typein (α := κ.ord.ToType) (· < ·) x₀ = ν.ord := by
        simp [x₀]
      rw [← h1]
      exact (Ordinal.typein_le_typein (· < ·)).mpr (not_lt_of_ge hy_le)
    have h_card_le : ν ≤ idxCard y := by
      simpa [idxCard] using Ordinal.card_le_card h_typein_le
    exact lt_of_le_of_lt h_card_le ((le_max_right _ _).trans_lt (Order.lt_succ _))
  have hμ_sup : ⨆ i : s, μ i = κ := by
    refine le_antisymm (ciSup_le fun i => (hμ_lt i).le) ?_
    by_contra h_lt
    push Not at h_lt
    obtain ⟨i, hi⟩ := h_exists_ge (⨆ i : s, μ i) h_lt
    exact hi.not_ge (le_ciSup bddAbove_of_small i)
  let D : s → Set α := fun i => {x ∈ A | #{y ∈ A | G.Adj x y} ≤ μ i}
  have hA_eq_union : A = ⋃ i : s, D i := by
    ext x
    simp only [D, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := h_exists_ge #{y ∈ A | G.Adj x y} (hA_deg_lt x hx)
      exact ⟨i, hx, hi.le⟩
    · rintro ⟨_, hx, _⟩; exact hx
  have h_dense_step : ∀ (R : Set α), R ⊆ A → #R = κ → ∀ i : s, ∃ j : s, μ i ≤ #(R ∩ D j : Set α) := by
    intro R hRA hR i
    by_contra h_all
    push Not at h_all
    have hR_eq : R = ⋃ j : s, (R ∩ D j) := by
      ext x
      simp only [mem_iUnion, mem_inter_iff]
      constructor
      · intro hx
        have hxA : x ∈ A := hRA hx
        rw [hA_eq_union] at hxA
        obtain ⟨j, hj⟩ := mem_iUnion.mp hxA
        exact ⟨j, hx, hj⟩
      · rintro ⟨_, hx, _⟩; exact hx
    have hR_le : #R ≤ #s * μ i := by
      rw [hR_eq]
      calc #(⋃ j : s, (R ∩ D j))
          ≤ #s * ⨆ j : s, #(R ∩ D j : Set α) := mk_iUnion_le _
        _ ≤ #s * μ i := by gcongr; exact ciSup_le fun j => (h_all j).le
    have h_lt : #s * μ i < κ := by
      rw [hs_card]
      exact mul_lt_of_lt hsing.aleph0_le h_cof_lt (hμ_lt i)
    exact not_lt_of_ge (hR.symm.trans_le hR_le) h_lt
  have hs_iio_lt : ∀ i : s, #(Set.Iio i) < κ.ord.cof := fun i =>
    (mk_Iio_lt i hs_ord).trans_eq hs_card
  let F (i : s) (rec : ∀ z : s, z < i → Σ' (j : s) (I : Set α), I ⊆ A ∩ D j ∧ #I = μ z ∧ IsIndepSet G I) :
      Σ' (j : s) (I : Set α), I ⊆ A ∩ D j ∧ #I = μ i ∧ IsIndepSet G I ∧
        ∀ z : Set.Iio i, ∀ x ∈ I, ∀ y ∈ (rec z.1 z.2).2.1, ¬ G.Adj y x :=
    let prev : Set α := ⋃ z : Set.Iio i, (rec z.1 z.2).2.1 ∪ ⋃ x ∈ (rec z.1 z.2).2.1, {y ∈ A | G.Adj x y}
    have h_piece_lt : ∀ z : Set.Iio i,
        #((rec z.1 z.2).2.1 ∪ ⋃ x ∈ (rec z.1 z.2).2.1, {y ∈ A | G.Adj x y} : Set α) < κ := by
      intro z
      set jz := (rec z.1 z.2).1
      set Iz := (rec z.1 z.2).2.1
      have hIz_sub : Iz ⊆ A ∩ D jz := (rec z.1 z.2).2.2.1
      have hIz_card : #Iz = μ z.1 := (rec z.1 z.2).2.2.2.1
      have hIz_lt : #Iz < κ := hIz_card ▸ hμ_lt z.1
      have h_nbr_lt : #(⋃ x ∈ Iz, {y ∈ A | G.Adj x y} : Set α) < κ := by
        have hIz_ne : Nonempty Iz := by
          by_contra h
          rw [not_nonempty_iff] at h
          have h0 : #Iz = 0 := mk_eq_zero _
          rw [hIz_card] at h0
          exact (hμ_reg z.1).pos.ne' h0
        have h_le : #(⋃ x ∈ Iz, {y ∈ A | G.Adj x y} : Set α) ≤ #Iz * μ jz :=
          (mk_biUnion_le (fun x => {y ∈ A | G.Adj x y}) Iz).trans
            (mul_le_mul_of_nonneg_left (ciSup_le fun x => (hIz_sub x.2).2.2) bot_le)
        exact h_le.trans_lt (mul_lt_of_lt hsing.aleph0_le hIz_lt (hμ_lt jz))
      exact (mk_union_le _ _).trans_lt (add_lt_of_lt hsing.aleph0_le hIz_lt h_nbr_lt)
    have h_sup_lt : (⨆ z : Set.Iio i,
        #((rec z.1 z.2).2.1 ∪ ⋃ x ∈ (rec z.1 z.2).2.1, {y ∈ A | G.Adj x y} : Set α)) < κ :=
      iSup_lt_of_lt_cof_ord (hs_iio_lt i) h_piece_lt
    have h_prev_lt : #prev < κ := by
      have h_le : #prev ≤ #(Set.Iio i) * ⨆ z : Set.Iio i,
          #((rec z.1 z.2).2.1 ∪ ⋃ x ∈ (rec z.1 z.2).2.1, {y ∈ A | G.Adj x y} : Set α) :=
        mk_iUnion_le _
      exact h_le.trans_lt (mul_lt_of_lt hsing.aleph0_le ((hs_iio_lt i).trans h_cof_lt) h_sup_lt)
    let R : Set α := A \ prev
    have hR_card : #R = κ := mk_diff_eq_of_lt hsing.aleph0_le hA_card h_prev_lt
    have h_exists_j := h_dense_step R sdiff_subset hR_card i
    let j : s := Classical.choose h_exists_j
    have hj_le : μ i ≤ #(R ∩ D j : Set α) := Classical.choose_spec h_exists_j
    have h_exists_sub : ∃ S₀ : Set α, S₀ ⊆ R ∩ D j ∧ #S₀ = μ i :=
      Cardinal.le_mk_iff_exists_subset.mp hj_le
    let S₀ : Set α := Classical.choose h_exists_sub
    have hS₀_sub : S₀ ⊆ R ∩ D j := (Classical.choose_spec h_exists_sub).1
    have hS₀_card : #S₀ = μ i := (Classical.choose_spec h_exists_sub).2
    have h_reg_S₀ : (#S₀).IsRegular := hS₀_card ▸ hμ_reg i
    let G₀ : SimpleGraph S₀ := {
      Adj := fun x y => G.Adj x.1 y.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩ }
    have h_no_clique_S₀ : ¬ ∃ f : ℕ ↪ S₀, IsInfClique G₀ f := by
      rintro ⟨f, hf⟩
      exact h_clique ⟨⟨fun n => (f n).1, Subtype.val_injective.comp f.injective⟩,
        fun a b hab => hf a b hab⟩
    have h_indep_S₀ : ∃ I' : Set S₀, #I' = #S₀ ∧ IsIndepSet G₀ I' :=
      (erdos_dushnik_miller_regular h_reg_S₀ G₀).resolve_left h_no_clique_S₀
    let I' : Set S₀ := Classical.choose h_indep_S₀
    have hI'_spec := Classical.choose_spec h_indep_S₀
    let I : Set α := Subtype.val '' I'
    have hI_sub_S₀ : I ⊆ S₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hI_sub_R : I ⊆ R := hI_sub_S₀.trans (hS₀_sub.trans inter_subset_left)
    have hI_sub_Dj : I ⊆ D j := hI_sub_S₀.trans (hS₀_sub.trans inter_subset_right)
    have hI_sub : I ⊆ A ∩ D j := subset_inter (hI_sub_R.trans sdiff_subset) hI_sub_Dj
    have hI_card : #I = μ i := by
      rw [mk_image_eq Subtype.val_injective, hI'_spec.1, hS₀_card]
    have hI_indep : IsIndepSet G I := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hI'_spec.2 x hx y hy
    ⟨j, I, hI_sub, hI_card, hI_indep, fun z x hx y hy hadj =>
      (hI_sub_R hx).2 (mem_iUnion.mpr ⟨z, Or.inr (mem_biUnion hy ⟨(hI_sub_R hx).1, hadj⟩)⟩)⟩
  let F₀ : (i : s) → (∀ z : s, z < i → Σ' (j : s) (I : Set α), I ⊆ A ∩ D j ∧ #I = μ z ∧ IsIndepSet G I) →
      Σ' (j : s) (I : Set α), I ⊆ A ∩ D j ∧ #I = μ i ∧ IsIndepSet G I := fun i rec =>
    let r := F i rec
    ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1⟩
  let stepRec := WellFounded.fix wellFounded_lt F₀
  let I_set : s → Set α := fun i => (stepRec i).2.1
  have hI_card : ∀ i : s, #(I_set i) = μ i := fun i => (stepRec i).2.2.2.1
  have hI_indep : ∀ i : s, IsIndepSet G (I_set i) := fun i => (stepRec i).2.2.2.2
  have hI_sub_A : ∀ i : s, I_set i ⊆ A := fun i => (stepRec i).2.2.1.trans inter_subset_left
  have hI_disj_prev : ∀ i z : s, z < i → ∀ x ∈ I_set i, ∀ y ∈ I_set z, ¬ G.Adj y x := by
    intro i z hzi x hx y hy
    have h_fix : stepRec i = F₀ i (fun z _ => stepRec z) := WellFounded.fix_eq wellFounded_lt F₀ i
    have h_eq_set : I_set i = (F i (fun z _ => stepRec z)).2.1 := congrArg (fun p => p.2.1) h_fix
    rw [h_eq_set] at hx
    exact (F i (fun z _ => stepRec z)).2.2.2.2.2 ⟨z, hzi⟩ x hx y hy
  refine ⟨⋃ i : s, I_set i, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · exact (mk_le_mk_of_subset (iUnion_subset hI_sub_A)).trans_eq hA_card
    · exact hμ_sup.symm.trans_le
        (ciSup_le fun i => (hI_card i).symm.trans_le (mk_le_mk_of_subset (subset_iUnion _ i)))
  · rintro x ⟨_, ⟨i, rfl⟩, hx⟩ y ⟨_, ⟨k, rfl⟩, hy⟩
    rcases lt_trichotomy i k with hik | rfl | hki
    · exact hI_disj_prev k i hik y hy x hx
    · exact hI_indep i x hx y hy
    · exact fun hadj => hI_disj_prev i k hki x hx y hy hadj.symm

/-- **Erdős–Dushnik–Miller theorem** (`κ → (κ, ω)²`):
for every infinite type `α` and every simple graph `G : SimpleGraph α`,
either `G` contains an infinite clique or `G` contains an independent set of cardinality `#α`. -/
theorem erdos_dushnik_miller {α : Type*} [Infinite α] (G : SimpleGraph α) :
    (∃ f : ℕ ↪ α, IsInfClique G f) ∨ (∃ S : Set α, #S = #α ∧ IsIndepSet G S) := by
  rcases isRegular_or_isSingular (aleph0_le_mk α) with hreg | hsing
  · exact erdos_dushnik_miller_regular hreg G
  · exact erdos_dushnik_miller_singular hsing G

end RegularAndSingular

end ErdosDushnikMiller
