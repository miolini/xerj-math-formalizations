module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Tactic.Common

/-!
# Steinitz Exchange Theorem

This file formalizes the **Steinitz exchange theorem** (`Q2338929`) in both its abstract
matroid / closure-operator form and its concrete linear-algebraic form over an arbitrary
division ring.

## Main Definitions and Results

* `ExchangeTheorem.SteinitzClosure`: an abstract closure operator satisfying extensivity,
  monotonicity, idempotence, and the Steinitz-MacLane exchange property.
* `ExchangeTheorem.steinitz_exchange_closure`: for any finite independent set `L` and finite
  spanning set `S` in a `SteinitzClosure`, `L.card ≤ S.card` and there exists `S' ⊆ S` with
  `S'.card = S.card - L.card`, `Disjoint L S'`, and `L ∪ S'` spanning.
* `ExchangeTheorem.vectorSpaceClosure`: the `SteinitzClosure` induced by `Submodule.span K`
  on any module `V` over a division ring `K`.
* `ExchangeTheorem.steinitz_exchange`: the **Steinitz exchange theorem** for vector spaces
  over a division ring `K`: given a linearly independent finite set `L : Finset V` and a
  finite spanning set `S : Finset V` (`Submodule.span K (S : Set V) = ⊤`), we have
  `L.card ≤ S.card` and there exists `S' ⊆ S` with `S'.card = S.card - L.card`,
  `Disjoint L S'`, and `Submodule.span K ((L ∪ S') : Set V) = ⊤`.
-/

public section

namespace ExchangeTheorem

/-- An abstract Steinitz-MacLane closure operator on a type `α`. -/
structure SteinitzClosure (α : Type*) where
  cl : Set α → Set α
  subset_cl : ∀ A : Set α, A ⊆ cl A
  cl_mono : ∀ {A B : Set α}, A ⊆ B → cl A ⊆ cl B
  cl_cl : ∀ A : Set α, cl (cl A) ⊆ cl A
  exchange : ∀ {A : Set α} {x y : α}, x ∈ cl (insert y A) → x ∉ cl A → y ∈ cl (insert x A)

namespace SteinitzClosure

variable {α : Type*} (C : SteinitzClosure α)

/-- A set `A` is independent with respect to `C` if no element of `A` lies in the closure
of the remaining elements. -/
def IsIndependent (A : Set α) : Prop :=
  ∀ x ∈ A, x ∉ C.cl (A \ {x})

/-- A set `A` is spanning with respect to `C` if its closure is `Set.univ`. -/
def IsSpanning (A : Set α) : Prop :=
  C.cl A = Set.univ

lemma IsIndependent.subset {A B : Set α} (hB : C.IsIndependent B) (hAB : A ⊆ B) :
    C.IsIndependent A := by
  intro x hx hmem
  apply hB x (hAB hx)
  exact C.cl_mono (Set.sdiff_subset_sdiff_left hAB) hmem

lemma cl_insert_subset_cl_of_mem_cl {A B : Set α} {y : α} (hy : y ∈ C.cl B) (hAB : A ⊆ C.cl B) :
    C.cl (insert y A) ⊆ C.cl B := by
  refine (C.cl_mono ?_).trans (C.cl_cl B)
  intro z hz
  rcases hz with rfl | hzA
  · exact hy
  · exact hAB hzA

private lemma exists_minimal_exchange [DecidableEq α] {A : Set α} {x : α}
    (hx_not : x ∉ C.cl A) :
    ∀ T : Finset α, x ∈ C.cl (A ∪ (T : Set α)) →
      ∃ y ∈ T, y ∈ C.cl (insert x (A ∪ ((T.erase y : Finset α) : Set α))) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hxT
    by_cases hT : T = ∅
    · subst hT
      simp only [Finset.coe_empty, Set.union_empty] at hxT
      exact False.elim (hx_not hxT)
    · obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.mp hT
      by_cases hx_erase : x ∈ C.cl (A ∪ ((T.erase y : Finset α) : Set α))
      · obtain ⟨z, hz, hz_cl⟩ := ih (T.erase y) (Finset.erase_ssubset hy) hx_erase
        refine ⟨z, Finset.erase_subset y T hz, ?_⟩
        refine C.cl_mono ?_ hz_cl
        intro w hw
        rcases hw with rfl | hw'
        · exact Set.mem_insert _ _
        · refine Set.mem_insert_of_mem _ ?_
          rcases hw' with hwA | hwT
          · exact Or.inl hwA
          · right
            simp only [Finset.mem_coe, Finset.mem_erase] at hwT ⊢
            exact ⟨hwT.1, hwT.2.2⟩
      · refine ⟨y, hy, C.exchange ?_ hx_erase⟩
        refine C.cl_mono ?_ hxT
        intro w hw
        rcases hw with hwA | hwT
        · exact Set.mem_insert_of_mem _ (Or.inl hwA)
        · simp only [Finset.mem_coe] at hwT
          by_cases hwy : w = y
          · subst hwy
            exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwy, hwT⟩)))

/-- **Abstract Steinitz Exchange Theorem**:
For any finite independent set `L` and finite spanning set `S` in a `SteinitzClosure`,
`L.card ≤ S.card` and there exists `S' ⊆ S` with `S'.card = S.card - L.card`,
`Disjoint L S'`, and `L ∪ S'` spanning. -/
theorem steinitz_exchange_closure [DecidableEq α] {L S : Finset α}
    (hL : C.IsIndependent (L : Set α)) (hS : C.IsSpanning (S : Set α)) :
    L.card ≤ S.card ∧
      ∃ S' ⊆ S, S'.card = S.card - L.card ∧ Disjoint L S' ∧
        C.IsSpanning ((L ∪ S' : Finset α) : Set α) := by
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨Nat.zero_le _, S, Finset.Subset.rfl, by simp, Finset.disjoint_empty_left S, ?_⟩
    simpa using hS
  | @insert x L₀ hx ih =>
    have hL₀ : C.IsIndependent (L₀ : Set α) :=
      IsIndependent.subset C hL (Finset.coe_subset.mpr (Finset.subset_insert x L₀))
    obtain ⟨hcard₀, S', hS'S, hS'card, hdisj₀, hspan₀⟩ := ih hL₀
    by_cases hxS' : x ∈ S'
    · have hpos : 1 ≤ S'.card := Finset.one_le_card.mpr ⟨x, hxS'⟩
      have hcard : (insert x L₀).card ≤ S.card := by
        rw [Finset.card_insert_of_notMem hx]
        omega
      refine ⟨hcard, S'.erase x, (Finset.erase_subset x S').trans hS'S, ?_, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hxS', Finset.card_insert_of_notMem hx]
        omega
      · rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase x S', Finset.disjoint_of_subset_right (Finset.erase_subset x S') hdisj₀⟩
      · have heq : ((insert x L₀ ∪ S'.erase x : Finset α) : Set α) = ((L₀ ∪ S' : Finset α) : Set α) := by
          ext z
          simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_erase, Set.mem_union,
            Set.mem_insert_iff, Finset.mem_coe, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ((rfl | hz) | ⟨hz, _⟩)
            · exact Or.inr hxS'
            · exact Or.inl hz
            · exact Or.inr hz
          · rintro (hz | hz)
            · exact Or.inl (Or.inr hz)
            · by_cases hzx : z = x
              · subst hzx
                exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨hz, hzx⟩
        rw [IsSpanning, heq]
        exact hspan₀
    · have hx_not : x ∉ C.cl (L₀ : Set α) := by
        have hmem : x ∈ ((insert x L₀ : Finset α) : Set α) := Finset.mem_coe.mpr (Finset.mem_insert_self x L₀)
        have hind := hL x hmem
        have hdiff : ((insert x L₀ : Finset α) : Set α) \ {x} = (L₀ : Set α) := by
          ext z
          simp [hx]
        rwa [hdiff] at hind
      have hx_span : x ∈ C.cl ((L₀ : Set α) ∪ (S' : Set α)) := by
        rw [← Finset.coe_union, hspan₀]
        trivial
      obtain ⟨y, hyS', hy_cl⟩ := C.exists_minimal_exchange hx_not S' hx_span
      have hpos : 1 ≤ S'.card := Finset.one_le_card.mpr ⟨y, hyS'⟩
      have hcard : (insert x L₀).card ≤ S.card := by
        rw [Finset.card_insert_of_notMem hx]
        omega
      refine ⟨hcard, S'.erase y, (Finset.erase_subset y S').trans hS'S, ?_, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hyS', Finset.card_insert_of_notMem hx]
        omega
      · rw [Finset.disjoint_insert_left]
        exact ⟨fun hmem => hxS' (Finset.erase_subset y S' hmem),
          Finset.disjoint_of_subset_right (Finset.erase_subset y S') hdisj₀⟩
      · unfold IsSpanning
        rw [Set.eq_univ_iff_forall]
        intro z
        have hz₀ : z ∈ C.cl ((L₀ : Set α) ∪ (S' : Set α)) := by
          rw [← Finset.coe_union, hspan₀]
          trivial
        have hsub : (L₀ : Set α) ∪ (S' : Set α) ⊆
            C.cl ((insert x L₀ ∪ S'.erase y : Finset α) : Set α) := by
          intro w hw
          rcases hw with hwL | hwS'
          · exact C.subset_cl _ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_insert_of_mem hwL)))
          · by_cases hwy : w = y
            · subst hwy
              refine C.cl_mono ?_ hy_cl
              intro u hu
              rcases hu with rfl | hu'
              · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_insert_self u L₀))
              · rcases hu' with huL | huS
                · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_insert_of_mem huL))
                · exact Finset.mem_coe.mpr (Finset.mem_union_right _ huS)
            · exact C.subset_cl _ (Finset.mem_coe.mpr
                (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwy, hwS'⟩)))
        exact C.cl_cl _ (C.cl_mono hsub hz₀)

end SteinitzClosure

section VectorSpace

variable (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The `SteinitzClosure` on a vector space `V` over a division ring `K` given by
`Submodule.span K`. -/
def vectorSpaceClosure : SteinitzClosure V where
  cl A := (Submodule.span K A : Set V)
  subset_cl _ := Submodule.subset_span
  cl_mono h := Submodule.span_mono h
  cl_cl _ := Submodule.span_le.mpr fun _ h => h
  exchange {A x y} hxy hx := by
    rw [SetLike.mem_coe, Submodule.mem_span_insert] at hxy
    rcases hxy with ⟨c, a, ha, rfl⟩
    have hc : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul, zero_add] at hx
      exact hx ha
    have hy : y = c⁻¹ • (c • y + a) + (-c⁻¹) • a := by
      simp [smul_add, smul_smul, inv_mul_cancel₀ hc, add_assoc]
    have hy_mem : c⁻¹ • (c • y + a) + (-c⁻¹) • a ∈ Submodule.span K (insert (c • y + a) A) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.span_mono (Set.subset_insert _ _) ha))
    rwa [← hy] at hy_mem

lemma vectorSpaceClosure_isIndependent {L : Set V}
    (hL : LinearIndependent K (fun x : L => (x : V))) :
    (vectorSpaceClosure K).IsIndependent L := by
  intro x hx hmem
  have h1 : x ∉ Submodule.span K (L \ {x}) := by
    have hnot := hL.notMem_span ⟨x, hx⟩
    have himg : (fun y : L => (y : V)) '' ({⟨x, hx⟩}ᶜ : Set L) = L \ {x} := by
      ext z
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.exists,
        Subtype.mk.injEq, Set.mem_sdiff]
      constructor
      · rintro ⟨w, hw, hne, rfl⟩
        exact ⟨hw, hne⟩
      · rintro ⟨hz, hzx⟩
        exact ⟨z, hz, hzx, rfl⟩
    rwa [himg] at hnot
  exact h1 hmem

/-- **Steinitz Exchange Theorem (Vector Spaces)**:
Given a linearly independent finite set `L : Finset V` and a finite spanning set `S : Finset V`
over any division ring `K`, we have `L.card ≤ S.card` and there exists a subset `S' ⊆ S` with
`S'.card = S.card - L.card`, `Disjoint L S'`, and `Submodule.span K ((L ∪ S') : Set V) = ⊤`. -/
theorem steinitz_exchange [DecidableEq V] {L S : Finset V}
    (hL : LinearIndependent K (fun x : (L : Set V) => (x : V)))
    (hS : Submodule.span K (S : Set V) = ⊤) :
    L.card ≤ S.card ∧
      ∃ S' ⊆ S, S'.card = S.card - L.card ∧ Disjoint L S' ∧
        Submodule.span K ((L ∪ S' : Finset V) : Set V) = ⊤ := by
  have hLi : (vectorSpaceClosure K).IsIndependent (L : Set V) :=
    vectorSpaceClosure_isIndependent K hL
  have hSs : (vectorSpaceClosure K).IsSpanning (S : Set V) := by
    unfold SteinitzClosure.IsSpanning vectorSpaceClosure
    simp [hS]
  obtain ⟨hcard, S', hS'S, hS'card, hdisj, hspan⟩ :=
    (vectorSpaceClosure K).steinitz_exchange_closure hLi hSs
  refine ⟨hcard, S', hS'S, hS'card, hdisj, ?_⟩
  unfold SteinitzClosure.IsSpanning vectorSpaceClosure at hspan
  exact SetLike.coe_injective hspan

end VectorSpace

end ExchangeTheorem
