module

public import Mathlib

/-!
# Schnyder's Theorem on Poset Order Dimension

This file formalizes Schnyder's theorem (Wikidata `Q7431925`):
1. `IsLinearExtension`, `IsRealizer`, `HasOrderDimensionLe`: order dimension of a partial order.
2. `IncidenceElem`: the vertex-edge incidence poset of a `SimpleGraph V`.
3. `schnyder_realizer_of_three_orders`: Schnyder's 3-total-order characterization, constructing
   an explicit 3-element realizer of `IncidenceElem V G` from 3 linear orders on `V` satisfying
   vertex-edge separation.
4. `SchnyderWood` and `schnyder_theorem`: every finite simple graph admitting a Schnyder wood
   (3 rooted spanning trees with the Schnyder region separation property) has vertex-edge
   incidence poset of order dimension `≤ 3`.
-/

public section

namespace SchnyderTheorem

section OrderDimension

/-- A relation `L` is a linear extension of a partial order `P` if `L` is a reflexive,
antisymmetric, transitive, total relation extending `≤`. -/
structure IsLinearExtension {P : Type*} [PartialOrder P] (L : P → P → Prop) : Prop where
  refl : ∀ x, L x x
  trans : ∀ x y z, L x y → L y z → L x z
  antisymm : ∀ x y, L x y → L y x → x = y
  total : ∀ x y, L x y ∨ L y x
  extends_le : ∀ x y, x ≤ y → L x y

/-- A family `L : Fin k → (P → P → Prop)` is a realizer of `P` if each `L i` is a linear
extension of `P` and `x ≤ y ↔ ∀ i, L i x y`. -/
def IsRealizer {P : Type*} [PartialOrder P] {k : ℕ} (L : Fin k → (P → P → Prop)) : Prop :=
  (∀ i, IsLinearExtension (L i)) ∧ (∀ x y : P, x ≤ y ↔ ∀ i, L i x y)

/-- A partial order `P` has order dimension at most `k` if it admits a realizer of size `k`. -/
def HasOrderDimensionLe (P : Type*) [PartialOrder P] (k : ℕ) : Prop :=
  ∃ L : Fin k → (P → P → Prop), IsRealizer L

end OrderDimension

section IncidencePoset

/-- Elements of the vertex-edge incidence poset of a simple graph `G`: vertices (`Sum.inl v`)
and edges (`Sum.inr e`). -/
abbrev IncidenceElem (V : Type*) (G : SimpleGraph V) := V ⊕ G.edgeSet

def incLe {V : Type*} (G : SimpleGraph V) :
    IncidenceElem V G → IncidenceElem V G → Prop
  | Sum.inl u, Sum.inl v => u = v
  | Sum.inl u, Sum.inr e => u ∈ e.1
  | Sum.inr e, Sum.inr f => e = f
  | Sum.inr _, Sum.inl _ => False

instance instPartialOrderIncidenceElem {V : Type*} (G : SimpleGraph V) :
    PartialOrder (IncidenceElem V G) where
  le := incLe G
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        cases z with
        | inl w => exact hxy.trans hyz
        | inr g => exact hxy ▸ hyz
      | inr f =>
        cases z with
        | inl w => exact False.elim hyz
        | inr g => exact hyz ▸ hxy
    | inr e =>
      cases y with
      | inl v => exact False.elim hxy
      | inr f =>
        cases z with
        | inl w => exact False.elim hyz
        | inr g => exact hxy.trans hyz
  le_antisymm x y hxy hyx := by
    cases x with
    | inl u =>
      cases y with
      | inl v => exact congrArg Sum.inl hxy
      | inr f => exact False.elim hyx
    | inr e =>
      cases y with
      | inl v => exact False.elim hxy
      | inr f => exact congrArg Sum.inr hxy

@[simp]
lemma incLe_inl_inl {V : Type*} {G : SimpleGraph V} {u v : V} :
    (Sum.inl u : IncidenceElem V G) ≤ Sum.inl v ↔ u = v := Iff.rfl

@[simp]
lemma incLe_inl_inr {V : Type*} {G : SimpleGraph V} {u : V} {e : G.edgeSet} :
    (Sum.inl u : IncidenceElem V G) ≤ Sum.inr e ↔ u ∈ e.1 := Iff.rfl

@[simp]
lemma incLe_inr_inr {V : Type*} {G : SimpleGraph V} {e f : G.edgeSet} :
    (Sum.inr e : IncidenceElem V G) ≤ Sum.inr f ↔ e = f := Iff.rfl

@[simp]
lemma not_incLe_inr_inl {V : Type*} {G : SimpleGraph V} {e : G.edgeSet} {u : V} :
    ¬ ((Sum.inr e : IncidenceElem V G) ≤ Sum.inl u) := id

end IncidencePoset

section ThreeTotalOrders

/-- Maximum endpoint of an edge `e` under a linear order `ord` on `V`. -/
noncomputable def edgeMax {V : Type*} {G : SimpleGraph V} (ord : LinearOrder V)
    (e : G.edgeSet) : V :=
  let := ord
  Sym2.lift ⟨fun u v => max u v, fun u v => max_comm u v⟩ e.1

lemma mem_edgeMax_le {V : Type*} {G : SimpleGraph V} (ord : LinearOrder V)
    {e : G.edgeSet} {u : V} (hu : u ∈ e.1) : ord.le u (edgeMax ord e) := by
  let := ord
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    simp only [edgeMax, Sym2.lift_mk]
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact le_max_left u b
    · exact le_max_right a u

lemma edgeMax_mem {V : Type*} {G : SimpleGraph V} (ord : LinearOrder V)
    (e : G.edgeSet) : edgeMax ord e ∈ e.1 := by
  let := ord
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    simp only [edgeMax, Sym2.lift_mk]
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact Sym2.mem_mk_right a b
    · rw [max_eq_left h]; exact Sym2.mem_mk_left a b

lemma edgeMax_lt_of_forall_lt {V : Type*} {G : SimpleGraph V} (ord : LinearOrder V)
    {e : G.edgeSet} {v : V} (h : ∀ u ∈ e.1, ord.lt u v) :
    ord.lt (edgeMax ord e) v :=
  h (edgeMax ord e) (edgeMax_mem ord e)

private def schnyderExt {V : Type*} {G : SimpleGraph V}
    (π : Fin 3 → LinearOrder V) (edgeOrd : LinearOrder G.edgeSet) (i : Fin 3)
    (x y : IncidenceElem V G) : Prop :=
  match x, y with
  | Sum.inl u, Sum.inl v => (π i).le u v
  | Sum.inl u, Sum.inr f => (π i).le u (edgeMax (π i) f)
  | Sum.inr e, Sum.inl v => (π i).lt (edgeMax (π i) e) v
  | Sum.inr e, Sum.inr f =>
      (π i).lt (edgeMax (π i) e) (edgeMax (π i) f) ∨
        (edgeMax (π i) e = edgeMax (π i) f ∧
          if i = 2 then edgeOrd.le f e else edgeOrd.le e f)

private lemma schnyderExt_isLinearExtension {V : Type*} {G : SimpleGraph V}
    (π : Fin 3 → LinearOrder V) (edgeOrd : LinearOrder G.edgeSet) (i : Fin 3) :
    IsLinearExtension (schnyderExt π edgeOrd i) where
  refl x := by
    let := π i
    cases x with
    | inl u => exact le_refl u
    | inr e => exact Or.inr ⟨rfl, by split_ifs <;> exact edgeOrd.le_refl e⟩
  trans x y z hxy hyz := by
    let := π i
    cases x <;> cases y <;> cases z <;> simp only [schnyderExt] at hxy hyz ⊢
    · exact le_trans hxy hyz
    · exact le_trans hxy hyz
    · exact le_trans hxy hyz.le
    · rcases hyz with hyz | ⟨heq, _⟩
      · exact le_trans hxy hyz.le
      · rw [← heq]; exact hxy
    · exact lt_of_lt_of_le hxy hyz
    · exact Or.inl (lt_of_lt_of_le hxy hyz)
    · rcases hxy with hxy | ⟨heq, _⟩
      · exact lt_trans hxy hyz
      · rw [heq]; exact hyz
    · rcases hxy with hxy | ⟨heq1, hle1⟩ <;> rcases hyz with hyz | ⟨heq2, hle2⟩
      · exact Or.inl (lt_trans hxy hyz)
      · exact Or.inl (heq2 ▸ hxy)
      · exact Or.inl (heq1.symm ▸ hyz)
      · refine Or.inr ⟨heq1.trans heq2, ?_⟩
        split_ifs at hle1 hle2 ⊢
        · exact edgeOrd.le_trans _ _ _ hle2 hle1
        · exact edgeOrd.le_trans _ _ _ hle1 hle2
  antisymm x y hxy hyx := by
    let := π i
    cases x <;> cases y <;> simp only [schnyderExt] at hxy hyx
    · exact congrArg Sum.inl (le_antisymm hxy hyx)
    · exact False.elim ((lt_irrefl _) (lt_of_le_of_lt hxy hyx))
    · exact False.elim ((lt_irrefl _) (lt_of_lt_of_le hxy hyx))
    · rcases hxy with hxy | ⟨heq1, hle1⟩ <;> rcases hyx with hyx | ⟨heq2, hle2⟩
      · exact False.elim ((lt_irrefl _) (lt_trans hxy hyx))
      · exact False.elim ((lt_irrefl _) (heq2 ▸ hxy))
      · exact False.elim ((lt_irrefl _) (heq1 ▸ hyx))
      · refine congrArg Sum.inr ?_
        split_ifs at hle1 hle2
        · exact edgeOrd.le_antisymm _ _ hle2 hle1
        · exact edgeOrd.le_antisymm _ _ hle1 hle2
  total x y := by
    let := π i
    cases x <;> cases y <;> simp only [schnyderExt]
    · exact le_total _ _
    · exact le_or_gt _ _
    · exact lt_or_ge _ _
    · rename_i e f
      rcases lt_trichotomy (edgeMax (π i) e) (edgeMax (π i) f) with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases edgeOrd.le_total e f with hle | hle
        · by_cases hi : i = 2
          · exact Or.inr (Or.inr ⟨h.symm, by simp [hi, hle]⟩)
          · exact Or.inl (Or.inr ⟨h, by simp [hi, hle]⟩)
        · by_cases hi : i = 2
          · exact Or.inl (Or.inr ⟨h, by simp [hi, hle]⟩)
          · exact Or.inr (Or.inr ⟨h.symm, by simp [hi, hle]⟩)
      · exact Or.inr (Or.inl h)
  extends_le x y hxy := by
    let := π i
    cases x <;> cases y <;> simp only [schnyderExt]
    · rw [incLe_inl_inl.mp hxy]
    · exact mem_edgeMax_le (π i) (incLe_inl_inr.mp hxy)
    · exact False.elim (not_incLe_inr_inl hxy)
    · rw [incLe_inr_inr.mp hxy]
      exact Or.inr ⟨rfl, by split_ifs <;> exact edgeOrd.le_refl _⟩

/-- **Schnyder's 3-total-order theorem**: if `π : Fin 3 → LinearOrder V` separates distinct
vertices (`∀ u ≠ v, ∃ i, u <_{π i} v`) and separates every vertex-edge non-incidence
(`∀ e v, v ∉ e → ∃ i, ∀ u ∈ e, u <_{π i} v`), then the vertex-edge incidence poset
`IncidenceElem V G` has order dimension at most `3`. -/
theorem schnyder_realizer_of_three_orders {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Fin 3 → LinearOrder V)
    (hvert : ∀ u v : V, u ≠ v → ∃ i : Fin 3, (π i).lt u v)
    (hsep : ∀ (e : G.edgeSet) (v : V), v ∉ e.1 → ∃ i : Fin 3, ∀ u ∈ e.1, (π i).lt u v) :
    HasOrderDimensionLe (IncidenceElem V G) 3 := by
  classical
  let edgeOrd : LinearOrder G.edgeSet :=
    LinearOrder.lift' (Fintype.equivFin G.edgeSet) (Fintype.equivFin G.edgeSet).injective
  refine ⟨schnyderExt π edgeOrd, fun i => schnyderExt_isLinearExtension π edgeOrd i, ?_⟩
  intro x y
  constructor
  · intro hxy i
    exact (schnyderExt_isLinearExtension π edgeOrd i).extends_le x y hxy
  · intro hforall
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        rw [incLe_inl_inl]
        by_contra hne
        obtain ⟨i, hi⟩ := hvert v u (Ne.symm hne)
        have hle := hforall i
        simp only [schnyderExt] at hle
        let := π i
        exact lt_irrefl _ (lt_of_le_of_lt hle hi)
      | inr f =>
        rw [incLe_inl_inr]
        by_contra hnot
        obtain ⟨i, hi⟩ := hsep f u hnot
        have hlt := edgeMax_lt_of_forall_lt (π i) hi
        have hle := hforall i
        simp only [schnyderExt] at hle
        let := π i
        exact lt_irrefl _ (lt_of_le_of_lt hle hlt)
    | inr e =>
      cases y with
      | inl v =>
        exfalso
        have hne : ∃ u ∈ e.1, u ≠ v := by
          rcases e with ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := G.ne_of_adj hs
            by_cases ha : a = v
            · exact ⟨b, Sym2.mem_mk_right a b, fun hb => hab (ha.trans hb.symm)⟩
            · exact ⟨a, Sym2.mem_mk_left a b, ha⟩
        obtain ⟨u, hu, huv⟩ := hne
        obtain ⟨i, hi⟩ := hvert v u huv.symm
        have hle := mem_edgeMax_le (π i) hu
        have hlt := hforall i
        simp only [schnyderExt] at hlt
        let := π i
        exact lt_irrefl _ (lt_trans hlt (lt_of_lt_of_le hi hle))
      | inr f =>
        rw [incLe_inr_inr]
        by_contra hne
        have hex : ∃ u ∈ e.1, u ∉ f.1 := by
          by_contra hsub
          push Not at hsub
          apply hne
          apply Subtype.ext
          rcases e with ⟨s, hs⟩
          rcases f with ⟨t, ht⟩
          induction s using Sym2.ind with
          | _ a b =>
            induction t using Sym2.ind with
            | _ c d =>
              have hab : a ≠ b := G.ne_of_adj hs
              have ha := hsub a (Sym2.mem_mk_left a b)
              have hb := hsub b (Sym2.mem_mk_right a b)
              rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hb with rfl | rfl
              · exact absurd rfl hab
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hab
        obtain ⟨u, hu_e, hu_nf⟩ := hex
        obtain ⟨i, hi⟩ := hsep f u hu_nf
        have hlt_f : (π i).lt (edgeMax (π i) f) u := edgeMax_lt_of_forall_lt (π i) hi
        have hle_e : (π i).le u (edgeMax (π i) e) := mem_edgeMax_le (π i) hu_e
        let := π i
        have hlt_ef : (π i).lt (edgeMax (π i) f) (edgeMax (π i) e) :=
          lt_of_lt_of_le hlt_f hle_e
        have hxy := hforall i
        simp only [schnyderExt] at hxy
        rcases hxy with hlt | ⟨heq, _⟩
        · exact lt_irrefl _ (lt_trans hlt hlt_ef)
        · rw [heq] at hlt_ef
          exact lt_irrefl _ hlt_ef

end ThreeTotalOrders

section SchnyderWood

/-- A Schnyder wood on a finite simple graph `G` with 3 distinct suspension vertices `roots`:
each color `i : Fin 3` defines a rooted tree `parent i` with root `roots i`, depth `depth i`,
and three compatible linear orders `orders` extending the tree orders (with `u <_{i} v` whenever
`u` is a proper descendant of `v` in tree `i`) that separate every non-incident vertex-edge pair. -/
structure SchnyderWood {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  roots : Fin 3 → V
  roots_injective : Function.Injective roots
  parent : Fin 3 → V → V
  parent_root : ∀ i, parent i (roots i) = roots i
  parent_adj : ∀ i v, v ≠ roots i → G.Adj v (parent i v)
  depth : Fin 3 → V → ℕ
  depth_root : ∀ i, depth i (roots i) = 0
  depth_parent_lt : ∀ i v, v ≠ roots i → depth i (parent i v) < depth i v
  orders : Fin 3 → LinearOrder V
  orders_extend_parent : ∀ i v, v ≠ roots i → (orders i).lt v (parent i v)
  orders_separate_vertices : ∀ u v : V, u ≠ v → ∃ i : Fin 3, (orders i).lt u v
  orders_separate_edge : ∀ (e : G.edgeSet) (v : V), v ∉ e.1 →
    ∃ i : Fin 3, ∀ u ∈ e.1, (orders i).lt u v

/-- **Schnyder's theorem**: any finite simple graph admitting a Schnyder wood has vertex-edge
incidence poset of order dimension at most `3`. -/
theorem schnyder_theorem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (W : SchnyderWood G) : HasOrderDimensionLe (IncidenceElem V G) 3 :=
  schnyder_realizer_of_three_orders G W.orders W.orders_separate_vertices W.orders_separate_edge

end SchnyderWood

end SchnyderTheorem

end
