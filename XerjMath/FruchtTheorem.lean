module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Frucht's Theorem

This file formalizes **Frucht's theorem** (Q1424481): every finite group `G` is isomorphic
to the automorphism group of a finite simple graph `Γ`.

Given a finite group `G` with `N = Fintype.card G` and a bijection `idx : G ≃ Fin N`, we
construct a finite simple graph `fruchtGraph G idx` on `FruchtVert G idx`:
- `main g` for each `g : G`, with an asymmetric fan `fan g 0 — fan g 1 — ... — fan g (M-1)`
  (`M = 2 * N + 10`) all adjacent to `main g`, plus `fanAnchor g` adjacent only to `fan g 0`,
- for each ordered pair `(g, h)` with `g ≠ h`, an asymmetric gadget
  `main g — a(g, h) — b(g, h) — main h`, where `a(g, h)` has a degree-1 leaf `aLeaf(g, h)`
  and `b(g, h)` has a pendant path `tail(g, h, 0) — ... — tail(g, h, k + 1)` of length
  `k + 2` where `k = (idx (g⁻¹ * h)).1`.

Every graph automorphism preserves `main` vertices, fixes the asymmetric fan when `main` is
fixed, preserves gadget orientations and tail lengths, and must act as left multiplication by
some `x : G`.
-/

namespace FruchtTheorem

public section

/-- Vertex type for Frucht's graph of a finite group `G` with indexing `idx : G ≃ Fin N`. -/
inductive FruchtVert (G : Type*) [Group G] [Fintype G] (idx : G ≃ Fin (Fintype.card G)) : Type _
  | main (g : G)
  | fan (g : G) (i : Fin (2 * Fintype.card G + 10))
  | fanAnchor (g : G)
  | aVert (g h : G) (hne : g ≠ h)
  | bVert (g h : G) (hne : g ≠ h)
  | aLeaf (g h : G) (hne : g ≠ h)
  | tail (g h : G) (hne : g ≠ h) (j : Fin ((idx (g⁻¹ * h)).1 + 2))
  deriving DecidableEq

/-- Symmetric adjacency relation for Frucht's graph. -/
def fruchtAdj {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) : FruchtVert G idx → FruchtVert G idx → Prop
  | .main g, .fan g' _ => g = g'
  | .fan g' _, .main g => g = g'
  | .fan g i₁, .fan g' i₂ => g = g' ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)
  | .fan g i, .fanAnchor g' => g = g' ∧ i.1 = 0
  | .fanAnchor g', .fan g i => g = g' ∧ i.1 = 0
  | .main g, .aVert g' _ _ => g = g'
  | .aVert g' _ _, .main g => g = g'
  | .main h, .bVert _ h' _ => h = h'
  | .bVert _ h' _, .main h => h = h'
  | .aVert g h _, .bVert g' h' _ => g = g' ∧ h = h'
  | .bVert g' h' _, .aVert g h _ => g = g' ∧ h = h'
  | .aVert g h _, .aLeaf g' h' _ => g = g' ∧ h = h'
  | .aLeaf g' h' _, .aVert g h _ => g = g' ∧ h = h'
  | .bVert g h _, .tail g' h' _ j => g = g' ∧ h = h' ∧ j.1 = 0
  | .tail g' h' _ j, .bVert g h _ => g = g' ∧ h = h' ∧ j.1 = 0
  | .tail g h _ j₁, .tail g' h' _ j₂ =>
      g = g' ∧ h = h' ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)
  | _, _ => False

/-- Frucht's finite simple graph for `(G, idx)`. -/
def fruchtGraph {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) : SimpleGraph (FruchtVert G idx) where
  Adj := fruchtAdj idx
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [fruchtAdj] at h ⊢
    all_goals first
      | exact h
      | (rcases h with ⟨h1, h2 | h2⟩; exact ⟨h1.symm, Or.inr h2⟩; exact ⟨h1.symm, Or.inl h2⟩)
      | (rcases h with ⟨h1, h2, h3 | h3⟩; exact ⟨h1.symm, h2.symm, Or.inr h3⟩;
          exact ⟨h1.symm, h2.symm, Or.inl h3⟩)⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only [fruchtAdj] at h
    · rcases h with ⟨_, h | h⟩ <;> omega
    · rcases h with ⟨_, _, h | h⟩ <;> omega⟩

end

instance {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) : Fintype (FruchtVert G idx) := by
  let equiv : FruchtVert G idx ≃
      G ⊕ (G × Fin (2 * Fintype.card G + 10)) ⊕ G ⊕
      {p : G × G // p.1 ≠ p.2} ⊕ {p : G × G // p.1 ≠ p.2} ⊕ {p : G × G // p.1 ≠ p.2} ⊕
      Σ p : {p : G × G // p.1 ≠ p.2}, Fin ((idx (p.1.1⁻¹ * p.1.2)).1 + 2) :=
    { toFun := fun v => match v with
        | .main g => Sum.inl g
        | .fan g i => Sum.inr (Sum.inl (g, i))
        | .fanAnchor g => Sum.inr (Sum.inr (Sum.inl g))
        | .aVert g h hne => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(g, h), hne⟩)))
        | .bVert g h hne => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(g, h), hne⟩))))
        | .aLeaf g h hne => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(g, h), hne⟩)))))
        | .tail g h hne j =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨⟨(g, h), hne⟩, j⟩)))))
      invFun := fun s => match s with
        | Sum.inl g => .main g
        | Sum.inr (Sum.inl (g, i)) => .fan g i
        | Sum.inr (Sum.inr (Sum.inl g)) => .fanAnchor g
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(g, h), hne⟩))) => .aVert g h hne
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(g, h), hne⟩)))) => .bVert g h hne
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(g, h), hne⟩))))) => .aLeaf g h hne
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨⟨(g, h), hne⟩, j⟩))))) =>
            .tail g h hne j
      left_inv := fun v => by cases v <;> rfl
      right_inv := fun s => by
        rcases s with g | ⟨g, i⟩ | g | ⟨⟨g, h⟩, hne⟩ | ⟨⟨g, h⟩, hne⟩ | ⟨⟨g, h⟩, hne⟩ | ⟨⟨⟨g, h⟩, hne⟩, j⟩ <;>
          rfl }
  exact Fintype.ofEquiv _ equiv.symm

instance {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) : DecidableRel (fruchtGraph idx).Adj := by
  intro u v
  cases u <;> cases v <;> simp only [fruchtGraph, fruchtAdj] <;> infer_instance

private lemma deg_main_ge {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (g : G) :
    2 * Fintype.card G + 10 ≤ (fruchtGraph idx).degree (.main g) := by
  let S : Finset (FruchtVert G idx) :=
    Finset.univ.map ⟨fun i => .fan g i, fun i j h => by cases h; rfl⟩
  have hsub : S ⊆ (fruchtGraph idx).neighborFinset (.main g) := by
    intro v hv
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    change (fruchtGraph idx).Adj (.main g) (.fan g i)
    simp [fruchtGraph, fruchtAdj]
  have hcard : S.card = 2 * Fintype.card G + 10 := by simp [S]
  rw [← hcard]
  exact Finset.card_le_card hsub

private lemma deg_fanAnchor_eq_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (g : G) :
    (fruchtGraph idx).degree (.fanAnchor g) = 1 := by
  have hnb : (fruchtGraph idx).neighborFinset (.fanAnchor g) = {.fan g ⟨0, by omega⟩} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases v with
    | fan g' i =>
      simp only [fruchtGraph, fruchtAdj, FruchtVert.fan.injEq]
      constructor
      · rintro ⟨rfl, hi⟩; exact ⟨rfl, Fin.ext hi⟩
      · rintro ⟨rfl, hi⟩; exact ⟨rfl, by simpa using congrArg Fin.val hi⟩
    | _ => simp [fruchtGraph, fruchtAdj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma deg_fan_le_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (g : G) (i : Fin (2 * Fintype.card G + 10)) :
    (fruchtGraph idx).degree (.fan g i) ≤ 3 := by
  let M := 2 * Fintype.card G + 10
  let S : Finset (FruchtVert G idx) :=
    if i.1 = 0 then
      {.main g, .fanAnchor g, .fan g ⟨1, by omega⟩}
    else if hi : i.1 + 1 < M then
      {.main g, .fan g ⟨i.1 - 1, by omega⟩, .fan g ⟨i.1 + 1, hi⟩}
    else
      {.main g, .fan g ⟨i.1 - 1, by omega⟩}
  have hsub : (fruchtGraph idx).neighborFinset (.fan g i) ⊆ S := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    cases v with
    | main g' =>
      simp only [fruchtGraph, fruchtAdj] at hv
      subst hv
      dsimp only [S]
      split_ifs <;> simp
    | fanAnchor g' =>
      simp only [fruchtGraph, fruchtAdj] at hv
      rcases hv with ⟨rfl, hi0⟩
      simp [S, hi0]
    | fan g' j =>
      simp only [fruchtGraph, fruchtAdj] at hv
      rcases hv with ⟨rfl, hstep | hstep⟩
      · have hi_lt : i.1 < 2 * Fintype.card G + 10 := i.2
        have hi1 : i.1 + 1 < M := by dsimp [M]; omega
        have hj_eq : j = ⟨i.1 + 1, hi1⟩ := Fin.ext hstep.symm
        subst hj_eq
        dsimp only [S]
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · simp [hi0, hi1]
      · have hi_lt : i.1 < 2 * Fintype.card G + 10 := i.2
        have hi0 : i.1 ≠ 0 := by omega
        have hi_sub : i.1 - 1 < M := by dsimp [M]; omega
        have hj_eq : j = ⟨i.1 - 1, hi_sub⟩ := Fin.ext (by dsimp; omega)
        subst hj_eq
        dsimp only [S]
        by_cases hi1 : i.1 + 1 < M <;> simp [hi0, hi1]
    | _ => simp [fruchtGraph, fruchtAdj] at hv
  have hS_card : S.card ≤ 3 := by
    dsimp only [S]
    split_ifs <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact le_trans (Finset.card_le_card hsub) hS_card

private lemma deg_aLeaf_eq_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (g h : G) (hne : g ≠ h) :
    (fruchtGraph idx).degree (.aLeaf g h hne) = 1 := by
  have hnb : (fruchtGraph idx).neighborFinset (.aLeaf g h hne) = {.aVert g h hne} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases v <;> simp [fruchtGraph, fruchtAdj, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma deg_aVert_eq_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (g h : G) (hne : g ≠ h) :
    (fruchtGraph idx).degree (.aVert g h hne) = 3 := by
  have hnb : (fruchtGraph idx).neighborFinset (.aVert g h hne) =
      {.main g, .bVert g h hne, .aLeaf g h hne} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [fruchtGraph, fruchtAdj, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp

private lemma deg_bVert_eq_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (g h : G) (hne : g ≠ h) :
    (fruchtGraph idx).degree (.bVert g h hne) = 3 := by
  have hnb : (fruchtGraph idx).neighborFinset (.bVert g h hne) =
      {.main h, .aVert g h hne, .tail g h hne ⟨0, by omega⟩} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | tail g' h' hne' j =>
      simp only [fruchtGraph, fruchtAdj, Finset.mem_insert, Finset.mem_singleton,
        FruchtVert.tail.injEq, reduceCtorEq, false_or]
      constructor
      · rintro ⟨rfl, rfl, hj⟩; exact ⟨rfl, rfl, heq_of_eq (Fin.ext (by simpa using hj))⟩
      · rintro ⟨rfl, rfl, hj⟩; cases hj; simp
    | _ => simp [fruchtGraph, fruchtAdj, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp

private lemma deg_tail_le_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (g h : G) (hne : g ≠ h)
    (j : Fin ((idx (g⁻¹ * h)).1 + 2)) :
    (fruchtGraph idx).degree (.tail g h hne j) ≤ 2 := by
  let S : Finset (FruchtVert G idx) :=
    if j.1 = 0 then {.bVert g h hne, .tail g h hne ⟨1, by omega⟩}
    else if hj : j.1 + 1 < (idx (g⁻¹ * h)).1 + 2 then
      {.tail g h hne ⟨j.1 - 1, by omega⟩, .tail g h hne ⟨j.1 + 1, hj⟩}
    else {.tail g h hne ⟨j.1 - 1, by omega⟩}
  have hsub : (fruchtGraph idx).neighborFinset (.tail g h hne j) ⊆ S := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    cases v with
    | bVert g' h' hne' =>
      simp only [fruchtGraph, fruchtAdj] at hv
      rcases hv with ⟨rfl, rfl, hj0⟩
      simp [S, hj0]
    | tail g' h' hne' j' =>
      simp only [fruchtGraph, fruchtAdj] at hv
      rcases hv with ⟨rfl, rfl, hstep | hstep⟩
      · have hj_lt : j.1 < (idx (g⁻¹ * h)).1 + 2 := j.2
        have hj1 : j.1 + 1 < (idx (g⁻¹ * h)).1 + 2 := by omega
        have hj'_eq : j' = ⟨j.1 + 1, hj1⟩ := Fin.ext hstep.symm
        subst hj'_eq
        dsimp only [S]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp [hj0, hj1]
      · have hj_lt : j.1 < (idx (g⁻¹ * h)).1 + 2 := j.2
        have hj0 : j.1 ≠ 0 := by omega
        have hj_sub : j.1 - 1 < (idx (g⁻¹ * h)).1 + 2 := by omega
        have hj'_eq : j' = ⟨j.1 - 1, hj_sub⟩ := Fin.ext (by dsimp; omega)
        subst hj'_eq
        dsimp only [S]
        by_cases hj1 : j.1 + 1 < (idx (g⁻¹ * h)).1 + 2 <;> simp [hj0, hj1]
    | _ => simp [fruchtGraph, fruchtAdj] at hv
  have hS_card : S.card ≤ 2 := by
    dsimp only [S]
    split_ifs <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact le_trans (Finset.card_le_card hsub) hS_card

private lemma deg_tail_zero_eq_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (g h : G) (hne : g ≠ h) :
    (fruchtGraph idx).degree (.tail g h hne ⟨0, by omega⟩) = 2 := by
  have hnb : (fruchtGraph idx).neighborFinset (.tail g h hne ⟨0, by omega⟩) =
      {.bVert g h hne, .tail g h hne ⟨1, by omega⟩} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | bVert g' h' hne' => simp [fruchtGraph, fruchtAdj, eq_comm]
    | tail g' h' hne' j' =>
      simp only [fruchtGraph, fruchtAdj, Finset.mem_insert, Finset.mem_singleton,
        FruchtVert.tail.injEq, reduceCtorEq, false_or]
      constructor
      · rintro ⟨rfl, rfl, h1 | h2⟩
        · exact ⟨rfl, rfl, heq_of_eq (Fin.ext (by simp at h1 ⊢; exact h1.symm))⟩
        · simp at h2
      · rintro ⟨rfl, rfl, hj⟩
        cases hj; simp
    | _ => simp [fruchtGraph, fruchtAdj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  simp

private lemma deg_lt_main {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (v : FruchtVert G idx) :
    (∀ g, v ≠ .main g) → (fruchtGraph idx).degree v ≤ 3 := by
  intro hnot
  cases v with
  | main g => exact absurd rfl (hnot g)
  | fan g i => exact deg_fan_le_three idx g i
  | fanAnchor g => rw [deg_fanAnchor_eq_one]; norm_num
  | aLeaf g h hne => rw [deg_aLeaf_eq_one]; norm_num
  | aVert g h hne => rw [deg_aVert_eq_three]
  | bVert g h hne => rw [deg_bVert_eq_three]
  | tail g h hne j => exact le_trans (deg_tail_le_two idx g h hne j) (by norm_num)

private lemma aut_preserves_degree {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (φ : Γ ≃g Γ) (v : V) :
    Γ.degree (φ v) = Γ.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : Γ.neighborFinset (φ v) = (Γ.neighborFinset v).map φ.toEquiv.toEmbedding := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv]
    constructor
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      have hw' : Γ.Adj (φ.symm (φ v)) (φ.symm w) := φ.symm.map_rel_iff.mpr hw
      simpa [φ.symm_apply_apply] using hw'
    · rintro ⟨u, hu, rfl⟩
      exact φ.map_rel_iff.mpr hu
  rw [hmap, Finset.card_map]

private lemma aut_maps_main {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (φ : fruchtGraph idx ≃g fruchtGraph idx) (g : G) :
    ∃ g' : G, φ (.main g) = .main g' := by
  have hdeg := aut_preserves_degree (fruchtGraph idx) φ (.main g)
  have hge := deg_main_ge idx g
  rw [← hdeg] at hge
  cases hφ : φ (.main g) with
  | main g' => exact ⟨g', rfl⟩
  | _ =>
    have hle := deg_lt_main idx (φ (.main g)) (by rw [hφ]; intro x; simp)
    rw [hφ] at hge hle
    omega

private lemma aut_maps_aVert {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (φ : fruchtGraph idx ≃g fruchtGraph idx)
    (g h : G) (hne : g ≠ h) :
    ∃ g' h' hne', φ (.aVert g h hne) = .aVert g' h' hne' := by
  have hdeg : (fruchtGraph idx).degree (φ (.aVert g h hne)) = 3 := by
    rw [aut_preserves_degree, deg_aVert_eq_three]
  have hadj_leaf : (fruchtGraph idx).Adj (.aVert g h hne) (.aLeaf g h hne) := by
    simp [fruchtGraph, fruchtAdj]
  have hadj_leaf' := φ.map_rel_iff.mpr hadj_leaf
  have hdeg_leaf : (fruchtGraph idx).degree (φ (.aLeaf g h hne)) = 1 := by
    rw [aut_preserves_degree, deg_aLeaf_eq_one]
  have hadj_b : (fruchtGraph idx).Adj (.aVert g h hne) (.bVert g h hne) := by
    simp [fruchtGraph, fruchtAdj]
  have hadj_b' := φ.map_rel_iff.mpr hadj_b
  have hadj_mg : (fruchtGraph idx).Adj (.aVert g h hne) (.main g) := by
    simp [fruchtGraph, fruchtAdj]
  have hadj_mg' := φ.map_rel_iff.mpr hadj_mg
  have hadj_mh : (fruchtGraph idx).Adj (.bVert g h hne) (.main h) := by
    simp [fruchtGraph, fruchtAdj]
  have hadj_mh' := φ.map_rel_iff.mpr hadj_mh
  obtain ⟨mg', hmg'⟩ := aut_maps_main idx φ g
  obtain ⟨mh', hmh'⟩ := aut_maps_main idx φ h
  have hne_m : mg' ≠ mh' := by
    intro heq
    have : φ (.main g) = φ (.main h) := by rw [hmg', hmh', heq]
    exact hne (by simpa using φ.injective this)
  cases hφ : φ (.aVert g h hne) with
  | aVert g' h' hne' => exact ⟨g', h', hne', rfl⟩
  | main x =>
    have hge := deg_main_ge idx x; rw [← hφ, hdeg] at hge; omega
  | fanAnchor x =>
    have h1 := deg_fanAnchor_eq_one idx x; rw [← hφ, hdeg] at h1; omega
  | aLeaf x y hxy =>
    have h1 := deg_aLeaf_eq_one idx x y hxy; rw [← hφ, hdeg] at h1; omega
  | tail x y hxy j =>
    have h2 := deg_tail_le_two idx x y hxy j; rw [← hφ, hdeg] at h2; omega
  | fan x i =>
    -- `fan x i` can only be `aVert`'s image if `i = 0` (has degree-1 neighbor `fanAnchor x`),
    -- and its other non-main neighbor `fan x 1` is adjacent to `main x`, whereas `bVert g h`
    -- is adjacent to `main h ≠ main g`!
    exfalso
    rw [hφ, hmg'] at hadj_mg'
    simp only [fruchtGraph, fruchtAdj] at hadj_mg'
    subst hadj_mg'
    have hdeg_b : (fruchtGraph idx).degree (φ (.bVert g h hne)) = 3 := by
      rw [aut_preserves_degree, deg_bVert_eq_three]
    rw [hφ] at hadj_b'
    rw [hmh'] at hadj_mh'
    cases hφb : φ (.bVert g h hne) with
    | main y => have hge := deg_main_ge idx y; rw [← hφb, hdeg_b] at hge; omega
    | fanAnchor y => have h1 := deg_fanAnchor_eq_one idx y; rw [← hφb, hdeg_b] at h1; omega
    | fan y j =>
      rw [hφb] at hadj_mh'
      simp only [fruchtGraph, fruchtAdj] at hadj_mh'
      subst hadj_mh'
      rw [hφb] at hadj_b'
      simp only [fruchtGraph, fruchtAdj] at hadj_b'
      exact hne_m hadj_b'.1
    | _ => rw [hφb] at hadj_b'; simp [fruchtGraph, fruchtAdj] at hadj_b'
  | bVert g' h' hne' =>
    exfalso
    rw [hφ] at hadj_leaf'
    cases hφL : φ (.aLeaf g h hne) with
    | main x => have hge := deg_main_ge idx x; rw [← hφL, hdeg_leaf] at hge; omega
    | aVert x y hxy => have h3 := deg_aVert_eq_three idx x y hxy; rw [← hφL, hdeg_leaf] at h3; omega
    | tail x y hxy j =>
      rw [hφL] at hadj_leaf'
      simp only [fruchtGraph, fruchtAdj] at hadj_leaf'
      rcases hadj_leaf' with ⟨rfl, rfl, hj0⟩
      have hj_eq : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
      rw [hj_eq] at hφL
      have h2 := deg_tail_zero_eq_two idx g' h' hne'
      rw [← hφL, hdeg_leaf] at h2
      omega
    | _ => rw [hφL] at hadj_leaf'; simp [fruchtGraph, fruchtAdj] at hadj_leaf'

private lemma aut_tail_length_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (φ : fruchtGraph idx ≃g fruchtGraph idx)
    (g h g' h' : G) (hne : g ≠ h) (hne' : g' ≠ h')
    (hb : φ (.bVert g h hne) = .bVert g' h' hne') :
    (idx (g⁻¹ * h)).1 = (idx (g'⁻¹ * h')).1 := by
  have hwalk : ∀ (ψ : fruchtGraph idx ≃g fruchtGraph idx) (a b a' b' : G) (hab : a ≠ b) (hab' : a' ≠ b'),
      ψ (.bVert a b hab) = .bVert a' b' hab' →
      ∀ k : ℕ, ∀ hk : k < (idx (a⁻¹ * b)).1 + 2,
        ∃ hk' : k < (idx (a'⁻¹ * b')).1 + 2,
          ψ (.tail a b hab ⟨k, hk⟩) = .tail a' b' hab' ⟨k, hk'⟩ := by
    intro ψ a b a' b' hab hab' hψb k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        intro hk0
        have hadj : (fruchtGraph idx).Adj (.bVert a b hab) (.tail a b hab ⟨0, hk0⟩) := by
          simp [fruchtGraph, fruchtAdj]
        have hadj' := ψ.map_rel_iff.mpr hadj
        rw [hψb] at hadj'
        have hdeg_le : (fruchtGraph idx).degree (ψ (.tail a b hab ⟨0, hk0⟩)) ≤ 2 := by
          rw [aut_preserves_degree]; exact deg_tail_le_two idx a b hab ⟨0, hk0⟩
        cases hψ : ψ (.tail a b hab ⟨0, hk0⟩) with
        | tail x y hxy j =>
          rw [hψ] at hadj'
          simp only [fruchtGraph, fruchtAdj] at hadj'
          rcases hadj' with ⟨rfl, rfl, hj0⟩
          exact ⟨by omega, by congr 1; exact Fin.ext hj0⟩
        | main x => have hge := deg_main_ge idx x; rw [← hψ] at hge; omega
        | aVert x y hxy => have h3 := deg_aVert_eq_three idx x y hxy; rw [← hψ] at h3; omega
        | _ => rw [hψ] at hadj'; simp [fruchtGraph, fruchtAdj] at hadj'
      | succ k =>
        intro hk1
        obtain ⟨hk', hψk⟩ := ih k (Nat.lt_succ_self k) (Nat.lt_of_succ_lt hk1)
        have hadj : (fruchtGraph idx).Adj (.tail a b hab ⟨k, Nat.lt_of_succ_lt hk1⟩)
            (.tail a b hab ⟨k + 1, hk1⟩) := by
          simp [fruchtGraph, fruchtAdj]
        have hadj' := ψ.map_rel_iff.mpr hadj
        rw [hψk] at hadj'
        have hdeg_le : (fruchtGraph idx).degree (ψ (.tail a b hab ⟨k + 1, hk1⟩)) ≤ 2 := by
          rw [aut_preserves_degree]; exact deg_tail_le_two idx a b hab ⟨k + 1, hk1⟩
        cases hψ : ψ (.tail a b hab ⟨k + 1, hk1⟩) with
        | tail x y hxy j =>
          rw [hψ] at hadj'
          simp only [fruchtGraph, fruchtAdj] at hadj'
          rcases hadj' with ⟨rfl, rfl, hstep | hstep⟩
          · exact ⟨by omega, by congr 1; exact Fin.ext hstep.symm⟩
          · exfalso
            cases k with
            | zero =>
              have hj0 : j = ⟨0, hk'⟩ := Fin.ext (by omega)
              subst hj0
              have hne_img := ψ.injective.ne (show (.tail a b hab ⟨0, Nat.lt_of_succ_lt hk1⟩ :
                FruchtVert G idx) ≠ .tail a b hab ⟨1, hk1⟩ by simp)
              rw [hψk, hψ] at hne_img
              exact hne_img rfl
            | succ k' =>
              have hk'_lt : k' < (idx (a'⁻¹ * b')).1 + 2 := by omega
              have hj_eq : j = ⟨k', hk'_lt⟩ := Fin.ext (by dsimp; omega)
              rw [hj_eq] at hψ
              obtain ⟨_, hpre⟩ := ih k' (by omega) (by omega)
              have hne_img := ψ.injective.ne (show (.tail a b hab ⟨k', by omega⟩ :
                FruchtVert G idx) ≠ .tail a b hab ⟨k' + 2, hk1⟩ by simp)
              rw [hpre, hψ] at hne_img
              exact hne_img rfl
        | bVert x y hxy =>
          exfalso; have h3 := deg_bVert_eq_three idx x y hxy; rw [← hψ] at h3; omega
        | _ => rw [hψ] at hadj'; simp [fruchtGraph, fruchtAdj] at hadj'
  have hle1 : (idx (g⁻¹ * h)).1 ≤ (idx (g'⁻¹ * h')).1 := by
    obtain ⟨hk', _⟩ := hwalk φ g h g' h' hne hne' hb ((idx (g⁻¹ * h)).1 + 1) (by omega)
    omega
  have hle2 : (idx (g'⁻¹ * h')).1 ≤ (idx (g⁻¹ * h)).1 := by
    have hinv : φ.symm (.bVert g' h' hne') = .bVert g h hne := by
      apply φ.injective; simp [hb]
    obtain ⟨hk', _⟩ := hwalk φ.symm g' h' g h hne' hne hinv ((idx (g'⁻¹ * h')).1 + 1) (by omega)
    omega
  exact le_antisymm hle1 hle2

private lemma aut_fix_fan {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (ψ : fruchtGraph idx ≃g fruchtGraph idx)
    (hψ_main : ∀ g : G, ψ (.main g) = .main g)
    (hψ_a : ∀ g h (hne : g ≠ h), ψ (.aVert g h hne) = .aVert g h hne)
    (g : G) :
    (∀ i, ψ (.fan g i) = .fan g i) ∧ ψ (.fanAnchor g) = .fanAnchor g := by
  let M := 2 * Fintype.card G + 10
  have hfan0 : ψ (.fan g ⟨0, by omega⟩) = .fan g ⟨0, by omega⟩ := by
    have hadj_m : (fruchtGraph idx).Adj (.main g) (.fan g ⟨0, by omega⟩) := by
      simp [fruchtGraph, fruchtAdj]
    have hadj_m' := ψ.map_rel_iff.mpr hadj_m
    rw [hψ_main g] at hadj_m'
    have hadj_anc : (fruchtGraph idx).Adj (.fan g ⟨0, by omega⟩) (.fanAnchor g) := by
      simp [fruchtGraph, fruchtAdj]
    have hadj_anc' := ψ.map_rel_iff.mpr hadj_anc
    have hdeg_anc : (fruchtGraph idx).degree (ψ (.fanAnchor g)) = 1 := by
      rw [aut_preserves_degree, deg_fanAnchor_eq_one]
    have hadj_f1 : (fruchtGraph idx).Adj (.fan g ⟨0, by omega⟩) (.fan g ⟨1, by omega⟩) := by
      simp [fruchtGraph, fruchtAdj]
    have hadj_f1' := ψ.map_rel_iff.mpr hadj_f1
    have hadj_mf1 : (fruchtGraph idx).Adj (.main g) (.fan g ⟨1, by omega⟩) := by
      simp [fruchtGraph, fruchtAdj]
    have hadj_mf1' := ψ.map_rel_iff.mpr hadj_mf1
    rw [hψ_main g] at hadj_mf1'
    cases hφ : ψ (.fan g ⟨0, by omega⟩) with
    | fan g' i =>
      rw [hφ] at hadj_m'
      simp only [fruchtGraph, fruchtAdj] at hadj_m'
      subst hadj_m'
      have hi0 : i.1 = 0 := by
        rw [hφ] at hadj_anc'
        cases hφA : ψ (.fanAnchor g) with
        | fanAnchor x =>
          rw [hφA] at hadj_anc'
          simp only [fruchtGraph, fruchtAdj] at hadj_anc'
          exact hadj_anc'.2
        | main x => have hge := deg_main_ge idx x; rw [← hφA, hdeg_anc] at hge; omega
        | fan x j =>
          rw [hφA] at hadj_anc'
          simp only [fruchtGraph, fruchtAdj] at hadj_anc'
          rcases hadj_anc' with ⟨rfl, hij | hij⟩
          · have hge2 : 2 ≤ (fruchtGraph idx).degree (.fan g j) := by
              have hsub : ({.main g, .fan g i} : Finset (FruchtVert G idx)) ⊆
                  (fruchtGraph idx).neighborFinset (.fan g j) := by
                intro w hw
                rw [SimpleGraph.mem_neighborFinset]
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> simp [fruchtGraph, fruchtAdj, hij]
              have hne_mf : (.main g : FruchtVert G idx) ≠ .fan g i := by simp
              calc 2 = ({.main g, .fan g i} : Finset (FruchtVert G idx)).card := by
                    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
                _ ≤ (fruchtGraph idx).degree (.fan g j) := by
                    rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
            rw [← hφA, hdeg_anc] at hge2; omega
          · have hge2 : 2 ≤ (fruchtGraph idx).degree (.fan g j) := by
              have hsub : ({.main g, .fan g i} : Finset (FruchtVert G idx)) ⊆
                  (fruchtGraph idx).neighborFinset (.fan g j) := by
                intro w hw
                rw [SimpleGraph.mem_neighborFinset]
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> simp [fruchtGraph, fruchtAdj, hij]
              have hne_mf : (.main g : FruchtVert G idx) ≠ .fan g i := by simp
              calc 2 = ({.main g, .fan g i} : Finset (FruchtVert G idx)).card := by
                    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
                _ ≤ (fruchtGraph idx).degree (.fan g j) := by
                    rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
            rw [← hφA, hdeg_anc] at hge2; omega
        | _ => rw [hφA] at hadj_anc'; simp [fruchtGraph, fruchtAdj] at hadj_anc'
      congr 1; exact Fin.ext hi0
    | aVert g' h' hne' =>
      exfalso
      rw [hφ] at hadj_m'
      simp only [fruchtGraph, fruchtAdj] at hadj_m'
      subst hadj_m'
      -- Wait: `ψ (aVert g h') = aVert g h'`, contradicting injectivity of `ψ`!
      have hfix := hψ_a g h' hne'
      have heq_in : (.fan g ⟨0, by omega⟩ : FruchtVert G idx) = .aVert g h' hne' :=
        ψ.injective (hφ.trans hfix.symm)
      simp at heq_in
    | bVert g' h' hne' =>
      exfalso
      rw [hφ] at hadj_m'
      simp only [fruchtGraph, fruchtAdj] at hadj_m'
      subst hadj_m'
      have hadj_anc : (fruchtGraph idx).Adj (.fan g ⟨0, by omega⟩) (.fanAnchor g) := by
        simp [fruchtGraph, fruchtAdj]
      have hadj_anc' := ψ.map_rel_iff.mpr hadj_anc
      rw [hφ] at hadj_anc'
      have hdeg_anc : (fruchtGraph idx).degree (ψ (.fanAnchor g)) = 1 := by
        rw [aut_preserves_degree, deg_fanAnchor_eq_one]
      cases hφA : ψ (.fanAnchor g) with
      | main y => have hge := deg_main_ge idx y; rw [← hφA, hdeg_anc] at hge; omega
      | aVert p q hpq => have h3 := deg_aVert_eq_three idx p q hpq; rw [← hφA, hdeg_anc] at h3; omega
      | tail p q hpq j =>
        rw [hφA] at hadj_anc'
        simp only [fruchtGraph, fruchtAdj] at hadj_anc'
        rcases hadj_anc' with ⟨rfl, rfl, hj0⟩
        have hj_eq : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
        rw [hj_eq] at hφA
        have h2 := deg_tail_zero_eq_two idx g' g hne'
        rw [← hφA, hdeg_anc] at h2; omega
      | _ => rw [hφA] at hadj_anc'; simp [fruchtGraph, fruchtAdj] at hadj_anc'
    | _ => rw [hφ] at hadj_m'; simp [fruchtGraph, fruchtAdj] at hadj_m'
  have hanc : ψ (.fanAnchor g) = .fanAnchor g := by
    have hadj_anc : (fruchtGraph idx).Adj (.fan g ⟨0, by omega⟩) (.fanAnchor g) := by
      simp [fruchtGraph, fruchtAdj]
    have hadj_anc' := ψ.map_rel_iff.mpr hadj_anc
    rw [hfan0] at hadj_anc'
    have hdeg_anc : (fruchtGraph idx).degree (ψ (.fanAnchor g)) = 1 := by
      rw [aut_preserves_degree, deg_fanAnchor_eq_one]
    cases hφ : ψ (.fanAnchor g) with
    | fanAnchor x =>
      rw [hφ] at hadj_anc'
      simp only [fruchtGraph, fruchtAdj] at hadj_anc'
      rw [hadj_anc'.1]
    | main x => have hge := deg_main_ge idx x; rw [← hφ, hdeg_anc] at hge; omega
    | fan x j =>
      rw [hφ] at hadj_anc'
      simp only [fruchtGraph, fruchtAdj] at hadj_anc'
      rcases hadj_anc' with ⟨rfl, h1 | h2⟩
      · have hge2 : 2 ≤ (fruchtGraph idx).degree (.fan g j) := by
          have hsub : ({.main g, .fan g ⟨0, by omega⟩} : Finset (FruchtVert G idx)) ⊆
              (fruchtGraph idx).neighborFinset (.fan g j) := by
            intro w hw
            rw [SimpleGraph.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> simp [fruchtGraph, fruchtAdj, h1]
          have hne_mf : (.main g : FruchtVert G idx) ≠ .fan g ⟨0, by omega⟩ := by simp
          calc 2 = ({.main g, .fan g ⟨0, by omega⟩} : Finset (FruchtVert G idx)).card := by
                rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
            _ ≤ (fruchtGraph idx).degree (.fan g j) := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
        rw [← hφ, hdeg_anc] at hge2; omega
      · omega
    | _ => rw [hφ] at hadj_anc'; simp [fruchtGraph, fruchtAdj] at hadj_anc'
  have hfan_ind : ∀ k : ℕ, ∀ hk : k < M, ψ (.fan g ⟨k, hk⟩) = .fan g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => intro hk; exact hfan0
      | succ k =>
        intro hk1
        have hfk := ih k (Nat.lt_succ_self k) (Nat.lt_of_succ_lt hk1)
        have hadj : (fruchtGraph idx).Adj (.fan g ⟨k, Nat.lt_of_succ_lt hk1⟩)
            (.fan g ⟨k + 1, hk1⟩) := by
          simp [fruchtGraph, fruchtAdj]
        have hadj' := ψ.map_rel_iff.mpr hadj
        rw [hfk] at hadj'
        have hadj_m : (fruchtGraph idx).Adj (.main g) (.fan g ⟨k + 1, hk1⟩) := by
          simp [fruchtGraph, fruchtAdj]
        have hadj_m' := ψ.map_rel_iff.mpr hadj_m
        rw [hψ_main g] at hadj_m'
        cases hφ : ψ (.fan g ⟨k + 1, hk1⟩) with
        | fan g' j =>
          rw [hφ] at hadj'
          simp only [fruchtGraph, fruchtAdj] at hadj'
          rcases hadj' with ⟨rfl, hstep | hstep⟩
          · congr 1; exact Fin.ext hstep.symm
          · exfalso
            cases k with
            | zero => omega
            | succ k' =>
              have hk'_lt : k' < M := by dsimp [M]; omega
              have hj_eq : j = ⟨k', hk'_lt⟩ := Fin.ext (by dsimp; omega)
              rw [hj_eq] at hφ
              have hpre := ih k' (by omega) hk'_lt
              have hne_img := ψ.injective.ne (show (.fan g ⟨k', hk'_lt⟩ : FruchtVert G idx) ≠
                .fan g ⟨k' + 2, hk1⟩ by simp)
              rw [hpre, hφ] at hne_img
              exact hne_img rfl
        | aVert g' h' hne' =>
          exfalso
          rw [hφ] at hadj_m'
          simp only [fruchtGraph, fruchtAdj] at hadj_m'
          subst hadj_m'
          have hfix := hψ_a g h' hne'
          have heq_in : (.fan g ⟨k + 1, hk1⟩ : FruchtVert G idx) = .aVert g h' hne' :=
            ψ.injective (hφ.trans hfix.symm)
          simp at heq_in
        | main y =>
          exfalso
          have hdeg_le : (fruchtGraph idx).degree (ψ (.fan g ⟨k + 1, hk1⟩)) ≤ 3 := by
            rw [aut_preserves_degree]; exact deg_fan_le_three idx g ⟨k + 1, hk1⟩
          have hge := deg_main_ge idx y; rw [← hφ] at hge; omega
        | fanAnchor y =>
          exfalso
          have h1 := deg_fanAnchor_eq_one idx y
          have hge2 : 2 ≤ (fruchtGraph idx).degree (.fan g ⟨k + 1, hk1⟩) := by
            have hsub : ({.main g, .fan g ⟨k, Nat.lt_of_succ_lt hk1⟩} : Finset (FruchtVert G idx)) ⊆
                (fruchtGraph idx).neighborFinset (.fan g ⟨k + 1, hk1⟩) := by
              intro w hw
              rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> simp [fruchtGraph, fruchtAdj]
            have hne_mf : (.main g : FruchtVert G idx) ≠ .fan g ⟨k, Nat.lt_of_succ_lt hk1⟩ := by simp
            calc 2 = ({.main g, .fan g ⟨k, Nat.lt_of_succ_lt hk1⟩} : Finset (FruchtVert G idx)).card := by
                  rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
              _ ≤ (fruchtGraph idx).degree (.fan g ⟨k + 1, hk1⟩) := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
          rw [← aut_preserves_degree (fruchtGraph idx) ψ (.fan g ⟨k + 1, hk1⟩), hφ, h1] at hge2
          omega
        | _ => rw [hφ] at hadj'; simp [fruchtGraph, fruchtAdj] at hadj'
  exact ⟨fun i => hfan_ind i.1 i.2, hanc⟩

private def leftMulVert {G : Type*} [Group G] [Fintype G]
    (idx : G ≃ Fin (Fintype.card G)) (x : G) : FruchtVert G idx → FruchtVert G idx
  | .main g => .main (x * g)
  | .fan g i => .fan (x * g) i
  | .fanAnchor g => .fanAnchor (x * g)
  | .aVert g h hne => .aVert (x * g) (x * h) (fun heq => hne (mul_left_cancel heq))
  | .bVert g h hne => .bVert (x * g) (x * h) (fun heq => hne (mul_left_cancel heq))
  | .aLeaf g h hne => .aLeaf (x * g) (x * h) (fun heq => hne (mul_left_cancel heq))
  | .tail g h hne j => .tail (x * g) (x * h) (fun heq => hne (mul_left_cancel heq))
      ⟨j.1, by simp [mul_inv_rev]⟩

private def leftMulAut {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (idx : G ≃ Fin (Fintype.card G)) (x : G) : fruchtGraph idx ≃g fruchtGraph idx where
  toFun := leftMulVert idx x
  invFun := leftMulVert idx x⁻¹
  left_inv v := by cases v <;> simp [leftMulVert, ← mul_assoc, Fin.heq_ext_iff]
  right_inv v := by cases v <;> simp [leftMulVert, ← mul_assoc, Fin.heq_ext_iff]
  map_rel_iff' {u v} := by
    cases u <;> cases v <;> simp [fruchtGraph, fruchtAdj, leftMulVert]

/-- **Frucht's theorem**: for every finite group `G`, there exists a finite simple graph `Γ`
whose automorphism group `Γ.Aut` is isomorphic to `G`. -/
public theorem frucht_theorem.{u} (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (Γ : SimpleGraph V),
      Nonempty ((Γ ≃g Γ) ≃* G) := by
  let idx : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  refine ⟨FruchtVert G idx, inferInstance, inferInstance, fruchtGraph idx, ?_⟩
  have hmul : ∀ x y : G, leftMulAut idx (x * y) = leftMulAut idx x * leftMulAut idx y := by
    intro x y
    ext v
    cases v <;> simp [leftMulAut, leftMulVert, mul_assoc, Fin.heq_ext_iff]
  have hinj : Function.Injective (leftMulAut idx) := by
    intro x y hxy
    have h1 : (leftMulAut idx x) (.main 1) = (leftMulAut idx y) (.main 1) := by rw [hxy]
    simpa [leftMulAut, leftMulVert] using h1
  have hmain_eq : ∀ (φ : fruchtGraph idx ≃g fruchtGraph idx),
      ∃ x : G, ∀ h : G, φ (.main h) = .main (x * h) := by
    intro φ
    obtain ⟨x, hx1⟩ := aut_maps_main idx φ 1
    refine ⟨x, fun h => ?_⟩
    by_cases h1 : (1 : G) = h
    · subst h1; simpa using hx1
    · obtain ⟨y, hy⟩ := aut_maps_main idx φ h
      obtain ⟨g', h', hne', ha⟩ := aut_maps_aVert idx φ 1 h h1
      have hadj_a : (fruchtGraph idx).Adj (.main 1) (.aVert 1 h h1) := by
        simp [fruchtGraph, fruchtAdj]
      have hadj_a' := φ.map_rel_iff.mpr hadj_a
      rw [hx1, ha] at hadj_a'
      simp only [fruchtGraph, fruchtAdj] at hadj_a'
      subst hadj_a'
      have hadj_ab : (fruchtGraph idx).Adj (.aVert 1 h h1) (.bVert 1 h h1) := by
        simp [fruchtGraph, fruchtAdj]
      have hadj_ab' := φ.map_rel_iff.mpr hadj_ab
      rw [ha] at hadj_ab'
      have hb : φ (.bVert 1 h h1) = .bVert x h' hne' := by
        cases hφb : φ (.bVert 1 h h1) with
        | bVert p q hpq =>
          rw [hφb] at hadj_ab'
          simp only [fruchtGraph, fruchtAdj] at hadj_ab'
          rcases hadj_ab' with ⟨rfl, rfl⟩; rfl
        | main y =>
          exfalso
          have hdeg : (fruchtGraph idx).degree (φ (.bVert 1 h h1)) = 3 := by
            rw [aut_preserves_degree, deg_bVert_eq_three]
          have hge := deg_main_ge idx y; rw [← hφb, hdeg] at hge; omega
        | aLeaf p q hpq =>
          exfalso
          have hdeg : (fruchtGraph idx).degree (φ (.bVert 1 h h1)) = 3 := by
            rw [aut_preserves_degree, deg_bVert_eq_three]
          have h1' := deg_aLeaf_eq_one idx p q hpq; rw [← hφb, hdeg] at h1'; omega
        | _ => rw [hφb] at hadj_ab'; simp [fruchtGraph, fruchtAdj] at hadj_ab'
      have hadj_bh : (fruchtGraph idx).Adj (.main h) (.bVert 1 h h1) := by
        simp [fruchtGraph, fruchtAdj]
      have hadj_bh' := φ.map_rel_iff.mpr hadj_bh
      rw [hy, hb] at hadj_bh'
      simp only [fruchtGraph, fruchtAdj] at hadj_bh'
      subst hadj_bh'
      have hlen := aut_tail_length_eq idx φ 1 h x y h1 hne' hb
      have heq_idx : idx ((1 : G)⁻¹ * h) = idx (x⁻¹ * y) := Fin.ext hlen
      have heq_g : h = x⁻¹ * y := by simpa using idx.injective heq_idx
      have hy_eq : y = x * h := by rw [heq_g, mul_inv_cancel_left]
      rw [hy, hy_eq]
  have hsurj : Function.Surjective (leftMulAut idx) := by
    intro φ
    obtain ⟨x, hx⟩ := hmain_eq φ
    refine ⟨x, ?_⟩
    have hψ : ((leftMulAut idx x)⁻¹ * φ) = 1 := by
      let ψ := (leftMulAut idx x)⁻¹ * φ
      have hψ_main : ∀ g : G, ψ (.main g) = .main g := by
        intro g
        change (leftMulAut idx x).symm (φ (.main g)) = .main g
        rw [hx g]
        simp [leftMulAut, leftMulVert]
      have hψ_a : ∀ g h (hne : g ≠ h), ψ (.aVert g h hne) = .aVert g h hne := by
        intro g h hne
        obtain ⟨g', h', hne', ha⟩ := aut_maps_aVert idx ψ g h hne
        have hadj1 := ψ.map_rel_iff.mpr (show (fruchtGraph idx).Adj (.main g) (.aVert g h hne) by
          simp [fruchtGraph, fruchtAdj])
        rw [hψ_main g, ha] at hadj1
        simp only [fruchtGraph, fruchtAdj] at hadj1
        subst hadj1
        have hadj_ab := ψ.map_rel_iff.mpr (show (fruchtGraph idx).Adj (.aVert g h hne) (.bVert g h hne) by
          simp [fruchtGraph, fruchtAdj])
        rw [ha] at hadj_ab
        have hb : ψ (.bVert g h hne) = .bVert g h' hne' := by
          cases hφb : ψ (.bVert g h hne) with
          | bVert p q hpq =>
            rw [hφb] at hadj_ab
            simp only [fruchtGraph, fruchtAdj] at hadj_ab
            rcases hadj_ab with ⟨rfl, rfl⟩; rfl
          | main y =>
            exfalso
            have hdeg : (fruchtGraph idx).degree (ψ (.bVert g h hne)) = 3 := by
              rw [aut_preserves_degree, deg_bVert_eq_three]
            have hge := deg_main_ge idx y; rw [← hφb, hdeg] at hge; omega
          | aLeaf p q hpq =>
            exfalso
            have hdeg : (fruchtGraph idx).degree (ψ (.bVert g h hne)) = 3 := by
              rw [aut_preserves_degree, deg_bVert_eq_three]
            have h1 := deg_aLeaf_eq_one idx p q hpq; rw [← hφb, hdeg] at h1; omega
          | _ => rw [hφb] at hadj_ab; simp [fruchtGraph, fruchtAdj] at hadj_ab
        have hadj_bh := ψ.map_rel_iff.mpr (show (fruchtGraph idx).Adj (.main h) (.bVert g h hne) by
          simp [fruchtGraph, fruchtAdj])
        rw [hψ_main h, hb] at hadj_bh
        simp only [fruchtGraph, fruchtAdj] at hadj_bh
        subst hadj_bh
        exact ha
      have hψ_b : ∀ g h (hne : g ≠ h), ψ (.bVert g h hne) = .bVert g h hne := by
        intro g h hne
        have hadj_ab := ψ.map_rel_iff.mpr (show (fruchtGraph idx).Adj (.aVert g h hne) (.bVert g h hne) by
          simp [fruchtGraph, fruchtAdj])
        rw [hψ_a g h hne] at hadj_ab
        cases hφb : ψ (.bVert g h hne) with
        | bVert p q hpq =>
          rw [hφb] at hadj_ab
          simp only [fruchtGraph, fruchtAdj] at hadj_ab
          rcases hadj_ab with ⟨rfl, rfl⟩; rfl
        | main y =>
          exfalso
          have hdeg : (fruchtGraph idx).degree (ψ (.bVert g h hne)) = 3 := by
            rw [aut_preserves_degree, deg_bVert_eq_three]
          have hge := deg_main_ge idx y; rw [← hφb, hdeg] at hge; omega
        | aLeaf p q hpq =>
          exfalso
          have hdeg : (fruchtGraph idx).degree (ψ (.bVert g h hne)) = 3 := by
            rw [aut_preserves_degree, deg_bVert_eq_three]
          have h1 := deg_aLeaf_eq_one idx p q hpq; rw [← hφb, hdeg] at h1; omega
        | _ => rw [hφb] at hadj_ab; simp [fruchtGraph, fruchtAdj] at hadj_ab
      ext v
      cases v with
      | main g => exact hψ_main g
      | fan g i => exact (aut_fix_fan idx ψ hψ_main hψ_a g).1 i
      | fanAnchor g => exact (aut_fix_fan idx ψ hψ_main hψ_a g).2
      | aVert g h hne => exact hψ_a g h hne
      | bVert g h hne => exact hψ_b g h hne
      | aLeaf g h hne =>
        have hadj := ψ.map_rel_iff.mpr (show (fruchtGraph idx).Adj (.aVert g h hne) (.aLeaf g h hne) by
          simp [fruchtGraph, fruchtAdj])
        rw [hψ_a g h hne] at hadj
        have hdeg : (fruchtGraph idx).degree (ψ (.aLeaf g h hne)) = 1 := by
          rw [aut_preserves_degree, deg_aLeaf_eq_one]
        cases hφ : ψ (.aLeaf g h hne) with
        | aLeaf p q hpq =>
          rw [hφ] at hadj
          simp only [fruchtGraph, fruchtAdj] at hadj
          rcases hadj with ⟨rfl, rfl⟩; rfl
        | main y => have hge := deg_main_ge idx y; rw [← hφ, hdeg] at hge; omega
        | bVert p q hpq => have h3 := deg_bVert_eq_three idx p q hpq; rw [← hφ, hdeg] at h3; omega
        | _ => rw [hφ] at hadj; simp [fruchtGraph, fruchtAdj] at hadj
      | tail g h hne j =>
        have hfix : ∀ k : ℕ, ∀ hk : k < (idx (g⁻¹ * h)).1 + 2,
            ψ (.tail g h hne ⟨k, hk⟩) = .tail g h hne ⟨k, hk⟩ := by
          intro k
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            cases k with
            | zero =>
              intro hk0
              have hadj := ψ.map_rel_iff.mpr
                (show (fruchtGraph idx).Adj (.bVert g h hne) (.tail g h hne ⟨0, hk0⟩) by
                  simp [fruchtGraph, fruchtAdj])
              rw [hψ_b g h hne] at hadj
              have hdeg : (fruchtGraph idx).degree (ψ (.tail g h hne ⟨0, hk0⟩)) ≤ 2 := by
                rw [aut_preserves_degree]; exact deg_tail_le_two idx g h hne ⟨0, hk0⟩
              cases hφ : ψ (.tail g h hne ⟨0, hk0⟩) with
              | tail p q hpq j' =>
                rw [hφ] at hadj
                simp only [fruchtGraph, fruchtAdj] at hadj
                rcases hadj with ⟨rfl, rfl, hj0⟩
                congr 1; exact Fin.ext hj0
              | main y => have hge := deg_main_ge idx y; rw [← hφ] at hge; omega
              | aVert p q hpq => have h3 := deg_aVert_eq_three idx p q hpq; rw [← hφ] at h3; omega
              | _ => rw [hφ] at hadj; simp [fruchtGraph, fruchtAdj] at hadj
            | succ k =>
              intro hk1
              have hpre := ih k (Nat.lt_succ_self k) (Nat.lt_of_succ_lt hk1)
              have hadj := ψ.map_rel_iff.mpr
                (show (fruchtGraph idx).Adj (.tail g h hne ⟨k, Nat.lt_of_succ_lt hk1⟩)
                  (.tail g h hne ⟨k + 1, hk1⟩) by simp [fruchtGraph, fruchtAdj])
              rw [hpre] at hadj
              cases hφ : ψ (.tail g h hne ⟨k + 1, hk1⟩) with
              | tail p q hpq j' =>
                rw [hφ] at hadj
                simp only [fruchtGraph, fruchtAdj] at hadj
                rcases hadj with ⟨rfl, rfl, hstep | hstep⟩
                · congr 1; exact Fin.ext hstep.symm
                · exfalso
                  cases k with
                  | zero =>
                    have hj0 : j' = ⟨0, Nat.lt_of_succ_lt hk1⟩ := Fin.ext (by omega)
                    subst hj0
                    have hne_img := ψ.injective.ne (show (.tail g h hne ⟨0, Nat.lt_of_succ_lt hk1⟩ :
                      FruchtVert G idx) ≠ .tail g h hne ⟨1, hk1⟩ by simp)
                    rw [hpre, hφ] at hne_img; exact hne_img rfl
                  | succ k' =>
                    have hk'_lt : k' < (idx (g⁻¹ * h)).1 + 2 := by omega
                    have hj_eq : j' = ⟨k', hk'_lt⟩ := Fin.ext (by dsimp; omega)
                    rw [hj_eq] at hφ
                    have hpre2 := ih k' (by omega) hk'_lt
                    have hne_img := ψ.injective.ne (show (.tail g h hne ⟨k', hk'_lt⟩ :
                      FruchtVert G idx) ≠ .tail g h hne ⟨k' + 2, hk1⟩ by simp)
                    rw [hpre2, hφ] at hne_img; exact hne_img rfl
              | bVert p q hpq =>
                exfalso
                have hfixb := hψ_b p q hpq
                have heq_in : (.tail g h hne ⟨k + 1, hk1⟩ : FruchtVert G idx) = .bVert p q hpq :=
                  ψ.injective (hφ.trans hfixb.symm)
                simp at heq_in
              | _ => rw [hφ] at hadj; simp [fruchtGraph, fruchtAdj] at hadj
        exact hfix j.1 j.2
    exact inv_mul_eq_one.mp hψ
  let e : G ≃* (fruchtGraph idx ≃g fruchtGraph idx) :=
    MulEquiv.ofBijective
      ({ toFun := leftMulAut idx
         map_mul' := hmul
         map_one' := by ext v; cases v <;> simp [leftMulAut, leftMulVert, Fin.heq_ext_iff] } :
        G →* (fruchtGraph idx ≃g fruchtGraph idx))
      ⟨hinj, hsurj⟩
  exact ⟨e.symm⟩

end FruchtTheorem
