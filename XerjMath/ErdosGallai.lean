module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős–Gallai theorem (degree sequences of simple graphs)

This file formalizes the **Erdős–Gallai theorem** (`Q5385323`): a non-increasing (antitone)
sequence of natural numbers `d : Fin n → ℕ` is the degree sequence of a finite simple graph
`G : SimpleGraph (Fin n)` if and only if:
1. `Even (∑ i, d i)` (the degree sum is even), and
2. For every `k ≤ n`,
   $$\sum_{i < k} d_i \le k(k - 1) + \sum_{i \ge k} \min(d_i, k).$$

## Proof outline

* **Necessity (`erdos_gallai_necessity`)**: Evenness follows from the handshaking lemma
  `SimpleGraph.sum_degrees_eq_twice_card_edges`. For any `k ≤ n`, split the vertex set into
  `S = {i | i < k}` and `T = {i | k ≤ i}`; each vertex in `S` has at most `k - 1` neighbors in `S`,
  and by double counting the edges between `S` and `T`, each vertex `j ∈ T` contributes at most
  `min (d j) k`.
* **Sufficiency (`erdos_gallai_sufficiency`)**: Choudum's (1986) clean strong induction on
  `∑ i, d i`. After trimming trailing zeros so all entries are positive, we decrement `d u` and
  `d (n - 1)` where `u = min (last index with d i = d 0) (n - 2)`, verify the Erdős–Gallai
  inequalities are preserved, apply the induction hypothesis to obtain `G'`, and restore the
  missing degree at `u` and `n - 1` either by adding the edge `{u, n - 1}` or via a 2-switch
  removing `{w, z}` and adding `{u, w}` and `{n - 1, z}`.

## Main definitions and results

* `ErdosGallai.IsGraphical`: `d : Fin n → ℕ` is realized as the degree sequence of some
  `G : SimpleGraph (Fin n)`.
* `ErdosGallai.ErdosGallaiCond`: the Erdős–Gallai even-sum and `k`-prefix inequalities.
* `ErdosGallai.erdos_gallai_necessity`: `IsGraphical d → ErdosGallaiCond d` (even without
  assuming `Antitone d`).
* `ErdosGallai.erdos_gallai_sufficiency`: `Antitone d → ErdosGallaiCond d → IsGraphical d`.
* `ErdosGallai.erdos_gallai`: full `↔` characterization for `Antitone d`.
-/

open scoped BigOperators
open Classical

public section

namespace ErdosGallai

/-- A sequence `d : Fin n → ℕ` is graphical if it is the degree sequence of some simple graph
on `Fin n`. -/
def IsGraphical {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), ∀ i : Fin n, G.degree i = d i

/-- The Erdős–Gallai condition on a sequence `d : Fin n → ℕ`: the sum of degrees is even, and
for every `k ≤ n`, `∑ i with i.1 < k, d i ≤ k * (k - 1) + ∑ i with k ≤ i.1, min (d i) k`. -/
def ErdosGallaiCond {n : ℕ} (d : Fin n → ℕ) : Prop :=
  Even (∑ i : Fin n, d i) ∧
  ∀ k : ℕ, k ≤ n →
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d i ≤
      k * (k - 1) + ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d i) k

section Necessity

private theorem card_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = k := by
  trans (Finset.range k).card
  · refine Finset.card_bij (fun (i : Fin n) _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      simp [hm]
  · exact Finset.card_range k

/-- **Necessity of the Erdős–Gallai conditions**: every graphical degree sequence `d : Fin n → ℕ`
satisfies `ErdosGallaiCond d` (even without assuming `d` is antitone). -/
theorem erdos_gallai_necessity {n : ℕ} {d : Fin n → ℕ} (h : IsGraphical d) :
    ErdosGallaiCond d := by
  rcases h with ⟨G, hG⟩
  classical
  constructor
  · have hdeg : ∑ i : Fin n, d i = ∑ i : Fin n, G.degree i :=
      Finset.sum_congr rfl fun i _ => (hG i).symm
    rw [hdeg, G.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  · intro k hk
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < k)
    let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k ≤ i.1)
    have hScard : S.card = k := card_filter_lt hk
    have hsplit : ∀ i ∈ S,
        d i = (G.neighborFinset i ∩ S).card + (G.neighborFinset i ∩ T).card := by
      intro i _
      rw [← hG i, ← G.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_inter, S, T, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hj
          by_cases hjk : j.1 < k
          · exact Or.inl ⟨hj, hjk⟩
          · exact Or.inr ⟨hj, by omega⟩
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_inter, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        omega
    have hsum_split : ∑ i ∈ S, d i =
        (∑ i ∈ S, (G.neighborFinset i ∩ S).card) +
        (∑ i ∈ S, (G.neighborFinset i ∩ T).card) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsplit
    -- Bound internal edges in S
    have hS_bound : ∑ i ∈ S, (G.neighborFinset i ∩ S).card ≤ k * (k - 1) := by
      have h1 : ∀ i ∈ S, (G.neighborFinset i ∩ S).card ≤ k - 1 := by
        intro i hi
        have hsub : G.neighborFinset i ∩ S ⊆ S.erase i := by
          intro j hj
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hj
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hj.1).symm, hj.2⟩
        calc (G.neighborFinset i ∩ S).card ≤ (S.erase i).card := Finset.card_le_card hsub
          _ = S.card - 1 := Finset.card_erase_of_mem hi
          _ = k - 1 := by rw [hScard]
      calc ∑ i ∈ S, (G.neighborFinset i ∩ S).card
          ≤ ∑ _i ∈ S, (k - 1) := Finset.sum_le_sum h1
        _ = S.card * (k - 1) := Finset.sum_const_nat (fun _ _ => rfl)
        _ = k * (k - 1) := by rw [hScard]
    -- Double count edges between S and T
    have hST_eq : ∑ i ∈ S, (G.neighborFinset i ∩ T).card =
        ∑ j ∈ T, (G.neighborFinset j ∩ S).card := by
      have hL : ∀ i ∈ S, (G.neighborFinset i ∩ T).card =
          ∑ j ∈ T, if G.Adj i j then 1 else 0 := by
        intro i _
        rw [← Finset.card_filter]
        congr 1
        ext j
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        exact and_comm
      have hR : ∀ j ∈ T, (G.neighborFinset j ∩ S).card =
          ∑ i ∈ S, if G.Adj i j then 1 else 0 := by
        intro j _
        rw [← Finset.card_filter]
        congr 1
        ext i
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
      rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    -- Bound each vertex in T by min (d j) k
    have hT_bound : ∑ j ∈ T, (G.neighborFinset j ∩ S).card ≤ ∑ j ∈ T, min (d j) k := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [le_min_iff]
      constructor
      · calc (G.neighborFinset j ∩ S).card
            ≤ (G.neighborFinset j).card := Finset.card_le_card Finset.inter_subset_left
          _ = G.degree j := G.card_neighborFinset_eq_degree j
          _ = d j := hG j
      · calc (G.neighborFinset j ∩ S).card
            ≤ S.card := Finset.card_le_card Finset.inter_subset_right
          _ = k := hScard
    calc ∑ i ∈ S, d i
        = (∑ i ∈ S, (G.neighborFinset i ∩ S).card) +
          (∑ j ∈ T, (G.neighborFinset j ∩ S).card) := by rw [hsum_split, hST_eq]
      _ ≤ k * (k - 1) + ∑ j ∈ T, min (d j) k := Nat.add_le_add hS_bound hT_bound

end Necessity

section Sufficiency

/-- Helper: adding a single missing edge `{u, v}` increases degrees of `u` and `v` by `1`. -/
private theorem add_edge_degrees {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : u ≠ v) (hnadj : ¬G.Adj u v) :
    ∃ G₁ : SimpleGraph (Fin n), ∀ i : Fin n,
      G₁.degree i = G.degree i + (if i = u ∨ i = v then 1 else 0) := by
  let G₁ : SimpleGraph (Fin n) :=
    { Adj := fun a b => G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      symm := ⟨by
        rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨by
        rintro a (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact G.loopless.irrefl a h
        · exact huv h
        · exact huv h.symm⟩ }
  refine ⟨G₁, fun i => ?_⟩
  rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  by_cases hiu : i = u
  · subst hiu
    have hset : G₁.neighborFinset i = insert v (G.neighborFinset i) := by
      ext b
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G₁]
      constructor
      · rintro (h | ⟨_, rfl⟩ | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl rfl
        · exact absurd h huv
      · rintro (rfl | h)
        · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
        · exact Or.inl h
    have hvnot : v ∉ G.neighborFinset i := by
      simp [SimpleGraph.mem_neighborFinset, hnadj]
    trans (insert v (G.neighborFinset i)).card
    · convert congrArg Finset.card hset
    · rw [Finset.card_insert_of_notMem hvnot]; simp
  · by_cases hiv : i = v
    · subst hiv
      have hset : G₁.neighborFinset i = insert u (G.neighborFinset i) := by
        ext b
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G₁]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨_, rfl⟩)
          · exact Or.inr h
          · exact absurd h.symm huv
          · exact Or.inl rfl
        · rintro (rfl | h)
          · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
          · exact Or.inl h
      have hunot : u ∉ G.neighborFinset i := by
        rw [SimpleGraph.mem_neighborFinset]
        exact fun h => hnadj h.symm
      trans (insert u (G.neighborFinset i)).card
      · convert congrArg Finset.card hset
      · rw [Finset.card_insert_of_notMem hunot]; simp
    · have hset : G₁.neighborFinset i = G.neighborFinset i := by
        ext b
        simp only [SimpleGraph.mem_neighborFinset, G₁]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
          · exact h
          · exact absurd h hiu
          · exact absurd h hiv
        · exact Or.inl
      trans (G.neighborFinset i).card
      · convert congrArg Finset.card hset
      · simp [hiu, hiv]

/-- Helper (Choudum 2-switch + edge addition): given 4 distinct vertices `u, v, w, z` with
`G.Adj w z`, `¬G.Adj u w`, and `¬G.Adj v z`, replacing edge `{w, z}` by `{u, w}` and `{v, z}`
increases the degrees of `u` and `v` by `1` while preserving all other degrees. -/
private theorem switch_edge_degrees {n : ℕ} (G : SimpleGraph (Fin n)) {u v w z : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (hGwz : G.Adj w z) (hnuw : ¬G.Adj u w) (hnvz : ¬G.Adj v z) :
    ∃ G₁ : SimpleGraph (Fin n), ∀ i : Fin n,
      G₁.degree i = G.degree i + (if i = u ∨ i = v then 1 else 0) := by
  let G₁ : SimpleGraph (Fin n) :=
    { Adj := fun a b =>
        (G.Adj a b ∧ ¬((a = w ∧ b = z) ∨ (a = z ∧ b = w))) ∨
        (a = u ∧ b = w) ∨ (a = w ∧ b = u) ∨
        (a = v ∧ b = z) ∨ (a = z ∧ b = v)
      symm := ⟨by
        rintro a b (⟨h, hnot⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨h.symm, fun h' => hnot (by tauto)⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      loopless := ⟨by
        rintro a (⟨h, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact G.loopless.irrefl a h
        · exact huw h
        · exact huw h.symm
        · exact hvz h
        · exact hvz h.symm⟩ }
  refine ⟨G₁, fun i => ?_⟩
  rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  by_cases hiu : i = u
  · subst hiu
    have hset : G₁.neighborFinset i = insert w (G.neighborFinset i) := by
      ext b
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G₁]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl rfl
        · exact absurd h huw
        · exact absurd h huv
        · exact absurd h huz
      · rintro (rfl | h)
        · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
        · exact Or.inl ⟨h, by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact huw h1; exact huz h1⟩
    have hwnot : w ∉ G.neighborFinset i := by simp [SimpleGraph.mem_neighborFinset, hnuw]
    trans (insert w (G.neighborFinset i)).card
    · convert congrArg Finset.card hset
    · rw [Finset.card_insert_of_notMem hwnot]; simp
  · by_cases hiv : i = v
    · subst hiv
      have hset : G₁.neighborFinset i = insert z (G.neighborFinset i) := by
        ext b
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G₁]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩)
          · exact Or.inr h
          · exact absurd h.symm huv
          · exact absurd h hvw
          · exact Or.inl rfl
          · exact absurd h hvz
        · rintro (rfl | h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩)))
          · exact Or.inl ⟨h, by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hvw h1; exact hvz h1⟩
      have hznot : z ∉ G.neighborFinset i := by simp [SimpleGraph.mem_neighborFinset, hnvz]
      trans (insert z (G.neighborFinset i)).card
      · convert congrArg Finset.card hset
      · rw [Finset.card_insert_of_notMem hznot]; simp
    · by_cases hiw : i = w
      · subst hiw
        have hset : G₁.neighborFinset i = insert u ((G.neighborFinset i).erase z) := by
          ext b
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, G₁]
          constructor
          · rintro (⟨h, hnot⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
            · exact Or.inr ⟨fun hb => hnot (Or.inl ⟨trivial, hb⟩), h⟩
            · exact absurd h.symm huw
            · exact Or.inl rfl
            · exact absurd h.symm hvw
            · exact absurd h hwz
          · rintro (rfl | ⟨hbz, h⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))
            · exact Or.inl ⟨h, by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hbz h2; exact hwz h1⟩
        have hunot : u ∉ (G.neighborFinset i).erase z := by
          intro hmem
          have := (Finset.mem_erase.mp hmem).2
          rw [SimpleGraph.mem_neighborFinset] at this
          exact hnuw this.symm
        have hzmem : z ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset G i z).mpr hGwz
        trans (insert u ((G.neighborFinset i).erase z)).card
        · convert congrArg Finset.card hset
        · rw [Finset.card_insert_of_notMem hunot, Finset.card_erase_of_mem hzmem]
          have hpos : 0 < (G.neighborFinset i).card := Finset.card_pos.mpr ⟨z, hzmem⟩
          simp only [hiu, hiv, or_self, ↓reduceIte, Nat.add_zero]
          omega
      · by_cases hiz : i = z
        · subst hiz
          have hset : G₁.neighborFinset i = insert v ((G.neighborFinset i).erase w) := by
            ext b
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, G₁]
            constructor
            · rintro (⟨h, hnot⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩)
              · exact Or.inr ⟨fun hb => hnot (Or.inr ⟨trivial, hb⟩), h⟩
              · exact absurd h.symm huz
              · exact absurd h.symm hwz
              · exact absurd h.symm hvz
              · exact Or.inl rfl
            · rintro (rfl | ⟨hbw, h⟩)
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))
              · exact Or.inl ⟨h, by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hwz h1.symm; exact hbw h2⟩
          have hvnot : v ∉ (G.neighborFinset i).erase w := by
            intro hmem
            have := (Finset.mem_erase.mp hmem).2
            rw [SimpleGraph.mem_neighborFinset] at this
            exact hnvz this.symm
          have hwmem : w ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset G i w).mpr hGwz.symm
          trans (insert v ((G.neighborFinset i).erase w)).card
          · convert congrArg Finset.card hset
          · rw [Finset.card_insert_of_notMem hvnot, Finset.card_erase_of_mem hwmem]
            have hpos : 0 < (G.neighborFinset i).card := Finset.card_pos.mpr ⟨w, hwmem⟩
            simp only [hiu, hiv, or_self, ↓reduceIte, Nat.add_zero]
            omega
        · have hset : G₁.neighborFinset i = G.neighborFinset i := by
            ext b
            simp only [SimpleGraph.mem_neighborFinset, G₁]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
              · exact h
              · exact absurd h hiu
              · exact absurd h hiw
              · exact absurd h hiv
              · exact absurd h hiz
            · intro h
              exact Or.inl ⟨h, by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hiw h1; exact hiz h1⟩
          trans (G.neighborFinset i).card
          · convert congrArg Finset.card hset
          · simp [hiu, hiv]

/-- Restricting a graphicality problem by dropping trailing zero-degree vertices. -/
private theorem isGraphical_of_trim_zeros {n m : ℕ} (hmn : m ≤ n) {d : Fin n → ℕ}
    (hzero : ∀ i : Fin n, m ≤ i.1 → d i = 0)
    (hgraph : IsGraphical (fun i : Fin m => d ⟨i.1, by omega⟩)) :
    IsGraphical d := by
  rcases hgraph with ⟨G, hG⟩
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun a b => ∃ (ha : a.1 < m) (hb : b.1 < m), G.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩
      symm := ⟨by rintro a b ⟨ha, hb, h⟩; exact ⟨hb, ha, h.symm⟩⟩
      loopless := ⟨by rintro a ⟨ha, _, h⟩; exact G.loopless.irrefl ⟨a.1, ha⟩ h⟩ }
  refine ⟨G', fun i => ?_⟩
  rw [← G'.card_neighborFinset_eq_degree]
  by_cases hi : i.1 < m
  · have hcard : (G'.neighborFinset i).card = (G.neighborFinset ⟨i.1, hi⟩).card := by
      refine Finset.card_bij (fun b hb => ⟨b.1, by
        rw [SimpleGraph.mem_neighborFinset] at hb; exact hb.2.1⟩) ?_ ?_ ?_
      · intro b hb
        rw [SimpleGraph.mem_neighborFinset] at hb ⊢
        exact hb.2.2
      · intro b₁ _ b₂ _ heq
        exact Fin.ext (Fin.mk.inj heq)
      · intro b hb
        rw [SimpleGraph.mem_neighborFinset] at hb
        refine ⟨⟨b.1, by omega⟩, ?_, Fin.ext rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact ⟨hi, b.2, hb⟩
    trans (G.neighborFinset ⟨i.1, hi⟩).card
    · convert hcard
    · rw [G.card_neighborFinset_eq_degree, hG ⟨i.1, hi⟩]
  · rw [hzero i (by omega)]
    have hempty : G'.neighborFinset i = ∅ := by
      ext b
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false, G']
      rintro ⟨ha, _, _⟩
      omega
    trans (∅ : Finset (Fin n)).card
    · convert congrArg Finset.card hempty
    · exact Finset.card_empty

/-- Trimming trailing zeros preserves `ErdosGallaiCond`. -/
private theorem erdosGallaiCond_trim_zeros {n m : ℕ} (hmn : m ≤ n) {d : Fin n → ℕ}
    (hzero : ∀ i : Fin n, m ≤ i.1 → d i = 0)
    (hEG : ErdosGallaiCond d) :
    ErdosGallaiCond (fun i : Fin m => d ⟨i.1, by omega⟩) := by
  rcases hEG with ⟨heven, hineq⟩
  constructor
  · have hsum : ∑ i : Fin m, d ⟨i.1, by omega⟩ = ∑ i : Fin n, d i := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin n => i.1 < m)))]
      · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j _; exact ⟨⟨j.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.2, Fin.ext rfl⟩
        · intro _ _; rfl
      · intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact hzero i hi
    rwa [hsum]
  · intro k hk
    have h := hineq k (by omega)
    have hL : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), d ⟨i.1, by omega⟩ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d i := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, by omega⟩, by simp [hj], Fin.ext rfl⟩
      · intro _ _; rfl
    have hR : ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), min (d ⟨i.1, by omega⟩) k =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d i) k := by
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 < m))]
      · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2.2⟩) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
        · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.1, by omega⟩, by simp [hj, j.2], Fin.ext rfl⟩
        · intro _ _; rfl
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.1
      · intro i hi hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hnot
        have hmle : m ≤ i.1 := by omega
        simp [hzero i hmle]
    rw [hL, hR]
    exact h

/-- One Choudum inductive step when all entries of `d` are strictly positive. -/
private theorem erdos_gallai_step_pos {S n : ℕ} {d : Fin n → ℕ}
    (hS : ∑ i : Fin n, d i = S) (hS0 : S ≠ 0) (hanti : Antitone d) (hEG : ErdosGallaiCond d)
    (hallpos : ∀ i : Fin n, 0 < d i)
    (ih : ∀ S' < S, ∀ {m : ℕ} {d' : Fin m → ℕ},
      ∑ i : Fin m, d' i = S' → Antitone d' → ErdosGallaiCond d' → IsGraphical d') :
    IsGraphical d := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hS
    exact hS0 hS.symm
  -- First check n ≥ 2 (from EG at k = 1)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have h1 := hEG.2 1 (le_refl 1)
    have hfiltL : Finset.univ.filter (fun i : Fin 1 => i.1 < 1) = {⟨0, by omega⟩} := by
      ext i; fin_cases i; simp
    have hfiltR : Finset.univ.filter (fun i : Fin 1 => 1 ≤ i.1) = ∅ := by
      ext i; fin_cases i; simp
    rw [hfiltL, hfiltR] at h1
    simp only [Finset.sum_singleton, Nat.sub_self, Nat.mul_zero, Finset.sum_empty,
      Nat.add_zero] at h1
    have := hallpos ⟨0, by omega⟩
    omega
  -- Also d 0 ≤ n - 1 from EG at k = 1
  have hd0_le : d ⟨0, hn_pos⟩ ≤ n - 1 := by
    have h1 := hEG.2 1 (by omega)
    have hfiltL : Finset.univ.filter (fun i : Fin n => i.1 < 1) = {⟨0, hn_pos⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    rw [hfiltL, Finset.sum_singleton] at h1
    have hR_le : ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.1), min (d i) 1 ≤ n - 1 := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.1), min (d i) 1
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.1), 1 :=
            Finset.sum_le_sum fun _ _ => Nat.min_le_right _ _
        _ = (Finset.univ.filter (fun i : Fin n => 1 ≤ i.1)).card := by simp
        _ = n - 1 := by
            have hcompl : (Finset.univ.filter (fun i : Fin n => i.1 < 1)).card +
                (Finset.univ.filter (fun i : Fin n => 1 ≤ i.1)).card = n := by
              rw [← Finset.card_union_of_disjoint]
              · have : Finset.univ.filter (fun i : Fin n => i.1 < 1) ∪
                    Finset.univ.filter (fun i : Fin n => 1 ≤ i.1) = Finset.univ := by
                  ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                    true_and, iff_true]; omega
                rw [this, Finset.card_univ, Fintype.card_fin]
              · rw [Finset.disjoint_left]; intro i hi1 hi2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
            rw [card_filter_lt (by omega)] at hcompl
            omega
    simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add] at h1
    omega
  -- Choose u = largest index < n - 1 with d u = d 0, and v = n - 1
  let Smax : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => i.1 < n - 1 ∧ d i = d ⟨0, hn_pos⟩)
  have hSmax_ne : Smax.Nonempty := ⟨⟨0, hn_pos⟩, by simp [Smax]; omega⟩
  let u : Fin n := Smax.max' hSmax_ne
  let v : Fin n := ⟨n - 1, by omega⟩
  have hu_mem : u ∈ Smax := Finset.max'_mem Smax hSmax_ne
  have hu_lt : u.1 < n - 1 := (Finset.mem_filter.mp hu_mem).2.1
  have hdu_eq : d u = d ⟨0, hn_pos⟩ := (Finset.mem_filter.mp hu_mem).2.2
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
  have huv_lt : u.1 < v.1 := hu_lt
  -- Every i ≤ u has d i = d 0
  have hd_eq_d0 : ∀ i : Fin n, i.1 ≤ u.1 → d i = d ⟨0, hn_pos⟩ := by
    intro i hi
    have h1 : d i ≤ d ⟨0, hn_pos⟩ := hanti (show (⟨0, hn_pos⟩ : Fin n) ≤ i from Nat.zero_le _)
    have h2 : d u ≤ d i := hanti hi
    omega
  -- Every i with u < i < n - 1 has d i < d 0
  have hd_lt_d0 : ∀ i : Fin n, u.1 < i.1 → i.1 < n - 1 → d i < d ⟨0, hn_pos⟩ := by
    intro i hui hin
    have hle : d i ≤ d ⟨0, hn_pos⟩ := hanti (show (⟨0, hn_pos⟩ : Fin n) ≤ i from Nat.zero_le _)
    have hne : d i ≠ d ⟨0, hn_pos⟩ := by
      intro heq
      have hmem : i ∈ Smax := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hin, heq⟩
      have := Finset.le_max' Smax i hmem
      change i.1 ≤ u.1 at this
      omega
    omega
  -- Define d' by decrementing u and v by 1
  let d' : Fin n → ℕ := fun i => if i = u ∨ i = v then d i - 1 else d i
  -- d' is antitone
  have hanti' : Antitone d' := by
    intro i j hij
    show d' j ≤ d' i
    dsimp only [d']
    have hdij : d j ≤ d i := hanti hij
    by_cases hju : j = u
    · subst hju
      have hi_eq : d i = d ⟨0, hn_pos⟩ := hd_eq_d0 i hij
      split_ifs <;> omega
    · by_cases hjv : j = v
      · subst hjv
        split_ifs <;> omega
      · have hjn : ¬(j = u ∨ j = v) := by tauto
        simp only [hjn, ↓reduceIte]
        by_cases hiu : i = u
        · subst hiu
          have hlt : u.1 < j.1 := lt_of_le_of_ne hij (fun h => hju (Fin.ext h).symm)
          have hjn1 : j.1 < n - 1 := by
            have := j.2
            have : j.1 ≠ n - 1 := fun h => hjv (Fin.ext h)
            omega
          have := hd_lt_d0 j hlt hjn1
          simp only [true_or, ↓reduceIte]
          omega
        · by_cases hiv : i = v
          · subst hiv
            have hij' : n - 1 ≤ j.1 := hij
            have : j.1 = n - 1 := by have := j.2; omega
            exact absurd (Fin.ext this) hjv
          · have hin : ¬(i = u ∨ i = v) := by tauto
            simp only [hin, ↓reduceIte]
            exact hdij
  -- Sum of d' is S - 2
  have hS' : ∑ i : Fin n, d' i = S - 2 := by
    have hsum_add : (∑ i : Fin n, d' i) + 2 = ∑ i : Fin n, d i := by
      have hdiff : ∑ i : Fin n, (d' i + if i = u ∨ i = v then 1 else 0) =
          ∑ i : Fin n, d i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [d']
        split_ifs
        · have := hallpos i; omega
        · omega
      rw [Finset.sum_add_distrib] at hdiff
      have h2 : ∑ i : Fin n, (if i = u ∨ i = v then 1 else 0) = 2 := by
        rw [← Finset.card_filter]
        have hpair : Finset.univ.filter (fun i : Fin n => i = u ∨ i = v) = {u, v} := by
          ext i; simp
        rw [hpair, Finset.card_pair huv]
      omega
    omega
  -- d' satisfies ErdosGallaiCond
  have hEG' : ErdosGallaiCond d' := by
    constructor
    · rw [hS']
      rcases hEG.1 with ⟨c, hc⟩
      have hSge2 : 2 ≤ S := by
        have hle : d u + d v ≤ ∑ i : Fin n, d i := by
          have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.sum_le_sum_of_subset (f := d) hsub
          rwa [Finset.sum_pair huv] at this
        have := hallpos u; have := hallpos v; omega
      refine ⟨c - 1, ?_⟩
      omega
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hku : u.1 < k
        · -- Case 1: u < k ≤ n
          have hEGk := hEG.2 k hk
          have hL : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d' i + 1 ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d i := by
            have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
                d' i + (if i = u then 1 else 0) ≤ d i := by
              intro i _
              dsimp only [d']
              split_ifs <;> have := hallpos i <;> omega
            have hsum := Finset.sum_le_sum h1
            rw [Finset.sum_add_distrib] at hsum
            have hu_in : u ∈ Finset.univ.filter (fun i : Fin n => i.1 < k) := by
              simp [hku]
            rw [Finset.sum_ite_eq'] at hsum
            simp only [hu_in, ↓reduceIte] at hsum
            exact hsum
          have hR : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d i) k ≤
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d' i) k) + 1 := by
            have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1),
                min (d i) k ≤ min (d' i) k + (if i = v then 1 else 0) := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hiu : i ≠ u := by intro h; subst h; omega
              dsimp only [d']
              split_ifs <;> omega
            have hsum := Finset.sum_le_sum h1
            rw [Finset.sum_add_distrib] at hsum
            have hv_le : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1),
                (if i = v then 1 else 0) ≤ 1 := by
              rw [Finset.sum_ite_eq']
              split_ifs <;> omega
            omega
          omega
        · -- Case 2: 1 ≤ k ≤ u
          have hk_le_u : k ≤ u.1 := by omega
          have hL_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d' i =
              k * d ⟨0, hn_pos⟩ := by
            have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
                d' i = d ⟨0, hn_pos⟩ := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hiu : i ≠ u := by intro h; subst h; omega
              have hiv : i ≠ v := by intro h; subst h; dsimp [v] at hi; omega
              simp only [d', hiu, hiv, or_self, ↓reduceIte]
              exact hd_eq_d0 i (by omega)
            rw [Finset.sum_congr rfl h1, Finset.sum_const_nat (fun _ _ => rfl),
                card_filter_lt hk]
          have hL_orig : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d i =
              k * d ⟨0, hn_pos⟩ := by
            have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
                d i = d ⟨0, hn_pos⟩ := fun i hi =>
              hd_eq_d0 i (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega)
            rw [Finset.sum_congr rfl h1, Finset.sum_const_nat (fun _ _ => rfl),
                card_filter_lt hk]
          -- Subcases on d 0 vs k
          by_cases hd0_lt : d ⟨0, hn_pos⟩ < k
          · -- Subcase 2b: d 0 ≤ k - 1
            rw [hL_eq]
            have : k * d ⟨0, hn_pos⟩ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
            omega
          · by_cases hd0_eq : d ⟨0, hn_pos⟩ = k
            · -- Subcase 2c: d 0 = k (uses parity!)
              rw [hL_eq, hd0_eq]
              -- Every i ≥ k has d' i ≤ d i ≤ d 0 = k, so min (d' i) k = d' i
              have hmin_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1),
                  min (d' i) k =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), d' i := by
                refine Finset.sum_congr rfl fun i _ => Nat.min_eq_left ?_
                have h1 : d' i ≤ d i := by dsimp [d']; split_ifs <;> omega
                have h2 : d i ≤ d ⟨0, hn_pos⟩ := hanti (show (⟨0, hn_pos⟩ : Fin n) ≤ i from Nat.zero_le _)
                omega
              rw [hmin_eq]
              -- Sum over i ≥ k of d i is ≥ d u + d v ≥ k + 1, and has same parity as k^2
              have hsum_split :
                  (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d i) +
                  (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), d i) = S := by
                rw [← Finset.sum_union]
                · convert hS
                  ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                    true_and, iff_true]; omega
                · rw [Finset.disjoint_left]; intro i h1 h2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
              have htail_ge : k + 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), d i := by
                have hsub : ({u, v} : Finset (Fin n)) ⊆
                    Finset.univ.filter (fun i : Fin n => k ≤ i.1) := by
                  intro i hi
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases hi with rfl | rfl
                  · exact hk_le_u
                  · show k ≤ n - 1; omega
                have hle := Finset.sum_le_sum_of_subset (f := d) hsub
                rw [Finset.sum_pair huv, hdu_eq, hd0_eq] at hle
                have := hallpos v
                omega
              -- By parity of S = k * k + tail, tail cannot be k + 1
              have htail_ge2 : k + 2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), d i := by
                by_contra hlt
                have htail_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), d i = k + 1 := by
                  omega
                rw [hL_orig, hd0_eq, htail_eq] at hsum_split
                rcases hEG.1 with ⟨c, hc⟩
                have hkk : Even (k * k + k) := by
                  have : k * k + k = k * (k + 1) := by ring
                  rw [this]
                  exact Nat.even_mul_succ_self k
                rcases hkk with ⟨m, hm⟩
                omega
              -- And tail' = tail - 2
              have htail' : (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), d' i) + 2 =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), d i := by
                have hsum_split' :
                    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d' i) +
                    (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), d' i) = S - 2 := by
                  rw [← Finset.sum_union]
                  · convert hS'
                    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                      true_and, iff_true]; omega
                  · rw [Finset.disjoint_left]; intro i h1 h2
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
                rw [hL_eq, hd0_eq] at hsum_split'
                rw [hL_orig, hd0_eq] at hsum_split
                omega
              have hkk1 : k * k = k * (k - 1) + k := by
                calc k * k = k * (k - 1 + 1) := by congr 1; omega
                  _ = k * (k - 1) + k := by rw [Nat.mul_add, Nat.mul_one]
              omega
            · -- Subcase 2a & 2d: d 0 ≥ k + 1
              have hd0_ge : k + 1 ≤ d ⟨0, hn_pos⟩ := by omega
              by_cases hdv_ge : k + 1 ≤ d v
              · -- Subcase 2a: d u = d 0 ≥ k + 1 and d v ≥ k + 1, so min (d' i) k = min (d i) k
                have hR_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d' i) k =
                    ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d i) k := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  dsimp only [d']
                  split_ifs with h
                  · rcases h with rfl | rfl <;> omega
                  · rfl
                rw [hL_eq, hR_eq, ← hL_orig]
                exact hEG.2 k hk
              · -- Subcase 2d: d 0 ≥ k + 1 and d v ≤ k
                have hdv_le : d v ≤ k := by omega
                -- RHS'(k) = RHS(k) - 1, so it suffices to show LHS(k) < RHS(k)
                have hR_diff : (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d' i) k) + 1 =
                    ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d i) k := by
                  have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1),
                      min (d' i) k + (if i = v then 1 else 0) = min (d i) k := by
                    intro i _
                    dsimp only [d']
                    by_cases hiv : i = v
                    · subst hiv
                      have hposv := hallpos v
                      simp only [or_true, ↓reduceIte]
                      omega
                    · by_cases hiu : i = u
                      · subst hiu
                        simp only [true_or, hiv, ↓reduceIte, Nat.add_zero]
                        omega
                      · simp only [hiu, hiv, or_self, ↓reduceIte, Nat.add_zero]
                  have hsum := Finset.sum_congr rfl h1
                  rw [Finset.sum_add_distrib] at hsum
                  have hv_in : v ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1) := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]; omega
                  rw [Finset.sum_ite_eq'] at hsum
                  simp only [hv_in, ↓reduceIte] at hsum
                  exact hsum
                -- Prove LHS(k) < RHS(k) by contradiction using EG(k + 1)
                have hEGk := hEG.2 k hk
                have hstrict : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d i <
                    k * (k - 1) + ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d i) k := by
                  by_contra hnot
                  have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d i =
                      k * (k - 1) + ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d i) k := by
                    omega
                  -- Count c = #{i ≥ k + 1 | d i ≥ k + 1}
                  let C : Finset (Fin n) :=
                    Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.1 ∧ k + 1 ≤ d i)
                  let c := C.card
                  let kFin : Fin n := ⟨k, by omega⟩
                  have hdk_eq : d kFin = d ⟨0, hn_pos⟩ := hd_eq_d0 kFin hk_le_u
                  -- Lower bound ∑_{i ≥ k} min (d i) k ≥ (c + 1) * k + 1
                  have htail_lb : (c + 1) * k + 1 ≤
                      ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d i) k := by
                    have hsub : insert kFin (insert v C) ⊆
                        Finset.univ.filter (fun i : Fin n => k ≤ i.1) := by
                      intro i hi
                      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                        true_and, C] at hi ⊢
                      rcases hi with rfl | rfl | ⟨hi1, _⟩
                      · dsimp [kFin]; omega
                      · dsimp [v]; omega
                      · omega
                    have hle := Finset.sum_le_sum_of_subset (f := fun i => min (d i) k) hsub
                    have hv_notC : v ∉ C := by
                      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                    have hk_notvC : kFin ∉ insert v C := by
                      simp only [Finset.mem_insert, C, Finset.mem_filter, Finset.mem_univ,
                        true_and, Fin.ext_iff, kFin, v]
                      omega
                    rw [Finset.sum_insert hk_notvC, Finset.sum_insert hv_notC] at hle
                    have hCsum : ∑ i ∈ C, min (d i) k = c * k := by
                      have h1 : ∀ i ∈ C, min (d i) k = k := by
                        intro i hi
                        have := (Finset.mem_filter.mp hi).2.2
                        omega
                      rw [Finset.sum_congr rfl h1, Finset.sum_const_nat (fun _ _ => rfl)]
                    rw [hCsum] at hle
                    have hmin_k : min (d kFin) k = k := by omega
                    have hmin_v : 1 ≤ min (d v) k := by have := hallpos v; omega
                    rw [hmin_k] at hle
                    have hring : (c + 1) * k = k + c * k := by ring
                    omega
                  -- Deduce d 0 ≥ k + c + 1
                  have hd0_lb : k + c + 1 ≤ d ⟨0, hn_pos⟩ := by
                    rw [hL_orig] at heq
                    have hmul_gt : k * (k + c) < k * d ⟨0, hn_pos⟩ := by
                      have h1 : k * (k - 1) + ((c + 1) * k + 1) = k * (k + c) + 1 := by
                        have hk1 : k * (k - 1) + k = k * k := by
                          calc k * (k - 1) + k = k * (k - 1) + k * 1 := by simp
                            _ = k * (k - 1 + 1) := (Nat.mul_add k (k - 1) 1).symm
                            _ = k * k := by congr 1; omega
                        have h2 : (c + 1) * k = c * k + k := by ring
                        have h3 : k * (k + c) = k * k + c * k := by ring
                        omega
                      omega
                    have := Nat.lt_of_mul_lt_mul_left hmul_gt
                    omega
                  -- Compare with EG(k + 1)
                  have hEGk1 := hEG.2 (k + 1) (by omega)
                  have hL1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k + 1), d i =
                      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), d i) +
                      d ⟨0, hn_pos⟩ := by
                    have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < k + 1) =
                        insert kFin (Finset.univ.filter (fun i : Fin n => i.1 < k)) := by
                      ext i
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_insert, Fin.ext_iff, kFin]
                      omega
                    have hnotmem : kFin ∉ Finset.univ.filter (fun i : Fin n => i.1 < k) := by
                      simp [kFin]
                    rw [hfilt, Finset.sum_insert hnotmem, hdk_eq, Nat.add_comm]
                  have hR1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.1),
                        min (d i) (k + 1)) + k =
                      (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), min (d i) k) + c := by
                    have hstep : ∀ i ∈ Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.1),
                        min (d i) (k + 1) = min (d i) k + (if k + 1 ≤ d i then 1 else 0) := by
                      intro i _; split_ifs <;> omega
                    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
                    have hc_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.1),
                        (if k + 1 ≤ d i then 1 else 0) = c := by
                      rw [← Finset.card_filter]
                      congr 1
                      ext i
                      simp [C]
                    rw [hc_eq]
                    have hfilt : Finset.univ.filter (fun i : Fin n => k ≤ i.1) =
                        insert kFin (Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.1)) := by
                      ext i
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_insert, Fin.ext_iff, kFin]
                      omega
                    have hnotmem : kFin ∉ Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.1) := by
                      simp [kFin]
                    rw [hfilt, Finset.sum_insert hnotmem]
                    have hmin_k : min (d kFin) k = k := by omega
                    rw [hmin_k]
                    omega
                  have hkk : (k + 1) * k = k * (k - 1) + 2 * k := by
                    have hk1 : k * (k - 1) + k = k * k := by
                      calc k * (k - 1) + k = k * (k - 1) + k * 1 := by simp
                        _ = k * (k - 1 + 1) := (Nat.mul_add k (k - 1) 1).symm
                        _ = k * k := by congr 1; omega
                    have : (k + 1) * k = k * k + k := by ring
                    omega
                  simp only [Nat.add_sub_cancel] at hEGk1
                  omega
                rw [hL_eq, ← hL_orig]
                omega
  -- Apply induction hypothesis to d' (sum is S - 2 < S)
  have hS_lt : S - 2 < S := by omega
  obtain ⟨G', hG'⟩ := ih (S - 2) hS_lt hS' hanti' hEG'
  classical
  by_cases hadj_uv : G'.Adj u v
  · -- Choudum's 2-switch case: G'.Adj u v
    -- Find w ≠ u with ¬G'.Adj u w
    have hdeg_u_lt : (G'.neighborFinset u).card < (Finset.univ.erase u).card := by
      rw [G'.card_neighborFinset_eq_degree, hG' u, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]
      simp only [d', true_or, ↓reduceIte, hdu_eq]
      have := hallpos ⟨0, hn_pos⟩
      omega
    have hnot_sub : ¬(Finset.univ.erase u ⊆ G'.neighborFinset u) := fun hsub =>
      Nat.not_lt.mpr (Finset.card_le_card hsub) hdeg_u_lt
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨w, hw_mem, hw_notadj⟩ := hnot_sub
    have huw : u ≠ w := (Finset.mem_erase.mp hw_mem).1.symm
    rw [SimpleGraph.mem_neighborFinset] at hw_notadj
    have hvw : v ≠ w := fun h => hw_notadj (h ▸ hadj_uv)
    -- Find z ∈ N(w) \ {v} with z ∉ N(v) \ {u}
    have hdeg_gt : ((G'.neighborFinset v).erase u).card <
        ((G'.neighborFinset w).erase v).card := by
      have hu_in_v : u ∈ G'.neighborFinset v := (SimpleGraph.mem_neighborFinset G' v u).mpr hadj_uv.symm
      rw [Finset.card_erase_of_mem hu_in_v, G'.card_neighborFinset_eq_degree, hG' v]
      have h1 : (G'.neighborFinset w).card - 1 ≤ ((G'.neighborFinset w).erase v).card :=
        Finset.pred_card_le_card_erase
      rw [G'.card_neighborFinset_eq_degree, hG' w] at h1
      have hdw_ge_dv : d v ≤ d w := hanti (Nat.le_sub_one_of_lt w.2)
      have hdw_eq : d' w = d w := by simp [d', huw.symm, hvw.symm]
      have hdv_eq : d' v = d v - 1 := by simp [d']
      have hpos_v : 0 < d' v := by
        rw [← hG' v, ← G'.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, hu_in_v⟩
      rw [hdw_eq] at h1
      rw [hdv_eq] at hpos_v ⊢
      omega
    have hnot_sub2 : ¬((G'.neighborFinset w).erase v ⊆ (G'.neighborFinset v).erase u) :=
      fun hsub => Nat.not_lt.mpr (Finset.card_le_card hsub) hdeg_gt
    rw [Finset.not_subset] at hnot_sub2
    obtain ⟨z, hz_mem, hz_notmem⟩ := hnot_sub2
    have hvz : v ≠ z := (Finset.mem_erase.mp hz_mem).1.symm
    have hGwz : G'.Adj w z := (SimpleGraph.mem_neighborFinset G' w z).mp (Finset.mem_erase.mp hz_mem).2
    have hwz : w ≠ z := G'.ne_of_adj hGwz
    have huz : u ≠ z := fun h => hw_notadj (h ▸ hGwz.symm)
    have hnvz : ¬G'.Adj v z := by
      intro hadj
      apply hz_notmem
      exact Finset.mem_erase.mpr ⟨huz.symm, (SimpleGraph.mem_neighborFinset G' v z).mpr hadj⟩
    obtain ⟨G₁, hG₁⟩ := switch_edge_degrees G' huv huw huz hvw hvz hwz hGwz hw_notadj hnvz
    refine ⟨G₁, fun i => ?_⟩
    have hi1 := hG₁ i
    have hi' := hG' i
    dsimp only [d'] at hi'
    convert hi1 using 0
    split_ifs at hi1 hi' ⊢ <;> have := hallpos i <;> omega
  · -- Direct case: ¬G'.Adj u v, just add edge {u, v}
    obtain ⟨G₁, hG₁⟩ := add_edge_degrees G' huv hadj_uv
    refine ⟨G₁, fun i => ?_⟩
    have hi1 := hG₁ i
    have hi' := hG' i
    dsimp only [d'] at hi'
    split_ifs at hi1 hi' ⊢ <;> have := hallpos i <;> omega

/-- Main Choudum induction: proved for all `n` and `d : Fin n → ℕ` by strong induction on
`∑ i, d i`. -/
private theorem erdos_gallai_sufficiency_aux :
    ∀ S : ℕ, ∀ {n : ℕ} {d : Fin n → ℕ},
      ∑ i : Fin n, d i = S → Antitone d → ErdosGallaiCond d → IsGraphical d := by
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro n d hS hanti hEG
    by_cases hS0 : S = 0
    · -- Base case: all degrees are 0
      subst hS0
      refine ⟨⊥, fun i => ?_⟩
      have hi0 : d i = 0 := by
        have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
        omega
      simp [hi0]
    · by_cases hallpos : ∀ i : Fin n, 0 < d i
      · exact erdos_gallai_step_pos hS hS0 hanti hEG hallpos ih
      · push Not at hallpos
        obtain ⟨i₀, hi₀⟩ := hallpos
        let Z : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => d i = 0)
        have hZ_ne : Z.Nonempty := ⟨i₀, by simp [Z]; omega⟩
        let mFin : Fin n := Z.min' hZ_ne
        have hm_mem : mFin ∈ Z := Finset.min'_mem Z hZ_ne
        have hdm0 : d mFin = 0 := (Finset.mem_filter.mp hm_mem).2
        have hzero : ∀ i : Fin n, mFin.1 ≤ i.1 → d i = 0 := by
          intro i hi
          have := hanti hi
          omega
        refine isGraphical_of_trim_zeros (le_of_lt mFin.2) hzero ?_
        have hEG_trim := erdosGallaiCond_trim_zeros (le_of_lt mFin.2) hzero hEG
        have hanti_trim : Antitone (fun i : Fin mFin.1 => d ⟨i.1, by omega⟩) :=
          fun _ _ hab => hanti hab
        have hallpos_trim : ∀ i : Fin mFin.1, 0 < d ⟨i.1, by omega⟩ := by
          intro i
          by_contra h0
          have hd0 : d ⟨i.1, by omega⟩ = 0 := by omega
          have hmem : (⟨i.1, by omega⟩ : Fin n) ∈ Z := by simp [Z, hd0]
          have hle := Finset.min'_le Z ⟨i.1, by omega⟩ hmem
          change mFin.1 ≤ i.1 at hle
          have := i.2
          omega
        have hS_trim : ∑ i : Fin mFin.1, d ⟨i.1, by omega⟩ = S := by
          rw [← hS]
          symm
          rw [← Finset.sum_subset
            (Finset.subset_univ (Finset.univ.filter (fun i : Fin n => i.1 < mFin.1)))]
          · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro j _; exact ⟨⟨j.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.2, Fin.ext rfl⟩
            · intro _ _; rfl
          · intro i _ hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            exact hzero i hi
        exact erdos_gallai_step_pos hS_trim hS0 hanti_trim hEG_trim hallpos_trim ih

/-- **Sufficiency of the Erdős–Gallai conditions**: every antitone sequence `d : Fin n → ℕ`
satisfying `ErdosGallaiCond d` is the degree sequence of a simple graph on `Fin n`. -/
theorem erdos_gallai_sufficiency {n : ℕ} {d : Fin n → ℕ}
    (hanti : Antitone d) (hEG : ErdosGallaiCond d) : IsGraphical d :=
  erdos_gallai_sufficiency_aux (∑ i : Fin n, d i) rfl hanti hEG

/-- **Erdős–Gallai theorem**: a non-increasing sequence `d : Fin n → ℕ` is the degree sequence
of a simple graph on `Fin n` if and only if `∑ i, d i` is even and for every `k ≤ n`,
`∑_{i < k} d i ≤ k * (k - 1) + ∑_{i ≥ k} min (d i) k`. -/
theorem erdos_gallai {n : ℕ} {d : Fin n → ℕ} (hanti : Antitone d) :
    IsGraphical d ↔ ErdosGallaiCond d :=
  ⟨erdos_gallai_necessity, erdos_gallai_sufficiency hanti⟩

end Sufficiency

end ErdosGallai
