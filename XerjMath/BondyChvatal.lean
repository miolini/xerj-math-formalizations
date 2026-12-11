module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Logic.Relation

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Defs

/-!
# Bondy–Chvátal theorem

This file proves the Bondy–Chvátal theorem (`Q273037` in the Xerj Math observatory / Mathlib 1000+
list) for finite simple graphs on at least 3 vertices, together with its closure form and
Ore's and Dirac's theorems as immediate corollaries:

* `SimpleGraph.isHamiltonian_sup_fromEdgeSet_iff`: adding an edge `{u, v}` with
  `G.degree u + G.degree v ≥ Fintype.card V` does not change whether `G` is Hamiltonian.
* `SimpleGraph.isHamiltonian_iff_of_bondyChvatal_reflTransGen`: iterating Bondy–Chvátal edge
  additions preserves Hamiltonicity.
* `SimpleGraph.exists_bondyChvatal_closure`: every finite graph on `≥ 3` vertices has a
  Bondy–Chvátal closed supergraph with the same Hamiltonicity.
* `SimpleGraph.isHamiltonian_of_ore`: Ore's theorem.
* `SimpleGraph.isHamiltonian_of_dirac`: Dirac's theorem.
-/

open Finset SimpleGraph

namespace BondyChvatal

private lemma cycleGraph_adj_iff_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ a = b + 1 ∨ b = a + 1 := by
  rw [cycleGraph_adj']
  have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  constructor
  · rintro (h | h)
    · left
      have hsub : a - b = 1 := Fin.ext (h.trans h1.symm)
      rw [← hsub, add_sub_cancel]
    · right
      have hsub : b - a = 1 := Fin.ext (h.trans h1.symm)
      rw [← hsub, add_sub_cancel]
  · rintro (rfl | rfl)
    · left
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    · right
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma isHamiltonian_of_cycle_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [NeZero (Fintype.card V)] (hcard : 3 ≤ Fintype.card V)
    (e : Fin (Fintype.card V) ≃ V)
    (hadj : ∀ k : Fin (Fintype.card V), G.Adj (e k) (e (k + 1))) :
    G.IsHamiltonian := by
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard]
  refine ⟨⟨⟨e, fun {a b} hab => ?_⟩, e.injective⟩⟩
  rw [cycleGraph_adj_iff_add_one hcard] at hab
  rcases hab with rfl | rfl
  · exact (hadj b).symm
  · exact hadj a

private lemma exists_hamiltonian_of_path_and_deg_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (f : Fin (Fintype.card V) ≃ V)
    (hpath : ∀ (j : ℕ) (hj : j + 1 < Fintype.card V),
      G.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩))
    (hdeg : Fintype.card V ≤
      G.degree (f ⟨0, by omega⟩) + G.degree (f ⟨Fintype.card V - 1, by omega⟩)) :
    G.IsHamiltonian := by
  let n := Fintype.card V
  let u := f ⟨0, by omega⟩
  let v := f ⟨n - 1, by omega⟩
  have hdeg' : n ≤ G.degree u + G.degree v := hdeg
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj u (f ⟨i.1 + 1, by omega⟩))
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj v (f ⟨i.1, by omega⟩))
  have hA_card : A.card = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => f ⟨i.1 + 1, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (SimpleGraph.mem_neighborFinset G u _).mpr hi
    · intro i₁ _ i₂ _ h
      have h' := f.injective h
      exact Fin.ext (by simpa [Fin.ext_iff] using h')
    · intro w hw
      have hadj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
      have hne : w ≠ u := hadj.ne.symm
      let idx := f.symm w
      have hidx_pos : 0 < idx.1 := by
        by_contra h0
        have hzero : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have : w = u := by
          calc
            w = f idx := (f.apply_symm_apply w).symm
            _ = f ⟨0, by omega⟩ := by rw [hzero]
        exact hne this
      refine ⟨⟨idx.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨idx.1 - 1 + 1, by omega⟩ : Fin n) = idx := Fin.ext (by dsimp; omega)
        rw [heq, f.apply_symm_apply]
        exact hadj
      · have heq : (⟨idx.1 - 1 + 1, by omega⟩ : Fin n) = idx := Fin.ext (by dsimp; omega)
        rw [heq, f.apply_symm_apply]
  have hB_card : B.card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => f ⟨i.1, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (SimpleGraph.mem_neighborFinset G v _).mpr hi
    · intro i₁ _ i₂ _ h
      have h' := f.injective h
      exact Fin.ext (by simpa [Fin.ext_iff] using h')
    · intro w hw
      have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      have hne : w ≠ v := hadj.ne.symm
      let idx := f.symm w
      have hidx_lt : idx.1 < n - 1 := by
        by_contra hge
        have hlast : idx = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have : w = v := by
          calc
            w = f idx := (f.apply_symm_apply w).symm
            _ = f ⟨n - 1, by omega⟩ := by rw [hlast]
        exact hne this
      refine ⟨⟨idx.1, hidx_lt⟩, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨idx.1, by omega⟩ : Fin n) = idx := Fin.ext rfl
        rw [heq, f.apply_symm_apply]
        exact hadj
      · have heq : (⟨idx.1, by omega⟩ : Fin n) = idx := Fin.ext rfl
        rw [heq, f.apply_symm_apply]
  have hinter : (A ∩ B).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hunion : (A ∪ B).card ≤ n - 1 := by
      calc
        (A ∪ B).card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ _
        _ = n - 1 := Fintype.card_fin (n - 1)
    have hsum := Finset.card_union_add_card_inter A B
    rw [hemp, Finset.card_empty, add_zero, hA_card, hB_card] at hsum
    omega
  obtain ⟨i, hi⟩ := hinter
  have hiA : G.Adj u (f ⟨i.1 + 1, by omega⟩) := by
    have := (Finset.mem_inter.mp hi).1
    simpa [A] using this
  have hiB : G.Adj v (f ⟨i.1, by omega⟩) := by
    have := (Finset.mem_inter.mp hi).2
    simpa [B] using this
  -- Define the involution σ : Fin n ≃ Fin n reversing the suffix (i, n - 1]
  let σFun : Fin n → Fin n := fun k =>
    if hk : k.1 ≤ i.1 then k else ⟨n + i.1 - k.1, by have := k.2; have := i.2; omega⟩
  have hσ_inv : Function.Involutive σFun := by
    intro k
    have hk_lt : k.1 < n := k.2
    have hi_lt : i.1 < n - 1 := i.2
    by_cases hk : k.1 ≤ i.1
    · simp [σFun, hk]
    · have hk' : ¬ (n + i.1 - k.1 ≤ i.1) := by omega
      apply Fin.ext
      simp only [σFun, hk, ↓reduceDIte, hk', Fin.val_mk]
      omega
  let σ : Fin n ≃ Fin n := hσ_inv.toPerm σFun
  have : NeZero n := ⟨by omega⟩
  refine isHamiltonian_of_cycle_equiv hcard (σ.trans f) fun k => ?_
  change G.Adj (f (σFun k)) (f (σFun (k + 1)))
  have hk_lt : k.1 < n := k.2
  have hi_lt : i.1 < n - 1 := i.2
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  by_cases hlt : k.1 < i.1
  · have hk1 : (k + 1).val = k.1 + 1 := by
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
    have hle1 : k.1 ≤ i.1 := by omega
    have hle2 : (k + 1).val ≤ i.1 := by omega
    have h1 : σFun k = ⟨k.1, k.2⟩ := by simp [σFun, hle1]
    have h2 : σFun (k + 1) = ⟨k.1 + 1, by omega⟩ := by
      apply Fin.ext
      simp only [σFun, hle2, ↓reduceDIte]
      exact hk1
    rw [h1, h2]
    exact hpath k.1 (by omega)
  · by_cases heq : k.1 = i.1
    · have hk1 : (k + 1).val = i.1 + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
        omega
      have hle1 : k.1 ≤ i.1 := by omega
      have hle2 : ¬ (k + 1).val ≤ i.1 := by omega
      have h1 : σFun k = ⟨i.1, by omega⟩ := by
        apply Fin.ext
        simp only [σFun, hle1, ↓reduceDIte]
        exact heq
      have h2 : σFun (k + 1) = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        simp only [σFun, hle2, ↓reduceDIte, Fin.val_mk]
        rw [hk1]
        omega
      rw [h1, h2]
      exact hiB.symm
    · by_cases hlast : k.1 + 1 < n
      · have hk1 : (k + 1).val = k.1 + 1 := by
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
        have hle1 : ¬ k.1 ≤ i.1 := by omega
        have hle2 : ¬ (k + 1).val ≤ i.1 := by omega
        have h1 : σFun k = ⟨n + i.1 - k.1 - 1 + 1, by omega⟩ := by
          apply Fin.ext
          simp only [σFun, hle1, ↓reduceDIte, Fin.val_mk]
          omega
        have h2 : σFun (k + 1) = ⟨n + i.1 - k.1 - 1, by omega⟩ := by
          apply Fin.ext
          simp only [σFun, hle2, ↓reduceDIte, Fin.val_mk]
          rw [hk1]
          omega
        rw [h1, h2]
        exact (hpath (n + i.1 - k.1 - 1) (by omega)).symm
      · have hk_last : k.1 = n - 1 := by omega
        have hk1 : (k + 1).val = 0 := by
          rw [Fin.val_add, h1val, show k.1 + 1 = n by omega, Nat.mod_self]
        have hle1 : ¬ k.1 ≤ i.1 := by omega
        have hle2 : (k + 1).val ≤ i.1 := by omega
        have h1 : σFun k = ⟨i.1 + 1, by omega⟩ := by
          apply Fin.ext
          simp only [σFun, hle1, ↓reduceDIte, Fin.val_mk]
          omega
        have h2 : σFun (k + 1) = ⟨0, by omega⟩ := by
          apply Fin.ext
          simp only [σFun, hle2, ↓reduceDIte]
          exact hk1
        rw [h1, h2]
        exact hiA.symm

end BondyChvatal

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bondy–Chvátal theorem** (single-edge step): for a finite simple graph `G` on at least 3
vertices and distinct vertices `u ≠ v` with `G.degree u + G.degree v ≥ Fintype.card V`,
adding the edge `{u, v}` preserves Hamiltonicity. -/
theorem isHamiltonian_sup_fromEdgeSet_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V) {u v : V} (huv : u ≠ v)
    (hdeg : Fintype.card V ≤ G.degree u + G.degree v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsHamiltonian ↔ G.IsHamiltonian := by
  refine ⟨fun hG' => ?_, fun hG => hG.mono le_sup_left⟩
  by_cases hadj_uv : G.Adj u v
  · have hle : G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ≤ G := by
      refine sup_le le_rfl ?_
      intro a b hab
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hab
      rcases Sym2.eq_iff.mp hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_uv
      · exact hadj_uv.symm
    exact hG'.mono hle
  let n := Fintype.card V
  have : NeZero n := ⟨by omega⟩
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard] at hG'
  obtain ⟨c⟩ := hG'
  have hbij : Function.Bijective (c : Fin n → V) :=
    (Fintype.bijective_iff_injective_and_card (c : Fin n → V)).mpr ⟨c.injective, Fintype.card_fin n⟩
  let e : Fin n ≃ V := Equiv.ofBijective (c : Fin n → V) hbij
  have he_adj : ∀ k : Fin n,
      (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj (e k) (e (k + 1)) := by
    intro k
    have hcyc : (cycleGraph n).Adj k (k + 1) :=
      (BondyChvatal.cycleGraph_adj_iff_add_one hcard k (k + 1)).mpr (Or.inr rfl)
    exact c.toHom.map_rel hcyc
  by_cases hall : ∀ k : Fin n, G.Adj (e k) (e (k + 1))
  · exact BondyChvatal.isHamiltonian_of_cycle_equiv hcard e hall
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hk₀_sup := he_adj k₀
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hk₀_sup
    have hsym : s(e k₀, e (k₀ + 1)) = s(u, v) := (hk₀_sup.resolve_left hk₀).1
    have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
    have hneg1 : (⟨n - 1, by omega⟩ : Fin n) = -1 := by
      apply Fin.ext
      rw [Fin.val_neg, h1val]
      simp
      omega
    have hzero : (⟨0, by omega⟩ : Fin n) = 0 := rfl
    have hsucc : ∀ (j : ℕ) (hj : j + 1 < n),
        (⟨j + 1, hj⟩ : Fin n) = (⟨j, by omega⟩ : Fin n) + 1 := by
      intro j hj
      apply Fin.ext
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hj]
    rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · -- e k₀ = u, e (k₀ + 1) = v; traverse backwards from k₀: f j = e (k₀ - j)
      let rot : Fin n ≃ Fin n := Equiv.subLeft k₀
      let f : Fin n ≃ V := rot.trans e
      have hf0 : f ⟨0, by omega⟩ = u := by
        change e (k₀ - ⟨0, by omega⟩) = u
        rw [hzero, sub_zero, hu]
      have hflast : f ⟨n - 1, by omega⟩ = v := by
        change e (k₀ - ⟨n - 1, by omega⟩) = v
        rw [hneg1, sub_neg_eq_add, hv]
      have hdeg_f : Fintype.card V ≤ G.degree (f ⟨0, by omega⟩) + G.degree (f ⟨n - 1, by omega⟩) := by
        rw [hf0, hflast]
        exact hdeg
      refine BondyChvatal.exists_hamiltonian_of_path_and_deg_sum hcard f ?_ hdeg_f
      intro j hj
      have hstep : rot ⟨j + 1, hj⟩ + 1 = rot ⟨j, by omega⟩ := by
        change (k₀ - ⟨j + 1, hj⟩) + 1 = k₀ - ⟨j, by omega⟩
        rw [hsucc j hj, sub_add_eq_sub_sub, sub_add_cancel]
      have hadj' : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj
          (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩) := by
        have h := he_adj (rot ⟨j + 1, hj⟩)
        rw [hstep] at h
        exact h.symm
      simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hadj'
      refine hadj'.resolve_right ?_
      rintro ⟨heq, _⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : rot ⟨j, by omega⟩ = k₀ := e.injective (h1.trans hu.symm)
        have h2' : rot ⟨j + 1, hj⟩ = k₀ + 1 := e.injective (h2.trans hv.symm)
        have h0' : (⟨j, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
          apply rot.injective
          change rot ⟨j, by omega⟩ = k₀ - ⟨0, by omega⟩
          rw [h1', hzero, sub_zero]
        have hdiff : (⟨j + 1, hj⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          apply rot.injective
          change rot ⟨j + 1, hj⟩ = k₀ - ⟨n - 1, by omega⟩
          rw [h2', hneg1, sub_neg_eq_add]
        simp only [Fin.ext_iff] at hdiff h0'
        omega
      · have h2' : rot ⟨j + 1, hj⟩ = k₀ := e.injective (h2.trans hu.symm)
        have h2'' : (⟨j + 1, hj⟩ : Fin n) = ⟨0, by omega⟩ := by
          apply rot.injective
          change rot ⟨j + 1, hj⟩ = k₀ - ⟨0, by omega⟩
          rw [h2', hzero, sub_zero]
        simp only [Fin.ext_iff] at h2''
        omega
    · -- e k₀ = v, e (k₀ + 1) = u; traverse forwards from k₀ + 1: f j = e (k₀ + 1 + j)
      let rot : Fin n ≃ Fin n := Equiv.addLeft (k₀ + 1)
      let f : Fin n ≃ V := rot.trans e
      have hf0 : f ⟨0, by omega⟩ = u := by
        change e (k₀ + 1 + ⟨0, by omega⟩) = u
        rw [hzero, add_zero, hu]
      have hflast : f ⟨n - 1, by omega⟩ = v := by
        change e (k₀ + 1 + ⟨n - 1, by omega⟩) = v
        rw [hneg1, add_assoc, add_neg_cancel, add_zero, hv]
      have hdeg_f : Fintype.card V ≤ G.degree (f ⟨0, by omega⟩) + G.degree (f ⟨n - 1, by omega⟩) := by
        rw [hf0, hflast]
        exact hdeg
      refine BondyChvatal.exists_hamiltonian_of_path_and_deg_sum hcard f ?_ hdeg_f
      intro j hj
      have hstep : rot ⟨j, by omega⟩ + 1 = rot ⟨j + 1, hj⟩ := by
        change (k₀ + 1 + ⟨j, by omega⟩) + 1 = k₀ + 1 + ⟨j + 1, hj⟩
        rw [hsucc j hj, add_assoc]
      have hadj' : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj
          (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩) := by
        have h := he_adj (rot ⟨j, by omega⟩)
        rw [hstep] at h
        exact h
      simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hadj'
      refine hadj'.resolve_right ?_
      rintro ⟨heq, _⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : rot ⟨j, by omega⟩ = k₀ + 1 := e.injective (h1.trans hu.symm)
        have h2' : rot ⟨j + 1, hj⟩ = k₀ := e.injective (h2.trans hv.symm)
        have h0' : (⟨j, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
          apply rot.injective
          change rot ⟨j, by omega⟩ = k₀ + 1 + ⟨0, by omega⟩
          rw [h1', hzero, add_zero]
        have hlast' : (⟨j + 1, hj⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          apply rot.injective
          change rot ⟨j + 1, hj⟩ = k₀ + 1 + ⟨n - 1, by omega⟩
          rw [h2', hneg1, add_assoc, add_neg_cancel, add_zero]
        simp only [Fin.ext_iff] at h0' hlast'
        omega
      · have h2' : rot ⟨j + 1, hj⟩ = k₀ + 1 := e.injective (h2.trans hu.symm)
        have h2'' : (⟨j + 1, hj⟩ : Fin n) = ⟨0, by omega⟩ := by
          apply rot.injective
          change rot ⟨j + 1, hj⟩ = k₀ + 1 + ⟨0, by omega⟩
          rw [h2', hzero, add_zero]
        simp only [Fin.ext_iff] at h2''
        omega

/-- **Bondy–Chvátal theorem** (iterated closure steps): if `H` is obtained from `G` by
iteratively adding edges `{u, v}` whose endpoints have degree sum at least `Fintype.card V`,
then `G` is Hamiltonian if and only if `H` is Hamiltonian. -/
theorem isHamiltonian_iff_of_bondyChvatal_reflTransGen {G H : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V)
    (hGH : Relation.ReflTransGen
      (fun G₁ G₂ : SimpleGraph V =>
        ∃ u v : V, u ≠ v ∧
          (∀ [DecidableRel G₁.Adj], Fintype.card V ≤ G₁.degree u + G₁.degree v) ∧
          G₂ = G₁ ⊔ SimpleGraph.fromEdgeSet {s(u, v)})
      G H) :
    G.IsHamiltonian ↔ H.IsHamiltonian := by
  induction hGH with
  | refl => exact Iff.rfl
  | @tail G₁ G₂ _ hstep ih =>
    classical
    obtain ⟨u, v, huv, hdeg, rfl⟩ := hstep
    exact ih.trans (isHamiltonian_sup_fromEdgeSet_iff hcard huv hdeg).symm

/-- **Bondy–Chvátal closure theorem**: for every finite simple graph `G` on at least 3 vertices,
there exists a supergraph `H ≥ G` that is closed under adding edges with degree sum at least
`Fintype.card V`, and `G` is Hamiltonian if and only if `H` is Hamiltonian. -/
theorem exists_bondyChvatal_closure (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V, G ≤ H ∧
      (∀ [DecidableRel H.Adj] (u v : V), u ≠ v →
        Fintype.card V ≤ H.degree u + H.degree v → H.Adj u v) ∧
      (G.IsHamiltonian ↔ H.IsHamiltonian) := by
  classical
  suffices ∀ m : ℕ, ∀ G : SimpleGraph V,
      Fintype.card (Sym2 V) - G.edgeSet.ncard ≤ m →
      ∃ H : SimpleGraph V, G ≤ H ∧
        (∀ [DecidableRel H.Adj] (u v : V), u ≠ v →
          Fintype.card V ≤ H.degree u + H.degree v → H.Adj u v) ∧
        (G.IsHamiltonian ↔ H.IsHamiltonian) by
    exact this (Fintype.card (Sym2 V)) G (Nat.sub_le _ _)
  intro m
  induction m with
  | zero =>
    intro G hm
    refine ⟨G, le_rfl, ?_, Iff.rfl⟩
    intro _ u v _ _
    have hcard_eq : G.edgeFinset.card = Fintype.card (Sym2 V) := by
      have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      have hle : G.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      omega
    have huniv : G.edgeFinset = Finset.univ := Finset.eq_univ_of_card _ hcard_eq
    have hmem : s(u, v) ∈ G.edgeFinset := by rw [huniv]; exact Finset.mem_univ _
    exact SimpleGraph.mem_edgeFinset.mp hmem
  | succ m ih =>
    intro G hm
    by_cases hclosed : ∀ u v : V, u ≠ v → Fintype.card V ≤ G.degree u + G.degree v → G.Adj u v
    · refine ⟨G, le_rfl, ?_, Iff.rfl⟩
      intro inst u v huv hdeg
      convert hclosed u v huv (by convert hdeg)
    · push Not at hclosed
      obtain ⟨u, v, huv, hdeg, hnadj⟩ := hclosed
      let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hG_lt : G.edgeSet.ncard < G'.edgeSet.ncard := by
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨SimpleGraph.edgeSet_mono le_sup_left, ?_⟩
        intro heq
        have hmem : s(u, v) ∈ G'.edgeSet := Or.inr ⟨Set.mem_singleton _, huv⟩
        rw [← heq] at hmem
        exact hnadj hmem
      have hG'_le : G'.edgeSet.ncard ≤ Fintype.card (Sym2 V) := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        exact Finset.card_le_univ _
      have hm' : Fintype.card (Sym2 V) - G'.edgeSet.ncard ≤ m := by omega
      obtain ⟨H, hG'H, hHclosed, hHham⟩ := ih G' hm'
      have hstep := isHamiltonian_sup_fromEdgeSet_iff hcard huv hdeg
      exact ⟨H, le_sup_left.trans hG'H, hHclosed, hstep.symm.trans hHham⟩

/-- **Ore's theorem**: if a finite simple graph `G` on at least 3 vertices satisfies
`G.degree u + G.degree v ≥ Fintype.card V` for every pair of distinct non-adjacent vertices
`u, v`, then `G` is Hamiltonian. -/
theorem isHamiltonian_of_ore {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian := by
  classical
  obtain ⟨H, hGH, hHclosed, hHham⟩ := exists_bondyChvatal_closure G hcard
  have hHtop : H = ⊤ := by
    ext u v
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h => h.ne, fun huv => ?_⟩
    by_cases hadj : G.Adj u v
    · exact hGH hadj
    · refine hHclosed u v huv ?_
      have hdu : G.degree u ≤ H.degree u := SimpleGraph.degree_le_of_le hGH
      have hdv : G.degree v ≤ H.degree v := SimpleGraph.degree_le_of_le hGH
      have hsum := hore u v huv hadj
      omega
  rw [hHham, hHtop]
  exact SimpleGraph.isHamiltonian_top hcard

/-- **Dirac's theorem**: if a finite simple graph `G` on at least 3 vertices has minimum degree
at least `Fintype.card V / 2` (equivalently `Fintype.card V ≤ 2 * G.degree v` for all `v`),
then `G` is Hamiltonian. -/
theorem isHamiltonian_of_dirac {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    G.IsHamiltonian :=
  isHamiltonian_of_ore hcard fun u v _ _ => by
    have hu := hdirac u
    have hv := hdirac v
    omega

end SimpleGraph

end
