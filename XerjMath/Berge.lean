module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Berge's theorem

This file proves Berge's theorem (`Q552367` in the Xerj Math observatory / Mathlib 1000+ list):
a matching `M` in a finite simple graph `G` has maximum cardinality among all matchings of `G`
if and only if `G` contains no `M`-augmenting path.

* `SimpleGraph.Walk.IsAugmentingPath`: predicate for a walk `p : G.Walk u v` to be an
  `M`-augmenting path (simple path of positive length between `M`-exposed vertices whose edges
  alternate between `G \ M` and `M`).
* `SimpleGraph.Subgraph.IsMatching.berge`: Berge's theorem.
-/

open SimpleGraph

public section

namespace SimpleGraph

/-- A walk `p : G.Walk u v` is an `M`-augmenting path if it is a simple path of positive length
starting and ending at `M`-exposed vertices (`u ∉ M.verts`, `v ∉ M.verts`) whose edges alternate
between edges outside `M` (at even indices) and edges inside `M` (at odd indices). -/
def Walk.IsAugmentingPath {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) {u v : V}
    (p : G.Walk u v) : Prop :=
  p.IsPath ∧ u ∉ M.verts ∧ v ∉ M.verts ∧ 0 < p.length ∧
    ∀ (i : ℕ) (hi : i < p.edges.length), p.edges[i] ∈ M.edgeSet ↔ Odd i

end SimpleGraph

end

namespace Berge

section Forward

variable {V : Type*} {G : SimpleGraph V}

private lemma edges_getElem_eq {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.edges.length) :
    p.edges[i] = s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons a b c hab p ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih i (by simpa using hi)

private lemma mem_edges_iff_exists_idx {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    e ∈ p.edges ↔ ∃ (i : ℕ) (hi : i < p.edges.length), p.edges[i] = e := by
  rw [List.mem_iff_getElem]

private lemma mem_edges_of_adj_in_path {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (h : p.getVert i = p.getVert j) :
    i = j := by
  have hnodup : p.support.Nodup := hp.support_nodup
  have hi' : i < p.support.length := by rw [Walk.length_support]; omega
  have hj' : j < p.support.length := by rw [Walk.length_support]; omega
  have hget : p.support[i] = p.support[j] := by
    rw [← Walk.getVert_eq_support_getElem p hi, ← Walk.getVert_eq_support_getElem p hj, h]
  exact (List.Nodup.getElem_inj_iff hnodup).mp hget

private lemma edge_incident_idx {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {k : ℕ} (hk : k ≤ p.length) {i : ℕ} (hi : i < p.edges.length)
    (hmem : p.getVert k ∈ p.edges[i]) :
    k = i ∨ k = i + 1 := by
  rw [edges_getElem_eq p i hi, Sym2.mem_iff] at hmem
  have hlen : p.edges.length = p.length := Walk.length_edges p
  rcases hmem with h | h
  · left; exact mem_edges_of_adj_in_path hp hk (by omega) h
  · right; exact mem_edges_of_adj_in_path hp hk (by omega) h

private lemma exists_larger_matching_of_augmentingPath [Fintype V]
    {M : G.Subgraph} (hM : M.IsMatching) {u v : V} {p : G.Walk u v}
    (hp : p.IsAugmentingPath M) :
    ∃ N : G.Subgraph, N.IsMatching ∧ M.edgeSet.ncard < N.edgeSet.ncard := by
  classical
  obtain ⟨hpath, hu_exp, hv_exp, hlen_pos, halt⟩ := hp
  have hlen : p.edges.length = p.length := Walk.length_edges p
  let P : Set (Sym2 V) := {e | e ∈ p.edges}
  let E' : Set (Sym2 V) := symmDiff M.edgeSet P
  have hE'_sub : E' ⊆ G.edgeSet := by
    intro e he
    rcases he with ⟨heM, _⟩ | ⟨heP, _⟩
    · exact M.edgeSet_subset heM
    · exact Walk.edges_subset_edgeSet p heP
  let N : G.Subgraph :=
    { verts := {x : V | ∃ y : V, s(x, y) ∈ E'}
      Adj := fun x y => s(x, y) ∈ E'
      adj_sub := fun {x y} h => hE'_sub h
      edge_vert := fun {x y} h => ⟨y, h⟩
      symm := ⟨fun {x y} h => by simpa [Sym2.eq_swap] using h⟩ }
  have hN_edgeSet : N.edgeSet = E' := by
    ext e
    induction e with | mk x y =>
    rfl
  have hlast_not_M : p.edges[p.length - 1]'(by omega) ∉ M.edgeSet := by
    intro hmem
    rw [edges_getElem_eq p (p.length - 1) (by omega),
      show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at hmem
    exact hv_exp (M.edge_vert (M.mem_edgeSet.mp hmem).symm)
  have hodd_len : Odd p.length := by
    have hnot_odd : ¬ Odd (p.length - 1) := by
      intro hodd
      exact hlast_not_M ((halt (p.length - 1) (by omega)).mpr hodd)
    rw [Nat.not_odd_iff_even] at hnot_odd
    obtain ⟨m, hm⟩ := hnot_odd
    exact ⟨m, by omega⟩
  have hN_matching : N.IsMatching := by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, hy, fun z hz => ?_⟩
    by_contra hne
    -- x has two distinct incident edges s(x, y) and s(x, z) in E' = symmDiff M.edgeSet P
    by_cases hx_p : x ∈ p.support
    · obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hx_p
      have hk_le : k ≤ p.length := by
        have := Walk.length_support p
        omega
      have hx_eq : p.getVert k = x := by
        rw [Walk.getVert_eq_support_getElem p hk_le]
        exact hk_eq
      -- Helper: any edge s(x, w) ∈ P has index k - 1 or k
      have hP_idx : ∀ w, s(x, w) ∈ P →
          (∃ h : k < p.edges.length, s(x, w) = p.edges[k]'h) ∨
          (∃ h : 0 < k ∧ k - 1 < p.edges.length, s(x, w) = p.edges[k - 1]'h.2) := by
        intro w hw
        obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_idx p _).mp hw
        have hmem_x : p.getVert k ∈ p.edges[i] := by
          rw [heq, hx_eq]
          exact Sym2.mem_mk_left x w
        rcases edge_incident_idx hpath hk_le hi hmem_x with rfl | hki
        · left; exact ⟨hi, heq.symm⟩
        · right; exact ⟨⟨by omega, by omega⟩, by convert heq.symm using 2; omega⟩
      have hE'_not_M : ∀ w, s(x, w) ∈ E' →
          (s(x, w) ∈ M.edgeSet ∧ s(x, w) ∉ P) ∨ (s(x, w) ∈ P ∧ s(x, w) ∉ M.edgeSet) := by
        intro w hw
        exact hw
      -- Case split on whether k = 0, k = p.length, or 0 < k < p.length
      by_cases hk0 : k = 0
      · -- x = u ∉ M.verts, so neither s(x, y) nor s(x, z) is in M.edgeSet; both must be p.edges[0]
        have hx_u : x = u := by rw [← hx_eq, hk0, Walk.getVert_zero]
        have hnotM : ∀ w, s(x, w) ∉ M.edgeSet := fun w hm =>
          hu_exp (hx_u ▸ M.edge_vert (M.mem_edgeSet.mp hm))
        have hyP : s(x, y) ∈ P := (hE'_not_M y hy).resolve_left (fun h => hnotM y h.1) |>.1
        have hzP : s(x, z) ∈ P := (hE'_not_M z hz).resolve_left (fun h => hnotM z h.1) |>.1
        have hy0 : s(x, y) = p.edges[0]'(by omega) := by
          rcases hP_idx y hyP with ⟨_, h⟩ | ⟨⟨hpos, _⟩, _⟩
          · simpa [hk0] using h
          · omega
        have hz0 : s(x, z) = p.edges[0]'(by omega) := by
          rcases hP_idx z hzP with ⟨_, h⟩ | ⟨⟨hpos, _⟩, _⟩
          · simpa [hk0] using h
          · omega
        have heq_yz : s(x, y) = s(x, z) := hy0.trans hz0.symm
        rcases Sym2.eq_iff.mp heq_yz with ⟨_, rfl⟩ | ⟨h1, h2⟩
        · exact hne rfl
        · exact hne (h2.trans h1).symm
      · by_cases hkl : k = p.length
        · -- x = v ∉ M.verts, so both must be p.edges[p.length - 1]
          have hx_v : x = v := by rw [← hx_eq, hkl, Walk.getVert_length]
          have hnotM : ∀ w, s(x, w) ∉ M.edgeSet := fun w hm =>
            hv_exp (hx_v ▸ M.edge_vert (M.mem_edgeSet.mp hm))
          have hyP : s(x, y) ∈ P := (hE'_not_M y hy).resolve_left (fun h => hnotM y h.1) |>.1
          have hzP : s(x, z) ∈ P := (hE'_not_M z hz).resolve_left (fun h => hnotM z h.1) |>.1
          have hyl : s(x, y) = p.edges[p.length - 1]'(by omega) := by
            rcases hP_idx y hyP with ⟨hlt, _⟩ | ⟨_, h⟩
            · omega
            · simpa [hkl] using h
          have hzl : s(x, z) = p.edges[p.length - 1]'(by omega) := by
            rcases hP_idx z hzP with ⟨hlt, _⟩ | ⟨_, h⟩
            · omega
            · simpa [hkl] using h
          have heq_yz : s(x, y) = s(x, z) := hyl.trans hzl.symm
          rcases Sym2.eq_iff.mp heq_yz with ⟨_, rfl⟩ | ⟨h1, h2⟩
          · exact hne rfl
          · exact hne (h2.trans h1).symm
        · -- 0 < k < p.length: one of p.edges[k-1], p.edges[k] is in M and the other is not
          have hk_lt_e : k < p.edges.length := by omega
          have hk1_lt_e : k - 1 < p.edges.length := by omega
          -- First show no edge in E' incident to x can come from M \ P
          have hno_M_minus_P : ∀ w, ¬ (s(x, w) ∈ M.edgeSet ∧ s(x, w) ∉ P) := by
            intro w ⟨hwM, hwP⟩
            -- One of p.edges[k-1], p.edges[k] is in M.edgeSet and incident to x
            rcases Nat.even_or_odd k with heven | hodd
            · have hodd1 : Odd (k - 1) := by
                obtain ⟨m, hm⟩ := heven
                exact ⟨m - 1, by omega⟩
              have he1M : p.edges[k - 1]'hk1_lt_e ∈ M.edgeSet := (halt (k - 1) hk1_lt_e).mpr hodd1
              rw [edges_getElem_eq p (k - 1) hk1_lt_e, show k - 1 + 1 = k by omega, hx_eq] at he1M
              have hweq : w = p.getVert (k - 1) :=
                hM.eq_of_adj_left (M.mem_edgeSet.mp hwM) (M.mem_edgeSet.mp he1M).symm
              apply hwP
              rw [hweq, Sym2.eq_swap, ← hx_eq]
              have : s(p.getVert (k - 1), p.getVert k) = p.edges[k - 1]'hk1_lt_e := by
                rw [edges_getElem_eq p (k - 1) hk1_lt_e, show k - 1 + 1 = k by omega]
              rw [this]
              exact List.getElem_mem hk1_lt_e
            · have hekM : p.edges[k]'hk_lt_e ∈ M.edgeSet := (halt k hk_lt_e).mpr hodd
              rw [edges_getElem_eq p k hk_lt_e, hx_eq] at hekM
              have hweq : w = p.getVert (k + 1) :=
                hM.eq_of_adj_left (M.mem_edgeSet.mp hwM) (M.mem_edgeSet.mp hekM)
              apply hwP
              rw [hweq, ← hx_eq, ← edges_getElem_eq p k hk_lt_e]
              exact List.getElem_mem hk_lt_e
          have hyP : s(x, y) ∈ P ∧ s(x, y) ∉ M.edgeSet :=
            (hE'_not_M y hy).resolve_left (hno_M_minus_P y)
          have hzP : s(x, z) ∈ P ∧ s(x, z) ∉ M.edgeSet :=
            (hE'_not_M z hz).resolve_left (hno_M_minus_P z)
          -- Both s(x, y) and s(x, z) must equal the unique one of p.edges[k-1], p.edges[k] not in M
          have huniq : ∀ w, s(x, w) ∈ P → s(x, w) ∉ M.edgeSet →
              s(x, w) = if Odd k then p.edges[k - 1]'hk1_lt_e else p.edges[k]'hk_lt_e := by
            intro w hwP hwM
            rcases hP_idx w hwP with ⟨_, h⟩ | ⟨_, h⟩
            · split_ifs with hodd
              · exact absurd ((halt k hk_lt_e).mpr hodd) (h ▸ hwM)
              · exact h
            · split_ifs with hodd
              · exact h
              · have hodd1 : Odd (k - 1) := by
                  rw [Nat.not_odd_iff_even] at hodd
                  obtain ⟨m, hm⟩ := hodd
                  exact ⟨m - 1, by omega⟩
                exact absurd ((halt (k - 1) hk1_lt_e).mpr hodd1) (h ▸ hwM)
          have heq_yz : s(x, y) = s(x, z) :=
            (huniq y hyP.1 hyP.2).trans (huniq z hzP.1 hzP.2).symm
          rcases Sym2.eq_iff.mp heq_yz with ⟨_, rfl⟩ | ⟨h1, h2⟩
          · exact hne rfl
          · exact hne (h2.trans h1).symm
    · -- x ∉ p.support: neither s(x, y) nor s(x, z) is in P, so both are in M.edgeSet
      have hnotP : ∀ w, s(x, w) ∉ P := by
        intro w hw
        obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_idx p _).mp hw
        have hmem_x : x ∈ p.edges[i] := by rw [heq]; exact Sym2.mem_mk_left x w
        rw [edges_getElem_eq p i hi, Sym2.mem_iff] at hmem_x
        rcases hmem_x with rfl | rfl
        · exact hx_p (Walk.getVert_mem_support p i)
        · exact hx_p (Walk.getVert_mem_support p (i + 1))
      have hyM : M.Adj x y := M.mem_edgeSet.mp ((hy.resolve_right (fun h => hnotP y h.1)).1)
      have hzM : M.Adj x z := M.mem_edgeSet.mp ((hz.resolve_right (fun h => hnotP z h.1)).1)
      exact hne (hM.eq_of_adj_left hzM hyM)
  refine ⟨N, hN_matching, ?_⟩
  rw [hN_edgeSet]
  -- Count |symmDiff M.edgeSet P| = |M.edgeSet| - |P ∩ M.edgeSet| + |P \ M.edgeSet|
  let Pin : Set (Sym2 V) := M.edgeSet ∩ P
  let Pout : Set (Sym2 V) := P \ M.edgeSet
  have hE'_eq : E' = (M.edgeSet \ Pin) ∪ Pout := by
    ext e
    simp only [E', Pin, Pout, symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hdisj : Disjoint (M.edgeSet \ Pin) Pout := by
    rw [Set.disjoint_left]
    intro e h1 h2
    exact h2.2 h1.1
  have hPin_sub : Pin ⊆ M.edgeSet := Set.inter_subset_left
  have hcard_E' : E'.ncard = M.edgeSet.ncard - Pin.ncard + Pout.ncard := by
    rw [hE'_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_sdiff hPin_sub (Set.toFinite _)]
  have hPin_le : Pin.ncard ≤ M.edgeSet.ncard := Set.ncard_le_ncard hPin_sub (Set.toFinite _)
  -- Show Pin.ncard < Pout.ncard via index bijection on Fin p.edges.length
  obtain ⟨m, hm⟩ := hodd_len
  have hnodup : p.edges.Nodup := hpath.isTrail.edges_nodup
  have hPin_card : Pin.ncard = m := by
    have hPin_eq : Pin = (fun j : Fin m => p.edges[2 * j.1 + 1]'(by omega)) '' Set.univ := by
      ext e
      simp only [Pin, P, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨heM, heP⟩
        obtain ⟨i, hi, rfl⟩ := (mem_edges_iff_exists_idx p e).mp heP
        have hodd : Odd i := (halt i hi).mp heM
        obtain ⟨j, rfl⟩ := hodd
        exact ⟨⟨j, by omega⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        refine ⟨(halt (2 * j.1 + 1) (by omega)).mpr ⟨j.1, rfl⟩, List.getElem_mem (by omega)⟩
    rw [hPin_eq, Set.ncard_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have := (List.Nodup.getElem_inj_iff hnodup).mp h
      exact Fin.ext (by omega)
  have hPout_card : Pout.ncard = m + 1 := by
    have hPout_eq : Pout = (fun j : Fin (m + 1) => p.edges[2 * j.1]'(by omega)) '' Set.univ := by
      ext e
      simp only [Pout, P, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨heP, heM⟩
        obtain ⟨i, hi, rfl⟩ := (mem_edges_iff_exists_idx p e).mp heP
        have heven : Even i := Nat.not_odd_iff_even.mp (mt (halt i hi).mpr heM)
        obtain ⟨j, rfl⟩ := heven
        exact ⟨⟨j, by omega⟩, by congr 1; dsimp; omega⟩
      · rintro ⟨j, rfl⟩
        refine ⟨List.getElem_mem (by omega), ?_⟩
        intro hmem
        have hodd := (halt (2 * j.1) (by omega)).mp hmem
        exact (Nat.not_odd_iff_even.mpr ⟨j.1, by omega⟩) hodd
    rw [hPout_eq, Set.ncard_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have := (List.Nodup.getElem_inj_iff hnodup).mp h
      exact Fin.ext (by omega)
  omega

end Forward

section Backward

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def stepOf (M N : G.Subgraph) (x : V) : Option V :=
  by
    classical
    exact if h : ∃ y, M.Adj x y ∧ ¬ N.Adj x y then some h.choose else none

private lemma stepOf_eq_some_iff {M N : G.Subgraph} (hM : M.IsMatching) {x y : V} :
    stepOf M N x = some y ↔ M.Adj x y ∧ ¬ N.Adj x y := by
  classical
  unfold stepOf
  split_ifs with h
  · constructor
    · intro heq
      have hy : h.choose = y := Option.some.inj heq
      rw [← hy]
      exact h.choose_spec
    · intro hxy
      congr 1
      exact hM.eq_of_adj_left h.choose_spec.1 hxy.1
  · constructor
    · intro heq; exact absurd heq (by simp)
    · intro hxy; exact absurd ⟨y, hxy⟩ h

private lemma stepOf_symm {M N : G.Subgraph} (hM : M.IsMatching) {x y : V} :
    stepOf M N x = some y ↔ stepOf M N y = some x := by
  rw [stepOf_eq_some_iff hM, stepOf_eq_some_iff hM]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩,
    fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩

private lemma stepOf_ne_self {M N : G.Subgraph} (hM : M.IsMatching) {x : V} :
    stepOf M N x ≠ some x := by
  rw [ne_eq, stepOf_eq_some_iff hM]
  intro ⟨h, _⟩
  exact M.loopless.irrefl x h

private noncomputable def altSeq (M N : G.Subgraph) (u : V) : ℕ → Option V
  | 0 => some u
  | t + 1 =>
    match altSeq M N u t with
    | none => none
    | some x => if Even t then stepOf N M x else stepOf M N x

private lemma altSeq_succ_even {M N : G.Subgraph} {u x : V} {t : ℕ}
    (ht : Even t) (h : altSeq M N u t = some x) :
    altSeq M N u (t + 1) = stepOf N M x := by
  simp [altSeq, h, ht]

private lemma altSeq_succ_odd {M N : G.Subgraph} {u x : V} {t : ℕ}
    (ht : Odd t) (h : altSeq M N u t = some x) :
    altSeq M N u (t + 1) = stepOf M N x := by
  have hne : ¬ Even t := Nat.not_even_iff_odd.mpr ht
  simp [altSeq, h, hne]

private lemma altSeq_none_of_ge {M N : G.Subgraph} {u : V} {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (h : altSeq M N u t₁ = none) : altSeq M N u t₂ = none := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    rwa [← this]
  | succ t₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h
    · simp [altSeq, ih (by omega)]

private lemma altSeq_isSome_of_le {M N : G.Subgraph} {u : V} {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (h : (altSeq M N u t₂).isSome) : (altSeq M N u t₁).isSome := by
  by_contra hnone
  have h1 : altSeq M N u t₁ = none := Option.not_isSome_iff_eq_none.mp hnone
  have h2 := altSeq_none_of_ge hle h1
  simp [h2] at h

private lemma altSeq_inj {M N : G.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching)
    {u : V} (huM : stepOf M N u = none) :
    ∀ {t₁ t₂ : ℕ} {x : V}, altSeq M N u t₁ = some x → altSeq M N u t₂ = some x → t₁ = t₂ := by
  intro t₁ t₂
  induction hmax : max t₁ t₂ using Nat.strong_induction_on generalizing t₁ t₂ with
  | ind k ih =>
    intro x h₁ h₂
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂ with H
    · exact (H (by rw [max_comm]; exact hmax) h₂ h₁ (by omega)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    have hk_eq : t₂ = k := by omega
    -- Extract predecessor of t₂
    obtain ⟨t₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₂ ≠ 0)
    have ht₂'_some : (altSeq M N u t₂').isSome :=
      altSeq_isSome_of_le (Nat.le_succ t₂') (by simp [h₂])
    obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp ht₂'_some
    cases t₁ with
    | zero =>
      have hxu : x = u := Option.some.inj h₁.symm
      subst x
      rcases Nat.even_or_odd t₂' with hev₂ | hodd₂
      · rw [altSeq_succ_even hev₂ hy₂] at h₂
        have hy₂_eq : altSeq M N u 1 = some y₂ := by
          rw [altSeq_succ_even Even.zero rfl, (stepOf_symm hN).mp h₂]
        cases t₂' with
        | zero =>
          have : y₂ = u := Option.some.inj hy₂.symm
          rw [this] at h₂
          exact absurd h₂ (stepOf_ne_self hN)
        | succ t₂'' =>
          have heq1 : 1 = t₂'' + 1 := ih (t₂'' + 1) (by omega) (by omega) hy₂_eq hy₂
          have : Odd (t₂'' + 1) := by rw [← heq1]; exact odd_one
          exact absurd hev₂ (Nat.not_even_iff_odd.mpr this)
      · rw [altSeq_succ_odd hodd₂ hy₂] at h₂
        have hM_u : stepOf M N u = some y₂ := (stepOf_symm hM).mp h₂
        rw [huM] at hM_u
        exact absurd hM_u (by simp)
    | succ t₁' =>
      have ht₁'_some : (altSeq M N u t₁').isSome :=
        altSeq_isSome_of_le (Nat.le_succ t₁') (by simp [h₁])
      obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp ht₁'_some
      rcases Nat.even_or_odd t₁' with hev₁ | hodd₁ <;> rcases Nat.even_or_odd t₂' with hev₂ | hodd₂
      · -- Both even: reached by stepOf N M
        rw [altSeq_succ_even hev₁ hy₁] at h₁
        rw [altSeq_succ_even hev₂ hy₂] at h₂
        have hy_eq : y₁ = y₂ := by
          have h1' := (stepOf_symm hN).mp h₁
          have h2' := (stepOf_symm hN).mp h₂
          exact Option.some.inj (h1'.symm.trans h2')
        subst hy_eq
        have := ih t₂' (by omega) (by omega) hy₁ hy₂
        omega
      · -- t₁' even (step N M), t₂' odd (step M N)
        rw [altSeq_succ_even hev₁ hy₁] at h₁
        rw [altSeq_succ_odd hodd₂ hy₂] at h₂
        have hstep : altSeq M N u (t₁' + 2) = some y₂ := by
          have hodd1 : Odd (t₁' + 1) := hev₁.add_one
          have h1' : altSeq M N u (t₁' + 1) = some x := by
            rw [altSeq_succ_even hev₁ hy₁, h₁]
          rw [altSeq_succ_odd hodd1 h1', (stepOf_symm hM).mp h₂]
        by_cases hgap : t₁' + 1 = t₂'
        · rw [← hgap] at hy₂
          have : y₂ = x := Option.some.inj (hy₂.symm.trans (by rw [altSeq_succ_even hev₁ hy₁, h₁]))
          rw [this] at h₂
          exact absurd h₂ (stepOf_ne_self hM)
        · have heq := ih (max (t₁' + 2) t₂') (by omega) rfl hstep hy₂
          obtain ⟨a, ha⟩ := hev₁
          obtain ⟨b, hb⟩ := hodd₂
          omega
      · -- t₁' odd (step M N), t₂' even (step N M)
        rw [altSeq_succ_odd hodd₁ hy₁] at h₁
        rw [altSeq_succ_even hev₂ hy₂] at h₂
        have hstep : altSeq M N u (t₁' + 2) = some y₂ := by
          have hev1 : Even (t₁' + 1) := hodd₁.add_one
          have h1' : altSeq M N u (t₁' + 1) = some x := by
            rw [altSeq_succ_odd hodd₁ hy₁, h₁]
          rw [altSeq_succ_even hev1 h1', (stepOf_symm hN).mp h₂]
        by_cases hgap : t₁' + 1 = t₂'
        · rw [← hgap] at hy₂
          have : y₂ = x := Option.some.inj (hy₂.symm.trans (by rw [altSeq_succ_odd hodd₁ hy₁, h₁]))
          rw [this] at h₂
          exact absurd h₂ (stepOf_ne_self hN)
        · have heq := ih (max (t₁' + 2) t₂') (by omega) rfl hstep hy₂
          obtain ⟨a, ha⟩ := hodd₁
          obtain ⟨b, hb⟩ := hev₂
          omega
      · -- Both odd: reached by stepOf M N
        rw [altSeq_succ_odd hodd₁ hy₁] at h₁
        rw [altSeq_succ_odd hodd₂ hy₂] at h₂
        have hy_eq : y₁ = y₂ := by
          have h1' := (stepOf_symm hM).mp h₁
          have h2' := (stepOf_symm hM).mp h₂
          exact Option.some.inj (h1'.symm.trans h2')
        subst hy_eq
        have := ih t₂' (by omega) (by omega) hy₁ hy₂
        omega

private lemma altSeq_terminates [Fintype V] {M N : G.Subgraph} (hM : M.IsMatching)
    (hN : N.IsMatching) {u : V} (huM : stepOf M N u = none) :
    ∃ L : ℕ, (altSeq M N u L).isSome ∧ altSeq M N u (L + 1) = none := by
  by_contra h
  push Not at h
  have hall : ∀ t : ℕ, (altSeq M N u t).isSome := by
    intro t
    induction t with
    | zero => simp [altSeq]
    | succ t ih => exact Option.ne_none_iff_isSome.mp (h t ih)
  let f : Fin (Fintype.card V + 1) → V := fun i => (altSeq M N u i.1).get (hall i.1)
  have hinj : Function.Injective f := by
    intro i j hij
    have hi : altSeq M N u i.1 = some (f i) := (Option.some_get _).symm
    have hj : altSeq M N u j.1 = some (f i) := by rw [hij]; exact (Option.some_get _).symm
    exact Fin.ext (altSeq_inj hM hN huM hi hj)
  have hle := Fintype.card_le_of_injective f hinj
  simp at hle

private lemma altSeq_end_inj {M N : G.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching)
    {u₁ u₂ : V} (hu₁M : stepOf M N u₁ = none) (hu₂M : stepOf M N u₂ = none)
    {L₁ L₂ : ℕ} (hL₁_pos : 0 < L₁) (hL₂_pos : 0 < L₂)
    {w : V} (h₁ : altSeq M N u₁ L₁ = some w) (h₂ : altSeq M N u₂ L₂ = some w)
    (h₁_end : altSeq M N u₁ (L₁ + 1) = none) (h₂_end : altSeq M N u₂ (L₂ + 1) = none) :
    u₁ = u₂ := by
  -- First show L₁ and L₂ have the same parity
  have hpar : Even L₁ ↔ Even L₂ := by
    have h1_none : (Even L₁ → stepOf N M w = none) ∧ (Odd L₁ → stepOf M N w = none) :=
      ⟨fun hev => by rw [← altSeq_succ_even hev h₁, h₁_end],
       fun hodd => by rw [← altSeq_succ_odd hodd h₁, h₁_end]⟩
    have h2_none : (Even L₂ → stepOf N M w = none) ∧ (Odd L₂ → stepOf M N w = none) :=
      ⟨fun hev => by rw [← altSeq_succ_even hev h₂, h₂_end],
       fun hodd => by rw [← altSeq_succ_odd hodd h₂, h₂_end]⟩
    -- Also w was reached by step (L₁ - 1) from u₁
    obtain ⟨L₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L₁ ≠ 0)
    have hL₁'_some : (altSeq M N u₁ L₁').isSome :=
      altSeq_isSome_of_le (Nat.le_succ L₁') (by rw [h₁]; rfl)
    obtain ⟨p₁, hp₁⟩ := Option.isSome_iff_exists.mp hL₁'_some
    constructor
    · intro hev₁
      by_contra hnot
      have hodd₂ : Odd L₂ := Nat.not_even_iff_odd.mp hnot
      have hodd₁' : Odd L₁' := by
        obtain ⟨a, ha⟩ := hev₁
        exact ⟨a - 1, by omega⟩
      rw [altSeq_succ_odd hodd₁' hp₁] at h₁
      have hM_w : stepOf M N w = some p₁ := (stepOf_symm hM).mp h₁
      rw [h2_none.2 hodd₂] at hM_w
      exact absurd hM_w (by simp)
    · intro hev₂
      by_contra hnot
      have hodd₁ : Odd (L₁' + 1) := Nat.not_even_iff_odd.mp hnot
      have hev₁' : Even L₁' := by
        obtain ⟨a, ha⟩ := hodd₁
        exact ⟨a, by omega⟩
      rw [altSeq_succ_even hev₁' hp₁] at h₁
      have hN_w : stepOf N M w = some p₁ := (stepOf_symm hN).mp h₁
      rw [h2_none.1 hev₂] at hN_w
      exact absurd hN_w (by simp)
  -- Walk backwards by induction on k ≤ min L₁ L₂
  have hback : ∀ k : ℕ, k ≤ L₁ → k ≤ L₂ →
      altSeq M N u₁ (L₁ - k) = altSeq M N u₂ (L₂ - k) := by
    intro k
    induction k with
    | zero => intro _ _; simpa using h₁.trans h₂.symm
    | succ k ih =>
      intro hk₁ hk₂
      have heq_cur := ih (by omega) (by omega)
      have hcur_some : (altSeq M N u₁ (L₁ - k)).isSome :=
        altSeq_isSome_of_le (Nat.sub_le L₁ k) (by simp [h₁])
      obtain ⟨c, hc₁⟩ := Option.isSome_iff_exists.mp hcur_some
      have hc₂ : altSeq M N u₂ (L₂ - k) = some c := heq_cur.symm.trans hc₁
      have hp₁_some : (altSeq M N u₁ (L₁ - (k + 1))).isSome :=
        altSeq_isSome_of_le (Nat.sub_le L₁ (k + 1)) (by simp [h₁])
      have hp₂_some : (altSeq M N u₂ (L₂ - (k + 1))).isSome :=
        altSeq_isSome_of_le (Nat.sub_le L₂ (k + 1)) (by simp [h₂])
      obtain ⟨p₁, hp₁⟩ := Option.isSome_iff_exists.mp hp₁_some
      obtain ⟨p₂, hp₂⟩ := Option.isSome_iff_exists.mp hp₂_some
      have hpar_sub : Even (L₁ - (k + 1)) ↔ Even (L₂ - (k + 1)) := by
        rw [Nat.even_sub hk₁, Nat.even_sub hk₂, hpar]
      rw [hp₁, hp₂]
      have hstep₁ : L₁ - (k + 1) + 1 = L₁ - k := by omega
      have hstep₂ : L₂ - (k + 1) + 1 = L₂ - k := by omega
      rcases Nat.even_or_odd (L₁ - (k + 1)) with hev₁ | hodd₁
      · have hev₂ := hpar_sub.mp hev₁
        have hs₁ : stepOf N M p₁ = some c := by
          rw [← altSeq_succ_even hev₁ hp₁, hstep₁, hc₁]
        have hs₂ : stepOf N M p₂ = some c := by
          rw [← altSeq_succ_even hev₂ hp₂, hstep₂, hc₂]
        exact ((stepOf_symm hN).mp hs₁).symm.trans ((stepOf_symm hN).mp hs₂)
      · have hodd₂ : Odd (L₂ - (k + 1)) := Nat.not_even_iff_odd.mp (mt hpar_sub.mpr (Nat.not_even_iff_odd.mpr hodd₁))
        have hs₁ : stepOf M N p₁ = some c := by
          rw [← altSeq_succ_odd hodd₁ hp₁, hstep₁, hc₁]
        have hs₂ : stepOf M N p₂ = some c := by
          rw [← altSeq_succ_odd hodd₂ hp₂, hstep₂, hc₂]
        exact ((stepOf_symm hM).mp hs₁).symm.trans ((stepOf_symm hM).mp hs₂)
  -- Now compare L₁ and L₂; they must be equal!
  have hL_eq : L₁ = L₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq := hback L₁ le_rfl (le_of_lt hlt)
      rw [Nat.sub_self] at heq
      have hu₁ : altSeq M N u₂ (L₂ - L₁) = some u₁ := heq.symm
      have hev_diff : Even (L₂ - L₁) := by
        rcases Nat.even_or_odd L₁ with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
        rcases Nat.even_or_odd L₂ with ⟨b, hb⟩ | ⟨b, hb⟩
        · exact ⟨b - a, by omega⟩
        · exact absurd (hpar.mp ⟨a, ha⟩) (Nat.not_even_iff_odd.mpr ⟨b, hb⟩)
        · exact absurd (hpar.mpr ⟨b, hb⟩) (Nat.not_even_iff_odd.mpr ⟨a, ha⟩)
        · exact ⟨b - a, by omega⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L₂ - L₁ ≠ 0)
      have hodd_d : Odd d := by
        obtain ⟨e, he⟩ := hev_diff
        exact ⟨e - 1, by omega⟩
      have hd_some : (altSeq M N u₂ d).isSome :=
        altSeq_isSome_of_le (show d ≤ L₂ by omega) (by rw [h₂]; rfl)
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd_some
      rw [hd, altSeq_succ_odd hodd_d hp] at hu₁
      have hMu₁ : stepOf M N u₁ = some p := (stepOf_symm hM).mp hu₁
      rw [hu₁M] at hMu₁
      exact absurd hMu₁ (by simp)
    · have heq := hback L₂ (le_of_lt hgt) le_rfl
      rw [Nat.sub_self] at heq
      have hu₂ : altSeq M N u₁ (L₁ - L₂) = some u₂ := heq
      have hev_diff : Even (L₁ - L₂) := by
        rcases Nat.even_or_odd L₁ with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
        rcases Nat.even_or_odd L₂ with ⟨b, hb⟩ | ⟨b, hb⟩
        · exact ⟨a - b, by omega⟩
        · exact absurd (hpar.mp ⟨a, ha⟩) (Nat.not_even_iff_odd.mpr ⟨b, hb⟩)
        · exact absurd (hpar.mpr ⟨b, hb⟩) (Nat.not_even_iff_odd.mpr ⟨a, ha⟩)
        · exact ⟨a - b, by omega⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L₁ - L₂ ≠ 0)
      have hodd_d : Odd d := by
        obtain ⟨e, he⟩ := hev_diff
        exact ⟨e - 1, by omega⟩
      have hd_some : (altSeq M N u₁ d).isSome :=
        altSeq_isSome_of_le (show d ≤ L₁ by omega) (by rw [h₁]; rfl)
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd_some
      rw [hd, altSeq_succ_odd hodd_d hp] at hu₂
      have hMu₂ : stepOf M N u₂ = some p := (stepOf_symm hM).mp hu₂
      rw [hu₂M] at hMu₂
      exact absurd hMu₂ (by simp)
  subst hL_eq
  have heq := hback L₁ le_rfl le_rfl
  rw [Nat.sub_self] at heq
  exact Option.some.inj heq

private noncomputable def buildWalk {M N : G.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching)
    {u : V} :
    ∀ (k : ℕ) {w : V}, altSeq M N u k = some w → G.Walk u w
  | 0, w, h =>
    have heq : u = w := Option.some.inj h
    heq ▸ Walk.nil
  | k + 1, w, h =>
    have hk_some : (altSeq M N u k).isSome := altSeq_isSome_of_le (Nat.le_succ k) (by simp [h])
    let x := (altSeq M N u k).get hk_some
    have hx : altSeq M N u k = some x := (Option.some_get hk_some).symm
    have hadj : G.Adj x w := by
      rcases Nat.even_or_odd k with hev | hodd
      · rw [altSeq_succ_even hev hx, stepOf_eq_some_iff hN] at h
        exact N.adj_sub h.1
      · rw [altSeq_succ_odd hodd hx, stepOf_eq_some_iff hM] at h
        exact M.adj_sub h.1
    (buildWalk hM hN k hx).concat hadj

private lemma buildWalk_length {M N : G.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching)
    {u : V} :
    ∀ (k : ℕ) {w : V} (h : altSeq M N u k = some w), (buildWalk hM hN k h).length = k
  | 0, w, h => by
    have heq : u = w := Option.some.inj h
    subst heq
    rfl
  | k + 1, w, h => by
    simp only [buildWalk, Walk.length_concat]
    rw [buildWalk_length hM hN k _]

private lemma getVert_concat_of_le {u x w : V} (p : G.Walk u x) (hadj : G.Adj x w) :
    ∀ {i : ℕ}, i ≤ p.length → (p.concat hadj).getVert i = p.getVert i := by
  induction p with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    rfl
  | @cons a b c hab p ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Walk.concat_cons, Walk.getVert_cons_succ]
      exact ih hadj (by simpa using hi)

private lemma buildWalk_getVert {M N : G.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching)
    {u : V} :
    ∀ (k : ℕ) {w : V} (h : altSeq M N u k = some w) (i : ℕ), i ≤ k →
      altSeq M N u i = some ((buildWalk hM hN k h).getVert i)
  | 0, w, h, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    have heq : u = w := Option.some.inj h
    subst heq
    rfl
  | k + 1, w, h, i, hi => by
    have hk_some : (altSeq M N u k).isSome := altSeq_isSome_of_le (Nat.le_succ k) (by simp [h])
    let x := (altSeq M N u k).get hk_some
    have hx : altSeq M N u k = some x := (Option.some_get hk_some).symm
    have hlen : (buildWalk hM hN k hx).length = k := buildWalk_length hM hN k hx
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have hlen' : (buildWalk hM hN (k + 1) h).length = k + 1 := buildWalk_length hM hN (k + 1) h
      have hgv : (buildWalk hM hN (k + 1) h).getVert (k + 1) = w := by
        conv_lhs => arg 2; rw [← hlen']
        exact Walk.getVert_length _
      rw [hgv]
      exact h
    · simp only [buildWalk]
      rw [getVert_concat_of_le _ _ (by omega)]
      exact buildWalk_getVert hM hN k hx i (by omega)

private lemma exists_augmentingPath_of_lt_ncard [Fintype V]
    {M N : G.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching)
    (hcard : M.edgeSet.ncard < N.edgeSet.ncard) :
    ∃ (u v : V) (p : G.Walk u v), p.IsAugmentingPath M := by
  classical
  -- Sets of vertices incident to N \ M and M \ N
  let SN : Set V := {x : V | (stepOf N M x).isSome}
  let SM : Set V := {x : V | (stepOf M N x).isSome}
  -- Count SN and SM: |SN| = 2 * |N \ M|, |SM| = 2 * |M \ N|
  have hcard_S : ∀ (A B : G.Subgraph) (hA : A.IsMatching),
      ({x : V | (stepOf A B x).isSome}).ncard = 2 * (A.edgeSet \ B.edgeSet).ncard := by
    intro A B hA
    -- Map each vertex x with stepOf A B x = some y to the edge s(x, y) ∈ A.edgeSet \ B.edgeSet
    let S : Finset V := Finset.univ.filter (fun x => (stepOf A B x).isSome)
    let E : Finset (Sym2 V) := Finset.univ.filter (fun e => e ∈ A.edgeSet \ B.edgeSet)
    have hS_nc : ({x : V | (stepOf A B x).isSome}).ncard = S.card := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext x; simp [S]
    have hE_nc : (A.edgeSet \ B.edgeSet).ncard = E.card := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext e; simp [E]
    rw [hS_nc, hE_nc]
    let g : V → Sym2 V := fun x =>
      match stepOf A B x with
      | some y => s(x, y)
      | none => s(x, x)
    have hmaps : ∀ x ∈ S, g x ∈ E := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
      have hxy := (stepOf_eq_some_iff hA).mp hy
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, g, hy, Set.mem_sdiff,
        Subgraph.mem_edgeSet]
      exact hxy
    have hfib : ∀ e ∈ E, (S.filter (fun x => g x = e)).card = 2 := by
      intro e he
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff] at he
      induction e with | mk a b =>
      have hab : A.Adj a b ∧ ¬ B.Adj a b := he
      have hne : a ≠ b := hab.1.ne
      have hfa : stepOf A B a = some b := (stepOf_eq_some_iff hA).mpr hab
      have hfb : stepOf A B b = some a := (stepOf_symm hA).mp hfa
      have hfilt : S.filter (fun x => g x = s(a, b)) = {a, b} := by
        ext x
        simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hgx⟩
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
          simp only [g, hy] at hgx
          rcases Sym2.eq_iff.mp hgx with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨by simp [hfa], by simp [g, hfa]⟩
          · exact ⟨by simp [hfb], by simp [g, hfb, Sym2.eq_swap]⟩
      rw [hfilt, Finset.card_pair hne]
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hSN_card : SN.ncard = 2 * (N.edgeSet \ M.edgeSet).ncard := hcard_S N M hN
  have hSM_card : SM.ncard = 2 * (M.edgeSet \ N.edgeSet).ncard := hcard_S M N hM
  have hncard_split : ∀ (X Y : Set (Sym2 V)), (X \ Y).ncard + (X ∩ Y).ncard = X.ncard := by
    intro X Y
    have hdisj : Disjoint (X \ Y) (X ∩ Y) := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_inter]
  have hdiff_lt : (M.edgeSet \ N.edgeSet).ncard < (N.edgeSet \ M.edgeSet).ncard := by
    have h1 := hncard_split M.edgeSet N.edgeSet
    have h2 := hncard_split N.edgeSet M.edgeSet
    rw [Set.inter_comm] at h2
    omega
  have hSM_lt_SN : SM.ncard < SN.ncard := by omega
  have hncard_split_V : ∀ (X Y : Set V), (X \ Y).ncard + (X ∩ Y).ncard = X.ncard := by
    intro X Y
    have hdisj : Disjoint (X \ Y) (X ∩ Y) := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_inter]
  have hdiff_S : (SM \ SN).ncard < (SN \ SM).ncard := by
    have h1 := hncard_split_V SM SN
    have h2 := hncard_split_V SN SM
    rw [Set.inter_comm] at h2
    omega
  -- Every vertex in SN \ SM is M-exposed
  have hexposed : ∀ x ∈ SN \ SM, x ∉ M.verts := by
    intro x ⟨hxN, hxM⟩ hxverts
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hxN
    have hxyN := (stepOf_eq_some_iff hN).mp hy
    obtain ⟨z, hzM, _⟩ := hM hxverts
    have hnot_SM : stepOf M N x = none := Option.not_isSome_iff_eq_none.mp hxM
    have hzN : N.Adj x z := by
      by_contra hnotN
      have := (stepOf_eq_some_iff hM).mpr ⟨hzM, hnotN⟩
      rw [hnot_SM] at this
      exact absurd this (by simp)
    have hyz : y = z := hN.eq_of_adj_left hxyN.1 hzN
    exact hxyN.2 (hyz ▸ hzM)
  -- For each u ∈ SN \ SM, let L(u) be the termination length and endV(u) the terminal vertex
  have hterm : ∀ u : V, u ∈ SN \ SM →
      ∃ L : ℕ, 0 < L ∧ (altSeq M N u L).isSome ∧ altSeq M N u (L + 1) = none := by
    intro u ⟨huN, huM⟩
    have huM' : stepOf M N u = none := Option.not_isSome_iff_eq_none.mp huM
    obtain ⟨L, hL_some, hL_end⟩ := altSeq_terminates hM hN huM'
    refine ⟨L, ?_, hL_some, hL_end⟩
    by_contra hL0
    have h0 : L = 0 := by omega
    subst h0
    rw [altSeq_succ_even Even.zero rfl] at hL_end
    exact absurd hL_end (Option.isSome_iff_ne_none.mp huN)
  -- Suppose for contradiction every u ∈ SN \ SM terminates at a vertex in SM \ SN
  have hexists_odd : ∃ u ∈ SN \ SM, ∃ L : ℕ, 0 < L ∧ Odd L ∧
      ∃ w, altSeq M N u L = some w ∧ w ∈ SN \ SM := by
    by_contra hall_even
    push Not at hall_even
    -- Define injective map from SN \ SM to SM \ SN
    let endV : {u : V // u ∈ SN \ SM} → V := fun u =>
      let h := hterm u.1 u.2
      (altSeq M N u.1 h.choose).get h.choose_spec.2.1
    have hendV_mem : ∀ u : {u : V // u ∈ SN \ SM}, endV u ∈ SM \ SN := by
      intro u
      let h := hterm u.1 u.2
      let L := h.choose
      have hL_pos : 0 < L := h.choose_spec.1
      have hL_some : (altSeq M N u.1 L).isSome := h.choose_spec.2.1
      have hL_end : altSeq M N u.1 (L + 1) = none := h.choose_spec.2.2
      have hw : altSeq M N u.1 L = some (endV u) := (Option.some_get hL_some).symm
      obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
      have hL'_some := altSeq_isSome_of_le (show L' ≤ L by omega) hL_some
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hL'_some
      rcases Nat.even_or_odd L with hev | hodd
      · have hodd' : Odd L' := by obtain ⟨a, ha⟩ := hev; exact ⟨a - 1, by omega⟩
        have hstep : stepOf M N p = some (endV u) := by
          rw [← altSeq_succ_odd hodd' hp, show L' + 1 = L from hL'.symm, hw]
        have hM_end : (stepOf M N (endV u)).isSome := by
          rw [(stepOf_symm hM).mp hstep]; simp
        have hN_end : ¬ (stepOf N M (endV u)).isSome := by
          have : stepOf N M (endV u) = none := by rw [← altSeq_succ_even hev hw, hL_end]
          simp [this]
        exact ⟨hM_end, hN_end⟩
      · have hev' : Even L' := by obtain ⟨a, ha⟩ := hodd; exact ⟨a, by omega⟩
        have hstep : stepOf N M p = some (endV u) := by
          rw [← altSeq_succ_even hev' hp, show L' + 1 = L from hL'.symm, hw]
        have hN_end : (stepOf N M (endV u)).isSome := by
          rw [(stepOf_symm hN).mp hstep]; simp
        have hM_end : ¬ (stepOf M N (endV u)).isSome := by
          have : stepOf M N (endV u) = none := by rw [← altSeq_succ_odd hodd hw, hL_end]
          simp [this]
        exact absurd ⟨hN_end, hM_end⟩ (hall_even u.1 u.2 L hL_pos hodd (endV u) hw)
    have hendV_inj : Function.Injective endV := by
      intro u₁ u₂ heq
      apply Subtype.ext
      let h₁ := hterm u₁.1 u₁.2
      let h₂ := hterm u₂.1 u₂.2
      have hw₁ : altSeq M N u₁.1 h₁.choose = some (endV u₁) := (Option.some_get _).symm
      have hw₂ : altSeq M N u₂.1 h₂.choose = some (endV u₁) := by
        rw [heq]; exact (Option.some_get _).symm
      exact altSeq_end_inj hM hN
        (Option.not_isSome_iff_eq_none.mp u₁.2.2)
        (Option.not_isSome_iff_eq_none.mp u₂.2.2)
        h₁.choose_spec.1 h₂.choose_spec.1 hw₁ hw₂
        h₁.choose_spec.2.2 h₂.choose_spec.2.2
    -- Contradiction: |SN \ SM| ≤ |SM \ SN|
    have hcard_le : (SN \ SM).ncard ≤ (SM \ SN).ncard := by
      have hsub : Set.range endV ⊆ SM \ SN := by
        rintro _ ⟨u, rfl⟩
        exact hendV_mem u
      calc
        (SN \ SM).ncard = Nat.card {u : V // u ∈ SN \ SM} := (Nat.card_coe_set_eq _).symm
        _ = (Set.range endV).ncard := (Set.ncard_range_of_injective hendV_inj).symm
        _ ≤ (SM \ SN).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  obtain ⟨u, hu, L, hL_pos, _, w, hw, hw_mem⟩ := hexists_odd
  let p : G.Walk u w := buildWalk hM hN L hw
  have hp_len : p.length = L := buildWalk_length hM hN L hw
  have huM : stepOf M N u = none := Option.not_isSome_iff_eq_none.mp hu.2
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, List.nodup_iff_injective_getElem]
    intro i j hij
    have hi_le : i.1 ≤ L := by
      have h1 : i.1 < p.length + 1 := Walk.length_support p ▸ i.2
      omega
    have hj_le : j.1 ≤ L := by
      have h1 : j.1 < p.length + 1 := Walk.length_support p ▸ j.2
      omega
    have hvi : p.getVert i.1 = p.support[i.1] := Walk.getVert_eq_support_getElem p (by omega)
    have hvj : p.getVert j.1 = p.support[j.1] := Walk.getVert_eq_support_getElem p (by omega)
    have hai := buildWalk_getVert hM hN L hw i.1 hi_le
    have haj := buildWalk_getVert hM hN L hw j.1 hj_le
    dsimp only at hij
    rw [hvi] at hai
    rw [hvj, ← hij] at haj
    exact Fin.ext (altSeq_inj hM hN huM hai haj)
  refine ⟨u, w, p, hp_path, hexposed u hu, hexposed w hw_mem, by omega, ?_⟩
  intro i hi
  have hi_lt : i < L := by rw [Walk.length_edges, hp_len] at hi; exact hi
  rw [edges_getElem_eq p i hi]
  have hai := buildWalk_getVert hM hN L hw i (by omega)
  have hai1 := buildWalk_getVert hM hN L hw (i + 1) (by omega)
  rcases Nat.even_or_odd i with hev | hodd
  · rw [altSeq_succ_even hev hai] at hai1
    have hstep := (stepOf_eq_some_iff hN).mp hai1
    exact ⟨fun hm => absurd (M.mem_edgeSet.mp hm) hstep.2,
      fun ho => absurd hev (Nat.not_even_iff_odd.mpr ho)⟩
  · rw [altSeq_succ_odd hodd hai] at hai1
    have hstep := (stepOf_eq_some_iff hM).mp hai1
    exact ⟨fun _ => hodd, fun _ => M.mem_edgeSet.mpr hstep.1⟩

end Backward

end Berge

public section

namespace SimpleGraph.Subgraph.IsMatching

/-- **Berge's theorem**: in a finite simple graph `G`, a matching `M` has maximum cardinality among
all matchings of `G` if and only if there is no `M`-augmenting path in `G`. -/
theorem berge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) ↔
      ¬ ∃ (u v : V) (p : G.Walk u v), p.IsAugmentingPath M := by
  constructor
  · intro hmax ⟨u, v, p, hp⟩
    obtain ⟨N, hN, hlt⟩ := Berge.exists_larger_matching_of_augmentingPath hM hp
    exact absurd (hmax N hN) (not_le_of_gt hlt)
  · intro hno N hN
    by_contra hlt
    exact hno (Berge.exists_augmentingPath_of_lt_ncard hM hN (lt_of_not_ge hlt))

end SimpleGraph.Subgraph.IsMatching

end
