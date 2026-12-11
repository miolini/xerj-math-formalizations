/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Petersen's 2-Factor Theorem

This file formalizes Petersen's 1891 2-factor theorem (`Q17001601`):
every finite `2k`-regular `SimpleGraph V` decomposes into `k` edge-disjoint `2`-factors
(spanning `2`-regular subgraphs).

The proof proceeds in two clean steps:
1. **Eulerian orientation (`exists_eulerian_orientation`)**: by cycle-peeling induction on the
   number of edges, every finite graph with all degrees even admits an orientation where every
   vertex has `outdeg v = G.degree v / 2` and `indeg v = G.degree v / 2`.
2. **Bipartite matching peeling via Hall's Marriage Theorem (`two_factor_decomp_of_orientation`)**:
   for `k ≥ 1`, Hall's condition `|S| ≤ |N(S)|` holds by double counting `(m + 1) * |S| ≤ (m + 1) * |N(S)|`,
   yielding a bijection `e : V ≃ V` whose undirected edges form a `2`-factor; peeling it off
   reduces `k` to `k - 1`.
-/

@[expose] public section

namespace TwoFactorTheorem

open Classical

/-! ### 1. Cycle Peeling and Eulerian Orientation -/

/-- Find a simple cycle `C : List V` of length `≥ 3` in a finite graph `G` with all degrees even
and at least one edge. -/
private lemma exists_cycle_of_even_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v, Even (G.degree v)) (hne : G.edgeFinset.Nonempty) :
    ∃ C : List V, 3 ≤ C.length ∧ C.Nodup ∧
      (∀ i : ℕ, (hi : i + 1 < C.length) → G.Adj C[i] C[i + 1]) ∧
      ∀ (h0 : 0 < C.length), G.Adj (C.getLast (List.length_pos_iff.mp h0)) C[0] := by
  classical
  -- Grow a simple path `L` (`L.Nodup`, `2 ≤ L.length`, `IsChain`) until we close a cycle
  suffices h : ∀ k : ℕ, ∀ L : List V,
      Fintype.card V - L.length = k →
      2 ≤ L.length → L.Nodup →
      (∀ i : ℕ, (hi : i + 1 < L.length) → G.Adj L[i] L[i + 1]) →
      ∃ C : List V, 3 ≤ C.length ∧ C.Nodup ∧
        (∀ i : ℕ, (hi : i + 1 < C.length) → G.Adj C[i] C[i + 1]) ∧
        ∀ (h0 : 0 < C.length), G.Adj (C.getLast (List.length_pos_iff.mp h0)) C[0] by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne_uv : u ≠ v := G.ne_of_adj huv
      refine h (Fintype.card V - 2) [u, v] rfl (by simp) (by simp [hne_uv]) ?_
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa using huv
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro L hk hlen hnodup hchain
    have hL_pos : L ≠ [] := List.length_pos_iff.mp (by omega)
    let x := L.getLast hL_pos
    have hx_eq : x = L[L.length - 1] := List.getLast_eq_getElem hL_pos
    let prev := L[L.length - 2]
    have hprev_adj : G.Adj prev x := by
      have h1 : L.length - 2 + 1 < L.length := by omega
      have hch := hchain (L.length - 2) h1
      have h2 : L[L.length - 2 + 1] = x := by rw [hx_eq]; congr 1; omega
      rwa [h2] at hch
    by_cases hex_back : ∃ j : ℕ, ∃ _ : j < L.length - 2, G.Adj x (L[j]'(by omega))
    · obtain ⟨j, hj_lt, hj_adj⟩ := hex_back
      let C := L.drop j
      have hC_len : C.length = L.length - j := List.length_drop
      have hC_ge3 : 3 ≤ C.length := by omega
      have hC_nodup : C.Nodup := hnodup.sublist (List.drop_sublist j L)
      refine ⟨C, hC_ge3, hC_nodup, ?_, ?_⟩
      · intro i hi
        have hi' : j + i + 1 < L.length := by omega
        have h1 := hchain (j + i) hi'
        simpa [C, List.getElem_drop, Nat.add_assoc] using h1
      · intro h0
        have hlast : C.getLast (List.length_pos_iff.mp h0) = x := by
          rw [List.getLast_eq_getElem, hx_eq]
          simp [C, List.getElem_drop]
          congr 1
          omega
        have hhead : C[0] = L[j] := by simp [C, List.getElem_drop]
        rw [hlast, hhead]
        exact hj_adj
    · push Not at hex_back
      -- Every neighbor of `x` in `L.toFinset` must be `prev`
      have hsub : G.neighborFinset x ∩ L.toFinset ⊆ {prev} := by
        intro y hy
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset] at hy
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hy.2
        have hj_ne_last : j ≠ L.length - 1 := by
          intro hlast
          simp only [← hj_eq, hlast, ← hx_eq] at hy
          exact G.loopless.irrefl x hy.1
        have hj_ge : L.length - 2 ≤ j := by
          by_contra hlt
          push Not at hlt
          exact hex_back j hlt (hj_eq ▸ hy.1)
        have hj_eq_prev : j = L.length - 2 := by omega
        rw [Finset.mem_singleton, ← hj_eq]
        congr 1
      have hcard_inter : (G.neighborFinset x ∩ L.toFinset).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_singleton prev).le
      have hdeg_pos : 0 < G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨prev, (SimpleGraph.mem_neighborFinset G x prev).mpr hprev_adj.symm⟩
      have hdeg_ge2 : 2 ≤ G.degree x := by
        obtain ⟨r, hr⟩ := heven x
        omega
      have hex_out : (G.neighborFinset x \ L.toFinset).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (G.neighborFinset x \ L.toFinset).card +
            (G.neighborFinset x ∩ L.toFinset).card = G.degree x := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_sdiff_add_card_inter _ _
        omega
      obtain ⟨y, hy⟩ := hex_out
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, List.mem_toFinset] at hy
      let L' := L ++ [y]
      have hL'_len : L'.length = L.length + 1 := by simp [L']
      have hL'_nodup : L'.Nodup := List.nodup_append.mpr ⟨hnodup, List.nodup_singleton y, by
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact fun heq => hy.2 (heq ▸ ha)⟩
      have hL'_lt : Fintype.card V - L'.length < k := by
        have hle : L'.length ≤ Fintype.card V := hL'_nodup.length_le_card
        omega
      refine ih (Fintype.card V - L'.length) hL'_lt L' rfl (by omega) hL'_nodup ?_
      intro i hi
      by_cases hiL : i + 1 < L.length
      · have h1 := hchain i hiL
        simpa [L', List.getElem_append_left hiL, List.getElem_append_left (Nat.lt_of_succ_lt hiL)] using h1
      · have hi_eq : i = L.length - 1 := by omega
        subst hi_eq
        have h1 : (L ++ [y])[L.length - 1] = x := by
          rw [List.getElem_append_left (by omega), ← hx_eq]
        have h2 : (L ++ [y])[L.length - 1 + 1] = y := by
          have hidx : L.length - 1 + 1 = L.length := by omega
          simp [hidx]
        dsimp [L']
        rw [h1, h2]
        exact hy.1

/-- **Eulerian orientation** of any finite `SimpleGraph V` with all degrees even:
there exists an orientation `dir : V → V → Bool` of `G` such that every vertex `v` has
`outdeg v = G.degree v / 2` (and hence `indeg v = G.degree v / 2`). -/
private lemma exists_eulerian_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : ∀ v, Even (G.degree v)) :
    ∃ dir : V → V → Bool,
      (∀ u v, dir u v = true → G.Adj u v) ∧
      (∀ u v, dir u v = true → dir v u = false) ∧
      (∀ u v, G.Adj u v → dir u v = true ∨ dir v u = true) ∧
      (∀ v, (Finset.univ.filter (fun w => dir v w = true)).card = G.degree v / 2) := by
  classical
  suffices h : ∀ m : ℕ, ∀ G : SimpleGraph V, [DecidableRel G.Adj] →
      G.edgeFinset.card = m → (∀ v, Even (G.degree v)) →
      ∃ dir : V → V → Bool,
        (∀ u v, dir u v = true → G.Adj u v) ∧
        (∀ u v, dir u v = true → dir v u = false) ∧
        (∀ u v, G.Adj u v → dir u v = true ∨ dir v u = true) ∧
        (∀ v, (Finset.univ.filter (fun w => dir v w = true)).card = G.degree v / 2) from
    h G.edgeFinset.card G rfl heven
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ hm heven
    by_cases hne : G.edgeFinset.Nonempty
    · obtain ⟨C, hC_len, hC_nodup, hC_chain, hC_last⟩ := exists_cycle_of_even_degree G heven hne
      let next : ℕ → V := fun i => C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))
      let cycEdges : Finset (Sym2 V) :=
        (Finset.range C.length).image fun i =>
          if hi : i < C.length then s(C[i], next i) else s(C[0]'(by omega), C[0]'(by omega))
      have hmem_cyc : ∀ {i : ℕ} (hi : i < C.length), s(C[i], next i) ∈ cycEdges := fun {i} hi =>
        Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by simp [hi]⟩
      have hcyc_sub : cycEdges ⊆ G.edgeFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
        have hi_lt : i < C.length := Finset.mem_range.mp hi
        simp only [hi_lt, ↓reduceDIte, SimpleGraph.mem_edgeFinset]
        by_cases hi1 : i + 1 < C.length
        · have := hC_chain i hi1
          simpa [next, Nat.mod_eq_of_lt hi1] using this
        · have hi_eq : i = C.length - 1 := by omega
          subst hi_eq
          have hmod : (C.length - 1 + 1) % C.length = 0 := by
            rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
          have h0 : 0 < C.length := by omega
          have := hC_last h0
          rw [List.getLast_eq_getElem] at this
          simpa [next, hmod] using this
      let G' : SimpleGraph V := G.deleteEdges cycEdges
      have hG'_card : G'.edgeFinset.card < m := by
        rw [← hm]
        have hsub : G'.edgeFinset ⊆ G.edgeFinset \ cycEdges := by
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeFinset] at he
            rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
            exact SimpleGraph.deleteEdges_adj.mp he
        have hlt_sdiff : (G.edgeFinset \ cycEdges).card < G.edgeFinset.card := by
          have hne_cyc : cycEdges.Nonempty := ⟨_, hmem_cyc (by omega : 0 < C.length)⟩
          exact Finset.card_lt_card (Finset.sdiff_ssubset hcyc_sub hne_cyc)
        exact (Finset.card_le_card hsub).trans_lt hlt_sdiff
      -- Compute degrees in `G'`
      have hcyc_deg : ∀ v : V,
          (Finset.univ.filter (fun w => s(v, w) ∈ cycEdges)).card = if v ∈ C then 2 else 0 := by
        intro v
        split_ifs with hv
        · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hv
          let prevIdx := (i + C.length - 1) % C.length
          let nextIdx := (i + 1) % C.length
          have hprev_lt : prevIdx < C.length := Nat.mod_lt _ (by omega)
          have hnext_lt : nextIdx < C.length := Nat.mod_lt _ (by omega)
          have hne_pn : C[prevIdx] ≠ C[nextIdx] := by
            intro h
            have heq := hC_nodup.getElem_inj_iff.mp h
            dsimp [prevIdx, nextIdx] at heq
            rcases Nat.eq_zero_or_pos i with rfl | hi_pos
            · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length),
                Nat.mod_eq_of_lt (by omega : 1 < C.length)] at heq
              omega
            · have h1 : (i + C.length - 1) % C.length = i - 1 := by
                rw [show i + C.length - 1 = (i - 1) + C.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1] at heq
              by_cases hi1 : i + 1 < C.length
              · rw [Nat.mod_eq_of_lt hi1] at heq; omega
              · have : i + 1 = C.length := by omega
                rw [this, Nat.mod_self] at heq; omega
          have hset : Finset.univ.filter (fun w => s(v, w) ∈ cycEdges) =
              {C[prevIdx], C[nextIdx]} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, cycEdges, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨j, hj_lt, hj_eq⟩
              simp only [hj_lt, ↓reduceDIte, Sym2.eq_iff] at hj_eq
              rcases hj_eq with ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩
              · have hj_eq_i : j = i := hC_nodup.getElem_inj_iff.mp (hvw1.trans hi_eq.symm)
                right
                rw [← hvw2, hj_eq_i]
              · have hj_next : (j + 1) % C.length = i :=
                  hC_nodup.getElem_inj_iff.mp (hvw2.trans hi_eq.symm)
                left
                rw [← hvw1]
                congr 1
                by_cases hj1 : j + 1 < C.length
                · rw [Nat.mod_eq_of_lt hj1] at hj_next
                  dsimp [prevIdx]
                  rw [← hj_next, show j + 1 + C.length - 1 = j + C.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
                · have hj_eq_last : j = C.length - 1 := by omega
                  rw [hj_eq_last, show C.length - 1 + 1 = C.length by omega, Nat.mod_self] at hj_next
                  subst hj_next
                  dsimp [prevIdx]
                  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length), hj_eq_last]
            · rintro (rfl | rfl)
              · refine ⟨prevIdx, hprev_lt, ?_⟩
                simp only [hprev_lt, ↓reduceDIte]
                have hmod : (prevIdx + 1) % C.length = i := by
                  dsimp [prevIdx]
                  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
                  · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length),
                      show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
                  · rw [show i + C.length - 1 = (i - 1) + C.length by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < C.length),
                      show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi_lt]
                simp only [next, hmod, hi_eq, Sym2.eq_swap]
              · exact ⟨i, hi_lt, by dsimp [nextIdx]; simp [hi_lt, next, hi_eq]⟩
          rw [hset, Finset.card_pair hne_pn]
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hmem
          rcases Finset.mem_image.mp hmem with ⟨j, hj_lt, hj_eq⟩
          have hj_lt' : j < C.length := Finset.mem_range.mp hj_lt
          simp only [hj_lt', ↓reduceDIte] at hj_eq
          have hvw : v = C[j] ∨ v = next j := by
            have := congr_arg (v ∈ ·) hj_eq
            simpa using this
          rcases hvw with rfl | rfl
          · exact hv (List.getElem_mem _)
          · exact hv (List.getElem_mem _)
      have hG'_deg : ∀ v : V, G'.degree v = G.degree v - (if v ∈ C then 2 else 0) := by
        intro v
        have hpart : G'.neighborFinset v ∪ (Finset.univ.filter (fun w => s(v, w) ∈ cycEdges)) =
            G.neighborFinset v := by
          ext w
          simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
            Finset.mem_univ, true_and, G', SimpleGraph.deleteEdges_adj]
          constructor
          · rintro (⟨h1, _⟩ | h2)
            · exact h1
            · exact G.mem_edgeFinset.mp (hcyc_sub h2)
          · intro h
            by_cases hc : s(v, w) ∈ cycEdges
            · exact Or.inr hc
            · exact Or.inl ⟨h, hc⟩
        have hdisj : Disjoint (G'.neighborFinset v) (Finset.univ.filter (fun w => s(v, w) ∈ cycEdges)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj] at hw1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw2
          exact hw1.2 hw2
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hpart, SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree, hcyc_deg v] at hcard
        omega
      have hG'_even : ∀ v, Even (G'.degree v) := by
        intro v
        rw [hG'_deg v]
        obtain ⟨r, hr⟩ := heven v
        split_ifs with hv
        · refine ⟨r - 1, ?_⟩; omega
        · exact ⟨r, by omega⟩
      obtain ⟨dir', hdir'_adj, hdir'_skew, hdir'_cov, hdir'_deg⟩ :=
        ih G'.edgeFinset.card hG'_card G' rfl hG'_even
      -- Add directed edges of `C` to `dir'`
      let isCycDir : V → V → Bool := fun u v =>
        decide (∃ i : ℕ, ∃ hi : i < C.length, C[i] = u ∧ next i = v)
      let dir : V → V → Bool := fun u v => dir' u v || isCycDir u v
      have hCyc_skew : ∀ u v, isCycDir u v = true → isCycDir v u = false := by
        intro u v huv
        rw [Bool.eq_false_iff]
        intro hvu
        simp only [isCycDir, decide_eq_true_eq] at huv hvu
        obtain ⟨i, hi, rfl, rfl⟩ := huv
        obtain ⟨j, hj, hj1, hj2⟩ := hvu
        -- `C[j] = next i = C[(i + 1) % n]` and `next j = C[i]`, so `(i + 2) % n = i`, impossible since `n ≥ 3`
        have hj_eq : j = (i + 1) % C.length := hC_nodup.getElem_inj_iff.mp hj1
        have hj2_eq : (j + 1) % C.length = i := hC_nodup.getElem_inj_iff.mp hj2
        rw [hj_eq] at hj2_eq
        by_cases hi1 : i + 1 < C.length
        · rw [Nat.mod_eq_of_lt hi1] at hj2_eq
          by_cases hi2 : i + 2 < C.length
          · rw [show i + 1 + 1 = i + 2 by omega, Nat.mod_eq_of_lt hi2] at hj2_eq; omega
          · have : i + 1 + 1 = C.length := by omega
            rw [this, Nat.mod_self] at hj2_eq; omega
        · have hi_last : i + 1 = C.length := by omega
          rw [hi_last, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < C.length)] at hj2_eq
          omega
      have hCyc_disj : ∀ u v, isCycDir u v = true → dir' u v = false := by
        intro u v huv
        rw [Bool.eq_false_iff]
        intro hd
        have hadj' := hdir'_adj u v hd
        simp only [G', SimpleGraph.deleteEdges_adj] at hadj'
        simp only [isCycDir, decide_eq_true_eq] at huv
        obtain ⟨i, hi, rfl, rfl⟩ := huv
        exact hadj'.2 (hmem_cyc hi)
      refine ⟨dir, ?_, ?_, ?_, ?_⟩
      · intro u v huv
        simp only [dir, Bool.or_eq_true] at huv
        rcases huv with h1 | h2
        · exact (SimpleGraph.deleteEdges_adj.mp (hdir'_adj u v h1)).1
        · simp only [isCycDir, decide_eq_true_eq] at h2
          obtain ⟨i, hi, rfl, rfl⟩ := h2
          exact G.mem_edgeFinset.mp (hcyc_sub (hmem_cyc hi))
      · intro u v huv
        simp only [dir, Bool.or_eq_true, Bool.or_eq_false_iff] at huv ⊢
        rcases huv with h1 | h2
        · refine ⟨hdir'_skew u v h1, ?_⟩
          rw [Bool.eq_false_iff]
          intro hc
          have h1' := hdir'_adj u v h1
          simp only [G', SimpleGraph.deleteEdges_adj] at h1'
          simp only [isCycDir, decide_eq_true_eq] at hc
          obtain ⟨i, hi, rfl, rfl⟩ := hc
          exact h1'.2 (by rw [Sym2.eq_swap]; exact hmem_cyc hi)
        · refine ⟨?_, hCyc_skew u v h2⟩
          rw [Bool.eq_false_iff]
          intro hd
          have hd' := hdir'_adj v u hd
          simp only [G', SimpleGraph.deleteEdges_adj] at hd'
          simp only [isCycDir, decide_eq_true_eq] at h2
          obtain ⟨i, hi, rfl, rfl⟩ := h2
          exact hd'.2 (by rw [Sym2.eq_swap]; exact hmem_cyc hi)
      · intro u v huv
        by_cases hc : s(u, v) ∈ cycEdges
        · rcases Finset.mem_image.mp hc with ⟨i, hi, hi_eq⟩
          have hi_lt : i < C.length := Finset.mem_range.mp hi
          simp only [hi_lt, ↓reduceDIte, Sym2.eq_iff] at hi_eq
          rcases hi_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; simp only [dir, isCycDir, Bool.or_eq_true, decide_eq_true_eq]
            right; exact ⟨i, hi_lt, rfl, rfl⟩
          · right; simp only [dir, isCycDir, Bool.or_eq_true, decide_eq_true_eq]
            right; exact ⟨i, hi_lt, rfl, rfl⟩
        · have hG'uv : G'.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, hc⟩
          rcases hdir'_cov u v hG'uv with h1 | h2
          · left; simp [dir, h1]
          · right; simp [dir, h2]
      · intro v
        have hpart : Finset.univ.filter (fun w => dir v w = true) =
            Finset.univ.filter (fun w => dir' v w = true) ∪
            Finset.univ.filter (fun w => isCycDir v w = true) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, dir, Bool.or_eq_true]
        have hdisj : Disjoint (Finset.univ.filter (fun w => dir' v w = true))
            (Finset.univ.filter (fun w => isCycDir v w = true)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
          have := hCyc_disj v w hw2
          rw [hw1] at this
          exact Bool.noConfusion this
        have hcyc_out : (Finset.univ.filter (fun w => isCycDir v w = true)).card =
            if v ∈ C then 1 else 0 := by
          split_ifs with hv
          · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hv
            have hset : Finset.univ.filter (fun w => isCycDir v w = true) = {next i} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                isCycDir, decide_eq_true_eq]
              constructor
              · rintro ⟨j, hj_lt, hj1, rfl⟩
                have := hC_nodup.getElem_inj_iff.mp (hj1.trans hi_eq.symm)
                subst this; rfl
              · rintro rfl
                exact ⟨i, hi_lt, hi_eq, rfl⟩
            rw [hset, Finset.card_singleton]
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w _ hw
            simp only [isCycDir, decide_eq_true_eq] at hw
            obtain ⟨i, hi_lt, hi_eq, _⟩ := hw
            exact hv (hi_eq ▸ List.getElem_mem _)
        rw [hpart, Finset.card_union_of_disjoint hdisj, hdir'_deg v, hcyc_out, hG'_deg v]
        split_ifs with hv
        · have h2le : 2 ≤ G.degree v := by
            obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hv
            have hmem : next i ∈ G.neighborFinset v := by
              rw [SimpleGraph.mem_neighborFinset]
              exact G.mem_edgeFinset.mp (hcyc_sub (hmem_cyc hi_lt)) |> fun h =>
                by rwa [← hi_eq]
            have hpos : 0 < G.degree v := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨_, hmem⟩
            obtain ⟨r, hr⟩ := heven v
            omega
          omega
        · omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨fun _ _ => false, fun u v h => Bool.noConfusion h,
        fun u v h => Bool.noConfusion h, fun u v h => by
          have : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr h
          rw [hne] at this
          exact absurd this (Finset.notMem_empty _),
        fun v => by
          have h0 : G.degree v = 0 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            have : s(v, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hw
            rw [hne] at this
            exact Finset.notMem_empty _ this
          simp [h0]⟩

/-! ### 2. 2-Factor Decomposition via Hall's Marriage Theorem -/

/-- Decompose a `k`-regular Eulerian orientation into `k` edge-disjoint `2`-factors. -/
private lemma two_factor_decomp_of_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) : ∀ (dir : V → V → Bool),
      (∀ v, dir v v = false) →
      (∀ u v, dir u v = true → dir v u = false) →
      (∀ v, (Finset.univ.filter (fun w => dir v w = true)).card = k) →
      (∀ v, (Finset.univ.filter (fun w => dir w v = true)).card = k) →
      ∃ F : Fin k → SimpleGraph V,
        (∀ i v, (F i).degree v = 2) ∧
        (∀ i u v, (F i).Adj u v → dir u v = true ∨ dir v u = true) ∧
        (∀ i j, i ≠ j → Disjoint (F i).edgeSet (F j).edgeSet) ∧
        (∀ u v, (dir u v = true ∨ dir v u = true) ↔ ∃ i, (F i).Adj u v) := by
  induction k with
  | zero =>
    intro dir _ _ hout _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun u v => ?_⟩
    constructor
    · rintro (h | h)
      · have h0 := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (hout u)) (Finset.mem_univ v)
        exact absurd h h0
      · have h0 := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (hout v)) (Finset.mem_univ u)
        exact absurd h h0
    · rintro ⟨i, _⟩
      exact Fin.elim0 i
  | succ m ih =>
    intro dir hloop hskew hout hin
    let N : V → Finset V := fun v => Finset.univ.filter (fun w => dir v w = true)
    have hhall : ∀ S : Finset V, S.card ≤ (S.biUnion N).card := by
      intro S
      have hcount1 : ∑ v ∈ S, (N v).card = (m + 1) * S.card := by
        simp [N, hout, Finset.sum_const, mul_comm]
      have hcount2 : ∑ v ∈ S, (N v).card ≤ (m + 1) * (S.biUnion N).card := by
        have h1 : ∑ v ∈ S, (N v).card = ∑ v ∈ S, ∑ w ∈ S.biUnion N, if dir v w = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hsub : N v ⊆ S.biUnion N := Finset.subset_biUnion_of_mem N hv
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext w
          simp only [Finset.mem_filter, N, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨hsub (by simpa [N] using h), h⟩, fun h => h.2⟩
        rw [h1, Finset.sum_comm]
        calc ∑ w ∈ S.biUnion N, ∑ v ∈ S, (if dir v w = true then 1 else 0)
            ≤ ∑ w ∈ S.biUnion N, ∑ v ∈ Finset.univ, (if dir v w = true then 1 else 0) :=
              Finset.sum_le_sum fun w _ => Finset.sum_le_sum_of_subset (Finset.subset_univ S)
          _ = ∑ w ∈ S.biUnion N, (m + 1) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_boole]
              simpa using hin w
          _ = (m + 1) * (S.biUnion N).card := by simp [mul_comm]
      nlinarith
    obtain ⟨σ, hσ_inj, hσ_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hhall
    have hσ_bij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
    let e : V ≃ V := Equiv.ofBijective σ hσ_bij
    have he_dir : ∀ v : V, dir v (e v) = true := fun v => by
      have := hσ_mem v
      simpa [N, e] using this
    let F₀ : SimpleGraph V :=
      { Adj := fun u v => e u = v ∨ e v = u
        symm := ⟨fun _ _ h => Or.symm h⟩
        loopless := ⟨fun v h => by
          rcases h with h1 | h2
          · have := he_dir v; rw [h1, hloop] at this; exact Bool.noConfusion this
          · have := he_dir v; rw [h2, hloop] at this; exact Bool.noConfusion this⟩ }
    have hF₀_deg : ∀ v : V, F₀.degree v = 2 := by
      intro v
      have hne_symm : e v ≠ e.symm v := by
        intro heq
        have h1 : e (e v) = v := by rw [heq, e.apply_symm_apply]
        have hd1 := he_dir v
        have hd2 := he_dir (e v)
        rw [h1] at hd2
        have := hskew v (e v) hd1
        rw [hd2] at this
        exact Bool.noConfusion this
      have hset : F₀.neighborFinset v = {e v, e.symm v} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, F₀, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · exact Or.inl h.symm
          · right; exact (e.symm_apply_eq.mpr h.symm).symm
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (e.apply_symm_apply v)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_pair hne_symm]
    let dir' : V → V → Bool := fun u v => dir u v && decide (v ≠ e u)
    have hdir'_loop : ∀ v, dir' v v = false := fun v => by simp [dir', hloop v]
    have hdir'_skew : ∀ u v, dir' u v = true → dir' v u = false := by
      intro u v huv
      simp only [dir', Bool.and_eq_true, decide_eq_true_eq] at huv
      simp only [dir', Bool.and_eq_false_iff, hskew u v huv.1, true_or]
    have hdir'_out : ∀ v, (Finset.univ.filter (fun w => dir' v w = true)).card = m := by
      intro v
      have hset : Finset.univ.filter (fun w => dir' v w = true) =
          (Finset.univ.filter (fun w => dir v w = true)).erase (e v) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dir', Bool.and_eq_true,
          decide_eq_true_eq, Finset.mem_erase]
        tauto
      rw [hset, Finset.card_erase_of_mem (by simp [he_dir v]), hout v]
      omega
    have hdir'_in : ∀ v, (Finset.univ.filter (fun w => dir' w v = true)).card = m := by
      intro v
      have hset : Finset.univ.filter (fun w => dir' w v = true) =
          (Finset.univ.filter (fun w => dir w v = true)).erase (e.symm v) := by
        ext w
        have hne_iff : v ≠ e w ↔ w ≠ e.symm v := by
          constructor <;> intro h h1 <;> apply h
          · rw [h1, e.apply_symm_apply]
          · rw [h1, e.symm_apply_apply]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dir', Bool.and_eq_true,
          decide_eq_true_eq, Finset.mem_erase, hne_iff]
        tauto
      rw [hset, Finset.card_erase_of_mem (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using he_dir (e.symm v)), hin v]
      omega
    obtain ⟨F', hF'_deg, hF'_dir, hF'_disj, hF'_cov⟩ :=
      ih dir' hdir'_loop hdir'_skew hdir'_out hdir'_in
    let F : Fin (m + 1) → SimpleGraph V := Fin.cons F₀ F'
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro i v
      refine Fin.cases (motive := fun i => (F i).degree v = 2)
        (by rw [← hF₀_deg v]; congr! 1) (fun j => hF'_deg j v) i
    · intro i u v huv
      refine Fin.cases (motive := fun i => (F i).Adj u v → dir u v = true ∨ dir v u = true)
        (fun huv0 => ?_) (fun j huvj => ?_) i huv
      · rcases huv0 with rfl | rfl
        · left; exact he_dir u
        · right; exact he_dir v
      · rcases hF'_dir j u v huvj with h1 | h2
        · left; exact (Bool.and_eq_true_iff.mp h1).1
        · right; exact (Bool.and_eq_true_iff.mp h2).1
    · intro i j hij
      refine Fin.cases (motive := fun i => ∀ j, i ≠ j → Disjoint (F i).edgeSet (F j).edgeSet)
        ?_ (fun i' => ?_) i j hij <;> intro j hij'
      · refine Fin.cases (motive := fun j => 0 ≠ j → Disjoint F₀.edgeSet (F j).edgeSet)
          (fun h => absurd rfl h) (fun j' _ => ?_) j hij'
        rw [Set.disjoint_left]
        intro ed hed0 hedj
        induction ed using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeSet] at hed0 hedj
          rcases hF'_dir j' u v hedj with h1 | h2
          · simp only [dir', Bool.and_eq_true, decide_eq_true_eq] at h1
            rcases hed0 with rfl | rfl
            · exact h1.2 rfl
            · have := hskew v (e v) (he_dir v)
              rw [h1.1] at this
              exact Bool.noConfusion this
          · simp only [dir', Bool.and_eq_true, decide_eq_true_eq] at h2
            rcases hed0 with rfl | rfl
            · have := hskew u (e u) (he_dir u)
              rw [h2.1] at this
              exact Bool.noConfusion this
            · exact h2.2 rfl
      · refine Fin.cases (motive := fun j => i'.succ ≠ j → Disjoint (F' i').edgeSet (F j).edgeSet)
          (fun _ => ?_) (fun j' hne => ?_) j hij'
        · rw [Set.disjoint_right]
          intro ed hed0 hedi
          induction ed using Sym2.ind with
          | _ u v =>
            simp only [SimpleGraph.mem_edgeSet] at hed0 hedi
            rcases hF'_dir i' u v hedi with h1 | h2
            · simp only [dir', Bool.and_eq_true, decide_eq_true_eq] at h1
              rcases hed0 with rfl | rfl
              · exact h1.2 rfl
              · have := hskew v (e v) (he_dir v)
                rw [h1.1] at this
                exact Bool.noConfusion this
            · simp only [dir', Bool.and_eq_true, decide_eq_true_eq] at h2
              rcases hed0 with rfl | rfl
              · have := hskew u (e u) (he_dir u)
                rw [h2.1] at this
                exact Bool.noConfusion this
              · exact h2.2 rfl
        · exact hF'_disj i' j' (fun h => hne (by rw [h]))
    · intro u v
      constructor
      · rintro (h | h)
        · by_cases he : v = e u
          · exact ⟨0, Or.inl he.symm⟩
          · obtain ⟨j, hj⟩ := (hF'_cov u v).mp (Or.inl (by simp [dir', h, he]))
            exact ⟨j.succ, hj⟩
        · by_cases he : u = e v
          · exact ⟨0, Or.inr he.symm⟩
          · obtain ⟨j, hj⟩ := (hF'_cov u v).mp (Or.inr (by simp [dir', h, he]))
            exact ⟨j.succ, hj⟩
      · rintro ⟨i, hi⟩
        refine Fin.cases (fun hi0 => ?_) (fun j hij => ?_) i hi
        · rcases hi0 with rfl | rfl
          · left; exact he_dir u
          · right; exact he_dir v
        · rcases hF'_dir j u v hij with h1 | h2
          · left; exact (Bool.and_eq_true_iff.mp h1).1
          · right; exact (Bool.and_eq_true_iff.mp h2).1

/-! ### 3. Petersen's 2-Factor Theorem -/

/-- **Petersen's 2-factor theorem**: every finite `2k`-regular `SimpleGraph V` decomposes into
`k` edge-disjoint `2`-factors (`F : Fin k → SimpleGraph V` with `(F i).degree v = 2`,
pairwise disjoint edge sets, and `G = ⨆ i, F i`). -/
theorem petersen_two_factor_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hreg : ∀ v, G.degree v = 2 * k) :
    ∃ F : Fin k → SimpleGraph V,
      (∀ i v, (F i).degree v = 2) ∧
      (∀ i, F i ≤ G) ∧
      (∀ i j, i ≠ j → Disjoint (F i).edgeSet (F j).edgeSet) ∧
      G = ⨆ i, F i := by
  have heven : ∀ v, Even (G.degree v) := fun v => ⟨k, by rw [hreg v]; ring⟩
  obtain ⟨dir, hdir_adj, hdir_skew, hdir_cov, hdir_out⟩ := exists_eulerian_orientation G heven
  have hloop : ∀ v, dir v v = false := fun v => by
    rw [Bool.eq_false_iff]
    intro h
    exact G.loopless.irrefl v (hdir_adj v v h)
  have hout : ∀ v, (Finset.univ.filter (fun w => dir v w = true)).card = k := fun v => by
    rw [hdir_out v, hreg v, Nat.mul_div_right k (by norm_num)]
  have hin : ∀ v, (Finset.univ.filter (fun w => dir w v = true)).card = k := by
    intro v
    have hpart : Finset.univ.filter (fun w => dir v w = true) ∪
        Finset.univ.filter (fun w => dir w v = true) = G.neighborFinset v := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.elim (hdir_adj v w) (fun h' => (hdir_adj w v h').symm),
        fun h => hdir_cov v w h⟩
    have hdisj : Disjoint (Finset.univ.filter (fun w => dir v w = true))
        (Finset.univ.filter (fun w => dir w v = true)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      have := hdir_skew v w hw1
      rw [hw2] at this
      exact Bool.noConfusion this
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hpart, SimpleGraph.card_neighborFinset_eq_degree, hreg v, hout v] at hcard
    omega
  obtain ⟨F, hF_deg, hF_dir, hF_disj, hF_cov⟩ :=
    two_factor_decomp_of_orientation k dir hloop hdir_skew hout hin
  refine ⟨F, hF_deg, ?_, hF_disj, ?_⟩
  · intro i u v huv
    rcases hF_dir i u v huv with h1 | h2
    · exact hdir_adj u v h1
    · exact (hdir_adj v u h2).symm
  · ext u v
    simp only [SimpleGraph.iSup_adj]
    constructor
    · intro huv
      exact (hF_cov u v).mp (hdir_cov u v huv)
    · rintro ⟨i, hi⟩
      rcases hF_dir i u v hi with h1 | h2
      · exact hdir_adj u v h1
      · exact (hdir_adj v u h2).symm

end TwoFactorTheorem

end
