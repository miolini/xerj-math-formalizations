module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic

/-!
# Ore's Theorem

Formalizes Ore's theorem (1960): if `G` is a finite simple graph on `n ≥ 3` vertices
such that `deg(u) + deg(v) ≥ n` for every pair of distinct non-adjacent vertices `u, v`,
then `G` is Hamiltonian (contains a Hamiltonian cycle).
-/

public section

namespace OreTheorem

open Finset SimpleGraph

section
open Classical

private lemma cycleGraph_adj_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ a - b = 1 ∨ b - a = 1 := by
  have h1 : (1 : Fin n).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [SimpleGraph.cycleGraph_adj', Fin.ext_iff, Fin.ext_iff, h1]

/-- From a Hamiltonian cycle `H.IsHamiltonian` on `V` (`3 ≤ |V|`), extract a bijective
vertex ordering `v : Fin (Fintype.card V) ≃ V` with `H.Adj (v i) (v (i + 1))` for all `i`. -/
private lemma cycle_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hn : 3 ≤ Fintype.card V) (hH : H.IsHamiltonian) :
    ∃ v : Fin (Fintype.card V) ≃ V,
      have : NeZero (Fintype.card V) := ⟨by omega⟩
      ∀ i : Fin (Fintype.card V), H.Adj (v i) (v (i + 1)) := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  have hcont : cycleGraph (Fintype.card V) ⊑ H :=
    (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hn).mp hH
  obtain ⟨f, hf⟩ := hcont
  let e : Fin (Fintype.card V) ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩)
  refine ⟨e, fun i => f.map_rel ?_⟩
  rw [cycleGraph_adj_iff hn]
  right
  exact add_sub_cancel_left i 1

/-- Adding a single edge `s(u, v)` to `H` yields a graph `H' = H ⊔ fromRel ...`. -/
private def addEdge {V : Type*} (H : SimpleGraph V) (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj a b := H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  symm := ⟨by
    rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    rintro a (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact H.ne_of_adj h rfl
    · exact huv rfl
    · exact huv.symm rfl⟩

/-- **Ore's theorem (cyclic permutation form)**: if `G` is a finite simple graph on `n ≥ 3`
vertices such that `G.degree u + G.degree v ≥ n` for all distinct non-adjacent `u, v`,
then there exists a bijection `v : Fin n ≃ V` with `G.Adj (v i) (v (i + 1))` for all `i`. -/
public theorem ore_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hOre : ∀ u v : V, u ≠ v → ¬ G.Adj u v → G.degree u + G.degree v ≥ Fintype.card V) :
    ∃ v : Fin (Fintype.card V) ≃ V,
      have : NeZero (Fintype.card V) := ⟨by omega⟩
      ∀ i : Fin (Fintype.card V), G.Adj (v i) (v (i + 1)) := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  by_contra hnot
  have hnotH : ¬ G.IsHamiltonian := fun hG => hnot (cycle_of_isHamiltonian hn hG)
  -- Consider the nonempty finset of non-Hamiltonian supergraphs of `G`.
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter (fun H => G ≤ H ∧ ¬ H.IsHamiltonian)
  have hG_mem : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ G, le_rfl, hnotH⟩
  have hS_ne : S.Nonempty := ⟨G, hG_mem⟩
  obtain ⟨H, hH_mem, hH_max⟩ := Finset.exists_max_image S (fun H => H.edgeFinset.card) hS_ne
  have hGH : G ≤ H := (Finset.mem_filter.mp hH_mem).2.1
  have hH_not : ¬ H.IsHamiltonian := (Finset.mem_filter.mp hH_mem).2.2
  -- `H ≠ ⊤` because `⊤` is Hamiltonian.
  have hH_ne_top : H ≠ ⊤ := fun h => hH_not (h ▸ SimpleGraph.isHamiltonian_top hn)
  obtain ⟨u, v, huv_ne, huv_not⟩ : ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v := by
    by_contra h
    push Not at h
    apply hH_ne_top
    ext a b
    simp only [SimpleGraph.top_adj]
    exact ⟨fun hab => H.ne_of_adj hab, fun hab => h a b hab⟩
  let H' := addEdge H u v huv_ne
  have hH_lt : H < H' := by
    refine lt_of_le_of_ne (fun a b hab => Or.inl hab) ?_
    intro heq
    have : H'.Adj u v := Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [← heq] at this
    exact huv_not this
  have hH'_card : H.edgeFinset.card < H'.edgeFinset.card := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset (fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with | _ a b => exact Or.inl he)]
    refine ⟨s(u, v), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [SimpleGraph.mem_edgeFinset]; exact huv_not
  have hH'_ham : H'.IsHamiltonian := by
    by_contra hnot'
    have hH'_mem : H' ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ H', le_trans hGH (le_of_lt hH_lt), hnot'⟩
    have hle := hH_max H' hH'_mem
    omega
  obtain ⟨w, hw⟩ := cycle_of_isHamiltonian hn hH'_ham
  -- Find the index `k` where `w k` and `w (k + 1)` use the added edge `s(u, v)`.
  have hex_edge : ∃ k : Fin (Fintype.card V),
      (w k = u ∧ w (k + 1) = v) ∨ (w k = v ∧ w (k + 1) = u) := by
    by_contra hno
    push Not at hno
    apply hH_not
    rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hn]
    refine ⟨⟨w.toEmbedding, fun {i j} hij => ?_⟩, w.injective⟩
    rw [cycleGraph_adj_iff hn] at hij
    have hstep : ∀ a : Fin (Fintype.card V), H.Adj (w a) (w (a + 1)) := fun a => by
      rcases hw a with h | h | h
      · exact h
      · exact absurd h.2 ((hno a).1 h.1)
      · exact absurd h.2 ((hno a).2 h.1)
    rcases hij with h | h
    · have : i = j + 1 := by rw [sub_eq_iff_eq_add.mp h, add_comm]
      subst this; exact (hstep j).symm
    · have : j = i + 1 := by rw [sub_eq_iff_eq_add.mp h, add_comm]
      subst this; exact hstep i
  -- Rotate `w` (and reverse if `w k = v`) to get `p : Fin n ≃ V` with `p 0 = u`, `p (n-1) = v`,
  -- and `H.Adj (p i) (p (i + 1))` for all `i < n - 1`.
  let n := Fintype.card V
  have hn_pos : 0 < n := by omega
  obtain ⟨k, hk⟩ := hex_edge
  have hex_path : ∃ p : Fin n ≃ V, p ⟨0, hn_pos⟩ = u ∧ p ⟨n - 1, by omega⟩ = v ∧
      ∀ i : ℕ, (hi : i + 1 < n) → H.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
    rcases hk with ⟨hku, hkv⟩ | ⟨hkv, hku⟩
    · -- `w k = u`, `w (k + 1) = v`: set `p j = w (k - j)` (so `p 0 = w k = u`, `p (n-1) = w (k+1) = v`)!
      let p : Fin n ≃ V := (Equiv.neg (Fin n)).trans ((Equiv.addLeft k).trans w)
      refine ⟨p, ?_, ?_, ?_⟩
      · simp [p, hku]
      · have hneg1 : (⟨n - 1, by omega⟩ : Fin n) = -1 := by
          apply Fin.ext
          rw [Fin.val_neg]
          split_ifs with h
          · exfalso; have hv := congrArg Fin.val h
            simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
          · simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        have h1 : k + -⟨n - 1, by omega⟩ = k + 1 := by
          rw [hneg1, neg_neg]
        dsimp [p]; simp only [Equiv.neg_apply]; rw [h1, hkv]
      · intro i hi
        have hnot_uv : ∀ a : Fin n, a ≠ k → H.Adj (w a) (w (a + 1)) := fun a ha => by
          rcases hw a with h | ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact h
          · exact absurd (w.injective (h1.trans hku.symm)) ha
          · exfalso
            have ha1 : a + 1 = k := w.injective (h2.trans hku.symm)
            have ha0 : a = k + 1 := w.injective (h1.trans hkv.symm)
            have h20 : (2 : Fin n) = 0 := by
              have : k + 2 = k + 0 := by
                have h2eq : (2 : Fin n) = 1 + 1 := by
                  ext; change 2 % n = (1 % n + 1 % n) % n
                  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)]
                rw [h2eq, ← add_assoc, ← ha0, ha1, add_zero]
              exact add_left_cancel this
            have h2val : (2 : Fin n).val = 0 := by rw [h20]; rfl
            change 2 % n = 0 at h2val
            rw [Nat.mod_eq_of_lt (by omega : 2 < n)] at h2val
            omega
        have ha_ne : k + -⟨i + 1, hi⟩ ≠ k := by
          intro h
          have : (⟨i + 1, hi⟩ : Fin n) = 0 :=
            neg_eq_zero.mp (add_left_cancel (h.trans (add_zero k).symm))
          have hval := congrArg Fin.val this
          simp only [Fin.val_zero] at hval
          omega
        have hadj := hnot_uv (k + -⟨i + 1, hi⟩) ha_ne
        have hsucc : (⟨i + 1, hi⟩ : Fin n) = ⟨i, by omega⟩ + 1 := by
          ext; simp only [Fin.val_add, Fin.val_one']
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : i + 1 < n)]
        have heq1 : k + -⟨i + 1, hi⟩ + 1 = k + -⟨i, by omega⟩ := by
          rw [hsucc, neg_add, add_assoc, neg_add_cancel_right]
        rw [heq1] at hadj
        exact hadj.symm
    · -- `w k = v`, `w (k + 1) = u`: set `p j = w (k + 1 + j)`!
      let p : Fin n ≃ V := (Equiv.addLeft (k + 1)).trans w
      refine ⟨p, ?_, ?_, ?_⟩
      · simp [p, hku]
      · have hneg1 : (⟨n - 1, by omega⟩ : Fin n) = -1 := by
          apply Fin.ext
          rw [Fin.val_neg]
          split_ifs with h
          · exfalso; have hv := congrArg Fin.val h
            simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
          · simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        have h1 : k + 1 + ⟨n - 1, by omega⟩ = k := by
          rw [hneg1, add_assoc, add_neg_cancel, add_zero]
        dsimp [p]; rw [h1, hkv]
      · intro i hi
        have hnot_vu : ∀ a : Fin n, a ≠ k → H.Adj (w a) (w (a + 1)) := fun a ha => by
          rcases hw a with h | ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact h
          · exfalso
            have ha1 : a + 1 = k := w.injective (h2.trans hkv.symm)
            have ha0 : a = k + 1 := w.injective (h1.trans hku.symm)
            have h20 : (2 : Fin n) = 0 := by
              have : k + 2 = k + 0 := by
                have h2eq : (2 : Fin n) = 1 + 1 := by
                  ext; change 2 % n = (1 % n + 1 % n) % n
                  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)]
                rw [h2eq, ← add_assoc, ← ha0, ha1, add_zero]
              exact add_left_cancel this
            have h2val : (2 : Fin n).val = 0 := by rw [h20]; rfl
            change 2 % n = 0 at h2val
            rw [Nat.mod_eq_of_lt (by omega : 2 < n)] at h2val
            omega
          · exact absurd (w.injective (h1.trans hkv.symm)) ha
        have ha_ne : k + 1 + ⟨i, by omega⟩ ≠ k := by
          intro h
          have h1 : (1 + ⟨i, by omega⟩ : Fin n) = 0 :=
            add_left_cancel (a := k) (by simpa [add_assoc] using h.trans (add_zero k).symm)
          have hval := congrArg Fin.val h1
          simp only [Fin.val_add, Fin.val_one', Fin.val_zero] at hval
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + i < n)] at hval
          omega
        have hadj := hnot_vu (k + 1 + ⟨i, by omega⟩) ha_ne
        have hsucc : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi⟩ := by
          ext; simp only [Fin.val_add, Fin.val_one']
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : i + 1 < n)]
        have heq1 : k + 1 + ⟨i, by omega⟩ + 1 = k + 1 + ⟨i + 1, hi⟩ := by
          rw [add_assoc (k + 1), hsucc]
        rw [heq1] at hadj
        exact hadj
  obtain ⟨p, hp0, hp_last, hp_adj⟩ := hex_path
  -- Now apply Ore's pigeonhole argument on `Icc 1 (n - 1)`!
  let A : Finset ℕ := (Finset.Icc 1 (n - 1)).filter (fun i => ∃ hi : i < n, H.Adj u (p ⟨i, hi⟩))
  let B : Finset ℕ := (Finset.Icc 1 (n - 1)).filter (fun i => ∃ hi : i - 1 < n, H.Adj (p ⟨i - 1, hi⟩) v)
  have hA_card : H.degree u ≤ A.card := by
    have hsub : H.neighborFinset u ⊆ A.image (fun i => if hi : i < n then p ⟨i, hi⟩ else u) := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨j, rfl⟩ := p.surjective x
      have hj0 : j.1 ≠ 0 := by
        intro h
        have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext h
        rw [hj_eq, hp0] at hx
        exact H.loopless.irrefl u hx
      have hj_last : j.1 ≠ n - 1 := by
        intro h
        have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext h
        rw [hj_eq, hp_last] at hx
        exact huv_not hx
      refine Finset.mem_image.mpr ⟨j.1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j.2, hx⟩⟩, ?_⟩
      simp [j.2]
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hB_card : H.degree v ≤ B.card := by
    have hsub : H.neighborFinset v ⊆ B.image (fun i => if hi : i - 1 < n then p ⟨i - 1, hi⟩ else v) := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨j, rfl⟩ := p.surjective x
      have hj_last : j.1 ≠ n - 1 := by
        intro h
        have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext h
        rw [hj_eq, hp_last] at hx
        exact H.loopless.irrefl v hx.symm
      refine Finset.mem_image.mpr ⟨j.1 + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨by omega, by simpa using hx.symm⟩⟩, ?_⟩
      simp
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hOre_H : n ≤ H.degree u + H.degree v := by
    have hG_not : ¬ G.Adj u v := fun h => huv_not (hGH h)
    have hdeg_u : G.degree u ≤ H.degree u := SimpleGraph.degree_le_of_le hGH
    have hdeg_v : G.degree v ≤ H.degree v := SimpleGraph.degree_le_of_le hGH
    linarith [hOre u v huv_ne hG_not]
  have hinter : (A ∩ B).Nonempty := by
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
    have hunion : (A ∪ B).card ≤ (Finset.Icc 1 (n - 1)).card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at hunion
    omega
  obtain ⟨i, hi_inter⟩ := hinter
  obtain ⟨hi_Icc, hi_lt, hai⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hi_inter).1
  obtain ⟨_, hi1_lt, hbi⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hi_inter).2
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_Icc).1
  have hi_le : i ≤ n - 1 := (Finset.mem_Icc.mp hi_Icc).2
  -- Reverse `[0, i - 1]` to get a Hamiltonian cycle in `H`.
  let revIdx : Fin n ≃ Fin n :=
    { toFun := fun k => if hk : k.1 < i then ⟨i - 1 - k.1, by omega⟩ else k
      invFun := fun k => if hk : k.1 < i then ⟨i - 1 - k.1, by omega⟩ else k
      left_inv := fun k => by
        dsimp only
        split_ifs with h1 h2
        · ext; simp only; omega
        · exfalso; dsimp only at h2; omega
        · rfl
      right_inv := fun k => by
        dsimp only
        split_ifs with h1 h2
        · ext; simp only; omega
        · exfalso; dsimp only at h2; omega
        · rfl }
  let q : Fin n ≃ V := revIdx.trans p
  apply hH_not
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hn]
  refine ⟨⟨q.toEmbedding, fun {a b} hab => ?_⟩, q.injective⟩
  have hstep : ∀ k : Fin n, H.Adj (q k) (q (k + 1)) := by
    intro k
    by_cases hk_lt : k.1 + 1 < i
    · -- Both `k` and `k + 1` are `< i`.
      have hk1 : k.1 < i := by omega
      have hk_add : (k + 1).1 = k.1 + 1 := by
        simp only [Fin.val_add, Fin.val_one']
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
      have hq1 : q k = p ⟨i - 1 - k.1, by omega⟩ := by simp [q, revIdx, hk1]
      have hq2 : q (k + 1) = p ⟨i - 1 - (k.1 + 1), by omega⟩ := by
        simp [q, revIdx, hk_add, hk_lt]
      rw [hq1, hq2]
      have hadj := hp_adj (i - 1 - (k.1 + 1)) (by omega)
      have heq : (⟨i - 1 - (k.1 + 1) + 1, by omega⟩ : Fin n) = ⟨i - 1 - k.1, by omega⟩ := by
        ext; simp; omega
      rw [heq] at hadj
      exact hadj.symm
    · by_cases hk_eq : k.1 + 1 = i
      · -- `k = i - 1`, `k + 1 = i`: `q k = p 0 = u`, `q (k + 1) = p i`.
        have hk1 : k.1 < i := by omega
        have hk_add : (k + 1).1 = i := by
          simp only [Fin.val_add, Fin.val_one']
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega), hk_eq]
        have hq1 : q k = u := by
          simp [q, revIdx, hk1, show i - 1 - k.1 = 0 by omega]
          exact hp0
        have hq2 : q (k + 1) = p ⟨i, hi_lt⟩ := by
          have hk1_nlt : ¬ (k + 1).1 < i := by omega
          simp only [q, Equiv.trans_apply, revIdx, Equiv.coe_fn_mk, hk1_nlt, ↓reduceDIte]
          congr 1; ext; exact hk_add
        rw [hq1, hq2]
        exact hai
      · by_cases hk_last : k.1 = n - 1
        · -- `k = n - 1`, `k + 1 = 0`: `q k = p (n - 1) = v`, `q 0 = p (i - 1)`.
          have hk_nlt : ¬ k.1 < i := by omega
          have hk_add : (k + 1).1 = 0 := by
            simp only [Fin.val_add, Fin.val_one', hk_last]
            rw [show n - 1 + 1 % n = n by
              rw [Nat.mod_eq_of_lt (by omega : 1 < n)]; omega, Nat.mod_self]
          have hq1 : q k = v := by
            simp only [q, Equiv.trans_apply, revIdx, Equiv.coe_fn_mk, hk_nlt, ↓reduceDIte]
            convert hp_last using 2
            ext; exact hk_last
          have hq2 : q (k + 1) = p ⟨i - 1, hi1_lt⟩ := by
            have hk0_lt : (k + 1).1 < i := by omega
            simp only [q, Equiv.trans_apply, revIdx, Equiv.coe_fn_mk, hk0_lt, ↓reduceDIte]
            congr 1; ext; simp [hk_add]
          rw [hq1, hq2]
          exact hbi.symm
        · -- `i ≤ k < n - 1`: both `k` and `k + 1` are `≥ i`.
          have hk_nlt : ¬ k.1 < i := by omega
          have hk_add : (k + 1).1 = k.1 + 1 := by
            simp only [Fin.val_add, Fin.val_one']
            rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
          have hk1_nlt : ¬ (k + 1).1 < i := by omega
          have hq1 : q k = p ⟨k.1, k.2⟩ := by simp [q, revIdx, hk_nlt]
          have hq2 : q (k + 1) = p ⟨k.1 + 1, by omega⟩ := by
            simp only [q, Equiv.trans_apply, revIdx, Equiv.coe_fn_mk, hk1_nlt, ↓reduceDIte]
            congr 1; ext; exact hk_add
          rw [hq1, hq2]
          exact hp_adj k.1 (by omega)
  rw [cycleGraph_adj_iff hn] at hab
  rcases hab with h | h
  · have : a = b + 1 := by rw [sub_eq_iff_eq_add.mp h, add_comm]
    subst this; exact (hstep b).symm
  · have : b = a + 1 := by rw [sub_eq_iff_eq_add.mp h, add_comm]
    subst this; exact hstep a

/-- **Ore's theorem**: any finite simple graph `G` on `n ≥ 3` vertices such that
`deg(u) + deg(v) ≥ n` for all distinct non-adjacent `u, v` is Hamiltonian. -/
public theorem ore_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hOre : ∀ u v : V, u ≠ v → ¬ G.Adj u v → G.degree u + G.degree v ≥ Fintype.card V) :
    G.IsHamiltonian := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨v, hv⟩ := ore_cycle G hn hOre
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hn]
  refine ⟨⟨v.toEmbedding, fun {a b} hab => ?_⟩, v.injective⟩
  rw [cycleGraph_adj_iff hn] at hab
  rcases hab with h | h
  · have : a = b + 1 := by rw [sub_eq_iff_eq_add.mp h, add_comm]
    subst this; exact (hv b).symm
  · have : b = a + 1 := by rw [sub_eq_iff_eq_add.mp h, add_comm]
    subst this; exact hv a

end

end OreTheorem
