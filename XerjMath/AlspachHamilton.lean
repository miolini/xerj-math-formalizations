module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

@[expose] public section

/-!
# Walecki's theorem

The complete graph on `2 * (k + 1) + 1` vertices decomposes into `k + 1` edge-disjoint
Hamiltonian cycles. The vertex set is `Option (ZMod (2 * (k + 1)))`: an apex `none` together
with the cyclic group `ℤ/(2m)` (`m = k + 1`). The `i`-th cycle is the apex followed by the
zig-zag path `i, i + 1, i - 1, i + 2, i - 2, ..., i + m`.
-/

namespace AlspachHamilton

open SimpleGraph

/-- Vertex set of the decomposed complete graph: an apex plus `ℤ/(2 (k + 1))`. -/
abbrev V (k : ℕ) : Type := Option (ZMod (2 * (k + 1)))

/-- The zig-zag sequence `i, i + 1, i - 1, i + 2, i - 2, ...`. -/
def zig (k i t : ℕ) : ZMod (2 * (k + 1)) :=
  if Even t then (i : ZMod (2 * (k + 1))) - ((t / 2 : ℕ) : ZMod (2 * (k + 1)))
  else (i : ZMod (2 * (k + 1))) + (((t + 1) / 2 : ℕ) : ZMod (2 * (k + 1)))

private lemma cast_inj (k : ℕ) {a b : ℕ} (ha : a < 2 * (k + 1)) (hb : b < 2 * (k + 1))
    (h : (a : ZMod (2 * (k + 1))) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

private lemma zig_even (k i s : ℕ) :
    zig k i (2 * s) = (i : ZMod (2 * (k + 1))) - (s : ZMod (2 * (k + 1))) := by
  have h : (2 * s) / 2 = s := by omega
  simp [zig, h]

private lemma zig_odd (k i s : ℕ) :
    zig k i (2 * s + 1) = (i : ZMod (2 * (k + 1))) + ((s + 1 : ℕ) : ZMod (2 * (k + 1))) := by
  have h : (2 * s + 1 + 1) / 2 = s + 1 := by omega
  have hn : ¬ Even (2 * s + 1) := by simp
  simp [zig, hn, h]

private lemma zig_sum (k i t : ℕ) :
    zig k i t + zig k i (t + 1) = 2 * (i : ZMod (2 * (k + 1))) + 1 ∨
      zig k i t + zig k i (t + 1) = 2 * (i : ZMod (2 * (k + 1))) := by
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · left
    rw [zig_even, zig_odd]
    push_cast
    ring
  · right
    have : 2 * s + 1 + 1 = 2 * (s + 1) := by ring
    rw [zig_odd, this, zig_even]
    push_cast
    ring

private lemma zig_inj (k i : ℕ) {t t' : ℕ} (ht : t < 2 * k + 2) (ht' : t' < 2 * k + 2)
    (h : zig k i t = zig k i t') : t = t' := by
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' t' with ⟨s', rfl | rfl⟩
  · rw [zig_even, zig_even] at h
    have h' : (s : ZMod (2 * (k + 1))) = s' := by linear_combination -h
    have := cast_inj k (by omega) (by omega) h'
    omega
  · rw [zig_even, zig_odd] at h
    have h' : ((s + (s' + 1) : ℕ) : ZMod (2 * (k + 1))) = 0 := by
      push_cast at h ⊢; linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by omega) h'
    omega
  · rw [zig_odd, zig_even] at h
    have h' : ((s' + (s + 1) : ℕ) : ZMod (2 * (k + 1))) = 0 := by
      push_cast at h ⊢; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by omega) h'
    omega
  · rw [zig_odd, zig_odd] at h
    have h' : ((s + 1 : ℕ) : ZMod (2 * (k + 1))) = ((s' + 1 : ℕ) : ZMod (2 * (k + 1))) := by
      linear_combination h
    have := cast_inj k (by omega) (by omega) h'
    omega

/-- Vertex at position `a` of the `i`-th Hamiltonian cycle (position `0` is the apex). -/
def phi (k i : ℕ) (a : Fin (2 * k + 3)) : V k :=
  if a.val = 0 then none else some (zig k i (a.val - 1))

private lemma phi_inj (k i : ℕ) : Function.Injective (phi k i) := by
  intro a b h
  unfold phi at h
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · exact Fin.ext (by omega)
  · simp [ha, hb] at h
  · simp [ha, hb] at h
  · simp only [ha, hb, ite_false, Option.some.injEq] at h
    have := zig_inj k i (by have := a.isLt; omega) (by have := b.isLt; omega) h
    exact Fin.ext (by omega)

/-- The graph homomorphism `cycleGraph → ⊤` sending positions to vertices. -/
def psi (k i : ℕ) : cycleGraph (2 * k + 3) →g (⊤ : SimpleGraph (V k)) where
  toFun := phi k i
  map_rel' := fun {a b} h => by
    rw [top_adj]
    intro e
    exact h.ne (phi_inj k i e)

private lemma psi_bijective (k i : ℕ) : Function.Bijective (psi k i) := by
  have hc : Fintype.card (Fin (2 * k + 3)) = Fintype.card (V k) := by
    simp [V, Fintype.card_option, ZMod.card]
    omega
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨phi_inj k i, hc⟩

/-- The `i`-th Hamiltonian cycle of Walecki's decomposition. -/
def walk (k i : ℕ) : (⊤ : SimpleGraph (V k)).Walk (psi k i 0) (psi k i 0) :=
  (cycleGraph.cycle (2 * k)).map (psi k i)

private lemma isHamiltonianCycle_walk (k i : ℕ) : (walk k i).IsHamiltonianCycle := by
  have h : (cycleGraph.cycle (2 * k)).IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    exact ⟨cycleGraph.isCycle_cycle, by simp⟩
  exact h.map (psi_bijective k i)

private lemma length_walk (k i : ℕ) : (walk k i).length = 2 * k + 3 := by
  simp [walk]

/-- Classification of the edges of the `i`-th cycle (`i ≤ k`). -/
private lemma edge_class (k i v : ℕ) (hv : v < 2 * k + 3) :
    (∃ x : ZMod (2 * (k + 1)),
      s(phi k i ⟨(v + 1) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩, phi k i ⟨v, hv⟩) =
        s(none, some x) ∧ (x = (i : ZMod (2 * (k + 1))) ∨
          x = (i : ZMod (2 * (k + 1))) + ((k + 1 : ℕ) : ZMod (2 * (k + 1))))) ∨
    (∃ x y : ZMod (2 * (k + 1)),
      s(phi k i ⟨(v + 1) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩, phi k i ⟨v, hv⟩) =
        s(some x, some y) ∧ (x + y = 2 * (i : ZMod (2 * (k + 1))) + 1 ∨
          x + y = 2 * (i : ZMod (2 * (k + 1))))) := by
  by_cases h0 : v = 0
  · subst h0
    left
    refine ⟨(i : ZMod (2 * (k + 1))), ?_, Or.inl rfl⟩
    have h1 : (0 + 1) % (2 * k + 3) = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [phi, h1]
    simp [zig, Sym2.eq_swap]
  · by_cases hl : v = 2 * k + 2
    · subst hl
      left
      refine ⟨zig k i (2 * k + 1), ?_, Or.inr ?_⟩
      · have h1 : (2 * k + 2 + 1) % (2 * k + 3) = 0 := by
          rw [show 2 * k + 2 + 1 = 2 * k + 3 by ring]; exact Nat.mod_self _
        simp [phi, h1]
      · exact zig_odd k i k
    · right
      have h1 : (v + 1) % (2 * k + 3) = v + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨zig k i v, zig k i (v - 1), ?_, ?_⟩
      · simp only [phi, h1]
        have e1 : v + 1 ≠ 0 := by omega
        simp only [e1, h0, ite_false]
        simp only [Nat.add_sub_cancel]
      · have hv1 : v - 1 + 1 = v := by omega
        have := zig_sum k i (v - 1)
        rw [hv1] at this
        rcases this with h | h
        · left; exact (add_comm _ _).trans h
        · right; exact (add_comm _ _).trans h

/-- Every edge of the `i`-th cycle is one of the classified edges. -/
private lemma edge_of_mem_walk (k i : ℕ) {e : Sym2 (V k)} (he : e ∈ (walk k i).edges) :
    ∃ (v : ℕ) (hv : v < 2 * k + 3),
      e = s(phi k i ⟨(v + 1) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩, phi k i ⟨v, hv⟩) := by
  unfold walk at he
  rw [Walk.edges_map, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  induction e' using Sym2.ind with
  | _ u w =>
    rw [Walk.mk_mem_edges_iff_exists] at he'
    obtain ⟨j, hj, hjeq⟩ := he'
    rw [cycleGraph.length_cycle] at hj
    have h1 := cycleGraph.getVert_cycle (n := 2 * k) (m := j) (by omega)
    have h2 := cycleGraph.getVert_cycle (n := 2 * k) (m := j + 1) (by omega)
    rw [← hjeq]
    refine ⟨(2 * k + 3 - (j + 1)) % (2 * k + 3), Nat.mod_lt _ (by omega), ?_⟩
    have hm : ∀ a b, Sym2.map (psi k i) s(a, b) = s(psi k i a, psi k i b) := fun _ _ => rfl
    rw [hm]
    have hg : (⟨(((2 * k + 3 - (j + 1)) % (2 * k + 3)) + 1) % (2 * k + 3),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 3)) =
        (cycleGraph.cycle (2 * k)).getVert j := by
      rw [h1]
      apply Fin.ext
      show ((2 * k + 3 - (j + 1)) % (2 * k + 3) + 1) % (2 * k + 3) = (2 * k + 3 - j) % (2 * k + 3)
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · have e1 : (2 * k + 3 - (0 + 1)) % (2 * k + 3) = 2 * k + 2 := Nat.mod_eq_of_lt (by omega)
        rw [e1]
        have e2 : 2 * k + 2 + 1 = 2 * k + 3 := by ring
        rw [e2]; simp
      · have e1 : (2 * k + 3 - (j + 1)) % (2 * k + 3) = 2 * k + 3 - (j + 1) :=
          Nat.mod_eq_of_lt (by omega)
        have e2 : (2 * k + 3 - j) % (2 * k + 3) = 2 * k + 3 - j := Nat.mod_eq_of_lt (by omega)
        rw [e1, e2, show 2 * k + 3 - (j + 1) + 1 = 2 * k + 3 - j by omega]
        exact Nat.mod_eq_of_lt (by omega)
    have hg2 : (⟨(2 * k + 3 - (j + 1)) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 3)) =
        (cycleGraph.cycle (2 * k)).getVert (j + 1) := by
      rw [h2]
    rw [hg, hg2]
    rfl

private lemma disjoint_walks (k : ℕ) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hij : i ≠ j)
    {e : Sym2 (V k)} (hei : e ∈ (walk k i).edges) (hej : e ∈ (walk k j).edges) : False := by
  obtain ⟨v, hv, rfl⟩ := edge_of_mem_walk k i hei
  obtain ⟨v', hv', hev⟩ := edge_of_mem_walk k j hej
  rcases edge_class k i v hv with ⟨x, hx, hx'⟩ | ⟨x, y, hx, hx'⟩ <;>
    rcases edge_class k j v' hv' with ⟨x2, hx2, hx2'⟩ | ⟨x2, y2, hx2, hx2'⟩
  · rw [hx, hx2] at hev
    have : x = x2 := by simpa using hev
    subst this
    rcases hx' with h | h <;> rcases hx2' with h2 | h2
    · have := cast_inj k (by omega) (by omega) (h.symm.trans h2); omega
    · have h3 : (i : ZMod (2 * (k + 1))) = ((j + (k + 1) : ℕ) : ZMod (2 * (k + 1))) := by
        push_cast at h h2 ⊢; exact h.symm.trans h2
      have := cast_inj k (by omega) (by omega) h3; omega
    · have h3 : ((i + (k + 1) : ℕ) : ZMod (2 * (k + 1))) = (j : ZMod (2 * (k + 1))) := by
        push_cast at h h2 ⊢; exact h.symm.trans h2
      have := cast_inj k (by omega) (by omega) h3; omega
    · have h3 : ((i + (k + 1) : ℕ) : ZMod (2 * (k + 1))) =
          ((j + (k + 1) : ℕ) : ZMod (2 * (k + 1))) := by
        push_cast at h h2 ⊢; exact h.symm.trans h2
      have := cast_inj k (by omega) (by omega) h3; omega
  · rw [hx, hx2] at hev
    simp at hev
  · rw [hx, hx2] at hev
    simp at hev
  · rw [hx, hx2] at hev
    rw [Sym2.eq_iff] at hev
    have hs : x + y = x2 + y2 := by
      rcases hev with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Option.some.injEq] at h1 h2; rw [h1, h2]
      · simp only [Option.some.injEq] at h1 h2; rw [h1, h2]; exact add_comm _ _
    rcases hx' with h | h <;> rcases hx2' with h2 | h2
    · have h3 : ((2 * i + 1 : ℕ) : ZMod (2 * (k + 1))) = ((2 * j + 1 : ℕ) : ZMod (2 * (k + 1))) := by
        push_cast; rw [← h, ← h2, hs]
      have := cast_inj k (by omega) (by omega) h3; omega
    · have h3 : ((2 * i + 1 : ℕ) : ZMod (2 * (k + 1))) = ((2 * j : ℕ) : ZMod (2 * (k + 1))) := by
        push_cast; rw [← h, ← h2, hs]
      have := cast_inj k (by omega) (by omega) h3; omega
    · have h3 : ((2 * i : ℕ) : ZMod (2 * (k + 1))) = ((2 * j + 1 : ℕ) : ZMod (2 * (k + 1))) := by
        push_cast; rw [← h, ← h2, hs]
      have := cast_inj k (by omega) (by omega) h3; omega
    · have h3 : ((2 * i : ℕ) : ZMod (2 * (k + 1))) = ((2 * j : ℕ) : ZMod (2 * (k + 1))) := by
        push_cast; rw [← h, ← h2, hs]
      have := cast_inj k (by omega) (by omega) h3; omega

/-- **Walecki's theorem.** The complete graph on `2 * (k + 1) + 1` vertices (an apex together
with `ℤ/(2 (k + 1))`) decomposes into `k + 1` edge-disjoint Hamiltonian cycles. -/
theorem walecki (k : ℕ) :
    ∃ (s : Fin (k + 1) → V k) (w : ∀ i, (⊤ : SimpleGraph (V k)).Walk (s i) (s i)),
      (∀ i, (w i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e, e ∈ (w i).edges → e ∉ (w j).edges) ∧
      (∀ e ∈ (⊤ : SimpleGraph (V k)).edgeSet, ∃ i, e ∈ (w i).edges) := by
  refine ⟨fun i => psi k i.val 0, fun i => walk k i.val, fun i => isHamiltonianCycle_walk k i.val,
    ?_, ?_⟩
  · intro i j hij e hei hej
    exact disjoint_walks k (by omega) (by omega) (fun h => hij (Fin.ext h)) hei hej
  · intro e he
    classical
    let E : Fin (k + 1) → Finset (Sym2 (V k)) := fun i => (walk k i.val).edges.toFinset
    have hcard : ∀ i, (E i).card = 2 * k + 3 := by
      intro i
      have hnd := (isHamiltonianCycle_walk k i.val).isCycle.isTrail.edges_nodup
      simp only [E]
      rw [List.toFinset_card_of_nodup hnd, Walk.length_edges, length_walk]
    have hsub : ∀ i, E i ⊆ (⊤ : SimpleGraph (V k)).edgeFinset := by
      intro i x hx
      rw [mem_edgeFinset]
      exact Walk.edges_subset_edgeSet _ (List.mem_toFinset.mp hx)
    have hdisj : (↑(Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint E := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      exact disjoint_walks k (by omega) (by omega) (fun h => hij (Fin.ext h))
        (List.mem_toFinset.mp hxi) (List.mem_toFinset.mp hxj)
    have hU : (Finset.univ.biUnion E).card = (k + 1) * (2 * k + 3) := by
      rw [Finset.card_biUnion hdisj]
      simp [hcard]
    have hT : (⊤ : SimpleGraph (V k)).edgeFinset.card = (k + 1) * (2 * k + 3) := by
      rw [card_edgeFinset_top_eq_card_choose_two]
      have hV : Fintype.card (V k) = 2 * k + 3 := by
        simp [V, Fintype.card_option, ZMod.card]; omega
      rw [hV, Nat.choose_two_right]
      have : (2 * k + 3) * (2 * k + 3 - 1) = 2 * ((k + 1) * (2 * k + 3)) := by
        rw [show 2 * k + 3 - 1 = 2 * (k + 1) by omega]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    have hsubU : Finset.univ.biUnion E ⊆ (⊤ : SimpleGraph (V k)).edgeFinset := by
      intro x hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      exact hsub i hi
    have heq := Finset.eq_of_subset_of_card_le hsubU (by rw [hU, hT])
    have he' : e ∈ (⊤ : SimpleGraph (V k)).edgeFinset := by rwa [mem_edgeFinset]
    rw [← heq] at he'
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he'
    exact ⟨i, List.mem_toFinset.mp hi⟩

end AlspachHamilton
