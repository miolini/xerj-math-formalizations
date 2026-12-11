/-
Dirac's theorem on chordal graphs (1961) and the perfect elimination ordering characterization:
1. Every minimal vertex separator of a chordal graph is a clique.
2. Every finite non-complete chordal graph has two distinct non-adjacent simplicial vertices.
3. Every finite nonempty chordal graph has a simplicial vertex, and a finite graph is chordal
   if and only if it admits a perfect elimination ordering.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

public section

namespace DiracChordal

/-- A simple graph `G` is **chordal** if every cycle of length at least `4` has a chord
(equivalently, `G` has no induced cycle of length `≥ 4`). -/
def IsChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (k : ℕ) (hk : 4 ≤ k) (c : Fin k → V),
    Function.Injective c →
    (∀ i : Fin k, G.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
    ∃ i j : Fin k, i ≠ j ∧
      j.1 ≠ (i.1 + 1) % k ∧ i.1 ≠ (j.1 + 1) % k ∧
      G.Adj (c i) (c j)

/-- A vertex `v` is **simplicial** in `G` if its open neighborhood is a clique. -/
def IsSimplicial {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ u w : V, G.Adj v u → G.Adj v w → u ≠ w → G.Adj u w

/-- `S : Finset V` is a **`u-v` vertex separator** in `G` if `u, v ∉ S` and every `u-v` walk
in `G` meets `S`. -/
def IsSeparator {V : Type*} (G : SimpleGraph V) (u v : V) (S : Finset V) : Prop :=
  u ∉ S ∧ v ∉ S ∧ ∀ w : G.Walk u v, ∃ x ∈ w.support, x ∈ S

/-- `S : Finset V` is a **minimal `u-v` vertex separator** in `G` if it is a `u-v` separator
and no proper subset `S' ⊂ S` is a `u-v` separator. -/
def IsMinimalSeparator {V : Type*} (G : SimpleGraph V) (u v : V) (S : Finset V) : Prop :=
  IsSeparator G u v S ∧ ∀ S' : Finset V, S' ⊂ S → ¬ IsSeparator G u v S'

/-- A bijection `σ : Fin (Fintype.card V) ≃ V` is a **perfect elimination ordering (PEO)** of `G`
if every vertex `σ i` is simplicial in the induced subgraph on `{σ j | i ≤ j}`. -/
def IsPEO {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ i j k : Fin (Fintype.card V),
    i < j → i < k → j ≠ k →
    G.Adj (σ i) (σ j) → G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k)

end DiracChordal

end

namespace DiracChordal

open Finset

section ChordalHelpers

private lemma isChordal_induce {V : Type*} {G : SimpleGraph V} (hG : IsChordal G) (s : Set V) :
    IsChordal (G.induce s) := by
  intro k hk c hinj hadj
  have hinj' : Function.Injective (fun i : Fin k => (c i).1) :=
    Subtype.val_injective.comp hinj
  exact hG k hk (fun i => (c i).1) hinj' hadj

/-- Extract a walk avoiding `S` from `u` to a neighbor of `x ∈ S`, given a `u-v` walk whose
only intersection with `S` is `x`. -/
private lemma walk_first_hit_in_comp {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {x : V} (hxS : x ∈ S) :
    ∀ {u v : V} (w : G.Walk u v), u ∉ S → x ∈ w.support →
      (∀ z ∈ w.support, z ∈ S → z = x) →
      ∃ (a : V) (p : G.Walk u a), G.Adj a x ∧ ∀ z ∈ p.support, z ∉ S
  | u, _, SimpleGraph.Walk.nil, huS, hx, _ => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact absurd (hx ▸ hxS) huS
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ hab w', huS, hx, honly => by
    by_cases hbx : b = x
    · subst hbx
      exact ⟨u, SimpleGraph.Walk.nil, hab, fun z hz => by simp at hz; exact hz ▸ huS⟩
    · have hbS : b ∉ S := fun hb =>
        hbx (honly b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w')) hb)
      have hx' : x ∈ w'.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | h
        · exact absurd hxS huS
        · exact h
      have honly' : ∀ z ∈ w'.support, z ∈ S → z = x := fun z hz =>
        honly z (List.mem_cons_of_mem _ hz)
      obtain ⟨a, p, hax, hp⟩ := walk_first_hit_in_comp hxS w' hbS hx' honly'
      refine ⟨a, SimpleGraph.Walk.cons hab p, hax, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact huS
      · exact hp z hz'

/-- A valid internal walk from `x` to `y` through `C`: a list of length `≥ 3` starting at `x`,
ending at `y`, with all internal vertices in `C` and consecutive vertices adjacent in `G`. -/
private def IsInternalList {V : Type*} (G : SimpleGraph V) (C : Set V) (x y : V)
    (l : List V) : Prop :=
  3 ≤ l.length ∧
  (∀ (h : 0 < l.length), l[0] = x) ∧
  (∀ (h : 0 < l.length), l[l.length - 1] = y) ∧
  (∀ (i : ℕ) (hi : i < l.length), 0 < i → i + 1 < l.length → l[i] ∈ C) ∧
  (∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj l[i] l[i + 1])

/-- From any internal walk list from `x` to `y` through `C` (with `x ≠ y`, `¬ G.Adj x y`),
extract a **shortest** (hence nodup and chordless) internal walk list. -/
private lemma exists_chordless_internal_list {V : Type*} {G : SimpleGraph V} {C : Set V}
    {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hl₀ : ∃ l : List V, IsInternalList G C x y l) :
    ∃ l : List V, IsInternalList G C x y l ∧ l.Nodup ∧
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i + 1 < j → ¬ G.Adj l[i] l[j] := by
  classical
  have hex_len : ∃ n : ℕ, ∃ l : List V, IsInternalList G C x y l ∧ l.length = n := by
    obtain ⟨l, hl⟩ := hl₀; exact ⟨l.length, l, hl, rfl⟩
  let m := Nat.find hex_len
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hex_len
  have hmin : ∀ l' : List V, IsInternalList G C x y l' → l.length ≤ l'.length := fun l' hl' => by
    rw [hlen]; exact Nat.find_min' hex_len ⟨l', hl', rfl⟩
  obtain ⟨hl3, hl0, hllast, hlC, hladj⟩ := hl
  have hchordless : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i + 1 < j → ¬ G.Adj l[i] l[j] := by
    intro i j hi hj hij hadj_ij
    -- Shortcut l to l' = l.take (i + 1) ++ l.drop j
    let l' : List V := l.take (i + 1) ++ l.drop j
    have hl'_len : l'.length = i + 1 + (l.length - j) := by
      simp [l', List.length_take, List.length_drop]; omega
    have hlt_len : l'.length < l.length := by omega
    have hl'_ge2 : 2 ≤ l'.length := by omega
    have hl'_ne2 : l'.length ≠ 2 := by
      intro h2
      have hi0 : i = 0 := by omega
      have hjlast : j = l.length - 1 := by omega
      have h1 : l[i] = x := by subst hi0; exact hl0 (by omega)
      have h2' : l[j] = y := by subst hjlast; exact hllast (by omega)
      rw [h1, h2'] at hadj_ij
      exact hnadj hadj_ij
    have hl'_valid : IsInternalList G C x y l' := by
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · intro _
        have : l'[0]'(by omega) = (l.take (i + 1))[0]'(by simp; omega) :=
          List.getElem_append_left (by simp; omega)
        rw [this, List.getElem_take]
        exact hl0 (by omega)
      · intro _
        have hlen_take : (l.take (i + 1)).length = i + 1 := by simp; omega
        have hidx : l'.length - 1 = i + 1 + (l.length - j - 1) := by omega
        have hge : (l.take (i + 1)).length ≤ l'.length - 1 := by omega
        rw [List.getElem_append_right hge, List.getElem_drop]
        have hsum : j + (l'.length - 1 - (l.take (i + 1)).length) = l.length - 1 := by omega
        simp only [hsum]
        exact hllast (by omega)
      · intro k hk hk0 hklast
        have hlen_take : (l.take (i + 1)).length = i + 1 := by simp; omega
        by_cases hkt : k < i + 1
        · rw [List.getElem_append_left (by omega), List.getElem_take]
          exact hlC k (by omega) hk0 (by omega)
        · rw [List.getElem_append_right (by omega), List.getElem_drop]
          exact hlC (j + (k - (l.take (i + 1)).length)) (by omega) (by omega) (by omega)
      · intro k hk
        have hlen_take : (l.take (i + 1)).length = i + 1 := by simp; omega
        by_cases hk1 : k + 1 < i + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
          exact hladj k (by omega)
        · by_cases hk2 : k = i
          · subst hk2
            rw [List.getElem_append_left (by omega), List.getElem_take]
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            have hsum : j + (k + 1 - (l.take (k + 1)).length) = j := by omega
            simp only [hsum]
            exact hadj_ij
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
            have hsum : j + (k + 1 - (l.take (i + 1)).length) =
                j + (k - (l.take (i + 1)).length) + 1 := by omega
            simp only [hsum]
            exact hladj (j + (k - (l.take (i + 1)).length)) (by omega)
    have := hmin l' hl'_valid
    omega
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    by_contra hne
    have hij_ne : i ≠ j := fun h => hne (Fin.ext h)
    wlog hij : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (Ne.symm hij_ne) (by omega)
    by_cases hsucc : i + 1 = j
    · subst hsucc
      exact (hladj i hj).ne heq
    · -- i + 1 < j and l[i] = l[j]: since l[i] is adjacent to l[i + 1], l[j] is adjacent to l[i + 1]?
      -- Better: if i + 2 = j, then l[i] = l[j] so l[i] ~ l[i+1] ~ l[j], shorten l.take i ++ l.drop j!
      let l' : List V := l.take i ++ l.drop j
      have hlen_take : (l.take i).length = i := by simp; omega
      have hl'_len : l'.length = i + (l.length - j) := by
        simp [l', List.length_take, List.length_drop]; omega
      have hnot_ends : ¬ (i = 0 ∧ j = l.length - 1) := by
        rintro ⟨rfl, rfl⟩
        exact hxy ((hl0 (by omega)).symm.trans (heq.trans (hllast (by omega))))
      have hl'_ge2 : 2 ≤ l'.length := by omega
      have hl'_ne2 : l'.length ≠ 2 := by
        intro h2
        -- Either i = 0, j = l.length - 2 (so l[0] = l[j] ~ l[l.length - 1] = y, contradicting hnadj)
        -- or i = 1, j = l.length - 1 (so x = l[0] ~ l[1] = l[j] = y, contradicting hnadj)
        by_cases hi0 : i = 0
        · have hj2 : j = l.length - 2 := by omega
          have h1 : l[0]'(by omega) = l[j] := hi0 ▸ heq
          have hadj1 := hladj j (by omega)
          have hlast_idx : j + 1 = l.length - 1 := by omega
          rw [← h1, hl0 (by omega)] at hadj1
          have hlast_eq : l[j + 1]'(by omega) = y := by
            simp only [hlast_idx]; exact hllast (by omega)
          rw [hlast_eq] at hadj1
          exact hnadj hadj1
        · have hi1 : i = 1 := by omega
          have hjlast : j = l.length - 1 := by omega
          have h1 : l[1]'(by omega) = l[j] := hi1 ▸ heq
          have hadj0 := hladj 0 (by omega)
          rw [hl0 (by omega), h1] at hadj0
          have hlast_eq : l[j] = y := by subst hjlast; exact hllast (by omega)
          rw [hlast_eq] at hadj0
          exact hnadj hadj0
      have hl'_valid : IsInternalList G C x y l' := by
        refine ⟨by omega, ?_, ?_, ?_, ?_⟩
        · intro _
          by_cases hi0 : i = 0
          · subst hi0
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            have hidx : l[j + (0 - (l.take 0).length)]'(by omega) = l[j] := by congr 1
            rw [hidx]
            exact heq.symm.trans (hl0 (by omega))
          · rw [List.getElem_append_left (by omega), List.getElem_take]
            exact hl0 (by omega)
        · intro _
          rw [List.getElem_append_right (by omega), List.getElem_drop]
          have hsum : j + (l'.length - 1 - (l.take i).length) = l.length - 1 := by omega
          simp only [hsum]
          exact hllast (by omega)
        · intro k hk hk0 hklast
          by_cases hkt : k < i
          · rw [List.getElem_append_left (by omega), List.getElem_take]
            exact hlC k (by omega) hk0 (by omega)
          · rw [List.getElem_append_right (by omega), List.getElem_drop]
            exact hlC (j + (k - (l.take i).length)) (by omega) (by omega) (by omega)
        · intro k hk
          by_cases hk1 : k + 1 < i
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_take, List.getElem_take]
            exact hladj k (by omega)
          · by_cases hk2 : k + 1 = i
            · rw [List.getElem_append_left (by omega), List.getElem_take]
              rw [List.getElem_append_right (by omega), List.getElem_drop]
              have hidx_j : l[j + (k + 1 - (l.take i).length)]'(by omega) = l[j] := by
                congr 1; omega
              rw [hidx_j, ← heq]
              have hadj_k := hladj k (by omega)
              have hidx : l[k + 1]'(by omega) = l[i] := by congr 1
              rwa [hidx] at hadj_k
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_drop, List.getElem_drop]
              have hsum : j + (k + 1 - (l.take i).length) =
                  j + (k - (l.take i).length) + 1 := by omega
              simp only [hsum]
              exact hladj (j + (k - (l.take i).length)) (by omega)
      have := hmin l' hl'_valid
      omega
  exact ⟨l, ⟨hl3, hl0, hllast, hlC, hladj⟩, hnodup, hchordless⟩

private lemma walk_support_adj_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (i : ℕ) (hi : i + 1 < w.support.length),
      G.Adj w.support[i] w.support[i + 1]
  | _, _, SimpleGraph.Walk.nil, i, hi => by simp at hi
  | _, _, @SimpleGraph.Walk.cons _ _ a b c hab w', i, hi => by
    cases i with
    | zero =>
      cases w' with
      | nil => simpa using hab
      | cons _ _ => simpa using hab
    | succ j =>
      exact walk_support_adj_getElem w' j (by simpa using hi)

private lemma walk_avoid_prefix {V : Type*} {G : SimpleGraph V} {P : V → Prop} :
    ∀ {u v : V} (w : G.Walk u v), (∀ t ∈ w.support, P t) →
      ∀ z ∈ w.support, ∃ p : G.Walk u z, ∀ t ∈ p.support, P t
  | u, _, SimpleGraph.Walk.nil, hP, z, hz => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨SimpleGraph.Walk.nil, hP⟩
  | u, _, SimpleGraph.Walk.cons hab w', hP, z, hz => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨SimpleGraph.Walk.nil, fun t ht => by
        simp at ht; exact ht ▸ hP z (SimpleGraph.Walk.start_mem_support _)⟩
    · obtain ⟨p, hp⟩ := walk_avoid_prefix w' (fun t ht => hP t (List.mem_cons_of_mem _ ht)) z hz'
      refine ⟨SimpleGraph.Walk.cons hab p, fun t ht => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · exact hP t (SimpleGraph.Walk.start_mem_support _)
      · exact hp t ht'

/-- Convert a walk `x → a → ... → b → y` with internal vertices in `C` into an `IsInternalList`. -/
private lemma walk_to_internal_list {V : Type*} {G : SimpleGraph V} {C : Set V}
    {x y a b : V} (hxa : G.Adj x a) (hby : G.Adj b y)
    (p : G.Walk a b) (hpC : ∀ z ∈ p.support, z ∈ C) :
    ∃ l : List V, IsInternalList G C x y l := by
  let w : G.Walk x y := SimpleGraph.Walk.cons hxa (p.concat hby)
  refine ⟨w.support, ?_, ?_, ?_, ?_, ?_⟩
  · have hlen : w.support.length = p.support.length + 2 := by
      simp [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat]
    have hp_pos : 1 ≤ p.support.length := by
      simp [SimpleGraph.Walk.length_support]
    omega
  · intro _
    simp [w, SimpleGraph.Walk.support_cons]
  · intro _
    have hlast : w.support.getLast (SimpleGraph.Walk.support_ne_nil w) = y :=
      SimpleGraph.Walk.getLast_support w
    rw [List.getLast_eq_getElem] at hlast
    exact hlast
  · intro i hi hi0 hilast
    have hsupp : w.support = x :: (p.support ++ [y]) := by
      simp [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat]
    have hlen_w : w.support.length = p.support.length + 2 := by
      rw [hsupp]; simp
    have hmem : w.support[i] ∈ p.support := by
      have hi1 : i - 1 < p.support.length := by omega
      have heq : w.support[i] = p.support[i - 1] := by
        have h1 : w.support[i] = (x :: (p.support ++ [y]))[i]'(by rw [← hsupp]; exact hi) := by
          simp [hsupp]
        rw [h1]
        cases i with
        | zero => omega
        | succ j =>
          simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
          exact List.getElem_append_left (by omega)
      rw [heq]
      exact List.getElem_mem hi1
    exact hpC _ hmem
  · intro i hi
    exact walk_support_adj_getElem w i hi

/-- **Theorem 1 (Dirac 1961)**: every minimal vertex separator of a chordal graph is a clique. -/
private lemma minimal_separator_isClique_aux {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : IsChordal G) {u v : V} {S : Finset V} (hS : IsMinimalSeparator G u v S) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
  intro x hxS y hyS hxy
  by_contra hnadj
  let Cu : Set V := {w : V | w ∉ S ∧ ∃ p : G.Walk u w, ∀ z ∈ p.support, z ∉ S}
  let Cv : Set V := {w : V | w ∉ S ∧ ∃ p : G.Walk v w, ∀ z ∈ p.support, z ∉ S}
  have hdisj : ∀ w : V, ¬ (w ∈ Cu ∧ w ∈ Cv) := by
    rintro w ⟨⟨_, pu, hpu⟩, ⟨_, pv, hpv⟩⟩
    obtain ⟨z, hz_mem, hzS⟩ := hS.1.2.2 (pu.append pv.reverse)
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz_mem
    rcases hz_mem with h1 | h2
    · exact hpu z h1 hzS
    · have h2' : z ∈ pv.support := by
        have := SimpleGraph.Walk.support_reverse pv
        exact List.mem_reverse.mp (this ▸ List.mem_of_mem_tail h2)
      exact hpv z h2' hzS
  have hno_edge : ∀ a ∈ Cu, ∀ b ∈ Cv, ¬ G.Adj a b := by
    rintro a ⟨_, pa, hpa⟩ b ⟨_, pb, hpb⟩ hab
    obtain ⟨z, hz_mem, hzS⟩ := hS.1.2.2 (pa.append (SimpleGraph.Walk.cons hab pb.reverse))
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz_mem
    rcases hz_mem with h1 | h2
    · exact hpa z h1 hzS
    · have h2' : z ∈ pb.support := by
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at h2
        exact List.mem_reverse.mp (SimpleGraph.Walk.support_reverse pb ▸ h2)
      exact hpb z h2' hzS
  -- Every vertex z ∈ S has a neighbor in Cu and a neighbor in Cv
  have hnbr : ∀ z ∈ S, (∃ a ∈ Cu, G.Adj z a) ∧ (∃ b ∈ Cv, G.Adj z b) := by
    intro z hzS
    have hnot_sep : ¬ IsSeparator G u v (S.erase z) :=
      hS.2 (S.erase z) (Finset.erase_ssubset hzS)
    have hu_er : u ∉ S.erase z := fun h => hS.1.1 (Finset.mem_of_mem_erase h)
    have hv_er : v ∉ S.erase z := fun h => hS.1.2.1 (Finset.mem_of_mem_erase h)
    have hex_w : ∃ w : G.Walk u v, ∀ t ∈ w.support, t ∉ S.erase z := by
      by_contra hall
      push Not at hall
      exact hnot_sep ⟨hu_er, hv_er, hall⟩
    obtain ⟨w, hw⟩ := hex_w
    have honly : ∀ t ∈ w.support, t ∈ S → t = z := fun t ht htS => by
      by_contra hne
      exact hw t ht (Finset.mem_erase.mpr ⟨hne, htS⟩)
    obtain ⟨t₀, ht₀_mem, ht₀S⟩ := hS.1.2.2 w
    have hz_mem : z ∈ w.support := honly t₀ ht₀_mem ht₀S ▸ ht₀_mem
    obtain ⟨a, pa, haz, hpa⟩ := walk_first_hit_in_comp hzS w hS.1.1 hz_mem honly
    have hz_rev : z ∈ w.reverse.support := by
      rw [SimpleGraph.Walk.support_reverse]; exact List.mem_reverse.mpr hz_mem
    have honly_rev : ∀ t ∈ w.reverse.support, t ∈ S → t = z := fun t ht =>
      honly t (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse w ▸ ht))
    obtain ⟨b, pb, hbz, hpb⟩ := walk_first_hit_in_comp hzS w.reverse hS.1.2.1 hz_rev honly_rev
    exact ⟨⟨a, ⟨hpa a (SimpleGraph.Walk.end_mem_support pa), pa, hpa⟩, haz.symm⟩,
           ⟨b, ⟨hpb b (SimpleGraph.Walk.end_mem_support pb), pb, hpb⟩, hbz.symm⟩⟩
  obtain ⟨⟨ax, ⟨_, pax, hpax⟩, hxax⟩, ⟨bx, ⟨_, pbx, hpbx⟩, hxbx⟩⟩ := hnbr x hxS
  obtain ⟨⟨ay, ⟨_, pay, hpay⟩, hyay⟩, ⟨by_, ⟨_, pby, hpby⟩, hyby⟩⟩ := hnbr y hyS
  -- Build internal walk from x to y through Cu
  have hlist_u : ∃ l : List V, IsInternalList G Cu x y l := by
    refine walk_to_internal_list hxax hyay.symm (pax.reverse.append pay) (fun z hz => ?_)
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · have h1' : z ∈ pax.support := List.mem_reverse.mp (SimpleGraph.Walk.support_reverse pax ▸ h1)
      exact ⟨hpax z h1', walk_avoid_prefix pax hpax z h1'⟩
    · have h2' : z ∈ pay.support := List.mem_of_mem_tail h2
      exact ⟨hpay z h2', walk_avoid_prefix pay hpay z h2'⟩
  -- Build internal walk from y to x through Cv
  have hlist_v : ∃ l : List V, IsInternalList G Cv y x l := by
    refine walk_to_internal_list hyby hxbx.symm (pby.reverse.append pbx) (fun z hz => ?_)
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · have h1' : z ∈ pby.support := List.mem_reverse.mp (SimpleGraph.Walk.support_reverse pby ▸ h1)
      exact ⟨hpby z h1', walk_avoid_prefix pby hpby z h1'⟩
    · have h2' : z ∈ pbx.support := List.mem_of_mem_tail h2
      exact ⟨hpbx z h2', walk_avoid_prefix pbx hpbx z h2'⟩
  obtain ⟨p, ⟨hp3, hp0, hplast, hpC, hpadj⟩, hpnodup, hpchord⟩ :=
    exists_chordless_internal_list hxy hnadj hlist_u
  obtain ⟨q, ⟨hq3, hq0, hqlast, hqC, hqadj⟩, hqnodup, hqchord⟩ :=
    exists_chordless_internal_list hxy.symm (fun h => hnadj h.symm) hlist_v
  -- Combine p and q into an induced cycle of length L₁ + L₂ ≥ 4
  set L₁ := p.length - 1
  set L₂ := q.length - 1
  have hL₁ : 2 ≤ L₁ := by omega
  have hL₂ : 2 ≤ L₂ := by omega
  let k := L₁ + L₂
  let c : Fin k → V := fun i =>
    if h : i.1 < L₁ then p[i.1]'(by omega) else q[i.1 - L₁]'(by omega)
  have hc_inj : Function.Injective c := by
    intro i j hij
    dsimp only [c] at hij
    split_ifs at hij with hi hj
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hpnodup).mp hij)
    · by_cases hi0 : i.1 = 0
      · have hpi : p[i.1]'(by omega) = x := by simp only [hi0]; exact hp0 (by omega)
        rw [hpi] at hij
        by_cases hj0 : j.1 - L₁ = 0
        · have hqj : q[j.1 - L₁]'(by omega) = y := by simp only [hj0]; exact hq0 (by omega)
          exact absurd (hij.trans hqj) hxy
        · have hmem : q[j.1 - L₁]'(by omega) ∈ Cv := hqC _ (by omega) (by omega) (by omega)
          exact absurd hxS (hij ▸ hmem.1)
      · have hmem_u : p[i.1]'(by omega) ∈ Cu := hpC _ (by omega) (by omega) (by omega)
        by_cases hj0 : j.1 - L₁ = 0
        · have hqj : q[j.1 - L₁]'(by omega) = y := by simp only [hj0]; exact hq0 (by omega)
          exact absurd hyS (hqj ▸ hij ▸ hmem_u.1)
        · have hmem_v : q[j.1 - L₁]'(by omega) ∈ Cv := hqC _ (by omega) (by omega) (by omega)
          exact absurd ⟨hmem_u, hij ▸ hmem_v⟩ (hdisj _)
    · by_cases hj0 : j.1 = 0
      · have hpj : p[j.1]'(by omega) = x := by simp only [hj0]; exact hp0 (by omega)
        rw [hpj] at hij
        by_cases hi0 : i.1 - L₁ = 0
        · have hqi : q[i.1 - L₁]'(by omega) = y := by simp only [hi0]; exact hq0 (by omega)
          exact absurd (hqi.symm.trans hij) hxy.symm
        · have hmem : q[i.1 - L₁]'(by omega) ∈ Cv := hqC _ (by omega) (by omega) (by omega)
          exact absurd hxS (hij ▸ hmem.1)
      · have hmem_u : p[j.1]'(by omega) ∈ Cu := hpC _ (by omega) (by omega) (by omega)
        by_cases hi0 : i.1 - L₁ = 0
        · have hqi : q[i.1 - L₁]'(by omega) = y := by simp only [hi0]; exact hq0 (by omega)
          exact absurd hyS (hqi ▸ hij.symm ▸ hmem_u.1)
        · have hmem_v : q[i.1 - L₁]'(by omega) ∈ Cv := hqC _ (by omega) (by omega) (by omega)
          exact absurd ⟨hmem_u, hij.symm ▸ hmem_v⟩ (hdisj _)
    · have hsub : i.1 - L₁ = j.1 - L₁ := (List.Nodup.getElem_inj_iff hqnodup).mp hij
      exact Fin.ext (by omega)
  have hc_adj : ∀ i : Fin k, G.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    dsimp only [c]
    by_cases h1 : i.1 + 1 < L₁
    · have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [show i.1 < L₁ by omega, hmod, h1, ↓reduceDIte]
      exact hpadj i.1 (by omega)
    · by_cases h2 : i.1 + 1 = L₁
      · have hmod : (i.1 + 1) % k = L₁ := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
        simp only [show i.1 < L₁ by omega, hmod, lt_irrefl, ↓reduceDIte, Nat.sub_self]
        rw [hq0 (by omega), ← hplast (by omega)]
        have : p[L₁]'(by omega) = p[i.1 + 1]'(by omega) := by simp [h2]
        rw [this]
        exact hpadj i.1 (by omega)
      · by_cases h3 : i.1 + 1 < k
        · have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt h3
          simp only [show ¬ i.1 < L₁ by omega, hmod, show ¬ i.1 + 1 < L₁ by omega, ↓reduceDIte]
          have hidx : i.1 + 1 - L₁ = (i.1 - L₁) + 1 := by omega
          simp only [hidx]
          exact hqadj (i.1 - L₁) (by omega)
        · have hlast_i : i.1 + 1 = k := by omega
          have hmod : (i.1 + 1) % k = 0 := by rw [hlast_i, Nat.mod_self]
          simp only [show ¬ i.1 < L₁ by omega, hmod, show 0 < L₁ by omega, ↓reduceDIte]
          rw [hp0 (by omega), ← hqlast (by omega)]
          have hidx : L₂ = (i.1 - L₁) + 1 := by omega
          have : q[L₂]'(by omega) = q[(i.1 - L₁) + 1]'(by omega) := by simp [hidx]
          rw [this]
          exact hqadj (i.1 - L₁) (by omega)
  obtain ⟨i, j, hij_ne, hni, hnj, hadj_ij⟩ := hG k (by omega) c hc_inj hc_adj
  -- Show no chord can exist between c i and c j
  wlog hij_lt : i.1 < j.1 generalizing i j
  · exact this j i (Ne.symm hij_ne) hnj hni hadj_ij.symm (by
      have : i.1 ≠ j.1 := fun h => hij_ne (Fin.ext h); omega)
  have hj_gt : i.1 + 1 < j.1 := by
    by_contra hle
    have heq : j.1 = i.1 + 1 := by omega
    apply hni
    rw [heq, Nat.mod_eq_of_lt (by omega)]
  have hnot_wrap : ¬ (i.1 = 0 ∧ j.1 = k - 1) := by
    rintro ⟨hi0, hjk⟩
    apply hnj
    have : (j.1 + 1) % k = 0 := by rw [show j.1 + 1 = k by omega, Nat.mod_self]
    omega
  dsimp only [c] at hadj_ij
  split_ifs at hadj_ij with hi hj
  · exact hpchord i.1 j.1 (by omega) (by omega) hj_gt hadj_ij
  · by_cases hi0 : i.1 = 0
    · have hpi : p[i.1]'(by omega) = x := by simp only [hi0]; exact hp0 (by omega)
      rw [hpi] at hadj_ij
      by_cases hj0 : j.1 - L₁ = 0
      · have hqj : q[j.1 - L₁]'(by omega) = y := by simp only [hj0]; exact hq0 (by omega)
        exact hnadj (hqj ▸ hadj_ij)
      · have hql : q[L₂]'(by omega) = x := hqlast (by omega)
        rw [← hql] at hadj_ij
        exact hqchord (j.1 - L₁) L₂ (by omega) (by omega) (by omega) hadj_ij.symm
    · have hmem_u : p[i.1]'(by omega) ∈ Cu := hpC _ (by omega) (by omega) (by omega)
      by_cases hj0 : j.1 - L₁ = 0
      · have hqj : q[j.1 - L₁]'(by omega) = y := by simp only [hj0]; exact hq0 (by omega)
        rw [hqj, ← hplast (by omega)] at hadj_ij
        exact hpchord i.1 L₁ (by omega) (by omega) (by omega) hadj_ij
      · have hmem_v : q[j.1 - L₁]'(by omega) ∈ Cv := hqC _ (by omega) (by omega) (by omega)
        exact hno_edge _ hmem_u _ hmem_v hadj_ij
  · omega
  · exact hqchord (i.1 - L₁) (j.1 - L₁) (by omega) (by omega) (by omega) hadj_ij

/-- **Theorem 2 (Dirac 1961)**: every finite non-complete chordal graph has two distinct
non-adjacent simplicial vertices. -/
private lemma exists_two_nonadj_simplicial_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ {G : SimpleGraph V}, IsChordal G →
      (∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) →
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ IsSimplicial G u ∧ IsSimplicial G v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hcard G hG ⟨a, b, hab, hnab⟩
    classical
    -- Existence of a minimal a-b separator (minimum cardinality separator)
    have hex_sep : ∃ m : ℕ, ∃ S : Finset V, IsSeparator G a b S ∧ S.card = m := by
      let S₀ := (Finset.univ.erase a).erase b
      refine ⟨S₀.card, S₀, ⟨by simp [S₀], by simp [S₀], fun w => ?_⟩, rfl⟩
      cases w with
      | nil => exact absurd rfl hab
      | @cons _ c _ hac w' =>
        have hca : c ≠ a := hac.ne.symm
        have hcb : c ≠ b := fun h => hnab (h ▸ hac)
        exact ⟨c, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w'),
          by simp [S₀, hca, hcb]⟩
    obtain ⟨S, hS_sep, hS_card⟩ := Nat.find_spec hex_sep
    have hS_min : IsMinimalSeparator G a b S := by
      refine ⟨hS_sep, fun S' hsub hsep' => ?_⟩
      have hlt : S'.card < S.card := Finset.card_lt_card hsub
      have hge : Nat.find hex_sep ≤ S'.card := Nat.find_min' hex_sep ⟨S', hsep', rfl⟩
      omega
    -- S is a clique by Theorem 1
    have hS_clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y :=
      minimal_separator_isClique_aux hG hS_min
    -- Split V \ S into A (component of a) and B (the rest, containing b)
    let A : Finset V := Finset.univ.filter
      (fun w => w ∉ S ∧ ∃ p : G.Walk a w, ∀ z ∈ p.support, z ∉ S)
    let B : Finset V := Finset.univ \ (A ∪ S)
    have haA : a ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hS_sep.1, SimpleGraph.Walk.nil, fun z hz => by simp at hz; exact hz ▸ hS_sep.1⟩
    have hbA : b ∉ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]
      intro _ p hp
      obtain ⟨z, hz_mem, hzS⟩ := hS_sep.2.2 p
      exact hp z hz_mem hzS
    have hbB : b ∈ B := by
      simp [B, hbA, hS_sep.2.1]
    have haB : a ∉ B := by simp [B, haA]
    have hno_AB : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
      intro x hxA y hyB hxy
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxA
      simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hyB
      apply hyB.1
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hyB.2, hxA.2.choose.concat hxy, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with h1 | rfl
      · exact hxA.2.choose_spec z h1
      · exact hyB.2
    -- Helper: find a simplicial vertex of G inside a side X ∈ {A, B}
    have hside : ∀ (X : Finset V) (x₀ : V),
        x₀ ∈ X → (∀ x ∈ X, x ∉ S) →
        (∃ w : V, w ∉ X ∪ S) →
        (∀ x ∈ X, ∀ y : V, G.Adj x y → y ∈ X ∪ S) →
        ∃ u ∈ X, IsSimplicial G u := by
      intro X x₀ hx₀ hXS ⟨w, hw⟩ hclosed
      let s : Set V := ↑(X ∪ S)
      let G' := G.induce s
      have hcard' : Fintype.card s < n := by
        change Fintype.card (X ∪ S : Finset V) < n
        rw [← hcard, Fintype.card_coe]
        exact Finset.card_lt_card ⟨Finset.subset_univ _, fun h =>
          hw (h (Finset.mem_univ w))⟩
      have hG' : IsChordal G' := isChordal_induce hG s
      have hsim_of : ∀ (u : V) (hu : u ∈ X),
          IsSimplicial G' ⟨u, Finset.mem_union_left S hu⟩ → IsSimplicial G u := by
        intro u huX hsim y z huy huz hyz
        have hy : y ∈ X ∪ S := hclosed u huX y huy
        have hz : z ∈ X ∪ S := hclosed u huX z huz
        exact hsim ⟨y, hy⟩ ⟨z, hz⟩ huy huz (fun h => hyz (congrArg Subtype.val h))
      by_cases hcomp : ∃ p q : s, p ≠ q ∧ ¬ G'.Adj p q
      · obtain ⟨u₁, u₂, hu12, hnadj12, hsim1, hsim2⟩ := ih (Fintype.card s) hcard' rfl hG' hcomp
        have hu1_mem : u₁.1 ∈ X ∨ u₁.1 ∈ S := Finset.mem_union.mp u₁.2
        have hu2_mem : u₂.1 ∈ X ∨ u₂.1 ∈ S := Finset.mem_union.mp u₂.2
        rcases hu1_mem with h1 | h1
        · exact ⟨u₁.1, h1, hsim_of u₁.1 h1 hsim1⟩
        · rcases hu2_mem with h2 | h2
          · exact ⟨u₂.1, h2, hsim_of u₂.1 h2 hsim2⟩
          · exact absurd (hS_clique u₁.1 h1 u₂.1 h2 (fun h => hu12 (Subtype.ext h))) hnadj12
      · push Not at hcomp
        refine ⟨x₀, hx₀, hsim_of x₀ hx₀ ?_⟩
        intro y z _ _ hyz
        exact hcomp y z hyz
    obtain ⟨u, huA, hsim_u⟩ := hside A a haA
      (fun x hx => (Finset.mem_filter.mp hx).2.1)
      ⟨b, by simp [hbA, hS_sep.2.1]⟩
      (fun x hx y hxy => by
        by_contra hy
        exact hno_AB x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩) hxy)
    obtain ⟨v, hvB, hsim_v⟩ := hside B b hbB
      (fun x hx => by
        simp only [B, Finset.mem_sdiff, Finset.mem_union, not_or] at hx
        exact hx.2.2)
      ⟨a, by simp [haB, hS_sep.1]⟩
      (fun x hx y hxy => by
        by_contra hy
        simp only [Finset.mem_union, not_or] at hy
        have hyA : y ∈ A := by
          by_contra hnyA
          exact hy.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hnyA, hy.2]⟩)
        exact hno_AB y hyA x hx hxy.symm)
    have huv : u ≠ v := fun h => by
      subst h
      simp only [B, Finset.mem_sdiff, Finset.mem_union, not_or] at hvB
      exact hvB.2.1 huA
    exact ⟨u, v, huv, hno_AB u huA v hvB, hsim_u, hsim_v⟩

/-- Construct a PEO for any finite chordal graph by induction on `Fintype.card V`. -/
private lemma exists_peo_of_isChordal_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ {G : SimpleGraph V}, IsChordal G →
      ∃ σ : Fin (Fintype.card V) ≃ V, IsPEO G σ
  | 0, V, _, _, hcard, G, _ => by
    have he : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    let σ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    exact ⟨σ, fun i => by have := i.2; omega⟩
  | n + 1, V, _, _, hcard, G, hG => by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    -- Find a simplicial vertex v of G
    have hsim : ∃ v : V, IsSimplicial G v := by
      by_cases hcomp : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b
      · obtain ⟨u, _, _, _, hsim_u, _⟩ := exists_two_nonadj_simplicial_aux (n + 1) hcard hG hcomp
        exact ⟨u, hsim_u⟩
      · push Not at hcomp
        obtain ⟨v⟩ := hne
        exact ⟨v, fun u w _ _ huw => hcomp u w huw⟩
    obtain ⟨v, hv_sim⟩ := hsim
    let V' := {w : V // w ≠ v}
    have hcard' : Fintype.card V' = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
    have hG' : IsChordal (G.induce {w : V | w ≠ v}) := isChordal_induce hG _
    obtain ⟨σ', hσ'⟩ := exists_peo_of_isChordal_aux n hcard' hG'
    -- Build σ directly using Equiv.ofBijective
    let toFun (i : Fin (Fintype.card V)) : V :=
      if h0 : i.1 = 0 then v else (σ' ⟨i.1 - 1, by omega⟩).1
    have hinj : Function.Injective toFun := by
      intro i j hij
      dsimp only [toFun] at hij
      split_ifs at hij with hi hj
      · exact Fin.ext (hi.trans hj.symm)
      · exact absurd hij.symm (σ' ⟨j.1 - 1, by omega⟩).2
      · exact absurd hij (σ' ⟨i.1 - 1, by omega⟩).2
      · have hsub := Subtype.ext hij
        have heq := congrArg Fin.val (σ'.injective hsub)
        simp only at heq
        exact Fin.ext (by omega)
    let σ : Fin (Fintype.card V) ≃ V :=
      Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by simp⟩)
    refine ⟨σ, fun i j k hij hik hjk hadj_ij hadj_ik => ?_⟩
    have hij_val : i.1 < j.1 := Fin.lt_def.mp hij
    have hik_val : i.1 < k.1 := Fin.lt_def.mp hik
    have hj0 : j.1 ≠ 0 := by omega
    have hk0 : k.1 ≠ 0 := by omega
    by_cases hi0 : i.1 = 0
    · have hσi : σ i = v := by simp only [σ, Equiv.ofBijective_apply, toFun, hi0, ↓reduceDIte]
      rw [hσi] at hadj_ij hadj_ik
      exact hv_sim (σ j) (σ k) hadj_ij hadj_ik (fun h => hjk (σ.injective h))
    · have hσi : σ i = (σ' ⟨i.1 - 1, by omega⟩).1 := by
        simp only [σ, Equiv.ofBijective_apply, toFun, hi0, ↓reduceDIte]
      have hσj : σ j = (σ' ⟨j.1 - 1, by omega⟩).1 := by
        simp only [σ, Equiv.ofBijective_apply, toFun, hj0, ↓reduceDIte]
      have hσk : σ k = (σ' ⟨k.1 - 1, by omega⟩).1 := by
        simp only [σ, Equiv.ofBijective_apply, toFun, hk0, ↓reduceDIte]
      rw [hσi, hσj] at hadj_ij
      rw [hσi, hσk] at hadj_ik
      rw [hσj, hσk]
      exact hσ' ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ ⟨k.1 - 1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega))
        (Fin.lt_def.mpr (by dsimp only; omega))
        (fun h => hjk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))
        hadj_ij hadj_ik

end ChordalHelpers

end DiracChordal

public section

namespace DiracChordal

/-- **Dirac's theorem (part 1)**: every minimal vertex separator of a chordal graph is a clique. -/
theorem minimal_separator_isClique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : IsChordal G) {u v : V} {S : Finset V} (hS : IsMinimalSeparator G u v S) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y :=
  minimal_separator_isClique_aux hG hS

/-- **Dirac's theorem (part 2)**: every finite non-complete chordal graph (`G ≠ ⊤`) has two
distinct non-adjacent simplicial vertices. -/
theorem exists_two_nonadj_simplicial {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsChordal G) (hnotTop : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ IsSimplicial G u ∧ IsSimplicial G v := by
  have hex : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra hall
    push Not at hall
    apply hnotTop
    ext a b
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h => h.ne, hall a b⟩
  exact exists_two_nonadj_simplicial_aux (Fintype.card V) rfl hG hex

/-- **Corollary**: every finite nonempty chordal graph has a simplicial vertex. -/
theorem exists_simplicial {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ v : V, IsSimplicial G v := by
  by_cases htop : G = ⊤
  · subst htop
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨v, fun _ _ _ _ huw => huw⟩
  · obtain ⟨u, _, _, _, hu, _⟩ := exists_two_nonadj_simplicial hG htop
    exact ⟨u, hu⟩

/-- **Dirac–Fulkerson–Gross characterization**: a finite simple graph is chordal if and only if
it admits a perfect elimination ordering (PEO). -/
theorem isChordal_iff_exists_peo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    IsChordal G ↔ ∃ σ : Fin (Fintype.card V) ≃ V, IsPEO G σ := by
  constructor
  · intro hG
    exact exists_peo_of_isChordal_aux (Fintype.card V) rfl hG
  · rintro ⟨σ, hσ⟩ k hk c hinj hadj
    -- Pick i₀ : Fin k minimizing σ.symm (c i₀)
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin k => (σ.symm (c i)).1) hne
    let i_prev : Fin k := ⟨(i₀.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let i_next : Fin k := ⟨(i₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hprev_succ : (i_prev.1 + 1) % k = i₀.1 := by
      dsimp only [i_prev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : i₀.1 + k - 1 + 1 = i₀.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
    have hadj_prev : G.Adj (c i₀) (c i_prev) := by
      have h := hadj i_prev
      have heq : (⟨(i_prev.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₀ :=
        Fin.ext hprev_succ
      rw [heq] at h
      exact h.symm
    have hadj_next : G.Adj (c i₀) (c i_next) := hadj i₀
    have hprev_ne_i0 : i_prev ≠ i₀ := fun h => (hadj_prev.ne (congrArg c h.symm))
    have hnext_ne_i0 : i_next ≠ i₀ := fun h => (hadj_next.ne (congrArg c h.symm))
    have hprev_ne_next : i_prev ≠ i_next := by
      intro heq
      have h1 := congrArg Fin.val heq
      dsimp only [i_prev, i_next] at h1
      by_cases h0 : i₀.1 = 0
      · simp [h0, Nat.mod_eq_of_lt (show k - 1 < k by omega),
          Nat.mod_eq_of_lt (show 1 < k by omega)] at h1; omega
      · by_cases hl : i₀.1 + 1 = k
        · have h1' : (i₀.1 + k - 1) % k = k - 2 := by
            have : i₀.1 + k - 1 = k + (k - 2) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have h2' : (i₀.1 + 1) % k = 0 := by rw [hl, Nat.mod_self]
          omega
        · have h1' : (i₀.1 + k - 1) % k = i₀.1 - 1 := by
            have : i₀.1 + k - 1 = (i₀.1 - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2' : (i₀.1 + 1) % k = i₀.1 + 1 := Nat.mod_eq_of_lt (by omega)
          omega
    have hlt_prev : σ.symm (c i₀) < σ.symm (c i_prev) :=
      lt_of_le_of_ne (Fin.le_def.mpr (hi₀_min i_prev (Finset.mem_univ _)))
        (fun h => hprev_ne_i0 (hinj (σ.symm.injective h.symm)))
    have hlt_next : σ.symm (c i₀) < σ.symm (c i_next) :=
      lt_of_le_of_ne (Fin.le_def.mpr (hi₀_min i_next (Finset.mem_univ _)))
        (fun h => hnext_ne_i0 (hinj (σ.symm.injective h.symm)))
    have hne_σ : σ.symm (c i_prev) ≠ σ.symm (c i_next) :=
      fun h => hprev_ne_next (hinj (σ.symm.injective h))
    have hchord : G.Adj (c i_prev) (c i_next) := by
      have := hσ (σ.symm (c i₀)) (σ.symm (c i_prev)) (σ.symm (c i_next))
        hlt_prev hlt_next hne_σ
        (by simpa using hadj_prev) (by simpa using hadj_next)
      simpa using this
    refine ⟨i_prev, i_next, hprev_ne_next, ?_, ?_, hchord⟩
    · rw [hprev_succ]; exact fun h => hnext_ne_i0 (Fin.ext h)
    · intro h
      -- i_prev.1 = (i_next.1 + 1) % k means i₀ - 1 ≡ i₀ + 2 (mod k), impossible for k ≥ 4!
      have hnext_succ : (i_next.1 + 1) % k = (i₀.1 + 2) % k := by
        dsimp only [i_next]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnext_succ] at h
      dsimp only [i_prev] at h
      by_cases h0 : i₀.1 = 0
      · simp [h0, Nat.mod_eq_of_lt (show k - 1 < k by omega),
          Nat.mod_eq_of_lt (show 2 < k by omega)] at h; omega
      · by_cases h1 : i₀.1 + 2 < k
        · have hl : (i₀.1 + k - 1) % k = i₀.1 - 1 := by
            have : i₀.1 + k - 1 = (i₀.1 - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hr : (i₀.1 + 2) % k = i₀.1 + 2 := Nat.mod_eq_of_lt h1
          omega
        · have hl : (i₀.1 + k - 1) % k = i₀.1 - 1 := by
            have : i₀.1 + k - 1 = (i₀.1 - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hr : (i₀.1 + 2) % k = i₀.1 + 2 - k := by
            calc (i₀.1 + 2) % k = ((i₀.1 + 2 - k) + k) % k := by congr 1; omega
              _ = i₀.1 + 2 - k := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega

end DiracChordal

end
