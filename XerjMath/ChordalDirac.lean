module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

/-!
# Dirac's Theorem on Chordal Graphs

This file formalizes Dirac's theorem on chordal graphs (`Q1322892`):
1. `IsChordal G`: every cycle of length `k ≥ 4` has a chord.
2. `IsSimplicial G v`: the open neighborhood of `v` in `G` is a clique.
3. `HasPEO G`: `G` admits a perfect elimination ordering `σ : Fin (Fintype.card V) ≃ V`.
4. `minimal_separator_clique`: every minimal `a`-`b` vertex separator in a chordal graph is a
   clique.
5. `two_nonadj_simplicial`: every non-complete chordal graph has two non-adjacent simplicial
   vertices.
6. `dirac_chordal_iff_peo`: `IsChordal G ↔ HasPEO G`.
-/

namespace ChordalDirac

public section

section Definitions

variable {V : Type*} (G : SimpleGraph V)

/-- A graph `G` is chordal if every injective cycle of length `k ≥ 4` has a chord. -/
def IsChordal : Prop :=
  ∀ (k : ℕ) (hk : 4 ≤ k) (c : Fin k → V),
    letI : NeZero k := ⟨Nat.ne_of_gt (by omega)⟩
    Function.Injective c →
    (∀ i : Fin k, G.Adj (c i) (c (i + 1))) →
    ∃ i j : Fin k, i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i ∧ G.Adj (c i) (c j)

/-- A vertex `v` is simplicial in `G` if its neighbors form a clique. -/
def IsSimplicial (v : V) : Prop :=
  ∀ u w : V, G.Adj v u → G.Adj v w → u ≠ w → G.Adj u w

/-- A graph `G` has a perfect elimination ordering (PEO) if its vertices can be ordered
`σ : Fin n ≃ V` such that each `σ i` is simplicial in the subgraph induced by `{σ j | i ≤ j}`. -/
def HasPEO [Fintype V] : Prop :=
  ∃ σ : Fin (Fintype.card V) ≃ V,
    ∀ i j k : Fin (Fintype.card V), i < j → i < k → j ≠ k →
      G.Adj (σ i) (σ j) → G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k)

/-- Induced subgraph of `G` on `{v : V // P v}`. -/
def inducePred (P : V → Prop) : SimpleGraph {v : V // P v} where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

lemma isChordal_inducePred {P : V → Prop} (hG : IsChordal G) :
    IsChordal (inducePred G P) := by
  intro k hk c
  let : NeZero k := ⟨Nat.ne_of_gt (by omega)⟩
  intro hc_inj hc_adj
  have hc_inj' : Function.Injective (fun i => (c i).1) := fun i j h => hc_inj (Subtype.ext h)
  obtain ⟨i, j, hij, hi1, hj1, hadj⟩ := hG k hk (fun i => (c i).1) hc_inj' hc_adj
  exact ⟨i, j, hij, hi1, hj1, hadj⟩

end Definitions

section PathsAndComponents

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Reachability in `G` avoiding a vertex set `S : Finset V`. -/
def ReachAvoiding (S : Finset V) (u v : V) : Prop :=
  ∃ (l : List V), l ≠ [] ∧ l.head? = some u ∧ l.getLast? = some v ∧
    (∀ x ∈ l, x ∉ S) ∧ l.IsChain G.Adj

omit [Fintype V] [DecidableEq V] in
lemma reachAvoiding_refl {S : Finset V} {u : V} (hu : u ∉ S) : ReachAvoiding G S u u :=
  ⟨[u], List.cons_ne_nil _ _, rfl, rfl, fun x hx => by simp at hx; subst hx; exact hu,
    List.isChain_singleton u⟩

omit [Fintype V] [DecidableEq V] in
lemma reachAvoiding_not_mem_left {S : Finset V} {u v : V} (h : ReachAvoiding G S u v) : u ∉ S := by
  rcases h with ⟨l, hl, hhead, _, hS, _⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    simp only [List.head?, Option.some.injEq] at hhead
    subst hhead
    exact hS a (by simp)

omit [Fintype V] [DecidableEq V] in
lemma reachAvoiding_not_mem_right {S : Finset V} {u v : V} (h : ReachAvoiding G S u v) : v ∉ S := by
  rcases h with ⟨l, hl, _, hlast, hS, _⟩
  have hmem : v ∈ l := List.mem_of_getLast? hlast
  exact hS v hmem

omit [Fintype V] [DecidableEq V] in
lemma reachAvoiding_symm {S : Finset V} {u v : V} (h : ReachAvoiding G S u v) :
    ReachAvoiding G S v u := by
  rcases h with ⟨l, hl, hhead, hlast, hS, hchain⟩
  refine ⟨l.reverse, by simp [hl], ?_, ?_, fun x hx => hS x (by simpa using hx), ?_⟩
  · rw [List.head?_reverse, hlast]
  · rw [List.getLast?_reverse, hhead]
  · rw [List.isChain_iff_getElem] at hchain ⊢
    intro i hi
    simp only [List.length_reverse] at hi
    simp only [List.getElem_reverse]
    have h_step := hchain (l.length - 2 - i) (by omega)
    have h_eq1 : l[l.length - 1 - i] = l[l.length - 2 - i + 1] := by congr 1; omega
    have h_eq2 : l[l.length - 1 - (i + 1)] = l[l.length - 2 - i] := by congr 1; omega
    rw [h_eq1, h_eq2]
    exact h_step.symm

omit [Fintype V] [DecidableEq V] in
lemma reachAvoiding_trans {S : Finset V} {u v w : V}
    (h1 : ReachAvoiding G S u v) (h2 : ReachAvoiding G S v w) :
    ReachAvoiding G S u w := by
  rcases h1 with ⟨l1, hl1, hh1, hl_1, hS1, hc1⟩
  rcases h2 with ⟨l2, hl2, hh2, hl_2, hS2, hc2⟩
  cases l2 with
  | nil => exact absurd rfl hl2
  | cons b t2 =>
    simp only [List.head?, Option.some.injEq] at hh2
    subst hh2
    cases t2 with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl_2
      subst hl_2
      exact ⟨l1, hl1, hh1, hl_1, hS1, hc1⟩
    | cons c t2' =>
      refine ⟨l1 ++ c :: t2', by simp [hl1], ?_, ?_, ?_, ?_⟩
      · cases l1 with
        | nil => exact absurd rfl hl1
        | cons a t1 => simpa using hh1
      · simpa using hl_2
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hS1 x hx1
        · exact hS2 x (by simp [hx2])
      · refine List.IsChain.append hc1 (List.isChain_cons_cons.mp hc2).2 ?_
        intro x hx y hy
        rw [hl_1] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        subst hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact (List.isChain_cons_cons.mp hc2).1

omit [Fintype V] [DecidableEq V] in
lemma reachAvoiding_adj_step {S : Finset V} {u v w : V}
    (h : ReachAvoiding G S u v) (hw : w ∉ S) (hadj : G.Adj v w) :
    ReachAvoiding G S u w :=
  reachAvoiding_trans G h ⟨[v, w], by simp, rfl, rfl,
    fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact reachAvoiding_not_mem_right G h
      · exact hw,
    by simp [hadj]⟩

/-- `S` separates `a` and `b` in `G` if `a, b ∉ S` and there is no `a`-`b` path avoiding `S`. -/
def IsSeparator (S : Finset V) (a b : V) : Prop :=
  a ∉ S ∧ b ∉ S ∧ ¬ ReachAvoiding G S a b

/-- `S` is a minimal `a`-`b` separator if `S` separates `a` and `b` and no proper subset does. -/
def IsMinimalSeparator (S : Finset V) (a b : V) : Prop :=
  IsSeparator G S a b ∧ ∀ S' : Finset V, S' ⊂ S → ¬ IsSeparator G S' a b

lemma exists_minimalSeparator {a b : V} (hab : a ≠ b) (hnot : ¬ G.Adj a b) :
    ∃ S : Finset V, IsMinimalSeparator G S a b := by
  classical
  let S₀ : Finset V := Finset.univ.erase a |>.erase b
  have hS₀ : IsSeparator G S₀ a b := by
    refine ⟨?_, ?_, ?_⟩
    · simp [S₀]
    · simp [S₀]
    · rintro ⟨l, hl, hhead, hlast, hS, hchain⟩
      rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
      · exact hl rfl
      · simp only [List.head?, Option.some.injEq] at hhead
        simp only [List.getLast?, Option.some.injEq] at hlast
        exact hab (hhead.symm.trans hlast)
      · have hx : x = a := by simpa using hhead
        rw [hx] at hchain
        have hyS : y ∈ S₀ := by
          by_contra hny
          have hy_eq : y = a ∨ y = b := by
            simp only [S₀, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hny
            by_cases hyb : y = b
            · right; exact hyb
            · left; exact hny hyb
          rcases hy_eq with rfl | rfl
          · exact G.loopless.irrefl y (List.isChain_cons_cons.mp hchain).1
          · exact hnot (List.isChain_cons_cons.mp hchain).1
        exact hS y (by simp) hyS
  let P := Finset.univ.filter (fun S => IsSeparator G S a b)
  have hP_ne : P.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image P Finset.card hP_ne
  refine ⟨S, (Finset.mem_filter.mp hS_mem).2, fun S' hS'_sub hS'_sep => ?_⟩
  have hlt : S'.card < S.card := Finset.card_lt_card hS'_sub
  have hle := hS_min S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_sep⟩)
  omega

omit [Fintype V] in
lemma minimalSeparator_adj_both {S : Finset V} {a b : V}
    (hS : IsMinimalSeparator G S a b) {x : V} (hx : x ∈ S) :
    (∃ u : V, ReachAvoiding G S a u ∧ G.Adj u x) ∧
    (∃ v : V, ReachAvoiding G S b v ∧ G.Adj v x) := by
  have h_not_sep : ¬ IsSeparator G (S.erase x) a b :=
    hS.2 (S.erase x) (Finset.erase_ssubset hx)
  have ha_ns : a ∉ S.erase x := fun h => hS.1.1 (Finset.mem_of_mem_erase h)
  have hb_ns : b ∉ S.erase x := fun h => hS.1.2.1 (Finset.mem_of_mem_erase h)
  have h_reach : ReachAvoiding G (S.erase x) a b := by
    by_contra hnr
    exact h_not_sep ⟨ha_ns, hb_ns, hnr⟩
  rcases h_reach with ⟨l, hl, hhead, hlast, h_er, hchain⟩
  have hx_in_l : x ∈ l := by
    by_contra hnx
    apply hS.1.2.2
    refine ⟨l, hl, hhead, hlast, fun y hy => ?_, hchain⟩
    have := h_er y hy
    intro hyS
    exact this (Finset.mem_erase.mpr ⟨fun h => hnx (h ▸ hy), hyS⟩)
  have h_prefix : ∃ u : V, ReachAvoiding G S a u ∧ G.Adj u x := by
    have h_aux : ∀ (l : List V) (y : V), y ∉ S → l ≠ [] → l.head? = some y →
        (∀ z ∈ l, z ∉ S.erase x) → l.IsChain G.Adj → x ∈ l →
        ∃ u : V, ReachAvoiding G S y u ∧ G.Adj u x := by
      intro l
      induction l with
      | nil => intro _ _ hl; exact absurd rfl hl
      | cons y t ih =>
        intro y₀ hy₀_ns _ hhead_y h_er_y hchain_y hx_in
        simp only [List.head?, Option.some.injEq] at hhead_y
        subst hhead_y
        have hy_ne_x : y ≠ x := fun h => hy₀_ns (h ▸ hx)
        rcases t with _ | ⟨z, t'⟩
        · simp only [List.mem_singleton] at hx_in
          exact absurd hx_in.symm hy_ne_x
        · have hyz : G.Adj y z := (List.isChain_cons_cons.mp hchain_y).1
          by_cases hzx : z = x
          · subst hzx
            exact ⟨y, reachAvoiding_refl G hy₀_ns, hyz⟩
          · have hz_ns : z ∉ S := by
              have := h_er_y z (by simp)
              intro hzS
              exact this (Finset.mem_erase.mpr ⟨hzx, hzS⟩)
            have hzx_in : x ∈ z :: t' := by
              rcases List.mem_cons.mp hx_in with rfl | ht
              · exact absurd rfl hy_ne_x
              · exact ht
            obtain ⟨u, hu_reach, hu_adj⟩ := ih z hz_ns (by simp) rfl
              (fun w hw => h_er_y w (by simp [hw])) (List.isChain_cons_cons.mp hchain_y).2 hzx_in
            exact ⟨u, reachAvoiding_trans G
              (reachAvoiding_adj_step G (reachAvoiding_refl G hy₀_ns) hz_ns hyz) hu_reach, hu_adj⟩
    exact h_aux l a hS.1.1 hl hhead h_er hchain hx_in_l
  have h_suffix : ∃ v : V, ReachAvoiding G S b v ∧ G.Adj v x := by
    have h_rev : ReachAvoiding G (S.erase x) b a :=
      reachAvoiding_symm G ⟨l, hl, hhead, hlast, h_er, hchain⟩
    rcases h_rev with ⟨l', hl', hhead', hlast', h_er', hchain'⟩
    have hx_in_l' : x ∈ l' := by
      by_contra hnx
      apply hS.1.2.2
      apply reachAvoiding_symm G
      refine ⟨l', hl', hhead', hlast', fun y hy => ?_, hchain'⟩
      have := h_er' y hy
      intro hyS
      exact this (Finset.mem_erase.mpr ⟨fun h => hnx (h ▸ hy), hyS⟩)
    have h_aux : ∀ (l : List V) (y : V), y ∉ S → l ≠ [] → l.head? = some y →
        (∀ z ∈ l, z ∉ S.erase x) → l.IsChain G.Adj → x ∈ l →
        ∃ v : V, ReachAvoiding G S y v ∧ G.Adj v x := by
      intro l
      induction l with
      | nil => intro _ _ hl; exact absurd rfl hl
      | cons y t ih =>
        intro y₀ hy₀_ns _ hhead_y h_er_y hchain_y hx_in
        simp only [List.head?, Option.some.injEq] at hhead_y
        subst hhead_y
        have hy_ne_x : y ≠ x := fun h => hy₀_ns (h ▸ hx)
        rcases t with _ | ⟨z, t'⟩
        · simp only [List.mem_singleton] at hx_in
          exact absurd hx_in.symm hy_ne_x
        · have hyz : G.Adj y z := (List.isChain_cons_cons.mp hchain_y).1
          by_cases hzx : z = x
          · subst hzx
            exact ⟨y, reachAvoiding_refl G hy₀_ns, hyz⟩
          · have hz_ns : z ∉ S := by
              have := h_er_y z (by simp)
              intro hzS
              exact this (Finset.mem_erase.mpr ⟨hzx, hzS⟩)
            have hzx_in : x ∈ z :: t' := by
              rcases List.mem_cons.mp hx_in with rfl | ht
              · exact absurd rfl hy_ne_x
              · exact ht
            obtain ⟨v, hv_reach, hv_adj⟩ := ih z hz_ns (by simp) rfl
              (fun w hw => h_er_y w (by simp [hw])) (List.isChain_cons_cons.mp hchain_y).2 hzx_in
            exact ⟨v, reachAvoiding_trans G
              (reachAvoiding_adj_step G (reachAvoiding_refl G hy₀_ns) hz_ns hyz) hv_reach, hv_adj⟩
    exact h_aux l' b hS.1.2.1 hl' hhead' h_er' hchain' hx_in_l'
  exact ⟨h_prefix, h_suffix⟩

/-- Shortest path between two non-adjacent vertices `x ≠ y` whose internal vertices all lie in a
given set `C : Finset V`, yielding an induced (chordless) path `p : Fin (m + 2) → V`. -/
lemma exists_induced_path_in {C : Finset V} {x y : V} (hxy : x ≠ y) (hnot : ¬ G.Adj x y)
    (_hxC : x ∉ C) (_hyC : y ∉ C)
    (h_reach : ∃ (u v : V), u ∈ C ∧ v ∈ C ∧ G.Adj x u ∧ G.Adj v y ∧
      ReachAvoiding G (Finset.univ \ C) u v) :
    ∃ (m : ℕ) (p : Fin (m + 2) → V),
      1 ≤ m ∧ p 0 = x ∧ p ⟨m + 1, by omega⟩ = y ∧
      Function.Injective p ∧
      (∀ i : Fin (m + 2), 0 < i.1 → i.1 < m + 1 → p i ∈ C) ∧
      (∀ i j : Fin (m + 2), G.Adj (p i) (p j) → (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∧
      (∀ i : Fin (m + 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)) := by
  classical
  rcases h_reach with ⟨u₀, v₀, _, _, hxu₀, hv₀y, l₀, hl₀, hh₀, hlast₀, hC₀, hc₀⟩
  have h_valid_list : ∃ l : List V, 3 ≤ l.length ∧ l.head? = some x ∧ l.getLast? = some y ∧
      l.IsChain G.Adj ∧ (∀ z ∈ l.tail.dropLast, z ∈ C) := by
    refine ⟨x :: (l₀ ++ [y]), ?_, rfl, ?_, ?_, ?_⟩
    · have : 1 ≤ l₀.length := List.length_pos_iff_ne_nil.mpr hl₀
      simp only [List.length_cons, List.length_append]; omega
    · rw [← List.cons_append, List.getLast?_concat]
    · cases l₀ with
      | nil => exact absurd rfl hl₀
      | cons a t =>
        simp only [List.head?, Option.some.injEq] at hh₀
        subst hh₀
        refine List.isChain_cons_cons.mpr ⟨hxu₀, ?_⟩
        refine List.IsChain.append hc₀ (List.isChain_singleton y) ?_
        intro a ha b hb
        rw [hlast₀] at ha
        simp only [Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?, Option.mem_def, Option.some.injEq] at hb
        subst ha hb
        exact hv₀y
    · intro z hz
      simp only [List.tail_cons, List.dropLast_concat] at hz
      have := hC₀ z hz
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at this
      exact this
  obtain ⟨l_init, h_init⟩ := h_valid_list
  let ex : ∃ k, ∃ l : List V,
    l.length = k ∧ 3 ≤ l.length ∧ l.head? = some x ∧ l.getLast? = some y ∧
    l.IsChain G.Adj ∧ (∀ z ∈ l.tail.dropLast, z ∈ C) := ⟨l_init.length, l_init, rfl, h_init⟩
  obtain ⟨l, hl_len, hl3, hhead, hlast, hchain, h_int_C⟩ := Nat.find_spec ex
  have hl_min : ∀ l' : List V, 3 ≤ l'.length → l'.head? = some x → l'.getLast? = some y →
      l'.IsChain G.Adj → (∀ z ∈ l'.tail.dropLast, z ∈ C) → l.length ≤ l'.length := by
    intro l' h1 h2 h3 h4 h5
    rw [hl_len]
    exact Nat.find_min' ex ⟨l', rfl, h1, h2, h3, h4, h5⟩
  let m := l.length - 2
  have hm1 : 1 ≤ m := by omega
  have hl_eq : l.length = m + 2 := by omega
  let p : Fin (m + 2) → V := fun i => l.get ⟨i.1, by omega⟩
  have hp0 : p 0 = x := by
    cases l with
    | nil => simp at hl3
    | cons a t =>
      simp only [List.head?, Option.some.injEq] at hhead
      exact hhead
  have hplast : p ⟨m + 1, by omega⟩ = y := by
    obtain ⟨ys, h_ys⟩ := List.getLast?_eq_some_iff.mp hlast
    have h_len_ys : ys.length = m + 1 := by
      have := congrArg List.length h_ys
      simp [hl_eq] at this; omega
    have h_opt := congrArg (fun xs => xs[m + 1]?) h_ys
    rw [List.getElem?_eq_getElem (by omega)] at h_opt
    simp only [List.getElem?_append_right (by omega : ys.length ≤ m + 1), h_len_ys, Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at h_opt
    simpa [p, List.get_eq_getElem] using h_opt
  have hp_int : ∀ i : Fin (m + 2), 0 < i.1 → i.1 < m + 1 → p i ∈ C := by
    intro i hi0 hi1
    apply h_int_C
    have h_len : l.tail.dropLast.length = l.length - 2 := by
      simp [List.length_dropLast, List.length_tail]; omega
    rw [List.mem_iff_getElem]
    refine ⟨i.1 - 1, by omega, ?_⟩
    simp [List.getElem_dropLast, List.getElem_tail, p, List.get_eq_getElem,
      show i.1 - 1 + 1 = i.1 by omega]
  have hp_adj_step : ∀ i : Fin (m + 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩) := by
    intro i
    exact List.isChain_iff_getElem.mp hchain i.1 (by omega)
  have hp_no_chord : ∀ i j : Fin (m + 2), i.1 + 1 < j.1 → ¬ G.Adj (p i) (p j) := by
    intro i j hij hadj
    let l' := l.take (i.1 + 1) ++ l.drop j.1
    have hl'_len : l'.length = (i.1 + 1) + (l.length - j.1) := by
      simp [l', List.length_take, List.length_drop]; omega
    have hl'_lt : l'.length < l.length := by omega
    have hl'_head : l'.head? = some x := by
      cases l with
      | nil => simp at hl3
      | cons a t => simp [l']; simpa using hhead
    have hl'_last : l'.getLast? = some y := by
      have h_drop_ne : l.drop j.1 ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
      rw [List.getLast?_append_of_ne_nil _ h_drop_ne]
      simp only [List.getLast?_drop, show ¬ l.length ≤ j.1 by omega, ↓reduceIte]
      exact hlast
    have hl'_3 : 3 ≤ l'.length := by
      by_contra hlt2
      have hi0 : i.1 = 0 := by omega
      have hj1 : j.1 = m + 1 := by omega
      have hpi : p i = x := by rw [← hp0]; congr 1; exact Fin.ext hi0
      have hpj : p j = y := by rw [← hplast]; congr 1; exact Fin.ext hj1
      rw [hpi, hpj] at hadj
      exact hnot hadj
    have hl'_chain : l'.IsChain G.Adj := by
      have hc1 : (l.take (i.1 + 1)).IsChain G.Adj := hchain.take _
      have hc2 : (l.drop j.1).IsChain G.Adj := hchain.drop _
      refine List.IsChain.append hc1 hc2 ?_
      intro a ha b hb
      have h_take_ne : l.take (i.1 + 1) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
      have h_drop_ne : l.drop j.1 ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
      have ha_eq : a = p i := by
        obtain ⟨ys, h_ys⟩ := List.getLast?_eq_some_iff.mp ha
        have h_len_ys : ys.length = i.1 := by
          have := congrArg List.length h_ys
          simp [List.length_take, show i.1 + 1 ≤ l.length by omega] at this; omega
        have h_opt := congrArg (fun xs => xs[i.1]?) h_ys
        simp only [List.getElem?_take, show i.1 < i.1 + 1 by omega, ↓reduceIte] at h_opt
        simp only [List.getElem?_append_right (by omega : ys.length ≤ i.1), h_len_ys, Nat.sub_self,
          List.getElem?_cons_zero] at h_opt
        rw [List.getElem?_eq_getElem (by omega)] at h_opt
        simp only [Option.some.injEq] at h_opt
        simpa [p, List.get_eq_getElem] using h_opt.symm
      have hb_eq : b = p j := by
        cases hd : l.drop j.1 with
        | nil => exact absurd hd h_drop_ne
        | cons b₀ t₀ =>
          rw [hd] at hb
          simp only [List.head?, Option.mem_def, Option.some.injEq] at hb
          subst hb
          have := congrArg (fun xs => xs[0]?) hd
          simp only [List.getElem?_cons_zero, List.getElem?_drop, add_zero] at this
          rw [List.getElem?_eq_getElem (by omega)] at this
          simp only [Option.some.injEq] at this
          rw [← this]
          rfl
      rw [ha_eq, hb_eq]
      exact hadj
    have hl'_int : ∀ z ∈ l'.tail.dropLast, z ∈ C := by
      intro z hz
      rw [List.mem_iff_getElem] at hz
      rcases hz with ⟨k, hk_lt, rfl⟩
      have hk_len : k + 1 < l'.length - 1 := by
        have : l'.tail.dropLast.length = l'.length - 2 := by
          simp [List.length_dropLast, List.length_tail]; omega
        omega
      have h_idx_eq : l'.tail.dropLast[k] = l'[k + 1] := by
        simp [List.getElem_dropLast, List.getElem_tail]
      by_cases hk_left : k + 1 < (l.take (i.1 + 1)).length
      · have h_len_take : (l.take (i.1 + 1)).length = i.1 + 1 := by
          rw [List.length_take]; omega
        have h_eq : l'[k + 1] = l[k + 1] := by
          simp only [l', List.getElem_append_left hk_left, List.getElem_take]
        rw [h_idx_eq, h_eq]
        have hi_lt : k + 1 < m + 1 := by omega
        exact hp_int ⟨k + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; exact hi_lt)
      · have h_len_take : (l.take (i.1 + 1)).length = i.1 + 1 := by
          rw [List.length_take]; omega
        have h_eq : l'[k + 1] = l[j.1 + (k + 1 - (i.1 + 1))] := by
          simp only [l', List.getElem_append_right (Nat.le_of_not_lt hk_left), h_len_take,
            List.getElem_drop]
        rw [h_idx_eq, h_eq]
        have hj_lt : j.1 + (k + 1 - (i.1 + 1)) < m + 1 := by omega
        exact hp_int ⟨j.1 + (k + 1 - (i.1 + 1)), by omega⟩ (by dsimp only; omega) (by dsimp only; exact hj_lt)
    have h_le := hl_min l' hl'_3 hl'_head hl'_last hl'_chain hl'_int
    omega
  have hp_inj : Function.Injective p := by
    have h_lt_ne : ∀ i j : Fin (m + 2), i.1 < j.1 → p i ≠ p j := by
      intro i j hij heq
      by_cases hi0 : i.1 = 0
      · have hp_i : p i = x := by rw [← hp0]; congr 1; exact Fin.ext hi0
        by_cases hj1 : j.1 = m + 1
        · have hp_j : p j = y := by rw [← hplast]; congr 1; exact Fin.ext hj1
          exact hxy (hp_i.symm.trans (heq.trans hp_j))
        · have hjC : p j ∈ C := hp_int j (by omega) (by omega)
          exact _hxC (hp_i ▸ heq ▸ hjC)
      · by_cases hj1 : j.1 = m + 1
        · have hp_j : p j = y := by rw [← hplast]; congr 1; exact Fin.ext hj1
          have hiC : p i ∈ C := hp_int i (by omega) (by omega)
          exact _hyC (hp_j ▸ heq.symm ▸ hiC)
        · let l' := l.take i.1 ++ l.drop j.1
          have hl'_len : l'.length = i.1 + (l.length - j.1) := by
            simp [l', List.length_take, List.length_drop]; omega
          have hl'_lt : l'.length < l.length := by omega
          have hl'_3 : 3 ≤ l'.length := by omega
          have hl'_head : l'.head? = some x := by
            cases l with
            | nil => simp at hl3
            | cons a t =>
              have hi_pos : 0 < i.1 := by omega
              simp [l', List.take_cons (by omega : 0 < i.1)]
              simpa using hhead
          have hl'_last : l'.getLast? = some y := by
            have h_drop_ne : l.drop j.1 ≠ [] := by
              rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
            rw [List.getLast?_append_of_ne_nil _ h_drop_ne]
            simp only [List.getLast?_drop, show ¬ l.length ≤ j.1 by omega, ↓reduceIte]
            exact hlast
          have hl'_chain : l'.IsChain G.Adj := by
            refine List.IsChain.append (hchain.take _) (hchain.drop _) ?_
            intro a ha b hb
            have h_take_ne : l.take i.1 ≠ [] := by
              rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
            have h_drop_ne : l.drop j.1 ≠ [] := by
              rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
            have ha_eq : a = l[i.1 - 1] := by
              obtain ⟨ys, h_ys⟩ := List.getLast?_eq_some_iff.mp ha
              have h_len_ys : ys.length = i.1 - 1 := by
                have := congrArg List.length h_ys
                simp [List.length_take, show i.1 ≤ l.length by omega] at this; omega
              have h_opt := congrArg (fun xs => xs[i.1 - 1]?) h_ys
              simp only [List.getElem?_take, show i.1 - 1 < i.1 by omega, ↓reduceIte] at h_opt
              simp only [List.getElem?_append_right (by omega : ys.length ≤ i.1 - 1), h_len_ys,
                Nat.sub_self, List.getElem?_cons_zero] at h_opt
              rw [List.getElem?_eq_getElem (by omega)] at h_opt
              simp only [Option.some.injEq] at h_opt
              exact h_opt.symm
            have hb_eq : b = p j := by
              cases hd : l.drop j.1 with
              | nil => exact absurd hd h_drop_ne
              | cons b₀ t₀ =>
                rw [hd] at hb
                simp only [List.head?, Option.mem_def, Option.some.injEq] at hb
                subst hb
                have := congrArg (fun xs => xs[0]?) hd
                simp only [List.getElem?_cons_zero, List.getElem?_drop, add_zero] at this
                rw [List.getElem?_eq_getElem (by omega)] at this
                simp only [Option.some.injEq] at this
                rw [← this]
                rfl
            rw [ha_eq, hb_eq, ← heq]
            have h_adj_step := List.isChain_iff_getElem.mp hchain (i.1 - 1) (by omega)
            simpa [p, List.get_eq_getElem, show i.1 - 1 + 1 = i.1 by omega] using h_adj_step
          have hl'_int : ∀ z ∈ l'.tail.dropLast, z ∈ C := by
            intro z hz
            rw [List.mem_iff_getElem] at hz
            rcases hz with ⟨k, hk_lt, rfl⟩
            have hk_len : k + 1 < l'.length - 1 := by
              have : l'.tail.dropLast.length = l'.length - 2 := by
                simp [List.length_dropLast, List.length_tail]; omega
              omega
            have h_idx_eq : l'.tail.dropLast[k] = l'[k + 1] := by
              simp [List.getElem_dropLast, List.getElem_tail]
            by_cases hk_left : k + 1 < (l.take i.1).length
            · have h_len_take : (l.take i.1).length = i.1 := by rw [List.length_take]; omega
              have h_eq : l'[k + 1] = l[k + 1] := by
                simp only [l', List.getElem_append_left hk_left, List.getElem_take]
              rw [h_idx_eq, h_eq]
              exact hp_int ⟨k + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            · have h_len_take : (l.take i.1).length = i.1 := by rw [List.length_take]; omega
              have h_eq : l'[k + 1] = l[j.1 + (k + 1 - i.1)] := by
                simp only [l', List.getElem_append_right (Nat.le_of_not_lt hk_left), h_len_take,
                  List.getElem_drop]
              rw [h_idx_eq, h_eq]
              exact hp_int ⟨j.1 + (k + 1 - i.1), by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have h_le := hl_min l' hl'_3 hl'_head hl'_last hl'_chain hl'_int
          omega
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd hij (h_lt_ne i j hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (h_lt_ne j i hgt)
  refine ⟨m, p, hm1, hp0, hplast, hp_inj, hp_int, ?_, hp_adj_step⟩
  intro i j hadj
  by_contra h_not
  push Not at h_not
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact hp_no_chord i j (by omega) hadj
  · exact G.loopless.irrefl (p j) (by rw [Fin.ext heq] at hadj; exact hadj)
  · exact hp_no_chord j i (by omega) hadj.symm

end PathsAndComponents

section DiracLemmaAndTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma reachAvoiding_mem_of_path {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {a u : V} (ha : ReachAvoiding G S a u)
    {l : List V} (hh : l.head? = some u) (hS : ∀ x ∈ l, x ∉ S) (hc : l.IsChain G.Adj) :
    ∀ z ∈ l, ReachAvoiding G S a z := by
  induction l generalizing u with
  | nil => intro z hz; simp at hz
  | cons w t ih =>
    simp only [List.head?, Option.some.injEq] at hh
    subst hh
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact ha
    · rcases t with _ | ⟨w', t'⟩
      · simp at hzt
      · have hw'S : w' ∉ S := hS w' (by simp)
        have hww' : G.Adj w w' := (List.isChain_cons_cons.mp hc).1
        exact ih (reachAvoiding_adj_step G ha hw'S hww') rfl
          (fun x hx => hS x (by simp [hx])) (List.isChain_cons_cons.mp hc).2 z hzt

/-- **Dirac's Minimal Separator Lemma**: In a chordal graph `G`, every minimal `a`-`b` vertex
separator `S` is a clique. -/
theorem minimal_separator_clique (hG : IsChordal G) {S : Finset V} {a b : V}
    (hS : IsMinimalSeparator G S a b) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
  classical
  intro x hx y hy hxy
  by_contra hnot
  let C_a := Finset.univ.filter (fun u => ReachAvoiding G S a u)
  let C_b := Finset.univ.filter (fun v => ReachAvoiding G S b v)
  have hxCa : x ∉ C_a := fun h => reachAvoiding_not_mem_right G (Finset.mem_filter.mp h).2 hx
  have hyCa : y ∉ C_a := fun h => reachAvoiding_not_mem_right G (Finset.mem_filter.mp h).2 hy
  have hxCb : x ∉ C_b := fun h => reachAvoiding_not_mem_right G (Finset.mem_filter.mp h).2 hx
  have hyCb : y ∉ C_b := fun h => reachAvoiding_not_mem_right G (Finset.mem_filter.mp h).2 hy
  have hCa_Cb_disj : Disjoint C_a C_b := by
    rw [Finset.disjoint_left]
    intro w hwa hwb
    exact hS.1.2.2 (reachAvoiding_trans G (Finset.mem_filter.mp hwa).2
      (reachAvoiding_symm G (Finset.mem_filter.mp hwb).2))
  have h_reach_Ca : ∃ (u v : V), u ∈ C_a ∧ v ∈ C_a ∧ G.Adj x u ∧ G.Adj v y ∧
      ReachAvoiding G (Finset.univ \ C_a) u v := by
    obtain ⟨u, hu_reach, hux⟩ := (minimalSeparator_adj_both G hS hx).1
    obtain ⟨v, hv_reach, hvy⟩ := (minimalSeparator_adj_both G hS hy).1
    have huCa : u ∈ C_a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_reach⟩
    have hvCa : v ∈ C_a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_reach⟩
    have huv_S : ReachAvoiding G S u v :=
      reachAvoiding_trans G (reachAvoiding_symm G hu_reach) hv_reach
    rcases huv_S with ⟨l, hl, hh, hlast, hS_l, hc⟩
    refine ⟨u, v, huCa, hvCa, hux.symm, hvy, l, hl, hh, hlast, fun z hz => ?_, hc⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      reachAvoiding_mem_of_path G hu_reach hh hS_l hc z hz⟩
  have h_reach_Cb : ∃ (u v : V), u ∈ C_b ∧ v ∈ C_b ∧ G.Adj y u ∧ G.Adj v x ∧
      ReachAvoiding G (Finset.univ \ C_b) u v := by
    obtain ⟨u, hu_reach, huy⟩ := (minimalSeparator_adj_both G hS hy).2
    obtain ⟨v, hv_reach, hvx⟩ := (minimalSeparator_adj_both G hS hx).2
    have huCb : u ∈ C_b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_reach⟩
    have hvCb : v ∈ C_b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_reach⟩
    have huv_S : ReachAvoiding G S u v :=
      reachAvoiding_trans G (reachAvoiding_symm G hu_reach) hv_reach
    rcases huv_S with ⟨l, hl, hh, hlast, hS_l, hc⟩
    refine ⟨u, v, huCb, hvCb, huy.symm, hvx, l, hl, hh, hlast, fun z hz => ?_, hc⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      reachAvoiding_mem_of_path G hu_reach hh hS_l hc z hz⟩
  obtain ⟨m₁, p, hm₁, hp0, hplast, hp_inj, hp_int, hp_no, hp_step⟩ :=
    exists_induced_path_in G hxy hnot hxCa hyCa h_reach_Ca
  obtain ⟨m₂, q, hm₂, hq0, hqlast, hq_inj, hq_int, hq_no, hq_step⟩ :=
    exists_induced_path_in G hxy.symm (fun h => hnot h.symm) hyCb hxCb h_reach_Cb
  have hk4 : 4 ≤ m₁ + m₂ + 2 := by omega
  let c : Fin (m₁ + m₂ + 2) → V := fun i =>
    if hi : i.1 < m₁ + 1 then p ⟨i.1, by omega⟩
    else q ⟨i.1 - (m₁ + 1), by omega⟩
  have hc_inj : Function.Injective c := by
    intro i j hij
    by_cases hi : i.1 < m₁ + 1 <;> by_cases hj : j.1 < m₁ + 1
    · simp only [c, hi, ↓reduceDIte, hj] at hij
      exact Fin.ext (Fin.mk.inj (hp_inj hij))
    · simp only [c, hi, ↓reduceDIte, hj] at hij
      by_cases hi0 : i.1 = 0
      · have hpi : p ⟨i.1, by omega⟩ = x := by rw [← hp0]; congr 1; exact Fin.ext hi0
        rw [hpi] at hij
        by_cases hj1 : j.1 = m₁ + 1
        · have hqj : q ⟨j.1 - (m₁ + 1), by omega⟩ = y := by
            rw [← hq0]; congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
          exact absurd (hij.trans hqj) hxy
        · have hjC : q ⟨j.1 - (m₁ + 1), by omega⟩ ∈ C_b :=
            hq_int _ (by dsimp only; omega) (by dsimp only; omega)
          exact absurd (hij ▸ hjC) hxCb
      · have hiC : p ⟨i.1, by omega⟩ ∈ C_a :=
          hp_int _ (by dsimp only; omega) (by dsimp only; omega)
        by_cases hj1 : j.1 = m₁ + 1
        · have hqj : q ⟨j.1 - (m₁ + 1), by omega⟩ = y := by
            rw [← hq0]; congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
          exact absurd ((hij.trans hqj) ▸ hiC) hyCa
        · have hjC : q ⟨j.1 - (m₁ + 1), by omega⟩ ∈ C_b :=
            hq_int _ (by dsimp only; omega) (by dsimp only; omega)
          exact absurd (hij ▸ hiC) (Finset.disjoint_left.mp hCa_Cb_disj |>.mt (not_not.mpr hjC))
    · simp only [c, hi, ↓reduceDIte, hj] at hij
      by_cases hj0 : j.1 = 0
      · have hpj : p ⟨j.1, by omega⟩ = x := by rw [← hp0]; congr 1; exact Fin.ext hj0
        rw [hpj] at hij
        by_cases hi1 : i.1 = m₁ + 1
        · have hqi : q ⟨i.1 - (m₁ + 1), by omega⟩ = y := by
            rw [← hq0]; congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
          exact absurd (hij.symm.trans hqi) hxy
        · have hiC : q ⟨i.1 - (m₁ + 1), by omega⟩ ∈ C_b :=
            hq_int _ (by dsimp only; omega) (by dsimp only; omega)
          exact absurd (hij.symm ▸ hiC) hxCb
      · have hjC : p ⟨j.1, by omega⟩ ∈ C_a :=
          hp_int _ (by dsimp only; omega) (by dsimp only; omega)
        by_cases hi1 : i.1 = m₁ + 1
        · have hqi : q ⟨i.1 - (m₁ + 1), by omega⟩ = y := by
            rw [← hq0]; congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
          exact absurd ((hij.symm.trans hqi) ▸ hjC) hyCa
        · have hiC : q ⟨i.1 - (m₁ + 1), by omega⟩ ∈ C_b :=
            hq_int _ (by dsimp only; omega) (by dsimp only; omega)
          exact absurd (hij.symm ▸ hjC) (Finset.disjoint_left.mp hCa_Cb_disj |>.mt (not_not.mpr hiC))
    · simp only [c, hi, ↓reduceDIte, hj] at hij
      have h_eq := Fin.mk.inj (hq_inj hij)
      exact Fin.ext (by omega)
  have hc_adj : ∀ i : Fin (m₁ + m₂ + 2), G.Adj (c i) (c (i + 1)) := by
    intro i
    have hk1 : (1 : Fin (m₁ + m₂ + 2)).1 = 1 := by
      rw [Fin.val_one' (m₁ + m₂ + 2), Nat.mod_eq_of_lt (by omega)]
    have h_mod : (i + 1).1 = (i.1 + 1) % (m₁ + m₂ + 2) := by
      rw [Fin.val_add, hk1]
    by_cases hi_last : i.1 = m₁ + m₂ + 1
    · have hi1 : ¬ i.1 < m₁ + 1 := by omega
      have hi_next : (i + 1).1 = 0 := by rw [h_mod, hi_last]; simp
      have hi2 : (i + 1).1 < m₁ + 1 := by omega
      simp only [c, hi1, ↓reduceDIte, hi2]
      have h_q : q ⟨i.1 - (m₁ + 1), by omega⟩ = q ⟨m₂, by omega⟩ := by
        congr 1; exact Fin.ext (by dsimp only; omega)
      have h_p0 : p ⟨(i + 1).1, by omega⟩ = x := by
        rw [← hp0]; congr 1; exact Fin.ext (by simp only [Fin.val_zero]; exact hi_next)
      rw [h_q, h_p0, ← hqlast]
      exact hq_step ⟨m₂, by omega⟩
    · have h_next : (i + 1).1 = i.1 + 1 := by
        rw [h_mod, Nat.mod_eq_of_lt (by omega)]
      by_cases hi1 : i.1 < m₁
      · have hi2 : (i + 1).1 < m₁ + 1 := by omega
        simp only [c, show i.1 < m₁ + 1 by omega, ↓reduceDIte, hi2]
        have h_step := hp_step ⟨i.1, by omega⟩
        convert h_step using 2; exact Fin.ext h_next
      · by_cases hi_mid : i.1 = m₁
        · have hi1' : i.1 < m₁ + 1 := by omega
          have hi2 : ¬ (i + 1).1 < m₁ + 1 := by omega
          simp only [c, hi1', ↓reduceDIte, hi2]
          have h_q0 : q ⟨(i + 1).1 - (m₁ + 1), by omega⟩ = y := by
            rw [← hq0]; congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
          rw [h_q0, ← hplast]
          have h_step := hp_step ⟨m₁, by omega⟩
          convert h_step using 2; exact Fin.ext (by omega)
        · have hi1' : ¬ i.1 < m₁ + 1 := by omega
          have hi2 : ¬ (i + 1).1 < m₁ + 1 := by omega
          simp only [c, hi1', ↓reduceDIte, hi2]
          have h_step := hq_step ⟨i.1 - (m₁ + 1), by omega⟩
          convert h_step using 2; exact Fin.ext (by dsimp only; omega)
  obtain ⟨i, j, hij, hi1, hj1, hadj⟩ := hG (m₁ + m₂ + 2) hk4 c hc_inj hc_adj
  have h_no_cross : ∀ a_idx b_idx : Fin (m₁ + m₂ + 2),
      0 < a_idx.1 → a_idx.1 < m₁ + 1 → m₁ + 1 < b_idx.1 → ¬ G.Adj (c a_idx) (c b_idx) := by
    intro a_idx b_idx ha0 ha1 hb1 h_ab
    have ha_mem : c a_idx ∈ C_a := by
      simp only [c, show a_idx.1 < m₁ + 1 by omega, ↓reduceDIte]
      exact hp_int _ ha0 ha1
    have hb_mem : c b_idx ∈ C_b := by
      simp only [c, show ¬ b_idx.1 < m₁ + 1 by omega, ↓reduceDIte]
      exact hq_int _ (by dsimp only; omega) (by dsimp only; omega)
    have h_ra := (Finset.mem_filter.mp ha_mem).2
    have h_rb := (Finset.mem_filter.mp hb_mem).2
    have h_nb : c b_idx ∉ S := reachAvoiding_not_mem_right G h_rb
    exact hS.1.2.2 (reachAvoiding_trans G (reachAvoiding_adj_step G h_ra h_nb h_ab) (reachAvoiding_symm G h_rb))
  have h_in_p : ∀ u v : Fin (m₁ + m₂ + 2), u.1 ≤ m₁ + 1 → v.1 ≤ m₁ + 1 → G.Adj (c u) (c v) →
      (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) := by
    intro u v hu hv h_uv
    let u' : Fin (m₁ + 2) := ⟨u.1, by omega⟩
    let v' : Fin (m₁ + 2) := ⟨v.1, by omega⟩
    have hcu : c u = p u' := by
      by_cases hu1 : u.1 < m₁ + 1
      · simp [c, show u.1 ≤ m₁ by omega, u']
      · have hu_eq : u.1 = m₁ + 1 := by omega
        simp only [c, hu1, ↓reduceDIte]
        have h1 : q ⟨u.1 - (m₁ + 1), by omega⟩ = y := by
          rw [← hq0]; congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
        have h2 : p u' = y := by rw [← hplast]; congr 1; exact Fin.ext hu_eq
        exact h1.trans h2.symm
    have hcv : c v = p v' := by
      by_cases hv1 : v.1 < m₁ + 1
      · simp [c, show v.1 ≤ m₁ by omega, v']
      · have hv_eq : v.1 = m₁ + 1 := by omega
        simp only [c, hv1, ↓reduceDIte]
        have h1 : q ⟨v.1 - (m₁ + 1), by omega⟩ = y := by
          rw [← hq0]; congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
        have h2 : p v' = y := by rw [← hplast]; congr 1; exact Fin.ext hv_eq
        exact h1.trans h2.symm
    rw [hcu, hcv] at h_uv
    exact hp_no u' v' h_uv
  have h_in_q : ∀ u v : Fin (m₁ + m₂ + 2), (m₁ + 1 ≤ u.1 ∨ u.1 = 0) → (m₁ + 1 ≤ v.1 ∨ v.1 = 0) →
      G.Adj (c u) (c v) →
      let uq := if u.1 = 0 then m₂ + 1 else u.1 - (m₁ + 1)
      let vq := if v.1 = 0 then m₂ + 1 else v.1 - (m₁ + 1)
      (uq + 1 = vq ∨ vq + 1 = uq) := by
    intro u v hu hv h_uv uq vq
    let u' : Fin (m₂ + 2) := ⟨uq, by
      rcases hu with h | h
      · simp [uq, show u.1 ≠ 0 by omega]; omega
      · simp [uq, h]⟩
    let v' : Fin (m₂ + 2) := ⟨vq, by
      rcases hv with h | h
      · simp [vq, show v.1 ≠ 0 by omega]; omega
      · simp [vq, h]⟩
    have hcu : c u = q u' := by
      rcases hu with h | h
      · have hu1 : ¬ u.1 < m₁ + 1 := by omega
        have hu0 : u.1 ≠ 0 := by omega
        simp [c, show ¬ u.1 ≤ m₁ by omega, u', uq, hu0]
      · simp only [c, h, show 0 < m₁ + 1 by omega, ↓reduceDIte]
        have h1 : p ⟨0, by omega⟩ = x := hp0
        have h2 : q u' = x := by rw [← hqlast]; congr 1; exact Fin.ext (by simp [u', uq, h])
        exact h1.trans h2.symm
    have hcv : c v = q v' := by
      rcases hv with h | h
      · have hv1 : ¬ v.1 < m₁ + 1 := by omega
        have hv0 : v.1 ≠ 0 := by omega
        simp [c, show ¬ v.1 ≤ m₁ by omega, v', vq, hv0]
      · simp only [c, h, show 0 < m₁ + 1 by omega, ↓reduceDIte]
        have h1 : p ⟨0, by omega⟩ = x := hp0
        have h2 : q v' = x := by rw [← hqlast]; congr 1; exact Fin.ext (by simp [v', vq, h])
        exact h1.trans h2.symm
    rw [hcu, hcv] at h_uv
    exact hq_no u' v' h_uv
  have hi_ne_j : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hk1 : (1 : Fin (m₁ + m₂ + 2)).1 = 1 := by
    rw [Fin.val_one' (m₁ + m₂ + 2), Nat.mod_eq_of_lt (by omega)]
  have hi1_ne_j : (i.1 + 1) % (m₁ + m₂ + 2) ≠ j.1 := fun h => hi1 (Fin.ext (by
    rw [Fin.val_add, hk1]; exact h))
  have hj1_ne_i : (j.1 + 1) % (m₁ + m₂ + 2) ≠ i.1 := fun h => hj1 (Fin.ext (by
    rw [Fin.val_add, hk1]; exact h))
  by_cases hi_le : i.1 ≤ m₁ + 1 <;> by_cases hj_le : j.1 ≤ m₁ + 1
  · have := h_in_p i j hi_le hj_le hadj
    rcases this with h | h
    · exact hi1_ne_j (by rw [Nat.mod_eq_of_lt (by omega)]; exact h)
    · exact hj1_ne_i (by rw [Nat.mod_eq_of_lt (by omega)]; exact h)
  · by_cases hi0 : i.1 = 0
    · have := h_in_q i j (Or.inr hi0) (Or.inl (by omega)) hadj
      simp only [hi0, ↓reduceIte, show j.1 ≠ 0 by omega] at this
      rcases this with h | h
      · omega
      · exact hj1_ne_i (by
          have hj_last : j.1 = m₁ + m₂ + 1 := by omega
          have h_mod0 : (m₁ + m₂ + 1 + 1) % (m₁ + m₂ + 2) = 0 := by
            rw [show m₁ + m₂ + 1 + 1 = m₁ + m₂ + 2 by omega, Nat.mod_self]
          rw [hj_last, h_mod0]; exact hi0.symm)
    · by_cases him : i.1 = m₁ + 1
      · have := h_in_q i j (Or.inl (by omega)) (Or.inl (by omega)) hadj
        simp only [show i.1 ≠ 0 by omega, ↓reduceIte, show j.1 ≠ 0 by omega] at this
        rcases this with h | h
        · exact hi1_ne_j (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        · omega
      · exact h_no_cross i j (by omega) (by omega) (by omega) hadj
  · by_cases hj0 : j.1 = 0
    · have := h_in_q i j (Or.inl (by omega)) (Or.inr hj0) hadj
      simp only [show i.1 ≠ 0 by omega, ↓reduceIte, hj0] at this
      rcases this with h | h
      · exact hi1_ne_j (by
          have hi_last : i.1 = m₁ + m₂ + 1 := by omega
          have h_mod0 : (m₁ + m₂ + 1 + 1) % (m₁ + m₂ + 2) = 0 := by
            rw [show m₁ + m₂ + 1 + 1 = m₁ + m₂ + 2 by omega, Nat.mod_self]
          rw [hi_last, h_mod0]; exact hj0.symm)
      · omega
    · by_cases hjm : j.1 = m₁ + 1
      · have := h_in_q i j (Or.inl (by omega)) (Or.inl (by omega)) hadj
        simp only [show i.1 ≠ 0 by omega, ↓reduceIte, show j.1 ≠ 0 by omega] at this
        rcases this with h | h
        · omega
        · exact hj1_ne_i (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      · exact h_no_cross j i (by omega) (by omega) (by omega) hadj.symm
  · have := h_in_q i j (Or.inl (by omega)) (Or.inl (by omega)) hadj
    simp only [show i.1 ≠ 0 by omega, ↓reduceIte, show j.1 ≠ 0 by omega] at this
    rcases this with h | h
    · exact hi1_ne_j (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · exact hj1_ne_i (by rw [Nat.mod_eq_of_lt (by omega)]; omega)

private lemma two_nonadj_simplicial_aux :
    ∀ (N : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V ≤ N → IsChordal G → (∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) →
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ IsSimplicial G u ∧ IsSimplicial G v := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V _ _ G hcard hG ⟨a, b, hab, hnot⟩
    classical
    obtain ⟨S, hS⟩ := exists_minimalSeparator G hab hnot
    have hS_clique := minimal_separator_clique G hG hS
    let C_a := Finset.univ.filter (fun u => ReachAvoiding G S a u)
    let C_b := Finset.univ.filter (fun v => ReachAvoiding G S b v)
    have haCa : a ∈ C_a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, reachAvoiding_refl G hS.1.1⟩
    have hbCb : b ∈ C_b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, reachAvoiding_refl G hS.1.2.1⟩
    have hCa_Cb_disj : Disjoint C_a C_b := by
      rw [Finset.disjoint_left]
      intro w hwa hwb
      exact hS.1.2.2 (reachAvoiding_trans G (Finset.mem_filter.mp hwa).2
        (reachAvoiding_symm G (Finset.mem_filter.mp hwb).2))
    have hb_not_CaS : b ∉ C_a ∪ S := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp hCa_Cb_disj h1 hbCb
      · exact hS.1.2.1 h2
    have ha_not_CbS : a ∉ C_b ∪ S := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp hCa_Cb_disj haCa h1
      · exact hS.1.1 h2
    have h_Ca_nbr : ∀ u ∈ C_a, ∀ w : V, G.Adj u w → w ∈ C_a ∪ S := by
      intro u hu w hadj
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ hwS
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          reachAvoiding_adj_step G (Finset.mem_filter.mp hu).2 hwS hadj⟩)
    have h_Cb_nbr : ∀ v ∈ C_b, ∀ w : V, G.Adj v w → w ∈ C_b ∪ S := by
      intro v hv w hadj
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ hwS
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          reachAvoiding_adj_step G (Finset.mem_filter.mp hv).2 hwS hadj⟩)
    have h_exists_Ca : ∃ u ∈ C_a, IsSimplicial G u := by
      let V_a := {v : V // v ∈ C_a ∪ S}
      let G_a := inducePred G (fun v => v ∈ C_a ∪ S)
      have hcard_a : Fintype.card V_a < Fintype.card V := by
        rw [Fintype.card_subtype]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
          have : b ∈ (Finset.univ : Finset V) := Finset.mem_univ b
          rw [← h] at this
          exact hb_not_CaS (Finset.mem_filter.mp this).2⟩)
      by_cases h_comp_a : ∃ x y : V_a, x ≠ y ∧ ¬ G_a.Adj x y
      · obtain ⟨x, y, hxy, hnot_xy, hx_simp, hy_simp⟩ :=
          ih (Fintype.card V_a) (by omega) V_a G_a le_rfl (isChordal_inducePred G hG) h_comp_a
        by_cases hxS : x.1 ∈ S
        · by_cases hyS : y.1 ∈ S
          · exact absurd (hS_clique x.1 hxS y.1 hyS (fun h => hxy (Subtype.ext h))) hnot_xy
          · have hyCa : y.1 ∈ C_a := by
              rcases Finset.mem_union.mp y.2 with h | h
              · exact h
              · exact absurd h hyS
            refine ⟨y.1, hyCa, fun w₁ w₂ hw₁ hw₂ hw₁₂ => ?_⟩
            have hw₁_mem := h_Ca_nbr y.1 hyCa w₁ hw₁
            have hw₂_mem := h_Ca_nbr y.1 hyCa w₂ hw₂
            exact hy_simp ⟨w₁, hw₁_mem⟩ ⟨w₂, hw₂_mem⟩ hw₁ hw₂ (fun h => hw₁₂ (congrArg Subtype.val h))
        · have hxCa : x.1 ∈ C_a := by
            rcases Finset.mem_union.mp x.2 with h | h
            · exact h
            · exact absurd h hxS
          refine ⟨x.1, hxCa, fun w₁ w₂ hw₁ hw₂ hw₁₂ => ?_⟩
          have hw₁_mem := h_Ca_nbr x.1 hxCa w₁ hw₁
          have hw₂_mem := h_Ca_nbr x.1 hxCa w₂ hw₂
          exact hx_simp ⟨w₁, hw₁_mem⟩ ⟨w₂, hw₂_mem⟩ hw₁ hw₂ (fun h => hw₁₂ (congrArg Subtype.val h))
      · push Not at h_comp_a
        refine ⟨a, haCa, fun w₁ w₂ hw₁ hw₂ hw₁₂ => ?_⟩
        have hw₁_mem := h_Ca_nbr a haCa w₁ hw₁
        have hw₂_mem := h_Ca_nbr a haCa w₂ hw₂
        exact h_comp_a ⟨w₁, hw₁_mem⟩ ⟨w₂, hw₂_mem⟩ (fun h => hw₁₂ (congrArg Subtype.val h))
    have h_exists_Cb : ∃ v ∈ C_b, IsSimplicial G v := by
      let V_b := {v : V // v ∈ C_b ∪ S}
      let G_b := inducePred G (fun v => v ∈ C_b ∪ S)
      have hcard_b : Fintype.card V_b < Fintype.card V := by
        rw [Fintype.card_subtype]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
          have : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
          rw [← h] at this
          exact ha_not_CbS (Finset.mem_filter.mp this).2⟩)
      by_cases h_comp_b : ∃ x y : V_b, x ≠ y ∧ ¬ G_b.Adj x y
      · obtain ⟨x, y, hxy, hnot_xy, hx_simp, hy_simp⟩ :=
          ih (Fintype.card V_b) (by omega) V_b G_b le_rfl (isChordal_inducePred G hG) h_comp_b
        by_cases hxS : x.1 ∈ S
        · by_cases hyS : y.1 ∈ S
          · exact absurd (hS_clique x.1 hxS y.1 hyS (fun h => hxy (Subtype.ext h))) hnot_xy
          · have hyCb : y.1 ∈ C_b := by
              rcases Finset.mem_union.mp y.2 with h | h
              · exact h
              · exact absurd h hyS
            refine ⟨y.1, hyCb, fun w₁ w₂ hw₁ hw₂ hw₁₂ => ?_⟩
            have hw₁_mem := h_Cb_nbr y.1 hyCb w₁ hw₁
            have hw₂_mem := h_Cb_nbr y.1 hyCb w₂ hw₂
            exact hy_simp ⟨w₁, hw₁_mem⟩ ⟨w₂, hw₂_mem⟩ hw₁ hw₂ (fun h => hw₁₂ (congrArg Subtype.val h))
        · have hxCb : x.1 ∈ C_b := by
            rcases Finset.mem_union.mp x.2 with h | h
            · exact h
            · exact absurd h hxS
          refine ⟨x.1, hxCb, fun w₁ w₂ hw₁ hw₂ hw₁₂ => ?_⟩
          have hw₁_mem := h_Cb_nbr x.1 hxCb w₁ hw₁
          have hw₂_mem := h_Cb_nbr x.1 hxCb w₂ hw₂
          exact hx_simp ⟨w₁, hw₁_mem⟩ ⟨w₂, hw₂_mem⟩ hw₁ hw₂ (fun h => hw₁₂ (congrArg Subtype.val h))
      · push Not at h_comp_b
        refine ⟨b, hbCb, fun w₁ w₂ hw₁ hw₂ hw₁₂ => ?_⟩
        have hw₁_mem := h_Cb_nbr b hbCb w₁ hw₁
        have hw₂_mem := h_Cb_nbr b hbCb w₂ hw₂
        exact h_comp_b ⟨w₁, hw₁_mem⟩ ⟨w₂, hw₂_mem⟩ (fun h => hw₁₂ (congrArg Subtype.val h))
    obtain ⟨u, huCa, hu_simp⟩ := h_exists_Ca
    obtain ⟨v, hvCb, hv_simp⟩ := h_exists_Cb
    refine ⟨u, v, fun h => Finset.disjoint_left.mp hCa_Cb_disj huCa (h ▸ hvCb), ?_, hu_simp, hv_simp⟩
    intro hadj
    have hv_mem := h_Ca_nbr u huCa v hadj
    rcases Finset.mem_union.mp hv_mem with hvCa | hvS
    · exact Finset.disjoint_left.mp hCa_Cb_disj hvCa hvCb
    · exact reachAvoiding_not_mem_right G (Finset.mem_filter.mp hvCb).2 hvS

/-- **Dirac's Two Non-Adjacent Simplicial Vertices Lemma**: Every non-complete chordal graph `G`
has two non-adjacent simplicial vertices. -/
theorem two_nonadj_simplicial (hG : IsChordal G) (h_noncomp : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ IsSimplicial G u ∧ IsSimplicial G v :=
  two_nonadj_simplicial_aux (Fintype.card V) V G le_rfl hG h_noncomp

private lemma hasPEO_of_isChordal_aux :
    ∀ (N : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V ≤ N → IsChordal G → HasPEO G := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V _ _ G hcard hG
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · refine ⟨(Fintype.equivFinOfCardEq rfl).symm, fun i => False.elim (Nat.not_lt_zero i.1 (h0 ▸ i.2))⟩
    · have h_simp : ∃ v : V, IsSimplicial G v := by
        by_cases h_nc : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b
        · obtain ⟨u, _, _, _, hu, _⟩ := two_nonadj_simplicial G hG h_nc
          exact ⟨u, hu⟩
        · push Not at h_nc
          obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
          exact ⟨v, fun u w _ _ huw => h_nc u w huw⟩
      obtain ⟨v, hv_simp⟩ := h_simp
      let V' := {x : V // x ≠ v}
      let G' := inducePred G (fun x => x ≠ v)
      have hcard' : Fintype.card V' = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      obtain ⟨σ', hσ'⟩ := ih (Fintype.card V') (by omega) V' G' le_rfl (isChordal_inducePred G hG)
      have h_eq_card : Fintype.card V = Fintype.card V' + 1 := by omega
      let σ0 : Fin (Fintype.card V' + 1) ≃ V := {
        toFun := Fin.cases v (fun i => (σ' i).1)
        invFun := fun x => if hx : x = v then 0 else (σ'.symm ⟨x, hx⟩).succ
        left_inv := fun i => by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            have hne : (σ' j).1 ≠ v := (σ' j).2
            simp [hne]
        right_inv := fun x => by
          by_cases hx : x = v
          · simp [hx]
          · simp [hx]
      }
      let σ : Fin (Fintype.card V) ≃ V := (Fin.castOrderIso h_eq_card).toEquiv.trans σ0
      refine ⟨σ, fun i j k hij hik hjk h_ij h_ik => ?_⟩
      let i' := Fin.cast h_eq_card i
      let j' := Fin.cast h_eq_card j
      let k' := Fin.cast h_eq_card k
      have hi'_lt_j' : i' < j' := hij
      have hi'_lt_k' : i' < k' := hik
      have hj'_ne_k' : j' ≠ k' := fun h => hjk (Fin.ext (by simpa [j', k'] using congrArg Fin.val h))
      rcases Fin.eq_zero_or_eq_succ i' with hi0 | ⟨i₀, hi₀⟩
      · have hσi : σ i = v := by simp [σ, σ0, i', hi0]
        rw [hσi] at h_ij h_ik
        exact hv_simp (σ j) (σ k) h_ij h_ik (fun h => hjk (σ.injective h))
      · obtain ⟨j₀, hj₀⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hi'_lt_j')
        obtain ⟨k₀, hk₀⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hi'_lt_k')
        have hi_val : σ i = (σ' i₀).1 := by
          change σ0 i' = _
          simp [σ0, hi₀]
        have hj_val : σ j = (σ' j₀).1 := by
          change σ0 j' = _
          simp [σ0, hj₀]
        have hk_val : σ k = (σ' k₀).1 := by
          change σ0 k' = _
          simp [σ0, hk₀]
        rw [hi_val, hj_val] at h_ij
        rw [hi_val, hk_val] at h_ik
        rw [hj_val, hk_val]
        have hi0_j0 : i₀ < j₀ := by
          have : i₀.succ < j₀.succ := by rw [← hi₀, ← hj₀]; exact hi'_lt_j'
          exact Fin.succ_lt_succ_iff.mp this
        have hi0_k0 : i₀ < k₀ := by
          have : i₀.succ < k₀.succ := by rw [← hi₀, ← hk₀]; exact hi'_lt_k'
          exact Fin.succ_lt_succ_iff.mp this
        have hj0_k0 : j₀ ≠ k₀ := by
          intro h; apply hj'_ne_k'; rw [hj₀, hk₀, h]
        exact hσ' i₀ j₀ k₀ hi0_j0 hi0_k0 hj0_k0 h_ij h_ik

/-- **Dirac's Theorem on Chordal Graphs**: A finite simple graph `G` is chordal if and only if
it admits a perfect elimination ordering (`IsChordal G ↔ HasPEO G`). -/
theorem dirac_chordal_iff_peo : IsChordal G ↔ HasPEO G := by
  constructor
  · intro hG
    exact hasPEO_of_isChordal_aux (Fintype.card V) V G le_rfl hG
  · rintro ⟨σ, hσ⟩ k hk c hc_inj hc_adj
    let : NeZero k := ⟨Nat.ne_of_gt (by omega)⟩
    have hk_pos : 0 < k := by omega
    let : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin k => (σ.symm (c i)).1)
      Finset.univ_nonempty
    let j : Fin k := i₀ - 1
    let l : Fin k := i₀ + 1
    have hj_ne_i : j ≠ i₀ := by
      intro h
      have h1 : (1 : Fin k) = 0 := by
        calc (1 : Fin k) = i₀ - (i₀ - 1) := by abel
          _ = i₀ - i₀ := by rw [← show j = i₀ - 1 from rfl, h]
          _ = 0 := sub_self i₀
      have h1_val : (1 : Fin k).1 = 0 := congrArg Fin.val h1
      have hk1 : (1 : Fin k).1 = 1 % k := Fin.val_one' k
      rw [Nat.mod_eq_of_lt (by omega)] at hk1
      omega
    have hl_ne_i : l ≠ i₀ := by
      intro h
      have h1 : (1 : Fin k) = 0 := by
        calc (1 : Fin k) = (i₀ + 1) - i₀ := by abel
          _ = 0 := by rw [← show l = i₀ + 1 from rfl, h, sub_self]
      have h1_val : (1 : Fin k).1 = 0 := congrArg Fin.val h1
      have hk1 : (1 : Fin k).1 = 1 % k := Fin.val_one' k
      rw [Nat.mod_eq_of_lt (by omega)] at hk1
      omega
    have hj_ne_l : j ≠ l := by
      intro h
      have h2 : (2 : Fin k) = 0 := by
        calc (2 : Fin k) = (1 : Fin k) + 1 := Fin.ext (by
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
                Nat.mod_eq_of_lt (by omega : 2 < k)])
          _ = (i₀ + 1) - (i₀ - 1) := by abel
          _ = 0 := by rw [← show j = i₀ - 1 from rfl, ← show l = i₀ + 1 from rfl, h, sub_self]
      have h2_val : (2 : Fin k).1 = 0 := congrArg Fin.val h2
      have hk2 : (2 : Fin k).1 = 2 % k := rfl
      rw [hk2, Nat.mod_eq_of_lt (by omega)] at h2_val
      omega
    have hj1_ne_l : j + 1 ≠ l := by
      intro h
      have : j + 1 = i₀ := sub_add_cancel i₀ 1
      exact hl_ne_i (h.symm.trans this)
    have hl1_ne_j : l + 1 ≠ j := by
      intro h
      have h3 : (3 : Fin k) = 0 := by
        calc (3 : Fin k) = (1 : Fin k) + 1 + 1 := Fin.ext (by
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
                Nat.mod_eq_of_lt (by omega : 2 < k),
                Nat.mod_eq_of_lt (by omega : 3 < k)])
          _ = (i₀ + 1 + 1) - (i₀ - 1) := by abel
          _ = 0 := by rw [← show l = i₀ + 1 from rfl, ← show j = i₀ - 1 from rfl, h, sub_self]
      have h3_val : (3 : Fin k).1 = 0 := congrArg Fin.val h3
      have hk3 : (3 : Fin k).1 = 3 % k := rfl
      rw [hk3, Nat.mod_eq_of_lt (by omega)] at h3_val
      omega
    have hi_lt_j : σ.symm (c i₀) < σ.symm (c j) := by
      have hle := hi₀_min j (Finset.mem_univ j)
      have hne : σ.symm (c i₀) ≠ σ.symm (c j) := fun h => hj_ne_i (hc_inj (σ.symm.injective h)).symm
      exact lt_of_le_of_ne hle hne
    have hi_lt_l : σ.symm (c i₀) < σ.symm (c l) := by
      have hle := hi₀_min l (Finset.mem_univ l)
      have hne : σ.symm (c i₀) ≠ σ.symm (c l) := fun h => hl_ne_i (hc_inj (σ.symm.injective h)).symm
      exact lt_of_le_of_ne hle hne
    have h_ij : G.Adj (σ (σ.symm (c i₀))) (σ (σ.symm (c j))) := by
      simp only [Equiv.apply_symm_apply]
      have h_step := hc_adj j
      have : j + 1 = i₀ := sub_add_cancel i₀ 1
      rw [this] at h_step
      exact h_step.symm
    have h_il : G.Adj (σ (σ.symm (c i₀))) (σ (σ.symm (c l))) := by
      simp only [Equiv.apply_symm_apply]
      exact hc_adj i₀
    have h_jl := hσ (σ.symm (c i₀)) (σ.symm (c j)) (σ.symm (c l)) hi_lt_j hi_lt_l
      (fun h => hj_ne_l (hc_inj (σ.symm.injective h))) h_ij h_il
    simp only [Equiv.apply_symm_apply] at h_jl
    exact ⟨j, l, hj_ne_l, hj1_ne_l, hl1_ne_j, h_jl⟩

end DiracLemmaAndTheorem

end

end ChordalDirac
