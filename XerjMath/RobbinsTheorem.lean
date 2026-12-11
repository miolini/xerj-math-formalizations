module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Logic.Relation

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Robbins's theorem (strongly connected orientations of bridgeless graphs)

This file formalizes **Robbins's theorem** (`Q7341043`): a finite simple graph `G` admits a
strongly connected orientation if and only if `G` is connected and bridgeless (removing any single
edge leaves `G` connected).

## Proof outline

* **Necessity (`robbins_necessity`)**: If `D` is a strongly connected orientation of `G`, then for
  any edge `s(u, v)` of `G` with `D u v` (so `¬D v u`), induction along any directed walk from `v`
  to `u` in `D` shows that `v` reaches `u` in `G.deleteEdges {s(u, v)}`, hence every edge of `G`
  has its endpoints connected in `G.deleteEdges {s(u, v)}`.
* **Sufficiency (`robbins_sufficiency`)**: Ear-growth induction on the cardinality of a nonempty
  subset `S : Finset V` carrying a strongly connected antisymmetric partial orientation `D` with
  all oriented edges inside `S`. While `S ≠ Finset.univ`, pick an edge `u - w` with `u ∈ S`,
  `w ∉ S`; since `G.deleteEdges {s(u, w)}` is connected, take a simple path from `w` to `u` in
  `G.deleteEdges {s(u, w)}` and truncate it at its first vertex `v ∈ S`. Orienting the ear
  `u → w → ⋯ → v` strictly enlarges `S` while maintaining strong connectivity and antisymmetry.
  Once `S = Finset.univ`, orient any remaining unoriented edges arbitrarily.

## Main definitions and results

* `RobbinsTheorem.IsOrientation`: `D : V → V → Prop` orients each edge of `G` in exactly one
  direction and has no edges outside `G`.
* `RobbinsTheorem.IsStronglyConnected`: every vertex can reach every other vertex via directed
  steps in `D` (`∀ u v, Relation.ReflTransGen D u v`).
* `RobbinsTheorem.IsBridgeless`: `G` is connected and deleting any single edge leaves `G`
  connected (`G.Connected ∧ ∀ e : Sym2 V, (G.deleteEdges {e}).Connected`).
* `RobbinsTheorem.robbins_necessity`: existence of a strongly connected orientation implies
  `IsBridgeless G`.
* `RobbinsTheorem.robbins_sufficiency`: for finite `V`, `IsBridgeless G` implies existence of a
  strongly connected orientation of `G`.
* `RobbinsTheorem.robbins_theorem`: full `↔` characterization for finite `V`.
-/

open Classical

public section

namespace RobbinsTheorem

/-- `D : V → V → Prop` is an orientation of `G : SimpleGraph V` if every directed edge of `D`
is an edge of `G`, and every edge of `G` is oriented in exactly one direction. -/
def IsOrientation {V : Type*} (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ u v, D u v → G.Adj u v) ∧
  (∀ u v, G.Adj u v → (D u v ∧ ¬D v u) ∨ (D v u ∧ ¬D u v))

/-- A directed relation `D : V → V → Prop` is strongly connected if every vertex can reach every
other vertex by a directed walk. -/
def IsStronglyConnected {V : Type*} (D : V → V → Prop) : Prop :=
  ∀ u v : V, Relation.ReflTransGen D u v

/-- A graph `G` is bridgeless (2-edge-connected) if it is connected and deleting any single edge
leaves it connected. -/
def IsBridgeless {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ e : Sym2 V, (G.deleteEdges {e}).Connected

section Necessity

/-- If `D` is an orientation of `G` with `D u v` (so `¬D v u`), then any vertex `x` that can reach
`u` in `D` is reachable to `u` in `G.deleteEdges {s(u, v)}`. -/
private theorem reachable_deleteEdge_of_dir {V : Type*} {G : SimpleGraph V} {D : V → V → Prop}
    (hD : IsOrientation G D) {u v : V} (hnvu : ¬D v u) {x : V}
    (h : Relation.ReflTransGen D x u) :
    (G.deleteEdges {s(u, v)}).Reachable x u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact SimpleGraph.Reachable.refl u
  | @head a b hxy _ ih =>
    by_cases hau : a = u
    · subst hau; exact SimpleGraph.Reachable.refl a
    · have hadj : G.Adj a b := hD.1 a b hxy
      have hne : s(a, b) ≠ s(u, v) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hau rfl
        · exact hnvu hxy
      have hadj' : (G.deleteEdges {s(u, v)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj, by simpa using hne⟩
      exact hadj'.reachable.trans ih

/-- **Necessity of Robbins's theorem**: if a nonempty graph `G` admits a strongly connected
orientation `D`, then `G` is connected and bridgeless. -/
theorem robbins_necessity {V : Type*} [Nonempty V] {G : SimpleGraph V} {D : V → V → Prop}
    (hD : IsOrientation G D) (hsc : IsStronglyConnected D) :
    IsBridgeless G := by
  have hconn : G.Connected := by
    refine ⟨fun x y => ?_⟩
    have h := hsc x y
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact SimpleGraph.Reachable.refl y
    | head hxy _ ih => exact (hD.1 _ _ hxy).reachable.trans ih
  refine ⟨hconn, fun e => ?_⟩
  refine ⟨fun x y => ?_⟩
  -- Every walk in G from x to y can be lifted to G.deleteEdges {e} once endpoints of e are reachable
  rcases e with ⟨u, v⟩
  by_cases huv : G.Adj u v
  · have huv_reach : (G.deleteEdges {s(u, v)}).Reachable u v := by
      rcases hD.2 u v huv with ⟨_, hnvu⟩ | ⟨_, hnuv⟩
      · exact (reachable_deleteEdge_of_dir hD hnvu (hsc v u)).symm
      · have hsym : s(u, v) = s(v, u) := Sym2.eq_swap
        rw [hsym]
        exact reachable_deleteEdge_of_dir hD hnuv (hsc u v)
    obtain ⟨w⟩ := hconn x y
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      rename_i a b c _
      by_cases he : s(a, b) = s(u, v)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv_reach.trans ih
        · exact huv_reach.symm.trans ih
      · have hadj' : (G.deleteEdges {s(u, v)}).Adj a b := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨hadj, by simpa using he⟩
        exact hadj'.reachable.trans ih
  · -- e is not an edge of G, so deleteEdges {e} has all edges of G
    obtain ⟨w⟩ := hconn x y
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      rename_i a b c _
      have he : s(a, b) ≠ s(u, v) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv hadj
        · exact huv hadj.symm
      have hadj' : (G.deleteEdges {s(u, v)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj, by simpa using he⟩
      exact hadj'.reachable.trans ih

end Necessity

section Sufficiency

/-- Directed edge relation induced by a walk `p : G.Walk a b`: `WalkDir p x y` holds iff `(x, y)`
appears as a consecutive directed step along `p`. -/
private def WalkDir {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V}, G.Walk a b → V → V → Prop
  | _, _, .nil, _, _ => False
  | _, _, .cons (u := u) (v := v) _ q, x, y => (x = u ∧ y = v) ∨ WalkDir q x y

private theorem walkDir_adj {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {x y : V} (h : WalkDir p x y) : G.Adj x y := by
  induction p with
  | nil => exact h.elim
  | cons hadj q ih =>
    rcases h with ⟨rfl, rfl⟩ | hq
    · exact hadj
    · exact ih hq

private theorem walkDir_mem_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {x y : V} (h : WalkDir p x y) :
    x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => exact h.elim
  | cons _ q ih =>
    rcases h with ⟨rfl, rfl⟩ | hq
    · exact ⟨SimpleGraph.Walk.start_mem_support _,
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
    · obtain ⟨hx, hy⟩ := ih hq
      exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

/-- Along a path (no repeated vertices), `WalkDir p` is antisymmetric. -/
private theorem walkDir_antisymm {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) {x y : V} (hxy : WalkDir p x y) : ¬WalkDir p y x := by
  induction p with
  | nil => exact hxy.elim
  | cons hadj q ih =>
    rename_i u v w
    have hq_path : q.IsPath := hp.of_cons
    have hu_notmem : u ∉ q.support := by
      have hnodup : (u :: q.support).Nodup := hp.support_nodup
      exact (List.nodup_cons.mp hnodup).1
    rcases hxy with ⟨rfl, rfl⟩ | hq_xy
    · rintro (⟨h1, _⟩ | hq_vu)
      · exact G.ne_of_adj hadj h1.symm
      · exact hu_notmem (walkDir_mem_support q hq_vu).2
    · rintro (⟨rfl, rfl⟩ | hq_yx)
      · exact hu_notmem (walkDir_mem_support q hq_xy).2
      · exact ih hq_path hq_xy hq_yx

/-- Every vertex on `p : G.Walk a b` is reachable from `a` and reaches `b` along `WalkDir p`. -/
private theorem walkDir_reach_of_mem_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {z : V} (hz : z ∈ p.support) :
    Relation.ReflTransGen (WalkDir p) a z ∧ Relation.ReflTransGen (WalkDir p) z b := by
  induction p generalizing z with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | cons hadj q ih =>
    rename_i u v w
    have hstep : WalkDir (SimpleGraph.Walk.cons hadj q) u v := Or.inl ⟨rfl, rfl⟩
    have hmono : ∀ {x y}, Relation.ReflTransGen (WalkDir q) x y →
        Relation.ReflTransGen (WalkDir (SimpleGraph.Walk.cons hadj q)) x y :=
      fun h => Relation.ReflTransGen.mono (fun _ _ h' => Or.inr h') _ _ h
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · obtain ⟨_, hvb⟩ := ih (SimpleGraph.Walk.start_mem_support q)
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.head hstep (hmono hvb)⟩
    · obtain ⟨hvz, hzb⟩ := ih hzq
      exact ⟨Relation.ReflTransGen.head hstep (hmono hvz), hmono hzb⟩

/-- Truncate a path `p : G.Walk w u` (with `w ∉ S`, `u ∈ S`) at its FIRST vertex in `S`:
produces `v ∈ S` and a path `q : G.Walk w v` such that every directed step `WalkDir q x y`
starts at `x ∉ S`, and `q` uses only edges of `p`. -/
private theorem truncate_path_at_first_mem {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {w u : V} (p : G.Walk w u) (hp : p.IsPath) (hw : w ∉ S) (hu : u ∈ S) :
    ∃ (v : V) (_ : v ∈ S) (q : G.Walk w v),
      q.IsPath ∧
      (∀ x y, WalkDir q x y → WalkDir p x y) ∧
      (∀ x y, WalkDir q x y → x ∉ S) := by
  induction p with
  | nil => exact absurd hu hw
  | cons hadj r ih =>
    rename_i a b c
    by_cases hb : b ∈ S
    · refine ⟨b, hb, SimpleGraph.Walk.cons hadj .nil, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]
        simp [G.ne_of_adj hadj]
      · intro x y hxy
        rcases hxy with ⟨rfl, rfl⟩ | hfalse
        · exact Or.inl ⟨rfl, rfl⟩
        · exact hfalse.elim
      · intro x y hxy
        rcases hxy with ⟨rfl, rfl⟩ | hfalse
        · exact hw
        · exact hfalse.elim
    · obtain ⟨v, hv, q, hq_path, hq_sub, hq_notS⟩ := ih hp.of_cons hb hu
      have ha_notmem_q : a ∉ q.support := by
        have ha_notmem_r : a ∉ r.support := (List.nodup_cons.mp hp.support_nodup).1
        intro haq
        apply ha_notmem_r
        -- Every vertex in q.support is in r.support
        cases q with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at haq
          subst haq
          exact SimpleGraph.Walk.start_mem_support r
        | cons h1 q' =>
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at haq
          rcases haq with rfl | haq'
          · exact SimpleGraph.Walk.start_mem_support r
          · -- a appears in q'.support; since q' starts at some vertex reached from b,
            -- actually every vertex of q except b is the target of some WalkDir q edge!
            have hmem_in_r : ∀ {s t : V} (q₀ : G.Walk s t),
                (∀ x y, WalkDir q₀ x y → WalkDir r x y) →
                s ∈ r.support → ∀ z ∈ q₀.support, z ∈ r.support := by
              intro s t q₀ hsub hs z hz
              induction q₀ with
              | nil =>
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                rwa [hz]
              | cons hstep q₁ ih₁ =>
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hz1
                · exact hs
                · exact ih₁ (fun x y h => hsub x y (Or.inr h))
                    (walkDir_mem_support r (hsub _ _ (Or.inl ⟨rfl, rfl⟩))).2 hz1
            exact hmem_in_r (SimpleGraph.Walk.cons h1 q') hq_sub
              (SimpleGraph.Walk.start_mem_support r) a (List.mem_cons_of_mem _ haq')
      refine ⟨v, hv, SimpleGraph.Walk.cons hadj q, ?_, ?_, ?_⟩
      · exact SimpleGraph.Walk.IsPath.cons hq_path ha_notmem_q
      · intro x y hxy
        rcases hxy with ⟨rfl, rfl⟩ | hq_xy
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (hq_sub x y hq_xy)
      · intro x y hxy
        rcases hxy with ⟨rfl, rfl⟩ | hq_xy
        · exact hw
        · exact hq_notS x y hq_xy

/-- Growth invariant for Robbins's ear-decomposition proof: a nonempty subset `S : Finset V`
carrying an antisymmetric partial orientation `D` of edges inside `S` that is strongly
connected on `S`. -/
private structure EarState {V : Type*} (G : SimpleGraph V) where
  S : Finset V
  D : V → V → Prop
  nonempty : S.Nonempty
  sub : ∀ x y, D x y → G.Adj x y ∧ x ∈ S ∧ y ∈ S
  antisymm : ∀ x y, D x y → ¬D y x
  strong : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen D a b

/-- If `G` is bridgeless and `st.S ≠ Finset.univ`, we can strictly enlarge `st.S` while
preserving `EarState G`. -/
private theorem earState_grow {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hB : IsBridgeless G) (st : EarState G) (hnot : st.S ≠ Finset.univ) :
    ∃ st' : EarState G, st.S.card < st'.S.card := by
  -- Find an edge u - w with u ∈ st.S and w ∉ st.S
  have hex_out : ∃ z : V, z ∉ st.S := by
    by_contra h
    push Not at h
    apply hnot
    ext z
    simp [h z]
  obtain ⟨u₀, hu₀⟩ := st.nonempty
  obtain ⟨z₀, hz₀⟩ := hex_out
  obtain ⟨w_walk⟩ := hB.1 u₀ z₀
  -- Find an edge crossing from st.S to st.Sᶜ along w_walk
  have hex_edge : ∃ u w : V, u ∈ st.S ∧ w ∉ st.S ∧ G.Adj u w := by
    clear hnot
    induction w_walk with
    | nil => exact absurd hu₀ hz₀
    | cons hadj r ih =>
      rename_i a b c
      by_cases hb : b ∈ st.S
      · exact ih hb hz₀
      · exact ⟨a, b, hu₀, hb, hadj⟩
  obtain ⟨u, w, huS, hwS, huw⟩ := hex_edge
  -- Since G is bridgeless, G.deleteEdges {s(u, w)} is connected, so take a simple path w -> u
  obtain ⟨p0⟩ := hB.2 s(u, w) w u
  let p := p0.toPath
  obtain ⟨v, hvS, q, hq_path, hq_sub, hq_notS⟩ :=
    truncate_path_at_first_mem p.1 p.2 hwS huS
  -- Every edge of q is an edge of G.deleteEdges {s(u, w)}, so it is an edge of G ≠ s(u, w)
  have hq_adjG : ∀ x y, WalkDir q x y → G.Adj x y ∧ s(x, y) ≠ s(u, w) := by
    intro x y hxy
    have hadj_del := walkDir_adj p.1 (hq_sub x y hxy)
    rw [SimpleGraph.deleteEdges_adj] at hadj_del
    exact ⟨hadj_del.1, by simpa using hadj_del.2⟩
  -- Build the enlarged EarState: S' = st.S ∪ q.support.toFinset, D' = st.D ∪ {u → w} ∪ WalkDir q
  let S' : Finset V := st.S ∪ q.support.toFinset
  let D' : V → V → Prop := fun x y => st.D x y ∨ (x = u ∧ y = w) ∨ WalkDir q x y
  have hw_in_q : w ∈ q.support := SimpleGraph.Walk.start_mem_support q
  have hS_sub : st.S ⊆ S' := Finset.subset_union_left
  have hcard_lt : st.S.card < S'.card := by
    refine Finset.card_lt_card ⟨hS_sub, ?_⟩
    intro hsub
    exact hwS (hsub (Finset.mem_union_right _ (List.mem_toFinset.mpr hw_in_q)))
  refine ⟨⟨S', D', st.nonempty.mono hS_sub, ?_, ?_, ?_⟩, hcard_lt⟩
  · -- sub: every D' edge is in G with both endpoints in S'
    rintro x y (hD | ⟨rfl, rfl⟩ | hq)
    · obtain ⟨hadj, hx, hy⟩ := st.sub x y hD
      exact ⟨hadj, hS_sub hx, hS_sub hy⟩
    · exact ⟨huw, hS_sub huS, Finset.mem_union_right _ (List.mem_toFinset.mpr hw_in_q)⟩
    · obtain ⟨hx, hy⟩ := walkDir_mem_support q hq
      exact ⟨(hq_adjG x y hq).1,
        Finset.mem_union_right _ (List.mem_toFinset.mpr hx),
        Finset.mem_union_right _ (List.mem_toFinset.mpr hy)⟩
  · -- antisymm: D' x y → ¬D' y x
    rintro x y (hD | ⟨rfl, rfl⟩ | hq) (hD2 | ⟨h1, h2⟩ | hq2)
    · exact st.antisymm x y hD hD2
    · subst h1; subst h2; exact hwS (st.sub _ _ hD).2.1
    · exact hq_notS y x hq2 (st.sub x y hD).2.2
    · exact hwS (st.sub _ _ hD2).2.1
    · exact G.ne_of_adj huw h1.symm
    · exact (hq_adjG y x hq2).2 Sym2.eq_swap
    · exact hq_notS x y hq (st.sub y x hD2).2.2
    · subst h1; subst h2; exact (hq_adjG _ _ hq).2 Sym2.eq_swap
    · exact walkDir_antisymm q hq_path hq hq2
  · -- strong: every a, b ∈ S' reach each other in D'
    have hD_mono : ∀ {a b}, Relation.ReflTransGen st.D a b → Relation.ReflTransGen D' a b :=
      fun h => Relation.ReflTransGen.mono (fun _ _ h' => Or.inl h') _ _ h
    have hq_mono : ∀ {a b}, Relation.ReflTransGen (WalkDir q) a b → Relation.ReflTransGen D' a b :=
      fun h => Relation.ReflTransGen.mono (fun _ _ h' => Or.inr (Or.inr h')) _ _ h
    have huw_step : D' u w := Or.inr (Or.inl ⟨rfl, rfl⟩)
    -- Every a ∈ S' can reach v ∈ st.S, and u ∈ st.S can reach every b ∈ S'
    have hto_S : ∀ a ∈ S', ∃ s ∈ st.S, Relation.ReflTransGen D' a s := by
      intro a ha
      rcases Finset.mem_union.mp ha with haS | haq
      · exact ⟨a, haS, Relation.ReflTransGen.refl⟩
      · have hmem : a ∈ q.support := List.mem_toFinset.mp haq
        exact ⟨v, hvS, hq_mono (walkDir_reach_of_mem_support q hmem).2⟩
    have hfrom_S : ∀ b ∈ S', ∃ s ∈ st.S, Relation.ReflTransGen D' s b := by
      intro b hb
      rcases Finset.mem_union.mp hb with hbS | hbq
      · exact ⟨b, hbS, Relation.ReflTransGen.refl⟩
      · have hmem : b ∈ q.support := List.mem_toFinset.mp hbq
        exact ⟨u, huS, Relation.ReflTransGen.head huw_step
          (hq_mono (walkDir_reach_of_mem_support q hmem).1)⟩
    intro a ha b hb
    obtain ⟨sa, hsa, h1⟩ := hto_S a ha
    obtain ⟨sb, hsb, h2⟩ := hfrom_S b hb
    exact h1.trans ((hD_mono (st.strong sa hsa sb hsb)).trans h2)

/-- **Sufficiency of Robbins's theorem**: every finite connected bridgeless graph `G` admits a
strongly connected orientation `D`. -/
theorem robbins_sufficiency {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hB : IsBridgeless G) :
    ∃ D : V → V → Prop, IsOrientation G D ∧ IsStronglyConnected D := by
  -- Grow EarState by strong induction on Fintype.card V - st.S.card
  have hgrow_all : ∀ k : ℕ, ∀ st : EarState G,
      Fintype.card V - st.S.card ≤ k →
      ∃ D : V → V → Prop, (∀ x y, D x y → G.Adj x y) ∧
        (∀ x y, D x y → ¬D y x) ∧ IsStronglyConnected D := by
    intro k
    induction k with
    | zero =>
      intro st hk
      have hcard : st.S.card = Fintype.card V :=
        le_antisymm (Finset.card_le_univ st.S) (by omega)
      have huniv : st.S = Finset.univ := Finset.eq_univ_of_card st.S hcard
      refine ⟨st.D, fun x y h => (st.sub x y h).1, st.antisymm, fun a b => ?_⟩
      exact st.strong a (huniv ▸ Finset.mem_univ a) b (huniv ▸ Finset.mem_univ b)
    | succ k ih =>
      intro st hk
      by_cases huniv : st.S = Finset.univ
      · refine ⟨st.D, fun x y h => (st.sub x y h).1, st.antisymm, fun a b => ?_⟩
        exact st.strong a (huniv ▸ Finset.mem_univ a) b (huniv ▸ Finset.mem_univ b)
      · obtain ⟨st', hlt⟩ := earState_grow hB st huniv
        have hle : Fintype.card V - st'.S.card ≤ k := by
          have : st'.S.card ≤ Fintype.card V := Finset.card_le_univ st'.S
          omega
        exact ih st' hle
  -- Start from a singleton EarState {v₀}
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let st₀ : EarState G :=
    { S := {v₀}
      D := fun _ _ => False
      nonempty := Finset.singleton_nonempty v₀
      sub := fun _ _ h => h.elim
      antisymm := fun _ _ h => h.elim
      strong := fun a ha b hb => by
        rw [Finset.mem_singleton] at ha hb
        subst ha; subst hb
        exact Relation.ReflTransGen.refl }
  obtain ⟨D₀, hD₀_sub, hD₀_anti, hD₀_sc⟩ := hgrow_all (Fintype.card V) st₀ (Nat.sub_le _ _)
  -- Complete D₀ to a full orientation by orienting any unoriented edge using Fintype.equivFin V
  let e := Fintype.equivFin V
  let D : V → V → Prop := fun x y =>
    D₀ x y ∨ (G.Adj x y ∧ ¬D₀ x y ∧ ¬D₀ y x ∧ (e x).1 < (e y).1)
  refine ⟨D, ⟨?_, ?_⟩, ?_⟩
  · rintro x y (h | ⟨hadj, _⟩)
    · exact hD₀_sub x y h
    · exact hadj
  · intro x y hadj
    by_cases hxy : D₀ x y
    · left
      refine ⟨Or.inl hxy, ?_⟩
      rintro (hyx | ⟨_, _, hnot, _⟩)
      · exact hD₀_anti x y hxy hyx
      · exact hnot hxy
    · by_cases hyx : D₀ y x
      · right
        refine ⟨Or.inl hyx, ?_⟩
        rintro (h | ⟨_, _, hnot, _⟩)
        · exact hxy h
        · exact hnot hyx
      · have hne : (e x).1 ≠ (e y).1 := fun h =>
          G.ne_of_adj hadj (e.injective (Fin.ext h))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left
          refine ⟨Or.inr ⟨hadj, hxy, hyx, hlt⟩, ?_⟩
          rintro (h | ⟨_, _, _, hlt2⟩)
          · exact hyx h
          · omega
        · right
          refine ⟨Or.inr ⟨hadj.symm, hyx, hxy, hgt⟩, ?_⟩
          rintro (h | ⟨_, _, _, hlt2⟩)
          · exact hxy h
          · omega
  · intro u v
    exact Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ (hD₀_sc u v)

/-- **Robbins's theorem**: a finite nonempty simple graph `G` admits a strongly connected
orientation if and only if `G` is connected and bridgeless. -/
theorem robbins_theorem {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (∃ D : V → V → Prop, IsOrientation G D ∧ IsStronglyConnected D) ↔
    IsBridgeless G :=
  ⟨fun ⟨_, hD, hsc⟩ => robbins_necessity hD hsc, robbins_sufficiency⟩

end Sufficiency

end RobbinsTheorem
