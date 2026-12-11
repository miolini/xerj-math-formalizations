module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Brooks's theorem

This file proves Brooks's theorem (`Q512897` in the Xerj Math observatory / Mathlib 1000+ list)
for finite connected simple graphs:

* `SimpleGraph.brooks_colorable_of_three_le`: If `G` is a finite connected graph with
  `3 ≤ G.maxDegree` and `G ≠ ⊤`, then `G.Colorable G.maxDegree`.
* `SimpleGraph.brooks_colorable`: If `G` is a finite connected graph that is neither complete
  (`G ≠ ⊤`) nor an odd cycle (`¬ (G.IsRegularOfDegree 2 ∧ Odd (Fintype.card V))`), then
  `G.Colorable G.maxDegree`.
* `SimpleGraph.brooks_chromaticNumber_le`: Under the same hypotheses,
  `G.chromaticNumber ≤ G.maxDegree`.

## Proof overview

We follow Lovász's (1975) short proof:
1. A greedy coloring extension lemma (`greedy_extend`) shows that if `S ⊆ V` is already properly
   `Δ`-colored, `r ∉ S`, and `G[Sᶜ]` is connected, then the coloring extends to `V \ {r}` (by
   repeatedly peeling a vertex of maximum distance from `r` in `G[Sᶜ]`).
2. From `greedy_extend`, we immediately obtain:
   - `colorable_of_exists_degree_lt`: any connected graph with max degree `≤ Δ` and a vertex of
     degree `< Δ` is `Δ`-colorable.
   - `colorable_of_cherry`: any graph with max degree `≤ Δ` (`1 ≤ Δ`) containing a non-adjacent
     pair `u, v` with a common neighbor `w` such that `G - {u, v}` is connected is `Δ`-colorable.
3. If a connected graph has a cut-vertex `x`, splitting at `x` gives two connected subgraphs in
   which `x` has degree `< Δ`; both are `Δ`-colorable and can be glued after permuting colors.
4. If `G` is 2-connected, `Δ`-regular (`Δ ≥ 3`), and `G ≠ ⊤`, we find a cherry `(u, v, w)` either
   directly (if some `G - {u}` is 2-connected, taking `v` at distance 2 from `u`) or via two
   minimal separating sets `C₁, C₂` in `G - {w}`.
5. For `Δ ≤ 2`, `Δ ≤ 1` forces `G = ⊤`, and `Δ = 2` is handled by `colorable_of_exists_degree_lt`
   when `G` is not 2-regular and by explicit cycle traversal when `G` is 2-regular of even order.
-/

open Finset

namespace Brooks

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite connected graph on at least two vertices has a non-cut vertex distinct from a
given root `r` (specifically, a vertex at maximum distance from `r`). -/
private lemma exists_noncut_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (r : V) (hcard : 2 ≤ Fintype.card V) :
    ∃ x : V, x ≠ r ∧ (G.induce {v : V | v ≠ x}).Connected := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨r, Finset.mem_univ r⟩
  obtain ⟨x, -, hxmax⟩ := Finset.exists_max_image Finset.univ (fun v => G.dist r v) hne
  have hxne : x ≠ r := by
    intro hxr
    have hother : ∃ y : V, y ≠ r := by
      by_contra hall
      push Not at hall
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by
        rw [hall a, hall b]
      omega
    obtain ⟨y, hyr⟩ := hother
    have hpos : 0 < G.dist r y := hconn.pos_dist_of_ne hyr.symm
    have hle : G.dist r y ≤ G.dist r x := hxmax y (Finset.mem_univ y)
    rw [hxr, SimpleGraph.dist_self] at hle
    omega
  refine ⟨x, hxne, ?_⟩
  have : Nonempty {v : V // v ≠ x} := ⟨⟨r, hxne.symm⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  suffices hreach : ∀ y : {v : V // v ≠ x}, (G.induce {v : V | v ≠ x}).Reachable ⟨r, hxne.symm⟩ y by
    exact (hreach a).symm.trans (hreach b)
  intro y
  obtain ⟨p, hplen⟩ := hconn.exists_walk_length_eq_dist r y.1
  have hxnot : x ∉ p.support := by
    intro hxmem
    have htake_len : (p.takeUntil x hxmem).length < p.length := by
      have hspec := congrArg SimpleGraph.Walk.length (p.take_spec hxmem)
      rw [SimpleGraph.Walk.length_append] at hspec
      have hdrop_pos : 0 < (p.dropUntil x hxmem).length := by
        have hpos : ∀ {a b : V} (q : G.Walk a b), a ≠ b → 0 < q.length := by
          intro a b q hab
          cases q with
          | nil => exact (hab rfl).elim
          | cons _ _ => simp
        exact hpos (p.dropUntil x hxmem) y.2.symm
      omega
    have hdist_le : G.dist r x ≤ (p.takeUntil x hxmem).length := SimpleGraph.dist_le _
    have hdist_ge : G.dist r y.1 ≤ G.dist r x := hxmax y.1 (Finset.mem_univ y.1)
    omega
  have hp_in : ∀ z ∈ p.support, z ∈ {v : V | v ≠ x} := fun z hz hzx => hxnot (hzx ▸ hz)
  exact ⟨p.induce _ hp_in⟩

omit [Fintype V] [DecidableEq V] in
/-- If `x` is a vertex of a connected graph `H` on `U` with `x ≠ r` and `r ∈ U`, then `x` has
at least one neighbor in `U \ {x}`. -/
private lemma exists_adj_in_erase {G : SimpleGraph V} {U : Finset V} {r x : V}
    (hconn : (G.induce (U : Set V)).Connected) (hr : r ∈ U) (hx : x ∈ U) (hxr : x ≠ r) :
    ∃ y ∈ U, y ≠ x ∧ G.Adj x y := by
  obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨r, hr⟩
  cases p with
  | nil => exact (hxr rfl).elim
  | @cons _ y _ hadj _ =>
    exact ⟨y.1, y.2, (G.ne_of_adj hadj).symm, hadj⟩

/-- Greedy coloring extension: if `S` is properly colored by `c : S → Fin Δ`, `r ∉ S`,
`G[Sᶜ]` is connected, and every vertex of `G` has degree at most `Δ`, then `c` extends to a
proper coloring of `V \ {r}`. -/
private lemma greedy_extend {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) :
    ∀ (n : ℕ) (S : Finset V) (r : V) (hr : r ∉ S)
      (_ : Sᶜ.card = n)
      (_ : (G.induce ((Sᶜ : Finset V) : Set V)).Connected)
      (c : {v : V // v ∈ S} → Fin Δ)
      (_ : ∀ u v : {v : V // v ∈ S}, G.Adj u.1 v.1 → c u ≠ c v),
      ∃ c' : {v : V // v ≠ r} → Fin Δ,
        (∀ u v : {v : V // v ≠ r}, G.Adj u.1 v.1 → c' u ≠ c' v) ∧
        (∀ u : {v : V // v ∈ S}, c' ⟨u.1, fun h => hr (h ▸ u.2)⟩ = c u) := by
  intro n
  induction n with
  | zero =>
    intro S r hr hcard
    have hmem : r ∈ Sᶜ := Finset.mem_compl.mpr hr
    have hpos : 0 < Sᶜ.card := Finset.card_pos.mpr ⟨r, hmem⟩
    omega
  | succ k ih =>
    intro S r hr hcard hconn c hc
    by_cases hk0 : k = 0
    · subst hk0
      have hSc : Sᶜ = {r} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_compl.mpr hr, ?_⟩
        intro y hy
        by_contra hyr
        have h2 : 2 ≤ Sᶜ.card := Finset.one_lt_card.mpr ⟨y, hy, r, Finset.mem_compl.mpr hr, hyr⟩
        omega
      have hmemS : ∀ v : V, v ≠ r → v ∈ S := by
        intro v hvr
        by_contra hvS
        have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr hvS
        rw [hSc, Finset.mem_singleton] at hvSc
        exact hvr hvSc
      refine ⟨fun v => c ⟨v.1, hmemS v.1 v.2⟩, ?_, ?_⟩
      · intro u v huv
        exact hc ⟨u.1, hmemS u.1 u.2⟩ ⟨v.1, hmemS v.1 v.2⟩ huv
      · intro u
        rfl
    · have hSc_card : 2 ≤ Fintype.card {v : V // v ∈ Sᶜ} := by
        rw [Fintype.card_coe, hcard]
        omega
      have hrSc : r ∈ Sᶜ := Finset.mem_compl.mpr hr
      obtain ⟨⟨x, hxSc⟩, hxr_sub, hconn_sub⟩ :=
        exists_noncut_ne hconn ⟨r, hrSc⟩ hSc_card
      have hxr : x ≠ r := fun h => hxr_sub (Subtype.ext h)
      have hxS : x ∉ S := Finset.mem_compl.mp hxSc
      obtain ⟨y, hySc, hyx, hxy⟩ := exists_adj_in_erase hconn hrSc hxSc hxr
      -- Count neighbors of `x` in `S`: at most `G.degree x - 1 < Δ`.
      let nbrS : Finset V := (G.neighborFinset x).filter (· ∈ S)
      have hy_nbr : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hxy
      have hy_not_nbrS : y ∉ nbrS := by
        simp [nbrS, Finset.mem_compl.mp hySc]
      have hnbrS_lt : nbrS.card < Δ := by
        have hss : nbrS ⊂ G.neighborFinset x := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          exact hy_not_nbrS (heq ▸ hy_nbr)
        have hlt := Finset.card_lt_card hss
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hlt
        exact lt_of_lt_of_le hlt (hdeg x)
      -- Pick an unused color in `Fin Δ` for `x`.
      let used : Finset (Fin Δ) := nbrS.attach.image fun u => c ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
      have hused_lt : used.card < (Finset.univ : Finset (Fin Δ)).card := by
        calc used.card ≤ nbrS.attach.card := Finset.card_image_le
          _ = nbrS.card := Finset.card_attach
          _ < Δ := hnbrS_lt
          _ = (Finset.univ : Finset (Fin Δ)).card := by simp
      obtain ⟨col, -, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      -- Extend `c` to `S' = insert x S`.
      let S' : Finset V := insert x S
      let c₁ : {v : V // v ∈ S'} → Fin Δ := fun v =>
        if hv : v.1 = x then col else c ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hv⟩
      have hc₁ : ∀ u v : {v : V // v ∈ S'}, G.Adj u.1 v.1 → c₁ u ≠ c₁ v := by
        intro u v huv
        by_cases hu : u.1 = x
        · by_cases hv : v.1 = x
          · exact (G.ne_of_adj huv (hu.trans hv.symm)).elim
          · simp only [c₁, hu, hv, ↓reduceDIte]
            intro heq
            apply hcol_not
            rw [Finset.mem_image]
            have hvS : v.1 ∈ S := (Finset.mem_insert.mp v.2).resolve_left hv
            have hv_nbr : v.1 ∈ nbrS :=
              Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G x v.1).mpr (hu ▸ huv), hvS⟩
            exact ⟨⟨v.1, hv_nbr⟩, Finset.mem_attach _ _, heq.symm⟩
        · by_cases hv : v.1 = x
          · simp only [c₁, hu, hv, ↓reduceDIte]
            intro heq
            apply hcol_not
            rw [Finset.mem_image]
            have huS : u.1 ∈ S := (Finset.mem_insert.mp u.2).resolve_left hu
            have hu_nbr : u.1 ∈ nbrS :=
              Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u.1).mpr
                ((hv ▸ huv).symm), huS⟩
            exact ⟨⟨u.1, hu_nbr⟩, Finset.mem_attach _ _, heq⟩
          · simp only [c₁, hu, hv, ↓reduceDIte]
            exact hc ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩
              ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hv⟩ huv
      have hrS' : r ∉ S' := by
        simp [S', hxr.symm, hr]
      have hS'c : S'ᶜ = Sᶜ.erase x := by
        ext z
        simp [S', Finset.mem_erase]
      have hcard' : S'ᶜ.card = k := by
        rw [hS'c, Finset.card_erase_of_mem hxSc, hcard]
        omega
      -- Transport connectivity from `(G.induce Sᶜ).induce {v | v ≠ ⟨x, hxSc⟩}` to `G.induce S'ᶜ`.
      have hconn' : (G.induce ((S'ᶜ : Finset V) : Set V)).Connected := by
        let e : {v : {w : V // w ∈ Sᶜ} // v ≠ ⟨x, hxSc⟩} ≃ {w : V // w ∈ S'ᶜ} :=
          { toFun := fun v => ⟨v.1.1, by
              rw [hS'c]
              exact Finset.mem_erase.mpr ⟨fun h => v.2 (Subtype.ext h), v.1.2⟩⟩
            invFun := fun w => ⟨⟨w.1, by
              have hw : w.1 ∈ Sᶜ.erase x := by rw [← hS'c]; exact w.2
              exact (Finset.mem_erase.mp hw).2⟩,
              fun h => by
                have hw : w.1 ∈ Sᶜ.erase x := by rw [← hS'c]; exact w.2
                exact (Finset.mem_erase.mp hw).1 (congrArg Subtype.val h)⟩
            left_inv := fun v => by cases v; rfl
            right_inv := fun w => by cases w; rfl }
        let iso : ((G.induce ((Sᶜ : Finset V) : Set V)).induce {v | v ≠ ⟨x, hxSc⟩}) ≃g
            G.induce ((S'ᶜ : Finset V) : Set V) :=
          { toEquiv := e
            map_rel_iff' := by intro a b; rfl }
        exact iso.connected_iff.mp hconn_sub
      obtain ⟨c', hc'_valid, hc'_ext⟩ := ih S' r hrS' hcard' hconn' c₁ hc₁
      refine ⟨c', hc'_valid, ?_⟩
      intro u
      have huS' : u.1 ∈ S' := Finset.mem_insert_of_mem u.2
      have hux : u.1 ≠ x := fun h => hxS (h ▸ u.2)
      simpa [c₁, hux] using hc'_ext ⟨u.1, huS'⟩

/-- A finite connected graph with maximum degree at most `Δ` and at least one vertex of degree
strictly less than `Δ` is `Δ`-colorable. -/
private lemma colorable_of_exists_degree_lt {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hlt : ∃ r : V, G.degree r < Δ) :
    G.Colorable Δ := by
  obtain ⟨r, hr_lt⟩ := hlt
  have hconn_univ : (G.induce (((∅ : Finset V)ᶜ : Finset V) : Set V)).Connected := by
    let iso : G ≃g G.induce (((∅ : Finset V)ᶜ : Finset V) : Set V) :=
      { toFun := fun v => ⟨v, by simp⟩
        invFun := fun v => v.1
        left_inv := fun _ => rfl
        right_inv := fun v => by cases v; rfl
        map_rel_iff' := by intro a b; rfl }
    exact iso.connected_iff.mp hconn
  obtain ⟨c', hc'_valid, -⟩ :=
    greedy_extend hdeg (∅ : Finset V)ᶜ.card ∅ r (Finset.notMem_empty r) rfl hconn_univ
      (fun u => (Finset.notMem_empty u.1 u.2).elim)
      (fun u => (Finset.notMem_empty u.1 u.2).elim)
  let used : Finset (Fin Δ) :=
    (G.neighborFinset r).attach.image fun u =>
      c' ⟨u.1, (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G r u.1).mp u.2)).symm⟩
  have hused_lt : used.card < (Finset.univ : Finset (Fin Δ)).card := by
    calc used.card ≤ (G.neighborFinset r).attach.card := Finset.card_image_le
      _ = (G.neighborFinset r).card := Finset.card_attach
      _ = G.degree r := SimpleGraph.card_neighborFinset_eq_degree G r
      _ < Δ := hr_lt
      _ = (Finset.univ : Finset (Fin Δ)).card := by simp
  obtain ⟨col, -, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  refine ⟨SimpleGraph.Coloring.mk (fun v => if hv : v = r then col else c' ⟨v, hv⟩) ?_⟩
  intro u v huv
  by_cases hu : u = r
  · by_cases hv : v = r
    · exact (G.ne_of_adj huv (hu.trans hv.symm)).elim
    · simp only [hu, hv, ↓reduceDIte]
      intro heq
      apply hcol_not
      rw [Finset.mem_image]
      exact ⟨⟨v, (SimpleGraph.mem_neighborFinset G r v).mpr (hu ▸ huv)⟩,
        Finset.mem_attach _ _, heq.symm⟩
  · by_cases hv : v = r
    · simp only [hu, hv, ↓reduceDIte]
      intro heq
      apply hcol_not
      rw [Finset.mem_image]
      exact ⟨⟨u, (SimpleGraph.mem_neighborFinset G r u).mpr ((hv ▸ huv).symm)⟩,
        Finset.mem_attach _ _, heq⟩
    · simp only [hu, hv, ↓reduceDIte]
      exact hc'_valid ⟨u, hu⟩ ⟨v, hv⟩ huv

/-- Cherry lemma: if `G` has maximum degree at most `Δ` (`1 ≤ Δ`) and contains distinct
non-adjacent vertices `u, v` with a common neighbor `w` such that `G - {u, v}` is connected,
then `G` is `Δ`-colorable. -/
private lemma colorable_of_cherry {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {u v w : V} (huv_ne : u ≠ v) (huw : G.Adj u w) (hvw : G.Adj v w) (huv_nadj : ¬ G.Adj u v)
    (hconn : (G.induce {x : V | x ≠ u ∧ x ≠ v}).Connected) :
    G.Colorable Δ := by
  let S : Finset V := {u, v}
  have hwS : w ∉ S := by
    simp [S, (G.ne_of_adj huw).symm, (G.ne_of_adj hvw).symm]
  have hconn_Sc : (G.induce ((Sᶜ : Finset V) : Set V)).Connected := by
    let iso : G.induce {x : V | x ≠ u ∧ x ≠ v} ≃g G.induce ((Sᶜ : Finset V) : Set V) :=
      { toFun := fun x => ⟨x.1, by simp [S, x.2.1, x.2.2]⟩
        invFun := fun x => ⟨x.1, by
          have hx := Finset.mem_compl.mp x.2
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          exact hx⟩
        left_inv := fun x => by cases x; rfl
        right_inv := fun x => by cases x; rfl
        map_rel_iff' := by intro a b; rfl }
    exact iso.connected_iff.mp hconn
  let zero : Fin Δ := ⟨0, by omega⟩
  let c0 : {x : V // x ∈ S} → Fin Δ := fun _ => zero
  have hc0 : ∀ a b : {x : V // x ∈ S}, G.Adj a.1 b.1 → c0 a ≠ c0 b := by
    intro a b hab
    have ha := a.2
    have hb := b.2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (G.ne_of_adj hab (ha.trans hb.symm)).elim
    · rw [ha, hb] at hab; exact (huv_nadj hab).elim
    · rw [ha, hb] at hab; exact (huv_nadj hab.symm).elim
    · exact (G.ne_of_adj hab (ha.trans hb.symm)).elim
  obtain ⟨c', hc'_valid, hc'_ext⟩ :=
    greedy_extend hdeg Sᶜ.card S w hwS rfl hconn_Sc c0 hc0
  have hu_nbr : u ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w u).mpr huw.symm
  have hv_nbr : v ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w v).mpr hvw.symm
  have hcu : c' ⟨u, G.ne_of_adj huw⟩ = zero :=
    hc'_ext ⟨u, by simp [S]⟩
  have hcv : c' ⟨v, G.ne_of_adj hvw⟩ = zero :=
    hc'_ext ⟨v, by simp [S]⟩
  let used : Finset (Fin Δ) :=
    (G.neighborFinset w).attach.image fun x =>
      c' ⟨x.1, (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G w x.1).mp x.2)).symm⟩
  -- Since `u` and `v` both map to `zero`, `used` is also the image of `(neighborFinset w).erase v`.
  have hused_sub : used ⊆ ((G.neighborFinset w).erase v).attach.image (fun x =>
      c' ⟨x.1, (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G w x.1).mp
        (Finset.mem_of_mem_erase x.2))).symm⟩) := by
    intro col hcol
    rw [Finset.mem_image] at hcol ⊢
    obtain ⟨⟨x, hx⟩, -, rfl⟩ := hcol
    by_cases hxv : x = v
    · subst hxv
      refine ⟨⟨u, Finset.mem_erase.mpr ⟨huv_ne, hu_nbr⟩⟩, Finset.mem_attach _ _, ?_⟩
      rw [hcu, hcv]
    · exact ⟨⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hused_lt : used.card < (Finset.univ : Finset (Fin Δ)).card := by
    have hle1 := Finset.card_le_card hused_sub
    have hle2 : (((G.neighborFinset w).erase v).attach.image (fun x =>
        c' ⟨x.1, (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G w x.1).mp
          (Finset.mem_of_mem_erase x.2))).symm⟩)).card ≤
        ((G.neighborFinset w).erase v).card := by
      calc _ ≤ ((G.neighborFinset w).erase v).attach.card := Finset.card_image_le
        _ = ((G.neighborFinset w).erase v).card := Finset.card_attach
    have hlt3 : ((G.neighborFinset w).erase v).card < G.degree w := by
      rw [Finset.card_erase_of_mem hv_nbr, SimpleGraph.card_neighborFinset_eq_degree]
      have hpos : 0 < G.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, hv_nbr⟩
      omega
    have hle4 := hdeg w
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨col, -, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  refine ⟨SimpleGraph.Coloring.mk (fun x => if hx : x = w then col else c' ⟨x, hx⟩) ?_⟩
  intro a b hab
  by_cases ha : a = w
  · by_cases hb : b = w
    · exact (G.ne_of_adj hab (ha.trans hb.symm)).elim
    · simp only [ha, hb, ↓reduceDIte]
      intro heq
      apply hcol_not
      rw [Finset.mem_image]
      exact ⟨⟨b, (SimpleGraph.mem_neighborFinset G w b).mpr (ha ▸ hab)⟩,
        Finset.mem_attach _ _, heq.symm⟩
  · by_cases hb : b = w
    · simp only [ha, hb, ↓reduceDIte]
      intro heq
      apply hcol_not
      rw [Finset.mem_image]
      exact ⟨⟨a, (SimpleGraph.mem_neighborFinset G w a).mpr ((hb ▸ hab).symm)⟩,
        Finset.mem_attach _ _, heq⟩
    · simp only [ha, hb, ↓reduceDIte]
      exact hc'_valid ⟨a, ha⟩ ⟨b, hb⟩ hab

/-- A separating set `C` behind a vertex `c` in a graph `H`: `C` is nonempty, `c ∉ C`,
`C ∪ {c}` is not all of `V`, and no edge of `H` leaves `C` except to `c`. -/
private structure IsSepComp (H : SimpleGraph V) (c : V) (C : Finset V) : Prop where
  nonempty : C.Nonempty
  not_mem : c ∉ C
  ne_univ : insert c C ≠ Finset.univ
  closed : ∀ x ∈ C, ∀ y : V, H.Adj x y → y ∈ C ∨ y = c

omit [DecidableEq V] in
/-- In a disconnected graph `H` on a finite nonempty vertex set, there is a nonempty proper
subset closed under adjacency. -/
private lemma exists_sep_of_not_connected {H : SimpleGraph V} [DecidableRel H.Adj]
    [Nonempty V] (hnot : ¬ H.Connected) :
    ∃ A : Finset V, A.Nonempty ∧ A ≠ Finset.univ ∧ ∀ x ∈ A, ∀ y : V, H.Adj x y → y ∈ A := by
  have hex : ∃ u v : V, ¬ H.Reachable u v := by
    by_contra hall
    push Not at hall
    exact hnot (SimpleGraph.Connected.mk hall)
  obtain ⟨u, v, huv⟩ := hex
  classical
  let A : Finset V := Finset.univ.filter (fun x => H.Reachable u x)
  refine ⟨A, ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩, ?_, ?_⟩
  · intro heq
    have hvA : v ∈ A := heq ▸ Finset.mem_univ v
    exact huv (Finset.mem_filter.mp hvA).2
  · intro x hx y hxy
    have hux : H.Reachable u x := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hux.trans hxy.reachable⟩

/-- If `c` is a cut-vertex of `H` (i.e. `H - {c}` is not connected), then there exists a
separating set `C` behind `c` (provided `|V| ≥ 2`). -/
private lemma exists_isSepComp_of_not_connected {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcard : 2 ≤ Fintype.card V) {c : V}
    (hnot : ¬ (H.induce {v : V | v ≠ c}).Connected) :
    ∃ C : Finset V, IsSepComp H c C := by
  have : Nonempty {v : V // v ≠ c} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by
      have ha : a = c := by by_contra h; exact hemp.false ⟨a, h⟩
      have hb : b = c := by by_contra h; exact hemp.false ⟨b, h⟩
      exact ha.trans hb.symm
    omega
  obtain ⟨A, hAne, hAuniv, hAclosed⟩ := exists_sep_of_not_connected hnot
  let C : Finset V := A.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hAne
    exact ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
  · intro hcC
    obtain ⟨a, -, hac⟩ := Finset.mem_map.mp hcC
    exact a.2 hac
  · intro heq
    apply hAuniv
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hx : x.1 ∈ insert c C := heq ▸ Finset.mem_univ x.1
    rcases Finset.mem_insert.mp hx with hxc | hxC
    · exact (x.2 hxc).elim
    · obtain ⟨y, hyA, hyx⟩ := Finset.mem_map.mp hxC
      have : y = x := Subtype.ext hyx
      exact this ▸ hyA
  · intro x hx y hxy
    by_cases hyc : y = c
    · exact Or.inr hyc
    · left
      obtain ⟨a, haA, hax⟩ := Finset.mem_map.mp hx
      simp only [Function.Embedding.coeFn_mk] at hax
      have hadj : (H.induce {v : V | v ≠ c}).Adj a ⟨y, hyc⟩ := by
        change H.Adj a.1 y
        rwa [hax]
      exact Finset.mem_map.mpr ⟨⟨y, hyc⟩, hAclosed a haA ⟨y, hyc⟩ hadj, rfl⟩

/-- Any walk in `H` starting outside a separating set `C` and ending at `b ∉ C` can be
shortcutted to a walk from `a` to `b` whose vertices all lie in `p.support` and avoid `C`. -/
private lemma walk_avoid_sepComp {H : SimpleGraph V} {c : V} {C : Finset V}
    (hsep : IsSepComp H c C) {a b : V} (ha : a ∉ C) (hb : b ∉ C) (p : H.Walk a b) :
    ∃ q : H.Walk a b, (∀ x ∈ q.support, x ∈ p.support) ∧ ∀ x ∈ q.support, x ∉ C := by
  have hprefix_avoid : ∀ {u v : V} (w : H.Walk u v), u ∉ C →
      (hc_mem : c ∈ w.support) → ∀ x ∈ (w.takeUntil c hc_mem).support, x ∉ C := by
    intro u v w hu hc_mem
    induction w with
    | @nil u' =>
      intro x hx
      have hcu : c = u' := List.mem_singleton.mp hc_mem
      subst hcu
      simp only [SimpleGraph.Walk.takeUntil_nil, SimpleGraph.Walk.support_nil,
        List.mem_singleton] at hx
      exact hx ▸ hu
    | @cons u' v' w' hadj rest ih =>
      by_cases huc : u' = c
      · subst huc
        intro x hx
        simp only [SimpleGraph.Walk.takeUntil_first, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at hx
        exact hx ▸ hsep.not_mem
      · have hc_rest : c ∈ rest.support := by
          rcases List.mem_cons.mp hc_mem with rfl | h
          · exact (huc rfl).elim
          · exact h
        have hv' : v' ∉ C := by
          intro hv'C
          rcases hsep.closed v' hv'C u' hadj.symm with hu'C | hu'c
          · exact hu hu'C
          · exact huc hu'c
        rw [SimpleGraph.Walk.takeUntil_cons hc_rest huc hadj]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu
        · exact ih hv' hc_rest x hx'
  by_cases hc : c ∈ p.support
  · let p₁ := p.takeUntil c hc
    have hc_rev : c ∈ p.reverse.support := by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact hc
    let p₂ := (p.reverse.takeUntil c hc_rev).reverse
    refine ⟨p₁.append p₂, ?_, ?_⟩
    · intro x hx
      rcases (SimpleGraph.Walk.mem_support_append_iff p₁ p₂).mp hx with hx1 | hx2
      · exact SimpleGraph.Walk.support_takeUntil_subset_support p hc hx1
      · have hx2' : x ∈ (p.reverse.takeUntil c hc_rev).support := by
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2
        have hxrev := SimpleGraph.Walk.support_takeUntil_subset_support p.reverse hc_rev hx2'
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxrev
    · intro x hx
      rcases (SimpleGraph.Walk.mem_support_append_iff p₁ p₂).mp hx with hx1 | hx2
      · exact hprefix_avoid p ha hc x hx1
      · have hx2' : x ∈ (p.reverse.takeUntil c hc_rev).support := by
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2
        exact hprefix_avoid p.reverse hb hc_rev x hx2'
  · refine ⟨p, fun _ hx => hx, ?_⟩
    -- If `c ∉ p.support` and `a ∉ C`, the walk can never enter `C`.
    have hnever : ∀ {u v : V} (w : H.Walk u v), u ∉ C → c ∉ w.support →
        ∀ x ∈ w.support, x ∉ C := by
      intro u v w hu hcw
      induction w with
      | nil =>
        intro x hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ hu
      | @cons u' v' w' hadj rest ih =>
        have huc : u' ≠ c := fun h => hcw (h ▸ List.mem_cons_self)
        have hc_rest : c ∉ rest.support := fun h => hcw (List.mem_cons_of_mem u' h)
        have hv' : v' ∉ C := by
          intro hv'C
          rcases hsep.closed v' hv'C u' hadj.symm with hu'C | hu'c
          · exact hu hu'C
          · exact huc hu'c
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu
        · exact ih hv' hc_rest x hx'
    exact hnever p ha hc

/-- Any walk in `H` starting inside `C` and ending at `c` stays in `insert c C` up to its
first hit of `c`. -/
private lemma walk_inside_sepComp {H : SimpleGraph V} {c : V} {C : Finset V}
    (hsep : IsSepComp H c C) {a : V} (ha : a ∈ C) (p : H.Walk a c) :
    ∀ x ∈ (p.takeUntil c p.end_mem_support).support, x ∈ insert c C := by
  have hgen : ∀ {u v : V} (w : H.Walk u v), u ∈ C →
      (hc_mem : c ∈ w.support) → ∀ x ∈ (w.takeUntil c hc_mem).support, x ∈ insert c C := by
    intro u v w hu hc_mem
    induction w with
    | @nil u' =>
      have hcu : c = u' := List.mem_singleton.mp hc_mem
      exact (hsep.not_mem (hcu ▸ hu)).elim
    | @cons u' v' w' hadj rest ih =>
      by_cases huc : u' = c
      · subst huc
        exact (hsep.not_mem hu).elim
      · have hc_rest : c ∈ rest.support := by
          rcases List.mem_cons.mp hc_mem with rfl | h
          · exact (huc rfl).elim
          · exact h
        rw [SimpleGraph.Walk.takeUntil_cons hc_rest huc hadj]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Finset.mem_insert_of_mem hu
        · rcases hsep.closed u' hu v' hadj with hv'C | hv'c
          · exact ih hv'C hc_rest x hx'
          · subst hv'c
            rw [SimpleGraph.Walk.takeUntil_first] at hx'
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx'
            exact hx' ▸ Finset.mem_insert_self v' C
  exact hgen p ha p.end_mem_support

/-- If `C` is a separating set behind `c`, then `(insert c C)ᶜ` is also a separating set
behind `c`. -/
private lemma IsSepComp.compl {H : SimpleGraph V} {c : V} {C : Finset V}
    (hsep : IsSepComp H c C) : IsSepComp H c (insert c C)ᶜ where
  nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
    exact hsep.ne_univ hemp
  not_mem := by simp
  ne_univ := by
    intro heq
    obtain ⟨a, ha⟩ := hsep.nonempty
    have ha' : a ∈ insert c (insert c C)ᶜ := heq ▸ Finset.mem_univ a
    rcases Finset.mem_insert.mp ha' with rfl | hcompl
    · exact hsep.not_mem ha
    · exact (Finset.mem_compl.mp hcompl) (Finset.mem_insert_of_mem ha)
  closed := by
    intro x hx y hxy
    by_cases hyc : y = c
    · exact Or.inr hyc
    · left
      rw [Finset.mem_compl] at hx ⊢
      intro hy_in
      rcases Finset.mem_insert.mp hy_in with rfl | hyC
      · exact hyc rfl
      · rcases hsep.closed y hyC x hxy.symm with hxC | hxc
        · exact hx (Finset.mem_insert_of_mem hxC)
        · exact hx (hxc ▸ Finset.mem_insert_self c C)

/-- In a connected graph `H`, every separating set `C` behind `c` has at least one edge from
`c` to `C`. -/
private lemma IsSepComp.exists_adj_center {H : SimpleGraph V} {c : V} {C : Finset V}
    (hconn : H.Connected) (hsep : IsSepComp H c C) :
    ∃ z ∈ C, H.Adj c z := by
  obtain ⟨a, ha⟩ := hsep.nonempty
  obtain ⟨p⟩ := hconn a c
  have hgen : ∀ {u v : V} (w : H.Walk u v), v = c → u ∈ C → ∃ z ∈ C, H.Adj c z := by
    intro u v w hv hu
    induction w with
    | nil => exact (hsep.not_mem (hv ▸ hu)).elim
    | @cons u' v' _ hadj rest ih =>
      rcases hsep.closed u' hu v' hadj with hv'C | hv'c
      · exact ih hv hv'C
      · exact ⟨u', hu, hv'c ▸ hadj.symm⟩
  exact hgen p rfl ha

/-- For a separating set `C` behind `x` in a connected graph `G`, the induced subgraph on
`insert x C` is connected and `x` has strictly smaller degree in it than in `G`. -/
private lemma colorable_induce_sepComp {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ Δ) {x : V} {C : Finset V}
    (hsep : IsSepComp G x C) :
    (G.induce ((insert x C : Finset V) : Set V)).Colorable Δ := by
  let S : Finset V := insert x C
  have hxS : x ∈ S := Finset.mem_insert_self x C
  have hS_conn : (G.induce (S : Set V)).Connected := by
    have : Nonempty {v : V // v ∈ S} := ⟨⟨x, hxS⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    suffices hreach : ∀ y : {v : V // v ∈ S}, (G.induce (S : Set V)).Reachable y ⟨x, hxS⟩ by
      exact (hreach a).trans (hreach b).symm
    intro y
    rcases Finset.mem_insert.mp y.2 with hyx | hyC
    · have hy_eq : y = ⟨x, hxS⟩ := Subtype.ext hyx
      rw [hy_eq]
    · obtain ⟨p⟩ := hconn y.1 x
      let q := p.takeUntil x p.end_mem_support
      have hq_in : ∀ z ∈ q.support, z ∈ (S : Set V) :=
        fun z hz => walk_inside_sepComp hsep hyC p z hz
      exact ⟨q.induce _ hq_in⟩
  have hS_deg : ∀ v : {v : V // v ∈ S}, (G.induce (S : Set V)).degree v ≤ Δ := by
    intro v
    have hle : (G.induce (S : Set V)).degree v ≤ G.degree v.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro u hu
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
        exact hu
      · intro a _ b _ hab
        exact Subtype.ext hab
    exact hle.trans (hdeg v.1)
  obtain ⟨y, hy_compl, hxy⟩ := hsep.compl.exists_adj_center hconn
  have hy_notS : y ∉ S := Finset.mem_compl.mp hy_compl
  have hx_deg_lt : (G.induce (S : Set V)).degree ⟨x, hxS⟩ < Δ := by
    have hlt : (G.induce (S : Set V)).degree ⟨x, hxS⟩ < G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hy_nbr : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hxy
      have hle : ((G.induce (S : Set V)).neighborFinset ⟨x, hxS⟩).card ≤
          ((G.neighborFinset x).erase y).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
        · intro u hu
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu
          rw [Finset.mem_coe]
          refine Finset.mem_erase.mpr ⟨?_, (SimpleGraph.mem_neighborFinset G x u.1).mpr hu⟩
          intro huy
          exact hy_notS (huy ▸ u.2)
        · intro a _ b _ hab
          exact Subtype.ext hab
      rw [Finset.card_erase_of_mem hy_nbr] at hle
      have hpos : 0 < (G.neighborFinset x).card := Finset.card_pos.mpr ⟨y, hy_nbr⟩
      omega
    exact lt_of_lt_of_le hlt (hdeg x)
  exact colorable_of_exists_degree_lt hS_conn hS_deg ⟨⟨x, hxS⟩, hx_deg_lt⟩

/-- If `G` is connected on at least 2 vertices, has maximum degree at most `Δ`, and has a
cut-vertex `x`, then `G` is `Δ`-colorable. -/
private lemma colorable_of_exists_cut_vertex {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hcard : 2 ≤ Fintype.card V)
    (hcut : ∃ x : V, ¬ (G.induce {v : V | v ≠ x}).Connected) :
    G.Colorable Δ := by
  obtain ⟨x, hx_not⟩ := hcut
  obtain ⟨C, hsep⟩ := exists_isSepComp_of_not_connected hcard hx_not
  obtain ⟨c₁⟩ := colorable_induce_sepComp hconn hdeg hsep
  obtain ⟨c₂⟩ := colorable_induce_sepComp hconn hdeg hsep.compl
  let S₁ : Finset V := insert x C
  let S₂ : Finset V := insert x (insert x C)ᶜ
  have hxS₁ : x ∈ S₁ := Finset.mem_insert_self x C
  have hxS₂ : x ∈ S₂ := Finset.mem_insert_self x _
  let σ : Equiv.Perm (Fin Δ) := Equiv.swap (c₂ ⟨x, hxS₂⟩) (c₁ ⟨x, hxS₁⟩)
  let c₂' : (G.induce (S₂ : Set V)).Coloring (Fin Δ) :=
    (G.induce (S₂ : Set V)).recolorOfEquiv σ c₂
  have hagree : c₂' ⟨x, hxS₂⟩ = c₁ ⟨x, hxS₁⟩ := by
    simp [c₂', σ]
  have hmemS₂ : ∀ v : V, v ∉ S₁ → v ∈ S₂ := fun v hv =>
    Finset.mem_insert_of_mem (Finset.mem_compl.mpr hv)
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v ∈ S₁ then c₁ ⟨v, hv⟩ else c₂' ⟨v, hmemS₂ v hv⟩) ?_⟩
  intro u v huv
  by_cases hu : u ∈ S₁
  · by_cases hv : v ∈ S₁
    · simp only [hu, hv, ↓reduceDIte]
      exact c₁.valid huv
    · simp only [hu, hv, ↓reduceDIte]
      have hux : u = x := by
        rcases Finset.mem_insert.mp hu with rfl | huC
        · rfl
        · rcases hsep.closed u huC v huv with hvC | hvx
          · exact (hv (Finset.mem_insert_of_mem hvC)).elim
          · exact (hv (hvx ▸ hxS₁)).elim
      subst hux
      rw [← hagree]
      exact c₂'.valid huv
  · by_cases hv : v ∈ S₁
    · simp only [hu, hv, ↓reduceDIte]
      have hvx : v = x := by
        rcases Finset.mem_insert.mp hv with rfl | hvC
        · rfl
        · rcases hsep.closed v hvC u huv.symm with huC | hux
          · exact (hu (Finset.mem_insert_of_mem huC)).elim
          · exact (hu (hux ▸ hxS₁)).elim
      subst hvx
      rw [← hagree]
      exact c₂'.valid huv
    · simp only [hu, hv, ↓reduceDIte]
      exact c₂'.valid huv

omit [DecidableEq V] in
/-- If `G` is `Δ`-regular (`3 ≤ Δ`), connected, not complete, and 2-connected, then `G` contains
a cherry `(u, v, w)` whose deletion `G - {u, v}` is connected. -/
private lemma exists_cherry_of_two_connected {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : 3 ≤ Δ) (hreg : G.IsRegularOfDegree Δ) (hne : G ≠ ⊤) (hconn : G.Connected)
    (h2conn : ∀ x : V, (G.induce {v : V | v ≠ x}).Connected) :
    ∃ u v w : V, u ≠ v ∧ G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj u v ∧
      (G.induce {x : V | x ≠ u ∧ x ≠ v}).Connected := by
  classical
  have : Nonempty V := hconn.nonempty
  have hcard_ge : 4 ≤ Fintype.card V := by
    have hlt := G.maxDegree_lt_card_verts
    rw [hreg.maxDegree_eq] at hlt
    omega
  by_cases h3 : ∃ u : V, ∀ v : V, v ≠ u → (G.induce {x : V | x ≠ u ∧ x ≠ v}).Connected
  · -- Subcase B1: some `G - {u}` is still 2-connected. Pick `v` at distance 2 from `u`.
    obtain ⟨u, hu_2conn⟩ := h3
    have hnonadj : ∃ z : V, z ≠ u ∧ ¬ G.Adj u z := by
      by_contra hall
      push Not at hall
      have hdeg_u : G.degree u = Fintype.card V - 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have heq : G.neighborFinset u = Finset.univ.erase u := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => (G.ne_of_adj h).symm, fun h => hall y h⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have hΔ_eq : Δ = Fintype.card V - 1 := (hreg u).symm.trans hdeg_u
      apply hne
      ext a b
      simp only [SimpleGraph.top_adj]
      refine ⟨G.ne_of_adj, fun hab => ?_⟩
      have hsub : G.neighborFinset a ⊆ Finset.univ.erase a := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy).symm, Finset.mem_univ y⟩
      have hcard_eq : (G.neighborFinset a).card = (Finset.univ.erase a).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg a, hΔ_eq,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have hb : b ∈ G.neighborFinset a := by
        rw [heq]
        exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      exact (SimpleGraph.mem_neighborFinset G a b).mp hb
    obtain ⟨z, hzu, huz_nadj⟩ := hnonadj
    obtain ⟨p⟩ := hconn u z
    -- Walk along `p` from `u` to `z` to find the first vertex not equal or adjacent to `u`.
    have hfind : ∀ {a b : V} (w : G.Walk a b), (a = u ∨ G.Adj u a) → b ≠ u → ¬ G.Adj u b →
        ∃ v w0 : V, v ≠ u ∧ G.Adj u w0 ∧ G.Adj v w0 ∧ ¬ G.Adj u v := by
      intro a b w ha hb hbnadj
      induction w with
      | nil =>
        rcases ha with rfl | hadj
        · exact (hb rfl).elim
        · exact (hbnadj hadj).elim
      | @cons a' b' c' hadj rest ih =>
        by_cases hb' : b' = u ∨ G.Adj u b'
        · exact ih hb' hb hbnadj
        · push Not at hb'
          rcases ha with rfl | hua'
          · exact (hb'.2 hadj).elim
          · exact ⟨b', a', hb'.1, hua', hadj.symm, hb'.2⟩
    obtain ⟨v, w, hvu, huw, hvw, huv_nadj⟩ := hfind p (Or.inl rfl) hzu huz_nadj
    exact ⟨u, v, w, hvu.symm, huw, hvw, huv_nadj, hu_2conn v hvu⟩
  · -- Subcase B2: for every `w`, `G - {w}` has a cut-vertex.
    push Not at h3
    obtain ⟨w⟩ := ‹Nonempty V›
    obtain ⟨c0, hc0_ne, hc0_not⟩ := h3 w
    let W := {x : V // x ≠ w}
    let H : SimpleGraph W := G.induce {x : V | x ≠ w}
    have hH_conn : H.Connected := h2conn w
    have hW_card : 2 ≤ Fintype.card W := by
      have : Fintype.card W = Fintype.card V - 1 := by
        simp [W]
      omega
    -- `⟨c0, hc0_ne⟩` is a cut-vertex of `H`.
    have hc0_cut : ¬ (H.induce {v : W | v ≠ ⟨c0, hc0_ne⟩}).Connected := by
      intro hconn_sub
      apply hc0_not
      let iso : (H.induce {v : W | v ≠ ⟨c0, hc0_ne⟩}) ≃g G.induce {x : V | x ≠ w ∧ x ≠ c0} :=
        { toFun := fun x => ⟨x.1.1, ⟨x.1.2, fun h => x.2 (Subtype.ext h)⟩⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
          left_inv := fun x => by cases x; rfl
          right_inv := fun x => by cases x; rfl
          map_rel_iff' := by intro a b; rfl }
      exact iso.connected_iff.mp hconn_sub
    obtain ⟨C0, hC0_sep⟩ := exists_isSepComp_of_not_connected hW_card hc0_cut
    -- Choose a separating pair `(c₁, C₁)` in `H` of minimal cardinality `C₁.card`.
    classical
    let sepPairs : Finset (W × Finset W) :=
      Finset.univ.filter fun p => IsSepComp H p.1 p.2
    have hsep_ne : sepPairs.Nonempty :=
      ⟨(⟨c0, hc0_ne⟩, C0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC0_sep⟩⟩
    obtain ⟨⟨c₁, C₁⟩, h1_mem, h1_min⟩ :=
      Finset.exists_min_image sepPairs (fun p => p.2.card) hsep_ne
    have h1_sep : IsSepComp H c₁ C₁ := (Finset.mem_filter.mp h1_mem).2
    -- Choose `(c₂, C₂)` minimal among separating pairs with `Disjoint C₂ (insert c₁ C₁)`.
    let sepPairs2 : Finset (W × Finset W) :=
      sepPairs.filter fun p => Disjoint p.2 (insert c₁ C₁)
    have hsep2_ne : sepPairs2.Nonempty := by
      refine ⟨(c₁, (insert c₁ C₁)ᶜ), Finset.mem_filter.mpr ⟨?_, disjoint_compl_left⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_sep.compl⟩
    obtain ⟨⟨c₂, C₂⟩, h2_mem, h2_min⟩ :=
      Finset.exists_min_image sepPairs2 (fun p => p.2.card) hsep2_ne
    have h2_sep : IsSepComp H c₂ C₂ :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp h2_mem).1).2
    have h2_disj : Disjoint C₂ (insert c₁ C₁) := (Finset.mem_filter.mp h2_mem).2
    -- `c₂ ∉ C₁` since `c₂` has a neighbor in `C₂` and `C₂` is disjoint from `insert c₁ C₁`.
    have hc2_not_C1 : c₂ ∉ C₁ := by
      intro hc2_C1
      obtain ⟨z, hzC2, hc2z⟩ := h2_sep.exists_adj_center hH_conn
      rcases h1_sep.closed c₂ hc2_C1 z hc2z with hzC1 | hzc1
      · exact Finset.disjoint_left.mp h2_disj hzC2 (Finset.mem_insert_of_mem hzC1)
      · exact Finset.disjoint_left.mp h2_disj hzC2 (hzc1 ▸ Finset.mem_insert_self c₁ C₁)
    -- Helper: if `(c, C)` is minimal (within a downward-closed family), no `a ∈ C` is a cut-vertex of `H`.
    have hno_cut : ∀ {c : W} {C : Finset W} (hsep : IsSepComp H c C)
        (hmin : ∀ c' C', IsSepComp H c' C' → C' ⊆ C → C.card ≤ C'.card)
        {a : W}, a ∈ C → (H.induce {v : W | v ≠ a}).Connected := by
      intro c C hsep hmin a haC
      by_contra hnot
      obtain ⟨D, hD_sep⟩ := exists_isSepComp_of_not_connected hW_card hnot
      -- Pick the side `D'` of `a` not containing `c`.
      have hca : c ≠ a := fun h => hsep.not_mem (h ▸ haC)
      obtain ⟨D', hD'_sep, hc_not_D'⟩ : ∃ D' : Finset W, IsSepComp H a D' ∧ c ∉ D' := by
        by_cases hcD : c ∈ D
        · refine ⟨(insert a D)ᶜ, hD_sep.compl, ?_⟩
          simp [hcD]
        · exact ⟨D, hD_sep, hcD⟩
      -- Every vertex `x ∈ D'` must lie in `C`: otherwise `x` reaches `c` avoiding `C` (hence avoiding `a`),
      -- contradicting `IsSepComp H a D'` and `c ∉ D'`.
      have hD'_sub : D' ⊆ C := by
        intro x hxD'
        by_contra hxC
        obtain ⟨p⟩ := hH_conn x c
        obtain ⟨q, -, hq_avoid⟩ := walk_avoid_sepComp hsep hxC hsep.not_mem p
        have hstay : ∀ {y v0 : W} (w0 : H.Walk y v0), v0 = c → y ∈ D' →
            (∀ z ∈ w0.support, z ∉ C) → False := by
          intro y v0 w0 hv0 hyD' hwavoid
          induction w0 with
          | nil => exact hc_not_D' (hv0 ▸ hyD')
          | @cons y' z' _ hadj rest ih =>
            have hz_avoid : ∀ z ∈ rest.support, z ∉ C :=
              fun z hz => hwavoid z (List.mem_cons_of_mem y' hz)
            rcases hD'_sep.closed y' hyD' z' hadj with hz'D' | hz'a
            · exact ih hv0 hz'D' hz_avoid
            · exact hwavoid z' (List.mem_cons_of_mem y' rest.start_mem_support) (hz'a ▸ haC)
        exact hstay q rfl hxD' hq_avoid
      have hlt : D'.card < C.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hD'_sub, ?_⟩)
        intro heq
        exact hD'_sep.not_mem (heq ▸ haC)
      have hge := hmin a D' hD'_sep hD'_sub
      omega
    have h1_nocut : ∀ a ∈ C₁, (H.induce {v : W | v ≠ a}).Connected := by
      intro a ha
      refine hno_cut h1_sep (fun c' C' hsep' _ => ?_) ha
      exact h1_min (c', C') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep'⟩)
    have h2_nocut : ∀ a ∈ C₂, (H.induce {v : W | v ≠ a}).Connected := by
      intro a ha
      refine hno_cut h2_sep (fun c' C' hsep' hsub => ?_) ha
      have hdisj' : Disjoint C' (insert c₁ C₁) := Finset.disjoint_of_subset_left hsub h2_disj
      exact h2_min (c', C') (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep'⟩, hdisj'⟩)
    -- `w` has a neighbor in `C₁` and a neighbor in `C₂` (since `G` is 2-connected).
    have hex_w_adj : ∀ {c : W} {C : Finset W}, IsSepComp H c C → ∃ a ∈ C, G.Adj w a.1 := by
      intro c C hsep
      by_contra hall
      push Not at hall
      obtain ⟨a0, ha0⟩ := hsep.nonempty
      have hconn_c := h2conn c.1
      have hw_ne : w ≠ c.1 := c.2.symm
      have ha0_ne : a0.1 ≠ c.1 := fun h => hsep.not_mem (Subtype.ext h ▸ ha0)
      obtain ⟨p⟩ := hconn_c ⟨a0.1, ha0_ne⟩ ⟨w, hw_ne⟩
      -- Every vertex on `p` would have to stay in `C`, contradicting that `p` ends at `w`.
      have htrap : ∀ {x y : {v : V // v ≠ c.1}} (q : (G.induce {v : V | v ≠ c.1}).Walk x y),
          y.1 = w → (∃ a ∈ C, a.1 = x.1) → False := by
        intro x y q hyw hx
        induction q with
        | nil =>
          obtain ⟨a, -, haw⟩ := hx
          exact a.2 (haw.trans hyw)
        | @cons x' y' _ hadj rest ih =>
          obtain ⟨a, haC, hax⟩ := hx
          have hay' : G.Adj a.1 y'.1 := by rw [hax]; exact hadj
          by_cases hy'w : y'.1 = w
          · exact hall a haC (by rw [hy'w] at hay'; exact hay'.symm)
          · have hHad : H.Adj a ⟨y'.1, hy'w⟩ := hay'
            rcases hsep.closed a haC ⟨y'.1, hy'w⟩ hHad with hyC | hyc
            · exact ih hyw ⟨⟨y'.1, hy'w⟩, hyC, rfl⟩
            · exact y'.2 (congrArg Subtype.val hyc)
      exact htrap p rfl ⟨a0, ha0, rfl⟩
    obtain ⟨u, huC1, hwu⟩ := hex_w_adj h1_sep
    obtain ⟨v, hvC2, hwv⟩ := hex_w_adj h2_sep
    have huv_ne : u.1 ≠ v.1 := by
      intro heq
      have : u = v := Subtype.ext heq
      exact Finset.disjoint_left.mp h2_disj (this ▸ hvC2) (Finset.mem_insert_of_mem huC1)
    have huv_nadj : ¬ G.Adj u.1 v.1 := by
      intro hadj
      rcases h1_sep.closed u huC1 v hadj with hvC1 | hvc1
      · exact Finset.disjoint_left.mp h2_disj hvC2 (Finset.mem_insert_of_mem hvC1)
      · exact Finset.disjoint_left.mp h2_disj hvC2 (hvc1 ▸ Finset.mem_insert_self c₁ C₁)
    -- Show `G - {u.1, v.1}` is connected by showing every vertex reaches `c₁.1`.
    refine ⟨u.1, v.1, w, huv_ne, hwu.symm, hwv.symm, huv_nadj, ?_⟩
    have hc1_ok : c₁.1 ≠ u.1 ∧ c₁.1 ≠ v.1 := by
      refine ⟨fun h => h1_sep.not_mem (Subtype.ext h ▸ huC1), fun h => ?_⟩
      exact Finset.disjoint_left.mp h2_disj hvC2 (Subtype.ext h ▸ Finset.mem_insert_self c₁ C₁)
    let Uset : Set V := {x : V | x ≠ u.1 ∧ x ≠ v.1}
    have : Nonempty {x : V // x ∈ Uset} := ⟨⟨c₁.1, hc1_ok⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    suffices hreach : ∀ y : {x : V // x ∈ Uset},
        (G.induce Uset).Reachable y ⟨c₁.1, hc1_ok⟩ by
      exact (hreach a).trans (hreach b).symm
    -- First, every `x : W` outside `C₁ ∪ C₂` reaches `c₁` in `H` avoiding `C₁ ∪ C₂`, hence in `G[Uset]`.
    have hreach_out : ∀ x : W, x ∉ C₁ → x ∉ C₂ →
        ∃ (hx : x.1 ∈ Uset), (G.induce Uset).Reachable ⟨x.1, hx⟩ ⟨c₁.1, hc1_ok⟩ := by
      intro x hx1 hx2
      have hx_ok : x.1 ∈ Uset :=
        ⟨fun h => hx1 (Subtype.ext h ▸ huC1), fun h => hx2 (Subtype.ext h ▸ hvC2)⟩
      obtain ⟨p⟩ := hH_conn x c₁
      obtain ⟨q₁, -, hq₁_avoid⟩ := walk_avoid_sepComp h1_sep hx1 h1_sep.not_mem p
      have hc1_not_C2 : c₁ ∉ C₂ :=
        fun h => Finset.disjoint_left.mp h2_disj h (Finset.mem_insert_self c₁ C₁)
      obtain ⟨q₂, hq₂_sub, hq₂_avoid⟩ := walk_avoid_sepComp h2_sep hx2 hc1_not_C2 q₁
      let qG := q₂.map (SimpleGraph.Embedding.induce {x : V | x ≠ w}).toHom
      have hqG_in : ∀ z ∈ qG.support, z ∈ Uset := by
        intro z hz
        dsimp only [qG] at hz
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact ⟨fun h => hq₁_avoid y (hq₂_sub y hy) (Subtype.ext h ▸ huC1),
          fun h => hq₂_avoid y hy (Subtype.ext h ▸ hvC2)⟩
      exact ⟨hx_ok, ⟨qG.induce Uset hqG_in⟩⟩
    have hc2_reach : ∃ (hc2_ok : c₂.1 ∈ Uset),
        (G.induce Uset).Reachable ⟨c₂.1, hc2_ok⟩ ⟨c₁.1, hc1_ok⟩ :=
      hreach_out c₂ hc2_not_C1 h2_sep.not_mem
    -- Every `x : W` with `x.1 ∈ Uset` reaches `c₁.1` in `G[Uset]`.
    have hreach_W : ∀ (x : W) (hx : x.1 ∈ Uset),
        (G.induce Uset).Reachable ⟨x.1, hx⟩ ⟨c₁.1, hc1_ok⟩ := by
      intro x hx
      by_cases hx1 : x ∈ C₁
      · have hxu : x ≠ u := fun h => hx.1 (congrArg Subtype.val h)
        have hc1u : c₁ ≠ u := fun h => hc1_ok.1 (congrArg Subtype.val h)
        obtain ⟨p⟩ := h1_nocut u huC1 ⟨x, hxu⟩ ⟨c₁, hc1u⟩
        let pH := p.map (SimpleGraph.Embedding.induce {v : W | v ≠ u}).toHom
        let qH := pH.takeUntil c₁ pH.end_mem_support
        have hqH_avoid_u : ∀ y ∈ qH.support, y ≠ u := by
          intro y hy
          have hy' := SimpleGraph.Walk.support_takeUntil_subset_support pH pH.end_mem_support hy
          dsimp only [pH] at hy'
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hy'
          obtain ⟨z, -, rfl⟩ := hy'
          exact z.2
        have hqH_in : ∀ y ∈ qH.support, y ∈ insert c₁ C₁ :=
          walk_inside_sepComp h1_sep hx1 pH
        let qG := qH.map (SimpleGraph.Embedding.induce {x : V | x ≠ w}).toHom
        have hqG_in : ∀ z ∈ qG.support, z ∈ Uset := by
          intro z hz
          dsimp only [qG] at hz
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          refine ⟨fun h => hqH_avoid_u y hy (Subtype.ext h), fun h => ?_⟩
          exact Finset.disjoint_left.mp h2_disj (Subtype.ext h ▸ hvC2) (hqH_in y hy)
        exact ⟨qG.induce Uset hqG_in⟩
      · by_cases hx2 : x ∈ C₂
        · have hxv : x ≠ v := fun h => hx.2 (congrArg Subtype.val h)
          have hc2v : c₂ ≠ v := fun h => h2_sep.not_mem (h ▸ hvC2)
          obtain ⟨p⟩ := h2_nocut v hvC2 ⟨x, hxv⟩ ⟨c₂, hc2v⟩
          let pH := p.map (SimpleGraph.Embedding.induce {w0 : W | w0 ≠ v}).toHom
          let qH := pH.takeUntil c₂ pH.end_mem_support
          have hqH_avoid_v : ∀ y ∈ qH.support, y ≠ v := by
            intro y hy
            have hy' := SimpleGraph.Walk.support_takeUntil_subset_support pH pH.end_mem_support hy
            dsimp only [pH] at hy'
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hy'
            obtain ⟨z, -, rfl⟩ := hy'
            exact z.2
          have hqH_in : ∀ y ∈ qH.support, y ∈ insert c₂ C₂ :=
            walk_inside_sepComp h2_sep hx2 pH
          let qG := qH.map (SimpleGraph.Embedding.induce {x : V | x ≠ w}).toHom
          have hqG_in : ∀ z ∈ qG.support, z ∈ Uset := by
            intro z hz
            dsimp only [qG] at hz
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
            obtain ⟨y, hy, rfl⟩ := hz
            refine ⟨fun h => ?_, fun h => hqH_avoid_v y hy (Subtype.ext h)⟩
            have hyu : y = u := Subtype.ext h
            rcases Finset.mem_insert.mp (hqH_in y hy) with hyc2 | hyC2
            · exact hc2_not_C1 (hyc2 ▸ hyu ▸ huC1)
            · exact Finset.disjoint_left.mp h2_disj hyC2 (Finset.mem_insert_of_mem (hyu ▸ huC1))
          obtain ⟨hc2_ok, hc2_r⟩ := hc2_reach
          exact SimpleGraph.Reachable.trans ⟨qG.induce Uset hqG_in⟩ hc2_r
        · obtain ⟨_, hr⟩ := hreach_out x hx1 hx2
          exact hr
    intro y
    by_cases hyw : y.1 = w
    · -- `w` has degree `Δ ≥ 3`, so it has a neighbor `z` distinct from `u.1` and `v.1`.
      have hcard_lt : ({u.1, v.1} : Finset V).card < (G.neighborFinset w).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w]
        have hle2 : ({u.1, v.1} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨z, hz_nbr, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hwz : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp hz_nbr
      have hzw : z ≠ w := (G.ne_of_adj hwz).symm
      have hz_ok : z ∈ Uset := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
        exact hz_not
      have hadj : (G.induce Uset).Adj y ⟨z, hz_ok⟩ := by
        change G.Adj y.1 z
        rw [hyw]
        exact hwz
      exact hadj.reachable.trans (hreach_W ⟨z, hzw⟩ hz_ok)
    · exact hreach_W ⟨y.1, hyw⟩ y.2

omit [DecidableEq V] in
/-- A finite connected 2-regular graph on an even number of vertices is 2-colorable. -/
private lemma colorable_two_of_two_regular_even {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) (heven : Even (Fintype.card V)) :
    G.Colorable 2 := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hv0_deg : (G.neighborFinset v0).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v0]
  obtain ⟨v1, hv1_nbr⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v0).card)
  have hv01 : G.Adj v0 v1 := (SimpleGraph.mem_neighborFinset G v0 v1).mp hv1_nbr
  -- Given a vertex `b` and a neighbor `a` of `b`, pick the unique other neighbor of `b`.
  have hex_other : ∀ (a b : V), G.Adj a b → ∃ c : V, G.Adj b c ∧ c ≠ a := by
    intro a b hab
    have hcard : ((G.neighborFinset b).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G b a).mpr hab.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hreg b]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset b).erase a).card)
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hc
    exact ⟨c, hc.2, hc.1⟩
  let step : V × V → V × V := fun p =>
    if h : G.Adj p.1 p.2 then (p.2, (hex_other p.1 p.2 h).choose) else (p.2, p.1)
  let seq : ℕ → V × V := fun n => step^[n] (v0, v1)
  let f : ℕ → V := fun n => (seq n).1
  have hseq_adj : ∀ n : ℕ, G.Adj (seq n).1 (seq n).2 := by
    intro n
    induction n with
    | zero => exact hv01
    | succ n ih =>
      simp only [seq, Function.iterate_succ_apply']
      dsimp only [step]
      split_ifs with h
      · exact (hex_other (seq n).1 (seq n).2 h).choose_spec.1
      · exact (h ih).elim
  have hseq_snd : ∀ n : ℕ, (seq n).2 = f (n + 1) := by
    intro n
    simp only [f, seq, Function.iterate_succ_apply']
    dsimp only [step]
    split_ifs with h
    · rfl
    · exact (h (hseq_adj n)).elim
  have hf_adj : ∀ n : ℕ, G.Adj (f n) (f (n + 1)) := by
    intro n
    rw [← hseq_snd n]
    exact hseq_adj n
  have hf_ne_two : ∀ n : ℕ, f (n + 2) ≠ f n := by
    intro n
    have h1 : f (n + 2) = (seq (n + 1)).2 := (hseq_snd (n + 1)).symm
    rw [h1]
    simp only [seq, Function.iterate_succ_apply']
    dsimp only [step]
    split_ifs with h
    · exact (hex_other (seq n).1 (seq n).2 h).choose_spec.2
    · exact (h (hseq_adj n)).elim
  have hf_nbrs : ∀ (n : ℕ) (x : V), G.Adj (f (n + 1)) x → x = f n ∨ x = f (n + 2) := by
    intro n x hx
    have hsub : ({f n, f (n + 2)} : Finset V) ⊆ G.neighborFinset (f (n + 1)) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [SimpleGraph.mem_neighborFinset]
      rcases hy with rfl | rfl
      · exact (hf_adj n).symm
      · exact hf_adj (n + 1)
    have hcard : ({f n, f (n + 2)} : Finset V).card = (G.neighborFinset (f (n + 1))).card := by
      rw [Finset.card_pair (hf_ne_two n).symm, SimpleGraph.card_neighborFinset_eq_degree,
        hreg (f (n + 1))]
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hx' : x ∈ ({f n, f (n + 2)} : Finset V) :=
      heq.symm ▸ (SimpleGraph.mem_neighborFinset G (f (n + 1)) x).mpr hx
    simpa using hx'
  -- Find the smallest `m > 0` where `f` repeats an earlier value.
  have hex_rep : ∃ m : ℕ, 0 < m ∧ ∃ i < m, f i = f m := by
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨b, by omega, a, hlt, hab_eq⟩
    · exact ⟨a, by omega, b, hgt, hab_eq.symm⟩
  let m : ℕ := Nat.find hex_rep
  have hm_spec : 0 < m ∧ ∃ i < m, f i = f m := Nat.find_spec hex_rep
  have hm_min : ∀ j < m, 0 < j → ∀ i < j, f i ≠ f j := by
    intro j hjm hj0 i hij heq
    exact Nat.find_min hex_rep hjm ⟨hj0, i, hij, heq⟩
  -- The first repeat must hit `f 0`.
  have hfm0 : f m = f 0 := by
    obtain ⟨i, him, hfim⟩ := hm_spec.2
    by_cases hi0 : i = 0
    · exact (hi0 ▸ hfim).symm
    · exfalso
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      obtain ⟨m', hm'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hadj : G.Adj (f (i' + 1)) (f m') := by
        rw [hfim, hm'_eq]
        exact (hf_adj m').symm
      rcases hf_nbrs i' (f m') hadj with h1 | h2
      · exact hm_min m' (by omega) (by omega) i' (by omega) h1.symm
      · by_cases hlt : i' + 2 < m'
        · exact hm_min m' (by omega) (by omega) (i' + 2) hlt h2.symm
        · by_cases heq2 : i' + 2 = m'
          · have : f (i' + 1) = f (i' + 3) := by
              rw [hfim, hm'_eq, ← heq2]
            exact hf_ne_two (i' + 1) this.symm
          · have : m' = i' + 1 := by omega
            have hne := G.ne_of_adj (hf_adj m')
            rw [Nat.succ_eq_add_one] at hm'_eq
            rw [← hm'_eq, ← hfim, this] at hne
            exact hne rfl
  have hm3 : 3 ≤ m := by
    have h1 : m ≠ 1 := by
      intro h1
      have : f 1 = f 0 := h1 ▸ hfm0
      exact (G.ne_of_adj (hf_adj 0)).symm this
    have h2 : m ≠ 2 := by
      intro h2
      have : f 2 = f 0 := h2 ▸ hfm0
      exact hf_ne_two 0 this
    omega
  have hf_inj : ∀ a < m, ∀ b < m, f a = f b → a = b := by
    intro a ham b hbm hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hm_min b hbm (by omega) a hlt hab).elim
    · rfl
    · exact (hm_min a ham (by omega) b hgt hab.symm).elim
  -- Every vertex of `G` lies in `S = {f 0, ..., f (m - 1)}`.
  let S : Finset V := (Finset.range m).image f
  have hS_closed : ∀ x ∈ S, ∀ y : V, G.Adj x y → y ∈ S := by
    intro x hx y hxy
    rw [Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have hsub : ({f 1, f (m - 1)} : Finset V) ⊆ G.neighborFinset (f 0) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact hf_adj 0
        · have : G.Adj (f (m - 1)) (f m) := by
            have hm' : m - 1 + 1 = m := by omega
            simpa [hm'] using hf_adj (m - 1)
          exact hfm0 ▸ this.symm
      have hne1 : f 1 ≠ f (m - 1) := by
        intro heq
        have := hf_inj 1 (by omega) (m - 1) (by omega) heq
        omega
      have hcard : ({f 1, f (m - 1)} : Finset V).card = (G.neighborFinset (f 0)).card := by
        rw [Finset.card_pair hne1, SimpleGraph.card_neighborFinset_eq_degree, hreg (f 0)]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hy' : y ∈ ({f 1, f (m - 1)} : Finset V) :=
        heq.symm ▸ (SimpleGraph.mem_neighborFinset G (f 0) y).mpr hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
      rw [Finset.mem_image]
      rcases hy' with rfl | rfl
      · exact ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rcases hf_nbrs k' y hxy with rfl | rfl
      · exact Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases hk2 : k' + 2 = m
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hfm0.symm ▸ hk2 ▸ rfl⟩
        · exact Finset.mem_image.mpr ⟨k' + 2, Finset.mem_range.mpr (by omega), rfl⟩
  have hS_univ : S = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨p⟩ := hconn (f 0) x
    have hf0S : f 0 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hstay : ∀ {a b : V} (w0 : G.Walk a b), a ∈ S → b ∈ S := by
      intro a b w0 ha
      induction w0 with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hS_closed _ ha _ hadj)
    exact hstay p hf0S
  have hm_eq_card : m = Fintype.card V := by
    have hcard : S.card = (Finset.range m).card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      exact hf_inj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab
    rw [hS_univ, Finset.card_univ, Finset.card_range] at hcard
    exact hcard.symm
  have hm_even : Even m := hm_eq_card ▸ heven
  -- Build the 2-coloring by sending `f k` to `k % 2`.
  have hsurj : ∀ x : V, ∃ k < m, f k = x := by
    intro x
    have hx : x ∈ S := hS_univ ▸ Finset.mem_univ x
    obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp hx
    exact ⟨k, Finset.mem_range.mp hk, hfk⟩
  let idx : V → ℕ := fun x => (hsurj x).choose
  have hidx_lt : ∀ x : V, idx x < m := fun x => (hsurj x).choose_spec.1
  have hidx_eq : ∀ x : V, f (idx x) = x := fun x => (hsurj x).choose_spec.2
  refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨idx x % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro x y hxy
  have hmod_ne : idx x % 2 ≠ idx y % 2 := by
    set a := idx x
    set b := idx y
    have ha : a < m := hidx_lt x
    have hb : b < m := hidx_lt y
    have hab : G.Adj (f a) (f b) := by rwa [hidx_eq x, hidx_eq y]
    obtain ⟨t, ht⟩ := hm_even
    by_cases ha0 : a = 0
    · rw [ha0] at hab ⊢
      have hsub : ({f 1, f (m - 1)} : Finset V) ⊆ G.neighborFinset (f 0) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact hf_adj 0
        · have : G.Adj (f (m - 1)) (f m) := by
            have hm' : m - 1 + 1 = m := by omega
            simpa [hm'] using hf_adj (m - 1)
          exact hfm0 ▸ this.symm
      have hne1 : f 1 ≠ f (m - 1) := by
        intro heq
        have := hf_inj 1 (by omega) (m - 1) (by omega) heq
        omega
      have hcard : ({f 1, f (m - 1)} : Finset V).card = (G.neighborFinset (f 0)).card := by
        rw [Finset.card_pair hne1, SimpleGraph.card_neighborFinset_eq_degree, hreg (f 0)]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hfb : f b ∈ ({f 1, f (m - 1)} : Finset V) :=
        heq.symm ▸ (SimpleGraph.mem_neighborFinset G (f 0) (f b)).mpr hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfb
      rcases hfb with h1 | h2
      · have : b = 1 := hf_inj b hb 1 (by omega) h1
        omega
      · have : b = m - 1 := hf_inj b hb (m - 1) (by omega) h2
        omega
    · obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      rw [ha'] at hab
      rcases hf_nbrs a' (f b) hab with h1 | h2
      · have : b = a' := hf_inj b hb a' (by omega) h1
        omega
      · by_cases ha2 : a' + 2 = m
        · have : b = 0 := hf_inj b hb 0 (by omega) (by rw [h2, ha2, hfm0])
          omega
        · have : b = a' + 2 := hf_inj b hb (a' + 2) (by omega) h2
          omega
  intro heq
  exact hmod_ne (congrArg Fin.val heq)

end Helpers

end Brooks

public section

namespace SimpleGraph

/-- **Brooks's theorem** for `G.maxDegree ≥ 3`: any finite connected simple graph `G` with
`3 ≤ G.maxDegree` and `G ≠ ⊤` is `G.maxDegree`-colorable. -/
theorem brooks_colorable_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree) (hne : G ≠ ⊤) :
    G.Colorable G.maxDegree := by
  have : Nonempty V := hconn.nonempty
  by_cases hreg : G.IsRegularOfDegree G.maxDegree
  · have hcard : 2 ≤ Fintype.card V := by
      have hlt := G.maxDegree_lt_card_verts
      omega
    by_cases hcut : ∃ x : V, ¬ (G.induce {v : V | v ≠ x}).Connected
    · exact Brooks.colorable_of_exists_cut_vertex hconn G.degree_le_maxDegree hcard hcut
    · push Not at hcut
      obtain ⟨u, v, w, huv_ne, huw, hvw, huv_nadj, hconn_uv⟩ :=
        Brooks.exists_cherry_of_two_connected hΔ hreg hne hconn hcut
      exact Brooks.colorable_of_cherry (by omega) G.degree_le_maxDegree
        huv_ne huw hvw huv_nadj hconn_uv
  · have hlt : ∃ r : V, G.degree r < G.maxDegree := by
      by_contra hall
      push Not at hall
      apply hreg
      intro v
      exact le_antisymm (G.degree_le_maxDegree v) (hall v)
    exact Brooks.colorable_of_exists_degree_lt hconn G.degree_le_maxDegree hlt

/-- **Brooks's theorem**: any finite connected simple graph `G` that is neither a complete graph
(`G ≠ ⊤`) nor an odd cycle (`¬ (G.IsRegularOfDegree 2 ∧ Odd (Fintype.card V))`) is
`G.maxDegree`-colorable. -/
theorem brooks_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hne : G ≠ ⊤)
    (hodd : ¬ (G.IsRegularOfDegree 2 ∧ Odd (Fintype.card V))) :
    G.Colorable G.maxDegree := by
  have : Nonempty V := hconn.nonempty
  match hΔ : G.maxDegree with
  | 0 =>
    -- `G.maxDegree = 0`: `G = ⊥` and `G.Connected` force `Fintype.card V = 1`, so `G = ⊤`.
    exfalso
    apply hne
    have hbot : G = ⊥ := G.maxDegree_eq_zero_iff.mp hΔ
    ext u v
    simp only [SimpleGraph.top_adj]
    refine ⟨G.ne_of_adj, fun huv => ?_⟩
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact (huv rfl).elim
    | cons hadj _ =>
      rw [hbot] at hadj
      exact hadj.elim
  | 1 =>
    -- `G.maxDegree = 1`: `G.Connected` forces `G` to be `K₂`, so `G = ⊤`.
    exfalso
    apply hne
    have hne_bot : G ≠ ⊥ := fun hb => by rw [G.maxDegree_eq_zero_iff.mpr hb] at hΔ; omega
    obtain ⟨a, b, hab⟩ : ∃ a b : V, G.Adj a b := by
      by_contra hall
      push Not at hall
      apply hne_bot
      ext u v
      simp [hall u v]
    have ha_only : ∀ y : V, G.Adj a y → y = b := by
      intro y hay
      have hle : G.degree a ≤ 1 := hΔ ▸ G.degree_le_maxDegree a
      have hsub : ({b, y} : Finset V) ⊆ G.neighborFinset a := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl <;> assumption
      by_contra hyb
      have h2 : 2 ≤ (G.neighborFinset a).card := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair (Ne.symm hyb)] at this
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
      omega
    have hb_only : ∀ y : V, G.Adj b y → y = a := by
      intro y hby
      have hle : G.degree b ≤ 1 := hΔ ▸ G.degree_le_maxDegree b
      have hsub : ({a, y} : Finset V) ⊆ G.neighborFinset b := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact hab.symm
        · exact hby
      by_contra hya
      have h2 : 2 ≤ (G.neighborFinset b).card := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair (Ne.symm hya)] at this
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
      omega
    have hall : ∀ x : V, x = a ∨ x = b := by
      intro x
      obtain ⟨p⟩ := hconn a x
      have hstay : ∀ {u v : V} (w0 : G.Walk u v), (u = a ∨ u = b) → (v = a ∨ v = b) := by
        intro u v w0 hu
        induction w0 with
        | nil => exact hu
        | cons hadj _ ih =>
          rcases hu with rfl | rfl
          · exact ih (Or.inr (ha_only _ hadj))
          · exact ih (Or.inl (hb_only _ hadj))
      exact hstay p (Or.inl rfl)
    ext u v
    simp only [SimpleGraph.top_adj]
    refine ⟨G.ne_of_adj, fun huv => ?_⟩
    rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl
    · exact (huv rfl).elim
    · exact hab
    · exact hab.symm
    · exact (huv rfl).elim
  | 2 =>
    -- `G.maxDegree = 2`: either some vertex has degree `< 2` or `G` is 2-regular of even order.
    by_cases hreg : G.IsRegularOfDegree 2
    · have heven : Even (Fintype.card V) := by
        rw [← Nat.not_odd_iff_even]
        intro hodd_card
        exact hodd ⟨hreg, hodd_card⟩
      exact Brooks.colorable_two_of_two_regular_even hconn hreg heven
    · have hlt : ∃ r : V, G.degree r < 2 := by
        by_contra hall
        push Not at hall
        apply hreg
        intro v
        exact le_antisymm (hΔ ▸ G.degree_le_maxDegree v) (hall v)
      exact Brooks.colorable_of_exists_degree_lt hconn
        (fun v => hΔ ▸ G.degree_le_maxDegree v) hlt
  | n + 3 =>
    have h3 : 3 ≤ G.maxDegree := by omega
    have hcol := G.brooks_colorable_of_three_le hconn h3 hne
    rwa [hΔ] at hcol

/-- **Brooks's theorem** (chromatic number form): for any finite connected simple graph `G`
that is neither a complete graph nor an odd cycle, `G.chromaticNumber ≤ G.maxDegree`. -/
theorem brooks_chromaticNumber_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hne : G ≠ ⊤)
    (hodd : ¬ (G.IsRegularOfDegree 2 ∧ Odd (Fintype.card V))) :
    G.chromaticNumber ≤ G.maxDegree :=
  (G.brooks_colorable hconn hne hodd).chromaticNumber_le

end SimpleGraph

end
