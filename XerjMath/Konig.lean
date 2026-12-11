module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Kőnig's theorem (graph theory)

This file proves Kőnig's theorem (`Q897769` in the Xerj Math observatory / Mathlib 1000+ list):
in any finite bipartite graph, the maximum cardinality of a matching equals the minimum
cardinality of a vertex cover.

* `SimpleGraph.Subgraph.IsMatching.ncard_edgeSet_le_of_isVertexCover`: weak duality
  `M.edgeSet.ncard ≤ C.ncard` for any matching `M` and vertex cover `C` in a finite graph.
* `SimpleGraph.Colorable.konig`: for any finite 2-colorable (bipartite) graph `G`, there exist a
  matching `M` and a vertex cover `C` with `M.edgeSet.ncard = C.ncard`.
* `SimpleGraph.Colorable.konig_eq_vertexCoverNum`: for any finite 2-colorable graph `G`, there
  exists a matching `M` whose edge count equals `G.vertexCoverNum`.
-/

open Finset SimpleGraph

namespace Konig

private lemma exists_hall_matching_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (col : G.Coloring (Fin 2)) (C : Finset V)
    (hC : G.IsVertexCover (C : Set V))
    (hC_min : ∀ C' : Finset V, G.IsVertexCover (C' : Set V) → C.card ≤ C'.card)
    (a b : Fin 2) (hab : a ≠ b) :
    let A : Finset V := Finset.univ.filter (fun v => col v = a)
    let B : Finset V := Finset.univ.filter (fun v => col v = b)
    let CA : Finset V := C ∩ A
    let CB : Finset V := C ∩ B
    ∃ f : CA → V, Function.Injective f ∧ ∀ u : CA, f u ∈ B \ CB ∧ G.Adj u.1 (f u) := by
  intro A B CA CB
  let t : CA → Finset V := fun u => (B \ CB).filter (fun w => G.Adj u.1 w)
  have hhall : ∀ S : Finset CA, S.card ≤ (S.biUnion t).card := by
    intro S
    let SV : Finset V := S.image Subtype.val
    let NS : Finset V := S.biUnion t
    have hSV_card : SV.card = S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    have hSV_sub_CA : SV ⊆ CA := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact u.2
    have hSV_sub_C : SV ⊆ C := hSV_sub_CA.trans Finset.inter_subset_left
    have hcol_disj : ∀ x ∈ SV, col x = a := by
      intro x hx
      have hxA : x ∈ A := (Finset.mem_inter.mp (hSV_sub_CA hx)).2
      exact (Finset.mem_filter.mp hxA).2
    let C' : Finset V := (C \ SV) ∪ NS
    have hC'_cover : G.IsVertexCover (C' : Set V) := by
      intro x y hxy
      -- Since col is a 2-coloring, one of x, y has color a and the other has color b
      have hne_col : col x ≠ col y := col.valid hxy
      have hcases : (col x = a ∧ col y = b) ∨ (col x = b ∧ col y = a) := by
        have h2 : ∀ c : Fin 2, c = a ∨ c = b := by
          intro c
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
        rcases h2 (col x) with hx | hx <;> rcases h2 (col y) with hy | hy
        · exact absurd (hx.trans hy.symm) hne_col
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact absurd (hx.trans hy.symm) hne_col
      -- Symmetric helper: if col p = a, col q = b, G.Adj p q, then p ∈ C' ∨ q ∈ C'
      have hdir : ∀ p q : V, col p = a → col q = b → G.Adj p q → p ∈ C' ∨ q ∈ C' := by
        intro p q hp hq hpq
        by_cases hpSV : p ∈ SV
        · by_cases hqC : q ∈ C
          · right
            refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqC, ?_⟩)
            intro hqSV
            exact hab ((hcol_disj q hqSV).symm.trans hq)
          · right
            obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hpSV
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huS, ?_⟩)
            simp only [t, Finset.mem_filter, Finset.mem_sdiff, B, CB, Finset.mem_univ, true_and,
              Finset.mem_inter]
            exact ⟨⟨hq, fun h => hqC h.1⟩, hpq⟩
        · rcases hC hpq with hpC | hqC
          · left
            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpC, hpSV⟩)
          · right
            refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqC, ?_⟩)
            intro hqSV
            exact hab ((hcol_disj q hqSV).symm.trans hq)
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · simpa only [Finset.mem_coe] using hdir x y hx hy hxy
      · simpa only [Finset.mem_coe] using (hdir y x hy hx hxy.symm).symm
    have hle : C.card ≤ C'.card := hC_min C' hC'_cover
    have hC'_le : C'.card ≤ (C \ SV).card + NS.card := Finset.card_union_le _ _
    have hsdiff : (C \ SV).card = C.card - SV.card := Finset.card_sdiff_of_subset hSV_sub_C
    have hSV_le_C : SV.card ≤ C.card := Finset.card_le_card hSV_sub_C
    change S.card ≤ NS.card
    omega
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  refine ⟨f, hfinj, fun u => ?_⟩
  have hu := hfmem u
  simp only [t, Finset.mem_filter] at hu
  exact hu

private lemma matching_from_inj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (S : Finset V) (f : S → V) (hf : Function.Injective f)
    (hdisj : ∀ u : S, f u ∉ S) (hadj : ∀ u : S, G.Adj u.1 (f u)) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      M.verts = (S : Set V) ∪ Set.range f ∧ M.edgeSet.ncard = S.card := by
  classical
  let E : Set (Sym2 V) := Set.range (fun u : S => s(u.1, f u))
  have hE_sub : E ⊆ G.edgeSet := by
    rintro _ ⟨u, rfl⟩
    exact hadj u
  let M : G.Subgraph :=
    { verts := (S : Set V) ∪ Set.range f
      Adj := fun x y => s(x, y) ∈ E
      adj_sub := fun {x y} h => hE_sub h
      edge_vert := fun {x y} h => by
        obtain ⟨u, hu⟩ := h
        rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl u.2
        · exact Or.inr ⟨u, rfl⟩
      symm := ⟨fun {x y} h => by simpa [Sym2.eq_swap] using h⟩ }
  have hM_match : M.IsMatching := by
    intro x hx
    rcases hx with hxS | ⟨u, rfl⟩
    · refine ⟨f ⟨x, hxS⟩, ⟨⟨x, hxS⟩, rfl⟩, fun y hy => ?_⟩
      obtain ⟨u, hu⟩ := hy
      rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu_eq : u = ⟨x, hxS⟩ := Subtype.ext h1
        rw [← h2, hu_eq]
      · exact absurd (h2 ▸ hxS) (hdisj u)
    · refine ⟨u.1, ⟨u, Sym2.eq_swap⟩, fun y hy => ?_⟩
      obtain ⟨w, hw⟩ := hy
      rcases Sym2.eq_iff.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h1 ▸ w.2) (hdisj u)
      · have hw_eq : w = u := hf h2
        rw [← h1, hw_eq]
  have hM_edgeSet : M.edgeSet = E := by
    ext e
    induction e with | mk x y => rfl
  have h_edge_inj : Function.Injective (fun u : S => s(u.1, f u)) := by
    intro u₁ u₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact absurd (h1 ▸ u₁.2) (hdisj u₂)
  refine ⟨M, hM_match, rfl, ?_⟩
  rw [hM_edgeSet, Set.ncard_range_of_injective h_edge_inj, Nat.card_eq_fintype_card,
    Fintype.card_coe]

end Konig

public section

namespace SimpleGraph

/-- **Weak duality** between matchings and vertex covers: in any finite simple graph `G`,
the number of edges in a matching `M` is at most the cardinality of any vertex cover `C`. -/
theorem Subgraph.IsMatching.ncard_edgeSet_le_of_isVertexCover {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) {C : Set V}
    (hC : G.IsVertexCover C) :
    M.edgeSet.ncard ≤ C.ncard := by
  classical
  have hex : ∀ e : M.edgeSet, ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ C := by
    intro ⟨e, he⟩
    induction e with | mk x y =>
    have hadj : G.Adj x y := M.adj_sub (M.mem_edgeSet.mp he)
    rcases hC hadj with hx | hy
    · exact ⟨x, Sym2.mem_mk_left x y, hx⟩
    · exact ⟨y, Sym2.mem_mk_right x y, hy⟩
  let φ : M.edgeSet → V := fun e => (hex e).choose
  have hφ_inj : Function.Injective φ := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    apply Subtype.ext
    dsimp only
    have hv₁ := (hex ⟨e₁, he₁⟩).choose_spec.1
    have hv₂ : φ ⟨e₁, he₁⟩ ∈ e₂ := hEq ▸ (hex ⟨e₂, he₂⟩).choose_spec.1
    induction e₁ with | mk a₁ b₁ =>
    induction e₂ with | mk a₂ b₂ =>
    have h1 : M.Adj a₁ b₁ := M.mem_edgeSet.mp he₁
    have h2 : M.Adj a₂ b₂ := M.mem_edgeSet.mp he₂
    rw [Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with h1a | h1b <;> rcases hv₂ with h2a | h2b
    · have ha : a₁ = a₂ := h1a.symm.trans h2a
      subst ha
      rw [hM.eq_of_adj_left h1 h2]
    · have ha : a₁ = b₂ := h1a.symm.trans h2b
      subst ha
      rw [hM.eq_of_adj_left h1 h2.symm, Sym2.eq_swap]
    · have hb : b₁ = a₂ := h1b.symm.trans h2a
      subst hb
      rw [hM.eq_of_adj_left h1.symm h2, Sym2.eq_swap]
    · have hb : b₁ = b₂ := h1b.symm.trans h2b
      subst hb
      rw [hM.eq_of_adj_left h1.symm h2.symm]
  have hsub : Set.range φ ⊆ C := by
    rintro _ ⟨e, rfl⟩
    exact (hex e).choose_spec.2
  calc
    M.edgeSet.ncard = Nat.card M.edgeSet := (Nat.card_coe_set_eq _).symm
    _ = (Set.range φ).ncard := (Set.ncard_range_of_injective hφ_inj).symm
    _ ≤ C.ncard := Set.ncard_le_ncard hsub (Set.toFinite C)

/-- **Kőnig's theorem**: in any finite 2-colorable (bipartite) simple graph `G`, there exist a
matching `M` and a vertex cover `C` with the same cardinality (`M.edgeSet.ncard = C.ncard`).
Combined with weak duality (`Subgraph.IsMatching.ncard_edgeSet_le_of_isVertexCover`), `M` is a
maximum matching and `C` is a minimum vertex cover. -/
theorem Colorable.konig {V : Type*} [Fintype V] {G : SimpleGraph V} (h : G.Colorable 2) :
    ∃ (M : G.Subgraph) (C : Set V),
      M.IsMatching ∧ G.IsVertexCover C ∧ M.edgeSet.ncard = C.ncard := by
  classical
  obtain ⟨col⟩ := h
  -- Pick a minimum-cardinality vertex cover C : Finset V
  let covers : Finset (Finset V) :=
    Finset.univ.filter (fun C : Finset V => G.IsVertexCover (C : Set V))
  have hcovers_ne : covers.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp
  obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image covers Finset.card hcovers_ne
  have hC : G.IsVertexCover (C : Set V) := (Finset.mem_filter.mp hC_mem).2
  have hC_min' : ∀ C' : Finset V, G.IsVertexCover (C' : Set V) → C.card ≤ C'.card :=
    fun C' hC' => hC_min C' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'⟩)
  let L : Finset V := Finset.univ.filter (fun v => col v = 0)
  let R : Finset V := Finset.univ.filter (fun v => col v = 1)
  let CL : Finset V := C ∩ L
  let CR : Finset V := C ∩ R
  obtain ⟨fL, hfL_inj, hfL⟩ := Konig.exists_hall_matching_half col C hC hC_min' 0 1 (by decide)
  obtain ⟨fR, hfR_inj, hfR⟩ := Konig.exists_hall_matching_half col C hC hC_min' 1 0 (by decide)
  have hfL_disj : ∀ u : CL, fL u ∉ CL := by
    intro u hmem
    have h0 : col (fL u) = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).2).2
    have h1 : col (fL u) = 1 :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hfL u).1).1).2
    exact absurd (h0.symm.trans h1) (by decide)
  have hfR_disj : ∀ u : CR, fR u ∉ CR := by
    intro u hmem
    have h1 : col (fR u) = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).2).2
    have h0 : col (fR u) = 0 :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hfR u).1).1).2
    exact absurd (h0.symm.trans h1) (by decide)
  obtain ⟨ML, hML_match, hML_verts, hML_card⟩ :=
    Konig.matching_from_inj CL fL hfL_inj hfL_disj (fun u => (hfL u).2)
  obtain ⟨MR, hMR_match, hMR_verts, hMR_card⟩ :=
    Konig.matching_from_inj CR fR hfR_inj hfR_disj (fun u => (hfR u).2)
  have hdisj_verts : Disjoint ML.verts MR.verts := by
    rw [hML_verts, hMR_verts, Set.disjoint_left]
    intro x hxL hxR
    rcases hxL with hxCL | ⟨u, rfl⟩
    · have hx0 : col x = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hxCL).2).2
      rcases hxR with hxCR | ⟨v, hv⟩
      · have hx1 : col x = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hxCR).2).2
        exact absurd (hx0.symm.trans hx1) (by decide)
      · have hv_notCL : fR v ∉ CL := (Finset.mem_sdiff.mp (hfR v).1).2
        exact hv_notCL (hv ▸ hxCL)
    · have hu1 : col (fL u) = 1 :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hfL u).1).1).2
      have hu_notCR : fL u ∉ CR := (Finset.mem_sdiff.mp (hfL u).1).2
      rcases hxR with hxCR | ⟨v, hv⟩
      · exact hu_notCR hxCR
      · have hv0 : col (fR v) = 0 :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hfR v).1).1).2
        exact absurd (hv0.symm.trans (hv.symm ▸ hu1)) (by decide)
  have hdisj_supp : Disjoint ML.support MR.support := by
    rwa [hML_match.support_eq_verts, hMR_match.support_eq_verts]
  have hM_match : (ML ⊔ MR).IsMatching := hML_match.sup hMR_match hdisj_supp
  have hdisj_edges : Disjoint ML.edgeSet MR.edgeSet := by
    rw [Set.disjoint_left]
    intro e heL heR
    induction e with | mk x y =>
    have hxL : x ∈ ML.verts := ML.edge_vert (ML.mem_edgeSet.mp heL)
    have hxR : x ∈ MR.verts := MR.edge_vert (MR.mem_edgeSet.mp heR)
    exact Set.disjoint_left.mp hdisj_verts hxL hxR
  have hC_split : CL.card + CR.card = C.card := by
    have hunion : CL ∪ CR = C := by
      ext x
      simp only [CL, CR, L, R, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have h2 : col x = 0 ∨ col x = 1 := by
        cases hcx : col x using Fin.cases with
        | zero => exact Or.inl rfl
        | succ i =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          exact Or.inr rfl
      tauto
    have hdisj_CLCR : Disjoint CL CR := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      have h0 : col x = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hxL).2).2
      have h1 : col x = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hxR).2).2
      exact absurd (h0.symm.trans h1) (by decide)
    rw [← Finset.card_union_of_disjoint hdisj_CLCR, hunion]
  refine ⟨ML ⊔ MR, (C : Set V), hM_match, hC, ?_⟩
  rw [Subgraph.edgeSet_sup, Set.ncard_union_eq hdisj_edges (Set.toFinite _) (Set.toFinite _),
    hML_card, hMR_card, hC_split, Set.ncard_coe_finset]

/-- **Kőnig's theorem** (`vertexCoverNum` form): in any finite 2-colorable (bipartite) simple
graph `G`, there exists a matching `M` whose edge count equals `G.vertexCoverNum`. -/
theorem Colorable.konig_eq_vertexCoverNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : G.Colorable 2) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.encard = G.vertexCoverNum := by
  obtain ⟨M, C, hM, hC, hcard⟩ := h.konig
  refine ⟨M, hM, le_antisymm ?_ ?_⟩
  · rw [SimpleGraph.vertexCoverNum, le_iInf₂_iff]
    intro C' hC'
    have hle : M.edgeSet.ncard ≤ C'.ncard := hM.ncard_edgeSet_le_of_isVertexCover hC'
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite M.edgeSet),
      ← Set.Finite.cast_ncard_eq (Set.toFinite C')]
    exact_mod_cast hle
  · calc
      G.vertexCoverNum ≤ C.encard := hC.vertexCoverNum_le
      _ = (C.ncard : ℕ∞) := (Set.Finite.cast_ncard_eq (Set.toFinite C)).symm
      _ = (M.edgeSet.ncard : ℕ∞) := by rw [hcard]
      _ = M.edgeSet.encard := Set.Finite.cast_ncard_eq (Set.toFinite M.edgeSet)

end SimpleGraph

end
