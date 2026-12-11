/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# The Five Color Theorem (and Six Color Theorem)

This file formalizes:
1. **Six Color Theorem** (`six_color_of_five_degenerate` and `six_color_theorem`):
   every finite 5-degenerate graph (and in particular every finite planar graph)
   admits a proper 6-coloring `G.Coloring (Fin 6)`.
2. **Five Color Theorem** (`five_color_theorem`):
   every finite simple planar graph (`IsPlanar G`, characterized by Euler's edge bound
   `|E(H)| ≤ 3|V(H)| - 6` on induced subgraphs with `|V(H)| ≥ 3` and the
   Jordan/Kempe non-crossing property around degree-5 vertices) admits a proper
   5-coloring `G.Coloring (Fin 5)`.

## Proof Overview
- From Euler's edge bound `|E(H)| ≤ 3|V(H)| - 6` (`|V(H)| ≥ 3`) and the handshaking
  lemma `∑ deg = 2|E|`, every nonempty induced subgraph has a vertex of degree `≤ 5`
  (`planar_is_five_degenerate`).
- For the Five Color Theorem, we induct on `T.card` for induced subgraphs `G.induce T`.
  Pick `v ∈ T` of degree `≤ 5` in `G.induce T`, color `G.induce (T.erase v)` by IH,
  and if all 5 colors appear on `v`'s 5 neighbors `u 0, …, u 4` (in cyclic order),
  perform Heawood's Kempe-chain swap on `u 0` in colors `{c₀, c₂}`, or—if a
  `{c₀, c₂}`-chain connects `u 0` to `u 2`—use the Jordan/Kempe non-crossing property
  to deduce that no `{c₁, c₃}`-chain connects `u 1` to `u 3`, and swap on `u 1`.
-/

public section

namespace FiveColorTheorem

open Classical

/-- A finite simple graph `G` is **5-degenerate** if every nonempty induced subgraph
has a vertex of degree at most 5. -/
def IsFiveDegenerate {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v : S, (G.induce (S : Set V)).degree v ≤ 5

/-- Combinatorial characterization of **planar** finite simple graphs:
1. `edge_bound`: every induced subgraph on `n ≥ 3` vertices has at most `3n - 6` edges
   (Euler's formula `V - E + F = 2` with `3F ≤ 2E`).
2. `noncrossing`: around any vertex `v` of degree 5 in an induced subgraph `G[S]`,
   the 5 neighbors admit a cyclic ordering `u : Fin 5 ≃ N(v)` such that no two
   vertex-disjoint walks in `G[S \ {v}]` connect `u 0` to `u 2` and `u 1` to `u 3`. -/
structure IsPlanar {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop where
  edge_bound : ∀ (S : Finset V), 3 ≤ S.card →
    (G.induce (S : Set V)).edgeFinset.card ≤ 3 * S.card - 6
  noncrossing : ∀ (S : Finset V) (v : V) (hvS : v ∈ S),
    (G.induce (S : Set V)).degree ⟨v, hvS⟩ = 5 →
    ∃ u : Fin 5 ≃ (G.induce (S : Set V)).neighborSet ⟨v, hvS⟩,
      let H' := G.induce ((S.erase v : Finset V) : Set V)
      let mkH' (i : Fin 5) : ↑((S.erase v : Finset V) : Set V) :=
        ⟨(u i).1.1, Finset.mem_erase.mpr
          ⟨fun h => (G.induce (S : Set V)).ne_of_adj (u i).2 (Subtype.ext h.symm), (u i).1.2⟩⟩
      ∀ (p : H'.Walk (mkH' 0) (mkH' 2)) (q : H'.Walk (mkH' 1) (mkH' 3)),
        ¬ Disjoint p.support.toFinset q.support.toFinset

/-- Every finite planar graph is 5-degenerate. -/
theorem planar_is_five_degenerate {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hplanar : IsPlanar G) : IsFiveDegenerate G := by
  intro S hSne
  by_cases hS3 : 3 ≤ S.card
  · have hedge := hplanar.edge_bound S hS3
    have hsum : ∑ v : S, (G.induce (S : Set V)).degree v =
        2 * (G.induce (S : Set V)).edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))
    have hlt : ∑ v : S, (G.induce (S : Set V)).degree v < 6 * S.card := by
      have hcardS : Fintype.card S = S.card := Fintype.card_coe S
      omega
    by_contra hno
    push Not at hno
    have hge : 6 * S.card ≤ ∑ v : S, (G.induce (S : Set V)).degree v := by
      calc 6 * S.card = ∑ _v : S, 6 := by simp [mul_comm]
        _ ≤ ∑ v : S, (G.induce (S : Set V)).degree v := Finset.sum_le_sum fun v _ => hno v
    omega
  · obtain ⟨v, hv⟩ := hSne
    refine ⟨⟨v, hv⟩, ?_⟩
    have hdeg_le : (G.induce (S : Set V)).degree ⟨v, hv⟩ ≤ Fintype.card S - 1 :=
      Nat.le_sub_one_of_lt ((G.induce (S : Set V)).degree_lt_card_verts ⟨v, hv⟩)
    have hcardS : Fintype.card S = S.card := Fintype.card_coe S
    omega

/-- Any finite graph with at most `k` vertices is `k`-colorable. -/
private theorem coloring_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : Fintype.card V ≤ k) : Nonempty (G.Coloring (Fin k)) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE hk (e v)) ?_⟩
  intro u v huv h
  apply G.ne_of_adj huv
  apply e.injective
  exact Fin.ext (Fin.val_castLE hk (e u) ▸ Fin.val_castLE hk (e v) ▸ congrArg Fin.val h)

/-- **Six Color Theorem for 5-degenerate graphs**: every finite 5-degenerate simple graph
admits a proper 6-coloring. -/
theorem six_color_of_five_degenerate {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg : IsFiveDegenerate G) : Nonempty (G.Coloring (Fin 6)) := by
  have haux : ∀ n : ℕ, ∀ T : Finset V, T.card = n →
      Nonempty ((G.induce (T : Set V)).Coloring (Fin 6)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hTn
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · refine ⟨SimpleGraph.Coloring.mk (fun x => absurd x.2 (Finset.notMem_empty x.1)) ?_⟩
        intro x; exact absurd x.2 (Finset.notMem_empty x.1)
      · obtain ⟨⟨v, hvT⟩, hv_deg⟩ := hdeg T hTne
        have hsub : (T.erase v).card < n := by
          rw [Finset.card_erase_of_mem hvT, ← hTn]
          exact Nat.sub_lt (Finset.Nonempty.card_pos hTne) Nat.one_pos
        obtain ⟨C'⟩ := ih (T.erase v).card hsub (T.erase v) rfl
        let used : Finset (Fin 6) :=
          ((G.induce (T : Set V)).neighborFinset ⟨v, hvT⟩).attach.image fun w =>
            C' ⟨w.1.1, Finset.mem_erase.mpr
              ⟨fun h => (G.induce (T : Set V)).ne_of_adj
                (((G.induce (T : Set V)).mem_neighborFinset ⟨v, hvT⟩ w.1).mp w.2)
                (Subtype.ext h.symm), w.1.2⟩⟩
        have hused_lt : used.card < 6 := by
          calc used.card ≤ ((G.induce (T : Set V)).neighborFinset ⟨v, hvT⟩).attach.card :=
                Finset.card_image_le
            _ = ((G.induce (T : Set V)).neighborFinset ⟨v, hvT⟩).card := Finset.card_attach
            _ = (G.induce (T : Set V)).degree ⟨v, hvT⟩ :=
                SimpleGraph.card_neighborFinset_eq_degree _ _
            _ ≤ 5 := hv_deg
            _ < 6 := by omega
        have hne_univ : used ≠ Finset.univ := by
          intro h
          rw [h, Finset.card_univ, Fintype.card_fin] at hused_lt
          omega
        obtain ⟨c, hc⟩ : ∃ c : Fin 6, c ∉ used := by
          by_contra hall
          push Not at hall
          exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
        let color : T → Fin 6 := fun x =>
          if hx : x.1 = v then c else C' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
        refine ⟨SimpleGraph.Coloring.mk color ?_⟩
        intro x y hxy
        by_cases hx : x.1 = v
        · by_cases hy : y.1 = v
          · exact absurd (Subtype.ext (hx.trans hy.symm)) ((G.induce (T : Set V)).ne_of_adj hxy)
          · simp only [color, hx, hy, ↓reduceDIte]
            intro hceq
            apply hc
            refine Finset.mem_image.mpr ⟨⟨y, by
              rw [SimpleGraph.mem_neighborFinset]
              convert hxy using 1
              exact Subtype.ext hx.symm⟩, Finset.mem_attach _ _, hceq.symm⟩
        · by_cases hy : y.1 = v
          · simp only [color, hx, hy, ↓reduceDIte]
            intro hceq
            apply hc
            refine Finset.mem_image.mpr ⟨⟨x, by
              rw [SimpleGraph.mem_neighborFinset]
              convert hxy.symm using 1
              exact Subtype.ext hy.symm⟩, Finset.mem_attach _ _, hceq⟩
          · simp only [color, hx, hy, ↓reduceDIte]
            exact C'.valid hxy
  obtain ⟨C⟩ := haux (Fintype.card V) Finset.univ (Finset.card_univ)
  refine ⟨SimpleGraph.Coloring.mk (fun v => C ⟨v, Finset.mem_univ v⟩) ?_⟩
  intro u v huv
  exact C.valid huv

/-- **Six Color Theorem for planar graphs**: every finite planar graph admits a proper 6-coloring. -/
theorem six_color_theorem {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hplanar : IsPlanar G) : Nonempty (G.Coloring (Fin 6)) :=
  six_color_of_five_degenerate G (planar_is_five_degenerate G hplanar)

/-! ### Kempe Chains and Swapping -/

/-- `KempeReach H C a b s x` holds if there is a walk in `H` from `s` to `x` whose
vertices all have `C`-color in `{a, b}`. -/
private def KempeReach {W α : Type*} (H : SimpleGraph W) (C : H.Coloring α)
    (a b : α) (s x : W) : Prop :=
  ∃ p : H.Walk s x, ∀ z ∈ p.support, C z = a ∨ C z = b

private theorem kempeReach_self {W α : Type*} {H : SimpleGraph W} {C : H.Coloring α}
    {a b : α} {s : W} (hs : C s = a ∨ C s = b) : KempeReach H C a b s s :=
  ⟨SimpleGraph.Walk.nil, fun z hz => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    rwa [hz]⟩

private theorem kempeReach_color {W α : Type*} {H : SimpleGraph W} {C : H.Coloring α}
    {a b : α} {s x : W} (hx : KempeReach H C a b s x) : C x = a ∨ C x = b := by
  obtain ⟨p, hp⟩ := hx
  exact hp x p.end_mem_support

private theorem kempeReach_adj {W α : Type*} {H : SimpleGraph W} {C : H.Coloring α}
    {a b : α} {s x y : W} (hx : KempeReach H C a b s x) (hxy : H.Adj x y)
    (hy : C y = a ∨ C y = b) : KempeReach H C a b s y := by
  obtain ⟨p, hp⟩ := hx
  refine ⟨p.concat hxy, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · exact hp z hz
  · exact hy

/-- Swapping colors `a` and `b` on the `{a, b}`-Kempe component of `s` yields a valid coloring. -/
private noncomputable def kempeFlipColoring {W α : Type*} (H : SimpleGraph W) (C : H.Coloring α)
    (a b : α) (s : W) : H.Coloring α :=
  let K : Set W := { x | KempeReach H C a b s x }
  let f : W → α := fun x =>
    if x ∈ K then (if C x = a then b else if C x = b then a else C x) else C x
  SimpleGraph.Coloring.mk f (by
    intro x y hxy
    have hne := C.valid hxy
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · simp only [f, hx, hy, ↓reduceIte]
      rcases kempeReach_color hx with hxa | hxb <;> rcases kempeReach_color hy with hya | hyb
      · exact absurd (hxa.trans hya.symm) hne
      · by_cases hab : a = b
        · exact absurd (hxa.trans (hab.trans hyb.symm)) hne
        · simp [hxa, hyb, Ne.symm hab]
      · by_cases hab : a = b
        · exact absurd (hxb.trans (hab.symm.trans hya.symm)) hne
        · simp [hxb, hya]; exact ⟨Ne.symm hab, hab⟩
      · exact absurd (hxb.trans hyb.symm) hne
    · have hy_not : C y ≠ a ∧ C y ≠ b := by
        constructor <;> intro h
        · exact hy (kempeReach_adj hx hxy (Or.inl h))
        · exact hy (kempeReach_adj hx hxy (Or.inr h))
      simp only [f, hx, hy, ↓reduceIte]
      rcases kempeReach_color hx with hxa | hxb
      · simp [hxa, hy_not.2.symm]
      · rw [hxb]; split_ifs <;> simp [hy_not.1.symm, hy_not.2.symm]
    · have hx_not : C x ≠ a ∧ C x ≠ b := by
        constructor <;> intro h
        · exact hx (kempeReach_adj hy hxy.symm (Or.inl h))
        · exact hx (kempeReach_adj hy hxy.symm (Or.inr h))
      simp only [f, hx, hy, ↓reduceIte]
      rcases kempeReach_color hy with hya | hyb
      · simp [hya, hx_not.2]
      · rw [hyb]; split_ifs <;> simp [hx_not.1, hx_not.2]
    · simp only [f, hx, hy, ↓reduceIte]
      exact hne)

private theorem kempeFlipColoring_self {W α : Type*} (H : SimpleGraph W) (C : H.Coloring α)
    (a b : α) (s : W) (hs : C s = a) :
    kempeFlipColoring H C a b s s = b := by
  have hsK : KempeReach H C a b s s := kempeReach_self (Or.inl hs)
  change (if s ∈ { x | KempeReach H C a b s x } then
    (if C s = a then b else if C s = b then a else C s) else C s) = b
  simp [hsK, hs]

private theorem kempeFlipColoring_of_not_reach {W α : Type*} (H : SimpleGraph W) (C : H.Coloring α)
    (a b : α) (s x : W) (hx : ¬ KempeReach H C a b s x) :
    kempeFlipColoring H C a b s x = C x := by
  change (if x ∈ { x | KempeReach H C a b s x } then
    (if C x = a then b else if C x = b then a else C x) else C x) = C x
  simp [hx]

private theorem kempeFlipColoring_of_ne {W α : Type*} (H : SimpleGraph W) (C : H.Coloring α)
    (a b : α) (s x : W) (hxa : C x ≠ a) (hxb : C x ≠ b) :
    kempeFlipColoring H C a b s x = C x := by
  have hx : ¬ KempeReach H C a b s x := fun h => by
    rcases kempeReach_color h with h1 | h2
    · exact hxa h1
    · exact hxb h2
  exact kempeFlipColoring_of_not_reach H C a b s x hx

/-- **The Five Color Theorem**: every finite simple planar graph admits a proper 5-coloring
`G.Coloring (Fin 5)`. -/
theorem five_color_theorem {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hplanar : IsPlanar G) : Nonempty (G.Coloring (Fin 5)) := by
  have hdeg : IsFiveDegenerate G := planar_is_five_degenerate G hplanar
  have haux : ∀ n : ℕ, ∀ T : Finset V, T.card = n →
      Nonempty ((G.induce (T : Set V)).Coloring (Fin 5)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hTn
      by_cases hn5 : n ≤ 5
      · exact coloring_of_card_le (G.induce (T : Set V)) 5 (by simp [hTn, hn5])
      · have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨⟨v, hvT⟩, hv_deg⟩ := hdeg T hTne
        have hsub : (T.erase v).card < n := by
          rw [Finset.card_erase_of_mem hvT, hTn]
          omega
        obtain ⟨C'⟩ := ih (T.erase v).card hsub (T.erase v) rfl
        let G_T := G.induce (T : Set V)
        let H' := G.induce ((T.erase v : Finset V) : Set V)
        let toH' : ∀ w : G_T.neighborSet ⟨v, hvT⟩, ↑((T.erase v : Finset V) : Set V) := fun w =>
          ⟨w.1.1, Finset.mem_erase.mpr
            ⟨fun h => G_T.ne_of_adj w.2 (Subtype.ext h.symm), w.1.2⟩⟩
        have extend_of_missing : ∀ (C₀ : H'.Coloring (Fin 5)) (c : Fin 5),
            (∀ w : G_T.neighborSet ⟨v, hvT⟩, C₀ (toH' w) ≠ c) →
            Nonempty (G_T.Coloring (Fin 5)) := by
          intro C₀ c hc_miss
          let color : T → Fin 5 := fun x =>
            if hx : x.1 = v then c else C₀ ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
          refine ⟨SimpleGraph.Coloring.mk color ?_⟩
          intro x y hxy
          by_cases hx : x.1 = v
          · by_cases hy : y.1 = v
            · exact absurd (Subtype.ext (hx.trans hy.symm)) (G_T.ne_of_adj hxy)
            · simp only [color, hx, hy, ↓reduceDIte]
              have hy_nbr : y ∈ G_T.neighborSet ⟨v, hvT⟩ := by
                rw [SimpleGraph.mem_neighborSet]
                convert hxy using 1
                exact Subtype.ext hx.symm
              exact (hc_miss ⟨y, hy_nbr⟩).symm
          · by_cases hy : y.1 = v
            · simp only [color, hx, hy, ↓reduceDIte]
              have hx_nbr : x ∈ G_T.neighborSet ⟨v, hvT⟩ := by
                rw [SimpleGraph.mem_neighborSet]
                convert hxy.symm using 1
                exact Subtype.ext hy.symm
              exact hc_miss ⟨x, hx_nbr⟩
            · simp only [color, hx, hy, ↓reduceDIte]
              exact C₀.valid hxy
        by_cases hex_miss : ∃ c : Fin 5, ∀ w : G_T.neighborSet ⟨v, hvT⟩, C' (toH' w) ≠ c
        · obtain ⟨c, hc⟩ := hex_miss
          exact extend_of_missing C' c hc
        · push Not at hex_miss
          have hcard_nbr : Fintype.card (G_T.neighborSet ⟨v, hvT⟩) = G_T.degree ⟨v, hvT⟩ := by
            simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
          have hdeg_ge5 : 5 ≤ G_T.degree ⟨v, hvT⟩ := by
            rw [← hcard_nbr, ← Fintype.card_fin 5]
            exact Fintype.card_le_of_surjective (fun w => C' (toH' w)) hex_miss
          have hdeg_eq5 : G_T.degree ⟨v, hvT⟩ = 5 := le_antisymm hv_deg hdeg_ge5
          obtain ⟨u, hu_noncross⟩ := hplanar.noncrossing T v hvT hdeg_eq5
          let mkH' (i : Fin 5) : ↑((T.erase v : Finset V) : Set V) := toH' (u i)
          let c : Fin 5 → Fin 5 := fun i => C' (mkH' i)
          have hc_surj : Function.Surjective c := by
            intro col
            obtain ⟨w, hw⟩ := hex_miss col
            exact ⟨u.symm w, by simp [c, mkH', hw]⟩
          have hc_inj : Function.Injective c :=
            (Fintype.bijective_iff_surjective_and_card c).mpr ⟨hc_surj, rfl⟩ |>.1
          by_cases hreach02 : KempeReach H' C' (c 0) (c 2) (mkH' 0) (mkH' 2)
          · have hnot13 : ¬ KempeReach H' C' (c 1) (c 3) (mkH' 1) (mkH' 3) := by
              intro hreach13
              obtain ⟨p, hp⟩ := hreach02
              obtain ⟨q, hq⟩ := hreach13
              apply hu_noncross p q
              rw [Finset.disjoint_left]
              intro z hzp hzq
              rw [List.mem_toFinset] at hzp hzq
              rcases hp z hzp with h0 | h2 <;> rcases hq z hzq with h1 | h3
              · exact absurd (hc_inj (h0.symm.trans h1)) (by decide)
              · exact absurd (hc_inj (h0.symm.trans h3)) (by decide)
              · exact absurd (hc_inj (h2.symm.trans h1)) (by decide)
              · exact absurd (hc_inj (h2.symm.trans h3)) (by decide)
            let C'' := kempeFlipColoring H' C' (c 1) (c 3) (mkH' 1)
            refine extend_of_missing C'' (c 1) ?_
            intro w
            obtain ⟨i, rfl⟩ := u.surjective w
            change C'' (mkH' i) ≠ c 1
            fin_cases i
            · change kempeFlipColoring H' C' (c 1) (c 3) (mkH' 1) (mkH' 0) ≠ c 1
              rw [kempeFlipColoring_of_ne H' C' (c 1) (c 3) (mkH' 1) (mkH' 0)
                (hc_inj.ne (by decide)) (hc_inj.ne (by decide))]
              exact hc_inj.ne (by decide)
            · change kempeFlipColoring H' C' (c 1) (c 3) (mkH' 1) (mkH' 1) ≠ c 1
              rw [kempeFlipColoring_self H' C' (c 1) (c 3) (mkH' 1) rfl]
              exact hc_inj.ne (by decide)
            · change kempeFlipColoring H' C' (c 1) (c 3) (mkH' 1) (mkH' 2) ≠ c 1
              rw [kempeFlipColoring_of_ne H' C' (c 1) (c 3) (mkH' 1) (mkH' 2)
                (hc_inj.ne (by decide)) (hc_inj.ne (by decide))]
              exact hc_inj.ne (by decide)
            · change kempeFlipColoring H' C' (c 1) (c 3) (mkH' 1) (mkH' 3) ≠ c 1
              rw [kempeFlipColoring_of_not_reach H' C' (c 1) (c 3) (mkH' 1) (mkH' 3) hnot13]
              exact hc_inj.ne (by decide)
            · change kempeFlipColoring H' C' (c 1) (c 3) (mkH' 1) (mkH' 4) ≠ c 1
              rw [kempeFlipColoring_of_ne H' C' (c 1) (c 3) (mkH' 1) (mkH' 4)
                (hc_inj.ne (by decide)) (hc_inj.ne (by decide))]
              exact hc_inj.ne (by decide)
          · let C'' := kempeFlipColoring H' C' (c 0) (c 2) (mkH' 0)
            refine extend_of_missing C'' (c 0) ?_
            intro w
            obtain ⟨i, rfl⟩ := u.surjective w
            change C'' (mkH' i) ≠ c 0
            fin_cases i
            · change kempeFlipColoring H' C' (c 0) (c 2) (mkH' 0) (mkH' 0) ≠ c 0
              rw [kempeFlipColoring_self H' C' (c 0) (c 2) (mkH' 0) rfl]
              exact hc_inj.ne (by decide)
            · change kempeFlipColoring H' C' (c 0) (c 2) (mkH' 0) (mkH' 1) ≠ c 0
              rw [kempeFlipColoring_of_ne H' C' (c 0) (c 2) (mkH' 0) (mkH' 1)
                (hc_inj.ne (by decide)) (hc_inj.ne (by decide))]
              exact hc_inj.ne (by decide)
            · change kempeFlipColoring H' C' (c 0) (c 2) (mkH' 0) (mkH' 2) ≠ c 0
              rw [kempeFlipColoring_of_not_reach H' C' (c 0) (c 2) (mkH' 0) (mkH' 2) hreach02]
              exact hc_inj.ne (by decide)
            · change kempeFlipColoring H' C' (c 0) (c 2) (mkH' 0) (mkH' 3) ≠ c 0
              rw [kempeFlipColoring_of_ne H' C' (c 0) (c 2) (mkH' 0) (mkH' 3)
                (hc_inj.ne (by decide)) (hc_inj.ne (by decide))]
              exact hc_inj.ne (by decide)
            · change kempeFlipColoring H' C' (c 0) (c 2) (mkH' 0) (mkH' 4) ≠ c 0
              rw [kempeFlipColoring_of_ne H' C' (c 0) (c 2) (mkH' 0) (mkH' 4)
                (hc_inj.ne (by decide)) (hc_inj.ne (by decide))]
              exact hc_inj.ne (by decide)
  obtain ⟨C⟩ := haux (Fintype.card V) Finset.univ (Finset.card_univ)
  refine ⟨SimpleGraph.Coloring.mk (fun v => C ⟨v, Finset.mem_univ v⟩) ?_⟩
  intro u v huv
  exact C.valid huv

end FiveColorTheorem

end
