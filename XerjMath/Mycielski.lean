module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-!
# Mycielski's theorem

This file defines the Mycielskian `SimpleGraph.mycielskian` of a simple graph and proves
Mycielski's theorem (`Q504843` in the Xerj Math observatory / Mathlib 1000+ list): for every
`k : ℕ`, there exists a finite triangle-free simple graph with chromatic number `k` (in
particular, not `k`-colorable for `k + 1`).

* `SimpleGraph.mycielskian`: the Mycielskian of `G : SimpleGraph V` on `V ⊕ V ⊕ Unit`.
* `SimpleGraph.CliqueFree.mycielskian`: `G.CliqueFree 3 → G.mycielskian.CliqueFree 3`.
* `SimpleGraph.colorable_mycielskian_iff`: `G.mycielskian.Colorable (k + 1) ↔ G.Colorable k`.
* `SimpleGraph.chromaticNumber_mycielskian`: `G.mycielskian.chromaticNumber = G.chromaticNumber + 1`
  for any finite simple graph `G`.
* `SimpleGraph.exists_cliqueFree_three_chromaticNumber_eq`: for every `k : ℕ`, there exists a
  finite triangle-free graph on `Fin n` with chromatic number `k`.
* `SimpleGraph.exists_cliqueFree_three_not_colorable`: for every `k : ℕ`, there exists a finite
  triangle-free graph on `Fin n` that is not `k`-colorable.
-/

open SimpleGraph

public section

namespace SimpleGraph

/-- The **Mycielskian** of a simple graph `G : SimpleGraph V`, defined on `V ⊕ V ⊕ Unit` where:
* `Sum.inl v` are the original vertices,
* `Sum.inr (Sum.inl v)` are the shadow vertices,
* `Sum.inr (Sum.inr ())` is the apex vertex adjacent to all shadow vertices. -/
def mycielskian {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr (Sum.inl v) => G.Adj u v
    | Sum.inr (Sum.inl u), Sum.inl v => G.Adj u v
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => True
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => True
    | _, _ => False
  symm := ⟨by
    rintro (u | (u | ⟨⟩)) (v | (v | ⟨⟩)) h <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (u | (u | ⟨⟩)) h
    · exact G.loopless.irrefl u h
    · exact h
    · exact h⟩

/-- The Mycielskian of a triangle-free graph is triangle-free. -/
theorem CliqueFree.mycielskian {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3) :
    G.mycielskian.CliqueFree 3 := by
  classical
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := ht
  -- Helper: project any non-apex vertex to V
  rcases x with x | (x | ⟨⟩) <;> rcases y with y | (y | ⟨⟩) <;> rcases z with z | (z | ⟨⟩)
  all_goals
    try exact False.elim hxy
    try exact False.elim hxz
    try exact False.elim hyz
  all_goals
    exact hG {x, y, z} (SimpleGraph.is3Clique_iff.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩)

/-- If `G` is `k`-colorable, then its Mycielskian is `(k + 1)`-colorable. -/
theorem Colorable.mycielskian {V : Type*} {G : SimpleGraph V} {k : ℕ} (hG : G.Colorable k) :
    G.mycielskian.Colorable (k + 1) := by
  obtain ⟨c⟩ := hG
  refine ⟨SimpleGraph.Coloring.mk (fun
    | Sum.inl v => (c v).castSucc
    | Sum.inr (Sum.inl v) => (c v).castSucc
    | Sum.inr (Sum.inr ()) => Fin.last k) ?_⟩
  rintro (u | (u | ⟨⟩)) (v | (v | ⟨⟩)) h
  · exact fun heq => c.valid h (Fin.castSucc_injective k heq)
  · exact fun heq => c.valid h (Fin.castSucc_injective k heq)
  · exact False.elim h
  · exact fun heq => c.valid h (Fin.castSucc_injective k heq)
  · exact False.elim h
  · exact Fin.castSucc_ne_last (c u)
  · exact False.elim h
  · exact (Fin.castSucc_ne_last (c v)).symm
  · exact False.elim h

/-- If the Mycielskian of `G` is `(k + 1)`-colorable, then `G` is `k`-colorable. -/
theorem Colorable.of_mycielskian {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.mycielskian.Colorable (k + 1)) : G.Colorable k := by
  classical
  obtain ⟨c⟩ := h
  let a : Fin (k + 1) := c (Sum.inr (Sum.inr ()))
  have hshadow_ne : ∀ v : V, c (Sum.inr (Sum.inl v)) ≠ a := fun v =>
    c.valid (show G.mycielskian.Adj (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr ())) from trivial)
  have hcard : Fintype.card {x : Fin (k + 1) // x ≠ a} = k := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  let e : {x : Fin (k + 1) // x ≠ a} ≃ Fin k := Fintype.equivFinOfCardEq hcard
  let d : V → {x : Fin (k + 1) // x ≠ a} := fun v =>
    if hv : c (Sum.inl v) = a then ⟨c (Sum.inr (Sum.inl v)), hshadow_ne v⟩
    else ⟨c (Sum.inl v), hv⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v => e (d v)) ?_⟩
  intro u v huv heq
  have hd : d u = d v := e.injective heq
  have hd_val : (d u).1 = (d v).1 := congrArg Subtype.val hd
  by_cases hu : c (Sum.inl u) = a <;> by_cases hv : c (Sum.inl v) = a
  · exact c.valid (show G.mycielskian.Adj (Sum.inl u) (Sum.inl v) from huv) (hu.trans hv.symm)
  · simp only [d, hu, hv, ↓reduceDIte] at hd_val
    exact c.valid (show G.mycielskian.Adj (Sum.inr (Sum.inl u)) (Sum.inl v) from huv) hd_val
  · simp only [d, hu, hv, ↓reduceDIte] at hd_val
    exact c.valid (show G.mycielskian.Adj (Sum.inl u) (Sum.inr (Sum.inl v)) from huv) hd_val
  · simp only [d, hu, hv, ↓reduceDIte] at hd_val
    exact c.valid (show G.mycielskian.Adj (Sum.inl u) (Sum.inl v) from huv) hd_val

/-- The Mycielskian of `G` is `(k + 1)`-colorable if and only if `G` is `k`-colorable. -/
theorem colorable_mycielskian_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    G.mycielskian.Colorable (k + 1) ↔ G.Colorable k :=
  ⟨Colorable.of_mycielskian, Colorable.mycielskian⟩

/-- The chromatic number of the Mycielskian of a finite graph increases by exactly `1`. -/
theorem chromaticNumber_mycielskian {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.mycielskian.chromaticNumber = G.chromaticNumber + 1 := by
  have hfin : G.chromaticNumber ≠ ⊤ := by
    have hcol : G.Colorable (Fintype.card V) :=
      ⟨SimpleGraph.Coloring.mk (Fintype.equivFin V) fun huv h =>
        G.ne_of_adj huv ((Fintype.equivFin V).injective h)⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcol.chromaticNumber_le
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hk]
  have hcol_k : G.Colorable k :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [← hk])
  have hcol_succ : G.mycielskian.Colorable (k + 1) := hcol_k.mycielskian
  refine le_antisymm ?_ ?_
  · exact_mod_cast hcol_succ.chromaticNumber_le
  · rw [← ENat.natCast_one, ← ENat.natCast_add]
    by_contra hlt
    push Not at hlt
    have hle : G.mycielskian.chromaticNumber ≤ (k : ℕ∞) := by
      have : G.mycielskian.chromaticNumber + 1 ≤ ((k + 1 : ℕ) : ℕ∞) :=
        Order.add_one_le_of_lt hlt
      simpa using this
    have hcol_mk : G.mycielskian.Colorable k :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
    cases k with
    | zero =>
      obtain ⟨c⟩ := hcol_mk
      exact (c (Sum.inr (Sum.inr ()))).elim0
    | succ k' =>
      have hcol_k' : G.Colorable k' := hcol_mk.of_mycielskian
      have hle' : G.chromaticNumber ≤ (k' : ℕ∞) := hcol_k'.chromaticNumber_le
      rw [← hk] at hle'
      have : k' + 1 ≤ k' := by exact_mod_cast hle'
      omega

/-- **Mycielski's theorem** (chromatic number form): for every `k : ℕ`, there exists `n : ℕ` and
a triangle-free simple graph on `Fin n` with chromatic number equal to `k`. -/
theorem exists_cliqueFree_three_chromaticNumber_eq (k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 ∧ G.chromaticNumber = k := by
  induction k with
  | zero =>
    refine ⟨0, ⊥, ?_, ?_⟩
    · intro t ht
      have hne : t.Nonempty := Finset.card_pos.mp (by rw [ht.card_eq]; omega)
      obtain ⟨x, _⟩ := hne
      exact x.elim0
    · exact SimpleGraph.chromaticNumber_eq_zero_of_isEmpty
  | succ k ih =>
    obtain ⟨n, G, hcf, hchr⟩ := ih
    let e : (Fin n ⊕ Fin n ⊕ Unit) ≃ Fin (2 * n + 1) :=
      Fintype.equivFinOfCardEq (by simp; omega)
    let G' : SimpleGraph (Fin (2 * n + 1)) := G.mycielskian.comap e.symm
    let iso : G' ≃g G.mycielskian :=
      { toEquiv := e.symm
        map_rel_iff' := Iff.rfl }
    refine ⟨2 * n + 1, G', ?_, ?_⟩
    · intro t ht
      rw [SimpleGraph.is3Clique_iff] at ht
      obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := ht
      exact hcf.mycielskian {e.symm x, e.symm y, e.symm z}
        (SimpleGraph.is3Clique_iff.mpr ⟨e.symm x, e.symm y, e.symm z, hxy, hxz, hyz, rfl⟩)
    · have hiso : G'.chromaticNumber = G.mycielskian.chromaticNumber :=
        le_antisymm
          (SimpleGraph.chromaticNumber_le_of_forall_imp fun _ hc => hc.of_hom iso.toHom)
          (SimpleGraph.chromaticNumber_le_of_forall_imp fun _ hc => hc.of_hom iso.symm.toHom)
      rw [hiso, chromaticNumber_mycielskian, hchr]
      norm_cast

/-- **Mycielski's theorem**: for every `k : ℕ`, there exists a finite triangle-free simple graph
that is not `k`-colorable. -/
theorem exists_cliqueFree_three_not_colorable (k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 ∧ ¬ G.Colorable k := by
  obtain ⟨n, G, hcf, hchr⟩ := exists_cliqueFree_three_chromaticNumber_eq (k + 1)
  refine ⟨n, G, hcf, fun hcol => ?_⟩
  have hle : G.chromaticNumber ≤ k := hcol.chromaticNumber_le
  rw [hchr] at hle
  have : k + 1 ≤ k := by exact_mod_cast hle
  omega

end SimpleGraph

end
