/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-!
# Art Gallery Theorem

This file formalizes Chvátal's Art Gallery Theorem (`⌊n / 3⌋` guards suffice to guard any
simple polygon with `n` vertices) via Fisk's 3-coloring proof:

1. **Pigeonhole principle for 3-colorings** (`pigeonhole_fin3`): Any 3-coloring of `n`
   vertices has a color class of size at most `n / 3`.
2. **3-colorability of outerplanar triangulations** (`outerplanar_three_colorable`,
   `three_colorable_of_ear_property`): Any triangulated `n`-gon (`n ≥ 3`) admits a proper
   3-coloring, and every triangle in the triangulation receives all three colors
   (`triangle_has_all_colors`).
3. **Combinatorial Art Gallery Theorem** (`art_gallery_comb`): Every triangulated `n`-gon
   has a vertex subset `S` of size `≤ n / 3` hitting every triangle.
4. **Geometric Art Gallery Theorem** (`art_gallery_theorem`): For any polygon `P` in a real
   vector space (such as `ℝ²`) admitting a valid triangulation `PolygonTriangulation P V`
   with `n` vertices, there is a guard set `S ⊆ V` of size `S.card ≤ n / 3` such that every
   point `p ∈ P` is connected to some `g ∈ S` by a line segment contained in `P`.
5. **Sharpness / lower bound** (`art_gallery_lower_bound`): When `k` prongs (e.g., Chvátal's
   comb with `n = 3k` vertices) contain witness points with pairwise disjoint visibility sets,
   at least `k = n / 3` guards are required.
-/

public section

namespace ArtGallery

section Combinatorial

variable {α : Type*} [DecidableEq α]

/-- A proper 3-coloring of a graph `G` restricted to a finite vertex set `V`. -/
@[expose] def IsProperThreeColoringOn (V : Finset α) (G : SimpleGraph α) (c : α → Fin 3) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, G.Adj u v → c u ≠ c v

/-- A 3-element subset `t` forms a triangle (`K₃`) in `G`. -/
@[expose] def IsTriangle (G : SimpleGraph α) (t : Finset α) : Prop :=
  t.card = 3 ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v

omit [DecidableEq α] in
/-- Pigeonhole principle for `Fin 3`: in any 3-coloring of a finite set `V`, at least one
color class has cardinality at most `V.card / 3`. -/
theorem pigeonhole_fin3 (V : Finset α) (c : α → Fin 3) :
    ∃ k : Fin 3, (V.filter (fun v => c v = k)).card ≤ V.card / 3 := by
  have h_sum : ∑ k : Fin 3, (V.filter (fun v => c v = k)).card = V.card := by
    simpa [Finset.filter_eq'] using
      (Finset.card_eq_sum_card_fiberwise (f := c) (s := V) (t := (Finset.univ : Finset (Fin 3)))
        (fun _ _ => Finset.mem_univ _)).symm
  have h_fin3 : ∑ k : Fin 3, (V.filter (fun v => c v = k)).card =
      (V.filter (fun v => c v = 0)).card +
      (V.filter (fun v => c v = 1)).card +
      (V.filter (fun v => c v = 2)).card := by
    simp [Fin.sum_univ_three, add_assoc]
  by_contra h
  push Not at h
  have h0 : V.card / 3 + 1 ≤ (V.filter (fun v => c v = 0)).card := h 0
  have h1 : V.card / 3 + 1 ≤ (V.filter (fun v => c v = 1)).card := h 1
  have h2 : V.card / 3 + 1 ≤ (V.filter (fun v => c v = 2)).card := h 2
  omega

/-- In a properly 3-colored triangle, every color `k : Fin 3` appears. -/
theorem triangle_has_all_colors {V : Finset α} {G : SimpleGraph α} {c : α → Fin 3}
    (hc : IsProperThreeColoringOn V G c) {t : Finset α} (htV : t ⊆ V) (ht : IsTriangle G t)
    (k : Fin 3) : ∃ v ∈ t, c v = k := by
  have hinj : Set.InjOn c (t : Set α) := by
    intro u hu v hv huv
    by_contra hne
    exact hc u (htV hu) v (htV hv) (ht.2 u hu v hv hne) huv
  have himg_card : (t.image c).card = 3 := by
    rw [Finset.card_image_of_injOn hinj, ht.1]
  have himg_univ : t.image c = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using himg_card)
  have hk : k ∈ t.image c := himg_univ ▸ Finset.mem_univ k
  exact Finset.mem_image.mp hk

/-- The triangle graph on `{a, b, c}`. -/
@[expose] def triangleGraph (a b c : α) : SimpleGraph α where
  Adj x y := x ∈ ({a, b, c} : Finset α) ∧ y ∈ ({a, b, c} : Finset α) ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

/-- Adding an ear vertex `v` connected to `u` and `w` in `G`. -/
@[expose] def addEar (G : SimpleGraph α) (v u w : α) : SimpleGraph α where
  Adj x y := G.Adj x y ∨
    (x ≠ y ∧ ((x = v ∧ (y = u ∨ y = w)) ∨ (y = v ∧ (x = u ∨ x = w))))
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨hne, h⟩
    · exact Or.inl (G.symm.symm _ _ h)
    · exact Or.inr ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with h | ⟨hne, _⟩
    · exact G.loopless.irrefl _ h
    · exact hne rfl⟩

/-- An inductive characterization of outerplanar triangulations (triangulated `n`-gons, `n ≥ 3`):
start from a single triangle `{a, b, c}` and repeatedly attach an ear `v` to an existing
edge `{u, w}`. -/
inductive IsOuterplanarTriangulation : Finset α → SimpleGraph α → Prop
  | base (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      IsOuterplanarTriangulation {a, b, c} (triangleGraph a b c)
  | ear (V : Finset α) (G : SimpleGraph α) (v u w : α)
      (hT : IsOuterplanarTriangulation V G) (hv : v ∉ V)
      (hu : u ∈ V) (hw : w ∈ V) (huw : G.Adj u w) :
      IsOuterplanarTriangulation (insert v V) (addEar G v u w)

/-- Every edge of an outerplanar triangulation has both endpoints in `V`. -/
theorem outerplanar_adj_mem {V : Finset α} {G : SimpleGraph α}
    (hT : IsOuterplanarTriangulation V G) {x y : α} (hxy : G.Adj x y) :
    x ∈ V ∧ y ∈ V := by
  induction hT generalizing x y with
  | base a b c _ _ _ =>
    exact ⟨hxy.1, hxy.2.1⟩
  | ear V G v u w _ _ hu hw _ ih =>
    change G.Adj x y ∨
      (x ≠ y ∧ ((x = v ∧ (y = u ∨ y = w)) ∨ (y = v ∧ (x = u ∨ x = w)))) at hxy
    rcases hxy with h | ⟨_, ⟨hxv_eq, hy⟩ | ⟨hyv_eq, hx⟩⟩
    · exact ⟨Finset.mem_insert_of_mem (ih h).1, Finset.mem_insert_of_mem (ih h).2⟩
    · subst hxv_eq
      refine ⟨Finset.mem_insert_self x V, ?_⟩
      rcases hy with rfl | rfl <;> exact Finset.mem_insert_of_mem (by assumption)
    · subst hyv_eq
      refine ⟨?_, Finset.mem_insert_self y V⟩
      rcases hx with rfl | rfl <;> exact Finset.mem_insert_of_mem (by assumption)

/-- Every outerplanar triangulation has at least 3 vertices. -/
theorem outerplanar_card_ge_three {V : Finset α} {G : SimpleGraph α}
    (hT : IsOuterplanarTriangulation V G) : 3 ≤ V.card := by
  induction hT with
  | base a b c hab hac hbc =>
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_pair hbc]
  | ear V G v _ _ _ hv _ _ _ ih =>
    rw [Finset.card_insert_of_notMem hv]
    omega

private lemma exists_third_color (a b : Fin 3) : ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- **Fisk's 3-coloring theorem**: every outerplanar triangulation admits a proper 3-coloring. -/
theorem outerplanar_three_colorable {V : Finset α} {G : SimpleGraph α}
    (hT : IsOuterplanarTriangulation V G) :
    ∃ c : α → Fin 3, IsProperThreeColoringOn V G c := by
  induction hT with
  | base a b c hab hac hbc =>
    refine ⟨fun x => if x = a then 0 else if x = b then 1 else 2, ?_⟩
    intro x hx y hy hxy
    have hne : x ≠ y := hxy.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm] at *
  | ear V G v u w hT_sub hv hu hw huw ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨k, hku, hkw⟩ := exists_third_color (c u) (c w)
    refine ⟨fun x => if x = v then k else c x, ?_⟩
    intro x hx y hy hxy
    change G.Adj x y ∨
      (x ≠ y ∧ ((x = v ∧ (y = u ∨ y = w)) ∨ (y = v ∧ (x = u ∨ x = w)))) at hxy
    have hx' : x = v ∨ x ∈ V := Finset.mem_insert.mp hx
    have hy' : y = v ∨ y ∈ V := Finset.mem_insert.mp hy
    rcases hx' with hxv_eq | hxV <;> rcases hy' with hyv_eq | hyV
    · subst hxv_eq; subst hyv_eq
      rcases hxy with h | ⟨hne, _⟩
      · exact absurd h (G.loopless.irrefl _)
      · exact absurd rfl hne
    · subst hxv_eq
      have hvy : y ≠ x := fun h => hv (h ▸ hyV)
      have h_no_G : ¬G.Adj x y := fun h => hv (outerplanar_adj_mem hT_sub h).1
      rcases hxy with h | ⟨_, ⟨_, hyuw⟩ | ⟨hvy', _⟩⟩
      · exact absurd h h_no_G
      · simp only [↓reduceIte, hvy]
        rcases hyuw with rfl | rfl
        · exact hku
        · exact hkw
      · exact absurd hvy' hvy
    · subst hyv_eq
      have hxv : x ≠ y := fun h => hv (h ▸ hxV)
      have h_no_G : ¬G.Adj x y := fun h => hv (outerplanar_adj_mem hT_sub h).2
      rcases hxy with h | ⟨_, ⟨hxv', _⟩ | ⟨_, hxuw⟩⟩
      · exact absurd h h_no_G
      · exact absurd hxv' hxv
      · simp only [↓reduceIte, hxv]
        rcases hxuw with rfl | rfl
        · exact hku.symm
        · exact hkw.symm
    · have hxv : x ≠ v := fun h => hv (h ▸ hxV)
      have hvy : y ≠ v := fun h => hv (h ▸ hyV)
      simp only [hxv, ↓reduceIte, hvy]
      rcases hxy with h | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact hc x hxV y hyV h
      · exact absurd rfl hxv
      · exact absurd rfl hvy

/-- **Ear-clipping 3-colorability** (general graph version): any graph family closed under
removing an ear vertex of degree `≤ 2` whose two neighbors are adjacent is 3-colorable. -/
theorem three_colorable_of_ear_property (P : Finset α → SimpleGraph α → Prop)
    (h_base : ∀ V G, P V G → V.card ≤ 3 → ∃ c : α → Fin 3, IsProperThreeColoringOn V G c)
    (h_ear : ∀ V G, P V G → 4 ≤ V.card →
      ∃ v ∈ V, ∃ u ∈ V, ∃ w ∈ V,
        (∀ z ∈ V, G.Adj v z → z = u ∨ z = w) ∧ P (V.erase v) G) :
    ∀ n (V : Finset α) (G : SimpleGraph α), V.card = n → P V G →
      ∃ c : α → Fin 3, IsProperThreeColoringOn V G c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V G hcard hP
    by_cases hle : V.card ≤ 3
    · exact h_base V G hP hle
    · have hge4 : 4 ≤ V.card := by omega
      obtain ⟨v, hv, u, _, w, _, hnbr, hP'⟩ := h_ear V G hP hge4
      have hcard' : (V.erase v).card = n - 1 := by
        rw [Finset.card_erase_of_mem hv, hcard]
      have hlt : n - 1 < n := by omega
      obtain ⟨c, hc⟩ := ih (n - 1) hlt (V.erase v) G hcard' hP'
      obtain ⟨k, hku, hkw⟩ := exists_third_color (c u) (c w)
      refine ⟨fun x => if x = v then k else c x, ?_⟩
      intro x hx y hy hxy
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · subst hxv; subst hyv; exact absurd hxy (G.loopless.irrefl _)
      · subst hxv
        simp only [↓reduceIte, hyv]
        rcases hnbr y hy hxy with rfl | rfl
        · exact hku
        · exact hkw
      · subst hyv
        simp only [hxv, ↓reduceIte]
        rcases hnbr x hx (G.symm.symm _ _ hxy) with rfl | rfl
        · exact hku.symm
        · exact hkw.symm
      · simp only [hxv, ↓reduceIte, hyv]
        exact hc x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy

/-- **Combinatorial Art Gallery Theorem**: for any outerplanar triangulation `(V, G)` and any
collection `triangles` of triangles in `(V, G)`, there exists a guard set `S ⊆ V` of size
`S.card ≤ V.card / 3` that intersects every triangle in `triangles`. -/
theorem art_gallery_comb {V : Finset α} {G : SimpleGraph α}
    (hT : IsOuterplanarTriangulation V G) (triangles : Finset (Finset α))
    (h_sub : ∀ t ∈ triangles, t ⊆ V) (h_tri : ∀ t ∈ triangles, IsTriangle G t) :
    ∃ S ⊆ V, S.card ≤ V.card / 3 ∧ ∀ t ∈ triangles, ∃ g ∈ S, g ∈ t := by
  obtain ⟨c, hc⟩ := outerplanar_three_colorable hT
  obtain ⟨k, hk⟩ := pigeonhole_fin3 V c
  refine ⟨V.filter (fun v => c v = k), Finset.filter_subset _ _, hk, ?_⟩
  intro t ht
  obtain ⟨g, hgt, hcg⟩ := triangle_has_all_colors hc (h_sub t ht) (h_tri t ht) k
  exact ⟨g, Finset.mem_filter.mpr ⟨h_sub t ht hgt, hcg⟩, hgt⟩

end Combinatorial

section Geometric

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A guard at `g` guards a point `p` in polygon `P` if the closed line segment from `g` to `p`
is contained in `P`. -/
@[expose] def GuardsIn (P : Set E) (g p : E) : Prop :=
  segment ℝ g p ⊆ P

/-- A guard set `S` guards `P` if every point `p ∈ P` is guarded by some `g ∈ S`. -/
@[expose] def GuardedBy (P : Set E) (S : Finset E) : Prop :=
  ∀ p ∈ P, ∃ g ∈ S, GuardsIn P g p

/-- A valid triangulation of a polygon `P ⊆ E` with vertex set `V`:
- `G` is an outerplanar triangulation on `V`;
- `triangles` is a collection of 3-cliques of `G` contained in `V`;
- each triangle's convex hull lies inside `P`, and their union covers `P`. -/
structure PolygonTriangulation (P : Set E) (V : Finset E) where
  G : SimpleGraph E
  triangles : Finset (Finset E)
  triangulation_valid : IsOuterplanarTriangulation V G
  triangles_sub_V : ∀ t ∈ triangles, t ⊆ V
  triangles_are_K3 : ∀ t ∈ triangles, IsTriangle G t
  triangles_in_P : ∀ t ∈ triangles, convexHull ℝ (t : Set E) ⊆ P
  triangles_cover_P : P ⊆ ⋃ t ∈ triangles, convexHull ℝ (t : Set E)

/-- **Art Gallery Theorem (Chvátal-Fisk)**:
Any polygon `P` with `n` vertices admitting a valid triangulation can be guarded by at most
`⌊n / 3⌋` vertex guards. -/
theorem art_gallery_theorem {P : Set E} {V : Finset E} (T : PolygonTriangulation P V) :
    ∃ S ⊆ V, S.card ≤ V.card / 3 ∧ GuardedBy P S := by
  obtain ⟨S, hSV, hScard, h_hit⟩ :=
    art_gallery_comb T.triangulation_valid T.triangles T.triangles_sub_V T.triangles_are_K3
  refine ⟨S, hSV, hScard, ?_⟩
  intro p hp
  have hp_cov := T.triangles_cover_P hp
  simp only [Set.mem_iUnion, exists_prop] at hp_cov
  obtain ⟨t, ht_mem, hp_hull⟩ := hp_cov
  obtain ⟨g, hgS, hgt⟩ := h_hit t ht_mem
  refine ⟨g, hgS, ?_⟩
  have hg_hull : g ∈ convexHull ℝ (t : Set E) := subset_convexHull ℝ (t : Set E) hgt
  have hseg : segment ℝ g p ⊆ convexHull ℝ (t : Set E) :=
    (convex_convexHull ℝ (t : Set E)).segment_subset hg_hull hp_hull
  exact hseg.trans (T.triangles_in_P t ht_mem)

/-- **Art Gallery Lower Bound (Sharpness / Chvátal's Comb)**:
If a polygon `P` contains `k` witness points `w : Fin k → E` whose visibility regions are
pairwise disjoint (no single guard can see two distinct witnesses), then any guard set `S`
for `P` must have at least `k` guards. In particular, for `n = 3 * k`, at least `n / 3` guards
are required. -/
theorem art_gallery_lower_bound {P : Set E} {k : ℕ} (w : Fin k → E)
    (hw : ∀ i : Fin k, w i ∈ P)
    (h_disj : ∀ g : E, ∀ i j : Fin k, GuardsIn P g (w i) → GuardsIn P g (w j) → i = j)
    {S : Finset E} (hS : GuardedBy P S) :
    k ≤ S.card := by
  have h_exists : ∀ i : Fin k, ∃ g ∈ S, GuardsIn P g (w i) :=
    fun i => hS (w i) (hw i)
  choose f hfS hfG using h_exists
  have hinj : Function.Injective f := by
    intro i j hij
    exact h_disj (f i) i j (hfG i) (hij ▸ hfG j)
  have hcard : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  calc k = (Finset.univ.image f).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hfS i)

end Geometric

end ArtGallery
