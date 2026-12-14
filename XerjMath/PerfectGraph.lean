/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sigma

/-!
# Lovász's Weak Perfect Graph Theorem

This file formalizes Lovász's Weak Perfect Graph Theorem (1972): a finite simple graph `G`
is perfect if and only if its complement `Gᶜ` is perfect.

## Main Definitions and Theorems
- `IsClique`, `IsIndep`, `HasColoring`: cliques, independent sets, and proper `k`-colorings
  on induced subgraphs `G[S]`.
- `cliqueNum`, `indepNum`, `chromaticNum`: clique number `ω(G, S)`, independence number
  `α(G, S)`, and chromatic number `χ(G, S)`.
- `IsPerfect`: `∀ S, HasColoring G S (cliqueNum G S)`, shown equivalent to
  `∀ S, chromaticNum G S = cliqueNum G S` (`isPerfect_iff_chromaticNum_eq_cliqueNum`).
- `card_le_indepNum_mul_cliqueNum_of_isPerfect`: for any perfect graph `G` and induced
  subgraph `S`, `S.card ≤ indepNum G S * cliqueNum G S`.
- `isPerfect_replicateVertex` (**Replication Lemma**): replicating a vertex in a perfect
  graph preserves perfection.
- `weak_perfect_graph_theorem`: `IsPerfect G ↔ IsPerfect Gᶜ`.
-/

public section

namespace PerfectGraph

open scoped Classical

section Basics

variable {V : Type*}

/-- A subset `K : Finset V` is a clique in `G` if all distinct pairs in `K` are adjacent. -/
@[expose] def IsClique (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v

/-- A subset `I : Finset V` is an independent set in `G` if no two vertices in `I` are adjacent. -/
@[expose] def IsIndep (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬G.Adj u v

/-- `G[S]` admits a proper `k`-coloring. -/
@[expose] def HasColoring (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ c : S → Fin k, ∀ u v : S, G.Adj u.1 v.1 → c u ≠ c v

/-- Clique number `ω(G, S)` of the induced subgraph `G[S]`. -/
@[expose] noncomputable def cliqueNum (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (S.powerset.filter (fun K => IsClique G K)).sup Finset.card

/-- Independence number `α(G, S)` of the induced subgraph `G[S]`. -/
@[expose] noncomputable def indepNum (G : SimpleGraph V) (S : Finset V) : ℕ :=
  cliqueNum Gᶜ S

/-- A finite simple graph `G` is perfect if every induced subgraph `G[S]` can be properly
colored with `ω(G, S)` colors. -/
@[expose] def IsPerfect (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, HasColoring G S (cliqueNum G S)

theorem isIndep_iff_isClique_compl (G : SimpleGraph V) (I : Finset V) :
    IsIndep G I ↔ IsClique Gᶜ I := by
  constructor <;> intro h u hu v hv hne
  · exact ⟨hne, h u hu v hv hne⟩
  · exact (h u hu v hv hne).2

theorem cliqueNum_compl (G : SimpleGraph V) (S : Finset V) :
    cliqueNum Gᶜ S = indepNum G S := rfl

theorem indepNum_compl (G : SimpleGraph V) (S : Finset V) :
    indepNum Gᶜ S = cliqueNum G S := by
  simp [indepNum, compl_compl]

theorem isClique_empty (G : SimpleGraph V) : IsClique G ∅ := by
  intro _ hu; simp at hu

theorem isClique_singleton (G : SimpleGraph V) (v : V) : IsClique G {v} := by
  intro u hu w hw hne
  simp only [Finset.mem_singleton] at hu hw
  exact absurd (hu.trans hw.symm) hne

theorem isClique_subset {G : SimpleGraph V} {K₁ K₂ : Finset V}
    (hsub : K₁ ⊆ K₂) (hK₂ : IsClique G K₂) : IsClique G K₁ :=
  fun u hu v hv hne => hK₂ u (hsub hu) v (hsub hv) hne

theorem isIndep_subset {G : SimpleGraph V} {I₁ I₂ : Finset V}
    (hsub : I₁ ⊆ I₂) (hI₂ : IsIndep G I₂) : IsIndep G I₁ :=
  fun u hu v hv hne => hI₂ u (hsub hu) v (hsub hv) hne

theorem card_le_cliqueNum {G : SimpleGraph V} {S K : Finset V}
    (hKS : K ⊆ S) (hK : IsClique G K) : K.card ≤ cliqueNum G S := by
  refine Finset.le_sup (f := Finset.card) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKS, hK⟩

theorem card_le_indepNum {G : SimpleGraph V} {S I : Finset V}
    (hIS : I ⊆ S) (hI : IsIndep G I) : I.card ≤ indepNum G S :=
  card_le_cliqueNum hIS ((isIndep_iff_isClique_compl G I).mp hI)

theorem exists_clique_of_cliqueNum {G : SimpleGraph V} (S : Finset V) :
    ∃ K ⊆ S, IsClique G K ∧ K.card = cliqueNum G S := by
  have hne : (S.powerset.filter (fun K => IsClique G K)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), isClique_empty G⟩⟩
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hKmem
  exact ⟨K, hKmem.1, hKmem.2, hKmax.symm⟩

theorem exists_indep_of_indepNum {G : SimpleGraph V} (S : Finset V) :
    ∃ I ⊆ S, IsIndep G I ∧ I.card = indepNum G S := by
  obtain ⟨I, hIS, hI, hcard⟩ := exists_clique_of_cliqueNum (G := Gᶜ) S
  exact ⟨I, hIS, (isIndep_iff_isClique_compl G I).mpr hI, hcard⟩

theorem cliqueNum_mono {G : SimpleGraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    cliqueNum G S₁ ≤ cliqueNum G S₂ := by
  obtain ⟨K, hKS₁, hK, hcard⟩ := exists_clique_of_cliqueNum (G := G) S₁
  rw [← hcard]
  exact card_le_cliqueNum (hKS₁.trans h) hK

theorem indepNum_mono {G : SimpleGraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    indepNum G S₁ ≤ indepNum G S₂ :=
  cliqueNum_mono (G := Gᶜ) h

theorem cliqueNum_pos_of_nonempty {G : SimpleGraph V} {S : Finset V} (hS : S.Nonempty) :
    0 < cliqueNum G S := by
  obtain ⟨v, hv⟩ := hS
  have h1 : ({v} : Finset V).card ≤ cliqueNum G S :=
    card_le_cliqueNum (Finset.singleton_subset_iff.mpr hv) (isClique_singleton G v)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using h1)

theorem indepNum_pos_of_nonempty {G : SimpleGraph V} {S : Finset V} (hS : S.Nonempty) :
    0 < indepNum G S :=
  cliqueNum_pos_of_nonempty (G := Gᶜ) hS

theorem cliqueNum_le_of_hasColoring {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hc : HasColoring G S k) : cliqueNum G S ≤ k := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨K, hKS, hK, hcard⟩ := exists_clique_of_cliqueNum (G := G) S
  rw [← hcard]
  have hinj : Set.InjOn (fun v : K => c ⟨v.1, hKS v.2⟩) (Finset.univ : Finset K) := by
    intro u _ v _ huv
    by_contra hne
    have hne' : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
    exact hc ⟨u.1, hKS u.2⟩ ⟨v.1, hKS v.2⟩ (hK u.1 u.2 v.1 v.2 hne') huv
  calc K.card = (Finset.univ : Finset K).card := (Finset.card_attach (s := K)).symm
    _ = ((Finset.univ : Finset K).image (fun v : K => c ⟨v.1, hKS v.2⟩)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = k := Finset.card_fin k

theorem hasColoring_mono {G : SimpleGraph V} {S : Finset V} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (hc : HasColoring G S k₁) : HasColoring G S k₂ := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun v => Fin.castLE h (c v), fun u v huv => ?_⟩
  intro heq
  exact hc u v huv (Fin.castLE_injective h heq)

theorem hasColoring_of_card {G : SimpleGraph V} (S : Finset V) :
    HasColoring G S S.card := by
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨fun v => e v, fun u v huv heq => ?_⟩
  have heq' : u = v := e.injective heq
  exact G.loopless.irrefl u.1 (heq' ▸ huv)

/-- Chromatic number `χ(G, S)` of the induced subgraph `G[S]`. -/
@[expose] noncomputable def chromaticNum (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.find ⟨S.card, hasColoring_of_card S (G := G)⟩

theorem hasColoring_chromaticNum (G : SimpleGraph V) (S : Finset V) :
    HasColoring G S (chromaticNum G S) :=
  Nat.find_spec ⟨S.card, hasColoring_of_card S (G := G)⟩

theorem cliqueNum_le_chromaticNum (G : SimpleGraph V) (S : Finset V) :
    cliqueNum G S ≤ chromaticNum G S :=
  cliqueNum_le_of_hasColoring (hasColoring_chromaticNum G S)

theorem chromaticNum_le_of_hasColoring {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hc : HasColoring G S k) : chromaticNum G S ≤ k :=
  Nat.find_min' ⟨S.card, hasColoring_of_card S (G := G)⟩ hc

theorem isPerfect_iff_chromaticNum_eq_cliqueNum (G : SimpleGraph V) :
    IsPerfect G ↔ ∀ S : Finset V, chromaticNum G S = cliqueNum G S := by
  constructor
  · intro hG S
    exact le_antisymm (chromaticNum_le_of_hasColoring (hG S)) (cliqueNum_le_chromaticNum G S)
  · intro hG S
    rw [← hG S]
    exact hasColoring_chromaticNum G S

/-- In any properly `k`-colored set `S`, `S.card ≤ k * α(G, S)`. -/
theorem card_le_mul_indepNum_of_hasColoring {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hc : HasColoring G S k) : S.card ≤ k * indepNum G S := by
  obtain ⟨c, hc⟩ := hc
  have h_sum : ∑ i : Fin k, (S.attach.filter (fun v => c v = i)).card = S.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := c) (s := S.attach)
      (t := (Finset.univ : Finset (Fin k))) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_attach] at h1
    simpa [Finset.filter_eq'] using h1.symm
  have h_le : ∀ i : Fin k, (S.attach.filter (fun v => c v = i)).card ≤ indepNum G S := by
    intro i
    let I : Finset V := (S.attach.filter (fun v => c v = i)).image Subtype.val
    have hI_card : I.card = (S.attach.filter (fun v => c v = i)).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hI_sub : I ⊆ S := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact v.2
    have hI_indep : IsIndep G I := by
      intro x hx y hy hne hadj
      obtain ⟨vx, hvx, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨vy, hvy, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter] at hvx hvy
      exact hc vx vy hadj (hvx.2.trans hvy.2.symm)
    rw [← hI_card]
    exact card_le_indepNum hI_sub hI_indep
  calc S.card = ∑ i : Fin k, (S.attach.filter (fun v => c v = i)).card := h_sum.symm
    _ ≤ ∑ _i : Fin k, indepNum G S := Finset.sum_le_sum fun i _ => h_le i
    _ = k * indepNum G S := by simp

/-- Every induced subgraph of a perfect graph satisfies `|S| ≤ α(G, S) * ω(G, S)`. -/
theorem card_le_indepNum_mul_cliqueNum_of_isPerfect {G : SimpleGraph V} (hG : IsPerfect G)
    (S : Finset V) : S.card ≤ indepNum G S * cliqueNum G S := by
  rw [Nat.mul_comm]
  exact card_le_mul_indepNum_of_hasColoring (hG S)

/-- Transporting perfection along a graph isomorphism. -/
theorem isPerfect_of_equiv {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : W ≃ V) (he : ∀ u v : W, H.Adj u v ↔ G.Adj (e u) (e v))
    (hG : IsPerfect G) : IsPerfect H := by
  intro S
  let S' : Finset V := S.image e
  have hS'_card : cliqueNum G S' ≤ cliqueNum H S := by
    obtain ⟨K', hK'S, hK', hcard⟩ := exists_clique_of_cliqueNum (G := G) S'
    rw [← hcard]
    let K : Finset W := S.filter (fun w => e w ∈ K')
    have hK_img : K.image e = K' := by
      ext v
      simp only [K, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨w, ⟨_, hwe⟩, rfl⟩; exact hwe
      · intro hv
        obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp (hK'S hv)
        exact ⟨w, ⟨hwS, hv⟩, rfl⟩
    have hK_card : K.card = K'.card := by
      rw [← hK_img, Finset.card_image_of_injective _ e.injective]
    have hK_clique : IsClique H K := by
      intro u hu v hv hne
      rw [Finset.mem_filter] at hu hv
      exact (he u v).mpr (hK' (e u) hu.2 (e v) hv.2 (fun h => hne (e.injective h)))
    rw [← hK_card]
    exact card_le_cliqueNum (Finset.filter_subset _ _) hK_clique
  obtain ⟨c, hc⟩ := hG S'
  refine hasColoring_mono hS'_card ⟨fun w => c ⟨e w.1, Finset.mem_image_of_mem _ w.2⟩, ?_⟩
  intro u v huv
  exact hc ⟨e u.1, Finset.mem_image_of_mem _ u.2⟩ ⟨e v.1, Finset.mem_image_of_mem _ v.2⟩
    ((he u.1 v.1).mp huv)

/-- Induced subgraph of `G` on a `Finset V`. -/
@[expose] def induceGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph S where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

/-- Induced subgraph of a perfect graph on `S : Finset V` is perfect. -/
theorem isPerfect_induce {G : SimpleGraph V} (hG : IsPerfect G) (S : Finset V) :
    IsPerfect (induceGraph G S) := by
  intro T
  let T' : Finset V := T.image Subtype.val
  have h_le : cliqueNum G T' ≤ cliqueNum (induceGraph G S) T := by
    obtain ⟨K', hK'T, hK', hcard⟩ := exists_clique_of_cliqueNum (G := G) T'
    rw [← hcard]
    let K : Finset S := T.filter (fun x => x.1 ∈ K')
    have hK_img : K.image Subtype.val = K' := by
      ext v
      simp only [K, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hv
        obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp (hK'T hv)
        exact ⟨x, ⟨hxT, hv⟩, rfl⟩
    have hK_card : K.card = K'.card := by
      rw [← hK_img, Finset.card_image_of_injective _ Subtype.val_injective]
    have hK_clique : IsClique (induceGraph G S) K := by
      intro u hu v hv hne
      rw [Finset.mem_filter] at hu hv
      exact hK' u.1 hu.2 v.1 hv.2 (fun h => hne (Subtype.ext h))
    rw [← hK_card]
    exact card_le_cliqueNum (Finset.filter_subset _ _) hK_clique
  obtain ⟨c, hc⟩ := hG T'
  refine hasColoring_mono h_le ⟨fun u => c ⟨u.1.1, Finset.mem_image_of_mem _ u.2⟩, ?_⟩
  intro u v huv
  exact hc ⟨u.1.1, Finset.mem_image_of_mem _ u.2⟩ ⟨v.1.1, Finset.mem_image_of_mem _ v.2⟩ huv

end Basics

section Replication

variable {V : Type*}

/-- Replicate a vertex `v : V` in `G` by adding a new vertex `none : Option V` adjacent to
`some v` and to all neighbors of `v`. -/
@[expose] def replicateVertex (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, some y => y = v ∨ G.Adj v y
    | some x, none => x = v ∨ G.Adj x v
    | none, none => False
  symm := ⟨fun x y h => by
    rcases x with _ | x <;> rcases y with _ | y
    · exact h
    · exact h.imp id (fun h' => G.symm.symm _ _ h')
    · exact h.imp id (fun h' => G.symm.symm _ _ h')
    · exact G.symm.symm _ _ h⟩
  loopless := ⟨fun x h => by
    rcases x with _ | x
    · exact h
    · exact G.loopless.irrefl _ h⟩

/-- **Replication Lemma**: Replicating a vertex in a perfect graph produces a perfect graph. -/
theorem isPerfect_replicateVertex {G : SimpleGraph V} (hG : IsPerfect G) (v : V) :
    IsPerfect (replicateVertex G v) := by
  intro S
  let S₀ : Finset V := S.filterMap id (fun _ _ _ h1 h2 => h1.trans h2.symm)
  have hS₀_mem : ∀ x : V, x ∈ S₀ ↔ some x ∈ S := by
    intro x
    simp [S₀, Finset.mem_filterMap]
  by_cases h_none : none ∈ S
  · by_cases hv₀ : v ∈ S₀
    · -- Case C: both `none` and `some v` are in `S`
      have h_omega_le : cliqueNum G S₀ ≤ cliqueNum (replicateVertex G v) S := by
        obtain ⟨K, hKS₀, hK, hcard⟩ := exists_clique_of_cliqueNum (G := G) S₀
        rw [← hcard]
        have hK_img_sub : K.image some ⊆ S := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact (hS₀_mem y).mp (hKS₀ hy)
        have hK_img_clique : IsClique (replicateVertex G v) (K.image some) := by
          intro a ha b hb hne
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          exact hK x hx y hy (fun h => hne (congrArg some h))
        rw [← Finset.card_image_of_injective K (Option.some_injective V)]
        exact card_le_cliqueNum hK_img_sub hK_img_clique
      by_cases h_v_in_max : ∃ K ⊆ S₀, IsClique G K ∧ K.card = cliqueNum G S₀ ∧ v ∈ K
      · -- Subcase C1: `v` lies in some maximum clique `K` of `S₀`
        obtain ⟨K, hKS₀, hK, hKcard, hvK⟩ := h_v_in_max
        have h_omega_succ : cliqueNum G S₀ + 1 ≤ cliqueNum (replicateVertex G v) S := by
          let K' : Finset (Option V) := insert none (K.image some)
          have hK'_sub : K' ⊆ S := Finset.insert_subset_iff.mpr ⟨h_none, fun x hx => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            exact (hS₀_mem y).mp (hKS₀ hy)⟩
          have hK'_clique : IsClique (replicateVertex G v) K' := by
            intro a ha b hb hne
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
              rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact absurd rfl hne
            · obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.mp hb'
              by_cases hyv : y = v
              · exact Or.inl hyv
              · exact Or.inr (hK v hvK y hyK (Ne.symm hyv))
            · obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp ha'
              by_cases hxv : x = v
              · exact Or.inl hxv
              · exact Or.inr (hK x hxK v hvK hxv)
            · obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp ha'
              obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.mp hb'
              exact hK x hxK y hyK (fun h => hne (congrArg some h))
          have hK'_card : K'.card = K.card + 1 := by
            rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_image_of_injective _ (Option.some_injective V)]
          rw [← hKcard, ← hK'_card]
          exact card_le_cliqueNum hK'_sub hK'_clique
        obtain ⟨c, hc⟩ := hG S₀
        refine hasColoring_mono h_omega_succ ⟨fun x => match x with
          | ⟨none, _⟩ => Fin.last (cliqueNum G S₀)
          | ⟨some y, hy⟩ => (c ⟨y, (hS₀_mem y).mpr hy⟩).castSucc, ?_⟩
        intro a b hab
        rcases a with ⟨_ | x, ha⟩ <;> rcases b with ⟨_ | y, hb⟩
        · exact absurd hab ((replicateVertex G v).loopless.irrefl _)
        · exact (Fin.castSucc_lt_last _).ne'
        · exact (Fin.castSucc_lt_last _).ne
        · intro heq
          exact hc ⟨x, (hS₀_mem x).mpr ha⟩ ⟨y, (hS₀_mem y).mpr hb⟩ hab
            (Fin.castSucc_injective _ heq)
      · -- Subcase C2: `v` does not lie in any maximum clique of `S₀`
        obtain ⟨c, hc⟩ := hG S₀
        let ω₀ := cliqueNum G S₀
        have hω₀_pos : 0 < ω₀ := cliqueNum_pos_of_nonempty ⟨v, hv₀⟩
        let I'₀ : Finset S₀ := (S₀.attach.filter (fun x => c x = c ⟨v, hv₀⟩)).erase ⟨v, hv₀⟩
        let I' : Finset V := I'₀.image Subtype.val
        have hI'_sub : I' ⊆ S₀ := by
          intro x hx
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
          exact y.2
        have hv_not_I' : v ∉ I' := by
          intro hvI
          obtain ⟨y, hy, hyval⟩ := Finset.mem_image.mp hvI
          have hy_eq : y = ⟨v, hv₀⟩ := Subtype.ext hyval
          exact (Finset.mem_erase.mp hy).1 hy_eq
        have h_omega_drop : cliqueNum G (S₀ \ I') ≤ ω₀ - 1 := by
          obtain ⟨K, hKsdiff, hK, hKcard⟩ := exists_clique_of_cliqueNum (G := G) (S₀ \ I')
          rw [← hKcard]
          have hKS₀ : K ⊆ S₀ := hKsdiff.trans Finset.sdiff_subset
          have hK_le : K.card ≤ ω₀ := card_le_cliqueNum hKS₀ hK
          by_contra h_not_le
          have hK_eq : K.card = ω₀ := by omega
          have hv_not_K : v ∉ K := fun hvK => h_v_in_max ⟨K, hKS₀, hK, hK_eq, hvK⟩
          have hinj : Set.InjOn (fun x : K => c ⟨x.1, hKS₀ x.2⟩) (Finset.univ : Finset K) := by
            intro x _ y _ hxy
            by_contra hne
            exact hc ⟨x.1, hKS₀ x.2⟩ ⟨y.1, hKS₀ y.2⟩
              (hK x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))) hxy
          have himg_card : ((Finset.univ : Finset K).image
              (fun x : K => c ⟨x.1, hKS₀ x.2⟩)).card = ω₀ := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_coe, hK_eq]
          have himg_univ : (Finset.univ : Finset K).image
              (fun x : K => c ⟨x.1, hKS₀ x.2⟩) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using himg_card)
          have hmem : c ⟨v, hv₀⟩ ∈ (Finset.univ : Finset K).image
              (fun x : K => c ⟨x.1, hKS₀ x.2⟩) := himg_univ ▸ Finset.mem_univ _
          obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hmem
          have hu_ne : (⟨u.1, hKS₀ u.2⟩ : S₀) ≠ ⟨v, hv₀⟩ :=
            fun h => hv_not_K (by cases h; exact u.2)
          have hu_I' : u.1 ∈ I' := by
            refine Finset.mem_image.mpr ⟨⟨u.1, hKS₀ u.2⟩, ?_, rfl⟩
            exact Finset.mem_erase.mpr ⟨hu_ne,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu_eq⟩⟩
          exact (Finset.mem_sdiff.mp (hKsdiff u.2)).2 hu_I'
        obtain ⟨c', hc'⟩ := hasColoring_mono h_omega_drop (hG (S₀ \ I'))
        have h_omega_eq : (ω₀ - 1) + 1 ≤ cliqueNum (replicateVertex G v) S := by
          omega
        refine hasColoring_mono h_omega_eq ⟨fun x => match x with
          | ⟨none, _⟩ => Fin.last (ω₀ - 1)
          | ⟨some y, hy⟩ =>
            if hyI : y ∈ I' then Fin.last (ω₀ - 1)
            else (c' ⟨y, Finset.mem_sdiff.mpr ⟨(hS₀_mem y).mpr hy, hyI⟩⟩).castSucc, ?_⟩
        intro a b hab
        rcases a with ⟨_ | x, ha⟩ <;> rcases b with ⟨_ | y, hb⟩
        · exact absurd hab ((replicateVertex G v).loopless.irrefl _)
        · dsimp only
          split_ifs with hyI
          · obtain ⟨uy, huy, huy_val⟩ := Finset.mem_image.mp hyI
            have huy_eq : uy = ⟨y, (hS₀_mem y).mpr hb⟩ := Subtype.ext huy_val
            rw [Finset.mem_erase, Finset.mem_filter] at huy
            have hyv : y ≠ v := fun h => huy.1 (Subtype.ext (huy_val.trans h))
            have hcy : c ⟨y, (hS₀_mem y).mpr hb⟩ = c ⟨v, hv₀⟩ := huy_eq ▸ huy.2.2
            rcases hab with rfl | hadj
            · exact absurd rfl hyv
            · exact absurd hcy.symm (hc ⟨v, hv₀⟩ ⟨y, (hS₀_mem y).mpr hb⟩ hadj)
          · exact (Fin.castSucc_lt_last _).ne'
        · dsimp only
          split_ifs with hxI
          · obtain ⟨ux, hux, hux_val⟩ := Finset.mem_image.mp hxI
            have hux_eq : ux = ⟨x, (hS₀_mem x).mpr ha⟩ := Subtype.ext hux_val
            rw [Finset.mem_erase, Finset.mem_filter] at hux
            have hxv : x ≠ v := fun h => hux.1 (Subtype.ext (hux_val.trans h))
            have hcx : c ⟨x, (hS₀_mem x).mpr ha⟩ = c ⟨v, hv₀⟩ := hux_eq ▸ hux.2.2
            rcases hab with rfl | hadj
            · exact absurd rfl hxv
            · exact absurd hcx (hc ⟨x, (hS₀_mem x).mpr ha⟩ ⟨v, hv₀⟩ hadj)
          · exact (Fin.castSucc_lt_last _).ne
        · dsimp only
          by_cases hxI : x ∈ I' <;> by_cases hyI : y ∈ I' <;> simp only [hxI, hyI, ↓reduceDIte]
          · obtain ⟨ux, hux, hux_val⟩ := Finset.mem_image.mp hxI
            obtain ⟨uy, huy, huy_val⟩ := Finset.mem_image.mp hyI
            have hux_eq : ux = ⟨x, (hS₀_mem x).mpr ha⟩ := Subtype.ext hux_val
            have huy_eq : uy = ⟨y, (hS₀_mem y).mpr hb⟩ := Subtype.ext huy_val
            rw [Finset.mem_erase, Finset.mem_filter] at hux huy
            have hcx : c ⟨x, (hS₀_mem x).mpr ha⟩ = c ⟨v, hv₀⟩ := hux_eq ▸ hux.2.2
            have hcy : c ⟨y, (hS₀_mem y).mpr hb⟩ = c ⟨v, hv₀⟩ := huy_eq ▸ huy.2.2
            exact absurd (hcx.trans hcy.symm) (hc ⟨x, (hS₀_mem x).mpr ha⟩ ⟨y, (hS₀_mem y).mpr hb⟩ hab)
          · exact (Fin.castSucc_lt_last _).ne'
          · exact (Fin.castSucc_lt_last _).ne
          · intro heq
            exact hc' ⟨x, Finset.mem_sdiff.mpr ⟨(hS₀_mem x).mpr ha, hxI⟩⟩
              ⟨y, Finset.mem_sdiff.mpr ⟨(hS₀_mem y).mpr hb, hyI⟩⟩ hab
              (Fin.castSucc_injective _ heq)
    · -- Case B: `none ∈ S` and `some v ∉ S`
      let f : Option V → V := Option.elim' v id
      have hf_inj : Set.InjOn f (S : Set (Option V)) := by
        intro a ha b hb hab
        rcases a with _ | x <;> rcases b with _ | y
        · rfl
        · change v = y at hab; exact False.elim (hv₀ (hab ▸ (hS₀_mem y).mpr hb))
        · change x = v at hab; exact False.elim (hv₀ (hab.symm ▸ (hS₀_mem x).mpr ha))
        · exact congrArg some hab
      have hf_adj : ∀ a ∈ S, ∀ b ∈ S,
          (replicateVertex G v).Adj a b ↔ G.Adj (f a) (f b) := by
        intro a ha b hb
        rcases a with _ | x <;> rcases b with _ | y
        · simp [replicateVertex, f]
        · have hyv : y ≠ v := fun h => hv₀ (h ▸ (hS₀_mem y).mpr hb)
          simp [replicateVertex, f, hyv]
        · have hxv : x ≠ v := fun h => hv₀ (h ▸ (hS₀_mem x).mpr ha)
          simp [replicateVertex, f, hxv]
        · rfl
      let S' : Finset V := S.image f
      have h_le : cliqueNum G S' ≤ cliqueNum (replicateVertex G v) S := by
        obtain ⟨K', hK'S, hK', hcard⟩ := exists_clique_of_cliqueNum (G := G) S'
        rw [← hcard]
        let K : Finset (Option V) := S.filter (fun a => f a ∈ K')
        have hK_img : K.image f = K' := by
          ext y
          simp only [K, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨a, ⟨_, haK⟩, rfl⟩; exact haK
          · intro hy
            obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp (hK'S hy)
            exact ⟨a, ⟨haS, hy⟩, rfl⟩
        have hK_card : K.card = K'.card := by
          rw [← hK_img, Finset.card_image_of_injOn (hf_inj.mono (Finset.filter_subset _ _))]
        have hK_clique : IsClique (replicateVertex G v) K := by
          intro a ha b hb hne
          rw [Finset.mem_filter] at ha hb
          refine (hf_adj a ha.1 b hb.1).mpr (hK' (f a) ha.2 (f b) hb.2 ?_)
          intro hfab
          exact hne (hf_inj ha.1 hb.1 hfab)
        rw [← hK_card]
        exact card_le_cliqueNum (Finset.filter_subset _ _) hK_clique
      obtain ⟨c, hc⟩ := hG S'
      refine hasColoring_mono h_le ⟨fun a => c ⟨f a.1, Finset.mem_image_of_mem _ a.2⟩, ?_⟩
      intro a b hab
      exact hc ⟨f a.1, Finset.mem_image_of_mem _ a.2⟩ ⟨f b.1, Finset.mem_image_of_mem _ b.2⟩
        ((hf_adj a.1 a.2 b.1 b.2).mp hab)
  · -- Case A: `none ∉ S`
    have h_le : cliqueNum G S₀ ≤ cliqueNum (replicateVertex G v) S := by
      obtain ⟨K, hKS₀, hK, hcard⟩ := exists_clique_of_cliqueNum (G := G) S₀
      rw [← hcard, ← Finset.card_image_of_injective K (Option.some_injective V)]
      refine card_le_cliqueNum (fun x hx => ?_) (fun a ha b hb hne => ?_)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact (hS₀_mem y).mp (hKS₀ hy)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        exact hK x hx y hy (fun h => hne (congrArg some h))
    obtain ⟨c, hc⟩ := hG S₀
    have h_some : ∀ a : S, ∃ x : V, a.1 = some x := by
      intro a
      cases h : a.1 with
      | none => exact absurd (h ▸ a.2) h_none
      | some x => exact ⟨x, rfl⟩
    refine hasColoring_mono h_le ⟨fun a =>
      let x := Classical.choose (h_some a)
      have hx : a.1 = some x := Classical.choose_spec (h_some a)
      c ⟨x, (hS₀_mem x).mpr (hx ▸ a.2)⟩, ?_⟩
    intro a b hab
    have hxa : a.1 = some (Classical.choose (h_some a)) := Classical.choose_spec (h_some a)
    have hyb : b.1 = some (Classical.choose (h_some b)) := Classical.choose_spec (h_some b)
    have hab' : G.Adj (Classical.choose (h_some a)) (Classical.choose (h_some b)) := by
      rw [hxa, hyb] at hab
      exact hab
    exact hc _ _ hab'

/-- Weighted replication of `G` with integer weights `w : V → ℕ`: each vertex `v` is replaced
by a clique of `w v` copies. -/
@[expose] def weightedReplication (G : SimpleGraph V) (w : V → ℕ) :
    SimpleGraph (Σ v : V, Fin (w v)) where
  Adj x y := (x.1 = y.1 ∧ x.2.1 ≠ y.2.1) ∨ G.Adj x.1 y.1
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (G.symm.symm _ _ h)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, h2⟩ | h
    · exact h2 rfl
    · exact G.loopless.irrefl _ h⟩

/-- Perfection is preserved under arbitrary weighted vertex replication. -/
theorem isPerfect_weightedReplication [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfect G) :
    ∀ w : V → ℕ, IsPerfect (weightedReplication G w) := by
  suffices h : ∀ n : ℕ, ∀ w : V → ℕ, (∑ v : V, (w v - 1)) = n →
      IsPerfect (weightedReplication G w) from fun w => h _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn
    by_cases h_le1 : ∀ v : V, w v ≤ 1
    · -- Base case: every weight is `0` or `1`, so `Sigma.fst` embeds into `V`
      intro S
      let S₀ : Finset V := S.image Sigma.fst
      have h_inj : Set.InjOn Sigma.fst (S : Set (Σ v : V, Fin (w v))) := by
        rintro ⟨vx, ix⟩ _ ⟨vy, iy⟩ _ hxy
        dsimp only at hxy
        subst hxy
        have hle := h_le1 vx
        have hix := ix.isLt
        have hiy := iy.isLt
        have h0x : ix.1 = 0 := by omega
        have h0y : iy.1 = 0 := by omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (h0x.trans h0y.symm)))
      have h_adj : ∀ x y : Σ v : V, Fin (w v),
          (weightedReplication G w).Adj x y ↔ G.Adj x.1 y.1 := by
        rintro ⟨vx, ix⟩ ⟨vy, iy⟩
        constructor
        · rintro (⟨h1, h2⟩ | h)
          · dsimp only at h1 h2
            subst h1
            have hle := h_le1 vx
            have hix := ix.isLt
            have hiy := iy.isLt
            exact absurd (by omega : ix.1 = iy.1) h2
          · exact h
        · exact Or.inr
      have h_le : cliqueNum G S₀ ≤ cliqueNum (weightedReplication G w) S := by
        obtain ⟨K₀, hK₀S, hK₀, hcard⟩ := exists_clique_of_cliqueNum (G := G) S₀
        rw [← hcard]
        let K : Finset (Σ v : V, Fin (w v)) := S.filter (fun x => x.1 ∈ K₀)
        have hK_img : K.image Sigma.fst = K₀ := by
          ext v
          simp only [K, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hv
            obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (hK₀S hv)
            exact ⟨x, ⟨hxS, hv⟩, rfl⟩
        have hK_card : K.card = K₀.card := by
          rw [← hK_img, Finset.card_image_of_injOn (h_inj.mono (Finset.filter_subset _ _))]
        have hK_clique : IsClique (weightedReplication G w) K := by
          intro x hx y hy hne
          rw [Finset.mem_filter] at hx hy
          refine (h_adj x y).mpr (hK₀ x.1 hx.2 y.1 hy.2 ?_)
          intro hxy
          exact hne (h_inj hx.1 hy.1 hxy)
        rw [← hK_card]
        exact card_le_cliqueNum (Finset.filter_subset _ _) hK_clique
      obtain ⟨c, hc⟩ := hG S₀
      refine hasColoring_mono h_le ⟨fun x => c ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩, ?_⟩
      intro x y hxy
      exact hc ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩ ⟨y.1.1, Finset.mem_image_of_mem _ y.2⟩
        ((h_adj x.1 y.1).mp hxy)
    · -- Inductive step: some `v₀` has `2 ≤ w v₀`
      push Not at h_le1
      obtain ⟨v₀, hv₀⟩ := h_le1
      let w' : V → ℕ := Function.update w v₀ (w v₀ - 1)
      have hw'_lt : (∑ v : V, (w' v - 1)) < n := by
        rw [← hn]
        refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
        · by_cases hv : v = v₀
          · subst hv; simp [w']
          · simp [w', hv]
        · simp [w']; omega
      have hG' : IsPerfect (weightedReplication G w') := ih _ hw'_lt w' rfl
      let u₀ : Σ v : V, Fin (w' v) := ⟨v₀, ⟨0, by simp [w']; omega⟩⟩
      have h_rep : IsPerfect (replicateVertex (weightedReplication G w') u₀) :=
        isPerfect_replicateVertex hG' u₀
      let e : (Σ v : V, Fin (w v)) ≃ Option (Σ v : V, Fin (w' v)) :=
        { toFun := fun ⟨v, i⟩ =>
            if hv : v = v₀ then
              if hi : i.1 + 1 = w v₀ then none
              else some ⟨v₀, ⟨i.1, by
                have hi_lt : i.1 < w v₀ := hv ▸ i.isLt
                simp only [w', Function.update_self]
                omega⟩⟩
            else some ⟨v, ⟨i.1, by simp only [w', Function.update_of_ne hv]; exact i.isLt⟩⟩
          invFun := fun
            | none => ⟨v₀, ⟨w v₀ - 1, by omega⟩⟩
            | some ⟨v, i⟩ =>
              if hv : v = v₀ then ⟨v₀, ⟨i.1, by
                have hi_lt : i.1 < w' v₀ := hv ▸ i.isLt
                simp only [w', Function.update_self] at hi_lt
                omega⟩⟩
              else ⟨v, ⟨i.1, by
                have hi_lt := i.isLt
                simp only [w', Function.update_of_ne hv] at hi_lt
                exact hi_lt⟩⟩
          left_inv := fun ⟨v, i⟩ => by
            dsimp only
            by_cases hv : v = v₀
            · subst hv
              by_cases hi : i.1 + 1 = w v
              · simp only [↓reduceDIte, hi]
                have hi_eq : w v - 1 = i.1 := by omega
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_eq))
              · simp [hi]
            · simp [hv]
          right_inv := fun
            | none => by simp [Nat.sub_add_cancel (by omega : 1 ≤ w v₀)]
            | some ⟨v, i⟩ => by
              by_cases hv : v = v₀
              · subst hv
                have hi : i.1 < w v - 1 := by have := i.isLt; simp [w'] at this; exact this
                have h_eq : (if hv : v = v then (⟨v, ⟨i.1, by omega⟩⟩ : Σ u : V, Fin (w u))
                    else ⟨v, ⟨i.1, by
                      have hi_lt := i.isLt
                      simp only [w', Function.update_of_ne hv] at hi_lt; exact hi_lt⟩⟩) =
                    ⟨v, ⟨i.1, by omega⟩⟩ := dite_eq_left rfl
                dsimp only
                rw [h_eq]
                simp only [↓reduceDIte]
                rw [dite_eq_right (fun h => absurd h (by omega))]
              · have h_eq : (if hv' : v = v₀ then (⟨v₀, ⟨i.1, by
                    have hi_lt : i.1 < w' v₀ := hv' ▸ i.isLt
                    simp only [w', Function.update_self] at hi_lt; omega⟩⟩ : Σ u : V, Fin (w u))
                    else ⟨v, ⟨i.1, by
                      have hi_lt := i.isLt
                      simp only [w', Function.update_of_ne hv'] at hi_lt; exact hi_lt⟩⟩) =
                    ⟨v, ⟨i.1, by
                      have hi_lt := i.isLt
                      simp only [w', Function.update_of_ne hv] at hi_lt; exact hi_lt⟩⟩ :=
                  dite_eq_right (fun h => absurd h hv)
                dsimp only
                rw [h_eq]
                dsimp only
                rw [dite_eq_right (fun h => absurd h hv)] }
      refine isPerfect_of_equiv e ?_ h_rep
      intro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩
      dsimp only [e, Equiv.coe_fn_mk]
      by_cases hv₁ : v₁ = v₀ <;> by_cases hv₂ : v₂ = v₀
      · simp only [hv₁, hv₂, ↓reduceDIte]
        have h_w₁ : w v₁ = w v₀ := congrArg w hv₁
        have h_w₂ : w v₂ = w v₀ := congrArg w hv₂
        split_ifs with hi₁ hi₂ <;> simp only [replicateVertex, weightedReplication, u₀]
        · simp only [hv₁, hv₂, G.loopless.irrefl, or_false, eq_self, true_and, iff_false, not_not]
          omega
        · have hi₂_lt : i₂.1 < w v₀ := by simpa [hv₂] using i₂.isLt
          have hne : i₁.1 ≠ i₂.1 := by omega
          simp [hv₁, hv₂, hne]
          omega
        · have hi₁_lt : i₁.1 < w v₀ := by simpa [hv₁] using i₁.isLt
          have hne : i₁.1 ≠ i₂.1 := by omega
          simp [hv₁, hv₂, hne]
          omega
        · simp [hv₁, hv₂]
      · simp only [hv₁, ↓reduceDIte, dite_eq_right (fun h => absurd h hv₂)]
        split_ifs with hi₁ <;> simp [replicateVertex, weightedReplication, u₀, hv₁, hv₂, Ne.symm hv₂]
      · simp only [hv₂, ↓reduceDIte, dite_eq_right (fun h => absurd h hv₁)]
        split_ifs with hi₂ <;> simp [replicateVertex, weightedReplication, u₀, hv₁, hv₂]
      · simp only [dite_eq_right (fun h => absurd h hv₁), dite_eq_right (fun h => absurd h hv₂)]
        rfl

end Replication

section WeakPerfectGraphTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- **Lovász's key lemma**: if `G` is perfect, then `Gᶜ` is `indepNum G S`-colorable on every `S`. -/
theorem hasColoring_compl_of_isPerfect {G : SimpleGraph V} (hG : IsPerfect G) :
    ∀ S : Finset V, HasColoring Gᶜ S (indepNum G S) := by
  suffices h : ∀ n : ℕ, ∀ S : Finset V, S.card = n → HasColoring Gᶜ S (indepNum G S) from
    fun S => h S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hn
    by_cases hS : S = ∅
    · subst hS
      refine ⟨fun x => absurd x.2 (Finset.notMem_empty _), fun x => absurd x.2 (Finset.notMem_empty _)⟩
    · have hS_ne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
      let α := indepNum G S
      have hα_pos : 0 < α := indepNum_pos_of_nonempty hS_ne
      by_contra h_no_col
      have h_every_clique : ∀ K ⊆ S, K.Nonempty → IsClique G K →
          ∃ I ⊆ S \ K, IsIndep G I ∧ I.card = α := by
        intro K hKS hKne hK
        have h_card_lt : (S \ K).card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hKS hKne)
        have h_ih := ih (S \ K).card h_card_lt (S \ K) rfl
        have h_alpha_ge : α ≤ indepNum G (S \ K) := by
          by_contra h_lt
          have h_le : indepNum G (S \ K) ≤ α - 1 := by omega
          obtain ⟨c, hc⟩ := hasColoring_mono h_le h_ih
          have hα_eq : (α - 1) + 1 = α := by omega
          apply h_no_col
          refine hasColoring_mono hα_eq.le ⟨fun x =>
            if hxK : x.1 ∈ K then Fin.last (α - 1)
            else (c ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxK⟩⟩).castSucc, ?_⟩
          intro x y hxy
          dsimp only
          by_cases hxK : x.1 ∈ K <;> by_cases hyK : y.1 ∈ K <;> simp only [hxK, hyK, ↓reduceDIte]
          · exact absurd (hK x.1 hxK y.1 hyK (Gᶜ.ne_of_adj hxy)) hxy.2
          · exact (Fin.castSucc_lt_last _).ne'
          · exact (Fin.castSucc_lt_last _).ne
          · intro heq
            exact hc ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxK⟩⟩
              ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hyK⟩⟩ hxy (Fin.castSucc_injective _ heq)
        obtain ⟨I, hIsub, hI, hIcard⟩ := exists_indep_of_indepNum (G := G) (S \ K)
        have hI_le : I.card ≤ α := card_le_indepNum (hIsub.trans Finset.sdiff_subset) hI
        exact ⟨I, hIsub, hI, by omega⟩
      -- Build the family `ℐ` of all independent sets of size `α` in `S`
      let ℐ : Finset (Finset V) := S.powerset.filter (fun I => IsIndep G I ∧ I.card = α)
      have hℐ_ne : ℐ.Nonempty := by
        obtain ⟨I₀, hI₀S, hI₀, hI₀card⟩ := exists_indep_of_indepNum (G := G) S
        exact ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI₀S, hI₀, hI₀card⟩⟩
      let w : S → ℕ := fun v => (ℐ.filter (fun I => v.1 ∈ I)).card
      let H := weightedReplication (induceGraph G S) w
      have hH_perf : IsPerfect H := isPerfect_weightedReplication (isPerfect_induce hG S) w
      have h_prod := card_le_indepNum_mul_cliqueNum_of_isPerfect hH_perf Finset.univ
      -- 1. Compute `|V(H)| = ℐ.card * α`
      have h_card_H : (Finset.univ : Finset (Σ v : S, Fin (w v))).card = ℐ.card * α := by
        rw [Finset.card_univ, Fintype.card_sigma]
        simp only [Fintype.card_fin]
        calc ∑ v : S, w v
            = ∑ v : S, ∑ I ∈ ℐ, (if v.1 ∈ I then 1 else 0) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                dsimp only [w]
                rw [Finset.card_filter]
          _ = ∑ I ∈ ℐ, ∑ v : S, (if v.1 ∈ I then 1 else 0) := Finset.sum_comm
          _ = ∑ I ∈ ℐ, I.card := by
                refine Finset.sum_congr rfl fun I hI => ?_
                have hIS : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
                rw [← Finset.card_filter]
                have h_img : ((Finset.univ : Finset S).filter (fun v => v.1 ∈ I)).image Subtype.val = I := by
                  ext x
                  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨_, hx, rfl⟩; exact hx
                  · intro hx; exact ⟨⟨x, hIS hx⟩, hx, rfl⟩
                conv_rhs => rw [← h_img]
                rw [Finset.card_image_of_injective _ Subtype.val_injective]
          _ = ∑ _I ∈ ℐ, α := by
                refine Finset.sum_congr rfl fun I hI => (Finset.mem_filter.mp hI).2.2
          _ = ℐ.card * α := by simp
      -- 2. Bound `indepNum H Finset.univ ≤ α`
      have h_alpha_H : indepNum H Finset.univ ≤ α := by
        obtain ⟨J, _, hJ, hJcard⟩ := exists_indep_of_indepNum (G := H) Finset.univ
        rw [← hJcard]
        have hJ_inj : Set.InjOn Sigma.fst (J : Set (Σ v : S, Fin (w v))) := by
          rintro ⟨vx, ix⟩ hx ⟨vy, iy⟩ hy hxy
          dsimp only at hxy
          subst hxy
          by_contra hne
          have hne2 : ix.1 ≠ iy.1 := fun h => hne (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
          exact hJ ⟨vx, ix⟩ hx ⟨vx, iy⟩ hy hne (Or.inl ⟨rfl, hne2⟩)
        let J₀ : Finset V := (J.image Sigma.fst).image Subtype.val
        have hJ₀_card : J₀.card = J.card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective,
            Finset.card_image_of_injOn hJ_inj]
        have hJ₀_sub : J₀ ⊆ S := by
          intro v hv
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
          exact u.2
        have hJ₀_indep : IsIndep G J₀ := by
          intro u hu v hv hne hadj
          obtain ⟨su, hsu, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨sv, hsv, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨xu, hxu, hxu1⟩ := Finset.mem_image.mp hsu
          obtain ⟨xv, hxv, hxv1⟩ := Finset.mem_image.mp hsv
          have hne_x : xu ≠ xv := fun h => hne (by rw [← hxu1, ← hxv1, h])
          exact hJ xu hxu xv hxv hne_x (Or.inr (by rw [hxu1, hxv1]; exact hadj))
        rw [← hJ₀_card]
        exact card_le_indepNum hJ₀_sub hJ₀_indep
      -- 3. Bound `cliqueNum H Finset.univ ≤ ℐ.card - 1`
      have h_omega_H : cliqueNum H Finset.univ ≤ ℐ.card - 1 := by
        obtain ⟨K', _, hK', hK'card⟩ := exists_clique_of_cliqueNum (G := H) Finset.univ
        rw [← hK'card]
        let K : Finset V := (K'.image Sigma.fst).image Subtype.val
        have hKS : K ⊆ S := by
          intro v hv
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
          exact u.2
        have hK_clique : IsClique G K := by
          intro u hu v hv hne
          obtain ⟨su, hsu, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨sv, hsv, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨xu, hxu, hxu1⟩ := Finset.mem_image.mp hsu
          obtain ⟨xv, hxv, hxv1⟩ := Finset.mem_image.mp hsv
          have hne_x : xu ≠ xv := fun h => hne (by rw [← hxu1, ← hxv1, h])
          rcases hK' xu hxu xv hxv hne_x with ⟨h1, _⟩ | hadj
          · exact absurd (by rw [← hxu1, ← hxv1, h1]) hne
          · rw [hxu1, hxv1] at hadj; exact hadj
        have hK'_le_sum : K'.card ≤ ∑ v ∈ (K'.image Sigma.fst), w v := by
          have h_part := Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (s := K')
            (t := K'.image Sigma.fst) (fun x hx => Finset.mem_image_of_mem _ hx)
          rw [h_part]
          refine Finset.sum_le_sum fun v _ => ?_
          calc (K'.filter (fun x => x.1 = v)).card
              ≤ ((Finset.univ : Finset (Fin (w v))).image
                  (fun i => (⟨v, i⟩ : Σ u : S, Fin (w u)))).card := by
                refine Finset.card_le_card fun ⟨u, i⟩ hx => ?_
                rw [Finset.mem_filter] at hx
                obtain ⟨_, rfl⟩ := hx
                exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
            _ ≤ (Finset.univ : Finset (Fin (w v))).card := Finset.card_image_le
            _ = w v := Finset.card_fin _
        have h_sum_K : ∑ v ∈ (K'.image Sigma.fst), w v = ∑ I ∈ ℐ, (K ∩ I).card := by
          calc ∑ v ∈ (K'.image Sigma.fst), w v
              = ∑ v ∈ (K'.image Sigma.fst), ∑ I ∈ ℐ, (if v.1 ∈ I then 1 else 0) := by
                  refine Finset.sum_congr rfl fun v _ => ?_
                  dsimp only [w]
                  rw [Finset.card_filter]
            _ = ∑ I ∈ ℐ, ∑ v ∈ (K'.image Sigma.fst), (if v.1 ∈ I then 1 else 0) := Finset.sum_comm
            _ = ∑ I ∈ ℐ, (K ∩ I).card := by
                  refine Finset.sum_congr rfl fun I _ => ?_
                  rw [← Finset.card_filter]
                  have h_img : ((K'.image Sigma.fst).filter (fun v => v.1 ∈ I)).image Subtype.val = K ∩ I := by
                    ext x
                    simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
                    constructor
                    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
                      exact ⟨⟨v, hv1, rfl⟩, hv2⟩
                    · rintro ⟨⟨v, hv1, rfl⟩, hxI⟩
                      exact ⟨v, ⟨hv1, hxI⟩, rfl⟩
                  rw [← h_img, Finset.card_image_of_injective _ Subtype.val_injective]
        by_cases hKne : K.Nonempty
        · obtain ⟨I_K, hI_K_sub, hI_K_indep, hI_K_card⟩ := h_every_clique K hKS hKne hK_clique
          have hI_K_mem : I_K ∈ ℐ := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (hI_K_sub.trans Finset.sdiff_subset), hI_K_indep, hI_K_card⟩
          have h_inter_empty : K ∩ I_K = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            obtain ⟨hxK, hxI⟩ := Finset.mem_inter.mp hx
            exact (Finset.mem_sdiff.mp (hI_K_sub hxI)).2 hxK
          have h_le_one : ∀ I ∈ ℐ, (K ∩ I).card ≤ 1 := by
            intro I hI
            have hI_indep : IsIndep G I := (Finset.mem_filter.mp hI).2.1
            refine Finset.card_le_one.mpr fun x hx y hy => ?_
            by_contra hne
            obtain ⟨hxK, hxI⟩ := Finset.mem_inter.mp hx
            obtain ⟨hyK, hyI⟩ := Finset.mem_inter.mp hy
            exact hI_indep x hxI y hyI hne (hK_clique x hxK y hyK hne)
          calc K'.card ≤ ∑ v ∈ (K'.image Sigma.fst), w v := hK'_le_sum
            _ = ∑ I ∈ ℐ, (K ∩ I).card := h_sum_K
            _ = (K ∩ I_K).card + ∑ I ∈ ℐ.erase I_K, (K ∩ I).card :=
                (Finset.add_sum_erase ℐ (fun I => (K ∩ I).card) hI_K_mem).symm
            _ = ∑ I ∈ ℐ.erase I_K, (K ∩ I).card := by simp [h_inter_empty]
            _ ≤ ∑ _I ∈ ℐ.erase I_K, 1 :=
                Finset.sum_le_sum fun I hI => h_le_one I (Finset.mem_of_mem_erase hI)
            _ = ℐ.card - 1 := by simp [Finset.card_erase_of_mem hI_K_mem]
        · rw [Finset.not_nonempty_iff_eq_empty] at hKne
          have hK'_empty : K' = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have hxK : x.1.1 ∈ K := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
            rw [hKne] at hxK
            exact Finset.notMem_empty _ hxK
          simp [hK'_empty]
      rw [h_card_H] at h_prod
      have h_le_prod : ℐ.card * α ≤ α * (ℐ.card - 1) :=
        le_trans h_prod (Nat.mul_le_mul h_alpha_H h_omega_H)
      have hℐ_pos : 1 ≤ ℐ.card := Finset.card_pos.mpr hℐ_ne
      have h_sub_mul : α * (ℐ.card - 1) = α * ℐ.card - α := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have h_le_mul : α ≤ α * ℐ.card := Nat.le_mul_of_pos_right α hℐ_pos
      have h_comm : ℐ.card * α = α * ℐ.card := Nat.mul_comm _ _
      omega

omit [Fintype V] in
/-- **Lovász's Weak Perfect Graph Theorem** (1972):
A finite simple graph `G` is perfect if and only if its complement `Gᶜ` is perfect. -/
theorem weak_perfect_graph_theorem {G : SimpleGraph V} :
    IsPerfect G ↔ IsPerfect Gᶜ := by
  constructor
  · intro hG S
    exact hasColoring_compl_of_isPerfect hG S
  · intro hGc S
    simpa [indepNum, compl_compl] using hasColoring_compl_of_isPerfect hGc S

end WeakPerfectGraphTheorem

end PerfectGraph
