/-
The Art Gallery Theorem (Chvátal 1975; Fisk 1978):
1. Fisk's 3-coloring theorem: every triangulated `n`-gon (`n ≥ 3`) admits a proper 3-coloring
   whose color classes each hit every triangle.
2. Chvátal's upper bound: every triangulated `n`-gon (`n ≥ 3`) can be guarded by at most
   `⌊n / 3⌋` vertex guards (hitting every triangle, and hence seeing every point of the
   polygon via straight-line segments).
3. Sharpness (Chvátal's comb): for every `k ≥ 1`, there exists a triangulation of a `3 * k`-gon
   requiring at least `k = (3 * k) / 3` vertex guards.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

public section

namespace ArtGallery

/-- A triangulation `T : Finset (Finset (Fin n))` of an `n`-gon (`n ≥ 3`), defined inductively
by ear-gluing: starting from the single triangle `{0, 1, 2}` on `Fin 3`, each step lifts all
existing triangles into `Fin (n + 1)` via `Fin.castSucc` and glues a new ear triangle
`{u.castSucc, v.castSucc, Fin.last n}` onto an existing edge `{u, v} ⊆ t₀ ∈ T`. -/
inductive IsTriangulation : ∀ {n : ℕ}, Finset (Finset (Fin n)) → Prop
  | base : IsTriangulation (n := 3) {Finset.univ}
  | addEar {n : ℕ} {T : Finset (Finset (Fin n))} (hT : IsTriangulation T)
      {t₀ : Finset (Fin n)} (ht₀ : t₀ ∈ T) {u v : Fin n} (hu : u ∈ t₀) (hv : v ∈ t₀)
      (huv : u ≠ v) :
      IsTriangulation (insert {u.castSucc, v.castSucc, Fin.last n}
        (T.image (fun t => t.image Fin.castSucc)))

/-- A coloring `c : Fin n → Fin 3` is a **proper 3-coloring** of a triangulation `T` if distinct
vertices in the same triangle receive distinct colors. -/
def IsProperThreeColoring {n : ℕ} (T : Finset (Finset (Fin n))) (c : Fin n → Fin 3) : Prop :=
  ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → c x ≠ c y

/-- A guard set `G : Finset (Fin n)` **guards** a triangulation `T` if every triangle `t ∈ T`
contains at least one guard in `G`. -/
def Guards {n : ℕ} (T : Finset (Finset (Fin n))) (G : Finset (Fin n)) : Prop :=
  ∀ t ∈ T, ∃ g ∈ G, g ∈ t

end ArtGallery

end

namespace ArtGallery

open Finset

private lemma third_color_exists (a b : Fin 3) (hab : a ≠ b) :
    ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

private lemma fin3_surjective_on_card_three {α : Type*} [DecidableEq α]
    {t : Finset α} (ht : t.card = 3) {c : α → Fin 3}
    (hinj : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → c x ≠ c y) :
    ∀ k : Fin 3, ∃ x ∈ t, c x = k := by
  have hcard : (t.image c).card = 3 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy => by
      by_contra hne; exact hinj x hx y hy hne hxy), ht]
  have heq : t.image c = Finset.univ :=
    Finset.eq_univ_of_card (t.image c) (by simpa using hcard)
  intro k
  have hk : k ∈ t.image c := heq ▸ Finset.mem_univ k
  exact Finset.mem_image.mp hk

private lemma exists_comb_aux :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (T : Finset (Finset (Fin (3 * k)))) (D : Fin k → Finset (Fin (3 * k))),
        IsTriangulation T ∧
        (∀ i : Fin k, D i ∈ T) ∧
        (∀ i j : Fin k, i ≠ j → Disjoint (D i) (D j))
  | 0, hk => by omega
  | 1, _ =>
    ⟨{Finset.univ}, fun _ => Finset.univ, IsTriangulation.base,
      fun _ => Finset.mem_singleton_self _, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  | k + 2, _ => by
    let m := 3 * (k + 1)
    obtain ⟨T, D, hT, hD_mem, hD_disj⟩ := exists_comb_aux (k + 1) (by omega)
    -- Pick an edge {u, v} of D 0 ∈ T
    have ht₀ : D 0 ∈ T := hD_mem 0
    have hcard₀ : (D 0).card = 3 := by
      -- Prove inline that every triangle in IsTriangulation has card 3
      have h3 : ∀ {n : ℕ} {T' : Finset (Finset (Fin n))}, IsTriangulation T' →
          ∀ t ∈ T', t.card = 3 := by
        intro n T' hT'
        induction hT' with
        | base => intro t ht; simp at ht; subst ht; simp
        | @addEar n' T'' _ _ _ u v _ _ huv ih =>
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_image] at ht
          rcases ht with rfl | ⟨t', ht', rfl⟩
          · have h1 : u.castSucc ≠ v.castSucc := fun h => huv (Fin.castSucc_injective _ h)
            have h2 : u.castSucc ≠ Fin.last n' := Fin.castSucc_ne_last u
            have h3' : v.castSucc ≠ Fin.last n' := Fin.castSucc_ne_last v
            rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
                Finset.card_pair h3']
          · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
            exact ih t' ht'
      exact h3 hT (D 0) ht₀
    have hgt1 : 1 < (D 0).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
    -- Step 1: add ear {u.castSucc, v.castSucc, Fin.last m} to T -> T₁ on Fin (m + 1)
    let t₁ : Finset (Fin (m + 1)) := {u.castSucc, v.castSucc, Fin.last m}
    let T₁ : Finset (Finset (Fin (m + 1))) :=
      insert t₁ (T.image (fun t => t.image Fin.castSucc))
    have hT₁ : IsTriangulation T₁ := IsTriangulation.addEar hT ht₀ hu hv huv
    have ht₁_mem : t₁ ∈ T₁ := Finset.mem_insert_self _ _
    -- Step 2: add ear on edge {v.castSucc, Fin.last m} ⊆ t₁ -> T₂ on Fin (m + 2)
    let w₀ : Fin (m + 1) := Fin.last m
    have hv_t₁ : v.castSucc ∈ t₁ := by simp [t₁]
    have hw₀_t₁ : w₀ ∈ t₁ := by simp [t₁, w₀]
    have hvw₀ : v.castSucc ≠ w₀ := Fin.castSucc_ne_last v
    let t₂ : Finset (Fin (m + 2)) := {v.castSucc.castSucc, w₀.castSucc, Fin.last (m + 1)}
    let T₂ : Finset (Finset (Fin (m + 2))) :=
      insert t₂ (T₁.image (fun t => t.image Fin.castSucc))
    have hT₂ : IsTriangulation T₂ := IsTriangulation.addEar hT₁ ht₁_mem hv_t₁ hw₀_t₁ hvw₀
    have ht₂_mem : t₂ ∈ T₂ := Finset.mem_insert_self _ _
    -- Step 3: add ear on edge {w₀.castSucc, Fin.last (m + 1)} ⊆ t₂ -> T₃ on Fin (m + 3)
    let w₁ : Fin (m + 2) := Fin.last (m + 1)
    have hw₀_t₂ : w₀.castSucc ∈ t₂ := by simp [t₂]
    have hw₁_t₂ : w₁ ∈ t₂ := by simp [t₂, w₁]
    have hw₀₁ : w₀.castSucc ≠ w₁ := Fin.castSucc_ne_last w₀
    let tNew : Finset (Fin (m + 3)) := {w₀.castSucc.castSucc, w₁.castSucc, Fin.last (m + 2)}
    let T₃ : Finset (Finset (Fin (m + 3))) :=
      insert tNew (T₂.image (fun t => t.image Fin.castSucc))
    have hT₃ : IsTriangulation T₃ := IsTriangulation.addEar hT₂ ht₂_mem hw₀_t₂ hw₁_t₂ hw₀₁
    -- Lift old disjoint triangles via castSucc³ and append tNew!
    let lift3 : Fin m → Fin (m + 3) := fun x => x.castSucc.castSucc.castSucc
    have hlift3_inj : Function.Injective lift3 :=
      (Fin.castSucc_injective _).comp ((Fin.castSucc_injective _).comp (Fin.castSucc_injective _))
    let D' : Fin (k + 2) → Finset (Fin (m + 3)) :=
      Fin.lastCases tNew (fun i => (D i).image lift3)
    have hD'_mem : ∀ i : Fin (k + 2), D' i ∈ T₃ := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [D', Fin.lastCases_last]
        exact Finset.mem_insert_self _ _
      · intro j
        simp only [D', Fin.lastCases_castSucc]
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨((D j).image Fin.castSucc).image Fin.castSucc, ?_, ?_⟩
        · apply Finset.mem_insert_of_mem
          refine Finset.mem_image.mpr ⟨(D j).image Fin.castSucc, ?_, rfl⟩
          apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨D j, hD_mem j, rfl⟩
        · ext x; simp [lift3]; rfl
    have hD'_disj : ∀ i j : Fin (k + 2), i ≠ j → Disjoint (D' i) (D' j) := by
      have hdisj_new : ∀ j : Fin (k + 1), Disjoint ((D j).image lift3) tNew := by
        intro j
        rw [Finset.disjoint_left]
        intro x hx_old hx_new
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx_old
        simp only [tNew, Finset.mem_insert, Finset.mem_singleton] at hx_new
        have hy_lt : (lift3 y).1 < m := by simp [lift3]
        rcases hx_new with h | h | h
        · have := congrArg Fin.val h; simp [w₀] at this; omega
        · have := congrArg Fin.val h; simp [w₁] at this; omega
        · have := congrArg Fin.val h; simp at this; omega
      intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · intro hij; exact absurd rfl hij
        · intro j' _; simp only [D', Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (hdisj_new j').symm
      · intro i'
        refine Fin.lastCases ?_ ?_ j
        · intro _; simp only [D', Fin.lastCases_last, Fin.lastCases_castSucc]
          exact hdisj_new i'
        · intro j' hij
          simp only [D', Fin.lastCases_castSucc]
          have hij' : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx₁
          obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hx₂
          have := hlift3_inj hab
          subst this
          exact Finset.disjoint_left.mp (hD_disj i' j' hij') ha hb
    exact ⟨T₃, D', hT₃, hD'_mem, hD'_disj⟩

end ArtGallery

public section

namespace ArtGallery

/-- Every triangle in a polygon triangulation has cardinality `3`. -/
theorem card_eq_three_of_isTriangulation {n : ℕ} {T : Finset (Finset (Fin n))}
    (hT : IsTriangulation T) : ∀ t ∈ T, t.card = 3 := by
  induction hT with
  | base =>
    intro t ht
    simp only [Finset.mem_singleton] at ht
    subst ht
    simp
  | @addEar n T _ _ _ u v _ _ huv ih =>
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨t', ht', rfl⟩
    · have h1 : u.castSucc ≠ v.castSucc := fun h => huv (Fin.castSucc_injective _ h)
      have h2 : u.castSucc ≠ Fin.last n := Fin.castSucc_ne_last u
      have h3 : v.castSucc ≠ Fin.last n := Fin.castSucc_ne_last v
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
    · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
      exact ih t' ht'

/-- Every triangulation of an `n`-gon (`n ≥ 3`) has exactly `n - 2` triangles. -/
theorem card_triangles_of_isTriangulation {n : ℕ} {T : Finset (Finset (Fin n))}
    (hT : IsTriangulation T) : T.card = n - 2 := by
  induction hT with
  | base => simp
  | @addEar n T hT' _ _ u v _ _ _ ih =>
    have hn3 : 3 ≤ n := by
      clear ih
      induction hT' with
      | base => exact le_refl 3
      | addEar _ _ _ _ _ ih' => omega
    have hnot_mem : ({u.castSucc, v.castSucc, Fin.last n} : Finset (Fin (n + 1))) ∉
        T.image (fun t => t.image Fin.castSucc) := by
      intro hmem
      obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hmem
      have hlast : Fin.last n ∈ t'.image Fin.castSucc := by
        rw [ht']; simp
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hlast
      exact Fin.castSucc_ne_last x hx
    rw [Finset.card_insert_of_notMem hnot_mem,
        Finset.card_image_of_injective _ (fun t₁ t₂ h => by
          ext x
          have := Finset.ext_iff.mp h x.castSucc
          simpa [Finset.mem_image, (Fin.castSucc_injective n).eq_iff] using this),
        ih]
    omega

/-- **Fisk's 3-coloring theorem (1978)**: every triangulated `n`-gon (`n ≥ 3`) admits a proper
3-coloring `c : Fin n → Fin 3` such that every triangle receives all 3 colors. -/
theorem fisk_three_coloring {n : ℕ} {T : Finset (Finset (Fin n))}
    (hT : IsTriangulation T) :
    ∃ c : Fin n → Fin 3, IsProperThreeColoring T c ∧ ∀ t ∈ T, ∀ k : Fin 3, ∃ v ∈ t, c v = k := by
  have hex_proper : ∃ c : Fin n → Fin 3, IsProperThreeColoring T c := by
    induction hT with
    | base =>
      refine ⟨id, fun t ht x _ y _ hxy => hxy⟩
    | @addEar n T _ t₀ ht₀ u v hu hv huv ih =>
      obtain ⟨c, hc⟩ := ih
      have hcuv : c u ≠ c v := hc t₀ ht₀ u hu v hv huv
      obtain ⟨k₃, hk₃u, hk₃v⟩ := third_color_exists (c u) (c v) hcuv
      refine ⟨Fin.lastCases k₃ c, fun t ht x hx y hy hxy => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_image] at ht
      rcases ht with rfl | ⟨t', ht', rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · simpa using hcuv
        · simpa using hk₃u.symm
        · simpa using hcuv.symm
        · exact absurd rfl hxy
        · simpa using hk₃v.symm
        · simpa using hk₃u
        · simpa using hk₃v
        · exact absurd rfl hxy
      · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
        have hne' : x' ≠ y' := fun h => hxy (congrArg Fin.castSucc h)
        simpa using hc t' ht' x' hx' y' hy' hne'
  obtain ⟨c, hc⟩ := hex_proper
  refine ⟨c, hc, fun t ht =>
    fin3_surjective_on_card_three (card_eq_three_of_isTriangulation hT t ht) (hc t ht)⟩

/-- **Art Gallery Theorem (Chvátal 1975; Fisk 1978)**: for every triangulated `n`-gon (`n ≥ 3`),
there exists a set of at most `⌊n / 3⌋` vertex guards covering every triangle of the
triangulation. -/
theorem art_gallery_theorem {n : ℕ} {T : Finset (Finset (Fin n))}
    (hT : IsTriangulation T) :
    ∃ G : Finset (Fin n), G.card ≤ n / 3 ∧ Guards T G := by
  obtain ⟨c, _, hsurj⟩ := fisk_three_coloring hT
  let C : Fin 3 → Finset (Fin n) := fun k => Finset.univ.filter (fun v => c v = k)
  have hsum : (C 0).card + (C 1).card + (C 2).card = n := by
    have hdisj01 : Disjoint (C 0) (C 1) := by
      rw [Finset.disjoint_left]; intro v h0 h1
      simp only [C, Finset.mem_filter] at h0 h1
      rw [h0.2] at h1; exact absurd h1.2 (by decide)
    have hdisj012 : Disjoint (C 0 ∪ C 1) (C 2) := by
      rw [Finset.disjoint_left]; intro v h01 h2
      simp only [Finset.mem_union, C, Finset.mem_filter] at h01 h2
      rcases h01 with h | h <;> (rw [h.2] at h2; exact absurd h2.2 (by decide))
    have hunion : C 0 ∪ C 1 ∪ C 2 = Finset.univ := by
      ext v
      simp only [Finset.mem_union, C, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h012 : c v = 0 ∨ c v = 1 ∨ c v = 2 := by
        have hlt := (c v).2
        rcases (show (c v).1 = 0 ∨ (c v).1 = 1 ∨ (c v).1 = 2 by omega) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases h012 with h | h | h <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012,
        hunion, Finset.card_univ, Fintype.card_fin]
  have hex_small : ∃ k : Fin 3, (C k).card ≤ n / 3 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    omega
  obtain ⟨k, hk⟩ := hex_small
  refine ⟨C k, hk, fun t ht => ?_⟩
  obtain ⟨v, hv, hcv⟩ := hsurj t ht k
  exact ⟨v, by simp [C, hcv], hv⟩

/-- **Geometric visibility corollary**: if a polygon `P` in a real vector space `E` is covered
by the convex hulls of the triangles of a triangulation `T` (with each triangle contained in
`P`), then there is a set of at most `⌊n / 3⌋` vertex guards such that every point of `P` is
visible from some guard via a straight line segment inside `P`. -/
theorem art_gallery_visibility {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {T : Finset (Finset (Fin n))} (hT : IsTriangulation T)
    (pos : Fin n → E) (P : Set E)
    (hcover : P ⊆ ⋃ t ∈ T, convexHull ℝ (pos '' (t : Set (Fin n))))
    (hsub : ∀ t ∈ T, convexHull ℝ (pos '' (t : Set (Fin n))) ⊆ P) :
    ∃ G : Finset (Fin n), G.card ≤ n / 3 ∧
      ∀ x ∈ P, ∃ g ∈ G, segment ℝ (pos g) x ⊆ P := by
  obtain ⟨G, hG_card, hG_guard⟩ := art_gallery_theorem hT
  refine ⟨G, hG_card, fun x hx => ?_⟩
  have hx' := hcover hx
  simp only [Set.mem_iUnion, exists_prop] at hx'
  obtain ⟨t, ht, hxt⟩ := hx'
  obtain ⟨g, hgG, hgt⟩ := hG_guard t ht
  refine ⟨g, hgG, ?_⟩
  have hg_hull : pos g ∈ convexHull ℝ (pos '' (t : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨g, hgt, rfl⟩
  exact Set.Subset.trans ((convex_convexHull ℝ _).segment_subset hg_hull hxt) (hsub t ht)

/-- **Sharpness (Chvátal's comb polygon)**: for every `k ≥ 1`, there exists a triangulation `T`
of a `3 * k`-gon such that every guard set `G` guarding `T` has cardinality at least
`k = (3 * k) / 3`. -/
theorem art_gallery_sharpness (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : Finset (Finset (Fin (3 * k))),
      IsTriangulation T ∧ ∀ G : Finset (Fin (3 * k)), Guards T G → k ≤ G.card := by
  obtain ⟨T, D, hT, hD_mem, hD_disj⟩ := exists_comb_aux k hk
  refine ⟨T, hT, fun G hG => ?_⟩
  have hex : ∀ i : Fin k, ∃ g : G, g.1 ∈ D i := fun i => by
    obtain ⟨g, hgG, hgD⟩ := hG (D i) (hD_mem i)
    exact ⟨⟨g, hgG⟩, hgD⟩
  let φ : Fin k → G := fun i => (hex i).choose
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hi : (φ i).1 ∈ D i := (hex i).choose_spec
    have hj : (φ j).1 ∈ D j := (hex j).choose_spec
    rw [hij] at hi
    exact Finset.disjoint_left.mp (hD_disj i j hne) hi hj
  simpa using Fintype.card_le_of_injective φ hφ_inj

end ArtGallery

end
