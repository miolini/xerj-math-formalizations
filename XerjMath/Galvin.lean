/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Galvin's Theorem (List Edge-Coloring of Bipartite Graphs & Dinitz Conjecture)

This file formalizes **Galvin's theorem** (Fred Galvin, *The list chromatic index of a bipartite
multigraph*, J. Combin. Theory Ser. B 63(1):153–158, 1995; Xerj Math `Q5278348`), together with
the **Bondy–Boppana–Siegel kernel lemma** and the **Dinitz conjecture**.

## Main results

* `Galvin.IsKernel` / `Galvin.IsKernelPerfect`: kernel of an induced subdigraph and
  kernel-perfect digraphs.
* `Galvin.outDeg`: out-degree of a vertex in an induced subdigraph.
* `Galvin.kernel_list_coloring_on` / `Galvin.kernel_list_coloring`:
  **Bondy–Boppana–Siegel / Galvin's kernel lemma** — if a finite digraph `D` is kernel-perfect
  and every vertex `v` has a color list `L v` of size at least `outDeg D univ v + 1`, then `D`
  admits a proper list coloring from `L`.
* `Galvin.galvinDir`: Galvin's orientation of the line graph of a bipartite graph `E ⊆ X × Y`
  induced by a proper `k`-edge-coloring `col`.
* `Galvin.galvinDir_isKernelPerfect`: every induced subdigraph of `galvinDir` on `S ⊆ E` has a
  kernel (proved via the Gale–Shapley deferred acceptance algorithm).
* `Galvin.galvin_theorem` / `Galvin.galvin_theorem_fun`: **Galvin's theorem** — every finite
  bipartite graph `E ⊆ X × Y` with a proper `k`-edge-coloring is `k`-edge-choosable.
* `Galvin.dinitz_conjecture`: **The Dinitz conjecture** — for any `n : ℕ` and any assignment of
  lists of size `≥ n` to the cells of an `n × n` grid `Fin n × Fin n`, there exists a proper
  list coloring with no repeated color in any row or column.
-/

namespace Galvin

public section

/-! ### Part 1: Kernel-perfect digraphs and Galvin's kernel lemma -/

/-- The out-degree of vertex `v` inside a vertex subset `S` of a digraph `D`. -/
def outDeg {V : Type*} (D : V → V → Prop) [DecidableRel D] (S : Finset V) (v : V) : ℕ :=
  (S.filter (fun w => D v w)).card

/-- A subset `K ⊆ S` is a **kernel** of the induced subdigraph of `D` on `S` if `K` is
independent (`∀ u ∈ K, ∀ v ∈ K, ¬ D u v`) and absorbing (`∀ u ∈ S, u ∉ K → ∃ v ∈ K, D u v`). -/
def IsKernel {V : Type*} (D : V → V → Prop) (S K : Finset V) : Prop :=
  K ⊆ S ∧
  (∀ u ∈ K, ∀ v ∈ K, ¬ D u v) ∧
  (∀ u ∈ S, u ∉ K → ∃ v ∈ K, D u v)

/-- A digraph `D` is **kernel-perfect** if every finite subset `S` admits a kernel `K ⊆ S`. -/
def IsKernelPerfect {V : Type*} (D : V → V → Prop) : Prop :=
  ∀ S : Finset V, ∃ K : Finset V, IsKernel D S K

/-- Induced-subdigraph version of the **Bondy–Boppana–Siegel / Galvin kernel lemma**:
if every subset `T ⊆ S` admits a kernel in `D`, and `∀ v ∈ S, outDeg D S v + 1 ≤ (L v).card`,
then there exists a proper list coloring `f : {v // v ∈ S} → C` from `L`. -/
theorem kernel_list_coloring_on {V C : Type*} [DecidableEq V] [DecidableEq C]
    (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (hkp : ∀ T : Finset V, T ⊆ S → ∃ K : Finset V, IsKernel D T K)
    (L : V → Finset C)
    (hL : ∀ v ∈ S, outDeg D S v + 1 ≤ (L v).card) :
    ∃ f : {v // v ∈ S} → C,
      (∀ v : {v // v ∈ S}, f v ∈ L v.1) ∧
      (∀ u v : {v // v ∈ S}, D u.1 v.1 → f u ≠ f v) := by
  suffices h : ∀ n : ℕ, ∀ (S : Finset V),
      S.card = n →
      (∀ T : Finset V, T ⊆ S → ∃ K : Finset V, IsKernel D T K) →
      ∀ (L : V → Finset C),
      (∀ v ∈ S, outDeg D S v + 1 ≤ (L v).card) →
      ∃ f : {v // v ∈ S} → C,
        (∀ v : {v // v ∈ S}, f v ∈ L v.1) ∧
        (∀ u v : {v // v ∈ S}, D u.1 v.1 → f u ≠ f v) from
    h S.card S rfl hkp L hL
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hkp L hL
    by_cases hS : S = ∅
    · subst hS
      refine ⟨fun v => False.elim (Finset.notMem_empty v.1 v.2), ?_, ?_⟩
      · intro v; exact False.elim (Finset.notMem_empty v.1 v.2)
      · intro u; exact False.elim (Finset.notMem_empty u.1 u.2)
    · obtain ⟨v₀, hv₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
      have hLv₀ : (L v₀).Nonempty := by
        rw [← Finset.card_pos]
        have := hL v₀ hv₀
        omega
      obtain ⟨c, hc⟩ := hLv₀
      let T : Finset V := S.filter (fun v => c ∈ L v)
      have hv₀T : v₀ ∈ T := Finset.mem_filter.mpr ⟨hv₀, hc⟩
      have hTsub : T ⊆ S := Finset.filter_subset _ _
      obtain ⟨K, hKsub, hKind, hKabs⟩ := hkp T hTsub
      have hKne : K.Nonempty := by
        by_contra hKempty
        rw [Finset.not_nonempty_iff_eq_empty] at hKempty
        subst hKempty
        obtain ⟨w, hw, _⟩ := hKabs v₀ hv₀T (by simp)
        exact Finset.notMem_empty w hw
      have hKsubS : K ⊆ S := Finset.Subset.trans hKsub hTsub
      let S' : Finset V := S \ K
      let L' : V → Finset C := fun v => (L v).erase c
      have hS'_lt : S'.card < n := by
        rw [← hcard]
        have hsum : S'.card + K.card = S.card := Finset.card_sdiff_add_card_eq_card hKsubS
        have hKpos : 0 < K.card := Finset.card_pos.mpr hKne
        omega
      have hkp' : ∀ T' : Finset V, T' ⊆ S' → ∃ K' : Finset V, IsKernel D T' K' :=
        fun T' hT' => hkp T' (Finset.Subset.trans hT' Finset.sdiff_subset)
      have hL' : ∀ v ∈ S', outDeg D S' v + 1 ≤ (L' v).card := by
        intro v hv
        have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
        have hvK : v ∉ K := (Finset.mem_sdiff.mp hv).2
        have hvL := hL v hvS
        by_cases hcv : c ∈ L v
        · have hvT : v ∈ T := Finset.mem_filter.mpr ⟨hvS, hcv⟩
          obtain ⟨w, hwK, hDvw⟩ := hKabs v hvT hvK
          have hsub : S'.filter (fun u => D v u) ⊂ S.filter (fun u => D v u) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨w, Finset.mem_filter.mpr ⟨hKsubS hwK, hDvw⟩, ?_⟩
              simp [S', hwK]
            · exact Finset.filter_subset_filter _ Finset.sdiff_subset
          have hout_lt : outDeg D S' v < outDeg D S v := Finset.card_lt_card hsub
          have hcard_erase : (L' v).card = (L v).card - 1 := Finset.card_erase_of_mem hcv
          omega
        · have hout_le : outDeg D S' v ≤ outDeg D S v :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have hcard_erase : (L' v).card = (L v).card := by
            dsimp only [L']; rw [Finset.erase_eq_of_notMem hcv]
          omega
      obtain ⟨f', hf'L, hf'prop⟩ := ih S'.card hS'_lt S' rfl hkp' L' hL'
      let f : {v // v ∈ S} → C := fun v =>
        if hvK : v.1 ∈ K then c else f' ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvK⟩⟩
      refine ⟨f, ?_, ?_⟩
      · intro v
        dsimp only [f]
        split_ifs with hvK
        · exact (Finset.mem_filter.mp (hKsub hvK)).2
        · exact Finset.mem_of_mem_erase (hf'L ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvK⟩⟩)
      · intro u v hDuv
        dsimp only [f]
        split_ifs with huK hvK hvK
        · exact absurd hDuv (hKind u.1 huK v.1 hvK)
        · exact (Finset.ne_of_mem_erase (hf'L ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvK⟩⟩)).symm
        · exact Finset.ne_of_mem_erase (hf'L ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, huK⟩⟩)
        · exact hf'prop ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, huK⟩⟩
            ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvK⟩⟩ hDuv

/-- **Bondy–Boppana–Siegel / Galvin's kernel lemma**:
If a finite digraph `D` on `V` is kernel-perfect and every vertex `v : V` has a color list `L v`
with `outDeg D Finset.univ v + 1 ≤ (L v).card`, then `D` admits a proper list coloring `f : V → C`. -/
theorem kernel_list_coloring {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (D : V → V → Prop) [DecidableRel D]
    (hkp : IsKernelPerfect D)
    (L : V → Finset C)
    (hL : ∀ v : V, outDeg D Finset.univ v + 1 ≤ (L v).card) :
    ∃ f : V → C, (∀ v : V, f v ∈ L v) ∧ (∀ u v : V, D u v → f u ≠ f v) := by
  obtain ⟨f, hfL, hfprop⟩ := kernel_list_coloring_on D Finset.univ (fun T _ => hkp T) L
    (fun v _ => hL v)
  exact ⟨fun v => f ⟨v, Finset.mem_univ v⟩, fun v => hfL ⟨v, Finset.mem_univ v⟩,
    fun u v hD => hfprop ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ hD⟩

/-! ### Part 2: Galvin's orientation and Gale–Shapley kernel-perfectness -/

/-- A proper `k`-edge-coloring of a bipartite graph with edge set `E : Finset (X × Y)`:
every edge `e ∈ E` receives a color `< k`, and distinct edges sharing a left or right endpoint
receive distinct colors. -/
def IsProperEdgeColoring {X Y : Type*} (E : Finset (X × Y)) (k : ℕ) (col : X × Y → ℕ) : Prop :=
  (∀ e ∈ E, col e < k) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → col e₁ ≠ col e₂)

/-- Galvin's orientation of the line graph of a bipartite graph under edge-coloring `col`:
- On edges sharing a left endpoint (`e₁.1 = e₂.1`), orient from smaller color to larger color.
- On edges sharing a right endpoint (`e₁.2 = e₂.2`), orient from larger color to smaller color. -/
def galvinDir {X Y : Type*} (col : X × Y → ℕ) (e₁ e₂ : X × Y) : Prop :=
  (e₁.1 = e₂.1 ∧ col e₁ < col e₂) ∨ (e₁.2 = e₂.2 ∧ col e₂ < col e₁)

instance {X Y : Type*} [DecidableEq X] [DecidableEq Y] (col : X × Y → ℕ) :
    DecidableRel (galvinDir col) :=
  fun e₁ e₂ =>
    inferInstanceAs (Decidable ((e₁.1 = e₂.1 ∧ col e₁ < col e₂) ∨ (e₁.2 = e₂.2 ∧ col e₂ < col e₁)))

/-- **Out-degree bound for Galvin's orientation**:
For any edge `e ∈ E` of a properly `k`-edge-colored bipartite graph, `outDeg (galvinDir col) E e + 1 ≤ k`. -/
theorem galvinDir_outDeg_lt {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {E : Finset (X × Y)} {k : ℕ} {col : X × Y → ℕ}
    (hcol : IsProperEdgeColoring E k col) {e : X × Y} (he : e ∈ E) :
    outDeg (galvinDir col) E e + 1 ≤ k := by
  let A := E.filter (fun e' => e.1 = e'.1 ∧ col e < col e')
  let B := E.filter (fun e' => e.2 = e'.2 ∧ col e' < col e)
  have hsub : E.filter (fun e' => galvinDir col e e') ⊆ A ∪ B := by
    intro e' he'
    rw [Finset.mem_filter] at he'
    rw [Finset.mem_union]
    rcases he'.2 with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨he'.1, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨he'.1, h2⟩)
  have hcardA : A.card ≤ k - 1 - col e := by
    have hinj : Set.InjOn col (A : Set (X × Y)) := by
      intro e₁ h1 e₂ h2 hceq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      by_contra hne
      exact hcol.2 e₁ h1.1 e₂ h2.1 hne (Or.inl (h1.2.1.symm.trans h2.2.1)) hceq
    have himg : A.image col ⊆ Finset.Ioo (col e) k := by
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨e', he', rfl⟩ := hc
      rw [Finset.mem_filter] at he'
      exact Finset.mem_Ioo.mpr ⟨he'.2.2, hcol.1 e' he'.1⟩
    calc A.card = (A.image col).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ioo (col e) k).card := Finset.card_le_card himg
      _ = k - 1 - col e := by rw [Nat.card_Ioo]; omega
  have hcardB : B.card ≤ col e := by
    have hinj : Set.InjOn col (B : Set (X × Y)) := by
      intro e₁ h1 e₂ h2 hceq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      by_contra hne
      exact hcol.2 e₁ h1.1 e₂ h2.1 hne (Or.inr (h1.2.1.symm.trans h2.2.1)) hceq
    have himg : B.image col ⊆ Finset.range (col e) := by
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨e', he', rfl⟩ := hc
      rw [Finset.mem_filter] at he'
      exact Finset.mem_range.mpr he'.2.2
    calc B.card = (B.image col).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (col e)).card := Finset.card_le_card himg
      _ = col e := Finset.card_range _
  have hlt_k : col e < k := hcol.1 e he
  have hle : outDeg (galvinDir col) E e ≤ A.card + B.card := by
    unfold outDeg
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
  omega

/-- **Gale–Shapley deferred acceptance kernel theorem**:
For any subset `S ⊆ E` of a properly edge-colored bipartite graph, `galvinDir col` admits a
kernel `K ⊆ S` (i.e., a stable matching where left vertices prefer larger colors and right
vertices prefer smaller colors). -/
theorem galvinDir_isKernelPerfect {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {E : Finset (X × Y)} {k : ℕ} {col : X × Y → ℕ}
    (hcol : IsProperEdgeColoring E k col)
    (S : Finset (X × Y)) (hSE : S ⊆ E) :
    ∃ K : Finset (X × Y), IsKernel (galvinDir col) S K := by
  -- For any remaining edge set R ⊆ S, define the proposal set P(R):
  -- each edge e ∈ R that maximizes `col` among all edges in R sharing e.1
  let proposals (R : Finset (X × Y)) : Finset (X × Y) :=
    R.filter (fun e => ∀ e' ∈ R, e'.1 = e.1 → col e' ≤ col e)
  -- Strong induction on `n = R.card` maintaining the Gale–Shapley invariant:
  -- every rejected edge `e ∈ S \ R` is beaten at its right endpoint `e.2` by some proposal in `P(R)`.
  suffices hgs : ∀ n : ℕ, ∀ R : Finset (X × Y),
      R.card = n → R ⊆ S →
      (∀ e ∈ S, e ∉ R → ∃ e' ∈ proposals R, e'.2 = e.2 ∧ col e' < col e) →
      ∃ K : Finset (X × Y), IsKernel (galvinDir col) S K from
    hgs S.card S rfl (Finset.Subset.refl S) (fun _ hS hnot => absurd hS hnot)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hcard hRS hinv
    let P := proposals R
    have hPR : P ⊆ R := Finset.filter_subset _ _
    have hPS : P ⊆ S := Finset.Subset.trans hPR hRS
    -- Check if two distinct proposals in P share the same right endpoint
    by_cases hconflict : ∃ e₁ ∈ P, ∃ e₂ ∈ P, e₁ ≠ e₂ ∧ e₁.2 = e₂.2
    · obtain ⟨e₁, he₁P, e₂, he₂P, hne, hy⟩ := hconflict
      -- Pick the one with larger color to reject (WLOG col e₁ < col e₂)
      have hcol_ne : col e₁ ≠ col e₂ :=
        hcol.2 e₁ (hSE (hPS he₁P)) e₂ (hSE (hPS he₂P)) hne (Or.inr hy)
      have hpair : ∃ w ∈ P, ∃ l ∈ P, w ≠ l ∧ w.2 = l.2 ∧ col w < col l := by
        rcases lt_or_gt_of_ne hcol_ne with hlt | hgt
        · exact ⟨e₁, he₁P, e₂, he₂P, hne, hy, hlt⟩
        · exact ⟨e₂, he₂P, e₁, he₁P, hne.symm, hy.symm, hgt⟩
      obtain ⟨w, hwP, l, hlP, hwl_ne, hwl_y, hwl_col⟩ := hpair
      let R' := R.erase l
      have hlR : l ∈ R := hPR hlP
      have hR'_lt : R'.card < n := by
        rw [← hcard, Finset.card_erase_of_mem hlR]
        have hpos : 0 < R.card := Finset.card_pos.mpr ⟨l, hlR⟩
        omega
      have hR'S : R' ⊆ S := Finset.Subset.trans (Finset.erase_subset l R) hRS
      -- Any proposal in P other than l remains a proposal in proposals R'
      have hstay : ∀ u ∈ P, u ≠ l → u ∈ proposals R' := by
        intro u huP hul
        rw [Finset.mem_filter] at huP ⊢
        refine ⟨Finset.mem_erase.mpr ⟨hul, huP.1⟩, fun e' he' h1 =>
          huP.2 e' (Finset.mem_of_mem_erase he') h1⟩
      have hwP' : w ∈ proposals R' := hstay w hwP hwl_ne
      -- Verify the Gale–Shapley invariant for R'
      have hinv' : ∀ e ∈ S, e ∉ R' → ∃ e' ∈ proposals R', e'.2 = e.2 ∧ col e' < col e := by
        intro e heS heR'
        by_cases hel : e = l
        · subst hel
          exact ⟨w, hwP', hwl_y, hwl_col⟩
        · have heR : e ∉ R := fun h => heR' (Finset.mem_erase.mpr ⟨hel, h⟩)
          obtain ⟨e', he'P, he'y, he'col⟩ := hinv e heS heR
          by_cases he'l : e' = l
          · subst he'l
            exact ⟨w, hwP', hwl_y.trans he'y, lt_trans hwl_col he'col⟩
          · exact ⟨e', hstay e' he'P he'l, he'y, he'col⟩
      exact ih R'.card hR'_lt R' rfl hR'S hinv'
    · -- No right-endpoint conflict in P: P itself is a kernel of S!
      push Not at hconflict
      refine ⟨P, hPS, ?_, ?_⟩
      · -- Independence: no two elements of P are connected by galvinDir col
        intro u huP v hvP hD
        rcases hD with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
        · have hle : col v ≤ col u := (Finset.mem_filter.mp huP).2 v (hPR hvP) h1.symm
          omega
        · by_cases huv : u = v
          · subst huv; omega
          · exact hconflict u huP v hvP huv h2
      · -- Absorption: every e ∈ S \ P has an out-neighbor in P
        intro e heS heP
        by_cases heR : e ∈ R
        · -- e ∈ R \ P: the max-color edge of R sharing e.1 is in P and has strictly larger color
          let Rx := R.filter (fun e' => e'.1 = e.1)
          have hRx_ne : Rx.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨heR, rfl⟩⟩
          obtain ⟨m, hmRx, hmMax⟩ := Finset.exists_max_image Rx col hRx_ne
          have hmR : m ∈ R := (Finset.mem_filter.mp hmRx).1
          have hm1 : m.1 = e.1 := (Finset.mem_filter.mp hmRx).2
          have hmP : m ∈ P := Finset.mem_filter.mpr ⟨hmR, fun e' he' h1 =>
            hmMax e' (Finset.mem_filter.mpr ⟨he', h1.trans hm1⟩)⟩
          have hme : m ≠ e := fun h => heP (h ▸ hmP)
          have hle : col e ≤ col m := hmMax e (Finset.mem_filter.mpr ⟨heR, rfl⟩)
          have hne_col : col m ≠ col e :=
            hcol.2 m (hSE (hRS hmR)) e (hSE heS) hme (Or.inl hm1)
          exact ⟨m, hmP, Or.inl ⟨hm1.symm, lt_of_le_of_ne hle hne_col.symm⟩⟩
        · -- e ∈ S \ R: by the Gale–Shapley invariant, some e' ∈ P beats e at e.2
          obtain ⟨e', he'P, he'2, he'col⟩ := hinv e heS heR
          exact ⟨e', he'P, Or.inr ⟨he'2.symm, he'col⟩⟩

/-! ### Part 3: Galvin's Theorem and the Dinitz Conjecture -/

/-- **Galvin's Theorem** (1995; Xerj Math `Q5278348`):
Let `E : Finset (X × Y)` be the edge set of a finite bipartite graph admitting a proper
`k`-edge-coloring. For any assignment of color lists `L : X × Y → Finset C` with
`∀ e ∈ E, k ≤ (L e).card`, there exists a proper list edge-coloring `f : {e // e ∈ E} → C`
(no two distinct edges sharing a left or right endpoint receive the same color). -/
theorem galvin_theorem {X Y C : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    (E : Finset (X × Y)) (k : ℕ) (col : X × Y → ℕ)
    (hcol : IsProperEdgeColoring E k col)
    (L : X × Y → Finset C) (hL : ∀ e ∈ E, k ≤ (L e).card) :
    ∃ f : {e // e ∈ E} → C,
      (∀ e : {e // e ∈ E}, f e ∈ L e.1) ∧
      (∀ e₁ e₂ : {e // e ∈ E}, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂) := by
  obtain ⟨f, hfL, hfprop⟩ := kernel_list_coloring_on (galvinDir col) E
    (fun T hT => galvinDir_isKernelPerfect hcol T hT) L
    (fun e he => le_trans (galvinDir_outDeg_lt hcol he) (hL e he))
  refine ⟨f, hfL, fun e₁ e₂ hne hadj => ?_⟩
  have hval_ne : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
  have hcol_ne : col e₁.1 ≠ col e₂.1 := hcol.2 e₁.1 e₁.2 e₂.1 e₂.2 hval_ne hadj
  rcases hadj with h1 | h2
  · rcases lt_or_gt_of_ne hcol_ne with hlt | hgt
    · exact hfprop e₁ e₂ (Or.inl ⟨h1, hlt⟩)
    · exact (hfprop e₂ e₁ (Or.inl ⟨h1.symm, hgt⟩)).symm
  · rcases lt_or_gt_of_ne hcol_ne with hlt | hgt
    · exact (hfprop e₂ e₁ (Or.inr ⟨h2.symm, hlt⟩)).symm
    · exact hfprop e₁ e₂ (Or.inr ⟨h2, hgt⟩)

/-- Total-function form of **Galvin's theorem** when `C` is nonempty:
produces a coloring `f : X × Y → C` that is a proper list edge-coloring on `E`. -/
theorem galvin_theorem_fun {X Y C : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    [Nonempty C]
    (E : Finset (X × Y)) (k : ℕ) (col : X × Y → ℕ)
    (hcol : IsProperEdgeColoring E k col)
    (L : X × Y → Finset C) (hL : ∀ e ∈ E, k ≤ (L e).card) :
    ∃ f : X × Y → C,
      (∀ e ∈ E, f e ∈ L e) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → f e₁ ≠ f e₂) := by
  obtain ⟨f, hfL, hfprop⟩ := galvin_theorem E k col hcol L hL
  obtain ⟨c₀⟩ := ‹Nonempty C›
  refine ⟨fun e => if he : e ∈ E then f ⟨e, he⟩ else c₀, ?_, ?_⟩
  · intro e he
    simp only [he, ↓reduceDIte]
    exact hfL ⟨e, he⟩
  · intro e₁ he₁ e₂ he₂ hne hadj
    simp only [he₁, he₂, ↓reduceDIte]
    exact hfprop ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ (fun h => hne (congrArg Subtype.val h)) hadj

/-- **The Dinitz Conjecture** (proved by Galvin, 1995):
For any `n : ℕ` and any assignment of color lists `L : Fin n × Fin n → Finset C` with
`∀ i j, n ≤ (L (i, j)).card`, there exists a proper list coloring `f : Fin n × Fin n → C`
with `∀ i j, f (i, j) ∈ L (i, j)` and no repeated color in any row or column. -/
theorem dinitz_conjecture {C : Type*} [DecidableEq C] (n : ℕ)
    (L : Fin n × Fin n → Finset C) (hL : ∀ i j : Fin n, n ≤ (L (i, j)).card) :
    ∃ f : Fin n × Fin n → C,
      (∀ i j : Fin n, f (i, j) ∈ L (i, j)) ∧
      (∀ i j₁ j₂ : Fin n, j₁ ≠ j₂ → f (i, j₁) ≠ f (i, j₂)) ∧
      (∀ i₁ i₂ j : Fin n, i₁ ≠ i₂ → f (i₁, j) ≠ f (i₂, j)) := by
  let col : Fin n × Fin n → ℕ := fun p => (p.1.val + p.2.val) % n
  have hcol : IsProperEdgeColoring (Finset.univ : Finset (Fin n × Fin n)) n col := by
    refine ⟨fun p _ => Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := p.1.isLt; omega)), ?_⟩
    intro p₁ _ p₂ _ hne hadj hceq
    dsimp only [col] at hceq
    rcases hadj with h1 | h2
    · have hj_ne : p₁.2.val ≠ p₂.2.val := fun h => hne (Prod.ext h1 (Fin.ext h))
      have ha := p₂.1.isLt
      have hb := p₁.2.isLt
      have hc := p₂.2.isLt
      rw [h1] at hceq
      by_cases h1lt : p₂.1.val + p₁.2.val < n <;> by_cases h2lt : p₂.1.val + p₂.2.val < n
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hceq; omega
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at hceq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt h2lt] at hceq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hceq; omega
    · have hi_ne : p₁.1.val ≠ p₂.1.val := fun h => hne (Prod.ext (Fin.ext h) h2)
      have ha := p₂.2.isLt
      have hb := p₁.1.isLt
      have hc := p₂.1.isLt
      rw [h2] at hceq
      by_cases h1lt : p₁.1.val + p₂.2.val < n <;> by_cases h2lt : p₂.1.val + p₂.2.val < n
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hceq; omega
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at hceq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt h2lt] at hceq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hceq; omega
  obtain ⟨f, hfL, hfprop⟩ := galvin_theorem (Finset.univ : Finset (Fin n × Fin n)) n col hcol L
    (fun p _ => hL p.1 p.2)
  refine ⟨fun p => f ⟨p, Finset.mem_univ p⟩, fun i j => hfL ⟨(i, j), Finset.mem_univ _⟩, ?_, ?_⟩
  · intro i j₁ j₂ hne
    exact hfprop ⟨(i, j₁), Finset.mem_univ _⟩ ⟨(i, j₂), Finset.mem_univ _⟩
      (fun h => hne (congrArg (fun x : {e // e ∈ Finset.univ} => x.1.2) h)) (Or.inl rfl)
  · intro i₁ i₂ j hne
    exact hfprop ⟨(i₁, j), Finset.mem_univ _⟩ ⟨(i₂, j), Finset.mem_univ _⟩
      (fun h => hne (congrArg (fun x : {e // e ∈ Finset.univ} => x.1.1) h)) (Or.inr rfl)

end

end Galvin
