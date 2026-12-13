/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Schauder Fixed-Point Theorem

We prove the Schauder fixed-point theorem: if `K` is a nonempty compact convex subset of a real
normed space `E` and `f : K → K` is continuous, then `f` has a fixed point `x ∈ K`.

## Proof overview

1. **Sperner's lemma** (`BrouwerSimplex.sperner_lemma`): proved by induction on dimension `m` via
   Kuhn's triangulation of the integer `m`-simplex `{u : Fin m → ℕ | Monotone u ∧ ∀ i, u i ≤ N}`
   and an explicit parity involution on interior facets.
2. **Brouwer's fixed-point theorem on the standard simplex** (`BrouwerSimplex.brouwer_simplex`):
   deduced from Sperner's lemma and compactness of `Δ^m` by taking mesh `N → ∞`.
3. **Schauder's fixed-point theorem** (`SchauderFixedPoint.schauder_fixed_point` and
   `SchauderFixedPoint.schauder_fixed_point_subtype`): for any `ε = 1 / (n + 1)`, cover `K` by
   finitely many `ε`-balls centered at `p 0, ..., p m ∈ K`, pull `f` back via the Schauder
   partition-of-unity projection to a continuous self-map of `Δ^m`, apply Brouwer's theorem to get
   an `ε`-approximate fixed point `x_n ∈ K`, and pass to a convergent subsequence by compactness.
-/

@[expose] public section

set_option linter.deprecated false

open Filter Metric
open scoped Topology

namespace BrouwerSimplex

/-- Cumulative-coordinate Kuhn simplex of dimension `m` and mesh `N`.
Its vertices are `vert k i = a i + (if π.symm i < k then 1 else 0)` for `k : Fin (m + 1)`. -/
structure Simplex (m N : ℕ) where
  a : Fin m → ℕ
  π : Equiv.Perm (Fin m)
  ha_lt : ∀ i, a i < N
  hmono : ∀ k : Fin (m + 1),
    Monotone (fun i => a i + if (π.symm i : ℕ) < k then 1 else 0)

namespace Simplex

/-- The `k`-th vertex of `S : Simplex m N` in cumulative coordinates `Fin m → ℕ`. -/
def vert {m N : ℕ} (S : Simplex m N) (k : Fin (m + 1)) : Fin m → ℕ :=
  fun i => S.a i + if (S.π.symm i : ℕ) < k then 1 else 0

lemma vert_le {m N : ℕ} (S : Simplex m N) (k : Fin (m + 1)) (i : Fin m) :
    S.vert k i ≤ N := by
  dsimp only [vert]
  split_ifs
  · exact Nat.succ_le_of_lt (S.ha_lt i)
  · exact (S.ha_lt i).le

lemma vert_mono {m N : ℕ} (S : Simplex m N) (k : Fin (m + 1)) : Monotone (S.vert k) :=
  S.hmono k

lemma a_mono {m N : ℕ} (S : Simplex m N) : Monotone S.a := by
  have h := S.hmono 0
  simpa [vert] using h

lemma ext_iff {m N : ℕ} {S T : Simplex m N} : S = T ↔ S.a = T.a ∧ S.π = T.π := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rcases S with ⟨a₁, π₁, h1, h2⟩
    rcases T with ⟨a₂, π₂, h3, h4⟩
    rintro ⟨rfl, rfl⟩
    rfl

instance {m N : ℕ} : DecidableEq (Simplex m N) := fun S T =>
  decidable_of_iff (S.a = T.a ∧ S.π = T.π) ext_iff.symm

noncomputable instance {m N : ℕ} : Fintype (Simplex m N) :=
  Fintype.ofInjective
    (fun S : Simplex m N => (fun i => (⟨S.a i, S.ha_lt i⟩ : Fin N), S.π))
    (fun _ _ h => ext_iff.mpr ⟨funext fun i => congrArg Fin.val (congrFun (Prod.mk.inj h).1 i),
      (Prod.mk.inj h).2⟩)

end Simplex

/-- A coloring `c` of `{u : Fin m → ℕ | Monotone u ∧ ∀ i, u i ≤ N}` is a Sperner coloring if
`c` never assigns color `0` when `u 0 = 0`, never assigns `j + 1` when `u j = u (j + 1)`, and
never assigns `m` when `u (m - 1) = N`. -/
def IsSperner {m N : ℕ} (c : (Fin m → ℕ) → Fin (m + 1)) : Prop :=
  (∀ u, Monotone u → (∀ i, u i ≤ N) →
    (∀ h : 0 < m, u ⟨0, h⟩ = 0 → c u ≠ 0)) ∧
  (∀ u, Monotone u → (∀ i, u i ≤ N) →
    (∀ (j : ℕ) (hj : j + 1 < m), u ⟨j, Nat.lt_of_succ_lt hj⟩ = u ⟨j + 1, hj⟩ →
      c u ≠ ⟨j + 1, Nat.lt_succ_of_lt hj⟩)) ∧
  (∀ u, Monotone u → (∀ i, u i ≤ N) →
    (∀ h : 0 < m, u ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ = N → c u ≠ Fin.last m))

/-- A simplex `S` is rainbow if all colors `0..m` appear among its `m + 1` vertices. -/
def isRainbow {m N : ℕ} (c : (Fin m → ℕ) → Fin (m + 1)) (S : Simplex m N) : Bool :=
  decide (∀ j : Fin (m + 1), ∃ k : Fin (m + 1), c (S.vert k) = j)

/-- A facet `(S, k)` is rainbow if all colors `0..m-1` appear among its `m` vertices. -/
def isRainbowFacet {m N : ℕ} (c : (Fin m → ℕ) → Fin (m + 1))
    (F : Simplex m N × Fin (m + 1)) : Bool :=
  decide (∀ j : Fin m, ∃ k : Fin (m + 1), k ≠ F.2 ∧ c (F.1.vert k) = j.castSucc)

lemma eq_of_symm_eq {α β : Type*} (e : α ≃ β) {x : β} {y : α} (h : e.symm x = y) : x = e y :=
  (e.apply_symm_apply x).symm.trans (congrArg e h)

/-- Every rainbow simplex has 1 rainbow facet and every non-rainbow simplex has 0 or 2 rainbow
facets, so the number of rainbow simplices has the same parity as the number of rainbow facets. -/
lemma card_rainbow_mod_two {m N : ℕ} (c : (Fin m → ℕ) → Fin (m + 1)) :
    (Finset.univ.filter (fun S : Simplex m N => isRainbow c S = true)).card % 2 =
    (Finset.univ.filter (fun F : Simplex m N × Fin (m + 1) =>
      isRainbowFacet c F = true)).card % 2 := by
  have hS : ∀ S : Simplex m N,
      (if isRainbow c S then 1 else 0) % 2 =
      (Finset.univ.filter (fun k : Fin (m + 1) => isRainbowFacet c (S, k) = true)).card % 2 := by
    intro S
    by_cases hr : isRainbow c S = true
    · simp only [hr, ↓reduceIte]
      have hsurj : Function.Surjective (fun k : Fin (m + 1) => c (S.vert k)) := by
        rw [isRainbow, decide_eq_true_eq] at hr
        exact hr
      have hinj : Function.Injective (fun k : Fin (m + 1) => c (S.vert k)) :=
        Finite.injective_iff_surjective.mpr hsurj
      obtain ⟨k₀, hk₀⟩ := hsurj (Fin.last m)
      have huniq : Finset.univ.filter (fun k : Fin (m + 1) =>
          isRainbowFacet c (S, k) = true) = {k₀} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          isRainbowFacet, decide_eq_true_eq]
        constructor
        · intro hk
          by_contra hne
          have hlast : c (S.vert k) ≠ Fin.last m := fun heq => hne (hinj (heq.trans hk₀.symm))
          let j : Fin m := (c (S.vert k)).castPred hlast
          obtain ⟨k', hk'ne, hk'eq⟩ := hk j
          have hcc : j.castSucc = c (S.vert k) := Fin.castSucc_castPred _ hlast
          rw [hcc] at hk'eq
          exact hk'ne (hinj hk'eq)
        · rintro rfl j
          obtain ⟨k', hk'⟩ := hsurj j.castSucc
          refine ⟨k', fun hkk => ?_, hk'⟩
          rw [hkk, hk₀] at hk'
          exact (Fin.castSucc_lt_last j).ne hk'.symm
      rw [huniq, Finset.card_singleton]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      by_cases hex : ∃ k : Fin (m + 1), isRainbowFacet c (S, k) = true
      · obtain ⟨k₁, hk₁⟩ := hex
        have hk₁' := of_decide_eq_true hk₁
        have hno_last : ∀ k : Fin (m + 1), c (S.vert k) ≠ Fin.last m := by
          intro k hk
          apply hr
          rw [isRainbow, decide_eq_true_eq]
          intro j
          by_cases hj : j = Fin.last m
          · exact ⟨k, hk ▸ hj.symm⟩
          · obtain ⟨k', _, hk'⟩ := hk₁' (j.castPred hj)
            exact ⟨k', hk'.trans (Fin.castSucc_castPred j hj)⟩
        let g : Fin (m + 1) → Fin m := fun k => (c (S.vert k)).castPred (hno_last k)
        have hg_surj : Function.Surjective g := by
          intro j
          obtain ⟨k', _, hk'⟩ := hk₁' j
          exact ⟨k', Fin.ext (by simp [g, hk'])⟩
        have hnot_inj : ¬ Function.Injective g := by
          intro hinj
          have hcard := Fintype.card_le_of_injective g hinj
          simp at hcard
        obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnot_inj
        have himg_erase : (Finset.univ.erase a).image g = Finset.univ := by
          rw [Finset.eq_univ_iff_forall]
          intro j
          by_cases hga : g a = j
          · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩,
              hab.symm.trans hga⟩
          · obtain ⟨z, hz⟩ := hg_surj j
            exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr
              ⟨fun h => hga (h ▸ hz), Finset.mem_univ _⟩, hz⟩
        have hinj_erase : Set.InjOn g (Finset.univ.erase a) := by
          rw [← Finset.card_image_iff, himg_erase, Finset.card_univ, Finset.card_erase_of_mem
            (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
          omega
        have hfilter : Finset.univ.filter (fun k : Fin (m + 1) =>
            isRainbowFacet c (S, k) = true) = {a, b} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, isRainbowFacet, decide_eq_true_eq]
          constructor
          · intro hk
            by_contra hnot
            push Not at hnot
            have himg_k : (Finset.univ.erase k).image g = Finset.univ := by
              rw [Finset.eq_univ_iff_forall]
              intro j
              obtain ⟨x, hxk, hxj⟩ := hk j
              exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxk, Finset.mem_univ _⟩,
                Fin.ext (by simp [g, hxj])⟩
            have hinj_k : Set.InjOn g (Finset.univ.erase k) := by
              rw [← Finset.card_image_iff, himg_k, Finset.card_univ, Finset.card_erase_of_mem
                (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
              omega
            exact hne (hinj_k (Finset.mem_erase.mpr ⟨Ne.symm hnot.1, Finset.mem_univ _⟩)
              (Finset.mem_erase.mpr ⟨Ne.symm hnot.2, Finset.mem_univ _⟩) hab)
          · rintro (hka | hkb) j
            · rw [hka]
              by_cases hj : g a = j
              · refine ⟨b, hne.symm, ?_⟩
                have := congrArg Fin.val (hab.symm.trans hj)
                simp only [g, Fin.coe_castPred] at this
                exact Fin.ext (by simp [this])
              · obtain ⟨z, hz⟩ := hg_surj j
                refine ⟨z, fun h => hj (h ▸ hz), ?_⟩
                have := congrArg Fin.val hz
                simp only [g, Fin.coe_castPred] at this
                exact Fin.ext (by simp [this])
            · rw [hkb]
              by_cases hj : g b = j
              · refine ⟨a, hne, ?_⟩
                have := congrArg Fin.val (hab.trans hj)
                simp only [g, Fin.coe_castPred] at this
                exact Fin.ext (by simp [this])
              · obtain ⟨z, hz⟩ := hg_surj j
                refine ⟨z, fun h => hj (h ▸ hz), ?_⟩
                have := congrArg Fin.val hz
                simp only [g, Fin.coe_castPred] at this
                exact Fin.ext (by simp [this])
        rw [hfilter, Finset.card_pair hne]
      · have h0 : Finset.univ.filter (fun k : Fin (m + 1) =>
            isRainbowFacet c (S, k) = true) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun hk => hex ⟨k, hk⟩
        rw [h0, Finset.card_empty]
  have hL : (Finset.univ.filter (fun S : Simplex m N => isRainbow c S = true)).card =
      ∑ S : Simplex m N, if isRainbow c S then 1 else 0 := by
    rw [Finset.card_filter]
  have hR : (Finset.univ.filter (fun F : Simplex m N × Fin (m + 1) =>
      isRainbowFacet c F = true)).card =
      ∑ S : Simplex m N, (Finset.univ.filter (fun k : Fin (m + 1) =>
        isRainbowFacet c (S, k) = true)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.card_filter]
  rw [hL, hR]
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun S _ => hS S

/-- Boundary condition for a facet `(S, k)` in dimension `m' + 1`. -/
def isBoundary {m' N : ℕ} (F : Simplex (m' + 1) N × Fin (m' + 2)) : Bool :=
  if h0 : F.2 = 0 then
    decide (F.1.a (F.1.π 0) + 1 = N)
  else if hlast : F.2 = Fin.last (m' + 1) then
    decide (F.1.a (F.1.π (Fin.last m')) = 0)
  else
    let k₀ : Fin (m' + 1) := ⟨F.2.val - 1, by omega⟩
    let k₁ : Fin (m' + 1) := ⟨F.2.val, by have := F.2.isLt; have := Fin.ext_iff.not.mp hlast; simp at this; omega⟩
    let j₀ := F.1.π k₀
    let j₁ := F.1.π k₁
    decide (j₁.val + 1 = j₀.val ∧ F.1.a j₁ = F.1.a j₀)

/-- Helper: in `Simplex (m' + 1) N`, if `S.a (S.π 0) + 1 = N`, then `S.π 0 = Fin.last m'`. -/
lemma pi_zero_eq_last_of_boundary {m' N : ℕ} (S : Simplex (m' + 1) N)
    (hb : S.a (S.π 0) + 1 = N) : S.π 0 = Fin.last m' := by
  by_contra hne
  have hlt : S.π 0 < Fin.last m' := Fin.lt_last_iff_ne_last.mpr hne
  have hm := S.hmono 1 hlt.le
  dsimp only [Simplex.vert] at hm
  have hsymm0 : S.π.symm (S.π 0) = 0 := Equiv.symm_apply_apply _ _
  have hsymm_ne : S.π.symm (Fin.last m') ≠ 0 :=
    fun h => hne (eq_of_symm_eq S.π h).symm
  have hnot : ¬ (S.π.symm (Fin.last m') : ℕ) < (1 : Fin (m' + 2)).val := by
    simp only [Fin.val_one]
    have hpos : 0 < (S.π.symm (Fin.last m') : ℕ) :=
      Nat.pos_of_ne_zero (fun h => hsymm_ne (Fin.ext h))
    omega
  rw [hsymm0, if_pos (by simp), if_neg hnot, add_zero, hb] at hm
  have hltN := S.ha_lt (Fin.last m')
  omega

/-- Helper: in `Simplex (m' + 1) N`, if `S.a (S.π (Fin.last m')) = 0`, then
`S.π (Fin.last m') = 0` or `S.a 0 = 0`. -/
lemma a_zero_eq_zero_of_boundary {m' N : ℕ} (S : Simplex (m' + 1) N)
    (hb : S.a (S.π (Fin.last m')) = 0) : S.a 0 = 0 := by
  have hle := S.a_mono (Fin.zero_le (S.π (Fin.last m')))
  omega

/-- Helper: if `S.a (S.π 0) + 1 = N`, then for all `k ≠ 0`, `S.vert k (Fin.last m') = N`. -/
lemma vert_last_eq_N_of_boundary {m' N : ℕ} (S : Simplex (m' + 1) N)
    (hb : S.a (S.π 0) + 1 = N) {k : Fin (m' + 2)} (hk : k ≠ 0) :
    S.vert k (Fin.last m') = N := by
  have hpi := pi_zero_eq_last_of_boundary S hb
  have hsymm : S.π.symm (Fin.last m') = 0 := by rw [← hpi, Equiv.symm_apply_apply]
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
  dsimp only [Simplex.vert]
  rw [hsymm]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, hk_pos, ↓reduceIte]
  rw [← hpi]
  exact hb

/-- Helper: if `S.a (S.π (Fin.last m')) = 0`, then for all `k ≠ Fin.last (m' + 1)`,
`S.vert k 0 = 0`. -/
lemma vert_zero_eq_zero_of_boundary {m' N : ℕ} (S : Simplex (m' + 1) N)
    (hb : S.a (S.π (Fin.last m')) = 0) {k : Fin (m' + 2)} (hk : k ≠ Fin.last (m' + 1)) :
    S.vert k 0 = 0 := by
  have ha0 : S.a 0 = 0 := a_zero_eq_zero_of_boundary S hb
  have hsymm_not_lt : ¬ (S.π.symm 0 : ℕ) < k.val := by
    intro hlt
    have hk_lt : k.val < m' + 1 := by
      have := k.isLt
      have hne := Fin.ext_iff.not.mp hk
      simp only [Fin.val_last] at hne
      omega
    have hsymm_lt : S.π.symm 0 < Fin.last m' := Fin.lt_def.mpr (by
      simp only [Fin.val_last]; omega)
    have hne : S.π (Fin.last m') ≠ 0 := by
      intro heq
      have := congrArg S.π.symm heq
      rw [Equiv.symm_apply_apply] at this
      exact hsymm_lt.ne this.symm
    have h0_lt : 0 < S.π (Fin.last m') := Fin.pos_of_ne_zero hne
    have hm := S.hmono k h0_lt.le
    dsimp only [Simplex.vert] at hm
    rw [if_pos hlt] at hm
    have hnot : ¬ (S.π.symm (S.π (Fin.last m')) : ℕ) < k.val := by
      rw [Equiv.symm_apply_apply]
      simp only [Fin.val_last]
      omega
    rw [if_neg hnot, hb, ha0] at hm
    omega
  dsimp only [Simplex.vert]
  rw [if_neg hsymm_not_lt, ha0]

/-- Only the `Face (m' + 1)` boundary facets (`k = 0 ∧ S.a (S.π 0) + 1 = N`) can be rainbow. -/
lemma boundary_rainbowFacet_eq {m' N : ℕ} {c : (Fin (m' + 1) → ℕ) → Fin (m' + 2)}
    (hc : IsSperner (N := N) c) {F : Simplex (m' + 1) N × Fin (m' + 2)}
    (hb : isBoundary F = true) (hr : isRainbowFacet c F = true) :
    F.2 = 0 ∧ F.1.a (F.1.π 0) + 1 = N := by
  rcases F with ⟨S, k⟩
  dsimp only [isBoundary] at hb
  by_cases h0 : k = 0
  · rw [dif_pos h0, decide_eq_true_eq] at hb
    exact ⟨h0, hb⟩
  · rw [dif_neg h0] at hb
    exfalso
    by_cases hlast : k = Fin.last (m' + 1)
    · rw [dif_pos hlast, decide_eq_true_eq] at hb
      have hr' := of_decide_eq_true hr
      obtain ⟨k', hk'ne, hk'eq⟩ := hr' 0
      have hv0 := vert_zero_eq_zero_of_boundary S hb (hlast ▸ hk'ne)
      have hne0 := hc.1 (S.vert k') (S.vert_mono k') (S.vert_le k') (Nat.succ_pos m') hv0
      exact hne0 hk'eq
    · rw [dif_neg hlast, decide_eq_true_eq] at hb
      rcases hb with ⟨hjval, haj⟩
      let k₀ : Fin (m' + 1) := ⟨k.val - 1, by omega⟩
      let k₁ : Fin (m' + 1) := ⟨k.val, by
        have := k.isLt; have := Fin.ext_iff.not.mp hlast; simp at this; omega⟩
      let j₀ := S.π k₀
      let j₁ := S.π k₁
      have hjval' : j₁.val + 1 = j₀.val := hjval
      have haj' : S.a j₁ = S.a j₀ := haj
      have hr' := of_decide_eq_true hr
      have hj1_lt : j₁.val + 1 < m' + 1 := by have := j₀.isLt; omega
      obtain ⟨k', hk'ne, hk'eq⟩ := hr' ⟨j₁.val + 1, hj1_lt⟩
      have heq_vert : S.vert k' ⟨j₁.val, Nat.lt_of_succ_lt hj1_lt⟩ =
          S.vert k' ⟨j₁.val + 1, hj1_lt⟩ := by
        have h1 : (⟨j₁.val, Nat.lt_of_succ_lt hj1_lt⟩ : Fin (m' + 1)) = j₁ := Fin.ext rfl
        have h2 : (⟨j₁.val + 1, hj1_lt⟩ : Fin (m' + 1)) = j₀ := Fin.ext hjval'
        rw [h1, h2]
        dsimp only [Simplex.vert]
        have hs1 : S.π.symm j₁ = k₁ := Equiv.symm_apply_apply S.π k₁
        have hs0 : S.π.symm j₀ = k₀ := Equiv.symm_apply_apply S.π k₀
        rw [hs1, hs0, haj']
        have hne_val : k'.val ≠ k.val := fun h => hk'ne (Fin.ext h)
        by_cases hlt : k'.val < k.val
        · have hlt0 : ¬ k₀.val < k'.val := by simp [k₀]; omega
          have hlt1 : ¬ k₁.val < k'.val := by simp [k₁]; omega
          rw [if_neg hlt1, if_neg hlt0]
        · have hgt : k.val < k'.val := by omega
          have hlt0 : k₀.val < k'.val := by simp [k₀]; omega
          have hlt1 : k₁.val < k'.val := by simp [k₁]; omega
          rw [if_pos hlt1, if_pos hlt0]
      have hne_c := hc.2.1 (S.vert k') (S.vert_mono k') (S.vert_le k') j₁.val hj1_lt heq_vert
      exact hne_c hk'eq

/-- Interior facet pairing involution on `Simplex (m' + 1) N × Fin (m' + 2)`. -/
def pairFacet {m' N : ℕ} (F : Simplex (m' + 1) N × Fin (m' + 2)) :
    Simplex (m' + 1) N × Fin (m' + 2) :=
  if hb : isBoundary F = true then F else
  let S := F.1
  let k := F.2
  if h0 : k = 0 then
    let i₀ := S.π 0
    let a' := Function.update S.a i₀ (S.a i₀ + 1)
    let π' := S.π * Equiv.addRight (1 : Fin (m' + 1))
    have ha'_lt : ∀ i, a' i < N := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp only [a', Function.update_self]
        have hnot : ¬ S.a (S.π 0) + 1 = N := by
          have h0' : F.2 = 0 := h0
          simp only [isBoundary, h0', ↓reduceDIte, decide_eq_true_eq] at hb
          exact hb
        have hlt := S.ha_lt (S.π 0)
        dsimp only [i₀]
        omega
      · simp only [a', Function.update_of_ne hi]
        exact S.ha_lt i
    have hvert : ∀ l : Fin (m' + 2),
        (fun i => a' i + if (π'.symm i : ℕ) < l.val then 1 else 0) =
        if hl : l = Fin.last (m' + 1) then (fun i => S.vert 1 i + 1)
        else S.vert ⟨l.val + 1, by have := l.isLt; have := Fin.ext_iff.not.mp hl; simp at this; omega⟩ := by
      intro l
      ext i
      by_cases hl : l = Fin.last (m' + 1)
      · subst hl
        simp only [↓reduceDIte, Fin.val_last]
        have hlt_all : (π'.symm i : ℕ) < m' + 1 := (π'.symm i).isLt
        rw [if_pos hlt_all]
        by_cases hi : i = i₀
        · subst hi
          simp only [a', Function.update_self, Simplex.vert, i₀, Equiv.symm_apply_apply]
          simp
        · simp only [a', Function.update_of_ne hi, Simplex.vert]
          have hsymm : S.π.symm i ≠ 0 := fun h => hi (eq_of_symm_eq S.π h)
          have hpos : 0 < (S.π.symm i : ℕ) := Nat.pos_of_ne_zero (fun h => hsymm (Fin.ext h))
          simp only [Fin.val_one, Nat.lt_succ_iff]
          rw [if_neg (by omega)]
      · rw [dif_neg hl]
        have hl_lt : l.val < m' + 1 := by
          have := l.isLt
          have hne := Fin.ext_iff.not.mp hl
          simp only [Fin.val_last] at hne
          omega
        by_cases hi : i = i₀
        · rw [hi]
          have hsymm' : π'.symm i₀ = Fin.last m' := by
            simp only [i₀, π', Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.addRight,
              Equiv.symm_apply_apply]
            ext; simp
          simp only [a', Function.update_self, hsymm', Fin.val_last,
            show ¬ m' < l.val by omega, ↓reduceIte, Simplex.vert]
          simp [i₀]
        · simp only [a', Function.update_of_ne hi, Simplex.vert]
          have hsymm_ne : S.π.symm i ≠ 0 := fun h => hi (eq_of_symm_eq S.π h)
          have hpos : 0 < (S.π.symm i : ℕ) := Nat.pos_of_ne_zero (fun h => hsymm_ne (Fin.ext h))
          have hsymm' : (π'.symm i : ℕ) = (S.π.symm i : ℕ) - 1 := by
            have h1 : π'.symm i = S.π.symm i - 1 := by
              simp [π', Equiv.Perm.mul_def, Equiv.addRight, sub_eq_add_neg]
            rw [h1]
            exact Fin.val_sub_one_of_ne_zero hsymm_ne
          rw [hsymm']
          by_cases hlt : (S.π.symm i : ℕ) < l.val + 1
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
    have hmono' : ∀ l : Fin (m' + 2),
        Monotone (fun i => a' i + if (π'.symm i : ℕ) < l.val then 1 else 0) := by
      intro l
      rw [hvert l]
      split_ifs with hl
      · exact (S.hmono 1).add_const 1
      · exact S.hmono ⟨l.val + 1, by
          have := l.isLt; have hne := Fin.ext_iff.not.mp hl; simp only [Fin.val_last] at hne; omega⟩
    (⟨a', π', ha'_lt, hmono'⟩, Fin.last (m' + 1))
  else if hlast : k = Fin.last (m' + 1) then
    let i₁ := S.π (Fin.last m')
    let a' := Function.update S.a i₁ (S.a i₁ - 1)
    let π' := S.π * Equiv.addRight (-1 : Fin (m' + 1))
    have hi₁_pos : 0 < S.a i₁ := by
      have hnot : ¬ S.a (S.π (Fin.last m')) = 0 := by
        have hlast' : F.2 = Fin.last (m' + 1) := hlast
        have hne0 : Fin.last (m' + 1) ≠ 0 := by simp [Fin.ext_iff]
        simp only [isBoundary, hlast', hne0, ↓reduceDIte, decide_eq_true_eq] at hb
        exact hb
      exact Nat.pos_of_ne_zero hnot
    have ha'_lt : ∀ i, a' i < N := by
      intro i
      by_cases hi : i = i₁
      · subst hi; simp only [a', Function.update_self]; have := S.ha_lt i₁; omega
      · simp only [a', Function.update_of_ne hi]; exact S.ha_lt i
    have hvert : ∀ l : Fin (m' + 2),
        (fun i => a' i + if (π'.symm i : ℕ) < l.val then 1 else 0) =
        if hl : l = 0 then (fun i => S.vert (Fin.last m').castSucc i - 1)
        else S.vert ⟨l.val - 1, by have := l.isLt; omega⟩ := by
      intro l
      ext i
      by_cases hl : l = 0
      · subst hl
        simp only [↓reduceDIte, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero]
        by_cases hi : i = i₁
        · rw [hi]
          simp only [a', Function.update_self, Simplex.vert, i₁, Fin.val_castSucc, Fin.val_last,
            Equiv.symm_apply_apply, lt_self_iff_false, ↓reduceIte, add_zero]
        · simp only [a', Function.update_of_ne hi, Simplex.vert, Fin.val_castSucc, Fin.val_last]
          have hsymm_ne : S.π.symm i ≠ Fin.last m' :=
            fun h => hi (eq_of_symm_eq S.π h)
          have hlt : (S.π.symm i : ℕ) < m' := Fin.val_lt_last hsymm_ne
          rw [if_pos hlt]; omega
      · rw [dif_neg hl]
        have hl_pos : 0 < l.val := Nat.pos_of_ne_zero (fun h => hl (Fin.ext h))
        by_cases hi : i = i₁
        · rw [hi]
          have hsymm' : π'.symm i₁ = 0 := by
            simp only [i₁, π', Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.addRight,
              Equiv.symm_apply_apply]
            ext; simp
          simp only [a', Function.update_self, hsymm', Fin.val_zero, hl_pos, ↓reduceIte,
            Simplex.vert, i₁, Equiv.symm_apply_apply, Fin.val_last]
          have hnot : ¬ m' < l.val - 1 := by have := l.isLt; omega
          dsimp only [i₁] at hi₁_pos
          rw [if_neg hnot]; omega
        · simp only [a', Function.update_of_ne hi, Simplex.vert]
          have hsymm_ne : S.π.symm i ≠ Fin.last m' :=
            fun h => hi (eq_of_symm_eq S.π h)
          have hlt_m : (S.π.symm i : ℕ) < m' := Fin.val_lt_last hsymm_ne
          have hsymm' : (π'.symm i : ℕ) = (S.π.symm i : ℕ) + 1 := by
            have h1 : π'.symm i = S.π.symm i + 1 := by
              simp [π', Equiv.Perm.mul_def, Equiv.addRight]
            rw [h1]
            simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : (S.π.symm i : ℕ) + 1 < m' + 1)]
          rw [hsymm']
          by_cases hlt : (S.π.symm i : ℕ) < l.val - 1
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
    have hmono' : ∀ l : Fin (m' + 2),
        Monotone (fun i => a' i + if (π'.symm i : ℕ) < l.val then 1 else 0) := by
      intro l
      rw [hvert l]
      split_ifs with hl
      · exact fun x y hxy => Nat.sub_le_sub_right (S.hmono (Fin.last m').castSucc hxy) 1
      · exact S.hmono _
    (⟨a', π', ha'_lt, hmono'⟩, 0)
  else
    let k₀ : Fin (m' + 1) := ⟨k.val - 1, by omega⟩
    let k₁ : Fin (m' + 1) := ⟨k.val, by
      have := k.isLt; have := Fin.ext_iff.not.mp hlast; simp at this; omega⟩
    let j₀ := S.π k₀
    let j₁ := S.π k₁
    let π' := S.π * Equiv.swap k₀ k₁
    have hnot_b : ¬ (j₁.val + 1 = j₀.val ∧ S.a j₁ = S.a j₀) := by
      have h0' : F.2 ≠ 0 := h0
      have hlast' : F.2 ≠ Fin.last (m' + 1) := hlast
      simp only [isBoundary, h0', hlast', ↓reduceDIte, decide_eq_true_eq] at hb
      exact hb
    have hmono' : ∀ l : Fin (m' + 2),
        Monotone (fun i => S.a i + if (π'.symm i : ℕ) < l.val then 1 else 0) := by
      intro l
      by_cases hl : l = k
      · subst hl
        intro x y hxy
        dsimp only
        by_cases hxy_eq : x = y
        · subst hxy_eq; rfl
        have hlt_xy : x < y := lt_of_le_of_ne hxy hxy_eq
        have hsymm_eq : ∀ i, i ≠ j₀ → i ≠ j₁ → π'.symm i = S.π.symm i := by
          intro i hi0 hi1
          simp only [π', Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
            Equiv.swap_apply_def]
          rw [if_neg (fun h => hi0 (eq_of_symm_eq S.π h)),
              if_neg (fun h => hi1 (eq_of_symm_eq S.π h))]
        have hsj0 : π'.symm j₀ = k₁ := by
          simp [π', j₀, Equiv.Perm.mul_def]
        have hsj1 : π'.symm j₁ = k₀ := by
          simp [π', j₁, Equiv.Perm.mul_def]
        have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
        have hk₀_lt : k₀.val < k.val := by dsimp [k₀]; omega
        have hk₁_not : ¬ k₁.val < k.val := by simp [k₁]
        by_cases hx1 : x = j₁
        · rw [hx1, hsj1, if_pos hk₀_lt]
          by_cases hy0 : y = j₀
          · rw [hy0, hsj0, if_neg hk₁_not, add_zero]
            have hlt_j : j₁ < j₀ := hx1 ▸ hy0 ▸ hlt_xy
            have ha_le := S.a_mono hlt_j.le
            by_contra hlt_a
            have ha_eq : S.a j₁ = S.a j₀ := by omega
            have hj_lt : j₁.val + 1 < j₀.val := by
              have := Fin.lt_def.mp hlt_j
              omega
            let i_mid : Fin (m' + 1) := ⟨j₁.val + 1, by omega⟩
            have hmid1 : j₁ < i_mid := Fin.lt_def.mpr (by simp [i_mid])
            have hmid0 : i_mid < j₀ := Fin.lt_def.mpr (by simp [i_mid]; omega)
            have ha_mid : S.a i_mid = S.a j₀ :=
              le_antisymm (S.a_mono hmid0.le) (ha_eq ▸ S.a_mono hmid1.le)
            have hne_mid0 : i_mid ≠ j₀ := hmid0.ne
            have hne_mid1 : i_mid ≠ j₁ := hmid1.ne'
            have hsymm_ne0 : S.π.symm i_mid ≠ k₀ := fun h => hne_mid0 (eq_of_symm_eq S.π h)
            have hsymm_ne1 : S.π.symm i_mid ≠ k₁ := fun h => hne_mid1 (eq_of_symm_eq S.π h)
            by_cases hcase : (S.π.symm i_mid : ℕ) < k₀.val
            · have hm := S.hmono k₀.castSucc hmid0.le
              dsimp only at hm
              simp only [Fin.val_castSucc, hcase, ↓reduceIte, j₀, Equiv.symm_apply_apply,
                lt_self_iff_false, add_zero] at hm
              dsimp only [j₀] at ha_mid
              omega
            · have hgt : k₁.val < (S.π.symm i_mid : ℕ) := by
                have h1 : (S.π.symm i_mid : ℕ) ≠ k.val - 1 := by
                  intro heq; exact hsymm_ne0 (Fin.ext heq)
                have h2 : (S.π.symm i_mid : ℕ) ≠ k.val := by
                  intro heq; exact hsymm_ne1 (Fin.ext heq)
                dsimp only [k₀] at hcase
                dsimp only [k₁]
                omega
              have hm := S.hmono k₁.succ hmid1.le
              dsimp only at hm
              simp only [Fin.val_succ, j₁, Equiv.symm_apply_apply, lt_add_iff_pos_right,
                Nat.one_pos, ↓reduceIte] at hm
              have hnot : ¬ (S.π.symm i_mid : ℕ) < k₁.val + 1 := by omega
              rw [if_neg hnot] at hm
              dsimp only [j₀, j₁] at ha_eq ha_mid
              omega
          · have hy1 : y ≠ j₁ := (hx1 ▸ hlt_xy).ne'
            rw [hsymm_eq y hy0 hy1]
            have hm := S.hmono k₁.succ (hx1 ▸ hlt_xy.le)
            dsimp only at hm
            simp only [Fin.val_succ, j₁, Equiv.symm_apply_apply, lt_add_iff_pos_right,
              Nat.one_pos, ↓reduceIte] at hm
            by_cases hlt_y : (S.π.symm y : ℕ) < k.val
            · rw [if_pos hlt_y]
              have hlt_y' : (S.π.symm y : ℕ) < k₁.val + 1 := by simp [k₁]; omega
              rw [if_pos hlt_y'] at hm
              exact hm
            · rw [if_neg hlt_y]
              have hne_y1 : S.π.symm y ≠ k₁ := fun h => hy1 (eq_of_symm_eq S.π h)
              have hlt_y' : ¬ (S.π.symm y : ℕ) < k₁.val + 1 := by
                have := Fin.ext_iff.not.mp hne_y1; simp [k₁] at this ⊢; omega
              rw [if_neg hlt_y'] at hm
              exact hm
        · by_cases hy0 : y = j₀
          · rw [hy0, hsj0, if_neg hk₁_not, add_zero]
            have hx0 : x ≠ j₀ := (hy0 ▸ hlt_xy).ne
            rw [hsymm_eq x hx0 hx1]
            have hm := S.hmono k₀.castSucc (hy0 ▸ hlt_xy.le)
            dsimp only at hm
            simp only [Fin.val_castSucc, j₀, Equiv.symm_apply_apply, lt_self_iff_false,
              ↓reduceIte, add_zero] at hm
            by_cases hlt_x : (S.π.symm x : ℕ) < k.val
            · rw [if_pos hlt_x]
              have hne_x0 : S.π.symm x ≠ k₀ := fun h => hx0 (eq_of_symm_eq S.π h)
              have hlt_x' : (S.π.symm x : ℕ) < k₀.val := by
                have := Fin.ext_iff.not.mp hne_x0; simp [k₀] at this ⊢; omega
              rw [if_pos hlt_x'] at hm
              exact hm
            · rw [if_neg hlt_x]
              exact S.a_mono (hy0 ▸ hlt_xy.le)
          · have hm := S.hmono k hlt_xy.le
            dsimp only at hm
            by_cases hx0 : x = j₀
            · rw [hx0, hsj0, if_neg hk₁_not]
              by_cases hy1 : y = j₁
              · rw [hy1, hsj1, if_pos hk₀_lt]
                exact le_trans (S.a_mono (hx0 ▸ hy1 ▸ hlt_xy.le)) (Nat.le_add_right _ _)
              · rw [hsymm_eq y hy0 hy1]
                have hm_x := hm
                rw [hx0, show S.π.symm j₀ = k₀ from Equiv.symm_apply_apply _ _,
                  if_pos hk₀_lt] at hm_x
                have ha_le := S.a_mono (hx0 ▸ hlt_xy.le)
                split_ifs <;> omega
            · rw [hsymm_eq x hx0 hx1]
              by_cases hy1 : y = j₁
              · rw [hy1, hsj1, if_pos hk₀_lt]
                have := S.a_mono (hy1 ▸ hlt_xy.le)
                have hm_x : S.a x + (if (S.π.symm x : ℕ) < k.val then 1 else 0) ≤ S.a j₁ := by
                  simpa [Simplex.vert, j₁, Equiv.symm_apply_apply, hk₁_not, hy1] using hm
                omega
              · rw [hsymm_eq y hy0 hy1]
                exact hm
      · have hvert_eq : (fun i => S.a i + if (π'.symm i : ℕ) < l.val then 1 else 0) = S.vert l := by
          ext i
          dsimp only [Simplex.vert]
          by_cases hi0 : i = j₀
          · subst hi0
            have h1 : π'.symm (S.π k₀) = k₁ := by simp [π', Equiv.Perm.mul_def]
            have h2 : S.π.symm (S.π k₀) = k₀ := Equiv.symm_apply_apply _ _
            rw [h1, h2]
            have hne_l : l.val ≠ k.val := fun h => hl (Fin.ext h)
            by_cases hlt : l.val < k.val
            · rw [if_neg (by simp [k₁]; omega), if_neg (by simp [k₀]; omega)]
            · rw [if_pos (by simp [k₁]; omega), if_pos (by simp [k₀]; omega)]
          · by_cases hi1 : i = j₁
            · subst hi1
              have h1 : π'.symm (S.π k₁) = k₀ := by simp [π', Equiv.Perm.mul_def]
              have h2 : S.π.symm (S.π k₁) = k₁ := Equiv.symm_apply_apply _ _
              rw [h1, h2]
              have hne_l : l.val ≠ k.val := fun h => hl (Fin.ext h)
              by_cases hlt : l.val < k.val
              · rw [if_neg (by simp [k₀]; omega), if_neg (by simp [k₁]; omega)]
              · rw [if_pos (by simp [k₀]; omega), if_pos (by simp [k₁]; omega)]
            · have hsymm_eq : π'.symm i = S.π.symm i := by
                simp only [π', Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
                  Equiv.swap_apply_def]
                rw [if_neg (fun h => hi0 (eq_of_symm_eq S.π h)),
                    if_neg (fun h => hi1 (eq_of_symm_eq S.π h))]
              rw [hsymm_eq]
        rw [hvert_eq]
        exact S.hmono l
    (⟨S.a, π', S.ha_lt, hmono'⟩, k)

lemma pairFacet_spec {m' N : ℕ} (c : (Fin (m' + 1) → ℕ) → Fin (m' + 2))
    {F : Simplex (m' + 1) N × Fin (m' + 2)} (hb : isBoundary F = false) :
    isBoundary (pairFacet F) = false ∧
    pairFacet (pairFacet F) = F ∧
    pairFacet F ≠ F ∧
    isRainbowFacet c (pairFacet F) = isRainbowFacet c F := by
  rcases F with ⟨S, k⟩
  have hb' : ¬ isBoundary (S, k) = true := by simp [hb]
  dsimp only [pairFacet]
  rw [dif_neg hb']
  by_cases h0 : k = 0
  · subst h0
    rw [dif_pos rfl]
    set F' := (({ a := Function.update S.a (S.π 0) (S.a (S.π 0) + 1)
                 , π := S.π * Equiv.addRight (1 : Fin (m' + 1))
                 , ha_lt := _, hmono := _ } : Simplex (m' + 1) N), Fin.last (m' + 1))
    have hF'0 : F'.2 ≠ 0 := by simp [F', Fin.ext_iff]
    have hpi'_last : F'.1.π (Fin.last m') = S.π 0 := by
      simp only [F', Equiv.Perm.mul_apply, Equiv.coe_addRight]
      congr 1; ext; simp
    have hF'b : isBoundary F' = false := by
      simp only [isBoundary, hF'0, ↓reduceDIte, decide_eq_false_iff_not, F']
      change ¬ F'.1.a (F'.1.π (Fin.last m')) = 0
      rw [hpi'_last]
      simp [F']
    refine ⟨hF'b, ?_, ?_, ?_⟩
    · have hb'' : ¬ isBoundary F' = true := by simp [hF'b]
      rw [dif_neg hb'', dif_neg hF'0, dif_pos rfl]
      ext1
      · rw [Simplex.ext_iff]
        refine ⟨?_, ?_⟩
        · ext i
          simp only [hpi'_last]
          by_cases hi : i = S.π 0
          · subst hi; simp [F']
          · simp [F', hi]
        · simp only [F', mul_assoc]
          ext x; simp
      · rfl
    · intro heq
      have := congrArg Prod.snd heq
      exact hF'0 this
    · have hvert : ∀ l : Fin (m' + 1), F'.1.vert l.castSucc = S.vert l.succ := by
        intro l
        ext i
        dsimp only [Simplex.vert, F']
        by_cases hi : i = S.π 0
        · rw [hi]
          have hsymm' : (S.π * Equiv.addRight (1 : Fin (m' + 1))).symm (S.π 0) = Fin.last m' := by
            simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.addRight,
              Equiv.symm_apply_apply]
            ext; simp
          rw [hsymm', Function.update_self, Equiv.symm_apply_apply]
          simp [show ¬ m' < l.val by omega]
        · rw [Function.update_of_ne hi]
          have hsymm_ne : S.π.symm i ≠ 0 := fun h => hi (eq_of_symm_eq S.π h)
          have hpos : 0 < (S.π.symm i : ℕ) := Nat.pos_of_ne_zero (fun h => hsymm_ne (Fin.ext h))
          have hsymm' : ((S.π * Equiv.addRight (1 : Fin (m' + 1))).symm i : ℕ) =
              (S.π.symm i : ℕ) - 1 := by
            have h1 : (S.π * Equiv.addRight (1 : Fin (m' + 1))).symm i = S.π.symm i - 1 := by
              simp [Equiv.Perm.mul_def, Equiv.addRight, sub_eq_add_neg]
            rw [h1]
            exact Fin.val_sub_one_of_ne_zero hsymm_ne
          rw [hsymm']
          simp only [Fin.val_castSucc, Fin.val_succ]
          by_cases hlt : (S.π.symm i : ℕ) < l.val + 1
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
      rw [Bool.eq_iff_iff]
      simp only [isRainbowFacet, decide_eq_true_eq]
      constructor
      · intro h j
        obtain ⟨l, hlne, hleq⟩ := h j
        have hl_lt : l.val < m' + 1 := by
          have := l.isLt; have hne := Fin.ext_iff.not.mp hlne; simp [F'] at hne; omega
        refine ⟨⟨l.val + 1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this, ?_⟩
        have hl_eq : (⟨l.val, hl_lt⟩ : Fin (m' + 1)).castSucc = l := Fin.ext rfl
        have hthis := hvert ⟨l.val, hl_lt⟩
        rw [hl_eq] at hthis
        exact (congrArg c hthis).symm.trans hleq
      · intro h j
        obtain ⟨l, hlne, hleq⟩ := h j
        have hl_pos : 0 < l.val := Nat.pos_of_ne_zero (fun h => hlne (Fin.ext h))
        refine ⟨⟨l.val - 1, by have := l.isLt; omega⟩, by simp [F', Fin.ext_iff]; omega, ?_⟩
        have := hvert ⟨l.val - 1, by have := l.isLt; omega⟩
        have hl_eq : (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin (m' + 1)).succ = l := by
          ext; simp; omega
        rw [hl_eq] at this
        simpa [Fin.castSucc] using (congrArg c this).trans hleq
  · rw [dif_neg h0]
    by_cases hlast : k = Fin.last (m' + 1)
    · subst hlast
      rw [dif_pos rfl]
      set F' := (({ a := Function.update S.a (S.π (Fin.last m')) (S.a (S.π (Fin.last m')) - 1)
                   , π := S.π * Equiv.addRight (-1 : Fin (m' + 1))
                   , ha_lt := _, hmono := _ } : Simplex (m' + 1) N), (0 : Fin (m' + 2)))
      have hi₁_pos : 0 < S.a (S.π (Fin.last m')) := by
        have hne0 : Fin.last (m' + 1) ≠ 0 := by simp [Fin.ext_iff]
        simp only [isBoundary, hne0, ↓reduceDIte, decide_eq_true_eq] at hb'
        exact Nat.pos_of_ne_zero hb'
      have hpi'_0 : F'.1.π 0 = S.π (Fin.last m') := by
        simp only [F', Equiv.Perm.mul_apply, Equiv.coe_addRight, zero_add]
        congr 1; ext; simp
      have hF'b : isBoundary F' = false := by
        simp only [isBoundary, ↓reduceDIte, decide_eq_false_iff_not, F']
        change ¬ F'.1.a (F'.1.π 0) + 1 = N
        rw [hpi'_0]
        simp only [F', Function.update_self]
        have hltN := S.ha_lt (S.π (Fin.last m'))
        omega
      refine ⟨hF'b, ?_, ?_, ?_⟩
      · have hb'' : ¬ isBoundary F' = true := by simp [hF'b]
        rw [dif_neg hb'', dif_pos rfl]
        ext1
        · rw [Simplex.ext_iff]
          refine ⟨?_, ?_⟩
          · ext i
            simp only [hpi'_0]
            by_cases hi : i = S.π (Fin.last m')
            · subst hi; simp [F']; omega
            · simp [F', hi]
          · simp only [F', mul_assoc]
            ext x; simp
        · rfl
      · intro heq
        have := congrArg Prod.snd heq
        exact (by simp [Fin.ext_iff] : (0 : Fin (m' + 2)) ≠ Fin.last (m' + 1)) this
      · have hvert : ∀ l : Fin (m' + 1), F'.1.vert l.succ = S.vert l.castSucc := by
          intro l
          ext i
          dsimp only [Simplex.vert, F']
          by_cases hi : i = S.π (Fin.last m')
          · rw [hi]
            have hsymm' : (S.π * Equiv.addRight (-1 : Fin (m' + 1))).symm (S.π (Fin.last m')) = 0 := by
              simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.addRight,
                Equiv.symm_apply_apply]
              ext; simp
            rw [hsymm', Function.update_self, Equiv.symm_apply_apply]
            simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Fin.val_castSucc,
              Fin.val_last, show ¬ m' < l.val by omega, add_zero]
            omega
          · rw [Function.update_of_ne hi]
            have hsymm_ne : S.π.symm i ≠ Fin.last m' := fun h => hi (eq_of_symm_eq S.π h)
            have hlt_m : (S.π.symm i : ℕ) < m' := Fin.val_lt_last hsymm_ne
            have hsymm' : ((S.π * Equiv.addRight (-1 : Fin (m' + 1))).symm i : ℕ) =
                (S.π.symm i : ℕ) + 1 := by
              have h1 : (S.π * Equiv.addRight (-1 : Fin (m' + 1))).symm i = S.π.symm i + 1 := by
                simp [Equiv.Perm.mul_def, Equiv.addRight]
              rw [h1]
              simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : (S.π.symm i : ℕ) + 1 < m' + 1)]
            rw [hsymm']
            simp only [Fin.val_succ, Fin.val_castSucc]
            by_cases hlt : (S.π.symm i : ℕ) < l.val
            · rw [if_pos (by omega), if_pos hlt]
            · rw [if_neg (by omega), if_neg hlt]
        rw [Bool.eq_iff_iff]
        simp only [isRainbowFacet, decide_eq_true_eq]
        constructor
        · intro h j
          obtain ⟨l, hlne, hleq⟩ := h j
          have hl_pos : 0 < l.val := Nat.pos_of_ne_zero (fun h => hlne (Fin.ext h))
          refine ⟨⟨l.val - 1, by have := l.isLt; omega⟩, by simp [Fin.ext_iff]; omega, ?_⟩
          have := hvert ⟨l.val - 1, by have := l.isLt; omega⟩
          have hl_eq : (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin (m' + 1)).succ = l := by
            ext; simp; omega
          rw [hl_eq] at this
          simpa [Fin.castSucc] using (congrArg c this).symm.trans hleq
        · intro h j
          obtain ⟨l, hlne, hleq⟩ := h j
          have hl_lt : l.val < m' + 1 := by
            have := l.isLt; have hne := Fin.ext_iff.not.mp hlne; simp at hne; omega
          refine ⟨⟨l.val + 1, by omega⟩, fun h => by
            have := congrArg Fin.val h; simp [F'] at this, ?_⟩
          have hl_eq : (⟨l.val, hl_lt⟩ : Fin (m' + 1)).castSucc = l := Fin.ext rfl
          have hthis := hvert ⟨l.val, hl_lt⟩
          rw [hl_eq] at hthis
          exact (congrArg c hthis).trans hleq
    · rw [dif_neg hlast]
      let k₀ : Fin (m' + 1) := ⟨k.val - 1, by omega⟩
      let k₁ : Fin (m' + 1) := ⟨k.val, by
        have := k.isLt; have hne := Fin.ext_iff.not.mp hlast; simp at hne; omega⟩
      let j₀ := S.π k₀
      let j₁ := S.π k₁
      set F' := (({ a := S.a, π := S.π * Equiv.swap k₀ k₁, ha_lt := S.ha_lt, hmono := _ } :
        Simplex (m' + 1) N), k)
      have hF'b : isBoundary F' = false := by
        simp only [isBoundary, h0, hlast, ↓reduceDIte, decide_eq_false_iff_not, F']
        rintro ⟨hjval, haj⟩
        have hpi0 : F'.1.π k₀ = j₁ := by simp [F', j₁]
        have hpi1 : F'.1.π k₁ = j₀ := by simp [F', j₀]
        change (F'.1.π k₁).val + 1 = (F'.1.π k₀).val at hjval
        change S.a (F'.1.π k₁) = S.a (F'.1.π k₀) at haj
        rw [hpi0, hpi1] at hjval haj
        have hlt_j : j₀ < j₁ := Fin.lt_def.mpr (by omega)
        have hm := S.hmono k₁.castSucc hlt_j.le
        dsimp only [Simplex.vert] at hm
        have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
        have hlt0 : k₀.val < k₁.val := by dsimp [k₀, k₁]; omega
        rw [show S.π.symm j₀ = k₀ from Equiv.symm_apply_apply _ _,
            show S.π.symm j₁ = k₁ from Equiv.symm_apply_apply _ _] at hm
        simp only [Fin.val_castSucc] at hm
        rw [if_pos hlt0, if_neg (lt_irrefl _)] at hm
        omega
      refine ⟨hF'b, ?_, ?_, ?_⟩
      · have hb'' : ¬ isBoundary F' = true := by simp [hF'b]
        rw [dif_neg hb'', dif_neg h0, dif_neg hlast]
        ext1
        · rw [Simplex.ext_iff]
          refine ⟨rfl, ?_⟩
          simp only [F', mul_assoc]
          rw [Equiv.swap_mul_self, mul_one]
        · rfl
      · intro heq
        have hpi := congrArg (fun p => p.1.π k₀) heq
        simp only [F', Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hpi
        exact (Equiv.injective S.π).ne (by
          have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
          simp [Fin.ext_iff, k₀, k₁]; omega) hpi
      · have hvert : ∀ l : Fin (m' + 2), l ≠ k → F'.1.vert l = S.vert l := by
          intro l hlk
          ext i
          dsimp only [Simplex.vert, F']
          by_cases hi0 : i = j₀
          · subst hi0
            have h1 : (S.π * Equiv.swap k₀ k₁).symm j₀ = k₁ := by
              simp [j₀, Equiv.Perm.mul_def]
            have h2 : S.π.symm j₀ = k₀ := Equiv.symm_apply_apply _ _
            rw [h1, h2]
            have hne_l : l.val ≠ k.val := fun h => hlk (Fin.ext h)
            have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
            by_cases hlt : l.val < k.val
            · rw [if_neg (by dsimp [k₁]; omega), if_neg (by dsimp [k₀]; omega)]
            · rw [if_pos (by dsimp [k₁]; omega), if_pos (by dsimp [k₀]; omega)]
          · by_cases hi1 : i = j₁
            · subst hi1
              have h1 : (S.π * Equiv.swap k₀ k₁).symm j₁ = k₀ := by
                simp [j₁, Equiv.Perm.mul_def]
              have h2 : S.π.symm j₁ = k₁ := Equiv.symm_apply_apply _ _
              rw [h1, h2]
              have hne_l : l.val ≠ k.val := fun h => hlk (Fin.ext h)
              have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
              by_cases hlt : l.val < k.val
              · rw [if_neg (by dsimp [k₀]; omega), if_neg (by dsimp [k₁]; omega)]
              · rw [if_pos (by dsimp [k₀]; omega), if_pos (by dsimp [k₁]; omega)]
            · have hsymm_eq : (S.π * Equiv.swap k₀ k₁).symm i = S.π.symm i := by
                simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
                  Equiv.swap_apply_def]
                rw [if_neg (fun h => hi0 (eq_of_symm_eq S.π h)),
                    if_neg (fun h => hi1 (eq_of_symm_eq S.π h))]
              rw [hsymm_eq]
        rw [Bool.eq_iff_iff]
        simp only [isRainbowFacet, decide_eq_true_eq]
        constructor <;> intro h j <;> obtain ⟨l, hlne, hleq⟩ := h j <;>
          refine ⟨l, hlne, ?_⟩
        · rwa [← hvert l hlne]
        · rwa [hvert l hlne]

/-- Lift a `Simplex m' N` to the `Face (m' + 1)` boundary of `Simplex (m' + 1) N` (when `0 < N`). -/
def liftSimplex {m' N : ℕ} (hN : 0 < N) (T : Simplex m' N) : Simplex (m' + 1) N where
  a := Fin.snoc T.a (N - 1)
  π :=
    { toFun := fun j => Fin.cases (Fin.last m') (fun j' => (T.π j').castSucc) j
      invFun := fun i => Fin.lastCases 0 (fun i' => (T.π.symm i').succ) i
      left_inv := fun j => by
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp
        · simp
      right_inv := fun i => by
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp
        · simp }
  ha_lt := fun i => by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp; omega
    · simpa using T.ha_lt i'
  hmono := fun l => by
    refine Fin.cases ?_ (fun l' => ?_) l
    · intro x y hxy
      revert hxy
      refine Fin.lastCases (fun hxy => ?_) (fun x' hxy => ?_) x
      · have hy : y = Fin.last m' := le_antisymm (Fin.le_last y) hxy
        subst hy; rfl
      · revert hxy
        refine Fin.lastCases (fun _ => ?_) (fun y' hxy' => ?_) y
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hlt := T.ha_lt x'
          simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero]
          omega
        · simp only [Fin.snoc_castSucc, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero]
          exact T.a_mono (Fin.castSucc_le_castSucc_iff.mp hxy')
    · intro x y hxy
      revert hxy
      refine Fin.lastCases (fun hxy => ?_) (fun x' hxy => ?_) x
      · have hy : y = Fin.last m' := le_antisymm (Fin.le_last y) hxy
        subst hy; rfl
      · revert hxy
        refine Fin.lastCases (fun _ => ?_) (fun y' hxy' => ?_) y
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, Equiv.coe_fn_symm_mk,
            Fin.lastCases_last, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
          have := T.ha_lt x'
          split_ifs <;> omega
        · simp only [Fin.snoc_castSucc, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
            Fin.val_succ, add_lt_add_iff_right]
          exact T.hmono l' (Fin.castSucc_le_castSucc_iff.mp hxy')

lemma card_even_of_involution {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α) (_ : s.card = n) (f : α → α)
      (_ : ∀ x ∈ s, f x ∈ s) (_ : ∀ x ∈ s, f x ≠ x) (_ : ∀ x ∈ s, f (f x) = x),
    Even s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs f hf_mem hf_ne hf_invol
    by_cases h_emp : s = ∅
    · subst h_emp; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h_emp
      have hfx : f x ∈ s := hf_mem x hx
      have hne : f x ≠ x := hf_ne x hx
      let s' := (s.erase x).erase (f x)
      have hs'_card : s'.card + 2 = s.card := by
        have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
        have h2 := Finset.card_erase_add_one h1
        have h3 := Finset.card_erase_add_one hx
        dsimp only [s']
        omega
      have heven : Even s'.card := by
        refine ih s'.card (by omega) s' rfl f ?_ ?_ ?_
        · intro y hy
          simp only [s', Finset.mem_erase] at hy ⊢
          refine ⟨fun h => hy.2.1 ((hf_invol y hy.2.2).symm.trans ((congrArg f h).trans (hf_invol x hx))),
                  fun h => hy.1 ((hf_invol y hy.2.2).symm.trans (congrArg f h)),
                  hf_mem y hy.2.2⟩
        · intro y hy
          exact hf_ne y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
        · intro y hy
          exact hf_invol y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      rcases heven with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      omega

/-- **Sperner's Lemma**: for `0 < N`, any Sperner coloring `c` of `{u : Fin m → ℕ | Monotone u ∧ ∀ i, u i ≤ N}`
admits an odd number of rainbow simplices, and in particular at least one rainbow simplex. -/
theorem sperner_lemma : ∀ (m : ℕ) {N : ℕ} (_hN : 0 < N) (c : (Fin m → ℕ) → Fin (m + 1)),
    IsSperner (N := N) c →
    (Finset.univ.filter (fun S : Simplex m N => isRainbow c S = true)).card % 2 = 1
  | 0, N, hN, c, _ => by
    have hunique : Unique (Simplex 0 N) :=
      { default := ⟨Fin.elim0, 1, fun i => i.elim0, fun _ x => x.elim0⟩
        uniq := fun S => Simplex.ext_iff.mpr ⟨funext fun i => i.elim0, Subsingleton.elim _ _⟩ }
    have hfilt : Finset.univ.filter (fun S : Simplex 0 N => isRainbow c S = true) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro S _
      rw [isRainbow, decide_eq_true_eq]
      intro j
      exact ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero _).symm⟩
    rw [hfilt, Finset.card_univ, Fintype.card_unique]
  | m' + 1, N, hN, c, hc => by
    rw [card_rainbow_mod_two]
    let R := Finset.univ.filter (fun F : Simplex (m' + 1) N × Fin (m' + 2) =>
      isRainbowFacet c F = true)
    let R_int := R.filter (fun F => isBoundary F = false)
    let R_bd := R.filter (fun F => isBoundary F = true)
    have hsplit : R.card = R_int.card + R_bd.card := by
      have h := Finset.card_filter_add_card_filter_not (s := R) (p := fun F => isBoundary F = false)
      rw [← h]
      congr 2
      ext F
      simp [R_bd]
    have hint_even : R_int.card % 2 = 0 := by
      have hcard : Even R_int.card := by
        refine card_even_of_involution R_int.card R_int rfl pairFacet ?_ ?_ ?_
        · intro F hF
          simp only [R_int, R, Finset.mem_filter, Finset.mem_univ, true_and] at hF
          have hsp := pairFacet_spec c hF.2
          simp only [R_int, R, Finset.mem_filter, Finset.mem_univ, hsp.1, hsp.2.2.2,
            hF.1, and_self]
        · intro F hF
          simp only [R_int, Finset.mem_filter] at hF
          exact (pairFacet_spec c hF.2).2.2.1
        · intro F hF
          simp only [R_int, Finset.mem_filter] at hF
          exact (pairFacet_spec c hF.2).2.1
      exact Nat.even_iff.mp hcard
    have hbd_eq : R_bd.card = (Finset.univ.filter (fun T : Simplex m' N =>
        isRainbow (fun u =>
          if hlast : c (Fin.snoc u N) = Fin.last (m' + 1) then 0
          else (c (Fin.snoc u N)).castPred hlast) T = true)).card := by
      refine Finset.card_bij (fun F hF => by
        refine ⟨fun i => F.1.a i.castSucc,
          { toFun := fun j => ⟨(F.1.π j.succ).val, by
              have hb := boundary_rainbowFacet_eq hc (Finset.mem_filter.mp hF).2
                (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2
              have hpi := pi_zero_eq_last_of_boundary F.1 hb.2
              have hne : F.1.π j.succ ≠ Fin.last m' := by
                intro heq
                have := Equiv.injective F.1.π (heq.trans hpi.symm)
                exact Fin.succ_ne_zero j this
              exact Fin.lt_last_iff_ne_last.mpr hne⟩
            invFun := fun i => ⟨(F.1.π.symm i.castSucc).val - 1, by
              have := (F.1.π.symm i.castSucc).isLt; have := i.isLt; omega⟩
            left_inv := fun j => by
              ext; simp [Fin.eta]
            right_inv := fun i => by
              have hb := boundary_rainbowFacet_eq hc (Finset.mem_filter.mp hF).2
                (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2
              have hpi := pi_zero_eq_last_of_boundary F.1 hb.2
              have hne : F.1.π.symm i.castSucc ≠ 0 := by
                intro heq
                have := eq_of_symm_eq F.1.π heq
                rw [hpi] at this
                exact (Fin.castSucc_lt_last i).ne this
              have hpos : 0 < (F.1.π.symm i.castSucc : ℕ) :=
                Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
              ext
              simp only
              have h1 : (⟨(F.1.π.symm i.castSucc : ℕ) - 1, by
                  have := (F.1.π.symm i.castSucc).isLt; omega⟩ : Fin m').succ =
                  F.1.π.symm i.castSucc := by
                ext; simp; omega
              rw [h1, Equiv.apply_symm_apply]
              rfl },
          fun i => F.1.ha_lt i.castSucc,
          fun l => by
            intro x y hxy
            have hb := boundary_rainbowFacet_eq hc (Finset.mem_filter.mp hF).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2
            have hpi := pi_zero_eq_last_of_boundary F.1 hb.2
            have hm := F.1.hmono l.succ (Fin.castSucc_le_castSucc_iff.mpr hxy)
            dsimp only at hm ⊢
            have hsymm_eq : ∀ z : Fin m',
                ((F.1.π.symm z.castSucc : ℕ) - 1 < l.val ↔
                  (F.1.π.symm z.castSucc : ℕ) < l.succ.val) := by
              intro z
              have hne : F.1.π.symm z.castSucc ≠ 0 := by
                intro heq
                have := eq_of_symm_eq F.1.π heq
                rw [hpi] at this
                exact (Fin.castSucc_lt_last z).ne this
              have hpos : 0 < (F.1.π.symm z.castSucc : ℕ) :=
                Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
              simp only [Fin.val_succ]
              omega
            simpa only [Equiv.coe_fn_symm_mk, hsymm_eq] using hm⟩) ?_ ?_ ?_
      · intro F hF
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRainbow, decide_eq_true_eq]
        have hb := boundary_rainbowFacet_eq hc (Finset.mem_filter.mp hF).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2
        have hpi := pi_zero_eq_last_of_boundary F.1 hb.2
        have hr := of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2
        intro j
        obtain ⟨k, hk0, hkj⟩ := hr j
        have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext (hb.1 ▸ h)))
        refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, ?_⟩
        let T₀ : Simplex m' N := ⟨fun i => F.1.a i.castSucc,
          { toFun := fun j => ⟨(F.1.π j.succ).val, by
              have hne : F.1.π j.succ ≠ Fin.last m' := by
                intro heq
                have := Equiv.injective F.1.π (heq.trans hpi.symm)
                exact Fin.succ_ne_zero j this
              exact Fin.lt_last_iff_ne_last.mpr hne⟩
            invFun := fun i => ⟨(F.1.π.symm i.castSucc).val - 1, by
              have := (F.1.π.symm i.castSucc).isLt; have := i.isLt; omega⟩
            left_inv := fun j => by ext; simp [Fin.eta]
            right_inv := fun i => by
              have hne : F.1.π.symm i.castSucc ≠ 0 := by
                intro heq
                have := eq_of_symm_eq F.1.π heq
                rw [hpi] at this
                exact (Fin.castSucc_lt_last i).ne this
              have hpos : 0 < (F.1.π.symm i.castSucc : ℕ) :=
                Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
              ext
              simp only
              have h1 : (⟨(F.1.π.symm i.castSucc : ℕ) - 1, by
                  have := (F.1.π.symm i.castSucc).isLt; have := i.isLt; omega⟩ : Fin m').succ =
                  F.1.π.symm i.castSucc := by
                ext; simp; omega
              rw [h1, Equiv.apply_symm_apply]
              rfl },
          fun i => F.1.ha_lt i.castSucc,
          fun l x y hxy => by
            have hm := F.1.hmono l.succ (Fin.castSucc_le_castSucc_iff.mpr hxy)
            dsimp only [Simplex.vert] at hm ⊢
            have hsymm_eq : ∀ z : Fin m',
                ((F.1.π.symm z.castSucc : ℕ) - 1 < l.val ↔
                  (F.1.π.symm z.castSucc : ℕ) < l.succ.val) := by
              intro z
              have hne : F.1.π.symm z.castSucc ≠ 0 := by
                intro heq
                have := eq_of_symm_eq F.1.π heq
                rw [hpi] at this
                exact (Fin.castSucc_lt_last z).ne this
              have hpos : 0 < (F.1.π.symm z.castSucc : ℕ) :=
                Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
              simp only [Fin.val_succ]
              omega
            simpa only [Equiv.coe_fn_symm_mk, hsymm_eq] using hm⟩
        have hv_eq : Fin.snoc (T₀.vert ⟨k.val - 1, by have := k.isLt; omega⟩) N = F.1.vert k := by
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · rw [Fin.snoc_last]
            exact (vert_last_eq_N_of_boundary F.1 hb.2 (hb.1 ▸ hk0)).symm
          · rw [Fin.snoc_castSucc]
            dsimp only [Simplex.vert]
            have hne : F.1.π.symm i'.castSucc ≠ 0 := by
              intro heq
              have := eq_of_symm_eq F.1.π heq
              rw [hpi] at this
              exact (Fin.castSucc_lt_last i').ne this
            have hpos : 0 < (F.1.π.symm i'.castSucc : ℕ) :=
              Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
            have hsymm_T₀ : (T₀.π.symm i' : ℕ) = (F.1.π.symm i'.castSucc : ℕ) - 1 := rfl
            rw [hsymm_T₀]
            by_cases hlt : (F.1.π.symm i'.castSucc : ℕ) < k.val
            · rw [if_pos (by omega), if_pos hlt]
            · rw [if_neg (by omega), if_neg hlt]
        rw [hv_eq, hkj]
        rw [dif_neg (Fin.castSucc_lt_last j).ne]
        exact Fin.castPred_castSucc (i := j)
      · intro F₁ hF₁ F₂ hF₂ heq
        have hb₁ := boundary_rainbowFacet_eq hc (Finset.mem_filter.mp hF₁).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hF₁).1).2
        have hb₂ := boundary_rainbowFacet_eq hc (Finset.mem_filter.mp hF₂).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hF₂).1).2
        have hpi₁ := pi_zero_eq_last_of_boundary F₁.1 hb₁.2
        have hpi₂ := pi_zero_eq_last_of_boundary F₂.1 hb₂.2
        rcases Simplex.ext_iff.mp heq with ⟨ha_eq, hpi_eq⟩
        ext1
        · rw [Simplex.ext_iff]
          refine ⟨?_, ?_⟩
          · ext i
            refine Fin.lastCases ?_ (fun i' => congrFun ha_eq i') i
            · have h1 := hb₁.2; have h2 := hb₂.2
              rw [hpi₁] at h1; rw [hpi₂] at h2
              omega
          · ext j
            refine Fin.cases ?_ (fun j' => ?_) j
            · rw [hpi₁, hpi₂]
            · have := congrArg (fun π => (π j').val) hpi_eq
              exact this
        · exact hb₁.1.trans hb₂.1.symm
      · intro T hT
        refine ⟨(liftSimplex hN T, 0), ?_, ?_⟩
        · simp only [R_bd, R, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · rw [isRainbowFacet, decide_eq_true_eq]
            have hT' := of_decide_eq_true (Finset.mem_filter.mp hT).2
            intro j
            obtain ⟨k, hk⟩ := hT' j
            refine ⟨k.succ, Fin.succ_ne_zero k, ?_⟩
            have hv_eq : (liftSimplex hN T).vert k.succ = Fin.snoc (T.vert k) N := by
              ext i
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · rw [Fin.snoc_last]
                dsimp only [Simplex.vert, liftSimplex]
                simp only [Equiv.coe_fn_symm_mk, Fin.lastCases_last, Fin.val_zero,
                  Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Fin.snoc_last]
                omega
              · rw [Fin.snoc_castSucc]
                dsimp only [Simplex.vert, liftSimplex]
                simp only [Fin.snoc_castSucc, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
                  Fin.val_succ, add_lt_add_iff_right]
            rw [hv_eq]
            by_cases hlast : c (Fin.snoc (T.vert k) N) = Fin.last (m' + 1)
            · exfalso
              exact hc.2.2 (Fin.snoc (T.vert k) N)
                (fun x y hxy => by
                  revert hxy
                  refine Fin.lastCases (fun hxy => ?_) (fun x' hxy => ?_) x
                  · have hy := le_antisymm (Fin.le_last y) hxy; subst hy; rfl
                  · revert hxy
                    refine Fin.lastCases (fun _ => ?_) (fun y' hxy' => ?_) y
                    · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact T.vert_le k x'
                    · simp only [Fin.snoc_castSucc]; exact T.vert_mono k (Fin.castSucc_le_castSucc_iff.mp hxy'))
                (fun i => Fin.lastCases (by simp) (fun i' => by simp [T.vert_le k i']) i)
                (Nat.succ_pos m') (by
                  have hidx : (⟨m' + 1 - 1, Nat.sub_lt (Nat.succ_pos m') Nat.one_pos⟩ : Fin (m' + 1)) =
                      Fin.last m' := by ext; simp
                  rw [hidx, Fin.snoc_last]) hlast
            · simp only [hlast, ↓reduceDIte] at hk
              exact (Fin.castSucc_castPred _ hlast).symm.trans (congrArg Fin.castSucc hk)
          · simp [isBoundary, liftSimplex]; omega
        · rw [Simplex.ext_iff]
          refine ⟨funext fun i => by simp [liftSimplex], ?_⟩
          ext j; simp [liftSimplex]
    have hc' : IsSperner (N := N) (fun u =>
        if hlast : c (Fin.snoc u N) = Fin.last (m' + 1) then 0
        else (c (Fin.snoc u N)).castPred hlast) := by
      have hsnoc_mono : ∀ u : Fin m' → ℕ, Monotone u → (∀ i, u i ≤ N) → Monotone (Fin.snoc u N) := by
        intro u hu huN x y hxy
        revert hxy
        refine Fin.lastCases (fun hxy => ?_) (fun x' hxy => ?_) x
        · have hy := le_antisymm (Fin.le_last y) hxy; subst hy; rfl
        · revert hxy
          refine Fin.lastCases (fun _ => ?_) (fun y' hxy' => ?_) y
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact huN x'
          · simp only [Fin.snoc_castSucc]; exact hu (Fin.castSucc_le_castSucc_iff.mp hxy')
      have hsnoc_le : ∀ u : Fin m' → ℕ, (∀ i, u i ≤ N) →
          ∀ i : Fin (m' + 1), Fin.snoc (α := fun _ => ℕ) u N i ≤ N := by
        intro u huN i
        exact Fin.lastCases (by simp) (fun i' => by simp [huN i']) i
      have hno_last : ∀ u : Fin m' → ℕ, Monotone u → (∀ i, u i ≤ N) →
          c (Fin.snoc u N) ≠ Fin.last (m' + 1) := by
        intro u hu huN
        exact hc.2.2 (Fin.snoc u N) (hsnoc_mono u hu huN) (hsnoc_le u huN) (Nat.succ_pos m')
          (by
            have hidx : (⟨m' + 1 - 1, Nat.sub_lt (Nat.succ_pos m') Nat.one_pos⟩ : Fin (m' + 1)) =
                Fin.last m' := by
              ext; simp
            rw [hidx, Fin.snoc_last])
      refine ⟨fun u hu huN h0 hu0 => ?_, fun u hu huN j hj huj => ?_,
        fun u hu huN h0 huN' => ?_⟩
      · have hne := hno_last u hu huN
        dsimp only
        rw [dif_neg hne]
        intro heq
        have hc0 := hc.1 (Fin.snoc u N) (hsnoc_mono u hu huN) (hsnoc_le u huN) (Nat.succ_pos m')
          (by
            have h0eq : (⟨0, Nat.succ_pos m'⟩ : Fin (m' + 1)) = (⟨0, h0⟩ : Fin m').castSucc := rfl
            rw [h0eq, Fin.snoc_castSucc]
            exact hu0)
        exact hc0 (Fin.ext (by simpa using congrArg Fin.val heq))
      · have hne := hno_last u hu huN
        dsimp only
        rw [dif_neg hne]
        intro heq
        have hcj := hc.2.1 (Fin.snoc u N) (hsnoc_mono u hu huN) (hsnoc_le u huN) j (by omega)
          (by
            have hj1 : (⟨j, by omega⟩ : Fin (m' + 1)) =
                (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin m').castSucc := rfl
            have hj2 : (⟨j + 1, by omega⟩ : Fin (m' + 1)) = (⟨j + 1, hj⟩ : Fin m').castSucc := rfl
            rw [hj1, hj2, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact huj)
        exact hcj (Fin.ext (by simpa using congrArg Fin.val heq))
      · have hne := hno_last u hu huN
        dsimp only
        rw [dif_neg hne]
        intro heq
        have hcm := hc.2.1 (Fin.snoc u N) (hsnoc_mono u hu huN) (hsnoc_le u huN) (m' - 1)
          (by omega) (by
            have h1 : (⟨m' - 1, by omega⟩ : Fin (m' + 1)) = (⟨m' - 1, Nat.sub_lt h0 Nat.one_pos⟩ : Fin m').castSucc := rfl
            have h2 : (⟨m' - 1 + 1, by omega⟩ : Fin (m' + 1)) = Fin.last m' := by ext; simp; omega
            rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
            exact huN')
        exact hcm (Fin.ext (by
          have hv := congrArg Fin.val heq
          dsimp at hv ⊢
          omega))
    have hIH := sperner_lemma m' hN _ hc'
    rw [hsplit, Nat.add_mod, hint_even, zero_add, Nat.mod_mod, hbd_eq, hIH]

lemma exists_rainbow_of_isSperner {m N : ℕ} (hN : 0 < N)
    (c : (Fin m → ℕ) → Fin (m + 1)) (hc : IsSperner (N := N) c) :
    ∃ S : Simplex m N, isRainbow c S = true := by
  have hodd := sperner_lemma m hN c hc
  have hpos : 0 < (Finset.univ.filter (fun S : Simplex m N => isRainbow c S = true)).card := by
    omega
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
  exact ⟨S, (Finset.mem_filter.mp hS).2⟩

/-- The standard `m`-simplex `Δ^m ⊆ ℝ^{m+1}`. -/
def stdSimplex (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

lemma isCompact_stdSimplex (m : ℕ) : IsCompact (stdSimplex m) := by
  have hsub : stdSimplex m ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    have hle : x i ≤ ∑ j, x j :=
      Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    linarith [hx.2]
  have hclosed : IsClosed (stdSimplex m) := by
    have h1 : IsClosed {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} := by
      have heq : {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by ext; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin (m + 1) → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Barycentric coordinates of a cumulative integer vector `u : Fin m → ℕ` in `Δ^m`. -/
noncomputable def bary {m : ℕ} (N : ℕ) (u : Fin m → ℕ) : Fin (m + 1) → ℝ :=
  match m with
  | 0 => fun _ => 1
  | m' + 1 => fun i =>
    if hi0 : i.val = 0 then (u ⟨0, Nat.succ_pos m'⟩ : ℝ) / N
    else if hilast : i.val = m' + 1 then (N - (u (Fin.last m') : ℝ)) / N
    else ((u ⟨i.val, by have := i.isLt; omega⟩ : ℝ) -
      (u ⟨i.val - 1, by have := i.isLt; omega⟩ : ℝ)) / N

lemma bary_mem_stdSimplex {m N : ℕ} (hN : 0 < N) {u : Fin m → ℕ}
    (hu : Monotone u) (huN : ∀ i, u i ≤ N) :
    bary N u ∈ stdSimplex m := by
  cases m with
  | zero =>
    refine ⟨fun _ => zero_le_one, by simp [bary]⟩
  | succ m' =>
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only [bary]
      split_ifs with hi0 hilast
      · positivity
      · have hle : (u (Fin.last m') : ℝ) ≤ N := Nat.cast_le.mpr (huN (Fin.last m'))
        exact div_nonneg (sub_nonneg.mpr hle) hN_pos.le
      · have hle : u ⟨i.val - 1, by have := i.isLt; omega⟩ ≤ u ⟨i.val, by have := i.isLt; omega⟩ :=
          hu (Fin.mk_le_mk.mpr (Nat.sub_le _ _))
        have hleR : (u ⟨i.val - 1, by have := i.isLt; omega⟩ : ℝ) ≤
            (u ⟨i.val, by have := i.isLt; omega⟩ : ℝ) := Nat.cast_le.mpr hle
        exact div_nonneg (sub_nonneg.mpr hleR) hN_pos.le
    · have htelescope : ∀ (k : ℕ) (hk : k ≤ m'),
          ∑ j ∈ Finset.range (k + 1),
            (if hj : j < m' + 2 then bary N u ⟨j, hj⟩ else 0) =
          (u ⟨k, by omega⟩ : ℝ) / N := by
        intro k
        induction k with
        | zero => intro _; simp [bary]
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (by omega)]
          have hlt1 : k + 1 < m' + 2 := by omega
          have hb : bary N u ⟨k + 1, hlt1⟩ =
              ((u ⟨k + 1, by omega⟩ : ℝ) - (u ⟨k, by omega⟩ : ℝ)) / N := by
            dsimp only [bary]
            rw [dif_neg (by simp), dif_neg (by simp; omega)]
            simp only [Nat.add_sub_cancel]
          rw [dif_pos hlt1, hb]
          ring
      have hsum_eq : ∑ i : Fin (m' + 2), bary N u i =
          ∑ i ∈ Finset.range (m' + 2),
            (if hi : i < m' + 2 then bary N u ⟨i, hi⟩ else 0) := by
        conv_rhs =>
          rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < m' + 2 then bary N u ⟨i, hi⟩ else 0)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dif_pos i.isLt]
      rw [hsum_eq, Finset.sum_range_succ]
      have hsum := htelescope m' le_rfl
      have hlt_last : m' + 1 < m' + 2 := by omega
      have hlast : bary N u ⟨m' + 1, hlt_last⟩ =
          (N - (u (Fin.last m') : ℝ)) / N := by
        dsimp only [bary]
        rw [dif_neg (by omega), dif_pos rfl]
      rw [hsum, dif_pos hlt_last, hlast]
      change (u (Fin.last m') : ℝ) / N + (N - (u (Fin.last m') : ℝ)) / N = 1
      field_simp [hN_pos.ne']
      ring

lemma bary_eq_zero_iff {m' N : ℕ} (hN : 0 < N) {u : Fin (m' + 1) → ℕ} :
    (bary N u 0 = 0 ↔ u 0 = 0) ∧
    (∀ (j : ℕ) (hj : j + 1 < m' + 1),
      bary N u ⟨j + 1, by omega⟩ = 0 ↔ u ⟨j, Nat.lt_of_succ_lt hj⟩ = u ⟨j + 1, hj⟩) ∧
    (bary N u (Fin.last (m' + 1)) = 0 ↔ u (Fin.last m') = N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [bary]; simp [hN_pos.ne']
  · intro j hj
    dsimp only [bary]
    rw [dif_neg (by omega), dif_neg (by omega)]
    rw [div_eq_zero_iff, sub_eq_zero, Nat.cast_inj]
    simp [hN_pos.ne', eq_comm]
  · dsimp only [bary]
    rw [dif_neg (by simp), dif_pos (by simp)]
    rw [div_eq_zero_iff, sub_eq_zero, eq_comm, Nat.cast_inj]
    simp [hN_pos.ne']

lemma dist_bary_vert_le {m N : ℕ} (hN : 0 < N) (S : Simplex m N) (k : Fin (m + 1)) :
    dist (bary N (S.vert k)) (bary N (S.vert 0)) ≤ 2 / (N : ℝ) := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  cases m with
  | zero => simp [bary]; positivity
  | succ m' =>
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hdiff : ∀ j : Fin (m' + 1),
        (S.vert k j : ℝ) - (S.vert 0 j : ℝ) =
          if (S.π.symm j : ℕ) < k.val then 1 else 0 := by
      intro j
      dsimp only [Simplex.vert]
      simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero]
      split_ifs <;> simp
    rw [Real.dist_eq]
    dsimp only [bary]
    split_ifs with hi0 hilast
    · rw [← sub_div, hdiff ⟨0, Nat.succ_pos m'⟩]
      rw [abs_div, abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right (by split_ifs <;> norm_num) hN_pos.le
    · rw [← sub_div]
      have : (N - (S.vert k (Fin.last m') : ℝ)) - (N - (S.vert 0 (Fin.last m') : ℝ)) =
          -((S.vert k (Fin.last m') : ℝ) - (S.vert 0 (Fin.last m') : ℝ)) := by ring
      rw [this, abs_div, abs_neg, abs_of_pos hN_pos, hdiff (Fin.last m')]
      exact div_le_div_of_nonneg_right (by split_ifs <;> norm_num) hN_pos.le
    · rw [← sub_div]
      have : ((S.vert k ⟨i.val, by have := i.isLt; omega⟩ : ℝ) -
              (S.vert k ⟨i.val - 1, by have := i.isLt; omega⟩ : ℝ)) -
             ((S.vert 0 ⟨i.val, by have := i.isLt; omega⟩ : ℝ) -
              (S.vert 0 ⟨i.val - 1, by have := i.isLt; omega⟩ : ℝ)) =
          ((S.vert k ⟨i.val, by have := i.isLt; omega⟩ : ℝ) -
           (S.vert 0 ⟨i.val, by have := i.isLt; omega⟩ : ℝ)) -
          ((S.vert k ⟨i.val - 1, by have := i.isLt; omega⟩ : ℝ) -
           (S.vert 0 ⟨i.val - 1, by have := i.isLt; omega⟩ : ℝ)) := by ring
      rw [this, hdiff, hdiff, abs_div, abs_of_pos hN_pos]
      gcongr
      split_ifs <;> norm_num

/-- **Brouwer's Fixed-Point Theorem on the Standard Simplex**: every continuous self-map of `Δ^m`
has a fixed point. -/
theorem brouwer_simplex (m : ℕ) {g : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hg_cont : ContinuousOn g (stdSimplex m))
    (hg_maps : ∀ x ∈ stdSimplex m, g x ∈ stdSimplex m) :
    ∃ x ∈ stdSimplex m, g x = x := by
  classical
  have hseq : ∀ n : ℕ, ∃ S : Simplex m (n + 1), ∀ i : Fin (m + 1), ∃ k : Fin (m + 1),
      g (bary (n + 1) (S.vert k)) i ≤ bary (n + 1) (S.vert k) i ∧
      0 < bary (n + 1) (S.vert k) i := by
    intro n
    let N := n + 1
    have hN : 0 < N := Nat.succ_pos n
    let P : (Fin m → ℕ) → Fin (m + 1) → Prop := fun u i =>
      0 < bary N u i ∧ g (bary N u) i ≤ bary N u i
    let c : (Fin m → ℕ) → Fin (m + 1) := fun u =>
      if hex : ∃ i : Fin (m + 1), P u i then
        ⟨Nat.find (⟨(Classical.choose hex).val, (Classical.choose hex).isLt,
          Classical.choose_spec hex⟩ : ∃ j : ℕ, ∃ hj : j < m + 1, P u ⟨j, hj⟩),
          (Nat.find_spec (⟨(Classical.choose hex).val, (Classical.choose hex).isLt,
            Classical.choose_spec hex⟩ : ∃ j : ℕ, ∃ hj : j < m + 1, P u ⟨j, hj⟩)).1⟩
      else 0
    have hc_spec : ∀ u, Monotone u → (∀ i, u i ≤ N) → P u (c u) := by
      intro u hu huN
      have hmem := bary_mem_stdSimplex hN hu huN
      have hgmem := hg_maps _ hmem
      have hex : ∃ i : Fin (m + 1), P u i := by
        by_contra hnone
        push Not at hnone
        have hle : ∀ i, bary N u i ≤ g (bary N u) i := by
          intro i
          by_cases hi : 0 < bary N u i
          · exact le_of_not_ge (fun h => hnone i ⟨hi, h⟩)
          · have h0 : bary N u i = 0 := le_antisymm (not_lt.mp hi) (hmem.1 i)
            rw [h0]; exact hgmem.1 i
        have heq : ∀ i, bary N u i = g (bary N u) i := by
          intro i
          by_contra hne
          have hlt : bary N u i < g (bary N u) i := lt_of_le_of_ne (hle i) hne
          have hsum_lt := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
          linarith [hmem.2, hgmem.2]
        have hpos_ex : ∃ i, 0 < bary N u i := by
          by_contra hno
          push Not at hno
          have h0 : ∀ i, bary N u i = 0 := fun i => le_antisymm (hno i) (hmem.1 i)
          have hsum0 : ∑ i, bary N u i = 0 := Finset.sum_eq_zero fun i _ => h0 i
          linarith [hmem.2]
        obtain ⟨i, hi⟩ := hpos_ex
        exact hnone i ⟨hi, (heq i).ge⟩
      dsimp only [c]
      rw [dif_pos hex]
      exact (Nat.find_spec (⟨(Classical.choose hex).val, (Classical.choose hex).isLt,
        Classical.choose_spec hex⟩ : ∃ j : ℕ, ∃ hj : j < m + 1, P u ⟨j, hj⟩)).2
    have hc_sperner : IsSperner (N := N) c := by
      cases m with
      | zero => exact ⟨fun _ _ _ h => absurd h (lt_irrefl 0),
          fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _),
          fun _ _ _ h => absurd h (lt_irrefl 0)⟩
      | succ m' =>
        refine ⟨fun u hu huN _ hu0 heq => ?_, fun u hu huN j hj huj heq => ?_,
          fun u hu huN _ huN' heq => ?_⟩
        · have hP := hc_spec u hu huN
          rw [heq] at hP
          have hb0 := (bary_eq_zero_iff hN (u := u)).1.mpr hu0
          linarith [hP.1]
        · have hP := hc_spec u hu huN
          rw [heq] at hP
          have hbj := (bary_eq_zero_iff hN (u := u)).2.1 j hj |>.mpr huj
          linarith [hP.1]
        · have hP := hc_spec u hu huN
          rw [heq] at hP
          have hbl := (bary_eq_zero_iff hN (u := u)).2.2.mpr huN'
          linarith [hP.1]
    obtain ⟨S, hS⟩ := exists_rainbow_of_isSperner hN c hc_sperner
    refine ⟨S, fun i => ?_⟩
    obtain ⟨k, hk⟩ := of_decide_eq_true hS i
    refine ⟨k, ?_⟩
    have hP := hc_spec (S.vert k) (S.vert_mono k) (S.vert_le k)
    rw [hk] at hP
    exact ⟨hP.2, hP.1⟩
  choose S hS using hseq
  let x : ℕ → Fin (m + 1) → ℝ := fun n => bary (n + 1) ((S n).vert 0)
  have hx_mem : ∀ n, x n ∈ stdSimplex m := fun n =>
    bary_mem_stdSimplex (Nat.succ_pos n) ((S n).vert_mono 0) ((S n).vert_le 0)
  obtain ⟨xstar, hxstar_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_stdSimplex m).tendsto_subseq hx_mem
  have hxstar_le : ∀ i : Fin (m + 1), g xstar i ≤ xstar i := by
    intro i
    choose k hk using fun n => (hS n i)
    let y : ℕ → Fin (m + 1) → ℝ := fun n => bary (φ n + 1) ((S (φ n)).vert (k (φ n)))
    have hy_tend : Tendsto y atTop (nhds xstar) := by
      rw [Metric.tendsto_atTop] at hφ_tend ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hφ_tend (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / ε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have h1 : dist (y n) (x (φ n)) ≤ 2 / ((φ n : ℝ) + 1) := by
        simpa [y, x] using dist_bary_vert_le (Nat.succ_pos (φ n)) (S (φ n)) (k (φ n))
      have h2 : dist (x (φ n)) xstar < ε / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
      have hφ_ge : (N₂ : ℝ) ≤ φ n := by
        exact_mod_cast le_trans (le_max_right N₁ N₂) (hn.trans (hφ_mono.id_le n))
      have h3 : 2 / ((φ n : ℝ) + 1) < ε / 2 := by
        have hpos : 0 < (φ n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ hpos (by positivity)]
        have hN₂_mul : 4 < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
        nlinarith
      calc
        dist (y n) xstar ≤ dist (y n) (x (φ n)) + dist (x (φ n)) xstar := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt h3) h2
        _ = ε := add_halves ε
    have hy_mem : ∀ n, y n ∈ stdSimplex m := fun n =>
      bary_mem_stdSimplex (Nat.succ_pos (φ n))
        ((S (φ n)).vert_mono (k (φ n))) ((S (φ n)).vert_le (k (φ n)))
    have hgy_tend : Tendsto (fun n => g (y n) i) atTop (nhds (g xstar i)) :=
      (((continuous_apply i).continuousOn.comp hg_cont (fun _ hx => hg_maps _ hx))
        xstar hxstar_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hy_tend, Eventually.of_forall hy_mem⟩)
    have hy_i_tend : Tendsto (fun n => y n i) atTop (nhds (xstar i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hy_tend
    exact le_of_tendsto_of_tendsto hgy_tend hy_i_tend
      (Eventually.of_forall fun n => (hk (φ n)).1)
  refine ⟨xstar, hxstar_mem, ?_⟩
  ext i
  by_contra hne
  have hlt : g xstar i < xstar i := lt_of_le_of_ne (hxstar_le i) hne
  have hsum_lt := Finset.sum_lt_sum (fun j _ => hxstar_le j) ⟨i, Finset.mem_univ i, hlt⟩
  linarith [hxstar_mem.2, (hg_maps xstar hxstar_mem).2]

end BrouwerSimplex

namespace SchauderFixedPoint

/-- **Schauder Fixed-Point Theorem**: for any nonempty compact convex subset `K` of a real normed
space `E` and any continuous map `f : E → E` mapping `K` into `K`, there exists `x ∈ K` with
`f x = x`. -/
theorem schauder_fixed_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    {f : E → E} (hf_cont : ContinuousOn f K) (hf_maps : ∀ x ∈ K, f x ∈ K) :
    ∃ x ∈ K, f x = x := by
  classical
  have happrox : ∀ n : ℕ, ∃ x ∈ K, dist (f x) x ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨t, htK, htf, hcov⟩ := hcomp.elim_finite_subcover_image
      (fun x _ => isOpen_ball (x := x) (ε := ε))
      (fun x hx => Set.mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hε_pos⟩)
    have ht_ne : t.Nonempty := by
      by_contra h_emp
      rw [Set.not_nonempty_iff_eq_empty] at h_emp
      obtain ⟨x₀, hx₀⟩ := hne
      have := hcov hx₀
      simp [h_emp] at this
    have htf' : Set.Finite t := htf
    let s : Finset E := htf'.toFinset
    have hs_ne : s.Nonempty := by simpa [s] using ht_ne
    let m := s.card - 1
    have hm_card : m + 1 = s.card := Nat.sub_add_cancel hs_ne.card_pos
    let e : Fin (m + 1) ≃ s := (s.equivFin.trans (Equiv.cast (congrArg Fin hm_card.symm))).symm
    let p : Fin (m + 1) → E := fun i => (e i).1
    have hpK : ∀ i, p i ∈ K := fun i => htK (htf'.mem_toFinset.mp (e i).2)
    have hpcov : ∀ x ∈ K, ∃ i : Fin (m + 1), dist x (p i) < ε := by
      intro x hx
      have := hcov hx
      simp only [Set.mem_iUnion, exists_prop] at this
      obtain ⟨y, hy, hyx⟩ := this
      have hys : y ∈ s := htf'.mem_toFinset.mpr hy
      refine ⟨e.symm ⟨y, hys⟩, ?_⟩
      simpa [p, mem_ball] using hyx
    let w : Fin (m + 1) → E → ℝ := fun i x => max 0 (ε - dist x (p i))
    have hw_cont : ∀ i, Continuous (w i) := fun i =>
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
    have hw_nonneg : ∀ i x, 0 ≤ w i x := fun i x => le_max_left _ _
    have hw_pos : ∀ x ∈ K, 0 < ∑ i, w i x := by
      intro x hx
      obtain ⟨i₀, hi₀⟩ := hpcov x hx
      exact Finset.sum_pos' (fun i _ => hw_nonneg i x)
        ⟨i₀, Finset.mem_univ i₀, lt_max_of_lt_right (sub_pos.mpr hi₀)⟩
    let G : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun t i =>
      w i (f (∑ j, t j • p j)) / ∑ k, w k (f (∑ j, t j • p j))
    have hsum_mem : ∀ t ∈ BrouwerSimplex.stdSimplex m, (∑ j, t j • p j) ∈ K := by
      intro t ht
      exact hconv.sum_mem (fun j _ => ht.1 j) ht.2 (fun j _ => hpK j)
    have hG_maps : ∀ t ∈ BrouwerSimplex.stdSimplex m, G t ∈ BrouwerSimplex.stdSimplex m := by
      intro t ht
      have hfx : f (∑ j, t j • p j) ∈ K := hf_maps _ (hsum_mem t ht)
      have hden : 0 < ∑ k, w k (f (∑ j, t j • p j)) := hw_pos _ hfx
      refine ⟨fun i => div_nonneg (hw_nonneg _ _) hden.le, ?_⟩
      rw [← Finset.sum_div, div_self hden.ne']
    have hG_cont : ContinuousOn G (BrouwerSimplex.stdSimplex m) := by
      rw [continuousOn_pi]
      intro i
      have hlin : Continuous (fun t : Fin (m + 1) → ℝ => ∑ j, t j • p j) := by fun_prop
      have hfcomp : ContinuousOn (fun t => f (∑ j, t j • p j)) (BrouwerSimplex.stdSimplex m) :=
        hf_cont.comp hlin.continuousOn hsum_mem
      refine ContinuousOn.div
        ((hw_cont i).continuousOn.comp hfcomp (fun _ hx => hf_maps _ (hsum_mem _ hx)))
        (by
          rw [continuousOn_iff_continuous_domRestrict]
          have hf_sub : Continuous (fun t : BrouwerSimplex.stdSimplex m =>
              f (∑ j, t.1 j • p j)) :=
            continuousOn_iff_continuous_domRestrict.mp hfcomp
          have h_sum_cont : ∀ s : Finset (Fin (m + 1)),
              Continuous (fun t : BrouwerSimplex.stdSimplex m =>
                ∑ k ∈ s, w k (f (∑ j, t.1 j • p j))) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | @insert k s hks ih =>
              simp_rw [Finset.sum_insert hks]
              exact ((hw_cont k).comp hf_sub).add ih
          exact h_sum_cont Finset.univ)
        (fun t ht => (hw_pos _ (hf_maps _ (hsum_mem t ht))).ne')
    obtain ⟨tstar, htstar_mem, hGtstar⟩ :=
      BrouwerSimplex.brouwer_simplex m hG_cont hG_maps
    let x := ∑ j, tstar j • p j
    have hxK : x ∈ K := hsum_mem tstar htstar_mem
    refine ⟨x, hxK, ?_⟩
    have hfxK : f x ∈ K := hf_maps x hxK
    have hden_pos : 0 < ∑ k, w k (f x) := hw_pos _ hfxK
    have hx_eq : x = (∑ k, w k (f x))⁻¹ • ∑ i, w i (f x) • p i := by
      calc
        x = ∑ i, tstar i • p i := rfl
        _ = ∑ i, G tstar i • p i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [congrFun hGtstar i]
        _ = ∑ i, (w i (f x) / ∑ k, w k (f x)) • p i := rfl
        _ = ∑ i, (∑ k, w k (f x))⁻¹ • (w i (f x) • p i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [div_eq_inv_mul, mul_smul]
        _ = (∑ k, w k (f x))⁻¹ • ∑ i, w i (f x) • p i := (Finset.smul_sum).symm
    rw [dist_eq_norm]
    have hdiff : f x - x = (∑ k, w k (f x))⁻¹ • ∑ i, w i (f x) • (f x - p i) := by
      have h1 : (∑ k, w k (f x)) • (f x - x) = ∑ i, w i (f x) • (f x - p i) := by
        rw [smul_sub, Finset.sum_smul]
        conv_lhs => rhs; rhs; rw [hx_eq]
        rw [smul_inv_smul₀ hden_pos.ne']
        simp_rw [smul_sub, Finset.sum_sub_distrib]
      rw [← h1, inv_smul_smul₀ hden_pos.ne']
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
    have hsum_norm : ‖∑ i, w i (f x) • (f x - p i)‖ ≤ (∑ i, w i (f x)) * ε := by
      calc
        ‖∑ i, w i (f x) • (f x - p i)‖
            ≤ ∑ i, ‖w i (f x) • (f x - p i)‖ := norm_sum_le _ _
        _ = ∑ i, w i (f x) * dist (f x) (p i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hw_nonneg _ _), dist_eq_norm]
        _ ≤ ∑ i, w i (f x) * ε := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hwi : w i (f x) = 0
          · simp [hwi]
          · have hgt : 0 < w i (f x) := lt_of_le_of_ne (hw_nonneg _ _) (Ne.symm hwi)
            have hlt : dist (f x) (p i) < ε := by
              have := lt_max_iff.mp hgt
              rcases this with h0 | h1
              · exact absurd h0 (lt_irrefl 0)
              · linarith
            exact mul_le_mul_of_nonneg_left hlt.le (hw_nonneg _ _)
        _ = (∑ i, w i (f x)) * ε := (Finset.sum_mul _ _ _).symm
    calc
      (∑ k, w k (f x))⁻¹ * ‖∑ i, w i (f x) • (f x - p i)‖
          ≤ (∑ k, w k (f x))⁻¹ * ((∑ i, w i (f x)) * ε) :=
        mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hden_pos.le)
      _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
  choose x hxK hx_dist using happrox
  obtain ⟨xstar, hxstar_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hxK
  have hfx_tend : Tendsto (fun n => f (x (φ n))) atTop (nhds (f xstar)) :=
    (hf_cont xstar hxstar_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hφ_tend, Eventually.of_forall fun n => hxK (φ n)⟩)
  have hdist_tend : Tendsto (fun n => dist (f (x (φ n))) (x (φ n))) atTop (nhds 0) := by
    refine squeeze_zero (fun n => dist_nonneg) (fun n => hx_dist (φ n)) ?_
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact hinv.comp hφ_mono.tendsto_atTop
  have hdist_lim : Tendsto (fun n => dist (f (x (φ n))) (x (φ n))) atTop
      (nhds (dist (f xstar) xstar)) :=
    hfx_tend.dist hφ_tend
  have hdist0 : dist (f xstar) xstar = 0 := tendsto_nhds_unique hdist_lim hdist_tend
  exact ⟨xstar, hxstar_mem, dist_eq_zero.mp hdist0⟩

/-- **Schauder Fixed-Point Theorem** (subtype version): for any nonempty compact convex subset `K`
of a real normed space `E` and any continuous map `f : K → K`, there exists `x : K` with
`f x = x`. -/
theorem schauder_fixed_point_subtype {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (f : K → K) (hf : Continuous f) :
    ∃ x : K, f x = x := by
  classical
  let f' : E → E := fun x => if hx : x ∈ K then (f ⟨x, hx⟩).1 else x
  have hf'_cont : ContinuousOn f' K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h_eq : K.domRestrict f' = fun x : K => (f x).1 := by
      ext x; simp [f']
    rw [h_eq]
    exact continuous_subtypeVal.comp hf
  have hf'_maps : ∀ x ∈ K, f' x ∈ K := fun x hx => by simp [f', hx, (f ⟨x, hx⟩).2]
  obtain ⟨x, hx, hfx⟩ := schauder_fixed_point hne hcomp hconv hf'_cont hf'_maps
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  simpa [f', hx] using hfx

end SchauderFixedPoint
