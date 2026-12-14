/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Tucker's Lemma and the Borsuk-Ulam Theorem

We formalize:
1. **Tucker's combinatorial lemma** (`tucker_lemma`) for antipodal colorings of the
   `M`-subdivided cubical/octahedral triangulation of `[-M, M]^n` via a half-edge
   involution parity argument.
2. **Borsuk-Ulam theorem** (`borsuk_ulam`): every continuous map
   `f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)`
   satisfies `f x = f (-x)` for some `x` on the `n`-sphere.
3. **Lusternik-Schnirelmann theorem** (`lusternik_schnirelmann_closed`): in any cover of
   the `n`-sphere by `n + 1` closed sets, at least one set contains a pair of antipodal
   points `{x, -x}`.

## Main Results

* `BorsukUlam.tucker_lemma`: Tucker's combinatorial lemma on `[-M, M]^n`.
* `BorsukUlam.borsuk_ulam`: The Borsuk-Ulam theorem for `S^n → ℝ^n`.
* `BorsukUlam.lusternik_schnirelmann_closed`: The Lusternik-Schnirelmann closed-cover
  corollary.
-/

@[expose] public section

namespace BorsukUlam

open Finset

section Tucker

/-- A grid point in `[-M, M]^n`. -/
def GridPt (n M : ℕ) : Type :=
  { v : Fin n → ℤ // ∀ i, -(M : ℤ) ≤ v i ∧ v i ≤ M }

instance (n M : ℕ) : Neg (GridPt n M) where
  neg v := ⟨-v.1, fun i => by
    have h := v.2 i
    simp only [Pi.neg_apply]
    omega⟩

def suppCard {n : ℕ} (ε : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun i => ε i ≠ 0)).card

/-- A `d`-simplex in the centrally symmetric Kuhn triangulation of `[-M, M]^n`,
determined by an orthant sign vector `ε : Fin n → ℤ`, base vertex `v₀`, and an
injective coordinate ordering `π : Fin (suppCard ε) → Fin n` on `supp(ε)`. -/
structure TuckerSimplex (n M : ℕ) where
  ε : Fin n → ℤ
  hε : ∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1
  v₀ : Fin n → ℤ
  hv₀_bound : ∀ i, -(M : ℤ) ≤ v₀ i ∧ v₀ i ≤ M
  hv₀_sign : ∀ i, (ε i = 0 → v₀ i = 0) ∧ (ε i = 1 → 0 ≤ v₀ i ∧ v₀ i < M) ∧
    (ε i = -1 → -(M : ℤ) < v₀ i ∧ v₀ i ≤ 0)
  π : Fin (suppCard ε) → Fin n
  hπ_inj : Function.Injective π
  hπ_supp : ∀ j, ε (π j) ≠ 0

abbrev TuckerSimplex.d {n M : ℕ} (σ : TuckerSimplex n M) : ℕ :=
  suppCard σ.ε

open Classical in
noncomputable def TuckerSimplex.vertex {n M : ℕ} (σ : TuckerSimplex n M) (j : Fin (σ.d + 1)) :
    GridPt n M :=
  ⟨fun i => σ.v₀ i + if ∃ k : Fin σ.d, k.1 < j.1 ∧ σ.π k = i then σ.ε i else 0,
   fun i => by
    have hb := σ.hv₀_bound i
    have hs := σ.hv₀_sign i
    dsimp only
    rcases σ.hε i with h | h | h
    · split_ifs
      · have := hs.2.2 h; omega
      · omega
    · split_ifs <;> omega
    · split_ifs
      · have := hs.2.1 h; omega
      · omega⟩

private lemma suppCard_neg {n : ℕ} (ε : Fin n → ℤ) : suppCard (-ε) = suppCard ε := by
  simp only [suppCard, Pi.neg_apply, neg_ne_zero]

private lemma negSimplex_ext {n M : ℕ} {σ₁ σ₂ : TuckerSimplex n M}
    (hε : σ₁.ε = σ₂.ε) (hv₀ : σ₁.v₀ = σ₂.v₀)
    (hπ : ∀ j : Fin (suppCard σ₁.ε), σ₁.π j = σ₂.π ⟨j.1, hε ▸ j.2⟩) :
    σ₁ = σ₂ := by
  cases σ₁; cases σ₂
  simp only at hε hv₀ hπ
  subst hε hv₀
  congr 1
  funext j
  exact hπ j

private def negSimplex {n M : ℕ} (σ : TuckerSimplex n M) : TuckerSimplex n M where
  ε := -σ.ε
  hε i := by rcases σ.hε i with h | h | h <;> simp [h]
  v₀ := -σ.v₀
  hv₀_bound i := by have := σ.hv₀_bound i; simp only [Pi.neg_apply]; omega
  hv₀_sign i := by
    have := σ.hv₀_sign i
    simp only [Pi.neg_apply, neg_eq_zero]
    refine ⟨fun h => by rw [this.1 h],
      fun h => by have h1 := this.2.2 (by omega); omega,
      fun h => by have h1 := this.2.1 (by omega); omega⟩
  π j := σ.π ⟨j.1, (suppCard_neg σ.ε) ▸ j.2⟩
  hπ_inj j₁ j₂ h := Fin.ext (by have := congrArg Fin.val (σ.hπ_inj h); exact this)
  hπ_supp j := by
    simp only [Pi.neg_apply, neg_ne_zero]
    exact σ.hπ_supp _

private lemma negSimplex_negSimplex {n M : ℕ} (σ : TuckerSimplex n M) :
    negSimplex (negSimplex σ) = σ :=
  negSimplex_ext (neg_neg σ.ε) (neg_neg σ.v₀) (fun _ => rfl)

open Classical in
private lemma negSimplex_vertex {n M : ℕ} (σ : TuckerSimplex n M) (j : Fin (σ.d + 1)) :
    (negSimplex σ).vertex ⟨j.1, by simp only [TuckerSimplex.d, negSimplex, suppCard_neg]; exact j.2⟩ =
      -(σ.vertex j) := by
  apply Subtype.ext
  funext i
  have h_rhs : (-(σ.vertex j)).1 i = -(σ.vertex j).1 i := rfl
  dsimp only [TuckerSimplex.vertex, negSimplex] at *
  rw [h_rhs]
  dsimp only [TuckerSimplex.vertex, Pi.neg_apply]
  have h_iff : (∃ k : Fin (suppCard (-σ.ε)), k.1 < j.1 ∧
      σ.π ⟨k.1, Nat.lt_of_lt_of_eq k.2 (suppCard_neg σ.ε)⟩ = i) ↔
      (∃ k : Fin (suppCard σ.ε), k.1 < j.1 ∧ σ.π k = i) := by
    constructor <;> rintro ⟨k, hk, hπ⟩
    · exact ⟨⟨k.1, Nat.lt_of_lt_of_eq k.2 (suppCard_neg σ.ε)⟩, hk, hπ⟩
    · exact ⟨⟨k.1, Nat.lt_of_lt_of_eq k.2 (suppCard_neg σ.ε).symm⟩, hk, hπ⟩
  simp only [h_iff]
  split_ifs <;> ring

private noncomputable def flipZero {n M : ℕ} (σ : TuckerSimplex n M) (hd : 0 < σ.d)
    (h_int : (σ.ε (σ.π ⟨0, hd⟩) = 1 → σ.v₀ (σ.π ⟨0, hd⟩) + 1 < M) ∧
             (σ.ε (σ.π ⟨0, hd⟩) = -1 → -(M : ℤ) < σ.v₀ (σ.π ⟨0, hd⟩) - 1)) :
    TuckerSimplex n M where
  ε := σ.ε
  hε := σ.hε
  v₀ := (σ.vertex ⟨1, Nat.succ_lt_succ hd⟩).1
  hv₀_bound i := (σ.vertex ⟨1, Nat.succ_lt_succ hd⟩).2 i
  hv₀_sign i := by
    dsimp only [TuckerSimplex.vertex]
    have hs := σ.hv₀_sign i
    split_ifs with h
    · obtain ⟨k, hk, rfl⟩ := h
      have hk0 : k = ⟨0, hd⟩ := Fin.ext (Nat.lt_one_iff.mp hk)
      subst hk0
      refine ⟨fun h0 => absurd h0 (σ.hπ_supp ⟨0, hd⟩),
        fun h1 => ⟨by have := (hs.2.1 h1).1; rw [h1]; omega,
          by have := h_int.1 h1; rw [h1]; exact this⟩,
        fun h2 => ⟨by have := h_int.2 h2; rw [h2]; exact this,
          by have := (hs.2.2 h2).2; rw [h2]; omega⟩⟩
    · simpa only [add_zero] using hs
  π k := σ.π ⟨(k.1 + 1) % σ.d, Nat.mod_lt _ hd⟩
  hπ_inj k₁ k₂ h := by
    have h_mod := congrArg Fin.val (σ.hπ_inj h)
    dsimp only at h_mod
    have hk1 : k₁.1 < σ.d := k₁.2
    have hk2 : k₂.1 < σ.d := k₂.2
    have : k₁.1 = k₂.1 := by
      rcases eq_or_ne (k₁.1 + 1) σ.d with h1 | h1 <;>
        rcases eq_or_ne (k₂.1 + 1) σ.d with h2 | h2
      · omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h_mod; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h_mod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h_mod; omega
    exact Fin.ext this
  hπ_supp k := σ.hπ_supp _

private def flipLast {n M : ℕ} (σ : TuckerSimplex n M) (hd : 0 < σ.d)
    (h_nz : σ.v₀ (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) ≠ 0) :
    TuckerSimplex n M where
  ε := σ.ε
  hε := σ.hε
  v₀ i := if i = σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩ then σ.v₀ i - σ.ε i else σ.v₀ i
  hv₀_bound i := by
    have hb := σ.hv₀_bound i
    have hs := σ.hv₀_sign i
    split_ifs with h
    · rcases σ.hε i with h1 | h1 | h1
      · have := hs.2.2 h1; omega
      · exact absurd h1 (h ▸ σ.hπ_supp _)
      · have := hs.2.1 h1; omega
    · exact hb
  hv₀_sign i := by
    have hs := σ.hv₀_sign i
    split_ifs with h
    · subst h
      refine ⟨fun h0 => absurd h0 (σ.hπ_supp _),
        fun h1 => ⟨by have := (hs.2.1 h1).1; omega, by have := (hs.2.1 h1).2; omega⟩,
        fun h2 => ⟨by have := (hs.2.2 h2).1; omega, by have := (hs.2.2 h2).2; omega⟩⟩
    · exact hs
  π k := σ.π ⟨(k.1 + σ.d - 1) % σ.d, Nat.mod_lt _ hd⟩
  hπ_inj k₁ k₂ h := by
    have h_mod := congrArg Fin.val (σ.hπ_inj h)
    dsimp only at h_mod
    have hk1 : k₁.1 < σ.d := k₁.2
    have hk2 : k₂.1 < σ.d := k₂.2
    dsimp only [TuckerSimplex.d] at *
    have h_step : ∀ k < suppCard σ.ε, (k + suppCard σ.ε - 1) % suppCard σ.ε =
        if k = 0 then suppCard σ.ε - 1 else k - 1 := by
      intro k hk
      split_ifs with hk0
      · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show k + suppCard σ.ε - 1 = suppCard σ.ε + (k - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [h_step k₁.1 hk1, h_step k₂.1 hk2] at h_mod
    have : k₁.1 = k₂.1 := by
      split_ifs at h_mod <;> omega
    exact Fin.ext this
  hπ_supp k := σ.hπ_supp _

private def flipMid {n M : ℕ} (σ : TuckerSimplex n M) (j : Fin (σ.d + 1))
    (hj0 : 0 < j.1) (hjd : j.1 < σ.d) : TuckerSimplex n M where
  ε := σ.ε
  hε := σ.hε
  v₀ := σ.v₀
  hv₀_bound := σ.hv₀_bound
  hv₀_sign := σ.hv₀_sign
  π k := σ.π (Equiv.swap ⟨j.1 - 1, by dsimp only [TuckerSimplex.d] at *; omega⟩ ⟨j.1, hjd⟩ k)
  hπ_inj k₁ k₂ h := (Equiv.swap _ _).injective (σ.hπ_inj h)
  hπ_supp k := σ.hπ_supp _

private lemma suppCard_erase {n : ℕ} (ε : Fin n → ℤ) (i₀ : Fin n) (hi₀ : ε i₀ ≠ 0) :
    suppCard (fun i => if i = i₀ then 0 else ε i) = suppCard ε - 1 := by
  simp only [suppCard]
  have h_eq : (Finset.univ.filter fun i => (if i = i₀ then 0 else ε i) ≠ 0) =
      (Finset.univ.filter fun i => ε i ≠ 0).erase i₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    split_ifs with h
    · subst h; simp
    · simp [h]
  rw [h_eq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩)]

private def dropLast {n M : ℕ} (σ : TuckerSimplex n M) (hd : 0 < σ.d)
    (h_zero : σ.v₀ (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) = 0) :
    TuckerSimplex n M :=
  let i₀ := σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hi₀ : σ.ε i₀ ≠ 0 := σ.hπ_supp _
  { ε := fun i => if i = i₀ then 0 else σ.ε i
    hε := fun i => by split_ifs; exact Or.inr (Or.inl rfl); exact σ.hε i
    v₀ := σ.v₀
    hv₀_bound := σ.hv₀_bound
    hv₀_sign := fun i => by
      have hs := σ.hv₀_sign i
      split_ifs with h
      · subst h
        exact ⟨fun _ => h_zero, fun h1 => absurd h1 (by norm_num),
          fun h2 => absurd h2 (by norm_num)⟩
      · exact hs
    π := fun k => σ.π ⟨k.1, by
      have hk := Nat.lt_of_lt_of_eq k.2 (suppCard_erase σ.ε i₀ hi₀)
      exact Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)⟩
    hπ_inj := fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val (σ.hπ_inj h); exact this)
    hπ_supp := fun k => by
      have hk : k.1 < σ.d - 1 := Nat.lt_of_lt_of_eq k.2 (suppCard_erase σ.ε i₀ hi₀)
      have h_ne : σ.π ⟨k.1, Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)⟩ ≠ i₀ := by
        intro h_eq
        have := congrArg Fin.val (σ.hπ_inj h_eq)
        dsimp only at this
        omega
      simp only [h_ne, ↓reduceIte]
      exact σ.hπ_supp _ }

private lemma suppCard_insert {n : ℕ} (ε : Fin n → ℤ) (i_new : Fin n) (hi_zero : ε i_new = 0)
    (s_new : ℤ) (hs_nz : s_new ≠ 0) :
    suppCard (fun i => if i = i_new then s_new else ε i) = suppCard ε + 1 := by
  simp only [suppCard]
  have h_eq : (Finset.univ.filter fun i => (if i = i_new then s_new else ε i) ≠ 0) =
      insert i_new (Finset.univ.filter fun i => ε i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    split_ifs with h
    · subst h; simp [hs_nz]
    · simp [h]
  rw [h_eq, Finset.card_insert_of_notMem (by simp [hi_zero])]

private def extendSimplex {n M : ℕ} (hM : 1 ≤ M) (σ : TuckerSimplex n M)
    (i_new : Fin n) (hi_zero : σ.ε i_new = 0) (s_new : ℤ) (hs : s_new = 1 ∨ s_new = -1) :
    TuckerSimplex n M :=
  have hs_nz : s_new ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  { ε := fun i => if i = i_new then s_new else σ.ε i
    hε := fun i => by
      split_ifs
      · rcases hs with rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inl rfl
      · exact σ.hε i
    v₀ := σ.v₀
    hv₀_bound := σ.hv₀_bound
    hv₀_sign := fun i => by
      have hs' := σ.hv₀_sign i
      split_ifs with h
      · rw [h] at hs'
        have hv0 : σ.v₀ i_new = 0 := hs'.1 hi_zero
        refine ⟨fun h0 => absurd h0 hs_nz,
          fun _ => ⟨by rw [h]; omega, by rw [h]; omega⟩,
          fun _ => ⟨by rw [h]; omega, by rw [h]; omega⟩⟩
      · exact hs'
    π := fun k => if hk : k.1 < σ.d then σ.π ⟨k.1, hk⟩ else i_new
    hπ_inj := fun k₁ k₂ h => by
      have hk1 : k₁.1 ≤ σ.d := by
        have := Nat.lt_of_lt_of_eq k₁.2 (suppCard_insert σ.ε i_new hi_zero s_new hs_nz)
        dsimp only [TuckerSimplex.d] at *
        omega
      have hk2 : k₂.1 ≤ σ.d := by
        have := Nat.lt_of_lt_of_eq k₂.2 (suppCard_insert σ.ε i_new hi_zero s_new hs_nz)
        dsimp only [TuckerSimplex.d] at *
        omega
      by_cases h1 : k₁.1 < σ.d <;> by_cases h2 : k₂.1 < σ.d <;>
        simp only [h1, h2, ↓reduceDIte] at h
      · exact Fin.ext (by have := congrArg Fin.val (σ.hπ_inj h); exact this)
      · exfalso; exact σ.hπ_supp ⟨k₁.1, h1⟩ (by rw [h]; exact hi_zero)
      · exfalso; exact σ.hπ_supp ⟨k₂.1, h2⟩ (by rw [← h]; exact hi_zero)
      · exact Fin.ext (by omega)
    hπ_supp := fun k => by
      by_cases hk : k.1 < σ.d
      · simp only [hk, ↓reduceDIte]
        have h_ne : σ.π ⟨k.1, hk⟩ ≠ i_new :=
          fun h_eq => σ.hπ_supp ⟨k.1, hk⟩ (by rw [h_eq]; exact hi_zero)
        simp only [h_ne, ↓reduceIte]
        exact σ.hπ_supp _
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        exact hs_nz }

private lemma flipZero_vertex_lt {n M : ℕ} (σ : TuckerSimplex n M) (hd : 0 < σ.d)
    (h_int : (σ.ε (σ.π ⟨0, hd⟩) = 1 → σ.v₀ (σ.π ⟨0, hd⟩) + 1 < M) ∧
             (σ.ε (σ.π ⟨0, hd⟩) = -1 → -(M : ℤ) < σ.v₀ (σ.π ⟨0, hd⟩) - 1))
    (j : ℕ) (hj : j < σ.d) :
    (flipZero σ hd h_int).vertex ⟨j, by dsimp [TuckerSimplex.d, flipZero] at *; omega⟩ =
      σ.vertex ⟨j + 1, by dsimp [TuckerSimplex.d] at *; omega⟩ := by
  apply Subtype.ext; funext i
  have hj' : j < suppCard σ.ε := hj
  dsimp only [TuckerSimplex.vertex, flipZero, TuckerSimplex.d] at *
  have h_eq1 : (∃ k : Fin (suppCard σ.ε), k.1 < 1 ∧ σ.π k = i) ↔ σ.π ⟨0, hd⟩ = i := by
    constructor
    · rintro ⟨k, hk, rfl⟩; congr 1; exact Fin.ext (Nat.lt_one_iff.mp hk).symm
    · intro h; exact ⟨⟨0, hd⟩, Nat.one_pos, h⟩
  by_cases hi0 : σ.π ⟨0, hd⟩ = i
  · subst hi0
    have h_ex : ∃ k : Fin (suppCard σ.ε), k.1 < j + 1 ∧ σ.π k = σ.π ⟨0, hd⟩ :=
      ⟨⟨0, hd⟩, Nat.succ_pos j, rfl⟩
    have h_not : ¬ ∃ k : Fin (suppCard σ.ε),
        k.1 < j ∧ σ.π ⟨(k.1 + 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩ = σ.π ⟨0, hd⟩ := by
      rintro ⟨k, hk, h_eq⟩
      have h_mod := congrArg Fin.val (σ.hπ_inj h_eq)
      dsimp only at h_mod
      have hk_lt : k.1 + 1 < suppCard σ.ε := by omega
      rw [Nat.mod_eq_of_lt hk_lt] at h_mod
      omega
    simp only [h_eq1.mpr rfl, h_not, h_ex, ↓reduceIte, add_zero]
  · have h_not0 : ¬ (∃ k : Fin (suppCard σ.ε), k.1 < 1 ∧ σ.π k = i) := fun h => hi0 (h_eq1.mp h)
    simp only [h_not0, ↓reduceIte, add_zero]
    congr 1
    by_cases h_ex : ∃ k : Fin (suppCard σ.ε), k.1 < j + 1 ∧ σ.π k = i
    · have h_ex' : ∃ k : Fin (suppCard σ.ε),
          k.1 < j ∧ σ.π ⟨(k.1 + 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩ = i := by
        rcases h_ex with ⟨k, hk, rfl⟩
        have hk0 : k.1 ≠ 0 := fun h0 => hi0 (by congr 1; exact Fin.ext h0.symm)
        have hk_lt := k.2
        dsimp only [TuckerSimplex.d] at hj
        refine ⟨⟨k.1 - 1, by omega⟩, by change k.1 - 1 < j; omega, ?_⟩
        congr 1; ext; dsimp only
        rw [show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt k.2]
      simp only [h_ex, h_ex', ↓reduceIte]
    · have h_not' : ¬ ∃ k : Fin (suppCard σ.ε),
          k.1 < j ∧ σ.π ⟨(k.1 + 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩ = i := by
        rintro ⟨k, hk, h_eq⟩
        apply h_ex
        refine ⟨⟨(k.1 + 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩, ?_, h_eq⟩
        dsimp only
        have hk_lt : k.1 + 1 < suppCard σ.ε := by omega
        rw [Nat.mod_eq_of_lt hk_lt]
        omega
      simp only [h_ex, h_not', ↓reduceIte]

private lemma flipLast_vertex_pos {n M : ℕ} (σ : TuckerSimplex n M) (hd : 0 < σ.d)
    (h_nz : σ.v₀ (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) ≠ 0)
    (j : ℕ) (hj0 : 0 < j) (hj : j < σ.d + 1) :
    (flipLast σ hd h_nz).vertex ⟨j, by dsimp [TuckerSimplex.d, flipLast]; exact hj⟩ =
      σ.vertex ⟨j - 1, by omega⟩ := by
  apply Subtype.ext; funext i
  have hj' : j < suppCard σ.ε + 1 := hj
  dsimp only [TuckerSimplex.vertex, flipLast, TuckerSimplex.d] at *
  let i_last := σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩
  by_cases hil : i = i_last
  · subst hil
    have h_ex : ∃ k : Fin (suppCard σ.ε),
        k.1 < j ∧ σ.π ⟨(k.1 + suppCard σ.ε - 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩ = i_last := by
      refine ⟨⟨0, hd⟩, hj0, ?_⟩
      congr 1; ext; dsimp only
      rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hd Nat.one_pos)]
    have h_not : ¬ ∃ k : Fin (suppCard σ.ε), k.1 < j - 1 ∧ σ.π k = i_last := by
      rintro ⟨k, hk, h_eq⟩
      have := congrArg Fin.val (σ.hπ_inj h_eq)
      dsimp only [TuckerSimplex.d] at this hj
      have := k.2
      omega
    simp only [i_last, ↓reduceIte, h_ex, h_not]
    ring
  · have hil' : i ≠ σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩ := hil
    simp only [hil', ↓reduceIte]
    congr 1
    by_cases h_ex : ∃ k : Fin (suppCard σ.ε), k.1 < j - 1 ∧ σ.π k = i
    · have h_ex' : ∃ k : Fin (suppCard σ.ε),
          k.1 < j ∧ σ.π ⟨(k.1 + suppCard σ.ε - 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩ = i := by
        rcases h_ex with ⟨k, hk, rfl⟩
        refine ⟨⟨k.1 + 1, by omega⟩, by change k.1 + 1 < j; omega, ?_⟩
        congr 1; ext; dsimp only
        rw [show k.1 + 1 + suppCard σ.ε - 1 = suppCard σ.ε + k.1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [h_ex, h_ex', ↓reduceIte]
    · have h_not' : ¬ ∃ k : Fin (suppCard σ.ε),
          k.1 < j ∧ σ.π ⟨(k.1 + suppCard σ.ε - 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩ = i := by
        rintro ⟨k, hk, h_eq⟩
        have hk0 : k.1 ≠ 0 := by
          intro h0
          apply hil; rw [← h_eq, h0]
          congr 1; ext; dsimp only
          rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hd Nat.one_pos)]
        apply h_ex
        have hk_lt : k.1 < suppCard σ.ε := k.2
        refine ⟨⟨k.1 - 1, by omega⟩, by change k.1 - 1 < j - 1; omega, ?_⟩
        rw [← h_eq]
        congr 1; ext; dsimp only
        rw [show k.1 + suppCard σ.ε - 1 = suppCard σ.ε + (k.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      simp only [h_ex, h_not', ↓reduceIte]

private lemma flipMid_vertex_ne {n M : ℕ} (σ : TuckerSimplex n M) (j : Fin (σ.d + 1))
    (hj0 : 0 < j.1) (hjd : j.1 < σ.d) (k : Fin (σ.d + 1)) (hkj : k ≠ j) :
    (flipMid σ j hj0 hjd).vertex ⟨k.1, by dsimp [TuckerSimplex.d, flipMid]; exact k.2⟩ =
      σ.vertex k := by
  apply Subtype.ext; funext i
  dsimp only [TuckerSimplex.vertex, flipMid]
  congr 1
  have h_iff : (∃ m : Fin σ.d, m.1 < k.1 ∧
      σ.π (Equiv.swap ⟨j.1 - 1, by dsimp [TuckerSimplex.d] at *; omega⟩ ⟨j.1, hjd⟩ m) = i) ↔
      (∃ m : Fin σ.d, m.1 < k.1 ∧ σ.π m = i) := by
    have hkj_val : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
    have hj_lt : j.1 < σ.d := hjd
    dsimp [TuckerSimplex.d] at hj_lt
    constructor <;> rintro ⟨m, hm, hπ⟩
    · have hm_lt := m.2
      dsimp [TuckerSimplex.d] at hm_lt
      refine ⟨Equiv.swap _ _ m, ?_, hπ⟩
      by_cases h1 : m = ⟨j.1 - 1, by dsimp [TuckerSimplex.d] at *; omega⟩
      · rw [h1]; simp only [Equiv.swap_apply_left]
        have h1' : m.1 = j.1 - 1 := congrArg Fin.val h1
        omega
      · by_cases h2 : m = ⟨j.1, hjd⟩
        · rw [h2]; simp only [Equiv.swap_apply_right]
          have h2' : m.1 = j.1 := congrArg Fin.val h2
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hm
    · have hm_lt := m.2
      dsimp [TuckerSimplex.d] at hm_lt
      refine ⟨Equiv.swap ⟨j.1 - 1, by dsimp [TuckerSimplex.d] at *; omega⟩ ⟨j.1, hjd⟩ m, ?_, ?_⟩
      · by_cases h1 : m = ⟨j.1 - 1, by dsimp [TuckerSimplex.d] at *; omega⟩
        · rw [h1]; simp only [Equiv.swap_apply_left]
          have h1' : m.1 = j.1 - 1 := congrArg Fin.val h1
          omega
        · by_cases h2 : m = ⟨j.1, hjd⟩
          · rw [h2]; simp only [Equiv.swap_apply_right]
            have h2' : m.1 = j.1 := congrArg Fin.val h2
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hm
      · rw [Equiv.swap_apply_self]; exact hπ
  simp only [h_iff]

private lemma dropLast_vertex {n M : ℕ} (σ : TuckerSimplex n M) (hd : 0 < σ.d)
    (h_zero : σ.v₀ (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) = 0)
    (j : ℕ) (hj : j < σ.d) :
    (dropLast σ hd h_zero).vertex ⟨j, by
      dsimp [TuckerSimplex.d, dropLast] at *
      rw [suppCard_erase _ _ (σ.hπ_supp _)]
      exact Nat.lt_of_lt_of_le hj (by omega)⟩ = σ.vertex ⟨j, by dsimp [TuckerSimplex.d] at *; omega⟩ := by
  apply Subtype.ext; funext i
  dsimp only [TuckerSimplex.vertex, dropLast, TuckerSimplex.d] at *
  congr 1
  by_cases hi : i = σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩
  · subst hi
    have h1 : ¬ ∃ k : Fin (suppCard (fun i => if i = σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩
        then 0 else σ.ε i)),
        k.1 < j ∧ σ.π ⟨k.1, by
          have hk := Nat.lt_of_lt_of_eq k.2 (suppCard_erase _ _ (σ.hπ_supp _))
          exact Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)⟩ =
          σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
      rintro ⟨k, hk, h_eq⟩
      have := congrArg Fin.val (σ.hπ_inj h_eq)
      dsimp only at this
      have hk' : k.1 < suppCard σ.ε - 1 := Nat.lt_of_lt_of_eq k.2 (suppCard_erase _ _ (σ.hπ_supp _))
      omega
    have h2 : ¬ ∃ k : Fin (suppCard σ.ε), k.1 < j ∧
        σ.π k = σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
      rintro ⟨k, hk, h_eq⟩
      have := congrArg Fin.val (σ.hπ_inj h_eq)
      dsimp only [TuckerSimplex.d] at this hj
      have := k.2
      omega
    simp only [h1, h2, ↓reduceIte]
  · have h_iff : (∃ k : Fin (suppCard (fun i => if i = σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩
        then 0 else σ.ε i)),
        k.1 < j ∧ σ.π ⟨k.1, by
          have hk := Nat.lt_of_lt_of_eq k.2 (suppCard_erase _ _ (σ.hπ_supp _))
          exact Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)⟩ = i) ↔
        (∃ k : Fin σ.d, k.1 < j ∧ σ.π k = i) := by
      constructor
      · rintro ⟨k, hk, h_eq⟩
        exact ⟨⟨k.1, by
          have := Nat.lt_of_lt_of_eq k.2 (suppCard_erase _ _ (σ.hπ_supp _)); omega⟩,
          hk, h_eq⟩
      · rintro ⟨k, hk, h_eq⟩
        have hk_lt : k.1 < σ.d - 1 := by omega
        exact ⟨⟨k.1, Nat.lt_of_lt_of_eq hk_lt (suppCard_erase _ _ (σ.hπ_supp _)).symm⟩,
          hk, h_eq⟩
    simp only [h_iff, hi, ↓reduceIte]

private lemma extendSimplex_vertex_le {n M : ℕ} (hM : 1 ≤ M) (σ : TuckerSimplex n M)
    (i_new : Fin n) (hi_zero : σ.ε i_new = 0) (s_new : ℤ) (hs : s_new = 1 ∨ s_new = -1)
    (j : ℕ) (hj : j ≤ σ.d) :
    (extendSimplex hM σ i_new hi_zero s_new hs).vertex ⟨j, by
      dsimp [TuckerSimplex.d, extendSimplex] at *
      rw [suppCard_insert _ _ hi_zero s_new (by rcases hs with rfl | rfl <;> norm_num)]
      omega⟩ = σ.vertex ⟨j, by dsimp [TuckerSimplex.d] at *; omega⟩ := by
  apply Subtype.ext; funext i
  have hj' : j ≤ suppCard σ.ε := hj
  dsimp only [TuckerSimplex.vertex, extendSimplex, TuckerSimplex.d] at *
  congr 1
  by_cases hi : i = i_new
  · rw [hi]
    have h1 : ¬ ∃ k : Fin (suppCard (fun i => if i = i_new then s_new else σ.ε i)),
        k.1 < j ∧ (if hk : k.1 < suppCard σ.ε then σ.π ⟨k.1, hk⟩ else i_new) = i_new := by
      rintro ⟨k, hk, h_eq⟩
      split_ifs at h_eq with hk'
      · exact σ.hπ_supp ⟨k.1, hk'⟩ (by rw [h_eq]; exact hi_zero)
      · omega
    have h2 : ¬ ∃ k : Fin (suppCard σ.ε), k.1 < j ∧ σ.π k = i_new := by
      rintro ⟨k, hk, h_eq⟩; exact σ.hπ_supp k (by rw [h_eq]; exact hi_zero)
    simp only [h1, h2, ↓reduceIte]
  · have h_iff : (∃ k : Fin (suppCard (fun i => if i = i_new then s_new else σ.ε i)),
        k.1 < j ∧ (if hk : k.1 < suppCard σ.ε then σ.π ⟨k.1, hk⟩ else i_new) = i) ↔
        (∃ k : Fin (suppCard σ.ε), k.1 < j ∧ σ.π k = i) := by
      constructor
      · rintro ⟨k, hk, h_eq⟩
        split_ifs at h_eq with hk'
        · exact ⟨⟨k.1, hk'⟩, hk, h_eq⟩
        · exact absurd h_eq.symm hi
      · rintro ⟨k, hk, h_eq⟩
        refine ⟨⟨k.1, Nat.lt_of_lt_of_eq (by omega)
          (suppCard_insert _ _ hi_zero s_new (by rcases hs with rfl | rfl <;> norm_num)).symm⟩,
          hk, ?_⟩
        simp only [k.2, ↓reduceDIte]
        exact h_eq
    simp only [h_iff, hi, ↓reduceIte]

private lemma fintype_card_even_of_fixed_point_free_involution {α : Type*} [Fintype α]
    (f : α → α) (hf_inv : ∀ x, f (f x) = x) (hf_ne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  induction h : Fintype.card α using Nat.strong_induction_on generalizing α with
  | ind m ih =>
    rcases m with _ | _ | m'
    · exact ⟨0, rfl⟩
    · exfalso
      have h1 : Fintype.card α = 1 := h
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp (h1 ▸ Nat.one_pos)
      have h_eq : ∀ y : α, y = x := fun y =>
        Fintype.card_le_one_iff_subsingleton.mp (h1 ▸ le_rfl) |>.elim y x
      exact hf_ne x (h_eq (f x))
    · have h_pos : 0 < Fintype.card α := by omega
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp h_pos
      let β := { y : α // y ≠ x ∧ y ≠ f x }
      have h_f_mem : ∀ y : β, f y.1 ≠ x ∧ f y.1 ≠ f x := by
        intro y
        refine ⟨fun hfx => y.2.2 ?_, fun hfx => y.2.1 ?_⟩
        · have h1 := congrArg f hfx
          rw [hf_inv] at h1
          exact h1
        · exact Function.Injective.eq_iff (fun a b hab => by rw [← hf_inv a, ← hf_inv b, hab]) |>.mp hfx
      let f' : β → β := fun y => ⟨f y.1, h_f_mem y⟩
      have hf'_inv : ∀ y, f' (f' y) = y := fun y => Subtype.ext (hf_inv y.1)
      have hf'_ne : ∀ y, f' y ≠ y := fun y hy => hf_ne y.1 (congrArg Subtype.val hy)
      have h_card_β : Fintype.card β + 2 = Fintype.card α := by
        have h_compl : Fintype.card { y : α // ¬ (y ≠ x ∧ y ≠ f x) } = 2 := by
          have h_eq_set : (Finset.univ.filter fun y : α => ¬ (y ≠ x ∧ y ≠ f x)) = {x, f x} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
              not_not, Finset.mem_insert, Finset.mem_singleton]
          rw [Fintype.card_subtype, h_eq_set, Finset.card_pair (hf_ne x).symm]
        have h_sum := Fintype.card_subtype_compl (fun y : α => y ≠ x ∧ y ≠ f x)
        dsimp only [β]
        omega
      have h_lt : Fintype.card β < m' + 2 := by omega
      have h_even := ih (Fintype.card β) h_lt f' hf'_inv hf'_ne rfl
      rcases h_even with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      omega

open Classical in
private lemma fintype_card_odd_of_unique_half {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Bool → Prop)
    (a₀ : α) (ha₀_f : ¬ p a₀ false) (ha₀_t : p a₀ true)
    (h_other : ∀ a : α, a ≠ a₀ → (p a false ↔ p a true)) :
    Odd (Fintype.card { x : α × Bool // p x.1 x.2 }) := by
  have h_split : Fintype.card { x : α × Bool // p x.1 x.2 } =
      1 + 2 * (Finset.univ.filter (fun a : α => a ≠ a₀ ∧ p a false)).card := by
    let S := (Finset.univ : Finset (α × Bool)).filter (fun x => p x.1 x.2)
    have h_card : Fintype.card { x : α × Bool // p x.1 x.2 } = S.card := by
      rw [Fintype.card_subtype]
    rw [h_card]
    let A := (Finset.univ.filter (fun a : α => a ≠ a₀ ∧ p a false))
    have h_eq : S = insert (a₀, true) (A.biUnion fun a => {(a, false), (a, true)}) := by
      ext ⟨a, b⟩
      simp only [S, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_biUnion, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hp
        by_cases ha : a = a₀
        · subst ha
          cases b
          · exact absurd hp ha₀_f
          · exact Or.inl ⟨rfl, rfl⟩
        · right
          refine ⟨a, ⟨ha, ?_⟩, ?_⟩
          · cases b
            · exact hp
            · exact (h_other a ha).mpr hp
          · cases b <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨a', ⟨ha', hp'⟩, (⟨ha1, rfl⟩ | ⟨ha2, rfl⟩)⟩)
        · exact ha₀_t
        · exact ha1 ▸ hp'
        · exact ha2 ▸ (h_other a' ha').mp hp'
    have h_not_mem : (a₀, true) ∉ A.biUnion fun a => {(a, false), (a, true)} := by
      simp only [A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro ⟨a, ⟨ha, _⟩, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact ha rfl
    have h_disj : (A : Set α).PairwiseDisjoint (fun a => ({(a, false), (a, true)} : Finset (α × Bool))) := by
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx hy
      rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hy with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hne h
    rw [h_eq, Finset.card_insert_of_notMem h_not_mem, Finset.card_biUnion h_disj]
    have h_sum : ∑ a ∈ A, ({(a, false), (a, true)} : Finset (α × Bool)).card = 2 * A.card := by
      have h2 : ∀ a ∈ A, ({(a, false), (a, true)} : Finset (α × Bool)).card = 2 := fun a _ =>
        Finset.card_pair (by simp)
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h_sum, add_comm]
  rw [h_split]
  exact ⟨(Finset.univ.filter (fun a : α => a ≠ a₀ ∧ p a false)).card, by ring⟩

private lemma suppCard_le {n : ℕ} (ε : Fin n → ℤ) : suppCard ε ≤ n := by
  simpa [suppCard] using (Finset.univ.filter (fun i : Fin n => ε i ≠ 0)).card_le_univ

private lemma tuckerSimplex_finite (n M : ℕ) : Finite (TuckerSimplex n M) := by
  let T := (Fin n → Set.Icc (-1 : ℤ) 1) × (Fin n → Set.Icc (-(M : ℤ)) M) ×
    (Σ d : Fin (n + 1), Fin d → Fin n)
  have h_fin_T : Finite T := by
    have : Finite (Set.Icc (-1 : ℤ) 1) := Set.finite_Icc (-1 : ℤ) 1
    have : Finite (Set.Icc (-(M : ℤ)) M) := Set.finite_Icc (-(M : ℤ)) M
    infer_instance
  let f : TuckerSimplex n M → T := fun σ =>
    (fun i => ⟨σ.ε i, by rcases σ.hε i with h | h | h <;> simp [h]⟩,
     fun i => ⟨σ.v₀ i, σ.hv₀_bound i⟩,
     ⟨⟨suppCard σ.ε, Nat.lt_succ_of_le (suppCard_le σ.ε)⟩, σ.π⟩)
  refine Finite.of_injective f fun σ₁ σ₂ h => ?_
  have hε : σ₁.ε = σ₂.ε := by
    ext i
    exact congrArg (fun x => (x.1 i).1) h
  have hv₀ : σ₁.v₀ = σ₂.v₀ := by
    ext i
    exact congrArg (fun x => (x.2.1 i).1) h
  cases σ₁; cases σ₂
  simp only at hε hv₀
  subst hε hv₀
  congr 1
  have hπ := congrArg (fun x => x.2.2) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp hπ).2

private lemma tuckerSimplex_ext {n M : ℕ} {σ₁ σ₂ : TuckerSimplex n M}
    (hε : σ₁.ε = σ₂.ε) (hv₀ : σ₁.v₀ = σ₂.v₀)
    (hπ : ∀ k : Fin σ₁.d, σ₁.π k = σ₂.π ⟨k.1, hε ▸ k.2⟩) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂
  simp only at hε hv₀
  subst hε hv₀
  congr 1
  funext k
  exact hπ k

private lemma flipLast_flipZero {n M : ℕ} (σ : TuckerSimplex n M) (hd : 0 < σ.d)
    (h_int : (σ.ε (σ.π ⟨0, hd⟩) = 1 → σ.v₀ (σ.π ⟨0, hd⟩) + 1 < M) ∧
             (σ.ε (σ.π ⟨0, hd⟩) = -1 → -(M : ℤ) < σ.v₀ (σ.π ⟨0, hd⟩) - 1))
    (h_nz : (flipZero σ hd h_int).v₀ ((flipZero σ hd h_int).π
      ⟨(flipZero σ hd h_int).d - 1, Nat.sub_lt hd Nat.one_pos⟩) ≠ 0) :
    flipLast (flipZero σ hd h_int) hd h_nz = σ := by
  refine tuckerSimplex_ext rfl ?_ ?_
  · funext i
    dsimp only [flipLast, flipZero, TuckerSimplex.vertex, TuckerSimplex.d]
    have h_mod : (suppCard σ.ε - 1 + 1) % suppCard σ.ε = 0 := by
      rw [Nat.sub_add_cancel hd, Nat.mod_self]
    have h_last : σ.π ⟨(suppCard σ.ε - 1 + 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩ = σ.π ⟨0, hd⟩ := by
      congr 1; exact Fin.ext h_mod
    rw [h_last]
    have h_ex : (∃ k : Fin (suppCard σ.ε), k.1 < 1 ∧ σ.π k = i) ↔ σ.π ⟨0, hd⟩ = i := by
      constructor
      · rintro ⟨k, hk, rfl⟩; congr 1; exact Fin.ext (Nat.lt_one_iff.mp hk).symm
      · intro h; exact ⟨⟨0, hd⟩, Nat.one_pos, h⟩
    by_cases hi : i = σ.π ⟨0, hd⟩
    · subst hi; simp only [↓reduceIte, h_ex.mpr rfl]; ring
    · have h_not : ¬ (∃ k : Fin (suppCard σ.ε), k.1 < 1 ∧ σ.π k = i) := fun h => hi (h_ex.mp h).symm
      simp only [hi, ↓reduceIte, h_not, add_zero]
  · intro k
    dsimp only [flipLast, flipZero, TuckerSimplex.d]
    congr 1; ext; dsimp only
    have hk := k.2
    dsimp only [TuckerSimplex.d, flipLast, flipZero] at hk
    by_cases hk0 : k.1 = 0
    · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hd Nat.one_pos),
        Nat.sub_add_cancel hd, Nat.mod_self]
    · rw [show k.1 + suppCard σ.ε - 1 = suppCard σ.ε + (k.1 - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (show k.1 - 1 < suppCard σ.ε by omega),
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), Nat.mod_eq_of_lt hk]

private lemma flipZero_flipLast {n M : ℕ} (σ : TuckerSimplex n M) (hd : 0 < σ.d)
    (h_nz : σ.v₀ (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) ≠ 0)
    (h_int : ((flipLast σ hd h_nz).ε ((flipLast σ hd h_nz).π ⟨0, hd⟩) = 1 →
      (flipLast σ hd h_nz).v₀ ((flipLast σ hd h_nz).π ⟨0, hd⟩) + 1 < M) ∧
      ((flipLast σ hd h_nz).ε ((flipLast σ hd h_nz).π ⟨0, hd⟩) = -1 →
      -(M : ℤ) < (flipLast σ hd h_nz).v₀ ((flipLast σ hd h_nz).π ⟨0, hd⟩) - 1)) :
    flipZero (flipLast σ hd h_nz) hd h_int = σ := by
  refine tuckerSimplex_ext rfl ?_ ?_
  · funext i
    dsimp only [flipZero, flipLast, TuckerSimplex.vertex, TuckerSimplex.d]
    have h_mod : (0 + suppCard σ.ε - 1) % suppCard σ.ε = suppCard σ.ε - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hd Nat.one_pos)]
    have h_ex : (∃ k : Fin (suppCard σ.ε),
        k.1 < 1 ∧ σ.π ⟨(k.1 + suppCard σ.ε - 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩ = i) ↔
        i = σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
      constructor
      · rintro ⟨k, hk, h_eq⟩
        have hk0 : k.1 = 0 := Nat.lt_one_iff.mp hk
        rw [← h_eq]; congr 1; ext; dsimp only; rw [hk0, h_mod]
      · intro h; refine ⟨⟨0, hd⟩, Nat.one_pos, ?_⟩
        rw [h]; congr 1; ext; dsimp only; exact h_mod
    by_cases hi : i = σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩
    · subst hi; simp only [h_ex.mpr rfl, ↓reduceIte]; ring
    · simp only [hi, ↓reduceIte, h_ex, add_zero]
  · intro k
    dsimp only [flipZero, flipLast, TuckerSimplex.d]
    congr 1; ext; dsimp only
    have hk := k.2
    dsimp only [TuckerSimplex.d, flipZero, flipLast] at hk
    by_cases hkl : k.1 + 1 = suppCard σ.ε
    · rw [hkl, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hd Nat.one_pos)]
      exact (by omega : suppCard σ.ε - 1 = k.1)
    · have h_lt1 : k.1 + 1 < suppCard σ.ε := by omega
      rw [Nat.mod_eq_of_lt h_lt1,
        show k.1 + 1 + suppCard σ.ε - 1 = suppCard σ.ε + k.1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hk]

private lemma flipMid_flipMid {n M : ℕ} (σ : TuckerSimplex n M) (j : Fin (σ.d + 1))
    (hj0 : 0 < j.1) (hjd : j.1 < σ.d) :
    flipMid (flipMid σ j hj0 hjd) ⟨j.1, by dsimp [TuckerSimplex.d, flipMid]; exact j.2⟩
      hj0 (by dsimp [TuckerSimplex.d, flipMid]; exact hjd) = σ := by
  refine tuckerSimplex_ext rfl rfl ?_
  intro k
  dsimp only [flipMid]
  congr 1
  exact Equiv.swap_apply_self _ _ k

private lemma dropLast_extendSimplex {n M : ℕ} (hM : 1 ≤ M) (σ : TuckerSimplex n M)
    (i_new : Fin n) (hi_zero : σ.ε i_new = 0) (s_new : ℤ) (hs : s_new = 1 ∨ s_new = -1)
    (hd : 0 < (extendSimplex hM σ i_new hi_zero s_new hs).d)
    (h_zero : (extendSimplex hM σ i_new hi_zero s_new hs).v₀
      ((extendSimplex hM σ i_new hi_zero s_new hs).π
        ⟨(extendSimplex hM σ i_new hi_zero s_new hs).d - 1, Nat.sub_lt hd Nat.one_pos⟩) = 0) :
    dropLast (extendSimplex hM σ i_new hi_zero s_new hs) hd h_zero = σ := by
  have hε_eq : (dropLast (extendSimplex hM σ i_new hi_zero s_new hs) hd h_zero).ε = σ.ε := by
    funext i
    dsimp only [dropLast, extendSimplex, TuckerSimplex.d]
    have h_card : suppCard (fun i => if i = i_new then s_new else σ.ε i) = suppCard σ.ε + 1 :=
      suppCard_insert _ _ hi_zero s_new (by rcases hs with rfl | rfl <;> norm_num)
    have h_last : (if h : suppCard (fun i => if i = i_new then s_new else σ.ε i) - 1 < suppCard σ.ε
        then σ.π ⟨_, h⟩ else i_new) = i_new := by
      split_ifs with h
      · omega
      · rfl
    simp only [h_last]
    by_cases hi : i = i_new
    · subst hi; simp only [↓reduceIte, hi_zero]
    · simp only [hi, ↓reduceIte]
  refine tuckerSimplex_ext hε_eq rfl ?_
  intro k
  have h_card_ext : (dropLast (extendSimplex hM σ i_new hi_zero s_new hs) hd h_zero).d = σ.d :=
    congrArg suppCard hε_eq
  have hk_lt : k.1 < suppCard σ.ε := Nat.lt_of_lt_of_eq k.2 h_card_ext
  dsimp only [dropLast, extendSimplex, TuckerSimplex.d]
  simp only [hk_lt, ↓reduceDIte]

private lemma extendSimplex_dropLast {n M : ℕ} (hM : 1 ≤ M) (σ : TuckerSimplex n M) (hd : 0 < σ.d)
    (h_zero : σ.v₀ (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) = 0)
    (hi_zero : (dropLast σ hd h_zero).ε (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) = 0)
    (hs : σ.ε (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) = 1 ∨
      σ.ε (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) = -1) :
    extendSimplex hM (dropLast σ hd h_zero) (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩)
      hi_zero (σ.ε (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩)) hs = σ := by
  have hε_eq : (extendSimplex hM (dropLast σ hd h_zero)
      (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) hi_zero
      (σ.ε (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩)) hs).ε = σ.ε := by
    funext i
    dsimp only [extendSimplex, dropLast]
    by_cases hi : i = σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩
    · subst hi; simp only [↓reduceIte]
    · simp only [hi, ↓reduceIte]
  refine tuckerSimplex_ext hε_eq rfl ?_
  intro k
  have h_card_ext : (extendSimplex hM (dropLast σ hd h_zero)
      (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) hi_zero
      (σ.ε (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩)) hs).d = σ.d :=
    congrArg suppCard hε_eq
  have hk_lt : k.1 < suppCard σ.ε := Nat.lt_of_lt_of_eq k.2 h_card_ext
  dsimp only [extendSimplex, dropLast, TuckerSimplex.d]
  have h_card : suppCard (fun i => if i = σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩
      then 0 else σ.ε i) = suppCard σ.ε - 1 :=
    suppCard_erase _ _ (σ.hπ_supp _)
  by_cases hk : k.1 < suppCard (fun i => if i = σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩
      then 0 else σ.ε i)
  · simp only [hk, ↓reduceDIte]
  · simp only [hk, ↓reduceDIte]
    have hk_eq : k.1 = suppCard σ.ε - 1 := by omega
    congr 1; exact Fin.ext hk_eq.symm

section TuckerProof

private def expLbl {n M : ℕ} (σ : TuckerSimplex n M) (i : Fin n) : ℤ :=
  σ.ε i * ((i.1 : ℤ) + 1)

private lemma expLbl_inj {n M : ℕ} (σ : TuckerSimplex n M) (i₁ i₂ : Fin n)
    (h₁ : σ.ε i₁ ≠ 0) (h₂ : σ.ε i₂ ≠ 0) (heq : expLbl σ i₁ = expLbl σ i₂) : i₁ = i₂ := by
  have habs : (expLbl σ i₁).natAbs = (expLbl σ i₂).natAbs := congrArg Int.natAbs heq
  dsimp only [expLbl] at habs
  have hε₁ : (σ.ε i₁).natAbs = 1 := by rcases σ.hε i₁ with h | h | h <;> simp_all
  have hε₂ : (σ.ε i₂).natAbs = 1 := by rcases σ.hε i₂ with h | h | h <;> simp_all
  rw [Int.natAbs_mul, Int.natAbs_mul, hε₁, hε₂, one_mul, one_mul] at habs
  have h1' : ((i₁.1 : ℤ) + 1).natAbs = i₁.1 + 1 := by omega
  have h2' : ((i₂.1 : ℤ) + 1).natAbs = i₂.1 + 1 := by omega
  rw [h1', h2'] at habs
  exact Fin.ext (by omega)

private lemma expLbl_negSimplex {n M : ℕ} (σ : TuckerSimplex n M) (i : Fin n) :
    expLbl (negSimplex σ) i = -expLbl σ i := by
  dsimp only [expLbl, negSimplex, Pi.neg_apply]; ring

private def Happy {n M : ℕ} (lam : GridPt n M → ℤ) (σ : TuckerSimplex n M) : Prop :=
  ∀ i : Fin n, σ.ε i ≠ 0 → ∃ j : Fin (σ.d + 1), lam (σ.vertex j) = expLbl σ i

private def IsGoodRemoval {n M : ℕ} (lam : GridPt n M → ℤ)
    (σ : TuckerSimplex n M) (j : Fin (σ.d + 1)) : Prop :=
  ∀ i : Fin n, σ.ε i ≠ 0 → ∃ k : Fin (σ.d + 1), k ≠ j ∧ lam (σ.vertex k) = expLbl σ i

private lemma suppCard_zero_fn (n : ℕ) : suppCard (fun _ : Fin n => (0 : ℤ)) = 0 := by
  simp [suppCard]

private def startSimplex (n M : ℕ) : TuckerSimplex n M where
  ε := fun _ => 0
  hε := fun _ => Or.inr (Or.inl rfl)
  v₀ := fun _ => 0
  hv₀_bound := fun _ => ⟨by omega, by omega⟩
  hv₀_sign := fun _ => ⟨fun _ => rfl, fun h => by simp at h, fun h => by simp at h⟩
  π := fun k => Fin.elim0 ⟨k.1, Nat.lt_of_lt_of_eq k.2 (suppCard_zero_fn n)⟩
  hπ_inj := fun {k₁} => Fin.elim0 ⟨k₁.1, Nat.lt_of_lt_of_eq k₁.2 (suppCard_zero_fn n)⟩
  hπ_supp := fun k => Fin.elim0 ⟨k.1, Nat.lt_of_lt_of_eq k.2 (suppCard_zero_fn n)⟩

private lemma startSimplex_d (n M : ℕ) : (startSimplex n M).d = 0 :=
  suppCard_zero_fn n

private lemma startSimplex_happy {n M : ℕ} (lam : GridPt n M → ℤ) :
    Happy lam (startSimplex n M) :=
  fun _ hi => absurd rfl hi

private lemma eq_startSimplex_of_d_zero {n M : ℕ} (σ : TuckerSimplex n M) (hd0 : σ.d = 0) :
    σ = startSimplex n M := by
  have hε : σ.ε = (startSimplex n M).ε := by
    funext i
    by_contra hne
    have hi_mem : i ∈ Finset.univ.filter (fun i => σ.ε i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hpos : 0 < suppCard σ.ε := Finset.card_pos.mpr ⟨i, hi_mem⟩
    dsimp [TuckerSimplex.d] at hd0
    omega
  have hv₀ : σ.v₀ = (startSimplex n M).v₀ := by
    funext i
    have hi0 : σ.ε i = 0 := by rw [hε]; rfl
    exact (σ.hv₀_sign i).1 hi0
  refine tuckerSimplex_ext hε hv₀ fun k => ?_
  exact absurd (Nat.lt_of_lt_of_eq k.2 hd0) (Nat.not_lt_zero k.1)

private lemma pi_surj {n M : ℕ} (σ : TuckerSimplex n M) (i : Fin n) (hi : σ.ε i ≠ 0) :
    ∃ k : Fin σ.d, σ.π k = i := by
  let g : Fin σ.d → { j : Fin n // σ.ε j ≠ 0 } := fun k => ⟨σ.π k, σ.hπ_supp k⟩
  have hg_inj : Function.Injective g := fun k₁ k₂ h => σ.hπ_inj (congrArg Subtype.val h)
  have h_card : Fintype.card (Fin σ.d) = Fintype.card { j : Fin n // σ.ε j ≠ 0 } := by
    rw [Fintype.card_fin, Fintype.card_subtype]; rfl
  have hg_surj : Function.Surjective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, h_card⟩ |>.2
  rcases hg_surj ⟨i, hi⟩ with ⟨k, hk⟩
  exact ⟨k, congrArg Subtype.val hk⟩

open Classical in
private lemma happy_good_dichotomy {n M : ℕ} (lam : GridPt n M → ℤ)
    (σ : TuckerSimplex n M) (hσ : Happy lam σ) :
    (∃ j₁ j₂ : Fin (σ.d + 1), j₁ < j₂ ∧
      (∀ m : Fin (σ.d + 1), ∃ i : Fin n, σ.ε i ≠ 0 ∧ lam (σ.vertex m) = expLbl σ i) ∧
      (∀ j, IsGoodRemoval lam σ j ↔ j = j₁ ∨ j = j₂)) ∨
    (∃ j₀ : Fin (σ.d + 1), (∀ i, σ.ε i ≠ 0 → lam (σ.vertex j₀) ≠ expLbl σ i) ∧
      (∀ j, IsGoodRemoval lam σ j ↔ j = j₀)) := by
  have hf_ex : ∀ k : Fin σ.d, ∃ j : Fin (σ.d + 1), lam (σ.vertex j) = expLbl σ (σ.π k) :=
    fun k => hσ (σ.π k) (σ.hπ_supp k)
  let f : Fin σ.d → Fin (σ.d + 1) := fun k => (hf_ex k).choose
  have hf_spec : ∀ k : Fin σ.d, lam (σ.vertex (f k)) = expLbl σ (σ.π k) :=
    fun k => (hf_ex k).choose_spec
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hfk
    have heq : expLbl σ (σ.π k₁) = expLbl σ (σ.π k₂) := by
      rw [← hf_spec k₁, ← hf_spec k₂, hfk]
    exact σ.hπ_inj (expLbl_inj σ _ _ (σ.hπ_supp k₁) (σ.hπ_supp k₂) heq)
  have h_diff_card : (Finset.univ \ Finset.univ.image f).card = 1 := by
    have hsub : Finset.univ.image f ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.card_eq_one.mp h_diff_card with ⟨j₀, hj₀_eq⟩
  have hj₀_not : j₀ ∉ Finset.univ.image f := by
    have hmem : j₀ ∈ Finset.univ \ Finset.univ.image f := by
      rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
    exact (Finset.mem_sdiff.mp hmem).2
  have h_other_mem : ∀ j : Fin (σ.d + 1), j ≠ j₀ → ∃ k : Fin σ.d, f k = j := by
    intro j hne
    have hj_mem : j ∈ Finset.univ.image f := by
      by_contra hnot
      have hmem : j ∈ Finset.univ \ Finset.univ.image f :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩
      rw [hj₀_eq, Finset.mem_singleton] at hmem
      exact hne hmem
    rcases Finset.mem_image.mp hj_mem with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  by_cases h_in : ∃ k₀ : Fin σ.d, lam (σ.vertex j₀) = expLbl σ (σ.π k₀)
  · left
    rcases h_in with ⟨k₀, hk₀⟩
    have hne_fk₀ : f k₀ ≠ j₀ :=
      fun h => hj₀_not (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ k₀))
    have h_all_exp : ∀ m : Fin (σ.d + 1), ∃ i : Fin n, σ.ε i ≠ 0 ∧ lam (σ.vertex m) = expLbl σ i := by
      intro m
      by_cases hm : m = j₀
      · subst hm; exact ⟨σ.π k₀, σ.hπ_supp k₀, hk₀⟩
      · rcases h_other_mem m hm with ⟨k, rfl⟩
        exact ⟨σ.π k, σ.hπ_supp k, hf_spec k⟩
    have h_good : ∀ j : Fin (σ.d + 1), IsGoodRemoval lam σ j ↔ j = f k₀ ∨ j = j₀ := by
      intro j
      constructor
      · intro hj_good
        by_contra hnot
        push Not at hnot
        rcases h_other_mem j hnot.2 with ⟨k, rfl⟩
        have hkk₀ : k ≠ k₀ := fun h => hnot.1 (congrArg f h)
        rcases hj_good (σ.π k) (σ.hπ_supp k) with ⟨j', hj'ne, hj'eq⟩
        by_cases hj'0 : j' = j₀
        · rw [hj'0, hk₀] at hj'eq
          exact hkk₀ (σ.hπ_inj (expLbl_inj σ _ _ (σ.hπ_supp k₀) (σ.hπ_supp k) hj'eq)).symm
        · rcases h_other_mem j' hj'0 with ⟨k', rfl⟩
          rw [hf_spec k'] at hj'eq
          have hk'k : k' = k := σ.hπ_inj (expLbl_inj σ _ _ (σ.hπ_supp k') (σ.hπ_supp k) hj'eq)
          exact hj'ne (congrArg f hk'k)
      · rintro (rfl | rfl) i hi
        · rcases pi_surj σ i hi with ⟨k, rfl⟩
          by_cases hkk₀ : k = k₀
          · subst hkk₀; exact ⟨j₀, hne_fk₀.symm, hk₀⟩
          · exact ⟨f k, fun h => hkk₀ (hf_inj h), hf_spec k⟩
        · rcases pi_surj σ i hi with ⟨k, rfl⟩
          exact ⟨f k, fun h => hj₀_not (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ k)), hf_spec k⟩
    rcases lt_or_gt_of_ne hne_fk₀ with hlt | hgt
    · exact ⟨f k₀, j₀, hlt, h_all_exp, h_good⟩
    · exact ⟨j₀, f k₀, hgt, h_all_exp, fun j => (h_good j).trans or_comm⟩
  · right
    push Not at h_in
    have hj₀_not_exp : ∀ i : Fin n, σ.ε i ≠ 0 → lam (σ.vertex j₀) ≠ expLbl σ i := by
      intro i hi
      rcases pi_surj σ i hi with ⟨k, rfl⟩
      exact h_in k
    refine ⟨j₀, hj₀_not_exp, fun j => ⟨fun hj_good => ?_, ?_⟩⟩
    · by_contra hne
      rcases h_other_mem j hne with ⟨k, rfl⟩
      rcases hj_good (σ.π k) (σ.hπ_supp k) with ⟨j', hj'ne, hj'eq⟩
      by_cases hj'0 : j' = j₀
      · rw [hj'0] at hj'eq
        exact h_in k hj'eq
      · rcases h_other_mem j' hj'0 with ⟨k', rfl⟩
        rw [hf_spec k'] at hj'eq
        exact hj'ne (congrArg f (σ.hπ_inj (expLbl_inj σ _ _ (σ.hπ_supp k') (σ.hπ_supp k) hj'eq)))
    · rintro rfl i hi
      rcases pi_surj σ i hi with ⟨k, rfl⟩
      exact ⟨f k, fun h => hj₀_not (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ k)), hf_spec k⟩

private abbrev ValidHalfEdge (n M : ℕ) (lam : GridPt n M → ℤ) : Type :=
  { x : { σ : TuckerSimplex n M // Happy lam σ } × Bool // ¬ (x.1.1 = startSimplex n M ∧ x.2 = false) }

private def isExtend {n M : ℕ} (lam : GridPt n M → ℤ) (x : ValidHalfEdge n M lam) : Prop :=
  x.1.2 = true ∧ ∃ j₀ : Fin (x.1.1.1.d + 1),
    (∀ i, x.1.1.1.ε i ≠ 0 → lam (x.1.1.1.vertex j₀) ≠ expLbl x.1.1.1 i) ∧
    (∀ k, IsGoodRemoval lam x.1.1.1 k ↔ k = j₀)

private lemma hd_of_not_ext {n M : ℕ} (lam : GridPt n M → ℤ)
    (x : ValidHalfEdge n M lam) (h_not : ¬ isExtend lam x) : 0 < x.1.1.1.d := by
  by_contra hd0
  have hd_eq : x.1.1.1.d = 0 := Nat.eq_zero_of_not_pos hd0
  have hσ_eq : x.1.1.1 = startSimplex n M := eq_startSimplex_of_d_zero x.1.1.1 hd_eq
  cases hb : x.1.2
  · exact x.2 ⟨hσ_eq, hb⟩
  · apply h_not
    refine ⟨hb, ?_⟩
    rcases happy_good_dichotomy lam x.1.1.1 x.1.1.2 with ⟨j₁, j₂, hlt, _⟩ | hB
    · have := j₁.2; have := j₂.2; omega
    · exact hB

open Classical in
private noncomputable def halfOfBool {n M : ℕ} (lam : GridPt n M → ℤ)
    (σ : TuckerSimplex n M) (j : Fin (σ.d + 1)) : Bool :=
  if hA : ∃ j₁ j₂ : Fin (σ.d + 1), j₁ < j₂ ∧ (∀ k, IsGoodRemoval lam σ k ↔ k = j₁ ∨ k = j₂) then
    if j = hA.choose then false else true
  else false

open Classical in
private noncomputable def halfOf {n M : ℕ} (lam : GridPt n M → ℤ)
    (σ : TuckerSimplex n M) (hσ : Happy lam σ) (hd : 0 < σ.d)
    (j : Fin (σ.d + 1)) : ValidHalfEdge n M lam :=
  ⟨(⟨σ, hσ⟩, halfOfBool lam σ j), by
    intro ⟨h_eq, _⟩
    dsimp only at h_eq
    rw [h_eq, startSimplex_d] at hd
    exact Nat.lt_irrefl 0 hd⟩

private lemma halfOf_congr {n M : ℕ} (lam : GridPt n M → ℤ)
    {σ₁ σ₂ : TuckerSimplex n M} (h_eq : σ₁ = σ₂)
    (hσ₁ : Happy lam σ₁) (hσ₂ : Happy lam σ₂) (hd₁ : 0 < σ₁.d) (hd₂ : 0 < σ₂.d)
    (j₁ : Fin (σ₁.d + 1)) (j₂ : Fin (σ₂.d + 1)) (hj_eq : j₁.1 = j₂.1) :
    halfOf lam σ₁ hσ₁ hd₁ j₁ = halfOf lam σ₂ hσ₂ hd₂ j₂ := by
  subst h_eq
  have hj_fin : j₁ = j₂ := Fin.ext hj_eq
  subst hj_fin
  rfl

open Classical in
private noncomputable def remIndex {n M : ℕ} (lam : GridPt n M → ℤ)
    (x : ValidHalfEdge n M lam) (_h_not : ¬ isExtend lam x) : Fin (x.1.1.1.d + 1) :=
  let σ := x.1.1.1
  let hσ := x.1.1.2
  if hA : ∃ j₁ j₂ : Fin (σ.d + 1), j₁ < j₂ ∧ (∀ k, IsGoodRemoval lam σ k ↔ k = j₁ ∨ k = j₂) then
    if x.1.2 = false then hA.choose else hA.choose_spec.choose
  else
    ((happy_good_dichotomy lam σ hσ).resolve_left (fun ⟨j₁, j₂, hlt, _, hgood⟩ =>
      hA ⟨j₁, j₂, hlt, hgood⟩)).choose

private lemma remIndex_good {n M : ℕ} (lam : GridPt n M → ℤ)
    (x : ValidHalfEdge n M lam) (h_not : ¬ isExtend lam x) :
    IsGoodRemoval lam x.1.1.1 (remIndex lam x h_not) := by
  dsimp only [remIndex]
  split_ifs with hA hb
  · exact (hA.choose_spec.choose_spec.2 _).mpr (Or.inl rfl)
  · exact (hA.choose_spec.choose_spec.2 _).mpr (Or.inr rfl)
  · exact (((happy_good_dichotomy lam x.1.1.1 x.1.1.2).resolve_left (fun ⟨j₁, j₂, hlt, _, hgood⟩ =>
      hA ⟨j₁, j₂, hlt, hgood⟩)).choose_spec.2 _).mpr rfl

private lemma halfOf_not_ext {n M : ℕ} (lam : GridPt n M → ℤ)
    (σ : TuckerSimplex n M) (hσ : Happy lam σ) (hd : 0 < σ.d) (j : Fin (σ.d + 1)) :
    ¬ isExtend lam (halfOf lam σ hσ hd j) := by
  intro ⟨hb, j₀, _, h_uniq⟩
  dsimp only [halfOf, halfOfBool] at hb
  split_ifs at hb with hA
  rcases hA with ⟨j₁, j₂, hlt, hgood⟩
  have h1 := (h_uniq j₁).mp ((hgood j₁).mpr (Or.inl rfl))
  have h2 := (h_uniq j₂).mp ((hgood j₂).mpr (Or.inr rfl))
  rw [h1] at hlt; rw [h2] at hlt; exact lt_irrefl _ hlt

private lemma halfOf_remIndex {n M : ℕ} (lam : GridPt n M → ℤ)
    (σ : TuckerSimplex n M) (hσ : Happy lam σ) (hd : 0 < σ.d)
    (j : Fin (σ.d + 1)) (hj : IsGoodRemoval lam σ j) :
    (remIndex lam (halfOf lam σ hσ hd j) (halfOf_not_ext lam σ hσ hd j)).1 = j.1 := by
  dsimp only [remIndex, halfOf, halfOfBool]
  by_cases hA : ∃ j₁ j₂ : Fin (σ.d + 1), j₁ < j₂ ∧ (∀ k, IsGoodRemoval lam σ k ↔ k = j₁ ∨ k = j₂)
  · simp only [hA, ↓reduceDIte]
    by_cases hj1 : j = hA.choose
    · simp only [hj1, ↓reduceIte]
    · simp only [hj1, ↓reduceIte]
      have hj_mem := (hA.choose_spec.choose_spec.2 j).mp hj
      rcases hj_mem with rfl | rfl
      · exact absurd rfl hj1
      · rfl
  · simp only [hA, ↓reduceDIte]
    have h_eq := (((happy_good_dichotomy lam σ hσ).resolve_left (fun ⟨j₁, j₂, hlt, _, hgood⟩ =>
      hA ⟨j₁, j₂, hlt, hgood⟩)).choose_spec.2 j).mp hj
    exact congrArg Fin.val h_eq.symm

private lemma remIndex_halfOf {n M : ℕ} (lam : GridPt n M → ℤ)
    (x : ValidHalfEdge n M lam) (h_not : ¬ isExtend lam x) :
    halfOf lam x.1.1.1 x.1.1.2 (hd_of_not_ext lam x h_not) (remIndex lam x h_not) = x := by
  dsimp only [halfOf, halfOfBool, remIndex]
  by_cases hA : ∃ j₁ j₂ : Fin (x.1.1.1.d + 1), j₁ < j₂ ∧
      (∀ k, IsGoodRemoval lam x.1.1.1 k ↔ k = j₁ ∨ k = j₂)
  · simp only [hA, ↓reduceDIte]
    by_cases hb : x.1.2 = false
    · simp only [hb, ↓reduceIte]
      apply Subtype.ext; apply Prod.ext <;> [rfl; exact hb.symm]
    · have hne : hA.choose_spec.choose ≠ hA.choose := ne_of_gt hA.choose_spec.choose_spec.1
      have hb_t : x.1.2 = true := Bool.eq_true_of_not_eq_false hb
      simp only [hb_t, Bool.true_eq_false, hne, ↓reduceIte]
      apply Subtype.ext; apply Prod.ext
      · rfl
      · exact hb_t.symm
  · simp only [hA, ↓reduceDIte]
    have hb_false : x.1.2 = false := by
      cases hb2 : x.1.2
      · rfl
      · exfalso; apply h_not
        exact ⟨hb2, (happy_good_dichotomy lam x.1.1.1 x.1.1.2).resolve_left
          (fun ⟨j₁, j₂, hlt, _, hgood⟩ => hA ⟨j₁, j₂, hlt, hgood⟩)⟩
    apply Subtype.ext; apply Prod.ext <;> [rfl; exact hb_false.symm]

open Classical in
private noncomputable def flipExtend_iNew {n M : ℕ} (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (x : ValidHalfEdge n M lam) (h_ext : isExtend lam x) : Fin n :=
  ⟨(lam (x.1.1.1.vertex h_ext.2.choose)).natAbs - 1, by
    have hr := h_range (x.1.1.1.vertex h_ext.2.choose)
    have hpos : 0 < (lam (x.1.1.1.vertex h_ext.2.choose)).natAbs := Int.natAbs_pos.mpr hr.1
    omega⟩

open Classical in
private noncomputable def flipExtend_sNew {n M : ℕ} (lam : GridPt n M → ℤ)
    (x : ValidHalfEdge n M lam) (h_ext : isExtend lam x) : ℤ :=
  if 0 < lam (x.1.1.1.vertex h_ext.2.choose) then 1 else -1

private lemma flipExtend_hsNew {n M : ℕ} (lam : GridPt n M → ℤ)
    (x : ValidHalfEdge n M lam) (h_ext : isExtend lam x) :
    flipExtend_sNew lam x h_ext = 1 ∨ flipExtend_sNew lam x h_ext = -1 := by
  dsimp only [flipExtend_sNew]; split_ifs <;> simp

private lemma flipExtend_hiZero {n M : ℕ} (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : isExtend lam x) :
    x.1.1.1.ε (flipExtend_iNew lam h_range x h_ext) = 0 := by
  set σ := x.1.1.1
  set j₀ := h_ext.2.choose
  set lbl := lam (σ.vertex j₀)
  set i_new := flipExtend_iNew lam h_range x h_ext
  by_contra hne
  have h_abs : lbl.natAbs = i_new.1 + 1 := by
    have hr := h_range (σ.vertex j₀)
    have hpos : 0 < lbl.natAbs := Int.natAbs_pos.mpr hr.1
    change lbl.natAbs = (lbl.natAbs - 1) + 1
    omega
  have h_lbl_eq : lbl = (i_new.1 : ℤ) + 1 ∨ lbl = -((i_new.1 : ℤ) + 1) := by
    rcases Int.natAbs_eq lbl with h | h <;> [left; right] <;> omega
  have h_exp_eq : lbl = expLbl σ i_new ∨ lbl = -expLbl σ i_new := by
    rcases σ.hε i_new with h | h | h
    · rcases h_lbl_eq with h1 | h1
      · right; dsimp only [expLbl]; rw [h, h1]; ring
      · left; dsimp only [expLbl]; rw [h, h1]; ring
    · exact absurd h hne
    · rcases h_lbl_eq with h1 | h1
      · left; dsimp only [expLbl]; rw [h, h1]; ring
      · right; dsimp only [expLbl]; rw [h, h1]; ring
  rcases h_exp_eq with h1 | h1
  · exact h_ext.2.choose_spec.1 i_new hne h1
  · rcases x.1.1.2 i_new hne with ⟨j', hj'⟩
    exact h_no ⟨σ, j₀, j', by change lbl = -lam (σ.vertex j'); rw [hj', h1]⟩

open Classical in
private noncomputable def flipExtendSimplex {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : isExtend lam x) : TuckerSimplex n M :=
  extendSimplex hM x.1.1.1 (flipExtend_iNew lam h_range x h_ext)
    (flipExtend_hiZero lam h_range h_no x h_ext)
    (flipExtend_sNew lam x h_ext) (flipExtend_hsNew lam x h_ext)

private lemma flipExtendSimplex_d {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : isExtend lam x) :
    (flipExtendSimplex hM lam h_range h_no x h_ext).d = x.1.1.1.d + 1 := by
  have hs_nz : flipExtend_sNew lam x h_ext ≠ 0 := by
    dsimp only [flipExtend_sNew]; split_ifs <;> norm_num
  dsimp only [flipExtendSimplex, TuckerSimplex.d, extendSimplex]
  exact suppCard_insert _ _ (flipExtend_hiZero lam h_range h_no x h_ext) _ hs_nz

private lemma flipExtendSimplex_happy {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : isExtend lam x) :
    Happy lam (flipExtendSimplex hM lam h_range h_no x h_ext) := by
  have hd_eq := flipExtendSimplex_d hM lam h_range h_no x h_ext
  set σ := x.1.1.1
  set j₀ := h_ext.2.choose
  set i_new := flipExtend_iNew lam h_range x h_ext
  set s_new := flipExtend_sNew lam x h_ext
  intro i hi
  by_cases hii : i = i_new
  · subst hii
    refine ⟨⟨j₀.1, by
      dsimp only [σ, TuckerSimplex.d] at hd_eq ⊢; rw [hd_eq]; have := j₀.2; dsimp [σ, TuckerSimplex.d] at this; omega⟩, ?_⟩
    dsimp only [flipExtendSimplex]
    rw [extendSimplex_vertex_le hM σ i_new (flipExtend_hiZero lam h_range h_no x h_ext) s_new
      (flipExtend_hsNew lam x h_ext) j₀.1 (Nat.le_of_lt_succ j₀.2)]
    dsimp only [expLbl, flipExtendSimplex, extendSimplex, i_new]
    simp only [↓reduceIte]
    have hr := h_range (σ.vertex j₀)
    have hpos : 0 < (lam (σ.vertex j₀)).natAbs := Int.natAbs_pos.mpr hr.1
    have h_v_eq : (σ.vertex ⟨j₀.1, by have := j₀.2; dsimp [σ, TuckerSimplex.d] at this ⊢; omega⟩) = σ.vertex j₀ :=
      congrArg σ.vertex (Fin.ext rfl)
    rw [h_v_eq]
    dsimp only [s_new, flipExtend_sNew, flipExtend_iNew, σ, j₀] at hr hpos ⊢
    split_ifs with hlt <;> omega
  · have hii' : i ≠ flipExtend_iNew lam h_range x h_ext := hii
    have hi_old : σ.ε i ≠ 0 := by
      dsimp only [flipExtendSimplex, extendSimplex, σ] at hi ⊢; simpa [hii'] using hi
    rcases x.1.1.2 i hi_old with ⟨k, hk⟩
    refine ⟨⟨k.1, by
      dsimp only [σ, TuckerSimplex.d] at hd_eq ⊢; rw [hd_eq]; have := k.2; dsimp [σ, TuckerSimplex.d] at this; omega⟩, ?_⟩
    dsimp only [flipExtendSimplex]
    rw [extendSimplex_vertex_le hM σ i_new (flipExtend_hiZero lam h_range h_no x h_ext) s_new
      (flipExtend_hsNew lam x h_ext) k.1 (Nat.le_of_lt_succ k.2)]
    dsimp only [expLbl, flipExtendSimplex, extendSimplex, i_new] at hk hii ⊢
    simp only [hii, ↓reduceIte]
    exact hk

private lemma flipExtendSimplex_good {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : isExtend lam x) :
    IsGoodRemoval lam (flipExtendSimplex hM lam h_range h_no x h_ext)
      ⟨(flipExtendSimplex hM lam h_range h_no x h_ext).d, Nat.lt_succ_self _⟩ := by
  have hd_eq := flipExtendSimplex_d hM lam h_range h_no x h_ext
  set σ := x.1.1.1
  set j₀ := h_ext.2.choose
  set i_new := flipExtend_iNew lam h_range x h_ext
  set s_new := flipExtend_sNew lam x h_ext
  intro i hi
  by_cases hii : i = i_new
  · subst hii
    refine ⟨⟨j₀.1, by
      dsimp only [σ, TuckerSimplex.d] at hd_eq ⊢; rw [hd_eq]; have := j₀.2; dsimp [σ, TuckerSimplex.d] at this; omega⟩, ?_, ?_⟩
    · intro heq; have := congrArg Fin.val heq
      dsimp only [σ, TuckerSimplex.d] at hd_eq this
      have := j₀.2; dsimp [σ, TuckerSimplex.d] at this; omega
    · dsimp only [flipExtendSimplex]
      rw [extendSimplex_vertex_le hM σ i_new (flipExtend_hiZero lam h_range h_no x h_ext) s_new
        (flipExtend_hsNew lam x h_ext) j₀.1 (Nat.le_of_lt_succ j₀.2)]
      dsimp only [expLbl, flipExtendSimplex, extendSimplex, i_new]
      simp only [↓reduceIte]
      have hr := h_range (σ.vertex j₀)
      have hpos : 0 < (lam (σ.vertex j₀)).natAbs := Int.natAbs_pos.mpr hr.1
      have h_v_eq : (σ.vertex ⟨j₀.1, by have := j₀.2; dsimp [σ, TuckerSimplex.d] at this ⊢; omega⟩) = σ.vertex j₀ :=
        congrArg σ.vertex (Fin.ext rfl)
      rw [h_v_eq]
      dsimp only [s_new, flipExtend_sNew, flipExtend_iNew, σ, j₀] at hr hpos ⊢
      split_ifs with hlt <;> omega
  · have hii' : i ≠ flipExtend_iNew lam h_range x h_ext := hii
    have hi_old : σ.ε i ≠ 0 := by
      dsimp only [flipExtendSimplex, extendSimplex, σ] at hi ⊢; simpa [hii'] using hi
    rcases x.1.1.2 i hi_old with ⟨k, hk⟩
    refine ⟨⟨k.1, by
      dsimp only [σ, TuckerSimplex.d] at hd_eq ⊢; rw [hd_eq]; have := k.2; dsimp [σ, TuckerSimplex.d] at this; omega⟩, ?_, ?_⟩
    · intro heq; have := congrArg Fin.val heq
      dsimp only [σ, TuckerSimplex.d] at hd_eq this
      have := k.2; dsimp [σ, TuckerSimplex.d] at this; omega
    · dsimp only [flipExtendSimplex]
      rw [extendSimplex_vertex_le hM σ i_new (flipExtend_hiZero lam h_range h_no x h_ext) s_new
        (flipExtend_hsNew lam x h_ext) k.1 (Nat.le_of_lt_succ k.2)]
      dsimp only [expLbl, flipExtendSimplex, extendSimplex, i_new] at hk hii ⊢
      simp only [hii, ↓reduceIte]
      exact hk

open Classical in
private noncomputable def flipExtendStep {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : isExtend lam x) : ValidHalfEdge n M lam :=
  let σ' := flipExtendSimplex hM lam h_range h_no x h_ext
  have hd' : 0 < σ'.d := by
    rw [flipExtendSimplex_d]; exact Nat.succ_pos _
  halfOf lam σ' (flipExtendSimplex_happy hM lam h_range h_no x h_ext) hd' ⟨σ'.d, Nat.lt_succ_self _⟩

open Classical in
private noncomputable def flipHalf {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) → lam (-v) = -lam v)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) : ValidHalfEdge n M lam :=
  if h_ext : isExtend lam x then
    flipExtendStep hM lam h_range h_no x h_ext
  else
    let σ := x.1.1.1
    have hd : 0 < σ.d := hd_of_not_ext lam x h_ext
    let j_rem : Fin (σ.d + 1) := remIndex lam x h_ext
    have hj_rem_good : IsGoodRemoval lam σ j_rem := remIndex_good lam x h_ext
    if hj0 : j_rem.1 = 0 then
      if h_bnd : (σ.ε (σ.π ⟨0, hd⟩) = 1 ∧ σ.v₀ (σ.π ⟨0, hd⟩) + 1 = M) ∨
                 (σ.ε (σ.π ⟨0, hd⟩) = -1 ∧ σ.v₀ (σ.π ⟨0, hd⟩) - 1 = -(M : ℤ)) then
        have h_neg_happy : Happy lam (negSimplex σ) := by
          intro i hi
          have hi' : σ.ε i ≠ 0 := by dsimp only [negSimplex] at hi; exact neg_ne_zero.mp hi
          rcases hj_rem_good i hi' with ⟨k, hkne, hk_eq⟩
          have hk_pos : 0 < k.1 := by by_contra hk0; apply hkne; exact Fin.ext (by omega)
          have hk_bnd : ∃ idx : Fin n, (σ.vertex k).1 idx = M ∨ (σ.vertex k).1 idx = -(M : ℤ) := by
            refine ⟨σ.π ⟨0, hd⟩, ?_⟩
            dsimp only [TuckerSimplex.vertex]
            have h_ex : ∃ m : Fin (suppCard σ.ε), m.1 < k.1 ∧ σ.π m = σ.π ⟨0, hd⟩ :=
              ⟨⟨0, hd⟩, hk_pos, rfl⟩
            simp only [h_ex, ↓reduceIte]
            rcases h_bnd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; rw [h1]; exact h2
            · right; rw [h1]; exact h2
          refine ⟨⟨k.1, by simp only [TuckerSimplex.d, negSimplex, suppCard_neg]; exact k.2⟩, ?_⟩
          rw [negSimplex_vertex, h_antipodal _ hk_bnd, hk_eq, expLbl_negSimplex]
        ⟨(⟨negSimplex σ, h_neg_happy⟩, false), by
          intro ⟨h_eq, _⟩
          have hd_neg : (negSimplex σ).d = 0 := (congrArg TuckerSimplex.d h_eq).trans (startSimplex_d n M)
          simp only [TuckerSimplex.d, negSimplex, suppCard_neg] at hd_neg
          dsimp [TuckerSimplex.d] at hd; omega⟩
      else
        have h_int : (σ.ε (σ.π ⟨0, hd⟩) = 1 → σ.v₀ (σ.π ⟨0, hd⟩) + 1 < M) ∧
                     (σ.ε (σ.π ⟨0, hd⟩) = -1 → -(M : ℤ) < σ.v₀ (σ.π ⟨0, hd⟩) - 1) := by
          rcases σ.hv₀_sign (σ.π ⟨0, hd⟩) with ⟨_, h1, h2⟩
          push Not at h_bnd
          constructor <;> intro hε
          · exact lt_of_le_of_ne (by linarith [(h1 hε).2]) (h_bnd.1 hε)
          · exact lt_of_le_of_ne (by linarith [(h2 hε).1]) (Ne.symm (h_bnd.2 hε))
        let σ' := flipZero σ hd h_int
        have hσ'_happy : Happy lam σ' := by
          intro i hi
          rcases hj_rem_good i hi with ⟨k, hkne, hk_eq⟩
          have hk_pos : 0 < k.1 := by by_contra hk0; apply hkne; exact Fin.ext (by omega)
          refine ⟨⟨k.1 - 1, by
            dsimp [TuckerSimplex.d, σ', flipZero]; have := k.2; dsimp [TuckerSimplex.d] at this; omega⟩, ?_⟩
          rw [flipZero_vertex_lt σ hd h_int (k.1 - 1) (by have := k.2; dsimp [TuckerSimplex.d] at this; omega)]
          have h_v : σ.vertex ⟨k.1 - 1 + 1, by have := k.2; dsimp [TuckerSimplex.d] at this ⊢; omega⟩ = σ.vertex k :=
            congrArg σ.vertex (Fin.ext (by dsimp only; omega))
          rw [h_v]; exact hk_eq
        halfOf lam σ' hσ'_happy hd ⟨σ'.d, Nat.lt_succ_self _⟩
    else if hjd : j_rem.1 < σ.d then
      have hj0' : 0 < j_rem.1 := Nat.pos_of_ne_zero hj0
      let σ' := flipMid σ j_rem hj0' hjd
      have hσ'_happy : Happy lam σ' := by
        intro i hi
        rcases hj_rem_good i hi with ⟨k, hkne, hk_eq⟩
        refine ⟨⟨k.1, by dsimp [TuckerSimplex.d, σ', flipMid]; exact k.2⟩, ?_⟩
        rw [flipMid_vertex_ne σ j_rem hj0' hjd k hkne]
        exact hk_eq
      halfOf lam σ' hσ'_happy hd ⟨j_rem.1, by dsimp [TuckerSimplex.d, σ', flipMid]; exact j_rem.2⟩
    else
      have hj_last : j_rem.1 = σ.d := by have := j_rem.2; omega
      if h_nz : σ.v₀ (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) ≠ 0 then
        let σ' := flipLast σ hd h_nz
        have hσ'_happy : Happy lam σ' := by
          intro i hi
          rcases hj_rem_good i hi with ⟨k, hkne, hk_eq⟩
          have hk_lt : k.1 < σ.d := by
            have hkne' : k.1 ≠ j_rem.1 := fun h => hkne (Fin.ext h)
            have := k.2; dsimp [j_rem, σ, TuckerSimplex.d] at this hj_last ⊢; omega
          refine ⟨⟨k.1 + 1, by dsimp [TuckerSimplex.d, σ', flipLast, σ] at hk_lt ⊢; omega⟩, ?_⟩
          rw [flipLast_vertex_pos σ hd h_nz (k.1 + 1) (Nat.succ_pos _) (by omega)]
          have h_v : σ.vertex ⟨k.1 + 1 - 1, by have := k.2; dsimp [TuckerSimplex.d] at this ⊢; omega⟩ = σ.vertex k :=
            congrArg σ.vertex (Fin.ext (by dsimp only; omega))
          rw [h_v]; exact hk_eq
        halfOf lam σ' hσ'_happy hd ⟨0, Nat.succ_pos _⟩
      else
        have h_zero : σ.v₀ (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) = 0 := not_not.mp h_nz
        let σ' := dropLast σ hd h_zero
        have hσ'_happy : Happy lam σ' := by
          intro i hi
          have hi_ne : i ≠ σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
            intro heq; subst heq
            dsimp only [σ', dropLast] at hi
            simp only [↓reduceIte] at hi
            exact hi rfl
          have hi' : σ.ε i ≠ 0 := by
            dsimp only [σ', dropLast] at hi; simpa [hi_ne] using hi
          rcases hj_rem_good i hi' with ⟨k, hkne, hk_eq⟩
          have hk_lt : k.1 < σ.d := by
            have hkne' : k.1 ≠ j_rem.1 := fun h => hkne (Fin.ext h)
            have := k.2; dsimp [j_rem, σ, TuckerSimplex.d] at this hj_last ⊢; omega
          refine ⟨⟨k.1, by
            dsimp [TuckerSimplex.d, σ', dropLast]
            rw [suppCard_erase _ _ (σ.hπ_supp _)]
            dsimp [TuckerSimplex.d] at hk_lt; omega⟩, ?_⟩
          rw [dropLast_vertex σ hd h_zero k.1 hk_lt]
          dsimp only [expLbl, σ', dropLast] at hk_eq ⊢
          simp only [hi_ne, ↓reduceIte]
          exact hk_eq
        ⟨(⟨σ', hσ'_happy⟩, true), by simp⟩

private lemma flipHalf_of_ext {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) → lam (-v) = -lam v)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : isExtend lam x) :
    flipHalf hM lam h_range h_antipodal h_no x = flipExtendStep hM lam h_range h_no x h_ext := by
  dsimp only [flipHalf]; split_ifs; rfl

private lemma flipHalf_of_neg_bnd {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) → lam (-v) = -lam v)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : ¬ isExtend lam x)
    (hj0 : (remIndex lam x h_ext).1 = 0)
    (hd : 0 < x.1.1.1.d)
    (h_bnd : (x.1.1.1.ε (x.1.1.1.π ⟨0, hd⟩) = 1 ∧ x.1.1.1.v₀ (x.1.1.1.π ⟨0, hd⟩) + 1 = M) ∨
             (x.1.1.1.ε (x.1.1.1.π ⟨0, hd⟩) = -1 ∧ x.1.1.1.v₀ (x.1.1.1.π ⟨0, hd⟩) - 1 = -(M : ℤ))) :
    (flipHalf hM lam h_range h_antipodal h_no x).1.1.1 = negSimplex x.1.1.1 ∧
    (flipHalf hM lam h_range h_antipodal h_no x).1.2 = false := by
  dsimp only [flipHalf]; split_ifs; exact ⟨rfl, rfl⟩

private lemma flipHalf_of_flipZero {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) → lam (-v) = -lam v)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : ¬ isExtend lam x)
    (hj0 : (remIndex lam x h_ext).1 = 0)
    (hd : 0 < x.1.1.1.d)
    (h_bnd : ¬ ((x.1.1.1.ε (x.1.1.1.π ⟨0, hd⟩) = 1 ∧ x.1.1.1.v₀ (x.1.1.1.π ⟨0, hd⟩) + 1 = M) ∨
               (x.1.1.1.ε (x.1.1.1.π ⟨0, hd⟩) = -1 ∧ x.1.1.1.v₀ (x.1.1.1.π ⟨0, hd⟩) - 1 = -(M : ℤ))))
    (h_int : (x.1.1.1.ε (x.1.1.1.π ⟨0, hd⟩) = 1 → x.1.1.1.v₀ (x.1.1.1.π ⟨0, hd⟩) + 1 < M) ∧
             (x.1.1.1.ε (x.1.1.1.π ⟨0, hd⟩) = -1 → -(M : ℤ) < x.1.1.1.v₀ (x.1.1.1.π ⟨0, hd⟩) - 1))
    (hσ' : Happy lam (flipZero x.1.1.1 hd h_int)) :
    flipHalf hM lam h_range h_antipodal h_no x =
      halfOf lam (flipZero x.1.1.1 hd h_int) hσ' hd ⟨(flipZero x.1.1.1 hd h_int).d, Nat.lt_succ_self _⟩ := by
  dsimp only [flipHalf]; split_ifs; rfl

private lemma flipHalf_of_flipMid {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) → lam (-v) = -lam v)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : ¬ isExtend lam x)
    (hj0 : (remIndex lam x h_ext).1 ≠ 0)
    (hjd : (remIndex lam x h_ext).1 < x.1.1.1.d)
    (hd : 0 < x.1.1.1.d)
    (hσ' : Happy lam (flipMid x.1.1.1 (remIndex lam x h_ext) (Nat.pos_of_ne_zero hj0) hjd)) :
    flipHalf hM lam h_range h_antipodal h_no x =
      halfOf lam (flipMid x.1.1.1 (remIndex lam x h_ext) (Nat.pos_of_ne_zero hj0) hjd) hσ' hd
        ⟨(remIndex lam x h_ext).1, (remIndex lam x h_ext).2⟩ := by
  dsimp only [flipHalf]; split_ifs; rfl

private lemma flipHalf_of_flipLast {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) → lam (-v) = -lam v)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : ¬ isExtend lam x)
    (hj0 : (remIndex lam x h_ext).1 ≠ 0)
    (hjd : ¬ (remIndex lam x h_ext).1 < x.1.1.1.d)
    (hd : 0 < x.1.1.1.d)
    (h_nz : x.1.1.1.v₀ (x.1.1.1.π ⟨x.1.1.1.d - 1, Nat.sub_lt hd Nat.one_pos⟩) ≠ 0)
    (hσ' : Happy lam (flipLast x.1.1.1 hd h_nz)) :
    flipHalf hM lam h_range h_antipodal h_no x =
      halfOf lam (flipLast x.1.1.1 hd h_nz) hσ' hd ⟨0, Nat.succ_pos _⟩ := by
  dsimp only [flipHalf]; split_ifs; rfl

private lemma flipHalf_of_dropLast {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) → lam (-v) = -lam v)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) (h_ext : ¬ isExtend lam x)
    (hj0 : (remIndex lam x h_ext).1 ≠ 0)
    (hjd : ¬ (remIndex lam x h_ext).1 < x.1.1.1.d)
    (hd : 0 < x.1.1.1.d)
    (h_zero : x.1.1.1.v₀ (x.1.1.1.π ⟨x.1.1.1.d - 1, Nat.sub_lt hd Nat.one_pos⟩) = 0) :
    (flipHalf hM lam h_range h_antipodal h_no x).1.1.1 = dropLast x.1.1.1 hd h_zero ∧
    (flipHalf hM lam h_range h_antipodal h_no x).1.2 = true := by
  dsimp only [flipHalf]; split_ifs with h1
  · exact absurd h_zero h1
  · exact ⟨rfl, rfl⟩

private lemma flipHalf_inv {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) → lam (-v) = -lam v)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) :
    flipHalf hM lam h_range h_antipodal h_no (flipHalf hM lam h_range h_antipodal h_no x) = x := by
  classical
  by_cases h_ext : isExtend lam x
  · -- Case 1: x was extend
    rw [flipHalf_of_ext hM lam h_range h_antipodal h_no x h_ext]
    set σ := x.1.1.1
    set σ' := flipExtendSimplex hM lam h_range h_no x h_ext
    have h_not2 : ¬ isExtend lam (flipExtendStep hM lam h_range h_no x h_ext) := by
      dsimp only [flipExtendStep]; exact halfOf_not_ext lam _ _ _ _
    have hd' : 0 < σ'.d := hd_of_not_ext lam _ h_not2
    have h_rem2 : (remIndex lam (flipExtendStep hM lam h_range h_no x h_ext) h_not2).1 = σ'.d := by
      dsimp only [flipExtendStep]
      exact halfOf_remIndex lam _ _ _ _ (flipExtendSimplex_good hM lam h_range h_no x h_ext)
    have h_v0_zero : σ'.v₀ (σ'.π ⟨σ'.d - 1, Nat.sub_lt hd' Nat.one_pos⟩) = 0 := by
      have hd_eq := flipExtendSimplex_d hM lam h_range h_no x h_ext
      dsimp only [σ', flipExtendSimplex] at hd_eq ⊢
      dsimp only [extendSimplex, TuckerSimplex.d] at hd_eq ⊢
      split_ifs with h_lt
      · omega
      · exact (σ.hv₀_sign _).1 (flipExtend_hiZero lam h_range h_no x h_ext)
    have hj0_f : (remIndex lam _ h_not2).1 ≠ 0 := by rw [h_rem2]; exact Nat.ne_of_gt hd'
    have hjd_f : ¬ (remIndex lam _ h_not2).1 < σ'.d := by rw [h_rem2]; exact lt_irrefl _
    have h_drop := flipHalf_of_dropLast hM lam h_range h_antipodal h_no
      (flipExtendStep hM lam h_range h_no x h_ext) h_not2 hj0_f hjd_f hd' h_v0_zero
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext
      rw [h_drop.1]
      dsimp only [σ', flipExtendStep, flipExtendSimplex]
      exact dropLast_extendSimplex hM σ _ _ _ _ _ h_v0_zero
    · rw [h_drop.2]
      exact h_ext.1.symm
  · -- Case 2: x was removal
    set σ := x.1.1.1
    have hd : 0 < σ.d := hd_of_not_ext lam x h_ext
    set j_rem := remIndex lam x h_ext
    have hj_rem_good : IsGoodRemoval lam σ j_rem := remIndex_good lam x h_ext
    by_cases hj0 : j_rem.1 = 0
    · by_cases h_bnd : (σ.ε (σ.π ⟨0, hd⟩) = 1 ∧ σ.v₀ (σ.π ⟨0, hd⟩) + 1 = M) ∨
          (σ.ε (σ.π ⟨0, hd⟩) = -1 ∧ σ.v₀ (σ.π ⟨0, hd⟩) - 1 = -(M : ℤ))
      · -- Subcase 2a: j_rem = 0, boundary (negSimplex)
        have h_step := flipHalf_of_neg_bnd hM lam h_range h_antipodal h_no x h_ext hj0 hd h_bnd
        set y := flipHalf hM lam h_range h_antipodal h_no x
        have h_not2 : ¬ isExtend lam y := by
          intro ⟨hb, _⟩; rw [h_step.2] at hb; exact Bool.false_ne_true hb
        have hy_d : y.1.1.1.d = σ.d := by rw [h_step.1]; simp [negSimplex, TuckerSimplex.d, suppCard_neg]; rfl
        have h_good0 : IsGoodRemoval lam y.1.1.1 ⟨0, Nat.succ_pos _⟩ := by
          rw [h_step.1]
          intro i hi
          have hi' : σ.ε i ≠ 0 := by dsimp only [negSimplex] at hi; exact neg_ne_zero.mp hi
          rcases hj_rem_good i hi' with ⟨k, hkne, hk_eq⟩
          have hk_pos : 0 < k.1 := by by_contra hk0; apply hkne; exact Fin.ext (by omega)
          have hk_bnd : ∃ idx : Fin n, (σ.vertex k).1 idx = M ∨ (σ.vertex k).1 idx = -(M : ℤ) := by
            refine ⟨σ.π ⟨0, hd⟩, ?_⟩
            dsimp only [TuckerSimplex.vertex]
            have h_ex : ∃ m : Fin (suppCard σ.ε), m.1 < k.1 ∧ σ.π m = σ.π ⟨0, hd⟩ := ⟨⟨0, hd⟩, hk_pos, rfl⟩
            simp only [h_ex, ↓reduceIte]
            rcases h_bnd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; rw [h1]; exact h2
            · right; rw [h1]; exact h2
          refine ⟨⟨k.1, by simp only [TuckerSimplex.d, negSimplex, suppCard_neg]; exact k.2⟩, ?_, ?_⟩
          · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          · rw [negSimplex_vertex, h_antipodal _ hk_bnd, hk_eq, expLbl_negSimplex]
        have hj_rem2 : (remIndex lam y h_not2).1 = 0 := by
          dsimp only [remIndex]
          split_ifs with hA hb
          · have h_mem := (hA.choose_spec.choose_spec.2 ⟨0, Nat.succ_pos _⟩).mp h_good0
            rcases h_mem with h1 | h2
            · exact congrArg Fin.val h1.symm
            · have hlt : hA.choose.1 < hA.choose_spec.choose.1 := hA.choose_spec.choose_spec.1
              rw [← h2] at hlt
              exact absurd hlt (Nat.not_lt_zero _)
          · exact absurd h_step.2 hb
          · have h_eq := (((happy_good_dichotomy lam y.1.1.1 y.1.1.2).resolve_left
              (fun ⟨j₁, j₂, hlt, _, hgood⟩ => hA ⟨j₁, j₂, hlt, hgood⟩)).choose_spec.2 ⟨0, Nat.succ_pos _⟩).mp h_good0
            exact congrArg Fin.val h_eq.symm
        have hd2 : 0 < y.1.1.1.d := hd_of_not_ext lam y h_not2
        have h_bnd2 : (y.1.1.1.ε (y.1.1.1.π ⟨0, hd2⟩) = 1 ∧ y.1.1.1.v₀ (y.1.1.1.π ⟨0, hd2⟩) + 1 = M) ∨
            (y.1.1.1.ε (y.1.1.1.π ⟨0, hd2⟩) = -1 ∧ y.1.1.1.v₀ (y.1.1.1.π ⟨0, hd2⟩) - 1 = -(M : ℤ)) := by
          have hd_neg : 0 < (negSimplex σ).d := by
            simp only [negSimplex, TuckerSimplex.d, suppCard_neg]; exact hd
          have h_pi2 : y.1.1.1.π ⟨0, hd2⟩ = σ.π ⟨0, hd⟩ := by
            have heq := h_step.1
            have : ∀ (σ₁ σ₂ : TuckerSimplex n M) (h : σ₁ = σ₂) (h₁ : 0 < σ₁.d) (h₂ : 0 < σ₂.d),
                σ₁.π ⟨0, h₁⟩ = σ₂.π ⟨0, h₂⟩ := by rintro _ _ rfl _ _; rfl
            rw [this y.1.1.1 (negSimplex σ) heq hd2 hd_neg]
            rfl
          rw [h_pi2]
          have hε2 : y.1.1.1.ε = -σ.ε := by rw [h_step.1]; rfl
          have hv2 : y.1.1.1.v₀ = -σ.v₀ := by rw [h_step.1]; rfl
          rw [hε2, hv2]
          dsimp only [Pi.neg_apply]
          rcases h_bnd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; exact ⟨by rw [h1], by omega⟩
          · left; exact ⟨by rw [h1]; norm_num, by omega⟩
        have h_step2 := flipHalf_of_neg_bnd hM lam h_range h_antipodal h_no y h_not2 hj_rem2 hd2 h_bnd2
        have hb_false : x.1.2 = false := by
          by_contra hb_true
          have hb_t : x.1.2 = true := Bool.eq_true_of_not_eq_false hb_true
          dsimp only [j_rem, remIndex] at hj0
          by_cases hA : ∃ j₁ j₂ : Fin (σ.d + 1), j₁ < j₂ ∧ (∀ k, IsGoodRemoval lam σ k ↔ k = j₁ ∨ k = j₂)
          · rw [dite_eq_left hA, ite_eq_right (by rw [hb_t]; decide)] at hj0
            have hlt : hA.choose.1 < hA.choose_spec.choose.1 := hA.choose_spec.choose_spec.1
            rw [hj0] at hlt
            exact Nat.not_lt_zero _ hlt
          · rw [dite_eq_right hA] at hj0
            apply h_ext
            exact ⟨hb_t, (happy_good_dichotomy lam σ x.1.1.2).resolve_left
              (fun ⟨j₁, j₂, hlt, _, hgood⟩ => hA ⟨j₁, j₂, hlt, hgood⟩)⟩
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; rw [h_step2.1, h_step.1]; exact negSimplex_negSimplex σ
        · rw [h_step2.2]; exact hb_false.symm
      · -- Subcase 2b: j_rem = 0, interior (flipZero)
        have h_int : (σ.ε (σ.π ⟨0, hd⟩) = 1 → σ.v₀ (σ.π ⟨0, hd⟩) + 1 < M) ∧
            (σ.ε (σ.π ⟨0, hd⟩) = -1 → -(M : ℤ) < σ.v₀ (σ.π ⟨0, hd⟩) - 1) := by
          rcases σ.hv₀_sign (σ.π ⟨0, hd⟩) with ⟨_, h1, h2⟩
          refine ⟨fun he => ?_, fun he => ?_⟩
          · have := (h1 he).2; have : σ.v₀ (σ.π ⟨0, hd⟩) + 1 ≠ M := fun eq => h_bnd (Or.inl ⟨he, eq⟩); omega
          · have := (h2 he).1; have : σ.v₀ (σ.π ⟨0, hd⟩) - 1 ≠ -(M : ℤ) := fun eq => h_bnd (Or.inr ⟨he, eq⟩); omega
        set σ' := flipZero σ hd h_int
        have hj_good' : IsGoodRemoval lam σ' ⟨σ'.d, Nat.lt_succ_self _⟩ := by
          intro i hi
          rcases hj_rem_good i hi with ⟨k, hkne, hk_eq⟩
          have hk_pos : 0 < k.1 := by by_contra hk0; apply hkne; exact Fin.ext (by omega)
          refine ⟨⟨k.1 - 1, by
            dsimp [TuckerSimplex.d, σ', flipZero]; have := k.2; dsimp [TuckerSimplex.d] at this; omega⟩, ?_, ?_⟩
          · intro heq; have := congrArg Fin.val heq
            dsimp [TuckerSimplex.d, σ', flipZero] at this; have := k.2; dsimp [TuckerSimplex.d] at this; omega
          · rw [flipZero_vertex_lt σ hd h_int (k.1 - 1) (by have := k.2; dsimp [TuckerSimplex.d] at this; omega)]
            have h_v : σ.vertex ⟨k.1 - 1 + 1, by have := k.2; dsimp [TuckerSimplex.d] at this ⊢; omega⟩ =
                σ.vertex k := congrArg σ.vertex (Fin.ext (by dsimp only; omega))
            rw [h_v]; exact hk_eq
        have hσ' : Happy lam σ' := fun i hi => let ⟨k, _, hk⟩ := hj_good' i hi; ⟨k, hk⟩
        rw [flipHalf_of_flipZero hM lam h_range h_antipodal h_no x h_ext hj0 hd h_bnd h_int hσ']
        set y := halfOf lam σ' hσ' hd ⟨σ'.d, Nat.lt_succ_self _⟩
        have h_not2 := halfOf_not_ext lam σ' hσ' hd ⟨σ'.d, Nat.lt_succ_self _⟩
        have hj_rem2 := halfOf_remIndex lam σ' hσ' hd ⟨σ'.d, Nat.lt_succ_self _⟩ hj_good'
        have hj0_f : (remIndex lam y h_not2).1 ≠ 0 := by rw [hj_rem2]; exact Nat.ne_of_gt hd
        have hjd_f : ¬ (remIndex lam y h_not2).1 < σ'.d := by rw [hj_rem2]; exact lt_irrefl _
        have h_nz2 : σ'.v₀ (σ'.π ⟨σ'.d - 1, Nat.sub_lt hd Nat.one_pos⟩) ≠ 0 := by
          dsimp only [σ', flipZero, TuckerSimplex.vertex, TuckerSimplex.d]
          have h_mod : (suppCard σ.ε - 1 + 1) % suppCard σ.ε = 0 := by
            rw [Nat.sub_add_cancel hd, Nat.mod_self]
          have h_pi : σ.π ⟨(suppCard σ.ε - 1 + 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩ = σ.π ⟨0, hd⟩ :=
            congrArg σ.π (Fin.ext h_mod)
          rw [h_pi]
          have h_ex : ∃ k : Fin (suppCard σ.ε), k.1 < 1 ∧ σ.π k = σ.π ⟨0, hd⟩ := ⟨⟨0, hd⟩, Nat.one_pos, rfl⟩
          simp only [h_ex, ↓reduceIte]
          rcases σ.hv₀_sign (σ.π ⟨0, hd⟩) with ⟨_, h1, h2⟩
          rcases σ.hε (σ.π ⟨0, hd⟩) with h | h | h
          · linarith [(h2 h).2]
          · exact absurd h (σ.hπ_supp _)
          · linarith [(h1 h).1]
        have h_back := flipLast_flipZero σ hd h_int h_nz2
        have hd_y : 0 < y.1.1.1.d := hd
        have h_nz2_y : y.1.1.1.v₀ (y.1.1.1.π ⟨y.1.1.1.d - 1, Nat.sub_lt hd_y Nat.one_pos⟩) ≠ 0 := h_nz2
        have hσ'' : Happy lam (flipLast y.1.1.1 hd_y h_nz2_y) := by
          have : flipLast y.1.1.1 hd_y h_nz2_y = σ := h_back
          rw [this]; exact x.1.1.2
        rw [flipHalf_of_flipLast hM lam h_range h_antipodal h_no y h_not2 hj0_f hjd_f hd_y h_nz2_y hσ'']
        have h_back_y : flipLast y.1.1.1 hd_y h_nz2_y = σ := h_back
        rw [halfOf_congr lam h_back_y hσ'' x.1.1.2 hd_y hd ⟨0, Nat.succ_pos _⟩ j_rem hj0.symm]
        exact remIndex_halfOf lam x h_ext
    · by_cases hjd : j_rem.1 < σ.d
      · -- Subcase 2c: 0 < j_rem < σ.d (flipMid)
        set σ' := flipMid σ j_rem (Nat.pos_of_ne_zero hj0) hjd
        have hj_good' : IsGoodRemoval lam σ' ⟨j_rem.1, j_rem.2⟩ := by
          intro i hi
          rcases hj_rem_good i hi with ⟨k, hkne, hk_eq⟩
          refine ⟨⟨k.1, k.2⟩, ?_, ?_⟩
          · intro heq; apply hkne; exact Fin.ext (congrArg Fin.val heq)
          · rw [flipMid_vertex_ne σ j_rem (Nat.pos_of_ne_zero hj0) hjd k hkne]
            exact hk_eq
        have hσ' : Happy lam σ' := fun i hi => let ⟨k, _, hk⟩ := hj_good' i hi; ⟨k, hk⟩
        rw [flipHalf_of_flipMid hM lam h_range h_antipodal h_no x h_ext hj0 hjd hd hσ']
        set y := halfOf lam σ' hσ' hd ⟨j_rem.1, j_rem.2⟩
        have h_not2 := halfOf_not_ext lam σ' hσ' hd ⟨j_rem.1, j_rem.2⟩
        have hj_rem2 := halfOf_remIndex lam σ' hσ' hd ⟨j_rem.1, j_rem.2⟩ hj_good'
        have hj0_f : (remIndex lam y h_not2).1 ≠ 0 := by rw [hj_rem2]; exact hj0
        have hjd_t : (remIndex lam y h_not2).1 < σ'.d := by rw [hj_rem2]; exact hjd
        have hd_y : 0 < y.1.1.1.d := hd
        have hjd_t_y : (remIndex lam y h_not2).1 < y.1.1.1.d := hjd_t
        have h_eq_mid : flipMid y.1.1.1 (remIndex lam y h_not2) (Nat.pos_of_ne_zero hj0_f) hjd_t_y = σ := by
          have : flipMid y.1.1.1 (remIndex lam y h_not2) (Nat.pos_of_ne_zero hj0_f) hjd_t_y =
              flipMid σ' ⟨j_rem.1, j_rem.2⟩ (Nat.pos_of_ne_zero hj0) hjd := by
            congr 1
            ext; exact hj_rem2
          rw [this]
          exact flipMid_flipMid σ j_rem (Nat.pos_of_ne_zero hj0) hjd
        have hσ'' : Happy lam (flipMid y.1.1.1 (remIndex lam y h_not2) (Nat.pos_of_ne_zero hj0_f) hjd_t_y) := by
          rw [h_eq_mid]; exact x.1.1.2
        rw [flipHalf_of_flipMid hM lam h_range h_antipodal h_no y h_not2 hj0_f hjd_t_y hd_y hσ'']
        rw [halfOf_congr lam h_eq_mid hσ'' x.1.1.2 hd_y hd ⟨(remIndex lam y h_not2).1, hjd_t_y.trans_le (Nat.le_refl _) |>.trans (Nat.lt_succ_self _)⟩ j_rem hj_rem2]
        exact remIndex_halfOf lam x h_ext
      · by_cases h_nz : σ.v₀ (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) ≠ 0
        · -- Subcase 2d: j_rem = σ.d, h_nz (flipLast)
          set σ' := flipLast σ hd h_nz
          have hj_last : j_rem.1 = σ.d := by have h2 : j_rem.1 < σ.d + 1 := j_rem.2; omega
          have hj_good' : IsGoodRemoval lam σ' ⟨0, Nat.succ_pos _⟩ := by
            intro i hi
            rcases hj_rem_good i hi with ⟨k, hkne, hk_eq⟩
            have hk_lt : k.1 < σ.d := by
              have hkne' : k.1 ≠ j_rem.1 := fun h => hkne (Fin.ext h)
              have := k.2; dsimp [TuckerSimplex.d] at this hj_last ⊢; omega
            refine ⟨⟨k.1 + 1, by dsimp [TuckerSimplex.d, σ', flipLast]; dsimp [TuckerSimplex.d] at hk_lt; omega⟩, ?_, ?_⟩
            · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
            · rw [flipLast_vertex_pos σ hd h_nz (k.1 + 1) (Nat.succ_pos _) (by omega)]
              have h_v : σ.vertex ⟨k.1 + 1 - 1, by have := k.2; dsimp [TuckerSimplex.d] at this ⊢; omega⟩ =
                  σ.vertex k := congrArg σ.vertex (Fin.ext (by dsimp only; omega))
              rw [h_v]; exact hk_eq
          have hσ' : Happy lam σ' := fun i hi => let ⟨k, _, hk⟩ := hj_good' i hi; ⟨k, hk⟩
          rw [flipHalf_of_flipLast hM lam h_range h_antipodal h_no x h_ext hj0 hjd hd h_nz hσ']
          set y := halfOf lam σ' hσ' hd ⟨0, Nat.succ_pos _⟩
          have h_not2 := halfOf_not_ext lam σ' hσ' hd ⟨0, Nat.succ_pos _⟩
          have hj_rem2 := halfOf_remIndex lam σ' hσ' hd ⟨0, Nat.succ_pos _⟩ hj_good'
          have hj0_t : (remIndex lam y h_not2).1 = 0 := hj_rem2
          have hd_y : 0 < y.1.1.1.d := hd
          have h_bnd_f : ¬ ((y.1.1.1.ε (y.1.1.1.π ⟨0, hd_y⟩) = 1 ∧ y.1.1.1.v₀ (y.1.1.1.π ⟨0, hd_y⟩) + 1 = M) ∨
              (y.1.1.1.ε (y.1.1.1.π ⟨0, hd_y⟩) = -1 ∧ y.1.1.1.v₀ (y.1.1.1.π ⟨0, hd_y⟩) - 1 = -(M : ℤ))) := by
            dsimp only [y, halfOf, σ', flipLast, TuckerSimplex.d]
            have h_mod : (0 + suppCard σ.ε - 1) % suppCard σ.ε = suppCard σ.ε - 1 := by
              rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hd Nat.one_pos)]
            have h_pi : σ.π ⟨(0 + suppCard σ.ε - 1) % suppCard σ.ε, Nat.mod_lt _ hd⟩ =
                σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩ := congrArg σ.π (Fin.ext h_mod)
            rw [h_pi]
            simp only [↓reduceIte]
            rcases σ.hv₀_sign (σ.π ⟨suppCard σ.ε - 1, Nat.sub_lt hd Nat.one_pos⟩) with ⟨_, h1, h2⟩
            rintro (⟨h_e, h_v⟩ | ⟨h_e, h_v⟩)
            · linarith [(h1 h_e).2]
            · linarith [(h2 h_e).1]
          have h_int2 : (y.1.1.1.ε (y.1.1.1.π ⟨0, hd_y⟩) = 1 → y.1.1.1.v₀ (y.1.1.1.π ⟨0, hd_y⟩) + 1 < M) ∧
              (y.1.1.1.ε (y.1.1.1.π ⟨0, hd_y⟩) = -1 → -(M : ℤ) < y.1.1.1.v₀ (y.1.1.1.π ⟨0, hd_y⟩) - 1) := by
            rcases y.1.1.1.hv₀_sign (y.1.1.1.π ⟨0, hd_y⟩) with ⟨_, h1, h2⟩
            refine ⟨fun he => ?_, fun he => ?_⟩
            · have := (h1 he).2; have : y.1.1.1.v₀ (y.1.1.1.π ⟨0, hd_y⟩) + 1 ≠ M := fun eq => h_bnd_f (Or.inl ⟨he, eq⟩); omega
            · have := (h2 he).1; have : y.1.1.1.v₀ (y.1.1.1.π ⟨0, hd_y⟩) - 1 ≠ -(M : ℤ) := fun eq => h_bnd_f (Or.inr ⟨he, eq⟩); omega
          have h_back : flipZero y.1.1.1 hd_y h_int2 = σ := flipZero_flipLast σ hd h_nz h_int2
          have hσ'' : Happy lam (flipZero y.1.1.1 hd_y h_int2) := by rw [h_back]; exact x.1.1.2
          rw [flipHalf_of_flipZero hM lam h_range h_antipodal h_no y h_not2 hj0_t hd_y h_bnd_f h_int2 hσ'']
          rw [halfOf_congr lam h_back hσ'' x.1.1.2 hd_y hd ⟨(flipZero y.1.1.1 hd_y h_int2).d, Nat.lt_succ_self _⟩ j_rem
            (by dsimp [TuckerSimplex.d, flipZero, y, halfOf, σ', flipLast]; exact hj_last.symm)]
          exact remIndex_halfOf lam x h_ext
        · -- Subcase 2e: j_rem = σ.d, h_zero (dropLast)
          have h_zero : σ.v₀ (σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩) = 0 := not_not.mp h_nz
          have h_drop := flipHalf_of_dropLast hM lam h_range h_antipodal h_no x h_ext hj0 hjd hd h_zero
          set y := flipHalf hM lam h_range h_antipodal h_no x
          set σ' := dropLast σ hd h_zero
          have hj_last : j_rem.1 = σ.d := by have h2 : j_rem.1 < σ.d + 1 := j_rem.2; omega
          let i_last := σ.π ⟨σ.d - 1, Nat.sub_lt hd Nat.one_pos⟩
          have h_ex_last := hj_rem_good i_last (σ.hπ_supp _)
          let k_last := h_ex_last.choose
          have hk_last_ne : k_last ≠ j_rem := h_ex_last.choose_spec.1
          have hk_last_eq : lam (σ.vertex k_last) = expLbl σ i_last := h_ex_last.choose_spec.2
          have hk_last_lt : k_last.1 < σ.d := by
            have hkne' : k_last.1 ≠ j_rem.1 := fun h => hk_last_ne (Fin.ext h)
            have := k_last.2; dsimp [TuckerSimplex.d] at this hj_last ⊢; omega
          let k' : Fin (σ'.d + 1) := ⟨k_last.1, by
            dsimp [TuckerSimplex.d, σ', dropLast]
            rw [suppCard_erase _ _ (σ.hπ_supp _)]
            dsimp [TuckerSimplex.d] at hk_last_lt; omega⟩
          have hk'_not_exp : ∀ i : Fin n, σ'.ε i ≠ 0 → lam (σ'.vertex k') ≠ expLbl σ' i := by
            intro i hi heq
            rw [dropLast_vertex σ hd h_zero k_last.1 hk_last_lt, hk_last_eq] at heq
            have hi_ne : i ≠ i_last := by
              intro h; subst h; dsimp only [σ', dropLast] at hi; simp only [i_last, ↓reduceIte] at hi; exact hi rfl
            have hε_eq : σ'.ε i = σ.ε i := by dsimp only [σ', dropLast]; simp only [hi_ne, i_last, ↓reduceIte]
            have heq2 : expLbl σ i_last = expLbl σ i := by
              dsimp only [expLbl] at heq ⊢; rw [← hε_eq]; exact heq
            exact hi_ne (expLbl_inj σ _ _ (σ.hπ_supp _) (by rw [← hε_eq]; exact hi) heq2).symm
          have hk'_not_exp_y : ∀ i : Fin n, y.1.1.1.ε i ≠ 0 →
              lam (y.1.1.1.vertex ⟨k'.1, by rw [show y.1.1.1.d = σ'.d by rw [h_drop.1]]; exact k'.2⟩) ≠ expLbl y.1.1.1 i := by
            have heq := h_drop.1
            have : ∀ (σ₁ σ₂ : TuckerSimplex n M) (h : σ₁ = σ₂) (k : Fin (σ₂.d + 1)),
                (∀ i, σ₂.ε i ≠ 0 → lam (σ₂.vertex k) ≠ expLbl σ₂ i) →
                (∀ i, σ₁.ε i ≠ 0 → lam (σ₁.vertex ⟨k.1, by rw [h]; exact k.2⟩) ≠ expLbl σ₁ i) := by
              rintro _ _ rfl _ hk; exact hk
            exact this y.1.1.1 σ' heq k' hk'_not_exp
          have h_is_ext : isExtend lam y := by
            refine ⟨h_drop.2, ?_⟩
            rcases happy_good_dichotomy lam y.1.1.1 y.1.1.2 with ⟨_, _, _, h_all_exp, _⟩ | hB
            · exfalso
              rcases h_all_exp ⟨k'.1, by rw [show y.1.1.1.d = σ'.d by rw [h_drop.1]]; exact k'.2⟩ with ⟨i, hi, heq⟩
              exact hk'_not_exp_y i hi heq
            · exact hB
          rw [flipHalf_of_ext hM lam h_range h_antipodal h_no y h_is_ext]
          have hj₀_eq : h_is_ext.2.choose = ⟨k'.1, by rw [show y.1.1.1.d = σ'.d by rw [h_drop.1]]; exact k'.2⟩ := by
            by_contra hne
            have hf_ex : ∀ m : Fin y.1.1.1.d,
                ∃ j : Fin (y.1.1.1.d + 1), j ≠ h_is_ext.2.choose ∧ lam (y.1.1.1.vertex j) = expLbl y.1.1.1 (y.1.1.1.π m) := by
              intro m
              have hgood0 : IsGoodRemoval lam y.1.1.1 h_is_ext.2.choose := (h_is_ext.2.choose_spec.2 _).mpr rfl
              exact hgood0 (y.1.1.1.π m) (y.1.1.1.hπ_supp m)
            let g : Fin y.1.1.1.d → { j : Fin (y.1.1.1.d + 1) // j ≠ h_is_ext.2.choose } :=
              fun m => ⟨(hf_ex m).choose, (hf_ex m).choose_spec.1⟩
            have hg_inj : Function.Injective g := by
              intro m₁ m₂ hm
              have hval : (hf_ex m₁).choose = (hf_ex m₂).choose := congrArg Subtype.val hm
              have heq : expLbl y.1.1.1 (y.1.1.1.π m₁) = expLbl y.1.1.1 (y.1.1.1.π m₂) := by
                rw [← (hf_ex m₁).choose_spec.2, ← (hf_ex m₂).choose_spec.2, hval]
              exact y.1.1.1.hπ_inj (expLbl_inj y.1.1.1 _ _ (y.1.1.1.hπ_supp m₁) (y.1.1.1.hπ_supp m₂) heq)
            have hg_surj : Function.Surjective g :=
              (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [Fintype.card_subtype_compl]⟩ |>.2
            rcases hg_surj ⟨⟨k'.1, by rw [show y.1.1.1.d = σ'.d by rw [h_drop.1]]; exact k'.2⟩, Ne.symm hne⟩ with ⟨m, hm⟩
            have hval : (hf_ex m).choose = ⟨k'.1, by rw [show y.1.1.1.d = σ'.d by rw [h_drop.1]]; exact k'.2⟩ := congrArg Subtype.val hm
            have heq := (hf_ex m).choose_spec.2
            rw [hval] at heq
            exact hk'_not_exp_y (y.1.1.1.π m) (y.1.1.1.hπ_supp m) heq
          have h_ext_eq : (flipExtendStep hM lam h_range h_no y h_is_ext).1.1.1 = σ := by
            dsimp only [flipExtendStep, flipExtendSimplex]
            have h_v_eq : y.1.1.1.vertex h_is_ext.2.choose = σ'.vertex k' := by
              rw [hj₀_eq]
              have heq := h_drop.1
              have : ∀ (σ₁ σ₂ : TuckerSimplex n M) (h : σ₁ = σ₂) (k : Fin (σ₂.d + 1)),
                  σ₁.vertex ⟨k.1, by rw [h]; exact k.2⟩ = σ₂.vertex k := by rintro _ _ rfl _; rfl
              exact this y.1.1.1 σ' heq k'
            have h_lbl_eq : lam (y.1.1.1.vertex h_is_ext.2.choose) = expLbl σ i_last := by
              rw [h_v_eq, dropLast_vertex σ hd h_zero k_last.1 hk_last_lt, hk_last_eq]
            have hi_new_eq : (⟨(lam (y.1.1.1.vertex h_is_ext.2.choose)).natAbs - 1, by
                have hr := h_range (y.1.1.1.vertex h_is_ext.2.choose)
                have hpos : 0 < (lam (y.1.1.1.vertex h_is_ext.2.choose)).natAbs := Int.natAbs_pos.mpr hr.1
                omega⟩ : Fin n) = i_last := by
              ext; dsimp only; rw [h_lbl_eq]
              dsimp only [expLbl]
              have hε1 : (σ.ε i_last).natAbs = 1 := by
                rcases σ.hε i_last with h | h | h <;> [simp [h]; exact absurd h (σ.hπ_supp _); simp [h]]
              rw [Int.natAbs_mul, hε1, one_mul]
              have hpos : ((i_last.1 : ℤ) + 1).natAbs = i_last.1 + 1 := by omega
              rw [hpos]; omega
            have hs_new_eq : (if 0 < lam (y.1.1.1.vertex h_is_ext.2.choose) then (1 : ℤ) else -1) = σ.ε i_last := by
              rw [h_lbl_eq]; dsimp only [expLbl]
              rcases σ.hε i_last with h | h | h
              · simp [h]
              · exact absurd h (σ.hπ_supp _)
              · simp [h]
            have hs_or : σ.ε i_last = 1 ∨ σ.ε i_last = -1 := by
              rcases σ.hε i_last with h | h | h <;> [right; exact absurd h (σ.hπ_supp _); left] <;> exact h
            have hi_zero_last : σ'.ε i_last = 0 := by
              dsimp only [σ', dropLast, i_last]; simp only [↓reduceIte]
            have h_base := extendSimplex_dropLast hM σ hd h_zero hi_zero_last hs_or
            change extendSimplex hM y.1.1.1 (flipExtend_iNew lam h_range y h_is_ext)
              (flipExtend_hiZero lam h_range h_no y h_is_ext) (flipExtend_sNew lam y h_is_ext)
              (flipExtend_hsNew lam y h_is_ext) = σ
            have h_ext_y : ∀ (σ₁ σ₂ : TuckerSimplex n M) (h : σ₁ = σ₂) (i₁ i₂ : Fin n) (hi : i₁ = i₂)
                (h1 : σ₁.ε i₁ = 0) (h2 : σ₂.ε i₂ = 0) (s₁ s₂ : ℤ) (hs : s₁ = s₂)
                (hs1 : s₁ = 1 ∨ s₁ = -1) (hs2 : s₂ = 1 ∨ s₂ = -1),
                extendSimplex hM σ₁ i₁ h1 s₁ hs1 = extendSimplex hM σ₂ i₂ h2 s₂ hs2 := by
              rintro _ _ rfl _ _ rfl _ _ _ _ rfl _ _; rfl
            exact (h_ext_y y.1.1.1 σ' h_drop.1 _ i_last hi_new_eq _ hi_zero_last _ _ hs_new_eq _ hs_or).trans h_base
          dsimp only [flipExtendStep]
          have h_ext_eq' : flipExtendSimplex hM lam h_range h_no y h_is_ext = σ := h_ext_eq
          have hd_ext : 0 < (flipExtendSimplex hM lam h_range h_no y h_is_ext).d := by
            rw [h_ext_eq']; exact hd
          rw [halfOf_congr lam h_ext_eq' (flipExtendSimplex_happy hM lam h_range h_no y h_is_ext)
            x.1.1.2 hd_ext hd ⟨(flipExtendSimplex hM lam h_range h_no y h_is_ext).d, Nat.lt_succ_self _⟩
            j_rem (by rw [h_ext_eq']; exact hj_last.symm)]
          exact remIndex_halfOf lam x h_ext

open Classical in
private lemma flipHalf_ne {n M : ℕ} (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) → lam (-v) = -lam v)
    (h_no : ¬ ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)), lam (σ.vertex j₁) = -lam (σ.vertex j₂))
    (x : ValidHalfEdge n M lam) :
    flipHalf hM lam h_range h_antipodal h_no x ≠ x := by
  intro h_eq
  dsimp only [flipHalf] at h_eq
  split_ifs at h_eq with h_ext hj0 h_bnd hjd h_nz
  · -- extend increases dimension by 1
    have hd_eq : (flipExtendStep hM lam h_range h_no x h_ext).1.1.1.d = x.1.1.1.d :=
      congrArg (fun z => z.1.1.1.d) h_eq
    change (flipExtendSimplex hM lam h_range h_no x h_ext).d = x.1.1.1.d at hd_eq
    rw [flipExtendSimplex_d] at hd_eq
    omega
  · -- negSimplex flips sign on coordinate π 0
    have hε_eq : (negSimplex x.1.1.1).ε = x.1.1.1.ε := congrArg (fun z => z.1.1.1.ε) h_eq
    have hd := hd_of_not_ext lam x h_ext
    have h0 := congrFun hε_eq (x.1.1.1.π ⟨0, hd⟩)
    dsimp only [negSimplex, Pi.neg_apply] at h0
    have hnz := x.1.1.1.hπ_supp ⟨0, hd⟩
    omega
  · -- flipZero maps j_rem = 0 to j_rem' = d > 0
    have hd := hd_of_not_ext lam x h_ext
    have h_int : (x.1.1.1.ε (x.1.1.1.π ⟨0, hd⟩) = 1 → x.1.1.1.v₀ (x.1.1.1.π ⟨0, hd⟩) + 1 < M) ∧
        (x.1.1.1.ε (x.1.1.1.π ⟨0, hd⟩) = -1 → -(M : ℤ) < x.1.1.1.v₀ (x.1.1.1.π ⟨0, hd⟩) - 1) := by
      rcases x.1.1.1.hv₀_sign (x.1.1.1.π ⟨0, hd⟩) with ⟨_, h1, h2⟩
      push Not at h_bnd
      constructor <;> intro hε
      · exact lt_of_le_of_ne (by linarith [(h1 hε).2]) (h_bnd.1 hε)
      · exact lt_of_le_of_ne (by linarith [(h2 hε).1]) (Ne.symm (h_bnd.2 hε))
    have hσ'_happy : Happy lam (flipZero x.1.1.1 hd h_int) := by
      intro i hi
      rcases remIndex_good lam x h_ext i hi with ⟨k, hkne, hk_eq⟩
      have hk_pos : 0 < k.1 := by by_contra hk0; apply hkne; exact Fin.ext (by omega)
      refine ⟨⟨k.1 - 1, by
        dsimp [TuckerSimplex.d, flipZero]; have := k.2; dsimp [TuckerSimplex.d] at this; omega⟩, ?_⟩
      rw [flipZero_vertex_lt x.1.1.1 hd h_int (k.1 - 1) (by have := k.2; dsimp [TuckerSimplex.d] at this; omega)]
      have h_v : x.1.1.1.vertex ⟨k.1 - 1 + 1, by have := k.2; dsimp [TuckerSimplex.d] at this ⊢; omega⟩ =
          x.1.1.1.vertex k := congrArg x.1.1.1.vertex (Fin.ext (by dsimp only; omega))
      rw [h_v]; exact hk_eq
    have h_not2 := halfOf_not_ext lam (flipZero x.1.1.1 hd h_int) hσ'_happy hd ⟨(flipZero x.1.1.1 hd h_int).d, Nat.lt_succ_self _⟩
    have hj_good' : IsGoodRemoval lam (flipZero x.1.1.1 hd h_int)
        ⟨(flipZero x.1.1.1 hd h_int).d, Nat.lt_succ_self _⟩ := by
      intro i hi
      rcases remIndex_good lam x h_ext i hi with ⟨k, hkne, hk_eq⟩
      have hk_pos : 0 < k.1 := by by_contra hk0; apply hkne; exact Fin.ext (by omega)
      refine ⟨⟨k.1 - 1, by
        dsimp [TuckerSimplex.d, flipZero]; have := k.2; dsimp [TuckerSimplex.d] at this; omega⟩, ?_, ?_⟩
      · intro heq; have := congrArg Fin.val heq
        dsimp [TuckerSimplex.d, flipZero] at this; have := k.2; dsimp [TuckerSimplex.d] at this; omega
      · rw [flipZero_vertex_lt x.1.1.1 hd h_int (k.1 - 1) (by have := k.2; dsimp [TuckerSimplex.d] at this; omega)]
        have h_v : x.1.1.1.vertex ⟨k.1 - 1 + 1, by have := k.2; dsimp [TuckerSimplex.d] at this ⊢; omega⟩ =
            x.1.1.1.vertex k := congrArg x.1.1.1.vertex (Fin.ext (by dsimp only; omega))
        rw [h_v]; exact hk_eq
    have h1 := halfOf_remIndex lam (flipZero x.1.1.1 hd h_int) hσ'_happy hd
      ⟨(flipZero x.1.1.1 hd h_int).d, Nat.lt_succ_self _⟩ hj_good'
    have h2 : ∀ (y : ValidHalfEdge n M lam) (hy : ¬ isExtend lam y),
        y = x → (remIndex lam y hy).1 = (remIndex lam x h_ext).1 := by
      rintro y hy rfl; rfl
    have h_rem_eq := h2 _ h_not2 h_eq
    rw [h1] at h_rem_eq
    dsimp only [TuckerSimplex.d, flipZero] at h_rem_eq
    rw [hj0] at h_rem_eq
    dsimp [TuckerSimplex.d] at hd
    omega
  · -- flipMid swaps π (j_rem - 1) and π j_rem
    have hπ_eq : flipMid x.1.1.1 (remIndex lam x h_ext) (Nat.pos_of_ne_zero hj0) hjd = x.1.1.1 :=
      congrArg (fun z => z.1.1.1) h_eq
    dsimp only [TuckerSimplex.d] at hjd
    let idx := (remIndex lam x h_ext).1 - 1
    let g : TuckerSimplex n M → ℕ := fun σ => if h : idx < σ.d then (σ.π ⟨idx, h⟩).1 else 0
    have h1 := congrArg g hπ_eq
    have h_idx_lt : idx < x.1.1.1.d := by dsimp [idx, TuckerSimplex.d]; omega
    dsimp only [g] at h1
    simp only [h_idx_lt, ↓reduceDIte, flipMid] at h1
    rw [Equiv.swap_apply_left] at h1
    have hinj := congrArg Fin.val (x.1.1.1.hπ_inj (Fin.ext h1))
    dsimp only at hinj
    omega
  · -- flipLast maps j_rem = d > 0 to j_rem' = 0
    have hd := hd_of_not_ext lam x h_ext
    have hj_last : (remIndex lam x h_ext).1 = x.1.1.1.d := by have := (remIndex lam x h_ext).2; omega
    have hσ'_happy : Happy lam (flipLast x.1.1.1 hd h_nz) := by
      intro i hi
      rcases remIndex_good lam x h_ext i hi with ⟨k, hkne, hk_eq⟩
      have hk_lt : k.1 < x.1.1.1.d := by
        have hkne' : k.1 ≠ (remIndex lam x h_ext).1 := fun h => hkne (Fin.ext h)
        have := k.2; dsimp [TuckerSimplex.d] at this hj_last ⊢; omega
      refine ⟨⟨k.1 + 1, by dsimp [TuckerSimplex.d, flipLast] at hk_lt ⊢; omega⟩, ?_⟩
      rw [flipLast_vertex_pos x.1.1.1 hd h_nz (k.1 + 1) (Nat.succ_pos _) (by omega)]
      have h_v : x.1.1.1.vertex ⟨k.1 + 1 - 1, by have := k.2; dsimp [TuckerSimplex.d] at this ⊢; omega⟩ =
          x.1.1.1.vertex k := congrArg x.1.1.1.vertex (Fin.ext (by dsimp only; omega))
      rw [h_v]; exact hk_eq
    have h_not2 := halfOf_not_ext lam (flipLast x.1.1.1 hd h_nz) hσ'_happy hd ⟨0, Nat.succ_pos _⟩
    have hj_good' : IsGoodRemoval lam (flipLast x.1.1.1 hd h_nz) ⟨0, Nat.succ_pos _⟩ := by
      intro i hi
      rcases remIndex_good lam x h_ext i hi with ⟨k, hkne, hk_eq⟩
      have hk_lt : k.1 < x.1.1.1.d := by
        have hkne' : k.1 ≠ (remIndex lam x h_ext).1 := fun h => hkne (Fin.ext h)
        have := k.2; dsimp [TuckerSimplex.d] at this hj_last ⊢; omega
      refine ⟨⟨k.1 + 1, by dsimp [TuckerSimplex.d, flipLast] at hk_lt ⊢; omega⟩, ?_, ?_⟩
      · intro heq; have := congrArg Fin.val heq; change k.1 + 1 = 0 at this; omega
      · rw [flipLast_vertex_pos x.1.1.1 hd h_nz (k.1 + 1) (Nat.succ_pos _) (by omega)]
        have h_v : x.1.1.1.vertex ⟨k.1 + 1 - 1, by have := k.2; dsimp [TuckerSimplex.d] at this ⊢; omega⟩ =
            x.1.1.1.vertex k := congrArg x.1.1.1.vertex (Fin.ext (by dsimp only; omega))
        rw [h_v]; exact hk_eq
    have h1 := halfOf_remIndex lam (flipLast x.1.1.1 hd h_nz) hσ'_happy hd ⟨0, Nat.succ_pos _⟩ hj_good'
    have h2 : ∀ (y : ValidHalfEdge n M lam) (hy : ¬ isExtend lam y),
        y = x → (remIndex lam y hy).1 = (remIndex lam x h_ext).1 := by
      rintro y hy rfl; rfl
    have h_rem_eq := h2 _ h_not2 h_eq
    rw [h1] at h_rem_eq
    dsimp only at h_rem_eq
    omega
  · -- dropLast decreases dimension by 1
    have hd := hd_of_not_ext lam x h_ext
    have hd_eq : (dropLast x.1.1.1 hd (not_not.mp h_nz)).d = x.1.1.1.d := congrArg (fun z => z.1.1.1.d) h_eq
    dsimp only [TuckerSimplex.d, dropLast] at hd_eq
    rw [suppCard_erase _ _ (x.1.1.1.hπ_supp _)] at hd_eq
    dsimp [TuckerSimplex.d] at hd
    omega

end TuckerProof

/-- **Tucker's Combinatorial Lemma**:
Let `M ≥ 1` and let `lam : GridPt n M → ℤ` be a labeling with values in `{±1, ..., ±n}`
(never `0`) such that `lam (-v) = -lam v` for all boundary points `v` (where `∃ i, |v i| = M`).
Then there exist two vertices `u, w` of some simplex in the triangulation such that
`lam u = -lam w`. -/
theorem tucker_lemma (n M : ℕ) (hM : 1 ≤ M) (lam : GridPt n M → ℤ)
    (h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n)
    (h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) →
      lam (-v) = -lam v) :
    ∃ (σ : TuckerSimplex n M) (j₁ j₂ : Fin (σ.d + 1)),
      lam (σ.vertex j₁) = -lam (σ.vertex j₂) := by
  classical
  by_contra h_no
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    let v0 : GridPt 0 M := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    have hv := h_range v0
    omega
  have h_fin_hs : Finite { σ : TuckerSimplex n M // Happy lam σ } := by
    have := tuckerSimplex_finite n M
    infer_instance
  let : Fintype { σ : TuckerSimplex n M // Happy lam σ } := Fintype.ofFinite _
  have h_odd : Odd (Fintype.card (ValidHalfEdge n M lam)) := by
    convert fintype_card_odd_of_unique_half
      (fun (x : { σ : TuckerSimplex n M // Happy lam σ }) (b : Bool) =>
        ¬ (x.1 = startSimplex n M ∧ b = false))
      ⟨startSimplex n M, startSimplex_happy lam⟩ (by simp) (by simp) (fun ⟨σ, hσ⟩ hne => by
        simp only [ne_eq, Subtype.mk.injEq] at hne ⊢
        simp [hne])
  have h_even : Even (Fintype.card (ValidHalfEdge n M lam)) :=
    fintype_card_even_of_fixed_point_free_involution
      (flipHalf hM lam h_range h_antipodal h_no)
      (flipHalf_inv hM lam h_range h_antipodal h_no)
      (flipHalf_ne hM lam h_range h_antipodal h_no)
  exact Nat.not_even_iff_odd.mpr h_odd h_even

end Tucker

section BorsukUlamTheorem

open Metric

private lemma tuckerSimplex_vertex_diff_le_one {n M : ℕ} (σ : TuckerSimplex n M)
    (j₁ j₂ : Fin (σ.d + 1)) (i : Fin n) :
    |(σ.vertex j₁).1 i - (σ.vertex j₂).1 i| ≤ 1 := by
  dsimp only [TuckerSimplex.vertex]
  rcases σ.hε i with h | h | h <;> split_ifs <;> simp [h]

private noncomputable def maxAbs {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i => |y i|)

private lemma maxAbs_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ maxAbs y := by
  dsimp only [maxAbs]
  have h : ∀ s : Finset (Fin n), 0 ≤ s.fold max 0 (fun i => |y i|) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
  exact h Finset.univ

private lemma abs_le_maxAbs {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : |y i| ≤ maxAbs y := by
  dsimp only [maxAbs]
  have h : ∀ s : Finset (Fin n), i ∈ s → |y i| ≤ s.fold max 0 (fun j => |y j|) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      intro hi
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hi with rfl | hs
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih hs)
  exact h Finset.univ (Finset.mem_univ i)

private lemma exists_eq_maxAbs {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    ∃ i : Fin n, |y i| = maxAbs y := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|) hne
  refine ⟨i, le_antisymm (abs_le_maxAbs y i) ?_⟩
  have h : ∀ s : Finset (Fin n), (∀ b ∈ s, |y b| ≤ |y i|) →
      s.fold max 0 (fun j => |y j|) ≤ |y i| := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simp [abs_nonneg]
    | @insert a s ha ih =>
      intro hs
      rw [Finset.fold_insert ha]
      exact max_le (hs a (Finset.mem_insert_self a s))
        (ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)))
  exact h Finset.univ (fun b hb => hi b hb)

private lemma maxAbs_le_of_forall {n : ℕ} (y : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |y i| ≤ c) : maxAbs y ≤ c := by
  dsimp only [maxAbs]
  have h' : ∀ s : Finset (Fin n), s.fold max 0 (fun i => |y i|) ≤ c := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using hc
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (h a) ih
  exact h' Finset.univ

private lemma continuous_maxAbs {n : ℕ} : Continuous (maxAbs (n := n)) := by
  have h : ∀ s : Finset (Fin n), Continuous (fun y : Fin n → ℝ => s.fold max 0 (fun i => |y i|)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.fold_insert ha]
      exact (continuous_abs.comp (continuous_apply a)).max ih
  exact h Finset.univ

private noncomputable def cubeLift {n : ℕ} (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc y (1 - maxAbs y))

private lemma continuous_cubeLift {n : ℕ} : Continuous (cubeLift (n := n)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.snoc_last]; exact continuous_const.sub continuous_maxAbs
  · intro i
    simpa [Fin.snoc_castSucc] using continuous_apply i

private lemma cubeLift_ne_zero {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    cubeLift y ≠ 0 := by
  intro h0
  have hcoord : ∀ j : Fin (n + 1), (cubeLift y) j = 0 := fun j => by rw [h0]; rfl
  have hlast := hcoord (Fin.last n)
  dsimp only [cubeLift] at hlast
  simp only [Fin.snoc_last] at hlast
  have hmax1 : maxAbs y = 1 := by linarith
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    have : maxAbs y = 0 := by
      apply le_antisymm (maxAbs_le_of_forall y le_rfl (fun i => Fin.elim0 i)) (maxAbs_nonneg y)
    linarith
  obtain ⟨i, hi⟩ := exists_eq_maxAbs hn y
  have hi0 := hcoord i.castSucc
  dsimp only [cubeLift] at hi0
  simp only [Fin.snoc_castSucc] at hi0
  rw [hi0, abs_zero] at hi
  linarith

private noncomputable def cubeToSphere {n : ℕ} (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (‖cubeLift y‖)⁻¹ • cubeLift y

private lemma cubeToSphere_mem {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    cubeToSphere y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  dsimp only [cubeToSphere]
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (cubeLift_ne_zero y hy))

private lemma cubeToSphere_neg_of_bnd {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1)
    (hbnd : ∃ i, |y i| = 1) :
    cubeToSphere (-y) = -cubeToSphere y := by
  have hmax : maxAbs y = 1 := by
    obtain ⟨i, hi⟩ := hbnd
    exact le_antisymm (maxAbs_le_of_forall y zero_le_one hy) (hi ▸ abs_le_maxAbs y i)
  have hmax_neg : maxAbs (-y) = 1 := by
    have : maxAbs (-y) = maxAbs y := by
      dsimp only [maxAbs]
      simp only [Pi.neg_apply, abs_neg]
    rw [this, hmax]
  have h_lift : cubeLift (-y) = -cubeLift y := by
    ext j
    dsimp only [cubeLift]
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc_last, hmax, hmax_neg]
    · intro i; simp [Fin.snoc_castSucc]
  dsimp only [cubeToSphere]
  rw [h_lift, norm_neg, smul_neg]

/-- **Borsuk-Ulam Theorem**:
Every continuous map from the `n`-sphere to `ℝ^n` maps some pair of antipodal points
to the same value. -/
theorem borsuk_ulam (n : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      f x = f ⟨-x.1, by simpa only [mem_sphere_zero_iff_norm, norm_neg] using x.2⟩ := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨(WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => 1), by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        simp⟩
    refine ⟨x₀, ?_⟩
    ext i
    exact Fin.elim0 i
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let negS : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun x => ⟨-x.1, by simpa only [mem_sphere_zero_iff_norm, norm_neg] using x.2⟩
  have h_negS_cont : Continuous negS :=
    Continuous.subtype_mk (continuous_subtypeVal.neg) _
  let g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n) :=
    fun x => f x - f (negS x)
  have hg_cont : Continuous g := hf.sub (hf.comp h_negS_cont)
  by_contra h_no
  push Not at h_no
  have hg_ne : ∀ x, g x ≠ 0 := fun x hx => h_no x (sub_eq_zero.mp hx)
  let K : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hK_mem : ∀ y, y ∈ K ↔ ∀ i, |y i| ≤ 1 := fun y => by
    simp only [K, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  have hK_compact : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have h_sphere_cont : Continuous (fun y : K =>
      (⟨cubeToSphere y.1, cubeToSphere_mem y.1 ((hK_mem y.1).mp y.2)⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun y : K => (‖cubeLift y.1‖)⁻¹ • cubeLift y.1)
    exact ((continuous_cubeLift.comp continuous_subtypeVal).norm.inv₀
      (fun y => norm_ne_zero_iff.mpr (cubeLift_ne_zero y.1 ((hK_mem y.1).mp y.2)))).smul
      (continuous_cubeLift.comp continuous_subtypeVal)
  let h : K → EuclideanSpace ℝ (Fin n) :=
    fun y => g ⟨cubeToSphere y.1, cubeToSphere_mem y.1 ((hK_mem y.1).mp y.2)⟩
  have hh_cont : Continuous h := hg_cont.comp h_sphere_cont
  have hh_ne : ∀ y : K, h y ≠ 0 := fun y => hg_ne _
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  have : Nonempty K := ⟨⟨0, (hK_mem 0).mpr (fun _ => by simp)⟩⟩
  let maxH : K → ℝ := fun y => maxAbs (fun i => h y i)
  have h_maxH_cont : Continuous maxH :=
    continuous_maxAbs.comp (continuous_pi (fun i => (PiLp.continuous_apply 2 _ i).comp hh_cont))
  obtain ⟨y_min, _, hy_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty h_maxH_cont.continuousOn
  let m : ℝ := maxH y_min
  have hm_pos : 0 < m := by
    have hne0 : h y_min ≠ 0 := hh_ne y_min
    have hex : ∃ i : Fin n, h y_min i ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hne0; ext i; exact h_all i
    obtain ⟨i, hi⟩ := hex
    exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_maxAbs (fun j => h y_min j) i)
  have hm_le : ∀ y : K, m ≤ maxH y := fun y => hy_min (Set.mem_univ y)
  have hh_unif : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous hh_cont
  rw [Metric.uniformContinuous_iff] at hh_unif
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hh_unif m hm_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ)
  let M : ℕ := M₀ + 1
  have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_pos : (0 : ℝ) < M := by positivity
  have h1M_lt_δ : (1 : ℝ) / M < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : 1 / δ < (M : ℝ) := lt_trans hM₀ (by exact_mod_cast Nat.lt_succ_self M₀)
    have h2 : 1 < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  let toK : GridPt n M → K := fun v =>
    ⟨fun i => (v.1 i : ℝ) / M, (hK_mem _).mpr (fun i => by
      rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
      have hv := v.2 i
      rw [abs_le]
      exact ⟨by exact_mod_cast hv.1, by exact_mod_cast hv.2⟩)⟩
  have h_toK_neg : ∀ v : GridPt n M, (toK (-v)).1 = -(toK v).1 := fun v => by
    ext i
    change ((-v).1 i : ℝ) / M = -((v.1 i : ℝ) / M)
    have hneg : (-v).1 i = -(v.1 i) := rfl
    rw [hneg]; push_cast; ring
  have h_idx_ne : ∀ v : GridPt n M,
      (Finset.univ.filter (fun i : Fin n => m ≤ |h (toK v) i|)).Nonempty := fun v => by
    obtain ⟨i, hi⟩ := exists_eq_maxAbs hn (fun i => h (toK v) i)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    rw [hi]
    exact hm_le (toK v)
  let iOf : GridPt n M → Fin n := fun v =>
    (Finset.univ.filter (fun i : Fin n => m ≤ |h (toK v) i|)).min' (h_idx_ne v)
  have hiOf_ge : ∀ v : GridPt n M, m ≤ |h (toK v) (iOf v)| := fun v =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (h_idx_ne v))).2
  let lam : GridPt n M → ℤ := fun v =>
    (if 0 < h (toK v) (iOf v) then 1 else -1) * ((iOf v).1 + 1)
  have h_range : ∀ v, lam v ≠ 0 ∧ -(n : ℤ) ≤ lam v ∧ lam v ≤ n := fun v => by
    dsimp only [lam]
    have hi_lt : (iOf v).1 < n := (iOf v).2
    split_ifs <;> refine ⟨by omega, by omega, by omega⟩
  have h_antipodal : ∀ v : GridPt n M, (∃ i, v.1 i = M ∨ v.1 i = -(M : ℤ)) →
      lam (-v) = -lam v := fun v hbnd => by
    have hbnd_K : ∃ i, |(toK v).1 i| = 1 := by
      obtain ⟨i, hi⟩ := hbnd
      refine ⟨i, ?_⟩
      dsimp [toK]
      rw [abs_div, abs_of_pos hM_pos, div_eq_one_iff_eq (ne_of_gt hM_pos)]
      rcases hi with h1 | h1 <;> [rw [h1]; rw [h1]] <;> simp [abs_of_pos hM_pos]
    have h_sph_neg : cubeToSphere (toK (-v)).1 = -cubeToSphere (toK v).1 := by
      rw [h_toK_neg v]
      exact cubeToSphere_neg_of_bnd (toK v).1 ((hK_mem _).mp (toK v).2) hbnd_K
    have h_val_neg : h (toK (-v)) = -h (toK v) := by
      dsimp only [h]
      have h_eq1 : (⟨cubeToSphere (toK (-v)).1, cubeToSphere_mem _ ((hK_mem _).mp (toK (-v)).2)⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
          negS ⟨cubeToSphere (toK v).1, cubeToSphere_mem _ ((hK_mem _).mp (toK v).2)⟩ := by
        ext1; exact h_sph_neg
      rw [h_eq1]
      dsimp only [g, negS]
      have h_neg_neg : (⟨-(-cubeToSphere (toK v).1), by
          simpa only [mem_sphere_zero_iff_norm, norm_neg] using
            cubeToSphere_mem (toK v).1 ((hK_mem _).mp (toK v).2)⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
          ⟨cubeToSphere (toK v).1, cubeToSphere_mem _ ((hK_mem _).mp (toK v).2)⟩ := by
        ext1; simp
      rw [h_neg_neg]
      abel
    have hiOf_eq : iOf (-v) = iOf v := by
      dsimp only [iOf]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_val_neg, PiLp.neg_apply, abs_neg]
    have h_nz_i : h (toK v) (iOf v) ≠ 0 := by
      have := lt_of_lt_of_le hm_pos (hiOf_ge v)
      exact abs_pos.mp this
    dsimp only [lam]
    rw [hiOf_eq, h_val_neg, PiLp.neg_apply]
    rcases lt_trichotomy (h (toK v) (iOf v)) 0 with hlt | heq | hgt
    · have h1 : ¬ 0 < h (toK v) (iOf v) := not_lt.mpr (le_of_lt hlt)
      have h2 : 0 < -h (toK v) (iOf v) := neg_pos.mpr hlt
      simp only [h1, h2, ↓reduceIte]
      ring
    · exact absurd heq h_nz_i
    · have h1 : 0 < h (toK v) (iOf v) := hgt
      have h2 : ¬ 0 < -h (toK v) (iOf v) := not_lt.mpr (le_of_lt (neg_neg_of_pos hgt))
      simp only [h1, h2, ↓reduceIte]
      ring
  obtain ⟨σ, j₁, j₂, h_opp⟩ := tucker_lemma n M hM lam h_range h_antipodal
  let u := σ.vertex j₁
  let w := σ.vertex j₂
  have h_dist_uw : dist (toK u) (toK w) < δ := by
    rw [Subtype.dist_eq, dist_pi_lt_iff hδ_pos]
    intro i
    rw [Real.dist_eq]
    dsimp [toK]
    have h_diff : |((u.1 i : ℝ) - (w.1 i : ℝ))| ≤ 1 := by
      exact_mod_cast tuckerSimplex_vertex_diff_le_one σ j₁ j₂ i
    calc |(u.1 i : ℝ) / M - (w.1 i : ℝ) / M|
        = |((u.1 i : ℝ) - (w.1 i : ℝ))| / M := by
          rw [← sub_div, abs_div, abs_of_pos hM_pos]
      _ ≤ 1 / M := div_le_div_of_nonneg_right h_diff (le_of_lt hM_pos)
      _ < δ := h1M_lt_δ
  have h_close := hδ_spec h_dist_uw
  have hi_eq : iOf u = iOf w := by
    have h_abs : (lam u).natAbs = (lam w).natAbs := by rw [h_opp, Int.natAbs_neg]
    dsimp only [lam] at h_abs
    have h_sgn1 : (if 0 < h (toK u) (iOf u) then (1 : ℤ) else -1).natAbs = 1 := by
      split_ifs <;> rfl
    have h_sgn2 : (if 0 < h (toK w) (iOf w) then (1 : ℤ) else -1).natAbs = 1 := by
      split_ifs <;> rfl
    rw [Int.natAbs_mul, Int.natAbs_mul, h_sgn1, h_sgn2, one_mul, one_mul] at h_abs
    ext
    have h1 : (((iOf u).1 : ℤ) + 1).natAbs = (iOf u).1 + 1 := by omega
    have h2 : (((iOf w).1 : ℤ) + 1).natAbs = (iOf w).1 + 1 := by omega
    omega
  let i₀ := iOf u
  have h_coord_close : |h (toK u) i₀ - h (toK w) i₀| < m := by
    calc |h (toK u) i₀ - h (toK w) i₀|
        = ‖(h (toK u) - h (toK w)) i₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖h (toK u) - h (toK w)‖ := PiLp.norm_apply_le (h (toK u) - h (toK w)) i₀
      _ = dist (h (toK u)) (h (toK w)) := (dist_eq_norm _ _).symm
      _ < m := h_close
  have hu_ge : m ≤ |h (toK u) i₀| := hiOf_ge u
  have hw_ge : m ≤ |h (toK w) i₀| := by simpa only [i₀, hi_eq] using hiOf_ge w
  have h_opp_sgn : (0 < h (toK u) i₀ ∧ h (toK w) i₀ < 0) ∨
      (h (toK u) i₀ < 0 ∧ 0 < h (toK w) i₀) := by
    dsimp only [lam] at h_opp
    rw [← hi_eq] at h_opp
    have h_pos_idx : (((i₀.1 : ℤ) + 1)) ≠ 0 := by omega
    have h_sgn_opp : (if 0 < h (toK u) i₀ then (1 : ℤ) else -1) =
        -(if 0 < h (toK w) i₀ then (1 : ℤ) else -1) := by
      have : ((if 0 < h (toK u) i₀ then (1 : ℤ) else -1) +
          (if 0 < h (toK w) i₀ then (1 : ℤ) else -1)) * ((i₀.1 : ℤ) + 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd h0 h_pos_idx
    have hu_nz : h (toK u) i₀ ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm_pos hu_ge)
    have hw_nz : h (toK w) i₀ ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm_pos hw_ge)
    rcases lt_trichotomy (h (toK u) i₀) 0 with hu_neg | hu_eq | hu_pos
    · rcases lt_trichotomy (h (toK w) i₀) 0 with hw_neg | hw_eq | hw_pos
      · have h1 : ¬ 0 < h (toK u) i₀ := not_lt.mpr (le_of_lt hu_neg)
        have h2 : ¬ 0 < h (toK w) i₀ := not_lt.mpr (le_of_lt hw_neg)
        simp only [h1, h2, ↓reduceIte] at h_sgn_opp
        norm_num at h_sgn_opp
      · exact absurd hw_eq hw_nz
      · exact Or.inr ⟨hu_neg, hw_pos⟩
    · exact absurd hu_eq hu_nz
    · rcases lt_trichotomy (h (toK w) i₀) 0 with hw_neg | hw_eq | hw_pos
      · exact Or.inl ⟨hu_pos, hw_neg⟩
      · exact absurd hw_eq hw_nz
      · have h1 : 0 < h (toK u) i₀ := hu_pos
        have h2 : 0 < h (toK w) i₀ := hw_pos
        simp only [h1, h2, ↓reduceIte] at h_sgn_opp
        norm_num at h_sgn_opp
  rcases h_opp_sgn with ⟨hu_pos, hw_neg⟩ | ⟨hu_neg, hw_pos⟩
  · rw [abs_of_pos hu_pos] at hu_ge
    rw [abs_of_neg hw_neg] at hw_ge
    rw [abs_of_pos (by linarith)] at h_coord_close
    linarith
  · rw [abs_of_neg hu_neg] at hu_ge
    rw [abs_of_pos hw_pos] at hw_ge
    rw [abs_of_neg (by linarith)] at h_coord_close
    linarith

open Classical in
/-- **Lusternik-Schnirelmann Theorem (Closed Cover)**:
If the `n`-sphere is covered by `n + 1` closed sets, then at least one of them
contains a pair of antipodal points. -/
theorem lusternik_schnirelmann_closed (n : ℕ)
    (C : Fin (n + 1) → Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (h_closed : ∀ i, IsClosed (C i))
    (h_cover : ⋃ i, C i = Set.univ) :
    ∃ (i : Fin (n + 1)) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      x ∈ C i ∧ ⟨-x.1, by simpa only [mem_sphere_zero_iff_norm, norm_neg] using x.2⟩ ∈ C i := by
  let f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 fun i =>
      if (C i.castSucc).Nonempty then infDist x (C i.castSucc) else 1
  have hf : Continuous f := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i
    by_cases hne : (C i.castSucc).Nonempty
    · simp only [hne]
      exact continuous_infDist_pt (C i.castSucc)
    · simp only [hne]
      exact continuous_const
  obtain ⟨x, hx⟩ := borsuk_ulam n f hf
  let negx : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨-x.1, by simpa only [mem_sphere_zero_iff_norm, norm_neg] using x.2⟩
  by_cases h_zero : ∃ i : Fin n, f x i = 0
  · obtain ⟨i, hi⟩ := h_zero
    have hne : (C i.castSucc).Nonempty := by
      by_contra h_emp
      have : f x i = 1 := by dsimp [f]; simp [h_emp]
      linarith
    have hx_mem : x ∈ C i.castSucc := by
      have : infDist x (C i.castSucc) = 0 := by simpa [f, hne] using hi
      exact (h_closed i.castSucc).mem_iff_infDist_zero hne |>.mpr this
    have hnegx_mem : negx ∈ C i.castSucc := by
      have h_eq : f negx i = f x i := congrArg (fun v => v i) hx.symm
      have h_neg0 : f negx i = 0 := h_eq.trans hi
      have : infDist negx (C i.castSucc) = 0 := by simpa [f, hne] using h_neg0
      exact (h_closed i.castSucc).mem_iff_infDist_zero hne |>.mpr this
    exact ⟨i.castSucc, x, hx_mem, hnegx_mem⟩
  · push Not at h_zero
    have hx_not : ∀ i : Fin n, x ∉ C i.castSucc := by
      intro i hmem
      have hne : (C i.castSucc).Nonempty := ⟨x, hmem⟩
      have : infDist x (C i.castSucc) = 0 := (h_closed i.castSucc).mem_iff_infDist_zero hne |>.mp hmem
      apply h_zero i
      dsimp [f]; simp [hne, this]
    have hnegx_not : ∀ i : Fin n, negx ∉ C i.castSucc := by
      intro i hmem
      have hne : (C i.castSucc).Nonempty := ⟨negx, hmem⟩
      have : infDist negx (C i.castSucc) = 0 :=
        (h_closed i.castSucc).mem_iff_infDist_zero hne |>.mp hmem
      apply h_zero i
      have h_eq : f x i = f negx i := congrArg (fun v => v i) hx
      rw [h_eq]; dsimp [f]; simp [hne, this]
    have hx_last : x ∈ C (Fin.last n) := by
      have hmem : x ∈ ⋃ i, C i := by rw [h_cover]; trivial
      rw [Set.mem_iUnion] at hmem
      obtain ⟨i, hi⟩ := hmem
      refine Fin.lastCases (fun h => h) (fun j hj => absurd hj (hx_not j)) i hi
    have hnegx_last : negx ∈ C (Fin.last n) := by
      have hmem : negx ∈ ⋃ i, C i := by rw [h_cover]; trivial
      rw [Set.mem_iUnion] at hmem
      obtain ⟨i, hi⟩ := hmem
      refine Fin.lastCases (fun h => h) (fun j hj => absurd hj (hnegx_not j)) i hi
    exact ⟨Fin.last n, x, hx_last, hnegx_last⟩

end BorsukUlamTheorem

end BorsukUlam
