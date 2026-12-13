module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lee-Yang circle theorem

This file proves the Lee-Yang circle theorem (`Q6516611` in the Xerj Math observatory / Mathlib
1000+ list) via Asano's contraction method:

* `LeeYangCircle.asano_contraction_two`: Asano's contraction lemma for a 2-variable multiaffine
  polynomial `A + B z₁ + C z₂ + D z₁ z₂`.
* `LeeYangCircle.eval`, `LeeYangCircle.contract`: multiaffine polynomials on finite variable sets
  and Asano contraction of a pair of variables.
* `LeeYangCircle.asano_contract_step`, `LeeYangCircle.asano_contract_group`: preservation of
  zero-freeness outside the closed unit polydisk under Asano contraction.
* `LeeYangCircle.isingPartition`: the ferromagnetic Ising partition polynomial `Z(z)`.
* `LeeYangCircle.lee_yang_circle`: every complex root `z` of `isingPartition a z = 0` (for
  symmetric couplings `a i j ∈ [-1, 1]`) satisfies `‖z‖ = 1`.
-/

@[expose] public section

namespace LeeYangCircle

open Finset

private lemma exists_sq_eq (Δ : ℂ) : ∃ w : ℂ, w ^ 2 = Δ := by
  by_cases h0 : Δ = 0
  · exact ⟨0, by simp [h0]⟩
  · refine ⟨Complex.exp (Complex.log Δ / 2), ?_⟩
    rw [← Complex.exp_natCast_mul]
    have h2 : ((2 : ℕ) : ℂ) * (Complex.log Δ / 2) = Complex.log Δ := by norm_num; ring
    rw [h2, Complex.exp_log h0]

/-- **Asano's contraction lemma** (two-variable base case): if `A + B z₁ + C z₂ + D z₁ z₂`
has no zero with `‖z₁‖ > 1` and `‖z₂‖ > 1` (and `A` and `D` are not both zero), then its
Asano contraction `A + D z` has no zero with `‖z‖ > 1`. -/
theorem asano_contraction_two {A B C D : ℂ} (hAD : A ≠ 0 ∨ D ≠ 0)
    (h_no_zero : ∀ z₁ z₂ : ℂ, 1 < ‖z₁‖ → 1 < ‖z₂‖ → A + B * z₁ + C * z₂ + D * z₁ * z₂ ≠ 0) :
    ∀ z : ℂ, 1 < ‖z‖ → A + D * z ≠ 0 := by
  intro z hz hzero
  by_cases hD : D = 0
  · have hA : A ≠ 0 := hAD.resolve_right (not_not.mpr hD)
    simp [hD] at hzero
    exact hA hzero
  · obtain ⟨w, hw⟩ := exists_sq_eq ((B + C) ^ 2 - 4 * D * A)
    let t₁ : ℂ := (-(B + C) + w) / (2 * D)
    let t₂ : ℂ := (-(B + C) - w) / (2 * D)
    have hprod : t₁ * t₂ = A / D := by
      dsimp [t₁, t₂]
      field_simp
      linear_combination -hw
    have hnorm_prod : ‖t₁‖ * ‖t₂‖ = ‖z‖ := by
      rw [← norm_mul, hprod]
      have hz_eq : z = -(A / D) := by
        have hsum : D * (z + A / D) = 0 := by
          field_simp
          linear_combination hzero
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left hD)
      rw [hz_eq, norm_neg]
    have h_gt : 1 < ‖t₁‖ ∨ 1 < ‖t₂‖ := by
      by_contra hle
      push Not at hle
      have hle' : ‖t₁‖ * ‖t₂‖ ≤ 1 := by
        calc ‖t₁‖ * ‖t₂‖ ≤ 1 * 1 :=
              mul_le_mul hle.1 hle.2 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith
    have hroot₁ : A + B * t₁ + C * t₁ + D * t₁ * t₁ = 0 := by
      dsimp [t₁]
      field_simp
      linear_combination hw
    have hroot₂ : A + B * t₂ + C * t₂ + D * t₂ * t₂ = 0 := by
      dsimp [t₂]
      field_simp
      linear_combination hw
    rcases h_gt with ht₁ | ht₂
    · exact h_no_zero t₁ t₁ ht₁ ht₁ hroot₁
    · exact h_no_zero t₂ t₂ ht₂ ht₂ hroot₂

/-- Evaluation of a multiaffine polynomial with coefficients `c : Finset ι → ℂ` over the
active variable set `S_act : Finset ι`. -/
def eval {ι : Type*} [DecidableEq ι] (S_act : Finset ι) (c : Finset ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ S ∈ S_act.powerset, c S * ∏ i ∈ S, z i

/-- Asano contraction of variable `v` into `u` for a multiaffine coefficient function `c`. -/
def contract {ι : Type*} [DecidableEq ι] (u v : ι) (c : Finset ι → ℂ) : Finset ι → ℂ :=
  fun S => if u ∈ S then c (insert v S) else c S

private lemma eval_split {ι : Type*} [DecidableEq ι] (S_act : Finset ι) (u v : ι)
    (hu : u ∈ S_act) (hv : v ∈ S_act) (huv : u ≠ v) (c : Finset ι → ℂ) (z : ι → ℂ)
    (w₁ w₂ : ℂ) :
    let S₀ := (S_act.erase v).erase u
    let A := ∑ S ∈ S₀.powerset, c S * ∏ i ∈ S, z i
    let B := ∑ S ∈ S₀.powerset, c (insert u S) * ∏ i ∈ S, z i
    let C := ∑ S ∈ S₀.powerset, c (insert v S) * ∏ i ∈ S, z i
    let D := ∑ S ∈ S₀.powerset, c (insert u (insert v S)) * ∏ i ∈ S, z i
    eval S_act c (fun i => if i = u then w₁ else if i = v then w₂ else z i) =
      A + B * w₁ + C * w₂ + D * w₁ * w₂ := by
  intro S₀ A B C D
  let z' := fun i => if i = u then w₁ else if i = v then w₂ else z i
  have hu₀ : u ∉ S₀ := fun h => (mem_erase.mp h).1 rfl
  have hv₀ : v ∉ S₀ := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hS_act : S_act = insert u (insert v S₀) := by
    rw [insert_comm u v S₀, insert_erase (mem_erase.mpr ⟨huv, hu⟩), insert_erase hv]
  dsimp only [eval]
  rw [hS_act, powerset_insert, sum_union]
  · simp only [powerset_insert]
    rw [sum_union]
    · have hsum_A : ∑ S ∈ S₀.powerset, c S * ∏ i ∈ S, z' i = A := by
        refine sum_congr rfl fun S hS => ?_
        congr 1
        refine prod_congr rfl fun i hi => ?_
        have hsub := mem_powerset.mp hS hi
        have hiu : i ≠ u := fun h => hu₀ (h ▸ hsub)
        have hiv : i ≠ v := fun h => hv₀ (h ▸ hsub)
        simp [z', hiu, hiv]
      have hsum_C : ∑ S ∈ S₀.powerset.image (insert v), c S * ∏ i ∈ S, z' i = C * w₂ := by
        rw [sum_image]
        · rw [sum_mul]
          refine sum_congr rfl fun S hS => ?_
          have hvS : v ∉ S := fun h => hv₀ (mem_powerset.mp hS h)
          rw [prod_insert hvS]
          have hzu : z' v = w₂ := by simp [z', huv.symm]
          rw [hzu]
          have hprod : ∏ i ∈ S, z' i = ∏ i ∈ S, z i := by
            refine prod_congr rfl fun i hi => ?_
            have hsub := mem_powerset.mp hS hi
            simp [z', show i ≠ u from fun h => hu₀ (h ▸ hsub),
              show i ≠ v from fun h => hv₀ (h ▸ hsub)]
          rw [hprod]; ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ : v ∉ S₁ := fun h => hv₀ (mem_powerset.mp hS₁ h)
          have hv₂ : v ∉ S₂ := fun h => hv₀ (mem_powerset.mp hS₂ h)
          have := congrArg (fun T => erase T v) heq
          simpa [erase_insert hv₁, erase_insert hv₂] using this
      have hsum_B : ∑ S ∈ S₀.powerset.image (insert u), c S * ∏ i ∈ S, z' i = B * w₁ := by
        rw [sum_image]
        · rw [sum_mul]
          refine sum_congr rfl fun S hS => ?_
          have huS : u ∉ S := fun h => hu₀ (mem_powerset.mp hS h)
          rw [prod_insert huS]
          have hzu : z' u = w₁ := by simp [z']
          rw [hzu]
          have hprod : ∏ i ∈ S, z' i = ∏ i ∈ S, z i := by
            refine prod_congr rfl fun i hi => ?_
            have hsub := mem_powerset.mp hS hi
            simp [z', show i ≠ u from fun h => hu₀ (h ▸ hsub),
              show i ≠ v from fun h => hv₀ (h ▸ hsub)]
          rw [hprod]; ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have hu₁ : u ∉ S₁ := fun h => hu₀ (mem_powerset.mp hS₁ h)
          have hu₂ : u ∉ S₂ := fun h => hu₀ (mem_powerset.mp hS₂ h)
          have := congrArg (fun T => erase T u) heq
          simpa [erase_insert hu₁, erase_insert hu₂] using this
      have hsum_D : ∑ S ∈ (S₀.powerset.image (insert v)).image (insert u),
          c S * ∏ i ∈ S, z' i = D * w₁ * w₂ := by
        rw [sum_image, sum_image]
        · rw [sum_mul, sum_mul]
          refine sum_congr rfl fun S hS => ?_
          have hvS : v ∉ S := fun h => hv₀ (mem_powerset.mp hS h)
          have huS : u ∉ insert v S := by
            have huS' : u ∉ S := fun h => hu₀ (mem_powerset.mp hS h)
            simp [huv, huS']
          rw [prod_insert huS, prod_insert hvS]
          have hzu : z' u = w₁ := by simp [z']
          have hzv : z' v = w₂ := by simp [z', huv.symm]
          rw [hzu, hzv]
          have hprod : ∏ i ∈ S, z' i = ∏ i ∈ S, z i := by
            refine prod_congr rfl fun i hi => ?_
            have hsub := mem_powerset.mp hS hi
            simp [z', show i ≠ u from fun h => hu₀ (h ▸ hsub),
              show i ≠ v from fun h => hv₀ (h ▸ hsub)]
          rw [hprod]; ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ : v ∉ S₁ := fun h => hv₀ (mem_powerset.mp hS₁ h)
          have hv₂ : v ∉ S₂ := fun h => hv₀ (mem_powerset.mp hS₂ h)
          have := congrArg (fun T => erase T v) heq
          simpa [erase_insert hv₁, erase_insert hv₂] using this
        · intro S₁ hS₁ S₂ hS₂ heq
          rcases mem_image.mp hS₁ with ⟨T₁, hT₁, rfl⟩
          rcases mem_image.mp hS₂ with ⟨T₂, hT₂, rfl⟩
          have hu₁ : u ∉ insert v T₁ := by
            have h' : u ∉ T₁ := fun h => hu₀ (mem_powerset.mp hT₁ h)
            simp [huv, h']
          have hu₂ : u ∉ insert v T₂ := by
            have h' : u ∉ T₂ := fun h => hu₀ (mem_powerset.mp hT₂ h)
            simp [huv, h']
          have := congrArg (fun T => erase T u) heq
          simpa [erase_insert hu₁, erase_insert hu₂] using this
      rw [image_union, sum_union, hsum_B, hsum_D, hsum_A, hsum_C]
      · ring
      · rw [disjoint_left]
        intro S hS₁ hS₂
        rcases mem_image.mp hS₁ with ⟨T₁, hT₁, rfl⟩
        rcases mem_image.mp hS₂ with ⟨T₂, hT₂, hT₂_eq⟩
        rcases mem_image.mp hT₂ with ⟨U₂, _, rfl⟩
        have hv₁ : v ∉ insert u T₁ := by
          have h' : v ∉ T₁ := fun h => hv₀ (mem_powerset.mp hT₁ h)
          simp [huv.symm, h']
        have hv₂ : v ∈ insert u (insert v U₂) := mem_insert_of_mem (mem_insert_self v U₂)
        exact hv₁ (hT₂_eq ▸ hv₂)
    · rw [disjoint_left]
      intro S hS₁ hS₂
      rcases mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact hv₀ (mem_powerset.mp hS₁ (mem_insert_self v T))
  · rw [disjoint_left]
    intro S hS₁ hS₂
    have hu₁ : u ∉ S := by
      rw [powerset_insert] at hS₁
      rcases mem_union.mp hS₁ with h | h
      · exact fun huS => hu₀ (mem_powerset.mp h huS)
      · rcases mem_image.mp h with ⟨T, hT, rfl⟩
        have h' : u ∉ T := fun huT => hu₀ (mem_powerset.mp hT huT)
        simp [huv, h']
    rcases mem_image.mp hS₂ with ⟨T, _, rfl⟩
    exact hu₁ (mem_insert_self u T)

private lemma eval_contract_eq {ι : Type*} [DecidableEq ι] (S_act : Finset ι) (u v : ι)
    (hu : u ∈ S_act) (_hv : v ∈ S_act) (huv : u ≠ v) (c : Finset ι → ℂ) (z : ι → ℂ) :
    let S₀ := (S_act.erase v).erase u
    let A := ∑ S ∈ S₀.powerset, c S * ∏ i ∈ S, z i
    let D := ∑ S ∈ S₀.powerset, c (insert u (insert v S)) * ∏ i ∈ S, z i
    eval (S_act.erase v) (contract u v c) z = A + D * z u := by
  intro S₀ A D
  have hu₀ : u ∉ S₀ := fun h => (mem_erase.mp h).1 rfl
  have hu_erase : S_act.erase v = insert u S₀ := (insert_erase (mem_erase.mpr ⟨huv, hu⟩)).symm
  dsimp only [eval]
  rw [hu_erase, powerset_insert, sum_union]
  · have hsum_A : ∑ S ∈ S₀.powerset, contract u v c S * ∏ i ∈ S, z i = A := by
      refine sum_congr rfl fun S hS => ?_
      have huS : u ∉ S := fun h => hu₀ (mem_powerset.mp hS h)
      simp [contract, huS]
    have hsum_D : ∑ S ∈ S₀.powerset.image (insert u),
        contract u v c S * ∏ i ∈ S, z i = D * z u := by
      rw [sum_image, sum_mul]
      · refine sum_congr rfl fun S hS => ?_
        have huS : u ∉ S := fun h => hu₀ (mem_powerset.mp hS h)
        have hmem : u ∈ insert u S := mem_insert_self u S
        simp only [contract, hmem, ↓reduceIte, prod_insert huS]
        have h_ins : insert v (insert u S) = insert u (insert v S) := insert_comm v u S
        rw [h_ins]; ring
      · intro S₁ hS₁ S₂ hS₂ heq
        have hu₁ : u ∉ S₁ := fun h => hu₀ (mem_powerset.mp hS₁ h)
        have hu₂ : u ∉ S₂ := fun h => hu₀ (mem_powerset.mp hS₂ h)
        have := congrArg (fun T => erase T u) heq
        simpa [erase_insert hu₁, erase_insert hu₂] using this
    rw [hsum_A, hsum_D]
  · rw [disjoint_left]
    intro S hS₁ hS₂
    rcases mem_image.mp hS₂ with ⟨T, _, rfl⟩
    exact hu₀ (mem_powerset.mp hS₁ (mem_insert_self u T))

private lemma exists_eval_ne_zero_of_top_ne_zero {ι : Type*} [DecidableEq ι]
    (S₀ : Finset ι) (d : Finset ι → ℂ) (hd : d S₀ ≠ 0) :
    ∃ z : ι → ℂ, ∑ S ∈ S₀.powerset, d S * ∏ i ∈ S, z i ≠ 0 := by
  by_contra h_all
  push Not at h_all
  let q : Polynomial ℂ :=
    ∑ S ∈ S₀.powerset, Polynomial.C (d S) * Polynomial.X ^ S.card
  have hq_eval : ∀ t : ℂ, q.eval t = 0 := by
    intro t
    have hev := h_all (fun _ => t)
    dsimp only [q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    simpa [prod_const] using hev
  have hq_zero : q = 0 := by
    by_contra hq0
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr (hq_eval t)))
  have hcoeff := congrArg (fun p : Polynomial ℂ => Polynomial.lcoeff ℂ S₀.card p) hq_zero
  dsimp only [q] at hcoeff
  rw [map_sum, map_zero] at hcoeff
  simp only [Polynomial.lcoeff_apply] at hcoeff
  rw [sum_eq_single S₀] at hcoeff
  · simp at hcoeff
    exact hd hcoeff
  · intro S hS hne
    have hlt : S.card < S₀.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hS, hne⟩)
    simp [(ne_of_lt hlt).symm]
  · intro hmem
    exact absurd (mem_powerset.mpr Subset.rfl) hmem

private lemma poly_nonzero_small_pos (q : Polynomial ℂ) (hq : q ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r → q.eval (t : ℂ) ≠ 0 := by
  let R : Finset ℝ := q.roots.toFinset.image Complex.re
  let Rpos : Finset ℝ := R.filter (0 < ·)
  by_cases hR : Rpos.Nonempty
  · refine ⟨Rpos.min' hR, ?_, ?_⟩
    · exact (mem_filter.mp (Rpos.min'_mem hR)).2
    · intro t ht0 htr hroot
      have hmem : (t : ℂ) ∈ q.roots := (Polynomial.mem_roots hq).mpr hroot
      have hmem_Rpos : t ∈ Rpos := by
        rw [mem_filter]
        exact ⟨mem_image.mpr ⟨(t : ℂ), Multiset.mem_toFinset.mpr hmem, Complex.ofReal_re t⟩, ht0⟩
      have hle := Rpos.min'_le t hmem_Rpos
      linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht0 _ hroot
    have hmem : (t : ℂ) ∈ q.roots := (Polynomial.mem_roots hq).mpr hroot
    have hmem_Rpos : t ∈ Rpos := by
      rw [mem_filter, mem_image]
      exact ⟨⟨(t : ℂ), Multiset.mem_toFinset.mpr hmem, Complex.ofReal_re t⟩, ht0⟩
    exact hR ⟨t, hmem_Rpos⟩

private lemma asano_perturb_zero {ι : Type*} [DecidableEq ι] (S_act : Finset ι) (u v : ι)
    (hu : u ∈ S_act) (hv : v ∈ S_act) (huv : u ≠ v) (c : Finset ι → ℂ) (hc_top : c S_act ≠ 0)
    (h_no_zero : ∀ z : ι → ℂ, (∀ i ∈ S_act, 1 < ‖z i‖) → eval S_act c z ≠ 0)
    (z : ι → ℂ) (hz : ∀ i ∈ (S_act.erase v).erase u, 1 < ‖z i‖)
    (hA0 : ∑ S ∈ ((S_act.erase v).erase u).powerset, c S * ∏ i ∈ S, z i = 0)
    (hB_ne : ∑ S ∈ ((S_act.erase v).erase u).powerset, c (insert u S) * ∏ i ∈ S, z i ≠ 0)
    (hC0 : ∑ S ∈ ((S_act.erase v).erase u).powerset, c (insert v S) * ∏ i ∈ S, z i = 0)
    (hD0 : ∑ S ∈ ((S_act.erase v).erase u).powerset,
      c (insert u (insert v S)) * ∏ i ∈ S, z i = 0) :
    False := by
  let S₀ := (S_act.erase v).erase u
  let A_fn : (ι → ℂ) → ℂ := fun y => ∑ S ∈ S₀.powerset, c S * ∏ i ∈ S, y i
  let B_fn : (ι → ℂ) → ℂ := fun y => ∑ S ∈ S₀.powerset, c (insert u S) * ∏ i ∈ S, y i
  let C_fn : (ι → ℂ) → ℂ := fun y => ∑ S ∈ S₀.powerset, c (insert v S) * ∏ i ∈ S, y i
  let D_fn : (ι → ℂ) → ℂ := fun y => ∑ S ∈ S₀.powerset, c (insert u (insert v S)) * ∏ i ∈ S, y i
  have hD_top : c (insert u (insert v S₀)) ≠ 0 := by
    have hS_eq : insert u (insert v S₀) = S_act := by
      rw [insert_comm u v S₀, insert_erase (mem_erase.mpr ⟨huv, hu⟩), insert_erase hv]
    rwa [hS_eq]
  obtain ⟨z₁, hz₁⟩ := exists_eval_ne_zero_of_top_ne_zero S₀
    (fun S => c (insert u (insert v S))) hD_top
  let line : ℂ → ι → ℂ := fun t i => (1 - t) * z i + t * z₁ i
  let qA : Polynomial ℂ :=
    ∑ S ∈ S₀.powerset, Polynomial.C (c S) *
      ∏ i ∈ S, (Polynomial.C (z i) + Polynomial.X * Polynomial.C (z₁ i - z i))
  let qB : Polynomial ℂ :=
    ∑ S ∈ S₀.powerset, Polynomial.C (c (insert u S)) *
      ∏ i ∈ S, (Polynomial.C (z i) + Polynomial.X * Polynomial.C (z₁ i - z i))
  let qC : Polynomial ℂ :=
    ∑ S ∈ S₀.powerset, Polynomial.C (c (insert v S)) *
      ∏ i ∈ S, (Polynomial.C (z i) + Polynomial.X * Polynomial.C (z₁ i - z i))
  let qD : Polynomial ℂ :=
    ∑ S ∈ S₀.powerset, Polynomial.C (c (insert u (insert v S))) *
      ∏ i ∈ S, (Polynomial.C (z i) + Polynomial.X * Polynomial.C (z₁ i - z i))
  have hqA_eval : ∀ t : ℂ, qA.eval t = A_fn (line t) := by
    intro t
    dsimp only [qA, A_fn, line]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_mul, map_prod, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    refine sum_congr rfl fun S _ => congrArg _ (prod_congr rfl fun i _ => by ring)
  have hqB_eval : ∀ t : ℂ, qB.eval t = B_fn (line t) := by
    intro t
    dsimp only [qB, B_fn, line]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_mul, map_prod, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    refine sum_congr rfl fun S _ => congrArg _ (prod_congr rfl fun i _ => by ring)
  have hqC_eval : ∀ t : ℂ, qC.eval t = C_fn (line t) := by
    intro t
    dsimp only [qC, C_fn, line]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_mul, map_prod, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    refine sum_congr rfl fun S _ => congrArg _ (prod_congr rfl fun i _ => by ring)
  have hqD_eval : ∀ t : ℂ, qD.eval t = D_fn (line t) := by
    intro t
    dsimp only [qD, D_fn, line]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_mul, map_prod, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    refine sum_congr rfl fun S _ => congrArg _ (prod_congr rfl fun i _ => by ring)
  have hqD_ne : qD ≠ 0 := by
    intro h0
    have hev := hqD_eval 1
    rw [h0, Polynomial.eval_zero] at hev
    have hline1 : line 1 = z₁ := funext fun i => by simp [line]
    rw [hline1] at hev
    exact hz₁ hev.symm
  obtain ⟨w₁, hw₁_norm, hw₁_ne⟩ : ∃ w₁ : ℂ, 1 < ‖w₁‖ ∧ qC + Polynomial.C w₁ * qD ≠ 0 := by
    by_cases h2 : qC + Polynomial.C 2 * qD ≠ 0
    · exact ⟨2, by norm_num, h2⟩
    · push Not at h2
      refine ⟨3, by norm_num, ?_⟩
      intro h3
      have hsub : (qC + Polynomial.C 3 * qD) - (qC + Polynomial.C 2 * qD) = 0 := by
        rw [h3, h2, sub_self]
      have hdiff : (qC + Polynomial.C 3 * qD) - (qC + Polynomial.C 2 * qD) = qD := by
        calc (qC + Polynomial.C 3 * qD) - (qC + Polynomial.C 2 * qD)
            = (Polynomial.C (3 : ℂ) - Polynomial.C 2) * qD := by ring
          _ = Polynomial.C (3 - 2 : ℂ) * qD := by rw [map_sub]
          _ = qD := by norm_num
      rw [hdiff] at hsub
      exact hqD_ne hsub
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := poly_nonzero_small_pos (qC + Polynomial.C w₁ * qD) hw₁_ne
  have hcont_line : ∀ i ∈ S₀, ∃ r_i > (0 : ℝ), ∀ t : ℝ, |t| < r_i → 1 < ‖line t i‖ := by
    intro i hi
    have hzi : 1 < ‖z i‖ := hz i hi
    let d_i := ‖z₁ i - z i‖
    by_cases hd0 : d_i = 0
    · refine ⟨1, zero_lt_one, fun t _ => ?_⟩
      have hzeq : z₁ i = z i := sub_eq_zero.mp (norm_eq_zero.mp hd0)
      have hline_i : line t i = z i := by simp [line, hzeq]; ring
      rw [hline_i]; exact hzi
    · refine ⟨(‖z i‖ - 1) / d_i, div_pos (by linarith) (lt_of_le_of_ne (norm_nonneg _)
          (Ne.symm hd0)), fun t ht => ?_⟩
      have hnorm_diff : ‖line t i - z i‖ < ‖z i‖ - 1 := by
        have hline_sub : line t i - z i = (t : ℂ) * (z₁ i - z i) := by simp [line]; ring
        rw [hline_sub, norm_mul, Complex.norm_real]
        calc |t| * d_i < ((‖z i‖ - 1) / d_i) * d_i :=
              mul_lt_mul_of_pos_right ht (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0))
          _ = ‖z i‖ - 1 := by field_simp
      have := norm_sub_norm_le (z i) (line t i)
      linarith [norm_sub_rev (line t i) (z i)]
  choose r_fn hr_pos hr_bound using hcont_line
  have hS₀_r : ∃ r₀ > (0 : ℝ), ∀ t : ℝ, |t| < r₀ → ∀ i ∈ S₀, 1 < ‖line t i‖ := by
    have hfin : ∀ T : Finset ι, (hT : T ⊆ S₀) →
        ∃ r₀ > (0 : ℝ), ∀ t : ℝ, |t| < r₀ → ∀ i ∈ T, 1 < ‖line t i‖ := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact ⟨1, zero_lt_one, fun _ _ _ h => absurd h (notMem_empty _)⟩
      | @insert k T' hk ih =>
        intro hsub
        have hkS : k ∈ S₀ := hsub (mem_insert_self k T')
        obtain ⟨r', hr', hT'⟩ := ih (fun x hx => hsub (mem_insert_of_mem hx))
        refine ⟨min (r_fn k hkS) r', lt_min (hr_pos k hkS) hr', fun t ht i hi => ?_⟩
        rcases mem_insert.mp hi with hik | hi'
        · rw [hik]; exact hr_bound k hkS t (lt_of_lt_of_le ht (min_le_left _ _))
        · exact hT' t (lt_of_lt_of_le ht (min_le_right _ _)) i hi'
    exact hfin S₀ Subset.rfl
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hS₀_r
  have hnum_cont : ContinuousAt (fun t : ℝ => (qA + Polynomial.C w₁ * qB).eval (t : ℂ)) 0 :=
    (qA + Polynomial.C w₁ * qB).continuous.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hden_cont : ContinuousAt (fun t : ℝ => (qC + Polynomial.C w₁ * qD).eval (t : ℂ)) 0 :=
    (qC + Polynomial.C w₁ * qD).continuous.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hline0 : line 0 = z := funext fun i => by simp [line]
  have hnum0 : (qA + Polynomial.C w₁ * qB).eval (0 : ℂ) = w₁ * B_fn z := by
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hqA_eval, hqB_eval, hline0]
    dsimp only [A_fn] at *
    rw [hA0, zero_add]
  have hden0 : (qC + Polynomial.C w₁ * qD).eval (0 : ℂ) = 0 := by
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hqC_eval, hqD_eval, hline0]
    dsimp only [C_fn, D_fn] at *
    rw [hC0, hD0, mul_zero, add_zero]
  have hM_pos : 0 < ‖w₁ * B_fn z‖ / 2 := by
    have hB_ne' : B_fn z ≠ 0 := hB_ne
    refine div_pos (norm_pos_iff.mpr (mul_ne_zero ?_ hB_ne')) two_pos
    intro h0; simp [h0] at hw₁_norm; linarith
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hnum_cont (‖w₁ * B_fn z‖ / 2) hM_pos
  have hδ_pos : 0 < (‖w₁ * B_fn z‖ / 2) / 2 := div_pos hM_pos two_pos
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.continuousAt_iff.mp hden_cont ((‖w₁ * B_fn z‖ / 2) / 2) hδ_pos
  let r := min r₀ (min r₁ (min r₂ r₃))
  have hr_pos' : 0 < r := lt_min hr₀_pos (lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos))
  let t : ℝ := r / 2
  have ht_pos : 0 < t := half_pos hr_pos'
  have ht_abs : |t| = t := abs_of_pos ht_pos
  have ht_lt_r : t < r := half_lt_self hr_pos'
  have ht_r₀ : |t| < r₀ := by rw [ht_abs]; exact lt_of_lt_of_le ht_lt_r (min_le_left _ _)
  have ht_r₁ : t < r₁ := lt_of_lt_of_le ht_lt_r (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_r₂ : dist t 0 < r₂ := by
    rw [Real.dist_eq, sub_zero, ht_abs]
    exact lt_of_lt_of_le ht_lt_r (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have ht_r₃ : dist t 0 < r₃ := by
    rw [Real.dist_eq, sub_zero, ht_abs]
    exact lt_of_lt_of_le ht_lt_r (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hden_ne : (qC + Polynomial.C w₁ * qD).eval (t : ℂ) ≠ 0 := hr₁ t ht_pos ht_r₁
  let num := (qA + Polynomial.C w₁ * qB).eval (t : ℂ)
  let den := (qC + Polynomial.C w₁ * qD).eval (t : ℂ)
  have hnum_gt : ‖w₁ * B_fn z‖ / 2 < ‖num‖ := by
    have hdist := hr₂ ht_r₂
    change dist num ((qA + Polynomial.C w₁ * qB).eval ((0 : ℝ) : ℂ)) < ‖w₁ * B_fn z‖ / 2 at hdist
    simp only [Complex.ofReal_zero] at hdist
    rw [hnum0, Complex.dist_eq] at hdist
    have := norm_sub_norm_le (w₁ * B_fn z) num
    linarith [norm_sub_rev num (w₁ * B_fn z)]
  have hden_lt : ‖den‖ < (‖w₁ * B_fn z‖ / 2) / 2 := by
    have hdist := hr₃ ht_r₃
    change dist den ((qC + Polynomial.C w₁ * qD).eval ((0 : ℝ) : ℂ)) < (‖w₁ * B_fn z‖ / 2) / 2 at hdist
    simp only [Complex.ofReal_zero] at hdist
    rw [hden0, Complex.dist_eq, sub_zero] at hdist
    exact hdist
  let w₂ : ℂ := -(num / den)
  have hw₂_gt : 1 < ‖w₂‖ := by
    rw [norm_neg, norm_div]
    have hden_pos : 0 < ‖den‖ := norm_pos_iff.mpr hden_ne
    rw [one_lt_div hden_pos]
    linarith
  have hzero' : eval S_act c (fun i => if i = u then w₁ else if i = v then w₂ else line (t : ℂ) i) = 0 := by
    rw [eval_split S_act u v hu hv huv c (line (t : ℂ)) w₁ w₂]
    have hnum_eq : num = A_fn (line (t : ℂ)) + B_fn (line (t : ℂ)) * w₁ := by
      dsimp only [num]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hqA_eval, hqB_eval]
      dsimp only [A_fn, B_fn]; ring
    have hden_eq : den = C_fn (line (t : ℂ)) + D_fn (line (t : ℂ)) * w₁ := by
      dsimp only [den]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hqC_eval, hqD_eval]
      dsimp only [C_fn, D_fn]; ring
    have hsum_eq : (∑ S ∈ S₀.powerset, c S * ∏ i ∈ S, line (t : ℂ) i) +
        (∑ S ∈ S₀.powerset, c (insert u S) * ∏ i ∈ S, line (t : ℂ) i) * w₁ +
        (∑ S ∈ S₀.powerset, c (insert v S) * ∏ i ∈ S, line (t : ℂ) i) * w₂ +
        (∑ S ∈ S₀.powerset, c (insert u (insert v S)) * ∏ i ∈ S, line (t : ℂ) i) * w₁ * w₂ =
        num + den * w₂ := by
      change A_fn (line (t : ℂ)) + B_fn (line (t : ℂ)) * w₁ + C_fn (line (t : ℂ)) * w₂ +
        D_fn (line (t : ℂ)) * w₁ * w₂ = num + den * w₂
      rw [hnum_eq, hden_eq]; ring
    rw [hsum_eq]
    dsimp [w₂]
    rw [mul_neg, mul_div_cancel₀ _ hden_ne, add_neg_cancel]
  refine h_no_zero _ (fun i hi => ?_) hzero'
  by_cases hiu : i = u
  · simp [hiu, hw₁_norm]
  · by_cases hiv : i = v
    · split_ifs; exact hw₂_gt
    · split_ifs
      exact hr₀ t ht_r₀ i (mem_erase.mpr ⟨hiu, mem_erase.mpr ⟨hiv, hi⟩⟩)

/-- **Multiaffine Asano contraction step**: if `eval S_act c` has `c S_act ≠ 0` and has no zero
with all coordinates of norm `> 1`, then `eval (S_act.erase v) (contract u v c)` also has no zero
with all coordinates of norm `> 1`. -/
theorem asano_contract_step {ι : Type*} [DecidableEq ι] (S_act : Finset ι) (u v : ι)
    (hu : u ∈ S_act) (hv : v ∈ S_act) (huv : u ≠ v) (c : Finset ι → ℂ) (hc_top : c S_act ≠ 0)
    (h_no_zero : ∀ z : ι → ℂ, (∀ i ∈ S_act, 1 < ‖z i‖) → eval S_act c z ≠ 0) :
    ∀ z : ι → ℂ, (∀ i ∈ S_act.erase v, 1 < ‖z i‖) →
      eval (S_act.erase v) (contract u v c) z ≠ 0 := by
  intro z hz hzero
  let S₀ := (S_act.erase v).erase u
  let A_fn : (ι → ℂ) → ℂ := fun y => ∑ S ∈ S₀.powerset, c S * ∏ i ∈ S, y i
  let B_fn : (ι → ℂ) → ℂ := fun y => ∑ S ∈ S₀.powerset, c (insert u S) * ∏ i ∈ S, y i
  let C_fn : (ι → ℂ) → ℂ := fun y => ∑ S ∈ S₀.powerset, c (insert v S) * ∏ i ∈ S, y i
  let D_fn : (ι → ℂ) → ℂ := fun y => ∑ S ∈ S₀.powerset, c (insert u (insert v S)) * ∏ i ∈ S, y i
  rw [eval_contract_eq S_act u v hu hv huv c z] at hzero
  have hzu : 1 < ‖z u‖ := hz u (mem_erase.mpr ⟨huv, hu⟩)
  by_cases hD0 : D_fn z ≠ 0
  · refine asano_contraction_two (A := A_fn z) (B := B_fn z) (C := C_fn z) (D := D_fn z)
      (Or.inr hD0) ?_ (z u) hzu hzero
    intro w₁ w₂ hw₁ hw₂
    rw [← eval_split S_act u v hu hv huv c z w₁ w₂]
    refine h_no_zero _ fun i hi => ?_
    by_cases hiu : i = u
    · simp [hiu, hw₁]
    · by_cases hiv : i = v
      · split_ifs; exact hw₂
      · split_ifs
        exact hz i (mem_erase.mpr ⟨hiv, hi⟩)
  · push Not at hD0
    have hA0 : A_fn z = 0 := by
      dsimp only [A_fn, D_fn] at *
      rw [hD0, zero_mul, add_zero] at hzero
      exact hzero
    by_cases hBC : B_fn z = 0 ∧ C_fn z = 0
    · have h2 : eval S_act c (fun i => if i = u then 2 else if i = v then 2 else z i) = 0 := by
        rw [eval_split S_act u v hu hv huv c z 2 2]
        change A_fn z + B_fn z * 2 + C_fn z * 2 + D_fn z * 2 * 2 = 0
        rw [hA0, hD0, hBC.1, hBC.2]; ring
      refine h_no_zero _ (fun i hi => ?_) h2
      by_cases hiu : i = u
      · simp only [hiu, ↓reduceIte]; norm_num
      · by_cases hiv : i = v
        · split_ifs; norm_num
        · split_ifs
          exact hz i (mem_erase.mpr ⟨hiv, hi⟩)
    · by_cases hB_ne : B_fn z ≠ 0
      · by_cases hC_ne : C_fn z ≠ 0
        · let t : ℝ := max (2 / ‖C_fn z‖) (2 / ‖B_fn z‖)
          have ht_pos : 0 < t := lt_max_of_lt_left (div_pos two_pos (norm_pos_iff.mpr hC_ne))
          have ht1 : 1 < ‖(t : ℂ) * C_fn z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
            have : 2 ≤ t * ‖C_fn z‖ := by
              calc 2 = (2 / ‖C_fn z‖) * ‖C_fn z‖ := by field_simp
                _ ≤ t * ‖C_fn z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
            linarith
          have ht2 : 1 < ‖-((t : ℂ) * B_fn z)‖ := by
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
            have : 2 ≤ t * ‖B_fn z‖ := by
              calc 2 = (2 / ‖B_fn z‖) * ‖B_fn z‖ := by field_simp
                _ ≤ t * ‖B_fn z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
            linarith
          have hzero' : eval S_act c (fun i =>
              if i = u then (t : ℂ) * C_fn z else if i = v then -((t : ℂ) * B_fn z) else z i) = 0 := by
            rw [eval_split S_act u v hu hv huv c z]
            change A_fn z + B_fn z * ((t : ℂ) * C_fn z) + C_fn z * -((t : ℂ) * B_fn z) +
              D_fn z * ((t : ℂ) * C_fn z) * -((t : ℂ) * B_fn z) = 0
            rw [hA0, hD0]; ring
          refine h_no_zero _ (fun i hi => ?_) hzero'
          by_cases hiu : i = u
          · simp only [hiu, ↓reduceIte, ht1]
          · by_cases hiv : i = v
            · split_ifs; exact ht2
            · split_ifs
              exact hz i (mem_erase.mpr ⟨hiv, hi⟩)
        · push Not at hC_ne
          exact asano_perturb_zero S_act u v hu hv huv c hc_top h_no_zero z
            (fun i hi => hz i (mem_erase.mp hi).2) hA0 hB_ne hC_ne hD0
      · push Not at hB_ne
        have hC_ne : C_fn z ≠ 0 := fun hC0 => hBC ⟨hB_ne, hC0⟩
        have hS₀_comm : (S_act.erase u).erase v = S₀ := by
          ext x; simp only [S₀, mem_erase]; tauto
        have hA0' : ∑ S ∈ ((S_act.erase u).erase v).powerset, c S * ∏ i ∈ S, z i = 0 := by
          rw [hS₀_comm]; exact hA0
        have hB0' : ∑ S ∈ ((S_act.erase u).erase v).powerset, c (insert v S) * ∏ i ∈ S, z i ≠ 0 := by
          rw [hS₀_comm]; exact hC_ne
        have hC0' : ∑ S ∈ ((S_act.erase u).erase v).powerset, c (insert u S) * ∏ i ∈ S, z i = 0 := by
          rw [hS₀_comm]; exact hB_ne
        have hD0' : ∑ S ∈ ((S_act.erase u).erase v).powerset,
            c (insert v (insert u S)) * ∏ i ∈ S, z i = 0 := by
          rw [hS₀_comm]
          simpa only [insert_comm v u] using hD0
        exact asano_perturb_zero S_act v u hv hu huv.symm c hc_top h_no_zero z
          (fun i hi => hz i (mem_erase.mp (hS₀_comm ▸ hi)).2) hA0' hB0' hC0' hD0'

/-- Contracting a group `K` of variables into a single representative `r ∉ K` preserves
zero-freeness outside the closed unit polydisk. -/
theorem asano_contract_group {ι : Type*} [DecidableEq ι] (S_act K : Finset ι) (r : ι)
    (hK_sub : K ⊆ S_act) (hr : r ∈ S_act) (hrK : r ∉ K)
    (c : Finset ι → ℂ) (hc_top : c S_act ≠ 0)
    (h_no_zero : ∀ z : ι → ℂ, (∀ i ∈ S_act, 1 < ‖z i‖) → eval S_act c z ≠ 0) :
    ∀ z : ι → ℂ, (∀ i ∈ S_act \ K, 1 < ‖z i‖) →
      eval (S_act \ K) (fun S => if r ∈ S then c (S ∪ K) else c S) z ≠ 0 := by
  induction K using Finset.induction_on generalizing c with
  | empty =>
    intro z hz
    simpa [eval] using h_no_zero z (by simpa using hz)
  | @insert v K' hvK ih =>
    have hvS : v ∈ S_act := hK_sub (mem_insert_self v K')
    have hK'_sub : K' ⊆ S_act := fun x hx => hK_sub (mem_insert_of_mem hx)
    have hrK' : r ∉ K' := fun h => hrK (mem_insert_of_mem h)
    have hrv : r ≠ v := fun h => hrK (h ▸ mem_insert_self v K')
    let c' : Finset ι → ℂ := fun S => if r ∈ S then c (S ∪ K') else c S
    have h_ih := ih hK'_sub hrK' c hc_top h_no_zero
    have hr_mem : r ∈ S_act \ K' := mem_sdiff.mpr ⟨hr, hrK'⟩
    have hv_mem : v ∈ S_act \ K' := mem_sdiff.mpr ⟨hvS, hvK⟩
    have hc'_top : c' (S_act \ K') ≠ 0 := by
      dsimp [c']
      simp only [hr_mem, ↓reduceIte]
      have h_union : (S_act \ K') ∪ K' = S_act := sdiff_union_of_subset hK'_sub
      rwa [h_union]
    have hstep := asano_contract_step (S_act \ K') r v hr_mem hv_mem hrv c' hc'_top h_ih
    have h_sdiff_eq : (S_act \ K').erase v = S_act \ insert v K' := by
      ext x; simp only [mem_erase, mem_sdiff, mem_insert, not_or]; tauto
    intro z hz
    rw [← h_sdiff_eq]
    have hev_eq : eval ((S_act \ K').erase v) (contract r v c') z =
        eval ((S_act \ K').erase v) (fun S => if r ∈ S then c (S ∪ insert v K') else c S) z := by
      dsimp only [eval]
      refine sum_congr rfl fun S hS => ?_
      congr 1
      have hc_eq : contract r v c' S = if r ∈ S then c (S ∪ insert v K') else c S := by
        by_cases hrS : r ∈ S
        · simp only [contract, c', hrS, ↓reduceIte, mem_insert, or_true]
          have h_ins_u : insert v S ∪ K' = S ∪ insert v K' := by
            ext x; simp only [mem_union, mem_insert]; tauto
          rw [h_ins_u]
        · simp only [contract, c', hrS, ↓reduceIte]
      rw [hc_eq]
    rw [← hev_eq]
    exact hstep z (by rwa [h_sdiff_eq])

/-- Each pairwise Ising factor `1 + a z₁ + a z₂ + z₁ z₂` with `|a| ≤ 1` has no zero with
`‖z₁‖ > 1` and `‖z₂‖ > 1`. -/
lemma pairwise_factor_ne_zero {a : ℝ} (ha : |a| ≤ 1) {z₁ z₂ : ℂ}
    (hz₁ : 1 < ‖z₁‖) (hz₂ : 1 < ‖z₂‖) :
    1 + (a : ℂ) * z₁ + (a : ℂ) * z₂ + z₁ * z₂ ≠ 0 := by
  intro hzero
  have ha_sq : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha]
  have hz₂_add_ne : z₂ + (a : ℂ) ≠ 0 := by
    intro h0
    have hz₂_eq : z₂ = -(a : ℂ) := eq_neg_of_add_eq_zero_left h0
    have hnorm : ‖z₂‖ = |a| := by rw [hz₂_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hz₁_eq : z₁ * (z₂ + (a : ℂ)) = -(1 + (a : ℂ) * z₂) := by
    linear_combination hzero
  have hnorm_eq : ‖z₁‖ * ‖z₂ + (a : ℂ)‖ = ‖1 + (a : ℂ) * z₂‖ := by
    rw [← norm_mul, hz₁_eq, norm_neg]
  have hnorm_sq_diff : ‖z₂ + (a : ℂ)‖ ^ 2 - ‖1 + (a : ℂ) * z₂‖ ^ 2 =
      (‖z₂‖ ^ 2 - 1) * (1 - a ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  have hdiff_nonneg : 0 ≤ (‖z₂‖ ^ 2 - 1) * (1 - a ^ 2) := by
    apply mul_nonneg
    · nlinarith [norm_nonneg z₂]
    · linarith
  have hle_sq : ‖1 + (a : ℂ) * z₂‖ ^ 2 ≤ ‖z₂ + (a : ℂ)‖ ^ 2 := by linarith
  have hle : ‖1 + (a : ℂ) * z₂‖ ≤ ‖z₂ + (a : ℂ)‖ := by
    nlinarith [norm_nonneg (1 + (a : ℂ) * z₂), norm_nonneg (z₂ + (a : ℂ))]
  have hpos : 0 < ‖z₂ + (a : ℂ)‖ := norm_pos_iff.mpr hz₂_add_ne
  nlinarith

/-- The **ferromagnetic Ising partition polynomial** `Z(z)` for `n` spins with symmetric
couplings `a : Fin n → Fin n → ℝ`:
`Z(z) = ∑_{S : Finset (Fin n)} z^{S.card} * ∏_{i ∈ S, j ∉ S} a i j`. -/
def isingPartition {n : ℕ} (a : Fin n → Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ S : Finset (Fin n), z ^ S.card * ∏ i ∈ S, ∏ j ∈ Finset.univ \ S, (a i j : ℂ)

private abbrev Edge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }
private abbrev EdgeVar (n : ℕ) := Edge n × Bool

private def incVars {n : ℕ} (i : Fin n) : Finset (EdgeVar n) :=
  Finset.univ.filter fun v => (v.2 = false ∧ v.1.1.1 = i) ∨ (v.2 = true ∧ v.1.1.2 = i)

private lemma incVars_disjoint {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (incVars i) (incVars j) := by
  rw [disjoint_left]
  intro v hvi hvj
  simp only [incVars, mem_filter, mem_univ, true_and] at hvi hvj
  rcases hvi with ⟨hb1, hi1⟩ | ⟨hb1, hi1⟩ <;> rcases hvj with ⟨hb2, hj2⟩ | ⟨hb2, hj2⟩
  · exact hij (hi1.symm.trans hj2)
  · simp [hb1] at hb2
  · simp [hb1] at hb2
  · exact hij (hi1.symm.trans hj2)

private lemma incVars_nonempty {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : (incVars i).Nonempty := by
  have hj : ∃ j : Fin n, j ≠ i := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h => by simp [hi0, Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
  obtain ⟨j, hij⟩ := hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨(⟨(j, i), hlt⟩, true), ?_⟩
    simp [incVars]
  · refine ⟨(⟨(i, j), hlt⟩, false), ?_⟩
    simp [incVars]

private def prodCoeff {n : ℕ} (a : Fin n → Fin n → ℝ) (S : Finset (EdgeVar n)) : ℂ :=
  ∏ e : Edge n, if (e, false) ∈ S ↔ (e, true) ∈ S then 1 else (a e.1.1 e.1.2 : ℂ)

private lemma eval_prodCoeff {n : ℕ} (a : Fin n → Fin n → ℝ) (z : EdgeVar n → ℂ) :
    eval Finset.univ (prodCoeff a) z =
      ∏ e : Edge n, (1 + (a e.1.1 e.1.2 : ℂ) * z (e, false) +
        (a e.1.1 e.1.2 : ℂ) * z (e, true) + z (e, false) * z (e, true)) := by
  let f : Edge n → Bool × Bool → ℂ := fun e b =>
    match b with
    | (false, false) => 1
    | (true, false) => (a e.1.1 e.1.2 : ℂ) * z (e, false)
    | (false, true) => (a e.1.1 e.1.2 : ℂ) * z (e, true)
    | (true, true) => z (e, false) * z (e, true)
  have hrhs : ∀ e : Edge n,
      1 + (a e.1.1 e.1.2 : ℂ) * z (e, false) + (a e.1.1 e.1.2 : ℂ) * z (e, true) +
        z (e, false) * z (e, true) =
      ∑ b : Bool × Bool, f e b := by
    intro e
    simp [f, Fintype.sum_prod_type]
    ring
  simp_rw [hrhs]
  rw [Fintype.prod_sum]
  let equiv : (Edge n → Bool × Bool) ≃ Finset (EdgeVar n) :=
    { toFun := fun g => Finset.univ.filter fun v => if v.2 then (g v.1).2 else (g v.1).1
      invFun := fun S e => ((e, false) ∈ S, (e, true) ∈ S)
      left_inv := fun g => by
        ext e <;> simp
      right_inv := fun S => by
        ext ⟨e, b⟩
        cases b <;> simp }
  dsimp only [eval]
  rw [powerset_univ]
  symm
  refine Fintype.sum_equiv equiv _ _ fun g => ?_
  have hcoeff : prodCoeff a (equiv g) =
      ∏ e : Edge n, (if (g e).1 = (g e).2 then 1 else (a e.1.1 e.1.2 : ℂ)) := by
    dsimp [prodCoeff, equiv]
    refine prod_congr rfl fun e _ => ?_
    cases h1 : (g e).1 <;> cases h2 : (g e).2 <;> simp [h1, h2]
  have hmon : (∏ v ∈ equiv g, z v) =
      ∏ e : Edge n, (if (g e).1 then z (e, false) else 1) *
        (if (g e).2 then z (e, true) else 1) := by
    have h_filt : (∏ v ∈ equiv g, z v) = ∏ v : EdgeVar n, if v ∈ equiv g then z v else 1 := by
      rw [prod_ite_mem Finset.univ (equiv g) z, univ_inter]
    rw [h_filt, Fintype.prod_prod_type]
    refine prod_congr rfl fun e _ => ?_
    rw [Fintype.prod_bool]
    dsimp [equiv]
    simp [mul_comm]
  rw [hcoeff, hmon, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rcases hg : g e with ⟨_ | _, _ | _⟩ <;> simp [f]

private lemma prodCoeff_biUnion_incVars {n : ℕ} (a : Fin n → Fin n → ℝ)
    (ha_sym : ∀ i j, a i j = a j i) (U : Finset (Fin n)) :
    prodCoeff a (U.biUnion incVars) = ∏ i ∈ U, ∏ j ∈ Finset.univ \ U, (a i j : ℂ) := by
  have hmem_false : ∀ e : Edge n, (e, false) ∈ U.biUnion incVars ↔ e.1.1 ∈ U := by
    intro e
    simp only [mem_biUnion, incVars, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, ⟨_, rfl⟩ | ⟨h, _⟩⟩
      · exact hi
      · simp at h
    · intro hU
      exact ⟨e.1.1, hU, Or.inl rfl⟩
  have hmem_true : ∀ e : Edge n, (e, true) ∈ U.biUnion incVars ↔ e.1.2 ∈ U := by
    intro e
    simp only [mem_biUnion, incVars, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, ⟨h, _⟩ | ⟨_, rfl⟩⟩
      · simp at h
      · exact hi
    · intro hU
      exact ⟨e.1.2, hU, Or.inr rfl⟩
  dsimp [prodCoeff]
  simp_rw [hmem_false, hmem_true]
  -- Rewrite the RHS as a product over `Edge n`!
  let f_pair : Fin n × Fin n → ℂ := fun p =>
    if p.1 ∈ U ∧ p.2 ∉ U then (a p.1 p.2 : ℂ) else 1
  have hrhs : (∏ i ∈ U, ∏ j ∈ Finset.univ \ U, (a i j : ℂ)) =
      ∏ p : Fin n × Fin n, f_pair p := by
    rw [Fintype.prod_prod_type]
    have h1 : ∀ i : Fin n, (∏ j : Fin n, f_pair (i, j)) =
        if i ∈ U then ∏ j ∈ Finset.univ \ U, (a i j : ℂ) else 1 := by
      intro i
      by_cases hi : i ∈ U
      · simp only [hi, ↓reduceIte, f_pair, true_and]
        rw [← prod_filter]
        refine prod_congr (by ext j; simp) fun _ _ => rfl
      · simp [hi, f_pair]
    simp_rw [h1, prod_ite_mem, univ_inter]
  rw [hrhs]
  -- Split `Fin n × Fin n` into `<`, `=`, and `>`.
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
      ((Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) ∪
       (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1)) := by
    ext p; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
    exact lt_trichotomy p.1 p.2
  rw [huniv, prod_union, prod_union]
  · have heq_one : ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), f_pair p = 1 := by
      refine prod_eq_one fun p hp => ?_
      have hp_eq : p.1 = p.2 := (mem_filter.mp hp).2
      simp [f_pair, hp_eq]
    rw [heq_one, one_mul]
    have hlt_eq : (∏ e : Edge n, if e.1.1 ∈ U ∧ e.1.2 ∉ U then (a e.1.1 e.1.2 : ℂ) else 1) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f_pair p := by
      refine prod_bij (fun e _ => e.1) (fun e _ => mem_filter.mpr ⟨mem_univ _, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (mem_filter.mp hp).2⟩, mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hgt_eq : (∏ e : Edge n, if e.1.2 ∈ U ∧ e.1.1 ∉ U then (a e.1.1 e.1.2 : ℂ) else 1) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f_pair p := by
      refine prod_bij (fun e _ => (e.1.2, e.1.1)) (fun e _ => mem_filter.mpr ⟨mem_univ _, e.2⟩)
        (fun e₁ _ e₂ _ h => Subtype.ext (Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1))
        (fun p hp => ⟨⟨(p.2, p.1), (mem_filter.mp hp).2⟩, mem_univ _, Prod.ext rfl rfl⟩)
        (fun e _ => by simp [f_pair, ha_sym e.1.1 e.1.2])
    rw [← hlt_eq, ← hgt_eq, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    by_cases h1 : e.1.1 ∈ U <;> by_cases h2 : e.1.2 ∈ U <;> simp [h1, h2]
  · rw [disjoint_left]; intro p h1 h2; simp at h1 h2; omega
  · rw [disjoint_left]; intro p h1 h2; simp at h1 h2; rcases h2 with h2 | h2 <;> omega

private lemma isingPartition_ne_zero_of_norm_gt_one {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → Fin n → ℝ) (ha_sym : ∀ i j, a i j = a j i) (ha_bound : ∀ i j, |a i j| ≤ 1)
    {w : ℂ} (hw : 1 < ‖w‖) : isingPartition a w ≠ 0 := by
  have hne : ∀ i : Fin n, (incVars i).Nonempty := incVars_nonempty hn
  let r : Fin n → EdgeVar n := fun i => (hne i).choose
  have hr_mem : ∀ i, r i ∈ incVars i := fun i => (hne i).choose_spec
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne_ij
    exact (disjoint_left.mp (incVars_disjoint hne_ij)) (hr_mem i) (by rw [hij]; exact hr_mem j)
  have h_prod_nz : ∀ z : EdgeVar n → ℂ, (∀ v ∈ Finset.univ, 1 < ‖z v‖) →
      eval Finset.univ (prodCoeff a) z ≠ 0 := by
    intro z hz
    rw [eval_prodCoeff]
    refine prod_ne_zero_iff.mpr fun e _ => ?_
    exact pairwise_factor_ne_zero (ha_bound e.1.1 e.1.2)
      (hz (e, false) (mem_univ _)) (hz (e, true) (mem_univ _))
  have h_top : prodCoeff a Finset.univ ≠ 0 := by
    simp [prodCoeff]
  have h_ind : ∀ T : Finset (Fin n),
      let S_act := Finset.univ \ T.biUnion (fun i => (incVars i).erase (r i))
      let c_T : Finset (EdgeVar n) → ℂ := fun S =>
        prodCoeff a ((S \ T.image r) ∪ (T.filter (fun i => r i ∈ S)).biUnion incVars)
      c_T S_act ≠ 0 ∧ ∀ z : EdgeVar n → ℂ, (∀ v ∈ S_act, 1 < ‖z v‖) → eval S_act c_T z ≠ 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      dsimp only
      simp only [biUnion_empty, sdiff_empty, image_empty, filter_empty, union_empty]
      exact ⟨h_top, h_prod_nz⟩
    | @insert k T' hk ih =>
      obtain ⟨ih_top, ih_nz⟩ := ih
      let S_act' := Finset.univ \ T'.biUnion (fun i => (incVars i).erase (r i))
      let c' : Finset (EdgeVar n) → ℂ := fun S =>
        prodCoeff a ((S \ T'.image r) ∪ (T'.filter (fun i => r i ∈ S)).biUnion incVars)
      let K := (incVars k).erase (r k)
      have hK_sub : K ⊆ S_act' := by
        intro v hv
        rw [mem_sdiff]
        refine ⟨mem_univ _, ?_⟩
        intro hv_bi
        rcases mem_biUnion.mp hv_bi with ⟨i, hiT', hvi⟩
        have hki : k ≠ i := fun h => hk (h ▸ hiT')
        exact (disjoint_left.mp (incVars_disjoint hki)) (mem_erase.mp hv).2 (mem_erase.mp hvi).2
      have hrk_mem : r k ∈ S_act' := by
        rw [mem_sdiff]
        refine ⟨mem_univ _, ?_⟩
        intro hr_bi
        rcases mem_biUnion.mp hr_bi with ⟨i, hiT', hri⟩
        have hki : k ≠ i := fun h => hk (h ▸ hiT')
        exact (disjoint_left.mp (incVars_disjoint hki)) (hr_mem k) (mem_erase.mp hri).2
      have hrk_not_K : r k ∉ K := notMem_erase (r k) (incVars k)
      have hgrp := asano_contract_group S_act' K (r k) hK_sub hrk_mem hrk_not_K c' ih_top ih_nz
      have hS_eq : S_act' \ K =
          Finset.univ \ (insert k T').biUnion (fun i => (incVars i).erase (r i)) := by
        ext v
        simp only [S_act', K, mem_sdiff, mem_univ, true_and, biUnion_insert, mem_union, not_or]
        tauto
      have hc_eq : ∀ S, S ⊆ S_act' \ K →
          (if r k ∈ S then c' (S ∪ K) else c' S) =
          prodCoeff a ((S \ (insert k T').image r) ∪
            ((insert k T').filter (fun i => r i ∈ S)).biUnion incVars) := by
        intro S hS_sub
        dsimp [c']
        have hr_not_T' : r k ∉ T'.image r := by
          simp only [mem_image, not_exists, not_and]
          intro i hi heq
          rw [hr_inj heq] at hi
          exact hk hi
        have hK_not_T' : ∀ x ∈ K, x ∉ T'.image r := by
          intro x hx hx_img
          rcases mem_image.mp hx_img with ⟨i, hiT', rfl⟩
          have hki : k ≠ i := fun h => by rw [h] at hk; exact hk hiT'
          exact (disjoint_left.mp (incVars_disjoint hki))
            (mem_erase.mp hx).2 (hr_mem i)
        have hK_not_rT' : ∀ i ∈ T', r i ∈ S ∪ K ↔ r i ∈ S := by
          intro i hiT'
          constructor
          · intro h
            rcases mem_union.mp h with hS | hK
            · exact hS
            · exact absurd (mem_image_of_mem r hiT') (hK_not_T' (r i) hK)
          · exact fun h => mem_union_left K h
        by_cases hrS : r k ∈ S
        · simp only [hrS, ↓reduceIte]
          congr 1
          ext v
          simp only [mem_union, mem_sdiff, mem_image, mem_biUnion, mem_filter, mem_insert,
            image_insert]
          constructor
          · rintro (⟨hvSK, hvT'⟩ | ⟨i, ⟨hiT', hri⟩, hvi⟩)
            · rcases hvSK with hvS | hvK
              · by_cases hvk : v = r k
                · exact Or.inr ⟨k, ⟨Or.inl rfl, hvk ▸ hrS⟩, hvk ▸ hr_mem k⟩
                · exact Or.inl ⟨hvS, by rintro (rfl | h); exact hvk rfl; exact hvT' h⟩
              · exact Or.inr ⟨k, ⟨Or.inl rfl, hrS⟩, (mem_erase.mp hvK).2⟩
            · exact Or.inr ⟨i, ⟨Or.inr hiT', (hK_not_rT' i hiT').mp (mem_union.mpr hri)⟩, hvi⟩
          · rintro (⟨hvS, hv_not⟩ | ⟨i, ⟨hik | hiT', hri⟩, hvi⟩)
            · exact Or.inl ⟨Or.inl hvS, fun h => hv_not (Or.inr h)⟩
            · rw [hik] at hri hvi
              by_cases hvr : v = r k
              · exact Or.inl ⟨Or.inl (hvr ▸ hrS), fun h => hr_not_T' (mem_image.mpr (hvr ▸ h))⟩
              · exact Or.inl ⟨Or.inr (mem_erase.mpr ⟨hvr, hvi⟩),
                  fun h => hK_not_T' v (mem_erase.mpr ⟨hvr, hvi⟩) (mem_image.mpr h)⟩
            · exact Or.inr ⟨i, ⟨hiT', mem_union.mp ((hK_not_rT' i hiT').mpr hri)⟩, hvi⟩
        · simp only [hrS, ↓reduceIte]
          congr 1
          ext v
          simp only [mem_union, mem_sdiff, mem_image, mem_biUnion, mem_filter, mem_insert,
            image_insert]
          constructor
          · rintro (⟨hvS, hvT'⟩ | ⟨i, ⟨hiT', hri⟩, hvi⟩)
            · by_cases hvk : v = r k
              · exact absurd (hvk ▸ hvS) hrS
              · exact Or.inl ⟨hvS, by rintro (rfl | h); exact hvk rfl; exact hvT' h⟩
            · exact Or.inr ⟨i, ⟨Or.inr hiT', hri⟩, hvi⟩
          · rintro (⟨hvS, hv_not⟩ | ⟨i, ⟨rfl | hiT', hri⟩, hvi⟩)
            · exact Or.inl ⟨hvS, fun h => hv_not (Or.inr h)⟩
            · exact absurd hri hrS
            · exact Or.inr ⟨i, ⟨hiT', hri⟩, hvi⟩
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [← hS_eq, ← hc_eq (S_act' \ K) Subset.rfl]
        simp only [mem_sdiff.mpr ⟨hrk_mem, hrk_not_K⟩, ↓reduceIte]
        have h_union : (S_act' \ K) ∪ K = S_act' := sdiff_union_of_subset hK_sub
        rwa [h_union]
      · intro z hz
        rw [← hS_eq] at hz ⊢
        have hev_eq : eval (S_act' \ K) (fun S =>
            prodCoeff a ((S \ (insert k T').image r) ∪
              ((insert k T').filter (fun i => r i ∈ S)).biUnion incVars)) z =
            eval (S_act' \ K) (fun S => if r k ∈ S then c' (S ∪ K) else c' S) z := by
          dsimp only [eval]
          refine sum_congr rfl fun S hS => ?_
          rw [hc_eq S (mem_powerset.mp hS)]
        rw [hev_eq]
        exact hgrp z hz
  have h_univ := (h_ind Finset.univ).2 (fun _ => w) (fun _ _ => hw)
  have hS_univ : Finset.univ \ (Finset.univ : Finset (Fin n)).biUnion
      (fun i => (incVars i).erase (r i)) = Finset.univ.image r := by
    ext v
    simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, mem_erase, not_exists, not_and,
      mem_image]
    constructor
    · intro hv
      -- Every `v : EdgeVar n` belongs to `incVars i` for some `i` (its `false` or `true` endpoint).
      have hv_inc : ∃ i, v ∈ incVars i := by
        rcases v with ⟨e, b⟩
        cases b
        · exact ⟨e.1.1, by simp [incVars]⟩
        · exact ⟨e.1.2, by simp [incVars]⟩
      obtain ⟨i, hi⟩ := hv_inc
      have hvr : v = r i := by
        by_contra hne
        exact hv i hne hi
      exact ⟨i, hvr.symm⟩
    · rintro ⟨i, _, rfl⟩ j hne hinc
      by_cases hij : i = j
      · exact hne (congrArg r hij)
      · exact (disjoint_left.mp (incVars_disjoint hij)) (hr_mem i) hinc
  rw [hS_univ] at h_univ
  have hising : isingPartition a w =
      eval (Finset.univ.image r) (fun S =>
        prodCoeff a ((S \ Finset.univ.image r) ∪
          (Finset.univ.filter (fun i => r i ∈ S)).biUnion incVars)) (fun _ => w) := by
    dsimp only [isingPartition, eval]
    refine sum_bij (fun U _ => U.image r)
      (fun U _ => mem_powerset.mpr (image_subset_image (subset_univ U)))
      (fun U₁ _ U₂ _ heq => image_injective hr_inj heq)
      (fun S hS => ⟨Finset.univ.filter (fun i => r i ∈ S), mem_univ _, ?_⟩)
      (fun U _ => ?_)
    · ext v
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_powerset.mp hS hv)
        exact ⟨i, hv, rfl⟩
    · have h_sdiff : U.image r \ Finset.univ.image r = ∅ :=
        sdiff_eq_empty_iff_subset.mpr (image_subset_image (subset_univ U))
      have h_filt : Finset.univ.filter (fun i => r i ∈ U.image r) = U := by
        ext i
        simp only [mem_filter, mem_univ, true_and, hr_inj.mem_finset_image]
      rw [h_sdiff, empty_union, h_filt, prodCoeff_biUnion_incVars a ha_sym U, prod_const,
        card_image_of_injective U hr_inj]
      ring
  rw [hising]
  exact h_univ

private lemma isingPartition_zero {n : ℕ} (a : Fin n → Fin n → ℝ) :
    isingPartition a 0 = 1 := by
  dsimp [isingPartition]
  rw [sum_eq_single ∅]
  · simp
  · intro S _ hne
    have hpos : 0 < S.card := card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
    simp [zero_pow hpos.ne']
  · intro h; exact absurd (mem_univ _) h

private lemma isingPartition_inv {n : ℕ} (a : Fin n → Fin n → ℝ)
    (ha_sym : ∀ i j, a i j = a j i) {z : ℂ} (hz : z ≠ 0) :
    isingPartition a z⁻¹ = (z⁻¹) ^ n * isingPartition a z := by
  dsimp [isingPartition]
  rw [mul_sum]
  refine sum_bij (fun S _ => Finset.univ \ S) (fun _ _ => mem_univ _)
    (fun S₁ _ S₂ _ heq => by
      have := congrArg (fun T => Finset.univ \ T) heq
      simpa [Finset.sdiff_sdiff_eq_self (subset_univ S₁),
        Finset.sdiff_sdiff_eq_self (subset_univ S₂)] using this)
    (fun S _ => ⟨Finset.univ \ S, mem_univ _, by simp⟩)
    (fun S _ => ?_)
  have hcard : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have hle : S.card ≤ n := by
    simpa [Fintype.card_fin] using card_le_univ S
  have hpow : (z⁻¹) ^ S.card = (z⁻¹) ^ n * z ^ (n - S.card) := by
    rw [← zpow_natCast z⁻¹ S.card, ← zpow_natCast z⁻¹ n, ← zpow_natCast z (n - S.card)]
    have hsub : ((n - S.card : ℕ) : ℤ) = (n : ℤ) - (S.card : ℤ) := Int.ofNat_sub hle
    rw [hsub, zpow_sub₀ hz]
    simp only [zpow_natCast]
    field_simp
    simp [hz]
  have hprod : (∏ i ∈ Finset.univ \ S, ∏ j ∈ Finset.univ \ (Finset.univ \ S), (a i j : ℂ)) =
      ∏ i ∈ S, ∏ j ∈ Finset.univ \ S, (a i j : ℂ) := by
    have hcompl : Finset.univ \ (Finset.univ \ S) = S := by simp
    rw [hcompl, prod_comm]
    refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
    rw [ha_sym i j]
  rw [hcard, hpow, hprod]
  ring

/-- **Lee-Yang circle theorem**: for `n` spins with symmetric ferromagnetic couplings
`a : Fin n → Fin n → ℝ` satisfying `|a i j| ≤ 1`, every complex root `z` of the Ising
partition polynomial `isingPartition a z = 0` lies on the unit circle `‖z‖ = 1`. -/
theorem lee_yang_circle {n : ℕ} (a : Fin n → Fin n → ℝ) (ha_sym : ∀ i j, a i j = a j i)
    (ha_bound : ∀ i j, |a i j| ≤ 1) {z : ℂ} (hz : isingPartition a z = 0) : ‖z‖ = 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : isingPartition a z = 1 := by
      dsimp [isingPartition]
      rw [sum_eq_single ∅]
      · simp
      · intro S _ hne
        exfalso
        exact hne (eq_empty_of_forall_notMem fun i => Fin.elim0 i)
      · intro h; exact absurd (mem_univ _) h
    rw [h1] at hz
    exact absurd hz one_ne_zero
  · by_cases hn1 : n = 1
    · subst hn1
      have h1z : isingPartition a z = 1 + z := by
        dsimp [isingPartition]
        have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
          ext S
          simp only [mem_univ, mem_insert, mem_singleton, true_iff]
          by_cases h0 : (0 : Fin 1) ∈ S
          · right; ext x; rw [Fin.fin_one_eq_zero x]; simpa using h0
          · left; ext x; rw [Fin.fin_one_eq_zero x]; simpa using h0
        rw [huniv, sum_pair (by simp)]
        have hcomp : Finset.univ \ ({0} : Finset (Fin 1)) = ∅ := by
          ext x; rw [Fin.fin_one_eq_zero x]; simp
        simp
      rw [h1z] at hz
      have hz_eq : z = -1 := eq_neg_of_add_eq_zero_right hz
      rw [hz_eq, norm_neg, norm_one]
    · have hn2 : 2 ≤ n := by omega
      have hz_ne : z ≠ 0 := by
        intro h0
        rw [h0, isingPartition_zero] at hz
        exact one_ne_zero hz
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hinv_gt : 1 < ‖z⁻¹‖ := by
          rw [norm_inv]
          exact one_lt_inv₀ (norm_pos_iff.mpr hz_ne) |>.mpr hlt
        have hinv_zero : isingPartition a z⁻¹ = 0 := by
          rw [isingPartition_inv a ha_sym hz_ne, hz, mul_zero]
        exact isingPartition_ne_zero_of_norm_gt_one hn2 a ha_sym ha_bound hinv_gt hinv_zero
      · exact isingPartition_ne_zero_of_norm_gt_one hn2 a ha_sym ha_bound hgt hz

end LeeYangCircle
