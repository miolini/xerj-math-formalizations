/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Field.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sipser-Lautemann Theorem

This file formalizes the Sipser-Lautemann theorem (Q7525845), showing that
`BPP ⊆ Σ₂^P ∩ Π₂^P` via Lautemann's covering lemma on the Boolean hypercube
`Fin m → ZMod 2`.

## Main Results

* `SipserLautemann.lautemann_covering`: if `A : Finset (Fin m → ZMod 2)` satisfies
  `((2 ^ m - A.card : ℚ) / 2 ^ m) ^ k * 2 ^ m < 1`, then there exists `t : Fin k → (Fin m → ZMod 2)`
  such that `∀ r, ∃ i, r + t i ∈ A`.
* `SipserLautemann.lautemann_soundness`: if `k * A.card < 2 ^ m`, then no `k`-tuple of
  translates of `A` covers `Fin m → ZMod 2`.
* `SipserLautemann.sipser_lautemann_sigma2`: `∃∀` (`Σ₂`) characterization of a `BPP` language.
* `SipserLautemann.sipser_lautemann_pi2`: `∀∃` (`Π₂`) characterization of a `BPP` language.
* `SipserLautemann.sipser_lautemann`: combined `Σ₂ ∩ Π₂` characterization.
-/

public section

namespace SipserLautemann

open Finset

section Helpers

private lemma card_hypercube (m : ℕ) :
    Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
  simp [ZMod.card, Fintype.card_fin]

private lemma card_bad_tuples {m k : ℕ} (A : Finset (Fin m → ZMod 2)) (r : Fin m → ZMod 2) :
    (Finset.univ.filter (fun t : Fin k → (Fin m → ZMod 2) => ∀ i, r + t i ∉ A)).card =
      (2 ^ m - A.card) ^ k := by
  let e : (Fin k → (Fin m → ZMod 2)) ≃ (Fin k → (Fin m → ZMod 2)) :=
    { toFun := fun t i => r + t i
      invFun := fun u i => u i - r
      left_inv := fun t => by ext i; simp
      right_inv := fun u => by ext i; simp }
  have hbij : (Finset.univ.filter (fun t : Fin k → (Fin m → ZMod 2) => ∀ i, r + t i ∉ A)).card =
      (Finset.univ.filter (fun u : Fin k → (Fin m → ZMod 2) => ∀ i, u i ∈ Aᶜ)).card := by
    refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, fun i => Finset.mem_compl.mpr (ht.2 i)⟩
    · intro t₁ _ t₂ _ h
      exact e.injective h
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, e.apply_symm_apply u⟩
      have hi := Finset.mem_compl.mp (hu.2 i)
      simpa [e] using hi
  rw [hbij]
  have hpi : Finset.univ.filter (fun u : Fin k → (Fin m → ZMod 2) => ∀ i, u i ∈ Aᶜ) =
      Fintype.piFinset (fun _ : Fin k => Aᶜ) := by
    ext u
    simp [Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Finset.card_compl,
    card_hypercube]

end Helpers

/-- **Lautemann's Covering Lemma** (Q7525845): if `A : Finset (Fin m → ZMod 2)` satisfies
`((2 ^ m - A.card : ℚ) / 2 ^ m) ^ k * 2 ^ m < 1`, then there exists a `k`-tuple of shifts
`t : Fin k → (Fin m → ZMod 2)` such that `∀ r, ∃ i, r + t i ∈ A`. -/
public theorem lautemann_covering {m k : ℕ} (A : Finset (Fin m → ZMod 2))
    (hcov : ((2 ^ m - A.card : ℚ) / (2 ^ m : ℚ)) ^ k * (2 ^ m : ℚ) < 1) :
    ∃ t : Fin k → (Fin m → ZMod 2), ∀ r : Fin m → ZMod 2, ∃ i : Fin k, r + t i ∈ A := by
  by_contra hno
  push Not at hno
  have huniv : (Finset.univ : Finset (Fin k → (Fin m → ZMod 2))) ⊆
      Finset.univ.biUnion (fun r : Fin m → ZMod 2 =>
        Finset.univ.filter (fun t : Fin k → (Fin m → ZMod 2) => ∀ i, r + t i ∉ A)) := by
    intro t _
    obtain ⟨r, hr⟩ := hno t
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hr⟩⟩
  have hcard_le : (2 ^ m) ^ k ≤ 2 ^ m * (2 ^ m - A.card) ^ k := by
    have h1 : (Finset.univ : Finset (Fin k → (Fin m → ZMod 2))).card = (2 ^ m) ^ k := by
      rw [Finset.card_univ, Fintype.card_fun, card_hypercube, Fintype.card_fin]
    have h2 : (Finset.univ.biUnion (fun r : Fin m → ZMod 2 =>
        Finset.univ.filter (fun t : Fin k → (Fin m → ZMod 2) => ∀ i, r + t i ∉ A))).card ≤
        2 ^ m * (2 ^ m - A.card) ^ k := by
      calc (Finset.univ.biUnion _).card
          ≤ ∑ r : Fin m → ZMod 2,
              (Finset.univ.filter (fun t : Fin k → (Fin m → ZMod 2) => ∀ i, r + t i ∉ A)).card :=
            Finset.card_biUnion_le
        _ = ∑ _r : Fin m → ZMod 2, (2 ^ m - A.card) ^ k := by
            refine Finset.sum_congr rfl fun r _ => card_bad_tuples A r
        _ = 2 ^ m * (2 ^ m - A.card) ^ k := by
            rw [Finset.sum_const, Finset.card_univ, card_hypercube, smul_eq_mul]
    exact le_trans (h1 ▸ Finset.card_le_card huniv) h2
  have hcard_le_q : ((2 ^ m : ℚ)) ^ k ≤ (2 ^ m : ℚ) * ((2 ^ m - A.card : ℚ)) ^ k := by
    have hle : A.card ≤ 2 ^ m := by
      simpa [card_hypercube] using A.card_le_univ
    have hq : (((2 ^ m) ^ k : ℕ) : ℚ) ≤ ((2 ^ m * (2 ^ m - A.card) ^ k : ℕ) : ℚ) := by
      exact_mod_cast hcard_le
    push_cast [Nat.cast_sub hle] at hq
    exact hq
  have hpow_pos : (0 : ℚ) < (2 ^ m : ℚ) ^ k := by positivity
  have hdiv : (1 : ℚ) ≤ ((2 ^ m - A.card : ℚ) / (2 ^ m : ℚ)) ^ k * (2 ^ m : ℚ) := by
    rw [div_pow, mul_comm, ← mul_div_assoc]
    exact (le_div_iff₀ hpow_pos).mpr (by simpa using hcard_le_q)
  linarith

/-- **Lautemann's Soundness Lemma** (Q7525845): if `k * A.card < 2 ^ m`, then no `k`-tuple
of shifts `t : Fin k → (Fin m → ZMod 2)` can cover `Fin m → ZMod 2` by translates of `A`. -/
public theorem lautemann_soundness {m k : ℕ} (A : Finset (Fin m → ZMod 2))
    (hsound : k * A.card < 2 ^ m) :
    ¬ ∃ t : Fin k → (Fin m → ZMod 2), ∀ r : Fin m → ZMod 2, ∃ i : Fin k, r + t i ∈ A := by
  rintro ⟨t, ht⟩
  have huniv : (Finset.univ : Finset (Fin m → ZMod 2)) ⊆
      Finset.univ.biUnion (fun i : Fin k => A.image (fun a => a - t i)) := by
    intro r _
    obtain ⟨i, hi⟩ := ht r
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨r + t i, hi, ?_⟩⟩
    simp
  have hcard_le : 2 ^ m ≤ k * A.card := by
    have h1 : (Finset.univ : Finset (Fin m → ZMod 2)).card = 2 ^ m := by
      rw [Finset.card_univ, card_hypercube]
    have h2 : (Finset.univ.biUnion (fun i : Fin k => A.image (fun a => a - t i))).card ≤
        k * A.card := by
      calc (Finset.univ.biUnion (fun i : Fin k => A.image (fun a => a - t i))).card
          ≤ ∑ i : Fin k, (A.image (fun a => a - t i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, A.card := Finset.sum_le_sum fun i _ => Finset.card_image_le
        _ = k * A.card := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    exact le_trans (h1 ▸ Finset.card_le_card huniv) h2
  omega

/-- **Sipser-Lautemann `Σ₂` Characterization** (Q7525845): for any language `L : α → Prop`
admitting a `BPP` verifier `V : α → (Fin m → ZMod 2) → Bool` with error `ε ≥ 0`
satisfying `(k : ℚ) * ε < 1` and `ε ^ k * (2 ^ m : ℚ) < 1`, `L x` holds if and only if
`∃ t : Fin k → (Fin m → ZMod 2), ∀ r, ∃ i, V x (r + t i) = true`. -/
public theorem sipser_lautemann_sigma2 {α : Type*} {m k : ℕ}
    (L : α → Prop) (V : α → (Fin m → ZMod 2) → Bool) (ε : ℚ)
    (hk_eps : (k : ℚ) * ε < 1) (heps_pow : ε ^ k * (2 ^ m : ℚ) < 1)
    (hcomp : ∀ x, L x →
      ((2 ^ m - (Finset.univ.filter (fun r => V x r = true)).card : ℚ) / (2 ^ m : ℚ)) ≤ ε)
    (hsound : ∀ x, ¬ L x →
      ((Finset.univ.filter (fun r => V x r = true)).card : ℚ) / (2 ^ m : ℚ) ≤ ε) :
    ∀ x, L x ↔ ∃ t : Fin k → (Fin m → ZMod 2), ∀ r : Fin m → ZMod 2, ∃ i : Fin k, V x (r + t i) = true := by
  intro x
  let A : Finset (Fin m → ZMod 2) := Finset.univ.filter (fun r => V x r = true)
  have h2m_pos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  constructor
  · intro hx
    have hc := hcomp x hx
    have hnonneg : 0 ≤ ((2 ^ m - A.card : ℚ) / (2 ^ m : ℚ)) := by
      have hle : A.card ≤ 2 ^ m := by simpa [card_hypercube] using A.card_le_univ
      have hle_q : (A.card : ℚ) ≤ (2 ^ m : ℚ) := by exact_mod_cast hle
      exact div_nonneg (sub_nonneg.mpr hle_q) (le_of_lt h2m_pos)
    have hpow : ((2 ^ m - A.card : ℚ) / (2 ^ m : ℚ)) ^ k * (2 ^ m : ℚ) < 1 := by
      calc ((2 ^ m - A.card : ℚ) / (2 ^ m : ℚ)) ^ k * (2 ^ m : ℚ)
          ≤ ε ^ k * (2 ^ m : ℚ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnonneg hc k) (le_of_lt h2m_pos)
        _ < 1 := heps_pow
    obtain ⟨t, ht⟩ := lautemann_covering A hpow
    refine ⟨t, fun r => ?_⟩
    obtain ⟨i, hi⟩ := ht r
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · intro ⟨t, ht⟩
    by_contra hnx
    have hs := hsound x hnx
    have hlt : k * A.card < 2 ^ m := by
      have hq : (k : ℚ) * (A.card : ℚ) < (2 ^ m : ℚ) := by
        calc (k : ℚ) * (A.card : ℚ)
            = (k : ℚ) * ((A.card : ℚ) / (2 ^ m : ℚ)) * (2 ^ m : ℚ) := by
              field_simp [ne_of_gt h2m_pos]
          _ ≤ (k : ℚ) * ε * (2 ^ m : ℚ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
                (le_of_lt h2m_pos)
          _ < 1 * (2 ^ m : ℚ) := mul_lt_mul_of_pos_right hk_eps h2m_pos
          _ = (2 ^ m : ℚ) := one_mul _
      exact_mod_cast hq
    apply lautemann_soundness A hlt
    refine ⟨t, fun r => ?_⟩
    obtain ⟨i, hi⟩ := ht r
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- **Sipser-Lautemann `Π₂` Characterization** (Q7525845): under the same `BPP` hypotheses,
`L x` holds if and only if `∀ t : Fin k → (Fin m → ZMod 2), ∃ r, ∀ i, V x (r + t i) = true`. -/
public theorem sipser_lautemann_pi2 {α : Type*} {m k : ℕ}
    (L : α → Prop) (V : α → (Fin m → ZMod 2) → Bool) (ε : ℚ)
    (hk_eps : (k : ℚ) * ε < 1) (heps_pow : ε ^ k * (2 ^ m : ℚ) < 1)
    (hcomp : ∀ x, L x →
      ((2 ^ m - (Finset.univ.filter (fun r => V x r = true)).card : ℚ) / (2 ^ m : ℚ)) ≤ ε)
    (hsound : ∀ x, ¬ L x →
      ((Finset.univ.filter (fun r => V x r = true)).card : ℚ) / (2 ^ m : ℚ) ≤ ε) :
    ∀ x, L x ↔ ∀ t : Fin k → (Fin m → ZMod 2), ∃ r : Fin m → ZMod 2, ∀ i : Fin k, V x (r + t i) = true := by
  have hcomp_not : ∀ x, ¬ L x →
      ((2 ^ m - (Finset.univ.filter (fun r => (!V x r) = true)).card : ℚ) / (2 ^ m : ℚ)) ≤ ε := by
    intro x hnx
    have hsplit : (Finset.univ.filter (fun r => (!V x r) = true)).card +
        (Finset.univ.filter (fun r => V x r = true)).card = 2 ^ m := by
      have hunion : Finset.univ.filter (fun r : Fin m → ZMod 2 => (!V x r) = true) =
          (Finset.univ.filter (fun r : Fin m → ZMod 2 => V x r = true))ᶜ := by
        ext r; simp
      rw [hunion, Finset.card_compl_add_card, card_hypercube]
    have heq : ((2 ^ m : ℚ) - (Finset.univ.filter (fun r => (!V x r) = true)).card) =
        ((Finset.univ.filter (fun r => V x r = true)).card : ℚ) := by
      have hq : (((Finset.univ.filter (fun r => (!V x r) = true)).card +
          (Finset.univ.filter (fun r => V x r = true)).card : ℕ) : ℚ) = ((2 ^ m : ℕ) : ℚ) := by
        exact_mod_cast hsplit
      push_cast at hq
      linarith
    rw [heq]
    exact hsound x hnx
  have hsound_not : ∀ x, ¬ ¬ L x →
      ((Finset.univ.filter (fun r => (!V x r) = true)).card : ℚ) / (2 ^ m : ℚ) ≤ ε := by
    intro x hx
    have hx' : L x := not_not.mp hx
    have hsplit : (Finset.univ.filter (fun r => (!V x r) = true)).card +
        (Finset.univ.filter (fun r => V x r = true)).card = 2 ^ m := by
      have hunion : Finset.univ.filter (fun r : Fin m → ZMod 2 => (!V x r) = true) =
          (Finset.univ.filter (fun r : Fin m → ZMod 2 => V x r = true))ᶜ := by
        ext r; simp
      rw [hunion, Finset.card_compl_add_card, card_hypercube]
    have heq : ((Finset.univ.filter (fun r => (!V x r) = true)).card : ℚ) =
        ((2 ^ m : ℚ) - (Finset.univ.filter (fun r => V x r = true)).card) := by
      have hq : (((Finset.univ.filter (fun r => (!V x r) = true)).card +
          (Finset.univ.filter (fun r => V x r = true)).card : ℕ) : ℚ) = ((2 ^ m : ℕ) : ℚ) := by
        exact_mod_cast hsplit
      push_cast at hq
      linarith
    rw [heq]
    exact hcomp x hx'
  have hsig := sipser_lautemann_sigma2 (fun x => ¬ L x) (fun x r => !V x r) ε hk_eps heps_pow
    hcomp_not hsound_not
  intro x
  have h1 := not_congr (hsig x)
  push Not at h1
  simpa using h1

/-- **Sipser-Lautemann Theorem** (Q7525845): any `BPP` language admits both `Σ₂` (`∃∀`)
and `Π₂` (`∀∃`) characterizations. -/
public theorem sipser_lautemann {α : Type*} {m k : ℕ}
    (L : α → Prop) (V : α → (Fin m → ZMod 2) → Bool) (ε : ℚ)
    (hk_eps : (k : ℚ) * ε < 1) (heps_pow : ε ^ k * (2 ^ m : ℚ) < 1)
    (hcomp : ∀ x, L x →
      ((2 ^ m - (Finset.univ.filter (fun r => V x r = true)).card : ℚ) / (2 ^ m : ℚ)) ≤ ε)
    (hsound : ∀ x, ¬ L x →
      ((Finset.univ.filter (fun r => V x r = true)).card : ℚ) / (2 ^ m : ℚ) ≤ ε) :
    (∀ x, L x ↔ ∃ t : Fin k → (Fin m → ZMod 2), ∀ r : Fin m → ZMod 2, ∃ i : Fin k, V x (r + t i) = true) ∧
    (∀ x, L x ↔ ∀ t : Fin k → (Fin m → ZMod 2), ∃ r : Fin m → ZMod 2, ∀ i : Fin k, V x (r + t i) = true) :=
  ⟨sipser_lautemann_sigma2 L V ε hk_eps heps_pow hcomp hsound,
   sipser_lautemann_pi2 L V ε hk_eps heps_pow hcomp hsound⟩

end SipserLautemann
