/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Diller-Dress Theorem

This file formalizes the Diller-Dress theorem: if `K / F` is a finite extension
of fields of characteristic different from `2` and `K` is Pythagorean (every sum
of two squares in `K` is a square in `K`), then `F` is Pythagorean.

The proof proceeds by strong induction on `[K : F]`:
1. If `[K : F]` is odd, any `x ∈ F` that is a square in `K` is already a square in `F`.
2. Otherwise, if `F` is not Pythagorean, some `a = u^2 + v^2` (`u, v ∈ F`) is a
   non-square in `F` but a square `α^2` in `K`. Then `E = F(α) ⊆ K` has `[E : F] = 2`,
   so `[K : E] < [K : F]`, whence `E` is Pythagorean by induction.
3. Finally, if `F(√a)` is Pythagorean for a non-square `a = u^2 + v^2` (`char F ≠ 2`),
   evaluating `1 + (u/v + (1/v)√a)^2 = r^2` and taking the norm yields `a` as a square
   in `F`, contradiction.
-/

public section

noncomputable section

namespace DillerDress

/-- A field `F` is Pythagorean if every sum of two squares in `F` is a square in `F`. -/
def IsPythagorean (F : Type*) [Field F] : Prop :=
  ∀ a b : F, IsSquare (a ^ 2 + b ^ 2)

section Helpers

private lemma isSquare_of_isSquare_odd_finrank {F K : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] (hodd : Odd (Module.finrank F K)) {x : F}
    (hx : IsSquare (algebraMap F K x)) : IsSquare x := by
  by_cases hx_sq : IsSquare x
  · exact hx_sq
  obtain ⟨z, hz⟩ := hx
  let E : IntermediateField F K := IntermediateField.adjoin F {z}
  have hz_mem : z ∈ E := IntermediateField.subset_adjoin F {z} (Set.mem_singleton z)
  have hz2 : z * z = algebraMap F K x := hz.symm
  have hspan : (⊤ : Submodule F E) ≤ Submodule.span F {1, (⟨z, hz_mem⟩ : E)} := by
    let S : Subalgebra F K :=
      { carrier := {w : K | ∃ c₀ c₁ : F, w = algebraMap F K c₀ + algebraMap F K c₁ * z}
        mul_mem' := by
          rintro _ _ ⟨a₀, a₁, rfl⟩ ⟨b₀, b₁, rfl⟩
          refine ⟨a₀ * b₀ + a₁ * b₁ * x, a₀ * b₁ + a₁ * b₀, ?_⟩
          calc (algebraMap F K a₀ + algebraMap F K a₁ * z) *
                (algebraMap F K b₀ + algebraMap F K b₁ * z)
              = algebraMap F K (a₀ * b₀) + algebraMap F K (a₀ * b₁ + a₁ * b₀) * z +
                algebraMap F K (a₁ * b₁) * (z * z) := by
                  simp only [map_add, map_mul]; ring
            _ = algebraMap F K (a₀ * b₀ + a₁ * b₁ * x) +
                algebraMap F K (a₀ * b₁ + a₁ * b₀) * z := by
                  rw [hz2]; simp only [map_add, map_mul]; ring
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₀, a₁, rfl⟩ ⟨b₀, b₁, rfl⟩
          exact ⟨a₀ + b₀, a₁ + b₁, by simp only [map_add]; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        algebraMap_mem' := fun c => ⟨c, 0, by simp⟩ }
    have hinv : ∀ w ∈ S, w⁻¹ ∈ S := by
      rintro w ⟨a₀, a₁, rfl⟩
      by_cases hw : algebraMap F K a₀ + algebraMap F K a₁ * z = 0
      · rw [hw, inv_zero]; exact ⟨0, 0, by simp⟩
      · have hden : a₀ ^ 2 - x * a₁ ^ 2 ≠ 0 := by
          intro h0
          by_cases ha1 : a₁ = 0
          · subst ha1
            simp only [sq, mul_zero, sub_zero] at h0
            have ha0 : a₀ = 0 := mul_self_eq_zero.mp h0
            apply hw; simp [ha0]
          · apply hx_sq
            refine ⟨a₀ / a₁, ?_⟩
            have ha02 : a₀ ^ 2 = x * a₁ ^ 2 := sub_eq_zero.mp h0
            field_simp [ha1]
            linear_combination -ha02
        refine ⟨a₀ / (a₀ ^ 2 - x * a₁ ^ 2), -a₁ / (a₀ ^ 2 - x * a₁ ^ 2), ?_⟩
        apply inv_eq_of_mul_eq_one_right
        have hmul : (algebraMap F K a₀ + algebraMap F K a₁ * z) *
            (algebraMap F K (a₀ / (a₀ ^ 2 - x * a₁ ^ 2)) +
              algebraMap F K (-a₁ / (a₀ ^ 2 - x * a₁ ^ 2)) * z) =
            algebraMap F K ((a₀ ^ 2 - x * a₁ ^ 2) / (a₀ ^ 2 - x * a₁ ^ 2)) := by
          calc (algebraMap F K a₀ + algebraMap F K a₁ * z) *
                (algebraMap F K (a₀ / (a₀ ^ 2 - x * a₁ ^ 2)) +
                  algebraMap F K (-a₁ / (a₀ ^ 2 - x * a₁ ^ 2)) * z)
              = algebraMap F K (a₀ * (a₀ / (a₀ ^ 2 - x * a₁ ^ 2))) +
                algebraMap F K (a₁ * (-a₁ / (a₀ ^ 2 - x * a₁ ^ 2))) * (z * z) +
                algebraMap F K (a₀ * (-a₁ / (a₀ ^ 2 - x * a₁ ^ 2)) +
                  a₁ * (a₀ / (a₀ ^ 2 - x * a₁ ^ 2))) * z := by
                  simp only [map_add, map_mul]; ring
            _ = algebraMap F K ((a₀ ^ 2 - x * a₁ ^ 2) / (a₀ ^ 2 - x * a₁ ^ 2)) := by
                  rw [hz2]
                  have hcancel : a₀ * (-a₁ / (a₀ ^ 2 - x * a₁ ^ 2)) +
                      a₁ * (a₀ / (a₀ ^ 2 - x * a₁ ^ 2)) = 0 := by ring
                  rw [hcancel, map_zero, zero_mul, add_zero, ← map_mul, ← map_add]
                  congr 1; ring
        rw [hmul, div_self hden, map_one]
    let E₂ : IntermediateField F K := IntermediateField.mk S hinv
    have hE_le : E ≤ E₂ := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨0, 1, by simp⟩
    intro ⟨w, hw⟩ _
    obtain ⟨c₀, c₁, hcw⟩ := hE_le hw
    rw [Submodule.mem_span_pair]
    refine ⟨c₀, c₁, ?_⟩
    ext
    simp [Algebra.smul_def, hcw]
  have hfin_le : Module.finrank F E ≤ 2 := by
    calc Module.finrank F E
        = Module.finrank F (⊤ : Submodule F E) := (finrank_top F E).symm
      _ ≤ Module.finrank F (Submodule.span F {1, (⟨z, hz_mem⟩ : E)}) :=
          Submodule.finrank_mono hspan
      _ ≤ 2 := by
          classical
          have h := finrank_span_le_card (R := F) ({1, (⟨z, hz_mem⟩ : E)} : Set E)
          have hcard : ({1, (⟨z, hz_mem⟩ : E)} : Finset E).card ≤ 2 :=
            Finset.card_le_two
          simpa using h.trans (by simpa using hcard)
  have hdvd : Module.finrank F E ∣ Module.finrank F K := by
    refine ⟨Module.finrank E K, ?_⟩
    exact (Module.finrank_mul_finrank F E K).symm
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  have hne2 : Module.finrank F E ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd) hodd
  have h1 : Module.finrank F E = 1 := by omega
  have hbot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
  have hz_bot : z ∈ (⊥ : IntermediateField F K) := hbot ▸ hz_mem
  obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp hz_bot
  refine ⟨w, ?_⟩
  apply (algebraMap F K).injective
  rw [map_mul, hw, hz]

private lemma not_isPythagorean_adjoin_sqrt_sum_sq {F K : Type*} [Field F] [Field K]
    [Algebra F K] (hchar : (2 : F) ≠ 0)
    {u v : F} (hnsq : ¬ IsSquare (u ^ 2 + v ^ 2))
    {α : K} (hα : α ^ 2 = algebraMap F K (u ^ 2 + v ^ 2)) :
    ¬ IsPythagorean (IntermediateField.adjoin F {α}) := by
  intro hpyth
  let a : F := u ^ 2 + v ^ 2
  let E := IntermediateField.adjoin F {α}
  have hα_mem : α ∈ E := IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)
  let α' : E := ⟨α, hα_mem⟩
  have hα'2 : α' ^ 2 = algebraMap F E a := by
    ext; exact hα
  have hv0 : v ≠ 0 := by
    intro hv
    apply hnsq
    refine ⟨u, ?_⟩
    rw [hv]; simp [sq]
  have hlin : ∀ c₀ c₁ : F, algebraMap F E c₀ + algebraMap F E c₁ * α' = 0 → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ hc
    by_cases hc1 : c₁ = 0
    · subst hc1
      simp only [map_zero, zero_mul, add_zero] at hc
      exact ⟨(algebraMap F E).injective (by simpa using hc), rfl⟩
    · exfalso
      apply hnsq
      have hα_eq : α' = algebraMap F E (-c₀ / c₁) := by
        have h1 : algebraMap F E c₁ * α' = algebraMap F E (-c₀) := by
          rw [map_neg]
          exact eq_neg_of_add_eq_zero_right hc
        have hc1' : algebraMap F E c₁ ≠ 0 := by
          simpa using (algebraMap F E).injective.ne hc1
        apply mul_left_cancel₀ hc1'
        rw [h1, ← map_mul, mul_div_cancel₀ _ hc1]
      refine ⟨-c₀ / c₁, ?_⟩
      apply (algebraMap F E).injective
      rw [map_mul, ← hα_eq, ← sq, hα'2]
  have hrep : ∀ r : E, ∃ r₀ r₁ : F, r = algebraMap F E r₀ + algebraMap F E r₁ * α' := by
    let S : Subalgebra F K :=
      { carrier := {r : K | ∃ r₀ r₁ : F, r = algebraMap F K r₀ + algebraMap F K r₁ * α}
        mul_mem' := by
          rintro _ _ ⟨a₀, a₁, rfl⟩ ⟨b₀, b₁, rfl⟩
          refine ⟨a₀ * b₀ + a₁ * b₁ * a, a₀ * b₁ + a₁ * b₀, ?_⟩
          calc (algebraMap F K a₀ + algebraMap F K a₁ * α) *
                (algebraMap F K b₀ + algebraMap F K b₁ * α)
              = algebraMap F K (a₀ * b₀) + algebraMap F K (a₀ * b₁ + a₁ * b₀) * α +
                algebraMap F K (a₁ * b₁) * α ^ 2 := by
                  simp only [map_add, map_mul, sq]; ring
            _ = algebraMap F K (a₀ * b₀ + a₁ * b₁ * a) +
                algebraMap F K (a₀ * b₁ + a₁ * b₀) * α := by
                  rw [hα]; dsimp [a]; simp only [map_add, map_mul, map_pow]; ring
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₀, a₁, rfl⟩ ⟨b₀, b₁, rfl⟩
          exact ⟨a₀ + b₀, a₁ + b₁, by simp only [map_add]; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        algebraMap_mem' := fun c => ⟨c, 0, by simp⟩ }
    have hinv : ∀ x ∈ S, x⁻¹ ∈ S := by
      rintro x ⟨a₀, a₁, rfl⟩
      by_cases hx : algebraMap F K a₀ + algebraMap F K a₁ * α = 0
      · rw [hx, inv_zero]; exact ⟨0, 0, by simp⟩
      · have hden : a₀ ^ 2 - a * a₁ ^ 2 ≠ 0 := by
          intro h0
          by_cases ha1 : a₁ = 0
          · subst ha1
            simp only [sq, mul_zero, sub_zero] at h0
            have ha0 : a₀ = 0 := mul_self_eq_zero.mp h0
            apply hx; simp [ha0]
          · apply hnsq
            refine ⟨a₀ / a₁, ?_⟩
            have ha02 : a₀ ^ 2 = a * a₁ ^ 2 := sub_eq_zero.mp h0
            field_simp [ha1]
            linear_combination -ha02
        refine ⟨a₀ / (a₀ ^ 2 - a * a₁ ^ 2), -a₁ / (a₀ ^ 2 - a * a₁ ^ 2), ?_⟩
        apply inv_eq_of_mul_eq_one_right
        have hmul : (algebraMap F K a₀ + algebraMap F K a₁ * α) *
            (algebraMap F K (a₀ / (a₀ ^ 2 - a * a₁ ^ 2)) +
              algebraMap F K (-a₁ / (a₀ ^ 2 - a * a₁ ^ 2)) * α) =
            algebraMap F K ((a₀ ^ 2 - a * a₁ ^ 2) / (a₀ ^ 2 - a * a₁ ^ 2)) := by
          calc (algebraMap F K a₀ + algebraMap F K a₁ * α) *
                (algebraMap F K (a₀ / (a₀ ^ 2 - a * a₁ ^ 2)) +
                  algebraMap F K (-a₁ / (a₀ ^ 2 - a * a₁ ^ 2)) * α)
              = algebraMap F K (a₀ * (a₀ / (a₀ ^ 2 - a * a₁ ^ 2))) +
                algebraMap F K (a₁ * (-a₁ / (a₀ ^ 2 - a * a₁ ^ 2))) * α ^ 2 +
                algebraMap F K (a₀ * (-a₁ / (a₀ ^ 2 - a * a₁ ^ 2)) +
                  a₁ * (a₀ / (a₀ ^ 2 - a * a₁ ^ 2))) * α := by
                  simp only [map_add, map_mul, sq]; ring
            _ = algebraMap F K ((a₀ ^ 2 - a * a₁ ^ 2) / (a₀ ^ 2 - a * a₁ ^ 2)) := by
                  rw [hα]
                  have hcancel : a₀ * (-a₁ / (a₀ ^ 2 - a * a₁ ^ 2)) +
                      a₁ * (a₀ / (a₀ ^ 2 - a * a₁ ^ 2)) = 0 := by ring
                  rw [hcancel, map_zero, zero_mul, add_zero, ← map_mul, ← map_add]
                  congr 1; dsimp [a]; ring
        rw [hmul, div_self hden, map_one]
    let E₂ : IntermediateField F K := IntermediateField.mk S hinv
    have hE_le : E ≤ E₂ := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨0, 1, by simp⟩
    intro r
    obtain ⟨r₀, r₁, hr⟩ := hE_le r.2
    exact ⟨r₀, r₁, Subtype.ext (by simpa [α'] using hr)⟩
  let p : E := 1
  let q : E := algebraMap F E (u / v) + algebraMap F E (1 / v) * α'
  obtain ⟨r, hr⟩ := hpyth p q
  obtain ⟨r₀, r₁, rfl⟩ := hrep r
  have hpq : p ^ 2 + q ^ 2 =
      algebraMap F E (2 * a / v ^ 2) + algebraMap F E (2 * u / v ^ 2) * α' := by
    have ha_eq : 1 + (u / v) ^ 2 + a / v ^ 2 = 2 * a / v ^ 2 := by
      dsimp [a]; field_simp [hv0]; ring
    calc p ^ 2 + q ^ 2
        = 1 + (algebraMap F E ((u / v) ^ 2) + algebraMap F E (1 / v) ^ 2 * α' ^ 2 +
            algebraMap F E (2 * (u / v) * (1 / v)) * α') := by
            simp only [p, q, one_pow, add_sq, map_mul, map_pow, map_ofNat]
            ring
      _ = algebraMap F E (1 + (u / v) ^ 2 + a / v ^ 2) +
            algebraMap F E (2 * u / v ^ 2) * α' := by
            rw [hα'2]
            simp only [map_add, map_mul, map_div₀, map_pow, map_one, map_ofNat]
            ring
      _ = algebraMap F E (2 * a / v ^ 2) + algebraMap F E (2 * u / v ^ 2) * α' := by
            rw [ha_eq]
  have hr2 : (algebraMap F E r₀ + algebraMap F E r₁ * α') *
      (algebraMap F E r₀ + algebraMap F E r₁ * α') =
      algebraMap F E (r₀ ^ 2 + a * r₁ ^ 2) + algebraMap F E (2 * r₀ * r₁) * α' := by
    calc (algebraMap F E r₀ + algebraMap F E r₁ * α') *
          (algebraMap F E r₀ + algebraMap F E r₁ * α')
        = algebraMap F E (r₀ ^ 2) + algebraMap F E (r₁ ^ 2) * α' ^ 2 +
          algebraMap F E (2 * r₀ * r₁) * α' := by
          simp only [map_mul, map_ofNat, sq]; ring
      _ = algebraMap F E (r₀ ^ 2 + a * r₁ ^ 2) + algebraMap F E (2 * r₀ * r₁) * α' := by
          rw [hα'2]; simp only [map_add, map_mul]; ring
  rw [hpq, hr2] at hr
  have hdiff : algebraMap F E (2 * a / v ^ 2 - (r₀ ^ 2 + a * r₁ ^ 2)) +
      algebraMap F E (2 * u / v ^ 2 - 2 * r₀ * r₁) * α' = 0 := by
    simp only [map_sub]
    linear_combination hr
  obtain ⟨hc₀, hc₁⟩ := hlin _ _ hdiff
  have hsum_eq : r₀ ^ 2 + a * r₁ ^ 2 = 2 * a / v ^ 2 := (sub_eq_zero.mp hc₀).symm
  have hprod_eq : r₀ * r₁ = u / v ^ 2 := by
    have h2 : 2 * (r₀ * r₁) = 2 * (u / v ^ 2) := by
      have := (sub_eq_zero.mp hc₁).symm
      linear_combination this
    exact mul_left_cancel₀ hchar h2
  have hnorm_sq : (r₀ ^ 2 - a * r₁ ^ 2) ^ 2 = a * (2 / v) ^ 2 := by
    calc (r₀ ^ 2 - a * r₁ ^ 2) ^ 2
        = (r₀ ^ 2 + a * r₁ ^ 2) ^ 2 - 4 * a * (r₀ * r₁) ^ 2 := by ring
      _ = (2 * a / v ^ 2) ^ 2 - 4 * a * (u / v ^ 2) ^ 2 := by rw [hsum_eq, hprod_eq]
      _ = 4 * a * (a - u ^ 2) / v ^ 4 := by ring
      _ = 4 * a * v ^ 2 / v ^ 4 := by dsimp [a]; ring
      _ = a * (2 / v) ^ 2 := by field_simp [hv0]; ring
  apply hnsq
  refine ⟨(r₀ ^ 2 - a * r₁ ^ 2) * v / 2, ?_⟩
  have hsq : ((r₀ ^ 2 - a * r₁ ^ 2) * v / 2) ^ 2 = a := by
    rw [div_pow, mul_pow, hnorm_sq]
    field_simp [hchar, hv0]
  rw [← sq]
  exact hsq.symm

universe u in
private lemma diller_dress_same_univ (n : ℕ) :
    ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K],
      (2 : F) ≠ 0 → Module.finrank F K = n → IsPythagorean K → IsPythagorean F := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F K _ _ _ _ hchar hfin hK
    by_cases hodd : Odd n
    · intro u v
      exact isSquare_of_isSquare_odd_finrank (hfin ▸ hodd)
        (by simpa only [map_add, map_pow] using hK (algebraMap F K u) (algebraMap F K v))
    · by_contra hnot
      simp only [IsPythagorean, not_forall] at hnot
      obtain ⟨u, v, hnsq⟩ := hnot
      obtain ⟨α, hα⟩ := hK (algebraMap F K u) (algebraMap F K v)
      have hα2 : α ^ 2 = algebraMap F K (u ^ 2 + v ^ 2) := by
        rw [sq, ← hα, map_add, map_pow, map_pow]
      let E := IntermediateField.adjoin F {α}
      have hα_mem : α ∈ E := IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)
      have hE_not : ¬ IsPythagorean E :=
        not_isPythagorean_adjoin_sqrt_sum_sq hchar hnsq hα2
      have hfin_ge : 2 ≤ Module.finrank F E := by
        by_contra hlt
        have hpos : 0 < Module.finrank F E := Module.finrank_pos
        have h1 : Module.finrank F E = 1 := by omega
        have hbot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
        obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp (hbot ▸ hα_mem)
        apply hnsq
        refine ⟨w, ?_⟩
        apply (algebraMap F K).injective
        rw [map_mul, hw, ← sq, hα2]
      have hmul : Module.finrank F E * Module.finrank E K = n := by
        rw [Module.finrank_mul_finrank F E K, hfin]
      have hfin_EK_lt : Module.finrank E K < n := by
        have hpos_EK : 0 < Module.finrank E K := Module.finrank_pos
        nlinarith
      have hcharE : (2 : E) ≠ 0 := by
        intro h0
        apply hchar
        exact (algebraMap F E).injective (by simpa [map_ofNat] using h0)
      exact hE_not (ih (Module.finrank E K) hfin_EK_lt hcharE rfl hK)

private lemma diller_dress_aux {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (hchar : (2 : F) ≠ 0) (hK : IsPythagorean K) :
    IsPythagorean F := by
  by_cases hodd : Odd (Module.finrank F K)
  · intro u v
    exact isSquare_of_isSquare_odd_finrank hodd
      (by simpa only [map_add, map_pow] using hK (algebraMap F K u) (algebraMap F K v))
  · by_contra hnot
    simp only [IsPythagorean, not_forall] at hnot
    obtain ⟨u, v, hnsq⟩ := hnot
    obtain ⟨α, hα⟩ := hK (algebraMap F K u) (algebraMap F K v)
    have hα2 : α ^ 2 = algebraMap F K (u ^ 2 + v ^ 2) := by
      rw [sq, ← hα, map_add, map_pow, map_pow]
    let E := IntermediateField.adjoin F {α}
    have hE_not : ¬ IsPythagorean E :=
      not_isPythagorean_adjoin_sqrt_sum_sq hchar hnsq hα2
    have hcharE : (2 : E) ≠ 0 := by
      intro h0
      apply hchar
      exact (algebraMap F E).injective (by simpa [map_ofNat] using h0)
    exact hE_not (diller_dress_same_univ (Module.finrank E K) hcharE rfl hK)

end Helpers

/-- **Diller-Dress Theorem**: If `K / F` is a finite extension of fields of characteristic
different from `2` and `K` is Pythagorean, then `F` is Pythagorean. -/
theorem isPythagorean_of_finite_extension {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (hchar : ringChar F ≠ 2) (hK : IsPythagorean K) :
    IsPythagorean F := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    apply hchar
    have h : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h0)
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hp
    · exact ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp h).symm
    · rw [hp] at h; exact absurd (Nat.eq_zero_of_zero_dvd h) (by decide)
  exact diller_dress_aux h2 hK

/-- Explicit sum-of-two-squares formulation of the Diller-Dress theorem. -/
theorem exists_sq_add_sq_eq_sq {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (hchar : ringChar F ≠ 2)
    (hK : ∀ x y : K, ∃ z : K, x ^ 2 + y ^ 2 = z ^ 2)
    (a b : F) : ∃ c : F, a ^ 2 + b ^ 2 = c ^ 2 := by
  have hK' : IsPythagorean K := fun x y => by
    obtain ⟨z, hz⟩ := hK x y
    exact ⟨z, by rw [← sq, hz]⟩
  obtain ⟨c, hc⟩ := isPythagorean_of_finite_extension hchar hK' a b
  exact ⟨c, by rw [hc, sq]⟩

end DillerDress

end
