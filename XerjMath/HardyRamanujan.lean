/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree

/-!
# Hardy-Ramanujan Theorem (Turán's Second-Moment Method)

This file formalizes Turán's proof of the Hardy-Ramanujan normal-order theorem for `ω(m)`,
the number of distinct prime factors of `m`:

* `HardyRamanujan.primesUpTo`: the finite set of primes `p ≤ n`.
* `HardyRamanujan.primeHarmonicSum`: `P(n) = ∑ p ∈ primesUpTo n, (1 : ℝ) / p`.
* `HardyRamanujan.sum_omega_eq`, `HardyRamanujan.sum_omega_bounds`:
  exact formula `∑_{m=1}^n ω(m) = ∑_{p ≤ n} ⌊n / p⌋` and bounds
  `n * P(n) - n ≤ ∑_{m=1}^n ω(m) ≤ n * P(n)`.
* `HardyRamanujan.sum_omega_sq_le`: `∑_{m=1}^n ω(m)^2 ≤ n * P(n)^2 + n * P(n)`.
* `HardyRamanujan.turan_second_moment`: Turán's inequality
  `∑_{m=1}^n (ω(m) - P(n))^2 ≤ 3 * n * P(n)`.
* `HardyRamanujan.primeHarmonicSum_tendsto_atTop`: `P(n) → ∞` as `n → ∞`
  (via squarefree-square decomposition `∑_{m=1}^n 1/m ≤ 2 * exp(P(n))`).
* `HardyRamanujan.hardy_ramanujan_normal_order`: Chebyshev normal-order density theorem,
  showing the density of `m ≤ n` with `|ω(m) - P(n)| ≥ ε * P(n)` tends to `0` as `n → ∞`.
-/

@[expose] public section

namespace HardyRamanujan

open Filter Topology Finset

/-- The finite set of primes `p ≤ n`. -/
def primesUpTo (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter Nat.Prime

/-- The prime harmonic sum `P(n) = ∑ p ≤ n, 1 / p`. -/
noncomputable def primeHarmonicSum (n : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo n, (1 : ℝ) / (p : ℝ)

lemma primeHarmonicSum_nonneg (n : ℕ) : 0 ≤ primeHarmonicSum n :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma mem_primesUpTo {p n : ℕ} : p ∈ primesUpTo n ↔ 1 ≤ p ∧ p ≤ n ∧ p.Prime := by
  simp [primesUpTo, Finset.mem_Icc, and_assoc]

/-- Number of multiples of `p` in `Finset.Icc 1 n` equals `n / p`. -/
lemma card_filter_dvd_Icc {p n : ℕ} (hp : 0 < p) :
    ((Finset.Icc 1 n).filter (fun m => p ∣ m)).card = n / p := by
  have h_bij : ((Finset.Icc 1 n).filter (fun m => p ∣ m)).card = (Finset.Icc 1 (n / p)).card := by
    refine Finset.card_bij (fun m _ => m / p) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_Icc]
      refine ⟨Nat.div_pos ?_ hp, Nat.div_le_div_right hm.1.2⟩
      exact Nat.le_of_dvd hm.1.1 hm.2
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_filter] at hm₁ hm₂
      have h1 : p * (m₁ / p) = m₁ := Nat.mul_div_cancel' hm₁.2
      have h2 : p * (m₂ / p) = m₂ := Nat.mul_div_cancel' hm₂.2
      rw [← h1, ← h2, h]
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨p * k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, dvd_mul_right p k⟩, ?_⟩
      · exact Nat.mul_pos hp hk.1
      · calc p * k ≤ p * (n / p) := Nat.mul_le_mul_left p hk.2
          _ ≤ n := Nat.mul_div_le n p
      · exact Nat.mul_div_cancel_left k hp
  rw [h_bij, Nat.card_Icc]
  simp

/-- First moment exact identity: `∑_{m=1}^n ω(m) = ∑_{p ≤ n} ⌊n / p⌋`. -/
theorem sum_omega_eq (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (m.primeFactors.card : ℝ) =
      ∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) := by
  have h_omega : ∀ m ∈ Finset.Icc 1 n,
      (m.primeFactors.card : ℝ) = ∑ p ∈ primesUpTo n, if p ∣ m then (1 : ℝ) else 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hsub : m.primeFactors ⊆ primesUpTo n := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      exact mem_primesUpTo.2 ⟨hp.1.one_lt.le, (Nat.le_of_dvd hm.1 hp.2.1).trans hm.2, hp.1⟩
    rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum]
    push_cast
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, mem_primesUpTo, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpm, _⟩
      exact ⟨⟨hp.one_lt.le, (Nat.le_of_dvd hm.1 hpm).trans hm.2, hp⟩, hpm⟩
    · rintro ⟨⟨_, _, hp⟩, hpm⟩
      exact ⟨hp, hpm, by omega⟩
  calc ∑ m ∈ Finset.Icc 1 n, (m.primeFactors.card : ℝ)
      = ∑ m ∈ Finset.Icc 1 n, ∑ p ∈ primesUpTo n, if p ∣ m then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl h_omega
    _ = ∑ p ∈ primesUpTo n, ∑ m ∈ Finset.Icc 1 n, if p ∣ m then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [card_filter_dvd_Icc (mem_primesUpTo.1 hp).2.2.pos]

/-- First moment bounds: `n * P(n) - n ≤ ∑_{m=1}^n ω(m) ≤ n * P(n)`. -/
theorem sum_omega_bounds (n : ℕ) :
    (n : ℝ) * primeHarmonicSum n - n ≤ ∑ m ∈ Finset.Icc 1 n, (m.primeFactors.card : ℝ) ∧
      ∑ m ∈ Finset.Icc 1 n, (m.primeFactors.card : ℝ) ≤ (n : ℝ) * primeHarmonicSum n := by
  rw [sum_omega_eq, primeHarmonicSum, Finset.mul_sum]
  constructor
  · have h_card : ((primesUpTo n).card : ℝ) ≤ n := by
      have hsub : primesUpTo n ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    have h_diff : ∑ p ∈ primesUpTo n, ((n : ℝ) * (1 / (p : ℝ)) - 1) ≤
        ∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (mem_primesUpTo.1 hp).2.2.pos
      have hdiv : (n : ℝ) / p - 1 < ((n / p : ℕ) : ℝ) := by
        have h1 : (n : ℕ) < p * (n / p + 1) := Nat.lt_mul_div_succ n (mem_primesUpTo.1 hp).2.2.pos
        have h2 : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos]
        linarith
      linarith [show (n : ℝ) * (1 / (p : ℝ)) = (n : ℝ) / p by ring]
    calc ∑ p ∈ primesUpTo n, (n : ℝ) * (1 / (p : ℝ)) - n
        ≤ ∑ p ∈ primesUpTo n, (n : ℝ) * (1 / (p : ℝ)) - (primesUpTo n).card := by linarith
      _ = ∑ p ∈ primesUpTo n, ((n : ℝ) * (1 / (p : ℝ)) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) := h_diff
  · refine Finset.sum_le_sum fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (mem_primesUpTo.1 hp).2.2.pos
    have h1 : ((n / p : ℕ) : ℝ) * p ≤ n := by
      exact_mod_cast Nat.div_mul_le_self n p
    rw [mul_one_div, le_div_iff₀ hp_pos]
    exact h1

/-- Second moment upper bound: `∑_{m=1}^n ω(m)^2 ≤ n * P(n)^2 + n * P(n)`. -/
theorem sum_omega_sq_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (m.primeFactors.card : ℝ) ^ 2 ≤
      (n : ℝ) * (primeHarmonicSum n) ^ 2 + (n : ℝ) * primeHarmonicSum n := by
  have h_sq : ∀ m ∈ Finset.Icc 1 n,
      (m.primeFactors.card : ℝ) ^ 2 =
        ∑ p ∈ primesUpTo n, ∑ q ∈ primesUpTo n,
          if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have h_om : (m.primeFactors.card : ℝ) = ∑ p ∈ primesUpTo n, if p ∣ m then (1 : ℝ) else 0 := by
      have hsub : m.primeFactors ⊆ primesUpTo n := fun p hp => by
        rw [Nat.mem_primeFactors] at hp
        exact mem_primesUpTo.2 ⟨hp.1.one_lt.le, (Nat.le_of_dvd hm.1 hp.2.1).trans hm.2, hp.1⟩
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum]
      push_cast
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, mem_primesUpTo, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpm, _⟩
        exact ⟨⟨hp.one_lt.le, (Nat.le_of_dvd hm.1 hpm).trans hm.2, hp⟩, hpm⟩
      · rintro ⟨⟨_, _, hp⟩, hpm⟩
        exact ⟨hp, hpm, by omega⟩
    rw [h_om, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp_all
  calc ∑ m ∈ Finset.Icc 1 n, (m.primeFactors.card : ℝ) ^ 2
      = ∑ m ∈ Finset.Icc 1 n, ∑ p ∈ primesUpTo n, ∑ q ∈ primesUpTo n,
          if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0 := Finset.sum_congr rfl h_sq
    _ = ∑ p ∈ primesUpTo n, ∑ q ∈ primesUpTo n,
          ∑ m ∈ Finset.Icc 1 n, if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ ≤ ∑ p ∈ primesUpTo n, ∑ q ∈ primesUpTo n,
          ((n : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) +
            if p = q then (n : ℝ) * (1 / (p : ℝ)) else 0) := by
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
        have hp_pr := (mem_primesUpTo.1 hp).2.2
        have hq_pr := (mem_primesUpTo.1 hq).2.2
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte]
          have h_eq : ∑ m ∈ Finset.Icc 1 n, (if p ∣ m ∧ p ∣ m then (1 : ℝ) else 0) =
              ((n / p : ℕ) : ℝ) := by
            simp only [and_self]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_filter_dvd_Icc hp_pr.pos]
          rw [h_eq]
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp_pr.pos
          have h1 : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) * (1 / (p : ℝ)) := by
            rw [mul_one_div, le_div_iff₀ hp_pos]
            exact_mod_cast Nat.div_mul_le_self n p
          linarith [show 0 ≤ (n : ℝ) * (1 / (p : ℝ)) * (1 / (p : ℝ)) by positivity]
        · simp only [hpq, ↓reduceIte, add_zero]
          have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).2 hpq
          have h_eq : ∑ m ∈ Finset.Icc 1 n, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) =
              ((n / (p * q) : ℕ) : ℝ) := by
            have h_filt : (Finset.Icc 1 n).filter (fun m => p ∣ m ∧ q ∣ m) =
                (Finset.Icc 1 n).filter (fun m => p * q ∣ m) := by
              ext m
              simp only [Finset.mem_filter]
              exact ⟨fun ⟨hm, h1, h2⟩ => ⟨hm, hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩,
                fun ⟨hm, h⟩ => ⟨hm, dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
            rw [← Finset.sum_filter, h_filt, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_filter_dvd_Icc (Nat.mul_pos hp_pr.pos hq_pr.pos)]
          rw [h_eq]
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp_pr.pos
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pr.pos
          have h1 : ((n / (p * q) : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) * (q : ℝ)) := by
            rw [le_div_iff₀ (mul_pos hp_pos hq_pos)]
            exact_mod_cast Nat.div_mul_le_self n (p * q)
          refine h1.trans_eq ?_
          ring
    _ = (n : ℝ) * (primeHarmonicSum n) ^ 2 + (n : ℝ) * primeHarmonicSum n := by
        simp only [Finset.sum_add_distrib]
        have h_left : ∑ p ∈ primesUpTo n, ∑ q ∈ primesUpTo n,
              (n : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) =
            (n : ℝ) * (primeHarmonicSum n) ^ 2 := by
          simp only [primeHarmonicSum, sq, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          ring
        have h_right : ∑ p ∈ primesUpTo n, ∑ q ∈ primesUpTo n,
              (if p = q then (n : ℝ) * (1 / (p : ℝ)) else 0) =
            (n : ℝ) * primeHarmonicSum n := by
          simp only [Finset.sum_ite_eq]
          have h_simp : ∑ p ∈ primesUpTo n, (if p ∈ primesUpTo n then (n : ℝ) * (1 / (p : ℝ)) else 0) =
              ∑ p ∈ primesUpTo n, (n : ℝ) * (1 / (p : ℝ)) :=
            Finset.sum_congr rfl fun p hp => by simp only [hp, ↓reduceIte]
          rw [h_simp, ← Finset.mul_sum, primeHarmonicSum]
        rw [h_left, h_right]

/-- **Turán's second-moment inequality**:
`∑_{m=1}^n (ω(m) - P(n))^2 ≤ 3 * n * P(n)` for all `n : ℕ`. -/
theorem turan_second_moment (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, ((m.primeFactors.card : ℝ) - primeHarmonicSum n) ^ 2 ≤
      3 * (n : ℝ) * primeHarmonicSum n := by
  let P := primeHarmonicSum n
  have h_exp : ∑ m ∈ Finset.Icc 1 n, ((m.primeFactors.card : ℝ) - P) ^ 2 =
      ∑ m ∈ Finset.Icc 1 n, (m.primeFactors.card : ℝ) ^ 2 -
        2 * P * ∑ m ∈ Finset.Icc 1 n, (m.primeFactors.card : ℝ) +
        (n : ℝ) * P ^ 2 := by
    have h_card : ((Finset.Icc 1 n).card : ℝ) = n := by simp [Nat.card_Icc]
    calc ∑ m ∈ Finset.Icc 1 n, ((m.primeFactors.card : ℝ) - P) ^ 2
        = ∑ m ∈ Finset.Icc 1 n,
            ((m.primeFactors.card : ℝ) ^ 2 - 2 * P * (m.primeFactors.card : ℝ) + P ^ 2) := by
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ m ∈ Finset.Icc 1 n, (m.primeFactors.card : ℝ) ^ 2 -
            2 * P * ∑ m ∈ Finset.Icc 1 n, (m.primeFactors.card : ℝ) +
            (Finset.Icc 1 n).card * P ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]
      _ = _ := by rw [h_card]
  rw [h_exp]
  have h1 := (sum_omega_bounds n).1
  have h2 := sum_omega_sq_le n
  have hP : 0 ≤ P := primeHarmonicSum_nonneg n
  nlinarith

/-- Chebyshev bound on the number of integers `m ∈ [1, n]` with `|ω(m) - P(n)| ≥ δ`. -/
theorem chebyshev_omega_card_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (((Finset.Icc 1 n).filter fun m =>
        δ ≤ |(m.primeFactors.card : ℝ) - primeHarmonicSum n|).card : ℝ) * δ ^ 2 ≤
      3 * (n : ℝ) * primeHarmonicSum n := by
  let E := (Finset.Icc 1 n).filter fun m =>
    δ ≤ |(m.primeFactors.card : ℝ) - primeHarmonicSum n|
  calc (E.card : ℝ) * δ ^ 2
      = ∑ _ ∈ E, δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ E, ((m.primeFactors.card : ℝ) - primeHarmonicSum n) ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' : δ ≤ |(m.primeFactors.card : ℝ) - primeHarmonicSum n| :=
          (Finset.mem_filter.1 hm).2
        rw [← sq_abs ((m.primeFactors.card : ℝ) - primeHarmonicSum n)]
        exact pow_le_pow_left₀ hδ.le hm' 2
    _ ≤ ∑ m ∈ Finset.Icc 1 n, ((m.primeFactors.card : ℝ) - primeHarmonicSum n) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ 3 * (n : ℝ) * primeHarmonicSum n := turan_second_moment n

section Divergence

/-- Every `m ∈ [1, n]` factors as `s * k^2` with `s` squarefree and supported on `primesUpTo n`,
and `1 ≤ k ≤ n`. Using `1 + 1/p ≤ exp(1/p)` and `∑_{k=1}^n 1/k^2 ≤ 2`, we obtain
`∑_{m=1}^n 1/m ≤ 2 * exp(P(n))`, hence `P(n) → ∞`. -/
lemma harmonic_le_two_exp_primeHarmonicSum (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ≤ 2 * Real.exp (primeHarmonicSum n) := by
  -- Every positive `m` has `m = s * k^2` with `s = ∏_{p ∈ m.primeFactors, odd exponent} p`
  have h_decomp : ∀ m ∈ Finset.Icc 1 n, ∃ s ∈ (primesUpTo n).powerset, ∃ k ∈ Finset.Icc 1 n,
      m = (∏ p ∈ s, p) * k ^ 2 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    let s := m.primeFactors.filter fun p => Odd (m.factorization p)
    let k := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
    have hs_sub : s ⊆ primesUpTo n := by
      intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      exact mem_primesUpTo.2 ⟨hp.1.1.one_lt.le, (Nat.le_of_dvd hm.1 hp.1.2.1).trans hm.2, hp.1.1⟩
    have hm_eq : m = (∏ p ∈ s, p) * k ^ 2 := by
      have hprod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        (Nat.prod_factorization_pow_eq_self hm0).symm.trans
          (Nat.prod_factorization_eq_prod_primeFactors _)
      rw [hprod]
      have hk2 : k ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * (m.factorization p / 2)) := by
        dsimp only [k]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← pow_mul, mul_comm]
      rw [hk2]
      have hs_prod : ∏ p ∈ s, p = ∏ p ∈ m.primeFactors,
          (if Odd (m.factorization p) then p else 1) := by
        dsimp only [s]
        rw [Finset.prod_filter]
      rw [hs_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hodd : Odd (m.factorization p)
      · simp only [hodd, ↓reduceIte, ← pow_succ']
        congr 1
        obtain ⟨t, ht⟩ := hodd
        omega
      · simp only [hodd, ↓reduceIte, one_mul]
        congr 1
        rw [Nat.not_odd_iff_even] at hodd
        obtain ⟨t, ht⟩ := hodd
        omega
    have hk_mem : k ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      refine ⟨Finset.one_le_prod fun p hp => Nat.one_le_pow _ _ (Nat.Prime.pos (Nat.prime_of_mem_primeFactors hp)), ?_⟩
      have hk_le_sq : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
      have hk2_le_m : k ^ 2 ≤ m := by
        rw [hm_eq]
        exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun p hp => (mem_primesUpTo.1 (hs_sub hp)).2.2.pos)
      exact hk_le_sq.trans (hk2_le_m.trans hm.2)
    exact ⟨s, Finset.mem_powerset.2 hs_sub, k, hk_mem, hm_eq⟩
  have h_sum_le : ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ≤
      (∏ p ∈ primesUpTo n, (1 + (1 : ℝ) / (p : ℝ))) *
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 := by
    have h1 : ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ≤
        ∑ s ∈ (primesUpTo n).powerset, ∑ k ∈ Finset.Icc 1 n,
          (1 : ℝ) / (((∏ p ∈ s, p) * k ^ 2 : ℕ) : ℝ) := by
      -- Map each `m` to `(s, k)` via `Finset.sum_le_sum_of_ne_zero` or `Finset.sum_image`
      let f : Finset ℕ × ℕ → ℕ := fun sk => (∏ p ∈ sk.1, p) * sk.2 ^ 2
      have h_sub : Finset.Icc 1 n ⊆ ((primesUpTo n).powerset ×ˢ Finset.Icc 1 n).image f := by
        intro m hm
        obtain ⟨s, hs, k, hk, rfl⟩ := h_decomp m hm
        exact Finset.mem_image.2 ⟨(s, k), Finset.mem_product.2 ⟨hs, hk⟩, rfl⟩
      calc ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)
          ≤ ∑ m ∈ ((primesUpTo n).powerset ×ˢ Finset.Icc 1 n).image f, (1 : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg h_sub fun _ _ _ => by positivity
        _ ≤ ∑ sk ∈ (primesUpTo n).powerset ×ˢ Finset.Icc 1 n, (1 : ℝ) / (f sk : ℝ) :=
            Finset.sum_image_le_of_nonneg fun _ _ => by positivity
        _ = ∑ s ∈ (primesUpTo n).powerset, ∑ k ∈ Finset.Icc 1 n,
              (1 : ℝ) / (((∏ p ∈ s, p) * k ^ 2 : ℕ) : ℝ) := Finset.sum_product _ _ _
    refine h1.trans_eq ?_
    have h_split : ∑ s ∈ (primesUpTo n).powerset, ∑ k ∈ Finset.Icc 1 n,
          (1 : ℝ) / (((∏ p ∈ s, p) * k ^ 2 : ℕ) : ℝ) =
        (∑ s ∈ (primesUpTo n).powerset, ∏ p ∈ s, (1 : ℝ) / (p : ℝ)) *
          ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [Finset.prod_div_distrib, Finset.prod_const_one, one_div, one_div]
      ring
    rw [h_split]
    congr 1
    rw [Finset.prod_one_add]
  have h_exp : ∏ p ∈ primesUpTo n, (1 + (1 : ℝ) / (p : ℝ)) ≤ Real.exp (primeHarmonicSum n) := by
    rw [primeHarmonicSum, Real.exp_sum]
    gcongr
    rw [add_comm (1 : ℝ)]
    exact Real.add_one_le_exp _
  have h_basel : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
    have h_strong : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have h_id : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hm_pos.ne', hm1_pos.ne']
            ring
          rw [h_id]
          refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hm_pos hm1_pos) ?_
          nlinarith
        linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (h_strong n hn).trans (by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith [one_div_pos.2 this])
  calc ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)
      ≤ (∏ p ∈ primesUpTo n, (1 + (1 : ℝ) / (p : ℝ))) *
          ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 := h_sum_le
    _ ≤ Real.exp (primeHarmonicSum n) * 2 :=
        mul_le_mul h_exp h_basel (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
    _ = 2 * Real.exp (primeHarmonicSum n) := mul_comm _ _

lemma log_succ_le_harmonic (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog : Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1) ≤
        1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, ← Real.log_div hn2.ne' hn1.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
      have h2 : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        field_simp [hn1.ne']
        ring
      linarith [h1, h2]
    push_cast at hlog ⊢
    linarith

/-- Lower bound `log (log (n + 1) / 2) ≤ P(n)` for `n ≥ 2`, and divergence `P(n) → ∞`. -/
theorem primeHarmonicSum_tendsto_atTop :
    Tendsto primeHarmonicSum atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 Real.tendsto_exp_atTop (2 * Real.exp B)
  -- Choose `n` large enough that `log (n + 1) ≥ 2 * exp B`
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (2 * Real.exp B))
  refine ⟨M, fun n hn => ?_⟩
  have h1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.exp (primeHarmonicSum n) :=
    (log_succ_le_harmonic n).trans (harmonic_le_two_exp_primeHarmonicSum n)
  have h2 : 2 * Real.exp B ≤ Real.log ((n : ℝ) + 1) := by
    have hMn : (M : ℝ) ≤ n := Nat.cast_le.2 hn
    have hpos : 0 < Real.exp (2 * Real.exp B) := Real.exp_pos _
    have hlt : Real.exp (2 * Real.exp B) < (n : ℝ) + 1 := by linarith
    exact (Real.le_log_iff_exp_le (by positivity)).2 hlt.le
  have hexp : Real.exp B ≤ Real.exp (primeHarmonicSum n) := by linarith
  exact Real.exp_le_exp.1 hexp

end Divergence

section NormalOrder

/-- **Hardy-Ramanujan theorem (Chebyshev normal-order density theorem)**:
for every `ε > 0`, the natural density of integers `m ∈ [1, n]` such that
`|ω(m) - P(n)| ≥ ε * P(n)` tends to `0` as `n → ∞`. -/
theorem hardy_ramanujan_normal_order {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (((Finset.Icc 1 n).filter fun m =>
        ε * primeHarmonicSum n ≤ |(m.primeFactors.card : ℝ) - primeHarmonicSum n|).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun n : ℕ => 3 / (ε ^ 2 * primeHarmonicSum n)) ?_ ?_ ?_
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [primeHarmonicSum_tendsto_atTop.eventually_gt_atTop 0,
      eventually_ge_atTop 1] with n hP hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hδ : 0 < ε * primeHarmonicSum n := mul_pos hε hP
    have hcheb := chebyshev_omega_card_le n hδ
    have hden : 0 < (n : ℝ) * (ε * primeHarmonicSum n) ^ 2 := mul_pos hn_pos (sq_pos_of_pos hδ)
    rw [div_le_iff₀ hn_pos]
    have h1 : (((Finset.Icc 1 n).filter fun m =>
          ε * primeHarmonicSum n ≤ |(m.primeFactors.card : ℝ) - primeHarmonicSum n|).card : ℝ) ≤
        3 / (ε ^ 2 * primeHarmonicSum n) * n := by
      have h_eq : (3 / (ε ^ 2 * primeHarmonicSum n) * n) * (ε * primeHarmonicSum n) ^ 2 =
          3 * (n : ℝ) * primeHarmonicSum n := by
        field_simp [hε.ne', hP.ne']
      rw [← h_eq] at hcheb
      exact le_of_mul_le_mul_right hcheb (sq_pos_of_pos hδ)
    exact h1
  · have h_tend : Tendsto (fun n : ℕ => 3 / (ε ^ 2 * primeHarmonicSum n)) atTop (𝓝 0) := by
      have h_mul : Tendsto (fun n : ℕ => ε ^ 2 * primeHarmonicSum n) atTop atTop :=
        Tendsto.const_mul_atTop (sq_pos_of_pos hε) primeHarmonicSum_tendsto_atTop
      simpa [div_eq_mul_inv, mul_comm] using Tendsto.const_mul 3 (tendsto_inv_atTop_zero.comp h_mul)
    exact h_tend

end NormalOrder

end HardyRamanujan
