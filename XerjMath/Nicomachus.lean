module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Nicomachus's theorem (sum of cubes and odd-number decomposition)

This file formalizes **Nicomachus's theorem** (`Q2197859`): the sum of the first `n` cubes equals
the square of the `n`-th triangular number,
$$\sum_{k=0}^{n} k^3 = \left(\sum_{k=0}^{n} k\right)^2,$$
along with Nicomachus's odd-number decomposition of cubes (every cube `n^3` is the sum of `n`
consecutive odd numbers starting at `n * (n - 1) + 1`) and the partial sum identity for
consecutive odd numbers.

## Main results

* `Nicomachus.sum_range_nat`: `2 * ∑ k ∈ Finset.range (n + 1), k = n * (n + 1)`.
* `Nicomachus.sum_cubes_nat`: `(∑ k ∈ Finset.range (n + 1), k ^ 3) = (∑ k ∈ Finset.range (n + 1), k) ^ 2` in `ℕ`.
* `Nicomachus.sum_cubes_int`: the same identity in `ℤ`.
* `Nicomachus.sum_cubes_commSemiring` / `Nicomachus.sum_cubes_commRing`: the same identity in any
  `CommSemiring` / `CommRing`.
* `Nicomachus.sum_cubes_Icc`: `Icc 1 n` form `(∑ k ∈ Finset.Icc 1 n, k ^ 3) = (∑ k ∈ Finset.Icc 1 n, k) ^ 2`.
* `Nicomachus.sum_cubes_closed_form`: `4 * ∑ k ∈ Finset.range (n + 1), k ^ 3 = (n * (n + 1)) ^ 2`.
* `Nicomachus.sum_consecutive_odds`: `∑ k ∈ Finset.range m, (2 * k + 1) = m ^ 2` (in `ℕ` and any `CommSemiring`).
* `Nicomachus.cube_eq_sum_consecutive_odds`: `n ^ 3 = ∑ j ∈ Finset.range n, (n * (n - 1) + 2 * j + 1)`
  (and the triangular-offset form `2 * (n * (n - 1) / 2 + j) + 1` in `ℕ` and any `CommSemiring`).
-/

public section

namespace Nicomachus

/-- Triangular number identity in `ℕ`: `2 * ∑ k ∈ Finset.range (n + 1), k = n * (n + 1)`. -/
theorem two_mul_sum_range_nat (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- Closed form of the `n`-th triangular number in `ℕ`. -/
theorem sum_range_nat (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), k = n * (n + 1) / 2 := by
  have h := two_mul_sum_range_nat n
  omega

/-- Closed form of the sum of cubes in `ℕ`:
`4 * ∑ k ∈ Finset.range (n + 1), k ^ 3 = (n * (n + 1)) ^ 2`. -/
theorem sum_cubes_closed_form (n : ℕ) :
    4 * ∑ k ∈ Finset.range (n + 1), k ^ 3 = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- **Nicomachus's theorem in `ℕ`**:
`(∑ k ∈ Finset.range (n + 1), k ^ 3) = (∑ k ∈ Finset.range (n + 1), k) ^ 2`. -/
theorem sum_cubes_nat (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), k ^ 3) = (∑ k ∈ Finset.range (n + 1), k) ^ 2 := by
  have h1 := sum_cubes_closed_form n
  have h2 := two_mul_sum_range_nat n
  have h3 : 4 * (∑ k ∈ Finset.range (n + 1), k) ^ 2 = (n * (n + 1)) ^ 2 := by
    calc 4 * (∑ k ∈ Finset.range (n + 1), k) ^ 2
        = (2 * ∑ k ∈ Finset.range (n + 1), k) ^ 2 := by ring
      _ = (n * (n + 1)) ^ 2 := by rw [h2]
  omega

/-- **Nicomachus's theorem** (`Finset.range n` form) in `ℕ`. -/
theorem sum_cubes_range_nat (n : ℕ) :
    (∑ k ∈ Finset.range n, k ^ 3) = (∑ k ∈ Finset.range n, k) ^ 2 := by
  cases n with
  | zero => simp
  | succ n => exact sum_cubes_nat n

/-- **Nicomachus's theorem** in any `CommSemiring R`:
`(∑ k ∈ Finset.range (n + 1), (k : R) ^ 3) = (∑ k ∈ Finset.range (n + 1), (k : R)) ^ 2`. -/
theorem sum_cubes_commSemiring {R : Type*} [CommSemiring R] (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : R) ^ 3) =
    (∑ k ∈ Finset.range (n + 1), (k : R)) ^ 2 := by
  have h := congrArg (Nat.cast (R := R)) (sum_cubes_nat n)
  simpa only [Nat.cast_sum, Nat.cast_pow] using h

/-- **Nicomachus's theorem** in any `CommRing R`. -/
theorem sum_cubes_commRing {R : Type*} [CommRing R] (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : R) ^ 3) =
    (∑ k ∈ Finset.range (n + 1), (k : R)) ^ 2 :=
  sum_cubes_commSemiring n

/-- **Nicomachus's theorem in `ℤ`**:
`(∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 3) = (∑ k ∈ Finset.range (n + 1), (k : ℤ)) ^ 2`. -/
theorem sum_cubes_int (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 3) =
    (∑ k ∈ Finset.range (n + 1), (k : ℤ)) ^ 2 :=
  sum_cubes_commRing n

/-- **Nicomachus's theorem** (`Finset.Icc 1 n` form) in any `CommSemiring R`. -/
theorem sum_cubes_Icc {R : Type*} [CommSemiring R] (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : R) ^ 3) = (∑ k ∈ Finset.Icc 1 n, (k : R)) ^ 2 := by
  have hrange : ∀ f : ℕ → R, f 0 = 0 →
      ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range (n + 1), f k := by
    intro f hf0
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert hnotmem, hf0, zero_add]
  rw [hrange (fun k => (k : R) ^ 3) (by simp), hrange (fun k => (k : R)) (by simp)]
  exact sum_cubes_commSemiring n

/-- Partial sum of the first `m` consecutive odd natural numbers:
`∑ k ∈ Finset.range m, (2 * k + 1) = m ^ 2`. -/
theorem sum_consecutive_odds_nat (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 * k + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Partial sum of the first `m` consecutive odd numbers in any `CommSemiring R`. -/
theorem sum_consecutive_odds {R : Type*} [CommSemiring R] (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 * (k : R) + 1) = (m : R) ^ 2 := by
  have h := congrArg (Nat.cast (R := R)) (sum_consecutive_odds_nat m)
  simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_pow] using h

/-- Partial sum of consecutive odd numbers over an interval `[a, b)`:
`∑ k ∈ Finset.Ico a b, (2 * k + 1) = b ^ 2 - a ^ 2` when `a ≤ b`. -/
theorem sum_consecutive_odds_Ico_nat {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (2 * k + 1) = b ^ 2 - a ^ 2 := by
  have hadd :
      (∑ k ∈ Finset.range a, (2 * k + 1)) + (∑ k ∈ Finset.Ico a b, (2 * k + 1)) =
      ∑ k ∈ Finset.range b, (2 * k + 1) := by
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range] at hk1
      simp only [Finset.mem_Ico] at hk2
      omega
  rw [sum_consecutive_odds_nat, sum_consecutive_odds_nat] at hadd
  omega

/-- Partial sum of consecutive odd numbers over `[a, b)` in any `CommRing R`:
`∑ k ∈ Finset.Ico a b, (2 * (k : R) + 1) = (b : R) ^ 2 - (a : R) ^ 2` when `a ≤ b`. -/
theorem sum_consecutive_odds_Ico {R : Type*} [CommRing R] {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (2 * (k : R) + 1) = (b : R) ^ 2 - (a : R) ^ 2 := by
  have h := congrArg (Nat.cast (R := R)) (sum_consecutive_odds_Ico_nat hab)
  have hle : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  rw [Nat.cast_sub hle] at h
  simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_pow] using h

/-- **Nicomachus's odd-number decomposition of cubes** in `ℕ`:
every cube `n ^ 3` is the sum of `n` consecutive odd numbers starting at `n * (n - 1) + 1`. -/
theorem cube_eq_sum_consecutive_odds_nat (n : ℕ) :
    n ^ 3 = ∑ j ∈ Finset.range n, (n * (n - 1) + 2 * j + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hsplit :
        ∑ j ∈ Finset.range (m + 1), ((m + 1) * m + 2 * j + 1) =
        (∑ _j ∈ Finset.range (m + 1), (m + 1) * m) +
        (∑ j ∈ Finset.range (m + 1), (2 * j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      omega
    simp only [Nat.add_sub_cancel]
    rw [hsplit, Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range, sum_consecutive_odds_nat]
    ring

/-- **Nicomachus's odd-number decomposition of cubes (triangular-block form)** in `ℕ`:
the `n`-th cube `n ^ 3` equals the sum of the `n` consecutive odd numbers
`2 * (T_{n-1} + j) + 1` for `j = 0, ..., n - 1`, where `T_{n-1} = n * (n - 1) / 2`. -/
theorem cube_eq_sum_triangular_odds_nat (n : ℕ) :
    n ^ 3 = ∑ j ∈ Finset.range n, (2 * (n * (n - 1) / 2 + j) + 1) := by
  have heven : 2 ∣ n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      have := two_mul_sum_range_nat m
      refine ⟨∑ k ∈ Finset.range (m + 1), k, ?_⟩
      simp only [Nat.add_sub_cancel]
      linarith [mul_comm (m + 1) m]
  rw [cube_eq_sum_consecutive_odds_nat]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
  omega

/-- **Nicomachus's odd-number decomposition of cubes** in any `CommSemiring R`. -/
theorem cube_eq_sum_consecutive_odds {R : Type*} [CommSemiring R] (n : ℕ) :
    (n : R) ^ 3 = ∑ j ∈ Finset.range n, (2 * ((n * (n - 1) / 2 + j : ℕ) : R) + 1) := by
  have h := congrArg (Nat.cast (R := R)) (cube_eq_sum_triangular_odds_nat n)
  simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_pow] using h

/-- **Nicomachus's block-partition identity**: the `k`-th cube equals the sum of consecutive odd
numbers over the interval `[T_{k-1}, T_k)` of length `k`, directly linking Nicomachus's odd-number
decomposition to the sum-of-cubes theorem. -/
theorem cube_eq_sum_odds_Ico_triangular (k : ℕ) :
    k ^ 3 = ∑ i ∈ Finset.Ico (k * (k - 1) / 2) (k * (k + 1) / 2), (2 * i + 1) := by
  have hle : k * (k - 1) / 2 ≤ k * (k + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left k (by omega))
  rw [sum_consecutive_odds_Ico_nat hle]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel] at hle ⊢
    have h1 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
      have := two_mul_sum_range_nat m
      have hcomm : (m + 1) * m = m * (m + 1) := Nat.mul_comm _ _
      omega
    have h2 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := by
      have hsum := two_mul_sum_range_nat (m + 1)
      have hev : 2 ∣ (m + 1) * (m + 2) := ⟨∑ k ∈ Finset.range (m + 2), k, by linarith⟩
      exact Nat.mul_div_cancel' hev
    set a := (m + 1) * m / 2
    set b := (m + 1) * (m + 2) / 2
    have hdiff : 4 * (b ^ 2 - a ^ 2) = 4 * (m + 1) ^ 3 := by
      have hba : a ≤ b := hle
      have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hba 2
      zify [hsq]
      have h1z : (2 : ℤ) * a = ((m : ℤ) + 1) * m := by exact_mod_cast h1
      have h2z : (2 : ℤ) * b = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by exact_mod_cast h2
      nlinarith
    omega

end Nicomachus
