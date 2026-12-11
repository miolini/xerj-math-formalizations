module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Thabit ibn Qurra's theorem and Euler's rule for amicable numbers

This file proves Thabit ibn Qurra's theorem (`Q965294` in the Xerj Math observatory) and
Euler's generalization for generating amicable pairs.

Main results:

* `ThabitIbnQurra.Amicable`: two distinct natural numbers `m ≠ n` are amicable if each equals
  the sum of the proper divisors of the other.
* `ThabitIbnQurra.amicable_iff_sigma`: characterization in terms of the divisor-sum function
  `σ₁` (`ArithmeticFunction.sigma 1`).
* `ThabitIbnQurra.euler_amicable`: **Euler's rule for amicable numbers** — for `1 ≤ m < n`,
  `f = 2 ^ (n - m) + 1`, `p = 2 ^ m * f - 1`, `q = 2 ^ n * f - 1`,
  `r = 2 ^ (n + m) * f ^ 2 - 1`, if `p`, `q`, `r` are prime, then
  `Amicable (2 ^ n * p * q) (2 ^ n * r)`.
* `ThabitIbnQurra.thabit_ibn_qurra`: **Thabit ibn Qurra's theorem** — for `2 ≤ n`,
  `p = 3 * 2 ^ (n - 1) - 1`, `q = 3 * 2 ^ n - 1`, `r = 9 * 2 ^ (2 * n - 1) - 1`,
  if `p`, `q`, `r` are prime, then `Amicable (2 ^ n * p * q) (2 ^ n * r)`.
* `ThabitIbnQurra.amicable_220_284`: the classical amicable pair `(220, 284)` (`n = 2`).
-/

open scoped ArithmeticFunction.sigma

namespace ThabitIbnQurra

public section

/-- Two distinct natural numbers `m` and `n` are **amicable** if each equals the sum of the
proper divisors of the other. -/
def Amicable (m n : ℕ) : Prop :=
  m ≠ n ∧ ∑ d ∈ m.properDivisors, d = n ∧ ∑ d ∈ n.properDivisors, d = m

end

private lemma sigma_one_eq_sum_properDivisors_add {n : ℕ} (hn : 0 < n) :
    σ 1 n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩
  have hsub : n.properDivisors = n.divisors.erase n := by
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, hlt⟩
      exact ⟨hlt.ne, hd, hn.ne'⟩
    · rintro ⟨hne, hd, _⟩
      exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne⟩
  rw [hsub, Finset.sum_erase_add _ _ hmem]

private lemma sigma_one_two_pow (n : ℕ) : σ 1 (2 ^ n) = 2 ^ (n + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

public section

/-- For positive natural numbers `m` and `n`, `Amicable m n` holds if and only if `m ≠ n` and
`σ₁(m) = m + n = σ₁(n)`. -/
theorem amicable_iff_sigma {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Amicable m n ↔ m ≠ n ∧ σ 1 m = m + n ∧ σ 1 n = m + n := by
  rw [Amicable, sigma_one_eq_sum_properDivisors_add hm, sigma_one_eq_sum_properDivisors_add hn]
  omega

/-- **Euler's rule for amicable numbers**: for integers `1 ≤ m < n`, let `f = 2 ^ (n - m) + 1`,
`p = 2 ^ m * f - 1`, `q = 2 ^ n * f - 1`, and `r = 2 ^ (n + m) * f ^ 2 - 1`.
If `p`, `q`, and `r` are prime, then `2 ^ n * p * q` and `2 ^ n * r` are amicable. -/
theorem euler_amicable {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hp : (2 ^ m * (2 ^ (n - m) + 1) - 1).Prime)
    (hq : (2 ^ n * (2 ^ (n - m) + 1) - 1).Prime)
    (hr : (2 ^ (n + m) * (2 ^ (n - m) + 1) ^ 2 - 1).Prime) :
    Amicable (2 ^ n * (2 ^ m * (2 ^ (n - m) + 1) - 1) * (2 ^ n * (2 ^ (n - m) + 1) - 1))
      (2 ^ n * (2 ^ (n + m) * (2 ^ (n - m) + 1) ^ 2 - 1)) := by
  set f : ℕ := 2 ^ (n - m) + 1
  set p : ℕ := 2 ^ m * f - 1
  set q : ℕ := 2 ^ n * f - 1
  set r : ℕ := 2 ^ (n + m) * f ^ 2 - 1
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h2n : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : 3 ≤ f := by
    have : 2 ≤ 2 ^ (n - m) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n - m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp_ge : 1 ≤ 2 ^ m * f := by nlinarith
  have hq_ge : 1 ≤ 2 ^ n * f := by nlinarith
  have hr_ge : 1 ≤ 2 ^ (n + m) * f ^ 2 := by
    have : 1 ≤ 2 ^ (n + m) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hpow_sub : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn.le]
  have hpow_add : 2 ^ (n + m) = 2 ^ n * 2 ^ m := pow_add 2 n m
  have hp_lt_q : p < q := by
    have hlt : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hmn
    have : 2 ^ m * f < 2 ^ n * f := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    omega
  have hp_gt2 : 2 < p := by
    have : 6 ≤ 2 ^ m * f := by nlinarith
    omega
  have hq_gt2 : 2 < q := by omega
  have hr_gt2 : 2 < r := by
    have h8 : 8 ≤ 2 ^ (n + m) := by rw [hpow_add]; nlinarith
    have : 72 ≤ 2 ^ (n + m) * f ^ 2 := by nlinarith
    omega
  have hcop_2p : Nat.Coprime (2 ^ n) p :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left n
  have hcop_2q : Nat.Coprime (2 ^ n) q :=
    ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left n
  have hcop_pq : Nat.Coprime p q :=
    (Nat.coprime_primes hp hq).mpr (by omega)
  have hcop_2r : Nat.Coprime (2 ^ n) r :=
    ((Nat.coprime_primes Nat.prime_two hr).mpr (by omega)).pow_left n
  have hcop_2pq : Nat.Coprime (2 ^ n * p) q := hcop_2q.mul_left hcop_pq
  have hA_pos : 0 < 2 ^ n * p * q := by positivity
  have hB_pos : 0 < 2 ^ n * r := by positivity
  rw [amicable_iff_sigma hA_pos hB_pos]
  have hmult := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hsig_p : σ 1 p = 2 ^ m * f := by
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]; omega
  have hsig_q : σ 1 q = 2 ^ n * f := by
    rw [ArithmeticFunction.sigma_one_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm]; omega
  have hsig_r : σ 1 r = 2 ^ (n + m) * f ^ 2 := by
    rw [ArithmeticFunction.sigma_one_apply, hr.divisors, Finset.sum_pair hr.ne_one.symm]; omega
  have hsig_A : σ 1 (2 ^ n * p * q) = (2 ^ (n + 1) - 1) * (2 ^ (n + m) * f ^ 2) := by
    rw [hmult.map_mul_of_coprime hcop_2pq, hmult.map_mul_of_coprime hcop_2p,
      sigma_one_two_pow, hsig_p, hsig_q, hpow_add]
    ring
  have hsig_B : σ 1 (2 ^ n * r) = (2 ^ (n + 1) - 1) * (2 ^ (n + m) * f ^ 2) := by
    rw [hmult.map_mul_of_coprime hcop_2r, sigma_one_two_pow, hsig_r]
  have hsum : 2 ^ n * p * q + 2 ^ n * r = (2 ^ (n + 1) - 1) * (2 ^ (n + m) * f ^ 2) := by
    have h2n1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    dsimp only [p, q, r]
    zify [hp_ge, hq_ge, hr_ge, h2n1]
    have hsubZ : (2 ^ n : ℤ) = (2 ^ m : ℤ) * ((f : ℤ) - 1) := by
      have : (2 ^ n : ℤ) = (2 ^ m : ℤ) * (2 ^ (n - m) : ℤ) := by exact_mod_cast hpow_sub
      have hfZ : (f : ℤ) = (2 ^ (n - m) : ℤ) + 1 := by exact_mod_cast rfl
      rw [this, hfZ]; ring
    have haddZ : (2 ^ (n + m) : ℤ) = (2 ^ n : ℤ) * (2 ^ m : ℤ) := by exact_mod_cast hpow_add
    have h2n1Z : (2 ^ (n + 1) : ℤ) = 2 * (2 ^ n : ℤ) := by ring
    rw [haddZ, h2n1Z, hsubZ]
    ring
  have hne : 2 ^ n * p * q ≠ 2 ^ n * r := by
    intro heq
    have hpqr : p * q = r := by
      have : 2 ^ n * (p * q) = 2 ^ n * r := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    have : p * q < r := by
      dsimp only [p, q, r]
      zify [hp_ge, hq_ge, hr_ge]
      have haddZ : (2 ^ (n + m) : ℤ) = (2 ^ n : ℤ) * (2 ^ m : ℤ) := by exact_mod_cast hpow_add
      have h2mZ : (2 : ℤ) ≤ 2 ^ m := by exact_mod_cast h2m
      have h2nZ : (4 : ℤ) ≤ 2 ^ n := by exact_mod_cast h2n
      have hfZ : (3 : ℤ) ≤ f := by exact_mod_cast hf
      rw [haddZ]
      nlinarith
    omega
  exact ⟨hne, by rw [hsig_A, hsum], by rw [hsig_B, hsum]⟩

/-- **Thabit ibn Qurra's theorem**: for any integer `n ≥ 2`, if
`p = 3 * 2 ^ (n - 1) - 1`, `q = 3 * 2 ^ n - 1`, and `r = 9 * 2 ^ (2 * n - 1) - 1`
are all prime, then `2 ^ n * p * q` and `2 ^ n * r` form an amicable pair. -/
theorem thabit_ibn_qurra {n : ℕ} (hn : 2 ≤ n)
    (hp : (3 * 2 ^ (n - 1) - 1).Prime)
    (hq : (3 * 2 ^ n - 1).Prime)
    (hr : (9 * 2 ^ (2 * n - 1) - 1).Prime) :
    Amicable (2 ^ n * (3 * 2 ^ (n - 1) - 1) * (3 * 2 ^ n - 1))
      (2 ^ n * (9 * 2 ^ (2 * n - 1) - 1)) := by
  have hm : 1 ≤ n - 1 := by omega
  have hmn : n - 1 < n := by omega
  have hf : 2 ^ (n - (n - 1)) + 1 = 3 := by
    have : n - (n - 1) = 1 := by omega
    rw [this]; norm_num
  have hnm : n + (n - 1) = 2 * n - 1 := by omega
  have hp' : (2 ^ (n - 1) * (2 ^ (n - (n - 1)) + 1) - 1).Prime := by
    rwa [hf, mul_comm]
  have hq' : (2 ^ n * (2 ^ (n - (n - 1)) + 1) - 1).Prime := by
    rwa [hf, mul_comm]
  have hr' : (2 ^ (n + (n - 1)) * (2 ^ (n - (n - 1)) + 1) ^ 2 - 1).Prime := by
    rwa [hf, hnm, mul_comm]
  have h := euler_amicable hm hmn hp' hq' hr'
  rwa [hf, hnm, mul_comm (2 ^ (n - 1)) 3, mul_comm (2 ^ n) 3, mul_comm (2 ^ (2 * n - 1)) (3 ^ 2)] at h

/-- The classical amicable pair `(220, 284)` obtained from Thabit ibn Qurra's theorem at `n = 2`. -/
theorem amicable_220_284 : Amicable 220 284 := by
  have h := thabit_ibn_qurra (n := 2) (by decide) (by decide) (by decide) (by decide)
  norm_num at h
  exact h

end

end ThabitIbnQurra
