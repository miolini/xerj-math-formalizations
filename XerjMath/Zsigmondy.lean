module

public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zsigmondy's theorem

This file proves Zsigmondy's theorem (`Q8074796` in the Xerj Math observatory / Mathlib 1000+ list):

* `Nat.zsigmondy`: For coprime integers `a > b ≥ 1` and `n ≥ 2`, unless `n = 2` with `a + b` a
  power of `2` or `(a, b, n) = (2, 1, 6)`, there exists a prime `p` dividing `a ^ n - b ^ n` that
  does not divide `a ^ k - b ^ k` for any `1 ≤ k < n`.
* `Nat.zsigmondy_one`: The `b = 1` specialization for `a ^ n - 1`.

## Proof overview

For `n = 2`, `a + b` is not a power of `2` and hence has an odd prime factor `p`, which divides
`a ^ 2 - b ^ 2` but not `a - b`.

For `n ≥ 3`, we consider the homogenized cyclotomic value
`Φ_n(a, b) = ∑ i ∈ range (φ(n) + 1), (cyclotomic n ℤ).coeff i * a ^ i * b ^ (φ(n) - i)`.
1. Over any field `K` where `b ≠ 0`, `Φ_n(a, b) = b ^ φ(n) * (cyclotomic n K).eval (a / b)`.
2. `∏ d ∈ n.divisors, Φ_d(a, b) = a ^ n - b ^ n`, so `Φ_n(a, b) ∣ a ^ n - b ^ n`.
3. By `Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP`, if a prime `p` divides `Φ_n(a, b)`
   and we write `n = p ^ e * m` with `p ∤ m`, then `a / b` is a primitive `m`-th root of unity in
   `ZMod p`. Thus if `p ∤ n`, `p` is a primitive prime divisor; if `p ∣ n`, then `m ∣ p - 1`, so `p`
   is the unique largest prime factor of `n` and `p ∣ a ^ m - b ^ m`.
4. By a lifting-the-exponent computation mod `p ^ 2`, `p ^ 2 ∤ Φ_n(a, b)` for `n ≥ 3`.
5. Hence if no primitive prime divisor exists, `Φ_n(a, b) = p` where `n = p ^ e * m` (`e ≥ 1`,
   `p ∤ m`, `m ∣ p - 1`).
6. Using `Polynomial.cyclotomic_expand_eq_cyclotomic`, `Polynomial.cyclotomic_expand_eq_cyclotomic_mul`,
   `Polynomial.sub_one_pow_totient_lt_cyclotomic_eval`, and
   `Polynomial.cyclotomic_eval_lt_add_one_pow_totient`, we prove `Φ_n(a, b) > p` in every case
   except `(a, b, n) = (2, 1, 6)`.
-/

open Finset Polynomial

namespace Zsigmondy

/-- Homogenized `n`-th cyclotomic polynomial evaluated at `(a, b) : ℤ × ℤ`. -/
private noncomputable def homogCycl (n : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (n.totient + 1),
    (Polynomial.cyclotomic n ℤ).coeff i * a ^ i * b ^ (n.totient - i)

/-- Over any field `K` in which `(b : K) ≠ 0`, the homogenized cyclotomic value equals
`b ^ φ(n) * (cyclotomic n K).eval (a / b)`. -/
private lemma cast_homogCycl {K : Type*} [Field K] (n : ℕ) (a b : ℤ) (hb : (b : K) ≠ 0) :
    (homogCycl n a b : K) =
      (b : K) ^ n.totient * (Polynomial.cyclotomic n K).eval ((a : K) / (b : K)) := by
  unfold homogCycl
  rw [Int.cast_sum, Polynomial.eval_eq_sum_range' (n := n.totient + 1)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n.totient := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff : ((Polynomial.cyclotomic n ℤ).coeff i : K) = (Polynomial.cyclotomic n K).coeff i := by
      rw [← Polynomial.map_cyclotomic_int n K, Polynomial.coeff_map, Int.coe_castRingHom]
    push_cast
    rw [hcoeff, div_pow]
    have hpow : (b : K) ^ n.totient = (b : K) ^ (n.totient - i) * (b : K) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    have hbi : (b : K) ^ i ≠ 0 := pow_ne_zero i hb
    calc
      ((Polynomial.cyclotomic n K).coeff i) * (a : K) ^ i * (b : K) ^ (n.totient - i)
        = (b : K) ^ (n.totient - i) * (b : K) ^ i *
            (((Polynomial.cyclotomic n K).coeff i) * ((a : K) ^ i / (b : K) ^ i)) := by
          field_simp [hbi]
      _ = (b : K) ^ n.totient *
            (((Polynomial.cyclotomic n K).coeff i) * ((a : K) ^ i / (b : K) ^ i)) := by
          rw [← hpow]
  · rw [Polynomial.natDegree_cyclotomic]
    omega

/-- Product identity: `∏ d ∈ n.divisors, homogCycl d a b = a ^ n - b ^ n` for `0 < n` and `b ≠ 0`. -/
private lemma prod_homogCycl {n : ℕ} (hn : 0 < n) (a b : ℤ) (hb : b ≠ 0) :
    ∏ d ∈ n.divisors, homogCycl d a b = a ^ n - b ^ n := by
  apply Int.cast_injective (α := ℚ)
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [Int.cast_prod, Int.cast_sub, Int.cast_pow, Int.cast_pow]
  have hterm : ∀ d ∈ n.divisors,
      (homogCycl d a b : ℚ) =
        (b : ℚ) ^ d.totient * (Polynomial.cyclotomic d ℚ).eval ((a : ℚ) / (b : ℚ)) :=
    fun d _ => cast_homogCycl d a b hbQ
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Nat.sum_totient]
  have hprod : ∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℚ).eval ((a : ℚ) / (b : ℚ)) =
      ((a : ℚ) / (b : ℚ)) ^ n - 1 := by
    have := congrArg (Polynomial.eval ((a : ℚ) / (b : ℚ)))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ)
    simpa [Polynomial.eval_prod] using this
  rw [hprod, div_pow]
  have hbn : (b : ℚ) ^ n ≠ 0 := pow_ne_zero n hbQ
  field_simp [hbn]

/-- `homogCycl n a b` divides `a ^ n - b ^ n` for `0 < n` and `b ≠ 0`. -/
private lemma homogCycl_dvd_pow_sub_pow {n : ℕ} (hn : 0 < n) (a b : ℤ) (hb : b ≠ 0) :
    homogCycl n a b ∣ a ^ n - b ^ n := by
  rw [← prod_homogCycl hn a b hb]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩)

/-- For `d ∣ n` with `0 < n`, `homogCycl n a b` divides `(a ^ n - b ^ n) / (a ^ d - b ^ d)` in
the sense that `homogCycl n a b * (a ^ d - b ^ d) ∣ a ^ n - b ^ n` whenever `d < n`. -/
private lemma homogCycl_mul_pow_sub_pow_dvd {d n : ℕ} (hd : 0 < d) (hdn : d ∣ n) (hlt : d < n)
    (a b : ℤ) (hb : b ≠ 0) :
    homogCycl n a b * (a ^ d - b ^ d) ∣ a ^ n - b ^ n := by
  have hn : 0 < n := lt_trans hd hlt
  rw [← prod_homogCycl hn a b hb, ← prod_homogCycl hd a b hb]
  have hsub : insert n d.divisors ⊆ n.divisors := by
    intro k hk
    rcases Finset.mem_insert.mp hk with hkn | hkd
    · rw [hkn]
      exact Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hkd).1.trans hdn, hn.ne'⟩
  have hn_not : n ∉ d.divisors := by
    intro hmem
    have hle : n ≤ d := Nat.le_of_dvd hd (Nat.mem_divisors.mp hmem).1
    omega
  rw [← Finset.prod_insert (f := fun k => homogCycl k a b) hn_not]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

/-- Real lower bound: for `n ≥ 2` and `1 ≤ b < a`, `((a - b : ℕ) : ℝ) ^ φ(n) < homogCycl n a b`. -/
private lemma sub_pow_totient_lt_homogCycl {a b n : ℕ} (hb : 1 ≤ b) (hba : b < a) (hn : 2 ≤ n) :
    (((a - b : ℕ) : ℝ) ^ n.totient) < (homogCycl n a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hq : (1 : ℝ) < (a : ℝ) / (b : ℝ) := by
    rw [one_lt_div hbR]
    exact_mod_cast hba
  have hlt := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval hn hq
  have hmul := mul_lt_mul_of_pos_left hlt (pow_pos hbR n.totient)
  rw [← mul_pow] at hmul
  have hsub : (b : ℝ) * ((a : ℝ) / (b : ℝ) - 1) = ((a - b : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hba)]
    field_simp [hbR.ne']
  rw [hsub] at hmul
  have hcast := cast_homogCycl (K := ℝ) n a b (by exact_mod_cast (by omega : b ≠ 0))
  rw [hcast]
  simpa using hmul

/-- Real upper bound: for `n ≥ 3` and `1 ≤ b < a`, `homogCycl n a b < ((a + b : ℕ) : ℝ) ^ φ(n)`. -/
private lemma homogCycl_lt_add_pow_totient {a b n : ℕ} (hb : 1 ≤ b) (hba : b < a) (hn : 3 ≤ n) :
    (homogCycl n a b : ℝ) < (((a + b : ℕ) : ℝ) ^ n.totient) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hq : (1 : ℝ) < (a : ℝ) / (b : ℝ) := by
    rw [one_lt_div hbR]
    exact_mod_cast hba
  have hlt := Polynomial.cyclotomic_eval_lt_add_one_pow_totient hn hq
  have hmul := mul_lt_mul_of_pos_left hlt (pow_pos hbR n.totient)
  rw [← mul_pow] at hmul
  have hadd : (b : ℝ) * ((a : ℝ) / (b : ℝ) + 1) = ((a + b : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    field_simp [hbR.ne']
  rw [hadd] at hmul
  have hcast := cast_homogCycl (K := ℝ) n a b (by exact_mod_cast (by omega : b ≠ 0))
  rw [hcast]
  simpa using hmul

/-- Strict positivity: for `n ≥ 2` and `1 ≤ b < a`, `1 < homogCycl n a b`. -/
private lemma one_lt_homogCycl {a b n : ℕ} (hb : 1 ≤ b) (hba : b < a) (hn : 2 ≤ n) :
    (1 : ℤ) < homogCycl n a b := by
  have hR := sub_pow_totient_lt_homogCycl hb hba hn
  have h1 : (1 : ℝ) ≤ ((a - b : ℕ) : ℝ) ^ n.totient := by
    have hab : (1 : ℝ) ≤ ((a - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a - b)
    exact one_le_pow₀ hab
  have hgt : (1 : ℝ) < (homogCycl n a b : ℝ) := lt_of_le_of_lt h1 hR
  exact_mod_cast hgt

/-- Homogenized expansion when `p ∣ m`: `homogCycl (m * p) a b = homogCycl m (a ^ p) (b ^ p)`. -/
private lemma homogCycl_mul_prime_of_dvd {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m) (a b : ℤ)
    (hb : b ≠ 0) :
    homogCycl (m * p) a b = homogCycl m (a ^ p) (b ^ p) := by
  apply Int.cast_injective (α := ℚ)
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hbpQ : ((b ^ p : ℤ) : ℚ) ≠ 0 := by push_cast; exact pow_ne_zero p hbQ
  rw [cast_homogCycl (m * p) a b hbQ, cast_homogCycl m (a ^ p) (b ^ p) hbpQ]
  have htot : (m * p).totient = m.totient * p := by
    rw [mul_comm, Nat.totient_mul_of_dvd hpm, mul_comm]
  have hexp := congrArg (Polynomial.eval ((a : ℚ) / (b : ℚ)))
    (Polynomial.cyclotomic_expand_eq_cyclotomic hp hpm ℚ)
  rw [Polynomial.expand_eval] at hexp
  rw [htot, pow_mul', ← hexp]
  push_cast
  rw [div_pow]

/-- Homogenized expansion when `¬ p ∣ m`:
`homogCycl (m * p) a b * homogCycl m a b = homogCycl m (a ^ p) (b ^ p)`. -/
private lemma homogCycl_mul_prime_of_not_dvd {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (a b : ℤ)
    (hb : b ≠ 0) :
    homogCycl (m * p) a b * homogCycl m a b = homogCycl m (a ^ p) (b ^ p) := by
  apply Int.cast_injective (α := ℚ)
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hbpQ : ((b ^ p : ℤ) : ℚ) ≠ 0 := by push_cast; exact pow_ne_zero p hbQ
  rw [Int.cast_mul, cast_homogCycl (m * p) a b hbQ, cast_homogCycl m a b hbQ,
    cast_homogCycl m (a ^ p) (b ^ p) hbpQ]
  have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
  have htot : (m * p).totient + m.totient = m.totient * p := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp]
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc m.totient * (p - 1) + m.totient = m.totient * (p - 1 + 1) := by ring
      _ = m.totient * p := by rw [Nat.sub_add_cancel hp1]
  have hexp := congrArg (Polynomial.eval ((a : ℚ) / (b : ℚ)))
    (Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hpm ℚ)
  rw [Polynomial.expand_eval, Polynomial.eval_mul] at hexp
  calc
    (b : ℚ) ^ (m * p).totient * (Polynomial.cyclotomic (m * p) ℚ).eval ((a : ℚ) / (b : ℚ)) *
        ((b : ℚ) ^ m.totient * (Polynomial.cyclotomic m ℚ).eval ((a : ℚ) / (b : ℚ)))
      = (b : ℚ) ^ ((m * p).totient + m.totient) *
          ((Polynomial.cyclotomic (m * p) ℚ).eval ((a : ℚ) / (b : ℚ)) *
            (Polynomial.cyclotomic m ℚ).eval ((a : ℚ) / (b : ℚ))) := by
        rw [pow_add]; ring
    _ = (b : ℚ) ^ (m.totient * p) * (Polynomial.cyclotomic m ℚ).eval (((a : ℚ) / (b : ℚ)) ^ p) := by
        rw [htot, hexp]
    _ = ((b ^ p : ℤ) : ℚ) ^ m.totient *
          (Polynomial.cyclotomic m ℚ).eval (((a ^ p : ℤ) : ℚ) / ((b ^ p : ℤ) : ℚ)) := by
        push_cast
        rw [pow_mul', div_pow]

/-- Explicit value of `homogCycl 2 a b = a + b`. -/
private lemma homogCycl_two (a b : ℤ) (hb : b ≠ 0) : homogCycl 2 a b = a + b := by
  apply Int.cast_injective (α := ℚ)
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [cast_homogCycl 2 a b hbQ, Polynomial.cyclotomic_two, Nat.totient_two]
  simp only [pow_one, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  push_cast
  field_simp [hbQ]

/-- Explicit value of `homogCycl 6 a b = a ^ 2 - a * b + b ^ 2`. -/
private lemma homogCycl_six (a b : ℤ) (hb : b ≠ 0) :
    homogCycl 6 a b = a ^ 2 - a * b + b ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [cast_homogCycl 6 a b hbQ, Polynomial.cyclotomic_six, show Nat.totient 6 = 2 by decide]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  push_cast
  field_simp [hbQ]

/-- Explicit value of `homogCycl p a b` for a prime `p`:
`homogCycl p a b * (a - b) = a ^ p - b ^ p`. -/
private lemma homogCycl_prime_mul_sub {p : ℕ} (hp : p.Prime) (a b : ℤ) (hb : b ≠ 0) :
    homogCycl p a b * (a - b) = a ^ p - b ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  apply Int.cast_injective (α := ℚ)
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [Int.cast_mul, cast_homogCycl p a b hbQ, Nat.totient_prime hp]
  have hmul := congrArg (Polynomial.eval ((a : ℚ) / (b : ℚ)))
    (Polynomial.cyclotomic_prime_mul_X_sub_one ℚ p)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hmul
  push_cast
  have hbp : (b : ℚ) ^ (p - 1) * (b : ℚ) = (b : ℚ) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
  calc
    (b : ℚ) ^ (p - 1) * (Polynomial.cyclotomic p ℚ).eval ((a : ℚ) / (b : ℚ)) * ((a : ℚ) - (b : ℚ))
      = (b : ℚ) ^ (p - 1) * (b : ℚ) *
          ((Polynomial.cyclotomic p ℚ).eval ((a : ℚ) / (b : ℚ)) * ((a : ℚ) / (b : ℚ) - 1)) := by
        field_simp [hbQ]
    _ = (b : ℚ) ^ p * (((a : ℚ) / (b : ℚ)) ^ p - 1) := by rw [hbp, hmul]
    _ = (a : ℚ) ^ p - (b : ℚ) ^ p := by
        rw [div_pow]
        have hbp0 : (b : ℚ) ^ p ≠ 0 := pow_ne_zero p hbQ
        field_simp [hbp0]

/-- Explicit value of `homogCycl (2 ^ e) a b = a ^ (2 ^ (e - 1)) + b ^ (2 ^ (e - 1))` for `e ≥ 1`. -/
private lemma homogCycl_two_pow {e : ℕ} (he : 1 ≤ e) (a b : ℤ) (hb : b ≠ 0) :
    homogCycl (2 ^ e) a b = a ^ (2 ^ (e - 1)) + b ^ (2 ^ (e - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  clear he
  induction k generalizing a b with
  | zero => simpa using homogCycl_two a b hb
  | succ k ih =>
    have hpow : 2 ^ (1 + (k + 1)) = 2 ^ (1 + k) * 2 := by ring
    have hdvd : 2 ∣ 2 ^ (1 + k) := dvd_pow_self 2 (by omega)
    rw [hpow, homogCycl_mul_prime_of_dvd Nat.prime_two hdvd a b hb, ih (a ^ 2) (b ^ 2) (pow_ne_zero 2 hb)]
    have hsub : 2 * 2 ^ (1 + k - 1) = 2 ^ (1 + (k + 1) - 1) := by
      rw [show 1 + (k + 1) - 1 = (1 + k - 1) + 1 by omega, pow_succ']
    rw [← pow_mul, ← pow_mul, hsub]

/-- Divisibility of `a ^ k - b ^ k` in `ℕ` vs `ℤ` for `b ≤ a`. -/
private lemma nat_dvd_pow_sub_pow_iff {p a b k : ℕ} (hba : b ≤ a) :
    p ∣ a ^ k - b ^ k ↔ (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k := by
  have hle : b ^ k ≤ a ^ k := Nat.pow_le_pow_left hba k
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]

/-- If `Nat.Coprime a b` and `p` is a prime dividing `a ^ n - b ^ n` (in `ℤ`), then `p ∤ b`. -/
private lemma not_dvd_of_coprime_of_dvd_pow_sub_pow {a b n p : ℕ} (hcop : Nat.Coprime a b)
    (hp : p.Prime) (hn : 0 < n) (hdvd : (p : ℤ) ∣ (a : ℤ) ^ n - (b : ℤ) ^ n) : ¬ p ∣ b := by
  intro hpb
  have hpbZ : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hpb
  have hbp : (p : ℤ) ∣ (b : ℤ) ^ n := dvd_pow hpbZ hn.ne'
  have hap : (p : ℤ) ∣ (a : ℤ) ^ n := by
    have := dvd_add hdvd hbp
    simpa using this
  have hpa : p ∣ a := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hap)
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

/-- Key characterization of primes dividing `homogCycl n a b`: if `p` is prime, `Nat.Coprime a b`,
`0 < n`, `p ∣ homogCycl n a b`, and we write `n = p ^ e * m` with `¬ p ∣ m`, then in `ZMod p`,
`a / b` is a primitive `m`-th root of unity. -/
private lemma isPrimitiveRoot_of_dvd_homogCycl {a b n p : ℕ} (hcop : Nat.Coprime a b)
    (hb : 1 ≤ b) (hn : 0 < n) (hp : p.Prime) (hdvd : (p : ℤ) ∣ homogCycl n a b) :
    let e := n.factorization p
    let m := n / p ^ e
    haveI : Fact p.Prime := ⟨hp⟩
    IsPrimitiveRoot ((a : ZMod p) / (b : ZMod p)) m := by
  intro e m
  have : Fact p.Prime := ⟨hp⟩
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hn_eq : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
  have hm_ne : (m : ZMod p) ≠ 0 := by
    intro h0
    exact hpm ((ZMod.natCast_eq_zero_iff m p).mp h0)
  have : NeZero (m : ZMod p) := ⟨hm_ne⟩
  have hdvd_pow : (p : ℤ) ∣ (a : ℤ) ^ n - (b : ℤ) ^ n :=
    hdvd.trans (homogCycl_dvd_pow_sub_pow hn a b (by omega))
  have hpb : ¬ p ∣ b := not_dvd_of_coprime_of_dvd_pow_sub_pow hcop hp hn hdvd_pow
  have hbZ : ((b : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [Int.cast_natCast] at h0
    exact hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  have hzero : ((homogCycl n a b : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  rw [cast_homogCycl (K := ZMod p) n a b hbZ] at hzero
  have hroot : (Polynomial.cyclotomic n (ZMod p)).IsRoot ((a : ZMod p) / (b : ZMod p)) := by
    rw [Polynomial.IsRoot.def]
    rcases mul_eq_zero.mp hzero with hbp0 | heval
    · exact (pow_ne_zero n.totient hbZ hbp0).elim
    · simpa using heval
  rw [← hn_eq] at hroot
  exact (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (R := ZMod p) (p := p)).mp hroot

/-- If `x` is a primitive `m`-th root of unity in `ZMod p` (`p` prime), then `m ∣ p - 1`. -/
private lemma dvd_prime_sub_one_of_isPrimitiveRoot {p m : ℕ} (hp : p.Prime)
    {x : ZMod p} (hprim : IsPrimitiveRoot x m) (hm : 0 < m) : m ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 := hprim.pow_eq_one
    rw [h0, zero_pow hm.ne'] at h1
    exact zero_ne_one h1
  let u : (ZMod p)ˣ := Units.mk0 x hx0
  have hu_pow : u ^ (p - 1) = 1 := by
    rw [← ZMod.card_units p]
    exact pow_card_eq_one
  have hx_pow : x ^ (p - 1) = 1 := by
    have := congrArg Units.val hu_pow
    simpa [u] using this
  exact hprim.dvd_of_pow_eq_one (p - 1) hx_pow

/-- Lifting-the-exponent bound for odd primes: if `p` is an odd prime, `p ∣ A - B`, and `p ∤ B`,
then `p ^ 2 ∤ ∑ j ∈ range p, A ^ j * B ^ (p - 1 - j)`. -/
private lemma not_sq_dvd_geom_sum_of_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {A B : ℤ} (hAB : (p : ℤ) ∣ A - B) (hB : ¬ (p : ℤ) ∣ B) :
    ¬ ((p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range p, A ^ j * B ^ (p - 1 - j)) := by
  obtain ⟨t, ht⟩ := hAB
  have hA : A = B + (p : ℤ) * t := by linarith
  have hmod : ∀ j ∈ Finset.range p,
      ((A ^ j * B ^ (p - 1 - j) : ℤ) : ZMod (p ^ 2)) =
        (B : ZMod (p ^ 2)) ^ (p - 1) +
          (j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) *
            (B : ZMod (p ^ 2)) ^ (p - 2) := by
    intro j hj
    have hj_lt : j < p := Finset.mem_range.mp hj
    have hpow : ∀ k : ℕ, ((B : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))) ^ k =
        (B : ZMod (p ^ 2)) ^ k +
          (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) *
            (B : ZMod (p ^ 2)) ^ (k - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ _ k, ih]
        have hp2 : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
          rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
        cases k with
        | zero => simp [mul_add]
        | succ k' =>
          have h1 : (B : ZMod (p ^ 2)) ^ (k' + 1 - 1) * (B : ZMod (p ^ 2)) =
              (B : ZMod (p ^ 2)) ^ (k' + 1) := by
            simp [pow_succ]
          push_cast
          calc
            ((B : ZMod (p ^ 2)) ^ (k' + 1) +
                ((k' : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) *
                  (B : ZMod (p ^ 2)) ^ (k' + 1 - 1)) *
                ((B : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)))
              = (B : ZMod (p ^ 2)) ^ (k' + 1) * (B : ZMod (p ^ 2)) +
                  (B : ZMod (p ^ 2)) ^ (k' + 1) * ((p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))) +
                  ((k' : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) *
                    ((B : ZMod (p ^ 2)) ^ (k' + 1 - 1) * (B : ZMod (p ^ 2))) +
                  ((k' : ZMod (p ^ 2)) + 1) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
                    (t : ZMod (p ^ 2)) ^ 2 * (B : ZMod (p ^ 2)) ^ (k' + 1 - 1) := by ring
            _ = (B : ZMod (p ^ 2)) ^ (k' + 2) +
                  ((k' : ZMod (p ^ 2)) + 1 + 1) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) *
                    (B : ZMod (p ^ 2)) ^ (k' + 1) := by
                rw [hp2, h1]; ring
    rw [hA]
    push_cast
    rw [hpow j]
    cases j with
    | zero =>
      simp
    | succ j' =>
      have h1 : (B : ZMod (p ^ 2)) ^ (j' + 1) * (B : ZMod (p ^ 2)) ^ (p - 1 - (j' + 1)) =
          (B : ZMod (p ^ 2)) ^ (p - 1) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have h2 : (B : ZMod (p ^ 2)) ^ j' * (B : ZMod (p ^ 2)) ^ (p - 1 - (j' + 1)) =
          (B : ZMod (p ^ 2)) ^ (p - 2) := by
        rw [← pow_add]
        congr 1
        omega
      push_cast
      calc
        ((B : ZMod (p ^ 2)) ^ (j' + 1) +
            ((j' : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) *
              (B : ZMod (p ^ 2)) ^ j') *
            (B : ZMod (p ^ 2)) ^ (p - 1 - (j' + 1))
          = (B : ZMod (p ^ 2)) ^ (j' + 1) * (B : ZMod (p ^ 2)) ^ (p - 1 - (j' + 1)) +
              ((j' : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) *
                ((B : ZMod (p ^ 2)) ^ j' * (B : ZMod (p ^ 2)) ^ (p - 1 - (j' + 1))) := by ring
        _ = (B : ZMod (p ^ 2)) ^ (p - 1) +
              ((j' : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) *
                (B : ZMod (p ^ 2)) ^ (p - 2) := by rw [h1, h2]
  intro hdvd2
  have hzero : ((∑ j ∈ Finset.range p, A ^ j * B ^ (p - 1 - j) : ℤ) : ZMod (p ^ 2)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdvd2
  rw [Int.cast_sum, Finset.sum_congr rfl hmod, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hzero
  have hsum_j : ∑ j ∈ Finset.range p,
      (j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) *
        (B : ZMod (p ^ 2)) ^ (p - 2) = 0 := by
    have hpull : ∑ j ∈ Finset.range p,
        (j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) *
          (B : ZMod (p ^ 2)) ^ (p - 2) =
        ((∑ j ∈ Finset.range p, j : ℕ) : ZMod (p ^ 2)) *
          (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) ^ (p - 2) := by
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    rw [hpull]
    have htri : p ∣ ∑ j ∈ Finset.range p, j := by
      rw [Finset.sum_range_id]
      have hodd : Odd p := hp.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hodd
      refine ⟨k, ?_⟩
      have hp1 : p - 1 = 2 * k := by omega
      rw [hp1, show p * (2 * k) = 2 * (p * k) by ring, Nat.mul_div_right _ (by decide)]
    obtain ⟨c, hc⟩ := htri
    have hmul0 : ((∑ j ∈ Finset.range p, j : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [hc, Nat.cast_mul]
      calc (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
          = (c : ZMod (p ^ 2)) * ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by push_cast; ring
        _ = 0 := by rw [ZMod.natCast_self, mul_zero]
    rw [hmul0, zero_mul, zero_mul]
  rw [hsum_j, add_zero] at hzero
  have hdvd_Bp : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) * B ^ (p - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [Int.cast_mul, Int.cast_pow] using hzero
  have hdvd_B : (p : ℤ) ∣ B ^ (p - 1) := by
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [Nat.cast_pow, sq] at hdvd_Bp
    exact (mul_dvd_mul_iff_left hp_ne).mp hdvd_Bp
  have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact hB (hp_primeZ.dvd_of_dvd_pow hdvd_B)

/-- Valuation bound (Claim 3): for `n ≥ 3`, `Nat.Coprime a b`, `1 ≤ b < a`, if `p` is a prime
dividing `homogCycl n a b` and `p ∣ n`, then `p ^ 2 ∤ homogCycl n a b`. -/
private lemma not_sq_dvd_homogCycl_of_dvd {a b n p : ℕ} (hcop : Nat.Coprime a b) (hb : 1 ≤ b)
    (hba : b < a) (hn : 3 ≤ n) (hp : p.Prime) (hpn : p ∣ n) (hdvd : (p : ℤ) ∣ homogCycl n a b) :
    ¬ ((p : ℤ) ^ 2 ∣ homogCycl n a b) := by
  have : Fact p.Prime := ⟨hp⟩
  have hprim := isPrimitiveRoot_of_dvd_homogCycl hcop hb (by omega) hp hdvd
  set e := n.factorization p
  set m := n / p ^ e
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hn_eq : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
  have he1 : 1 ≤ e := by
    by_contra he0
    have : e = 0 := by omega
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
    rw [this, pow_zero, one_mul] at hn_eq
    exact hpm (hn_eq ▸ hpn)
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hn_eq; omega)
  by_cases hp2 : p = 2
  · -- `p = 2`: `m ∣ 2 - 1 = 1`, so `m = 1` and `n = 2 ^ e` with `e ≥ 2`.
    subst hp2
    have hm1 : m = 1 := Nat.dvd_one.mp (dvd_prime_sub_one_of_isPrimitiveRoot hp hprim hm_pos)
    have hn_pow : n = 2 ^ e := by rw [← hn_eq, hm1, mul_one]
    have he2 : 2 ≤ e := by
      by_contra hlt
      have : e = 1 := by omega
      rw [this, pow_one] at hn_pow
      omega
    rw [hn_pow, homogCycl_two_pow (by omega) a b (by omega)]
    have ha_odd : Odd a := by
      have h2_not_b : ¬ 2 ∣ b :=
        not_dvd_of_coprime_of_dvd_pow_sub_pow hcop hp (by omega)
          (hdvd.trans (homogCycl_dvd_pow_sub_pow (by omega) a b (by omega)))
      have h2_div : (2 : ℤ) ∣ (a : ℤ) ^ (2 ^ (e - 1)) + (b : ℤ) ^ (2 ^ (e - 1)) := by
        simpa [hn_pow, homogCycl_two_pow (by omega) a b (by omega)] using hdvd
      have hb_odd : Odd b := Nat.not_even_iff_odd.mp (fun hev => h2_not_b (even_iff_two_dvd.mp hev))
      by_contra ha_even
      have ha_ev : Even a := Nat.not_odd_iff_even.mp ha_even
      have h2a : (2 : ℤ) ∣ (a : ℤ) ^ (2 ^ (e - 1)) :=
        dvd_pow (Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp ha_ev)) (by positivity)
      have h2b : (2 : ℤ) ∣ (b : ℤ) ^ (2 ^ (e - 1)) := by
        have := dvd_sub h2_div h2a
        simpa using this
      exact h2_not_b (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h2b))
    have hb_odd : Odd b := by
      have h2_not_b : ¬ 2 ∣ b :=
        not_dvd_of_coprime_of_dvd_pow_sub_pow hcop hp (by omega)
          (hdvd.trans (homogCycl_dvd_pow_sub_pow (by omega) a b (by omega)))
      exact Nat.not_even_iff_odd.mp (fun hev => h2_not_b (even_iff_two_dvd.mp hev))
    -- Write `2 ^ (e - 1) = 2 * k`; then `a ^ (2k) + b ^ (2k) = (a^k)^2 + (b^k)^2 ≡ 2 (mod 4)`.
    set k := 2 ^ (e - 2)
    have hexp : 2 ^ (e - 1) = 2 * k := by
      have : e - 1 = (e - 2) + 1 := by omega
      rw [this, pow_succ']
    rw [hexp, pow_mul', pow_mul']
    obtain ⟨u, hu⟩ := ha_odd.pow (n := k)
    obtain ⟨v, hv⟩ := hb_odd.pow (n := k)
    intro h4
    have hmod4 : ((a : ℤ) ^ k) ^ 2 + ((b : ℤ) ^ k) ^ 2 =
        4 * ((u : ℤ) ^ 2 + (u : ℤ) + (v : ℤ) ^ 2 + (v : ℤ)) + 2 := by
      have huZ : (a : ℤ) ^ k = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
      have hvZ : (b : ℤ) ^ k = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
      rw [huZ, hvZ]; ring
    rw [hmod4] at h4
    have h42 : (4 : ℤ) ∣ 2 := by
      have h41 : (4 : ℤ) ∣ 4 * ((u : ℤ) ^ 2 + (u : ℤ) + (v : ℤ) ^ 2 + (v : ℤ)) := dvd_mul_right _ _
      have h4' : (4 : ℤ) ∣ 4 * ((u : ℤ) ^ 2 + (u : ℤ) + (v : ℤ) ^ 2 + (v : ℤ)) + 2 := by
        rwa [show ((2 : ℕ) : ℤ) ^ 2 = 4 by norm_num] at h4
      have hsub := dvd_sub h4' h41
      simp at hsub
    omega
  · -- `p` is an odd prime (`3 ≤ p`).
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    set m' := n / p
    have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have hn_m' : m' * p = n := Nat.div_mul_cancel hpn
    have hm'_lt : m' < n := by
      have : m' * 1 < m' * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hm'_pos
      omega
    -- `homogCycl n a b` divides `∑ j ∈ range p, (a ^ m') ^ j * (b ^ m') ^ (p - 1 - j)`.
    have hdvd_sum : homogCycl n a b ∣
        ∑ j ∈ Finset.range p, ((a : ℤ) ^ m') ^ j * ((b : ℤ) ^ m') ^ (p - 1 - j) := by
      have hgeom : ((a : ℤ) ^ m' - (b : ℤ) ^ m') *
          ∑ j ∈ Finset.range p, ((a : ℤ) ^ m') ^ j * ((b : ℤ) ^ m') ^ (p - 1 - j) =
          (a : ℤ) ^ n - (b : ℤ) ^ n := by
        rw [← hn_m', pow_mul, pow_mul]
        simpa [mul_comm] using
          (geom_sum₂_mul ((a : ℤ) ^ m') ((b : ℤ) ^ m') p)
      have hmul_dvd := homogCycl_mul_pow_sub_pow_dvd hm'_pos ⟨p, hn_m'.symm⟩ hm'_lt a b (by omega)
      rw [← hgeom, mul_comm (homogCycl n a b)] at hmul_dvd
      have hne0 : (a : ℤ) ^ m' - (b : ℤ) ^ m' ≠ 0 := by
        intro h0
        have heq : (a : ℤ) ^ m' = (b : ℤ) ^ m' := sub_eq_zero.mp h0
        have heqN : a ^ m' = b ^ m' := by exact_mod_cast heq
        have hab_eq : a = b := (Nat.pow_left_inj hm'_pos.ne').mp heqN
        omega
      exact (mul_dvd_mul_iff_left hne0).mp hmul_dvd
    -- `p ∣ a ^ m' - b ^ m'` since `m ∣ m'` and `(a / b) ^ m = 1` in `ZMod p`.
    have hm_dvd_m' : m ∣ m' := by
      have : p * (p ^ (e - 1) * m) = p * m' := by
        calc p * (p ^ (e - 1) * m) = p ^ e * m := by
              rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1]
          _ = n := hn_eq
          _ = p * m' := by rw [mul_comm, hn_m']
      exact ⟨p ^ (e - 1), by rw [mul_comm]; exact Nat.eq_of_mul_eq_mul_left hp.pos this.symm⟩
    have hpb : ¬ p ∣ b :=
      not_dvd_of_coprime_of_dvd_pow_sub_pow hcop hp (by omega)
        (hdvd.trans (homogCycl_dvd_pow_sub_pow (by omega) a b (by omega)))
    have hAB : (p : ℤ) ∣ (a : ℤ) ^ m' - (b : ℤ) ^ m' := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hpow_m : ((a : ZMod p) / (b : ZMod p)) ^ m = 1 := hprim.pow_eq_one
      obtain ⟨k, hk⟩ := hm_dvd_m'
      have hpow_m' : ((a : ZMod p) / (b : ZMod p)) ^ m' = 1 := by
        rw [hk, pow_mul, hpow_m, one_pow]
      have hbZ : (b : ZMod p) ≠ 0 := fun h0 => hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m' hbZ)] at hpow_m'
      push_cast
      rw [hpow_m', sub_self]
    have hB : ¬ (p : ℤ) ∣ (b : ℤ) ^ m' := by
      intro hdiv
      exact hpb (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hdiv))
    intro hsq
    exact not_sq_dvd_geom_sum_of_odd_prime hp hp3 hAB hB (hsq.trans hdvd_sum)

/-- Elementary inequality: for `1 ≤ b < a` and `1 ≤ p`, `2 ^ p - 1 ≤ a ^ p - b ^ p`. -/
private lemma two_pow_sub_one_le_pow_sub_pow {a b p : ℕ} (hb : 1 ≤ b) (hba : b < a) (hp : 1 ≤ p) :
    2 ^ p - 1 ≤ a ^ p - b ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ (1 + k) := Nat.one_le_pow _ _ (by decide)
    have h2 : b ^ (1 + k) ≤ a ^ (1 + k) := Nat.pow_le_pow_left hba.le _
    have h3 : 1 ≤ b ^ (1 + k) := Nat.one_le_pow _ _ hb
    have hsplit : a ^ (1 + (k + 1)) - b ^ (1 + (k + 1)) =
        a * (a ^ (1 + k) - b ^ (1 + k)) + (a - b) * b ^ (1 + k) := by
      have hpow_a : a ^ (1 + (k + 1)) = a * a ^ (1 + k) := by rw [← add_assoc, pow_succ']
      have hpow_b : b ^ (1 + (k + 1)) = b * b ^ (1 + k) := by rw [← add_assoc, pow_succ']
      rw [hpow_a, hpow_b]
      zify [h2, hba.le, Nat.mul_le_mul hba.le h2]
      ring
    rw [hsplit]
    have h4 : 2 * (2 ^ (1 + k) - 1) ≤ a * (a ^ (1 + k) - b ^ (1 + k)) :=
      Nat.mul_le_mul (by omega) ih
    have h5 : 1 ≤ (a - b) * b ^ (1 + k) := Nat.mul_pos (by omega) h3
    have h6 : 2 ^ (1 + (k + 1)) = 2 * 2 ^ (1 + k) := by rw [← add_assoc, pow_succ']
    omega

/-- Elementary inequality: for `2 ≤ p`, `p < 2 ^ p - 1`. -/
private lemma lt_two_pow_sub_one {p : ℕ} (hp : 2 ≤ p) : p < 2 ^ p - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction k with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (2 + (k + 1)) = 2 * 2 ^ (2 + k) := by rw [← add_assoc, pow_succ']
    omega

/-- Elementary inequality: for `5 ≤ p`, `2 * p ≤ 2 ^ (p - 1)`. -/
private lemma two_mul_le_two_pow_sub_one {p : ℕ} (hp : 5 ≤ p) : 2 * p ≤ 2 ^ (p - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction k with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (5 + (k + 1) - 1) = 2 * 2 ^ (5 + k - 1) := by
      rw [show 5 + (k + 1) - 1 = (5 + k - 1) + 1 by omega, pow_succ']
    omega

/-- Elementary inequality: for `5 ≤ p`, `p < 2 ^ (2 * p - 6)`. -/
private lemma lt_two_pow_two_mul_sub_six {p : ℕ} (hp : 5 ≤ p) : p < 2 ^ (2 * p - 6) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction k with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (2 * (5 + (k + 1)) - 6) = 4 * 2 ^ (2 * (5 + k) - 6) := by
      rw [show 2 * (5 + (k + 1)) - 6 = (2 * (5 + k) - 6) + 2 by omega, pow_add]
      ring
    omega

/-- Core size bound: if `n = p ^ e * m` with `p` prime, `1 ≤ e`, `¬ p ∣ m`, `m ∣ p - 1`,
`3 ≤ n`, `1 ≤ b < a`, and `¬ (a = 2 ∧ b = 1 ∧ n = 6)`, then `(p : ℤ) < homogCycl n a b`. -/
private lemma prime_lt_homogCycl {a b n p e m : ℕ} (hb : 1 ≤ b) (hba : b < a) (hn : 3 ≤ n)
    (hp : p.Prime) (he : 1 ≤ e) (hpm : ¬ p ∣ m) (hmdvd : m ∣ p - 1) (hn_eq : p ^ e * m = n)
    (h6 : ¬ (a = 2 ∧ b = 1 ∧ n = 6)) :
    (p : ℤ) < homogCycl n a b := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hn_eq
    omega
  by_cases he2 : 2 ≤ e
  · -- Subcase 2a: `e ≥ 2`. Write `n = m' * p` with `p ∣ m'` and `m' ≥ 2`.
    set m' := p ^ (e - 1) * m
    have hm'_ge2 : 2 ≤ m' := by
      have hpe1 : 2 ≤ p ^ (e - 1) := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (e - 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have : m' = p ^ (e - 1) * m := rfl
      nlinarith
    have hpm' : p ∣ m' := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
    have hn_m' : m' * p = n := by
      calc m' * p = p ^ (e - 1) * p * m := by ring
        _ = p ^ e * m := by rw [← pow_succ, Nat.sub_add_cancel he]
        _ = n := hn_eq
    rw [← hn_m', homogCycl_mul_prime_of_dvd hp hpm' a b (by omega)]
    have hltR := sub_pow_totient_lt_homogCycl (a := a ^ p) (b := b ^ p) (n := m')
      (Nat.one_le_pow p b hb) (Nat.pow_lt_pow_left hba hp.ne_zero) hm'_ge2
    have htot1 : 1 ≤ m'.totient := Nat.totient_pos.mpr (by omega)
    have hsub_ge : 2 ^ p - 1 ≤ a ^ p - b ^ p := two_pow_sub_one_le_pow_sub_pow hb hba hp.one_lt.le
    have hp_lt : p < a ^ p - b ^ p := lt_of_lt_of_le (lt_two_pow_sub_one hp.two_le) hsub_ge
    have hp_lt_pow : (p : ℝ) < (((a ^ p - b ^ p : ℕ) : ℝ) ^ m'.totient) := by
      have h1 : (p : ℝ) < ((a ^ p - b ^ p : ℕ) : ℝ) := by exact_mod_cast hp_lt
      have h2 : ((a ^ p - b ^ p : ℕ) : ℝ) ≤ ((a ^ p - b ^ p : ℕ) : ℝ) ^ m'.totient := by
        have hge1 : (1 : ℝ) ≤ ((a ^ p - b ^ p : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ a ^ p - b ^ p)
        exact le_self_pow₀ hge1 (by omega)
      exact lt_of_lt_of_le h1 h2
    have hfinal : (p : ℝ) < (homogCycl m' ((a ^ p : ℕ) : ℤ) ((b ^ p : ℕ) : ℤ) : ℝ) :=
      lt_trans hp_lt_pow hltR
    simpa [Nat.cast_pow] using (show (p : ℤ) < homogCycl m' ((a ^ p : ℕ) : ℤ) ((b ^ p : ℕ) : ℤ)
      from by exact_mod_cast hfinal)
  · -- `e = 1`, so `n = m * p`.
    have he1 : e = 1 := by omega
    have hn_mp : m * p = n := by rw [he1, pow_one, mul_comm] at hn_eq; exact hn_eq
    by_cases hm1 : m = 1
    · -- Subcase 2b: `m = 1`, so `n = p ≥ 3`.
      have hnp : n = p := by rw [← hn_mp, hm1, one_mul]
      rw [hnp]
      have hmul := homogCycl_prime_mul_sub hp a b (by omega)
      have hgeom : (a : ℤ) ^ p - (b : ℤ) ^ p =
          ((a : ℤ) - (b : ℤ)) * ∑ j ∈ Finset.range p, (a : ℤ) ^ j * (b : ℤ) ^ (p - 1 - j) := by
        simpa [mul_comm] using (geom_sum₂_mul (a : ℤ) (b : ℤ) p).symm
      have hab_ne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
      have hPhi_eq : homogCycl p a b =
          ∑ j ∈ Finset.range p, (a : ℤ) ^ j * (b : ℤ) ^ (p - 1 - j) := by
        apply mul_right_cancel₀ hab_ne
        rw [hmul, hgeom, mul_comm]
      rw [hPhi_eq]
      have hsum_ge : ∑ j ∈ Finset.range p, (2 : ℤ) ^ j ≤
          ∑ j ∈ Finset.range p, (a : ℤ) ^ j * (b : ℤ) ^ (p - 1 - j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have ha2 : (2 : ℤ) ≤ (a : ℤ) := by omega
        have hb1 : (1 : ℤ) ≤ (b : ℤ) := by omega
        have h1 : (2 : ℤ) ^ j ≤ (a : ℤ) ^ j := pow_le_pow_left₀ (by norm_num) ha2 j
        have h2 : (1 : ℤ) ≤ (b : ℤ) ^ (p - 1 - j) := one_le_pow₀ hb1
        nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) j]
      have hgeom2 : ∑ j ∈ Finset.range p, (2 : ℤ) ^ j = (2 : ℤ) ^ p - 1 := by
        have := geom_sum_mul (2 : ℤ) p
        linarith
      have hp_lt : (p : ℤ) < (2 : ℤ) ^ p - 1 := by
        have := lt_two_pow_sub_one hp.two_le
        have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
        exact_mod_cast this
      linarith
    · by_cases hm2 : m = 2
      · -- Subcase 2c: `m = 2`, so `n = 2 * p`, `p ≥ 3` odd.
        have hnp : 2 * p = n := by rw [← hn_mp, hm2]
        have hp3 : 3 ≤ p := by
          have := hp.two_le
          have hne2 : p ≠ 2 := fun h => hpm (by rw [h, hm2])
          omega
        by_cases hp3_eq : p = 3
        · -- `n = 6`, `homogCycl 6 a b = a ^ 2 - a * b + b ^ 2`.
          have hn6 : n = 6 := by omega
          rw [hn6, homogCycl_six a b (by omega), hp3_eq]
          have hnot21 : ¬ (a = 2 ∧ b = 1) := fun h => h6 ⟨h.1, h.2, hn6⟩
          have hgt : 3 < (a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 := by
            have hident : (a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 =
                ((a : ℤ) - (b : ℤ)) ^ 2 + (a : ℤ) * (b : ℤ) := by ring
            rw [hident]
            by_cases hb1 : b = 1
            · subst hb1
              have ha3 : 3 ≤ a := by omega
              nlinarith
            · have hb2 : 2 ≤ b := by omega
              nlinarith
          exact_mod_cast hgt
        · -- `p ≥ 5`: `homogCycl (2 * p) a b * (a + b) = a ^ p + b ^ p > p * (a + b)`.
          have hp5 : 5 ≤ p := by
            have : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
            omega
          have hmul := homogCycl_mul_prime_of_not_dvd hp hpm a b (by omega)
          rw [hn_mp, hm2, homogCycl_two a b (by omega), homogCycl_two _ _ (by positivity)] at hmul
          have hap : (2 : ℤ) ^ (p - 1) * (a : ℤ) ≤ (a : ℤ) ^ p := by
            have h1 : (2 : ℤ) ^ (p - 1) ≤ (a : ℤ) ^ (p - 1) :=
              pow_le_pow_left₀ (by norm_num) (by omega : (2 : ℤ) ≤ a) (p - 1)
            calc (2 : ℤ) ^ (p - 1) * (a : ℤ) ≤ (a : ℤ) ^ (p - 1) * (a : ℤ) := by nlinarith
              _ = (a : ℤ) ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
          have h2p : (2 : ℤ) * (p : ℤ) ≤ (2 : ℤ) ^ (p - 1) := by
            exact_mod_cast two_mul_le_two_pow_sub_one hp5
          have hlt : (p : ℤ) * ((a : ℤ) + (b : ℤ)) < (a : ℤ) ^ p + (b : ℤ) ^ p := by
            have hbp_pos : (0 : ℤ) < (b : ℤ) ^ p := by positivity
            nlinarith
          rw [← hmul] at hlt
          nlinarith
      · -- Subcase 2d: `m ≥ 3` and `m ∣ p - 1`, so `p ≥ 5` and `φ(m) ≥ 2`.
        have hm3 : 3 ≤ m := by omega
        have hp5 : 5 ≤ p := by
          have hle : m ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hmdvd
          have h4 : 4 ≤ p := by omega
          have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
          omega
        have htot_m : 2 ≤ m.totient := by
          rw [Nat.totient]
          have hsub : ({1, m - 1} : Finset ℕ) ⊆ (Finset.range m).filter (m.Coprime ·) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [Finset.mem_filter, Finset.mem_range]
            rcases hx with rfl | rfl
            · exact ⟨by omega, Nat.coprime_one_right m⟩
            · refine ⟨by omega, ?_⟩
              have : m = (m - 1) + 1 := by omega
              rw [this]
              exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
          have hcard := Finset.card_le_card hsub
          rwa [Finset.card_pair (by omega : 1 ≠ m - 1)] at hcard
        have hmul := homogCycl_mul_prime_of_not_dvd hp hpm a b (by omega)
        rw [hn_mp] at hmul
        have hmulR : (homogCycl n a b : ℝ) * (homogCycl m a b : ℝ) =
            (homogCycl m ((a ^ p : ℕ) : ℤ) ((b ^ p : ℕ) : ℤ) : ℝ) := by
          exact_mod_cast hmul
        have hlower := sub_pow_totient_lt_homogCycl (a := a ^ p) (b := b ^ p) (n := m)
          (Nat.one_le_pow p b hb) (Nat.pow_lt_pow_left hba hp.ne_zero) (by omega)
        have hupper := homogCycl_lt_add_pow_totient (a := a) (b := b) (n := m) hb hba hm3
        have hPhim_pos : (0 : ℝ) < (homogCycl m a b : ℝ) := by
          have := one_lt_homogCycl hb hba (by omega : 2 ≤ m)
          exact_mod_cast (by omega : (0 : ℤ) < homogCycl m a b)
        -- Show `2 ^ (p - 3) * (a + b) ≤ a ^ p - b ^ p`.
        have hstep : ((2 ^ (p - 3) : ℕ) : ℝ) * ((a + b : ℕ) : ℝ) ≤ ((a ^ p - b ^ p : ℕ) : ℝ) := by
          have hnat : 2 ^ (p - 3) * (a + b) ≤ a ^ p - b ^ p := by
            have h1 : 2 ^ (p - 3) * (a + b) ≤ 2 ^ (p - 3) * (2 * a) := by
              exact Nat.mul_le_mul_left _ (by omega)
            have h2 : 2 ^ (p - 3) * (2 * a) = 2 ^ (p - 2) * a := by
              rw [← mul_assoc, ← pow_succ, show p - 3 + 1 = p - 2 by omega]
            have h3 : 2 ^ (p - 2) * a ≤ a ^ (p - 1) := by
              have hle : 2 ^ (p - 2) ≤ a ^ (p - 2) := Nat.pow_le_pow_left (by omega) (p - 2)
              calc 2 ^ (p - 2) * a ≤ a ^ (p - 2) * a := Nat.mul_le_mul_right a hle
                _ = a ^ (p - 1) := by rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
            have h4 : a ^ (p - 1) ≤ a ^ p - b ^ p := by
              have hle_b : b ^ p ≤ (a - 1) * a ^ (p - 1) := by
                have hbp : b ^ p = b * b ^ (p - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
                rw [hbp]
                exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hba.le (p - 1))
              have hap : a ^ p = a * a ^ (p - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
              rw [hap]
              have hsub_mul : a * a ^ (p - 1) - (a - 1) * a ^ (p - 1) = a ^ (p - 1) := by
                calc a * a ^ (p - 1) - (a - 1) * a ^ (p - 1)
                    = (a - (a - 1)) * a ^ (p - 1) := (Nat.sub_mul _ _ _).symm
                  _ = 1 * a ^ (p - 1) := by congr 1; omega
                  _ = a ^ (p - 1) := one_mul _
              omega
            omega
          exact_mod_cast hnat
        have hpow_le : (((2 ^ (p - 3) : ℕ) : ℝ) ^ m.totient) * (((a + b : ℕ) : ℝ) ^ m.totient) ≤
            (((a ^ p - b ^ p : ℕ) : ℝ) ^ m.totient) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hstep m.totient
        have h2pow : (p : ℝ) < ((2 ^ (p - 3) : ℕ) : ℝ) ^ m.totient := by
          have hnat : p < (2 ^ (p - 3)) ^ m.totient := by
            calc p < 2 ^ (2 * p - 6) := lt_two_pow_two_mul_sub_six hp5
              _ = (2 ^ (p - 3)) ^ 2 := by
                  rw [← pow_mul, show (p - 3) * 2 = 2 * p - 6 by omega]
              _ ≤ (2 ^ (p - 3)) ^ m.totient :=
                  Nat.pow_le_pow_right (by positivity) htot_m
          exact_mod_cast hnat
        have hprod_lt : (p : ℝ) * (homogCycl m a b : ℝ) <
            (homogCycl n a b : ℝ) * (homogCycl m a b : ℝ) := by
          rw [hmulR]
          calc (p : ℝ) * (homogCycl m a b : ℝ)
              < ((2 ^ (p - 3) : ℕ) : ℝ) ^ m.totient * (((a + b : ℕ) : ℝ) ^ m.totient) :=
                mul_lt_mul'' h2pow hupper (by positivity) hPhim_pos.le
            _ ≤ (((a ^ p - b ^ p : ℕ) : ℝ) ^ m.totient) := hpow_le
            _ < (homogCycl m ((a ^ p : ℕ) : ℤ) ((b ^ p : ℕ) : ℤ) : ℝ) := hlower
        have hp_lt_R : (p : ℝ) < (homogCycl n a b : ℝ) :=
          lt_of_mul_lt_mul_right hprod_lt hPhim_pos.le
        exact_mod_cast hp_lt_R

end Zsigmondy

public section

namespace Nat

/-- **Zsigmondy's theorem**: for coprime positive integers `a > b ≥ 1` and `n ≥ 2`, there exists a
prime `p` dividing `a ^ n - b ^ n` that does not divide `a ^ k - b ^ k` for any `1 ≤ k < n`,
except when `n = 2` and `a + b` is a power of `2`, or `(a, b, n) = (2, 1, 6)`. -/
theorem zsigmondy {a b n : ℕ} (hcop : Nat.Coprime a b) (hb : 1 ≤ b) (hba : b < a) (hn : 2 ≤ n)
    (h2 : n = 2 → ¬ ∃ k : ℕ, a + b = 2 ^ k)
    (h6 : ¬ (a = 2 ∧ b = 1 ∧ n = 6)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - b ^ n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ a ^ k - b ^ k := by
  by_cases hn2 : n = 2
  · -- Case `n = 2`: `a + b` is not a power of `2`, so it has an odd prime factor `p`.
    subst hn2
    have hnot_pow2 := h2 rfl
    have hodd_prime : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ a + b := by
      by_contra hall
      push Not at hall
      apply hnot_pow2
      refine ⟨(a + b).factorization 2, ?_⟩
      have hne0 : a + b ≠ 0 := by omega
      have hord := Nat.ordProj_mul_ordCompl_eq_self (a + b) 2
      have hcompl1 : (a + b) / 2 ^ (a + b).factorization 2 = 1 := by
        by_contra hne1
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
        have hq_ne2 : q ≠ 2 := fun h =>
          Nat.not_dvd_ordCompl Nat.prime_two hne0 (h ▸ hq_dvd)
        have hq_ab : q ∣ a + b := hq_dvd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (a + b) 2))
        exact hall q hq_prime hq_ne2 hq_ab
      rw [hcompl1, mul_one] at hord
      exact hord.symm
    obtain ⟨p, hp, hp2, hp_ab⟩ := hodd_prime
    refine ⟨p, hp, ?_, ?_⟩
    · have hsq : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by
        zify [hba.le, Nat.pow_le_pow_left hba.le 2]
        ring
      rw [hsq]
      exact dvd_mul_of_dvd_left hp_ab (a - b)
    · intro k hk1 hk2 hpk
      have hk : k = 1 := by omega
      subst hk
      simp only [pow_one] at hpk
      have h2a : p ∣ 2 * a := by
        have : 2 * a = (a + b) + (a - b) := by omega
        rw [this]
        exact dvd_add hp_ab hpk
      have h2b : p ∣ 2 * b := by
        have : 2 * b = (a + b) - (a - b) := by omega
        rw [this]
        exact Nat.dvd_sub hp_ab hpk
      have hp_not2 : ¬ p ∣ 2 := fun h => hp2 (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
      have hpa : p ∣ a := (hp.dvd_mul.mp h2a).resolve_left hp_not2
      have hpb : p ∣ b := (hp.dvd_mul.mp h2b).resolve_left hp_not2
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  · -- Case `n ≥ 3`.
    have hn3 : 3 ≤ n := by omega
    set Φ : ℤ := Zsigmondy.homogCycl n a b
    have hΦ_gt1 : (1 : ℤ) < Φ := Zsigmondy.one_lt_homogCycl hb hba (by omega)
    set M : ℕ := Φ.natAbs
    have hM_eq : (M : ℤ) = Φ := Int.natAbs_of_nonneg (by omega)
    have hM_gt1 : 1 < M := by omega
    by_contra hno_prim
    push Not at hno_prim
    -- Any prime `p ∣ M` must divide `n`, and `n = p ^ e * m` with `m ∣ p - 1`.
    have hprime_info : ∀ p : ℕ, p.Prime → p ∣ M →
        p ∣ n ∧
        (let e := n.factorization p
         let m := n / p ^ e
         1 ≤ e ∧ ¬ p ∣ m ∧ m ∣ p - 1 ∧ p ^ e * m = n) := by
      intro p hp hpM
      have hpΦ : (p : ℤ) ∣ Φ := hM_eq ▸ Int.natCast_dvd_natCast.mpr hpM
      have : Fact p.Prime := ⟨hp⟩
      have hprim := Zsigmondy.isPrimitiveRoot_of_dvd_homogCycl hcop hb (by omega) hp hpΦ
      dsimp only at hprim
      set e := n.factorization p
      set m := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hn_eq : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
      have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hn_eq; omega)
      have hpn : p ∣ n := by
        by_contra hnot
        have he0 : e = 0 := Nat.factorization_eq_zero_of_not_dvd hnot
        have hmn : m = n := by rw [he0, pow_zero, one_mul] at hn_eq; exact hn_eq
        rw [hmn] at hprim
        have hp_pow : p ∣ a ^ n - b ^ n :=
          (Zsigmondy.nat_dvd_pow_sub_pow_iff hba.le).mpr
            (hpΦ.trans (Zsigmondy.homogCycl_dvd_pow_sub_pow (by omega) a b (by omega)))
        obtain ⟨k, hk1, hkn, hpk⟩ := hno_prim p hp hp_pow
        have hpkZ : (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k :=
          (Zsigmondy.nat_dvd_pow_sub_pow_iff hba.le).mp hpk
        have hpb : ¬ p ∣ b := Zsigmondy.not_dvd_of_coprime_of_dvd_pow_sub_pow hcop hp (by omega)
          (hpΦ.trans (Zsigmondy.homogCycl_dvd_pow_sub_pow (by omega) a b (by omega)))
        have hbZ : (b : ZMod p) ≠ 0 := fun h0 => hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
        have hpow_k : ((a : ZMod p) / (b : ZMod p)) ^ k = 1 := by
          have h0 : (((a : ℤ) ^ k - (b : ℤ) ^ k : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpkZ
          push_cast at h0
          rw [div_pow, div_eq_one_iff_eq (pow_ne_zero k hbZ)]
          exact sub_eq_zero.mp h0
        have hnk : n ∣ k := hprim.dvd_of_pow_eq_one k hpow_k
        have : n ≤ k := Nat.le_of_dvd (by omega) hnk
        omega
      have he1 : 1 ≤ e := by
        by_contra he0
        have : e = 0 := by omega
        rw [this, pow_zero, one_mul] at hn_eq
        exact hpm (hn_eq ▸ hpn)
      have hmdvd : m ∣ p - 1 :=
        Zsigmondy.dvd_prime_sub_one_of_isPrimitiveRoot hp hprim hm_pos
      exact ⟨hpn, he1, hpm, hmdvd, hn_eq⟩
    -- Pick a prime factor `p` of `M`.
    obtain ⟨p, hp, hpM⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    obtain ⟨hpn, he1, hpm, hmdvd, hn_eq⟩ := hprime_info p hp hpM
    -- `p` is the unique prime factor of `M`: any prime `q ∣ M` must equal `p`.
    have huniq : ∀ q : ℕ, q.Prime → q ∣ M → q = p := by
      intro q hq hqM
      by_contra hqp
      obtain ⟨hqn, _, _, hmq_dvd, hnq_eq⟩ := hprime_info q hq hqM
      -- Since `q ≠ p` and `q ∣ n = p ^ e * m`, we have `q ∣ m ∣ p - 1`, so `q < p`.
      have hq_dvd_m : q ∣ n / p ^ (n.factorization p) := by
        rw [← hn_eq] at hqn
        have hcop_qp : Nat.Coprime q (p ^ n.factorization p) :=
          (hq.coprime_iff_not_dvd.mpr fun h =>
            hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)).pow_right _
        exact hcop_qp.dvd_of_dvd_mul_left hqn
      have hq_lt_p : q < p := by
        have : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hq_dvd_m.trans hmdvd)
        omega
      -- Symmetrically, `p < q`, contradiction!
      have hp_dvd_mq : p ∣ n / q ^ (n.factorization q) := by
        rw [← hnq_eq] at hpn
        have hcop_pq : Nat.Coprime p (q ^ n.factorization q) :=
          (hp.coprime_iff_not_dvd.mpr fun h =>
            hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm).pow_right _
        exact hcop_pq.dvd_of_dvd_mul_left hpn
      have hp_lt_q : p < q := by
        have : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (hp_dvd_mq.trans hmq_dvd)
        omega
      omega
    -- Moreover `p ^ 2 ∤ M`, so `M = p`.
    have hnot_sq : ¬ p ^ 2 ∣ M := by
      intro hsq
      have hsqZ : (p : ℤ) ^ 2 ∣ Φ := by
        rw [← hM_eq]
        exact_mod_cast hsq
      have hpΦ : (p : ℤ) ∣ Φ := hM_eq ▸ Int.natCast_dvd_natCast.mpr hpM
      exact Zsigmondy.not_sq_dvd_homogCycl_of_dvd hcop hb hba hn3 hp hpn hpΦ hsqZ
    have hM_eq_p : M = p := by
      obtain ⟨k, hk⟩ := hpM
      have hk1 : k = 1 := by
        by_contra hkne1
        obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hkne1
        have hqM : q ∣ M := hqk.trans ⟨p, by rw [hk, mul_comm]⟩
        have hqp : q = p := huniq q hq hqM
        subst hqp
        apply hnot_sq
        obtain ⟨r, rfl⟩ := hqk
        exact ⟨r, by rw [hk]; ring⟩
      rw [hk, hk1, mul_one]
    -- Contradiction with `p < Φ = M`!
    have hp_lt_Φ := Zsigmondy.prime_lt_homogCycl hb hba hn3 hp he1 hpm hmdvd hn_eq h6
    omega

/-- **Zsigmondy's theorem** (`b = 1` specialization): for integers `a ≥ 2` and `n ≥ 2`, there exists
a prime `p` dividing `a ^ n - 1` that does not divide `a ^ k - 1` for any `1 ≤ k < n`, except when
`n = 2` and `a + 1` is a power of `2`, or `(a, n) = (2, 6)`. -/
theorem zsigmondy_one {a n : ℕ} (ha : 2 ≤ a) (hn : 2 ≤ n)
    (h2 : n = 2 → ¬ ∃ k : ℕ, a + 1 = 2 ^ k)
    (h6 : ¬ (a = 2 ∧ n = 6)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ a ^ k - 1 := by
  simpa only [one_pow] using
    Nat.zsigmondy (a := a) (b := 1) (n := n) (Nat.coprime_one_right a) le_rfl (by omega) hn h2
      (fun h => h6 ⟨h.1, h.2.2⟩)

end Nat

end
