module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Abel's binomial theorem

This file proves Abel's binomial theorem (`Q268031` in the Xerj Math observatory / Mathlib 1000+
list) over an arbitrary commutative ring `R`:

* `Combinatorics.abel_binomial`:
  `(x + y) ^ n = y ^ n + ∑ k ∈ Finset.Icc 1 n, (n.choose k : R) * x * (x + k * z) ^ (k - 1) * (y - k * z) ^ (n - k)`
* `Combinatorics.abel_binomial_add`:
  `(x + y + n * z) ^ n = (y + n * z) ^ n + ∑ k ∈ Finset.Icc 1 n, (n.choose k : R) * x * (x + k * z) ^ (k - 1) * (y + ((n - k : ℕ) : R) * z) ^ (n - k)`
* `Combinatorics.abel_binomial_zpow`: field form with `zpow` when `x ≠ 0`.
-/

open Finset Polynomial

namespace AbelBinomial

private lemma alternating_sum_choose_succ {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), (-1 : R) ^ k * ((n + 1).choose k : R) * f k =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (f k - f (k + 1)) := by
  have hsplit :
      ∑ k ∈ Finset.range (n + 2), (-1 : R) ^ k * ((n + 1).choose k : R) * f k =
        f 0 +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (k + 1) * ((n.choose k : R) + (n.choose (k + 1) : R)) * f (k + 1) := by
    rw [Finset.sum_range_succ']
    simp [Nat.choose_succ_succ, add_comm]
  rw [hsplit]
  have h1 :
      ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ (k + 1) * ((n.choose k : R) + (n.choose (k + 1) : R)) * f (k + 1) =
        (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k + 1) * (n.choose k : R) * f (k + 1)) +
          ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k + 1) * (n.choose (k + 1) : R) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 :
      f 0 + ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k + 1) * (n.choose (k + 1) : R) * f (k + 1) =
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * f k := by
    have hlast : (-1 : R) ^ (n + 1) * (n.choose (n + 1) : R) * f (n + 1) = 0 := by
      simp
    calc
      f 0 + ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k + 1) * (n.choose (k + 1) : R) * f (k + 1)
        = ∑ k ∈ Finset.range (n + 2), (-1 : R) ^ k * (n.choose k : R) * f k := by
            symm
            rw [Finset.sum_range_succ']
            simp [add_comm]
      _ = (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * f k) +
            (-1 : R) ^ (n + 1) * (n.choose (n + 1) : R) * f (n + 1) := by
            rw [Finset.sum_range_succ]
      _ = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * f k := by
            rw [hlast, add_zero]
  rw [h1, add_left_comm, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma alternating_sum_choose_mul_pow_eq_zero {R : Type*} [CommRing R] (x z : R) :
    ∀ {n m : ℕ}, m < n →
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (x + k * z) ^ m = 0
  | 0, _, hm => by omega
  | n + 1, m, hm => by
    rw [alternating_sum_choose_succ (fun k => (x + k * z) ^ m) n]
    have hdiff : ∀ k : ℕ,
        (x + (k : R) * z) ^ m - (x + ((k + 1 : ℕ) : R) * z) ^ m =
          -∑ j ∈ Finset.range m, (x + (k : R) * z) ^ j * z ^ (m - j) * (m.choose j : R) := by
      intro k
      have hadd : x + ((k + 1 : ℕ) : R) * z = (x + (k : R) * z) + z := by
        push_cast
        ring
      rw [hadd, add_pow (x + (k : R) * z) z m, Finset.sum_range_succ]
      simp
    simp_rw [hdiff, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [neg_eq_zero, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hfactor :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k * (n.choose k : R) *
              ((x + (k : R) * z) ^ j * z ^ (m - j) * (m.choose j : R)) =
          (∑ k ∈ Finset.range (n + 1),
              (-1 : R) ^ k * (n.choose k : R) * (x + (k : R) * z) ^ j) *
            (z ^ (m - j) * (m.choose j : R)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor, alternating_sum_choose_mul_pow_eq_zero x z (by omega), zero_mul]

private lemma poly_eq_of_derivative_eq_of_eval_eq {S : Type*} [CommRing S]
    [NoZeroSMulDivisors ℕ S] {p q : S[X]} (hder : derivative p = derivative q) {a : S}
    (heval : p.eval a = q.eval a) :
    p = q := by
  have hsub_der : derivative (p - q) = 0 := by
    rw [derivative_sub, hder, sub_self]
  have hC : p - q = C ((p - q).coeff 0) := by
    ext k
    cases k with
    | zero => simp
    | succ k =>
      have hk := congrArg (fun r => r.coeff k) hsub_der
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_add_one,
        ← nsmul_eq_mul'] at hk
      have h0 : (p - q).coeff (k + 1) = 0 :=
        (smul_eq_zero.mp hk).resolve_left (Nat.succ_ne_zero k)
      rw [Polynomial.coeff_C_succ, h0]
  have hc0 : (p - q).coeff 0 = 0 := by
    have := congrArg (Polynomial.eval a) hC
    simpa [Polynomial.eval_sub, heval] using this.symm
  rw [hc0, map_zero] at hC
  exact sub_eq_zero.mp hC

private lemma choose_mul_sub_eq (n k : ℕ) :
    (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
  rw [← Nat.choose_mul_succ_eq n k, mul_comm]

private lemma neg_one_pow_sub {S : Type*} [CommRing S] {n k : ℕ} (hk : k ≤ n) :
    (-1 : S) ^ (n - k) = (-1 : S) ^ n * (-1 : S) ^ k := by
  have h1 : (-1 : S) ^ (n - k) * (-1 : S) ^ k = (-1 : S) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  calc
    (-1 : S) ^ (n - k) = (-1 : S) ^ (n - k) * ((-1 : S) ^ k * (-1 : S) ^ k) := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = ((-1 : S) ^ (n - k) * (-1 : S) ^ k) * (-1 : S) ^ k := by ring
    _ = (-1 : S) ^ n * (-1 : S) ^ k := by rw [h1]

private lemma abel_binomial_poly {S : Type*} [CommRing S] [NoZeroSMulDivisors ℕ S] (x z : S) :
    ∀ n : ℕ, (C x + X) ^ n =
      X ^ n + ∑ k ∈ Finset.Icc 1 n,
        ((n.choose k : ℕ) : S[X]) * C x * C (x + (k : S) * z) ^ (k - 1) *
          (X - C ((k : S) * z)) ^ (n - k)
  | 0 => by simp
  | n + 1 => by
    have ih := abel_binomial_poly x z n
    refine poly_eq_of_derivative_eq_of_eval_eq ?_ (a := -x) ?_
    · -- Derivatives match
      have hder_lhs : derivative ((C x + X) ^ (n + 1)) = ((n + 1 : ℕ) : S[X]) * (C x + X) ^ n := by
        rw [derivative_pow]
        simp [derivative_add, derivative_C, derivative_X]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      have hder_rhs :
          derivative (X ^ (n + 1) + ∑ k ∈ Finset.Icc 1 (n + 1),
            (((n + 1).choose k : ℕ) : S[X]) * C x * C (x + (k : S) * z) ^ (k - 1) *
              (X - C ((k : S) * z)) ^ (n + 1 - k)) =
            ((n + 1 : ℕ) : S[X]) *
              (X ^ n + ∑ k ∈ Finset.Icc 1 n,
                ((n.choose k : ℕ) : S[X]) * C x * C (x + (k : S) * z) ^ (k - 1) *
                  (X - C ((k : S) * z)) ^ (n - k)) := by
        rw [hIcc, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, mul_one]
        rw [derivative_add, derivative_add, derivative_X_pow]
        have hconst :
            derivative ((((n + 1).choose (n + 1) : ℕ) : S[X]) * C x *
              C (x + ((n + 1 : ℕ) : S) * z) ^ (n + 1 - 1)) = 0 := by
          rw [← map_natCast C, ← map_pow, ← map_mul, ← map_mul, derivative_C]
        rw [hconst, zero_add, map_sum, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        have hconst_k :
            derivative ((((n + 1).choose k : ℕ) : S[X]) * C x *
              C (x + (k : S) * z) ^ (k - 1)) = 0 := by
          rw [← map_natCast C, ← map_pow, ← map_mul, ← map_mul, derivative_C]
        rw [derivative_mul, hconst_k, zero_mul, zero_add, derivative_pow]
        simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
        have hsub : n + 1 - k - 1 = n - k := by omega
        rw [hsub]
        have hch :
            (((n + 1).choose k : ℕ) : S[X]) * ((n + 1 - k : ℕ) : S[X]) =
              ((n + 1 : ℕ) : S[X]) * ((n.choose k : ℕ) : S[X]) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, choose_mul_sub_eq n k]
        calc
          (((n + 1).choose k : ℕ) : S[X]) * C x * C (x + (k : S) * z) ^ (k - 1) *
              (((n + 1 - k : ℕ) : S[X]) * (X - C ((k : S) * z)) ^ (n - k))
            = ((((n + 1).choose k : ℕ) : S[X]) * ((n + 1 - k : ℕ) : S[X])) *
                (C x * C (x + (k : S) * z) ^ (k - 1) * (X - C ((k : S) * z)) ^ (n - k)) := by
                ring
          _ = (((n + 1 : ℕ) : S[X]) * ((n.choose k : ℕ) : S[X])) *
                (C x * C (x + (k : S) * z) ^ (k - 1) * (X - C ((k : S) * z)) ^ (n - k)) := by
                rw [hch]
          _ = ((n + 1 : ℕ) : S[X]) *
                (((n.choose k : ℕ) : S[X]) * C x * C (x + (k : S) * z) ^ (k - 1) *
                  (X - C ((k : S) * z)) ^ (n - k)) := by
                ring
      rw [hder_lhs, hder_rhs, ih]
    · -- Evaluations at -x match (both are 0)
      have heval_lhs : ((C x + X) ^ (n + 1)).eval (-x) = 0 := by
        simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      rw [heval_lhs]
      symm
      rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        show Polynomial.eval (-x) (∑ k ∈ Finset.Icc 1 (n + 1),
          (((n + 1).choose k : ℕ) : S[X]) * C x * C (x + (k : S) * z) ^ (k - 1) *
            (X - C ((k : S) * z)) ^ (n + 1 - k)) =
          ∑ k ∈ Finset.Icc 1 (n + 1), Polynomial.eval (-x)
            ((((n + 1).choose k : ℕ) : S[X]) * C x * C (x + (k : S) * z) ^ (k - 1) *
              (X - C ((k : S) * z)) ^ (n + 1 - k)) from
          map_sum (Polynomial.evalRingHom (-x)) _ _]
      have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
          Polynomial.eval (-x)
            ((((n + 1).choose k : ℕ) : S[X]) * C x * C (x + (k : S) * z) ^ (k - 1) *
              (X - C ((k : S) * z)) ^ (n + 1 - k)) =
            (-1 : S) ^ (n + 1) * x *
              ((-1 : S) ^ k * (((n + 1).choose k : ℕ) : S) * (x + (k : S) * z) ^ n) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_natCast]
        have hneg : -x - (k : S) * z = (-1 : S) * (x + (k : S) * z) := by ring
        rw [hneg, mul_pow, neg_one_pow_sub hk.2]
        have hpow : (x + (k : S) * z) ^ (k - 1) * (x + (k : S) * z) ^ (n + 1 - k) =
            (x + (k : S) * z) ^ n := by
          rw [← pow_add, show (k - 1) + (n + 1 - k) = n by omega]
        calc
          (((n + 1).choose k : ℕ) : S) * x * (x + (k : S) * z) ^ (k - 1) *
              ((-1 : S) ^ (n + 1) * (-1 : S) ^ k * (x + (k : S) * z) ^ (n + 1 - k))
            = (-1 : S) ^ (n + 1) * x * ((-1 : S) ^ k * (((n + 1).choose k : ℕ) : S) *
                ((x + (k : S) * z) ^ (k - 1) * (x + (k : S) * z) ^ (n + 1 - k))) := by ring
          _ = (-1 : S) ^ (n + 1) * x *
                ((-1 : S) ^ k * (((n + 1).choose k : ℕ) : S) * (x + (k : S) * z) ^ n) := by
                rw [hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have h0 : (-x) ^ (n + 1) = (-1 : S) ^ (n + 1) * x *
          ((-1 : S) ^ 0 * (((n + 1).choose 0 : ℕ) : S) * (x + ((0 : ℕ) : S) * z) ^ n) := by
        rw [show -x = (-1 : S) * x by ring, mul_pow]
        simp [pow_succ']
        ring
      rw [h0, ← mul_add]
      have hrange :
          (-1 : S) ^ 0 * (((n + 1).choose 0 : ℕ) : S) * (x + ((0 : ℕ) : S) * z) ^ n +
            ∑ k ∈ Finset.Icc 1 (n + 1),
              (-1 : S) ^ k * (((n + 1).choose k : ℕ) : S) * (x + (k : S) * z) ^ n =
            ∑ k ∈ Finset.range (n + 2),
              (-1 : S) ^ k * (((n + 1).choose k : ℕ) : S) * (x + (k : S) * z) ^ n := by
        have hsplit : Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
      rw [hrange, alternating_sum_choose_mul_pow_eq_zero x z (Nat.lt_succ_self n), mul_zero]

end AbelBinomial

public section

namespace Combinatorics

/-- **Abel's binomial theorem**: for any elements `x, y, z` of a commutative ring `R` and any
`n : ℕ`,
`(x + y) ^ n = y ^ n + ∑ k ∈ Finset.Icc 1 n, (n.choose k : R) * x * (x + k * z) ^ (k - 1) * (y - k * z) ^ (n - k)`. -/
theorem abel_binomial {R : Type*} [CommRing R] (x y z : R) (n : ℕ) :
    (x + y) ^ n = y ^ n + ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : R) * x * (x + k * z) ^ (k - 1) * (y - k * z) ^ (n - k) := by
  let f₁ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) x
  let f₂ : (ℤ[X])[X] →+* R := Polynomial.eval₂RingHom f₁ z
  let f₃ : ((ℤ[X])[X])[X] →+* R := Polynomial.eval₂RingHom f₂ y
  have hf₃X : f₃ X = y := Polynomial.eval₂_X _ _
  have hf₃CX : f₃ (C X) = z := by
    change Polynomial.eval₂ f₂ y (C X) = z
    rw [Polynomial.eval₂_C]
    exact Polynomial.eval₂_X _ _
  have hf₃CCX : f₃ (C (C X)) = x := by
    change Polynomial.eval₂ f₂ y (C (C X)) = x
    rw [Polynomial.eval₂_C]
    change Polynomial.eval₂ f₁ z (C X) = x
    rw [Polynomial.eval₂_C]
    exact Polynomial.eval₂_X _ _
  have h := congrArg f₃ (AbelBinomial.abel_binomial_poly (S := (ℤ[X])[X]) (C X) X n)
  simpa only [map_pow, map_add, map_sum, map_mul, map_sub, map_natCast,
    hf₃X, hf₃CX, hf₃CCX] using h

/-- **Abel's binomial theorem** (symmetric shifted form):
`(x + y + n * z) ^ n = (y + n * z) ^ n + ∑ k ∈ Finset.Icc 1 n, (n.choose k : R) * x * (x + k * z) ^ (k - 1) * (y + (n - k : ℕ) * z) ^ (n - k)`. -/
theorem abel_binomial_add {R : Type*} [CommRing R] (x y z : R) (n : ℕ) :
    (x + y + n * z) ^ n = (y + n * z) ^ n + ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : R) * x * (x + k * z) ^ (k - 1) * (y + ((n - k : ℕ) : R) * z) ^ (n - k) := by
  have h := abel_binomial x (y + n * z) z n
  rw [show x + (y + n * z) = x + y + n * z by ring] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hsub : y + (n : R) * z - (k : R) * z = y + ((n - k : ℕ) : R) * z := by
    rw [Nat.cast_sub hk.2]
    ring
  rw [hsub]

/-- **Abel's binomial theorem** (field `zpow` form): over a field `K` with `x ≠ 0`,
`(x + y) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * x * (x + k * z) ^ ((k : ℤ) - 1) * (y - k * z) ^ (n - k)`. -/
theorem abel_binomial_zpow {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (y z : K) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : K) * x * (x + k * z) ^ ((k : ℤ) - 1) * (y - k * z) ^ (n - k) := by
  rw [abel_binomial x y z n]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  congr 1
  · simp [hx]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk_int : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
    rw [hk_int, zpow_natCast]

end Combinatorics

end
