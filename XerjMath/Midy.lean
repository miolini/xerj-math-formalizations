module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Midy's Theorem

This file proves Midy's theorem (`Q856158` in the Xerj Math observatory / Mathlib 1000+ list)
on the repeating base-`b` expansion of fractions `a / p` (and its composite-modulus
generalization):

If `p` is prime, `2 ≤ b`, `1 ≤ a < p`, and the multiplicative order of `(b : ZMod p)` is `2 * k`
(or more generally `p ∣ b ^ (2 * k) - 1` and `¬ p ∣ b ^ k - 1`, or for any composite modulus `n`
with `n ∣ b ^ k + 1`), then letting `N = a * (b ^ (2 * k) - 1) / p` be the `2 * k`-digit repeating
block, its upper and lower `k`-digit halves `q₁ = N / b ^ k` and `q₂ = N % b ^ k` satisfy:
* `q₁ + q₂ = b ^ k - 1`
* for every digit position `i < k`, `(q₁ / b ^ i) % b + (q₂ / b ^ i) % b = b - 1`.

## Main results

* `Nat.midy_of_dvd_add_one`: composite-modulus generalization (`n ∣ b ^ k + 1`).
* `Nat.midy_of_dvd_sub_one`: prime-modulus form (`p ∣ b ^ (2 * k) - 1` and `¬ p ∣ b ^ k - 1`).
* `Nat.midy`: prime-modulus form via `orderOf (b : ZMod p) = 2 * k`.
* `Nat.midy_base_ten`: base-10 specialization (`q₁ + q₂ = 10 ^ k - 1`).
* `Nat.midy_digits`: digit-by-digit form (`(q₁ / b ^ i) % b + (q₂ / b ^ i) % b = b - 1`).
-/

namespace Midy

private lemma pow_two_mul_sub_one (b k : ℕ) (hb : 1 ≤ b) :
    b ^ (2 * k) - 1 = (b ^ k - 1) * (b ^ k + 1) := by
  have hbk : 1 ≤ b ^ k := Nat.one_le_pow k b hb
  zify [hbk, show 1 ≤ b ^ (2 * k) from Nat.one_le_pow (2 * k) b hb]
  rw [pow_mul']
  ring

private lemma digit_sum_of_add_eq_pow_sub_one {b : ℕ} (hb : 2 ≤ b) :
    ∀ (k x y : ℕ), x + y = b ^ k - 1 → ∀ i < k,
      (x / b ^ i) % b + (y / b ^ i) % b = b - 1 := by
  intro k
  induction k with
  | zero =>
    intro x y _ i hi
    omega
  | succ m ih =>
    intro x y hxy i hi
    have hbm : 1 ≤ b ^ m := Nat.one_le_pow m b (by omega)
    have hmod_lt_x : x % b < b := Nat.mod_lt x (by omega)
    have hmod_lt_y : y % b < b := Nat.mod_lt y (by omega)
    have hdiv_x : x = b * (x / b) + x % b := (Nat.div_add_mod x b).symm
    have hdiv_y : y = b * (y / b) + y % b := (Nat.div_add_mod y b).symm
    have hpow : b ^ (m + 1) - 1 = b * (b ^ m - 1) + (b - 1) := by
      rw [pow_succ']
      zify [hbm, show 1 ≤ b from by omega, show 1 ≤ b * b ^ m from Nat.mul_pos (by omega) hbm]
      ring
    have hsum_mod : x % b + y % b = b - 1 := by
      have h1 : b * (x / b + y / b) + (x % b + y % b) = b * (b ^ m - 1) + (b - 1) := by
        linarith
      have hmod := congrArg (· % b) h1
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b - 1 < b)] at hmod
      by_cases hlt : x % b + y % b < b
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        exact hmod
      · have hsub : (x % b + y % b) % b = x % b + y % b - b := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hsum_div : x / b + y / b = b ^ m - 1 := by
      have h1 : b * (x / b + y / b) + (x % b + y % b) = b * (b ^ m - 1) + (b - 1) := by
        linarith
      have h2 : b * (x / b + y / b) = b * (b ^ m - 1) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) h2
    cases i with
    | zero =>
      simpa using hsum_mod
    | succ j =>
      have hj : j < m := Nat.lt_of_succ_lt_succ hi
      have hdx : x / b ^ (j + 1) = (x / b) / b ^ j := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      have hdy : y / b ^ (j + 1) = (y / b) / b ^ j := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hdx, hdy]
      exact ih (x / b) (y / b) hsum_div j hj

end Midy

public section

namespace Nat

/-- **Midy's theorem (composite-modulus generalization)**: if `2 ≤ b`, `1 ≤ k`, `1 ≤ a < n`, and
`n ∣ b ^ k + 1`, then letting `N = a * (b ^ (2 * k) - 1) / n`, the upper and lower `k`-digit
halves of `N` in base `b` sum to `b ^ k - 1`. -/
theorem midy_of_dvd_add_one {n b k a : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (ha1 : 1 ≤ a) (han : a < n) (hdvd : n ∣ b ^ k + 1) :
    let N := a * (b ^ (2 * k) - 1) / n
    N / b ^ k + N % b ^ k = b ^ k - 1 := by
  intro N
  set B := b ^ k
  have hB2 : 2 ≤ B := by
    calc
      2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
  have hn_pos : 0 < n := by omega
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  have hN_eq : N = a * (B - 1) * m := by
    dsimp only [N]
    rw [Midy.pow_two_mul_sub_one b k (by omega)]
    change a * ((B - 1) * (B + 1)) / n = a * (B - 1) * m
    rw [hm, show a * ((B - 1) * (n * m)) = n * (a * (B - 1) * m) by ring,
      Nat.mul_div_cancel_left _ hn_pos]
  have ham_ge : 1 ≤ a * m := Nat.mul_pos ha1 hm_pos
  have ham_le : a * m ≤ B := by
    have h1 : a * m + m ≤ n * m := by
      have : (a + 1) * m ≤ n * m := Nat.mul_le_mul_right m han
      linarith
    omega
  rcases eq_or_lt_of_le ham_le with ham_eq | ham_lt
  · have hN_mul : N = (B - 1) * B := by
      rw [hN_eq, show a * (B - 1) * m = (B - 1) * (a * m) by ring, ham_eq]
    rw [hN_mul, Nat.mul_div_cancel _ (by omega : 0 < B), Nat.mul_mod_left, add_zero]
  · have hN_decomp : N = (B - a * m) + B * (a * m - 1) := by
      rw [hN_eq]
      zify [show 1 ≤ B from by omega, ham_le, ham_ge]
      ring
    have hrem_lt : B - a * m < B := by omega
    rw [hN_decomp, Nat.add_mul_div_left _ _ (by omega : 0 < B), Nat.div_eq_of_lt hrem_lt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    omega

/-- **Midy's theorem (divisibility form)**: if `p` is prime, `2 ≤ b`, `1 ≤ k`, `1 ≤ a < p`,
`p ∣ b ^ (2 * k) - 1`, and `¬ p ∣ b ^ k - 1`, then letting `N = a * (b ^ (2 * k) - 1) / p`,
`N / b ^ k + N % b ^ k = b ^ k - 1`. -/
theorem midy_of_dvd_sub_one {p b k a : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (ha1 : 1 ≤ a) (hap : a < p) (hdvd : p ∣ b ^ (2 * k) - 1) (hndvd : ¬ p ∣ b ^ k - 1) :
    let N := a * (b ^ (2 * k) - 1) / p
    N / b ^ k + N % b ^ k = b ^ k - 1 := by
  rw [Midy.pow_two_mul_sub_one b k (by omega)] at hdvd
  have hdvd_add : p ∣ b ^ k + 1 := (hp.dvd_mul.mp hdvd).resolve_left hndvd
  exact midy_of_dvd_add_one hb hk ha1 hap hdvd_add

/-- **Midy's theorem (multiplicative order form)**: if `p` is prime, `2 ≤ b`, `1 ≤ k`,
`1 ≤ a < p`, and the multiplicative order of `(b : ZMod p)` is `2 * k`, then letting
`N = a * (b ^ (2 * k) - 1) / p`, `N / b ^ k + N % b ^ k = b ^ k - 1`. -/
theorem midy {p b k a : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (ha1 : 1 ≤ a) (hap : a < p) (hord : orderOf (b : ZMod p) = 2 * k) :
    let N := a * (b ^ (2 * k) - 1) / p
    N / b ^ k + N % b ^ k = b ^ k - 1 := by
  have hpow2 : (b : ZMod p) ^ (2 * k) = 1 := by
    rw [← hord, pow_orderOf_eq_one]
  have hdvd : p ∣ b ^ (2 * k) - 1 := by
    have hz : ((b ^ (2 * k) - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_pow (2 * k) b (by omega)), Nat.cast_pow, Nat.cast_one, hpow2,
        sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hndvd : ¬ p ∣ b ^ k - 1 := by
    intro h
    have hz : ((b ^ k - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_sub (Nat.one_le_pow k b (by omega)), Nat.cast_pow, Nat.cast_one,
      sub_eq_zero] at hz
    have hle : orderOf (b : ZMod p) ≤ k := orderOf_le_of_pow_eq_one (by omega) hz
    omega
  exact midy_of_dvd_sub_one hp hb hk ha1 hap hdvd hndvd

/-- **Midy's theorem (base-10 specialization)**: for prime `p`, `1 ≤ a < p`, and `1 ≤ k` with
`orderOf (10 : ZMod p) = 2 * k`, the two `k`-digit halves of the repeating decimal block of `a / p`
sum to `10 ^ k - 1` (all `9`s). -/
theorem midy_base_ten {p k a : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (ha1 : 1 ≤ a) (hap : a < p) (hord : orderOf (10 : ZMod p) = 2 * k) :
    let N := a * (10 ^ (2 * k) - 1) / p
    N / 10 ^ k + N % 10 ^ k = 10 ^ k - 1 :=
  midy hp (by omega) hk ha1 hap hord

/-- **Midy's theorem (digit-by-digit form)**: under the hypotheses of `Nat.midy`, for every
digit position `i < k`, the `i`-th base-`b` digits of the two halves sum to `b - 1`. -/
theorem midy_digits {p b k a : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (ha1 : 1 ≤ a) (hap : a < p) (hord : orderOf (b : ZMod p) = 2 * k) :
    let N := a * (b ^ (2 * k) - 1) / p
    ∀ i < k, ((N / b ^ k) / b ^ i) % b + ((N % b ^ k) / b ^ i) % b = b - 1 :=
  Midy.digit_sum_of_add_eq_pow_sub_one hb k _ _ (midy hp hb hk ha1 hap hord)

end Nat

end
