module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

/-!
# Proth's theorem

This file proves Proth's theorem (`Q3771212` in the Xerj Math observatory):

Let `p = k * 2 ^ n + 1` with `0 < k < 2 ^ n` (in particular, any Proth number where `Odd k` and
`k < 2 ^ n`). If there exists `a : ZMod p` such that `a ^ ((p - 1) / 2) = -1`, then `p` is prime.

Main results:

* `Nat.prime_of_proth`: `ZMod p` form for `p = k * 2 ^ n + 1` with `0 < k < 2 ^ n`.
* `Nat.prime_of_proth_int`: `Int.ModEq` form for `p = k * 2 ^ n + 1` with `Odd k` and `k < 2 ^ n`.
* `Nat.prime_iff_exists_pow_eq_neg_one_of_proth`: equivalence characterizing primality of
  `p = k * 2 ^ n + 1` (`0 < k < 2 ^ n`) by the existence of `a : ZMod p` with
  `a ^ ((p - 1) / 2) = -1`.
-/

public section

namespace Nat

/-- **Proth's theorem**: if `p = k * 2 ^ n + 1` with `0 < k < 2 ^ n` and there exists
`a : ZMod p` such that `a ^ ((p - 1) / 2) = -1`, then `p` is prime. -/
theorem prime_of_proth {p k n : ℕ} (hp : p = k * 2 ^ n + 1) (hk : 0 < k) (hkn : k < 2 ^ n)
    {a : ZMod p} (ha : a ^ ((p - 1) / 2) = -1) : p.Prime := by
  have hn_pos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hkn
    omega
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn_pos
  have hp_sub : p - 1 = k * 2 ^ n := by omega
  have h2n_dvd_sub : 2 ^ n ∣ p - 1 := by
    rw [hp_sub]
    exact dvd_mul_left (2 ^ n) k
  have h2_dvd_sub : 2 ∣ p - 1 :=
    dvd_trans (by simpa using Nat.pow_dvd_pow 2 hn_pos) h2n_dvd_sub
  have hhalf_mul : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2_dvd_sub
  have hp_ge3 : 3 ≤ p := by
    have : 1 * 2 ≤ k * 2 ^ n := Nat.mul_le_mul hk h2n_ge2
    omega
  have hhalf_pos : 0 < (p - 1) / 2 := by omega
  by_contra hnotprime
  set q : ℕ := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    have h2_dvd_p : 2 ∣ p := hq2 ▸ hq_dvd
    have h2_dvd_1 : 2 ∣ 1 := by
      have hsub : p = (p - 1) + 1 := by omega
      rw [hsub] at h2_dvd_p
      exact (Nat.dvd_add_right h2_dvd_sub).mp h2_dvd_p
    omega
  have hq_ge3 : 3 ≤ q := by
    have := hq_prime.two_le
    omega
  have : Fact q.Prime := ⟨hq_prime⟩
  let f : ZMod p →+* ZMod q := ZMod.castHom hq_dvd (ZMod q)
  set b : ZMod q := f a
  have hb_half : b ^ ((p - 1) / 2) = -1 := by
    calc
      b ^ ((p - 1) / 2) = f (a ^ ((p - 1) / 2)) := (map_pow f a _).symm
      _ = f (-1) := by rw [ha]
      _ = -1 := by simp
  have hb_full : b ^ (p - 1) = 1 := by
    calc
      b ^ (p - 1) = b ^ (((p - 1) / 2) * 2) := by rw [mul_comm, hhalf_mul]
      _ = (b ^ ((p - 1) / 2)) ^ 2 := pow_mul b _ 2
      _ = (-1) ^ 2 := by rw [hb_half]
      _ = 1 := by ring
  have hneg1_ne_one : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2zero : (2 : ZMod q) = 0 := by
      calc
        (2 : ZMod q) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := sub_self 1
    have hq_dvd_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    have hq_le_2 : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd_2
    omega
  have hb_ne_zero : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow (Nat.ne_of_gt hhalf_pos)] at hb_half
    exact one_ne_zero (neg_eq_zero.mp hb_half.symm)
  have hb_fermat : b ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb_ne_zero
  set d : ℕ := orderOf b
  have hd_dvd_p : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hb_full
  have hd_not_dvd_half : ¬ d ∣ (p - 1) / 2 := by
    intro hd
    have h1 : b ^ ((p - 1) / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    exact hneg1_ne_one (hb_half.symm.trans h1)
  have hd_dvd_q : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one hb_fermat
  obtain ⟨m, hm⟩ := hd_dvd_p
  have h2_not_dvd_m : ¬ 2 ∣ m := by
    rintro ⟨m', rfl⟩
    apply hd_not_dvd_half
    refine ⟨m', ?_⟩
    have : 2 * ((p - 1) / 2) = 2 * (d * m') := by
      rw [hhalf_mul, hm]
      ring
    omega
  have hcop : Nat.Coprime (2 ^ n) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2_not_dvd_m).pow_left n
  have h2n_dvd_d : 2 ^ n ∣ d := hcop.dvd_of_dvd_mul_right (hm ▸ h2n_dvd_sub)
  have h2n_dvd_q : 2 ^ n ∣ q - 1 := dvd_trans h2n_dvd_d hd_dvd_q
  have h2n_le_q : 2 ^ n ≤ q - 1 := Nat.le_of_dvd (by omega) h2n_dvd_q
  have hq_ge : 2 ^ n + 1 ≤ q := by omega
  have hq_sq_le : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnotprime
  have hp_lt_qsq : p < q ^ 2 := by
    calc
      p = k * 2 ^ n + 1 := hp
      _ < 2 ^ n * 2 ^ n + 1 := by
        have := Nat.mul_lt_mul_of_pos_right hkn (by positivity : 0 < 2 ^ n)
        omega
      _ < (2 ^ n + 1) ^ 2 := by
        have : (2 ^ n + 1) ^ 2 = 2 ^ n * 2 ^ n + 2 * 2 ^ n + 1 := by ring
        omega
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
  omega

/-- **Proth's theorem** (`Int.ModEq` form): for a Proth number `p = k * 2 ^ n + 1` with `Odd k`
and `k < 2 ^ n`, if `a ^ ((p - 1) / 2) ≡ -1 [ZMOD p]` for some integer `a`, then `p` is prime. -/
theorem prime_of_proth_int {p k n : ℕ} (hp : p = k * 2 ^ n + 1) (hk : Odd k) (hkn : k < 2 ^ n)
    {a : ℤ} (ha : a ^ ((p - 1) / 2) ≡ -1 [ZMOD p]) : p.Prime := by
  have ha' : (a : ZMod p) ^ ((p - 1) / 2) = -1 := by
    rw [← Int.cast_pow]
    simpa [Int.cast_neg, Int.cast_one] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr ha
  exact prime_of_proth hp hk.pos hkn ha'

/-- **Proth's theorem** (iff form): for `p = k * 2 ^ n + 1` with `0 < k < 2 ^ n`, `p` is prime if
and only if there exists `a : ZMod p` such that `a ^ ((p - 1) / 2) = -1`. -/
theorem prime_iff_exists_pow_eq_neg_one_of_proth {p k n : ℕ} (hp : p = k * 2 ^ n + 1)
    (hk : 0 < k) (hkn : k < 2 ^ n) :
    p.Prime ↔ ∃ a : ZMod p, a ^ ((p - 1) / 2) = -1 := by
  refine ⟨fun hp_prime => ?_, fun ⟨a, ha⟩ => prime_of_proth hp hk hkn ha⟩
  have hn_pos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hkn
    omega
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn_pos
  have hp_ne2 : p ≠ 2 := by
    have : 1 * 2 ≤ k * 2 ^ n := Nat.mul_le_mul hk h2n_ge2
    omega
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    exact hp_ne2)
  refine ⟨a, ?_⟩
  have hleg : legendreSym p a.val = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    simpa [ZMod.natCast_zmod_val] using ha
  have heuler := legendreSym.eq_pow p a.val
  rw [hleg, Int.cast_neg, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] at heuler
  have hdiv : (p - 1) / 2 = p / 2 := by
    have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp_ne2
    omega
  rw [hdiv]
  exact heuler.symm

end Nat

end
