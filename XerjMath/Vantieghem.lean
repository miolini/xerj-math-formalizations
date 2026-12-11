module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Vantieghem's theorem

This file proves Vantieghem's theorem (`Q2226807` in the Xerj Math observatory):

For every natural number `n ≥ 3`, `n` is prime if and only if
`∏ d ∈ Finset.Ico 1 n, (2 ^ d - 1) ≡ n [MOD 2 ^ n - 1]`.

More generally, for every `n ≥ 2` (including `n = 2`), `n` is prime if and only if
`∏ d ∈ Finset.Ico 1 n, ((2 ^ d - 1 : ℤ)) ≡ (-1) ^ (n - 1) * n [ZMOD (2 ^ n - 1 : ℕ)]`.

Main results:

* `Nat.prime_iff_prod_two_pow_sub_one_modEq`: `Nat.ModEq` form for `3 ≤ n`.
* `Nat.prime_iff_prod_two_pow_sub_one_zmod`: `ZMod (2 ^ n - 1)` form for `3 ≤ n`.
* `Nat.prime_iff_prod_two_pow_sub_one_intModEq`: `Int.ModEq` form for all `2 ≤ n`.
-/

open Finset Polynomial

namespace Vantieghem

private lemma X_pow_sub_one_eq_prod {n : ℕ} (hn : 0 < n) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    (X ^ n - 1 : ℂ[X]) = ∏ k ∈ Finset.range n, (X - C (ω ^ k)) := by
  have hmonic_lhs : (X ^ n - 1 : ℂ[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hn)
  have hmonic_rhs : (∏ k ∈ Finset.range n, (X - C (ω ^ k))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
  have hdeg_lhs : (X ^ n - 1 : ℂ[X]).natDegree = n := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : ℂ))
  have hdeg_rhs : (∏ k ∈ Finset.range n, (X - C (ω ^ k))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hdvd : (∏ k ∈ Finset.range n, (X - C (ω ^ k))) ∣ (X ^ n - 1 : ℂ[X]) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      have hne : ω ^ i ≠ ω ^ j := fun h => hij (hω.injOn_pow hi hj h)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro k _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hmonic_lhs.ne_zero hq
  have hdeg_q : q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [hdeg_lhs, Polynomial.natDegree_mul hmonic_rhs.ne_zero hq_ne, hdeg_rhs] at hdeg
    omega
  have hq_lead : q.leadingCoeff = 1 := by
    have hlead := congrArg Polynomial.leadingCoeff hq
    rw [hmonic_lhs.leadingCoeff, Polynomial.leadingCoeff_mul, hmonic_rhs.leadingCoeff, one_mul] at hlead
    exact hlead.symm
  have hq_eq_one : q = 1 := by
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hdeg_q
    rw [hqC, Polynomial.leadingCoeff_C] at hq_lead
    rw [hqC, hq_lead, map_one]
  rw [hq, hq_eq_one, mul_one]

private lemma geom_sum_X_eq_prod {n : ℕ} (hn : 0 < n) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    (∑ k ∈ Finset.range n, (X : ℂ[X]) ^ k) = ∏ k ∈ Finset.Ico 1 n, (X - C (ω ^ k)) := by
  have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hmul : (X - 1 : ℂ[X]) * (∑ k ∈ Finset.range n, X ^ k) =
      (X - 1 : ℂ[X]) * ∏ k ∈ Finset.Ico 1 n, (X - C (ω ^ k)) := by
    calc
      (X - 1 : ℂ[X]) * (∑ k ∈ Finset.range n, X ^ k) = X ^ n - 1 := by
        rw [mul_comm, geom_sum_mul]
      _ = ∏ k ∈ Finset.range n, (X - C (ω ^ k)) := X_pow_sub_one_eq_prod hn hω
      _ = (X - 1 : ℂ[X]) * ∏ k ∈ Finset.Ico 1 n, (X - C (ω ^ k)) := by
        rw [hsplit, Finset.prod_insert (by simp), pow_zero, map_one]
  have hX1 : (X - 1 : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  exact mul_left_cancel₀ hX1 hmul

private lemma prod_pow_sub_one_eq_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    ∏ d ∈ Finset.Ico 1 n, (ω ^ d - 1) = (-1 : ℂ) ^ (n - 1) * n := by
  have heval := congrArg (Polynomial.evalRingHom (1 : ℂ)) (geom_sum_X_eq_prod hn hω)
  simp only [map_sum, map_prod, map_pow, map_sub, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at heval
  have hneg : ∏ d ∈ Finset.Ico 1 n, (ω ^ d - 1) =
      ∏ d ∈ Finset.Ico 1 n, ((-1 : ℂ) * (1 - ω ^ d)) := by
    refine Finset.prod_congr rfl fun d _ => ?_
    ring
  rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← heval]

private lemma monic_geom_sum_X {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Finset.range n, (X : ℤ[X]) ^ k).Monic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Finset.sum_range_succ, add_comm]
  have hdeg : (∑ k ∈ Finset.range m, (X : ℤ[X]) ^ k).degree < ((X : ℤ[X]) ^ m).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hk
  exact (Polynomial.monic_X_pow m).add_of_left hdeg

private lemma prod_two_pow_sub_one_intModEq_of_prime {n : ℕ} (hn : n.Prime) :
    (∏ d ∈ Finset.Ico 1 n, ((2 ^ d - 1 : ℤ))) ≡ (-1) ^ (n - 1) * (n : ℤ) [ZMOD (2 ^ n - 1 : ℕ)] := by
  set Q : ℤ[X] := ∑ k ∈ Finset.range n, X ^ k
  set P : ℤ[X] := (∏ d ∈ Finset.Ico 1 n, (X ^ d - 1)) - C ((-1 : ℤ) ^ (n - 1) * n)
  have hQ_monic : Q.Monic := monic_geom_sum_X hn.pos
  set i : ℤ →+* ℂ := Int.castRingHom ℂ
  have hi_inj : Function.Injective i := Int.cast_injective
  have hQ_map : Q.map i = ∑ k ∈ Finset.range n, (X : ℂ[X]) ^ k := by
    simp [Q, Polynomial.map_sum]
  have hP_map : P.map i =
      (∏ d ∈ Finset.Ico 1 n, ((X : ℂ[X]) ^ d - 1)) - C ((-1 : ℂ) ^ (n - 1) * n) := by
    simp [P, i, Polynomial.map_prod]
  have hdvd_C : Q.map i ∣ P.map i := by
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne_zero
    rw [hQ_map, geom_sum_X_eq_prod hn.pos hζ]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      have ha' : a ∈ (Finset.range n : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_range.mpr ha.2)
      have hb' : b ∈ (Finset.range n : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_range.mpr hb.2)
      have hne : ζ ^ a ≠ ζ ^ b := fun h => hab (hζ.injOn_pow ha' hb' h)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hP_map]
      simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C]
      have hcop : k.Coprime n :=
        (hn.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm
      have hζk : IsPrimitiveRoot (ζ ^ k) n := hζ.pow_of_coprime k hcop
      have hprod := prod_pow_sub_one_eq_of_isPrimitiveRoot hn.pos hζk
      rw [hprod, sub_self]
  have hdvd_Z : Q ∣ P := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic]
    apply Polynomial.map_injective i hi_inj
    rw [Polynomial.map_modByMonic i hQ_monic, Polynomial.map_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hQ_monic.map i)).mpr hdvd_C
  obtain ⟨R, hR⟩ := hdvd_Z
  have heval := congrArg (Polynomial.eval (2 : ℤ)) hR
  have hQ2 : Q.eval (2 : ℤ) = (2 : ℤ) ^ n - 1 := by
    have h := congrArg (Polynomial.eval (2 : ℤ))
      (show (X - 1 : ℤ[X]) * Q = X ^ n - 1 by rw [mul_comm, geom_sum_mul])
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow] at h
    linarith
  have hP2 : P.eval (2 : ℤ) =
      (∏ d ∈ Finset.Ico 1 n, ((2 : ℤ) ^ d - 1)) - (-1 : ℤ) ^ (n - 1) * n := by
    simp [P, Polynomial.eval_prod]
  rw [Polynomial.eval_mul, hP2, hQ2] at heval
  have hcast : (((2 ^ n - 1 : ℕ) : ℤ)) = (2 : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow n 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [Int.modEq_iff_dvd, hcast]
  exact ⟨-R.eval 2, by linarith⟩

private lemma two_pow_sub_one_gt_sq {d : ℕ} (hd : 5 ≤ d) : d ^ 2 < 2 ^ d - 1 := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk2 : 2 ^ k ≥ 1 := Nat.one_le_pow k 2 (by decide)
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    have : 2 * k + 1 < k ^ 2 := by nlinarith
    omega

private lemma prime_of_prod_two_pow_sub_one_intModEq_sign {n : ℕ} (hn : 2 ≤ n) {s : ℤ}
    (hs : s * s = 1)
    (h : (∏ d ∈ Finset.Ico 1 n, ((2 ^ d - 1 : ℤ))) ≡ s * (n : ℤ) [ZMOD (2 ^ n - 1 : ℕ)]) :
    n.Prime := by
  by_contra hnotprime
  set p : ℕ := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  set d : ℕ := n / p
  have hpd : p * d = n := Nat.mul_div_cancel' hp_dvd
  have hd_dvd : d ∣ n := ⟨p, by rw [mul_comm, hpd]⟩
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by
      have hd_ne : d ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hpd
        omega
      have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd_ne
      linarith
    rw [hd1, mul_one] at hpd
    exact hnotprime (hpd ▸ hp_prime)
  have hd_lt_n : d < n := by
    calc
      d < 2 * d := by linarith
      _ ≤ p * d := Nat.mul_le_mul_right d hp_ge2
      _ = n := hpd
  have hp_le_d : p ≤ d := by
    have hmin : p ≤ d.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
      (dvd_trans (Nat.minFac_dvd d) hd_dvd)
    exact le_trans hmin (Nat.minFac_le (by omega))
  have h2d_dvd_2n : 2 ^ d - 1 ∣ 2 ^ n - 1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one 2 hd_dvd
  have h2d_dvd_prod : ((2 ^ d - 1 : ℕ) : ℤ) ∣ ∏ k ∈ Finset.Ico 1 n, ((2 : ℤ) ^ k - 1) := by
    have hmem : d ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, hd_lt_n⟩
    have hcast : ((2 ^ d - 1 : ℕ) : ℤ) = (2 : ℤ) ^ d - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow d 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    exact Finset.dvd_prod_of_mem (fun k => (2 : ℤ) ^ k - 1) hmem
  have hmod_d : (∏ k ∈ Finset.Ico 1 n, ((2 : ℤ) ^ k - 1)) ≡
      s * (n : ℤ) [ZMOD (2 ^ d - 1 : ℕ)] :=
    h.of_dvd (Int.ofNat_dvd.mpr h2d_dvd_2n)
  have h2d_dvd_rhs : ((2 ^ d - 1 : ℕ) : ℤ) ∣ s * (n : ℤ) :=
    (Int.modEq_zero_iff_dvd.mp (hmod_d.symm.trans (Int.modEq_zero_iff_dvd.mpr h2d_dvd_prod)))
  have h2d_dvd_n_int : ((2 ^ d - 1 : ℕ) : ℤ) ∣ (n : ℤ) := by
    obtain ⟨c, hc⟩ := h2d_dvd_rhs
    refine ⟨s * c, ?_⟩
    calc
      (n : ℤ) = s * (s * (n : ℤ)) := by rw [← mul_assoc, hs, one_mul]
      _ = s * (((2 ^ d - 1 : ℕ) : ℤ) * c) := by rw [hc]
      _ = ((2 ^ d - 1 : ℕ) : ℤ) * (s * c) := by ring
  have h2d_dvd_n : 2 ^ d - 1 ∣ n := Int.ofNat_dvd.mp h2d_dvd_n_int
  have h2d_le_n : 2 ^ d - 1 ≤ n := Nat.le_of_dvd (by omega) h2d_dvd_n
  by_cases hd5 : 5 ≤ d
  · have hgt : d ^ 2 < 2 ^ d - 1 := two_pow_sub_one_gt_sq hd5
    have hn_le : n ≤ d ^ 2 := by
      rw [← hpd, sq]
      exact Nat.mul_le_mul_right d hp_le_d
    omega
  · interval_cases d
    · have hp2 : p = 2 := by omega
      rw [hp2] at hpd
      omega
    · rcases (by omega : p = 2 ∨ p = 3) with hp' | hp' <;> (rw [hp'] at hpd; omega)
    · rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with hp' | hp' | hp' <;> (rw [hp'] at hpd; omega)

end Vantieghem

public section

namespace Nat

/-- **Vantieghem's theorem** (`Int.ModEq` form for all `n ≥ 2`): `n` is prime if and only if
`∏ d ∈ Finset.Ico 1 n, (2 ^ d - 1) ≡ (-1) ^ (n - 1) * n [ZMOD 2 ^ n - 1]`. -/
theorem prime_iff_prod_two_pow_sub_one_intModEq {n : ℕ} (hn : 2 ≤ n) :
    n.Prime ↔
      (∏ d ∈ Finset.Ico 1 n, ((2 : ℤ) ^ d - 1)) ≡ (-1) ^ (n - 1) * (n : ℤ) [ZMOD (2 ^ n - 1 : ℕ)] :=
  ⟨Vantieghem.prod_two_pow_sub_one_intModEq_of_prime,
    Vantieghem.prime_of_prod_two_pow_sub_one_intModEq_sign hn (by rw [← mul_pow]; norm_num)⟩

/-- **Vantieghem's theorem** (`Nat.ModEq` form for all `n ≥ 3`): `n` is prime if and only if
`∏ d ∈ Finset.Ico 1 n, (2 ^ d - 1) ≡ n [MOD 2 ^ n - 1]`. -/
theorem prime_iff_prod_two_pow_sub_one_modEq {n : ℕ} (hn : 3 ≤ n) :
    n.Prime ↔ (∏ d ∈ Finset.Ico 1 n, (2 ^ d - 1)) ≡ n [MOD 2 ^ n - 1] := by
  have hprod_cast :
      (((∏ d ∈ Finset.Ico 1 n, (2 ^ d - 1)) : ℕ) : ℤ) =
        ∏ d ∈ Finset.Ico 1 n, ((2 : ℤ) ^ d - 1) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [Nat.cast_sub (Nat.one_le_pow d 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  constructor
  · intro hp
    have hodd : n % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have heven : Even (n - 1) := by
      rw [Nat.even_iff]
      omega
    have hint := Vantieghem.prod_two_pow_sub_one_intModEq_of_prime hp
    rw [heven.neg_one_pow, one_mul, ← hprod_cast] at hint
    exact Int.natCast_modEq_iff.mp hint
  · intro hmod
    have hint : (∏ d ∈ Finset.Ico 1 n, ((2 : ℤ) ^ d - 1)) ≡ 1 * (n : ℤ) [ZMOD (2 ^ n - 1 : ℕ)] := by
      rw [one_mul, ← hprod_cast]
      exact Int.natCast_modEq_iff.mpr hmod
    exact Vantieghem.prime_of_prod_two_pow_sub_one_intModEq_sign (by omega) (one_mul 1) hint

/-- **Vantieghem's theorem** (`ZMod` form for all `n ≥ 3`): `n` is prime if and only if
`∏ d ∈ Finset.Ico 1 n, ((2 ^ d - 1 : ℕ) : ZMod (2 ^ n - 1)) = n`. -/
theorem prime_iff_prod_two_pow_sub_one_zmod {n : ℕ} (hn : 3 ≤ n) :
    n.Prime ↔ (∏ d ∈ Finset.Ico 1 n, ((2 ^ d - 1 : ℕ) : ZMod (2 ^ n - 1))) = n := by
  rw [prime_iff_prod_two_pow_sub_one_modEq hn, ← ZMod.natCast_eq_natCast_iff, Nat.cast_prod]

end Nat

end
