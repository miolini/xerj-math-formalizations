module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Wolstenholme's theorem

This file proves Wolstenholme's theorem (`Q1724049` in the Xerj Math observatory / Mathlib 1000+
list) for every prime `p ≥ 5`:

* `Nat.Prime.wolstenholme`: `(2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3]`
* `Nat.Prime.wolstenholme_centralBinom`: `(2 * p).choose p ≡ 2 [MOD p ^ 3]`
* `Nat.Prime.wolstenholme_harmonic`: `(p : ℤ) ^ 2 ∣ (harmonic (p - 1)).num`
* `Nat.Prime.wolstenholme_harmonic_sq`:
  `(p : ℤ) ∣ (∑ k ∈ Finset.Ico 1 p, ((k : ℚ) ^ 2)⁻¹).num`
-/

open Finset
open scoped Nat

namespace Wolstenholme

private lemma two_mul_prod_one_add_mul {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (a : R) (ha : a ^ 3 = 0) (f : ι → R) :
    2 * ∏ i ∈ s, (1 + a * f i) =
      2 + 2 * a * (∑ i ∈ s, f i) +
        a ^ 2 * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    linear_combination
      (1 + a * f x) * ih + ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) * f x * ha

private lemma zmod_mul_eq_zero_of_castHom_eq_zero {m n : ℕ} [NeZero n] (h : m ∣ n)
    (x : ZMod n) (hx : ZMod.castHom h (ZMod m) x = 0) :
    ((n / m : ℕ) : ZMod n) * x = 0 := by
  have hx' : (x.val : ZMod m) = 0 := by
    rw [← map_natCast (ZMod.castHom h (ZMod m)), ZMod.natCast_zmod_val, hx]
  have hdiv : m ∣ x.val := (ZMod.natCast_eq_zero_iff x.val m).mp hx'
  have hmul : n ∣ (n / m) * x.val := by
    have h1 : (n / m) * m ∣ (n / m) * x.val := Nat.mul_dvd_mul_left (n / m) hdiv
    rwa [mul_comm, Nat.mul_div_cancel' h] at h1
  calc
    ((n / m : ℕ) : ZMod n) * x
      = ((n / m : ℕ) : ZMod n) * (x.val : ZMod n) := by rw [ZMod.natCast_zmod_val]
    _ = (((n / m) * x.val : ℕ) : ZMod n) := by push_cast; rfl
    _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hmul

private lemma zmod_natCast_mul_inv {k n : ℕ} (h : Nat.Coprime k n) :
    (k : ZMod n) * (k : ZMod n)⁻¹ = 1 := by
  rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm, h, Nat.cast_one]

private lemma zmod_castHom_natCast_inv {k m n : ℕ} (hmn : m ∣ n) (hk : Nat.Coprime k n) :
    ZMod.castHom hmn (ZMod m) ((k : ZMod n)⁻¹) = (k : ZMod m)⁻¹ := by
  have hkm : Nat.Coprime k m := hk.coprime_dvd_right hmn
  have h1 : (k : ZMod m) * ZMod.castHom hmn (ZMod m) ((k : ZMod n)⁻¹) = 1 := by
    have := congrArg (ZMod.castHom hmn (ZMod m)) (zmod_natCast_mul_inv hk)
    simpa [map_mul, map_natCast, map_one] using this
  have h2 : (k : ZMod m)⁻¹ * (k : ZMod m) = 1 := by
    rw [mul_comm]
    exact zmod_natCast_mul_inv hkm
  calc
    ZMod.castHom hmn (ZMod m) ((k : ZMod n)⁻¹)
      = ((k : ZMod m)⁻¹ * (k : ZMod m)) * ZMod.castHom hmn (ZMod m) ((k : ZMod n)⁻¹) := by
          rw [h2, one_mul]
    _ = (k : ZMod m)⁻¹ * ((k : ZMod m) * ZMod.castHom hmn (ZMod m) ((k : ZMod n)⁻¹)) := by
          rw [mul_assoc]
    _ = (k : ZMod m)⁻¹ := by rw [h1, mul_one]

private lemma zmod_coprime_prime_pow {p k e : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    Nat.Coprime k (p ^ e) := by
  refine Nat.Coprime.pow_right e ?_
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)).symm

private lemma zmod_cancel_coprime {c n : ℕ} (hc : Nat.Coprime c n) {x y : ZMod n}
    (h : (c : ZMod n) * x = (c : ZMod n) * y) : x = y := by
  have hinv : (c : ZMod n)⁻¹ * (c : ZMod n) = 1 := by
    rw [mul_comm]
    exact zmod_natCast_mul_inv hc
  calc
    x = ((c : ZMod n)⁻¹ * (c : ZMod n)) * x := by rw [hinv, one_mul]
    _ = (c : ZMod n)⁻¹ * ((c : ZMod n) * x) := by rw [mul_assoc]
    _ = (c : ZMod n)⁻¹ * ((c : ZMod n) * y) := by rw [h]
    _ = ((c : ZMod n)⁻¹ * (c : ZMod n)) * y := by rw [mul_assoc]
    _ = y := by rw [hinv, one_mul]

private lemma sum_Ico_eq_sum_zmod {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) (hf0 : f 0 = 0) :
    ∑ k ∈ Finset.Ico 1 p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
  have hp : 0 < p := NeZero.pos p
  have hrange : ∑ k ∈ Finset.range p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
    refine Finset.sum_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro _ _; rfl
  rw [← hrange]
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, hf0, zero_add]

private lemma sum_zmod_inv_eq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, (k : ZMod p)⁻¹ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sum_Ico_eq_sum_zmod (fun x : ZMod p => x⁻¹) inv_zero]
  have hsum : ∑ x : ZMod p, x = 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have heq : ∑ x : ZMod p, (2 : ZMod p) * x = ∑ x : ZMod p, x :=
      Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2) id
    rw [← Finset.mul_sum] at heq
    linear_combination heq
  have hbij : ∑ x : ZMod p, x⁻¹ = ∑ x : ZMod p, x :=
    Equiv.sum_comp (Equiv.inv (ZMod p)) id
  rw [hbij, hsum]

private lemma sum_zmod_inv_sq_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sum_Ico_eq_sum_zmod (fun x : ZMod p => (x⁻¹) ^ 2) (by simp)]
  have hsum : ∑ x : ZMod p, x ^ 2 = 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
      have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      omega
    have heq : ∑ x : ZMod p, ((2 : ZMod p) * x) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
      Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2) (fun x => x ^ 2)
    have h4 : ∑ x : ZMod p, ((2 : ZMod p) * x) ^ 2 = 4 * ∑ x : ZMod p, x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [h4] at heq
    have h3mul : (3 : ZMod p) * ∑ x : ZMod p, x ^ 2 = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp h3mul).resolve_left h3
  have hbij : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
    Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x ^ 2)
  rw [hbij, hsum]

private lemma sum_zmod_sq_inv_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hpair : ∀ k ∈ Finset.Ico 1 p,
      (k : ZMod (p ^ 2))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ =
        (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk_cop : Nat.Coprime k (p ^ 2) := zmod_coprime_prime_pow hp hk.1 hk.2
    have hpk_cop : Nat.Coprime (p - k) (p ^ 2) :=
      zmod_coprime_prime_pow hp (by omega) (by omega)
    have hsum : ((p - k : ℕ) : ZMod (p ^ 2)) + (k : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hk.2)]
    have hk_inv := zmod_natCast_mul_inv hk_cop
    have hpk_inv := zmod_natCast_mul_inv hpk_cop
    calc
      (k : ZMod (p ^ 2))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 2))⁻¹
        = (k : ZMod (p ^ 2))⁻¹ * (((p - k : ℕ) : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) +
          ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by
            rw [hpk_inv, hk_inv, mul_one, one_mul]
      _ = (((p - k : ℕ) : ZMod (p ^ 2)) + (k : ZMod (p ^ 2))) *
            ((k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) := by ring
      _ = (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) := by
            rw [hsum]
  have hreflect :
      ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ =
        ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹ := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Ico] at ha hb
      omega
    · intro b hb
      refine ⟨p - b, ?_, ?_⟩
      · simp only [Finset.mem_Ico] at hb ⊢
        omega
      · simp only [Finset.mem_Ico] at hb
        omega
    · intro k _
      rfl
  have h2sum :
      (2 : ZMod (p ^ 2)) * ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹ =
        (p : ZMod (p ^ 2)) *
          ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by
    calc
      (2 : ZMod (p ^ 2)) * ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹
        = (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹) +
            ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by
            rw [hreflect, two_mul]
      _ = ∑ k ∈ Finset.Ico 1 p,
            ((k : ZMod (p ^ 2))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) := by
            rw [Finset.sum_add_distrib]
      _ = ∑ k ∈ Finset.Ico 1 p,
            (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) :=
            Finset.sum_congr rfl hpair
      _ = (p : ZMod (p ^ 2)) *
            ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by
            rw [Finset.mul_sum]
  have hcast :
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
        (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) = 0 := by
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
          ((k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) =
          -(((k : ZMod p)⁻¹) ^ 2) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [map_mul,
        zmod_castHom_natCast_inv _ (zmod_coprime_prime_pow hp hk.1 hk.2),
        zmod_castHom_natCast_inv _ (zmod_coprime_prime_pow hp (by omega) (by omega))]
      have hneg : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt hk.2), ZMod.natCast_self, zero_sub]
      rw [hneg, inv_neg, mul_neg, sq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, sum_zmod_inv_sq_eq_zero hp hp5,
      neg_zero]
  have hpmul :
      (p : ZMod (p ^ 2)) *
        ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ = 0 := by
    have hdiv : p ^ 2 / p = p := by
      rw [sq, Nat.mul_div_cancel_left p hp.pos]
    simpa [hdiv] using
      zmod_mul_eq_zero_of_castHom_eq_zero (dvd_pow_self p (by decide : 2 ≠ 0)) _ hcast
  rw [hpmul] at h2sum
  have h2cop : Nat.Coprime 2 (p ^ 2) := zmod_coprime_prime_pow hp (by omega) (by omega)
  exact zmod_cancel_coprime h2cop (by simpa using h2sum)

private lemma factorial_mul_choose_two_mul_sub_one (p : ℕ) (hp : 1 ≤ p) :
    (p - 1)! * (2 * p - 1).choose (p - 1) = ∏ k ∈ Finset.Ico 1 p, (p + k) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  refine Finset.prod_bij (fun i _ => p - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    omega
  · intro k hk
    refine ⟨p - 1 - k, ?_, ?_⟩
    · simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
      omega
    · simp only [Finset.mem_Ico] at hk
      omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega

private lemma prod_Ico_eq_factorial (p : ℕ) (hp : 1 ≤ p) :
    ∏ k ∈ Finset.Ico 1 p, k = (p - 1)! := by
  have : ∏ k ∈ Finset.Ico 1 p, k = ∏ i ∈ Finset.range (p - 1), (i + 1) := by
    refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Ico] at ha hb
      omega
    · intro i hi
      refine ⟨i + 1, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      omega
  rw [this, Finset.prod_range_add_one_eq_factorial]

private lemma choose_two_mul_eq_two_mul (p : ℕ) (hp : 1 ≤ p) :
    (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
    show (2 * m + 1) + 1 - 1 = 2 * m + 1 by omega,
    show m.succ - 1 = m by omega, Nat.choose_succ_succ, Nat.choose_symm_half, ← two_mul]

private lemma rat_num_dvd_of_sum_zmod_inv_pow_eq_zero {p r m : ℕ}
    (hcop : Nat.Coprime (p - 1)! m)
    (hsum : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod m)⁻¹) ^ r = 0) :
    (m : ℤ) ∣ (∑ k ∈ Finset.Ico 1 p, ((k : ℚ) ^ r)⁻¹).num := by
  set q : ℚ := ∑ k ∈ Finset.Ico 1 p, ((k : ℚ) ^ r)⁻¹
  set F : ℕ := ((p - 1)!) ^ r
  have hF_dvd : ∀ k ∈ Finset.Ico 1 p, k ^ r ∣ F := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact pow_dvd_pow_of_dvd (Nat.dvd_factorial hk.1 (by omega)) r
  have hFq_rat : (F : ℚ) * q = ∑ k ∈ Finset.Ico 1 p, ((F / k ^ r : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hdiv := hF_dvd k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : ((k : ℚ) ^ r) ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr (by omega))
    have hmul : ((F / k ^ r : ℕ) : ℚ) * (k : ℚ) ^ r = (F : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    rw [mul_inv_eq_iff_eq_mul₀ hk0, hmul]
  have hq_eq : (q.num : ℚ) = (q.den : ℚ) * q := by
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    symm
    calc
      (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den]
      _ = (q.num : ℚ) := mul_div_cancel₀ _ hden0
  have hint_rat :
      (((F : ℤ) * q.num : ℤ) : ℚ) =
        (((q.den : ℤ) * ∑ k ∈ Finset.Ico 1 p, ((F / k ^ r : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    rw [hq_eq]
    calc
      (F : ℚ) * ((q.den : ℚ) * q) = (q.den : ℚ) * ((F : ℚ) * q) := by ring
      _ = (q.den : ℚ) * ∑ k ∈ Finset.Ico 1 p, ((F / k ^ r : ℕ) : ℚ) := by rw [hFq_rat]
  have hint : (F : ℤ) * q.num = (q.den : ℤ) * ∑ k ∈ Finset.Ico 1 p, ((F / k ^ r : ℕ) : ℤ) :=
    Int.cast_injective hint_rat
  have hzmod :
      (F : ZMod m) * (q.num : ZMod m) =
        (q.den : ZMod m) *
          ∑ k ∈ Finset.Ico 1 p, ((F / k ^ r : ℕ) : ZMod m) := by
    have := congrArg (Int.cast (R := ZMod m)) hint
    simpa only [Int.cast_mul, Int.cast_sum, Int.cast_natCast] using this
  have hterm : ∀ k ∈ Finset.Ico 1 p,
      ((F / k ^ r : ℕ) : ZMod m) = (F : ZMod m) * ((k : ZMod m)⁻¹) ^ r := by
    intro k hk
    have hdiv := hF_dvd k hk
    rw [Finset.mem_Ico] at hk
    have hk_cop1 : Nat.Coprime k m := hcop.coprime_dvd_left (Nat.dvd_factorial hk.1 (by omega))
    have hk_cop : Nat.Coprime (k ^ r) m := hk_cop1.pow_left r
    refine zmod_cancel_coprime hk_cop ?_
    have h1 : ((k ^ r : ℕ) : ZMod m) * ((F / k ^ r : ℕ) : ZMod m) = (F : ZMod m) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdiv]
    have h2 : ((k ^ r : ℕ) : ZMod m) * ((k : ZMod m)⁻¹) ^ r = 1 := by
      rw [Nat.cast_pow, ← mul_pow, zmod_natCast_mul_inv hk_cop1, one_pow]
    calc
      ((k ^ r : ℕ) : ZMod m) * ((F / k ^ r : ℕ) : ZMod m) = (F : ZMod m) := h1
      _ = (F : ZMod m) * 1 := (mul_one _).symm
      _ = (F : ZMod m) * (((k ^ r : ℕ) : ZMod m) * ((k : ZMod m)⁻¹) ^ r) := by rw [h2]
      _ = ((k ^ r : ℕ) : ZMod m) * ((F : ZMod m) * ((k : ZMod m)⁻¹) ^ r) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum, mul_zero, mul_zero] at hzmod
  have hF_cop : Nat.Coprime F m := hcop.pow_left r
  have hqnum0 : (q.num : ZMod m) = 0 :=
    zmod_cancel_coprime hF_cop (by simpa using hzmod)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd q.num m).mp hqnum0

end Wolstenholme

public section

namespace Nat.Prime

/-- **Wolstenholme's theorem** (binomial coefficient form): for every prime `p ≥ 5`,
`Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 3]`. -/
theorem wolstenholme {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3] := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  set f : ℕ → ZMod (p ^ 3) := fun k => (k : ZMod (p ^ 3))⁻¹
  have hprod_id :
      (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 3)) =
        ∏ k ∈ Finset.Ico 1 p, (1 + (p : ZMod (p ^ 3)) * f k) := by
    have hnat :=
      congrArg (Nat.cast (R := ZMod (p ^ 3)))
        (Wolstenholme.factorial_mul_choose_two_mul_sub_one p (by omega))
    rw [Nat.cast_mul, Nat.cast_prod] at hnat
    have hfac : (((p - 1)! : ℕ) : ZMod (p ^ 3)) = ∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3)) := by
      rw [← Wolstenholme.prod_Ico_eq_factorial p (by omega), Nat.cast_prod]
    have hfac_inv :
        (∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 3))) * (∏ k ∈ Finset.Ico 1 p, f k) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      exact Wolstenholme.zmod_natCast_mul_inv
        (Wolstenholme.zmod_coprime_prime_pow hp hk.1 hk.2)
    have hmul := congrArg (· * ∏ k ∈ Finset.Ico 1 p, f k) hnat
    rw [hfac, mul_right_comm, hfac_inv, one_mul, ← Finset.prod_mul_distrib] at hmul
    rw [hmul]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hkinv : (k : ZMod (p ^ 3)) * f k = 1 :=
      Wolstenholme.zmod_natCast_mul_inv (Wolstenholme.zmod_coprime_prime_pow hp hk.1 hk.2)
    rw [Nat.cast_add, add_mul, hkinv, add_comm]
  have hp3_zero : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hexpand :=
    Wolstenholme.two_mul_prod_one_add_mul (Finset.Ico 1 p) (p : ZMod (p ^ 3)) hp3_zero f
  rw [← hprod_id] at hexpand
  have hdvd23 : p ^ 2 ∣ p ^ 3 := pow_dvd_pow p (by decide : 2 ≤ 3)
  have hdvd13 : p ∣ p ^ 3 := dvd_pow_self p (by decide : 3 ≠ 0)
  have hS1_mod2 : ZMod.castHom hdvd23 (ZMod (p ^ 2)) (∑ k ∈ Finset.Ico 1 p, f k) = 0 := by
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom hdvd23 (ZMod (p ^ 2)) (f k) = (k : ZMod (p ^ 2))⁻¹ := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact Wolstenholme.zmod_castHom_natCast_inv hdvd23
        (Wolstenholme.zmod_coprime_prime_pow hp hk.1 hk.2)
    rw [Finset.sum_congr rfl hterm]
    exact Wolstenholme.sum_zmod_sq_inv_eq_zero hp hp5
  have hpS1 : (p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, f k = 0 := by
    have hdiv : p ^ 3 / p ^ 2 = p := by
      rw [show p ^ 3 = p ^ 2 * p by ring, Nat.mul_div_cancel_left p (pow_pos hp.pos 2)]
    simpa [hdiv] using
      Wolstenholme.zmod_mul_eq_zero_of_castHom_eq_zero hdvd23 _ hS1_mod2
  have hS1_mod1 : ZMod.castHom hdvd13 (ZMod p) (∑ k ∈ Finset.Ico 1 p, f k) = 0 := by
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom hdvd13 (ZMod p) (f k) = (k : ZMod p)⁻¹ := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact Wolstenholme.zmod_castHom_natCast_inv hdvd13
        (Wolstenholme.zmod_coprime_prime_pow hp hk.1 hk.2)
    rw [Finset.sum_congr rfl hterm]
    exact Wolstenholme.sum_zmod_inv_eq_zero hp (by omega)
  have hS2_mod1 : ZMod.castHom hdvd13 (ZMod p) (∑ k ∈ Finset.Ico 1 p, f k ^ 2) = 0 := by
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom hdvd13 (ZMod p) (f k ^ 2) = ((k : ZMod p)⁻¹) ^ 2 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [map_pow, Wolstenholme.zmod_castHom_natCast_inv hdvd13
        (Wolstenholme.zmod_coprime_prime_pow hp hk.1 hk.2)]
    rw [Finset.sum_congr rfl hterm]
    exact Wolstenholme.sum_zmod_inv_sq_eq_zero hp hp5
  have hS12_mod1 :
      ZMod.castHom hdvd13 (ZMod p)
        ((∑ k ∈ Finset.Ico 1 p, f k) ^ 2 - ∑ k ∈ Finset.Ico 1 p, f k ^ 2) = 0 := by
    rw [map_sub, map_pow, hS1_mod1, hS2_mod1]
    simp
  have hp2S12 :
      (p : ZMod (p ^ 3)) ^ 2 *
        ((∑ k ∈ Finset.Ico 1 p, f k) ^ 2 - ∑ k ∈ Finset.Ico 1 p, f k ^ 2) = 0 := by
    have hdiv : p ^ 3 / p = p ^ 2 := by
      rw [show p ^ 3 = p * p ^ 2 by ring, Nat.mul_div_cancel_left (p ^ 2) hp.pos]
    simpa [hdiv, Nat.cast_pow] using
      Wolstenholme.zmod_mul_eq_zero_of_castHom_eq_zero hdvd13 _ hS12_mod1
  have h2eq : (2 : ZMod (p ^ 3)) * (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 3)) = 2 := by
    calc
      (2 : ZMod (p ^ 3)) * (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 3))
        = 2 + 2 * ((p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, f k) +
            (p : ZMod (p ^ 3)) ^ 2 *
              ((∑ k ∈ Finset.Ico 1 p, f k) ^ 2 - ∑ k ∈ Finset.Ico 1 p, f k ^ 2) := by
            rw [hexpand, mul_assoc]
      _ = 2 := by rw [hpS1, hp2S12]; ring
  have h2cop : Nat.Coprime 2 (p ^ 3) :=
    Wolstenholme.zmod_coprime_prime_pow hp (by omega) (by omega)
  exact Wolstenholme.zmod_cancel_coprime h2cop (by simpa using h2eq)

/-- **Wolstenholme's theorem** (central binomial coefficient form): for every prime `p ≥ 5`,
`Nat.choose (2 * p) p ≡ 2 [MOD p ^ 3]`. -/
theorem wolstenholme_centralBinom {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (2 * p).choose p ≡ 2 [MOD p ^ 3] := by
  rw [Wolstenholme.choose_two_mul_eq_two_mul p (by omega)]
  simpa using (hp.wolstenholme hp5).mul_left 2

/-- **Wolstenholme's theorem** (harmonic number form): for every prime `p ≥ 5`, `p ^ 2` divides
the numerator of the harmonic number `harmonic (p - 1)`. -/
theorem wolstenholme_harmonic {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) ^ 2 ∣ (harmonic (p - 1)).num := by
  have hharm : harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, ((k : ℚ) ^ 1)⁻¹ := by
    unfold harmonic
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
      omega
    · intro a _ b _ hab
      omega
    · intro k hk
      refine ⟨k - 1, ?_, ?_⟩
      · simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
        omega
      · simp only [Finset.mem_Ico] at hk
        omega
    · intro i _
      simp
  have hcop : Nat.Coprime (p - 1)! (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    exact (hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)).symm
  rw [hharm]
  have hdvd := Wolstenholme.rat_num_dvd_of_sum_zmod_inv_pow_eq_zero (r := 1) hcop
    (by simpa using Wolstenholme.sum_zmod_sq_inv_eq_zero hp hp5)
  simpa using hdvd

/-- **Wolstenholme's theorem** (generalized harmonic number `H_{p-1, 2}` form): for every prime
`p ≥ 5`, `p` divides the numerator of `∑ k ∈ Finset.Ico 1 p, ((k : ℚ) ^ 2)⁻¹`. -/
theorem wolstenholme_harmonic_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) ∣ (∑ k ∈ Finset.Ico 1 p, ((k : ℚ) ^ 2)⁻¹).num := by
  have hcop : Nat.Coprime (p - 1)! p :=
    (hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)).symm
  exact Wolstenholme.rat_num_dvd_of_sum_zmod_inv_pow_eq_zero (r := 2) hcop
    (Wolstenholme.sum_zmod_inv_sq_eq_zero hp hp5)

end Nat.Prime

end
