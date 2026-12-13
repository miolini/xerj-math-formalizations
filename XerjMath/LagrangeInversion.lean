/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Lagrange Inversion Theorem

This file formalizes Lagrange's inversion (reversion) theorem for formal power series
over a field `K` of characteristic `0`.

## Main Results

* `LagrangeInversion.lagrange_inversion_comp`: if `F = X * U` with `U` a unit,
  `G` is a compositional inverse of `F` (`constantCoeff G = 0` and `F.subst G = X`),
  and `H : PowerSeries K`, then for every `n ≥ 1`,
  `(n : K) * PowerSeries.coeff n (H.subst G) = PowerSeries.coeff (n - 1) (PowerSeries.derivative H * ((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)`.
* `LagrangeInversion.lagrange_inversion`: taking `H = X`, for every `n ≥ 1`,
  `(n : K) * PowerSeries.coeff n G = PowerSeries.coeff (n - 1) (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)`.
-/

@[expose] public section

namespace LagrangeInversion

open PowerSeries

section Helpers

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma coeff_sub_X_mul_derivative (V : PowerSeries K) {m : ℕ} (hm : 1 ≤ m) :
    coeff m ((m : K) • V - X * derivative V) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [map_sub, coeff_smul, smul_eq_mul, coeff_succ_X_mul, coeff_derivative]
  push_cast
  ring

private lemma derivative_inv_pow_eq (U : Units (PowerSeries K)) (m : ℕ) :
    derivative (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ m) =
      -((m : K) • (derivative (U : PowerSeries K) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (m + 1)))) := by
  have hmul : (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ m) *
      ((U : PowerSeries K) ^ m) = 1 := by
    rw [← mul_pow]; simp
  have hd := congrArg derivative hmul
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_one] at hd
  have hUm : ((U : PowerSeries K) ^ m) *
      (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ m) = 1 := by
    rw [← mul_pow]; simp
  have hmul_inv := congrArg (· * ((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ m) hd
  simp only [zero_mul, add_mul, mul_assoc] at hmul_inv
  have hterm : (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ m) *
      (derivative ((U : PowerSeries K) ^ m) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ m)) =
      (m : K) • (derivative (U : PowerSeries K) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (m + 1))) := by
    cases m with
    | zero => simp
    | succ k =>
      have hpow : derivative ((U : PowerSeries K) ^ (k + 1)) =
          ((k + 1 : ℕ) : K) • ((U : PowerSeries K) ^ k * derivative (U : PowerSeries K)) := by
        simp [Algebra.smul_def]
      rw [hpow, smul_mul_assoc, mul_smul_comm]
      congr 1
      have hUk : (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (k + 1)) *
          ((U : PowerSeries K) ^ k) =
          ((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) := by
        rw [pow_succ', mul_assoc, show (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ k) *
            ((U : PowerSeries K) ^ k) = 1 by rw [← mul_pow]; simp,
          mul_one]
      calc (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (k + 1)) *
            (((U : PowerSeries K) ^ k * derivative (U : PowerSeries K)) *
              (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (k + 1)))
          = ((((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (k + 1)) *
              ((U : PowerSeries K) ^ k)) *
              (derivative (U : PowerSeries K) *
                (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (k + 1))) := by ring
        _ = ((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) *
              (derivative (U : PowerSeries K) *
                (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (k + 1))) := by rw [hUk]
        _ = derivative (U : PowerSeries K) *
              (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (k + 1 + 1)) := by
              rw [pow_succ]; ring
  rw [hterm] at hmul_inv
  have hmul_inv2 : ((m : K) • (derivative (U : PowerSeries K) *
      (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (m + 1)))) +
      derivative (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ m) = 0 := by
    rwa [mul_left_comm, hUm, mul_one] at hmul_inv
  exact eq_neg_of_add_eq_zero_right hmul_inv2

private lemma coeff_residue_zero (U : Units (PowerSeries K)) {m : ℕ} (hm : 1 ≤ m) :
    coeff m ((((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ m) +
      X * derivative (U : PowerSeries K) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (m + 1))) = 0 := by
  let V := ((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ m
  have h0 := coeff_sub_X_mul_derivative V hm
  have hdv : derivative V = -((m : K) • (derivative (U : PowerSeries K) *
      (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (m + 1)))) :=
    derivative_inv_pow_eq U m
  have h1 : (m : K) • V - X * derivative V =
      (m : K) • (V + X * derivative (U : PowerSeries K) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (m + 1))) := by
    rw [hdv, mul_neg, sub_neg_eq_add, mul_smul_comm, smul_add]
    simp only [Algebra.smul_def, map_natCast]
    ring
  rw [h1, coeff_smul, smul_eq_mul] at h0
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp h0).resolve_left hm0

private lemma coeff_pow_mul_deriv_F (U : Units (PowerSeries K)) {k n : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    coeff (n - 1) ((X * (U : PowerSeries K)) ^ (k - 1) * derivative (X * (U : PowerSeries K)) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)) =
      if k = n then 1 else 0 := by
  have hderiv : derivative (X * (U : PowerSeries K)) =
      (U : PowerSeries K) + X * derivative (U : PowerSeries K) := by
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm]
  rw [hderiv, mul_pow]
  have hU_inv : ((U : PowerSeries K) ^ (k - 1)) *
      (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n) =
      (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (n - k + 1)) := by
    have hsplit : n = (k - 1) + (n - k + 1) := by omega
    conv_lhs => rhs; rw [hsplit, pow_add]
    rw [← mul_assoc, show ((U : PowerSeries K) ^ (k - 1)) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (k - 1)) = 1 by
      rw [← mul_pow]; simp, one_mul]
  have h_eq : (X ^ (k - 1) * (U : PowerSeries K) ^ (k - 1)) *
        ((U : PowerSeries K) + X * derivative (U : PowerSeries K)) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n) =
      X ^ (k - 1) * (((U : PowerSeries K) + X * derivative (U : PowerSeries K)) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (n - k + 1))) := by
    rw [← hU_inv]; ring
  rw [h_eq]
  have h_shift : coeff (n - 1) (X ^ (k - 1) * (((U : PowerSeries K) + X * derivative (U : PowerSeries K)) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (n - k + 1)))) =
      coeff (n - k) (((U : PowerSeries K) + X * derivative (U : PowerSeries K)) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (n - k + 1))) := by
    rw [coeff_X_pow_mul']
    have hk_le : k - 1 ≤ n - 1 := by omega
    simp only [hk_le, ↓reduceIte]
    rw [show n - 1 - (k - 1) = n - k by omega]
  rw [h_shift]
  have h_expand : ((U : PowerSeries K) + X * derivative (U : PowerSeries K)) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (n - k + 1)) =
      (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (n - k)) +
        X * derivative (U : PowerSeries K) *
          (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (n - k + 1)) := by
    rw [add_mul]
    congr 1
    rw [pow_succ', ← mul_assoc, show (U : PowerSeries K) *
        ((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) = 1 by simp, one_mul]
  rw [h_expand]
  by_cases hkn_eq : k = n
  · subst hkn_eq
    simp only [Nat.sub_self, pow_zero, ↓reduceIte, map_add, coeff_one]
    rw [show coeff 0 (X * derivative (U : PowerSeries K) *
        ((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ (0 + 1)) = 0 by
      rw [mul_assoc, coeff_zero_X_mul]]
    simp
  · have hm : 1 ≤ n - k := by omega
    simp only [hkn_eq, ↓reduceIte]
    exact coeff_residue_zero U hm

omit [CharZero K] in
private lemma trunc_decomp (Q : PowerSeries K) (n : ℕ) :
    ∃ R : PowerSeries K, Q = (Q.trunc (n + 1) : PowerSeries K) + X ^ (n + 1) * R := by
  let R : PowerSeries K := mk fun k => coeff (k + (n + 1)) Q
  refine ⟨R, ?_⟩
  ext m
  rw [map_add, Polynomial.coeff_coe, coeff_trunc]
  by_cases hm : m < n + 1
  · simp only [hm, ↓reduceIte]
    have hR0 : coeff m (X ^ (n + 1) * R) = 0 := by
      rw [coeff_X_pow_mul']
      simp [show ¬(n + 1 ≤ m) by omega]
    rw [hR0, add_zero]
  · simp only [hm, ↓reduceIte, zero_add]
    rw [coeff_X_pow_mul']
    have hm_ge : n + 1 ≤ m := by omega
    simp only [hm_ge, ↓reduceIte, coeff_mk, R, Nat.sub_add_cancel hm_ge]

end Helpers

/-- **Lagrange inversion theorem (general composition form)** (Q6402928):
over a field `K` of characteristic `0`, if `F = X * U` with `U` a unit,
`G` is a compositional inverse of `F` (`constantCoeff G = 0` and `F.subst G = X`),
and `H : PowerSeries K`, then for every `n ≥ 1`,
`(n : K) * PowerSeries.coeff n (H.subst G) =
  PowerSeries.coeff (n - 1) (PowerSeries.derivative H * ((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)`. -/
public theorem lagrange_inversion_comp {K : Type*} [Field K] [CharZero K]
    (U : Units (PowerSeries K)) {G H : PowerSeries K}
    (hG0 : constantCoeff G = 0)
    (hFG : (X * (U : PowerSeries K)).subst G = X)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * coeff n (H.subst G) =
      coeff (n - 1) (derivative H * (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)) := by
  let F := X * (U : PowerSeries K)
  have hF0 : constantCoeff F = 0 := by simp [F]
  have hF1 : IsUnit (coeff 1 F) := by
    have hcoeff1 : coeff 1 F = constantCoeff (U : PowerSeries K) := by
      simp [F]
    rw [hcoeff1]
    exact U.isUnit.map (constantCoeff (R := K))
  have hG_subst : HasSubst G := HasSubst.of_constantCoeff_zero hG0
  have hF_subst : HasSubst F := HasSubst.of_constantCoeff_zero hF0
  have hGF : G.subst F = X := by
    have h := eq_substInvOfIsUnit_of_subst_eq_X F hF0 hF1 hG_subst hFG
    rw [h]
    exact subst_substInvOfIsUnit_left F hF0 hF1
  let Q : PowerSeries K := PowerSeries.subst G H
  have hH : H = PowerSeries.subst F Q := by
    dsimp only [Q]
    rw [PowerSeries.subst_comp_subst_apply hG_subst hF_subst H, hGF, PowerSeries.X_subst]
  obtain ⟨R, hQ⟩ := trunc_decomp Q n
  have hH_decomp : H = (PowerSeries.subst F (PowerSeries.trunc (n + 1) Q : PowerSeries K)) +
      F ^ (n + 1) * (PowerSeries.subst F R) := by
    rw [hH]
    conv_lhs => rw [hQ]
    rw [subst_add hF_subst, subst_mul hF_subst, subst_pow hF_subst, subst_X hF_subst]
  have hdH : derivative H =
      derivative (PowerSeries.subst F (PowerSeries.trunc (n + 1) Q : PowerSeries K)) +
        derivative (F ^ (n + 1) * (PowerSeries.subst F R)) := by
    rw [hH_decomp, map_add]
  have h_rem_zero : coeff (n - 1) (derivative (F ^ (n + 1) * (PowerSeries.subst F R)) *
      (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)) = 0 := by
    have hd_rem : derivative (F ^ (n + 1) * (PowerSeries.subst F R)) =
        F ^ n * (((n + 1 : ℕ) : K) • (derivative F * (PowerSeries.subst F R)) +
          F * derivative (PowerSeries.subst F R)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_pow]
      simp only [Nat.add_sub_cancel, Algebra.smul_def, map_natCast, pow_succ]
      ring
    rw [hd_rem]
    have hFn : F ^ n = X ^ n * (U : PowerSeries K) ^ n := by simp [F, mul_pow]
    rw [hFn]
    have h_mul : (X ^ n * (U : PowerSeries K) ^ n) *
          (((n + 1 : ℕ) : K) • (derivative F * (R.subst F)) + F * derivative (R.subst F)) *
          (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n) =
        X ^ n * (((U : PowerSeries K) ^ n) *
          (((n + 1 : ℕ) : K) • (derivative F * (R.subst F)) + F * derivative (R.subst F)) *
          (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)) := by ring
    rw [h_mul, coeff_X_pow_mul']
    simp [show ¬(n ≤ n - 1) by omega]
  rw [hdH, add_mul, map_add, h_rem_zero, add_zero]
  have htrunc_eq : (PowerSeries.trunc (n + 1) Q : PowerSeries K) =
      ∑ k ∈ Finset.range (n + 1), coeff k Q • X ^ k := by
    ext m
    rw [Polynomial.coeff_coe, coeff_trunc]
    simp only [map_sum, coeff_smul, smul_eq_mul, coeff_X_pow]
    by_cases hm : m < n + 1
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm.symm]
      · intro hm'; exact absurd (Finset.mem_range.mpr hm) hm'
    · simp only [hm, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k ≠ m := fun h => hm (h ▸ Finset.mem_range.mp hk)
      simp [hkm.symm]
  rw [htrunc_eq, ← coe_substAlgHom hF_subst, map_sum, coe_substAlgHom]
  simp only [subst_smul hF_subst, subst_pow hF_subst, subst_X hF_subst, map_sum,
    Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      coeff (n - 1) (derivative (coeff k Q • F ^ k) *
        (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)) =
      if k = n then (n : K) * coeff n Q else 0 := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Derivation.map_smul, smul_mul_assoc, map_smul, smul_eq_mul]
    cases k with
    | zero =>
      simp only [pow_zero, derivative_one, zero_mul, map_zero, mul_zero]
      split_ifs with h
      · omega
      · rfl
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      rw [derivative_pow, Nat.add_sub_cancel]
      have h1 : (↑(k + 1) * F ^ k * derivative F) *
          (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n) =
          ((k + 1 : ℕ) : K) • (F ^ k * derivative F *
            (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)) := by
        simp [Algebra.smul_def, mul_assoc]
      rw [h1, map_smul, smul_eq_mul]
      have hc := coeff_pow_mul_deriv_F U hk1 hkn
      rw [Nat.add_sub_cancel] at hc
      change coeff (k + 1) Q * (↑(k + 1) * coeff (n - 1)
          (F ^ k * derivative F * ((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)) = _
      dsimp only [F] at *
      rw [hc]
      split_ifs with h
      · subst h; ring
      · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  dsimp only [Q]
  simp

/-- **Lagrange inversion theorem** (Q6402928): over a field `K` of characteristic `0`,
if `F = X * U` with `U` a unit and `G` satisfies `constantCoeff G = 0` and `F.subst G = X`,
then for every `n ≥ 1`,
`(n : K) * PowerSeries.coeff n G =
  PowerSeries.coeff (n - 1) (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n)`. -/
public theorem lagrange_inversion {K : Type*} [Field K] [CharZero K]
    (U : Units (PowerSeries K)) {G : PowerSeries K}
    (hG0 : constantCoeff G = 0)
    (hFG : (X * (U : PowerSeries K)).subst G = X)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * coeff n G =
      coeff (n - 1) (((U⁻¹ : Units (PowerSeries K)) : PowerSeries K) ^ n) := by
  have h := lagrange_inversion_comp U (G := G) (H := X) hG0 hFG hn
  rwa [subst_X (HasSubst.of_constantCoeff_zero hG0), derivative_X, one_mul] at h

end LagrangeInversion
