module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.Ring.Invertible
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Ring

/-!
# Lagrange Inversion Theorem

This file proves the formal Lagrange inversion theorem (`Q544292` in the Xerj Math observatory /
Mathlib 1000+ list) over any field `K` of characteristic `0` (`[Field K] [CharZero K]`):

Given formal power series `f g φ ψ : PowerSeries K` with `f.constantCoeff = 0`,
`g.constantCoeff = 0`, `PowerSeries.coeff 1 f ≠ 0`, `f = X * φ`, `φ * ψ = 1`, and
`f.subst g = X`:

## Main results

* `PowerSeries.lagrange_inversion_subst`: for every `H : PowerSeries K` and `n ≥ 1`,
  `(n : K) * PowerSeries.coeff n (H.subst g) = PowerSeries.coeff (n - 1) (derivative H * ψ ^ n)`.
* `PowerSeries.lagrange_inversion_pow`: for every `n ≥ 1` and `1 ≤ k ≤ n`,
  `(n : K) * PowerSeries.coeff n (g ^ k) = (k : K) * PowerSeries.coeff (n - k) (ψ ^ n)`.
* `PowerSeries.lagrange_inversion_pow_of_lt`: for every `n ≥ 1` and `n < k`,
  `PowerSeries.coeff n (g ^ k) = 0`.
* `PowerSeries.lagrange_inversion`: for every `n ≥ 1`,
  `(n : K) * PowerSeries.coeff n g = PowerSeries.coeff (n - 1) (ψ ^ n)`.
* `PowerSeries.lagrange_inversion_ringInverse`: version using `Ring.inverse φ` directly.
-/

open Finset PowerSeries

namespace LagrangeInversion

/-- If `f.subst g = X` with `f.constantCoeff = 0`, `g.constantCoeff = 0`, and `coeff 1 f ≠ 0`,
then `g.subst f = X`. -/
private lemma subst_eq_X_symm {K : Type*} [Field K] {f g : PowerSeries K}
    (hf0 : f.constantCoeff = 0) (hg0 : g.constantCoeff = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hfg : f.subst g = X) :
    g.subst f = X := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf0
  have hsg : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  let _ : Invertible (PowerSeries.coeff 1 f) := invertibleOfNonzero hf1
  let g' : PowerSeries K := f.substInv
  have hg'f : g'.subst f = X := subst_substInv_left f hf0
  have hgg' : g = g' := by
    calc
      g = PowerSeries.subst g (X : PowerSeries K) := (subst_X hsg).symm
      _ = PowerSeries.subst g (PowerSeries.subst f g') := by rw [hg'f]
      _ = PowerSeries.subst (PowerSeries.subst g f) g' := subst_comp_subst_apply hsf hsg g'
      _ = PowerSeries.subst X g' := by rw [hfg]
      _ = g' := X_subst g'
  rw [hgg', hg'f]

/-- Any power series whose first `k` coefficients vanish is divisible by `X ^ k`. -/
private lemma eq_X_pow_mul_of_coeff_zero {K : Type*} [CommRing K] (R : PowerSeries K) (k : ℕ)
    (hR : ∀ j < k, PowerSeries.coeff j R = 0) :
    ∃ Q : PowerSeries K, R = X ^ k * Q := by
  refine ⟨PowerSeries.mk fun j => PowerSeries.coeff (j + k) R, ?_⟩
  ext j
  rw [coeff_X_pow_mul']
  split_ifs with hjk
  · simp [Nat.sub_add_cancel hjk]
  · exact hR j (Nat.lt_of_not_ge hjk)

/-- Key vanishing identity: for `f = X * φ`, `φ * ψ = 1`, and `1 ≤ m < n`,
`PowerSeries.coeff (n - 1) (derivative (f ^ m) * ψ ^ n) = 0`. -/
private lemma coeff_derivative_pow_mul_inv_pow_eq_zero {K : Type*} [Field K] [CharZero K]
    {f φ ψ : PowerSeries K} (hf : f = X * φ) (hφψ : φ * ψ = 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    PowerSeries.coeff (n - 1) (derivative (f ^ m) * ψ ^ n) = 0 := by
  set d : ℕ := n - m
  have hd : 1 ≤ d := by omega
  have hdm : d + m = n := by omega
  -- `ψ ^ 2 * derivative φ = - derivative ψ` from `derivative (φ * ψ) = 0`.
  have hdψ : ψ ^ 2 * derivative φ = -derivative ψ := by
    have h0 : derivative (φ * ψ) = 0 := by rw [hφψ, derivative_one]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
    have hmul := congrArg (· * ψ) h0
    simp only [zero_mul, add_mul] at hmul
    have h1 : φ * derivative ψ * ψ = (φ * ψ) * derivative ψ := by ring
    rw [h1, hφψ, one_mul] at hmul
    have h2 : ψ * derivative φ * ψ = ψ ^ 2 * derivative φ := by ring
    rw [h2] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  -- `derivative f = φ + X * derivative φ`.
  have hdf : derivative f = φ + X * derivative φ := by
    rw [hf, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X, mul_one, add_comm]
  -- Core identity: `d • (X ^ (m - 1) * ψ ^ (d + 1) * derivative f) + derivative (X ^ m * ψ ^ d) = n • (X ^ (m - 1) * ψ ^ d)`.
  have hstep :
      X ^ (m - 1) * ψ ^ (d + 1) * derivative f =
        X ^ (m - 1) * ψ ^ d - X ^ m * ψ ^ (d - 1) * derivative ψ := by
    rw [hdf, mul_add]
    have hA : X ^ (m - 1) * ψ ^ (d + 1) * φ = X ^ (m - 1) * ψ ^ d := by
      calc
        X ^ (m - 1) * ψ ^ (d + 1) * φ
          = X ^ (m - 1) * ψ ^ d * (φ * ψ) := by rw [pow_succ]; ring
        _ = X ^ (m - 1) * ψ ^ d := by rw [hφψ, mul_one]
    have hB : X ^ (m - 1) * ψ ^ (d + 1) * (X * derivative φ) =
        -(X ^ m * ψ ^ (d - 1) * derivative ψ) := by
      have hm1 : (m - 1) + 1 = m := by omega
      have hd1 : (d - 1) + 2 = d + 1 := by omega
      calc
        X ^ (m - 1) * ψ ^ (d + 1) * (X * derivative φ)
          = (X ^ (m - 1) * X) * (ψ ^ (d - 1) * (ψ ^ 2 * derivative φ)) := by
              rw [← mul_assoc (ψ ^ (d - 1)), ← pow_add, hd1]; ring
        _ = X ^ m * (ψ ^ (d - 1) * (-derivative ψ)) := by
              rw [← pow_succ, hm1, hdψ]
        _ = -(X ^ m * ψ ^ (d - 1) * derivative ψ) := by ring
    rw [hA, hB, sub_eq_add_neg]
  have hderiv_prod :
      derivative (X ^ m * ψ ^ d) =
        (m : K) • (X ^ (m - 1) * ψ ^ d) + (d : K) • (X ^ m * ψ ^ (d - 1) * derivative ψ) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X_pow, derivative_pow,
      C_eq_algebraMap, map_natCast, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hcomb :
      (d : K) • (X ^ (m - 1) * ψ ^ (d + 1) * derivative f) + derivative (X ^ m * ψ ^ d) =
        (n : K) • (X ^ (m - 1) * ψ ^ d) := by
    rw [hstep, hderiv_prod, smul_sub]
    have hcancel :
        (d : K) • (X ^ (m - 1) * ψ ^ d) - (d : K) • (X ^ m * ψ ^ (d - 1) * derivative ψ) +
          ((m : K) • (X ^ (m - 1) * ψ ^ d) + (d : K) • (X ^ m * ψ ^ (d - 1) * derivative ψ)) =
        ((d : K) + (m : K)) • (X ^ (m - 1) * ψ ^ d) := by
      rw [add_smul]
      abel
    rw [hcancel, ← Nat.cast_add, hdm]
  -- Take `coeff (n - 1)` of both sides.
  have hcoeff := congrArg (PowerSeries.coeff (n - 1)) hcomb
  simp only [map_add, map_smul, smul_eq_mul] at hcoeff
  have hcoeff_deriv :
      PowerSeries.coeff (n - 1) (derivative (X ^ m * ψ ^ d)) =
        (n : K) * PowerSeries.coeff (n - 1) (X ^ (m - 1) * ψ ^ d) := by
    rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n),
      coeff_X_pow_mul', coeff_X_pow_mul']
    have h1 : m ≤ n := by omega
    have h2 : m - 1 ≤ n - 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    have hsub : n - 1 - (m - 1) = n - m := by omega
    have hcast : ((n - 1 : ℕ) : K) + 1 = (n : K) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
    rw [hsub, hcast, mul_comm]
  rw [hcoeff_deriv] at hcoeff
  have hzero_mul :
      (d : K) * PowerSeries.coeff (n - 1) (X ^ (m - 1) * ψ ^ (d + 1) * derivative f) = 0 := by
    have := sub_eq_zero.mpr hcoeff
    simpa [add_sub_cancel_right] using this
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm0 : PowerSeries.coeff (n - 1) (X ^ (m - 1) * ψ ^ (d + 1) * derivative f) = 0 :=
    (mul_eq_zero.mp hzero_mul).resolve_left hd_ne
  -- Express `derivative (f ^ m) * ψ ^ n` as `m • (X ^ (m - 1) * ψ ^ (d + 1) * derivative f)`.
  have hfm : derivative (f ^ m) * ψ ^ n =
      (m : K) • (X ^ (m - 1) * ψ ^ (d + 1) * derivative f) := by
    rw [derivative_pow, hf, mul_pow]
    have hn_eq : (m - 1) + (d + 1) = n := by omega
    have hψ : ψ ^ n = ψ ^ (m - 1) * ψ ^ (d + 1) := by
      conv_lhs => rw [← hn_eq]
      rw [pow_add]
    calc
      (m : PowerSeries K) * (X ^ (m - 1) * φ ^ (m - 1)) * derivative (X * φ) * ψ ^ n
        = (m : PowerSeries K) * (X ^ (m - 1) * ((φ * ψ) ^ (m - 1)) * ψ ^ (d + 1) *
            derivative (X * φ)) := by
            rw [hψ, mul_pow]; ring
      _ = (m : PowerSeries K) * (X ^ (m - 1) * ψ ^ (d + 1) * derivative (X * φ)) := by
            rw [hφψ, one_pow, mul_one]
      _ = (m : K) • (X ^ (m - 1) * ψ ^ (d + 1) * derivative (X * φ)) := by
            rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [hfm, map_smul, smul_eq_mul, hterm0, mul_zero]

/-- Diagonal term: for `f = X * φ`, `φ * ψ = 1`, and `n ≥ 1`,
`PowerSeries.coeff (n - 1) (derivative (f ^ n) * ψ ^ n) = (n : K)`. -/
private lemma coeff_derivative_pow_mul_inv_pow_self {K : Type*} [Field K]
    {f φ ψ : PowerSeries K} (hf : f = X * φ) (hφψ : φ * ψ = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff (n - 1) (derivative (f ^ n) * ψ ^ n) = (n : K) := by
  have hfn : derivative (f ^ n) * ψ ^ n = (n : K) • (X ^ (n - 1) * (ψ * derivative f)) := by
    rw [derivative_pow, hf, mul_pow]
    have hn1 : (n - 1) + 1 = n := by omega
    have hψ : ψ ^ n = ψ ^ (n - 1) * ψ := by
      conv_lhs => rw [← hn1]
      rw [pow_succ]
    calc
      (n : PowerSeries K) * (X ^ (n - 1) * φ ^ (n - 1)) * derivative (X * φ) * ψ ^ n
        = (n : PowerSeries K) * (X ^ (n - 1) * ((φ * ψ) ^ (n - 1)) * (ψ * derivative (X * φ))) := by
            rw [hψ, mul_pow]; ring
      _ = (n : PowerSeries K) * (X ^ (n - 1) * (ψ * derivative (X * φ))) := by
            rw [hφψ, one_pow, mul_one]
      _ = (n : K) • (X ^ (n - 1) * (ψ * derivative (X * φ))) := by
            rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [hfn, map_smul, smul_eq_mul, coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul]
  have hdf0 : constantCoeff (derivative f) = constantCoeff φ := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative, zero_add, Nat.cast_zero, zero_add,
      mul_one, hf, coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
  have h1 : constantCoeff ψ * constantCoeff φ = 1 := by
    have := congrArg (constantCoeff (R := K)) hφψ
    rw [map_mul, map_one, mul_comm] at this
    exact this
  rw [hdf0, h1, mul_one]

end LagrangeInversion

public section

namespace PowerSeries

/-- **Lagrange inversion theorem (general `H.subst g` form)**:
over a field `K` of characteristic `0`, if `f, g, φ, ψ : PowerSeries K` satisfy
`f.constantCoeff = 0`, `g.constantCoeff = 0`, `PowerSeries.coeff 1 f ≠ 0`, `f = X * φ`,
`φ * ψ = 1`, and `f.subst g = X`, then for every `H : PowerSeries K` and `n ≥ 1`,
`(n : K) * PowerSeries.coeff n (H.subst g) = PowerSeries.coeff (n - 1) (derivative H * ψ ^ n)`. -/
theorem lagrange_inversion_subst {K : Type*} [Field K] [CharZero K]
    {f g φ ψ : PowerSeries K}
    (hf0 : f.constantCoeff = 0) (hg0 : g.constantCoeff = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hf : f = X * φ) (hφψ : φ * ψ = 1) (hfg : f.subst g = X)
    (H : PowerSeries K) {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * PowerSeries.coeff n (H.subst g) =
      PowerSeries.coeff (n - 1) (derivative H * ψ ^ n) := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf0
  have hsg : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  have hgf : g.subst f = X := LagrangeInversion.subst_eq_X_symm hf0 hg0 hf1 hfg
  set P : PowerSeries K := H.subst g
  have hPf : P.subst f = H := by
    dsimp only [P]
    rw [subst_comp_subst_apply hsg hsf H, hgf, X_subst]
  -- Split `P = P_trunc + X ^ (n + 1) * Q`.
  let P_trunc : PowerSeries K := ∑ m ∈ Finset.range (n + 1), C (PowerSeries.coeff m P) * X ^ m
  have hP_diff : ∀ j < n + 1, PowerSeries.coeff j (P - P_trunc) = 0 := by
    intro j hj
    rw [map_sub, map_sum]
    have hsum :
        ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff j (C (PowerSeries.coeff m P) * X ^ m) =
          PowerSeries.coeff j P := by
      rw [Finset.sum_eq_single j]
      · rw [coeff_C_mul, coeff_X_pow]
        simp
      · intro m _ hmj
        rw [coeff_C_mul, coeff_X_pow]
        simp [Ne.symm hmj]
      · intro h; exact (h (Finset.mem_range.mpr hj)).elim
    rw [hsum, sub_self]
  obtain ⟨Q, hQ⟩ := LagrangeInversion.eq_X_pow_mul_of_coeff_zero (P - P_trunc) (n + 1) hP_diff
  have hP_eq : P = P_trunc + X ^ (n + 1) * Q := eq_add_of_sub_eq' hQ
  -- Substitute `f` into `P = P_trunc + X ^ (n + 1) * Q`.
  have hH_eq : H = P_trunc.subst f + f ^ (n + 1) * Q.subst f := by
    rw [← hPf, hP_eq, subst_add hsf, subst_mul hsf, subst_pow hsf, subst_X hsf]
  -- The remainder term `derivative (f ^ (n + 1) * Q.subst f) * ψ ^ n` is divisible by `X ^ n`,
  -- so its `(n - 1)`-th coefficient vanishes.
  have hrem0 : PowerSeries.coeff (n - 1) (derivative (f ^ (n + 1) * Q.subst f) * ψ ^ n) = 0 := by
    have hdiv : ∃ R : PowerSeries K, derivative (f ^ (n + 1) * Q.subst f) * ψ ^ n = X ^ n * R := by
      set Qf : PowerSeries K := Q.subst f
      rw [hf, mul_pow]
      refine ⟨((n + 1 : ℕ) : PowerSeries K) * (φ ^ (n + 1) * Qf * ψ ^ n) +
        X * (derivative (φ ^ (n + 1) * Qf) * ψ ^ n), ?_⟩
      have h1 : X ^ (n + 1) * φ ^ (n + 1) * Qf = X ^ (n + 1) * (φ ^ (n + 1) * Qf) := by
        ring
      rw [h1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X_pow, Nat.add_sub_cancel,
        C_eq_algebraMap, map_natCast, pow_succ']
      ring
    obtain ⟨R, hR⟩ := hdiv
    rw [hR, coeff_X_pow_mul']
    have hnot : ¬ n ≤ n - 1 := by omega
    simp only [hnot, ↓reduceIte]
  -- Evaluate the main sum `P_trunc.subst f`.
  have hPtrunc_subst :
      P_trunc.subst f = ∑ m ∈ Finset.range (n + 1), C (PowerSeries.coeff m P) * f ^ m := by
    dsimp only [P_trunc]
    rw [← coe_substAlgHom hsf, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, C_eq_algebraMap, AlgHom.commutes, coe_substAlgHom, subst_X hsf]
  rw [hH_eq, map_add, add_mul, map_add, hrem0, add_zero, hPtrunc_subst, map_sum, Finset.sum_mul,
    map_sum]
  rw [Finset.sum_eq_single n]
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero, mul_assoc,
      coeff_C_mul, LagrangeInversion.coeff_derivative_pow_mul_inv_pow_self hf hφψ hn, mul_comm]
  · intro m hm hmn
    have hm_lt : m < n := by
      rw [Finset.mem_range] at hm
      omega
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero, mul_assoc,
      coeff_C_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · rw [LagrangeInversion.coeff_derivative_pow_mul_inv_pow_eq_zero hf hφψ hm_pos hm_lt, mul_zero]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- **Lagrange inversion theorem (`g ^ k` form)**: for `n ≥ 1` and `1 ≤ k ≤ n`,
`(n : K) * PowerSeries.coeff n (g ^ k) = (k : K) * PowerSeries.coeff (n - k) (ψ ^ n)`. -/
theorem lagrange_inversion_pow {K : Type*} [Field K] [CharZero K]
    {f g φ ψ : PowerSeries K}
    (hf0 : f.constantCoeff = 0) (hg0 : g.constantCoeff = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hf : f = X * φ) (hφψ : φ * ψ = 1) (hfg : f.subst g = X)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n : K) * PowerSeries.coeff n (g ^ k) = (k : K) * PowerSeries.coeff (n - k) (ψ ^ n) := by
  have hsg : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  have h := lagrange_inversion_subst hf0 hg0 hf1 hf hφψ hfg (X ^ k) hn
  rw [subst_pow hsg, subst_X hsg, derivative_X_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul'] at h
  have hle : k - 1 ≤ n - 1 := by omega
  simp only [hle, ↓reduceIte] at h
  have hsub : n - 1 - (k - 1) = n - k := by omega
  rwa [hsub] at h

/-- **Lagrange inversion theorem (`g ^ k` vanishing for `n < k`)**: for `n ≥ 1` and `n < k`,
`PowerSeries.coeff n (g ^ k) = 0`. -/
theorem lagrange_inversion_pow_of_lt {K : Type*} [Field K] [CharZero K]
    {f g φ ψ : PowerSeries K}
    (hf0 : f.constantCoeff = 0) (hg0 : g.constantCoeff = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hf : f = X * φ) (hφψ : φ * ψ = 1) (hfg : f.subst g = X)
    {n k : ℕ} (hn : 1 ≤ n) (hnk : n < k) :
    PowerSeries.coeff n (g ^ k) = 0 := by
  have hsg : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  have h := lagrange_inversion_subst hf0 hg0 hf1 hf hφψ hfg (X ^ k) hn
  rw [subst_pow hsg, subst_X hsg, derivative_X_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul'] at h
  have hnot : ¬ k - 1 ≤ n - 1 := by omega
  simp only [hnot, ↓reduceIte, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- **Lagrange inversion theorem (standard `k = 1` form)**: for every `n ≥ 1`,
`(n : K) * PowerSeries.coeff n g = PowerSeries.coeff (n - 1) (ψ ^ n)`. -/
theorem lagrange_inversion {K : Type*} [Field K] [CharZero K]
    {f g φ ψ : PowerSeries K}
    (hf0 : f.constantCoeff = 0) (hg0 : g.constantCoeff = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hf : f = X * φ) (hφψ : φ * ψ = 1) (hfg : f.subst g = X)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * PowerSeries.coeff n g = PowerSeries.coeff (n - 1) (ψ ^ n) := by
  simpa using lagrange_inversion_pow hf0 hg0 hf1 hf hφψ hfg hn le_rfl hn

/-- **Lagrange inversion theorem (`Ring.inverse` form)**: using `Ring.inverse φ` directly without
an explicit inverse parameter `ψ`. -/
theorem lagrange_inversion_ringInverse {K : Type*} [Field K] [CharZero K]
    {f g φ : PowerSeries K}
    (hf0 : f.constantCoeff = 0) (hg0 : g.constantCoeff = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hf : f = X * φ) (hfg : f.subst g = X)
    (H : PowerSeries K) {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * PowerSeries.coeff n (H.subst g) =
      PowerSeries.coeff (n - 1) (derivative H * (Ring.inverse φ) ^ n) := by
  have hφ0 : φ.constantCoeff ≠ 0 := by
    have h1 : PowerSeries.coeff 1 f = φ.constantCoeff := by
      rw [hf, coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    rwa [← h1]
  have hφ_unit : IsUnit φ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hφ0)
  exact lagrange_inversion_subst hf0 hg0 hf1 hf (Ring.mul_inverse_cancel φ hφ_unit) hfg H hn

end PowerSeries

end
