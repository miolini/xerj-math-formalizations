/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Amitsur–Levitzki Theorem

This file formalizes the **Amitsur–Levitzki theorem** (Shimshon A. Amitsur and Jacob Levitzki,
*Minimal identities for algebras*, Proc. Amer. Math. Soc. 1:449–463, 1950; Xerj Math `Q4746948`):

For any commutative ring `R`, any `n : ℕ`, and any `2n` matrices `A₀, ..., A_{2n-1} ∈ Mₙ(R)`,
the standard polynomial of degree `2n` vanishes identically:
```
S_{2n}(A₀, ..., A_{2n-1}) = ∑_{σ ∈ S_{2n}} sgn(σ) · ∏_{i} A_{σ(i)} = 0.
```

The proof follows Rosset's (1976) exterior-algebra / Cayley–Hamilton argument over `ℚ`,
combined with Jacobi's derivative formula for the characteristic polynomial to prove that a
matrix over any commutative `ℚ`-algebra with `tr(C^k) = 0` for all `1 ≤ k ≤ n` satisfies `C^n = 0`,
and then transfers the identity from `ℚ` to `ℤ` and to any commutative ring `R` via
standard basis matrices and multilinearity.

## Main results

* `AmitsurLevitzki.standardPoly`: the standard polynomial `S_m(A) = ∑_{σ ∈ S_m} sgn(σ) • ∏ i, A (σ i)`.
* `AmitsurLevitzki.trace_pow_eq_zero_imp_pow_eq_zero`: over any commutative `ℚ`-algebra `S`,
  if `M : Matrix (Fin n) (Fin n) S` satisfies `M^k.trace = 0` for all `1 ≤ k ≤ n`, then `M ^ n = 0`.
* `AmitsurLevitzki.amitsur_levitzki_rat`: Amitsur–Levitzki over `ℚ`.
* `AmitsurLevitzki.amitsur_levitzki_int`: Amitsur–Levitzki over `ℤ`.
* `AmitsurLevitzki.amitsur_levitzki`: **Amitsur–Levitzki theorem** for any `CommRing R`.
* `AmitsurLevitzki.amitsur_levitzki_of_ge`: generalization to any `m ≥ 2 * n`.
-/

open scoped BigOperators

namespace AmitsurLevitzki

public section

/-- Ordered product `f 0 * f 1 * ... * f (m - 1)` in a (possibly non-commutative) ring `A`. -/
def finProd {m : ℕ} {A : Type*} [Ring A] : (Fin m → A) → A :=
  match m with
  | 0 => fun _ => 1
  | _ + 1 => fun f => f 0 * finProd (fun i => f i.succ)

private lemma finProd_zero {A : Type*} [Ring A] (f : Fin 0 → A) : finProd f = 1 := rfl

private lemma finProd_succ {m : ℕ} {A : Type*} [Ring A] (f : Fin (m + 1) → A) :
    finProd f = f 0 * finProd (fun i => f i.succ) := rfl

private lemma finProd_castSucc {m : ℕ} {A : Type*} [Ring A] (f : Fin (m + 1) → A) :
    finProd f = finProd (fun i : Fin m => f i.castSucc) * f (Fin.last m) := by
  induction m with
  | zero => simp [finProd]
  | succ m ih =>
    rw [finProd_succ, ih (fun i => f i.succ), finProd_succ, mul_assoc]
    rfl

private lemma finProd_map_matrix {m n : ℕ} {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (A : Fin m → Matrix (Fin n) (Fin n) R) :
    (finProd A).map φ = finProd (fun i => (A i).map φ) := by
  induction m with
  | zero =>
    ext i j
    simp only [finProd_zero, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [finProd_succ, finProd_succ, ← ih (fun i => A i.succ)]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

/-- The standard polynomial of degree `m` evaluated on `m` elements of a ring `A`:
`S_m(a₀, ..., a_{m-1}) = ∑_{σ ∈ S_m} sgn(σ) • (a_{σ(0)} * ... * a_{σ(m-1)})`. -/
def standardPoly {m : ℕ} {A : Type*} [Ring A] (f : Fin m → A) : A :=
  ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • finProd (fun i => f (σ i))

/-! ### Step 1: Newton's identities / trace-zero nilpotence over any commutative `ℚ`-algebra -/

section TraceNilpotent

open Polynomial Matrix

private lemma derivative_prod_fin {S : Type*} [CommRing S] (n : ℕ) (f : Fin n → Polynomial S) :
    Polynomial.derivative (∏ i : Fin n, f i) =
      ∑ k : Fin n, Polynomial.derivative (f k) * ∏ i ∈ Finset.univ.erase k, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Polynomial.derivative_mul, ih, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · congr 1
      have h : ∏ i : Fin n, f i.succ = ∏ i ∈ Finset.univ.erase 0, f i := by
        have hbi : Finset.univ.erase (0 : Fin (n + 1)) = Finset.univ.image Fin.succ := by
          ext x
          cases x using Fin.cases with
          | zero => simp
          | succ j => simp
        rw [hbi, Finset.prod_image (fun a _ b _ h => Fin.succ_inj.mp h)]
      rw [h]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hprod : ∏ i ∈ Finset.univ.erase (Fin.succ k), f i =
          f 0 * ∏ i ∈ Finset.univ.erase k, f (Fin.succ i) := by
        have hbi : Finset.univ.erase (Fin.succ k) =
            insert 0 ((Finset.univ.erase k).image Fin.succ) := by
          ext x
          cases x using Fin.cases with
          | zero => simp [eq_comm, Fin.succ_ne_zero]
          | succ j => simp [Fin.succ_inj]
        rw [hbi, Finset.prod_insert (by simp),
          Finset.prod_image (fun a _ b _ h => Fin.succ_inj.mp h)]
      rw [hprod]
      ring

private lemma derivative_det_charmatrix {n : ℕ} {S : Type*} [CommRing S]
    (M : Matrix (Fin n) (Fin n) S) :
    Polynomial.derivative M.charpoly = (Matrix.adjugate (Matrix.charmatrix M)).trace := by
  rw [Matrix.charpoly, Matrix.det_apply']
  rw [map_sum Polynomial.derivative]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      Polynomial.derivative (((Equiv.Perm.sign σ : ℤ) : Polynomial S) * ∏ i : Fin n, Matrix.charmatrix M (σ i) i) =
      ∑ k : Fin n, ((Equiv.Perm.sign σ : ℤ) : Polynomial S) *
        (Polynomial.derivative (Matrix.charmatrix M (σ k) k) *
          ∏ i ∈ Finset.univ.erase k, Matrix.charmatrix M (σ i) i) := by
    intro σ
    rw [Polynomial.derivative_mul, Polynomial.derivative_intCast, zero_mul,
      zero_add, derivative_prod_fin, Finset.mul_sum]
  have hsum_eq :
      (∑ σ : Equiv.Perm (Fin n),
        Polynomial.derivative (((Equiv.Perm.sign σ : ℤ) : Polynomial S) * ∏ i : Fin n, Matrix.charmatrix M (σ i) i)) =
      ∑ σ : Equiv.Perm (Fin n), ∑ k : Fin n, ((Equiv.Perm.sign σ : ℤ) : Polynomial S) *
        (Polynomial.derivative (Matrix.charmatrix M (σ k) k) *
          ∏ i ∈ Finset.univ.erase k, Matrix.charmatrix M (σ i) i) :=
    Finset.sum_congr rfl fun σ _ => hterm σ
  rw [hsum_eq]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.adjugate_apply, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσk : σ k = k
  · have hderiv : Polynomial.derivative (Matrix.charmatrix M (σ k) k) = 1 := by
      have hcm : Matrix.charmatrix M (σ k) k = X - C (M k k) := by
        rw [hσk]; exact Matrix.charmatrix_apply_eq M k
      rw [hcm, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
    have hupd : (∏ i : Fin n, Matrix.updateRow (Matrix.charmatrix M) k (Pi.single k 1) (σ i) i) =
        ∏ i ∈ Finset.univ.erase k, Matrix.charmatrix M (σ i) i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hk1 : Matrix.updateRow (Matrix.charmatrix M) k (Pi.single k 1) (σ k) k = 1 := by
        rw [hσk, Matrix.updateRow_self, Pi.single_eq_same]
      rw [hk1, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : σ i ≠ k := fun h => (Finset.mem_erase.mp hi).1 (σ.injective (h.trans hσk.symm))
      rw [Matrix.updateRow_ne hik]
    rw [hderiv, one_mul, hupd]
  · have hderiv : Polynomial.derivative (Matrix.charmatrix M (σ k) k) = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ hσk, Polynomial.derivative_neg,
        Polynomial.derivative_C, neg_zero]
    have hupd : (∏ i : Fin n, Matrix.updateRow (Matrix.charmatrix M) k (Pi.single k 1) (σ i) i) = 0 := by
      let j := σ.symm k
      have hj : σ j = k := σ.apply_symm_apply k
      have hjk : j ≠ k := fun h => hσk (h ▸ hj)
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hj, Matrix.updateRow_self, Pi.single_eq_of_ne hjk]
    rw [hderiv, zero_mul, mul_zero, hupd, mul_zero]

private lemma coeff_adjugate_charmatrix_eq_zero {n : ℕ} {S : Type*} [CommRing S]
    (M : Matrix (Fin n) (Fin n) S) (i j : Fin n) {k : ℕ} (hk : n ≤ k) :
    ((Matrix.adjugate (Matrix.charmatrix M) i j).coeff k) = 0 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply']
  rw [← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Polynomial.lcoeff_apply]
  have hcast : (((Equiv.Perm.sign σ : ℤ) : Polynomial S) *
      ∏ l : Fin n, Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ l) l) =
      C ((Equiv.Perm.sign σ : ℤ) : S) *
        ∏ l : Fin n, Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ l) l := by
    simp
  rw [hcast, Polynomial.coeff_C_mul]
  have hdeg : (∏ l : Fin n, Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ l) l).natDegree < n := by
    have hprod_le : (∏ l : Fin n, Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ l) l).natDegree ≤
        ∑ l ∈ Finset.univ.erase (σ.symm j),
          (Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ l) l).natDegree := by
      have hmul : (∏ l : Fin n, Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ l) l) =
          (Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ (σ.symm j)) (σ.symm j)) *
          ∏ l ∈ Finset.univ.erase (σ.symm j),
            Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ l) l :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm j))).symm
      rw [hmul]
      have h0 : (Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ (σ.symm j)) (σ.symm j)).natDegree = 0 := by
        rw [σ.apply_symm_apply, Matrix.updateRow_self]
        by_cases h1 : σ.symm j = i
        · rw [h1, Pi.single_eq_same, Polynomial.natDegree_one]
        · rw [Pi.single_eq_of_ne h1, Polynomial.natDegree_zero]
      exact le_trans (Polynomial.natDegree_mul_le) (by rw [h0, zero_add]; exact Polynomial.natDegree_prod_le _ _)
    have hterm_le : ∀ l ∈ Finset.univ.erase (σ.symm j),
        (Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ l) l).natDegree ≤ 1 := by
      intro l hl
      have hne : σ l ≠ j := fun h => (Finset.mem_erase.mp hl).1 (σ.injective (h.trans (σ.apply_symm_apply j).symm))
      rw [Matrix.updateRow_ne hne]
      simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply]
      split_ifs
      · simpa using Polynomial.natDegree_X_sub_C_le (M (σ l) l)
      · simp
    have hsum_le : ∑ l ∈ Finset.univ.erase (σ.symm j),
        (Matrix.updateRow (Matrix.charmatrix M) j (Pi.single i 1) (σ l) l).natDegree ≤ n - 1 := by
      calc _ ≤ ∑ _l ∈ Finset.univ.erase (σ.symm j), (1 : ℕ) := Finset.sum_le_sum hterm_le
        _ = (Finset.univ.erase (σ.symm j)).card := by simp
        _ = n - 1 := by simp [Finset.card_erase_of_mem]
    have hn_pos : 0 < n := Fin.pos i
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hk), mul_zero]

/-- If `M : Matrix (Fin n) (Fin n) S` over a commutative `ℚ`-algebra `S` has
`trace (M ^ k) = 0` for all `1 ≤ k ≤ n`, then `M ^ n = 0`. -/
theorem trace_pow_eq_zero_imp_pow_eq_zero {n : ℕ} {S : Type*} [CommRing S] [Algebra ℚ S]
    (M : Matrix (Fin n) (Fin n) S)
    (htrace : ∀ k : ℕ, 1 ≤ k → k ≤ n → (M ^ k).trace = 0) :
    M ^ n = 0 := by
  by_cases hnt : Nontrivial S
  swap
  · have : Subsingleton S := not_nontrivial_iff_subsingleton.mp hnt
    exact Subsingleton.elim _ _
  by_cases hn : n = 0
  · subst hn; ext i; exact Fin.elim0 i
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let A : Matrix (Fin n) (Fin n) (Polynomial S) := Matrix.adjugate (Matrix.charmatrix M)
    let B : ℕ → Matrix (Fin n) (Fin n) S := fun k => A.map (fun p => p.coeff k)
    have hB_zero : ∀ k : ℕ, n ≤ k → B k = 0 := by
      intro k hk; ext i j; exact coeff_adjugate_charmatrix_eq_zero M i j hk
    have hmul : Matrix.charmatrix M * A = M.charpoly • (1 : Matrix (Fin n) (Fin n) (Polynomial S)) :=
      Matrix.mul_adjugate (Matrix.charmatrix M)
    have hcoeff_mul : ∀ k : ℕ,
        (if k = 0 then (0 : Matrix (Fin n) (Fin n) S) else B (k - 1)) - M * B k =
          M.charpoly.coeff k • (1 : Matrix (Fin n) (Fin n) S) := by
      intro k
      ext i j
      have hij := congrArg (fun P => (P i j).coeff k) hmul
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.charmatrix_apply, Matrix.diagonal_apply] at hij
      have hlhs : (∑ l : Fin n, ((if i = l then X else 0) - C (M i l)) * A l j).coeff k =
          (if k = 0 then 0 else B (k - 1) i j) - ∑ l : Fin n, M i l * B k l j := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        have hsum : ∑ l : Fin n, (Polynomial.lcoeff S k) (((if i = l then X else 0) - C (M i l)) * A l j) =
            ∑ l : Fin n, ((if i = l then (X * A l j).coeff k else 0) - M i l * (A l j).coeff k) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Polynomial.lcoeff_apply, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          split_ifs with hil
          · rfl
          · simp
        rw [hsum, Finset.sum_sub_distrib]
        have hite : (∑ l : Fin n, if i = l then (X * A l j).coeff k else 0) = (X * A i j).coeff k := by
          rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm]) (fun h => absurd (Finset.mem_univ i) h)]
          simp
        rw [hite]
        congr 1
        cases k with
        | zero => simp
        | succ k => simp [B, Polynomial.coeff_X_mul]
      have hrhs : (M.charpoly * if i = j then (1 : Polynomial S) else 0).coeff k =
          M.charpoly.coeff k * (if i = j then 1 else 0) := by
        split_ifs <;> simp
      rw [hlhs, hrhs] at hij
      cases k with
      | zero => simpa [B, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using hij
      | succ k => simpa [B, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using hij
    have hB_formula : ∀ j : ℕ, j ≤ n - 1 →
        B (n - 1 - j) = ∑ r ∈ Finset.range (j + 1), M.charpoly.coeff (n - r) • M ^ (j - r) := by
      intro j
      induction j with
      | zero =>
        intro _
        have h := hcoeff_mul n
        have hBn : B n = 0 := hB_zero n (le_refl n)
        simp only [hn, ↓reduceIte, hBn, mul_zero, sub_zero] at h
        simpa using h
      | succ j ih =>
        intro hj
        have h := hcoeff_mul (n - 1 - j)
        have hne0 : n - 1 - j ≠ 0 := by omega
        have hsub1 : n - 1 - j - 1 = n - 1 - (j + 1) := by omega
        simp only [hne0, ↓reduceIte, hsub1] at h
        have hB_prev : B (n - 1 - (j + 1)) =
            M.charpoly.coeff (n - 1 - j) • (1 : Matrix (Fin n) (Fin n) S) + M * B (n - 1 - j) := by
          rw [← h]; abel
        rw [hB_prev, ih (by omega), Finset.mul_sum]
        conv_rhs => rw [Finset.sum_range_succ]
        have hidx : n - (j + 1) = n - 1 - j := by omega
        rw [hidx, Nat.sub_self, pow_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Algebra.mul_smul_comm, ← pow_succ']
        have hpow : j - r + 1 = j + 1 - r := by omega
        rw [hpow]
    have hB_trace_zero : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
        (B (n - 1 - j)).trace = M.charpoly.coeff (n - j) * (n : S) := by
      intro j hj1 hj2
      rw [hB_formula j hj2, Matrix.trace_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have hrest : ∑ r ∈ Finset.range j, (M.charpoly.coeff (n - r) • M ^ (j - r)).trace = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_lt : r < j := Finset.mem_range.mp hr
        rw [Matrix.trace_smul, htrace (j - r) (by omega) (by omega), smul_zero]
      rw [hrest, zero_add]
    have hcoeff_zero : ∀ j : ℕ, 1 ≤ j → j ≤ n → M.charpoly.coeff (n - j) = 0 := by
      intro j hj1 hj2
      by_cases hjn : j = n
      · rw [hjn, Nat.sub_self]
        have h0 := hcoeff_mul 0
        simp only [↓reduceIte, zero_sub] at h0
        have htr := congrArg Matrix.trace h0
        have hB0 : B 0 = B (n - 1 - (n - 1)) := by rw [Nat.sub_self]
        rw [Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul, hB0, hB_formula (n - 1) (le_refl _), Finset.mul_sum] at htr
        have hm_tr : (M * ∑ r ∈ Finset.range n, M.charpoly.coeff (n - r) • M ^ (n - 1 - r)).trace = 0 := by
          rw [Finset.mul_sum, Matrix.trace_sum]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_lt : r < n := Finset.mem_range.mp hr
          rw [Algebra.mul_smul_comm, ← pow_succ', Matrix.trace_smul]
          have hpow : n - 1 - r + 1 = n - r := by omega
          rw [hpow, htrace (n - r) (by omega) (by omega), smul_zero]
        have hrange : n - 1 + 1 = n := by omega
        rw [hrange] at htr
        rw [Finset.mul_sum] at hm_tr
        rw [hm_tr, neg_zero] at htr
        have hmul_n : (n : S) * M.charpoly.coeff 0 = 0 := by
          rw [mul_comm]; exact htr.symm
        have hdiv := congrArg (fun x => (n : ℚ)⁻¹ • x) hmul_n
        have hq : ((n : ℚ)⁻¹ * (n : ℚ) : ℚ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
        rw [smul_zero, ← smul_mul_assoc, Algebra.smul_def, ← map_natCast (algebraMap ℚ S),
          ← map_mul, hq, map_one, one_mul] at hdiv
        exact hdiv
      · have hj_le : j ≤ n - 1 := by omega
        have hderiv := congrArg (fun p : Polynomial S => p.coeff (n - 1 - j))
          (derivative_det_charmatrix M)
        rw [Polynomial.coeff_derivative] at hderiv
        have htr_map : (A.trace).coeff (n - 1 - j) = (B (n - 1 - j)).trace := by
          simp only [Matrix.trace, Matrix.diag, B, Matrix.map_apply, ← Polynomial.lcoeff_apply, map_sum]
        rw [htr_map] at hderiv
        have hidx : n - 1 - j + 1 = n - j := by omega
        rw [hidx] at hderiv
        rw [hB_trace_zero j hj1 hj_le] at hderiv
        have hcast : ((n - 1 - j : ℕ) : S) + 1 = (n : S) - (j : S) := by
          rw [← Nat.cast_add_one, hidx, Nat.cast_sub (by omega)]
        rw [hcast] at hderiv
        have hjmul : (j : S) * M.charpoly.coeff (n - j) = 0 := by
          calc (j : S) * M.charpoly.coeff (n - j)
              = M.charpoly.coeff (n - j) * (n : S) - M.charpoly.coeff (n - j) * ((n : S) - (j : S)) := by ring
            _ = 0 := by rw [← hderiv, sub_self]
        have hdiv := congrArg (fun x => (j : ℚ)⁻¹ • x) hjmul
        have hq : ((j : ℚ)⁻¹ * (j : ℚ) : ℚ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
        rw [smul_zero, ← smul_mul_assoc, Algebra.smul_def, ← map_natCast (algebraMap ℚ S),
          ← map_mul, hq, map_one, one_mul] at hdiv
        exact hdiv
    have hchar : M.charpoly = X ^ n := by
      ext k
      by_cases hk : k = n
      · rw [hk, Polynomial.coeff_X_pow_self]
        have hdeg : M.charpoly.natDegree = n := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact (congrArg (fun d => M.charpoly.coeff d) hdeg.symm).trans
          (Matrix.charpoly_monic M).leadingCoeff
      · simp only [Polynomial.coeff_X_pow, hk, ↓reduceIte]
        by_cases hlt : k < n
        · have := hcoeff_zero (n - k) (by omega) (by omega)
          rwa [Nat.sub_sub_self (by omega)] at this
        · have hgt : n < k := by omega
          have hdeg : M.charpoly.natDegree ≤ n := by
            rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
    have hch := Matrix.aeval_self_charpoly M
    rwa [hchar, map_pow, Polynomial.aeval_X] at hch

end TraceNilpotent

/-! ### Step 2: Finite-dimensional exterior algebra over `ℚ` -/

section ExteriorAlgebraModel

/-- Exterior algebra over `ℚ` on `m` generators, represented as functions `Finset (Fin m) → ℚ`. -/
private def ExtAlg (m : ℕ) : Type := Finset (Fin m) → ℚ

private instance (m : ℕ) : AddCommGroup (ExtAlg m) := Pi.addCommGroup
private instance (m : ℕ) : Module ℚ (ExtAlg m) := Pi.module _ _ _

/-- Number of inversions between two disjoint subsets `s, t : Finset (Fin m)`. -/
private def invCount {m : ℕ} (s t : Finset (Fin m)) : ℕ :=
  ((s ×ˢ t).filter (fun p => p.2 < p.1)).card

private def extSign {m : ℕ} (s t : Finset (Fin m)) : ℚ :=
  if Even (invCount s t) then 1 else -1

private lemma extSign_sq {m : ℕ} (s t : Finset (Fin m)) : extSign s t * extSign s t = 1 := by
  unfold extSign; split_ifs <;> norm_num

private lemma invCount_union_left {m : ℕ} {s t u : Finset (Fin m)} (hst : Disjoint s t) :
    invCount (s ∪ t) u = invCount s u + invCount t u := by
  unfold invCount
  have hpart : ((s ∪ t) ×ˢ u).filter (fun p => p.2 < p.1) =
      (s ×ˢ u).filter (fun p => p.2 < p.1) ∪ (t ×ˢ u).filter (fun p => p.2 < p.1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  have hdisj : Disjoint ((s ×ˢ u).filter (fun p => p.2 < p.1))
      ((t ×ˢ u).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.mp hst h1.1.1 h2.1.1
  rw [hpart, Finset.card_union_of_disjoint hdisj]

private lemma invCount_union_right {m : ℕ} {s t u : Finset (Fin m)} (htu : Disjoint t u) :
    invCount s (t ∪ u) = invCount s t + invCount s u := by
  unfold invCount
  have hpart : (s ×ˢ (t ∪ u)).filter (fun p => p.2 < p.1) =
      (s ×ˢ t).filter (fun p => p.2 < p.1) ∪ (s ×ˢ u).filter (fun p => p.2 < p.1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  have hdisj : Disjoint ((s ×ˢ t).filter (fun p => p.2 < p.1))
      ((s ×ˢ u).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.mp htu h1.1.2 h2.1.2
  rw [hpart, Finset.card_union_of_disjoint hdisj]

private lemma invCount_add_symm {m : ℕ} {s t : Finset (Fin m)} (hst : Disjoint s t) :
    invCount s t + invCount t s = s.card * t.card := by
  unfold invCount
  have himg : ((t ×ˢ s).filter (fun p => p.2 < p.1)).image Prod.swap =
      (s ×ˢ t).filter (fun p => p.1 < p.2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨⟨hy, hx⟩, hlt⟩, rfl, rfl⟩; exact ⟨⟨hx, hy⟩, hlt⟩
    · rintro ⟨⟨hx, hy⟩, hlt⟩; exact ⟨b, a, ⟨⟨hy, hx⟩, hlt⟩, rfl, rfl⟩
  have hcard_swap : ((t ×ˢ s).filter (fun p => p.2 < p.1)).card =
      ((s ×ˢ t).filter (fun p => p.1 < p.2)).card := by
    rw [← himg, Finset.card_image_of_injective _ Prod.swap_injective]
  rw [hcard_swap]
  have hpart : (s ×ˢ t).filter (fun p => p.2 < p.1) ∪ (s ×ˢ t).filter (fun p => p.1 < p.2) =
      s ×ˢ t := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro ⟨ha, hb⟩
      have hne : a ≠ b := fun h => Finset.disjoint_left.mp hst ha (h ▸ hb)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨⟨ha, hb⟩, h⟩
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
  have hdisj : Disjoint ((s ×ˢ t).filter (fun p => p.2 < p.1))
      ((s ×ˢ t).filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact asymm h1.2 h2.2
  rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_product]

private lemma extSign_add (a b : ℕ) :
    (if Even (a + b) then (1 : ℚ) else -1) =
      (if Even a then 1 else -1) * (if Even b then 1 else -1) := by
  by_cases ha : Even a <;> by_cases hb : Even b
  · have : Even (a + b) := ha.add hb; simp [ha, hb, this]
  · have hodd : Odd b := Nat.not_even_iff_odd.mp hb
    have hnot : ¬ Even (a + b) := Nat.not_even_iff_odd.mpr (ha.add_odd hodd)
    simp [ha, hb, hnot]
  · have hodd : Odd a := Nat.not_even_iff_odd.mp ha
    have hnot : ¬ Even (a + b) := Nat.not_even_iff_odd.mpr (hodd.add_even hb)
    simp [ha, hb, hnot]
  · have hoa : Odd a := Nat.not_even_iff_odd.mp ha
    have hob : Odd b := Nat.not_even_iff_odd.mp hb
    have hev : Even (a + b) := hoa.add_odd hob
    simp [ha, hb, hev]

private lemma extSign_comm {m : ℕ} {s t : Finset (Fin m)} (hst : Disjoint s t) :
    extSign s t = (if Even (s.card * t.card) then 1 else -1) * extSign t s := by
  have h1 := invCount_add_symm hst
  have h2 := congrArg (fun k => if Even k then (1 : ℚ) else -1) h1
  rw [extSign_add] at h2
  change extSign s t * extSign t s = if Even (s.card * t.card) then 1 else -1 at h2
  calc extSign s t = extSign s t * (extSign t s * extSign t s) := by rw [extSign_sq, mul_one]
    _ = (extSign s t * extSign t s) * extSign t s := by ring
    _ = (if Even (s.card * t.card) then 1 else -1) * extSign t s := by rw [h2]

private def extMul {m : ℕ} (x y : ExtAlg m) : ExtAlg m :=
  fun u => ∑ s ∈ u.powerset, ∑ t ∈ u.powerset,
    if s ∪ t = u ∧ Disjoint s t then extSign s t * x s * y t else 0

private def extOne {m : ℕ} : ExtAlg m := fun u => if u = ∅ then 1 else 0

private lemma extMul_apply_single {m : ℕ} (x y : ExtAlg m) (u : Finset (Fin m)) :
    extMul x y u = ∑ s ∈ u.powerset, if Disjoint s (u \ s) then
      extSign s (u \ s) * x s * y (u \ s) else 0 := by
  unfold extMul
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_sub : s ⊆ u := Finset.mem_powerset.mp hs
  have hts : ∀ t ∈ u.powerset, (s ∪ t = u ∧ Disjoint s t) ↔ t = u \ s := by
    intro t _
    constructor
    · rintro ⟨hun, hdisj⟩
      ext a
      simp only [Finset.mem_sdiff]
      constructor
      · intro ha
        have hau : a ∈ u := hun ▸ Finset.mem_union_right s ha
        exact ⟨hau, fun has => Finset.disjoint_left.mp hdisj has ha⟩
      · rintro ⟨hau, has⟩
        have haun : a ∈ s ∪ t := hun.symm ▸ hau
        exact (Finset.mem_union.mp haun).resolve_left has
    · rintro rfl
      exact ⟨Finset.union_sdiff_of_subset hs_sub, disjoint_sdiff_self_right⟩
  have hmem : u \ s ∈ u.powerset := Finset.mem_powerset.mpr Finset.sdiff_subset
  rw [Finset.sum_eq_single (u \ s)]
  · rw [Finset.union_sdiff_of_subset hs_sub]
    simp only [disjoint_sdiff_self_right, and_self, ↓reduceIte]
  · intro t ht hne
    have hnot : ¬ (s ∪ t = u ∧ Disjoint s t) := fun h => hne ((hts t ht).mp h)
    simp [hnot]
  · intro hnot; exact absurd hmem hnot

private instance (m : ℕ) : Ring (ExtAlg m) where
  mul := extMul
  one := extOne
  mul_assoc x y z := by
    funext u
    change extMul (extMul x y) z u = extMul x (extMul y z) u
    simp only [extMul]
    -- Expand both sides as triple sums over s, t, w ⊆ u
    have hlhs : (∑ st ∈ u.powerset, ∑ w ∈ u.powerset,
        if st ∪ w = u ∧ Disjoint st w then
          extSign st w * (∑ s ∈ st.powerset, ∑ t ∈ st.powerset,
            if s ∪ t = st ∧ Disjoint s t then extSign s t * x s * y t else 0) * z w
        else 0) =
        ∑ s ∈ u.powerset, ∑ t ∈ u.powerset, ∑ w ∈ u.powerset,
          if s ∪ t ∪ w = u ∧ Disjoint s t ∧ Disjoint (s ∪ t) w then
            extSign (s ∪ t) w * extSign s t * x s * y t * z w
          else 0 := by
      have h1 : ∀ st ∈ u.powerset, ∀ w ∈ u.powerset,
          (if st ∪ w = u ∧ Disjoint st w then
            extSign st w * (∑ s ∈ st.powerset, ∑ t ∈ st.powerset,
              if s ∪ t = st ∧ Disjoint s t then extSign s t * x s * y t else 0) * z w
          else 0) =
          ∑ s ∈ u.powerset, ∑ t ∈ u.powerset,
            if st ∪ w = u ∧ Disjoint st w ∧ s ∪ t = st ∧ Disjoint s t then
              extSign st w * extSign s t * x s * y t * z w
            else 0 := by
        intro st hst w hw
        split_ifs with hstw
        · rw [Finset.mul_sum, Finset.sum_mul]
          have hsub : st.powerset ⊆ u.powerset := fun s hs =>
            Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hs)
              (Finset.mem_powerset.mp hst))
          rw [← Finset.sum_subset hsub (fun s _ hnot => by
            refine Finset.sum_eq_zero fun t _ => ?_
            split_ifs with hc
            · exact absurd (Finset.mem_powerset.mpr (hc.2.2.1 ▸ Finset.subset_union_left)) hnot
            · rfl)]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          rw [← Finset.sum_subset hsub (fun t _ hnot => by
            split_ifs with hc
            · exact absurd (Finset.mem_powerset.mpr (hc.2.2.1 ▸ Finset.subset_union_right)) hnot
            · rfl)]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with hc1 hc2 hc2
          · ring
          · exact absurd ⟨hstw.1, hstw.2, hc1.1, hc1.2⟩ hc2
          · exact absurd ⟨hc2.2.2.1, hc2.2.2.2⟩ hc1
          · simp
        · refine (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_).symm
          split_ifs with hc
          · exact absurd ⟨hc.1, hc.2.1⟩ hstw
          · rfl
      rw [Finset.sum_congr rfl (fun st hst => Finset.sum_congr rfl (h1 st hst))]
      rw [Finset.sum_comm]
      have h2 : (∑ w ∈ u.powerset, ∑ st ∈ u.powerset, ∑ s ∈ u.powerset, ∑ t ∈ u.powerset,
          if st ∪ w = u ∧ Disjoint st w ∧ s ∪ t = st ∧ Disjoint s t then
            extSign st w * extSign s t * x s * y t * z w else 0) =
          ∑ s ∈ u.powerset, ∑ t ∈ u.powerset, ∑ w ∈ u.powerset, ∑ st ∈ u.powerset,
          if st ∪ w = u ∧ Disjoint st w ∧ s ∪ t = st ∧ Disjoint s t then
            extSign st w * extSign s t * x s * y t * z w else 0 := by
        have ha : ∀ w ∈ u.powerset,
            (∑ st ∈ u.powerset, ∑ s ∈ u.powerset, ∑ t ∈ u.powerset,
              if st ∪ w = u ∧ Disjoint st w ∧ s ∪ t = st ∧ Disjoint s t then
                extSign st w * extSign s t * x s * y t * z w else 0) =
            ∑ s ∈ u.powerset, ∑ t ∈ u.powerset, ∑ st ∈ u.powerset,
              if st ∪ w = u ∧ Disjoint st w ∧ s ∪ t = st ∧ Disjoint s t then
                extSign st w * extSign s t * x s * y t * z w else 0 := by
          intro w _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        rw [Finset.sum_congr rfl ha]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      rw [h2]
      refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht =>
        Finset.sum_congr rfl fun w _ => ?_
      have hst_mem : s ∪ t ∈ u.powerset :=
        Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hs)
          (Finset.mem_powerset.mp ht))
      rw [Finset.sum_eq_single (s ∪ t)]
      · split_ifs with hc1 hc2 hc2
        · rw [hc1.2.2.1]
        · exact absurd ⟨hc1.1, hc1.2.2.2, hc1.2.1⟩ hc2
        · exact absurd ⟨hc2.1, hc2.2.2, rfl, hc2.2.1⟩ hc1
        · rfl
      · intro st _ hne
        split_ifs with hc
        · exact absurd hc.2.2.1.symm hne
        · rfl
      · intro hnot; exact absurd hst_mem hnot
    have hrhs : (∑ s ∈ u.powerset, ∑ tw ∈ u.powerset,
        if s ∪ tw = u ∧ Disjoint s tw then
          extSign s tw * x s * (∑ t ∈ tw.powerset, ∑ w ∈ tw.powerset,
            if t ∪ w = tw ∧ Disjoint t w then extSign t w * y t * z w else 0)
        else 0) =
        ∑ s ∈ u.powerset, ∑ t ∈ u.powerset, ∑ w ∈ u.powerset,
          if s ∪ t ∪ w = u ∧ Disjoint s t ∧ Disjoint (s ∪ t) w then
            extSign s (t ∪ w) * extSign t w * x s * y t * z w
          else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : ∀ tw ∈ u.powerset,
          (if s ∪ tw = u ∧ Disjoint s tw then
            extSign s tw * x s * (∑ t ∈ tw.powerset, ∑ w ∈ tw.powerset,
              if t ∪ w = tw ∧ Disjoint t w then extSign t w * y t * z w else 0)
          else 0) =
          ∑ t ∈ u.powerset, ∑ w ∈ u.powerset,
            if s ∪ tw = u ∧ Disjoint s tw ∧ t ∪ w = tw ∧ Disjoint t w then
              extSign s tw * extSign t w * x s * y t * z w
            else 0 := by
        intro tw htw
        split_ifs with hstw
        · rw [Finset.mul_sum]
          have hsub : tw.powerset ⊆ u.powerset := fun t ht =>
            Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp ht)
              (Finset.mem_powerset.mp htw))
          rw [← Finset.sum_subset hsub (fun t _ hnot => by
            refine Finset.sum_eq_zero fun w _ => ?_
            split_ifs with hc
            · exact absurd (Finset.mem_powerset.mpr (hc.2.2.1 ▸ Finset.subset_union_left)) hnot
            · rfl)]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          rw [← Finset.sum_subset hsub (fun w _ hnot => by
            split_ifs with hc
            · exact absurd (Finset.mem_powerset.mpr (hc.2.2.1 ▸ Finset.subset_union_right)) hnot
            · rfl)]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs with hc1 hc2 hc2
          · ring
          · exact absurd ⟨hstw.1, hstw.2, hc1.1, hc1.2⟩ hc2
          · exact absurd ⟨hc2.2.2.1, hc2.2.2.2⟩ hc1
          · simp
        · refine (Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun w _ => ?_).symm
          split_ifs with hc
          · exact absurd ⟨hc.1, hc.2.1⟩ hstw
          · rfl
      rw [Finset.sum_congr rfl h1]
      have h2 : (∑ tw ∈ u.powerset, ∑ t ∈ u.powerset, ∑ w ∈ u.powerset,
          if s ∪ tw = u ∧ Disjoint s tw ∧ t ∪ w = tw ∧ Disjoint t w then
            extSign s tw * extSign t w * x s * y t * z w else 0) =
          ∑ t ∈ u.powerset, ∑ w ∈ u.powerset, ∑ tw ∈ u.powerset,
          if s ∪ tw = u ∧ Disjoint s tw ∧ t ∪ w = tw ∧ Disjoint t w then
            extSign s tw * extSign t w * x s * y t * z w else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
      rw [h2]
      refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun w hw => ?_
      have htw_mem : t ∪ w ∈ u.powerset :=
        Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp ht)
          (Finset.mem_powerset.mp hw))
      rw [Finset.sum_eq_single (t ∪ w)]
      · split_ifs with hc1 hc2 hc2
        · rw [hc1.2.2.1]
        · exfalso; apply hc2
          refine ⟨by rw [Finset.union_assoc, hc1.1],
            (Finset.disjoint_union_right.mp hc1.2.1).1, ?_⟩
          rw [Finset.disjoint_union_left]
          exact ⟨(Finset.disjoint_union_right.mp hc1.2.1).2, hc1.2.2.2⟩
        · exfalso; apply hc1
          refine ⟨by rw [← Finset.union_assoc, hc2.1], ?_, rfl, ?_⟩
          · rw [Finset.disjoint_union_right]
            exact ⟨hc2.2.1, (Finset.disjoint_union_left.mp hc2.2.2).1⟩
          · exact (Finset.disjoint_union_left.mp hc2.2.2).2
        · rfl
      · intro tw _ hne
        split_ifs with hc
        · exact absurd hc.2.2.1.symm hne
        · rfl
      · intro hnot; exact absurd htw_mem hnot
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hc
    · have hsign : extSign (s ∪ t) w * extSign s t = extSign s (t ∪ w) * extSign t w := by
        unfold extSign
        rw [invCount_union_left hc.2.1, invCount_union_right (Finset.disjoint_union_left.mp hc.2.2).2]
        rw [extSign_add, extSign_add]
        ring
      rw [hsign]
    · rfl
  one_mul x := by
    funext u
    change extMul extOne x u = x u
    rw [extMul_apply_single]
    rw [Finset.sum_eq_single ∅]
    · simp [extOne, extSign, invCount]
    · intro s _ hne; simp [extOne, hne]
    · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset u)) hnot
  mul_one x := by
    funext u
    change extMul x extOne u = x u
    rw [extMul_apply_single]
    rw [Finset.sum_eq_single u]
    · simp [extOne, extSign, invCount]
    · intro s hs hne
      have hs_sub : s ⊆ u := Finset.mem_powerset.mp hs
      have hne_empty : u \ s ≠ ∅ := by
        intro heq
        have : u ⊆ s := Finset.sdiff_eq_empty_iff_subset.mp heq
        exact hne (Finset.Subset.antisymm hs_sub this)
      simp [extOne, hne_empty]
    · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl u)) hnot
  left_distrib x y z := by
    funext u
    change extMul x (y + z) u = extMul x y u + extMul x z u
    simp only [extMul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    change (if s ∪ t = u ∧ Disjoint s t then extSign s t * x s * (y t + z t) else 0) = _
    split_ifs <;> ring
  right_distrib x y z := by
    funext u
    change extMul (x + y) z u = extMul x z u + extMul y z u
    simp only [extMul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    change (if s ∪ t = u ∧ Disjoint s t then extSign s t * (x s + y s) * z t else 0) = _
    split_ifs <;> ring
  zero_mul x := by
    funext u; change extMul 0 x u = 0
    change (∑ s ∈ u.powerset, ∑ t ∈ u.powerset,
      if s ∪ t = u ∧ Disjoint s t then extSign s t * (0 : ℚ) * x t else 0) = 0
    simp
  mul_zero x := by
    funext u; change extMul x 0 u = 0
    change (∑ s ∈ u.powerset, ∑ t ∈ u.powerset,
      if s ∪ t = u ∧ Disjoint s t then extSign s t * x s * (0 : ℚ) else 0) = 0
    simp

private instance (m : ℕ) : Algebra ℚ (ExtAlg m) where
  algebraMap :=
    { toFun := fun q u => if u = ∅ then q else 0
      map_one' := rfl
      map_mul' := fun q₁ q₂ => by
        funext u
        change (if u = ∅ then q₁ * q₂ else 0) =
          extMul (fun v => if v = ∅ then q₁ else 0) (fun v => if v = ∅ then q₂ else 0) u
        rw [extMul_apply_single (fun v => if v = ∅ then q₁ else 0) (fun v => if v = ∅ then q₂ else 0) u]
        by_cases hu : u = ∅
        · subst hu; simp [extSign, invCount]
        · simp only [hu, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun s _ => ?_
          split_ifs with h1 h2 h3
          · exfalso; apply hu
            have hsu : u ⊆ s := Finset.sdiff_eq_empty_iff_subset.mp h3
            subst h2; exact Finset.subset_empty.mp hsu
          · simp
          · simp
          · simp
          · exact absurd disjoint_sdiff_self_right h1
      map_zero' := by funext u; simp; rfl
      map_add' := fun q₁ q₂ => by
        funext u; change (if u = ∅ then q₁ + q₂ else 0) = (if u = ∅ then q₁ else 0) + (if u = ∅ then q₂ else 0)
        by_cases hu : u = ∅ <;> simp [hu] }
  commutes' := fun q x => by
    funext u
    change extMul (fun v => if v = ∅ then q else 0) x u =
      extMul x (fun v => if v = ∅ then q else 0) u
    rw [extMul_apply_single (fun v => if v = ∅ then q else 0) x u,
      extMul_apply_single x (fun v => if v = ∅ then q else 0) u]
    rw [Finset.sum_eq_single ∅ (fun s _ h => by simp [h]) (fun h => absurd (Finset.mem_powerset.mpr (Finset.empty_subset u)) h)]
    rw [Finset.sum_eq_single u (fun s hs h => by
      have hs_sub := Finset.mem_powerset.mp hs
      have hne : u \ s ≠ ∅ := fun he => h (Finset.Subset.antisymm hs_sub (Finset.sdiff_eq_empty_iff_subset.mp he))
      simp [hne]) (fun h => absurd (Finset.mem_powerset.mpr (Finset.Subset.refl u)) h)]
    simp only [Finset.sdiff_empty, Finset.disjoint_empty_left, ↓reduceIte, Finset.sdiff_self,
      Finset.disjoint_empty_right, extSign, invCount, Finset.empty_product, Finset.product_empty,
      Finset.filter_empty, Finset.card_empty, Even.zero]
    ring
  smul_def' := fun q x => by
    funext u
    change q * x u = extMul (fun v => if v = ∅ then q else 0) x u
    rw [extMul_apply_single (fun v => if v = ∅ then q else 0) x u]
    rw [Finset.sum_eq_single ∅ (fun s _ h => by simp [h]) (fun h => absurd (Finset.mem_powerset.mpr (Finset.empty_subset u)) h)]
    simp [extSign, invCount]

private def extGen {m : ℕ} (k : Fin m) : ExtAlg m :=
  fun u => if u = {k} then 1 else 0

private def HasOddSupp {m : ℕ} (x : ExtAlg m) : Prop :=
  ∀ u : Finset (Fin m), x u ≠ 0 → Odd u.card

private def HasEvenSupp {m : ℕ} (x : ExtAlg m) : Prop :=
  ∀ u : Finset (Fin m), x u ≠ 0 → Even u.card

private lemma hasOddSupp_zero {m : ℕ} : HasOddSupp (0 : ExtAlg m) := fun _ h => absurd rfl h
private lemma hasEvenSupp_zero {m : ℕ} : HasEvenSupp (0 : ExtAlg m) := fun _ h => absurd rfl h
private lemma hasEvenSupp_one {m : ℕ} : HasEvenSupp (1 : ExtAlg m) := by
  intro u hu
  by_cases h : u = ∅
  · subst h; simp
  · exfalso; apply hu; change extOne u = 0; simp [extOne, h]

private lemma hasOddSupp_add {m : ℕ} {x y : ExtAlg m} (hx : HasOddSupp x) (hy : HasOddSupp y) :
    HasOddSupp (x + y) := by
  intro u hu
  by_cases hxu : x u = 0
  · apply hy u; intro hyu; apply hu; change x u + y u = 0; rw [hxu, hyu, add_zero]
  · exact hx u hxu

private lemma hasEvenSupp_add {m : ℕ} {x y : ExtAlg m} (hx : HasEvenSupp x) (hy : HasEvenSupp y) :
    HasEvenSupp (x + y) := by
  intro u hu
  by_cases hxu : x u = 0
  · apply hy u; intro hyu; apply hu; change x u + y u = 0; rw [hxu, hyu, add_zero]
  · exact hx u hxu

private lemma hasOddSupp_smul {m : ℕ} (q : ℚ) {x : ExtAlg m} (hx : HasOddSupp x) :
    HasOddSupp (q • x) := by
  intro u hu
  apply hx u
  intro hxu; apply hu; change q * x u = 0; rw [hxu, mul_zero]

private lemma hasOddSupp_extGen {m : ℕ} (k : Fin m) : HasOddSupp (extGen k) := by
  intro u hu
  by_cases h : u = {k}
  · subst h; simp
  · exfalso; apply hu; simp [extGen, h]

private lemma hasEvenSupp_mul_odd_odd {m : ℕ} {x y : ExtAlg m}
    (hx : HasOddSupp x) (hy : HasOddSupp y) : HasEvenSupp (x * y) := by
  intro u hu
  change extMul x y u ≠ 0 at hu
  rw [extMul_apply_single] at hu
  obtain ⟨s, hs, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  split_ifs at hterm with hdisj
  · have hxs : x s ≠ 0 := by intro h; apply hterm; simp [h]
    have hyt : y (u \ s) ≠ 0 := by intro h; apply hterm; simp [h]
    have hcard : u.card = s.card + (u \ s).card :=
      (Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hs)).symm.trans (add_comm _ _)
    rw [hcard]
    exact (hx s hxs).add_odd (hy (u \ s) hyt)
  · exact absurd rfl hterm

private lemma hasOddSupp_mul_even_odd {m : ℕ} {x y : ExtAlg m}
    (hx : HasEvenSupp x) (hy : HasOddSupp y) : HasOddSupp (x * y) := by
  intro u hu
  change extMul x y u ≠ 0 at hu
  rw [extMul_apply_single] at hu
  obtain ⟨s, hs, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  split_ifs at hterm with hdisj
  · have hxs : x s ≠ 0 := by intro h; apply hterm; simp [h]
    have hyt : y (u \ s) ≠ 0 := by intro h; apply hterm; simp [h]
    have hcard : u.card = s.card + (u \ s).card :=
      (Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hs)).symm.trans (add_comm _ _)
    rw [hcard]
    exact (hx s hxs).add_odd (hy (u \ s) hyt)
  · exact absurd rfl hterm

private lemma hasEvenSupp_mul_even_even {m : ℕ} {x y : ExtAlg m}
    (hx : HasEvenSupp x) (hy : HasEvenSupp y) : HasEvenSupp (x * y) := by
  intro u hu
  change extMul x y u ≠ 0 at hu
  rw [extMul_apply_single] at hu
  obtain ⟨s, hs, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  split_ifs at hterm with hdisj
  · have hxs : x s ≠ 0 := by intro h; apply hterm; simp [h]
    have hyt : y (u \ s) ≠ 0 := by intro h; apply hterm; simp [h]
    have hcard : u.card = s.card + (u \ s).card :=
      (Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hs)).symm.trans (add_comm _ _)
    rw [hcard]
    exact (hx s hxs).add (hy (u \ s) hyt)
  · exact absurd rfl hterm

private lemma mul_odd_odd_anticomm {m : ℕ} {x y : ExtAlg m}
    (hx : HasOddSupp x) (hy : HasOddSupp y) : x * y = -(y * x) := by
  funext u
  change extMul x y u = -extMul y x u
  rw [extMul_apply_single, extMul_apply_single, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun s _ => u \ s)
    (fun s _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun s₁ hs₁ s₂ hs₂ heq => by
      have hs₁' := Finset.mem_powerset.mp hs₁
      have hs₂' := Finset.mem_powerset.mp hs₂
      rw [← Finset.sdiff_sdiff_eq_self hs₁', ← Finset.sdiff_sdiff_eq_self hs₂', heq])
    (fun t ht => ⟨u \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩)
    (fun s hs => ?_)
  have hs_sub : s ⊆ u := Finset.mem_powerset.mp hs
  rw [Finset.sdiff_sdiff_eq_self hs_sub]
  have hdisj₁ : Disjoint s (u \ s) := disjoint_sdiff_self_right
  have hdisj₂ : Disjoint (u \ s) s := disjoint_sdiff_self_left
  simp only [hdisj₁, hdisj₂, ↓reduceIte]
  by_cases hxs : x s = 0
  · simp [hxs]
  · by_cases hyt : y (u \ s) = 0
    · simp [hyt]
    · have hodd_prod : ¬ Even (s.card * (u \ s).card) :=
        Nat.not_even_iff_odd.mpr ((hx s hxs).mul (hy (u \ s) hyt))
      have hsign := extSign_comm hdisj₁
      simp only [hodd_prod, ↓reduceIte] at hsign
      rw [hsign]
      ring

private lemma mul_even_even_comm {m : ℕ} {x y : ExtAlg m}
    (hx : HasEvenSupp x) (_hy : HasEvenSupp y) : x * y = y * x := by
  funext u
  change extMul x y u = extMul y x u
  rw [extMul_apply_single, extMul_apply_single]
  refine Finset.sum_bij (fun s _ => u \ s)
    (fun s _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun s₁ hs₁ s₂ hs₂ heq => by
      have hs₁' := Finset.mem_powerset.mp hs₁
      have hs₂' := Finset.mem_powerset.mp hs₂
      rw [← Finset.sdiff_sdiff_eq_self hs₁', ← Finset.sdiff_sdiff_eq_self hs₂', heq])
    (fun t ht => ⟨u \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩)
    (fun s hs => ?_)
  have hs_sub : s ⊆ u := Finset.mem_powerset.mp hs
  rw [Finset.sdiff_sdiff_eq_self hs_sub]
  have hdisj₁ : Disjoint s (u \ s) := disjoint_sdiff_self_right
  have hdisj₂ : Disjoint (u \ s) s := disjoint_sdiff_self_left
  simp only [hdisj₁, hdisj₂, ↓reduceIte]
  by_cases hxs : x s = 0
  · simp [hxs]
  · by_cases hyt : y (u \ s) = 0
    · simp [hyt]
    · have hev_prod : Even (s.card * (u \ s).card) := (hx s hxs).mul_right _
      have hsign := extSign_comm hdisj₁
      simp only [hev_prod, ↓reduceIte] at hsign
      rw [hsign]
      ring

private def extEvenSubalg (m : ℕ) : Subalgebra ℚ (ExtAlg m) where
  carrier := { x | HasEvenSupp x }
  mul_mem' := hasEvenSupp_mul_even_even
  one_mem' := hasEvenSupp_one
  add_mem' := hasEvenSupp_add
  zero_mem' := hasEvenSupp_zero
  algebraMap_mem' := fun q u hu => by
    by_cases h : u = ∅
    · subst h; simp
    · exfalso; apply hu; change (if u = ∅ then q else 0) = 0; simp [h]

private abbrev ExtEven (m : ℕ) := extEvenSubalg m

private instance (m : ℕ) : CommRing (ExtEven m) :=
  { (inferInstance : Ring (ExtEven m)) with
    mul_comm := fun a b => Subtype.ext (mul_even_even_comm a.2 b.2) }

private lemma extGen_mul_self {m : ℕ} (k : Fin m) : extGen k * extGen k = 0 := by
  have h := mul_odd_odd_anticomm (hasOddSupp_extGen k) (hasOddSupp_extGen k)
  funext u
  have hu := congrArg (fun x : ExtAlg m => x u) h
  change (extGen k * extGen k) u = -((extGen k * extGen k) u) at hu
  change (extGen k * extGen k) u = (0 : ℚ)
  linarith

private lemma extGen_anticomm {m : ℕ} (i j : Fin m) :
    extGen i * extGen j = -(extGen j * extGen i) :=
  mul_odd_odd_anticomm (hasOddSupp_extGen i) (hasOddSupp_extGen j)

private lemma list_prod_swap_ends {m : ℕ} (a b : ExtAlg m) (ha : HasOddSupp a) (hb : HasOddSupp b)
    (l : List (ExtAlg m)) (hl : ∀ z ∈ l, HasOddSupp z) :
    a * l.prod * b = -(b * l.prod * a) := by
  induction l with
  | nil =>
    simp only [List.prod_nil, mul_one]
    exact mul_odd_odd_anticomm ha hb
  | cons c l ih =>
    have hc : HasOddSupp c := hl c (by simp)
    have hl' : ∀ z ∈ l, HasOddSupp z := fun z hz => hl z (by simp [hz])
    simp only [List.prod_cons]
    calc a * (c * l.prod) * b
        = (a * c) * l.prod * b := by simp only [mul_assoc]
      _ = (-(c * a)) * l.prod * b := by rw [mul_odd_odd_anticomm ha hc]
      _ = -(c * (a * l.prod * b)) := by simp only [neg_mul, mul_assoc]
      _ = -(c * (-(b * l.prod * a))) := by rw [ih hl']
      _ = (c * b) * l.prod * a := by simp only [mul_neg, neg_neg, mul_assoc]
      _ = (-(b * c)) * l.prod * a := by rw [mul_odd_odd_anticomm hc hb]
      _ = -(b * (c * l.prod) * a) := by simp only [neg_mul, mul_assoc]

private lemma list_prod_ofFn_extGen_eq {n m : ℕ} (f : Fin n → Fin m) :
    (List.ofFn (fun i : Fin n => extGen (f i))).prod = finProd (fun i : Fin n => extGen (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, finProd_succ, ih (fun i => f i.succ)]

private lemma list_prod_adj_dup_zero {m : ℕ} (a : ExtAlg m) (ha : a * a = 0)
    (l₁ l₂ : List (ExtAlg m)) :
    (l₁ ++ [a, a] ++ l₂).prod = 0 := by
  simp [List.prod_append, ← mul_assoc, ha]

private lemma extGen_prod_swap {m : ℕ} (f : Fin m → Fin m) {x y : Fin m} (hxy : x ≠ y) :
    finProd (fun i : Fin m => extGen (f (Equiv.swap x y i))) =
      -(finProd (fun i : Fin m => extGen (f i))) := by
  wlog hlt : x < y generalizing x y
  · have hlt' : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    rw [Equiv.swap_comm]
    exact this hxy.symm hlt'
  rw [← list_prod_ofFn_extGen_eq, ← list_prod_ofFn_extGen_eq]
  -- Split `List.ofFn g` at `x` and `y`
  let l₁ := List.ofFn (fun i : Fin x.val => extGen (f ⟨i.1, lt_trans i.isLt x.isLt⟩))
  let l₂ := List.ofFn (fun i : Fin (y.val - x.val - 1) =>
    extGen (f ⟨x.val + 1 + i.1, by omega⟩))
  let l₃ := List.ofFn (fun i : Fin (m - y.val - 1) =>
    extGen (f ⟨y.val + 1 + i.1, by omega⟩))
  have hsplit : ∀ g : Fin m → Fin m,
      List.ofFn (fun i : Fin m => extGen (g i)) =
      List.ofFn (fun i : Fin x.val => extGen (g ⟨i.1, lt_trans i.isLt x.isLt⟩)) ++
      [extGen (g x)] ++
      List.ofFn (fun i : Fin (y.val - x.val - 1) => extGen (g ⟨x.val + 1 + i.1, by omega⟩)) ++
      [extGen (g y)] ++
      List.ofFn (fun i : Fin (m - y.val - 1) => extGen (g ⟨y.val + 1 + i.1, by omega⟩)) := by
    intro g
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      omega
    · intro k hk₁ hk₂
      simp only [List.length_ofFn] at hk₁
      simp only [List.getElem_ofFn]
      -- Compare indices in the 5 segments
      have hlen1 : (List.ofFn (fun i : Fin x.val => extGen (g ⟨i.1, lt_trans i.isLt x.isLt⟩))).length = x.val :=
        List.length_ofFn
      have hlen2 : (List.ofFn (fun i : Fin (y.val - x.val - 1) =>
          extGen (g ⟨x.val + 1 + i.1, by omega⟩))).length = y.val - x.val - 1 :=
        List.length_ofFn
      by_cases hk_x : k < x.val
      · simp only [List.append_assoc, List.singleton_append]
        rw [List.getElem_append_left (by rw [hlen1]; exact hk_x), List.getElem_ofFn]
      · by_cases hk_eq_x : k = x.val
        · subst hk_eq_x
          simp only [List.append_assoc, List.singleton_append]
          rw [List.getElem_append_right (by rw [hlen1])]
          simp [hlen1]
        · by_cases hk_y : k < y.val
          · simp only [List.append_assoc, List.singleton_append]
            rw [List.getElem_append_right (by rw [hlen1]; omega)]
            simp only [hlen1, List.cons_append]
            rw [List.getElem_cons]
            split_ifs with h0
            · exfalso; omega
            · rw [List.getElem_append_left (by rw [hlen2]; omega), List.getElem_ofFn]
              congr 1; exact congrArg g (Fin.ext (by simp only; omega))
          · by_cases hk_eq_y : k = y.val
            · subst hk_eq_y
              simp only [List.append_assoc, List.singleton_append]
              rw [List.getElem_append_right (by rw [hlen1]; omega)]
              simp only [hlen1, List.cons_append]
              rw [List.getElem_cons]
              split_ifs with h0
              · exfalso; omega
              · rw [List.getElem_append_right (by rw [hlen2])]
                simp [hlen2]
            · simp only [List.append_assoc, List.singleton_append]
              rw [List.getElem_append_right (by rw [hlen1]; omega)]
              simp only [hlen1, List.cons_append]
              rw [List.getElem_cons]
              split_ifs with h0
              · exfalso; omega
              · rw [List.getElem_append_right (by rw [hlen2]; omega)]
                simp only [hlen2]
                rw [List.getElem_cons]
                split_ifs with h1
                · exfalso; omega
                · simp only [List.getElem_ofFn]
                  congr 1; exact congrArg g (Fin.ext (by simp only; omega))
  have hL : List.ofFn (fun i : Fin m => extGen (f (Equiv.swap x y i))) =
      l₁ ++ [extGen (f y)] ++ l₂ ++ [extGen (f x)] ++ l₃ := by
    rw [hsplit (fun i => f (Equiv.swap x y i))]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · refine congrArg List.ofFn (funext fun i => ?_)
            have hne1 : (⟨i.1, lt_trans i.isLt x.isLt⟩ : Fin m) ≠ x := fun h => by
              have hval := congrArg Fin.val h; simp only at hval; have := i.isLt; omega
            have hne2 : (⟨i.1, lt_trans i.isLt x.isLt⟩ : Fin m) ≠ y := fun h => by
              have hval := congrArg Fin.val h; simp only at hval; have := i.isLt; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · simp [Equiv.swap_apply_left]
        · refine congrArg List.ofFn (funext fun i => ?_)
          have hne1 : (⟨x.val + 1 + i.1, by omega⟩ : Fin m) ≠ x := fun h => by
            have hval := congrArg Fin.val h; simp only at hval; omega
          have hne2 : (⟨x.val + 1 + i.1, by omega⟩ : Fin m) ≠ y := fun h => by
            have hval := congrArg Fin.val h; simp only at hval; have := i.isLt; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · simp [Equiv.swap_apply_right]
    · refine congrArg List.ofFn (funext fun i => ?_)
      have hne1 : (⟨y.val + 1 + i.1, by omega⟩ : Fin m) ≠ x := fun h => by
        have hval := congrArg Fin.val h; simp only at hval; omega
      have hne2 : (⟨y.val + 1 + i.1, by omega⟩ : Fin m) ≠ y := fun h => by
        have hval := congrArg Fin.val h; simp only at hval; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hR : List.ofFn (fun i : Fin m => extGen (f i)) =
      l₁ ++ [extGen (f x)] ++ l₂ ++ [extGen (f y)] ++ l₃ :=
    hsplit f
  rw [hL, hR]
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  have hl2_odd : ∀ z ∈ l₂, HasOddSupp z := by
    intro z hz
    rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    exact hasOddSupp_extGen _
  have hswap := list_prod_swap_ends (extGen (f y)) (extGen (f x))
    (hasOddSupp_extGen _) (hasOddSupp_extGen _) l₂ hl2_odd
  calc l₁.prod * extGen (f y) * l₂.prod * extGen (f x) * l₃.prod
      = l₁.prod * (extGen (f y) * l₂.prod * extGen (f x)) * l₃.prod := by simp only [mul_assoc]
    _ = l₁.prod * (-(extGen (f x) * l₂.prod * extGen (f y))) * l₃.prod := by rw [hswap]
    _ = -(l₁.prod * extGen (f x) * l₂.prod * extGen (f y) * l₃.prod) := by
        simp only [mul_neg, neg_mul, mul_assoc]

private lemma extGen_prod_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    finProd (fun i : Fin m => extGen (σ i)) =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • finProd (fun i : Fin m => extGen i) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hne ih =>
    have hswap : finProd (fun i : Fin m => extGen ((Equiv.swap x y * f) i)) =
        -(finProd (fun i : Fin m => extGen (f i))) := by
      have h1 : finProd (fun i : Fin m => extGen ((Equiv.swap x y * f) i)) =
          finProd (fun i : Fin m => extGen (f (Equiv.swap (f.symm x) (f.symm y) i))) := by
        refine congrArg finProd (funext fun i => ?_)
        congr 1
        simp only [Equiv.Perm.mul_apply]
        by_cases hix : f i = x
        · have hi' : i = f.symm x := by rw [← hix, Equiv.symm_apply_apply]
          rw [hix, Equiv.swap_apply_left, hi', Equiv.swap_apply_left, Equiv.apply_symm_apply]
        · by_cases hiy : f i = y
          · have hi' : i = f.symm y := by rw [← hiy, Equiv.symm_apply_apply]
            rw [hiy, Equiv.swap_apply_right, hi', Equiv.swap_apply_right, Equiv.apply_symm_apply]
          · have hi1 : i ≠ f.symm x := fun h => hix (by rw [h, Equiv.apply_symm_apply])
            have hi2 : i ≠ f.symm y := fun h => hiy (by rw [h, Equiv.apply_symm_apply])
            rw [Equiv.swap_apply_of_ne_of_ne hix hiy, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
      rw [h1]
      exact extGen_prod_swap f (fun h => hne (f.symm.injective h))
    rw [hswap, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
    simp only [Units.val_neg, neg_mul, one_mul, Int.cast_neg, neg_smul]

private lemma extGen_prod_not_inj_zero {m : ℕ} {f : Fin m → Fin m} (hnot : ¬ Function.Injective f) :
    finProd (fun i : Fin m => extGen (f i)) = 0 := by
  unfold Function.Injective at hnot
  push Not at hnot
  obtain ⟨x, y, hxy, hne⟩ := hnot
  -- By swapping x and y in the product: prod = -prod, so 2 * prod = 0 ⇒ prod = 0!
  have h1 : finProd (fun i : Fin m => extGen (f (Equiv.swap x y i))) =
      finProd (fun i : Fin m => extGen (f i)) := by
    refine congrArg finProd (funext fun i => ?_)
    by_cases hix : i = x
    · subst hix; simp [hxy]
    · by_cases hiy : i = y
      · subst hiy; simp [hxy]
      · rw [Equiv.swap_apply_of_ne_of_ne hix hiy]
  have h2 := extGen_prod_swap f hne
  rw [h1] at h2
  funext u
  have hu := congrArg (fun a : ExtAlg m => a u) h2
  change finProd (fun i : Fin m => extGen (f i)) u = -(finProd (fun i : Fin m => extGen (f i)) u) at hu
  change finProd (fun i : Fin m => extGen (f i)) u = (0 : ℚ)
  linarith

private lemma extGen_prod_univ_ne_zero (m : ℕ) :
    finProd (fun i : Fin m => extGen i) Finset.univ ≠ 0 := by
  have h : ∀ k : ℕ, ∀ hk : k ≤ m,
      ∃ s : ℚ, s ≠ 0 ∧
        finProd (fun i : Fin k => extGen (⟨i.1, lt_of_lt_of_le i.isLt hk⟩ : Fin m)) =
          fun u => if u = Finset.univ.filter (fun j : Fin m => j.val < k) then s else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨1, one_ne_zero, ?_⟩
      funext u
      have hempty : Finset.univ.filter (fun j : Fin m => j.val < 0) = ∅ := by
        ext j; simp
      rw [hempty, finProd_zero]
      rfl
    | succ k ih =>
      intro hk
      obtain ⟨s, hs, ihk⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin m := ⟨k, hk⟩
      have hind : finProd (fun i : Fin (k + 1) => extGen (⟨i.1, lt_of_lt_of_le i.isLt hk⟩ : Fin m)) =
          finProd (fun i : Fin k => extGen (⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ : Fin m)) *
            extGen idx := by
        rw [finProd_castSucc]
        rfl
      rw [hind, ihk]
      let S₀ := Finset.univ.filter (fun j : Fin m => j.val < k)
      let S₁ := Finset.univ.filter (fun j : Fin m => j.val < k + 1)
      have hS₁ : S₁ = insert idx S₀ := by
        ext j
        simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]
        omega
      have hdisj : Disjoint S₀ {idx} := by
        rw [Finset.disjoint_singleton_right]
        simp [S₀, idx]
      refine ⟨extSign S₀ {idx} * s, ?_, ?_⟩
      · have hsq := extSign_sq S₀ {idx}
        intro hmul
        have : (extSign S₀ {idx} * s) * extSign S₀ {idx} = 0 := by rw [hmul, zero_mul]
        have : s = 0 := by
          calc s = 1 * s := (one_mul s).symm
            _ = (extSign S₀ {idx} * extSign S₀ {idx}) * s := by rw [hsq]
            _ = (extSign S₀ {idx} * s) * extSign S₀ {idx} := by ring
            _ = 0 := this
        exact hs this
      · funext u
        change extMul (fun v => if v = S₀ then s else 0) (extGen idx) u =
          if u = S₁ then extSign S₀ {idx} * s else 0
        rw [extMul_apply_single (fun v => if v = S₀ then s else 0) (extGen idx) u]
        by_cases hS₀u : S₀ ⊆ u
        · have hdiff : u \ S₀ = {idx} ↔ u = S₁ := by
            rw [hS₁]
            constructor
            · intro heq
              rw [← Finset.union_sdiff_of_subset hS₀u, heq, Finset.union_comm, Finset.insert_eq]
            · rintro rfl
              ext j
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, S₀, idx]
              constructor
              · rintro ⟨h1 | h2, h3⟩
                · exact h1
                · exact absurd h2 h3
              · rintro rfl
                exact ⟨Or.inl rfl, by simp⟩
          rw [Finset.sum_eq_single S₀]
          · by_cases huS₁ : u = S₁
            · subst huS₁
              have hd : S₁ \ S₀ = {idx} := hdiff.mpr rfl
              rw [hd]
              simp [extGen, hdisj]
            · have hnd : u \ S₀ ≠ {idx} := fun h => huS₁ (hdiff.mp h)
              simp [extGen, hnd, huS₁]
          · intro t _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_powerset.mpr hS₀u) hnot
        · have huS₁ : u ≠ S₁ := by
            intro heq; subst heq; apply hS₀u
            rw [hS₁]; exact Finset.subset_insert idx S₀
          simp only [huS₁, ↓reduceIte]
          refine Finset.sum_eq_zero fun t ht => ?_
          have hne : t ≠ S₀ := fun heq => hS₀u (heq ▸ Finset.mem_powerset.mp ht)
          simp [hne]
  obtain ⟨s, hs, hfm⟩ := h m (le_refl m)
  have hprod_eq : finProd (fun i : Fin m => extGen i) =
      finProd (fun i : Fin m => extGen (⟨i.1, lt_of_lt_of_le i.isLt (le_refl m)⟩ : Fin m)) := rfl
  rw [hprod_eq, hfm]
  have huniv : Finset.univ = Finset.univ.filter (fun j : Fin m => j.val < m) := by
    ext j; simp
  simp only [← huniv, ↓reduceIte]
  exact hs

end ExteriorAlgebraModel

/-! ### Step 3: Rosset's proof over `ℚ`, transfer to `ℤ`, and arbitrary `CommRing R` -/

/-- **Amitsur–Levitzki theorem over `ℚ`**:
For any `n : ℕ` and any `A : Fin (2 * n) → Matrix (Fin n) (Fin n) ℚ`, `standardPoly A = 0`. -/
theorem amitsur_levitzki_rat (n : ℕ) (A : Fin (2 * n) → Matrix (Fin n) (Fin n) ℚ) :
    standardPoly A = 0 := by
  let m := 2 * n
  let B : Matrix (Fin n) (Fin n) (ExtAlg m) :=
    ∑ k : Fin m, (extGen k) • (A k).map (algebraMap ℚ (ExtAlg m))
  have hB_odd : ∀ i j : Fin n, HasOddSupp (B i j) := by
    intro i j
    dsimp only [B]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have hsum_odd : ∀ (S : Finset (Fin m)),
        HasOddSupp (∑ k ∈ S, extGen k * algebraMap ℚ (ExtAlg m) (A k i j)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using hasOddSupp_zero
      | @insert k S hk ih =>
        rw [Finset.sum_insert hk]
        refine hasOddSupp_add ?_ ih
        have heq : extGen k * algebraMap ℚ (ExtAlg m) (A k i j) = (A k i j) • extGen k := by
          rw [← Algebra.commutes, ← Algebra.smul_def]
        rw [heq]
        exact hasOddSupp_smul _ (hasOddSupp_extGen k)
    exact hsum_odd Finset.univ
  have hpow_parity : ∀ d : ℕ,
      (Even d → ∀ i j : Fin n, HasEvenSupp ((B ^ d) i j)) ∧
      (Odd d → ∀ i j : Fin n, HasOddSupp ((B ^ d) i j)) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun _ i j => ?_, fun h => absurd h (by decide)⟩
      rw [pow_zero, Matrix.one_apply]
      split_ifs
      · exact hasEvenSupp_one
      · exact hasEvenSupp_zero
    | succ d ih =>
      constructor
      · intro hd i j
        have hd_odd : Odd d := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hd)
        rw [pow_succ, Matrix.mul_apply]
        have hsum_even : ∀ (S : Finset (Fin n)),
            HasEvenSupp (∑ l ∈ S, (B ^ d) i l * B l j) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simpa using hasEvenSupp_zero
          | @insert l S hl ihs =>
            rw [Finset.sum_insert hl]
            exact hasEvenSupp_add (hasEvenSupp_mul_odd_odd (ih.2 hd_odd i l) (hB_odd l j)) ihs
        exact hsum_even Finset.univ
      · intro hd i j
        have hd_even : Even d := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hd)
        rw [pow_succ, Matrix.mul_apply]
        have hsum_odd : ∀ (S : Finset (Fin n)),
            HasOddSupp (∑ l ∈ S, (B ^ d) i l * B l j) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simpa using hasOddSupp_zero
          | @insert l S hl ihs =>
            rw [Finset.sum_insert hl]
            exact hasOddSupp_add (hasOddSupp_mul_even_odd (ih.1 hd_even i l) (hB_odd l j)) ihs
        exact hsum_odd Finset.univ
  -- Trace of B^(2*k) is 0 for every k ≥ 1
  have hB_trace_even : ∀ k : ℕ, 1 ≤ k → (B ^ (2 * k)).trace = 0 := by
    intro k hk
    have hpow : B ^ (2 * k) = B ^ (2 * k - 1) * B := by
      have h1 : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
    have hcomm : B ^ (2 * k - 1) * B = B * B ^ (2 * k - 1) := (Commute.pow_self B _).eq
    have hodd : Odd (2 * k - 1) := by
      rw [Nat.odd_iff]; omega
    have hanti : (B ^ (2 * k - 1) * B).trace = -(B * B ^ (2 * k - 1)).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      exact mul_odd_odd_anticomm ((hpow_parity (2 * k - 1)).2 hodd i j) (hB_odd j i)
    rw [← hpow, ← hcomm, ← hpow] at hanti
    funext u
    have hu := congrArg (fun x : ExtAlg m => x u) hanti
    change (B ^ (2 * k)).trace u = -((B ^ (2 * k)).trace u) at hu
    change (B ^ (2 * k)).trace u = (0 : ℚ)
    linarith
  -- Lift C = B^2 to Matrix (Fin n) (Fin n) (ExtEven m)
  let C_even : Matrix (Fin n) (Fin n) (ExtEven m) :=
    fun i j => ⟨(B ^ 2) i j, (hpow_parity 2).1 even_two i j⟩
  have hC_pow : ∀ k : ℕ, (C_even ^ k).map Subtype.val = B ^ (2 * k) := by
    intro k
    induction k with
    | zero =>
      ext i j
      simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
      split_ifs with h <;> simp [h]
    | succ k ih =>
      rw [pow_succ, mul_add, mul_one, pow_add, ← ih]
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply]
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => rfl
      | @insert l S hl ihs => rw [Finset.sum_insert hl, Finset.sum_insert hl, ← ihs]; rfl
  have hC_trace : ∀ k : ℕ, 1 ≤ k → k ≤ n → (C_even ^ k).trace = 0 := by
    intro k hk _
    apply Subtype.ext
    have htr : ((C_even ^ k).trace).1 = ((C_even ^ k).map Subtype.val).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply]
      clear hk
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => rfl
      | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [htr, hC_pow k, hB_trace_even k hk]
    rfl
  have hCn : C_even ^ n = 0 := trace_pow_eq_zero_imp_pow_eq_zero C_even hC_trace
  have hBm : B ^ m = 0 := by
    rw [← hC_pow n, hCn]
    ext i j; simp
  -- Expand B^m as (∏ k, extGen k) • (standardPoly A).map (algebraMap ℚ (ExtAlg m))
  have hB_expand : B ^ m =
      finProd (fun k : Fin m => extGen k) • (standardPoly A).map (algebraMap ℚ (ExtAlg m)) := by
    have hpow_sum : ∀ d : ℕ, B ^ d =
        ∑ f : Fin d → Fin m, finProd (fun i : Fin d => extGen (f i)) •
          (finProd (fun i : Fin d => (A (f i)).map (algebraMap ℚ (ExtAlg m)))) := by
      intro d
      induction d with
      | zero =>
        rw [pow_zero, Fintype.sum_subsingleton _ default]
        simp [finProd_zero]
      | succ d ih =>
        rw [pow_succ, ih, Finset.sum_mul]
        have hstep : ∀ f : Fin d → Fin m,
            (finProd (fun i : Fin d => extGen (f i)) •
              finProd (fun i : Fin d => (A (f i)).map (algebraMap ℚ (ExtAlg m)))) * B =
            ∑ k : Fin m, finProd (fun i : Fin (d + 1) => extGen ((Fin.snoc f k : Fin (d + 1) → Fin m) i)) •
              finProd (fun i : Fin (d + 1) =>
                (A ((Fin.snoc f k : Fin (d + 1) → Fin m) i)).map (algebraMap ℚ (ExtAlg m))) := by
          intro f
          dsimp only [B]
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ext i j
          simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
          rw [finProd_castSucc, finProd_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Matrix.map_apply, mul_assoc]
          congr 1
          rw [← finProd_map_matrix]
          simp only [Matrix.map_apply]
          rw [← mul_assoc, Algebra.commutes, mul_assoc]
        simp_rw [hstep]
        let e : (Fin d → Fin m) × Fin m ≃ (Fin (d + 1) → Fin m) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun g => (Fin.init g, g (Fin.last d))
            left_inv := fun ⟨f, k⟩ => by ext <;> simp [Fin.init]
            right_inv := fun g => by
              ext i
              cases i using Fin.lastCases with
              | last => simp
              | cast i => simp [Fin.init] }
        rw [← Fintype.sum_prod_type', Fintype.sum_equiv e]
        intro ⟨f, k⟩; rfl
    rw [hpow_sum m]
    have hsplit : (∑ f : Fin m → Fin m, finProd (fun i : Fin m => extGen (f i)) •
          finProd (fun i : Fin m => (A (f i)).map (algebraMap ℚ (ExtAlg m)))) =
        ∑ σ : Equiv.Perm (Fin m), finProd (fun i : Fin m => extGen (σ i)) •
          finProd (fun i : Fin m => (A (σ i)).map (algebraMap ℚ (ExtAlg m))) := by
      symm
      refine Finset.sum_bij_ne_zero (fun σ _ _ => (σ : Fin m → Fin m))
        (fun _ _ _ => Finset.mem_univ _)
        (fun σ₁ _ _ σ₂ _ _ h => Equiv.coe_fn_injective h)
        (fun f _ hf => ?_)
        (fun _ _ _ => rfl)
      by_cases hinj : Function.Injective f
      · exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩),
          Finset.mem_univ _, fun h => hf h, rfl⟩
      · exfalso; apply hf
        rw [extGen_prod_not_inj_zero hinj, zero_smul]
    rw [hsplit]
    have hperm_smul : ∀ σ : Equiv.Perm (Fin m),
        finProd (fun i : Fin m => extGen (σ i)) • finProd (fun i : Fin m => (A (σ i)).map (algebraMap ℚ (ExtAlg m))) =
        finProd (fun k : Fin m => extGen k) •
          ((Equiv.Perm.sign σ : ℤ) • finProd (fun i : Fin m => A (σ i))).map (algebraMap ℚ (ExtAlg m)) := by
      intro σ
      rw [extGen_prod_perm σ, ← finProd_map_matrix]
      ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply]
      simp only [smul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]
      have hcast : ((Equiv.Perm.sign σ : ℤ) : ExtAlg m) =
          algebraMap ℚ (ExtAlg m) ((Equiv.Perm.sign σ : ℤ) : ℚ) := by simp
      rw [Algebra.smul_def, hcast, ← mul_assoc,
        ← Algebra.commutes ((Equiv.Perm.sign σ : ℤ) : ℚ) (finProd (fun i => extGen i)),
        mul_assoc]
    simp_rw [hperm_smul, ← Finset.smul_sum]
    congr 1
    ext i j
    simp only [standardPoly, Matrix.sum_apply, Matrix.map_apply, map_sum]
    rfl
  rw [hB_expand] at hBm
  have hne := extGen_prod_univ_ne_zero m
  ext i j
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) (ExtAlg m) => (M i j) Finset.univ) hBm
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.zero_apply] at hij
  change (finProd (fun k : Fin m => extGen k) * algebraMap ℚ (ExtAlg m) (standardPoly A i j)) Finset.univ = 0 at hij
  have hmul : (finProd (fun k : Fin m => extGen k) * algebraMap ℚ (ExtAlg m) (standardPoly A i j)) Finset.univ =
      finProd (fun k : Fin m => extGen k) Finset.univ * standardPoly A i j := by
    rw [← Algebra.commutes, ← Algebra.smul_def]
    change standardPoly A i j * finProd (fun k : Fin m => extGen k) Finset.univ = _
    ring
  rw [hmul, mul_eq_zero] at hij
  exact hij.resolve_left hne

/-- **Amitsur–Levitzki theorem over `ℤ`**:
For any `n : ℕ` and any `A : Fin (2 * n) → Matrix (Fin n) (Fin n) ℤ`, `standardPoly A = 0`. -/
theorem amitsur_levitzki_int (n : ℕ) (A : Fin (2 * n) → Matrix (Fin n) (Fin n) ℤ) :
    standardPoly A = 0 := by
  have hrat := amitsur_levitzki_rat n (fun k => (A k).map (Int.castRingHom ℚ))
  have hcast : (standardPoly A).map (Int.castRingHom ℚ) =
      standardPoly (fun k => (A k).map (Int.castRingHom ℚ)) := by
    unfold standardPoly
    ext i j
    simp only [Matrix.sum_apply, Matrix.map_apply, map_sum, Matrix.smul_apply]
    simp only [zsmul_eq_mul, map_mul, map_intCast]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j)
      (finProd_map_matrix (Int.castRingHom ℚ) (fun t => A (σ t)))
  rw [← hcast] at hrat
  ext i j
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) hrat
  simp only [Matrix.map_apply, eq_intCast, Matrix.zero_apply, Int.cast_eq_zero] at hij
  exact hij

/-- **The Amitsur–Levitzki Theorem** (1950; Xerj Math `Q4746948`):
For any commutative ring `R`, any `n : ℕ`, and any `2 * n` matrices
`A : Fin (2 * n) → Matrix (Fin n) (Fin n) R`,
```
∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : R) • ∏ i, A (σ i) = 0.
``` -/
theorem amitsur_levitzki (n : ℕ) {R : Type*} [CommRing R]
    (A : Fin (2 * n) → Matrix (Fin n) (Fin n) R) :
    standardPoly A = 0 := by
  -- Step 1: holds for all standard basis matrices E_{a_k, b_k} via Int.castRingHom R
  have hbasis : ∀ (a b : Fin (2 * n) → Fin n),
      standardPoly (fun k => Matrix.of (fun i j => if i = a k ∧ j = b k then (1 : R) else 0)) = 0 := by
    intro a b
    let Aℤ : Fin (2 * n) → Matrix (Fin n) (Fin n) ℤ :=
      fun k => Matrix.of (fun i j => if i = a k ∧ j = b k then (1 : ℤ) else 0)
    have hℤ := amitsur_levitzki_int n Aℤ
    have hmap : (standardPoly Aℤ).map (Int.castRingHom R) =
        standardPoly (fun k => (Aℤ k).map (Int.castRingHom R)) := by
      unfold standardPoly
      ext i j
      simp only [Matrix.sum_apply, Matrix.map_apply, map_sum, Matrix.smul_apply]
      simp only [zsmul_eq_mul, map_mul, map_intCast]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      exact congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j)
        (finProd_map_matrix (Int.castRingHom R) (fun t => Aℤ (σ t)))
    have hA_eq : (fun k => (Aℤ k).map (Int.castRingHom R)) =
        (fun k => Matrix.of (fun i j => if i = a k ∧ j = b k then (1 : R) else 0)) := by
      funext k; ext i j
      simp only [Aℤ, Matrix.map_apply, Matrix.of_apply, eq_intCast]
      split_ifs <;> simp
    rw [← hA_eq, ← hmap, hℤ]
    ext i j; simp
  -- Step 2: multilinearity of standardPoly in the 2 * n matrix arguments
  let E : Fin n × Fin n → Matrix (Fin n) (Fin n) R :=
    fun p => Matrix.of (fun i j => if i = p.1 ∧ j = p.2 then (1 : R) else 0)
  have hdecomp : ∀ M : Matrix (Fin n) (Fin n) R, M = ∑ p : Fin n × Fin n, M p.1 p.2 • E p := by
    intro M
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hne
      have hnot : ¬ (i = p.1 ∧ j = p.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hmulti : ∀ (k : ℕ) (hk : k ≤ 2 * n) (A : Fin (2 * n) → Matrix (Fin n) (Fin n) R),
      (∀ t : Fin (2 * n), k ≤ t.val → ∃ p : Fin n × Fin n, A t = E p) →
      standardPoly A = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ A hall
      have hex : ∀ t : Fin (2 * n), ∃ p : Fin n × Fin n, A t = E p :=
        fun t => hall t (Nat.zero_le _)
      choose p hp using hex
      have hfun : A = fun t => E (p t) := funext hp
      rw [hfun]
      exact hbasis (fun t => (p t).1) (fun t => (p t).2)
    | succ k ih =>
      intro hk A htail
      let idx : Fin (2 * n) := ⟨k, hk⟩
      have hA_idx := hdecomp (A idx)
      have hlin : standardPoly A =
          ∑ p : Fin n × Fin n, A idx p.1 p.2 • standardPoly (Function.update A idx (E p)) := by
        unfold standardPoly
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hprod_upd : finProd (fun i : Fin (2 * n) => A (σ i)) =
            ∑ p : Fin n × Fin n, A idx p.1 p.2 •
              finProd (fun i : Fin (2 * n) => Function.update A idx (E p) (σ i)) := by
          -- Prove by induction on m' that finProd with a sum at position j distributes over sum
          have hfin_sum : ∀ (m' : ℕ) (g : Fin m' → Matrix (Fin n) (Fin n) R) (j : Fin m')
              (M₀ : Matrix (Fin n) (Fin n) R)
              (hgj : g j = M₀)
              (hsum_eq : M₀ = ∑ p : Fin n × Fin n, A idx p.1 p.2 • E p),
              finProd g = ∑ p : Fin n × Fin n, A idx p.1 p.2 •
                finProd (Function.update g j (E p)) := by
            intro m'
            induction m' with
            | zero => intro g j; exact Fin.elim0 j
            | succ m' ihm' =>
              intro g j M₀ hgj hsum_eq
              cases j using Fin.cases with
              | zero =>
                rw [finProd_succ, hgj, hsum_eq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [finProd_succ, Function.update_self, smul_mul_assoc]
                congr 1
              | succ j =>
                rw [finProd_succ, ihm' (fun i => g i.succ) j M₀ hgj hsum_eq, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [finProd_succ, mul_smul_comm]
                congr 1
                rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
                congr 1
                refine congrArg finProd (funext fun i => ?_)
                by_cases hij : i = j
                · subst hij; simp
                · rw [Function.update_of_ne hij, Function.update_of_ne (fun h => hij (Fin.succ_inj.mp h))]
          have hj := σ.apply_symm_apply idx
          refine hfin_sum (2 * n) (fun i => A (σ i)) (σ.symm idx) (A idx) (by rw [hj]) hA_idx |>.trans ?_
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 2
          funext i
          by_cases hi : i = σ.symm idx
          · subst hi; simp [hj]
          · have hne : σ i ≠ idx := fun h => hi (σ.injective (h.trans hj.symm))
            rw [Function.update_of_ne hi, Function.update_of_ne hne]
        rw [hprod_upd, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_comm]
      rw [hlin]
      refine Finset.sum_eq_zero fun p _ => ?_
      have hzero := ih (Nat.le_of_succ_le hk) (Function.update A idx (E p)) (fun t ht => by
        by_cases hti : t = idx
        · subst hti; exact ⟨p, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne hti]
          have hne' : t.val ≠ k := fun h => hti (Fin.ext h)
          exact htail t (by omega))
      rw [hzero, smul_zero]
  exact hmulti (2 * n) (le_refl _) A (fun t ht => absurd ht (not_le_of_gt t.isLt))

/-- **Generalized Amitsur–Levitzki theorem**:
`standardPoly A = 0` for any `m ≥ 2 * n` matrices `A : Fin m → Matrix (Fin n) (Fin n) R`. -/
theorem amitsur_levitzki_of_ge {n m : ℕ} (hm : 2 * n ≤ m) {R : Type*} [CommRing R]
    (A : Fin m → Matrix (Fin n) (Fin n) R) :
    standardPoly A = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using amitsur_levitzki n A
  | succ d ih =>
    -- Partition S_{2n+d+1} by the value k = σ (Fin.last (2n+d))
    let m' := 2 * n + d
    have hfib : standardPoly A =
        ∑ k : Fin (m' + 1),
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m' + 1)) => σ (Fin.last m') = k),
            (Equiv.Perm.sign σ : ℤ) • finProd (fun i : Fin (m' + 1) => A (σ i)) := by
      unfold standardPoly
      exact (Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin (m' + 1)) => σ (Fin.last m'))
        (fun σ => (Equiv.Perm.sign σ : ℤ) • finProd (fun i : Fin (m' + 1) => A (σ i)))).symm
    rw [hfib]
    refine Finset.sum_eq_zero fun k _ => ?_
    let liftPerm (τ : Equiv.Perm (Fin m')) : Equiv.Perm (Fin (m' + 1)) :=
      Equiv.swap (Fin.last m') k *
        { toFun := Fin.lastCases (Fin.last m') (fun j => (τ j).castSucc)
          invFun := Fin.lastCases (Fin.last m') (fun j => (τ.symm j).castSucc)
          left_inv := fun i => by
            cases i using Fin.lastCases with
            | last => simp
            | cast j => simp
          right_inv := fun i => by
            cases i using Fin.lastCases with
            | last => simp
            | cast j => simp }
    have hbij : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m' + 1)) => σ (Fin.last m') = k),
          (Equiv.Perm.sign σ : ℤ) • finProd (fun i : Fin (m' + 1) => A (σ i))) =
        ∑ τ : Equiv.Perm (Fin m'),
          (Equiv.Perm.sign (liftPerm τ) : ℤ) • finProd (fun i : Fin (m' + 1) => A (liftPerm τ i)) := by
      symm
      refine Finset.sum_bij (fun τ _ => liftPerm τ)
        (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [liftPerm, Equiv.Perm.mul_apply]⟩)
        (fun τ₁ _ τ₂ _ h => by
          ext j
          have h1 := congrArg (fun σ : Equiv.Perm (Fin (m' + 1)) =>
            (Equiv.swap (Fin.last m') k) (σ j.castSucc)) h
          simp only [liftPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Equiv.swap_apply_self,
            Fin.lastCases_castSucc] at h1
          exact Fin.ext_iff.mp (Fin.castSucc_injective m' h1))
        (fun σ hσ => by
          have hσk : σ (Fin.last m') = k := (Finset.mem_filter.mp hσ).2
          let σ₀ : Equiv.Perm (Fin (m' + 1)) := Equiv.swap (Fin.last m') k * σ
          have hfix : σ₀ (Fin.last m') = Fin.last m' := by
            simp [σ₀, Equiv.Perm.mul_apply, hσk]
          let τ : Equiv.Perm (Fin m') :=
            { toFun := fun j =>
                ⟨(σ₀ j.castSucc).val, by
                  have hne : σ₀ j.castSucc ≠ Fin.last m' := fun h =>
                    Fin.castSucc_lt_last j |>.ne (σ₀.injective (h.trans hfix.symm))
                  have hlt := (σ₀ j.castSucc).isLt
                  have hval : (σ₀ j.castSucc).val ≠ m' := fun hv =>
                    hne (Fin.ext hv)
                  omega⟩
              invFun := fun j =>
                ⟨(σ₀.symm j.castSucc).val, by
                  have hfix_symm : σ₀.symm (Fin.last m') = Fin.last m' := by
                    conv_lhs => rw [← hfix]
                    exact Equiv.symm_apply_apply σ₀ (Fin.last m')
                  have hne : σ₀.symm j.castSucc ≠ Fin.last m' := fun h =>
                    Fin.castSucc_lt_last j |>.ne (σ₀.symm.injective (h.trans hfix_symm.symm))
                  have hlt := (σ₀.symm j.castSucc).isLt
                  have hval : (σ₀.symm j.castSucc).val ≠ m' := fun hv =>
                    hne (Fin.ext hv)
                  omega⟩
              left_inv := fun j => Fin.ext (by simp)
              right_inv := fun j => Fin.ext (by simp) }
          refine ⟨τ, Finset.mem_univ _, ?_⟩
          ext i
          cases i using Fin.lastCases with
          | last => simp [liftPerm, Equiv.Perm.mul_apply, hσk]
          | cast j =>
            simp only [liftPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
            have heq : (τ j).castSucc = σ₀ j.castSucc := Fin.ext rfl
            rw [heq]
            simp [σ₀, Equiv.Perm.mul_apply])
        (fun _ _ => rfl)
    rw [hbij]
    let B : Fin m' → Matrix (Fin n) (Fin n) R :=
      fun j => A (Equiv.swap (Fin.last m') k j.castSucc)
    let castPerm : Equiv.Perm (Fin m') →* Equiv.Perm (Fin (m' + 1)) :=
      { toFun := fun τ =>
          { toFun := Fin.lastCases (Fin.last m') (fun j => (τ j).castSucc)
            invFun := Fin.lastCases (Fin.last m') (fun j => (τ.symm j).castSucc)
            left_inv := fun i => by cases i using Fin.lastCases <;> simp
            right_inv := fun i => by cases i using Fin.lastCases <;> simp }
        map_one' := by
          ext i; cases i using Fin.lastCases <;> simp
        map_mul' := fun τ₁ τ₂ => by
          ext i; cases i using Fin.lastCases <;> simp }
    have hsign_cast : ∀ τ : Equiv.Perm (Fin m'),
        Equiv.Perm.sign (castPerm τ) = Equiv.Perm.sign τ := by
      intro τ
      induction τ using Equiv.Perm.swap_induction_on with
      | one => simp
      | swap_mul f x y hne ihf =>
        have hswap_cast : castPerm (Equiv.swap x y) = Equiv.swap x.castSucc y.castSucc := by
          ext i
          cases i using Fin.lastCases with
          | last =>
            have h1 : Fin.last m' ≠ x.castSucc := (Fin.castSucc_lt_last x).ne'
            have h2 : Fin.last m' ≠ y.castSucc := (Fin.castSucc_lt_last y).ne'
            simp [castPerm, Equiv.swap_apply_of_ne_of_ne h1 h2]
          | cast j =>
            by_cases hjx : j = x
            · subst hjx; simp [castPerm]
            · by_cases hjy : j = y
              · subst hjy; simp [castPerm]
              · have h1 : j.castSucc ≠ x.castSucc := fun h => hjx (Fin.castSucc_injective m' h)
                have h2 : j.castSucc ≠ y.castSucc := fun h => hjy (Fin.castSucc_injective m' h)
                simp [castPerm, Equiv.swap_apply_of_ne_of_ne hjx hjy,
                  Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [map_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, ihf, hswap_cast,
          Equiv.Perm.sign_swap hne,
          Equiv.Perm.sign_swap (fun h => hne (Fin.castSucc_injective m' h))]
    have hsign_const : ∀ τ : Equiv.Perm (Fin m'),
        Equiv.Perm.sign (liftPerm τ) =
          Equiv.Perm.sign (Equiv.swap (Fin.last m') k) * Equiv.Perm.sign τ := by
      intro τ
      change Equiv.Perm.sign (Equiv.swap (Fin.last m') k * castPerm τ) = _
      rw [Equiv.Perm.sign_mul, hsign_cast]
    have hterm_eq : ∀ τ : Equiv.Perm (Fin m'),
        (Equiv.Perm.sign (liftPerm τ) : ℤ) • finProd (fun i : Fin (m' + 1) => A (liftPerm τ i)) =
          (Equiv.Perm.sign (Equiv.swap (Fin.last m') k) : ℤ) •
            ((Equiv.Perm.sign τ : ℤ) • finProd (fun j : Fin m' => B (τ j))) * A k := by
      intro τ
      rw [hsign_const τ, finProd_castSucc]
      have hlast : A (liftPerm τ (Fin.last m')) = A k := by
        simp [liftPerm, Equiv.Perm.mul_apply]
      have hbody : finProd (fun j : Fin m' => A (liftPerm τ j.castSucc)) =
          finProd (fun j : Fin m' => B (τ j)) := by
        refine congrArg finProd (funext fun j => ?_)
        simp [liftPerm, Equiv.Perm.mul_apply, B]
      rw [hlast, hbody, Units.val_mul, mul_smul, ← smul_mul_assoc, ← smul_mul_assoc]
    simp_rw [hterm_eq, ← Finset.sum_mul, ← Finset.smul_sum]
    change ((Equiv.Perm.sign (Equiv.swap (Fin.last m') k) : ℤ) • standardPoly B) * A k = 0
    rw [ih (by omega) B, smul_zero, zero_mul]

end

end AmitsurLevitzki
