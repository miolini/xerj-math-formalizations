/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Gottesman-Knill Theorem

This file formalizes the Gottesman-Knill Theorem (Q5588002) for `n`-qubit stabilizer circuits.

## Main Definitions & Results

* `GottesmanKnill.Pauli`: `n`-qubit Pauli operators represented by `(phase, x, z)` with
  `phase : ZMod 4` and symplectic binary vectors `x, z : Fin n → ZMod 2`.
* `GottesmanKnill.Pauli.toMatrix`: faithful representation as `2^n × 2^n` complex matrices
  acting on `(Fin n → Bool) → ℂ`.
* `GottesmanKnill.cliffordH`, `GottesmanKnill.cliffordS`, `GottesmanKnill.cliffordCNOT`:
  explicit linear symplectic update rules on `Pauli n`, proved equal to matrix conjugation
  `U * P.toMatrix * Uᴴ` by the Hadamard, phase, and CNOT unitary matrices.
* `GottesmanKnill.IsStabilizerBasis`: `n` commuting, Hermitian, symplectically independent
  Pauli generators defining a stabilizer subgroup `S` (with `-I ∉ S`).
* `GottesmanKnill.gottesman_knill_clifford`: applying any Clifford circuit preserves
  `IsStabilizerBasis` and updates the stabilizer generators via the symplectic tableau.
* `GottesmanKnill.gottesman_knill_measure_one`, `gottesman_knill_measure_zero`,
  `gottesman_knill_measure_half`: measuring any Hermitian Pauli observable `P` on a
  stabilizer state yields outcome `+1` with probability `1` (if `P ∈ S`), `0` (if `-P ∈ S`),
  or `1/2` (if `P` anticommutes with some generator), with explicit post-measurement
  generator update `measureUpdate` preserving `IsStabilizerBasis`.
-/

public section

namespace GottesmanKnill

open Complex Matrix

/-- `n`-qubit Pauli operator `(I ^ phase) * (-1)^{z · v} |v ⊕ x⟩`. -/
@[ext]
structure Pauli (n : ℕ) where
  phase : ZMod 4
  x : Fin n → ZMod 2
  z : Fin n → ZMod 2
  deriving DecidableEq

/-- Negation `-P` in the Pauli group adds `2` to the `ZMod 4` phase. -/
def negPauli {n : ℕ} (p : Pauli n) : Pauli n :=
  { p with phase := p.phase + 2 }

/-- Symplectic inner product `∑ i, (p.x i * q.z i + p.z i * q.x i)` over `ZMod 2`. -/
def symplectic {n : ℕ} (p q : Pauli n) : ZMod 2 :=
  ∑ i : Fin n, (p.x i * q.z i + p.z i * q.x i)

instance {n : ℕ} : One (Pauli n) where
  one := { phase := 0, x := 0, z := 0 }

instance {n : ℕ} : Mul (Pauli n) where
  mul p q :=
    { phase := p.phase + q.phase + ((2 * ∑ i : Fin n, (p.z i).val * (q.x i).val : ℕ) : ZMod 4)
      x := p.x + q.x
      z := p.z + q.z }

@[simp] lemma one_phase {n : ℕ} : (1 : Pauli n).phase = 0 := rfl
@[simp] lemma one_x {n : ℕ} : (1 : Pauli n).x = 0 := rfl
@[simp] lemma one_z {n : ℕ} : (1 : Pauli n).z = 0 := rfl
@[simp] lemma mul_phase {n : ℕ} (p q : Pauli n) :
    (p * q).phase = p.phase + q.phase + ((2 * ∑ i : Fin n, (p.z i).val * (q.x i).val : ℕ) : ZMod 4) := rfl
@[simp] lemma mul_x {n : ℕ} (p q : Pauli n) : (p * q).x = p.x + q.x := rfl
@[simp] lemma mul_z {n : ℕ} (p q : Pauli n) : (p * q).z = p.z + q.z := rfl

section PauliAlgebra

private lemma two_mul_mod4_eq {a b : ℕ} (h : a % 2 = b % 2) :
    ((2 * a : ℕ) : ZMod 4) = ((2 * b : ℕ) : ZMod 4) := by
  have h4 : (2 * a) % 4 = (2 * b) % 4 := by omega
  rw [← (ZMod.val_injective 4).eq_iff, ZMod.val_natCast, ZMod.val_natCast, h4]

instance {n : ℕ} : Monoid (Pauli n) where
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  mul_assoc p q r := by
    ext
    · simp only [mul_phase, mul_x, mul_z, Pi.add_apply]
      have hsum1 :
          ((2 * ∑ i : Fin n, (p.z i).val * (q.x i + r.x i).val : ℕ) : ZMod 4) =
          ((2 * ∑ i : Fin n, (p.z i).val * (q.x i).val : ℕ) : ZMod 4) +
          ((2 * ∑ i : Fin n, (p.z i).val * (r.x i).val : ℕ) : ZMod 4) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        push_cast
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdec : ∀ a b c : ZMod 2,
            (2 : ZMod 4) * ↑a.val * ↑(b + c).val =
            (2 : ZMod 4) * ↑a.val * ↑b.val + 2 * ↑a.val * ↑c.val := by decide
        have hi := hdec (p.z i) (q.x i) (r.x i)
        simpa [mul_assoc] using hi
      have hsum2 :
          ((2 * ∑ i : Fin n, (p.z i + q.z i).val * (r.x i).val : ℕ) : ZMod 4) =
          ((2 * ∑ i : Fin n, (p.z i).val * (r.x i).val : ℕ) : ZMod 4) +
          ((2 * ∑ i : Fin n, (q.z i).val * (r.x i).val : ℕ) : ZMod 4) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        push_cast
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdec : ∀ a b c : ZMod 2,
            (2 : ZMod 4) * ↑(a + b).val * ↑c.val =
            (2 : ZMod 4) * ↑a.val * ↑c.val + 2 * ↑b.val * ↑c.val := by decide
        have hi := hdec (p.z i) (q.z i) (r.x i)
        simpa [mul_assoc] using hi
      rw [hsum1, hsum2]
      ring
    · simp [add_assoc]
    · simp [add_assoc]

@[simp]
lemma negPauli_mul_left {n : ℕ} (p q : Pauli n) : negPauli p * q = negPauli (p * q) := by
  ext <;> simp [negPauli]; ring

@[simp]
lemma negPauli_mul_right {n : ℕ} (p q : Pauli n) : p * negPauli q = negPauli (p * q) := by
  ext <;> simp [negPauli]; ring

@[simp]
lemma negPauli_negPauli {n : ℕ} (p : Pauli n) : negPauli (negPauli p) = p := by
  ext <;> simp [negPauli, add_assoc]
  decide

lemma negPauli_ne_self {n : ℕ} (p : Pauli n) : negPauli p ≠ p := by
  intro h
  have hp := congrArg Pauli.phase h
  simp only [negPauli] at hp
  have h2 : (2 : ZMod 4) = 0 := by
    have : p.phase + 2 = p.phase + 0 := by simpa using hp
    exact add_left_cancel this
  exact absurd h2 (by decide)

private lemma zmod4_two_mul_sum {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ZMod 2) :
    ((2 * (∑ i ∈ s, f i).val : ℕ) : ZMod 4) = ∑ i ∈ s, ((2 * (f i).val : ℕ) : ZMod 4) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hdec : ∀ x y : ZMod 2,
        ((2 * (x + y).val : ℕ) : ZMod 4) = ((2 * x.val : ℕ) : ZMod 4) + ((2 * y.val : ℕ) : ZMod 4) := by
      decide
    exact hdec _ _

lemma mul_comm_symplectic {n : ℕ} (p q : Pauli n) :
    p * q = if symplectic p q = 0 then q * p else negPauli (q * p) := by
  have hdiff :
      ((2 * ∑ i : Fin n, (p.z i).val * (q.x i).val : ℕ) : ZMod 4) -
      ((2 * ∑ i : Fin n, (q.z i).val * (p.x i).val : ℕ) : ZMod 4) =
      ((2 * (symplectic p q).val : ℕ) : ZMod 4) := by
    rw [symplectic, zmod4_two_mul_sum, Finset.mul_sum, Finset.mul_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdec : ∀ a b c d : ZMod 2,
        (2 : ZMod 4) * ↑c.val * ↑d.val - 2 * ↑b.val * ↑a.val =
        ((2 * (a * b + c * d).val : ℕ) : ZMod 4) := by decide
    have hi := hdec (p.x i) (q.z i) (p.z i) (q.x i)
    simpa [mul_assoc] using hi
  by_cases hs : symplectic p q = 0
  · simp only [hs, ↓reduceIte]
    ext
    · simp only [mul_phase]
      rw [hs] at hdiff
      simp only [ZMod.val_zero, mul_zero, Nat.cast_zero, sub_eq_zero] at hdiff
      rw [hdiff]
      ring
    · simp [add_comm]
    · simp [add_comm]
  · simp only [hs, ↓reduceIte]
    have hs1 : symplectic p q = 1 := by
      have hdec : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact hdec _ hs
    ext
    · simp only [negPauli, mul_phase]
      rw [hs1] at hdiff
      have h2 : ((2 * (1 : ZMod 2).val : ℕ) : ZMod 4) = 2 := by decide
      rw [h2, sub_eq_iff_eq_add] at hdiff
      rw [hdiff]
      ring
    · simp [negPauli, add_comm]
    · simp [negPauli, add_comm]

lemma mul_comm_iff {n : ℕ} (p q : Pauli n) : p * q = q * p ↔ symplectic p q = 0 := by
  constructor
  · intro h
    by_contra hs
    have h1 := mul_comm_symplectic p q
    simp only [hs, ↓reduceIte, h] at h1
    exact absurd h1.symm (negPauli_ne_self (q * p))
  · intro hs
    have h1 := mul_comm_symplectic p q
    simpa only [hs, ↓reduceIte] using h1

lemma mul_anticomm {n : ℕ} {p q : Pauli n} (h : symplectic p q ≠ 0) :
    p * q = negPauli (q * p) := by
  have h1 := mul_comm_symplectic p q
  simpa only [h, ↓reduceIte] using h1

lemma symplectic_self {n : ℕ} (p : Pauli n) : symplectic p p = 0 := by
  simp only [symplectic]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hdec : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
  exact hdec _ _

lemma symplectic_symm {n : ℕ} (p q : Pauli n) : symplectic p q = symplectic q p := by
  simp only [symplectic]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma symplectic_mul_left {n : ℕ} (p q r : Pauli n) :
    symplectic (p * q) r = symplectic p r + symplectic q r := by
  simp only [symplectic, mul_x, mul_z, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma symplectic_mul_right {n : ℕ} (p q r : Pauli n) :
    symplectic p (q * r) = symplectic p q + symplectic p r := by
  rw [symplectic_symm, symplectic_mul_left, symplectic_symm p q, symplectic_symm p r]

@[simp]
lemma symplectic_neg_left {n : ℕ} (p q : Pauli n) :
    symplectic (negPauli p) q = symplectic p q := by
  simp [symplectic, negPauli]

@[simp]
lemma symplectic_neg_right {n : ℕ} (p q : Pauli n) :
    symplectic p (negPauli q) = symplectic p q := by
  simp [symplectic, negPauli]

lemma negPauli_mul_self_eq_one {n : ℕ} {p : Pauli n} (hp : p * p = 1) :
    negPauli p * negPauli p = 1 := by
  rw [negPauli_mul_left, negPauli_mul_right, negPauli_negPauli, hp]

end PauliAlgebra

section MatrixRep

/-- Complex phase factor `I ^ k.val` for `k : ZMod 4`. -/
def phaseFactor (k : ZMod 4) : ℂ := Complex.I ^ k.val

lemma phaseFactor_zero : phaseFactor 0 = 1 := by
  simp [phaseFactor]

lemma phaseFactor_two : phaseFactor 2 = -1 := by
  have h2 : (2 : ZMod 4).val = 2 := by decide
  simp [phaseFactor, h2, Complex.I_sq]

lemma phaseFactor_add (a b : ZMod 4) :
    phaseFactor (a + b) = phaseFactor a * phaseFactor b := by
  simp only [phaseFactor, ZMod.val_add]
  have hmod : ∀ k : ℕ, Complex.I ^ (k % 4) = Complex.I ^ k := by
    intro k
    conv_rhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [hmod, pow_add]

lemma phaseFactor_two_mul (k : ℕ) :
    phaseFactor ((2 * k : ℕ) : ZMod 4) = (-1 : ℂ) ^ k := by
  induction k with
  | zero => simp [phaseFactor]
  | succ k ih =>
    have h1 : ((2 * (k + 1) : ℕ) : ZMod 4) = ((2 * k : ℕ) : ZMod 4) + 2 := by
      push_cast; ring
    rw [h1, phaseFactor_add, ih, phaseFactor_two, pow_succ]

/-- Sign factor `(-1)^{z · v}` for `z : Fin n → ZMod 2` and `v : Fin n → Bool`. -/
def signProd {n : ℕ} (z : Fin n → ZMod 2) (v : Fin n → Bool) : ℂ :=
  ∏ i : Fin n, if z i = 1 ∧ v i = true then (-1 : ℂ) else 1

lemma signProd_zero {n : ℕ} (v : Fin n → Bool) : signProd 0 v = 1 := by
  simp [signProd]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h a

private lemma phaseFactor_ne_zero (k : ZMod 4) : phaseFactor k ≠ 0 :=
  pow_ne_zero _ Complex.I_ne_zero

private lemma phaseFactor_injective : Function.Injective phaseFactor := by
  intro a b h
  have h0 : (0 : ZMod 4).val = 0 := by decide
  have h1 : (1 : ZMod 4).val = 1 := by decide
  have h2 : (2 : ZMod 4).val = 2 := by decide
  have h3 : (3 : ZMod 4).val = 3 := by decide
  have h4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases h4 a with rfl | rfl | rfl | rfl <;>
    rcases h4 b with rfl | rfl | rfl | rfl <;>
    simp [phaseFactor, h0, h1, h2, h3, Complex.I_sq, Complex.I_pow_three, Complex.ext_iff] at h <;>
    try norm_num at h
  all_goals rfl

lemma signProd_add {n : ℕ} (z₁ z₂ : Fin n → ZMod 2) (v : Fin n → Bool) :
    signProd (z₁ + z₂) v = signProd z₁ v * signProd z₂ v := by
  simp only [signProd, ← Finset.prod_mul_distrib, Pi.add_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases zmod2_cases (z₁ i) with h1 | h1 <;> rcases zmod2_cases (z₂ i) with h2 | h2 <;>
    cases v i <;> simp [h1, h2]

/-- Bitwise XOR of `v : Fin n → Bool` with `x : Fin n → ZMod 2`. -/
def xorVec {n : ℕ} (v : Fin n → Bool) (x : Fin n → ZMod 2) : Fin n → Bool :=
  fun i => xor (v i) (x i == 1)

lemma xorVec_zero {n : ℕ} (v : Fin n → Bool) : xorVec v 0 = v := by
  ext i
  simp only [xorVec, Pi.zero_apply]
  have h0 : ((0 : ZMod 2) == 1) = false := by decide
  simp [h0]

lemma xorVec_add {n : ℕ} (v : Fin n → Bool) (x₁ x₂ : Fin n → ZMod 2) :
    xorVec (xorVec v x₂) x₁ = xorVec v (x₁ + x₂) := by
  ext i
  simp only [xorVec, Pi.add_apply]
  have hdec : ∀ a b : ZMod 2, ∀ c : Bool,
      xor (xor c (b == 1)) (a == 1) = xor c ((a + b) == 1) := by decide
  exact hdec _ _ _

lemma signProd_xorVec {n : ℕ} (z : Fin n → ZMod 2) (v : Fin n → Bool) (x : Fin n → ZMod 2) :
    signProd z (xorVec v x) =
      phaseFactor ((2 * ∑ i : Fin n, (z i).val * (x i).val : ℕ) : ZMod 4) * signProd z v := by
  rw [phaseFactor_two_mul]
  simp only [signProd, xorVec]
  have hpow : (-1 : ℂ) ^ ∑ i : Fin n, (z i).val * (x i).val =
      ∏ i : Fin n, (-1 : ℂ) ^ ((z i).val * (x i).val) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hpow, ← Finset.prod_mul_distrib]
  have h0 : (0 : ZMod 2).val = 0 := by decide
  have h1 : (1 : ZMod 2).val = 1 := by decide
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases zmod2_cases (z i) with hz | hz <;> rcases zmod2_cases (x i) with hx | hx <;>
    by_cases hv : v i = true <;> simp [hz, hx, hv, h0, h1]

/-- Matrix representation of a `Pauli n` operator on `(Fin n → Bool) → ℂ`. -/
def Pauli.toMatrix {n : ℕ} (p : Pauli n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u v => if u = xorVec v p.x then phaseFactor p.phase * signProd p.z v else 0

lemma Pauli.toMatrix_one {n : ℕ} : (1 : Pauli n).toMatrix = 1 := by
  ext u v
  simp only [Pauli.toMatrix, one_x, one_z, one_phase, xorVec_zero, phaseFactor_zero,
    signProd_zero, mul_one, Matrix.one_apply]

lemma Pauli.toMatrix_neg {n : ℕ} (p : Pauli n) :
    (negPauli p).toMatrix = - p.toMatrix := by
  ext u v
  simp only [Pauli.toMatrix, negPauli, phaseFactor_add, phaseFactor_two, Matrix.neg_apply]
  split_ifs <;> ring

lemma Pauli.toMatrix_mul {n : ℕ} (p q : Pauli n) :
    (p * q).toMatrix = p.toMatrix * q.toMatrix := by
  ext u v
  simp only [Matrix.mul_apply, Pauli.toMatrix]
  rw [Finset.sum_eq_single (xorVec v q.x)]
  · simp only [mul_phase, mul_x, mul_z, xorVec_add, phaseFactor_add, signProd_add,
      signProd_xorVec, ↓reduceIte]
    split_ifs <;> ring
  · intro w _ hw
    simp only [hw, ↓reduceIte, mul_zero]
  · intro h
    exfalso
    exact h (Finset.mem_univ _)

lemma Pauli.toMatrix_injective {n : ℕ} : Function.Injective (Pauli.toMatrix (n := n)) := by
  intro p q h
  have hx : p.x = q.x := by
    have h0 := congr_fun (congr_fun h (xorVec (fun _ => false) p.x)) (fun _ => false)
    simp only [Pauli.toMatrix, ↓reduceIte] at h0
    by_contra hne
    have hneq : xorVec (fun _ => false) p.x ≠ xorVec (fun _ => false) q.x := by
      intro heq
      apply hne
      ext i
      have hi := congr_fun heq i
      simp only [xorVec] at hi
      rcases zmod2_cases (p.x i) with h1 | h1 <;> rcases zmod2_cases (q.x i) with h2 | h2 <;>
        simp_all
    simp only [hneq, ↓reduceIte] at h0
    have hne0 : phaseFactor p.phase * signProd p.z (fun _ => false) ≠ 0 :=
      mul_ne_zero (phaseFactor_ne_zero _) (by simp [signProd])
    exact hne0 h0
  have hphase : p.phase = q.phase := by
    have h0 := congr_fun (congr_fun h (xorVec (fun _ => false) p.x)) (fun _ => false)
    simp only [Pauli.toMatrix, hx, ↓reduceIte, signProd, Bool.false_eq_true, and_false,
      Finset.prod_const_one, mul_one] at h0
    exact phaseFactor_injective h0
  have hz : p.z = q.z := by
    ext i
    let v : Fin n → Bool := fun j => decide (j = i)
    have h0 := congr_fun (congr_fun h (xorVec v p.x)) v
    simp only [Pauli.toMatrix, hx, hphase, ↓reduceIte] at h0
    have hsp := mul_left_cancel₀ (phaseFactor_ne_zero q.phase) h0
    simp only [signProd, v] at hsp
    have hprod : ∀ z' : Fin n → ZMod 2,
        (∏ j : Fin n, if z' j = 1 ∧ decide (j = i) = true then (-1 : ℂ) else 1) =
        if z' i = 1 then (-1 : ℂ) else 1 := by
      intro z'
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod p.z, hprod q.z] at hsp
    rcases zmod2_cases (p.z i) with hpz | hpz <;> rcases zmod2_cases (q.z i) with hqz | hqz <;>
      simp [hpz, hqz] at hsp ⊢
    all_goals norm_num at hsp
  exact Pauli.ext hphase hx hz

lemma Pauli.toMatrix_trace {n : ℕ} (p : Pauli n) :
    Matrix.trace p.toMatrix =
      if p.x = 0 ∧ p.z = 0 then ((2 ^ n : ℕ) : ℂ) * phaseFactor p.phase else 0 := by
  simp only [Matrix.trace, Matrix.diag, Pauli.toMatrix]
  by_cases hx : p.x = 0
  · simp only [hx, xorVec_zero, ↓reduceIte, true_and]
    by_cases hz : p.z = 0
    · simp only [hz, ↓reduceIte, signProd_zero, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    · simp only [eq_false hz, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, p.z i₀ ≠ 0 := by
        by_contra h; apply hz; ext i; by_contra hi; exact h ⟨i, hi⟩
      have hi₀1 : p.z i₀ = 1 := (zmod2_cases (p.z i₀)).resolve_left hi₀
      rw [← Finset.mul_sum Finset.univ (fun v => signProd p.z v) (phaseFactor p.phase)]
      suffices hsum : ∑ v : Fin n → Bool, signProd p.z v = 0 by rw [hsum, mul_zero]
      let f : (Fin n → Bool) → (Fin n → Bool) := fun v j => if j = i₀ then !v i₀ else v j
      have hf_inv : ∀ v, f (f v) = v := fun v => by
        ext j; dsimp [f]; by_cases h : j = i₀ <;> simp [h]
      have hsign : ∀ v, signProd p.z (f v) = - signProd p.z v := by
        intro v
        simp only [signProd]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hrest : ∏ j ∈ Finset.univ.erase i₀, (if p.z j = 1 ∧ f v j = true then (-1 : ℂ) else 1) =
            ∏ j ∈ Finset.univ.erase i₀, (if p.z j = 1 ∧ v j = true then (-1 : ℂ) else 1) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
          simp [f, hne]
        rw [hrest]
        simp only [f, ↓reduceIte, hi₀1, true_and]
        cases v i₀ <;> simp
      have hsum_eq : ∑ v : Fin n → Bool, signProd p.z (f v) = ∑ v : Fin n → Bool, signProd p.z v :=
        Fintype.sum_bijective f ⟨fun v w h => by simpa [hf_inv] using congrArg f h,
          fun v => ⟨f v, hf_inv v⟩⟩ _ _ fun _ => rfl
      have hneg : ∑ v : Fin n → Bool, signProd p.z (f v) = - ∑ v : Fin n → Bool, signProd p.z v := by
        simp_rw [hsign, Finset.sum_neg_distrib]
      rw [hsum_eq] at hneg
      have h2 : (2 : ℂ) * ∑ v : Fin n → Bool, signProd p.z v = 0 := by
        calc (2 : ℂ) * ∑ v, signProd p.z v = ∑ v, signProd p.z v + ∑ v, signProd p.z v := by ring
        _ = 0 := by nth_rw 1 [hneg]; rw [neg_add_cancel]
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · have hne : ∀ v : Fin n → Bool, v ≠ xorVec v p.x := by
      intro v h
      apply hx
      ext i
      have hi := congr_fun h i
      simp only [xorVec] at hi
      rcases zmod2_cases (p.x i) with h1 | h1 <;> by_cases hv : v i = true <;>
        simp [h1, hv] at hi ⊢
    simp only [hx, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun v _ => by simp only [hne v, ↓reduceIte]

end MatrixRep

section Clifford

/-- Symplectic update for Hadamard gate `H` on qubit `k`. -/
def cliffordH {n : ℕ} (k : Fin n) (p : Pauli n) : Pauli n :=
  { phase := p.phase + 2 * (p.x k).val * (p.z k).val
    x := Function.update p.x k (p.z k)
    z := Function.update p.z k (p.x k) }

/-- Symplectic update for Phase gate `S` on qubit `k`. -/
def cliffordS {n : ℕ} (k : Fin n) (p : Pauli n) : Pauli n :=
  { phase := p.phase + (p.x k).val
    x := p.x
    z := Function.update p.z k (p.z k + p.x k) }

/-- Symplectic update for `CNOT` gate with control `c` and target `t` (`c ≠ t`). -/
def cliffordCNOT {n : ℕ} (c t : Fin n) (p : Pauli n) : Pauli n :=
  { phase := p.phase
    x := Function.update p.x t (p.x t + p.x c)
    z := Function.update p.z c (p.z c + p.z t) }

lemma cliffordH_one {n : ℕ} (k : Fin n) : cliffordH k (1 : Pauli n) = 1 := by
  ext <;> simp [cliffordH]

lemma cliffordS_one {n : ℕ} (k : Fin n) : cliffordS k (1 : Pauli n) = 1 := by
  ext <;> simp [cliffordS]

lemma cliffordCNOT_one {n : ℕ} (c t : Fin n) : cliffordCNOT c t (1 : Pauli n) = 1 := by
  ext <;> simp [cliffordCNOT]

lemma cliffordH_mul {n : ℕ} (k : Fin n) (p q : Pauli n) :
    cliffordH k (p * q) = cliffordH k p * cliffordH k q := by
  apply Pauli.ext
  · simp only [cliffordH, mul_phase, mul_x, mul_z, Pi.add_apply]
    have hk : ∀ i : Fin n, i ≠ k →
        (Function.update p.z k (p.x k) i).val * (Function.update q.x k (q.z k) i).val =
        (p.z i).val * (q.x i).val := fun i hi => by simp [Function.update_of_ne hi]
    have hsplit : ∀ f : Fin n → ℕ, ∑ i : Fin n, f i = f k + ∑ i ∈ Finset.univ.erase k, f i :=
      fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).symm
    rw [hsplit, hsplit (fun i => (Function.update p.z k (p.x k) i).val * (Function.update q.x k (q.z k) i).val)]
    have hrest : ∑ i ∈ Finset.univ.erase k,
        (Function.update p.z k (p.x k) i).val * (Function.update q.x k (q.z k) i).val =
        ∑ i ∈ Finset.univ.erase k, (p.z i).val * (q.x i).val :=
      Finset.sum_congr rfl fun i hi => hk i (Finset.ne_of_mem_erase hi)
    rw [hrest, Function.update_self, Function.update_self]
    push_cast
    have hk_eq : ∀ a b c d : ZMod 2,
        (2 : ZMod 4) * ↑(a + b).val * ↑(c + d).val + 2 * (↑c.val * ↑b.val) =
        2 * ↑a.val * ↑c.val + 2 * ↑b.val * ↑d.val + 2 * (↑a.val * ↑d.val) := by decide
    have h_ := hk_eq (p.x k) (q.x k) (p.z k) (q.z k)
    linear_combination h_
  · ext i; by_cases hi : i = k <;> simp [cliffordH, hi]
  · ext i; by_cases hi : i = k <;> simp [cliffordH, hi]

lemma cliffordS_mul {n : ℕ} (k : Fin n) (p q : Pauli n) :
    cliffordS k (p * q) = cliffordS k p * cliffordS k q := by
  apply Pauli.ext
  · simp only [cliffordS, mul_phase, mul_x, mul_z, Pi.add_apply]
    have hsplit : ∀ f : Fin n → ℕ, ∑ i : Fin n, f i = f k + ∑ i ∈ Finset.univ.erase k, f i :=
      fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).symm
    rw [hsplit, hsplit (fun i => (Function.update p.z k (p.z k + p.x k) i).val * (q.x i).val)]
    have hrest : ∑ i ∈ Finset.univ.erase k,
        (Function.update p.z k (p.z k + p.x k) i).val * (q.x i).val =
        ∑ i ∈ Finset.univ.erase k, (p.z i).val * (q.x i).val :=
      Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [hrest, Function.update_self]
    push_cast
    have hk_eq : ∀ a b c : ZMod 2,
        (↑(a + b).val : ZMod 4) + 2 * (↑c.val * ↑b.val) =
        ↑a.val + ↑b.val + 2 * (↑(c + a).val * ↑b.val) := by decide
    have h_ := hk_eq (p.x k) (q.x k) (p.z k)
    linear_combination h_
  · simp [cliffordS]
  · ext i; by_cases hi : i = k <;> simp [cliffordS, hi]; ring

lemma cliffordCNOT_mul {n : ℕ} {c t : Fin n} (hct : c ≠ t) (p q : Pauli n) :
    cliffordCNOT c t (p * q) = cliffordCNOT c t p * cliffordCNOT c t q := by
  apply Pauli.ext
  · simp only [cliffordCNOT, mul_phase, mul_x, mul_z, Pi.add_apply]
    have hsum :
        ((2 * ∑ i : Fin n, (p.z i).val * (q.x i).val : ℕ) : ZMod 4) =
        ((2 * ∑ i : Fin n, (Function.update p.z c (p.z c + p.z t) i).val *
          (Function.update q.x t (q.x t + q.x c) i).val : ℕ) : ZMod 4) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      push_cast
      have hct' : t ≠ c := hct.symm
      have hsplit : ∀ f : Fin n → ZMod 4, ∑ i : Fin n, f i =
          f c + f t + ∑ i ∈ (Finset.univ.erase c).erase t, f i := by
        intro f
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ c)]
        rw [← Finset.add_sum_erase (Finset.univ.erase c) f (Finset.mem_erase.mpr ⟨hct', Finset.mem_univ t⟩)]
        ring
      rw [hsplit, hsplit]
      have hrest : ∑ i ∈ (Finset.univ.erase c).erase t,
          (2 : ZMod 4) * ↑(p.z i).val * ↑(q.x i).val =
          ∑ i ∈ (Finset.univ.erase c).erase t,
          (2 : ZMod 4) * ↑(Function.update p.z c (p.z c + p.z t) i).val *
            ↑(Function.update q.x t (q.x t + q.x c) i).val := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hit : i ≠ t := (Finset.mem_erase.mp hi).1
        have hic : i ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hic, hit]
      simp_rw [← mul_assoc] at hrest ⊢
      rw [hrest, Function.update_self, Function.update_self, Function.update_of_ne hct,
        Function.update_of_ne hct']
      have hdec : ∀ a b c' d : ZMod 2,
          (2 : ZMod 4) * ↑a.val * ↑d.val + 2 * ↑b.val * ↑c'.val =
          2 * ↑(a + b).val * ↑d.val + 2 * ↑b.val * ↑(c' + d).val := by decide
      have h_ := hdec (p.z c) (p.z t) (q.x t) (q.x c)
      linear_combination h_
    rw [hsum]
  · ext i; by_cases hi : i = t <;> simp [cliffordCNOT, hi]; ring
  · ext i; by_cases hi : i = c <;> simp [cliffordCNOT, hi]; ring

/-- Hadamard unitary matrix on qubit `k` in `Matrix (Fin n → Bool) (Fin n → Bool) ℂ`. -/
noncomputable def hadamardMatrix {n : ℕ} (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u v =>
    if (∀ i, i ≠ k → u i = v i) then
      (1 / (Real.sqrt 2 : ℂ)) * (if u k = true ∧ v k = true then -1 else 1)
    else 0

/-- Phase gate `S` unitary matrix on qubit `k` in `Matrix (Fin n → Bool) (Fin n → Bool) ℂ`. -/
def phaseMatrix {n : ℕ} (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u v => if u = v then (if u k = true then Complex.I else 1) else 0

/-- `CNOT` unitary permutation matrix with control `c` and target `t`. -/
def cnotMatrix {n : ℕ} (c t : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u v => if u = Function.update v t (xor (v t) (v c)) then 1 else 0

lemma hadamard_conj {n : ℕ} (k : Fin n) (p : Pauli n) :
    hadamardMatrix k * p.toMatrix * (hadamardMatrix k)ᴴ = (cliffordH k p).toMatrix := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pauli.toMatrix, hadamardMatrix]
  -- Simplify the inner sum over `w₁, w₂` using the `if w₁ = xorVec w₂ p.x` and `if u = xorVec v ...`
  have hsqrt : (1 / (Real.sqrt 2 : ℂ)) * star (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    calc (1 / (Real.sqrt 2 : ℂ)) * star (1 / (Real.sqrt 2 : ℂ))
        = 1 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
            rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]; ring
    _ = 1 / 2 := by rw [h2]
  -- For any `a : Fin n → Bool`, let `flip a = Function.update a k (!a k)`.
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun a => Function.update a k (!a k)
  have hsum_eq : ∀ f : (Fin n → Bool) → ℂ, ∀ a : Fin n → Bool,
      (∑ b : Fin n → Bool, if (∀ i, i ≠ k → a i = b i) then f b else 0) =
      f (Function.update a k false) + f (Function.update a k true) := by
    intro f a
    have hmem : Finset.univ = ({Function.update a k false, Function.update a k true} : Finset (Fin n → Bool)) ∪
        (Finset.univ \ {Function.update a k false, Function.update a k true}) := by
      ext b; simp
    have hne_ft : Function.update a k false ≠ Function.update a k true := by
      intro h; have := congr_fun h k; simp at this
    have hdisj : Disjoint ({Function.update a k false, Function.update a k true} : Finset (Fin n → Bool))
        (Finset.univ \ {Function.update a k false, Function.update a k true}) := disjoint_sdiff_self_right
    rw [hmem, Finset.sum_union hdisj, Finset.sum_pair hne_ft]
    have hzero : ∑ b ∈ Finset.univ \ {Function.update a k false, Function.update a k true},
        (if (∀ i, i ≠ k → a i = b i) then f b else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [ite_eq_right]
      intro hall
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hb
      cases hbk : b k
      · apply hb.1; ext i; by_cases hi : i = k <;> simp [hi, hbk, hall]
      · apply hb.2; ext i; by_cases hi : i = k <;> simp [hi, hbk, hall]
    rw [hzero, add_zero]
    have h1 : ∀ i, i ≠ k → a i = Function.update a k false i := fun i hi => by simp [hi]
    have h2 : ∀ i, i ≠ k → a i = Function.update a k true i := fun i hi => by simp [hi]
    simp only [eq_true h1, eq_true h2, ↓reduceIte]
  -- Reduce the outer sum over `w₂` to `Function.update v k false` and `Function.update v k true`
  have hstar_eq : ∀ b : Fin n → Bool,
      star (if (∀ i, i ≠ k → v i = b i) then
        (1 / (Real.sqrt 2 : ℂ)) * (if v k = true ∧ b k = true then (-1 : ℂ) else 1) else 0) =
      if (∀ i, i ≠ k → v i = b i) then
        star (1 / (Real.sqrt 2 : ℂ)) * (if v k = true ∧ b k = true then (-1 : ℂ) else 1) else 0 := by
    intro b; split_ifs <;> simp
  simp_rw [hstar_eq]
  have houter :
      ∑ w₂ : Fin n → Bool,
        (∑ w₁ : Fin n → Bool,
          (if ∀ i, i ≠ k → u i = w₁ i then
            (1 / (Real.sqrt 2 : ℂ)) * (if u k = true ∧ w₁ k = true then (-1 : ℂ) else 1) else 0) *
          if w₁ = xorVec w₂ p.x then phaseFactor p.phase * signProd p.z w₂ else 0) *
        (if ∀ i, i ≠ k → v i = w₂ i then
          star (1 / (Real.sqrt 2 : ℂ)) * (if v k = true ∧ w₂ k = true then (-1 : ℂ) else 1) else 0) =
      ∑ w₂ : Fin n → Bool,
        (if ∀ i, i ≠ k → v i = w₂ i then
          (if ∀ i, i ≠ k → u i = xorVec w₂ p.x i then
            ((1 / (Real.sqrt 2 : ℂ)) * (if u k = true ∧ xorVec w₂ p.x k = true then (-1 : ℂ) else 1)) *
            (phaseFactor p.phase * signProd p.z w₂) *
            (star (1 / (Real.sqrt 2 : ℂ)) * (if v k = true ∧ w₂ k = true then (-1 : ℂ) else 1))
          else 0)
        else 0) := by
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Finset.sum_eq_single (xorVec w₂ p.x)]
    · simp only [↓reduceIte]
      split_ifs <;> ring
    · intro w₁ _ hw₁; simp [hw₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [houter, hsum_eq _ v]
  by_cases huv : ∀ i, i ≠ k → u i = xorVec v (cliffordH k p).x i
  · have hu_rest : ∀ b : Bool, ∀ i, i ≠ k → u i = xorVec (Function.update v k b) p.x i := by
      intro b i hi
      have h1 := huv i hi
      simp only [cliffordH, xorVec, Function.update_of_ne hi] at h1 ⊢
      exact h1
    simp only [eq_true (hu_rest false), eq_true (hu_rest true), ↓reduceIte]
    have hu_eq : u = xorVec v (cliffordH k p).x ↔ u k = xor (v k) ((p.z k) == 1) := by
      constructor
      · intro h; have := congr_fun h k; simp [cliffordH, xorVec] at this; exact this
      · intro hk; ext i; by_cases hi : i = k
        · subst hi; simp [cliffordH, xorVec, hk]
        · exact huv i hi
    have hsp_rest : ∀ b : Bool,
        signProd p.z (Function.update v k b) =
        (if p.z k = 1 ∧ b = true then (-1 : ℂ) else 1) *
        signProd (cliffordH k p).z v / (if (cliffordH k p).z k = 1 ∧ v k = true then (-1 : ℂ) else 1) := by
      intro b
      simp only [signProd, cliffordH]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hrest : ∏ i ∈ Finset.univ.erase k, (if p.z i = 1 ∧ Function.update v k b i = true then (-1 : ℂ) else 1) =
          ∏ i ∈ Finset.univ.erase k, (if Function.update p.z k (p.x k) i = 1 ∧ v i = true then (-1 : ℂ) else 1) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ k := Finset.ne_of_mem_erase hi
        simp [hne]
      rw [hrest]
      simp only [Function.update_self]
      have hne0 : (if p.x k = 1 ∧ v k = true then (-1 : ℂ) else 1) ≠ 0 := by split_ifs <;> norm_num
      have hmul_div : ∀ a b c : ℂ, b ≠ 0 → a * c = a * (b * c) / b := by
        intro a b c hb
        rw [mul_comm b c, ← mul_assoc, mul_div_cancel_right₀ _ hb]
      exact hmul_div _ _ _ hne0
    rw [hsp_rest false, hsp_rest true]
    have hpf : phaseFactor (cliffordH k p).phase =
        phaseFactor p.phase * phaseFactor ((2 * (p.x k).val * (p.z k).val : ℕ) : ZMod 4) := by
      simp only [cliffordH, phaseFactor_add]; congr 2; push_cast; ring
    have hxk : (if p.z k = 1 ∧ false = true then (-1 : ℂ) else 1) = 1 := by simp
    have htk : (if p.z k = 1 ∧ true = true then (-1 : ℂ) else 1) = if p.z k = 1 then -1 else 1 := by simp
    rw [hxk, htk]
    have hk_sign : ∀ b : Bool, xorVec (Function.update v k b) p.x k = xor b (p.x k == 1) := by
      intro b; simp [xorVec]
    rw [hk_sign false, hk_sign true]
    have hdiv_ne : (if (cliffordH k p).z k = 1 ∧ v k = true then (-1 : ℂ) else 1) ≠ 0 := by
      split_ifs <;> norm_num
    simp only [hu_eq]
    have hdiv_ne' : (if p.x k = 1 ∧ v k = true then (-1 : ℂ) else 1) ≠ 0 := by
      split_ifs <;> norm_num
    have hstar_sqrt : star (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by
      rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hpf_val : phaseFactor ((2 * (p.x k).val * (p.z k).val : ℕ) : ZMod 4) =
        if p.x k = 1 ∧ p.z k = 1 then -1 else 1 := by
      rcases zmod2_cases (p.x k) with h | h <;> rcases zmod2_cases (p.z k) with h' | h' <;>
        simp [h, h', phaseFactor, show (0 : ZMod 2).val = 0 from by decide,
          show (1 : ZMod 2).val = 1 from by decide,
          show (2 : ZMod 4).val = 2 from by decide, Complex.I_sq]
    rw [hpf, hpf_val, hstar_sqrt]
    rcases zmod2_cases (p.x k) with hpx | hpx <;> rcases zmod2_cases (p.z k) with hpz | hpz <;>
      by_cases huk : u k = true <;> by_cases hvk : v k = true <;>
      simp [cliffordH, xorVec, hpx, hpz, huk, hvk] at * <;>
      field_simp [hdiv_ne'] <;>
      simp only [hsq2] <;>
      ring
  · have hu_not : ∀ b : Bool, ¬ (∀ i, i ≠ k → u i = xorVec (Function.update v k b) p.x i) := by
      intro b h
      apply huv
      intro i hi
      have h1 := h i hi
      simp only [cliffordH, xorVec, Function.update_of_ne hi] at h1 ⊢
      exact h1
    have hu_ne : u ≠ xorVec v (cliffordH k p).x := by
      intro h; apply huv; intro i _; rw [h]
    rw [ite_eq_right (fun h => absurd h (hu_not false)),
      ite_eq_right (fun h => absurd h (hu_not true)),
      ite_eq_right (fun h => absurd h hu_ne)]
    ring

lemma phase_conj {n : ℕ} (k : Fin n) (p : Pauli n) :
    phaseMatrix k * p.toMatrix * (phaseMatrix k)ᴴ = (cliffordS k p).toMatrix := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pauli.toMatrix, phaseMatrix]
  rw [Finset.sum_eq_single v]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte, cliffordS]
      by_cases huv : u = xorVec v p.x
      · simp only [huv, ↓reduceIte]
        have huk : u k = xor (v k) (p.x k == 1) := by
          have := congr_fun huv k; simp [xorVec] at this; exact this
        have hsp : signProd (Function.update p.z k (p.z k + p.x k)) v =
            (if p.x k = 1 ∧ v k = true then (-1 : ℂ) else 1) * signProd p.z v := by
          simp only [signProd]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          have hrest : ∏ i ∈ Finset.univ.erase k,
              (if Function.update p.z k (p.z k + p.x k) i = 1 ∧ v i = true then (-1 : ℂ) else 1) =
              ∏ i ∈ Finset.univ.erase k, (if p.z i = 1 ∧ v i = true then (-1 : ℂ) else 1) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            simp [Finset.ne_of_mem_erase hi]
          rw [hrest, Function.update_self]
          have h1 : (if p.z k + p.x k = 1 ∧ v k = true then (-1 : ℂ) else 1) =
              (if p.x k = 1 ∧ v k = true then (-1 : ℂ) else 1) *
              (if p.z k = 1 ∧ v k = true then (-1 : ℂ) else 1) := by
            rcases zmod2_cases (p.x k) with hpx | hpx <;> rcases zmod2_cases (p.z k) with hpz | hpz <;>
              by_cases hv : v k = true <;> simp [hpx, hpz, hv]
          rw [h1, mul_assoc]
        rw [hsp, phaseFactor_add]
        have hpf1 : phaseFactor ((p.x k).val : ZMod 4) =
            if p.x k = 1 then Complex.I else 1 := by
          rcases zmod2_cases (p.x k) with hpx | hpx <;>
            simp [hpx, phaseFactor, show (0 : ZMod 2).val = 0 from by decide,
              show (1 : ZMod 2).val = 1 from by decide,
              show (0 : ZMod 4).val = 0 from by decide,
              show (1 : ZMod 4).val = 1 from by decide]
        rw [hpf1]
        rcases zmod2_cases (p.x k) with hpx | hpx <;> by_cases hvk : v k = true <;>
          simp [xorVec, hpx, hvk]
        all_goals ring_nf
        simp [Complex.I_sq]
      · simp only [huv, ↓reduceIte]; ring
    · intro w _ hw; rw [ite_eq_right (fun h => absurd h hw.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw; rw [ite_eq_right (fun h => absurd h hw.symm), star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cnot_conj {n : ℕ} {c t : Fin n} (hct : c ≠ t) (p : Pauli n) :
    cnotMatrix c t * p.toMatrix * (cnotMatrix c t)ᴴ = (cliffordCNOT c t p).toMatrix := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pauli.toMatrix, cnotMatrix]
  let v' : Fin n → Bool := Function.update v t (xor (v t) (v c))
  have hv_eq : ∀ w : Fin n → Bool, (v = Function.update w t (xor (w t) (w c))) ↔ w = v' := by
    intro w
    constructor
    · intro h
      ext i
      by_cases hit : i = t
      · subst hit
        have hc : v c = w c := by have := congr_fun h c; simp [hct] at this; exact this
        have ht : v i = xor (w i) (w c) := by have := congr_fun h i; simp at this; exact this
        simp [v', hc, ht]
      · have := congr_fun h i; simp [hit] at this; simp [v', hit, this]
    · intro h
      subst h
      ext i
      by_cases hit : i = t
      · subst hit; simp [v', hct]
      · simp [v', hit]
  rw [Finset.sum_eq_single v']
  · simp only [(hv_eq v').mpr rfl, ↓reduceIte]
    let u' : Fin n → Bool := Function.update u t (xor (u t) (u c))
    have hu_eq : ∀ w : Fin n → Bool, (u = Function.update w t (xor (w t) (w c))) ↔ w = u' := by
      intro w
      constructor
      · intro h
        ext i
        by_cases hit : i = t
        · subst hit
          have hc : u c = w c := by have := congr_fun h c; simp [hct] at this; exact this
          have ht : u i = xor (w i) (w c) := by have := congr_fun h i; simp at this; exact this
          simp [u', hc, ht]
        · have := congr_fun h i; simp [hit] at this; simp [u', hit, this]
      · intro h
        subst h
        ext i
        by_cases hit : i = t
        · subst hit; simp [u', hct]
        · simp [u', hit]
    rw [Finset.sum_eq_single u']
    · simp only [← (hu_eq u').mpr rfl, ↓reduceIte, one_mul, cliffordCNOT]
      have hu'_xor : u' = xorVec v' p.x ↔ u = xorVec v (Function.update p.x t (p.x t + p.x c)) := by
        rw [eq_comm, ← hu_eq (xorVec v' p.x)]
        constructor <;> intro h <;> rw [h] <;> ext i
        · by_cases hit : i = t
          · subst hit
            rcases zmod2_cases (p.x i) with hxt | hxt <;> rcases zmod2_cases (p.x c) with hxc | hxc <;>
              by_cases hvt : v i = true <;> by_cases hvc : v c = true <;>
              simp [xorVec, v', hct, hxt, hxc, hvt, hvc]
          · simp [xorVec, v', hit]
        · by_cases hit : i = t
          · subst hit
            rcases zmod2_cases (p.x i) with hxt | hxt <;> rcases zmod2_cases (p.x c) with hxc | hxc <;>
              by_cases hvt : v i = true <;> by_cases hvc : v c = true <;>
              simp [xorVec, v', hct, hxt, hxc, hvt, hvc]
          · simp [xorVec, v', hit]
      simp only [hu'_xor]
      have hsp : signProd p.z v' = signProd (Function.update p.z c (p.z c + p.z t)) v := by
        simp only [signProd, v']
        have hct' : t ≠ c := hct.symm
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase c) _ (Finset.mem_erase.mpr ⟨hct', Finset.mem_univ t⟩)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase c) _ (Finset.mem_erase.mpr ⟨hct', Finset.mem_univ t⟩)]
        have hrest : ∏ i ∈ (Finset.univ.erase c).erase t,
            (if p.z i = 1 ∧ Function.update v t (xor (v t) (v c)) i = true then (-1 : ℂ) else 1) =
            ∏ i ∈ (Finset.univ.erase c).erase t,
            (if Function.update p.z c (p.z c + p.z t) i = 1 ∧ v i = true then (-1 : ℂ) else 1) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hit : i ≠ t := (Finset.mem_erase.mp hi).1
          have hic : i ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hit, hic]
        rw [hrest]
        simp only [Function.update_self, Function.update_of_ne hct, Function.update_of_ne hct']
        rcases zmod2_cases (p.z c) with hzc | hzc <;> rcases zmod2_cases (p.z t) with hzt | hzt <;>
          by_cases hvc : v c = true <;> by_cases hvt : v t = true <;>
          simp [hzc, hzt, hvc, hvt]
      by_cases h : u = xorVec v (Function.update p.x t (p.x t + p.x c))
      · simp only [← (hv_eq v').mpr rfl, h, ↓reduceIte, star_one, mul_one, hsp]
      · simp only [← (hv_eq v').mpr rfl, eq_false h, ↓reduceIte, zero_mul]
    · intro w _ hw
      rw [ite_eq_right (fun h => absurd h (mt (hu_eq w).mp hw)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw; rw [ite_eq_right (fun h => absurd h (mt (hv_eq w).mp hw)), star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Elementary Clifford gate on `n` qubits. -/
inductive CliffordGate (n : ℕ) where
  | H (k : Fin n)
  | S (k : Fin n)
  | CNOT (c t : Fin n) (h : c ≠ t)

/-- Symplectic action of a single Clifford gate as a monoid automorphism of `Pauli n`. -/
def evalGate {n : ℕ} : CliffordGate n → Pauli n ≃* Pauli n
  | .H k =>
    { toFun := cliffordH k
      invFun := cliffordH k
      left_inv := fun p => by
        apply Pauli.ext
        · simp only [cliffordH, Function.update_self]
          have hdec : ∀ a b : ZMod 2, (2 : ZMod 4) * ↑a.val * ↑b.val + 2 * ↑b.val * ↑a.val = 0 := by decide
          have h_ := hdec (p.x k) (p.z k)
          linear_combination h_
        · simp [cliffordH, Function.update_idem]
        · simp [cliffordH, Function.update_idem]
      right_inv := fun p => by
        apply Pauli.ext
        · simp only [cliffordH, Function.update_self]
          have hdec : ∀ a b : ZMod 2, (2 : ZMod 4) * ↑a.val * ↑b.val + 2 * ↑b.val * ↑a.val = 0 := by decide
          have h_ := hdec (p.x k) (p.z k)
          linear_combination h_
        · simp [cliffordH, Function.update_idem]
        · simp [cliffordH, Function.update_idem]
      map_mul' := cliffordH_mul k }
  | .S k =>
    { toFun := cliffordS k
      invFun := fun p => cliffordS k (cliffordS k (cliffordS k p))
      left_inv := fun p => by
        apply Pauli.ext
        · simp only [cliffordS, Function.update_self]
          have hdec : ∀ a : ZMod 2, (↑a.val : ZMod 4) + ↑a.val + ↑a.val + ↑a.val = 0 := by decide
          have h_ := hdec (p.x k)
          linear_combination h_
        · simp [cliffordS]
        · ext i; by_cases hi : i = k <;> simp [cliffordS, hi]
          have hdec : ∀ a b : ZMod 2, b + a + a + a + a = b := by decide
          exact hdec _ _
      right_inv := fun p => by
        apply Pauli.ext
        · simp only [cliffordS, Function.update_self]
          have hdec : ∀ a : ZMod 2, (↑a.val : ZMod 4) + ↑a.val + ↑a.val + ↑a.val = 0 := by decide
          have h_ := hdec (p.x k)
          linear_combination h_
        · simp [cliffordS]
        · ext i; by_cases hi : i = k <;> simp [cliffordS, hi]
          have hdec : ∀ a b : ZMod 2, b + a + a + a + a = b := by decide
          exact hdec _ _
      map_mul' := cliffordS_mul k }
  | .CNOT c t hct =>
    { toFun := cliffordCNOT c t
      invFun := cliffordCNOT c t
      left_inv := fun p => by
        apply Pauli.ext
        · rfl
        · ext i; by_cases hi : i = t <;> simp [cliffordCNOT, hi, hct]
          have hdec : ∀ a b : ZMod 2, a + b + b = a := by decide
          exact hdec _ _
        · ext i; by_cases hi : i = c <;> simp [cliffordCNOT, hi, hct.symm]
          have hdec : ∀ a b : ZMod 2, a + b + b = a := by decide
          exact hdec _ _
      right_inv := fun p => by
        apply Pauli.ext
        · rfl
        · ext i; by_cases hi : i = t <;> simp [cliffordCNOT, hi, hct]
          have hdec : ∀ a b : ZMod 2, a + b + b = a := by decide
          exact hdec _ _
        · ext i; by_cases hi : i = c <;> simp [cliffordCNOT, hi, hct.symm]
          have hdec : ∀ a b : ZMod 2, a + b + b = a := by decide
          exact hdec _ _
      map_mul' := cliffordCNOT_mul hct }

/-- Unitary matrix of a single Clifford gate. -/
noncomputable def gateMatrix {n : ℕ} :
    CliffordGate n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | .H k => hadamardMatrix k
  | .S k => phaseMatrix k
  | .CNOT c t _ => cnotMatrix c t

lemma gateMatrix_conj {n : ℕ} (g : CliffordGate n) (p : Pauli n) :
    gateMatrix g * p.toMatrix * (gateMatrix g)ᴴ = (evalGate g p).toMatrix := by
  cases g with
  | H k => exact hadamard_conj k p
  | S k => exact phase_conj k p
  | CNOT c t hct => exact cnot_conj hct p

lemma evalGate_neg {n : ℕ} (g : CliffordGate n) (p : Pauli n) :
    evalGate g (negPauli p) = negPauli (evalGate g p) := by
  cases g <;> ext <;> simp [evalGate, cliffordH, cliffordS, cliffordCNOT, negPauli] <;> ring

lemma evalGate_symplectic {n : ℕ} (g : CliffordGate n) (p q : Pauli n) :
    symplectic (evalGate g p) (evalGate g q) = symplectic p q := by
  by_cases h : symplectic p q = 0
  · rw [h]
    rw [← mul_comm_iff, ← map_mul, (mul_comm_iff p q).mpr h, map_mul]
  · have hne : symplectic (evalGate g p) (evalGate g q) ≠ 0 := by
      intro h0
      have hcomm : evalGate g (p * q) = evalGate g (q * p) := by
        rw [map_mul, map_mul, (mul_comm_iff _ _).mpr h0]
      exact h ((mul_comm_iff p q).mp ((evalGate g).injective hcomm))
    have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := fun a ha => by
      fin_cases a
      · exact absurd rfl ha
      · rfl
    rw [h1 _ h, h1 _ hne]

/-- Symplectic action of a list of Clifford gates (applied left-to-right). -/
def evalCircuit {n : ℕ} (c : List (CliffordGate n)) : Pauli n ≃* Pauli n :=
  c.foldl (fun e g => e.trans (evalGate g)) (MulEquiv.refl (Pauli n))

/-- Unitary matrix of a list of Clifford gates (applied left-to-right). -/
noncomputable def circuitMatrix {n : ℕ} (c : List (CliffordGate n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  c.foldl (fun U g => gateMatrix g * U) 1

lemma evalCircuit_cons {n : ℕ} (g : CliffordGate n) (c : List (CliffordGate n)) (p : Pauli n) :
    evalCircuit (g :: c) p = evalCircuit c (evalGate g p) := by
  simp only [evalCircuit, List.foldl_cons]
  suffices h : ∀ (c : List (CliffordGate n)) (e : Pauli n ≃* Pauli n) (q : Pauli n),
      c.foldl (fun acc x => acc.trans (evalGate x)) e q =
      c.foldl (fun acc x => acc.trans (evalGate x)) (MulEquiv.refl _) (e q) by
    exact h c (MulEquiv.refl (Pauli n) |>.trans (evalGate g)) p
  intro c
  induction c with
  | nil => intro e q; rfl
  | cons x xs ih =>
    intro e q
    simp only [List.foldl_cons]
    rw [ih (e.trans (evalGate x)) q, ih ((MulEquiv.refl _).trans (evalGate x)) (e q)]
    rfl

lemma circuitMatrix_cons {n : ℕ} (g : CliffordGate n) (c : List (CliffordGate n)) :
    circuitMatrix (g :: c) = circuitMatrix c * gateMatrix g := by
  simp only [circuitMatrix, List.foldl_cons, Matrix.mul_one]
  suffices h : ∀ (c : List (CliffordGate n)) (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      c.foldl (fun acc x => gateMatrix x * acc) U =
      c.foldl (fun acc x => gateMatrix x * acc) 1 * U by
    exact h c (gateMatrix g)
  intro c
  induction c with
  | nil => intro U; simp
  | cons x xs ih =>
    intro U
    simp only [List.foldl_cons, Matrix.mul_one]
    rw [ih (gateMatrix x * U), ih (gateMatrix x), Matrix.mul_assoc]

/-- **Clifford Conjugation Theorem**: conjugating a Pauli `P` by a Clifford circuit `c`
yields the Pauli `evalCircuit c P` computed by the symplectic tableau. -/
theorem circuitMatrix_conj {n : ℕ} (c : List (CliffordGate n)) (p : Pauli n) :
    circuitMatrix c * p.toMatrix * (circuitMatrix c)ᴴ = (evalCircuit c p).toMatrix := by
  induction c generalizing p with
  | nil =>
    simp [circuitMatrix, evalCircuit]
  | cons g gs ih =>
    rw [circuitMatrix_cons, evalCircuit_cons, Matrix.conjTranspose_mul]
    calc
      (circuitMatrix gs * gateMatrix g) * p.toMatrix * ((gateMatrix g)ᴴ * (circuitMatrix gs)ᴴ)
          = circuitMatrix gs * (gateMatrix g * p.toMatrix * (gateMatrix g)ᴴ) * (circuitMatrix gs)ᴴ := by
              simp only [Matrix.mul_assoc]
      _ = circuitMatrix gs * (evalGate g p).toMatrix * (circuitMatrix gs)ᴴ := by
              rw [gateMatrix_conj]
      _ = (evalCircuit gs (evalGate g p)).toMatrix := ih (evalGate g p)

lemma evalCircuit_neg {n : ℕ} (c : List (CliffordGate n)) (p : Pauli n) :
    evalCircuit c (negPauli p) = negPauli (evalCircuit c p) := by
  induction c generalizing p with
  | nil => rfl
  | cons g gs ih =>
    rw [evalCircuit_cons, evalCircuit_cons, evalGate_neg, ih]

lemma evalCircuit_symplectic {n : ℕ} (c : List (CliffordGate n)) (p q : Pauli n) :
    symplectic (evalCircuit c p) (evalCircuit c q) = symplectic p q := by
  induction c generalizing p q with
  | nil => rfl
  | cons g gs ih =>
    rw [evalCircuit_cons, evalCircuit_cons, ih, evalGate_symplectic]

end Clifford

section Stabilizer

/-- Ordered product of a subset `s : Finset (Fin n)` of generators `g : Fin n → Pauli n`. -/
def pauliSubProd {n : ℕ} (g : Fin n → Pauli n) (s : Finset (Fin n)) : Pauli n :=
  (List.ofFn fun i : Fin n => if i ∈ s then g i else 1).prod

/-- A stabilizer tableau `g : Fin n → Pauli n` consists of `n` Hermitian, pairwise
commuting, symplectically independent Pauli operators. -/
structure IsStabilizerBasis {n : ℕ} (g : Fin n → Pauli n) : Prop where
  herm : ∀ i, g i * g i = 1
  comm : ∀ i j, symplectic (g i) (g j) = 0
  indep : ∀ s : Finset (Fin n),
    (∑ i ∈ s, (g i).x = 0 ∧ ∑ i ∈ s, (g i).z = 0) → s = ∅

lemma pauliSubProd_empty {n : ℕ} (g : Fin n → Pauli n) :
    pauliSubProd g ∅ = 1 := by
  simp only [pauliSubProd, Finset.notMem_empty, ↓reduceIte]
  suffices h : ∀ k : ℕ, (List.ofFn (fun _ : Fin k => (1 : Pauli n))).prod = 1 from h n
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [List.ofFn_succ]

lemma map_pauliSubProd {n : ℕ} (e : Pauli n ≃* Pauli n) (g : Fin n → Pauli n)
    (s : Finset (Fin n)) :
    e (pauliSubProd g s) = pauliSubProd (fun i => e (g i)) s := by
  simp only [pauliSubProd, map_list_prod, List.map_ofFn, Function.comp_def]
  congr 2
  funext i
  split_ifs <;> simp

lemma pauliSubProd_x {n : ℕ} (g : Fin n → Pauli n) (s : Finset (Fin n)) :
    (pauliSubProd g s).x = ∑ i ∈ s, (g i).x := by
  simp only [pauliSubProd]
  suffices h : ∀ (k : ℕ) (f : Fin k → Pauli n) (p : Fin k → Prop) [DecidablePred p],
      (List.ofFn fun i : Fin k => if p i then f i else 1).prod.x =
      ∑ i : Fin k, if p i then (f i).x else 0 by
    rw [h n g (· ∈ s), ← Finset.sum_filter]
    congr 1; ext i; simp
  intro k
  induction k with
  | zero => intro f p _; simp []
  | succ k ih =>
    intro f p _
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    have hmul : ∀ a b : Pauli n, (a * b).x = a.x + b.x := fun a b => rfl
    rw [hmul, ih (fun i => f i.succ) (fun i => p i.succ)]
    split_ifs <;> simp []

lemma pauliSubProd_z {n : ℕ} (g : Fin n → Pauli n) (s : Finset (Fin n)) :
    (pauliSubProd g s).z = ∑ i ∈ s, (g i).z := by
  simp only [pauliSubProd]
  suffices h : ∀ (k : ℕ) (f : Fin k → Pauli n) (p : Fin k → Prop) [DecidablePred p],
      (List.ofFn fun i : Fin k => if p i then f i else 1).prod.z =
      ∑ i : Fin k, if p i then (f i).z else 0 by
    rw [h n g (· ∈ s), ← Finset.sum_filter]
    congr 1; ext i; simp
  intro k
  induction k with
  | zero => intro f p _; simp []
  | succ k ih =>
    intro f p _
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    have hmul : ∀ a b : Pauli n, (a * b).z = a.z + b.z := fun a b => rfl
    rw [hmul, ih (fun i => f i.succ) (fun i => p i.succ)]
    split_ifs <;> simp []

/-- `-I` is never in the stabilizer subgroup generated by an `IsStabilizerBasis`. -/
theorem neg_one_not_in_stabilizer {n : ℕ} {g : Fin n → Pauli n} (hg : IsStabilizerBasis g) :
    ∀ s : Finset (Fin n), pauliSubProd g s ≠ negPauli 1 := by
  intro s hs
  have hx : ∑ i ∈ s, (g i).x = 0 := by
    rw [← pauliSubProd_x, hs]; rfl
  have hz : ∑ i ∈ s, (g i).z = 0 := by
    rw [← pauliSubProd_z, hs]; rfl
  have hs0 := hg.indep s ⟨hx, hz⟩
  subst hs0
  rw [pauliSubProd_empty] at hs
  exact negPauli_ne_self 1 hs.symm

/-- **Gottesman-Knill Theorem (Part 1: Clifford Evolution)** (Q5588002):
applying any Clifford circuit `c` to an `IsStabilizerBasis g` produces a valid
`IsStabilizerBasis (fun i => evalCircuit c (g i))`, preserving the stabilizer subgroup
and `-I ∉ S`. -/
theorem gottesman_knill_clifford {n : ℕ} (c : List (CliffordGate n))
    {g : Fin n → Pauli n} (hg : IsStabilizerBasis g) :
    IsStabilizerBasis (fun i => evalCircuit c (g i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [← map_mul, hg.herm i, map_one]
  · intro i j
    rw [evalCircuit_symplectic, hg.comm i j]
  · intro s ⟨hx, hz⟩
    have hsp : pauliSubProd (fun i => evalCircuit c (g i)) s = evalCircuit c (pauliSubProd g s) :=
      (map_pauliSubProd (evalCircuit c) g s).symm
    have hx' : (evalCircuit c (pauliSubProd g s)).x = 0 := by
      rw [← hsp, pauliSubProd_x]; exact hx
    have hz' : (evalCircuit c (pauliSubProd g s)).z = 0 := by
      rw [← hsp, pauliSubProd_z]; exact hz
    have hxz0 : (pauliSubProd g s).x = 0 ∧ (pauliSubProd g s).z = 0 := by
      -- Since `evalCircuit c` is a bijection on `Pauli n` mapping `1` to `1` and `negPauli p` to `negPauli`,
      -- `(evalCircuit c p).x = 0 ∧ (evalCircuit c p).z = 0` implies `p` has `x = 0, z = 0`
      -- because `q.x = 0 ∧ q.z = 0` iff `q` commutes with all `Pauli n`!
      have hcomm_all : ∀ r : Pauli n, symplectic (pauliSubProd g s) r = 0 := by
        intro r
        rw [← evalCircuit_symplectic c (pauliSubProd g s) r]
        simp [symplectic, hx', hz']
      constructor
      · ext i
        let zi : Pauli n := { phase := 0, x := 0, z := fun j => if j = i then 1 else 0 }
        have h := hcomm_all zi
        simp only [symplectic, zi] at h
        rw [Finset.sum_eq_single i] at h
        · simpa using h
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · ext i
        let xi : Pauli n := { phase := 0, x := fun j => if j = i then 1 else 0, z := 0 }
        have h := hcomm_all xi
        simp only [symplectic, xi] at h
        rw [Finset.sum_eq_single i] at h
        · simpa using h
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hg.indep s ⟨pauliSubProd_x g s ▸ hxz0.1, pauliSubProd_z g s ▸ hxz0.2⟩

/-- Stabilizer density matrix `ρ = (1 / 2^n) ∑_{s ⊆ Fin n} (pauliSubProd g s).toMatrix`. -/
noncomputable def stabilizerProjector {n : ℕ} (g : Fin n → Pauli n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((1 / ((2 ^ n : ℕ) : ℂ))) • ∑ s : Finset (Fin n), (pauliSubProd g s).toMatrix

private lemma list_prod_comm {n : ℕ} (a : Pauli n) (l : List (Pauli n))
    (hl : ∀ b ∈ l, a * b = b * a) : a * l.prod = l.prod * a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons]
    have h1 := hl x (by simp)
    have h2 := ih (fun b hb => hl b (by simp [hb]))
    calc a * (x * xs.prod) = (a * x) * xs.prod := by rw [mul_assoc]
    _ = (x * a) * xs.prod := by rw [h1]
    _ = x * (a * xs.prod) := by rw [mul_assoc]
    _ = x * (xs.prod * a) := by rw [h2]
    _ = (x * xs.prod) * a := by rw [← mul_assoc]

lemma pauliSubProd_mul_left {n : ℕ} {g : Fin n → Pauli n} (hg : IsStabilizerBasis g)
    (s t : Finset (Fin n)) :
    pauliSubProd g s * pauliSubProd g t = pauliSubProd g (symmDiff s t) := by
  suffices h : ∀ (k : ℕ) (f : Fin k → Pauli n) (hf1 : ∀ i, f i * f i = 1)
      (hfc : ∀ i j, f i * f j = f j * f i) (p q : Fin k → Prop) [DecidablePred p] [DecidablePred q],
      (List.ofFn fun i : Fin k => if p i then f i else 1).prod *
      (List.ofFn fun i : Fin k => if q i then f i else 1).prod =
      (List.ofFn fun i : Fin k => if (p i ↔ ¬ q i) then f i else 1).prod by
    simp only [pauliSubProd]
    convert h n g hg.herm (fun i j => (mul_comm_iff _ _).mpr (hg.comm i j)) (· ∈ s) (· ∈ t) using 2
    congr 1
    funext i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [Finset.mem_symmDiff, hs, ht]
  intro k
  induction k with
  | zero => intro f _ _ p q _ _; simp
  | succ k ih =>
    intro f hf1 hfc p q _ _
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, List.prod_cons]
    have hih := ih (fun i => f i.succ) (fun i => hf1 i.succ) (fun i j => hfc i.succ j.succ)
      (fun i => p i.succ) (fun i => q i.succ)
    calc
      ((if p 0 then f 0 else 1) * (List.ofFn fun i : Fin k => if p i.succ then f i.succ else 1).prod) *
          ((if q 0 then f 0 else 1) * (List.ofFn fun i : Fin k => if q i.succ then f i.succ else 1).prod)
          = (if p 0 then f 0 else 1) *
              ((List.ofFn fun i : Fin k => if p i.succ then f i.succ else 1).prod * (if q 0 then f 0 else 1)) *
              (List.ofFn fun i : Fin k => if q i.succ then f i.succ else 1).prod := by
            simp only [mul_assoc]
      _ = (if p 0 then f 0 else 1) *
            ((if q 0 then f 0 else 1) * (List.ofFn fun i : Fin k => if p i.succ then f i.succ else 1).prod) *
            (List.ofFn fun i : Fin k => if q i.succ then f i.succ else 1).prod := by
          have hcomm_q : (if q 0 then f 0 else 1) *
              (List.ofFn fun i : Fin k => if p i.succ then f i.succ else 1).prod =
              (List.ofFn fun i : Fin k => if p i.succ then f i.succ else 1).prod *
              (if q 0 then f 0 else 1) := by
            apply list_prod_comm
            intro b hb
            rw [List.mem_ofFn] at hb
            rcases hb with ⟨i, rfl⟩
            split_ifs <;> simp [hfc]
          rw [hcomm_q]
      _ = ((if p 0 then f 0 else 1) * (if q 0 then f 0 else 1)) *
            ((List.ofFn fun i : Fin k => if p i.succ then f i.succ else 1).prod *
            (List.ofFn fun i : Fin k => if q i.succ then f i.succ else 1).prod) := by
          simp only [mul_assoc]
      _ = (if (p 0 ↔ ¬ q 0) then f 0 else 1) *
            (List.ofFn fun i : Fin k => if (p i.succ ↔ ¬ q i.succ) then f i.succ else 1).prod := by
          rw [hih]
          congr 1
          by_cases hp : p 0 <;> by_cases hq : q 0 <;> simp [hp, hq, hf1 0]

lemma trace_stabilizerProjector {n : ℕ} {g : Fin n → Pauli n} (hg : IsStabilizerBasis g) :
    Matrix.trace (stabilizerProjector g) = 1 := by
  simp only [stabilizerProjector, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  rw [Finset.sum_eq_single ∅]
  · rw [pauliSubProd_empty, Pauli.toMatrix_one, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have hpow : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by positivity
    field_simp [hpow]
  · intro s _ hs
    rw [Pauli.toMatrix_trace]
    split_ifs with h
    · exact absurd (hg.indep s ⟨pauliSubProd_x g s ▸ h.1, pauliSubProd_z g s ▸ h.2⟩) hs
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pauli_mul_stabilizerProjector {n : ℕ} {g : Fin n → Pauli n} (hg : IsStabilizerBasis g)
    {s : Finset (Fin n)} :
    (pauliSubProd g s).toMatrix * stabilizerProjector g = stabilizerProjector g := by
  simp only [stabilizerProjector, Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  simp_rw [← Pauli.toMatrix_mul, pauliSubProd_mul_left hg]
  exact Fintype.sum_bijective (symmDiff s)
    ⟨fun a b h => by simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff s) h,
     fun a => ⟨symmDiff s a, symmDiff_symmDiff_cancel_left s a⟩⟩ _ _ fun _ => rfl

/-- Measurement probability of outcome `+1` for Hermitian Pauli `P` on stabilizer state `g`. -/
noncomputable def measureProb {n : ℕ} (g : Fin n → Pauli n) (P : Pauli n) : ℂ :=
  Matrix.trace (((1 / 2 : ℂ) • (1 + P.toMatrix)) * stabilizerProjector g)

/-- **Gottesman-Knill Theorem (Part 2a: Deterministic Outcome `+1`)** (Q5588002):
if `P` is in the stabilizer subgroup, outcome `+1` occurs with probability `1`. -/
theorem gottesman_knill_measure_one {n : ℕ} {g : Fin n → Pauli n} (hg : IsStabilizerBasis g)
    {P : Pauli n} {s : Finset (Fin n)} (hP : P = pauliSubProd g s) :
    measureProb g P = 1 := by
  simp only [measureProb, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  rw [hP, pauli_mul_stabilizerProjector hg, trace_stabilizerProjector hg]
  norm_num

/-- **Gottesman-Knill Theorem (Part 2b: Deterministic Outcome `0`)** (Q5588002):
if `-P` is in the stabilizer subgroup, outcome `+1` occurs with probability `0`. -/
theorem gottesman_knill_measure_zero {n : ℕ} {g : Fin n → Pauli n} (hg : IsStabilizerBasis g)
    {P : Pauli n} {s : Finset (Fin n)} (hP : negPauli P = pauliSubProd g s) :
    measureProb g P = 0 := by
  simp only [measureProb, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  have hneg : P.toMatrix * stabilizerProjector g = - stabilizerProjector g := by
    have h1 : (negPauli P).toMatrix * stabilizerProjector g = stabilizerProjector g := by
      rw [hP]; exact pauli_mul_stabilizerProjector hg
    rw [Pauli.toMatrix_neg, Matrix.neg_mul] at h1
    exact neg_eq_iff_eq_neg.mp h1
  rw [hneg, Matrix.trace_neg, trace_stabilizerProjector hg]
  norm_num

/-- Post-measurement stabilizer generator update when `P` anticommutes with `g i₀`. -/
def measureUpdate {n : ℕ} (g : Fin n → Pauli n) (P : Pauli n) (i₀ : Fin n) :
    Fin n → Pauli n :=
  fun j => if j = i₀ then P else if symplectic P (g j) = 0 then g j else g j * g i₀

lemma measureUpdate_isStabilizerBasis {n : ℕ} {g : Fin n → Pauli n} (hg : IsStabilizerBasis g)
    {P : Pauli n} (hPh : P * P = 1) {i₀ : Fin n} (hi₀ : symplectic P (g i₀) ≠ 0) :
    IsStabilizerBasis (measureUpdate g P i₀) := by
  have hs1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := fun a ha => by
    fin_cases a
    · exact absurd rfl ha
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j
    dsimp [measureUpdate]
    split_ifs with hj hsym
    · exact hPh
    · exact hg.herm j
    · have hc : g j * g i₀ = g i₀ * g j := (mul_comm_iff _ _).mpr (hg.comm j i₀)
      calc (g j * g i₀) * (g j * g i₀)
          = g j * (g i₀ * g j) * g i₀ := by simp only [mul_assoc]
      _ = g j * (g j * g i₀) * g i₀ := by rw [← hc]
      _ = (g j * g j) * (g i₀ * g i₀) := by simp only [mul_assoc]
      _ = 1 := by rw [hg.herm j, hg.herm i₀, mul_one]
  · intro j₁ j₂
    dsimp [measureUpdate]
    by_cases hj₁ : j₁ = i₀ <;> by_cases hj₂ : j₂ = i₀ <;>
      by_cases hs₁ : symplectic P (g j₁) = 0 <;> by_cases hs₂ : symplectic P (g j₂) = 0 <;>
      simp [hj₁, hj₂, hs₁, hs₂, symplectic_self]
    all_goals
      try simp only [symplectic_mul_left, symplectic_mul_right, hg.comm, add_zero]
      try rw [symplectic_symm (g j₁) P]
      try rw [symplectic_symm (g i₀) P]
      try rw [hs1 _ hi₀]
      try rw [hs1 _ hs₁]
      try rw [hs1 _ hs₂]
      first | done | exact hs₁ | decide
  · intro s ⟨hx, hz⟩
    have hi₀_not_mem : i₀ ∉ s := by
      intro hmem
      have hsym_sum : ∑ j ∈ s, symplectic (measureUpdate g P i₀ j) (g i₀) = 0 := by
        have hsum_eq : ∑ j ∈ s, symplectic (measureUpdate g P i₀ j) (g i₀) =
            ∑ i : Fin n, ((∑ j ∈ s, (measureUpdate g P i₀ j).x) i * (g i₀).z i +
              (∑ j ∈ s, (measureUpdate g P i₀ j).z) i * (g i₀).x i) := by
          simp only [symplectic, Finset.sum_add_distrib]
          rw [Finset.sum_comm]
          conv_lhs => rhs; rw [Finset.sum_comm]
          simp only [Finset.sum_apply, Finset.sum_mul]
        rw [hsum_eq, hx, hz]
        simp
      have hterm : ∀ j ∈ s, symplectic (measureUpdate g P i₀ j) (g i₀) =
          if j = i₀ then 1 else 0 := by
        intro j _
        dsimp [measureUpdate]
        split_ifs with hj hsym
        · exact hs1 _ hi₀
        · exact hg.comm j i₀
        · rw [symplectic_mul_left, hg.comm j i₀, hg.comm i₀ i₀]; decide
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hsym_sum
      simp only [hmem, ↓reduceIte] at hsym_sum
      exact one_ne_zero hsym_sum
    let t : Finset (Fin n) := s.filter (fun j => symplectic P (g j) ≠ 0)
    let s' : Finset (Fin n) := if t.card % 2 = 1 then insert i₀ s else s
    have hsum_x : ∑ j ∈ s', (g j).x = 0 := by
      have h1 : ∑ j ∈ s, (measureUpdate g P i₀ j).x =
          ∑ j ∈ s, (g j).x + ∑ _j ∈ t, (g i₀).x := by
        have hstep : ∀ j ∈ s, (measureUpdate g P i₀ j).x =
            (g j).x + if symplectic P (g j) ≠ 0 then (g i₀).x else 0 := by
          intro j hj
          have hne : j ≠ i₀ := fun h => hi₀_not_mem (h ▸ hj)
          dsimp [measureUpdate]
          rw [ite_eq_right (fun h => absurd h hne)]
          by_cases hsym : symplectic P (g j) = 0 <;> simp [hsym]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter]
      rw [h1, Finset.sum_const, nsmul_eq_mul] at hx
      have hmod : (t.card : ZMod 2) = if t.card % 2 = 1 then 1 else 0 := by
        rw [← (ZMod.val_injective 2).eq_iff]
        rcases Nat.mod_two_eq_zero_or_one t.card with h | h <;>
          simp [h, ZMod.val_natCast, show (1 : ZMod 2).val = 1 from by decide]
      have hx' : ∀ i : Fin n, (∑ j ∈ s, (g j).x) i + (t.card : ZMod 2) * (g i₀).x i = 0 := by
        intro i
        have hi := congr_fun hx i
        simpa [Finset.sum_apply, nsmul_eq_mul] using hi
      dsimp [s']
      split_ifs with hc
      · rw [Finset.sum_insert hi₀_not_mem]
        ext i
        have hi := hx' i
        rw [hmod] at hi
        simp only [hc, ↓reduceIte, one_mul] at hi
        simpa [add_comm] using hi
      · ext i
        have hi := hx' i
        rw [hmod, ite_eq_right (fun h => absurd h hc), zero_mul, add_zero] at hi
        exact hi
    have hsum_z : ∑ j ∈ s', (g j).z = 0 := by
      have h1 : ∑ j ∈ s, (measureUpdate g P i₀ j).z =
          ∑ j ∈ s, (g j).z + ∑ _j ∈ t, (g i₀).z := by
        have hstep : ∀ j ∈ s, (measureUpdate g P i₀ j).z =
            (g j).z + if symplectic P (g j) ≠ 0 then (g i₀).z else 0 := by
          intro j hj
          have hne : j ≠ i₀ := fun h => hi₀_not_mem (h ▸ hj)
          dsimp [measureUpdate]
          rw [ite_eq_right (fun h => absurd h hne)]
          by_cases hsym : symplectic P (g j) = 0 <;> simp [hsym]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter]
      rw [h1, Finset.sum_const] at hz
      have hmod : (t.card : ZMod 2) = if t.card % 2 = 1 then 1 else 0 := by
        rw [← (ZMod.val_injective 2).eq_iff]
        rcases Nat.mod_two_eq_zero_or_one t.card with h | h <;>
          simp [h, ZMod.val_natCast, show (1 : ZMod 2).val = 1 from by decide]
      have hz' : ∀ i : Fin n, (∑ j ∈ s, (g j).z) i + (t.card : ZMod 2) * (g i₀).z i = 0 := by
        intro i
        have hi := congr_fun hz i
        simpa [Finset.sum_apply, nsmul_eq_mul] using hi
      dsimp [s']
      split_ifs with hc
      · rw [Finset.sum_insert hi₀_not_mem]
        ext i
        have hi := hz' i
        rw [hmod] at hi
        simp only [hc, ↓reduceIte, one_mul] at hi
        simpa [add_comm] using hi
      · ext i
        have hi := hz' i
        rw [hmod, ite_eq_right (fun h => absurd h hc), zero_mul, add_zero] at hi
        exact hi
    have hs'_empty := hg.indep s' ⟨hsum_x, hsum_z⟩
    dsimp [s'] at hs'_empty
    split_ifs at hs'_empty
    · exact absurd hs'_empty (Finset.insert_nonempty _ _).ne_empty
    · exact hs'_empty

/-- **Gottesman-Knill Theorem (Part 2c: Random Outcome `1/2` & Generator Update)** (Q5588002):
if `P` anticommutes with some stabilizer generator `g i₀`, then measuring `P` yields `+1`
with probability `1/2`, and `measureUpdate g P i₀` is a valid post-measurement
`IsStabilizerBasis`. -/
theorem gottesman_knill_measure_half {n : ℕ} {g : Fin n → Pauli n} (hg : IsStabilizerBasis g)
    {P : Pauli n} (hPh : P * P = 1) {i₀ : Fin n} (hi₀ : symplectic P (g i₀) ≠ 0) :
    measureProb g P = 1 / 2 ∧ IsStabilizerBasis (measureUpdate g P i₀) := by
  refine ⟨?_, measureUpdate_isStabilizerBasis hg hPh hi₀⟩
  simp only [measureProb, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  have hgi₀ : (g i₀).toMatrix * stabilizerProjector g = stabilizerProjector g := by
    have h1 : g i₀ = pauliSubProd g {i₀} := by
      simp only [pauliSubProd]
      suffices h : ∀ (k : ℕ) (f : Fin k → Pauli n) (j : Fin k),
          (List.ofFn fun i : Fin k => if i = j then f i else 1).prod = f j by
        conv_lhs => rw [← h n g i₀]
        congr 2
        funext i
        by_cases hi : i = i₀ <;> simp [hi]
      intro k
      induction k with
      | zero => intro f j; exact j.elim0
      | succ k ih =>
        intro f j
        rw [List.ofFn_succ, List.prod_cons]
        cases j using Fin.cases with
        | zero =>
          simp only [↓reduceIte]
          have h1s : (List.ofFn fun i : Fin k => if i.succ = (0 : Fin (k + 1)) then f i.succ else 1).prod = 1 := by
            suffices h0 : ∀ l : List (Pauli n), (∀ x ∈ l, x = 1) → l.prod = 1 by
              apply h0; intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; simp [Fin.succ_ne_zero]
            intro l hl; induction l with | nil => rfl | cons y ys ihl =>
              simp [hl y (by simp), ihl (fun z hz => hl z (by simp [hz]))]
          rw [h1s, mul_one]
        | succ j' =>
          rw [ite_eq_right (fun h => absurd h (Fin.succ_ne_zero j').symm), one_mul]
          simp only [Fin.succ_inj]
          exact ih (fun i => f i.succ) j'
    rw [h1]
    exact pauli_mul_stabilizerProjector hg
  have hanti : P * g i₀ = negPauli (g i₀ * P) := mul_anticomm hi₀
  have htr0 : Matrix.trace (P.toMatrix * stabilizerProjector g) = 0 := by
    have h1 : P.toMatrix * stabilizerProjector g =
        P.toMatrix * ((g i₀).toMatrix * stabilizerProjector g) := by rw [hgi₀]
    have h2 : P.toMatrix * (g i₀).toMatrix = - ((g i₀).toMatrix * P.toMatrix) := by
      rw [← Pauli.toMatrix_mul, hanti, Pauli.toMatrix_neg, Pauli.toMatrix_mul]
    have htr_neg : Matrix.trace (P.toMatrix * stabilizerProjector g) =
        - Matrix.trace (P.toMatrix * stabilizerProjector g) := by
      calc Matrix.trace (P.toMatrix * stabilizerProjector g)
          = Matrix.trace ((P.toMatrix * (g i₀).toMatrix) * stabilizerProjector g) := by
              rw [h1, Matrix.mul_assoc]
      _ = - Matrix.trace ((g i₀).toMatrix * (P.toMatrix * stabilizerProjector g)) := by
              rw [h2, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      _ = - Matrix.trace ((P.toMatrix * stabilizerProjector g) * (g i₀).toMatrix) := by
              rw [Matrix.trace_mul_comm]
      _ = - Matrix.trace (P.toMatrix * stabilizerProjector g) := by
              -- `stabilizerProjector g * (g i₀).toMatrix = (g i₀).toMatrix * stabilizerProjector g`
              -- since `g i₀` commutes with every `pauliSubProd g s`!
              have hcomm_proj : stabilizerProjector g * (g i₀).toMatrix =
                  (g i₀).toMatrix * stabilizerProjector g := by
                simp only [stabilizerProjector, Matrix.smul_mul, Matrix.mul_smul,
                  Matrix.sum_mul, Matrix.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [← Pauli.toMatrix_mul, ← Pauli.toMatrix_mul]
                congr 1
                simp only [pauliSubProd]
                refine (list_prod_comm (g i₀) _ ?_).symm
                intro b hb
                rw [List.mem_ofFn] at hb
                rcases hb with ⟨j, rfl⟩
                split_ifs
                · exact (mul_comm_iff _ _).mpr (hg.comm i₀ j)
                · simp
              rw [Matrix.mul_assoc, hcomm_proj, hgi₀]
    have h2tr : (2 : ℂ) * Matrix.trace (P.toMatrix * stabilizerProjector g) = 0 := by
      calc (2 : ℂ) * Matrix.trace (P.toMatrix * stabilizerProjector g)
          = Matrix.trace (P.toMatrix * stabilizerProjector g) +
            Matrix.trace (P.toMatrix * stabilizerProjector g) := by ring
      _ = 0 := by nth_rw 1 [htr_neg]; rw [neg_add_cancel]
    exact (mul_eq_zero.mp h2tr).resolve_left two_ne_zero
  rw [htr0, trace_stabilizerProjector hg]
  norm_num

end Stabilizer

end GottesmanKnill
