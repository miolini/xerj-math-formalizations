/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hasse's Theorem on Elliptic Curves

This file formalizes Hasse's theorem (the Riemann Hypothesis for elliptic curves over finite
fields) from the positive-definite quadratic degree function on the endomorphism ring `End(E)`:

* `HasseElliptic.PositiveDefiniteDegForm`: a positive-definite quadratic degree function
  `deg : E → ℕ` on a ring `E` satisfying the parallelogram law
  `deg (φ + ψ) + deg (φ - ψ) = 2 * deg φ + 2 * deg ψ`, multiplicativity
  `deg (φ * ψ) = deg φ * deg ψ`, and positive-definiteness `deg φ = 0 ↔ φ = 0`.
* `HasseElliptic.PositiveDefiniteDegForm.cauchy_schwarz`: the integer Cauchy-Schwarz inequality
  `((deg (φ + ψ) : ℤ) - deg φ - deg ψ) ^ 2 ≤ 4 * (deg φ : ℤ) * deg ψ`.
* `HasseElliptic.hasse_bound_sq`: Hasse's inequality `((#E(𝔽_q) : ℤ) - (q + 1)) ^ 2 ≤ 4 * q`.
* `HasseElliptic.hasse_bound`: Hasse's bound `|(#E(𝔽_q) : ℝ) - (q + 1)| ≤ 2 * Real.sqrt q`.
* `HasseElliptic.weilPoly_eq_prod_linear`, `HasseElliptic.weilPoly_root_norm_eq_sqrt`,
  `HasseElliptic.weilPoly_card_eq`, `HasseElliptic.hasse_weil_iterated_bound`:
  the Weil polynomial `X^2 - a_q X + q` factors over `ℂ` into `(X - α)(X - β)` with
  `‖α‖ = ‖β‖ = √q`, `#E(𝔽_q) = q + 1 - (α + β)`, and `|α^n + β^n| ≤ 2 * (√q)^n`.
-/

@[expose] public section

namespace HasseElliptic

/-- A positive-definite quadratic degree function `deg : E → ℕ` on an endomorphism ring `E`. -/
structure PositiveDefiniteDegForm (E : Type*) [Ring E] where
  /-- Degree of an endomorphism. -/
  deg : E → ℕ
  /-- Positive-definiteness: `deg φ = 0` iff `φ = 0`. -/
  deg_eq_zero_iff : ∀ φ : E, deg φ = 0 ↔ φ = 0
  /-- Parallelogram law: `deg(φ + ψ) + deg(φ - ψ) = 2 deg φ + 2 deg ψ`. -/
  deg_parallelogram : ∀ φ ψ : E, deg (φ + ψ) + deg (φ - ψ) = 2 * deg φ + 2 * deg ψ
  /-- Multiplicativity: `deg(φ * ψ) = deg φ * deg ψ`. -/
  deg_mul : ∀ φ ψ : E, deg (φ * ψ) = deg φ * deg ψ

namespace PositiveDefiniteDegForm

variable {E : Type*} [Ring E] (D : PositiveDefiniteDegForm E)

@[simp]
lemma deg_zero : D.deg 0 = 0 :=
  (D.deg_eq_zero_iff 0).mpr rfl

@[simp]
lemma deg_neg (φ : E) : D.deg (-φ) = D.deg φ := by
  have h := D.deg_parallelogram 0 φ
  simp only [zero_add, zero_sub, deg_zero, mul_zero] at h
  omega

lemma deg_one_of_nontrivial [Nontrivial E] : D.deg 1 = 1 := by
  have hmul := D.deg_mul 1 1
  rw [mul_one] at hmul
  have hpos : 0 < D.deg 1 := Nat.pos_of_ne_zero fun h0 =>
    one_ne_zero ((D.deg_eq_zero_iff 1).mp h0)
  nlinarith

private lemma deg_step (u v : E) (k : ℤ) :
    (D.deg (u + (k + 1) • v) : ℤ) + (D.deg (u + (k - 1) • v) : ℤ) =
      2 * (D.deg (u + k • v) : ℤ) + 2 * (D.deg v : ℤ) := by
  have hpar : (D.deg (u + k • v + v) : ℤ) + (D.deg (u + k • v - v) : ℤ) =
      2 * (D.deg (u + k • v) : ℤ) + 2 * (D.deg v : ℤ) := by
    exact_mod_cast D.deg_parallelogram (u + k • v) v
  have h1 : u + k • v + v = u + (k + 1) • v := by
    rw [add_assoc, add_zsmul, one_zsmul]
  have h2 : u + k • v - v = u + (k - 1) • v := by
    rw [sub_eq_add_neg, add_assoc, ← neg_one_zsmul, ← add_zsmul, ← sub_eq_add_neg]
  rw [h1, h2] at hpar
  exact hpar

/-- Quadratic scaling of the degree along `ℤ`-multiples: `deg (m • φ) = m^2 * deg φ`. -/
lemma deg_zsmul (φ : E) (m : ℤ) :
    (D.deg (m • φ) : ℤ) = m ^ 2 * (D.deg φ : ℤ) := by
  have hnonneg : ∀ k : ℕ, (D.deg ((k : ℤ) • φ) : ℤ) = (k : ℤ) ^ 2 * (D.deg φ : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k'
      · simp
      · rcases k' with _ | k''
        · simp
        · have hs := D.deg_step 0 φ (k'' + 1 : ℕ)
          simp only [zero_add] at hs
          have hk2 : ((k'' + 1 : ℕ) : ℤ) + 1 = ((k'' + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
          have hk0 : ((k'' + 1 : ℕ) : ℤ) - 1 = (k'' : ℤ) := by push_cast; ring
          rw [hk2, hk0, ih (k'' + 1) (by omega), ih k'' (by omega)] at hs
          push_cast at hs ⊢
          linarith
  rcases Int.natAbs_eq m with hm | hm
  · rw [hm]
    exact hnonneg m.natAbs
  · rw [hm, neg_zsmul, deg_neg]
    have hneg : (-((m.natAbs : ℕ) : ℤ)) ^ 2 = ((m.natAbs : ℕ) : ℤ) ^ 2 := neg_sq _
    rw [hneg]
    exact hnonneg m.natAbs

/-- Quadratic variation of `deg (u + k • v)` in `k : ℤ`. -/
lemma deg_add_zsmul (u v : E) (k : ℤ) :
    (D.deg (u + k • v) : ℤ) =
      (D.deg u : ℤ) + k * ((D.deg (u + v) : ℤ) - D.deg u - D.deg v) +
        k ^ 2 * (D.deg v : ℤ) := by
  have hnonneg : ∀ j : ℕ,
      (D.deg (u + (j : ℤ) • v) : ℤ) =
        (D.deg u : ℤ) + (j : ℤ) * ((D.deg (u + v) : ℤ) - D.deg u - D.deg v) +
          (j : ℤ) ^ 2 * (D.deg v : ℤ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j'
      · simp
      · rcases j' with _ | j''
        · simp; ring
        · have hs := D.deg_step u v (j'' + 1 : ℕ)
          have hj2 : ((j'' + 1 : ℕ) : ℤ) + 1 = ((j'' + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
          have hj0 : ((j'' + 1 : ℕ) : ℤ) - 1 = (j'' : ℤ) := by push_cast; ring
          rw [hj2, hj0, ih (j'' + 1) (by omega), ih j'' (by omega)] at hs
          push_cast at hs ⊢
          linarith
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk]
    exact hnonneg k.natAbs
  · have hpar : (D.deg (u + (k.natAbs : ℤ) • v) : ℤ) + (D.deg (u - (k.natAbs : ℤ) • v) : ℤ) =
        2 * (D.deg u : ℤ) + 2 * (D.deg ((k.natAbs : ℤ) • v) : ℤ) := by
      exact_mod_cast D.deg_parallelogram u ((k.natAbs : ℤ) • v)
    have hpos := hnonneg k.natAbs
    have hz := D.deg_zsmul v k.natAbs
    have hsub : u - (k.natAbs : ℤ) • v = u + k • v := by
      conv_rhs => rw [hk]
      rw [neg_zsmul, sub_eq_add_neg]
    rw [hsub, hpos, hz] at hpar
    conv_rhs => rw [hk]
    have hneg : (-((k.natAbs : ℕ) : ℤ)) ^ 2 = ((k.natAbs : ℕ) : ℤ) ^ 2 := neg_sq _
    rw [hneg]
    linarith

/-- Quadratic expansion of `deg (m • φ + n • ψ)` for all `m, n : ℤ`:
`deg (m • φ + n • ψ) = m^2 * deg φ + m * n * (deg (φ + ψ) - deg φ - deg ψ) + n^2 * deg ψ`. -/
lemma deg_zsmul_add_zsmul (φ ψ : E) (m n : ℤ) :
    (D.deg (m • φ + n • ψ) : ℤ) =
      m ^ 2 * (D.deg φ : ℤ) +
        m * n * ((D.deg (φ + ψ) : ℤ) - D.deg φ - D.deg ψ) +
        n ^ 2 * (D.deg ψ : ℤ) := by
  rw [D.deg_add_zsmul (m • φ) ψ n, D.deg_zsmul φ m]
  have hcross : (D.deg (m • φ + ψ) : ℤ) =
      (D.deg ψ : ℤ) + m * ((D.deg (φ + ψ) : ℤ) - D.deg ψ - D.deg φ) + m ^ 2 * (D.deg φ : ℤ) := by
    rw [add_comm (m • φ) ψ, D.deg_add_zsmul ψ φ m, add_comm ψ φ]
  rw [hcross]
  ring

/-- **Cauchy-Schwarz inequality** for a positive-definite quadratic degree form:
`((deg (φ + ψ) : ℤ) - deg φ - deg ψ)^2 ≤ 4 * deg φ * deg ψ`. -/
theorem cauchy_schwarz (φ ψ : E) :
    ((D.deg (φ + ψ) : ℤ) - D.deg φ - D.deg ψ) ^ 2 ≤ 4 * (D.deg φ : ℤ) * D.deg ψ := by
  let a : ℤ := D.deg φ
  let b : ℤ := D.deg ψ
  let t : ℤ := (D.deg (φ + ψ) : ℤ) - a - b
  by_cases ha : a = 0
  · have hφ0 : φ = 0 := (D.deg_eq_zero_iff φ).mp (Int.ofNat.inj ha)
    subst hφ0
    simp
  · have ha_pos : 0 < a := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm ha)
    have hquad : 0 ≤ (D.deg ((-t) • φ + (2 * a) • ψ) : ℤ) := Nat.cast_nonneg _
    rw [D.deg_zsmul_add_zsmul φ ψ (-t) (2 * a)] at hquad
    change 0 ≤ (-t) ^ 2 * a + (-t) * (2 * a) * t + (2 * a) ^ 2 * b at hquad
    have hfac : (-t) ^ 2 * a + (-t) * (2 * a) * t + (2 * a) ^ 2 * b =
        a * (4 * a * b - t ^ 2) := by ring
    rw [hfac] at hquad
    have hdiff : 0 ≤ 4 * a * b - t ^ 2 := nonneg_of_mul_nonneg_right hquad ha_pos
    linarith

end PositiveDefiniteDegForm

/-- **Hasse's bound (integer squared form)**:
given a positive-definite quadratic degree form `D` on `End(E)` and a Frobenius endomorphism
`π : E` with `deg 1 = 1`, `deg π = q`, and `deg (1 - π) = cardE`, we have
`((cardE : ℤ) - (q + 1)) ^ 2 ≤ 4 * q`. -/
theorem hasse_bound_sq {E : Type*} [Ring E] (D : PositiveDefiniteDegForm E)
    (π : E) (q cardE : ℕ) (h1 : D.deg 1 = 1) (hπ : D.deg π = q)
    (hcard : D.deg (1 - π) = cardE) :
    ((cardE : ℤ) - ((q : ℤ) + 1)) ^ 2 ≤ 4 * (q : ℤ) := by
  have hcs := D.cauchy_schwarz 1 (-π)
  rw [← sub_eq_add_neg, D.deg_neg, h1, hπ, hcard] at hcs
  have heq : (cardE : ℤ) - (1 : ℕ) - (q : ℕ) = (cardE : ℤ) - ((q : ℤ) + 1) := by
    push_cast; ring
  have hrhs : 4 * ((1 : ℕ) : ℤ) * (q : ℤ) = 4 * (q : ℤ) := by push_cast; ring
  rw [heq, hrhs] at hcs
  exact hcs

/-- **Hasse's theorem on elliptic curves**:
`|(cardE : ℝ) - (q + 1)| ≤ 2 * Real.sqrt q`. -/
theorem hasse_bound {E : Type*} [Ring E] (D : PositiveDefiniteDegForm E)
    (π : E) (q cardE : ℕ) (h1 : D.deg 1 = 1) (hπ : D.deg π = q)
    (hcard : D.deg (1 - π) = cardE) :
    |(cardE : ℝ) - ((q : ℝ) + 1)| ≤ 2 * Real.sqrt q := by
  have hsq_z : ((cardE : ℤ) - ((q : ℤ) + 1)) ^ 2 ≤ 4 * (q : ℤ) :=
    hasse_bound_sq D π q cardE h1 hπ hcard
  have hsq_r : ((cardE : ℝ) - ((q : ℝ) + 1)) ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by
    have hq_nonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hcast : ((cardE : ℝ) - ((q : ℝ) + 1)) ^ 2 ≤ 4 * (q : ℝ) := by
      exact_mod_cast hsq_z
    calc
      ((cardE : ℝ) - ((q : ℝ) + 1)) ^ 2 ≤ 4 * (q : ℝ) := hcast
      _ = (2 * Real.sqrt q) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hq_nonneg]; ring
  have hrhs_nonneg : 0 ≤ 2 * Real.sqrt q := by positivity
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_r hrhs_nonneg)

section WeilPolynomial

open Polynomial

/-- Trace of Frobenius `a_q = q + 1 - #E(𝔽_q)`. -/
def frobeniusTrace (q cardE : ℕ) : ℤ :=
  (q : ℤ) + 1 - cardE

/-- The Weil polynomial (characteristic polynomial of Frobenius) `X^2 - a_q X + q` over `ℂ`. -/
noncomputable def weilPoly (q cardE : ℕ) : Polynomial ℂ :=
  X ^ 2 - C (frobeniusTrace q cardE : ℂ) * X + C (q : ℂ)

/-- First Frobenius eigenvalue `α = (a_q + i √(4q - a_q^2)) / 2`. -/
noncomputable def frobeniusRoot₁ (q cardE : ℕ) : ℂ :=
  (frobeniusTrace q cardE : ℂ) / 2 +
    Complex.I * ((Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2 : ℝ) : ℂ)

/-- Second Frobenius eigenvalue `β = (a_q - i √(4q - a_q^2)) / 2`. -/
noncomputable def frobeniusRoot₂ (q cardE : ℕ) : ℂ :=
  (frobeniusTrace q cardE : ℂ) / 2 -
    Complex.I * ((Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2 : ℝ) : ℂ)

lemma frobeniusTrace_sq_le {q cardE : ℕ}
    (hsq : ((cardE : ℤ) - ((q : ℤ) + 1)) ^ 2 ≤ 4 * (q : ℤ)) :
    (frobeniusTrace q cardE : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by
  have h1 : (frobeniusTrace q cardE) ^ 2 ≤ 4 * (q : ℤ) := by
    unfold frobeniusTrace
    linarith [show ((q : ℤ) + 1 - cardE) ^ 2 = ((cardE : ℤ) - ((q : ℤ) + 1)) ^ 2 by ring]
  exact_mod_cast h1

lemma frobeniusRoot_add (q cardE : ℕ) :
    frobeniusRoot₁ q cardE + frobeniusRoot₂ q cardE = (frobeniusTrace q cardE : ℂ) := by
  unfold frobeniusRoot₁ frobeniusRoot₂
  ring

lemma frobeniusRoot_mul (q cardE : ℕ)
    (hsq : ((cardE : ℤ) - ((q : ℤ) + 1)) ^ 2 ≤ 4 * (q : ℤ)) :
    frobeniusRoot₁ q cardE * frobeniusRoot₂ q cardE = (q : ℂ) := by
  have hdisc : 0 ≤ 4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2 :=
    sub_nonneg.mpr (frobeniusTrace_sq_le hsq)
  unfold frobeniusRoot₁ frobeniusRoot₂
  calc
    ((frobeniusTrace q cardE : ℂ) / 2 +
        Complex.I * ((Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2 : ℝ) : ℂ)) *
      ((frobeniusTrace q cardE : ℂ) / 2 -
        Complex.I * ((Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2 : ℝ) : ℂ))
      = ((frobeniusTrace q cardE : ℝ) / 2 : ℂ) ^ 2 -
          Complex.I ^ 2 * ((Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2 : ℝ) : ℂ) ^ 2 := by
        push_cast; ring
    _ = ((((frobeniusTrace q cardE : ℝ) / 2) ^ 2 +
          (Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.I_sq]
        push_cast
        ring
    _ = (q : ℂ) := by
        have hsqrt : (Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2)) ^ 2 =
            4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2 := Real.sq_sqrt hdisc
        have hr : ((frobeniusTrace q cardE : ℝ) / 2) ^ 2 +
            (Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2) ^ 2 = (q : ℝ) := by
          rw [div_pow, div_pow, hsqrt]
          ring
        rw [hr]
        simp

/-- **Weil polynomial factorization**:
`X^2 - a_q X + q = (X - α)(X - β)` in `ℂ[X]`. -/
theorem weilPoly_eq_prod_linear (q cardE : ℕ)
    (hsq : ((cardE : ℤ) - ((q : ℤ) + 1)) ^ 2 ≤ 4 * (q : ℤ)) :
    weilPoly q cardE = (X - C (frobeniusRoot₁ q cardE)) * (X - C (frobeniusRoot₂ q cardE)) := by
  unfold weilPoly
  have hadd := frobeniusRoot_add q cardE
  have hmul := frobeniusRoot_mul q cardE hsq
  calc
    X ^ 2 - C (frobeniusTrace q cardE : ℂ) * X + C (q : ℂ)
      = X ^ 2 - C (frobeniusRoot₁ q cardE + frobeniusRoot₂ q cardE) * X +
          C (frobeniusRoot₁ q cardE * frobeniusRoot₂ q cardE) := by
        rw [hadd, hmul]
    _ = (X - C (frobeniusRoot₁ q cardE)) * (X - C (frobeniusRoot₂ q cardE)) := by
        simp only [map_add, map_mul]
        ring

/-- **Riemann Hypothesis for elliptic curves**:
both Frobenius eigenvalues satisfy `‖α‖ = ‖β‖ = √q`. -/
theorem weilPoly_root_norm_eq_sqrt (q cardE : ℕ)
    (hsq : ((cardE : ℤ) - ((q : ℤ) + 1)) ^ 2 ≤ 4 * (q : ℤ)) :
    ‖frobeniusRoot₁ q cardE‖ = Real.sqrt q ∧ ‖frobeniusRoot₂ q cardE‖ = Real.sqrt q := by
  have hdisc : 0 ≤ 4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2 :=
    sub_nonneg.mpr (frobeniusTrace_sq_le hsq)
  have hsqrt : (Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2)) ^ 2 =
      4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2 := Real.sq_sqrt hdisc
  have hnormSq : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖(frobeniusTrace q cardE : ℂ) / 2 +
        Complex.I * ((s * Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2 : ℝ) : ℂ)‖ =
      Real.sqrt q := by
    intro s hs
    let x : ℝ := (frobeniusTrace q cardE : ℝ) / 2
    let y : ℝ := s * Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2
    have hxy : (frobeniusTrace q cardE : ℂ) / 2 +
        Complex.I * ((s * Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2 : ℝ) : ℂ) =
        ⟨x, y⟩ := by
      apply Complex.ext <;> simp [x, y]
    rw [hxy, Complex.norm_def, Complex.normSq_mk]
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsum : x * x + y * y = (q : ℝ) := by
      dsimp [x, y]
      have : (s * Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2) *
          (s * Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2) / 2) =
          s ^ 2 * (Real.sqrt (4 * (q : ℝ) - (frobeniusTrace q cardE : ℝ) ^ 2)) ^ 2 / 4 := by ring
      rw [this, hs2, one_mul, hsqrt]
      ring
    rw [hsum]
  constructor
  · simpa [frobeniusRoot₁] using hnormSq 1 (Or.inl rfl)
  · simpa [frobeniusRoot₂, sub_eq_add_neg, neg_div, mul_neg] using hnormSq (-1) (Or.inr rfl)

/-- **Point-count formula**:
`#E(𝔽_q) = q + 1 - (α + β)` in `ℂ`. -/
theorem weilPoly_card_eq (q cardE : ℕ) :
    (cardE : ℂ) = (q : ℂ) + 1 - (frobeniusRoot₁ q cardE + frobeniusRoot₂ q cardE) := by
  rw [frobeniusRoot_add]
  unfold frobeniusTrace
  push_cast
  ring

/-- **Iterated Frobenius bound over `𝔽_{q^n}`**:
`‖α^n + β^n‖ ≤ 2 * (√q)^n` for every `n : ℕ`. -/
theorem hasse_weil_iterated_bound (q cardE n : ℕ)
    (hsq : ((cardE : ℤ) - ((q : ℤ) + 1)) ^ 2 ≤ 4 * (q : ℤ)) :
    ‖frobeniusRoot₁ q cardE ^ n + frobeniusRoot₂ q cardE ^ n‖ ≤ 2 * (Real.sqrt q) ^ n := by
  obtain ⟨h1, h2⟩ := weilPoly_root_norm_eq_sqrt q cardE hsq
  calc
    ‖frobeniusRoot₁ q cardE ^ n + frobeniusRoot₂ q cardE ^ n‖
      ≤ ‖frobeniusRoot₁ q cardE ^ n‖ + ‖frobeniusRoot₂ q cardE ^ n‖ := norm_add_le _ _
    _ = ‖frobeniusRoot₁ q cardE‖ ^ n + ‖frobeniusRoot₂ q cardE‖ ^ n := by
      rw [norm_pow, norm_pow]
    _ = (Real.sqrt q) ^ n + (Real.sqrt q) ^ n := by rw [h1, h2]
    _ = 2 * (Real.sqrt q) ^ n := by ring

end WeilPolynomial

end HasseElliptic
