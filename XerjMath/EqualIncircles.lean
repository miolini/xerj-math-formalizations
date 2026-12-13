/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Equal Incircles Theorem

This file formalizes the Equal Incircles Theorem (Japanese temple / Sangaku theorem).
Given an apex `(0, h)` with `h > 0` above a horizontal base line and points
`x_0 < x_1 < ... < x_n` on the base line, if all `n` elementary triangles
`Δ((0, h), (x_i, 0), (x_{i+1}, 0))` have the same inradius `r₀`, then for every
`1 ≤ k ≤ n`, all composite triangles `Δ((0, h), (x_i, 0), (x_{i+k}, 0))` formed by
`k` consecutive subtriangles have the same inradius.

## Main Definitions

* `EqualIncircles.inradius`: the inradius `Area / s` of the triangle with vertices
  `(0, h)`, `(a, 0)`, and `(b, 0)`.

## Main Results

* `EqualIncircles.one_sub_two_mul_inradius_div`:
  `1 - 2 * inradius h a b / h = q h b / q h a` where `q h t = (√(t^2 + h^2) - t) / h`.
* `EqualIncircles.inradius_multiplicative`:
  `1 - 2 * inradius h a c / h = (1 - 2 * inradius h a b / h) * (1 - 2 * inradius h b c / h)`.
* `EqualIncircles.equal_incircles_formula`:
  if `inradius h (x i) (x (i + 1)) = r₀` for all `i < n`, then
  `inradius h (x i) (x (i + k)) = (h / 2) * (1 - (1 - 2 * r₀ / h) ^ k)`.
* `EqualIncircles.equal_incircles`:
  all composite triangles of `k` consecutive subtriangles have the same inradius.
-/

@[expose] public section

namespace EqualIncircles

/-- The inradius of the triangle with apex `(0, h)` (`h > 0`) and base endpoints `(a, 0)`
and `(b, 0)` (`a < b`), given by `Area / semiperimeter`. -/
noncomputable def inradius (h a b : ℝ) : ℝ :=
  h * (b - a) / (b - a + Real.sqrt (a ^ 2 + h ^ 2) + Real.sqrt (b ^ 2 + h ^ 2))

/-- The half-angle tangent factor `q h t = (√(t^2 + h^2) - t) / h`. -/
private noncomputable def qFactor (h t : ℝ) : ℝ :=
  (Real.sqrt (t ^ 2 + h ^ 2) - t) / h

private lemma sqrt_sq_add_sq_gt (h t : ℝ) (hh : 0 < h) : t < Real.sqrt (t ^ 2 + h ^ 2) := by
  have h1 : t ^ 2 < t ^ 2 + h ^ 2 := lt_add_of_pos_right (t ^ 2) (sq_pos_of_pos hh)
  have h2 : |t| < Real.sqrt (t ^ 2 + h ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) h1
  exact lt_of_le_of_lt (le_abs_self t) h2

private lemma qFactor_pos (h t : ℝ) (hh : 0 < h) : 0 < qFactor h t :=
  div_pos (sub_pos.mpr (sqrt_sq_add_sq_gt h t hh)) hh

private lemma denom_pos (h a b : ℝ) (_hh : 0 < h) (hab : a < b) :
    0 < b - a + Real.sqrt (a ^ 2 + h ^ 2) + Real.sqrt (b ^ 2 + h ^ 2) := by
  have ha : 0 ≤ Real.sqrt (a ^ 2 + h ^ 2) := Real.sqrt_nonneg _
  have hb : 0 ≤ Real.sqrt (b ^ 2 + h ^ 2) := Real.sqrt_nonneg _
  have hba : 0 < b - a := sub_pos.mpr hab
  linarith

/-- Exact algebraic identity: `1 - 2 * inradius h a b / h = qFactor h b / qFactor h a`. -/
public theorem one_sub_two_mul_inradius_div {h a b : ℝ} (hh : 0 < h) (hab : a < b) :
    1 - 2 * inradius h a b / h =
      ((Real.sqrt (b ^ 2 + h ^ 2) - b) / h) / ((Real.sqrt (a ^ 2 + h ^ 2) - a) / h) := by
  change 1 - 2 * inradius h a b / h = qFactor h b / qFactor h a
  have hd : b - a + Real.sqrt (a ^ 2 + h ^ 2) + Real.sqrt (b ^ 2 + h ^ 2) ≠ 0 :=
    (denom_pos h a b hh hab).ne'
  have hqa : qFactor h a ≠ 0 := (qFactor_pos h a hh).ne'
  have hqb : qFactor h b ≠ 0 := (qFactor_pos h b hh).ne'
  have hsqa : Real.sqrt (a ^ 2 + h ^ 2) ^ 2 = a ^ 2 + h ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg h))
  have hsqb : Real.sqrt (b ^ 2 + h ^ 2) ^ 2 = b ^ 2 + h ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg b) (sq_nonneg h))
  have h1 : Real.sqrt (a ^ 2 + h ^ 2) - a = h * qFactor h a := by
    simp only [qFactor]; field_simp [hh.ne']
  have h2 : Real.sqrt (b ^ 2 + h ^ 2) - b = h * qFactor h b := by
    simp only [qFactor]; field_simp [hh.ne']
  have h3 : Real.sqrt (a ^ 2 + h ^ 2) + a = h / qFactor h a := by
    have hmul : (Real.sqrt (a ^ 2 + h ^ 2) + a) * (Real.sqrt (a ^ 2 + h ^ 2) - a) = h ^ 2 := by
      nlinarith [hsqa]
    rw [h1] at hmul
    field_simp [hqa]
    nlinarith [hmul]
  have h4 : Real.sqrt (b ^ 2 + h ^ 2) + b = h / qFactor h b := by
    have hmul : (Real.sqrt (b ^ 2 + h ^ 2) + b) * (Real.sqrt (b ^ 2 + h ^ 2) - b) = h ^ 2 := by
      nlinarith [hsqb]
    rw [h2] at hmul
    field_simp [hqb]
    nlinarith [hmul]
  have h_inrad : inradius h a b =
      h * (b - a) / (b - a + Real.sqrt (a ^ 2 + h ^ 2) + Real.sqrt (b ^ 2 + h ^ 2)) := rfl
  have h_ba : 2 * (b - a) = (Real.sqrt (b ^ 2 + h ^ 2) + b - (Real.sqrt (b ^ 2 + h ^ 2) - b)) -
      (Real.sqrt (a ^ 2 + h ^ 2) + a - (Real.sqrt (a ^ 2 + h ^ 2) - a)) := by ring
  have h_num : b - a + Real.sqrt (a ^ 2 + h ^ 2) + Real.sqrt (b ^ 2 + h ^ 2) - 2 * (b - a) =
      (Real.sqrt (a ^ 2 + h ^ 2) + a) + (Real.sqrt (b ^ 2 + h ^ 2) - b) := by ring
  have h_den : b - a + Real.sqrt (a ^ 2 + h ^ 2) + Real.sqrt (b ^ 2 + h ^ 2) =
      (Real.sqrt (a ^ 2 + h ^ 2) - a) + (Real.sqrt (b ^ 2 + h ^ 2) + b) := by ring
  rw [h_inrad]
  have h_lhs : 1 - 2 * (h * (b - a) / (b - a + Real.sqrt (a ^ 2 + h ^ 2) +
      Real.sqrt (b ^ 2 + h ^ 2))) / h =
      ((Real.sqrt (a ^ 2 + h ^ 2) + a) + (Real.sqrt (b ^ 2 + h ^ 2) - b)) /
        ((Real.sqrt (a ^ 2 + h ^ 2) - a) + (Real.sqrt (b ^ 2 + h ^ 2) + b)) := by
    rw [← h_den]
    field_simp [hh.ne', hd]
    linarith [h_num]
  rw [h_lhs, h1, h2, h3, h4]
  have hqpos : 1 + qFactor h a * qFactor h b ≠ 0 := by
    have := mul_pos (qFactor_pos h a hh) (qFactor_pos h b hh)
    linarith
  field_simp [hqa, hqb]
  rw [add_comm (qFactor h a * qFactor h b) 1, div_self hqpos]

/-- Multiplicative composition law for consecutive triangles sharing an apex `(0, h)`. -/
public theorem inradius_multiplicative {h a b c : ℝ} (hh : 0 < h) (hab : a < b) (hbc : b < c) :
    1 - 2 * inradius h a c / h =
      (1 - 2 * inradius h a b / h) * (1 - 2 * inradius h b c / h) := by
  rw [one_sub_two_mul_inradius_div hh (hab.trans hbc),
    one_sub_two_mul_inradius_div hh hab,
    one_sub_two_mul_inradius_div hh hbc]
  have hqb : Real.sqrt (b ^ 2 + h ^ 2) - b ≠ 0 := (sub_pos.mpr (sqrt_sq_add_sq_gt h b hh)).ne'
  have hqa : Real.sqrt (a ^ 2 + h ^ 2) - a ≠ 0 := (sub_pos.mpr (sqrt_sq_add_sq_gt h a hh)).ne'
  field_simp [hh.ne', hqa, hqb]

/-- **Equal incircles formula**: if the `n` elementary triangles `Δ(x_i, x_{i+1})` all have
inradius `r₀`, then for any `i + k ≤ n` with `1 ≤ k`,
`inradius h (x i) (x (i + k)) = (h / 2) * (1 - (1 - 2 * r₀ / h) ^ k)`. -/
public theorem equal_incircles_formula {h r₀ : ℝ} (hh : 0 < h) {n : ℕ} (x : ℕ → ℝ)
    (hx : ∀ i < n, x i < x (i + 1))
    (hr : ∀ i < n, inradius h (x i) (x (i + 1)) = r₀)
    {i k : ℕ} (hk : 1 ≤ k) (hik : i + k ≤ n) :
    inradius h (x i) (x (i + k)) = (h / 2) * (1 - (1 - 2 * r₀ / h) ^ k) := by
  have hpow : 1 - 2 * inradius h (x i) (x (i + k)) / h = (1 - 2 * r₀ / h) ^ k := by
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [pow_one]
      rw [hr i (by omega)]
    | succ k hk ih =>
      have hik' : i + k ≤ n := by omega
      have h_lt1 : x i < x (i + k) := by
        clear ih hr hik'
        induction k, hk using Nat.le_induction with
        | base => exact hx i (by omega)
        | succ m hm ih_m =>
          exact (ih_m (by omega)).trans (hx (i + m) (by omega))
      have h_lt2 : x (i + k) < x (i + k + 1) := hx (i + k) (by omega)
      rw [show i + (k + 1) = i + k + 1 by omega]
      rw [inradius_multiplicative hh h_lt1 h_lt2, ih hik', hr (i + k) (by omega), pow_succ]
  have h1 : 2 * inradius h (x i) (x (i + k)) / h = 1 - (1 - 2 * r₀ / h) ^ k := by
    linarith
  field_simp [hh.ne'] at h1 ⊢
  linarith

/-- **Equal incircles theorem** (Q5384150): if all `n` elementary triangles `Δ(x_i, x_{i+1})`
have the same inradius `r₀`, then for every `1 ≤ k ≤ n`, all composite triangles
`Δ(x_i, x_{i+k})` of `k` consecutive subtriangles have the same inradius. -/
public theorem equal_incircles {h r₀ : ℝ} (hh : 0 < h) {n : ℕ} (x : ℕ → ℝ)
    (hx : ∀ i < n, x i < x (i + 1))
    (hr : ∀ i < n, inradius h (x i) (x (i + 1)) = r₀)
    {i j k : ℕ} (hk : 1 ≤ k) (hik : i + k ≤ n) (hjk : j + k ≤ n) :
    inradius h (x i) (x (i + k)) = inradius h (x j) (x (j + k)) := by
  rw [equal_incircles_formula hh x hx hr hk hik,
    equal_incircles_formula hh x hx hr hk hjk]

end EqualIncircles
