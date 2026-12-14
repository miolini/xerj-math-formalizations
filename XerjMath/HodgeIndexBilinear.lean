/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hodge Index Theorem (Lorentzian Bilinear Forms)

This file formalizes the Hodge Index Theorem for Lorentzian bilinear forms of signature
`(1, n - 1)` on a real vector space `V` (Q5876058).

## Main Definitions & Results

* `HodgeIndexBilinear.IsLorentzian`: predicate on a bilinear form `B : LinearMap.BilinForm ℝ V`
  and positive vector `h : V` asserting symmetry, `0 < B h h`, and negative definiteness on `h⊥`.
* `HodgeIndexBilinear.lorentzian_of_pos`: any vector `x` with `0 < B x x` also induces a
  Lorentzian structure `(IsLorentzian B x)`.
* `HodgeIndexBilinear.hodge_index_ineq`: **Hodge Index Inequality (Reverse Cauchy-Schwarz)**:
  if `0 ≤ B x x`, then `B x x * B y y ≤ (B x y) ^ 2`.
* `HodgeIndexBilinear.hodge_index_eq_iff`: for `0 < B x x`, equality
  `B x x * B y y = (B x y) ^ 2` holds if and only if `x` and `y` are linearly dependent.
* `HodgeIndexBilinear.PositiveCone`: `{ x : V | 0 < B x x ∧ 0 < B h x }`.
* `HodgeIndexBilinear.positiveCone_convex`: `PositiveCone B h` is convex.
* `HodgeIndexBilinear.reverse_triangle_ineq`: for `x, y ∈ PositiveCone B h`,
  `Real.sqrt (B x x) + Real.sqrt (B y y) ≤ Real.sqrt (B (x + y) (x + y))`.
-/

public section

namespace HodgeIndexBilinear

/-- A symmetric bilinear form `B` on `V` is Lorentzian (signature `(1, n - 1)`) with
respect to `h : V` if `0 < B h h` and `B` is negative definite on `h⊥`. -/
structure IsLorentzian {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (h : V) : Prop where
  symm : ∀ x y : V, B x y = B y x
  pos_h : 0 < B h h
  neg_perp : ∀ x : V, B h x = 0 → x ≠ 0 → B x x < 0

section Helpers

private lemma neg_perp_nonpos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {h : V} (hB : IsLorentzian B h)
    {x : V} (hx : B h x = 0) : B x x ≤ 0 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · exact le_of_lt (hB.neg_perp x hx h0)

private lemma orthogonal_decomp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {h : V} (hB : IsLorentzian B h) (x : V) :
    let α := B h x / B h h
    B h (x - α • h) = 0 ∧
      B x x = (B h x) ^ 2 / B h h + B (x - α • h) (x - α • h) := by
  intro α
  have hh : B h h ≠ 0 := ne_of_gt hB.pos_h
  have hperp : B h (x - α • h) = 0 := by
    simp only [map_sub, LinearMap.map_smul, smul_eq_mul, α]
    field_simp [hh]
    ring
  refine ⟨hperp, ?_⟩
  have h1 : B (x - α • h) (x - α • h) = B x x - 2 * α * B h x + α ^ 2 * B h h := by
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hB.symm x h]
    ring
  rw [h1]
  simp only [α]
  field_simp [hh]
  ring

private lemma le_of_lorentzian {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {h : V} (hB : IsLorentzian B h) (y : V) :
    B h h * B y y ≤ (B h y) ^ 2 ∧
      (B h h * B y y = (B h y) ^ 2 ↔ y = (B h y / B h h) • h) := by
  have ⟨hperp, hdec⟩ := orthogonal_decomp hB y
  have hnn : B (y - (B h y / B h h) • h) (y - (B h y / B h h) • h) ≤ 0 :=
    neg_perp_nonpos hB hperp
  have hpos : 0 < B h h := hB.pos_h
  have hh : B h h ≠ 0 := ne_of_gt hpos
  constructor
  · have hmul : B y y ≤ (B h y) ^ 2 / B h h := by linarith
    rw [← le_div_iff₀' hpos]
    exact hmul
  · constructor
    · intro heq
      have h0 : B (y - (B h y / B h h) • h) (y - (B h y / B h h) • h) = 0 := by
        have hdiv : B y y = (B h y) ^ 2 / B h h := (eq_div_iff hh).mpr (by linarith)
        linarith
      by_contra hne
      have hlt := hB.neg_perp _ hperp (sub_ne_zero.mpr hne)
      linarith
    · intro hy
      rw [hy]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring

end Helpers

/-- Any vector `x` with `0 < B x x` satisfies `B h x ≠ 0`. -/
theorem pos_dot_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {h : V} (hB : IsLorentzian B h)
    {x : V} (hx : 0 ≤ B x x) (hne : x ≠ 0) : B h x ≠ 0 := by
  intro h0
  have hlt := hB.neg_perp x h0 hne
  linarith

/-- Any positive vector `x` (`0 < B x x`) also induces a Lorentzian structure `(IsLorentzian B x)`. -/
theorem lorentzian_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {h : V} (hB : IsLorentzian B h)
    {x : V} (hx : 0 < B x x) : IsLorentzian B x := by
  refine ⟨hB.symm, hx, ?_⟩
  intro z hxz hz0
  have hx0 : x ≠ 0 := by intro h0; subst h0; simp at hx
  have hBx : B h x ≠ 0 := pos_dot_ne_zero hB (le_of_lt hx) hx0
  let t := B h z / B h x
  let w := z - t • x
  have hhw : B h w = 0 := by
    simp only [w, map_sub, LinearMap.map_smul, smul_eq_mul, t]
    field_simp [hBx]
    ring
  have hw0 : w ≠ 0 := by
    intro h0
    have hzx : z = t • x := sub_eq_zero.mp h0
    rw [hzx, LinearMap.map_smul, smul_eq_mul] at hxz
    have ht0 : t = 0 := (mul_eq_zero.mp hxz).resolve_right (ne_of_gt hx)
    apply hz0
    rw [hzx, ht0, zero_smul]
  have hww_neg : B w w < 0 := hB.neg_perp w hhw hw0
  have hww_eq : B w w = B z z + t ^ 2 * B x x := by
    simp only [w, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hB.symm z x, hxz]
    ring
  have ht2 : 0 ≤ t ^ 2 * B x x := mul_nonneg (sq_nonneg t) (le_of_lt hx)
  linarith

/-- **Hodge Index Inequality (Reverse Cauchy-Schwarz)** (Q5876058):
for any `x, y : V` with `0 ≤ B x x`, `B x x * B y y ≤ (B x y) ^ 2`. -/
theorem hodge_index_ineq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {h : V} (hB : IsLorentzian B h)
    {x : V} (hx : 0 ≤ B x x) (y : V) :
    B x x * B y y ≤ (B x y) ^ 2 := by
  rcases eq_or_lt_of_le hx with h0 | hpos
  · rw [← h0, zero_mul]
    exact sq_nonneg _
  · exact (le_of_lorentzian (lorentzian_of_pos hB hpos) y).1

/-- **Hodge Index Equality Criterion** (Q5876058):
for `0 < B x x`, equality `B x x * B y y = (B x y) ^ 2` holds if and only if
`x` and `y` are linearly dependent (`∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0`). -/
theorem hodge_index_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {h : V} (hB : IsLorentzian B h)
    {x : V} (hx : 0 < B x x) (y : V) :
    B x x * B y y = (B x y) ^ 2 ↔
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0 := by
  have hlor := lorentzian_of_pos hB hx
  rw [(le_of_lorentzian hlor y).2]
  constructor
  · intro hy
    refine ⟨-(B x y / B x x), 1, Or.inr one_ne_zero, ?_⟩
    nth_rw 2 [hy]
    rw [neg_smul, one_smul, neg_add_cancel]
  · rintro ⟨a, b, hab, hlin⟩
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := hab.resolve_right (not_not.mpr rfl)
      rw [zero_smul, add_zero] at hlin
      have hx0 : x = 0 := (smul_eq_zero.mp hlin).resolve_left ha
      subst hx0; simp at hx
    · have hy : y = (-(a / b)) • x := by
        have h1 : b • y = (-a) • x := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hlin
        calc y = b⁻¹ • (b • y) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = b⁻¹ • ((-a) • x) := by rw [h1]
        _ = (-(a / b)) • x := by rw [smul_smul]; ring_nf
      have hxy : B x y = (-(a / b)) * B x x := by
        rw [hy, LinearMap.map_smul, smul_eq_mul]
      rw [hxy]
      have hxne : B x x ≠ 0 := ne_of_gt hx
      rw [hy]
      congr 1
      field_simp [hxne]

/-- The positive light-cone `{ x : V | 0 < B x x ∧ 0 < B h x }`. -/
def PositiveCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (h : V) : Set V :=
  { x : V | 0 < B x x ∧ 0 < B h x }

private lemma positiveCone_dot_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {h : V} (hB : IsLorentzian B h)
    {x y : V} (hx : x ∈ PositiveCone B h) (hy : y ∈ PositiveCone B h) :
    0 < B x y := by
  have hineq := hodge_index_ineq hB (le_of_lt hx.1) y
  have hprod : 0 < B x x * B y y := mul_pos hx.1 hy.1
  have hsq : 0 < (B x y) ^ 2 := lt_of_lt_of_le hprod hineq
  have hne : B x y ≠ 0 := fun h0 => by rw [h0, sq, mul_zero] at hsq; exact lt_irrefl 0 hsq
  by_contra hle
  push Not at hle
  have hlt : B x y < 0 := lt_of_le_of_ne hle hne
  -- Write `x = α • h + u` and `y = β • h + v` with `B h u = B h v = 0`, `α, β > 0`.
  have hx_dec := orthogonal_decomp hB x
  have hy_dec := orthogonal_decomp hB y
  set α := B h x / B h h
  set β := B h y / B h h
  set u := x - α • h
  set v := y - β • h
  have hα : 0 < α := div_pos hx.2 hB.pos_h
  have hβ : 0 < β := div_pos hy.2 hB.pos_h
  have hu_lt : - B u u < α ^ 2 * B h h := by
    have : α ^ 2 * B h h = (B h x) ^ 2 / B h h := by
      simp only [α]; field_simp [ne_of_gt hB.pos_h]
    linarith [hx.1, hx_dec.2]
  have hv_lt : - B v v < β ^ 2 * B h h := by
    have : β ^ 2 * B h h = (B h y) ^ 2 / B h h := by
      simp only [β]; field_simp [ne_of_gt hB.pos_h]
    linarith [hy.1, hy_dec.2]
  have huv_ineq : (B u v) ^ 2 ≤ (- B u u) * (- B v v) := by
    -- By Cauchy-Schwarz on the PSD bilinear form `-B` restricted to `h⊥`,
    -- `B (t • u + v) (t • u + v) ≤ 0` for all `t : ℝ`.
    have hquad : ∀ t : ℝ, t ^ 2 * (- B u u) + 2 * t * (- B u v) + (- B v v) ≥ 0 := by
      intro t
      have hperp : B h (t • u + v) = 0 := by
        rw [map_add, map_smul, smul_eq_mul, hx_dec.1, hy_dec.1, mul_zero, add_zero]
      have hnn := neg_perp_nonpos hB hperp
      have hexp : B (t • u + v) (t • u + v) =
          t ^ 2 * B u u + 2 * t * B u v + B v v := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hB.symm v u]
        ring
      linarith
    by_cases hu0 : - B u u = 0
    · have h0 : ∀ t : ℝ, 2 * t * (- B u v) + (- B v v) ≥ 0 := fun t => by
        have := hquad t; rw [hu0, mul_zero, zero_add] at this; exact this
      have huv0 : B u v = 0 := by
        by_contra hne0
        have h1 := h0 (-( - B v v + 1) / (2 * (- B u v)))
        have h2 : 2 * (- B u v) ≠ 0 := mul_ne_zero two_ne_zero (neg_ne_zero.mpr hne0)
        field_simp [h2] at h1
        linarith
      rw [huv0, sq, mul_zero, hu0, zero_mul]
    · have hu_pos : 0 < - B u u := lt_of_le_of_ne (by linarith [neg_perp_nonpos hB hx_dec.1])
        (Ne.symm hu0)
      have hmin := hquad (- (- B u v) / (- B u u))
      have hne0 : - B u u ≠ 0 := ne_of_gt hu_pos
      field_simp [hne0] at hmin
      have hmul : 0 ≤ (- B u u) * ((- B u u) * (- B v v) - (B u v) ^ 2) := by
        have h' := mul_nonneg (le_of_lt hu_pos) hmin
        have hbu0 : B u u ≠ 0 := by linarith
        field_simp [hbu0] at h'
        nlinarith [hu_pos]
      nlinarith
  have hBxy_eq : B x y = α * β * B h h + B u v := by
    have hx_eq : x = α • h + u := by simp [u]
    have hy_eq : y = β • h + v := by simp [v]
    calc B x y = B (α • h + u) (β • h + v) := by rw [← hx_eq, ← hy_eq]
    _ = α * β * B h h + α * B h v + β * B u h + B u v := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
    _ = α * β * B h h + B u v := by
        rw [hy_dec.1, hB.symm u h, hx_dec.1]; ring
  have h_pos_sq : (B u v) ^ 2 < (α * β * B h h) ^ 2 := by
    have h1 : 0 ≤ - B u u := by linarith [neg_perp_nonpos hB hx_dec.1]
    have h2 : 0 ≤ - B v v := by linarith [neg_perp_nonpos hB hy_dec.1]
    have hmul : (- B u u) * (- B v v) < (α ^ 2 * B h h) * (β ^ 2 * B h h) := by
      nlinarith [mul_pos hα hβ, hB.pos_h]
    have h3 : (α ^ 2 * B h h) * (β ^ 2 * B h h) = (α * β * B h h) ^ 2 := by ring
    linarith
  have hab : 0 < α * β * B h h := mul_pos (mul_pos hα hβ) hB.pos_h
  have hlt2 : - (α * β * B h h) < B u v := by nlinarith
  linarith

/-- **Reverse Triangle Inequality on the Light Cone** (Q5876058):
for `x, y ∈ PositiveCone B h`, `x + y ∈ PositiveCone B h` and
`Real.sqrt (B x x) + Real.sqrt (B y y) ≤ Real.sqrt (B (x + y) (x + y))`. -/
theorem reverse_triangle_ineq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {h : V} (hB : IsLorentzian B h)
    {x y : V} (hx : x ∈ PositiveCone B h) (hy : y ∈ PositiveCone B h) :
    x + y ∈ PositiveCone B h ∧
      Real.sqrt (B x x) + Real.sqrt (B y y) ≤ Real.sqrt (B (x + y) (x + y)) := by
  have hxy_pos : 0 < B x y := positiveCone_dot_pos hB hx hy
  have hineq : B x x * B y y ≤ (B x y) ^ 2 := hodge_index_ineq hB (le_of_lt hx.1) y
  have hsqrt_le : Real.sqrt (B x x) * Real.sqrt (B y y) ≤ B x y := by
    rw [← Real.sqrt_mul (le_of_lt hx.1)]
    exact Real.sqrt_le_iff.mpr ⟨le_of_lt hxy_pos, hineq⟩
  have hexp : B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
    simp only [map_add, LinearMap.add_apply, hB.symm y x]
    ring
  have hsq_le : (Real.sqrt (B x x) + Real.sqrt (B y y)) ^ 2 ≤ B (x + y) (x + y) := by
    rw [hexp, add_sq, Real.sq_sqrt (le_of_lt hx.1), Real.sq_sqrt (le_of_lt hy.1)]
    linarith
  have hsum_pos : 0 < B (x + y) (x + y) := by
    have : 0 < Real.sqrt (B x x) + Real.sqrt (B y y) :=
      add_pos (Real.sqrt_pos.mpr hx.1) (Real.sqrt_pos.mpr hy.1)
    linarith [sq_pos_of_pos this]
  have hh_pos : 0 < B h (x + y) := by
    rw [map_add]
    exact add_pos hx.2 hy.2
  refine ⟨⟨hsum_pos, hh_pos⟩, ?_⟩
  exact Real.le_sqrt_of_sq_le hsq_le

/-- **Convexity of the Positive Light Cone** (Q5876058):
`PositiveCone B h` is convex in `V`. -/
theorem positiveCone_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {h : V} (hB : IsLorentzian B h) :
    Convex ℝ (PositiveCone B h) := by
  intro x hx y hy a b ha hb hab
  have hsmul : ∀ (c : ℝ) (hc : 0 < c) (z : V), z ∈ PositiveCone B h → c • z ∈ PositiveCone B h := by
    intro c hc z hz
    refine ⟨?_, ?_⟩
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_pos hc (mul_pos hc hz.1)
    · simp only [LinearMap.map_smul, smul_eq_mul]
      exact mul_pos hc hz.2
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hx
    · exact (reverse_triangle_ineq hB (hsmul a ha_pos x hx) (hsmul b hb_pos y hy)).1

end HodgeIndexBilinear
