/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Basic

/-!
# Bôcher's Theorem

This file formalizes Bôcher's theorem on the critical points of rational functions
`r(z) = (c * ∏ i, (z - a i)) / (∏ j, (z - b j))` over `ℂ`.

## Main Definitions

* `BocherTheorem.rationalFn`: the rational function `z ↦ (c * ∏ i, (z - a i)) / (∏ j, (z - b j))`.

## Main Results

* `BocherTheorem.logDeriv_rational`: away from zeros and poles,
  `deriv (rationalFn c a b) z / rationalFn c a b z = ∑ i, (z - a i)⁻¹ - ∑ j, (z - b j)⁻¹`.
* `BocherTheorem.bocher_electrostatic_equilibrium`: `deriv (rationalFn c a b) z = 0` iff
  `∑ i, (z - a i)⁻¹ = ∑ j, (z - b j)⁻¹` iff
  `∑ i, (z - a i) / ‖z - a i‖ ^ 2 = ∑ j, (z - b j) / ‖z - b j‖ ^ 2`.
* `BocherTheorem.bocher_separation`: if all zeros `a i` and poles `b j` lie in strictly
  separated open half-planes `(a i * starRingEnd ℂ u).re < t₀` and
  `t₀ < (b j * starRingEnd ℂ u).re` (with `m, n ≥ 1`), then `rationalFn c a b` has no
  critical points on the separating line `(z * starRingEnd ℂ u).re = t₀`.
-/

@[expose] public section

namespace BocherTheorem

/-- The rational function `r(z) = (c * ∏ i, (z - a i)) / (∏ j, (z - b j))`. -/
noncomputable def rationalFn {m n : ℕ} (c : ℂ) (a : Fin m → ℂ) (b : Fin n → ℂ) (z : ℂ) : ℂ :=
  (c * ∏ i : Fin m, (z - a i)) / (∏ j : Fin n, (z - b j))

private lemma hasDerivAt_finset_prod_sub {ι : Type*} (s : Finset ι) (f : ι → ℂ) (z : ℂ)
    (hz : ∀ i ∈ s, z ≠ f i) :
    HasDerivAt (fun w => ∏ i ∈ s, (w - f i))
      ((∏ i ∈ s, (z - f i)) * ∑ i ∈ s, (z - f i)⁻¹) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const z (1 : ℂ)
  | @insert k s hks ih =>
    have hzk : z ≠ f k := hz k (Finset.mem_insert_self k s)
    have hzs : ∀ i ∈ s, z ≠ f i := fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have ih' := ih hzs
    have hlin : HasDerivAt (fun w => w - f k) 1 z := (hasDerivAt_id z).sub_const (f k)
    have hmul := hlin.mul ih'
    have h_eq : (fun w => ∏ i ∈ insert k s, (w - f i)) =
        fun w => (w - f k) * ∏ i ∈ s, (w - f i) := by
      ext w; exact Finset.prod_insert hks
    rw [h_eq]
    convert hmul using 1
    rw [Finset.prod_insert hks, Finset.sum_insert hks]
    have hk_ne : z - f k ≠ 0 := sub_ne_zero.mpr hzk
    field_simp [hk_ne]

/-- Logarithmic derivative identity for `rationalFn c a b` away from zeros and poles. -/
public theorem logDeriv_rational {m n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (a : Fin m → ℂ) (b : Fin n → ℂ) {z : ℂ}
    (ha : ∀ i, z ≠ a i) (hb : ∀ j, z ≠ b j) :
    deriv (rationalFn c a b) z / rationalFn c a b z =
      (∑ i : Fin m, (z - a i)⁻¹) - (∑ j : Fin n, (z - b j)⁻¹) := by
  have hP : HasDerivAt (fun w => c * ∏ i : Fin m, (w - a i))
      (c * ((∏ i : Fin m, (z - a i)) * ∑ i : Fin m, (z - a i)⁻¹)) z :=
    (hasDerivAt_finset_prod_sub Finset.univ a z (fun i _ => ha i)).const_mul c
  have hQ : HasDerivAt (fun w => ∏ j : Fin n, (w - b j))
      ((∏ j : Fin n, (z - b j)) * ∑ j : Fin n, (z - b j)⁻¹) z :=
    hasDerivAt_finset_prod_sub Finset.univ b z (fun j _ => hb j)
  have hQ_ne : (∏ j : Fin n, (z - b j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hb j)
  have hP_ne : c * (∏ i : Fin m, (z - a i)) ≠ 0 :=
    mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ha i))
  have hr : HasDerivAt (rationalFn c a b)
      ((c * ((∏ i : Fin m, (z - a i)) * ∑ i : Fin m, (z - a i)⁻¹) *
          (∏ j : Fin n, (z - b j)) -
        c * (∏ i : Fin m, (z - a i)) *
          ((∏ j : Fin n, (z - b j)) * ∑ j : Fin n, (z - b j)⁻¹)) /
        (∏ j : Fin n, (z - b j)) ^ 2) z := by
    exact hP.div hQ hQ_ne
  rw [hr.deriv, rationalFn]
  have hr_ne : (c * ∏ i : Fin m, (z - a i)) / (∏ j : Fin n, (z - b j)) ≠ 0 :=
    div_ne_zero hP_ne hQ_ne
  have hP0 : (∏ i : Fin m, (z - a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ha i)
  field_simp [hQ_ne, hc, hP0]

/-- **Bôcher's electrostatic equilibrium theorem** (Q5005143): away from zeros and poles,
`z` is a critical point of `rationalFn c a b` if and only if
`∑ i, (z - a i)⁻¹ = ∑ j, (z - b j)⁻¹`, equivalently
`∑ i, (z - a i) / ‖z - a i‖ ^ 2 = ∑ j, (z - b j) / ‖z - b j‖ ^ 2`. -/
public theorem bocher_electrostatic_equilibrium {m n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (a : Fin m → ℂ) (b : Fin n → ℂ) {z : ℂ}
    (ha : ∀ i, z ≠ a i) (hb : ∀ j, z ≠ b j) :
    (deriv (rationalFn c a b) z = 0 ↔
        ∑ i : Fin m, (z - a i)⁻¹ = ∑ j : Fin n, (z - b j)⁻¹) ∧
      (deriv (rationalFn c a b) z = 0 ↔
        ∑ i : Fin m, (z - a i) / ((‖z - a i‖ ^ 2 : ℝ) : ℂ) =
          ∑ j : Fin n, (z - b j) / ((‖z - b j‖ ^ 2 : ℝ) : ℂ)) := by
  have hQ_ne : (∏ j : Fin n, (z - b j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hb j)
  have hP_ne : c * (∏ i : Fin m, (z - a i)) ≠ 0 :=
    mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ha i))
  have hr_ne : rationalFn c a b z ≠ 0 := div_ne_zero hP_ne hQ_ne
  have hlog := logDeriv_rational hc a b ha hb
  have h_inv_iff : deriv (rationalFn c a b) z = 0 ↔
      ∑ i : Fin m, (z - a i)⁻¹ = ∑ j : Fin n, (z - b j)⁻¹ := by
    have h0 : deriv (rationalFn c a b) z = 0 ↔
        deriv (rationalFn c a b) z / rationalFn c a b z = 0 := by
      rw [div_eq_zero_iff, or_iff_left hr_ne]
    rw [h0]
    constructor
    · intro h0'
      rw [h0'] at hlog
      exact sub_eq_zero.mp hlog.symm
    · intro heq
      rw [hlog, heq, sub_self]
  have h_conj_eq : ∀ w : ℂ, w ≠ 0 →
      starRingEnd ℂ w⁻¹ = w / ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    intro w hw
    have hw2 : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
    rw [map_inv₀, eq_div_iff hw2]
    calc (starRingEnd ℂ w)⁻¹ * ((‖w‖ ^ 2 : ℝ) : ℂ)
        = (starRingEnd ℂ w)⁻¹ * (w * starRingEnd ℂ w) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
      _ = w * ((starRingEnd ℂ w)⁻¹ * starRingEnd ℂ w) := by ring
      _ = w := by
          rw [inv_mul_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hw), mul_one]
  refine ⟨h_inv_iff, h_inv_iff.trans ?_⟩
  constructor
  · intro heq
    have hstar := congrArg (starRingEnd ℂ) heq
    simp only [map_sum] at hstar
    refine (Finset.sum_congr rfl fun i _ => h_conj_eq (z - a i) (sub_ne_zero.mpr (ha i))).symm.trans ?_
    rw [hstar]
    exact Finset.sum_congr rfl fun j _ => h_conj_eq (z - b j) (sub_ne_zero.mpr (hb j))
  · intro heq
    apply (starRingEnd ℂ).injective
    simp only [map_sum]
    calc ∑ i : Fin m, starRingEnd ℂ (z - a i)⁻¹
        = ∑ i : Fin m, (z - a i) / ((‖z - a i‖ ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun i _ => h_conj_eq (z - a i) (sub_ne_zero.mpr (ha i))
      _ = ∑ j : Fin n, (z - b j) / ((‖z - b j‖ ^ 2 : ℝ) : ℂ) := heq
      _ = ∑ j : Fin n, starRingEnd ℂ (z - b j)⁻¹ :=
          (Finset.sum_congr rfl fun j _ => h_conj_eq (z - b j) (sub_ne_zero.mpr (hb j))).symm

/-- **Bôcher's separation theorem** (half-plane version): if `m ≥ 1`, `n ≥ 1`, `c ≠ 0`,
all zeros `a i` satisfy `(a i * starRingEnd ℂ u).re < t₀`, and all poles `b j` satisfy
`t₀ < (b j * starRingEnd ℂ u).re`, then `rationalFn c a b` has no critical point `z`
on the separating line `(z * starRingEnd ℂ u).re = t₀`. -/
public theorem bocher_separation {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {c : ℂ} (hc : c ≠ 0)
    (a : Fin m → ℂ) (b : Fin n → ℂ) (u : ℂ) (t₀ : ℝ)
    (ha_sep : ∀ i : Fin m, (a i * starRingEnd ℂ u).re < t₀)
    (hb_sep : ∀ j : Fin n, t₀ < (b j * starRingEnd ℂ u).re)
    {z : ℂ} (hz_line : (z * starRingEnd ℂ u).re = t₀) :
    deriv (rationalFn c a b) z ≠ 0 := by
  have ha : ∀ i : Fin m, z ≠ a i := fun i h => by
    have := ha_sep i
    rw [← h, hz_line] at this
    exact lt_irrefl t₀ this
  have hb : ∀ j : Fin n, z ≠ b j := fun j h => by
    have := hb_sep j
    rw [← h, hz_line] at this
    exact lt_irrefl t₀ this
  intro h0
  have heq := (bocher_electrostatic_equilibrium hc a b ha hb).2.mp h0
  have hre : (∑ i : Fin m, ((z - a i) / ((‖z - a i‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u).re =
      (∑ j : Fin n, ((z - b j) / ((‖z - b j‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u).re := by
    have hmul := congrArg (· * starRingEnd ℂ u) heq
    simp only [Finset.sum_mul] at hmul
    exact congrArg Complex.re hmul
  have h1 := map_sum Complex.reAddGroupHom
    (fun i : Fin m => ((z - a i) / ((‖z - a i‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u) Finset.univ
  have h2 := map_sum Complex.reAddGroupHom
    (fun j : Fin n => ((z - b j) / ((‖z - b j‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u) Finset.univ
  change (∑ i : Fin m, (((z - a i) / ((‖z - a i‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u)).re =
      ∑ i : Fin m, (((z - a i) / ((‖z - a i‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u).re at h1
  change (∑ j : Fin n, (((z - b j) / ((‖z - b j‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u)).re =
      ∑ j : Fin n, (((z - b j) / ((‖z - b j‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u).re at h2
  rw [h1, h2] at hre
  have hlhs : 0 < ∑ i : Fin m, (((z - a i) / ((‖z - a i‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u).re := by
    refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hdiv : ((z - a i) / ((‖z - a i‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u =
        ((‖z - a i‖ ^ 2)⁻¹ : ℝ) • ((z - a i) * starRingEnd ℂ u) := by
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]; ring
    rw [hdiv, Complex.real_smul, Complex.re_ofReal_mul]
    have hpos1 : 0 < (‖z - a i‖ ^ 2)⁻¹ :=
      inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ha i))))
    have hpos2 : 0 < ((z - a i) * starRingEnd ℂ u).re := by
      rw [sub_mul, Complex.sub_re, hz_line]
      linarith [ha_sep i]
    exact mul_pos hpos1 hpos2
  have hrhs : ∑ j : Fin n, (((z - b j) / ((‖z - b j‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u).re < 0 := by
    have hneg : 0 < ∑ j : Fin n, -(((z - b j) / ((‖z - b j‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u).re := by
      refine Finset.sum_pos (fun j _ => ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hdiv : ((z - b j) / ((‖z - b j‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ u =
          ((‖z - b j‖ ^ 2)⁻¹ : ℝ) • ((z - b j) * starRingEnd ℂ u) := by
        rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]; ring
      rw [hdiv, Complex.real_smul, Complex.re_ofReal_mul]
      have hpos1 : 0 < (‖z - b j‖ ^ 2)⁻¹ :=
        inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hb j))))
      have hneg2 : ((z - b j) * starRingEnd ℂ u).re < 0 := by
        rw [sub_mul, Complex.sub_re, hz_line]
        linarith [hb_sep j]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hpos1 hneg2)
    rw [Finset.sum_neg_distrib] at hneg
    linarith
  linarith

end BocherTheorem
