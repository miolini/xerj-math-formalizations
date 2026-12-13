/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Riesz–Thorin Interpolation Theorem

This file formalizes the **Riesz–Thorin interpolation theorem** (Xerj Math `Q245902`,
MSC 46B70 / 42B35) via Hadamard's three-lines theorem (`Complex.HadamardThreeLines`).

## Main definitions
- `RieszThorin.lpNorm`: weighted `L^p` norm on `α → ℂ` for `p : ℝ≥0∞` and nonnegative weight
  `w : α → ℝ`.
- `RieszThorin.invExp`: the reciprocal exponent `1 / p ∈ [0, 1]` for `p : ℝ≥0∞`.

## Main results
- `RieszThorin.hadamard_three_lines`: Hadamard's three-lines bound on `0 ≤ z.re ≤ 1`
  evaluated at `z = (θ : ℂ)` for `θ ∈ [0, 1]`.
- `RieszThorin.holder_sum`: weighted finite Hölder inequality.
- `RieszThorin.riesz_thorin`: if `T : (α → ℂ) →ₗ[ℂ] (β → ℂ)` satisfies
  `‖T‖_{p₀ → q₀} ≤ M₀` and `‖T‖_{p₁ → q₁} ≤ M₁` for `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞` and
  `0 ≤ θ ≤ 1`, then `‖T‖_{p_θ → q_θ} ≤ M₀ ^ (1 - θ) * M₁ ^ θ` where
  `1 / p_θ = (1 - θ) / p₀ + θ / p₁` and `1 / q_θ = (1 - θ) / q₀ + θ / q₁`.
-/

public section

namespace RieszThorin

open Complex Real Filter
open scoped BigOperators ENNReal NNReal

section HadamardWrapper

/-- **Hadamard three-lines lemma** on the unit strip `0 ≤ z.re ≤ 1`:
if `f : ℂ → E` is continuous and bounded on `0 ≤ z.re ≤ 1`, holomorphic on `0 < z.re < 1`,
and satisfies `‖f (i * y)‖ ≤ M₀` and `‖f (1 + i * y)‖ ≤ M₁` for all `y : ℝ`, then
`‖f θ‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ` for every `θ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem hadamard_three_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {M₀ M₁ θ : ℝ}
    (hd : DiffContOnCl ℂ f (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ f) '' HadamardThreeLines.verticalClosedStrip 0 1))
    (h0 : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ M₀)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ M₁)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖f θ‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  have hz : (θ : ℂ) ∈ HadamardThreeLines.verticalClosedStrip 0 1 := by
    simpa [HadamardThreeLines.verticalClosedStrip] using hθ
  have ha : ∀ z ∈ re ⁻¹' {0}, ‖f z‖ ≤ M₀ := fun z hz => h0 z hz
  have hb : ∀ z ∈ re ⁻¹' {1}, ‖f z‖ ≤ M₁ := fun z hz => h1 z hz
  simpa using HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' f hz hd hB ha hb

end HadamardWrapper

section WeightedLp

variable {α : Type*} [Fintype α]

/-- Reciprocal exponent `1 / p` in `[0, 1]` for `p : ℝ≥0∞` (with `invExp ⊤ = 0`). -/
noncomputable def invExp (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 0 else 1 / p.toReal

lemma invExp_nonneg (p : ℝ≥0∞) : 0 ≤ invExp p := by
  unfold invExp
  split_ifs <;> positivity

lemma invExp_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : invExp p ≤ 1 := by
  unfold invExp
  split_ifs with h
  · norm_num
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) h
    have hp_ge : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono h hp
    exact div_le_one_of_le₀ hp_ge hp_pos.le

lemma invExp_top : invExp ⊤ = 0 := by simp [invExp]

lemma invExp_one : invExp 1 = 1 := by simp [invExp]

lemma invExp_eq_zero_iff {p : ℝ≥0∞} (hp : 1 ≤ p) : invExp p = 0 ↔ p = ⊤ := by
  unfold invExp
  split_ifs with h
  · simp [h]
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) h
    simp [h, hp_pos.ne']

/-- Weighted `L^p` norm of `f : α → ℂ` with respect to nonnegative weights `w : α → ℝ`. -/
noncomputable def lpNorm (w : α → ℝ) (p : ℝ≥0∞) (f : α → ℂ) : ℝ :=
  if p = ⊤ then
    ((Finset.univ.filter fun i => 0 < w i).sup (fun i => ‖f i‖₊) : ℝ≥0)
  else
    (∑ i : α, w i * ‖f i‖ ^ p.toReal) ^ (1 / p.toReal)

lemma lpNorm_nonneg {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (p : ℝ≥0∞) (f : α → ℂ) :
    0 ≤ lpNorm w p f := by
  unfold lpNorm
  split_ifs with h
  · exact NNReal.coe_nonneg _
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (Real.rpow_nonneg (norm_nonneg _) _)) _

lemma norm_le_lpNorm_top {w : α → ℝ} {f : α → ℂ} {i : α} (hi : 0 < w i) :
    ‖f i‖ ≤ lpNorm w ⊤ f := by
  simp only [lpNorm, ↓reduceIte]
  exact_mod_cast Finset.le_sup (f := fun i => ‖f i‖₊)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

lemma lpNorm_top_le {w : α → ℝ} {f : α → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, 0 < w i → ‖f i‖ ≤ C) : lpNorm w ⊤ f ≤ C := by
  simp only [lpNorm, ↓reduceIte]
  rw [← Real.coe_toNNReal C hC]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i hi => ?_)
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal C hC]
  exact h i (Finset.mem_filter.mp hi).2

lemma lpNorm_smul {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c : ℂ) (f : α → ℂ) :
    lpNorm w p (c • f) = ‖c‖ * lpNorm w p f := by
  unfold lpNorm
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · rw [← Real.coe_toNNReal (‖c‖ * _) (mul_nonneg (norm_nonneg _) (NNReal.coe_nonneg _))]
      norm_cast
      rw [Real.toNNReal_mul (norm_nonneg _), Real.toNNReal_coe]
      refine Finset.sup_le fun i hi => ?_
      change ‖c * f i‖₊ ≤ ‖c‖.toNNReal * _
      rw [nnNorm_mul, show ‖c‖₊ = ‖c‖.toNNReal from (NNReal.coe_inj.mp (Real.coe_toNNReal _ (norm_nonneg _))).symm]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun j => ‖f j‖₊) hi) zero_le
    · by_cases hc : c = 0
      · subst hc; simp
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hc_pos]
        rw [← Real.coe_toNNReal (_ / ‖c‖) (div_nonneg (NNReal.coe_nonneg _) hc_pos.le)]
        refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i hi => ?_)
        change ‖f i‖₊ ≤ _
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg (NNReal.coe_nonneg _) hc_pos.le)]
        change ‖f i‖ ≤ _
        rw [le_div_iff₀' hc_pos]
        have hle : ‖(c • f) i‖ ≤ (((Finset.univ.filter fun i => 0 < w i).sup (fun i => ‖(c • f) i‖₊) : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j => ‖(c • f) j‖₊) hi)
        simpa [Pi.smul_apply, smul_eq_mul, norm_mul] using hle
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) h
    have h_sum : ∑ i : α, w i * ‖(c • f) i‖ ^ p.toReal =
        ‖c‖ ^ p.toReal * ∑ i : α, w i * ‖f i‖ ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
      ring
    rw [h_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (norm_nonneg _) _)),
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

lemma lpNorm_eq_zero_iff {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : α → ℂ} :
    lpNorm w p f = 0 ↔ ∀ i, 0 < w i → f i = 0 := by
  unfold lpNorm
  split_ifs with h
  · constructor
    · intro h0 i hi
      have hle : ‖f i‖ ≤ 0 := by
        have := Finset.le_sup (f := fun j => ‖f j‖₊)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩ : i ∈ Finset.univ.filter fun j => 0 < w j)
        have hle' : ‖f i‖ ≤ (((Finset.univ.filter fun j => 0 < w j).sup (fun j => ‖f j‖₊) : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.mpr this
        linarith
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    · intro hf
      refine le_antisymm ?_ (NNReal.coe_nonneg _)
      rw [← NNReal.coe_zero]
      exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i hi => by
        change ‖f i‖₊ ≤ 0
        simp [hf i (Finset.mem_filter.mp hi).2])
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) h
    have h_sum_nn : 0 ≤ ∑ i : α, w i * ‖f i‖ ^ p.toReal :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (norm_nonneg _) _)
    constructor
    · intro h0 i hi
      have h_sum_0 : ∑ j : α, w j * ‖f j‖ ^ p.toReal = 0 := by
        by_contra hne
        have h_pos : 0 < ∑ j : α, w j * ‖f j‖ ^ p.toReal := lt_of_le_of_ne h_sum_nn (Ne.symm hne)
        have h_rpow_pos : 0 < (∑ j : α, w j * ‖f j‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_pos_of_pos h_pos _
        linarith
      have h_term : w i * ‖f i‖ ^ p.toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (Real.rpow_nonneg (norm_nonneg _) _))).mp
          h_sum_0 i (Finset.mem_univ i)
      have h_rpow_0 : ‖f i‖ ^ p.toReal = 0 := (mul_eq_zero.mp h_term).resolve_left hi.ne'
      exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp h_rpow_0)
    · intro hf
      have h_sum_0 : ∑ i : α, w i * ‖f i‖ ^ p.toReal = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases eq_or_lt_of_le (hw i) with hw0 | hw_pos
        · simp [← hw0]
        · simp [hf i hw_pos, Real.zero_rpow hp_pos.ne']
      rw [h_sum_0, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]

private lemma eq_one_of_invExp_eq_one {q : ℝ≥0∞} (hq_top : q ≠ ⊤) (hq : invExp q = 1) : q = 1 := by
  simp only [invExp, hq_top, ↓reduceIte, one_div, inv_eq_one] at hq
  exact (ENNReal.toReal_eq_one_iff q).mp hq

/-- Weighted finite **Hölder inequality**: for conjugate exponents `p, q : ℝ≥0∞`
(`invExp p + invExp q = 1`, `1 ≤ p, q`),
`‖∑ i, w i * f i * g i‖ ≤ lpNorm w p f * lpNorm w q g`. -/
theorem holder_sum {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : invExp p + invExp q = 1) (f g : α → ℂ) :
    ‖∑ i : α, (w i : ℂ) * f i * g i‖ ≤ lpNorm w p f * lpNorm w q g := by
  have h_tri : ‖∑ i : α, (w i : ℂ) * f i * g i‖ ≤ ∑ i : α, w i * ‖f i‖ * ‖g i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i), le_refl]
  refine h_tri.trans ?_
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [invExp_top, zero_add] at hpq
    have hq_top : q ≠ ⊤ := fun h => by simp [h, invExp_top] at hpq
    have hq_one : q = 1 := eq_one_of_invExp_eq_one hq_top hpq
    subst hq_one
    simp only [lpNorm, ↓reduceIte, ENNReal.one_ne_top, ENNReal.toReal_one, Real.rpow_one, div_one]
    calc ∑ i : α, w i * ‖f i‖ * ‖g i‖
        ≤ ∑ i : α, w i * lpNorm w ⊤ f * ‖g i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases eq_or_lt_of_le (hw i) with hw0 | hw_pos
          · simp [← hw0]
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_le_lpNorm_top hw_pos) hw_pos.le) (norm_nonneg _)
      _ = lpNorm w ⊤ f * ∑ i : α, w i * ‖g i‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  · by_cases hq_top : q = ⊤
    · subst hq_top
      rw [invExp_top, add_zero] at hpq
      have hp_one : p = 1 := eq_one_of_invExp_eq_one hp_top hpq
      subst hp_one
      simp only [lpNorm, ↓reduceIte, ENNReal.one_ne_top, ENNReal.toReal_one, Real.rpow_one, div_one]
      calc ∑ i : α, w i * ‖f i‖ * ‖g i‖
          ≤ ∑ i : α, w i * ‖f i‖ * lpNorm w ⊤ g := by
            refine Finset.sum_le_sum fun i _ => ?_
            rcases eq_or_lt_of_le (hw i) with hw0 | hw_pos
            · simp [← hw0]
            · exact mul_le_mul_of_nonneg_left (norm_le_lpNorm_top hw_pos)
                (mul_nonneg hw_pos.le (norm_nonneg _))
        _ = (∑ i : α, w i * ‖f i‖) * lpNorm w ⊤ g := by
            rw [Finset.sum_mul]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp_top
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (by positivity) hq_top
      have hp_gt : 1 < p.toReal := by
        have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
        have hp_ne_one : p ≠ 1 := by
          intro heq; subst heq; simp [invExp_one] at hpq
          have : invExp q = 0 := by linarith
          exact hq_top ((invExp_eq_zero_iff hq).mp this)
        exact lt_of_le_of_ne h1 (fun heq => hp_ne_one ((ENNReal.toReal_eq_one_iff p).mp heq.symm))
      have hpq_conj : p.toReal.HolderConjugate q.toReal := by
        refine Real.holderConjugate_iff.mpr ⟨hp_gt, ?_⟩
        simp only [invExp, hp_top, hq_top, ↓reduceIte] at hpq
        simpa [one_div] using hpq
      have h_eq : ∑ i : α, w i * ‖f i‖ * ‖g i‖ =
          ∑ i : α, (w i ^ (1 / p.toReal) * ‖f i‖) * (w i ^ (1 / q.toReal) * ‖g i‖) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h_sum_inv : 1 / p.toReal + 1 / q.toReal = 1 := by
          simpa [one_div] using hpq_conj.inv_add_inv_eq_one
        have hw_rpow : w i ^ (1 / p.toReal) * w i ^ (1 / q.toReal) = w i := by
          rw [← Real.rpow_add' (hw i) (by rw [h_sum_inv]; norm_num)]
          rw [h_sum_inv, Real.rpow_one]
        calc w i * ‖f i‖ * ‖g i‖
            = (w i ^ (1 / p.toReal) * w i ^ (1 / q.toReal)) * ‖f i‖ * ‖g i‖ := by rw [hw_rpow]
          _ = (w i ^ (1 / p.toReal) * ‖f i‖) * (w i ^ (1 / q.toReal) * ‖g i‖) := by ring
      rw [h_eq]
      have h_holder := Real.inner_le_Lp_mul_Lq Finset.univ
        (fun i => w i ^ (1 / p.toReal) * ‖f i‖)
        (fun i => w i ^ (1 / q.toReal) * ‖g i‖) hpq_conj
      have h_norm1 : ∀ i, |w i ^ (1 / p.toReal) * ‖f i‖| = w i ^ (1 / p.toReal) * ‖f i‖ :=
        fun i => abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw i) _) (norm_nonneg _))
      have h_norm2 : ∀ i, |w i ^ (1 / q.toReal) * ‖g i‖| = w i ^ (1 / q.toReal) * ‖g i‖ :=
        fun i => abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw i) _) (norm_nonneg _))
      refine h_holder.trans ?_
      simp only [lpNorm, hp_top, hq_top, ↓reduceIte]
      have h_p_eq : (∑ i : α, (w i ^ (1 / p.toReal) * ‖f i‖) ^ p.toReal) ^ (1 / p.toReal) =
          (∑ i : α, w i * ‖f i‖ ^ p.toReal) ^ (1 / p.toReal) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) (norm_nonneg _),
          ← Real.rpow_mul (hw i), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have h_q_eq : (∑ i : α, (w i ^ (1 / q.toReal) * ‖g i‖) ^ q.toReal) ^ (1 / q.toReal) =
          (∑ i : α, w i * ‖g i‖ ^ q.toReal) ^ (1 / q.toReal) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) (norm_nonneg _),
          ← Real.rpow_mul (hw i), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      simp_rw [h_norm1, h_norm2]
      rw [h_p_eq, h_q_eq]

/-- Conjugate exponent of `q : ℝ≥0∞` (`invExp (conjExp q) = 1 - invExp q`). -/
noncomputable def conjExp (q : ℝ≥0∞) : ℝ≥0∞ :=
  if q = ⊤ then 1 else if q = 1 then ⊤ else ENNReal.ofReal (q.toReal / (q.toReal - 1))

lemma one_le_conjExp {q : ℝ≥0∞} (hq : 1 ≤ q) : 1 ≤ conjExp q := by
  unfold conjExp
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_top
  · have hq_gt : 1 < q.toReal := by
      have hq_ne : q ≠ 1 := h2
      have h1' : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono h1 hq
      exact lt_of_le_of_ne h1' (fun heq => hq_ne ((ENNReal.toReal_eq_one_iff q).mp heq.symm))
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (sub_pos.mpr hq_gt)]
    linarith

lemma invExp_add_conjExp {q : ℝ≥0∞} (hq : 1 ≤ q) : invExp q + invExp (conjExp q) = 1 := by
  unfold conjExp
  split_ifs with h1 h2
  · simp [h1, invExp_top, invExp_one]
  · simp [h2, invExp_top, invExp_one]
  · have hq_gt : 1 < q.toReal := by
      have h1' : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono h1 hq
      exact lt_of_le_of_ne h1' (fun heq => h2 ((ENNReal.toReal_eq_one_iff q).mp heq.symm))
    have hq'_pos : 0 < q.toReal / (q.toReal - 1) := div_pos (by linarith) (sub_pos.mpr hq_gt)
    have hq'_ne_top : ENNReal.ofReal (q.toReal / (q.toReal - 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [invExp, h1, hq'_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hq'_pos.le]
    field_simp [show q.toReal ≠ 0 by linarith, show q.toReal - 1 ≠ 0 by linarith]
    ring

private lemma exists_lpNorm_duality {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {h : α → ℂ} (hh : 0 < lpNorm w q h) :
    ∃ g : α → ℂ, lpNorm w (conjExp q) g ≤ 1 ∧ ‖∑ i : α, (w i : ℂ) * h i * g i‖ = lpNorm w q h := by
  classical
  by_cases hq_top : q = ⊤
  · subst hq_top
    have h_conj : conjExp ⊤ = 1 := by simp [conjExp]
    rw [h_conj]
    let S : Finset α := Finset.univ.filter fun i : α => 0 < w i
    have hS_ne : S.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      have : lpNorm w ⊤ h = 0 := by simp [lpNorm, S, h_empty]
      linarith
    obtain ⟨i₀, hi₀_mem, hi₀_sup⟩ := Finset.exists_mem_eq_sup S hS_ne (fun i => ‖h i‖₊)
    have hi₀_w : 0 < w i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_norm : ‖h i₀‖ = lpNorm w ⊤ h := by
      simpa [lpNorm, S] using congr_arg ((↑) : ℝ≥0 → ℝ) hi₀_sup.symm
    have hi₀_ne : h i₀ ≠ 0 := norm_ne_zero_iff.mp (hi₀_norm ▸ hh.ne')
    let g : α → ℂ := fun i =>
      if i = i₀ then ((w i₀ : ℂ)⁻¹ * (starRingEnd ℂ (h i₀) / (‖h i₀‖ : ℂ))) else 0
    refine ⟨g, ?_, ?_⟩
    · simp only [lpNorm, ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one, Real.rpow_one, div_one]
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [g, hi]) (fun hi => absurd (Finset.mem_univ _) hi)]
      simp only [g, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hi₀_w.le, norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hi₀_ne), mul_one]
      rw [mul_inv_cancel₀ hi₀_w.ne']
    · rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [g, hi]) (fun hi => absurd (Finset.mem_univ _) hi)]
      simp only [g, ↓reduceIte]
      have h_mul : (w i₀ : ℂ) * h i₀ * ((w i₀ : ℂ)⁻¹ * (starRingEnd ℂ (h i₀) / (‖h i₀‖ : ℂ))) =
          ((‖h i₀‖ : ℂ)) := by
        have hw_ne : (w i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi₀_w.ne'
        have hn_ne : (‖h i₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi₀_ne)
        have h_conj_mul : h i₀ * starRingEnd ℂ (h i₀) = (‖h i₀‖ : ℂ) ^ 2 := by
          rw [mul_comm, Complex.conj_mul']
        calc (w i₀ : ℂ) * h i₀ * ((w i₀ : ℂ)⁻¹ * (starRingEnd ℂ (h i₀) / (‖h i₀‖ : ℂ)))
            = ((w i₀ : ℂ) * (w i₀ : ℂ)⁻¹) * ((h i₀ * starRingEnd ℂ (h i₀)) / (‖h i₀‖ : ℂ)) := by ring
          _ = 1 * (((‖h i₀‖ : ℂ) ^ 2) / (‖h i₀‖ : ℂ)) := by rw [mul_inv_cancel₀ hw_ne, h_conj_mul]
          _ = (‖h i₀‖ : ℂ) := by field_simp [hn_ne]
      rw [h_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hi₀_norm]
  · by_cases hq_one : q = 1
    · subst hq_one
      have h_conj : conjExp 1 = ⊤ := by simp [conjExp]
      rw [h_conj]
      let g : α → ℂ := fun i => if h i = 0 then 0 else starRingEnd ℂ (h i) / (‖h i‖ : ℂ)
      refine ⟨g, ?_, ?_⟩
      · refine lpNorm_top_le zero_le_one fun i _ => ?_
        dsimp [g]
        split_ifs with hi
        · simp
        · simp [div_self (norm_ne_zero_iff.mpr hi)]
      · have h_eq : ∑ i : α, (w i : ℂ) * h i * g i = (∑ i : α, w i * ‖h i‖ : ℝ) := by
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [g]
          split_ifs with hi
          · simp [hi]
          · have hn_ne : (‖h i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
            have h_conj_mul : h i * starRingEnd ℂ (h i) = (‖h i‖ : ℂ) ^ 2 := by
              rw [mul_comm, Complex.conj_mul']
            calc (w i : ℂ) * h i * (starRingEnd ℂ (h i) / (‖h i‖ : ℂ))
                = (w i : ℂ) * ((h i * starRingEnd ℂ (h i)) / (‖h i‖ : ℂ)) := by ring
              _ = (w i : ℂ) * (((‖h i‖ : ℂ) ^ 2) / (‖h i‖ : ℂ)) := by rw [h_conj_mul]
              _ = (w i : ℂ) * (‖h i‖ : ℂ) := by field_simp [hn_ne]
        rw [h_eq, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (norm_nonneg _))]
        simp [lpNorm]
    · have hq_gt : 1 < q.toReal := by
        have h1' : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
        exact lt_of_le_of_ne h1' (fun heq => hq_one ((ENNReal.toReal_eq_one_iff q).mp heq.symm))
      have hq_pos : 0 < q.toReal := by linarith
      set M := lpNorm w q h
      have hM_eq : M ^ q.toReal = ∑ i : α, w i * ‖h i‖ ^ q.toReal := by
        dsimp [M, lpNorm]
        simp only [hq_top, ↓reduceIte]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
          mul_nonneg (hw i) (Real.rpow_nonneg (norm_nonneg _) _)),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have h_conj_ne_top : conjExp q ≠ ⊤ := by
        simp [conjExp, hq_top, hq_one, ENNReal.ofReal_ne_top]
      have h_conj_toReal : (conjExp q).toReal = q.toReal / (q.toReal - 1) := by
        simp [conjExp, hq_top, hq_one, ENNReal.toReal_ofReal (div_pos hq_pos (sub_pos.mpr hq_gt)).le]
      have hq'_pos : 0 < (conjExp q).toReal := by
        rw [h_conj_toReal]; exact div_pos hq_pos (sub_pos.mpr hq_gt)
      let g : α → ℂ := fun i =>
        if h i = 0 then 0
        else (((‖h i‖ / M) ^ (q.toReal - 1) : ℝ) : ℂ) * (starRingEnd ℂ (h i) / (‖h i‖ : ℂ))
      refine ⟨g, ?_, ?_⟩
      · simp only [lpNorm, h_conj_ne_top, ↓reduceIte]
        have h_sum_g : ∑ i : α, w i * ‖g i‖ ^ (conjExp q).toReal = 1 := by
          have h_term : ∀ i : α, w i * ‖g i‖ ^ (conjExp q).toReal =
              w i * ‖h i‖ ^ q.toReal / M ^ q.toReal := by
            intro i
            dsimp [g]
            split_ifs with hi
            · simp [hi, Real.zero_rpow hq'_pos.ne', Real.zero_rpow hq_pos.ne']
            · have h_norm_g : ‖(((‖h i‖ / M) ^ (q.toReal - 1) : ℝ) : ℂ) *
                  (starRingEnd ℂ (h i) / (‖h i‖ : ℂ))‖ = (‖h i‖ / M) ^ (q.toReal - 1) := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh.le) _),
                  norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                  div_self (norm_ne_zero_iff.mpr hi), mul_one]
              rw [h_norm_g, ← Real.rpow_mul (div_nonneg (norm_nonneg _) hh.le), h_conj_toReal,
                show (q.toReal - 1) * (q.toReal / (q.toReal - 1)) = q.toReal by
                  field_simp [show q.toReal - 1 ≠ 0 by linarith],
                Real.div_rpow (norm_nonneg _) hh.le]
              ring
          simp_rw [h_term, ← Finset.sum_div, ← hM_eq, div_self (Real.rpow_pos_of_pos hh _).ne']
        rw [h_sum_g, Real.one_rpow]
      · have h_sum_eq : ∑ i : α, (w i : ℂ) * h i * g i =
            ((∑ i : α, w i * ‖h i‖ ^ q.toReal / M ^ (q.toReal - 1) : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [g]
          split_ifs with hi
          · simp [hi, Real.zero_rpow hq_pos.ne']
          · have hn_ne : (‖h i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
            have h_conj_mul : h i * starRingEnd ℂ (h i) = (‖h i‖ : ℂ) ^ 2 := by
              rw [mul_comm, Complex.conj_mul']
            have h_rpow : (‖h i‖ / M) ^ (q.toReal - 1) * ‖h i‖ = ‖h i‖ ^ q.toReal / M ^ (q.toReal - 1) := by
              rw [Real.div_rpow (norm_nonneg _) hh.le, div_mul_eq_mul_div,
                ← Real.rpow_add_one (norm_pos_iff.mpr hi).ne']
              congr 2; ring
            calc (w i : ℂ) * h i * ((((‖h i‖ / M) ^ (q.toReal - 1) : ℝ) : ℂ) *
                    (starRingEnd ℂ (h i) / (‖h i‖ : ℂ)))
                = (w i : ℂ) * (((‖h i‖ / M) ^ (q.toReal - 1) : ℝ) : ℂ) *
                    ((h i * starRingEnd ℂ (h i)) / (‖h i‖ : ℂ)) := by ring
              _ = (w i : ℂ) * (((‖h i‖ / M) ^ (q.toReal - 1) : ℝ) : ℂ) * (‖h i‖ : ℂ) := by
                    rw [h_conj_mul]; field_simp [hn_ne]
              _ = (w i : ℂ) * ((‖h i‖ ^ q.toReal / M ^ (q.toReal - 1) : ℝ) : ℂ) := by
                    have : (((‖h i‖ / M) ^ (q.toReal - 1) : ℝ) : ℂ) * (‖h i‖ : ℂ) =
                        ((‖h i‖ ^ q.toReal / M ^ (q.toReal - 1) : ℝ) : ℂ) := by
                      norm_cast
                    rw [mul_assoc, this]
              _ = ((w i * (‖h i‖ ^ q.toReal / M ^ (q.toReal - 1)) : ℝ) : ℂ) := by
                    push_cast; rfl
              _ = ((w i * ‖h i‖ ^ q.toReal / M ^ (q.toReal - 1) : ℝ) : ℂ) := by
                    congr 1; ring
              _ = (w i : ℂ) * ((‖h i‖ ^ q.toReal : ℝ) : ℂ) / ((M ^ (q.toReal - 1) : ℝ) : ℂ) := by
                    push_cast; rfl
        rw [h_sum_eq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ =>
          div_nonneg (mul_nonneg (hw i) (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg hh.le _)),
          ← Finset.sum_div, ← hM_eq, ← Real.rpow_sub hh, sub_sub_cancel, Real.rpow_one]

end WeightedLp

section RieszThorinTheorem

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Riesz–Thorin interpolation theorem**:
for any linear map `T : (α → ℂ) →ₗ[ℂ] (β → ℂ)`, nonnegative weights `w₁ : α → ℝ` and
`w₂ : β → ℝ`, exponents `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, and `θ ∈ [0, 1]`, if
`lpNorm w₂ q₀ (T f) ≤ M₀ * lpNorm w₁ p₀ f` and `lpNorm w₂ q₁ (T f) ≤ M₁ * lpNorm w₁ p₁ f`
for all `f`, then for `pθ, qθ ≥ 1` satisfying
`invExp pθ = (1 - θ) * invExp p₀ + θ * invExp p₁` and
`invExp qθ = (1 - θ) * invExp q₀ + θ * invExp q₁`,
we have `lpNorm w₂ qθ (T f) ≤ M₀ ^ (1 - θ) * M₁ ^ θ * lpNorm w₁ pθ f`. -/
theorem riesz_thorin {w₁ : α → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i) {w₂ : β → ℝ} (hw₂ : ∀ j, 0 ≤ w₂ j)
    {p₀ p₁ q₀ q₁ pθ qθ : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    (hpθ : 1 ≤ pθ) (hqθ : 1 ≤ qθ)
    {θ M₀ M₁ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hp_interp : invExp pθ = (1 - θ) * invExp p₀ + θ * invExp p₁)
    (hq_interp : invExp qθ = (1 - θ) * invExp q₀ + θ * invExp q₁)
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ))
    (hT₀ : ∀ f, lpNorm w₂ q₀ (T f) ≤ M₀ * lpNorm w₁ p₀ f)
    (hT₁ : ∀ f, lpNorm w₂ q₁ (T f) ≤ M₁ * lpNorm w₁ p₁ f)
    (f : α → ℂ) :
    lpNorm w₂ qθ (T f) ≤ M₀ ^ (1 - θ) * M₁ ^ θ * lpNorm w₁ pθ f := by
  classical
  rcases hθ.1.eq_or_lt with rfl | hθ_pos
  · simp only [sub_zero, zero_mul, add_zero, Real.rpow_one, Real.rpow_zero, mul_one] at hp_interp hq_interp ⊢
    have hp_eq : pθ = p₀ := by
      by_cases h1 : pθ = ⊤ <;> by_cases h2 : p₀ = ⊤
      · rw [h1, h2]
      · simp [invExp, h1, h2] at hp_interp
        have : p₀.toReal > 0 := ENNReal.toReal_pos (by positivity) h2
        linarith [one_div_pos.mpr this]
      · simp [invExp, h1, h2] at hp_interp
        have : pθ.toReal > 0 := ENNReal.toReal_pos (by positivity) h1
        linarith [one_div_pos.mpr this]
      · simp [invExp, h1, h2] at hp_interp
        exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp hp_interp
    have hq_eq : qθ = q₀ := by
      by_cases h1 : qθ = ⊤ <;> by_cases h2 : q₀ = ⊤
      · rw [h1, h2]
      · simp [invExp, h1, h2] at hq_interp
        have : q₀.toReal > 0 := ENNReal.toReal_pos (by positivity) h2
        linarith [one_div_pos.mpr this]
      · simp [invExp, h1, h2] at hq_interp
        have : qθ.toReal > 0 := ENNReal.toReal_pos (by positivity) h1
        linarith [one_div_pos.mpr this]
      · simp [invExp, h1, h2] at hq_interp
        exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp hq_interp
    rw [hp_eq, hq_eq]
    exact hT₀ f
  rcases hθ.2.eq_or_lt with rfl | hθ_lt_one
  · simp only [sub_self, zero_mul, one_mul, zero_add, Real.rpow_zero, Real.rpow_one, one_mul] at hp_interp hq_interp ⊢
    have hp_eq : pθ = p₁ := by
      by_cases h1 : pθ = ⊤ <;> by_cases h2 : p₁ = ⊤
      · rw [h1, h2]
      · simp [invExp, h1, h2] at hp_interp
        have : p₁.toReal > 0 := ENNReal.toReal_pos (by positivity) h2
        linarith [one_div_pos.mpr this]
      · simp [invExp, h1, h2] at hp_interp
        have : pθ.toReal > 0 := ENNReal.toReal_pos (by positivity) h1
        linarith [one_div_pos.mpr this]
      · simp [invExp, h1, h2] at hp_interp
        exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp hp_interp
    have hq_eq : qθ = q₁ := by
      by_cases h1 : qθ = ⊤ <;> by_cases h2 : q₁ = ⊤
      · rw [h1, h2]
      · simp [invExp, h1, h2] at hq_interp
        have : q₁.toReal > 0 := ENNReal.toReal_pos (by positivity) h2
        linarith [one_div_pos.mpr this]
      · simp [invExp, h1, h2] at hq_interp
        have : qθ.toReal > 0 := ENNReal.toReal_pos (by positivity) h1
        linarith [one_div_pos.mpr this]
      · simp [invExp, h1, h2] at hq_interp
        exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp hq_interp
    rw [hp_eq, hq_eq]
    exact hT₁ f
  -- Now 0 < θ < 1
  by_cases hTf_zero : lpNorm w₂ qθ (T f) = 0
  · rw [hTf_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _))
      (lpNorm_nonneg hw₁ _ _)
  have hTf_pos : 0 < lpNorm w₂ qθ (T f) :=
    lt_of_le_of_ne (lpNorm_nonneg hw₂ _ _) (Ne.symm hTf_zero)
  by_cases hf_zero : lpNorm w₁ pθ f = 0
  · exfalso
    have hf_supp : ∀ i, 0 < w₁ i → f i = 0 := (lpNorm_eq_zero_iff hw₁ hpθ).mp hf_zero
    have hf_p₀ : lpNorm w₁ p₀ f = 0 := (lpNorm_eq_zero_iff hw₁ hp₀).mpr hf_supp
    have hTf_q₀ : lpNorm w₂ q₀ (T f) = 0 := by
      have h1 := hT₀ f
      rw [hf_p₀, mul_zero] at h1
      exact le_antisymm h1 (lpNorm_nonneg hw₂ _ _)
    have hTf_supp : ∀ j, 0 < w₂ j → (T f) j = 0 := (lpNorm_eq_zero_iff hw₂ hq₀).mp hTf_q₀
    exact hTf_zero ((lpNorm_eq_zero_iff hw₂ hqθ).mpr hTf_supp)
  have hf_pos : 0 < lpNorm w₁ pθ f :=
    lt_of_le_of_ne (lpNorm_nonneg hw₁ _ _) (Ne.symm hf_zero)
  -- Scale f to have lpNorm w₁ pθ f = 1
  suffices h_unit : ∀ u : α → ℂ, lpNorm w₁ pθ u = 1 →
      lpNorm w₂ qθ (T u) ≤ M₀ ^ (1 - θ) * M₁ ^ θ by
    let c : ℂ := ((lpNorm w₁ pθ f)⁻¹ : ℝ)
    have hc_norm : ‖c‖ = (lpNorm w₁ pθ f)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le)]
    have hu_norm : lpNorm w₁ pθ (c • f) = 1 := by
      rw [lpNorm_smul hw₁ hpθ, hc_norm, inv_mul_cancel₀ hf_pos.ne']
    have h_res := h_unit (c • f) hu_norm
    rw [map_smul, lpNorm_smul hw₂ hqθ, hc_norm, inv_mul_le_iff₀ hf_pos] at h_res
    linarith [h_res]
  intro u hu_norm
  by_cases hTu_zero : lpNorm w₂ qθ (T u) = 0
  · rw [hTu_zero]
    exact mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _)
  have hTu_pos : 0 < lpNorm w₂ qθ (T u) :=
    lt_of_le_of_ne (lpNorm_nonneg hw₂ _ _) (Ne.symm hTu_zero)
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_lpNorm_duality hw₂ hqθ hTu_pos
  rw [← hg_eq]
  -- Define the analytic family fz, gz and F(z)
  let pzInv : ℂ → ℂ := fun z => (1 - z) * (invExp p₀ : ℂ) + z * (invExp p₁ : ℂ)
  let q'zInv : ℂ → ℂ := fun z =>
    (1 - z) * (invExp (conjExp q₀) : ℂ) + z * (invExp (conjExp q₁) : ℂ)
  let fz : ℂ → α → ℂ := fun z i =>
    if pθ = ⊤ then u i
    else if u i = 0 then 0
    else ((‖u i‖ : ℂ) ^ (pθ.toReal * pzInv z)) * (u i / (‖u i‖ : ℂ))
  let gz : ℂ → β → ℂ := fun z j =>
    if conjExp qθ = ⊤ then g j
    else if g j = 0 then 0
    else ((‖g j‖ : ℂ) ^ ((conjExp qθ).toReal * q'zInv z)) * (g j / (‖g j‖ : ℂ))
  let F : ℂ → ℂ := fun z => ∑ j : β, (w₂ j : ℂ) * (T (fz z) j) * (gz z j)
  -- Expand T(fz z) j via standard basis to see F is entire and bounded on the strip!
  have hF_diff : Differentiable ℂ F := by
    have h_fz_diff : ∀ i : α, Differentiable ℂ (fun z => fz z i) := by
      intro i
      dsimp [fz]
      split_ifs with hp_top hui
      · exact differentiable_const _
      · exact differentiable_const _
      · refine Differentiable.mul_const ?_ _
        refine Differentiable.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hui)))
        exact Differentiable.const_mul (by fun_prop) _
    have h_gz_diff : ∀ j : β, Differentiable ℂ (fun z => gz z j) := by
      intro j
      dsimp [gz]
      split_ifs with hq'_top hgj
      · exact differentiable_const _
      · exact differentiable_const _
      · refine Differentiable.mul_const ?_ _
        refine Differentiable.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hgj)))
        exact Differentiable.const_mul (by fun_prop) _
    have h_T_eq : ∀ z j, T (fz z) j = ∑ i : α, fz z i * T (Pi.single i 1) j := by
      intro z j
      have h_decomp : fz z = ∑ i : α, fz z i • Pi.single i (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h_decomp, map_sum]
      simp [Finset.sum_apply, smul_eq_mul]
    have hF_eq : F = fun z => ∑ j : β, (w₂ j : ℂ) * (∑ i : α, fz z i * T (Pi.single i 1) j) * gz z j := by
      ext z; dsimp [F]; simp_rw [h_T_eq]
    rw [hF_eq]
    refine Differentiable.fun_sum fun j _ => ?_
    refine Differentiable.mul ?_ (h_gz_diff j)
    refine Differentiable.const_mul ?_ _
    exact Differentiable.fun_sum fun i _ => (h_fz_diff i).mul_const _
  have hF_bdd : BddAbove ((norm ∘ F) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    -- Boundedness on the strip: each |c ^ (r * (a + (b - a) z))| ≤ max 1 c ^ ... for 0 ≤ z.re ≤ 1
    have h_fz_bdd : ∀ i : α, ∃ C : ℝ, ∀ z ∈ HadamardThreeLines.verticalClosedStrip 0 1, ‖fz z i‖ ≤ C := by
      intro i
      dsimp [fz]
      split_ifs with hp_top hui
      · exact ⟨‖u i‖, fun _ _ => le_rfl⟩
      · exact ⟨0, fun _ _ => by simp⟩
      · refine ⟨max 1 (‖u i‖ ^ pθ.toReal), fun z hz => ?_⟩
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hui), mul_one]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hui)]
        have h_re_mem : (pzInv z).re ∈ Set.Icc (0 : ℝ) 1 := by
          have hz_re : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
          have h_eq : (pzInv z).re = (1 - z.re) * invExp p₀ + z.re * invExp p₁ := by
            simp [pzInv]
          rw [h_eq]
          refine ⟨add_nonneg (mul_nonneg (by linarith [hz_re.2]) (invExp_nonneg _))
            (mul_nonneg hz_re.1 (invExp_nonneg _)), ?_⟩
          have h0 := invExp_le_one hp₀
          have h1 := invExp_le_one hp₁
          nlinarith [hz_re.1, hz_re.2]
        have h_exp_le : (pθ.toReal * pzInv z).re ∈ Set.Icc (0 : ℝ) pθ.toReal := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact ⟨mul_nonneg ENNReal.toReal_nonneg h_re_mem.1,
            mul_le_of_le_one_right ENNReal.toReal_nonneg h_re_mem.2⟩
        rcases le_total (‖u i‖) 1 with hu1 | hu1
        · exact (Real.rpow_le_one (norm_nonneg _) hu1 h_exp_le.1).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_le hu1 h_exp_le.2).trans (le_max_right _ _)
    have h_gz_bdd : ∀ j : β, ∃ C : ℝ, ∀ z ∈ HadamardThreeLines.verticalClosedStrip 0 1, ‖gz z j‖ ≤ C := by
      intro j
      dsimp [gz]
      split_ifs with hq'_top hgj
      · exact ⟨‖g j‖, fun _ _ => le_rfl⟩
      · exact ⟨0, fun _ _ => by simp⟩
      · refine ⟨max 1 (‖g j‖ ^ (conjExp qθ).toReal), fun z hz => ?_⟩
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hgj), mul_one]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hgj)]
        have h_re_mem : (q'zInv z).re ∈ Set.Icc (0 : ℝ) 1 := by
          have hz_re : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
          have h_eq : (q'zInv z).re = (1 - z.re) * invExp (conjExp q₀) + z.re * invExp (conjExp q₁) := by
            simp [q'zInv]
          rw [h_eq]
          refine ⟨add_nonneg (mul_nonneg (by linarith [hz_re.2]) (invExp_nonneg _))
            (mul_nonneg hz_re.1 (invExp_nonneg _)), ?_⟩
          have h0 := invExp_le_one (one_le_conjExp hq₀)
          have h1 := invExp_le_one (one_le_conjExp hq₁)
          nlinarith [hz_re.1, hz_re.2]
        have h_exp_le : ((conjExp qθ).toReal * q'zInv z).re ∈ Set.Icc (0 : ℝ) (conjExp qθ).toReal := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact ⟨mul_nonneg ENNReal.toReal_nonneg h_re_mem.1,
            mul_le_of_le_one_right ENNReal.toReal_nonneg h_re_mem.2⟩
        rcases le_total (‖g j‖) 1 with hg1 | hg1
        · exact (Real.rpow_le_one (norm_nonneg _) hg1 h_exp_le.1).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_le hg1 h_exp_le.2).trans (le_max_right _ _)
    choose Cf hCf using h_fz_bdd
    choose Cg hCg using h_gz_bdd
    refine ⟨∑ j : β, ‖(w₂ j : ℂ)‖ * (∑ i : α, Cf i * ‖T (Pi.single i 1) j‖) * Cg j, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp [F]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hCg j z hz)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (le_trans (norm_nonneg _) (hCf i z hz)) (norm_nonneg _)))
    have h_decomp : fz z = ∑ i : α, fz z i • Pi.single i (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h_decomp, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hCf i z hz) (norm_nonneg _)
  -- Norm bounds on the left and right boundaries of the strip
  have h_fz_norm0 : ∀ z : ℂ, z.re = 0 → lpNorm w₁ p₀ (fz z) ≤ 1 := by
    intro z hz
    by_cases hpθ_top : pθ = ⊤
    · have hp₀_top : p₀ = ⊤ := by
        rw [hpθ_top, invExp_top] at hp_interp
        have h1 : 0 ≤ (1 - θ) * invExp p₀ := mul_nonneg (by linarith [hθ.2]) (invExp_nonneg _)
        have h2 : 0 ≤ θ * invExp p₁ := mul_nonneg hθ.1 (invExp_nonneg _)
        have h_z : invExp p₀ = 0 := by
          have : (1 - θ) * invExp p₀ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (by linarith)
        exact (invExp_eq_zero_iff hp₀).mp h_z
      subst hp₀_top
      have h_eq : fz z = u := by ext i; simp [fz, hpθ_top]
      rw [h_eq, ← hpθ_top, hu_norm]
    · have hpθ_pos : 0 < pθ.toReal := ENNReal.toReal_pos (by positivity) hpθ_top
      have h_re_pz : (pθ.toReal * pzInv z).re = pθ.toReal * invExp p₀ := by
        simp [pzInv, hz]
      by_cases hp₀_top : p₀ = ⊤
      · rw [hp₀_top]
        refine lpNorm_top_le zero_le_one fun i _ => ?_
        dsimp [fz]
        simp only [hpθ_top, ↓reduceIte]
        split_ifs with hui
        · simp
        · have h_unit_norm : ‖u i / (‖u i‖ : ℂ)‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.mpr hui)]
          rw [norm_mul, h_unit_norm, mul_one,
            Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hui), h_re_pz,
            hp₀_top, invExp_top, mul_zero, Real.rpow_zero]
      · have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos (by positivity) hp₀_top
        simp only [lpNorm, hp₀_top, ↓reduceIte]
        have h_sum_eq : ∑ i : α, w₁ i * ‖fz z i‖ ^ p₀.toReal = 1 := by
          have h_term : ∀ i : α, w₁ i * ‖fz z i‖ ^ p₀.toReal = w₁ i * ‖u i‖ ^ pθ.toReal := by
            intro i
            dsimp [fz]
            simp only [hpθ_top, ↓reduceIte]
            split_ifs with hui
            · simp [hui, Real.zero_rpow hp₀_pos.ne', Real.zero_rpow hpθ_pos.ne']
            · have h_unit_norm : ‖u i / (‖u i‖ : ℂ)‖ = 1 := by
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                  div_self (norm_ne_zero_iff.mpr hui)]
              rw [norm_mul, h_unit_norm, mul_one,
                Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hui), h_re_pz,
                ← Real.rpow_mul (norm_nonneg _)]
              simp only [invExp, hp₀_top, ↓reduceIte]
              rw [mul_assoc, one_div_mul_cancel hp₀_pos.ne', mul_one]
          simp_rw [h_term]
          have hu_eq : ∑ i : α, w₁ i * ‖u i‖ ^ pθ.toReal = 1 := by
            have h1 := hu_norm
            simp only [lpNorm, hpθ_top, ↓reduceIte] at h1
            have h2 := congr_arg (fun t => t ^ pθ.toReal) h1
            rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
              mul_nonneg (hw₁ i) (Real.rpow_nonneg (norm_nonneg _) _)),
              one_div_mul_cancel hpθ_pos.ne', Real.rpow_one, Real.one_rpow] at h2
            exact h2
          exact hu_eq
        rw [h_sum_eq, Real.one_rpow]
  have h_fz_norm1 : ∀ z : ℂ, z.re = 1 → lpNorm w₁ p₁ (fz z) ≤ 1 := by
    intro z hz
    by_cases hpθ_top : pθ = ⊤
    · have hp₁_top : p₁ = ⊤ := by
        rw [hpθ_top, invExp_top] at hp_interp
        have h1 : 0 ≤ (1 - θ) * invExp p₀ := mul_nonneg (by linarith [hθ.2]) (invExp_nonneg _)
        have h2 : 0 ≤ θ * invExp p₁ := mul_nonneg hθ.1 (invExp_nonneg _)
        have h_z : invExp p₁ = 0 := by
          have : θ * invExp p₁ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hθ_pos.ne'
        exact (invExp_eq_zero_iff hp₁).mp h_z
      subst hp₁_top
      have h_eq : fz z = u := by ext i; simp [fz, hpθ_top]
      rw [h_eq, ← hpθ_top, hu_norm]
    · have hpθ_pos : 0 < pθ.toReal := ENNReal.toReal_pos (by positivity) hpθ_top
      have h_re_pz : (pθ.toReal * pzInv z).re = pθ.toReal * invExp p₁ := by
        simp [pzInv, hz]
      by_cases hp₁_top : p₁ = ⊤
      · rw [hp₁_top]
        refine lpNorm_top_le zero_le_one fun i _ => ?_
        dsimp [fz]
        simp only [hpθ_top, ↓reduceIte]
        split_ifs with hui
        · simp
        · have h_unit_norm : ‖u i / (‖u i‖ : ℂ)‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.mpr hui)]
          rw [norm_mul, h_unit_norm, mul_one,
            Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hui), h_re_pz,
            hp₁_top, invExp_top, mul_zero, Real.rpow_zero]
      · have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos (by positivity) hp₁_top
        simp only [lpNorm, hp₁_top, ↓reduceIte]
        have h_sum_eq : ∑ i : α, w₁ i * ‖fz z i‖ ^ p₁.toReal = 1 := by
          have h_term : ∀ i : α, w₁ i * ‖fz z i‖ ^ p₁.toReal = w₁ i * ‖u i‖ ^ pθ.toReal := by
            intro i
            dsimp [fz]
            simp only [hpθ_top, ↓reduceIte]
            split_ifs with hui
            · simp [hui, Real.zero_rpow hp₁_pos.ne', Real.zero_rpow hpθ_pos.ne']
            · have h_unit_norm : ‖u i / (‖u i‖ : ℂ)‖ = 1 := by
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                  div_self (norm_ne_zero_iff.mpr hui)]
              rw [norm_mul, h_unit_norm, mul_one,
                Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hui), h_re_pz,
                ← Real.rpow_mul (norm_nonneg _)]
              simp only [invExp, hp₁_top, ↓reduceIte]
              rw [mul_assoc, one_div_mul_cancel hp₁_pos.ne', mul_one]
          simp_rw [h_term]
          have hu_eq : ∑ i : α, w₁ i * ‖u i‖ ^ pθ.toReal = 1 := by
            have h1 := hu_norm
            simp only [lpNorm, hpθ_top, ↓reduceIte] at h1
            have h2 := congr_arg (fun t => t ^ pθ.toReal) h1
            rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
              mul_nonneg (hw₁ i) (Real.rpow_nonneg (norm_nonneg _) _)),
              one_div_mul_cancel hpθ_pos.ne', Real.rpow_one, Real.one_rpow] at h2
            exact h2
          exact hu_eq
        rw [h_sum_eq, Real.one_rpow]
  have h_gz_norm0 : ∀ z : ℂ, z.re = 0 → lpNorm w₂ (conjExp q₀) (gz z) ≤ 1 := by
    intro z hz
    by_cases hq'θ_top : conjExp qθ = ⊤
    · have hq'₀_top : conjExp q₀ = ⊤ := by
        have h_conj_interp : invExp (conjExp qθ) =
            (1 - θ) * invExp (conjExp q₀) + θ * invExp (conjExp q₁) := by
          have h_cθ := invExp_add_conjExp hqθ
          have h_c0 := invExp_add_conjExp hq₀
          have h_c1 := invExp_add_conjExp hq₁
          nlinarith [hq_interp]
        rw [hq'θ_top, invExp_top] at h_conj_interp
        have h1 : 0 ≤ (1 - θ) * invExp (conjExp q₀) :=
          mul_nonneg (by linarith [hθ.2]) (invExp_nonneg _)
        have h2 : 0 ≤ θ * invExp (conjExp q₁) := mul_nonneg hθ.1 (invExp_nonneg _)
        have h_z : invExp (conjExp q₀) = 0 := by
          have : (1 - θ) * invExp (conjExp q₀) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (by linarith)
        exact (invExp_eq_zero_iff (one_le_conjExp hq₀)).mp h_z
      rw [hq'₀_top]
      have h_eq : gz z = g := by ext j; simp [gz, hq'θ_top]
      rw [h_eq, ← hq'θ_top]
      exact hg_norm
    · have hq'θ_pos : 0 < (conjExp qθ).toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_conjExp hqθ)).ne' hq'θ_top
      have h_re_qz : ((conjExp qθ).toReal * q'zInv z).re =
          (conjExp qθ).toReal * invExp (conjExp q₀) := by
        simp [q'zInv, hz]
      by_cases hq'₀_top : conjExp q₀ = ⊤
      · rw [hq'₀_top]
        refine lpNorm_top_le zero_le_one fun j _ => ?_
        dsimp [gz]
        simp only [hq'θ_top, ↓reduceIte]
        split_ifs with hgj
        · simp
        · have h_unit_norm : ‖g j / (‖g j‖ : ℂ)‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.mpr hgj)]
          rw [norm_mul, h_unit_norm, mul_one,
            Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hgj), h_re_qz,
            hq'₀_top, invExp_top, mul_zero, Real.rpow_zero]
      · have hq'₀_pos : 0 < (conjExp q₀).toReal :=
          ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_conjExp hq₀)).ne' hq'₀_top
        simp only [lpNorm, hq'₀_top, ↓reduceIte]
        have h_sum_le : ∑ j : β, w₂ j * ‖gz z j‖ ^ (conjExp q₀).toReal ≤ 1 := by
          have h_term : ∀ j : β, w₂ j * ‖gz z j‖ ^ (conjExp q₀).toReal =
              w₂ j * ‖g j‖ ^ (conjExp qθ).toReal := by
            intro j
            dsimp [gz]
            simp only [hq'θ_top, ↓reduceIte]
            split_ifs with hgj
            · simp [hgj, Real.zero_rpow hq'₀_pos.ne', Real.zero_rpow hq'θ_pos.ne']
            · have h_unit_norm : ‖g j / (‖g j‖ : ℂ)‖ = 1 := by
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                  div_self (norm_ne_zero_iff.mpr hgj)]
              rw [norm_mul, h_unit_norm, mul_one,
                Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hgj), h_re_qz,
                ← Real.rpow_mul (norm_nonneg _)]
              simp only [invExp, hq'₀_top, ↓reduceIte]
              rw [mul_assoc, one_div_mul_cancel hq'₀_pos.ne', mul_one]
          simp_rw [h_term]
          have hg_le : ∑ j : β, w₂ j * ‖g j‖ ^ (conjExp qθ).toReal ≤ 1 := by
            have h1 := hg_norm
            simp only [lpNorm, hq'θ_top, ↓reduceIte] at h1
            have h3 := Real.rpow_le_rpow
              (Real.rpow_nonneg (Finset.sum_nonneg fun j _ =>
                mul_nonneg (hw₂ j) (Real.rpow_nonneg (norm_nonneg _) _)) _)
              h1 hq'θ_pos.le
            simp only [Real.one_rpow] at h3
            rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
              mul_nonneg (hw₂ j) (Real.rpow_nonneg (norm_nonneg _) _)),
              one_div_mul_cancel hq'θ_pos.ne', Real.rpow_one] at h3
            exact h3
          exact hg_le
        exact Real.rpow_le_one (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hw₂ j) (Real.rpow_nonneg (norm_nonneg _) _)) h_sum_le (one_div_nonneg.mpr hq'₀_pos.le)
  have h_gz_norm1 : ∀ z : ℂ, z.re = 1 → lpNorm w₂ (conjExp q₁) (gz z) ≤ 1 := by
    intro z hz
    by_cases hq'θ_top : conjExp qθ = ⊤
    · have hq'₁_top : conjExp q₁ = ⊤ := by
        have h_conj_interp : invExp (conjExp qθ) =
            (1 - θ) * invExp (conjExp q₀) + θ * invExp (conjExp q₁) := by
          have h_cθ := invExp_add_conjExp hqθ
          have h_c0 := invExp_add_conjExp hq₀
          have h_c1 := invExp_add_conjExp hq₁
          nlinarith [hq_interp]
        rw [hq'θ_top, invExp_top] at h_conj_interp
        have h1 : 0 ≤ (1 - θ) * invExp (conjExp q₀) :=
          mul_nonneg (by linarith [hθ.2]) (invExp_nonneg _)
        have h2 : 0 ≤ θ * invExp (conjExp q₁) := mul_nonneg hθ.1 (invExp_nonneg _)
        have h_z : invExp (conjExp q₁) = 0 := by
          have : θ * invExp (conjExp q₁) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hθ_pos.ne'
        exact (invExp_eq_zero_iff (one_le_conjExp hq₁)).mp h_z
      rw [hq'₁_top]
      have h_eq : gz z = g := by ext j; simp [gz, hq'θ_top]
      rw [h_eq, ← hq'θ_top]
      exact hg_norm
    · have hq'θ_pos : 0 < (conjExp qθ).toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_conjExp hqθ)).ne' hq'θ_top
      have h_re_qz : ((conjExp qθ).toReal * q'zInv z).re =
          (conjExp qθ).toReal * invExp (conjExp q₁) := by
        simp [q'zInv, hz]
      by_cases hq'₁_top : conjExp q₁ = ⊤
      · rw [hq'₁_top]
        refine lpNorm_top_le zero_le_one fun j _ => ?_
        dsimp [gz]
        simp only [hq'θ_top, ↓reduceIte]
        split_ifs with hgj
        · simp
        · have h_unit_norm : ‖g j / (‖g j‖ : ℂ)‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.mpr hgj)]
          rw [norm_mul, h_unit_norm, mul_one,
            Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hgj), h_re_qz,
            hq'₁_top, invExp_top, mul_zero, Real.rpow_zero]
      · have hq'₁_pos : 0 < (conjExp q₁).toReal :=
          ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_conjExp hq₁)).ne' hq'₁_top
        simp only [lpNorm, hq'₁_top, ↓reduceIte]
        have h_sum_le : ∑ j : β, w₂ j * ‖gz z j‖ ^ (conjExp q₁).toReal ≤ 1 := by
          have h_term : ∀ j : β, w₂ j * ‖gz z j‖ ^ (conjExp q₁).toReal =
              w₂ j * ‖g j‖ ^ (conjExp qθ).toReal := by
            intro j
            dsimp [gz]
            simp only [hq'θ_top, ↓reduceIte]
            split_ifs with hgj
            · simp [hgj, Real.zero_rpow hq'₁_pos.ne', Real.zero_rpow hq'θ_pos.ne']
            · have h_unit_norm : ‖g j / (‖g j‖ : ℂ)‖ = 1 := by
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                  div_self (norm_ne_zero_iff.mpr hgj)]
              rw [norm_mul, h_unit_norm, mul_one,
                Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hgj), h_re_qz,
                ← Real.rpow_mul (norm_nonneg _)]
              simp only [invExp, hq'₁_top, ↓reduceIte]
              rw [mul_assoc, one_div_mul_cancel hq'₁_pos.ne', mul_one]
          simp_rw [h_term]
          have h1 := hg_norm
          simp only [lpNorm, hq'θ_top, ↓reduceIte] at h1
          have h3 := Real.rpow_le_rpow
            (Real.rpow_nonneg (Finset.sum_nonneg fun j _ =>
              mul_nonneg (hw₂ j) (Real.rpow_nonneg (norm_nonneg _) _)) _)
            h1 hq'θ_pos.le
          simp only [Real.one_rpow] at h3
          rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
            mul_nonneg (hw₂ j) (Real.rpow_nonneg (norm_nonneg _) _)),
            one_div_mul_cancel hq'θ_pos.ne', Real.rpow_one] at h3
          exact h3
        exact Real.rpow_le_one (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hw₂ j) (Real.rpow_nonneg (norm_nonneg _) _)) h_sum_le (one_div_nonneg.mpr hq'₁_pos.le)
  have hF_0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ M₀ := by
    intro z hz
    have h_h := holder_sum hw₂ hq₀ (one_le_conjExp hq₀) (invExp_add_conjExp hq₀) (T (fz z)) (gz z)
    refine h_h.trans ?_
    calc lpNorm w₂ q₀ (T (fz z)) * lpNorm w₂ (conjExp q₀) (gz z)
        ≤ (M₀ * lpNorm w₁ p₀ (fz z)) * 1 :=
          mul_le_mul (hT₀ (fz z)) (h_gz_norm0 z hz) (lpNorm_nonneg hw₂ _ _)
            (mul_nonneg hM₀ (lpNorm_nonneg hw₁ _ _))
      _ ≤ (M₀ * 1) * 1 := by
          gcongr; exact h_fz_norm0 z hz
      _ = M₀ := by ring
  have hF_1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ M₁ := by
    intro z hz
    have h_h := holder_sum hw₂ hq₁ (one_le_conjExp hq₁) (invExp_add_conjExp hq₁) (T (fz z)) (gz z)
    refine h_h.trans ?_
    calc lpNorm w₂ q₁ (T (fz z)) * lpNorm w₂ (conjExp q₁) (gz z)
        ≤ (M₁ * lpNorm w₁ p₁ (fz z)) * 1 :=
          mul_le_mul (hT₁ (fz z)) (h_gz_norm1 z hz) (lpNorm_nonneg hw₂ _ _)
            (mul_nonneg hM₁ (lpNorm_nonneg hw₁ _ _))
      _ ≤ (M₁ * 1) * 1 := by
          gcongr; exact h_fz_norm1 z hz
      _ = M₁ := by ring
  have h_three := hadamard_three_lines hF_diff.diffContOnCl hF_bdd hF_0 hF_1 hθ
  -- Show F θ = ∑ j, w₂ j * T u j * g j
  have h_fz_θ : fz θ = u := by
    ext i
    dsimp [fz]
    split_ifs with hp_top hui
    · rfl
    · simp [hui]
    · have hpθ_pos : 0 < pθ.toReal := ENNReal.toReal_pos (by positivity) hp_top
      have h_pz_θ : pzInv θ = (invExp pθ : ℂ) := by
        dsimp [pzInv]; rw [hp_interp]; push_cast; ring
      have h_exp_one : pθ.toReal * pzInv θ = 1 := by
        rw [h_pz_θ]
        simp only [invExp, hp_top, ↓reduceIte]
        push_cast
        field_simp [hpθ_pos.ne']
      rw [h_exp_one, Complex.cpow_one]
      have hn_ne : (‖u i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hui)
      field_simp [hn_ne]
  have h_gz_θ : gz θ = g := by
    ext j
    dsimp [gz]
    split_ifs with hq'_top hgj
    · rfl
    · simp [hgj]
    · have hq'θ_pos : 0 < (conjExp qθ).toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_conjExp hqθ)).ne' hq'_top
      have h_conj_interp : invExp (conjExp qθ) =
          (1 - θ) * invExp (conjExp q₀) + θ * invExp (conjExp q₁) := by
        have h_cθ := invExp_add_conjExp hqθ
        have h_c0 := invExp_add_conjExp hq₀
        have h_c1 := invExp_add_conjExp hq₁
        nlinarith [hq_interp]
      have h_qz_θ : q'zInv θ = (invExp (conjExp qθ) : ℂ) := by
        dsimp [q'zInv]; rw [h_conj_interp]; push_cast; ring
      have h_exp_one : (conjExp qθ).toReal * q'zInv θ = 1 := by
        rw [h_qz_θ]
        simp only [invExp, hq'_top, ↓reduceIte]
        push_cast
        field_simp [hq'θ_pos.ne']
      rw [h_exp_one, Complex.cpow_one]
      have hn_ne : (‖g j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hgj)
      field_simp [hn_ne]
  have hF_θ : F θ = ∑ j : β, (w₂ j : ℂ) * (T u j) * (g j) := by
    dsimp [F]; rw [h_fz_θ, h_gz_θ]
  rwa [← hF_θ]

end RieszThorinTheorem

end RieszThorin
