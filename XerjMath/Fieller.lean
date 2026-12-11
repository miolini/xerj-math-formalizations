/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.CharFun

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance

/-!
# Fieller's Theorem

This file formalizes **Fieller's theorem** (Xerj Math `Q5447238`, MSC 62F25):
for a bivariate normal random vector `(X, Y)` with mean `(μ_X, μ_Y)` (`μ_Y ≠ 0`,
true ratio `θ₀ = μ_X / μ_Y`) and positive-definite covariance `(v_X, v_Y, c_XY)`:

1. **Exact pivotal distribution and coverage**:
   `Z(θ₀) = (X - θ₀ * Y) / √(v_X - 2 * θ₀ * c_XY + θ₀ ^ 2 * v_Y)` follows the
   standard normal distribution `gaussianReal 0 1`, and therefore
   `P {ω | θ₀ ∈ fiellerSet (X ω) (Y ω) v_X v_Y c_XY z} = gaussianReal 0 1 (Set.Icc (-z) z)`
   for every `z ≥ 0`.
2. **Algebraic trichotomy of the Fieller confidence set**:
   `fiellerSet x y v_X v_Y c_XY z = {θ | (x - θ * y) ^ 2 ≤ z ^ 2 * (v_X - 2 * θ * c_XY + θ ^ 2 * v_Y)}`
   is a bounded closed interval `[r₁, r₂]` when `y ^ 2 > z ^ 2 * v_Y`, the complement of an
   open interval `(r₁, r₂)ᶜ` when `y ^ 2 < z ^ 2 * v_Y` and the discriminant `Δ > 0`, and
   `Set.univ` when `y ^ 2 < z ^ 2 * v_Y` and `Δ ≤ 0` (plus the boundary case `y ^ 2 = z ^ 2 * v_Y`).

## Main results

- `Fieller.fiellerSet`: the Fieller confidence set for the ratio `μ_X / μ_Y`.
- `Fieller.fiellerVar`: the quadratic variance function `v_X - 2 * θ * c_XY + θ ^ 2 * v_Y`.
- `Fieller.fiellerVar_pos`: positivity of `fiellerVar` under positive-definite covariance.
- `Fieller.fieller_pivotal_hasLaw`: `Z(θ₀)` has law `gaussianReal 0 1`.
- `Fieller.fieller_exact_coverage`: exact coverage `P {ω | θ₀ ∈ fiellerSet ...} = gaussianReal 0 1 (Icc (-z) z)`.
- `Fieller.fiellerSet_eq_Icc`: bounded closed interval when `y ^ 2 > z ^ 2 * v_Y`.
- `Fieller.fiellerSet_eq_compl_Ioo`: complement of an open interval when `y ^ 2 < z ^ 2 * v_Y` and `Δ > 0`.
- `Fieller.fiellerSet_eq_univ`: all of `ℝ` when `y ^ 2 < z ^ 2 * v_Y` and `Δ ≤ 0`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Fieller

/-! ### Auxiliary lemmas -/

private lemma quad_le_zero_iff_Icc {A B C : ℝ} (hA : 0 < A) (hΔ : 0 ≤ B ^ 2 - A * C) (θ : ℝ) :
    A * θ ^ 2 - 2 * B * θ + C ≤ 0 ↔
      θ ∈ Icc ((B - √(B ^ 2 - A * C)) / A) ((B + √(B ^ 2 - A * C)) / A) := by
  have hsq : A * θ ^ 2 - 2 * B * θ + C = A * ((θ - B / A) ^ 2 - (√(B ^ 2 - A * C) / A) ^ 2) := by
    rw [div_pow, Real.sq_sqrt hΔ]
    field_simp
    ring
  rw [hsq, mul_nonpos_iff]
  have hnot : ¬ (A ≤ 0 ∧ 0 ≤ (θ - B / A) ^ 2 - (√(B ^ 2 - A * C) / A) ^ 2) := by
    intro h; linarith [h.1]
  simp only [hnot, or_false, hA.le, true_and, sub_nonpos]
  rw [sq_le_sq, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hA.le), abs_le, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
    linarith [show (B - √(B ^ 2 - A * C)) / A = B / A - √(B ^ 2 - A * C) / A by ring,
              show (B + √(B ^ 2 - A * C)) / A = B / A + √(B ^ 2 - A * C) / A by ring]

private lemma quad_le_zero_iff_compl_Ioo {A B C : ℝ} (hA : A < 0) (hΔ : 0 < B ^ 2 - A * C) (θ : ℝ) :
    A * θ ^ 2 - 2 * B * θ + C ≤ 0 ↔
      θ ∈ (Ioo ((B + √(B ^ 2 - A * C)) / A) ((B - √(B ^ 2 - A * C)) / A))ᶜ := by
  have hA' : 0 < -A := neg_pos.mpr hA
  have hsq : A * θ ^ 2 - 2 * B * θ + C =
      -((-A) * ((θ - B / A) ^ 2 - (√(B ^ 2 - A * C) / (-A)) ^ 2)) := by
    rw [div_pow, Real.sq_sqrt hΔ.le, neg_sq]
    field_simp [hA.ne]
    ring
  rw [hsq, neg_nonpos, mul_nonneg_iff]
  have hnot : ¬ (-A ≤ 0 ∧ (θ - B / A) ^ 2 - (√(B ^ 2 - A * C) / (-A)) ^ 2 ≤ 0) := by
    intro h; linarith [h.1]
  simp only [hnot, or_false, hA'.le, true_and, sub_nonneg]
  rw [sq_le_sq, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hA'.le), le_abs', mem_compl_iff,
    mem_Ioo, not_and_or, not_lt, not_lt]
  have hr1 : (B + √(B ^ 2 - A * C)) / A = B / A - √(B ^ 2 - A * C) / (-A) := by
    field_simp; ring
  have hr2 : (B - √(B ^ 2 - A * C)) / A = B / A + √(B ^ 2 - A * C) / (-A) := by
    field_simp; ring
  rw [hr1, hr2]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

private lemma quad_le_zero_of_neg_disc_nonpos {A B C : ℝ} (hA : A < 0) (hΔ : B ^ 2 - A * C ≤ 0)
    (θ : ℝ) :
    A * θ ^ 2 - 2 * B * θ + C ≤ 0 := by
  have hA' : 0 < -A := neg_pos.mpr hA
  have hsq : A * θ ^ 2 - 2 * B * θ + C = -((-A) * (θ - B / A) ^ 2 + (B ^ 2 - A * C) / A) := by
    field_simp [hA.ne]
    ring
  rw [hsq, neg_nonpos]
  have h1 : 0 ≤ (-A) * (θ - B / A) ^ 2 := mul_nonneg hA'.le (sq_nonneg _)
  have h2 : 0 ≤ (B ^ 2 - A * C) / A := div_nonneg_of_nonpos hΔ hA.le
  linarith

/-! ### Public definitions and theorems -/

public section

/-- Variance of `X - θ * Y` when `Var(X) = v_X`, `Var(Y) = v_Y`, and `Cov(X, Y) = c_XY`. -/
def fiellerVar (v_X v_Y c_XY θ : ℝ) : ℝ :=
  v_X - 2 * θ * c_XY + θ ^ 2 * v_Y

/-- The Fieller confidence set for `θ₀ = μ_X / μ_Y` at critical value `z ≥ 0`:
`{θ : ℝ | (x - θ * y) ^ 2 ≤ z ^ 2 * (v_X - 2 * θ * c_XY + θ ^ 2 * v_Y)}`. -/
def fiellerSet (x y v_X v_Y c_XY z : ℝ) : Set ℝ :=
  {θ : ℝ | (x - θ * y) ^ 2 ≤ z ^ 2 * fiellerVar v_X v_Y c_XY θ}

/-- Under positive-definite covariance (`v_Y > 0` and `v_X * v_Y - c_XY ^ 2 > 0`),
`fiellerVar v_X v_Y c_XY θ > 0` for all `θ : ℝ`. -/
theorem fiellerVar_pos {v_X v_Y c_XY : ℝ} (hvY : 0 < v_Y) (hdet : 0 < v_X * v_Y - c_XY ^ 2)
    (θ : ℝ) :
    0 < fiellerVar v_X v_Y c_XY θ := by
  dsimp [fiellerVar]
  have hsq : v_X - 2 * θ * c_XY + θ ^ 2 * v_Y =
      (v_X * v_Y - c_XY ^ 2) / v_Y + v_Y * (θ - c_XY / v_Y) ^ 2 := by
    field_simp
    ring
  rw [hsq]
  have h1 : 0 < (v_X * v_Y - c_XY ^ 2) / v_Y := div_pos hdet hvY
  have h2 : 0 ≤ v_Y * (θ - c_XY / v_Y) ^ 2 := mul_nonneg hvY.le (sq_nonneg _)
  linarith

/-- **Fieller's pivotal theorem**: if `(X, Y)` has a jointly Gaussian distribution on `ℝ × ℝ`
with means `μ_X, μ_Y` (`μ_Y ≠ 0`, `θ₀ = μ_X / μ_Y`), variances `v_X, v_Y > 0`, and covariance
`c_XY` (`v_X * v_Y - c_XY ^ 2 > 0`), then the standardized pivot
`Z(θ₀) = (X - θ₀ * Y) / √(fiellerVar v_X v_Y c_XY θ₀)` has standard normal law
`gaussianReal 0 1`. -/
theorem fieller_pivotal_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X Y : Ω → ℝ}
    (hXY_meas : Measurable (fun ω => (X ω, Y ω)))
    (hXY_gauss : IsGaussian (P.map (fun ω => (X ω, Y ω))))
    {μ_X μ_Y v_X v_Y c_XY : ℝ}
    (hμX : ∫ ω, X ω ∂P = μ_X)
    (hμY : ∫ ω, Y ω ∂P = μ_Y)
    (hμY_ne : μ_Y ≠ 0)
    (hvX : Var[X; P] = v_X)
    (hvY : Var[Y; P] = v_Y)
    (hcXY : cov[X, Y; P] = c_XY)
    (hvY_pos : 0 < v_Y)
    (hdet : 0 < v_X * v_Y - c_XY ^ 2) :
    let θ₀ : ℝ := μ_X / μ_Y
    let σ : ℝ := √(fiellerVar v_X v_Y c_XY θ₀)
    HasLaw (fun ω => (X ω - θ₀ * Y ω) / σ) (gaussianReal 0 1) P := by
  intro θ₀ σ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (fiellerVar_pos hvY_pos hdet θ₀)
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ - θ₀ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_apply : ∀ p : ℝ × ℝ, L p = p.1 - θ₀ * p.2 := fun p => by simp [L]
  have hL_gauss := hXY_gauss.map_eq_gaussianReal L
  have hmap_comp : (P.map (fun ω => (X ω, Y ω))).map L = P.map (fun ω => X ω - θ₀ * Y ω) := by
    rw [Measure.map_map L.continuous.measurable hXY_meas]
    congr 1
  rw [hmap_comp] at hL_gauss
  have hX_mem : MemLp X 2 P := by
    have h1 : MemLp (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (P.map (fun ω => (X ω, Y ω))) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff h1.aestronglyMeasurable hXY_meas.aemeasurable).mp h1
  have hY_mem : MemLp Y 2 P := by
    have h1 : MemLp (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (P.map (fun ω => (X ω, Y ω))) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff h1.aestronglyMeasurable hXY_meas.aemeasurable).mp h1
  have hX_int : Integrable X P := hX_mem.integrable one_le_two
  have hY_int : Integrable Y P := hY_mem.integrable one_le_two
  have hmean : ∫ p, L p ∂(P.map (fun ω => (X ω, Y ω))) = 0 := by
    rw [integral_map hXY_meas.aemeasurable (L.continuous.aestronglyMeasurable)]
    simp_rw [hL_apply]
    rw [integral_sub hX_int (hY_int.const_mul θ₀), integral_const_mul, hμX, hμY]
    dsimp [θ₀]
    field_simp
    ring
  have hvar : Var[L; P.map (fun ω => (X ω, Y ω))] = fiellerVar v_X v_Y c_XY θ₀ := by
    rw [variance_map L.continuous.aemeasurable hXY_meas.aemeasurable]
    have heq : ⇑L ∘ (fun ω => (X ω, Y ω)) = X + fun ω => (-θ₀) * Y ω := by
      ext ω; rw [Pi.add_apply, Function.comp_apply, hL_apply]; ring
    rw [heq, variance_add hX_mem (hY_mem.const_mul (-θ₀)),
      variance_const_mul, covariance_const_mul_right]
    rw [hvX, hvY, hcXY]
    dsimp [fiellerVar]
    ring
  have hvar_nn : (Var[L; P.map (fun ω => (X ω, Y ω))]).toNNReal = ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [hvar]
    ext
    simp [σ, Real.sq_sqrt (fiellerVar_pos hvY_pos hdet θ₀).le,
      max_eq_left (fiellerVar_pos hvY_pos hdet θ₀).le]
    rfl
  rw [hmean, hvar_nn] at hL_gauss
  have hLaw_diff : HasLaw (fun ω => X ω - θ₀ * Y ω) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P :=
    ⟨(hX_int.sub (hY_int.const_mul θ₀)).aemeasurable, hL_gauss⟩
  have hLaw_scaled := gaussianReal_const_mul hLaw_diff σ⁻¹
  have hfun : (fun ω => σ⁻¹ * (X ω - θ₀ * Y ω)) = fun ω => (X ω - θ₀ * Y ω) / σ := by
    ext ω; ring
  rw [hfun] at hLaw_scaled
  convert hLaw_scaled using 2
  · simp
  · ext
    change (1 : ℝ) = (σ⁻¹ ^ 2) * (σ ^ 2)
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]

/-- **Fieller's exact coverage theorem**: under the hypotheses of `fieller_pivotal_hasLaw`,
for every `z ≥ 0`,
`P {ω | μ_X / μ_Y ∈ fiellerSet (X ω) (Y ω) v_X v_Y c_XY z} = gaussianReal 0 1 (Icc (-z) z)`. -/
theorem fieller_exact_coverage {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X Y : Ω → ℝ}
    (hXY_meas : Measurable (fun ω => (X ω, Y ω)))
    (hXY_gauss : IsGaussian (P.map (fun ω => (X ω, Y ω))))
    {μ_X μ_Y v_X v_Y c_XY : ℝ}
    (hμX : ∫ ω, X ω ∂P = μ_X)
    (hμY : ∫ ω, Y ω ∂P = μ_Y)
    (hμY_ne : μ_Y ≠ 0)
    (hvX : Var[X; P] = v_X)
    (hvY : Var[Y; P] = v_Y)
    (hcXY : cov[X, Y; P] = c_XY)
    (hvY_pos : 0 < v_Y)
    (hdet : 0 < v_X * v_Y - c_XY ^ 2)
    {z : ℝ} (hz : 0 ≤ z) :
    P {ω | μ_X / μ_Y ∈ fiellerSet (X ω) (Y ω) v_X v_Y c_XY z} =
      gaussianReal 0 1 (Icc (-z) z) := by
  set θ₀ : ℝ := μ_X / μ_Y
  set σ : ℝ := √(fiellerVar v_X v_Y c_XY θ₀)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (fiellerVar_pos hvY_pos hdet θ₀)
  have hLaw := fieller_pivotal_hasLaw hXY_meas hXY_gauss hμX hμY hμY_ne hvX hvY hcXY hvY_pos hdet
  have hset : {ω | θ₀ ∈ fiellerSet (X ω) (Y ω) v_X v_Y c_XY z} =
      (fun ω => (X ω - θ₀ * Y ω) / σ) ⁻¹' Icc (-z) z := by
    ext ω
    simp only [fiellerSet, mem_ofPred_eq, mem_preimage, mem_Icc]
    have hσ2 : σ ^ 2 = fiellerVar v_X v_Y c_XY θ₀ :=
      Real.sq_sqrt (fiellerVar_pos hvY_pos hdet θ₀).le
    rw [← abs_le, abs_div, abs_of_pos hσ_pos, div_le_iff₀ hσ_pos]
    constructor
    · intro h
      have hsq : |X ω - θ₀ * Y ω| ^ 2 ≤ (z * σ) ^ 2 := by
        rw [sq_abs, mul_pow, hσ2]
        exact h
      exact le_of_sq_le_sq hsq (mul_nonneg hz hσ_pos.le)
    · intro h
      have hsq : |X ω - θ₀ * Y ω| ^ 2 ≤ (z * σ) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (X ω - θ₀ * Y ω)]) h
      rwa [sq_abs, mul_pow, hσ2] at hsq
  have hmZ : Measurable (fun ω => (X ω - θ₀ * Y ω) / σ) :=
    (hXY_meas.fst.sub (hXY_meas.snd.const_mul θ₀)).div_const σ
  rw [hset, ← Measure.map_apply hmZ measurableSet_Icc, hLaw.map_eq]

/-- **Fieller's algebraic trichotomy (Case 1: bounded closed interval)**:
when `y ^ 2 > z ^ 2 * v_Y` (`v_Y > 0`, `v_X * v_Y - c_XY ^ 2 > 0`), `fiellerSet` is a
bounded closed interval `[r₁, r₂]`. -/
theorem fiellerSet_eq_Icc {x y v_X v_Y c_XY z : ℝ}
    (hvY : 0 < v_Y) (hdet : 0 < v_X * v_Y - c_XY ^ 2)
    (hA : z ^ 2 * v_Y < y ^ 2) :
    let A : ℝ := y ^ 2 - z ^ 2 * v_Y
    let B : ℝ := x * y - z ^ 2 * c_XY
    let C : ℝ := x ^ 2 - z ^ 2 * v_X
    let Δ : ℝ := B ^ 2 - A * C
    0 ≤ Δ ∧ fiellerSet x y v_X v_Y c_XY z = Icc ((B - √Δ) / A) ((B + √Δ) / A) := by
  intro A B C Δ
  have hA_pos : 0 < A := sub_pos.mpr hA
  have hy_ne : y ≠ 0 := by
    intro h0
    subst h0
    have : 0 ≤ z ^ 2 * v_Y := mul_nonneg (sq_nonneg _) hvY.le
    linarith
  have hΔ_nonneg : 0 ≤ Δ := by
    have hval : A * (x / y) ^ 2 - 2 * B * (x / y) + C ≤ 0 := by
      have hvar : 0 < fiellerVar v_X v_Y c_XY (x / y) := fiellerVar_pos hvY hdet (x / y)
      have h1 : (x - (x / y) * y) ^ 2 ≤ z ^ 2 * fiellerVar v_X v_Y c_XY (x / y) := by
        rw [div_mul_cancel₀ _ hy_ne, sub_self, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg _) hvar.le
      have heq : (x - (x / y) * y) ^ 2 - z ^ 2 * fiellerVar v_X v_Y c_XY (x / y) =
          A * (x / y) ^ 2 - 2 * B * (x / y) + C := by
        dsimp [fiellerVar, A, B, C]; ring
      linarith
    have hsq : A * (x / y) ^ 2 - 2 * B * (x / y) + C =
        A * (x / y - B / A) ^ 2 - Δ / A := by
      dsimp [Δ]; field_simp; ring
    rw [hsq] at hval
    have h1 : 0 ≤ A * (x / y - B / A) ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
    have h2 : 0 ≤ Δ / A := by linarith
    exact (div_nonneg_iff.mp h2).elim (fun h => h.1) (fun h => by linarith)
  refine ⟨hΔ_nonneg, ?_⟩
  ext θ
  simp only [fiellerSet, mem_ofPred_eq]
  have heq : (x - θ * y) ^ 2 ≤ z ^ 2 * fiellerVar v_X v_Y c_XY θ ↔
      A * θ ^ 2 - 2 * B * θ + C ≤ 0 := by
    have hsub : (x - θ * y) ^ 2 - z ^ 2 * fiellerVar v_X v_Y c_XY θ =
        A * θ ^ 2 - 2 * B * θ + C := by
      dsimp [fiellerVar, A, B, C]; ring
    constructor <;> intro h <;> linarith
  rw [heq]
  exact quad_le_zero_iff_Icc hA_pos hΔ_nonneg θ

/-- **Fieller's algebraic trichotomy (Case 2: complement of an open interval)**:
when `y ^ 2 < z ^ 2 * v_Y` and the discriminant `Δ = B ^ 2 - A * C > 0`, `fiellerSet` is
the complement of the open interval `((B + √Δ) / A, (B - √Δ) / A)` (two rays). -/
theorem fiellerSet_eq_compl_Ioo {x y v_X v_Y c_XY z : ℝ}
    (hA : y ^ 2 < z ^ 2 * v_Y)
    (hΔ : 0 < (x * y - z ^ 2 * c_XY) ^ 2 - (y ^ 2 - z ^ 2 * v_Y) * (x ^ 2 - z ^ 2 * v_X)) :
    let A : ℝ := y ^ 2 - z ^ 2 * v_Y
    let B : ℝ := x * y - z ^ 2 * c_XY
    let C : ℝ := x ^ 2 - z ^ 2 * v_X
    let Δ : ℝ := B ^ 2 - A * C
    fiellerSet x y v_X v_Y c_XY z = (Ioo ((B + √Δ) / A) ((B - √Δ) / A))ᶜ := by
  intro A B C Δ
  have hA_neg : A < 0 := sub_neg.mpr hA
  ext θ
  simp only [fiellerSet, mem_ofPred_eq]
  have heq : (x - θ * y) ^ 2 ≤ z ^ 2 * fiellerVar v_X v_Y c_XY θ ↔
      A * θ ^ 2 - 2 * B * θ + C ≤ 0 := by
    have hsub : (x - θ * y) ^ 2 - z ^ 2 * fiellerVar v_X v_Y c_XY θ =
        A * θ ^ 2 - 2 * B * θ + C := by
      dsimp [fiellerVar, A, B, C]; ring
    constructor <;> intro h <;> linarith
  rw [heq]
  exact quad_le_zero_iff_compl_Ioo hA_neg hΔ θ

/-- **Fieller's algebraic trichotomy (Case 3: all of `ℝ`)**:
when `y ^ 2 < z ^ 2 * v_Y` and the discriminant `Δ = B ^ 2 - A * C ≤ 0`,
`fiellerSet = Set.univ`. -/
theorem fiellerSet_eq_univ {x y v_X v_Y c_XY z : ℝ}
    (hA : y ^ 2 < z ^ 2 * v_Y)
    (hΔ : (x * y - z ^ 2 * c_XY) ^ 2 - (y ^ 2 - z ^ 2 * v_Y) * (x ^ 2 - z ^ 2 * v_X) ≤ 0) :
    fiellerSet x y v_X v_Y c_XY z = univ := by
  have hA_neg : y ^ 2 - z ^ 2 * v_Y < 0 := sub_neg.mpr hA
  ext θ
  simp only [fiellerSet, mem_ofPred_eq, mem_univ, iff_true]
  have hsub : (x - θ * y) ^ 2 - z ^ 2 * fiellerVar v_X v_Y c_XY θ =
      (y ^ 2 - z ^ 2 * v_Y) * θ ^ 2 - 2 * (x * y - z ^ 2 * c_XY) * θ + (x ^ 2 - z ^ 2 * v_X) := by
    dsimp [fiellerVar]; ring
  linarith [quad_le_zero_of_neg_disc_nonpos hA_neg hΔ θ]

end

end Fieller
