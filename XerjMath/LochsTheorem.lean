module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Lochs's Theorem

This file formalizes Lochs's theorem (`Q1576235`) in metric continued fraction theory:
for any irrational `x ∈ (0, 1)` satisfying Lévy's constant
`lim_{m→∞} (1/m) log q_m(x) = π² / (12 log 2)`, the number `m(n, x)` of continued fraction
digits of `x` determined by the first `n` decimal digits of `x` satisfies
`lim_{n→∞} m(n, x) / n = 6 log 2 log 10 / π²`.

We also deduce the Lebesgue almost-everywhere statement on `(0, 1)` from the a.e. Lévy
constant hypothesis.

## Main statements

* `LochsTheorem.cfDigit`, `LochsTheorem.cfNum`, `LochsTheorem.cfDen`: Gauss-map partial
  quotients and continuants for `x ∈ (0, 1)`.
* `LochsTheorem.decimalInterval`, `LochsTheorem.cfCylinder`, `LochsTheorem.lochsCount`:
  the `n`-th decimal interval, `m`-th continued fraction cylinder, and `m(n, x)`.
* `LochsTheorem.lochs_theorem_of_levy`: pointwise Lochs's theorem from Lévy's constant.
* `LochsTheorem.lochs_theorem`: almost-everywhere Lochs's theorem on `(0, 1)`.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped BigOperators

namespace LochsTheorem

/-- The `k`-th Gauss-map remainder of `x : ℝ`, defined by `r₀(x) = x` and
`r_{k+1}(x) = fract(1 / r_k(x))` (with `0` if `r_k(x) = 0`). -/
noncomputable def cfRem (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => if cfRem x k = 0 then 0 else Int.fract (1 / cfRem x k)

/-- The `k`-th partial quotient `a_k(x)` for `k ≥ 1` (`a_0(x) = 0`), defined by
`a_{k+1}(x) = ⌊1 / r_k(x)⌋₊`. -/
noncomputable def cfDigit (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if cfRem x k = 0 then 0 else ⌊1 / cfRem x k⌋₊

/-- The `m`-th continuant numerator pair `(p_{m-1}, p_m)`. -/
noncomputable def cfNumPair (x : ℝ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m + 1 =>
    let (pPrev, pCurr) := cfNumPair x m
    (pCurr, cfDigit x (m + 1) * pCurr + pPrev)

/-- The `m`-th continuant denominator pair `(q_{m-1}, q_m)`. -/
noncomputable def cfDenPair (x : ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | m + 1 =>
    let (qPrev, qCurr) := cfDenPair x m
    (qCurr, cfDigit x (m + 1) * qCurr + qPrev)

/-- The `m`-th continuant numerator `p_m(x)`. -/
noncomputable def cfNum (x : ℝ) (m : ℕ) : ℕ := (cfNumPair x m).2

/-- The `m`-th continuant denominator `q_m(x)`. -/
noncomputable def cfDen (x : ℝ) (m : ℕ) : ℕ := (cfDenPair x m).2

/-- The `n`-th decimal interval `[⌊10^n x⌋ / 10^n, (⌊10^n x⌋ + 1) / 10^n)`. -/
noncomputable def decimalInterval (x : ℝ) (n : ℕ) : Set ℝ :=
  Set.Ico ((⌊(10 : ℝ) ^ n * x⌋ : ℝ) / 10 ^ n) (((⌊(10 : ℝ) ^ n * x⌋ : ℝ) + 1) / 10 ^ n)

/-- The `m`-th continued fraction cylinder of `x`: all `y ∈ (0, 1)` sharing the first `m`
partial quotients with `x`. -/
def cfCylinder (x : ℝ) (m : ℕ) : Set ℝ :=
  { y : ℝ | y ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ k, 1 ≤ k → k ≤ m → cfDigit y k = cfDigit x k }

/-- The number `m(n, x)` of continued fraction digits determined by the first `n` decimal
digits of `x`. -/
noncomputable def lochsCount (x : ℝ) (n : ℕ) : ℕ :=
  sSup { m : ℕ | decimalInterval x n ⊆ cfCylinder x m }

section ContinuantBasics

private lemma cfRem_shift (x : ℝ) (k : ℕ) : cfRem (cfRem x 1) k = cfRem x (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cfRem, ih]
    rfl

private lemma cfDigit_shift (x : ℝ) (k : ℕ) : cfDigit (cfRem x 1) (k + 1) = cfDigit x (k + 2) := by
  simp only [cfDigit, cfRem_shift]

private lemma cfRem_mem_Ioo_of_irrational {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) : ∀ k : ℕ, cfRem x k ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational (cfRem x k)
  | 0 => ⟨hx, hx_irr⟩
  | k + 1 => by
    obtain ⟨⟨hk0, hk1⟩, hk_irr⟩ := cfRem_mem_Ioo_of_irrational hx hx_irr k
    have h_ne : cfRem x k ≠ 0 := hk0.ne'
    have h_inv_irr : Irrational (1 / cfRem x k) := by
      intro ⟨q, hq⟩
      have hq0 : q ≠ 0 := by
        intro h0
        rw [h0, Rat.cast_zero, one_div] at hq
        exact h_ne (inv_eq_zero.mp hq.symm)
      apply hk_irr
      refine ⟨q⁻¹, ?_⟩
      push_cast
      rw [hq, one_div, inv_inv]
    have h_fract_irr : Irrational (Int.fract (1 / cfRem x k)) := by
      intro ⟨q, hq⟩
      apply h_inv_irr
      refine ⟨q + ⌊1 / cfRem x k⌋, ?_⟩
      push_cast
      rw [hq, Int.fract, sub_add_cancel]
    have h_fract_ne : Int.fract (1 / cfRem x k) ≠ 0 := by
      intro h0
      exact h_fract_irr ⟨0, by simpa using h0.symm⟩
    have h_fract_pos : 0 < Int.fract (1 / cfRem x k) :=
      lt_of_le_of_ne (Int.fract_nonneg _) h_fract_ne.symm
    have h_fract_lt : Int.fract (1 / cfRem x k) < 1 := Int.fract_lt_one _
    simp only [cfRem, h_ne, ↓reduceIte]
    exact ⟨⟨h_fract_pos, h_fract_lt⟩, h_fract_irr⟩

private lemma cfDigit_pos_of_irrational {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) (k : ℕ) : 1 ≤ cfDigit x (k + 1) := by
  obtain ⟨⟨hk0, hk1⟩, _⟩ := cfRem_mem_Ioo_of_irrational hx hx_irr k
  have h_inv_gt : 1 < 1 / cfRem x k := (one_lt_div hk0).mpr hk1
  have h_le : 1 ≤ ⌊1 / cfRem x k⌋₊ := Nat.le_floor (by exact_mod_cast h_inv_gt.le)
  simpa [cfDigit, hk0.ne'] using h_le

private lemma natFloor_cast_eq_intFloor {z : ℝ} (hz : 0 ≤ z) : (⌊z⌋₊ : ℝ) = (⌊z⌋ : ℝ) := by
  have h1 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz
  have h2 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
  have h3 : ⌊z⌋ = (⌊z⌋₊ : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  exact_mod_cast h3.symm

private lemma cfRem_eq_inv_add {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) (k : ℕ) :
    cfRem x k = 1 / ((cfDigit x (k + 1) : ℝ) + cfRem x (k + 1)) := by
  obtain ⟨⟨hk0, _⟩, _⟩ := cfRem_mem_Ioo_of_irrational hx hx_irr k
  have h_inv_pos : 0 < 1 / cfRem x k := one_div_pos.mpr hk0
  have h_rem : cfRem x (k + 1) = Int.fract (1 / cfRem x k) := by
    simp only [cfRem, hk0.ne', ↓reduceIte]
  have h_dig : (cfDigit x (k + 1) : ℝ) = (⌊1 / cfRem x k⌋ : ℝ) := by
    simp only [cfDigit, hk0.ne', ↓reduceIte, natFloor_cast_eq_intFloor h_inv_pos.le]
  rw [h_rem, h_dig, Int.fract, add_sub_cancel, one_div_one_div]

private lemma cfRem_eq_inv_add_of_pos {y : ℝ} (hy_pos : 0 < y) (_hy_lt : y < 1) (k : ℕ)
    (hrem_ne : cfRem y k ≠ 0) :
    cfRem y k = 1 / ((cfDigit y (k + 1) : ℝ) + cfRem y (k + 1)) := by
  have hrem_pos : 0 < cfRem y k := by
    cases k with
    | zero => exact hy_pos
    | succ k =>
      simp only [cfRem] at hrem_ne ⊢
      split_ifs at hrem_ne ⊢ with h
      · exact (hrem_ne rfl).elim
      · exact lt_of_le_of_ne (Int.fract_nonneg _) hrem_ne.symm
  have h_inv_pos : 0 < 1 / cfRem y k := one_div_pos.mpr hrem_pos
  have h_rem : cfRem y (k + 1) = Int.fract (1 / cfRem y k) := by
    simp only [cfRem, hrem_ne, ↓reduceIte]
  have h_dig : (cfDigit y (k + 1) : ℝ) = (⌊1 / cfRem y k⌋ : ℝ) := by
    simp only [cfDigit, hrem_ne, ↓reduceIte, natFloor_cast_eq_intFloor h_inv_pos.le]
  rw [h_rem, h_dig, Int.fract, add_sub_cancel, one_div_one_div]

private lemma cfDen_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x) :
    ∀ m : ℕ, 1 ≤ cfDen x m
  | 0 => by simp [cfDen, cfDenPair]
  | m + 1 => by
    have ih := cfDen_pos hx hx_irr m
    have hd := cfDigit_pos_of_irrational hx hx_irr m
    change 1 ≤ cfDigit x (m + 1) * (cfDenPair x m).2 + (cfDenPair x m).1
    have h1 : 1 ≤ cfDigit x (m + 1) * (cfDenPair x m).2 := Nat.mul_pos hd ih
    omega

private lemma cfDen_mono {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (m : ℕ) : cfDen x m ≤ cfDen x (m + 1) := by
  have hd := cfDigit_pos_of_irrational hx hx_irr m
  change (cfDenPair x m).2 ≤ cfDigit x (m + 1) * (cfDenPair x m).2 + (cfDenPair x m).1
  nlinarith

private lemma cfDen_le_of_le {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    {m n : ℕ} (hmn : m ≤ n) : cfDen x m ≤ cfDen x n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (cfDen_mono hx hx_irr _)

private lemma cfDen_prev_le {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x) :
    ∀ m : ℕ, (cfDenPair x m).1 ≤ (cfDenPair x m).2
  | 0 => by simp [cfDenPair]
  | m + 1 => by
    have hd := cfDigit_pos_of_irrational hx hx_irr m
    change (cfDenPair x m).2 ≤ cfDigit x (m + 1) * (cfDenPair x m).2 + (cfDenPair x m).1
    nlinarith

private lemma cf_det (x : ℝ) : ∀ m : ℕ,
    ((cfNumPair x m).2 : ℤ) * ((cfDenPair x m).1 : ℤ) -
      ((cfNumPair x m).1 : ℤ) * ((cfDenPair x m).2 : ℤ) = (-1 : ℤ) ^ (m + 1)
  | 0 => by simp [cfNumPair, cfDenPair]
  | m + 1 => by
    have ih := cf_det x m
    simp only [cfNumPair, cfDenPair]
    push_cast
    rw [pow_succ]
    linear_combination -ih

private noncomputable def cfMob (x : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (((cfNumPair x m).2 : ℝ) + t * ((cfNumPair x m).1 : ℝ)) /
    (((cfDenPair x m).2 : ℝ) + t * ((cfDenPair x m).1 : ℝ))

private lemma cfMob_zero (x : ℝ) (m : ℕ) :
    cfMob x m 0 = (cfNum x m : ℝ) / (cfDen x m : ℝ) := by
  simp [cfMob, cfNum, cfDen]

private lemma cfMob_one (x : ℝ) (m : ℕ) :
    cfMob x m 1 = ((cfNum x m : ℝ) + ((cfNumPair x m).1 : ℝ)) /
      ((cfDen x m : ℝ) + ((cfDenPair x m).1 : ℝ)) := by
  simp [cfMob, cfNum, cfDen]

private lemma cfMob_den_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < ((cfDenPair x m).2 : ℝ) + t * ((cfDenPair x m).1 : ℝ) := by
  have hq : (1 : ℝ) ≤ (cfDenPair x m).2 := by exact_mod_cast cfDen_pos hx hx_irr m
  have hq1 : 0 ≤ t * ((cfDenPair x m).1 : ℝ) := by positivity
  linarith

private lemma cfMob_sub {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (m : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    cfMob x m t₁ - cfMob x m t₂ =
      (-1 : ℝ) ^ m * (t₁ - t₂) /
        ((((cfDenPair x m).2 : ℝ) + t₁ * ((cfDenPair x m).1 : ℝ)) *
          (((cfDenPair x m).2 : ℝ) + t₂ * ((cfDenPair x m).1 : ℝ))) := by
  have hd1 := (cfMob_den_pos hx hx_irr m ht₁).ne'
  have hd2 := (cfMob_den_pos hx hx_irr m ht₂).ne'
  have hdet : ((cfNumPair x m).2 : ℝ) * ((cfDenPair x m).1 : ℝ) -
      ((cfNumPair x m).1 : ℝ) * ((cfDenPair x m).2 : ℝ) = (-1 : ℝ) ^ (m + 1) := by
    exact_mod_cast cf_det x m
  simp only [cfMob]
  rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero hd1 hd2)]
  have hdet' : ((cfNumPair x m).1 : ℝ) * ((cfDenPair x m).2 : ℝ) -
      ((cfNumPair x m).2 : ℝ) * ((cfDenPair x m).1 : ℝ) = (-1 : ℝ) ^ m := by
    rw [pow_succ] at hdet
    linarith
  linear_combination (t₁ - t₂) * (((cfDenPair x m).2 + t₁ * (cfDenPair x m).1) *
    ((cfDenPair x m).2 + t₂ * (cfDenPair x m).1)) * hdet'

private lemma cfMob_mem_uIcc {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cfMob x m t ∈ Set.uIcc (cfMob x m 0) (cfMob x m 1) := by
  have h_diff0 := cfMob_sub hx hx_irr m ht0 le_rfl
  have h_diff1 := cfMob_sub hx hx_irr m zero_le_one (t₂ := t) ht0
  have h_prod_nonneg : 0 ≤ (cfMob x m t - cfMob x m 0) * (cfMob x m 1 - cfMob x m t) := by
    rw [h_diff0, cfMob_sub hx hx_irr m zero_le_one ht0]
    have hd0 : 0 < ((cfDenPair x m).2 : ℝ) + 0 * ((cfDenPair x m).1 : ℝ) :=
      cfMob_den_pos hx hx_irr m le_rfl
    have hd1 : 0 < ((cfDenPair x m).2 : ℝ) + 1 * ((cfDenPair x m).1 : ℝ) :=
      cfMob_den_pos hx hx_irr m zero_le_one
    have hdt : 0 < ((cfDenPair x m).2 : ℝ) + t * ((cfDenPair x m).1 : ℝ) :=
      cfMob_den_pos hx hx_irr m ht0
    have h_sq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h_eq : ((-1 : ℝ) ^ m * (t - 0) / (((cfDenPair x m).2 + t * (cfDenPair x m).1) *
          ((cfDenPair x m).2 + 0 * (cfDenPair x m).1))) *
        ((-1 : ℝ) ^ m * (1 - t) / (((cfDenPair x m).2 + 1 * (cfDenPair x m).1) *
          ((cfDenPair x m).2 + t * (cfDenPair x m).1))) =
        t * (1 - t) / ((((cfDenPair x m).2 + t * (cfDenPair x m).1) ^ 2) *
          ((cfDenPair x m).2 + 0 * (cfDenPair x m).1) *
          ((cfDenPair x m).2 + 1 * (cfDenPair x m).1)) := by
      field_simp [hd0.ne', hd1.ne', hdt.ne']
      rw [h_sq]
      ring
    rw [h_eq]
    exact div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (by positivity)
  rw [Set.mem_uIcc]
  rcases le_or_gt (cfMob x m 0) (cfMob x m 1) with h01 | h10
  · left
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 : cfMob x m t - cfMob x m 0 < 0 := sub_neg.mpr hlt
      have h2 : 0 < cfMob x m 1 - cfMob x m t := by linarith
      have : (cfMob x m t - cfMob x m 0) * (cfMob x m 1 - cfMob x m t) < 0 :=
        mul_neg_of_neg_of_pos h1 h2
      linarith
    · by_contra hgt
      push Not at hgt
      have h1 : 0 < cfMob x m t - cfMob x m 0 := by linarith
      have h2 : cfMob x m 1 - cfMob x m t < 0 := sub_neg.mpr hgt
      have : (cfMob x m t - cfMob x m 0) * (cfMob x m 1 - cfMob x m t) < 0 :=
        mul_neg_of_pos_of_neg h1 h2
      linarith
  · right
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 : cfMob x m t - cfMob x m 0 < 0 := by linarith
      have h2 : 0 < cfMob x m 1 - cfMob x m t := by linarith
      have : (cfMob x m t - cfMob x m 0) * (cfMob x m 1 - cfMob x m t) < 0 :=
        mul_neg_of_neg_of_pos h1 h2
      linarith
    · by_contra hgt
      push Not at hgt
      have h1 : 0 < cfMob x m t - cfMob x m 0 := by linarith
      have h2 : cfMob x m 1 - cfMob x m t < 0 := by linarith
      have : (cfMob x m t - cfMob x m 0) * (cfMob x m 1 - cfMob x m t) < 0 :=
        mul_neg_of_pos_of_neg h1 h2
      linarith

private lemma cf_eval_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (m : ℕ)
    (hrem : ∀ k < m, cfRem y k ≠ 0) :
    y = cfMob y m (cfRem y m) := by
  induction m with
  | zero =>
    simp [cfMob, cfNumPair, cfDenPair, cfRem]
  | succ m ih =>
    have hm : cfRem y m ≠ 0 := hrem m (Nat.lt_succ_self m)
    have ih' := ih (fun k hk => hrem k (hk.trans (Nat.lt_succ_self m)))
    conv_lhs => rw [ih']
    have h_rec := cfRem_eq_inv_add_of_pos hy0 hy1 m hm
    have h_pos_rem : 0 < (cfDigit y (m + 1) : ℝ) + cfRem y (m + 1) := by
      have h_ne : (cfDigit y (m + 1) : ℝ) + cfRem y (m + 1) ≠ 0 := by
        intro h0
        rw [h0, div_zero] at h_rec
        exact hm h_rec
      have h_nonneg : 0 ≤ (cfDigit y (m + 1) : ℝ) + cfRem y (m + 1) := by
        have h1 : 0 ≤ (cfDigit y (m + 1) : ℝ) := Nat.cast_nonneg _
        have h2 : 0 ≤ cfRem y (m + 1) := by
          simp only [cfRem, hm, ↓reduceIte]
          exact Int.fract_nonneg _
        linarith
      exact lt_of_le_of_ne h_nonneg h_ne.symm
    simp only [cfMob, cfNumPair, cfDenPair]
    rw [h_rec]
    push_cast
    field_simp [h_pos_rem.ne']
    ring

private lemma cfNumPair_congr {x y : ℝ} (m : ℕ)
    (hdig : ∀ k, 1 ≤ k → k ≤ m → cfDigit y k = cfDigit x k) :
    cfNumPair y m = cfNumPair x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (fun k hk1 hkm => hdig k hk1 (hkm.trans (Nat.le_succ m)))
    have hm := hdig (m + 1) (by omega) le_rfl
    simp only [cfNumPair, ih', hm]

private lemma cfDenPair_congr {x y : ℝ} (m : ℕ)
    (hdig : ∀ k, 1 ≤ k → k ≤ m → cfDigit y k = cfDigit x k) :
    cfDenPair y m = cfDenPair x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (fun k hk1 hkm => hdig k hk1 (hkm.trans (Nat.le_succ m)))
    have hm := hdig (m + 1) (by omega) le_rfl
    simp only [cfDenPair, ih', hm]

private lemma cfCylinder_subset_uIcc {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) (m : ℕ) :
    cfCylinder x m ⊆ Set.uIcc (cfMob x m 0) (cfMob x m 1) := by
  intro y hy
  rcases hy with ⟨⟨hy0, hy1⟩, hdig⟩
  have hrem_ne : ∀ k < m, cfRem y k ≠ 0 := by
    intro k hk h0
    have hdig0 : cfDigit y (k + 1) = 0 := by simp [cfDigit, h0]
    have hdig_eq := hdig (k + 1) (by omega) (by omega)
    have hpos := cfDigit_pos_of_irrational hx hx_irr k
    omega
  have hy_eq := cf_eval_eq hy0 hy1 m hrem_ne
  have hnp := cfNumPair_congr m hdig
  have hdp := cfDenPair_congr m hdig
  have hy_mob : y = cfMob x m (cfRem y m) := by
    conv_lhs => rw [hy_eq]
    simp only [cfMob, hnp, hdp]
  rw [hy_mob]
  have ht0 : 0 ≤ cfRem y m := by
    cases m with
    | zero => exact hy0.le
    | succ m =>
      simp only [cfRem]
      split_ifs
      · exact le_rfl
      · exact Int.fract_nonneg _
  have ht1 : cfRem y m ≤ 1 := by
    cases m with
    | zero => exact hy1.le
    | succ m =>
      simp only [cfRem]
      split_ifs
      · exact zero_le_one
      · exact (Int.fract_lt_one _).le
  exact cfMob_mem_uIcc hx hx_irr m ht0 ht1

private lemma cfNumPair_succ_eq_cfDenPair (x : ℝ) : ∀ m : ℕ,
    cfNumPair x (m + 1) = cfDenPair (cfRem x 1) m
  | 0 => by simp [cfNumPair, cfDenPair]
  | m + 1 => by
    have ih := cfNumPair_succ_eq_cfDenPair x m
    change ((cfNumPair x (m + 1)).2, cfDigit x (m + 2) * (cfNumPair x (m + 1)).2 +
      (cfNumPair x (m + 1)).1) = ((cfDenPair (cfRem x 1) m).2,
      cfDigit (cfRem x 1) (m + 1) * (cfDenPair (cfRem x 1) m).2 + (cfDenPair (cfRem x 1) m).1)
    rw [ih, cfDigit_shift]

private lemma cfDenPair_succ_eq (x : ℝ) : ∀ m : ℕ,
    (cfDenPair x (m + 1)).1 =
      cfDigit x 1 * (cfDenPair (cfRem x 1) m).1 + (cfNumPair (cfRem x 1) m).1 ∧
    (cfDenPair x (m + 1)).2 =
      cfDigit x 1 * (cfDenPair (cfRem x 1) m).2 + (cfNumPair (cfRem x 1) m).2
  | 0 => by simp [cfDenPair, cfNumPair]
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := cfDenPair_succ_eq x m
    change (cfDenPair x (m + 1)).2 = _ ∧
      cfDigit x (m + 2) * (cfDenPair x (m + 1)).2 + (cfDenPair x (m + 1)).1 = _
    rw [ih1, ih2]
    dsimp only [cfDenPair, cfNumPair]
    rw [cfDigit_shift]
    refine ⟨rfl, ?_⟩
    ring

private lemma cfMob_shift {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    cfMob x (m + 1) t = 1 / ((cfDigit x 1 : ℝ) + cfMob (cfRem x 1) m t) := by
  have hTx := (cfRem_mem_Ioo_of_irrational hx hx_irr 1).1
  have hTx_irr := (cfRem_mem_Ioo_of_irrational hx hx_irr 1).2
  have h_den_Tx : 0 < ((cfDenPair (cfRem x 1) m).2 : ℝ) +
      t * ((cfDenPair (cfRem x 1) m).1 : ℝ) := cfMob_den_pos hTx hTx_irr m ht0
  have ha1 : 1 ≤ cfDigit x 1 := cfDigit_pos_of_irrational hx hx_irr 0
  have h_num_Tx : 0 ≤ ((cfNumPair (cfRem x 1) m).2 : ℝ) +
      t * ((cfNumPair (cfRem x 1) m).1 : ℝ) := by positivity
  have h_den_tot : 0 < (cfDigit x 1 : ℝ) + cfMob (cfRem x 1) m t := by
    have : 0 ≤ cfMob (cfRem x 1) m t := div_nonneg h_num_Tx h_den_Tx.le
    have : (1 : ℝ) ≤ cfDigit x 1 := by exact_mod_cast ha1
    linarith
  have hnp := cfNumPair_succ_eq_cfDenPair x m
  obtain ⟨hdp1, hdp2⟩ := cfDenPair_succ_eq x m
  have h_den_m1 : 0 < ((cfDenPair x (m + 1)).2 : ℝ) + t * ((cfDenPair x (m + 1)).1 : ℝ) :=
    cfMob_den_pos hx hx_irr (m + 1) ht0
  rw [hdp1, hdp2] at h_den_m1
  push_cast at h_den_m1
  have h_rhs_den : (cfDigit x 1 : ℝ) * (((cfDenPair (cfRem x 1) m).2 : ℝ) +
      t * ((cfDenPair (cfRem x 1) m).1 : ℝ)) + (((cfNumPair (cfRem x 1) m).2 : ℝ) +
      t * ((cfNumPair (cfRem x 1) m).1 : ℝ)) ≠ 0 := by
    have : 0 < (cfDigit x 1 : ℝ) * (((cfDenPair (cfRem x 1) m).2 : ℝ) +
        t * ((cfDenPair (cfRem x 1) m).1 : ℝ)) + (((cfNumPair (cfRem x 1) m).2 : ℝ) +
        t * ((cfNumPair (cfRem x 1) m).1 : ℝ)) := by
      have : (1 : ℝ) ≤ cfDigit x 1 := by exact_mod_cast ha1
      nlinarith
    exact this.ne'
  have h_rhs : 1 / ((cfDigit x 1 : ℝ) + cfMob (cfRem x 1) m t) =
      (((cfDenPair (cfRem x 1) m).2 : ℝ) + t * ((cfDenPair (cfRem x 1) m).1 : ℝ)) /
      ((cfDigit x 1 : ℝ) * (((cfDenPair (cfRem x 1) m).2 : ℝ) +
        t * ((cfDenPair (cfRem x 1) m).1 : ℝ)) + (((cfNumPair (cfRem x 1) m).2 : ℝ) +
        t * ((cfNumPair (cfRem x 1) m).1 : ℝ))) := by
    dsimp only [cfMob]
    field_simp [h_den_Tx.ne']
  rw [h_rhs]
  dsimp only [cfMob]
  rw [hnp, hdp1, hdp2]
  push_cast
  rw [div_eq_div_iff h_den_m1.ne' h_rhs_den]
  ring

private lemma cfNum_le_cfDen {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x) :
    ∀ m : ℕ, cfNum x m ≤ cfDen x m ∧ (cfNumPair x m).1 ≤ (cfDenPair x m).1 + (cfDenPair x m).2
  | 0 => by simp [cfNum, cfDen, cfNumPair, cfDenPair]
  | m + 1 => by
    have hnp := cfNumPair_succ_eq_cfDenPair x m
    obtain ⟨hdp1, hdp2⟩ := cfDenPair_succ_eq x m
    have ha1 : 1 ≤ cfDigit x 1 := cfDigit_pos_of_irrational hx hx_irr 0
    refine ⟨?_, ?_⟩
    · simp only [cfNum, cfDen, hnp, hdp2]
      nlinarith
    · simp only [hnp, hdp1, hdp2]
      nlinarith

private lemma cfMob_mem_Icc_zero_one {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cfMob x m t ∈ Set.Icc (0 : ℝ) 1 := by
  have hd_pos := cfMob_den_pos hx hx_irr m ht0
  have hn_nn : 0 ≤ ((cfNumPair x m).2 : ℝ) + t * ((cfNumPair x m).1 : ℝ) := by positivity
  refine ⟨div_nonneg hn_nn hd_pos.le, (div_le_one hd_pos).mpr ?_⟩
  obtain ⟨h1, _⟩ := cfNum_le_cfDen hx hx_irr m
  have h1' : ((cfNumPair x m).2 : ℝ) ≤ ((cfDenPair x m).2 : ℝ) := by exact_mod_cast h1
  cases m with
  | zero =>
    simp only [cfNumPair, cfDenPair, Nat.cast_zero, Nat.cast_one, zero_add, mul_one, mul_zero,
      add_zero]
    exact ht1
  | succ m =>
    have hnp := cfNumPair_succ_eq_cfDenPair x m
    obtain ⟨hdp1, _⟩ := cfDenPair_succ_eq x m
    have ha1 : 1 ≤ cfDigit x 1 := cfDigit_pos_of_irrational hx hx_irr 0
    have h_p1_le : (cfNumPair x (m + 1)).1 ≤ (cfDenPair x (m + 1)).1 := by
      rw [hnp, hdp1]
      nlinarith
    have h_p1_le' : ((cfNumPair x (m + 1)).1 : ℝ) ≤ ((cfDenPair x (m + 1)).1 : ℝ) := by
      exact_mod_cast h_p1_le
    nlinarith

private lemma mem_uIoo_iff (a b y : ℝ) :
    y ∈ Set.uIoo a b ↔ (a < y ∧ y < b) ∨ (b < y ∧ y < a) := by
  rcases le_or_gt a b with hab | hba
  · rw [Set.uIoo_of_le hab]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => by linarith [h'.1, h'.2])⟩
  · rw [Set.uIoo_of_ge hba.le]
    exact ⟨fun h => Or.inr h, fun h => h.elim (fun h' => by linarith [h'.1, h'.2]) id⟩

private lemma uIoo_subset_cfCylinder :
    ∀ (m : ℕ) {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → Irrational x →
      Set.uIoo (cfMob x m 0) (cfMob x m 1) ⊆ cfCylinder x m
  | 0, x, _, _ => by
    intro y hy
    simp only [cfMob, cfNumPair, cfDenPair, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      add_zero, zero_add, div_one] at hy
    rw [Set.uIoo_of_le zero_le_one] at hy
    exact ⟨hy, fun k hk1 hk0 => by omega⟩
  | m + 1, x, hx, hx_irr => by
    intro y hy
    have hTx := (cfRem_mem_Ioo_of_irrational hx hx_irr 1).1
    have hTx_irr := (cfRem_mem_Ioo_of_irrational hx hx_irr 1).2
    have ha1 : 1 ≤ cfDigit x 1 := cfDigit_pos_of_irrational hx hx_irr 0
    have ha1_pos : (0 : ℝ) < cfDigit x 1 := by exact_mod_cast ha1
    have h0_eq := cfMob_shift hx hx_irr m (t := 0) le_rfl
    have h1_eq := cfMob_shift hx hx_irr m (t := 1) zero_le_one
    have hTx0 := cfMob_mem_Icc_zero_one hTx hTx_irr m (t := 0) le_rfl zero_le_one
    have hTx1 := cfMob_mem_Icc_zero_one hTx hTx_irr m (t := 1) zero_le_one le_rfl
    have h_y_bounds : 1 / ((cfDigit x 1 : ℝ) + 1) < y ∧ y < 1 / (cfDigit x 1 : ℝ) := by
      have h0_mem : cfMob x (m + 1) 0 ∈ Set.Icc (1 / ((cfDigit x 1 : ℝ) + 1)) (1 / (cfDigit x 1 : ℝ)) := by
        rw [h0_eq]
        constructor
        · exact one_div_le_one_div_of_le (by linarith [hTx0.1]) (by linarith [hTx0.2])
        · exact one_div_le_one_div_of_le ha1_pos (by linarith [hTx0.1])
      have h1_mem : cfMob x (m + 1) 1 ∈ Set.Icc (1 / ((cfDigit x 1 : ℝ) + 1)) (1 / (cfDigit x 1 : ℝ)) := by
        rw [h1_eq]
        constructor
        · exact one_div_le_one_div_of_le (by linarith [hTx1.1]) (by linarith [hTx1.2])
        · exact one_div_le_one_div_of_le ha1_pos (by linarith [hTx1.1])
      rw [mem_uIoo_iff] at hy
      rcases hy with ⟨hy_lo, hy_hi⟩ | ⟨hy_lo, hy_hi⟩
      · exact ⟨lt_of_le_of_lt h0_mem.1 hy_lo, lt_of_lt_of_le hy_hi h1_mem.2⟩
      · exact ⟨lt_of_le_of_lt h1_mem.1 hy_lo, lt_of_lt_of_le hy_hi h0_mem.2⟩
    have hy_pos : 0 < y := lt_trans (by positivity) h_y_bounds.1
    have hy_lt1 : y < 1 := by
      have h_le1 : 1 / (cfDigit x 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha1) (by positivity)
      exact lt_of_lt_of_le h_y_bounds.2 h_le1
    have h_inv_bounds : (cfDigit x 1 : ℝ) < 1 / y ∧ 1 / y < (cfDigit x 1 : ℝ) + 1 := by
      constructor
      · exact (lt_one_div hy_pos ha1_pos).mp h_y_bounds.2
      · exact (one_div_lt (by positivity) hy_pos).mp h_y_bounds.1
    have h_dig1 : cfDigit y 1 = cfDigit x 1 := by
      simp only [cfDigit, cfRem, hy_pos.ne', ↓reduceIte]
      exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨h_inv_bounds.1.le, h_inv_bounds.2⟩
    have h_rem1 : cfRem y 1 = 1 / y - (cfDigit x 1 : ℝ) := by
      simp only [cfRem, hy_pos.ne', ↓reduceIte, Int.fract]
      have hfl : (⌊1 / y⌋ : ℝ) = (cfDigit x 1 : ℝ) := by
        have : ⌊1 / y⌋ = (cfDigit x 1 : ℤ) :=
          Int.floor_eq_iff.mpr ⟨h_inv_bounds.1.le, h_inv_bounds.2⟩
        exact_mod_cast this
      rw [hfl]
    have h_rem1_mem : cfRem y 1 ∈ Set.uIoo (cfMob (cfRem x 1) m 0) (cfMob (cfRem x 1) m 1) := by
      rw [mem_uIoo_iff] at hy ⊢
      have h_inv_sub : ∀ t : ℝ, 0 ≤ t →
          (1 / y - (cfDigit x 1 : ℝ) < cfMob (cfRem x 1) m t ↔
            cfMob x (m + 1) t < y) ∧
          (cfMob (cfRem x 1) m t < 1 / y - (cfDigit x 1 : ℝ) ↔
            y < cfMob x (m + 1) t) := by
        intro t ht0
        have h_den_t : 0 < (cfDigit x 1 : ℝ) + cfMob (cfRem x 1) m t := by
          have : 0 ≤ cfMob (cfRem x 1) m t := by
            have := cfMob_den_pos hTx hTx_irr m ht0
            simp only [cfMob] at this ⊢
            exact div_nonneg (by positivity) this.le
          linarith
        rw [cfMob_shift hx hx_irr m ht0]
        constructor
        · rw [sub_lt_iff_lt_add', one_div_lt hy_pos h_den_t]
        · rw [lt_sub_iff_add_lt', lt_one_div h_den_t hy_pos]
      rw [h_rem1]
      rcases hy with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · right; exact ⟨(h_inv_sub 1 zero_le_one).2.mpr h1, (h_inv_sub 0 le_rfl).1.mpr h0⟩
      · left; exact ⟨(h_inv_sub 0 le_rfl).2.mpr h0, (h_inv_sub 1 zero_le_one).1.mpr h1⟩
    have ih := uIoo_subset_cfCylinder m hTx hTx_irr h_rem1_mem
    refine ⟨⟨hy_pos, hy_lt1⟩, fun k hk1 hkm => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact h_dig1
      | succ k =>
        rw [← cfDigit_shift y k, ← cfDigit_shift x k]
        exact ih.2 (k + 1) (by omega) (by omega)

end ContinuantBasics

section DistanceAndLochs

private lemma cfRem_lower_bound {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (m : ℕ) :
    1 / (2 * (cfDen x (m + 1) : ℝ) / (cfDen x m : ℝ)) ≤ cfRem x m := by
  have h_eq := cfRem_eq_inv_add hx hx_irr m
  have hm1_lt : cfRem x (m + 1) < 1 := (cfRem_mem_Ioo_of_irrational hx hx_irr (m + 1)).1.2
  have ha_pos : (1 : ℝ) ≤ cfDigit x (m + 1) := by exact_mod_cast cfDigit_pos_of_irrational hx hx_irr m
  have hq_pos : (0 : ℝ) < cfDen x m := by exact_mod_cast cfDen_pos hx hx_irr m
  have hq1_pos : (0 : ℝ) < cfDen x (m + 1) := by exact_mod_cast cfDen_pos hx hx_irr (m + 1)
  have hq1_eq : (cfDen x (m + 1) : ℝ) =
      (cfDigit x (m + 1) : ℝ) * (cfDen x m : ℝ) + ((cfDenPair x m).1 : ℝ) := by
    change ((cfDigit x (m + 1) * (cfDenPair x m).2 + (cfDenPair x m).1 : ℕ) : ℝ) = _
    push_cast; rfl
  have h_le : ((cfDigit x (m + 1) : ℝ) + cfRem x (m + 1)) ≤
      2 * (cfDen x (m + 1) : ℝ) / (cfDen x m : ℝ) := by
    have h_a_le : (cfDigit x (m + 1) : ℝ) * (cfDen x m : ℝ) ≤ (cfDen x (m + 1) : ℝ) := by
      rw [hq1_eq]; linarith [(Nat.cast_nonneg (cfDenPair x m).1 : (0 : ℝ) ≤ _)]
    have h_q_le : (cfDen x m : ℝ) ≤ (cfDen x (m + 1) : ℝ) := by
      exact_mod_cast cfDen_mono hx hx_irr m
    rw [le_div_iff₀ hq_pos]
    nlinarith
  rw [h_eq]
  have h_den_pos : 0 < (cfDigit x (m + 1) : ℝ) + cfRem x (m + 1) := by
    linarith [(cfRem_mem_Ioo_of_irrational hx hx_irr (m + 1)).1.1]
  exact one_div_le_one_div_of_le h_den_pos h_le

private lemma cfRem_one_sub_lower_bound {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) (m : ℕ) :
    1 / (4 * (cfDen x (m + 2) : ℝ) / (cfDen x (m + 1) : ℝ)) ≤ 1 - cfRem x m := by
  have h_eq := cfRem_eq_inv_add hx hx_irr m
  have ha1 : (1 : ℝ) ≤ cfDigit x (m + 1) := by exact_mod_cast cfDigit_pos_of_irrational hx hx_irr m
  have hm1_pos : 0 < cfRem x (m + 1) := (cfRem_mem_Ioo_of_irrational hx hx_irr (m + 1)).1.1
  have h_one_sub : cfRem x (m + 1) / 2 ≤ 1 - cfRem x m := by
    rw [h_eq]
    have h_ge : 1 + cfRem x (m + 1) ≤ (cfDigit x (m + 1) : ℝ) + cfRem x (m + 1) := by linarith
    have h_inv : 1 / ((cfDigit x (m + 1) : ℝ) + cfRem x (m + 1)) ≤ 1 / (1 + cfRem x (m + 1)) :=
      one_div_le_one_div_of_le (by linarith) h_ge
    have h_alg : 1 - 1 / (1 + cfRem x (m + 1)) = cfRem x (m + 1) / (1 + cfRem x (m + 1)) := by
      field_simp [(by linarith : 1 + cfRem x (m + 1) ≠ 0)]; ring
    have h_half : cfRem x (m + 1) / 2 ≤ cfRem x (m + 1) / (1 + cfRem x (m + 1)) := by
      have hm1_lt : cfRem x (m + 1) < 1 := (cfRem_mem_Ioo_of_irrational hx hx_irr (m + 1)).1.2
      exact div_le_div_of_nonneg_left hm1_pos.le (by linarith) (by linarith)
    linarith
  have h_low := cfRem_lower_bound hx hx_irr (m + 1)
  have h_half_low : 1 / (4 * (cfDen x (m + 2) : ℝ) / (cfDen x (m + 1) : ℝ)) ≤ cfRem x (m + 1) / 2 := by
    calc 1 / (4 * (cfDen x (m + 2) : ℝ) / (cfDen x (m + 1) : ℝ))
        = (1 / (2 * (cfDen x (m + 2) : ℝ) / (cfDen x (m + 1) : ℝ))) / 2 := by ring
      _ ≤ cfRem x (m + 1) / 2 := div_le_div_of_nonneg_right h_low (by norm_num)
  exact h_half_low.trans h_one_sub

private lemma dist_endpoints_lower_bound {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) (m : ℕ) :
    1 / (16 * (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ)) ≤ |x - cfMob x m 0| ∧
    1 / (16 * (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ)) ≤ |x - cfMob x m 1| := by
  have hx_eq : x = cfMob x m (cfRem x m) := cf_eval_eq hx.1 hx.2 m
    (fun k _ => (cfRem_mem_Ioo_of_irrational hx hx_irr k).1.1.ne')
  have hm0 : 0 ≤ cfRem x m := (cfRem_mem_Ioo_of_irrational hx hx_irr m).1.1.le
  have hm1 : cfRem x m ≤ 1 := (cfRem_mem_Ioo_of_irrational hx hx_irr m).1.2.le
  have hq_pos : (0 : ℝ) < cfDen x m := by exact_mod_cast cfDen_pos hx hx_irr m
  have hq1_pos : (0 : ℝ) < cfDen x (m + 1) := by exact_mod_cast cfDen_pos hx hx_irr (m + 1)
  have hq2_pos : (0 : ℝ) < cfDen x (m + 2) := by exact_mod_cast cfDen_pos hx hx_irr (m + 2)
  have hq_le_q1 : (cfDen x m : ℝ) ≤ cfDen x (m + 1) := by exact_mod_cast cfDen_mono hx hx_irr m
  have hq1_le_q2 : (cfDen x (m + 1) : ℝ) ≤ cfDen x (m + 2) := by
    exact_mod_cast cfDen_mono hx hx_irr (m + 1)
  have hprev : ((cfDenPair x m).1 : ℝ) ≤ cfDen x m := by
    exact_mod_cast cfDen_prev_le hx hx_irr m
  have hdt_le : ((cfDenPair x m).2 : ℝ) + cfRem x m * ((cfDenPair x m).1 : ℝ) ≤ 2 * cfDen x m := by
    change (cfDen x m : ℝ) + cfRem x m * ((cfDenPair x m).1 : ℝ) ≤ 2 * cfDen x m
    nlinarith
  have hd0_le : ((cfDenPair x m).2 : ℝ) + 0 * ((cfDenPair x m).1 : ℝ) ≤ 2 * cfDen x m := by
    change (cfDen x m : ℝ) + 0 * ((cfDenPair x m).1 : ℝ) ≤ 2 * cfDen x m
    linarith
  have hd1_le : ((cfDenPair x m).2 : ℝ) + 1 * ((cfDenPair x m).1 : ℝ) ≤ 2 * cfDen x m := by
    change (cfDen x m : ℝ) + 1 * ((cfDenPair x m).1 : ℝ) ≤ 2 * cfDen x m
    linarith
  have hdt_pos := cfMob_den_pos hx hx_irr m hm0
  have hd0_pos := cfMob_den_pos hx hx_irr m le_rfl
  have hd1_pos := cfMob_den_pos hx hx_irr m zero_le_one
  constructor
  · conv_rhs => arg 1; arg 1; rw [hx_eq]
    rw [cfMob_sub hx hx_irr m hm0 le_rfl, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, sub_zero, abs_of_nonneg hm0, abs_of_pos (mul_pos hdt_pos hd0_pos)]
    have h_low := cfRem_lower_bound hx hx_irr m
    have h_den_le : (((cfDenPair x m).2 : ℝ) + cfRem x m * ((cfDenPair x m).1 : ℝ)) *
        (((cfDenPair x m).2 : ℝ) + 0 * ((cfDenPair x m).1 : ℝ)) ≤ 4 * (cfDen x m : ℝ) ^ 2 := by
      nlinarith
    have h_step1 : cfRem x m / (4 * (cfDen x m : ℝ) ^ 2) ≤
        cfRem x m / ((((cfDenPair x m).2 : ℝ) + cfRem x m * ((cfDenPair x m).1 : ℝ)) *
          (((cfDenPair x m).2 : ℝ) + 0 * ((cfDenPair x m).1 : ℝ))) :=
      div_le_div_of_nonneg_left hm0 (mul_pos hdt_pos hd0_pos) h_den_le
    have h_step2 : 1 / (8 * (cfDen x m : ℝ) * (cfDen x (m + 1) : ℝ)) ≤
        cfRem x m / (4 * (cfDen x m : ℝ) ^ 2) := by
      calc 1 / (8 * (cfDen x m : ℝ) * (cfDen x (m + 1) : ℝ))
          = (1 / (2 * (cfDen x (m + 1) : ℝ) / (cfDen x m : ℝ))) / (4 * (cfDen x m : ℝ) ^ 2) := by
            field_simp [hq_pos.ne', hq1_pos.ne']; ring
        _ ≤ cfRem x m / (4 * (cfDen x m : ℝ) ^ 2) := div_le_div_of_nonneg_right h_low (by positivity)
    have h_step3 : 1 / (16 * (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ)) ≤
        1 / (8 * (cfDen x m : ℝ) * (cfDen x (m + 1) : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    exact h_step3.trans (h_step2.trans h_step1)
  · conv_rhs => arg 1; arg 1; rw [hx_eq]
    rw [cfMob_sub hx hx_irr m hm0 zero_le_one, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonpos (sub_nonpos.mpr hm1), neg_sub,
      abs_of_pos (mul_pos hdt_pos hd1_pos)]
    have h_low := cfRem_one_sub_lower_bound hx hx_irr m
    have h_den_le : (((cfDenPair x m).2 : ℝ) + cfRem x m * ((cfDenPair x m).1 : ℝ)) *
        (((cfDenPair x m).2 : ℝ) + 1 * ((cfDenPair x m).1 : ℝ)) ≤ 4 * (cfDen x m : ℝ) ^ 2 := by
      nlinarith
    have h_step1 : (1 - cfRem x m) / (4 * (cfDen x m : ℝ) ^ 2) ≤
        (1 - cfRem x m) / ((((cfDenPair x m).2 : ℝ) + cfRem x m * ((cfDenPair x m).1 : ℝ)) *
          (((cfDenPair x m).2 : ℝ) + 1 * ((cfDenPair x m).1 : ℝ))) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hm1) (mul_pos hdt_pos hd1_pos) h_den_le
    have h_step2 : 1 / (16 * (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ)) ≤
        (1 - cfRem x m) / (4 * (cfDen x m : ℝ) ^ 2) := by
      have h_le_prod : (cfDen x m : ℝ) ^ 2 * (cfDen x (m + 2) : ℝ) / (cfDen x (m + 1) : ℝ) ≤
          (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ) := by
        rw [div_le_iff₀ hq1_pos]
        have h_mul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq_le_q1 hq_pos.le) hq2_pos.le
        linarith
      calc 1 / (16 * (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ))
          ≤ 1 / (16 * ((cfDen x m : ℝ) ^ 2 * (cfDen x (m + 2) : ℝ) / (cfDen x (m + 1) : ℝ))) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (1 / (4 * (cfDen x (m + 2) : ℝ) / (cfDen x (m + 1) : ℝ))) / (4 * (cfDen x m : ℝ) ^ 2) := by
            field_simp [hq_pos.ne', hq1_pos.ne', hq2_pos.ne']; ring
        _ ≤ (1 - cfRem x m) / (4 * (cfDen x m : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right h_low (by positivity)
    exact h_step2.trans h_step1

private lemma x_mem_decimalInterval (x : ℝ) (n : ℕ) : x ∈ decimalInterval x n := by
  have h10 : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ h10]
    linarith [Int.floor_le ((10 : ℝ) ^ n * x)]
  · rw [lt_div_iff₀ h10]
    linarith [Int.lt_floor_add_one ((10 : ℝ) ^ n * x)]

private lemma decimalInterval_subset_of_dist {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) {n m : ℕ}
    (h_dist : (10 : ℝ) ^ (-(n : ℤ)) < 1 / (16 * (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ))) :
    decimalInterval x n ⊆ cfCylinder x m := by
  refine Set.Subset.trans ?_ (uIoo_subset_cfCylinder m hx hx_irr)
  intro y hy
  have hx_mem := x_mem_decimalInterval x n
  have hy_sub_x : |y - x| < (10 : ℝ) ^ (-(n : ℤ)) := by
    have h10 : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
    have h_len : ((⌊(10 : ℝ) ^ n * x⌋ : ℝ) + 1) / (10 : ℝ) ^ n -
        (⌊(10 : ℝ) ^ n * x⌋ : ℝ) / (10 : ℝ) ^ n = (10 : ℝ) ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← one_div]
      field_simp [h10.ne']
      ring
    rw [abs_lt]
    constructor <;> linarith [hy.1, hy.2, hx_mem.1, hx_mem.2]
  obtain ⟨hd0, hd1⟩ := dist_endpoints_lower_bound hx hx_irr m
  have h_abs0 : |y - x| < |x - cfMob x m 0| := hy_sub_x.trans (h_dist.trans_le hd0)
  have h_abs1 : |y - x| < |x - cfMob x m 1| := hy_sub_x.trans (h_dist.trans_le hd1)
  have hx_in := cfCylinder_subset_uIcc hx hx_irr m
    ⟨hx, fun _ _ _ => rfl⟩
  rw [Set.mem_uIcc] at hx_in
  rw [mem_uIoo_iff]
  rcases hx_in with ⟨hx0, hx1⟩ | ⟨hx1, hx0⟩
  · left
    have h0' : cfMob x m 0 < x := lt_of_le_of_ne hx0 (by
      intro heq; rw [heq, sub_self, abs_zero] at h_abs0; linarith [abs_nonneg (y - x)])
    have h1' : x < cfMob x m 1 := lt_of_le_of_ne hx1 (by
      intro heq; rw [← heq, sub_self, abs_zero] at h_abs1; linarith [abs_nonneg (y - x)])
    rw [abs_of_pos (sub_pos.mpr h0')] at h_abs0
    rw [abs_of_neg (sub_neg.mpr h1'), neg_sub] at h_abs1
    rw [abs_lt] at h_abs0 h_abs1
    constructor <;> linarith
  · right
    have h1' : cfMob x m 1 < x := lt_of_le_of_ne hx1 (by
      intro heq; rw [heq, sub_self, abs_zero] at h_abs1; linarith [abs_nonneg (y - x)])
    have h0' : x < cfMob x m 0 := lt_of_le_of_ne hx0 (by
      intro heq; rw [← heq, sub_self, abs_zero] at h_abs0; linarith [abs_nonneg (y - x)])
    rw [abs_of_pos (sub_pos.mpr h1')] at h_abs1
    rw [abs_of_neg (sub_neg.mpr h0'), neg_sub] at h_abs0
    rw [abs_lt] at h_abs0 h_abs1
    constructor <;> linarith

private lemma cfDen_le_of_decimalInterval_subset {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) {n m : ℕ} (hsub : decimalInterval x n ⊆ cfCylinder x m) :
    (cfDen x m : ℝ) ^ 2 ≤ (10 : ℝ) ^ n := by
  have h_sub_uIcc := hsub.trans (cfCylinder_subset_uIcc hx hx_irr m)
  set a : ℝ := (⌊(10 : ℝ) ^ n * x⌋ : ℝ) / (10 : ℝ) ^ n
  set b : ℝ := ((⌊(10 : ℝ) ^ n * x⌋ : ℝ) + 1) / (10 : ℝ) ^ n
  have h10 : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  have ha_mem : a ∈ decimalInterval x n := ⟨le_rfl, div_lt_div_of_pos_right (by linarith) h10⟩
  have h_len_ab : b - a = 1 / (10 : ℝ) ^ n := by
    simp only [a, b]
    field_simp [h10.ne']
    ring
  have h_le_diam : 1 / (10 : ℝ) ^ n ≤ |cfMob x m 1 - cfMob x m 0| := by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := (1 / (10 : ℝ) ^ n - |cfMob x m 1 - cfMob x m 0|) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hy_mem : b - δ ∈ decimalInterval x n := by
      refine ⟨?_, ?_⟩
      · change a ≤ b - δ; dsimp [δ]; linarith [h_len_ab, abs_nonneg (cfMob x m 1 - cfMob x m 0)]
      · change b - δ < b; dsimp [δ]; linarith
    have ha_u := h_sub_uIcc ha_mem
    have hy_u := h_sub_uIcc hy_mem
    rw [Set.mem_uIcc] at ha_u hy_u
    have h_dist_le : (b - δ) - a ≤ |cfMob x m 1 - cfMob x m 0| := by
      rcases ha_u with ⟨ha0, ha1⟩ | ⟨ha1, ha0⟩ <;> rcases hy_u with ⟨hy0, hy1⟩ | ⟨hy1, hy0⟩
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), neg_sub]; linarith
      · rw [abs_of_nonpos (by linarith), neg_sub]; linarith
    dsimp [δ] at h_dist_le
    linarith [h_len_ab]
  have h_mob_diff : |cfMob x m 1 - cfMob x m 0| ≤ 1 / (cfDen x m : ℝ) ^ 2 := by
    rw [cfMob_sub hx hx_irr m zero_le_one le_rfl, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, sub_zero, abs_one]
    have hq_pos : (0 : ℝ) < cfDen x m := by exact_mod_cast cfDen_pos hx hx_irr m
    have hd1 : (cfDen x m : ℝ) ≤ ((cfDenPair x m).2 : ℝ) + 1 * ((cfDenPair x m).1 : ℝ) := by
      change (cfDen x m : ℝ) ≤ (cfDen x m : ℝ) + 1 * ((cfDenPair x m).1 : ℝ)
      linarith [(Nat.cast_nonneg (cfDenPair x m).1 : (0 : ℝ) ≤ _)]
    have hd0 : (cfDen x m : ℝ) ≤ ((cfDenPair x m).2 : ℝ) + 0 * ((cfDenPair x m).1 : ℝ) := by
      change (cfDen x m : ℝ) ≤ (cfDen x m : ℝ) + 0 * ((cfDenPair x m).1 : ℝ)
      linarith
    have h_abs_den : |(((cfDenPair x m).2 : ℝ) + 1 * ((cfDenPair x m).1 : ℝ)) *
        (((cfDenPair x m).2 : ℝ) + 0 * ((cfDenPair x m).1 : ℝ))| ≥ (cfDen x m : ℝ) ^ 2 := by
      rw [abs_of_pos (mul_pos (cfMob_den_pos hx hx_irr m zero_le_one)
        (cfMob_den_pos hx hx_irr m le_rfl))]
      nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) h_abs_den
  have h_comb : 1 / (10 : ℝ) ^ n ≤ 1 / (cfDen x m : ℝ) ^ 2 := h_le_diam.trans h_mob_diff
  have hq_pos : (0 : ℝ) < cfDen x m := by exact_mod_cast cfDen_pos hx hx_irr m
  rw [one_div_le_one_div h10 (by positivity)] at h_comb
  exact h_comb

/-- **Lochs's theorem (pointwise from Lévy's constant)**: for any irrational `x ∈ (0, 1)`
whose continuant denominators satisfy `lim_{m→∞} (log q_m(x)) / m = π² / (12 log 2)`,
the number `lochsCount x n` of continued fraction digits determined by the first `n` decimal
digits satisfies `lim_{n→∞} lochsCount x n / n = 6 log 2 log 10 / π²`. -/
theorem lochs_theorem_of_levy {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (h_levy : Tendsto (fun m : ℕ => Real.log (cfDen x m : ℝ) / (m : ℝ)) atTop
      (nhds (Real.pi ^ 2 / (12 * Real.log 2)))) :
    Tendsto (fun n : ℕ => (lochsCount x n : ℝ) / (n : ℝ)) atTop
      (nhds (6 * Real.log 2 * Real.log 10 / Real.pi ^ 2)) := by
  set L : ℝ := Real.pi ^ 2 / (12 * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L := by positivity
  have h_target_eq : 6 * Real.log 2 * Real.log 10 / Real.pi ^ 2 = Real.log 10 / (2 * L) := by
    simp only [L]
    field_simp [Real.pi_ne_zero, hlog2_pos.ne']
    ring
  rw [h_target_eq, Metric.tendsto_atTop]
  intro ε hε
  have h_cont : ContinuousAt (fun t : ℝ => Real.log 10 / (2 * t)) L :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp h_cont (ε / 2) (by positivity)
  set δ : ℝ := min (L / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_L : δ < L := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp h_levy δ hδ_pos
  have h_log_bounds : ∀ m : ℕ, M₀ ≤ m → m ≠ 0 →
      (L - δ) * (m : ℝ) ≤ Real.log (cfDen x m : ℝ) ∧
      Real.log (cfDen x m : ℝ) ≤ (L + δ) * (m : ℝ) := by
    intro m hm hm0
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have h_dist := hM₀ m hm
    rw [Real.dist_eq, abs_lt] at h_dist
    constructor
    · exact (le_div_iff₀ hm_pos).mp (by linarith)
    · exact (div_le_iff₀ hm_pos).mp (by linarith)
  have h_bdd : ∀ n : ℕ, BddAbove { m : ℕ | decimalInterval x n ⊆ cfCylinder x m } := by
    intro n
    obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, (10 : ℝ) ^ n < Real.exp (2 * (L - δ) * (M₁ : ℝ)) := by
      have h_tend : Tendsto (fun m : ℕ => Real.exp (2 * (L - δ) * (m : ℝ))) atTop atTop :=
        Real.tendsto_exp_atTop.comp
          (Tendsto.const_mul_atTop (by linarith : 0 < 2 * (L - δ)) tendsto_natCast_atTop_atTop)
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (h_tend.eventually (Filter.eventually_ge_atTop ((10 : ℝ) ^ n + 1)))
      exact ⟨M₁, by linarith [hM₁ M₁ le_rfl]⟩
    refine ⟨max M₀ M₁ + 1, fun m hm => ?_⟩
    by_contra hgt
    push Not at hgt
    have hm_ge_M₀ : M₀ ≤ m := by omega
    have hm_ge_M₁ : M₁ ≤ m := by omega
    have hm0 : m ≠ 0 := by omega
    have h_le := cfDen_le_of_decimalInterval_subset hx hx_irr hm
    have h_log_lo := (h_log_bounds m hm_ge_M₀ hm0).1
    have hq_pos : (0 : ℝ) < cfDen x m := by exact_mod_cast cfDen_pos hx hx_irr m
    have h_exp_le : Real.exp (2 * (L - δ) * (m : ℝ)) ≤ (cfDen x m : ℝ) ^ 2 := by
      calc Real.exp (2 * (L - δ) * (m : ℝ))
          ≤ Real.exp (2 * Real.log (cfDen x m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (cfDen x m : ℝ) ^ 2 := by
            rw [show (2 : ℝ) * Real.log (cfDen x m : ℝ) = ((2 : ℕ) : ℝ) * Real.log (cfDen x m : ℝ) by norm_num,
              ← Real.log_pow, Real.exp_log (pow_pos hq_pos 2)]
    have h_exp_mono : Real.exp (2 * (L - δ) * (M₁ : ℝ)) ≤ Real.exp (2 * (L - δ) * (m : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_ge_M₁) (by linarith))
    linarith
  have h_upper_diff : Real.log 10 / (2 * (L - δ)) < Real.log 10 / (2 * L) + ε / 2 := by
    have h1 := hδ₀ (show dist (L - δ) L < δ₀ by rw [Real.dist_eq]; simpa [abs_of_pos hδ_pos] using hδ_lt_δ₀)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have h_lower_diff : Real.log 10 / (2 * L) - ε / 2 < Real.log 10 / (2 * (L + δ)) := by
    have h1 := hδ₀ (show dist (L + δ) L < δ₀ by rw [Real.dist_eq]; simpa [abs_of_pos hδ_pos] using hδ_lt_δ₀)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  let M_thresh : ℕ := max M₀ 1
  have h_upper_small : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → (M_thresh : ℝ) / (n : ℝ) < ε / 2 := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M_thresh : ℝ) / (ε / 2))
    refine ⟨max N₁ 1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h_lt : (M_thresh : ℝ) / (ε / 2) < n := hN₁.trans_le (by exact_mod_cast (by omega : N₁ ≤ n))
    rw [div_lt_iff₀ hn_pos]
    rw [div_lt_iff₀ (by positivity)] at h_lt
    linarith
  obtain ⟨N₁, hN₁⟩ := h_upper_small
  let C_shift : ℝ := Real.log 17 + 2 * (L + δ)
  have h_lower_N : ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n →
      (M₀ + 1 : ℝ) ≤ (n * Real.log 10 - C_shift) / (2 * (L + δ)) ∧
      ((C_shift / (2 * (L + δ)) + 1) / (n : ℝ)) < ε / 2 := by
    let B₁ : ℝ := (C_shift + 2 * (L + δ) * (M₀ + 1 : ℝ)) / Real.log 10
    let B₂ : ℝ := (C_shift / (2 * (L + δ)) + 1) / (ε / 2)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max B₁ B₂)
    refine ⟨max N₂ 1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_gt_B₁ : B₁ < n := (le_max_left B₁ B₂).trans_lt (hN₂.trans_le (by exact_mod_cast (by omega : N₂ ≤ n)))
    have hn_gt_B₂ : B₂ < n := (le_max_right B₁ B₂).trans_lt (hN₂.trans_le (by exact_mod_cast (by omega : N₂ ≤ n)))
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have h_mul := (div_lt_iff₀ hlog10_pos).mp hn_gt_B₁
      linarith
    · rw [div_lt_iff₀ hn_pos]
      have h_mul := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hn_gt_B₂
      linarith
  obtain ⟨N₂, hN₂⟩ := h_lower_N
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn_ge_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge_N₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by
    by_contra h0
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := not_lt.mp h0
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    subst hn0
    have h_m_neg := (hN₂ 0 hn_ge_N₂).1
    simp only [Nat.cast_zero, zero_mul, zero_sub] at h_m_neg
    have h_c_pos : 0 < C_shift := by
      have h17 : 0 < Real.log 17 := Real.log_pos (by norm_num)
      have : 0 < L + δ := by linarith
      positivity
    have h_neg : -C_shift / (2 * (L + δ)) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith [show (0 : ℝ) ≤ (M₀ : ℝ) + 1 by positivity]
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨h_m_ge, h_err_lt⟩ := hN₂ n hn_ge_N₂
    let target : ℝ := (n * Real.log 10 - C_shift) / (2 * (L + δ))
    let m : ℕ := ⌊target⌋₊
    have hm_ge : M₀ + 1 ≤ m := Nat.le_floor (by push_cast; exact h_m_ge)
    have hm0 : m ≠ 0 := by omega
    have hm_ge_M₀ : M₀ ≤ m := by omega
    have hm2_ge_M₀ : M₀ ≤ m + 2 := by omega
    have hm_le_target : (m : ℝ) ≤ target := Nat.floor_le (by linarith [show (0 : ℝ) ≤ M₀ + 1 by positivity])
    have h_log_m := (h_log_bounds m hm_ge_M₀ hm0).2
    have h_log_m2 := (h_log_bounds (m + 2) hm2_ge_M₀ (by omega)).2
    have hq_pos : (0 : ℝ) < cfDen x m := by exact_mod_cast cfDen_pos hx hx_irr m
    have hq2_pos : (0 : ℝ) < cfDen x (m + 2) := by exact_mod_cast cfDen_pos hx hx_irr (m + 2)
    have h_log_prod : Real.log (16 * (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ)) < (n : ℝ) * Real.log 10 := by
      rw [Real.log_mul (by positivity) hq2_pos.ne', Real.log_mul (by norm_num) hq_pos.ne']
      have h16_lt_17 : Real.log 16 < Real.log 17 := Real.log_lt_log (by norm_num) (by norm_num)
      have h_sum_le : (L + δ) * (m : ℝ) + (L + δ) * ((m + 2 : ℕ) : ℝ) ≤
          (n : ℝ) * Real.log 10 - Real.log 17 := by
        have h_cast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
        rw [h_cast]
        have h_le2 : 2 * (L + δ) * (m : ℝ) ≤ (n : ℝ) * Real.log 10 - C_shift :=
          (le_div_iff₀' (by positivity)).mp hm_le_target
        simp only [C_shift] at h_le2
        linarith
      linarith
    have h_exp_lt : 16 * (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ) < (10 : ℝ) ^ n := by
      have h1 : Real.exp (Real.log (16 * (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ))) <
          Real.exp ((n : ℝ) * Real.log 10) := Real.exp_lt_exp.mpr h_log_prod
      rw [Real.exp_log (by positivity), Real.exp_natCast_mul, Real.exp_log (by norm_num)] at h1
      exact h1
    have h_dist : (10 : ℝ) ^ (-(n : ℤ)) < 1 / (16 * (cfDen x m : ℝ) * (cfDen x (m + 2) : ℝ)) := by
      rw [zpow_neg, zpow_natCast, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) h_exp_lt
    have h_sub := decimalInterval_subset_of_dist hx hx_irr h_dist
    have hm_le_lochs : m ≤ lochsCount x n := le_csSup (h_bdd n) h_sub
    have h_m_gt : target - 1 < (m : ℝ) := Nat.sub_one_lt_floor target
    have h_lochs_ge : (lochsCount x n : ℝ) / (n : ℝ) > Real.log 10 / (2 * (L + δ)) - ε / 2 := by
      have h1 : (target - 1) / (n : ℝ) < (lochsCount x n : ℝ) / (n : ℝ) :=
        div_lt_div_of_pos_right (lt_of_lt_of_le h_m_gt (by exact_mod_cast hm_le_lochs)) hn_pos
      have h2 : (target - 1) / (n : ℝ) =
          Real.log 10 / (2 * (L + δ)) - (C_shift / (2 * (L + δ)) + 1) / (n : ℝ) := by
        simp only [target]
        field_simp [hn_pos.ne', (by positivity : 0 < 2 * (L + δ)).ne']
        ring
      linarith
    linarith
  · set m := lochsCount x n
    by_cases hm_small : m ≤ M_thresh
    · have hm_lt : (m : ℝ) / (n : ℝ) < ε / 2 :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hm_small) hn_pos.le).trans_lt (hN₁ n hn_ge_N₁)
      have h_pos_main : 0 < Real.log 10 / (2 * L) := by positivity
      linarith
    · push Not at hm_small
      have hm_ge_M₀ : M₀ ≤ m := by omega
      have hm0 : m ≠ 0 := by omega
      have hm_mem : decimalInterval x n ⊆ cfCylinder x m := by
        have h_ne : ({ k : ℕ | decimalInterval x n ⊆ cfCylinder x k }).Nonempty := by
          by_contra h_empty
          rw [Set.not_nonempty_iff_eq_empty] at h_empty
          have hm_zero : m = 0 := by simp [m, lochsCount, h_empty]
          omega
        exact Nat.sSup_mem h_ne (h_bdd n)
      have h_den_sq := cfDen_le_of_decimalInterval_subset hx hx_irr hm_mem
      have hq_pos : (0 : ℝ) < cfDen x m := by exact_mod_cast cfDen_pos hx hx_irr m
      have h_log_sq : 2 * Real.log (cfDen x m : ℝ) ≤ (n : ℝ) * Real.log 10 := by
        have h1 : Real.log ((cfDen x m : ℝ) ^ 2) ≤ Real.log ((10 : ℝ) ^ n) :=
          Real.log_le_log (pow_pos hq_pos 2) h_den_sq
        rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h1
      have h_log_lo := (h_log_bounds m hm_ge_M₀ hm0).1
      have h_m_le : (m : ℝ) / (n : ℝ) ≤ Real.log 10 / (2 * (L - δ)) := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        nlinarith
      linarith

/-- **Lochs's theorem** (`Q1576235`): assuming Lévy's constant `π² / (12 log 2)` holds for
Lebesgue almost every `x ∈ (0, 1)`, the number `lochsCount x n` of continued fraction digits
determined by the first `n` decimal digits satisfies
`lim_{n→∞} lochsCount x n / n = 6 log 2 log 10 / π²` for Lebesgue almost every `x ∈ (0, 1)`. -/
theorem lochs_theorem
    (h_levy_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun m : ℕ => Real.log (cfDen x m : ℝ) / (m : ℝ)) atTop
        (nhds (Real.pi ^ 2 / (12 * Real.log 2)))) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun n : ℕ => (lochsCount x n : ℝ) / (n : ℝ)) atTop
        (nhds (6 * Real.log 2 * Real.log 10 / Real.pi ^ 2)) := by
  have h_mem_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have h_irr_ae : ∀ᵐ x ∂volume, Irrational x := by
    have h_rat_null : volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
      (Set.countable_range _).measure_zero volume
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h_rat_null
    simpa [Irrational] using hx
  have h_irr_res : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), Irrational x :=
    ae_restrict_of_ae h_irr_ae
  filter_upwards [h_mem_ae, h_irr_res, h_levy_ae] with x hx hx_irr h_levy
  exact lochs_theorem_of_levy hx hx_irr h_levy

end DistanceAndLochs

end LochsTheorem
