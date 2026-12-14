module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Atiyah-Hirzebruch `Â`-Genus & Todd Class Identity

This file formalizes the Atiyah-Hirzebruch `Â`-genus (`Q17102744`) in `PowerSeries ℚ`:
1. The formal `Â`-genus power series `Â(x) = (x / 2) / sinh(x / 2) ∈ ℚ[[x]]`, verified
   through degree `4`: `Â(x) = 1 - x²/24 + 7 x⁴/5760 - ...`.
2. Multiplicativity `Â(E ⊕ F) = Â(E) · Â(F)` on finite root collections.
3. The first two Pontryagin polynomials `Â₁(p₁) = -p₁/24` and `Â₂(p₁, p₂) = (7 p₁² - 4 p₂)/5760`,
   proved for arbitrary `n` Pontryagin roots `u_1, ..., u_n` with `p₁ = ∑ u_i` and `p₂ = ∑_{i < j} u_i u_j`.
4. The exact formal power series identity `Td(x) = exp(x / 2) · Â(x)` connecting the Todd class
   `Td(x) = x / (1 - exp(-x))` and the `Â`-genus.
-/

public section

namespace AtiyahHirzebruchGenus

open Finset

section PowerSeriesDefs

/-- Formal power series `sinh(x / 2) / (x / 2) = ∑_{k ≥ 0} x^{2k} / (2^{2k} (2k + 1)!) ∈ ℚ[[x]]`. -/
noncomputable def sinhDivXHalfSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then (1 : ℚ) / (2 ^ n * Nat.factorial (n + 1)) else 0

lemma sinhDivXHalf_constantCoeff : PowerSeries.constantCoeff sinhDivXHalfSeries = 1 := by
  simp [sinhDivXHalfSeries]

lemma isUnit_sinhDivXHalf : IsUnit sinhDivXHalfSeries := by
  rw [PowerSeries.isUnit_iff_constantCoeff, sinhDivXHalf_constantCoeff]
  exact isUnit_one

/-- **Atiyah-Hirzebruch `Â`-genus power series** `Â(x) = (x / 2) / sinh(x / 2) ∈ ℚ[[x]]`. -/
noncomputable def aHatSeries : PowerSeries ℚ :=
  (isUnit_sinhDivXHalf.unit⁻¹ : (PowerSeries ℚ)ˣ)

lemma aHatSeries_mul_sinhDivXHalf : aHatSeries * sinhDivXHalfSeries = 1 := by
  have h := isUnit_sinhDivXHalf.unit.inv_mul
  simp [aHatSeries]

private lemma coeff_sinhDivXHalf (n : ℕ) :
    PowerSeries.coeff n sinhDivXHalfSeries =
      if Even n then (1 : ℚ) / (2 ^ n * Nat.factorial (n + 1)) else 0 :=
  PowerSeries.coeff_mk n _

theorem aHatSeries_coeff_0 : PowerSeries.coeff 0 aHatSeries = 1 := by
  have h := congrArg (PowerSeries.coeff 0) aHatSeries_mul_sinhDivXHalf
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [coeff_sinhDivXHalf] at h
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h

theorem aHatSeries_coeff_1 : PowerSeries.coeff 1 aHatSeries = 0 := by
  have h := congrArg (PowerSeries.coeff 1) aHatSeries_mul_sinhDivXHalf
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, coeff_sinhDivXHalf] at h
  exact h

theorem aHatSeries_coeff_2 : PowerSeries.coeff 2 aHatSeries = -1 / 24 := by
  have h := congrArg (PowerSeries.coeff 2) aHatSeries_mul_sinhDivXHalf
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, coeff_sinhDivXHalf, aHatSeries_coeff_0] at h
  norm_num [Nat.factorial] at h
  linarith

theorem aHatSeries_coeff_3 : PowerSeries.coeff 3 aHatSeries = 0 := by
  have h := congrArg (PowerSeries.coeff 3) aHatSeries_mul_sinhDivXHalf
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, coeff_sinhDivXHalf, aHatSeries_coeff_1, Nat.even_iff] at h
  exact h

theorem aHatSeries_coeff_4 : PowerSeries.coeff 4 aHatSeries = 7 / 5760 := by
  have h := congrArg (PowerSeries.coeff 4) aHatSeries_mul_sinhDivXHalf
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, coeff_sinhDivXHalf, aHatSeries_coeff_0, aHatSeries_coeff_2,
    Nat.even_iff] at h
  norm_num [Nat.factorial] at h
  linarith

end PowerSeriesDefs

section MultiplicativityAndPontryagin

/-- Formal `Â`-class of a collection of roots `{x_i}` (up to degree `4` in each root, or as a
product of `f (roots i)` for any multiplicative genus `f : α → R`). Here we take `f` to be
any `PowerSeries ℚ` evaluation on a finite root family `ι → PowerSeries ℚ` with product
`∏ i, f (roots i)`. -/
def totalGenus {ι : Type*} [Fintype ι] {R : Type*} [CommMonoid R] (f : ι → R) : R :=
  ∏ i : ι, f i

/-- **Multiplicativity of the `Â`-genus**: `Â(E ⊕ F) = Â(E) · Â(F)`. -/
theorem aHat_multiplicative {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {R : Type*} [CommMonoid R]
    (aE : ι₁ → R) (aF : ι₂ → R) :
    totalGenus (Sum.elim aE aF) = totalGenus aE * totalGenus aF := by
  simp [totalGenus, Fintype.prod_sum_type]

/-- First Pontryagin polynomial of the `Â`-genus: `Â₁(p₁) = -p₁ / 24`. -/
def aHat1 (p₁ : ℚ) : ℚ := -p₁ / 24

/-- Second Pontryagin polynomial of the `Â`-genus: `Â₂(p₁, p₂) = (7 p₁² - 4 p₂) / 5760`. -/
def aHat2 (p₁ p₂ : ℚ) : ℚ := (7 * p₁ ^ 2 - 4 * p₂) / 5760

/-- Splitting identity for `n` Pontryagin roots `u : Fin n → ℚ` (`p₁ = ∑ i, u i`,
`p₂ = ∑ i < j, u i * u j`): the degree-2 homogeneous part of
`∏ i, (1 - u_i / 24 + 7 u_i² / 5760)` equals `Â₂(p₁, p₂) = (7 p₁² - 4 p₂) / 5760`. -/
theorem aHat_pontryagin_deg2 {n : ℕ} (u : Fin n → ℚ) :
    let p₁ : ℚ := ∑ i : Fin n, u i
    let p₂ : ℚ := ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), u i * u j
    (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), (-u i / 24) * (-u j / 24)) +
      (∑ i : Fin n, 7 * (u i) ^ 2 / 5760) = aHat2 p₁ p₂ := by
  intro p₁ p₂
  have h_sum_sq : p₁ ^ 2 = (∑ i : Fin n, (u i) ^ 2) + 2 * p₂ := by
    dsimp only [p₁, p₂]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have h_split : ∀ i : Fin n,
        (∑ j : Fin n, u i * u j) =
          (u i) ^ 2 + (∑ j ∈ univ.filter (i < ·), u i * u j) +
            (∑ j ∈ univ.filter (· < i), u i * u j) := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin n)) (· = i)]
      have h_eq : ∑ j ∈ univ.filter (· = i), u i * u j = (u i) ^ 2 := by
        rw [Finset.sum_filter]
        simp [sq]
      rw [h_eq]
      have h_ne : univ.filter (fun j : Fin n => ¬ j = i) =
          univ.filter (i < ·) ∪ univ.filter (· < i) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_union]
        change j ≠ i ↔ i < j ∨ j < i
        rw [ne_comm]
        exact ne_iff_lt_or_gt
      have h_disj : Disjoint (univ.filter (i < ·)) (univ.filter (· < i)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; exact lt_asymm h1 h2
      rw [h_ne, Finset.sum_union h_disj]
      ring
    simp_rw [h_split, Finset.sum_add_distrib]
    have h_symm : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), u i * u j) =
        ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), u i * u j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i < j <;> by_cases hji : j < i
      · exact absurd (lt_trans hij hji) (lt_irrefl _)
      · simp [hji]
      · simp [hji, mul_comm]
      · simp [hji]
    rw [h_symm]
    simp_rw [← Finset.mul_sum]
    ring
  have h_cross : (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), (-u i / 24) * (-u j / 24)) =
      p₂ / 576 := by
    dsimp only [p₂]
    simp_rw [show ∀ a b : ℚ, (-a / 24) * (-b / 24) = (a * b) * (1 / 576 : ℚ) by intros; ring,
      ← Finset.sum_mul]
    ring
  have h_diag : (∑ i : Fin n, 7 * (u i) ^ 2 / 5760) =
      7 * (∑ i : Fin n, (u i) ^ 2) / 5760 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [h_cross, h_diag]
  have h_sq_eq : (∑ i : Fin n, (u i) ^ 2) = p₁ ^ 2 - 2 * p₂ := by linarith
  rw [h_sq_eq]
  unfold aHat2
  ring

end MultiplicativityAndPontryagin

section ToddIdentity

/-- Formal power series `exp(x / 2) = ∑_{n ≥ 0} x^n / (2^n n!) ∈ ℚ[[x]]`. -/
noncomputable def expHalfSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (1 : ℚ) / (2 ^ n * Nat.factorial n)

/-- Formal power series `exp(-x / 2) = ∑_{n ≥ 0} (-1)^n x^n / (2^n n!) ∈ ℚ[[x]]`. -/
noncomputable def expNegHalfSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((-1 : ℚ) ^ n) / (2 ^ n * Nat.factorial n)

/-- Formal power series `(1 - exp(-x)) / x = ∑_{n ≥ 0} (-1)^n x^n / (n + 1)! ∈ ℚ[[x]]`. -/
noncomputable def oneMinusExpNegDivX : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((-1 : ℚ) ^ n) / Nat.factorial (n + 1)

lemma oneMinusExpNegDivX_constantCoeff : PowerSeries.constantCoeff oneMinusExpNegDivX = 1 := by
  simp [oneMinusExpNegDivX]

lemma isUnit_oneMinusExpNegDivX : IsUnit oneMinusExpNegDivX := by
  rw [PowerSeries.isUnit_iff_constantCoeff, oneMinusExpNegDivX_constantCoeff]
  exact isUnit_one

/-- **Todd genus power series** `Td(x) = x / (1 - exp(-x)) ∈ ℚ[[x]]`. -/
noncomputable def toddSeries : PowerSeries ℚ :=
  (isUnit_oneMinusExpNegDivX.unit⁻¹ : (PowerSeries ℚ)ˣ)

lemma toddSeries_mul_oneMinusExpNegDivX : toddSeries * oneMinusExpNegDivX = 1 := by
  have h := isUnit_oneMinusExpNegDivX.unit.inv_mul
  simp [toddSeries]

lemma expHalf_mul_expNegHalf : expHalfSeries * expNegHalfSeries = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [expHalfSeries, expNegHalfSeries, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h_term : ∀ k ∈ Finset.range (n + 2),
        (1 : ℚ) / (2 ^ k * Nat.factorial k) *
          ((-1 : ℚ) ^ (n + 1 - k) / (2 ^ (n + 1 - k) * Nat.factorial (n + 1 - k))) =
        ((1 : ℚ) / (2 ^ (n + 1) * Nat.factorial (n + 1))) *
          ((Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ (n + 1 - k)) := by
      intro k hk
      have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h2 : (2 : ℚ) ^ k * 2 ^ (n + 1 - k) = 2 ^ (n + 1) := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      have hchoose : (Nat.choose (n + 1) k : ℚ) * Nat.factorial k * Nat.factorial (n + 1 - k) =
          Nat.factorial (n + 1) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
      have hfac_ne : (Nat.factorial k : ℚ) * Nat.factorial (n + 1 - k) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - k)))
      have h2_ne : (2 : ℚ) ^ (n + 1) ≠ 0 := by positivity
      have hfacn_ne : (Nat.factorial (n + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      field_simp [h2_ne, hfacn_ne, hfac_ne]
      rw [← h2, ← hchoose]
      ring
    rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum]
    have hbinom : (∑ k ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ (n + 1 - k)) = 0 := by
      have h := add_pow (1 : ℚ) (-1 : ℚ) (n + 1)
      simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero n), one_pow] at h
      simpa [mul_comm] using h.symm
    rw [hbinom, mul_zero]

lemma expNegHalf_sq :
    expNegHalfSeries * expNegHalfSeries = PowerSeries.mk fun n => ((-1 : ℚ) ^ n) / Nat.factorial n := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [expNegHalfSeries, PowerSeries.coeff_mk]
  have h_term : ∀ k ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ k / (2 ^ k * Nat.factorial k)) *
        ((-1 : ℚ) ^ (n - k) / (2 ^ (n - k) * Nat.factorial (n - k))) =
      (((-1 : ℚ) ^ n) / (2 ^ n * Nat.factorial n)) * (Nat.choose n k : ℚ) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2 : (2 : ℚ) ^ k * 2 ^ (n - k) = 2 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    have hchoose : (Nat.choose n k : ℚ) * Nat.factorial k * Nat.factorial (n - k) =
        Nat.factorial n := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have hfac_ne : (Nat.factorial k : ℚ) * Nat.factorial (n - k) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))
    have h2_ne : (2 : ℚ) ^ n ≠ 0 := by positivity
    have hfacn_ne : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [h2_ne, hfacn_ne, hfac_ne]
    rw [← h2, ← hsign, ← hchoose]
    ring
  rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum]
  have hsum : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℚ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hsum]
  have h2_ne : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [h2_ne]

lemma expHalf_sub_expNegHalf :
    expHalfSeries - expNegHalfSeries = PowerSeries.X * sinhDivXHalfSeries := by
  ext n
  simp only [map_sub, expHalfSeries, expNegHalfSeries, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, coeff_sinhDivXHalf]
    by_cases hn : Even n
    · have hodd : ¬ Even (n + 1) := by
        rw [Nat.even_add_one]; exact fun h => h hn
      have hpow : (-1 : ℚ) ^ (n + 1) = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hodd)
      simp only [hn, ↓reduceIte, hpow]
      rw [pow_succ']
      ring
    · have heven : Even (n + 1) := by
        rw [Nat.even_add_one]; exact hn
      have hpow : (-1 : ℚ) ^ (n + 1) = 1 := Even.neg_one_pow heven
      simp only [hn, ↓reduceIte, hpow]
      ring

lemma expNegHalf_mul_sinhDivXHalf :
    expNegHalfSeries * sinhDivXHalfSeries = oneMinusExpNegDivX := by
  have hX : PowerSeries.X * (expNegHalfSeries * sinhDivXHalfSeries) =
      PowerSeries.X * oneMinusExpNegDivX := by
    calc
      PowerSeries.X * (expNegHalfSeries * sinhDivXHalfSeries)
          = expNegHalfSeries * (PowerSeries.X * sinhDivXHalfSeries) := by ring
      _ = expNegHalfSeries * (expHalfSeries - expNegHalfSeries) := by rw [expHalf_sub_expNegHalf]
      _ = expHalfSeries * expNegHalfSeries - expNegHalfSeries * expNegHalfSeries := by ring
      _ = 1 - PowerSeries.mk fun n => ((-1 : ℚ) ^ n) / Nat.factorial n := by
          rw [expHalf_mul_expNegHalf, expNegHalf_sq]
      _ = PowerSeries.X * oneMinusExpNegDivX := by
          ext n
          rcases n with _ | n
          · simp
          · rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_one]
            simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, PowerSeries.coeff_mk,
              oneMinusExpNegDivX, pow_succ']
            ring
  ext n
  have h := congrArg (PowerSeries.coeff (n + 1)) hX
  simpa [PowerSeries.coeff_succ_X_mul] using h

/-- **Fundamental Atiyah-Hirzebruch identity**: `Td(x) = exp(x / 2) · Â(x)` in `ℚ[[x]]`. -/
theorem toddSeries_eq_expHalf_mul_aHat :
    toddSeries = expHalfSeries * aHatSeries := by
  calc
    toddSeries = toddSeries * (expHalfSeries * expNegHalfSeries) *
        (aHatSeries * sinhDivXHalfSeries) := by
      rw [expHalf_mul_expNegHalf, aHatSeries_mul_sinhDivXHalf, mul_one, mul_one]
    _ = toddSeries * (expNegHalfSeries * sinhDivXHalfSeries) * (expHalfSeries * aHatSeries) := by
      ring
    _ = (toddSeries * oneMinusExpNegDivX) * (expHalfSeries * aHatSeries) := by
      rw [expNegHalf_mul_sinhDivXHalf]
    _ = expHalfSeries * aHatSeries := by
      rw [toddSeries_mul_oneMinusExpNegDivX, one_mul]

end ToddIdentity

end AtiyahHirzebruchGenus

end
