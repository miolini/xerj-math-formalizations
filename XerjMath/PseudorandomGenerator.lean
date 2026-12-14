module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic

/-!
# Yao's Next-Bit Theorem (Pseudorandom Generator Theorem)

This module formalizes Yao's next-bit theorem for finite distributions on `n`-bit strings
`Fin n → Bool`:
- `yao_next_bit_theorem`: If every next-bit predictor at every position `k : Fin n` has
  prediction advantage at most `ε` over `1 / 2`, then every distinguisher has distinguishing
  advantage at most `n * ε` between the distribution `D` and the uniform distribution on
  `Fin n → Bool`.
- `predictor_to_distinguisher`: Converse reduction constructing a distinguisher from any
  next-bit predictor with identical advantage.
-/

public section

namespace PseudorandomGenerator

/-- A probability distribution on `n`-bit strings `Fin n → Bool`. -/
structure BitDist (n : ℕ) where
  prob : (Fin n → Bool) → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x : Fin n → Bool, prob x = 1

/-- Uniform probability `(1/2)^n` of each `n`-bit string. -/
noncomputable def uniformProb (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n

lemma uniformProb_nonneg (n : ℕ) : 0 ≤ uniformProb n := by
  unfold uniformProb
  positivity

lemma sum_uniformProb (n : ℕ) : ∑ _ : Fin n → Bool, uniformProb n = 1 := by
  unfold uniformProb
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- Acceptance probability of distinguisher `A` under distribution `D`. -/
noncomputable def distinguishProb {n : ℕ} (D : BitDist n) (A : (Fin n → Bool) → Bool) : ℝ :=
  ∑ x : Fin n → Bool, D.prob x * (if A x then 1 else 0)

/-- Acceptance probability of distinguisher `A` under the uniform distribution on `Fin n → Bool`. -/
noncomputable def uniformAccProb {n : ℕ} (A : (Fin n → Bool) → Bool) : ℝ :=
  uniformProb n * ∑ u : Fin n → Bool, if A u then 1 else 0

/-- Distinguishing advantage of `A` between `D` and the uniform distribution. -/
noncomputable def distinguishAdv {n : ℕ} (D : BitDist n) (A : (Fin n → Bool) → Bool) : ℝ :=
  |distinguishProb D A - uniformAccProb A|

/-- The `k`-bit prefix of an `n`-bit string. -/
def prefixBits {n : ℕ} (k : Fin n) (x : Fin n → Bool) : Fin k.1 → Bool :=
  fun i => x ⟨i.1, Nat.lt_trans i.2 k.2⟩

/-- Prediction probability of next-bit predictor `P` at index `k` under distribution `D`. -/
noncomputable def predictProb {n : ℕ} (D : BitDist n) (k : Fin n)
    (P : (Fin k.1 → Bool) → Bool) : ℝ :=
  ∑ x : Fin n → Bool, D.prob x * (if P (prefixBits k x) = x k then 1 else 0)

/-- Prediction advantage of `P` at index `k` over random guessing (`1 / 2`). -/
noncomputable def predictAdv {n : ℕ} (D : BitDist n) (k : Fin n)
    (P : (Fin k.1 → Bool) → Bool) : ℝ :=
  |predictProb D k P - 1 / 2|

/-- Hybrid string taking its first `k` bits from `x` and remaining bits from `u`. -/
def splice {n : ℕ} (k : ℕ) (x u : Fin n → Bool) : Fin n → Bool :=
  fun i => if i.1 < k then x i else u i

/-- Acceptance probability of `A` on the `k`-th hybrid distribution. -/
noncomputable def hybridProb {n : ℕ} (D : BitDist n) (A : (Fin n → Bool) → Bool)
    (k : ℕ) : ℝ :=
  uniformProb n * ∑ x : Fin n → Bool, D.prob x * ∑ u : Fin n → Bool, if A (splice k x u) then 1 else 0

private lemma splice_zero {n : ℕ} (x u : Fin n → Bool) : splice 0 x u = u := by
  ext i
  simp [splice]

private lemma splice_self {n : ℕ} (x u : Fin n → Bool) : splice n x u = x := by
  ext i
  simp [splice, i.2]

private lemma hybridProb_zero {n : ℕ} (D : BitDist n) (A : (Fin n → Bool) → Bool) :
    hybridProb D A 0 = uniformAccProb A := by
  unfold hybridProb uniformAccProb
  simp_rw [splice_zero]
  rw [← Finset.sum_mul, D.sum_eq_one, one_mul]

private lemma hybridProb_self {n : ℕ} (D : BitDist n) (A : (Fin n → Bool) → Bool) :
    hybridProb D A n = distinguishProb D A := by
  unfold hybridProb distinguishProb
  simp_rw [splice_self]
  have hconst : ∀ x : Fin n → Bool,
      (∑ _ : Fin n → Bool, (if A x then (1 : ℝ) else 0)) =
        (2 ^ n : ℝ) * (if A x then 1 else 0) := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hconst]
  have hmul : uniformProb n * (∑ x : Fin n → Bool, D.prob x * (2 ^ n : ℝ)) =
      ∑ x : Fin n → Bool, D.prob x * (uniformProb n * (2 ^ n : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hu2 : uniformProb n * (2 ^ n : ℝ) = 1 := by
    unfold uniformProb
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc uniformProb n * (D.prob x * ((2 ^ n : ℝ) * if A x then 1 else 0))
      = D.prob x * (uniformProb n * (2 ^ n : ℝ)) * (if A x then 1 else 0) := by ring
    _ = D.prob x * (if A x then 1 else 0) := by rw [hu2, mul_one]

/-- Flip bit `k` of `u`. -/
private def flipAt {n : ℕ} (k : Fin n) (u : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = k then !(u k) else u i

private lemma flipAt_involutive {n : ℕ} (k : Fin n) :
    Function.Involutive (flipAt k : (Fin n → Bool) → (Fin n → Bool)) := by
  intro u
  ext i
  by_cases hi : i = k <;> simp [flipAt, hi]

private lemma sum_flipAt {n : ℕ} (k : Fin n) (f : (Fin n → Bool) → ℝ) :
    ∑ u : Fin n → Bool, f (flipAt k u) = ∑ u : Fin n → Bool, f u :=
  Fintype.sum_bijective (flipAt k) (flipAt_involutive k).bijective
    (fun u => f (flipAt k u)) f (fun _ => rfl)

private lemma splice_succ_flipAt {n : ℕ} (k : Fin n) (x u : Fin n → Bool) :
    splice (k.1 + 1) x (flipAt k u) = splice (k.1 + 1) x u := by
  ext i
  simp only [splice, flipAt]
  by_cases hik : i.1 < k.1 + 1
  · simp [hik]
  · have hne : i ≠ k := fun h => hik (by rw [h]; exact Nat.lt_succ_self k.1)
    simp [hik, hne]

private lemma splice_eq_of_eq {n : ℕ} (k : Fin n) (x u : Fin n → Bool) (huk : u k = x k) :
    splice k.1 x u = splice (k.1 + 1) x u := by
  ext i
  simp only [splice]
  by_cases hik : i.1 < k.1
  · have hik1 : i.1 < k.1 + 1 := Nat.lt_succ_of_lt hik
    simp [hik, hik1]
  · by_cases hik1 : i.1 < k.1 + 1
    · have heq : i = k := Fin.ext (by omega)
      simp [heq, huk]
    · simp [hik, hik1]

private lemma splice_from_prefix {n : ℕ} (k : Fin n) (x u : Fin n → Bool) :
    (fun i : Fin n => if h : i.1 < k.1 then prefixBits k x ⟨i.1, h⟩ else u i) = splice k.1 x u := by
  ext i
  simp only [splice, prefixBits]
  split_ifs <;> rfl

/-- Key single-step identity expressing `hybridProb D A (k + 1) - hybridProb D A k` as the
average prediction bias of a family of deterministic next-bit predictors `P_u`. -/
private lemma hybridProb_step {n : ℕ} (D : BitDist n) (A : (Fin n → Bool) → Bool) (k : Fin n) :
    hybridProb D A (k.1 + 1) - hybridProb D A k.1 =
      uniformProb n * ∑ u : Fin n → Bool,
        (predictProb D k (fun pref =>
          if A (fun i => if h : i.1 < k.1 then pref ⟨i.1, h⟩ else u i) then u k else !(u k)) - 1 / 2) := by
  let P : (Fin n → Bool) → (Fin k.1 → Bool) → Bool := fun u pref =>
    if A (fun i => if h : i.1 < k.1 then pref ⟨i.1, h⟩ else u i) then u k else !(u k)
  have hpoint : ∀ x u : Fin n → Bool,
      ((if P u (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2) +
        ((if P (flipAt k u) (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2) =
      ((if A (splice (k.1 + 1) x u) then (1 : ℝ) else 0) -
          (if A (splice k.1 x u) then (1 : ℝ) else 0)) +
        ((if A (splice (k.1 + 1) x (flipAt k u)) then (1 : ℝ) else 0) -
          (if A (splice k.1 x (flipAt k u)) then (1 : ℝ) else 0)) := by
    intro x u
    have hP1 : P u (prefixBits k x) = if A (splice k.1 x u) then u k else !(u k) := by
      dsimp only [P]
      rw [splice_from_prefix]
    have hP2 : P (flipAt k u) (prefixBits k x) =
        if A (splice k.1 x (flipAt k u)) then !(u k) else u k := by
      dsimp only [P]
      rw [splice_from_prefix]
      simp only [flipAt, ↓reduceIte, Bool.not_not]
    rw [hP1, hP2, splice_succ_flipAt]
    by_cases huk : u k = x k
    · have hs : splice k.1 x u = splice (k.1 + 1) x u := splice_eq_of_eq k x u huk
      rw [hs]
      cases hA1 : A (splice (k.1 + 1) x u) <;>
        cases hA2 : A (splice k.1 x (flipAt k u)) <;>
        cases hxk : x k <;> simp_all <;> norm_num
    · have hfk : flipAt k u k = x k := by
        simp only [flipAt, ↓reduceIte]
        cases h1 : u k <;> cases h2 : x k <;> simp_all
      have hs : splice k.1 x (flipAt k u) = splice (k.1 + 1) x (flipAt k u) :=
        splice_eq_of_eq k x (flipAt k u) hfk
      rw [hs, splice_succ_flipAt]
      cases hA1 : A (splice (k.1 + 1) x u) <;>
        cases hA2 : A (splice k.1 x u) <;>
        cases hxk : x k <;> simp_all <;> norm_num
  have hsum_u : ∀ x : Fin n → Bool,
      ∑ u : Fin n → Bool, ((if P u (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2) =
      ∑ u : Fin n → Bool, ((if A (splice (k.1 + 1) x u) then (1 : ℝ) else 0) -
        (if A (splice k.1 x u) then (1 : ℝ) else 0)) := by
    intro x
    have h2 : 2 * ∑ u : Fin n → Bool,
        ((if P u (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2) =
        2 * ∑ u : Fin n → Bool, ((if A (splice (k.1 + 1) x u) then (1 : ℝ) else 0) -
          (if A (splice k.1 x u) then (1 : ℝ) else 0)) := by
      calc 2 * ∑ u : Fin n → Bool,
              ((if P u (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2)
          = (∑ u : Fin n → Bool,
              ((if P u (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2)) +
            (∑ u : Fin n → Bool,
              ((if P (flipAt k u) (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2)) := by
              rw [sum_flipAt k (fun u => (if P u (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2),
                two_mul]
        _ = ∑ u : Fin n → Bool,
              (((if P u (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2) +
                ((if P (flipAt k u) (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2)) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ u : Fin n → Bool,
              (((if A (splice (k.1 + 1) x u) then (1 : ℝ) else 0) -
                  (if A (splice k.1 x u) then (1 : ℝ) else 0)) +
                ((if A (splice (k.1 + 1) x (flipAt k u)) then (1 : ℝ) else 0) -
                  (if A (splice k.1 x (flipAt k u)) then (1 : ℝ) else 0))) := by
              refine Finset.sum_congr rfl fun u _ => hpoint x u
        _ = (∑ u : Fin n → Bool, ((if A (splice (k.1 + 1) x u) then (1 : ℝ) else 0) -
                (if A (splice k.1 x u) then (1 : ℝ) else 0))) +
            (∑ u : Fin n → Bool, ((if A (splice (k.1 + 1) x (flipAt k u)) then (1 : ℝ) else 0) -
                (if A (splice k.1 x (flipAt k u)) then (1 : ℝ) else 0))) := by
              rw [Finset.sum_add_distrib]
        _ = 2 * ∑ u : Fin n → Bool, ((if A (splice (k.1 + 1) x u) then (1 : ℝ) else 0) -
                (if A (splice k.1 x u) then (1 : ℝ) else 0)) := by
              rw [sum_flipAt k (fun u => (if A (splice (k.1 + 1) x u) then (1 : ℝ) else 0) -
                (if A (splice k.1 x u) then (1 : ℝ) else 0)), two_mul]
    linarith
  have hswap : ∑ u : Fin n → Bool, (predictProb D k (P u) - 1 / 2) =
      ∑ x : Fin n → Bool, D.prob x * ∑ u : Fin n → Bool,
        ((if P u (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2) := by
    have hpred : ∀ u : Fin n → Bool, predictProb D k (P u) - 1 / 2 =
        ∑ x : Fin n → Bool, D.prob x * ((if P u (prefixBits k x) = x k then (1 : ℝ) else 0) - 1 / 2) := by
      intro u
      unfold predictProb
      calc (∑ x : Fin n → Bool, D.prob x * (if P u (prefixBits k x) = x k then 1 else 0)) - 1 / 2
          = (∑ x : Fin n → Bool, D.prob x * (if P u (prefixBits k x) = x k then 1 else 0)) -
              (∑ x : Fin n → Bool, D.prob x * (1 / 2)) := by
              rw [← Finset.sum_mul, D.sum_eq_one, one_mul]
        _ = ∑ x : Fin n → Bool, D.prob x * ((if P u (prefixBits k x) = x k then 1 else 0) - 1 / 2) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hpred, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [hsum_u, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  unfold hybridProb
  ring

/-- **Yao's Next-Bit Theorem**: If every deterministic next-bit predictor at every position
`k : Fin n` has advantage at most `ε` over `1 / 2`, then every distinguisher `A` has
distinguishing advantage at most `n * ε` between `D` and the uniform distribution. -/
theorem yao_next_bit_theorem {n : ℕ} (D : BitDist n) (ε : ℝ)
    (hpred : ∀ (k : Fin n) (P : (Fin k.1 → Bool) → Bool), predictAdv D k P ≤ ε)
    (A : (Fin n → Bool) → Bool) :
    distinguishAdv D A ≤ (n : ℝ) * ε := by
  unfold distinguishAdv
  rw [← hybridProb_self D A, ← hybridProb_zero D A]
  have htele : hybridProb D A n - hybridProb D A 0 =
      ∑ k : Fin n, (hybridProb D A (k.1 + 1) - hybridProb D A k.1) := by
    have h := Fin.sum_univ_eq_sum_range (fun k => hybridProb D A (k + 1) - hybridProb D A k) n
    rw [h, Finset.sum_range_sub (fun k => hybridProb D A k) n]
  rw [htele]
  have hstep_bound : ∀ k : Fin n, |hybridProb D A (k.1 + 1) - hybridProb D A k.1| ≤ ε := by
    intro k
    rw [hybridProb_step D A k, abs_mul, abs_of_nonneg (uniformProb_nonneg n)]
    calc uniformProb n * |∑ u : Fin n → Bool,
            (predictProb D k (fun pref =>
              if A (fun i => if h : i.1 < k.1 then pref ⟨i.1, h⟩ else u i) then u k else !(u k)) - 1 / 2)|
        ≤ uniformProb n * ∑ u : Fin n → Bool,
            |predictProb D k (fun pref =>
              if A (fun i => if h : i.1 < k.1 then pref ⟨i.1, h⟩ else u i) then u k else !(u k)) - 1 / 2| := by
            gcongr
            · exact uniformProb_nonneg n
            · exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ uniformProb n * ∑ _ : Fin n → Bool, ε := by
            gcongr
            · exact uniformProb_nonneg n
            · exact hpred k _
      _ = ε := by
            have h1 := sum_uniformProb n
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              mul_comm (uniformProb n) _, h1, one_mul]
  calc |∑ k : Fin n, (hybridProb D A (k.1 + 1) - hybridProb D A k.1)|
      ≤ ∑ k : Fin n, |hybridProb D A (k.1 + 1) - hybridProb D A k.1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, ε := Finset.sum_le_sum fun k _ => hstep_bound k
    _ = (n : ℝ) * ε := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Converse Reduction (Next-Bit Predictor to Distinguisher)**: Any next-bit predictor `P` at
position `k : Fin n` yields a distinguisher `A` whose distinguishing advantage equals the
prediction advantage of `P`. -/
theorem predictor_to_distinguisher {n : ℕ} (D : BitDist n) (k : Fin n)
    (P : (Fin k.1 → Bool) → Bool) :
    ∃ A : (Fin n → Bool) → Bool, distinguishAdv D A = predictAdv D k P := by
  refine ⟨fun x => decide (P (prefixBits k x) = x k), ?_⟩
  unfold distinguishAdv predictAdv distinguishProb uniformAccProb predictProb
  have hD : ∑ x : Fin n → Bool, D.prob x * (if decide (P (prefixBits k x) = x k) then 1 else 0) =
      ∑ x : Fin n → Bool, D.prob x * (if P (prefixBits k x) = x k then 1 else 0) := by
    refine Finset.sum_congr rfl fun x _ => by simp
  have hflip_prefix : ∀ u : Fin n → Bool, prefixBits k (flipAt k u) = prefixBits k u := by
    intro u
    ext i
    simp only [prefixBits, flipAt]
    have hne : (⟨i.1, Nat.lt_trans i.2 k.2⟩ : Fin n) ≠ k :=
      fun h => Nat.ne_of_lt i.2 (congrArg Fin.val h)
    simp [hne]
  have hU_sum : 2 * ∑ u : Fin n → Bool, (if decide (P (prefixBits k u) = u k) then (1 : ℝ) else 0) =
      ∑ _ : Fin n → Bool, (1 : ℝ) := by
    calc 2 * ∑ u : Fin n → Bool, (if decide (P (prefixBits k u) = u k) then (1 : ℝ) else 0)
        = (∑ u : Fin n → Bool, (if decide (P (prefixBits k u) = u k) then (1 : ℝ) else 0)) +
          (∑ u : Fin n → Bool,
            (if decide (P (prefixBits k (flipAt k u)) = (flipAt k u) k) then (1 : ℝ) else 0)) := by
            rw [sum_flipAt k (fun u => if decide (P (prefixBits k u) = u k) then (1 : ℝ) else 0),
              two_mul]
      _ = ∑ u : Fin n → Bool,
            ((if decide (P (prefixBits k u) = u k) then (1 : ℝ) else 0) +
              (if decide (P (prefixBits k (flipAt k u)) = (flipAt k u) k) then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ _ : Fin n → Bool, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hflip_prefix u]
            simp only [flipAt, ↓reduceIte]
            cases hP : P (prefixBits k u) <;> cases huk : u k <;> simp
  have hU : uniformProb n * ∑ u : Fin n → Bool,
      (if decide (P (prefixBits k u) = u k) then (1 : ℝ) else 0) = 1 / 2 := by
    have hsum1 : ∑ u : Fin n → Bool, (if decide (P (prefixBits k u) = u k) then (1 : ℝ) else 0) =
        (∑ _ : Fin n → Bool, (1 : ℝ)) / 2 := by linarith
    rw [hsum1, ← mul_div_assoc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 := sum_uniformProb n
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    rw [mul_comm (uniformProb n) _, h1, one_div]
  rw [hD, hU]

end PseudorandomGenerator

end
