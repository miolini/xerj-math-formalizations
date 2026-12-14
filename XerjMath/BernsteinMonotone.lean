module

public import Mathlib

/-!
# Bernstein's Theorem on Completely Monotone Functions and Hausdorff Moment Theorem

This file formalizes:
1. **Hausdorff's moment theorem** (`Q3527015`): a sequence `μ : ℕ → ℝ` is completely monotone
   (`∀ n k, 0 ≤ (-1)^k * Δ^k μ n`) if and only if there exists a finite positive Borel measure `ν`
   on `Set.Icc (0 : ℝ) 1` such that `∀ n, μ n = ∫ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ^ n ∂ν`.
2. **Bernstein's theorem** for completely monotone functions on `[0, ∞)`: every function
   `f : ℝ → ℝ` continuous on `[0, ∞)`, smooth on `(0, ∞)`, and satisfying
   `∀ k x, 0 < x → 0 ≤ (-1)^k * iteratedDeriv k f x` is the Laplace transform
   `f x = ∫ t : Set.Ici (0 : ℝ), Real.exp (-(t : ℝ) * x) ∂ν` of a finite positive Borel
   measure `ν` on `[0, ∞)`.
-/

public section

namespace BernsteinMonotone

open MeasureTheory Filter Topology Polynomial Finset Set
open scoped unitInterval CompactlySupported ENNReal

/-- Forward difference operator `Δ μ n = μ (n + 1) - μ n`. -/
def fwdDiff (μ : ℕ → ℝ) (n : ℕ) : ℝ := μ (n + 1) - μ n

/-- A sequence `μ : ℕ → ℝ` is **completely monotone** if `(-1)^k * Δ^k μ n ≥ 0` for all `n, k`. -/
def IsCompletelyMonotoneSeq (μ : ℕ → ℝ) : Prop :=
  ∀ n k : ℕ, 0 ≤ (-1 : ℝ) ^ k * (fwdDiff^[k] μ n)

/-- Binomial expansion of `(-1)^k * Δ^k μ n`. -/
theorem fwdDiff_binomial (μ : ℕ → ℝ) (n k : ℕ) :
    (-1 : ℝ) ^ k * (fwdDiff^[k] μ n) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * μ (n + j) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [fwdDiff, pow_succ]
    have h1 := ih (n + 1)
    have h2 := ih n
    have hlhs : (-1 : ℝ) ^ k * (-1) * (fwdDiff^[k] μ (n + 1) - fwdDiff^[k] μ n) =
        (-1 : ℝ) ^ k * fwdDiff^[k] μ n - (-1 : ℝ) ^ k * fwdDiff^[k] μ (n + 1) := by ring
    rw [hlhs, h1, h2]
    have hR : ∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * μ (n + j) =
        μ n + ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) * μ (n + (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
      ring
    rw [hR]
    have hterm : ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) * μ (n + (j + 1)) =
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) * μ (n + (j + 1))) -
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * μ (n + 1 + j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      have hidx : n + (j + 1) = n + 1 + j := by ring
      rw [hidx]
      ring
    rw [hterm]
    have hshift : μ n + ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) * μ (n + (j + 1)) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * μ (n + j) := by
      have hL := Finset.sum_range_succ'
        (fun j => (-1 : ℝ) ^ j * (k.choose j : ℝ) * μ (n + j)) k
      have hR' := Finset.sum_range_succ
        (fun j => (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) * μ (n + (j + 1))) k
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero,
        Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul] at hL hR'
      have hR2 := Finset.sum_range_succ
        (fun j => (-1 : ℝ) ^ j * (k.choose j : ℝ) * μ (n + j)) k
      linarith
    linarith

private theorem integrable_range_sum {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (n : ℕ) (f : ℕ → α → ℝ) (hf : ∀ j ∈ Finset.range n, Integrable (f j) ν) :
    Integrable (fun t => ∑ j ∈ Finset.range n, f j t) ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj => hf j (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hj)))).add
      (hf n (Finset.mem_range.2 (Nat.lt_succ_self n)))

private theorem integral_range_sum {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (n : ℕ) (f : ℕ → α → ℝ) (hf : ∀ j ∈ Finset.range n, Integrable (f j) ν) :
    ∫ t, (∑ j ∈ Finset.range n, f j t) ∂ν = ∑ j ∈ Finset.range n, ∫ t, f j t ∂ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_range_sum ν n f fun j hj =>
        hf j (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hj))))
      (hf n (Finset.mem_range.2 (Nat.lt_succ_self n)))]
    rw [ih fun j hj => hf j (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hj)))]

private theorem tendsto_range_sum (n : ℕ) (f : ℕ → ℕ → ℝ) (l : ℕ → ℝ)
    (hf : ∀ j ∈ Finset.range n, Tendsto (f j) atTop (𝓝 (l j))) :
    Tendsto (fun N => ∑ j ∈ Finset.range n, f j N) atTop (𝓝 (∑ j ∈ Finset.range n, l j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj => hf j (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hj)))).add
      (hf n (Finset.mem_range.2 (Nat.lt_succ_self n)))

private theorem tendsto_range_prod (n : ℕ) (f : ℕ → ℕ → ℝ) (l : ℕ → ℝ)
    (hf : ∀ j ∈ Finset.range n, Tendsto (f j) atTop (𝓝 (l j))) :
    Tendsto (fun N => ∏ j ∈ Finset.range n, f j N) atTop (𝓝 (∏ j ∈ Finset.range n, l j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.prod_range_succ]
    exact (ih fun j hj => hf j (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hj)))).mul
      (hf n (Finset.mem_range.2 (Nat.lt_succ_self n)))

/-- Reverse direction of Hausdorff's moment theorem: moment sequences of finite Borel measures
on `[0, 1]` are completely monotone. -/
theorem hausdorff_moment_bwd {μ : ℕ → ℝ} (ν : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure ν]
    (hμ : ∀ n : ℕ, μ n = ∫ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ^ n ∂ν) :
    IsCompletelyMonotoneSeq μ := by
  intro n k
  rw [fwdDiff_binomial]
  simp_rw [hμ]
  have hint : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun t : Set.Icc (0 : ℝ) 1 => (-1 : ℝ) ^ j * (k.choose j : ℝ) * (t : ℝ) ^ (n + j)) ν := by
    intro j _
    exact ((continuous_subtypeVal.pow (n + j)).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_int : ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (k.choose j : ℝ) * ∫ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ^ (n + j) ∂ν =
      ∫ t : Set.Icc (0 : ℝ) 1,
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (t : ℝ) ^ (n + j) ∂ν := by
    simp_rw [← integral_const_mul]
    exact (integral_range_sum ν (k + 1) _ hint).symm
  rw [hsum_int]
  refine integral_nonneg fun t => ?_
  have hpow : ∀ j : ℕ, (-1 : ℝ) ^ j * (k.choose j : ℝ) * (t : ℝ) ^ (n + j) =
      (t : ℝ) ^ n * ((-(t : ℝ)) ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) := by
    intro j
    rw [pow_add, neg_eq_neg_one_mul, mul_pow, one_pow, mul_one]
    ring
  simp_rw [hpow, ← Finset.mul_sum]
  rw [← add_pow (-(t : ℝ)) 1 k, show -(t : ℝ) + 1 = 1 - (t : ℝ) by ring]
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  exact mul_nonneg (pow_nonneg ht0 n) (pow_nonneg (sub_nonneg.2 ht1) k)

/-- Polynomial-to-falling-factorial expansion: `(k : ℝ)^m` is a linear combination of
`k.descFactorial r` for `r ≤ m`, with leading coefficient `1`. -/
private theorem nat_pow_eq_sum_descFactorial (m : ℕ) :
    ∃ a : ℕ → ℝ, a m = 1 ∧ ∀ k : ℕ,
      (k : ℝ) ^ m = ∑ r ∈ Finset.range (m + 1), a r * (k.descFactorial r : ℝ) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, rfl, fun k => by simp⟩
  | succ m ih =>
    rcases ih with ⟨a, ham, ha⟩
    let b : ℕ → ℝ := fun r =>
      (if r = 0 then 0 else a (r - 1)) + (if r ≤ m then (r : ℝ) * a r else 0)
    refine ⟨b, ?_, fun k => ?_⟩
    · simp [b, ham]
    · have hrec : ∀ r : ℕ, (k : ℝ) * (k.descFactorial r : ℝ) =
          (k.descFactorial (r + 1) : ℝ) + (r : ℝ) * (k.descFactorial r : ℝ) := by
        intro r
        have hk : k.descFactorial (r + 1) + r * k.descFactorial r = k * k.descFactorial r := by
          rw [Nat.descFactorial_succ]
          rcases lt_or_ge k r with hlt | hge
          · simp [Nat.descFactorial_eq_zero_iff_lt.2 hlt]
          · zify [hge]
            ring
        exact_mod_cast hk.symm
      calc (k : ℝ) ^ (m + 1) = (k : ℝ) * (k : ℝ) ^ m := by rw [pow_succ']
        _ = ∑ r ∈ Finset.range (m + 1), a r * ((k : ℝ) * (k.descFactorial r : ℝ)) := by
            rw [ha k, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = (∑ r ∈ Finset.range (m + 1), a r * (k.descFactorial (r + 1) : ℝ)) +
            (∑ r ∈ Finset.range (m + 1), ((r : ℝ) * a r) * (k.descFactorial r : ℝ)) := by
            simp_rw [hrec, mul_add, Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r ∈ Finset.range (m + 2), b r * (k.descFactorial r : ℝ) := by
            have h1 : ∑ r ∈ Finset.range (m + 2),
                (if r = 0 then (0 : ℝ) else a (r - 1)) * (k.descFactorial r : ℝ) =
                ∑ r ∈ Finset.range (m + 1), a r * (k.descFactorial (r + 1) : ℝ) := by
              rw [Finset.sum_range_succ']
              simp
            have h2 : ∑ r ∈ Finset.range (m + 2),
                (if r ≤ m then (r : ℝ) * a r else 0) * (k.descFactorial r : ℝ) =
                ∑ r ∈ Finset.range (m + 1), ((r : ℝ) * a r) * (k.descFactorial r : ℝ) := by
              rw [Finset.sum_range_succ]
              simp only [Nat.not_succ_le_self, ↓reduceIte, zero_mul, add_zero]
              refine Finset.sum_congr rfl fun r hr => by
                rw [Finset.mem_range] at hr
                simp [Nat.lt_succ_iff.1 hr]
            rw [← h1, ← h2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [b, add_mul]

/-- Falling-factorial identity for Bernstein polynomials: for `N ≥ r`,
`∑ k ∈ range (N + 1), (k.descFactorial r / N.descFactorial r) * bernsteinPolynomial ℝ N k = X^r`. -/
private theorem sum_descFactorial_mul_bernsteinPolynomial (N r : ℕ) (hr : r ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
      Polynomial.C ((k.descFactorial r : ℝ) / (N.descFactorial r : ℝ)) * bernsteinPolynomial ℝ N k =
      Polynomial.X ^ r := by
  have hN_ne : (N.descFactorial r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 hr).ne'
  have hterm : ∀ k ∈ Finset.range (N + 1),
      Polynomial.C ((k.descFactorial r : ℝ) / (N.descFactorial r : ℝ)) * bernsteinPolynomial ℝ N k =
      if r ≤ k then Polynomial.X ^ r * bernsteinPolynomial ℝ (N - r) (k - r) else 0 := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    by_cases hrk : r ≤ k
    · simp only [hrk, ↓reduceIte]
      simp only [bernsteinPolynomial]
      have hcomb : (k.descFactorial r : ℝ) * (N.choose k : ℝ) =
          (N.descFactorial r : ℝ) * ((N - r).choose (k - r) : ℝ) := by
        have h1 : k.descFactorial r = r.factorial * k.choose r := Nat.descFactorial_eq_factorial_mul_choose k r
        have h2 : N.descFactorial r = r.factorial * N.choose r := Nat.descFactorial_eq_factorial_mul_choose N r
        have h3 : N.choose k * k.choose r = N.choose r * (N - r).choose (k - r) :=
          Nat.choose_mul hrk
        have hnat : k.descFactorial r * N.choose k = N.descFactorial r * (N - r).choose (k - r) := by
          rw [h1, h2, mul_assoc, mul_comm (k.choose r), h3]
          ring
        exact_mod_cast hnat
      have hpow1 : k = r + (k - r) := (Nat.add_sub_of_le hrk).symm
      have hpow2 : N - (r + (k - r)) = (N - r) - (k - r) := by omega
      have hLHS : Polynomial.C ((k.descFactorial r : ℝ) / (N.descFactorial r : ℝ)) *
          ((N.choose k : ℝ[X]) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (N - k)) =
          Polynomial.C (((k.descFactorial r : ℝ) * (N.choose k : ℝ)) / (N.descFactorial r : ℝ)) *
            (Polynomial.X ^ r * Polynomial.X ^ (k - r) *
              (1 - Polynomial.X) ^ ((N - r) - (k - r))) := by
        conv_lhs =>
          rw [hpow1, pow_add, hpow2, ← Polynomial.C_eq_natCast]
        rw [← hpow1]
        have hC_assoc : Polynomial.C ((k.descFactorial r : ℝ) / (N.descFactorial r : ℝ)) *
            (Polynomial.C (N.choose k : ℝ) * (Polynomial.X ^ r * Polynomial.X ^ (k - r)) *
              (1 - Polynomial.X) ^ (N - r - (k - r))) =
            Polynomial.C ((k.descFactorial r : ℝ) * (N.choose k : ℝ) / (N.descFactorial r : ℝ)) *
              (Polynomial.X ^ r * Polynomial.X ^ (k - r) *
                (1 - Polynomial.X) ^ (N - r - (k - r))) := by
          rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, div_mul_eq_mul_div]
          ring
        exact hC_assoc
      rw [hLHS, hcomb, mul_div_cancel_left₀ _ hN_ne, ← Polynomial.C_eq_natCast]
      ring
    · simp only [hrk, ↓reduceIte]
      have hk_lt : k < r := Nat.lt_of_not_ge hrk
      simp [Nat.descFactorial_eq_zero_iff_lt.2 hk_lt]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ k ∈ Finset.range (N + 1),
      (if r ≤ k then Polynomial.X ^ r * bernsteinPolynomial ℝ (N - r) (k - r) else 0) =
      ∑ k ∈ Finset.Ico r (N + 1), Polynomial.X ^ r * bernsteinPolynomial ℝ (N - r) (k - r) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : r ≤ N + 1)]
    have hzero : ∑ k ∈ Finset.range r,
        (if r ≤ k then Polynomial.X ^ r * bernsteinPolynomial ℝ (N - r) (k - r) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (not_le.2 hk)]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [ite_eq_left hk.1]
  rw [hsplit, Finset.sum_Ico_eq_sum_range]
  have hN_sub : N + 1 - r = N - r + 1 := by omega
  rw [hN_sub]
  simp_rw [Nat.add_sub_cancel_left, ← Finset.mul_sum, bernsteinPolynomial.sum, mul_one]

/-- Linear functional on `Polynomial ℝ` sending `X^n` to `μ n`. -/
noncomputable def momentFunctional (μ : ℕ → ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := p.sum fun i c => c * μ i
  map_add' p q := Polynomial.sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' a p := by
    simp only [smul_eq_mul, RingHom.id_apply]
    rw [Polynomial.sum_smul_index' _ _ _ (fun _ => zero_mul _)]
    change (p.sum fun n b => (a * b) * μ n) = a * p.sum fun i c => c * μ i
    simp only [mul_assoc, ← Finset.mul_sum, Polynomial.sum]

@[simp]
theorem momentFunctional_C_mul_X_pow (μ : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    momentFunctional μ (Polynomial.C c * Polynomial.X ^ n) = c * μ n := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  simp [momentFunctional, Polynomial.sum_monomial_index]

@[simp]
theorem momentFunctional_X_pow (μ : ℕ → ℝ) (n : ℕ) :
    momentFunctional μ (Polynomial.X ^ n) = μ n := by
  simpa using momentFunctional_C_mul_X_pow μ 1 n

@[simp]
theorem momentFunctional_one (μ : ℕ → ℝ) :
    momentFunctional μ 1 = μ 0 := by
  simpa using momentFunctional_X_pow μ 0

/-- `momentFunctional μ` evaluated on `bernsteinPolynomial ℝ N k` equals
`(N.choose k : ℝ) * ((-1)^(N - k) * Δ^{N - k} μ k)`. -/
theorem momentFunctional_bernstein (μ : ℕ → ℝ) (N k : ℕ) (_hk : k ≤ N) :
    momentFunctional μ (bernsteinPolynomial ℝ N k) =
      (N.choose k : ℝ) * ((-1 : ℝ) ^ (N - k) * (fwdDiff^[N - k] μ k)) := by
  simp only [bernsteinPolynomial]
  have hexp : (1 - Polynomial.X) ^ (N - k) =
      ∑ j ∈ Finset.range (N - k + 1),
        Polynomial.C ((-1 : ℝ) ^ j * ((N - k).choose j : ℝ)) * Polynomial.X ^ j := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, neg_eq_neg_one_mul, mul_pow,
      ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, mul_right_comm, ← Polynomial.C_mul]
  rw [hexp, Finset.mul_sum, map_sum]
  rw [fwdDiff_binomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : Polynomial.C (N.choose k : ℝ) * Polynomial.X ^ k *
      (Polynomial.C ((-1 : ℝ) ^ j * ((N - k).choose j : ℝ)) * Polynomial.X ^ j) =
      Polynomial.C ((N.choose k : ℝ) * ((-1 : ℝ) ^ j * ((N - k).choose j : ℝ))) *
        Polynomial.X ^ (k + j) := by
    simp only [Polynomial.C_mul, pow_add]
    ring_nf
  rw [← Polynomial.C_eq_natCast, hterm, momentFunctional_C_mul_X_pow]
  ring

theorem momentFunctional_bernstein_nonneg {μ : ℕ → ℝ} (hμ : IsCompletelyMonotoneSeq μ)
    (N k : ℕ) : 0 ≤ momentFunctional μ (bernsteinPolynomial ℝ N k) := by
  rcases le_or_gt k N with hk | hk
  · rw [momentFunctional_bernstein μ N k hk]
    exact mul_nonneg (Nat.cast_nonneg _) (hμ k (N - k))
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ hk, map_zero]

/-- The Bernstein polynomial approximation of `g : C(I, ℝ)` as a `Polynomial ℝ`. -/
noncomputable def bernsteinPolyApprox (N : ℕ) (g : C(I, ℝ)) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    Polynomial.C (g ⟨min ((k : ℝ) / max N 1) 1,
      ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩) * bernsteinPolynomial ℝ N k

private theorem bernsteinPolyApprox_toContinuousMapOn (N : ℕ) (g : C(I, ℝ)) (hN : 0 < N) :
    (bernsteinPolyApprox N g).toContinuousMapOn I = bernsteinApproximation N g := by
  ext x
  simp only [Polynomial.toContinuousMapOn_apply, bernsteinPolyApprox, bernsteinApproximation.apply]
  change (Polynomial.evalRingHom (x : ℝ)) (∑ k ∈ Finset.range (N + 1),
    Polynomial.C (g ⟨min ((k : ℝ) / max N 1) 1,
      ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩) * bernsteinPolynomial ℝ N k) = _
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmax : (max N 1 : ℝ) = N := by exact_mod_cast max_eq_left hN
  have hle : (k : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.2) (by positivity)
  have hpt : (⟨min ((k : ℝ) / max N 1) 1,
      ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩ : I) = bernstein.z k := by
    ext
    simp [hmax, min_eq_left hle, bernstein.z]
  rw [hpt, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  simp only [bernstein, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
    smul_eq_mul, mul_comm]

/-- Bernstein positive linear functional `Λ_N(g) = momentFunctional μ (bernsteinPolyApprox N g)`. -/
noncomputable def bernsteinFunctional (μ : ℕ → ℝ) (N : ℕ) (g : C(I, ℝ)) : ℝ :=
  momentFunctional μ (bernsteinPolyApprox N g)

theorem bernsteinFunctional_bound {μ : ℕ → ℝ} (hμ : IsCompletelyMonotoneSeq μ)
    (N : ℕ) (g : C(I, ℝ)) : |bernsteinFunctional μ N g| ≤ μ 0 * ‖g‖ := by
  simp only [bernsteinFunctional, bernsteinPolyApprox, map_sum]
  have hmul : ∀ k ∈ Finset.range (N + 1),
      momentFunctional μ (Polynomial.C (g ⟨min ((k : ℝ) / max N 1) 1,
        ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩) * bernsteinPolynomial ℝ N k) =
      g ⟨min ((k : ℝ) / max N 1) 1,
        ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩ *
        momentFunctional μ (bernsteinPolynomial ℝ N k) := by
    intro k _
    rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl hmul]
  calc |∑ k ∈ Finset.range (N + 1),
        g ⟨min ((k : ℝ) / max N 1) 1, ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩ *
          momentFunctional μ (bernsteinPolynomial ℝ N k)|
      ≤ ∑ k ∈ Finset.range (N + 1),
          |g ⟨min ((k : ℝ) / max N 1) 1, ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩ *
            momentFunctional μ (bernsteinPolynomial ℝ N k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), ‖g‖ * momentFunctional μ (bernsteinPolynomial ℝ N k) := by
          gcongr with k _
          rw [abs_mul, abs_of_nonneg (momentFunctional_bernstein_nonneg hμ N k)]
          exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g _)
            (momentFunctional_bernstein_nonneg hμ N k)
    _ = ‖g‖ * ∑ k ∈ Finset.range (N + 1), momentFunctional μ (bernsteinPolynomial ℝ N k) := by
          rw [← Finset.mul_sum]
    _ = ‖g‖ * momentFunctional μ (∑ k ∈ Finset.range (N + 1), bernsteinPolynomial ℝ N k) := by
          rw [map_sum]
    _ = μ 0 * ‖g‖ := by
          rw [bernsteinPolynomial.sum, momentFunctional_one, mul_comm]

theorem bernsteinFunctional_tendsto_X_pow (μ : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun N => bernsteinFunctional μ N ((Polynomial.X ^ m).toContinuousMapOn I))
      atTop (𝓝 (μ m)) := by
  obtain ⟨a, ham, ha⟩ := nat_pow_eq_sum_descFactorial m
  have hev : ∀ᶠ N : ℕ in atTop,
      bernsteinFunctional μ N ((Polynomial.X ^ m).toContinuousMapOn I) =
        ∑ r ∈ Finset.range (m + 1),
          a r * ((N.descFactorial r : ℝ) / (N : ℝ) ^ m) * μ r := by
    filter_upwards [eventually_ge_atTop (max m 1)] with N hN
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hm_le : m ≤ N := le_trans (le_max_left _ _) hN
    have hmax : (max N 1 : ℝ) = N := by exact_mod_cast max_eq_left hN_pos
    simp only [bernsteinFunctional, bernsteinPolyApprox, map_sum]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        momentFunctional μ (Polynomial.C (((Polynomial.X ^ m).toContinuousMapOn I)
          ⟨min ((k : ℝ) / max N 1) 1, ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩) *
          bernsteinPolynomial ℝ N k) =
        ∑ r ∈ Finset.range (m + 1),
          (a r * ((N.descFactorial r : ℝ) / (N : ℝ) ^ m)) *
            momentFunctional μ (Polynomial.C ((k.descFactorial r : ℝ) / (N.descFactorial r : ℝ)) *
              bernsteinPolynomial ℝ N k) := by
      intro k hk
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      have hle : (k : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
      have hval : ((Polynomial.X ^ m).toContinuousMapOn I)
          ⟨min ((k : ℝ) / max N 1) 1, ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩ =
          ((k : ℝ) / (N : ℝ)) ^ m := by
        simp [hmax, min_eq_left hle]
      rw [hval, div_pow, ha k, Finset.sum_div]
      have hC_sum : Polynomial.C (∑ r ∈ Finset.range (m + 1), a r * (k.descFactorial r : ℝ) / (N : ℝ) ^ m) *
          bernsteinPolynomial ℝ N k =
          ∑ r ∈ Finset.range (m + 1),
            (a r * ((N.descFactorial r : ℝ) / (N : ℝ) ^ m)) •
              (Polynomial.C ((k.descFactorial r : ℝ) / (N.descFactorial r : ℝ)) *
                bernsteinPolynomial ℝ N k) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range, Nat.lt_succ_iff] at hr
        have hN_desc_ne : (N.descFactorial r : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.descFactorial_pos.2 (hr.trans hm_le)).ne'
        rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
        congr 2
        field_simp [hN_desc_ne]
      rw [hC_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    rw [← Finset.mul_sum, ← map_sum, sum_descFactorial_mul_bernsteinPolynomial N r (hr.trans hm_le),
      momentFunctional_X_pow, mul_assoc]
  have hlim : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range (m + 1),
      a r * ((N.descFactorial r : ℝ) / (N : ℝ) ^ m) * μ r) atTop
      (𝓝 (∑ r ∈ Finset.range (m + 1), a r * (if r = m then (1 : ℝ) else 0) * μ r)) := by
    refine tendsto_range_sum (m + 1) _ _ fun r hr => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    refine (Tendsto.const_mul (a r) ?_).mul_const (μ r)
    by_cases hrm : r = m
    · subst hrm
      simp only [↓reduceIte]
      have hdesc : ∀ᶠ N : ℕ in atTop, (N.descFactorial r : ℝ) / (N : ℝ) ^ r =
          ∏ j ∈ Finset.range r, (1 - (j : ℝ) / (N : ℝ)) := by
        filter_upwards [eventually_ge_atTop (max r 1)] with N hN
        have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
        have hr_le : r ≤ N := le_trans (le_max_left _ _) hN
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        have hNpow : (N : ℝ) ^ r = ∏ _j ∈ Finset.range r, (N : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hNpow, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [Nat.cast_sub (by omega : j ≤ N), sub_div, div_self hN_ne]
      refine Tendsto.congr' (EventuallyEq.symm hdesc) ?_
      have hprod : Tendsto (fun N : ℕ => ∏ j ∈ Finset.range r, (1 - (j : ℝ) / (N : ℝ)))
          atTop (𝓝 (∏ _j ∈ Finset.range r, (1 : ℝ))) := by
        refine tendsto_range_prod r _ _ fun j _ => ?_
        have h0 : Tendsto (fun N : ℕ => (j : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.sub h0
      simpa using hprod
    · simp only [hrm, ↓reduceIte]
      have hrm_lt : r < m := lt_of_le_of_ne hr hrm
      have hbound : ∀ᶠ N : ℕ in atTop,
          ‖(N.descFactorial r : ℝ) / (N : ℝ) ^ m‖ ≤ (N : ℝ) ^ r / (N : ℝ) ^ m := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hnonneg : 0 ≤ (N.descFactorial r : ℝ) / (N : ℝ) ^ m := by positivity
        rw [Real.norm_of_nonneg hnonneg]
        gcongr
        exact_mod_cast Nat.descFactorial_le_pow N r
      have hlim0 : Tendsto (fun N : ℕ => (N : ℝ) ^ r / (N : ℝ) ^ m) atTop (𝓝 0) := by
        have hpow : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ r / (N : ℝ) ^ m = ((N : ℝ) ^ (m - r))⁻¹ := by
          intro N hN
          have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
          rw [show m = r + (m - r) by omega, pow_add]
          field_simp [hN_pos.ne']
          congr 1
          omega
        refine Tendsto.congr' (EventuallyEq.symm (by
          filter_upwards [eventually_ge_atTop 1] with N hN; exact hpow N hN)) ?_
        have hpow_top : Tendsto (fun N : ℕ => (N : ℝ) ^ (m - r)) atTop atTop :=
          (tendsto_pow_atTop (by omega : m - r ≠ 0)).comp tendsto_natCast_atTop_atTop
        exact tendsto_inv_atTop_zero.comp hpow_top
      exact squeeze_zero_norm' hbound hlim0
  have hsum_val : ∑ r ∈ Finset.range (m + 1), a r * (if r = m then (1 : ℝ) else 0) * μ r = μ m := by
    rw [Finset.sum_eq_single m]
    · simp [ham]
    · intro r _ hrm
      simp [hrm]
    · intro hm
      exfalso
      exact hm (Finset.mem_range.2 (Nat.lt_succ_self m))
  rw [hsum_val] at hlim
  exact hlim.congr' (EventuallyEq.symm hev)

/-- Every completely monotone sequence `μ` is the moment sequence of a finite positive
Borel measure `ν` on `Set.Icc (0 : ℝ) 1`. -/
theorem hausdorff_moment_fwd {μ : ℕ → ℝ} (hμ : IsCompletelyMonotoneSeq μ) :
    ∃ ν : Measure (Set.Icc (0 : ℝ) 1), IsFiniteMeasure ν ∧
      ∀ n : ℕ, μ n = ∫ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ^ n ∂ν := by
  -- Step 1: `momentFunctional μ` is bounded on polynomials by `μ 0 * ‖p‖_∞`
  have hpoly_tendsto : ∀ p : Polynomial ℝ,
      Tendsto (fun N => bernsteinFunctional μ N (p.toContinuousMapOn I))
        atTop (𝓝 (momentFunctional μ p)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
        have hlin : ∀ N, bernsteinFunctional μ N ((p + q).toContinuousMapOn I) =
          bernsteinFunctional μ N (p.toContinuousMapOn I) +
          bernsteinFunctional μ N (q.toContinuousMapOn I) := by
          intro N
          simp [bernsteinFunctional, bernsteinPolyApprox, add_mul, Finset.sum_add_distrib]
        simp_rw [hlin, map_add]
        exact hp.add hq
      | monomial n a =>
        have hlin : ∀ N, bernsteinFunctional μ N ((Polynomial.monomial n a).toContinuousMapOn I) =
            a * bernsteinFunctional μ N ((Polynomial.X ^ n).toContinuousMapOn I) := by
          intro N
          simp only [bernsteinFunctional, bernsteinPolyApprox, Polynomial.toContinuousMapOn_apply]
          simp [Polynomial.C_mul, ← Polynomial.smul_eq_C_mul, ← Finset.smul_sum]
        have hmon : momentFunctional μ (Polynomial.monomial n a) = a * μ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, momentFunctional_C_mul_X_pow]
        simp_rw [hlin, hmon]
        exact (bernsteinFunctional_tendsto_X_pow μ n).const_mul a
  have hpoly_bound : ∀ p : Polynomial ℝ,
      |momentFunctional μ p| ≤ μ 0 * ‖p.toContinuousMapOn I‖ := by
    intro p
    refine le_of_tendsto (hpoly_tendsto p).abs ?_
    exact Eventually.of_forall fun N => bernsteinFunctional_bound hμ N _
  -- Step 2: For every `g : C(I, ℝ)`, `bernsteinFunctional μ N g` is Cauchy, hence converges
  have hg_cauchy : ∀ g : C(I, ℝ), CauchySeq (fun N => bernsteinFunctional μ N g) := by
    intro g
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_cases hμ0 : μ 0 = 0
    · refine ⟨0, fun m _ n _ => ?_⟩
      have hm := bernsteinFunctional_bound hμ m g
      have hn := bernsteinFunctional_bound hμ n g
      rw [hμ0, zero_mul] at hm hn
      rw [Real.dist_eq]
      have hm0 : bernsteinFunctional μ m g = 0 := abs_nonpos_iff.1 hm
      have hn0 : bernsteinFunctional μ n g = 0 := abs_nonpos_iff.1 hn
      simpa [hm0, hn0] using hε
    · have hμ0_pos : 0 < μ 0 := lt_of_le_of_ne (by simpa using hμ 0 0) (Ne.symm hμ0)
      have hcauchy_app : CauchySeq (fun N => bernsteinApproximation N g) :=
        (bernsteinApproximation_uniform g).cauchySeq
      rw [Metric.cauchySeq_iff] at hcauchy_app
      obtain ⟨N₀, hN₀⟩ := hcauchy_app (ε / (2 * μ 0)) (by positivity)
      refine ⟨max N₀ 1, fun m hm n hn => ?_⟩
      have hm1 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hm)
      have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
      have hm0 : N₀ ≤ m := le_trans (le_max_left _ _) hm
      have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have hdist := hN₀ m hm0 n hn0
      rw [dist_eq_norm] at hdist
      have hdiff : bernsteinFunctional μ m g - bernsteinFunctional μ n g =
          momentFunctional μ (bernsteinPolyApprox m g - bernsteinPolyApprox n g) := by
        simp [bernsteinFunctional, map_sub]
      rw [Real.dist_eq, hdiff]
      have hb := hpoly_bound (bernsteinPolyApprox m g - bernsteinPolyApprox n g)
      have hcmap : (bernsteinPolyApprox m g - bernsteinPolyApprox n g).toContinuousMapOn I =
          bernsteinApproximation m g - bernsteinApproximation n g := by
        ext x
        have hm' : (bernsteinPolyApprox m g).eval (x : ℝ) = bernsteinApproximation m g x :=
          congrArg (fun f : C(I, ℝ) => f x) (bernsteinPolyApprox_toContinuousMapOn m g hm1)
        have hn' : (bernsteinPolyApprox n g).eval (x : ℝ) = bernsteinApproximation n g x :=
          congrArg (fun f : C(I, ℝ) => f x) (bernsteinPolyApprox_toContinuousMapOn n g hn1)
        simp only [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
          FunLike.coe_sub, Pi.sub_apply, Polynomial.eval_sub]
        rw [hm', hn']
      rw [hcmap] at hb
      calc |momentFunctional μ (bernsteinPolyApprox m g - bernsteinPolyApprox n g)|
          ≤ μ 0 * ‖bernsteinApproximation m g - bernsteinApproximation n g‖ := hb
        _ < μ 0 * (ε / (2 * μ 0)) := by gcongr
        _ = ε / 2 := by field_simp [hμ0_pos.ne']
        _ < ε := half_lt_self hε
  have hg_conv : ∀ g : C(I, ℝ), ∃ l : ℝ, Tendsto (fun N => bernsteinFunctional μ N g) atTop (𝓝 l) :=
    fun g => cauchySeq_tendsto_of_complete (hg_cauchy g)
  let Λ_fun : C(I, ℝ) → ℝ := fun g => Classical.choose (hg_conv g)
  have hΛ_spec : ∀ g : C(I, ℝ), Tendsto (fun N => bernsteinFunctional μ N g) atTop (𝓝 (Λ_fun g)) :=
    fun g => Classical.choose_spec (hg_conv g)
  have hΛ_add : ∀ g₁ g₂ : C(I, ℝ), Λ_fun (g₁ + g₂) = Λ_fun g₁ + Λ_fun g₂ := by
    intro g₁ g₂
    have hlin : ∀ N, bernsteinFunctional μ N (g₁ + g₂) =
        bernsteinFunctional μ N g₁ + bernsteinFunctional μ N g₂ := by
      intro N
      simp only [bernsteinFunctional, bernsteinPolyApprox, FunLike.coe_add, Pi.add_apply,
        add_mul, Finset.sum_add_distrib, map_add]
    exact tendsto_nhds_unique (hΛ_spec (g₁ + g₂))
      (by simpa [hlin] using (hΛ_spec g₁).add (hΛ_spec g₂))
  have hΛ_smul : ∀ (c : ℝ) (g : C(I, ℝ)), Λ_fun (c • g) = c * Λ_fun g := by
    intro c g
    have hlin : ∀ N, bernsteinFunctional μ N (c • g) = c * bernsteinFunctional μ N g := by
      intro N
      simp only [bernsteinFunctional, bernsteinPolyApprox, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      simp_rw [Polynomial.C_mul, mul_assoc, ← Polynomial.smul_eq_C_mul, ← Finset.smul_sum,
        map_smul, smul_eq_mul]
    exact tendsto_nhds_unique (hΛ_spec (c • g))
      (by simpa [hlin] using (hΛ_spec g).const_mul c)
  have hΛ_nonneg : ∀ g : C(I, ℝ), 0 ≤ g → 0 ≤ Λ_fun g := by
    intro g hg
    refine ge_of_tendsto (hΛ_spec g) (Eventually.of_forall fun N => ?_)
    simp only [bernsteinFunctional, bernsteinPolyApprox, map_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    exact mul_nonneg (hg _) (momentFunctional_bernstein_nonneg hμ N k)
  -- Step 3: Apply Riesz-Markov-Kakutani on `C_c(I, ℝ)`
  let Λ_cc : C_c(I, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => Λ_fun g.toContinuousMap
      map_add' := fun g₁ g₂ => hΛ_add g₁.toContinuousMap g₂.toContinuousMap
      map_smul' := fun c g => hΛ_smul c g.toContinuousMap
      monotone' := fun g₁ g₂ hle => by
        have hsub : 0 ≤ Λ_fun (g₂.toContinuousMap - g₁.toContinuousMap) :=
          hΛ_nonneg _ (fun x => sub_nonneg.2 (hle x))
        have hlin : Λ_fun (g₂.toContinuousMap - g₁.toContinuousMap) =
            Λ_fun g₂.toContinuousMap - Λ_fun g₁.toContinuousMap := by
          rw [sub_eq_add_neg, hΛ_add, ← neg_one_smul ℝ g₁.toContinuousMap, hΛ_smul]
          ring
        linarith }
  let ν : Measure I := RealRMK.rieszMeasure Λ_cc
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    let one_cc : C_c(I, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
    have hle := RealRMK.rieszMeasure_le_of_eq_one Λ_cc (fun _ => zero_le_one) isCompact_univ
      (fun _ _ => rfl) (f := one_cc)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine ⟨ν, hν_fin, fun n => ?_⟩
  let mono_cc : C_c(I, ℝ) :=
    ⟨(Polynomial.X ^ n).toContinuousMapOn I, HasCompactSupport.of_compactSpace _⟩
  have hint := RealRMK.integral_rieszMeasure Λ_cc mono_cc
  have heq : Λ_cc mono_cc = μ n :=
    tendsto_nhds_unique (hΛ_spec _) (bernsteinFunctional_tendsto_X_pow μ n)
  rw [← heq, ← hint]
  simp [mono_cc, ν]

/-- **Hausdorff's moment theorem**: a sequence `μ : ℕ → ℝ` is completely monotone if and only
if it is the moment sequence of a finite positive Borel measure on `Set.Icc (0 : ℝ) 1`. -/
theorem hausdorff_moment_iff (μ : ℕ → ℝ) :
    IsCompletelyMonotoneSeq μ ↔
      ∃ ν : Measure (Set.Icc (0 : ℝ) 1), IsFiniteMeasure ν ∧
        ∀ n : ℕ, μ n = ∫ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ^ n ∂ν :=
  ⟨hausdorff_moment_fwd, fun ⟨ν, _, hμ⟩ => hausdorff_moment_bwd ν hμ⟩

/-!
### Part 2: Bernstein's Theorem for Completely Monotone Functions on `[0, ∞)`
-/

/-- A function `f : ℝ → ℝ` is **completely monotone** on `[0, ∞)` if it is continuous on `[0, ∞)`,
all its derivatives exist on `(0, ∞)`, and `(-1)^k * f^{(k)}(x) ≥ 0` for all `k : ℕ` and `x > 0`. -/
def IsCompletelyMonotoneFun (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧
    (∀ k : ℕ, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv k f) x) ∧
    (∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f x)

private theorem isCompletelyMonotoneFun_antitone {f : ℝ → ℝ} (hf : IsCompletelyMonotoneFun f)
    (k : ℕ) : AntitoneOn (fun x => (-1 : ℝ) ^ k * iteratedDeriv k f x) (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro x hx
    exact ((hf.2.1 k x hx).continuousAt.const_mul _).continuousWithinAt
  · intro x hx
    exact ((hf.2.1 k x (interior_subset hx)).const_mul _).differentiableWithinAt
  · intro x hx
    have hx_pos : 0 < x := interior_subset hx
    have hd : HasDerivAt (fun y => (-1 : ℝ) ^ k * iteratedDeriv k f y)
        ((-1 : ℝ) ^ k * iteratedDeriv (k + 1) f x) x := by
      rw [iteratedDeriv_succ]
      exact (hf.2.1 k x hx_pos).hasDerivAt.const_mul _
    rw [hd.deriv]
    have hnonneg := hf.2.2 (k + 1) x hx_pos
    rw [pow_succ] at hnonneg
    linarith

private theorem isCompletelyMonotoneFun_diff {f : ℝ → ℝ} (hf : IsCompletelyMonotoneFun f)
    {δ : ℝ} (hδ : 0 < δ) : IsCompletelyMonotoneFun (fun t => f t - f (t + δ)) := by
  have hdiff_eq : ∀ k : ℕ, ∀ x : ℝ, 0 < x →
      DifferentiableAt ℝ (iteratedDeriv k (fun t => f t - f (t + δ))) x ∧
        iteratedDeriv k (fun t => f t - f (t + δ)) x =
          iteratedDeriv k f x - iteratedDeriv k f (x + δ) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      refine ⟨?_, rfl⟩
      have hd1 := hf.2.1 0 x hx
      have hd2 := (hf.2.1 0 (x + δ) (by linarith)).comp x (differentiableAt_id.add_const δ)
      exact hd1.sub hd2
    | succ k ih =>
      intro x hx
      have h_eq_nhds : iteratedDeriv k (fun t => f t - f (t + δ)) =ᶠ[𝓝 x]
          fun t => iteratedDeriv k f t - iteratedDeriv k f (t + δ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact (ih y hy).2
      have hderiv_eq : ∀ y ∈ Set.Ioi (0 : ℝ),
          iteratedDeriv (k + 1) (fun t => f t - f (t + δ)) y =
            iteratedDeriv (k + 1) f y - iteratedDeriv (k + 1) f (y + δ) := by
        intro y hy
        have h_eq_y : iteratedDeriv k (fun t => f t - f (t + δ)) =ᶠ[𝓝 y]
            fun t => iteratedDeriv k f t - iteratedDeriv k f (t + δ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
          exact (ih z hz).2
        rw [iteratedDeriv_succ, h_eq_y.deriv_eq]
        have hd1 := (hf.2.1 k y hy).hasDerivAt
        have hd2 : HasDerivAt (fun t => iteratedDeriv k f (t + δ)) (iteratedDeriv (k + 1) f (y + δ)) y := by
          have hcomp := (hf.2.1 k (y + δ) (by linarith [show 0 < y from hy])).hasDerivAt.comp y
            (hasDerivAt_id y |>.add_const δ)
          simpa [Function.comp_def, iteratedDeriv_succ] using hcomp
        exact (hd1.sub hd2).deriv.trans (by rw [iteratedDeriv_succ])
      have h_eq_succ_nhds : iteratedDeriv (k + 1) (fun t => f t - f (t + δ)) =ᶠ[𝓝 x]
          fun y => iteratedDeriv (k + 1) f y - iteratedDeriv (k + 1) f (y + δ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact hderiv_eq y hy
      refine ⟨?_, hderiv_eq x hx⟩
      have hd1 := hf.2.1 (k + 1) x hx
      have hd2 := (hf.2.1 (k + 1) (x + δ) (by linarith)).comp x (differentiableAt_id.add_const δ)
      exact (hd1.sub hd2).congr_of_eventuallyEq h_eq_succ_nhds
  refine ⟨?_, fun k x hx => (hdiff_eq k x hx).1, fun k x hx => ?_⟩
  · refine hf.1.sub (hf.1.comp (continuous_id.add continuous_const).continuousOn ?_)
    intro t (ht : 0 ≤ t)
    change 0 ≤ t + δ
    linarith
  · rw [(hdiff_eq k x hx).2, mul_sub]
    have hant := isCompletelyMonotoneFun_antitone hf k
    exact sub_nonneg.2 (hant hx (by change 0 < x + δ; linarith) (by linarith))

/-- Sampling a completely monotone function on `[0, ∞)` at `n * δ` yields a completely
monotone sequence. -/
theorem sample_completely_monotone {f : ℝ → ℝ} (hf : IsCompletelyMonotoneFun f)
    {δ : ℝ} (hδ : 0 < δ) : IsCompletelyMonotoneSeq (fun n => f (n * δ)) := by
  have hfun : ∀ k : ℕ, IsCompletelyMonotoneFun
      (fun t => (-1 : ℝ) ^ k * (fwdDiff^[k] (fun m => f (t + m * δ)) 0)) := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      have heq : (fun t => (-1 : ℝ) ^ (k + 1) * (fwdDiff^[k + 1] (fun m => f (t + m * δ)) 0)) =
          fun t => ((-1 : ℝ) ^ k * (fwdDiff^[k] (fun m => f (t + m * δ)) 0)) -
            ((-1 : ℝ) ^ k * (fwdDiff^[k] (fun m => f ((t + δ) + m * δ)) 0)) := by
        ext t
        rw [Function.iterate_succ_apply']
        simp only [fwdDiff, pow_succ]
        have hshift : fwdDiff^[k] (fun m => f (t + m * δ)) 1 =
            fwdDiff^[k] (fun m => f (t + δ + m * δ)) 0 := by
          have h1 : ∀ (j : ℕ) (g : ℕ → ℝ) (m : ℕ),
              fwdDiff^[j] g (m + 1) = fwdDiff^[j] (fun r => g (r + 1)) m := by
            intro j
            induction j with
            | zero => intro g m; rfl
            | succ j ihj =>
              intro g m
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
              exact ihj (fwdDiff g) m
          have h2 := h1 k (fun m => f (t + m * δ)) 0
          simp only [zero_add] at h2
          rw [h2]
          have harg : (fun r : ℕ => f (t + ((r + 1 : ℕ) : ℝ) * δ)) =
              (fun m : ℕ => f (t + δ + (m : ℝ) * δ)) := by
            funext r
            congr 1
            push_cast
            ring
          rw [harg]
        rw [hshift]
        ring
      rw [heq]
      exact isCompletelyMonotoneFun_diff ih hδ
  intro n k
  have hpos_eval : ∀ t : ℝ, 0 < t → 0 ≤ (-1 : ℝ) ^ k * (fwdDiff^[k] (fun m => f (t + m * δ)) n) := by
    intro t ht
    have ht' : 0 < t + n * δ := by positivity
    have h0 := (hfun k).2.2 0 (t + n * δ) ht'
    simp only [iteratedDeriv_zero, pow_zero, one_mul] at h0
    have h1 : ∀ (j : ℕ) (g : ℕ → ℝ) (m : ℕ),
        fwdDiff^[j] g m = fwdDiff^[j] (fun r => g (m + r)) 0 := by
      intro j
      induction j with
      | zero => intro g m; simp
      | succ j ihj =>
        intro g m
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ihj (fwdDiff g) m
    rw [h1 k (fun m => f (t + m * δ)) n]
    have harg : (fun r : ℕ => f (t + ((n + r : ℕ) : ℝ) * δ)) = (fun r : ℕ => f (t + n * δ + r * δ)) := by
      funext r
      congr 1
      push_cast
      ring
    rw [← harg] at h0
    exact h0
  have hcont : ContinuousWithinAt
      (fun t : ℝ => (-1 : ℝ) ^ k * (fwdDiff^[k] (fun m => f (t + m * δ)) n)) (Set.Ici 0) 0 := by
    have hcon : ∀ t, (-1 : ℝ) ^ k * (fwdDiff^[k] (fun m => f (t + m * δ)) n) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (t + ((n + j : ℕ) : ℝ) * δ) := by
      intro t; exact fwdDiff_binomial _ n k
    simp_rw [hcon]
    have hsum_cont : ∀ m : ℕ, ContinuousWithinAt
        (fun t : ℝ => ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (t + ((n + j : ℕ) : ℝ) * δ))
        (Set.Ici 0) 0 := by
      intro m
      induction m with
      | zero => simp [continuousWithinAt_const]
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        refine ihm.add (continuousWithinAt_const.mul ?_)
        refine ContinuousWithinAt.comp (g := f)
          (f := fun t : ℝ => t + ((n + m : ℕ) : ℝ) * δ)
          (hf.1 (0 + ((n + m : ℕ) : ℝ) * δ)
            (add_nonneg le_rfl (mul_nonneg (Nat.cast_nonneg _) hδ.le)))
          (continuousWithinAt_id.add continuousWithinAt_const) ?_
        intro t (ht : 0 ≤ t)
        change 0 ≤ t + ((n + m : ℕ) : ℝ) * δ
        exact add_nonneg ht (mul_nonneg (Nat.cast_nonneg _) hδ.le)
    exact hsum_cont (k + 1)
  have htend : Tendsto (fun t : ℝ => (-1 : ℝ) ^ k * (fwdDiff^[k] (fun m => f (t + m * δ)) n))
      (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ k * (fwdDiff^[k] (fun m => f (0 + m * δ)) n))) :=
    hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (-1 : ℝ) ^ k * (fwdDiff^[k] (fun m => f (t + m * δ)) n) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hpos_eval t ht
  simpa using ge_of_tendsto htend hev

private theorem log_nonpos_of_mem_I {u : I} : -Real.log (u : ℝ) ≥ 0 := by
  by_cases hu : (u : ℝ) = 0
  · simp [hu]
  · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
    linarith [Real.log_nonpos hu_pos.le u.2.2]

private noncomputable def pullBackMap (N : ℕ) (hN : 0 < N) (g : (Set.Ici (0 : ℝ)) →C_c ℝ) : C(I, ℝ) where
  toFun u := if (u : ℝ) = 0 then 0 else g ⟨-Real.log (u : ℝ) * N,
    mul_nonneg log_nonpos_of_mem_I (Nat.cast_nonneg N)⟩
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : (u : ℝ) = 0
    · have hbdd : BddAbove (Subtype.val '' tsupport g) :=
        (g.hasCompactSupport'.isCompact.image continuous_subtypeVal).bddAbove
      obtain ⟨R0, hR0⟩ := hbdd
      set R : ℝ := max R0 1
      let U : Set I := {v : I | (v : ℝ) < Real.exp (-R / N)}
      have hU_open : IsOpen U := isOpen_lt continuous_subtypeVal continuous_const
      have huU : u ∈ U := by
        change (u : ℝ) < Real.exp (-R / N)
        rw [hu]
        exact Real.exp_pos _
      have hzero : ∀ v ∈ U, (if (v : ℝ) = 0 then (0 : ℝ) else
          g ⟨-Real.log (v : ℝ) * N, mul_nonneg log_nonpos_of_mem_I (Nat.cast_nonneg N)⟩) = 0 := by
        intro v hv
        by_cases hv0 : (v : ℝ) = 0
        · simp [hv0]
        · simp only [hv0, ↓reduceIte]
          have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 (Ne.symm hv0)
          have hlog_lt : Real.log (v : ℝ) < -R / N := by
            rw [← Real.log_exp (-R / N)]
            exact Real.log_lt_log hv_pos hv
          have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
          have ht_gt : R < -Real.log (v : ℝ) * N := by
            have := mul_lt_mul_of_pos_right hlog_lt hN_pos
            field_simp [hN_pos.ne'] at this
            linarith
          by_contra hne
          have hmem : (-Real.log (v : ℝ) * N) ∈ Subtype.val '' tsupport g :=
            ⟨_, subset_tsupport _ hne, rfl⟩
          have hle := hR0 hmem
          have hR0_le : R0 ≤ R := le_max_left _ _
          linarith
      have hconst : ContinuousAt (fun _ : I => (0 : ℝ)) u := continuousAt_const
      exact hconst.congr (eventually_of_mem (hU_open.mem_nhds huU) (fun v hv => (hzero v hv).symm))
    · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      let U : Set I := {v : I | 0 < (v : ℝ)}
      have hU_open : IsOpen U := isOpen_lt continuous_const continuous_subtypeVal
      have huU : u ∈ U := hu_pos
      let F : I → Set.Ici (0 : ℝ) := fun v =>
        ⟨-Real.log (v : ℝ) * N, mul_nonneg log_nonpos_of_mem_I (Nat.cast_nonneg N)⟩
      have hF_cont : ContinuousAt F u :=
        (((Real.continuousAt_log hu).comp continuous_subtypeVal.continuousAt).neg.mul
          continuousAt_const).codRestrict _
      have hcomp : ContinuousAt (fun v : I => g (F v)) u :=
        g.continuous.continuousAt.comp hF_cont
      refine hcomp.congr (eventually_of_mem (hU_open.mem_nhds huU) fun v (hv : 0 < (v : ℝ)) => ?_)
      simp [hv.ne', F]

private noncomputable def cutoffExp (R : ℕ) (x : ℝ) : (Set.Ici (0 : ℝ)) →C_c ℝ where
  toFun t := max 0 (min 1 ((R : ℝ) + 1 - (t : ℝ))) * Real.exp (-(t : ℝ) * x)
  continuous_toFun :=
    ((continuous_const.max (continuous_const.min
      (continuous_const.sub continuous_subtypeVal))).mul
      (Real.continuous_exp.comp (continuous_subtypeVal.neg.mul continuous_const)))
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (K := {t : Set.Ici (0 : ℝ) | (t : ℝ) ≤ (R : ℝ) + 1}) ?_ ?_
    · have h_eq : {t : Set.Ici (0 : ℝ) | (t : ℝ) ≤ (R : ℝ) + 1} =
          Subtype.val ⁻¹' Set.Icc (0 : ℝ) ((R : ℝ) + 1) := by
        ext t
        exact ⟨fun h => ⟨t.2, h⟩, fun h => h.2⟩
      rw [h_eq]
      exact (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
    · intro t ht
      rw [Function.mem_support] at ht
      change (t : ℝ) ≤ (R : ℝ) + 1
      by_contra hlt
      push Not at hlt
      apply ht
      have hle : (R : ℝ) + 1 - (t : ℝ) ≤ 0 := by linarith
      have hmin : min (1 : ℝ) ((R : ℝ) + 1 - (t : ℝ)) ≤ 0 := (min_le_right _ _).trans hle
      have hmax0 : max (0 : ℝ) (min 1 ((R : ℝ) + 1 - (t : ℝ))) = 0 := max_eq_left hmin
      rw [hmax0, zero_mul]

/-- **Bernstein's theorem** for completely monotone functions (`Q3527015`): every function
`f : ℝ → ℝ` continuous on `[0, ∞)` and smooth on `(0, ∞)` with `(-1)^k * f^{(k)}(x) ≥ 0`
is the Laplace transform `f x = ∫ t : Set.Ici (0 : ℝ), Real.exp (-(t : ℝ) * x) ∂ν` of a
finite positive Borel measure `ν` on `[0, ∞)`. -/
theorem bernstein_completely_monotone {f : ℝ → ℝ} (hf : IsCompletelyMonotoneFun f) :
    ∃ ν : Measure (Set.Ici (0 : ℝ)), IsFiniteMeasure ν ∧
      ∀ x : ℝ, 0 ≤ x → f x = ∫ t : Set.Ici (0 : ℝ), Real.exp (-(t : ℝ) * x) ∂ν := by
  have hf0_nonneg : 0 ≤ f 0 := by
    have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (hf.1 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using hf.2.2 0 t ht
  have hf_antitone_nonneg : ∀ x y : ℝ, 0 ≤ x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
        (hf.1 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      by_cases hy0 : y = 0
      · rw [hy0]
      · have hy_pos : 0 < y := lt_of_le_of_ne (hx.trans hxy) (Ne.symm hy0)
        have hant := isCompletelyMonotoneFun_antitone hf 0
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, f y ≤ f t := by
          filter_upwards [Ioo_mem_nhdsGT hy_pos] with t ht
          simpa using hant ht.1 hy_pos ht.2.le
        exact ge_of_tendsto hlim hev
    · have hant := isCompletelyMonotoneFun_antitone hf 0
      simpa using hant hx_pos (hx_pos.trans_le hxy) hxy
  -- Construct approximating measures `ν_N` on `I = [0, 1]` for `N ≥ 1`
  have hν_N : ∀ N : ℕ, ∃ ν_N : Measure I, IsFiniteMeasure ν_N ∧
      ∀ m : ℕ, f ((m : ℝ) / ((max N 1 : ℕ) : ℝ)) = ∫ u : I, (u : ℝ) ^ m ∂ν_N := by
    intro N
    have hN_pos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by positivity
    have hseq := sample_completely_monotone hf (one_div_pos.2 hN_pos)
    obtain ⟨ν_N, hfin, hmom⟩ := hausdorff_moment_fwd hseq
    refine ⟨ν_N, hfin, fun m => ?_⟩
    simpa [div_eq_mul_inv] using hmom m
  let νN : ℕ → Measure I := fun N => Classical.choose (hν_N N)
  have hνN_fin : ∀ N, IsFiniteMeasure (νN N) := fun N => (Classical.choose_spec (hν_N N)).1
  have hνN_mom : ∀ N m : ℕ, f ((m : ℝ) / ((max N 1 : ℕ) : ℝ)) = ∫ u : I, (u : ℝ) ^ m ∂(νN N) :=
    fun N m => (Classical.choose_spec (hν_N N)).2 m
  have hνN_univ : ∀ N : ℕ, (νN N) Set.univ = ENNReal.ofReal (f 0) := by
    intro N
    have h0 := hνN_mom N 0
    simp only [Nat.cast_zero, zero_div, pow_zero, integral_const, smul_eq_mul, mul_one,
      Measure.real_def] at h0
    have := hνN_fin N
    rw [← ENNReal.ofReal_toReal (measure_ne_top (νN N) Set.univ), h0]
  -- Define `Λ_N` on `C_c([0, ∞), ℝ)` and take an ultrafilter limit `Λ`
  let ΛN : ℕ → ((Set.Ici (0 : ℝ)) →C_c ℝ) → ℝ := fun N g =>
    ∫ u : I, pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) g u ∂(νN N)
  have hΛN_bound : ∀ g : (Set.Ici (0 : ℝ)) →C_c ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ N, |ΛN N g| ≤ f 0 * M := by
    intro g
    obtain ⟨M0, hM0⟩ := (g.hasCompactSupport'.isCompact.image g.continuous).bddAbove
    obtain ⟨m0, hm0⟩ := (g.hasCompactSupport'.isCompact.image g.continuous).bddBelow
    let M : ℝ := max 0 (max M0 (-m0))
    have hM_nonneg : 0 ≤ M := le_max_left _ _
    have hg_le : ∀ t, |g t| ≤ M := by
      intro t
      by_cases ht : t ∈ tsupport g
      · have hmem : g t ∈ g '' tsupport g := ⟨t, ht, rfl⟩
        rw [abs_le]
        exact ⟨by linarith [hm0 hmem, le_max_right M0 (-m0), le_max_right 0 (max M0 (-m0))],
          by linarith [hM0 hmem, le_max_left M0 (-m0), le_max_right 0 (max M0 (-m0))]⟩
      · have h0 : g t = 0 := image_eq_zero_of_notMem_tsupport ht
        rw [h0, abs_zero]
        exact hM_nonneg
    refine ⟨M, hM_nonneg, fun N => ?_⟩
    have := hνN_fin N
    calc |ΛN N g| ≤ ∫ u : I, |pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) g u| ∂(νN N) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _u : I, M ∂(νN N) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const M) (Eventually.of_forall fun u => ?_)
          dsimp only [pullBackMap, ContinuousMap.coe_mk]
          split_ifs
          · simpa using hM_nonneg
          · exact hg_le _
      _ = f 0 * M := by
          rw [integral_const, smul_eq_mul, Measure.real_def, hνN_univ N, ENNReal.toReal_ofReal hf0_nonneg]
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let Λ_fun : ((Set.Ici (0 : ℝ)) →C_c ℝ) → ℝ := fun g => limUnder (𝒰 : Filter ℕ) (fun N => ΛN N g)
  have hΛ_spec : ∀ g : (Set.Ici (0 : ℝ)) →C_c ℝ,
      Tendsto (fun N => ΛN N g) (𝒰 : Filter ℕ) (𝓝 (Λ_fun g)) := by
    intro g
    obtain ⟨M, _hM_nonneg, hM⟩ := hΛN_bound g
    have hmem : Set.Icc (-(f 0 * M)) (f 0 * M) ∈ 𝒰.map (fun N => ΛN N g) :=
      Filter.mem_map.2 (Eventually.of_forall fun N => abs_le.1 (hM N))
    obtain ⟨l, _hl_mem, hl_le⟩ := isCompact_Icc.ultrafilter_le_nhds
      (𝒰.map (fun N => ΛN N g)) (Filter.le_principal_iff.2 hmem)
    exact tendsto_nhds_limUnder ⟨l, hl_le⟩
  have hΛN_add : ∀ N g₁ g₂, ΛN N (g₁ + g₂) = ΛN N g₁ + ΛN N g₂ := by
    intro N g₁ g₂
    have := hνN_fin N
    have h1 : Integrable (pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) g₁) (νN N) :=
      (ContinuousMap.continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) g₂) (νN N) :=
      (ContinuousMap.continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum : (pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) (g₁ + g₂) : I → ℝ) =
        fun u => pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) g₁ u +
          pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) g₂ u := by
      ext u; dsimp only [pullBackMap, ContinuousMap.coe_mk]; split_ifs <;> simp
    simp only [ΛN, hsum, integral_add h1 h2]
  have hΛN_smul : ∀ N (c : ℝ) (g : (Set.Ici (0 : ℝ)) →C_c ℝ), ΛN N (c • g) = c * ΛN N g := by
    intro N c g
    have hsmul : (pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) (c • g) : I → ℝ) =
        fun u => c * pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) g u := by
      ext u; dsimp only [pullBackMap, ContinuousMap.coe_mk]
      split_ifs <;> simp [CompactlySupportedContinuousMap.coe_smul]
    simp only [ΛN, hsmul, integral_const_mul]
  let hΛ_cc : ((Set.Ici (0 : ℝ)) →C_c ℝ) →ₚ[ℝ] ℝ :=
    { toFun := Λ_fun
      map_add' := fun g₁ g₂ =>
        tendsto_nhds_unique (hΛ_spec (g₁ + g₂))
          (by simpa [hΛN_add] using (hΛ_spec g₁).add (hΛ_spec g₂))
      map_smul' := fun c g =>
        tendsto_nhds_unique (hΛ_spec (c • g))
          (by simpa [hΛN_smul] using (hΛ_spec g).const_mul c)
      monotone' := fun g₁ g₂ hle => by
        refine le_of_tendsto_of_tendsto (hΛ_spec g₁) (hΛ_spec g₂) (Eventually.of_forall fun N => ?_)
        have := hνN_fin N
        have h1 : Integrable (pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) g₁) (νN N) :=
          (ContinuousMap.continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have h2 : Integrable (pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) g₂) (νN N) :=
          (ContinuousMap.continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        refine integral_mono h1 h2 fun u => ?_
        dsimp only [pullBackMap, ContinuousMap.coe_mk]
        split_ifs
        · exact le_rfl
        · exact hle _ }
  have hΛ_cc_apply : ∀ g, hΛ_cc g = Λ_fun g := fun _ => rfl
  have : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  let ν : Measure (Set.Ici (0 : ℝ)) := RealRMK.rieszMeasure hΛ_cc
  have : Measure.Regular ν := RealRMK.regular_rieszMeasure hΛ_cc
  have hcutoff_bounds : ∀ (R : ℕ) (x : ℝ), 0 < x →
      f x - Real.exp (-(R : ℝ) * x / 2) * f 0 ≤ Λ_fun (cutoffExp R x) ∧
      Λ_fun (cutoffExp R x) ≤ f x := by
    intro R x hx
    have hN_ineq : ∀ N : ℕ, 1 ≤ N →
        f ((⌈(N : ℝ) * x⌉₊ : ℕ) / (N : ℝ)) -
          Real.exp (-(R : ℝ) * x / 2) * f ((⌊(N : ℝ) * (x / 2)⌋₊ : ℕ) / (N : ℝ)) ≤ ΛN N (cutoffExp R x) ∧
        ΛN N (cutoffExp R x) ≤ f ((⌊(N : ℝ) * x⌋₊ : ℕ) / (N : ℝ)) := by
      intro N hN
      have hmaxN : max N 1 = N := max_eq_left hN
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have := hνN_fin N
      have h_int_pull : Integrable (pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) (cutoffExp R x)) (νN N) :=
        (ContinuousMap.continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h_int_pow : ∀ m : ℕ, Integrable (fun u : I => (u : ℝ) ^ m) (νN N) := fun m =>
        (continuous_subtypeVal.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h_upper_pt : ∀ u : I,
          pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) (cutoffExp R x) u ≤
            (u : ℝ) ^ ⌊(N : ℝ) * x⌋₊ := by
        intro u
        dsimp only [pullBackMap, ContinuousMap.coe_mk, cutoffExp, CompactlySupportedContinuousMap.coe_mk]
        split_ifs with hu0
        · positivity
        · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
          have hchi_le : max (0 : ℝ) (min 1 ((R : ℝ) + 1 - (-Real.log (u : ℝ) * (max N 1 : ℕ)))) ≤ 1 :=
            max_le zero_le_one (min_le_left _ _)
          have hexp_eq : Real.exp (-(-Real.log (u : ℝ) * ((max N 1 : ℕ) : ℝ)) * x) = (u : ℝ) ^ ((N : ℝ) * x) := by
            have h_arg : -(-Real.log (u : ℝ) * ((max N 1 : ℕ) : ℝ)) * x =
                Real.log (u : ℝ) * ((N : ℝ) * x) := by
              rw [show ((max N 1 : ℕ) : ℝ) = N by exact_mod_cast hmaxN]
              ring
            rw [h_arg, Real.exp_mul, Real.exp_log hu_pos]
          have hexp_le : (u : ℝ) ^ ((N : ℝ) * x) ≤ (u : ℝ) ^ ⌊(N : ℝ) * x⌋₊ := by
            rw [← Real.rpow_natCast (u : ℝ) ⌊(N : ℝ) * x⌋₊]
            exact Real.rpow_le_rpow_of_exponent_ge hu_pos u.2.2 (Nat.floor_le (by positivity))
          calc max (0 : ℝ) (min 1 ((R : ℝ) + 1 - (-Real.log (u : ℝ) * (max N 1 : ℕ)))) *
                Real.exp (-(-Real.log (u : ℝ) * (max N 1 : ℕ)) * x)
              ≤ 1 * Real.exp (-(-Real.log (u : ℝ) * (max N 1 : ℕ)) * x) := by
                gcongr
            _ = (u : ℝ) ^ ((N : ℝ) * x) := by rw [one_mul, hexp_eq]
            _ ≤ (u : ℝ) ^ ⌊(N : ℝ) * x⌋₊ := hexp_le
      have h_lower_pt : ∀ u : I,
          (u : ℝ) ^ ⌈(N : ℝ) * x⌉₊ - Real.exp (-(R : ℝ) * x / 2) * (u : ℝ) ^ ⌊(N : ℝ) * (x / 2)⌋₊ ≤
            pullBackMap (max N 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) (cutoffExp R x) u := by
        intro u
        dsimp only [pullBackMap, ContinuousMap.coe_mk, cutoffExp, CompactlySupportedContinuousMap.coe_mk]
        split_ifs with hu0
        · have hceil_pos : 0 < ⌈(N : ℝ) * x⌉₊ := Nat.ceil_pos.2 (by positivity)
          rw [hu0, zero_pow hceil_pos.ne', zero_sub]
          have : 0 ≤ Real.exp (-(R : ℝ) * x / 2) * (0 : ℝ) ^ ⌊(N : ℝ) * (x / 2)⌋₊ := by positivity
          linarith
        · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
          have h_nonneg : 0 ≤ max (0 : ℝ) (min 1 ((R : ℝ) + 1 - (-Real.log (u : ℝ) * (max N 1 : ℕ)))) *
              Real.exp (-(-Real.log (u : ℝ) * (max N 1 : ℕ)) * x) := by positivity
          have hexp_eq : Real.exp (-(-Real.log (u : ℝ) * ((max N 1 : ℕ) : ℝ)) * x) = (u : ℝ) ^ ((N : ℝ) * x) := by
            have h_arg : -(-Real.log (u : ℝ) * ((max N 1 : ℕ) : ℝ)) * x =
                Real.log (u : ℝ) * ((N : ℝ) * x) := by
              rw [show ((max N 1 : ℕ) : ℝ) = N by exact_mod_cast hmaxN]
              ring
            rw [h_arg, Real.exp_mul, Real.exp_log hu_pos]
          have hceil_le : (u : ℝ) ^ ⌈(N : ℝ) * x⌉₊ ≤ (u : ℝ) ^ ((N : ℝ) * x) := by
            rw [← Real.rpow_natCast (u : ℝ) ⌈(N : ℝ) * x⌉₊]
            exact Real.rpow_le_rpow_of_exponent_ge hu_pos u.2.2 (Nat.le_ceil _)
          by_cases ht : -Real.log (u : ℝ) * N ≤ R
          · have hmin1 : min (1 : ℝ) ((R : ℝ) + 1 - (-Real.log (u : ℝ) * (max N 1 : ℕ))) = 1 := by
              rw [hmaxN]
              exact min_eq_left (by linarith)
            rw [hmin1, max_eq_right zero_le_one, one_mul, hexp_eq]
            have : 0 ≤ Real.exp (-(R : ℝ) * x / 2) * (u : ℝ) ^ ⌊(N : ℝ) * (x / 2)⌋₊ := by positivity
            linarith
          · push Not at ht
            have h1 : (u : ℝ) ^ ((N : ℝ) * (x / 2)) ≤ Real.exp (-(R : ℝ) * x / 2) := by
              rw [← Real.exp_log hu_pos, ← Real.exp_mul]
              apply Real.exp_le_exp.2
              have : R * (x / 2) < -Real.log (u : ℝ) * N * (x / 2) :=
                mul_lt_mul_of_pos_right ht (half_pos hx)
              linarith
            have h2 : (u : ℝ) ^ ((N : ℝ) * (x / 2)) ≤ (u : ℝ) ^ ⌊(N : ℝ) * (x / 2)⌋₊ := by
              rw [← Real.rpow_natCast (u : ℝ) ⌊(N : ℝ) * (x / 2)⌋₊]
              exact Real.rpow_le_rpow_of_exponent_ge hu_pos u.2.2 (Nat.floor_le (by positivity))
            have h3 : (u : ℝ) ^ ((N : ℝ) * x) = (u : ℝ) ^ ((N : ℝ) * (x / 2)) * (u : ℝ) ^ ((N : ℝ) * (x / 2)) := by
              rw [← Real.rpow_add hu_pos]
              congr 1; ring
            have h4 : (u : ℝ) ^ ((N : ℝ) * x) ≤ Real.exp (-(R : ℝ) * x / 2) * (u : ℝ) ^ ⌊(N : ℝ) * (x / 2)⌋₊ := by
              rw [h3]
              exact mul_le_mul h1 h2 (Real.rpow_nonneg hu_pos.le _) (Real.exp_pos _).le
            linarith
      constructor
      · have h_int_sub := (h_int_pow ⌈(N : ℝ) * x⌉₊).sub
            ((h_int_pow ⌊(N : ℝ) * (x / 2)⌋₊).const_mul (Real.exp (-(R : ℝ) * x / 2)))
        have h_mono := integral_mono h_int_sub h_int_pull h_lower_pt
        have h_lhs_eq : ∫ u : I, ((fun u : I => (u : ℝ) ^ ⌈(N : ℝ) * x⌉₊) -
            (fun u : I => Real.exp (-(R : ℝ) * x / 2) * (u : ℝ) ^ ⌊(N : ℝ) * (x / 2)⌋₊)) u ∂(νN N) =
            (∫ u : I, (u : ℝ) ^ ⌈(N : ℝ) * x⌉₊ ∂(νN N)) -
              Real.exp (-(R : ℝ) * x / 2) * ∫ u : I, (u : ℝ) ^ ⌊(N : ℝ) * (x / 2)⌋₊ ∂(νN N) := by
          rw [← integral_const_mul]
          exact integral_sub (h_int_pow _) ((h_int_pow _).const_mul _)
        rw [h_lhs_eq, ← hνN_mom N ⌈(N : ℝ) * x⌉₊, ← hνN_mom N ⌊(N : ℝ) * (x / 2)⌋₊] at h_mono
        have h_arg1 : (⌈(N : ℝ) * x⌉₊ : ℝ) / ((max N 1 : ℕ) : ℝ) = (⌈(N : ℝ) * x⌉₊ : ℝ) / (N : ℝ) := by
          rw [show ((max N 1 : ℕ) : ℝ) = N by exact_mod_cast hmaxN]
        have h_arg2 : (⌊(N : ℝ) * (x / 2)⌋₊ : ℝ) / ((max N 1 : ℕ) : ℝ) =
            (⌊(N : ℝ) * (x / 2)⌋₊ : ℝ) / (N : ℝ) := by
          rw [show ((max N 1 : ℕ) : ℝ) = N by exact_mod_cast hmaxN]
        rw [h_arg1, h_arg2] at h_mono
        exact h_mono
      · have h_mono := integral_mono h_int_pull (h_int_pow ⌊(N : ℝ) * x⌋₊) h_upper_pt
        rw [← hνN_mom N ⌊(N : ℝ) * x⌋₊] at h_mono
        have h_arg : (⌊(N : ℝ) * x⌋₊ : ℝ) / ((max N 1 : ℕ) : ℝ) = (⌊(N : ℝ) * x⌋₊ : ℝ) / (N : ℝ) := by
          rw [show ((max N 1 : ℕ) : ℝ) = N by exact_mod_cast hmaxN]
        rw [h_arg] at h_mono
        exact h_mono
    have htend_floor : Tendsto (fun N : ℕ => f ((⌊(N : ℝ) * x⌋₊ : ℕ) / (N : ℝ))) atTop (𝓝 (f x)) := by
      have harg : Tendsto (fun N : ℕ => (⌊(N : ℝ) * x⌋₊ : ℕ) / (N : ℝ)) atTop (𝓝 x) := by
        have h_lo : ∀ᶠ N : ℕ in atTop, x - 1 / (N : ℝ) ≤ (⌊(N : ℝ) * x⌋₊ : ℕ) / (N : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
          have h1 : (N : ℝ) * x - 1 < ⌊(N : ℝ) * x⌋₊ := Nat.sub_one_lt_floor _
          rw [le_div_iff₀ hN_pos]
          have h1' : (N : ℝ) * x - 1 < ⌊(N : ℝ) * x⌋₊ := h1
          nlinarith [show (1 / (N : ℝ)) * (N : ℝ) = 1 from one_div_mul_cancel hN_pos.ne']
        have h_hi : ∀ᶠ N : ℕ in atTop, (⌊(N : ℝ) * x⌋₊ : ℕ) / (N : ℝ) ≤ x := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
          rw [div_le_iff₀ hN_pos, mul_comm]
          exact Nat.floor_le (by positivity)
        have h_lim_lo : Tendsto (fun N : ℕ => x - 1 / (N : ℝ)) atTop (𝓝 x) := by
          have h0 : Tendsto (fun N : ℕ => x - (N : ℝ)⁻¹) atTop (𝓝 (x - 0)) :=
            tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          simpa [one_div] using h0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_lo tendsto_const_nhds h_lo h_hi
      exact (hf.1 x hx.le).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
          (Eventually.of_forall fun N => show 0 ≤ (⌊(N : ℝ) * x⌋₊ : ℝ) / (N : ℝ) by positivity))
    have htend_ceil : Tendsto (fun N : ℕ => f ((⌈(N : ℝ) * x⌉₊ : ℕ) / (N : ℝ))) atTop (𝓝 (f x)) := by
      have harg : Tendsto (fun N : ℕ => (⌈(N : ℝ) * x⌉₊ : ℕ) / (N : ℝ)) atTop (𝓝 x) := by
        have h_lo : ∀ᶠ N : ℕ in atTop, x ≤ (⌈(N : ℝ) * x⌉₊ : ℕ) / (N : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
          rw [le_div_iff₀ hN_pos, mul_comm]
          exact Nat.le_ceil _
        have h_hi : ∀ᶠ N : ℕ in atTop, (⌈(N : ℝ) * x⌉₊ : ℕ) / (N : ℝ) ≤ x + 1 / (N : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
          have h1 : (⌈(N : ℝ) * x⌉₊ : ℝ) < (N : ℝ) * x + 1 := Nat.ceil_lt_add_one (by positivity)
          rw [div_le_iff₀ hN_pos]
          nlinarith [show (1 / (N : ℝ)) * (N : ℝ) = 1 from one_div_mul_cancel hN_pos.ne']
        have h_lim_hi : Tendsto (fun N : ℕ => x + 1 / (N : ℝ)) atTop (𝓝 x) := by
          have h0 : Tendsto (fun N : ℕ => x + (N : ℝ)⁻¹) atTop (𝓝 (x + 0)) :=
            tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          simpa [one_div] using h0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim_hi h_lo h_hi
      exact (hf.1 x hx.le).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
          (Eventually.of_forall fun N => show 0 ≤ (⌈(N : ℝ) * x⌉₊ : ℝ) / (N : ℝ) by positivity))
    have h_lo_ev : ∀ᶠ N : ℕ in (𝒰 : Filter ℕ),
        f ((⌈(N : ℝ) * x⌉₊ : ℕ) / (N : ℝ)) - Real.exp (-(R : ℝ) * x / 2) * f 0 ≤ ΛN N (cutoffExp R x) := by
      filter_upwards [h𝒰_le (eventually_ge_atTop 1)] with N hN
      have h1 := (hN_ineq N hN).1
      have h2 : f ((⌊(N : ℝ) * (x / 2)⌋₊ : ℕ) / (N : ℝ)) ≤ f 0 :=
        hf_antitone_nonneg 0 _ le_rfl (by positivity)
      have : 0 ≤ Real.exp (-(R : ℝ) * x / 2) := (Real.exp_pos _).le
      nlinarith
    have h_hi_ev : ∀ᶠ N : ℕ in (𝒰 : Filter ℕ),
        ΛN N (cutoffExp R x) ≤ f ((⌊(N : ℝ) * x⌋₊ : ℕ) / (N : ℝ)) := by
      filter_upwards [h𝒰_le (eventually_ge_atTop 1)] with N hN
      exact (hN_ineq N hN).2
    constructor
    · exact le_of_tendsto_of_tendsto ((htend_ceil.mono_left h𝒰_le).sub_const _)
        (hΛ_spec (cutoffExp R x)) h_lo_ev
    · exact le_of_tendsto_of_tendsto (hΛ_spec (cutoffExp R x))
        (htend_floor.mono_left h𝒰_le) h_hi_ev
  -- Let `R → ∞` for each `x > 0`
  have hpos_rep : ∀ x : ℝ, 0 < x →
      Integrable (fun t : Set.Ici (0 : ℝ) => Real.exp (-(t : ℝ) * x)) ν ∧
      f x = ∫ t : Set.Ici (0 : ℝ), Real.exp (-(t : ℝ) * x) ∂ν := by
    intro x hx
    have hmono : Monotone (fun R : ℕ => fun t : Set.Ici (0 : ℝ) => ENNReal.ofReal (cutoffExp R x t)) := by
      intro R₁ R₂ hR t
      apply ENNReal.ofReal_le_ofReal
      dsimp only [cutoffExp, CompactlySupportedContinuousMap.coe_mk]
      have hR' : (R₁ : ℝ) ≤ R₂ := by exact_mod_cast hR
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
    have hlim_pt : ∀ t : Set.Ici (0 : ℝ),
        Tendsto (fun R : ℕ => ENNReal.ofReal (cutoffExp R x t)) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (-(t : ℝ) * x)))) := by
      intro t
      apply ENNReal.tendsto_ofReal
      obtain ⟨R0, hR0⟩ := exists_nat_ge (t : ℝ)
      refine tendsto_atTop_of_eventually_const (i₀ := R0) fun R hR => ?_
      change max 0 (min 1 ((R : ℝ) + 1 - (t : ℝ))) * Real.exp (-(t : ℝ) * x) =
        Real.exp (-(t : ℝ) * x)
      have hR' : (t : ℝ) ≤ R := hR0.trans (by exact_mod_cast hR)
      have hmin : min (1 : ℝ) ((R : ℝ) + 1 - (t : ℝ)) = 1 := min_eq_left (by linarith)
      rw [hmin, max_eq_right zero_le_one, one_mul]
    have hmeas : ∀ R : ℕ, AEMeasurable (fun t : Set.Ici (0 : ℝ) => ENNReal.ofReal (cutoffExp R x t)) ν :=
      fun R => (ENNReal.continuous_ofReal.measurable.comp (cutoffExp R x).continuous.measurable).aemeasurable
    have hmct := lintegral_tendsto_of_tendsto_of_monotone hmeas
      (Eventually.of_forall fun t R₁ R₂ hR => hmono hR t)
      (Eventually.of_forall fun t => hlim_pt t)
    have hcut_eq : ∀ R : ℕ, ∫⁻ t : Set.Ici (0 : ℝ), ENNReal.ofReal (cutoffExp R x t) ∂ν =
        ENNReal.ofReal (∫ t : Set.Ici (0 : ℝ), cutoffExp R x t ∂ν) := by
      intro R
      have hint : Integrable (cutoffExp R x) ν :=
        (cutoffExp R x).continuous.integrable_of_hasCompactSupport (cutoffExp R x).hasCompactSupport'
      have hnn : 0 ≤ᵐ[ν] cutoffExp R x := Eventually.of_forall fun t => by
        change 0 ≤ max 0 (min 1 ((R : ℝ) + 1 - (t : ℝ))) * Real.exp (-(t : ℝ) * x)
        exact mul_nonneg (le_max_left _ _) (Real.exp_pos _).le
      exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    simp_rw [hcut_eq] at hmct
    have hmct_real : Tendsto (fun R : ℕ => ∫ t : Set.Ici (0 : ℝ), cutoffExp R x t ∂ν) atTop
        (𝓝 (f x)) := by
      have h_lo : ∀ R : ℕ, f x - Real.exp (-(R : ℝ) * x / 2) * f 0 ≤
          ∫ t : Set.Ici (0 : ℝ), cutoffExp R x t ∂ν := fun R => by
        rw [RealRMK.integral_rieszMeasure hΛ_cc (cutoffExp R x), hΛ_cc_apply]
        exact (hcutoff_bounds R x hx).1
      have h_hi : ∀ R : ℕ, ∫ t : Set.Ici (0 : ℝ), cutoffExp R x t ∂ν ≤ f x := fun R => by
        rw [RealRMK.integral_rieszMeasure hΛ_cc (cutoffExp R x), hΛ_cc_apply]
        exact (hcutoff_bounds R x hx).2
      have h_lim_lo : Tendsto (fun R : ℕ => f x - Real.exp (-(R : ℝ) * x / 2) * f 0) atTop (𝓝 (f x)) := by
        have h1 : Tendsto (fun R : ℕ => -(R : ℝ) * (x / 2)) atTop atBot := by
          simpa [Function.comp_def, neg_mul] using
            tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hx))
        have h2 : Tendsto (fun R : ℕ => Real.exp (-(R : ℝ) * x / 2) * f 0) atTop (𝓝 0) := by
          have h1' : Tendsto (fun R : ℕ => Real.exp (-(R : ℝ) * x / 2)) atTop (𝓝 0) := by
            have h1'' : Tendsto (fun R : ℕ => Real.exp (-(R : ℝ) * (x / 2))) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp h1
            exact h1''.congr fun R => by ring_nf
          simpa using h1'.mul_const (f 0)
        simpa using tendsto_const_nhds.sub h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_lo tendsto_const_nhds
        (Eventually.of_forall h_lo) (Eventually.of_forall h_hi)
    have heq_lint : ∫⁻ t : Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(t : ℝ) * x)) ∂ν =
        ENNReal.ofReal (f x) :=
      tendsto_nhds_unique hmct (ENNReal.tendsto_ofReal hmct_real)
    have hint_exp : Integrable (fun t : Set.Ici (0 : ℝ) => Real.exp (-(t : ℝ) * x)) ν := by
      refine ⟨(Real.continuous_exp.comp (continuous_subtypeVal.neg.mul continuous_const)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hnorm : ∀ t : Set.Ici (0 : ℝ), ENNReal.ofReal ‖Real.exp (-(t : ℝ) * x)‖ =
          ENNReal.ofReal (Real.exp (-(t : ℝ) * x)) := by
        intro t; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ∫⁻ t : Set.Ici (0 : ℝ), ENNReal.ofReal ‖Real.exp (-(t : ℝ) * x)‖ ∂ν
          = ∫⁻ t : Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(t : ℝ) * x)) ∂ν :=
            lintegral_congr fun t => hnorm t
        _ = ENNReal.ofReal (f x) := heq_lint
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hofReal := ofReal_integral_eq_lintegral_ofReal hint_exp
      (Eventually.of_forall fun t => (Real.exp_pos _).le)
    rw [heq_lint] at hofReal
    have hfx_nonneg : 0 ≤ f x := by simpa using hf.2.2 0 x hx
    exact ⟨hint_exp, (ENNReal.ofReal_eq_ofReal_iff hfx_nonneg
      (integral_nonneg fun _ => (Real.exp_pos _).le)).1 hofReal.symm⟩
  -- Finally, let `x = 1 / (n + 1) → 0+` to get `ν Set.univ = ENNReal.ofReal (f 0) < ⊤`
  have hν_univ : ν Set.univ = ENNReal.ofReal (f 0) := by
    have hmono : Monotone (fun n : ℕ => fun t : Set.Ici (0 : ℝ) =>
        ENNReal.ofReal (Real.exp (-(t : ℝ) * (1 / ((n : ℝ) + 1))))) := by
      intro n₁ n₂ hn t
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      have h1 : (1 : ℝ) / ((n₂ : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      have ht : (0 : ℝ) ≤ t := t.2
      nlinarith
    have hlim_pt : ∀ t : Set.Ici (0 : ℝ),
        Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(t : ℝ) * (1 / ((n : ℝ) + 1))))) atTop
          (𝓝 (1 : ℝ≥0∞)) := by
      intro t
      rw [← ENNReal.ofReal_one]
      apply ENNReal.tendsto_ofReal
      have h0 : Tendsto (fun n : ℕ => -(t : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using hinv.const_mul (-(t : ℝ))
      have hexp0 : Tendsto (fun n : ℕ => Real.exp (-(t : ℝ) * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (Real.exp 0)) :=
        Real.continuous_exp.continuousAt.tendsto.comp h0
      simpa using hexp0
    have hmeas : ∀ n : ℕ, AEMeasurable (fun t : Set.Ici (0 : ℝ) =>
        ENNReal.ofReal (Real.exp (-(t : ℝ) * (1 / ((n : ℝ) + 1))))) ν :=
      fun n => (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp (continuous_subtypeVal.neg.mul continuous_const)).measurable).aemeasurable
    have hmct := lintegral_tendsto_of_tendsto_of_monotone hmeas
      (Eventually.of_forall fun t n₁ n₂ hn => hmono hn t)
      (Eventually.of_forall fun t => hlim_pt t)
    have h_eq_n : ∀ n : ℕ, ∫⁻ t : Set.Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(t : ℝ) * (1 / ((n : ℝ) + 1)))) ∂ν =
        ENNReal.ofReal (f (1 / ((n : ℝ) + 1))) := by
      intro n
      have hx : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨hint, hrep⟩ := hpos_rep (1 / ((n : ℝ) + 1)) hx
      rw [hrep]
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
    simp_rw [h_eq_n] at hmct
    have hlim_f : Tendsto (fun n : ℕ => ENNReal.ofReal (f (1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ENNReal.ofReal (f 0))) := by
      apply ENNReal.tendsto_ofReal
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (hf.1 0 le_rfl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv
          (Eventually.of_forall fun n => show 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) by positivity))
    have hlhs : ∫⁻ _t : Set.Ici (0 : ℝ), (1 : ℝ≥0∞) ∂ν = ν Set.univ := by simp
    rw [hlhs] at hmct
    exact tendsto_nhds_unique hmct hlim_f
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨ν, hν_fin, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one,
      Measure.real_def, hν_univ, ENNReal.toReal_ofReal hf0_nonneg]
  · exact (hpos_rep x hx_pos).2

end BernsteinMonotone
