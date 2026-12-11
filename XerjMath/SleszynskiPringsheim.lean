module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Śleszyński–Pringsheim Theorem

This file formalizes the Śleszyński–Pringsheim theorem (`Q8081891`) on the convergence of
generalized continued fractions
```
  a₁ / (b₁ + a₂ / (b₂ + a₃ / (b₃ + ⋯)))
```
under the condition `‖a n‖ + 1 ≤ ‖b n‖` for all `n ≥ 1` (for complex sequences `a, b : ℕ → ℂ`,
and as a corollary for real sequences `a, b : ℕ → ℝ`).

## Main definitions and results

* `SleszynskiPringsheim.num` / `SleszynskiPringsheim.den`: the standard convergent numerators `p_n`
  and denominators `q_n` (`p_0 = 0`, `p_1 = a₁`, `q_0 = 1`, `q_1 = b₁`, and the three-term
  recurrence `x_{n+2} = b_{n+2} * x_{n+1} + a_{n+2} * x_n`).
* `SleszynskiPringsheim.convergent`: the `n`-th convergent `p_n / q_n`.
* `SleszynskiPringsheim.norm_den_sub_ge_prod`: `‖q_n‖ - ‖q_{n-1}‖ ≥ ∏ k ∈ Finset.Icc 1 n, ‖a k‖`.
* `SleszynskiPringsheim.norm_den_strictMono`: `‖q_{n-1}‖ < ‖q_n‖` when `a k ≠ 0` for `1 ≤ k ≤ n`.
* `SleszynskiPringsheim.norm_convergent_le_one`: `‖p_n / q_n‖ ≤ 1` for all `n`.
* `SleszynskiPringsheim.sleszynski_pringsheim`: absolute convergence of the convergent
  differences (`Summable (fun n => ‖convergent a b (n + 1) - convergent a b n‖)`) and
  convergence of `convergent a b` to a limit `L : ℂ` with `‖L‖ ≤ 1`.
* `SleszynskiPringsheim.sleszynski_pringsheim_real`: the real-valued counterpart.
-/

@[expose] public section

namespace SleszynskiPringsheim

open Filter Topology

/-- Numerators `p_n` of the generalized continued fraction `a₁ / (b₁ + a₂ / (b₂ + ⋯))`,
with `p_0 = 0`, `p_1 = a 1`, and `p_{n+2} = b (n + 2) * p_{n+1} + a (n + 2) * p_n`. -/
def num (a b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => a 1
  | n + 2 => b (n + 2) * num a b (n + 1) + a (n + 2) * num a b n

/-- Denominators `q_n` of the generalized continued fraction `a₁ / (b₁ + a₂ / (b₂ + ⋯))`,
with `q_0 = 1`, `q_1 = b 1`, and `q_{n+2} = b (n + 2) * q_{n+1} + a (n + 2) * q_n`. -/
def den (a b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => b 1
  | n + 2 => b (n + 2) * den a b (n + 1) + a (n + 2) * den a b n

/-- The `n`-th convergent `p_n / q_n` of the generalized continued fraction. -/
noncomputable def convergent (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  num a b n / den a b n

@[simp]
lemma num_zero (a b : ℕ → ℂ) : num a b 0 = 0 := rfl

@[simp]
lemma num_one (a b : ℕ → ℂ) : num a b 1 = a 1 := rfl

@[simp]
lemma den_zero (a b : ℕ → ℂ) : den a b 0 = 1 := rfl

@[simp]
lemma den_one (a b : ℕ → ℂ) : den a b 1 = b 1 := rfl

lemma num_succ_succ (a b : ℕ → ℂ) (n : ℕ) :
    num a b (n + 2) = b (n + 2) * num a b (n + 1) + a (n + 2) * num a b n := rfl

lemma den_succ_succ (a b : ℕ → ℂ) (n : ℕ) :
    den a b (n + 2) = b (n + 2) * den a b (n + 1) + a (n + 2) * den a b n := rfl

@[simp]
lemma convergent_zero (a b : ℕ → ℂ) : convergent a b 0 = 0 := by
  simp [convergent]

/-- Determinant (Euler) identity: `p_{n+1} * q_n - p_n * q_{n+1} = (-1)^n * ∏ k ∈ Icc 1 (n + 1), a k`. -/
theorem num_mul_den_sub (a b : ℕ → ℂ) (n : ℕ) :
    num a b (n + 1) * den a b n - num a b n * den a b (n + 1) =
      (-1 : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 (n + 1), a k := by
  induction n with
  | zero =>
    simp [Finset.Icc_self]
  | succ n ih =>
    rw [num_succ_succ, den_succ_succ]
    have halg :
        (b (n + 2) * num a b (n + 1) + a (n + 2) * num a b n) * den a b (n + 1) -
          num a b (n + 1) * (b (n + 2) * den a b (n + 1) + a (n + 2) * den a b n) =
        -(a (n + 2) * (num a b (n + 1) * den a b n - num a b n * den a b (n + 1))) := by
      ring
    rw [halg, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 2), pow_succ]
    ring

/-- Under the Śleszyński–Pringsheim condition `‖a n‖ + 1 ≤ ‖b n‖` (`n ≥ 1`), the denominator
norm increments satisfy `‖q_n‖ - ‖q_{n-1}‖ ≥ ∏ k ∈ Icc 1 n, ‖a k‖` for all `n ≥ 1`. -/
theorem norm_den_sub_ge_prod {a b : ℕ → ℂ} (h : ∀ n : ℕ, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) :
    ∀ n : ℕ, 1 ≤ n →
      ∏ k ∈ Finset.Icc 1 n, ‖a k‖ ≤ ‖den a b n‖ - ‖den a b (n - 1)‖ := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, den_one, den_zero, norm_one, Finset.Icc_self,
        Finset.prod_singleton]
      linarith [h 1 (le_refl 1)]
    | succ n =>
      have ihn := ih (by omega : 1 ≤ n + 1)
      have hn1 : n + 1 + 1 - 1 = n + 1 := by omega
      have hn2 : n + 1 - 1 = n := by omega
      rw [hn1]
      rw [hn2] at ihn
      have htri : ‖b (n + 2)‖ * ‖den a b (n + 1)‖ - ‖a (n + 2)‖ * ‖den a b n‖ ≤
          ‖den a b (n + 2)‖ := by
        rw [den_succ_succ]
        have h1 : ‖b (n + 2) * den a b (n + 1)‖ - ‖a (n + 2) * den a b n‖ ≤
            ‖b (n + 2) * den a b (n + 1) + a (n + 2) * den a b n‖ := by
          have := norm_sub_le (b (n + 2) * den a b (n + 1) + a (n + 2) * den a b n)
            (a (n + 2) * den a b n)
          simp only [add_sub_cancel_right] at this
          linarith
        simpa only [norm_mul] using h1
      have hbd : ‖a (n + 2)‖ + 1 ≤ ‖b (n + 2)‖ := h (n + 2) (by omega)
      have hq_nonneg : 0 ≤ ‖den a b (n + 1)‖ := norm_nonneg _
      have ha_nonneg : 0 ≤ ‖a (n + 2)‖ := norm_nonneg _
      have hstep : ‖a (n + 2)‖ * (‖den a b (n + 1)‖ - ‖den a b n‖) ≤
          ‖den a b (n + 2)‖ - ‖den a b (n + 1)‖ := by
        have hmul : (‖a (n + 2)‖ + 1) * ‖den a b (n + 1)‖ ≤
            ‖b (n + 2)‖ * ‖den a b (n + 1)‖ :=
          mul_le_mul_of_nonneg_right hbd hq_nonneg
        linarith
      have hprod : ∏ k ∈ Finset.Icc 1 (n + 2), ‖a k‖ =
          ‖a (n + 2)‖ * ∏ k ∈ Finset.Icc 1 (n + 1), ‖a k‖ := by
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 2), mul_comm]
      rw [hprod]
      exact (mul_le_mul_of_nonneg_left ihn ha_nonneg).trans hstep

/-- Denominator norms are non-decreasing: `‖q_n‖ ≤ ‖q_{n+1}‖` for all `n`. -/
lemma norm_den_le_succ {a b : ℕ → ℂ} (h : ∀ n : ℕ, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) (n : ℕ) :
    ‖den a b n‖ ≤ ‖den a b (n + 1)‖ := by
  have hge := norm_den_sub_ge_prod h (n + 1) (by omega)
  have hprod : 0 ≤ ∏ k ∈ Finset.Icc 1 (n + 1), ‖a k‖ :=
    Finset.prod_nonneg fun k _ => norm_nonneg (a k)
  simp only [Nat.add_sub_cancel] at hge
  linarith

/-- Every denominator has norm at least `1`: `1 ≤ ‖q_n‖` for all `n`. -/
theorem one_le_norm_den {a b : ℕ → ℂ} (h : ∀ n : ℕ, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) (n : ℕ) :
    1 ≤ ‖den a b n‖ := by
  induction n with
  | zero => simp
  | succ n ih => exact ih.trans (norm_den_le_succ h n)

/-- Every denominator is nonzero: `q_n ≠ 0` for all `n`. -/
lemma den_ne_zero {a b : ℕ → ℂ} (h : ∀ n : ℕ, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) (n : ℕ) :
    den a b n ≠ 0 := by
  intro h0
  have := one_le_norm_den h n
  rw [h0, norm_zero] at this
  linarith

/-- Strict growth of denominator norms `‖q_{n-1}‖ < ‖q_n‖` whenever `a k ≠ 0` for `1 ≤ k ≤ n`. -/
theorem norm_den_strict {a b : ℕ → ℂ} (h : ∀ n : ℕ, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖)
    {n : ℕ} (hn : 1 ≤ n) (ha : ∀ k, 1 ≤ k → k ≤ n → a k ≠ 0) :
    ‖den a b (n - 1)‖ < ‖den a b n‖ := by
  have hge := norm_den_sub_ge_prod h n hn
  have hpos : 0 < ∏ k ∈ Finset.Icc 1 n, ‖a k‖ := by
    refine Finset.prod_pos fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    exact norm_pos_iff.mpr (ha k hk.1 hk.2)
  linarith

/-- Consecutive convergent difference bound:
`‖convergent a b (n + 1) - convergent a b n‖ ≤ 1 / ‖den a b n‖ - 1 / ‖den a b (n + 1)‖`. -/
lemma norm_convergent_succ_sub_le {a b : ℕ → ℂ} (h : ∀ n : ℕ, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖)
    (n : ℕ) :
    ‖convergent a b (n + 1) - convergent a b n‖ ≤
      1 / ‖den a b n‖ - 1 / ‖den a b (n + 1)‖ := by
  have hq0 : den a b n ≠ 0 := den_ne_zero h n
  have hq1 : den a b (n + 1) ≠ 0 := den_ne_zero h (n + 1)
  have hdiff : convergent a b (n + 1) - convergent a b n =
      ((-1 : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 (n + 1), a k) / (den a b n * den a b (n + 1)) := by
    unfold convergent
    rw [div_sub_div _ _ hq1 hq0, mul_comm (den a b (n + 1)) (num a b n),
      num_mul_den_sub, mul_comm (den a b (n + 1)) (den a b n)]
  rw [hdiff, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_prod]
  have hq0_pos : 0 < ‖den a b n‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_den h n)
  have hq1_pos : 0 < ‖den a b (n + 1)‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_den h (n + 1))
  have hprod_le : ∏ k ∈ Finset.Icc 1 (n + 1), ‖a k‖ ≤ ‖den a b (n + 1)‖ - ‖den a b n‖ := by
    simpa only [Nat.add_sub_cancel] using norm_den_sub_ge_prod h (n + 1) (by omega)
  have hdiv : (∏ k ∈ Finset.Icc 1 (n + 1), ‖a k‖) / (‖den a b n‖ * ‖den a b (n + 1)‖) ≤
      (‖den a b (n + 1)‖ - ‖den a b n‖) / (‖den a b n‖ * ‖den a b (n + 1)‖) :=
    div_le_div_of_nonneg_right hprod_le (mul_nonneg hq0_pos.le hq1_pos.le)
  have htel : (‖den a b (n + 1)‖ - ‖den a b n‖) / (‖den a b n‖ * ‖den a b (n + 1)‖) =
      1 / ‖den a b n‖ - 1 / ‖den a b (n + 1)‖ := by
    field_simp [hq0_pos.ne', hq1_pos.ne']
  exact hdiv.trans_eq htel

/-- Every convergent has modulus at most `1`: `‖convergent a b n‖ ≤ 1` for all `n`. -/
theorem norm_convergent_le_one {a b : ℕ → ℂ} (h : ∀ n : ℕ, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖)
    (n : ℕ) : ‖convergent a b n‖ ≤ 1 := by
  have hsum_eq : convergent a b n =
      ∑ k ∈ Finset.range n, (convergent a b (k + 1) - convergent a b k) := by
    rw [Finset.sum_range_sub (fun k => convergent a b k) n, convergent_zero, sub_zero]
  rw [hsum_eq]
  have hle_sum : ‖∑ k ∈ Finset.range n, (convergent a b (k + 1) - convergent a b k)‖ ≤
      ∑ k ∈ Finset.range n, ‖convergent a b (k + 1) - convergent a b k‖ :=
    norm_sum_le _ _
  have htel : ∑ k ∈ Finset.range n, ‖convergent a b (k + 1) - convergent a b k‖ ≤
      ∑ k ∈ Finset.range n, (1 / ‖den a b k‖ - 1 / ‖den a b (k + 1)‖) :=
    Finset.sum_le_sum fun k _ => norm_convergent_succ_sub_le h k
  have htel_eq : ∑ k ∈ Finset.range n, (1 / ‖den a b k‖ - 1 / ‖den a b (k + 1)‖) =
      1 - 1 / ‖den a b n‖ := by
    rw [Finset.sum_range_sub' (fun k => 1 / ‖den a b k‖) n]
    simp
  have hnonneg : 0 ≤ 1 / ‖den a b n‖ :=
    div_nonneg zero_le_one (norm_nonneg _)
  linarith

/-- **The Śleszyński–Pringsheim Theorem** (`Q8081891`):
If `a, b : ℕ → ℂ` satisfy `‖a n‖ + 1 ≤ ‖b n‖` for all `n ≥ 1`, then:
1. The series of convergent differences converges absolutely:
   `Summable (fun n => ‖convergent a b (n + 1) - convergent a b n‖)`.
2. The sequence of convergents `convergent a b` converges to a limit `L : ℂ` with `‖L‖ ≤ 1`. -/
theorem sleszynski_pringsheim {a b : ℕ → ℂ} (h : ∀ n : ℕ, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) :
    Summable (fun n => ‖convergent a b (n + 1) - convergent a b n‖) ∧
      ∃ L : ℂ, Tendsto (convergent a b) atTop (nhds L) ∧ ‖L‖ ≤ 1 := by
  have hsum_norm : Summable (fun n => ‖convergent a b (n + 1) - convergent a b n‖) := by
    refine summable_of_sum_range_le (c := 1) (fun _ => norm_nonneg _) (fun n => ?_)
    have htel : ∑ k ∈ Finset.range n, ‖convergent a b (k + 1) - convergent a b k‖ ≤
        ∑ k ∈ Finset.range n, (1 / ‖den a b k‖ - 1 / ‖den a b (k + 1)‖) :=
      Finset.sum_le_sum fun k _ => norm_convergent_succ_sub_le h k
    have htel_eq : ∑ k ∈ Finset.range n, (1 / ‖den a b k‖ - 1 / ‖den a b (k + 1)‖) =
        1 - 1 / ‖den a b n‖ := by
      rw [Finset.sum_range_sub' (fun k => 1 / ‖den a b k‖) n]
      simp
    have hnonneg : 0 ≤ 1 / ‖den a b n‖ := div_nonneg zero_le_one (norm_nonneg _)
    linarith
  have hsum_diff : Summable (fun n => convergent a b (n + 1) - convergent a b n) :=
    hsum_norm.of_norm
  obtain ⟨L, hL⟩ := hsum_diff
  have htend : Tendsto (convergent a b) atTop (nhds L) := by
    have hpart : (fun n => ∑ k ∈ Finset.range n, (convergent a b (k + 1) - convergent a b k)) =
        convergent a b := by
      ext n
      rw [Finset.sum_range_sub (fun k => convergent a b k) n, convergent_zero, sub_zero]
    rw [← hpart]
    exact hL.tendsto_sum_nat
  have hL_norm : ‖L‖ ≤ 1 :=
    le_of_tendsto (htend.norm) (Eventually.of_forall (norm_convergent_le_one h))
  exact ⟨hsum_norm, L, htend, hL_norm⟩

/-- Real-valued numerator sequence for a real generalized continued fraction. -/
def numReal (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a 1
  | n + 2 => b (n + 2) * numReal a b (n + 1) + a (n + 2) * numReal a b n

/-- Real-valued denominator sequence for a real generalized continued fraction. -/
def denReal (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => b 1
  | n + 2 => b (n + 2) * denReal a b (n + 1) + a (n + 2) * denReal a b n

/-- Real-valued `n`-th convergent `numReal a b n / denReal a b n`. -/
noncomputable def convergentReal (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  numReal a b n / denReal a b n

private lemma ofReal_numReal (a b : ℕ → ℝ) (n : ℕ) :
    ((numReal a b n : ℝ) : ℂ) = num (fun k => (a k : ℂ)) (fun k => (b k : ℂ)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [numReal]
    | 1 => simp [numReal]
    | n + 2 =>
      simp only [numReal, num_succ_succ, Complex.ofReal_add, Complex.ofReal_mul]
      rw [ih (n + 1) (by omega), ih n (by omega)]

private lemma ofReal_denReal (a b : ℕ → ℝ) (n : ℕ) :
    ((denReal a b n : ℝ) : ℂ) = den (fun k => (a k : ℂ)) (fun k => (b k : ℂ)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [denReal]
    | 1 => simp [denReal]
    | n + 2 =>
      simp only [denReal, den_succ_succ, Complex.ofReal_add, Complex.ofReal_mul]
      rw [ih (n + 1) (by omega), ih n (by omega)]

private lemma ofReal_convergentReal (a b : ℕ → ℝ) (n : ℕ) :
    ((convergentReal a b n : ℝ) : ℂ) =
      convergent (fun k => (a k : ℂ)) (fun k => (b k : ℂ)) n := by
  simp only [convergentReal, convergent, Complex.ofReal_div, ofReal_numReal, ofReal_denReal]

/-- **Real Śleszyński–Pringsheim Theorem**:
If `a, b : ℕ → ℝ` satisfy `|a n| + 1 ≤ |b n|` for all `n ≥ 1`, then:
1. `1 ≤ |denReal a b n|` for all `n`, and `|denReal a b (n - 1)| < |denReal a b n|` when
   `a k ≠ 0` for `1 ≤ k ≤ n`.
2. `|convergentReal a b n| ≤ 1` for all `n`.
3. `Summable (fun n => |convergentReal a b (n + 1) - convergentReal a b n|)`.
4. `convergentReal a b` converges to a limit `L : ℝ` with `|L| ≤ 1`. -/
theorem sleszynski_pringsheim_real {a b : ℕ → ℝ} (h : ∀ n : ℕ, 1 ≤ n → |a n| + 1 ≤ |b n|) :
    (∀ n : ℕ, 1 ≤ |denReal a b n|) ∧
      (∀ n : ℕ, |convergentReal a b n| ≤ 1) ∧
      Summable (fun n => |convergentReal a b (n + 1) - convergentReal a b n|) ∧
      ∃ L : ℝ, Tendsto (convergentReal a b) atTop (nhds L) ∧ |L| ≤ 1 := by
  have hc : ∀ n : ℕ, 1 ≤ n → ‖(a n : ℂ)‖ + 1 ≤ ‖(b n : ℂ)‖ := by
    intro n hn
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h n hn
  obtain ⟨hsum_c, Lc, hLc, hLc_norm⟩ := sleszynski_pringsheim hc
  refine ⟨fun n => ?_, fun n => ?_, ?_, Lc.re, ?_, ?_⟩
  · simpa only [← ofReal_denReal, Complex.norm_real, Real.norm_eq_abs] using one_le_norm_den hc n
  · simpa only [← ofReal_convergentReal, Complex.norm_real, Real.norm_eq_abs] using
      norm_convergent_le_one hc n
  · simpa only [← ofReal_convergentReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      using hsum_c
  · have hre : Tendsto (fun n => (convergent (fun k => (a k : ℂ)) (fun k => (b k : ℂ)) n).re)
        atTop (nhds Lc.re) :=
      (Complex.continuous_re.tendsto Lc).comp hLc
    simpa only [← ofReal_convergentReal, Complex.ofReal_re] using hre
  · exact (Complex.abs_re_le_norm Lc).trans hLc_norm

end SleszynskiPringsheim

end
