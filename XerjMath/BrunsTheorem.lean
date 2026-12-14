module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib

/-!
# Brun's Theorem

This file formalizes Brun's theorem (`Q844612`): Brun's pure sieve upper bound on the
twin-prime counting function `π₂(x) ≪ x (log log x)² / (log x)²`, and the convergence of
the sum of reciprocals of twin primes `Summable (fun p : {p : ℕ // p.Prime ∧ (p + 2).Prime} => (1 : ℝ) / p)`.

## Main statements

* `BrunsTheorem.twin_prime_count_le`: Brun's sieve bound
  `π₂(x) ≤ C * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2` for `x ≥ X`.
* `BrunsTheorem.bruns_theorem`: convergence of the sum of reciprocals of twin primes
  `Summable (fun p : {p : ℕ // p.Prime ∧ (p + 2).Prime} => (1 : ℝ) / p)`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators Nat

namespace BrunsTheorem

section Count



private def good (T : Finset ℕ) (n : ℕ) : Prop := ∀ q ∈ T, n % q = 0 ∨ (n + 2) % q = 0

private instance (T : Finset ℕ) : DecidablePred (good T) := fun n => by
  unfold good; infer_instance

private lemma good_congr {T : Finset ℕ} {a b : ℕ} (h : a ≡ b [MOD ∏ q ∈ T, q]) :
    good T a ↔ good T b := by
  have key : ∀ q ∈ T, a % q = b % q ∧ (a + 2) % q = (b + 2) % q := by
    intro q hq
    have hd : q ∣ ∏ q ∈ T, q := Finset.dvd_prod_of_mem _ hq
    exact ⟨h.of_dvd hd, (h.add_right 2).of_dvd hd⟩
  unfold good
  constructor
  · intro H q hq
    rw [← (key q hq).1, ← (key q hq).2]; exact H q hq
  · intro H q hq
    rw [(key q hq).1, (key q hq).2]; exact H q hq

private lemma good_periodic (T : Finset ℕ) :
    Function.Periodic (good T) (∏ q ∈ T, q) := by
  intro n
  apply propext
  apply good_congr
  unfold Nat.ModEq
  simp [Nat.add_mod_right]

private lemma window (T : Finset ℕ) (n : ℕ) :
    #{x ∈ Ico n (n + ∏ q ∈ T, q) | good T x} = #{x ∈ range (∏ q ∈ T, q) | good T x} := by
  rw [Nat.filter_Ico_card_eq_of_periodic n _ (good T) (good_periodic T),
    Nat.count_eq_card_filter_range]

private lemma good_insert {p : ℕ} {T : Finset ℕ} (n : ℕ) :
    good (insert p T) n ↔ (n % p = 0 ∨ (n + 2) % p = 0) ∧ good T n := by
  unfold good
  simp

private lemma one_prime (p : ℕ) (hp : 3 ≤ p) :
    #{a ∈ range p | a = 0 ∨ (a + 2) % p = 0} = 2 := by
  have : {a ∈ range p | a = 0 ∨ (a + 2) % p = 0} = {0, p - 2} := by
    ext a
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ha, h | h⟩
      · exact Or.inl h
      · right
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
        rcases c with _ | _ | c
        · omega
        · omega
        · nlinarith
    · rintro (h | h)
      · exact ⟨by omega, Or.inl h⟩
      · refine ⟨by omega, Or.inr ?_⟩
        have : a + 2 = p := by omega
        rw [this]; simp
  rw [this, card_pair (by omega)]

private lemma crt (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 3 ≤ q) :
    #{x ∈ range (∏ q ∈ T, q) | good T x} = 2 ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [good]
  | insert p T hp ih =>
    have hpT := hT p (mem_insert_self _ _)
    have hT' : ∀ q ∈ T, q.Prime ∧ 3 ≤ q := fun q hq => hT q (mem_insert_of_mem hq)
    have ih := ih hT'
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpT.1 (hT' q hq).1).2 (fun h => hp (h ▸ hq))
    have hdpos : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q hq => (hT' q hq).1.pos)
    have hp1 := one_prime p hpT.2
    generalize hd : ∏ q ∈ T, q = d at *
    have hgd : ∀ n, good T (n % d) ↔ good T n := by
      intro n
      apply good_congr
      rw [hd]; exact Nat.mod_modEq n d
    have hcard : #{x ∈ range (∏ q ∈ insert p T, q) | good (insert p T) x} =
        #({a ∈ range p | a = 0 ∨ (a + 2) % p = 0} ×ˢ {x ∈ range d | good T x}) := by
      rw [prod_insert hp, hd]
      apply card_bij (fun n _ => (n % p, n % d))
      · intro n hn
        simp only [mem_filter, mem_range, mem_product] at hn ⊢
        rw [good_insert] at hn
        refine ⟨⟨Nat.mod_lt _ hpT.1.pos, ?_⟩, Nat.mod_lt _ hdpos, (hgd n).2 hn.2.2⟩
        have : (n % p + 2) % p = (n + 2) % p := by simp [Nat.mod_add_mod]
        rcases hn.2.1 with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [this]; exact h)
      · intro a ha b hb h
        simp only [mem_filter, mem_range, Prod.mk.injEq] at ha hb h
        have h1 : a ≡ b [MOD p] := h.1
        have h2 : a ≡ b [MOD d] := h.2
        have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h2⟩
        exact Nat.ModEq.eq_of_lt_of_lt this ha.1 hb.1
      · rintro ⟨a, b⟩ hab
        simp only [mem_filter, mem_range, mem_product] at hab
        obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := hab
        obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop a b
        have hpd : 0 < p * d := Nat.mul_pos hpT.1.pos hdpos
        have e1 : k % (p * d) % p = a := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p d)]
          have : k % p = a % p := hk1
          rw [this, Nat.mod_eq_of_lt ha]
        have e2 : k % (p * d) % d = b := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d p)]
          have : k % d = b % d := hk2
          rw [this, Nat.mod_eq_of_lt hb]
        refine ⟨k % (p * d), ?_, ?_⟩
        · simp only [mem_filter, mem_range]
          refine ⟨Nat.mod_lt _ hpd, ?_⟩
          rw [good_insert]
          refine ⟨?_, ?_⟩
          · have : (a + 2) % p = (k % (p * d) + 2) % p := by
              have h0 := Nat.mod_add_mod (k % (p * d)) p 2
              rw [e1] at h0; exact h0
            rw [e1]
            rcases ha' with h | h
            · exact Or.inl h
            · exact Or.inr (by rw [← this]; exact h)
          · rw [← hgd, e2]; exact hb'
        · exact Prod.ext e1 e2
    rw [hcard, card_product, hp1, ih, card_insert_of_notMem hp, pow_succ, mul_comm]

private lemma count_main (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 3 ≤ q) (N : ℕ) :
    |((#{n ∈ Icc 1 N | good T n} : ℕ) : ℝ) - (N : ℝ) * ∏ q ∈ T, (2 / (q : ℝ))| ≤ 2 ^ T.card := by
  have hρ := crt T hT
  have hdpos : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q hq => (hT q hq).1.pos)
  have hprod : ∏ q ∈ T, (2 / (q : ℝ)) = 2 ^ T.card / ((∏ q ∈ T, q : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  generalize hd : ∏ q ∈ T, q = d at *
  have hwin : ∀ n, #{x ∈ Ico n (n + d) | good T x} = 2 ^ T.card := by
    intro n; rw [← hd, window, hd, hρ]
  have hk : ∀ k, #{x ∈ Ico 1 (1 + d * k) | good T x} = k * 2 ^ T.card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : Ico 1 (1 + d * (k + 1)) = Ico 1 (1 + d * k) ∪ Ico (1 + d * k) (1 + d * k + d) := by
        rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
        congr 1; ring
      rw [e, filter_union, card_union_of_disjoint, ih, hwin]
      · ring
      · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  set k := N / d with hkdef
  set r := N % d with hrdef
  have hN : N = d * k + r := (Nat.div_add_mod N d).symm
  have hr : r < d := Nat.mod_lt _ hdpos
  have hIcc : Icc 1 N = Ico 1 (1 + (d * k + r)) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  have hsplit : Ico 1 (1 + (d * k + r)) = Ico 1 (1 + d * k) ∪ Ico (1 + d * k) (1 + d * k + r) := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    congr 1; ring
  have hc : #{x ∈ Ico (1 + d * k) (1 + d * k + r) | good T x} ≤ 2 ^ T.card := by
    rw [← hwin (1 + d * k)]
    apply card_le_card
    apply Finset.monotone_filter_left
    exact Finset.Ico_subset_Ico_right (by omega)
  have hcard : #{n ∈ Icc 1 N | good T n} =
      k * 2 ^ T.card + #{x ∈ Ico (1 + d * k) (1 + d * k + r) | good T x} := by
    rw [hIcc, hsplit, filter_union, card_union_of_disjoint, hk]
    exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  set c := #{x ∈ Ico (1 + d * k) (1 + d * k + r) | good T x} with hcdef
  rw [hcard, hprod]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hrR : (r : ℝ) ≤ d := by exact_mod_cast hr.le
  have hcR : (c : ℝ) ≤ 2 ^ T.card := by exact_mod_cast hc
  have hNR : (N : ℝ) = d * k + r := by rw [hN]; push_cast; ring
  have h1 : (N : ℝ) * (2 ^ T.card / d) = k * 2 ^ T.card + r * 2 ^ T.card / d := by
    rw [hNR]; field_simp
  have h2 : 0 ≤ (r : ℝ) * 2 ^ T.card / d := by positivity
  have h3 : (r : ℝ) * 2 ^ T.card / d ≤ 2 ^ T.card := by
    rw [div_le_iff₀ hdR]
    have : (0:ℝ) ≤ 2 ^ T.card := by positivity
    nlinarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [h1, abs_le]
  push_cast
  constructor <;> nlinarith

theorem count_conditions (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 3 ≤ q) (N : ℕ) :
    |(((Finset.Icc 1 N).filter (fun n => ∀ q ∈ T, n % q = 0 ∨ (n + 2) % q = 0)).card : ℝ)
      - (N : ℝ) * ∏ q ∈ T, (2 / (q : ℝ))| ≤ 2 ^ T.card :=
  count_main T hT N

theorem count_conditions_empty (N : ℕ) :
    (((Finset.Icc 1 N).filter (fun n => ∀ q ∈ (∅ : Finset ℕ), n % q = 0 ∨ (n + 2) % q = 0)).card : ℝ)
      = N := by
  simp


end Count

section Euler



section Mertens

/-- For any `n ≥ 1` and prime `p`, `padicValNat p (n !) ≤ n / (p - 1)` is bounded,
and in fact `∑ p ∈ primes(n), ∑ k ≥ 1, ⌊n / p^k⌋ * log p = log (n !)`.
Here we prove the elementary Mertens first theorem:
`|∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p - Real.log n| ≤ C`. -/
lemma sum_log_div_self_sub_log_le (n : ℕ) (hn : 1 ≤ n) :
    |∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - n)| ≤
      Real.log (n : ℝ) + 1 := by
  -- Use integral comparison on `Real.log` (monotone increasing on `[1, ∞)`):
  -- `∑_{k=1}^{n-1} log k ≤ ∫_1^n log x dx = n log n - n + 1 ≤ ∑_{k=2}^n log k`.
  have h_int : ∫ x in (1 : ℝ)..(n : ℝ), Real.log x = (n : ℝ) * Real.log (n : ℝ) - n + 1 := by
    have h_deriv : ∀ x ∈ Set.uIcc (1 : ℝ) (n : ℝ),
        HasDerivAt (fun t : ℝ => t * Real.log t - t) (Real.log x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by exact_mod_cast hn)] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
      exact (h1.sub (hasDerivAt_id x)).congr_deriv (by field_simp [hx_pos.ne']; ring)
    have h_cont : ContinuousOn Real.log (Set.uIcc (1 : ℝ) (n : ℝ)) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hn)]
      exact Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le zero_lt_one hx.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_cont.intervalIntegrable]
    simp only [one_mul, Real.log_one, zero_sub]
    ring
  have h_le : (n : ℝ) * Real.log (n : ℝ) - n + 1 ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) := by
    rw [← h_int]
    have h_split : ∫ x in (1 : ℝ)..(n : ℝ), Real.log x =
        ∑ k ∈ Finset.Ico 1 n, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log x := by
      have h_sub : ∫ x in ((1 : ℕ) : ℝ)..((1 + (n - 1) : ℕ) : ℝ), Real.log x =
          ∑ i ∈ Finset.range (n - 1),
            ∫ x in ((1 + i : ℕ) : ℝ)..((1 + (i + 1) : ℕ) : ℝ), Real.log x := by
        symm
        refine intervalIntegral.sum_integral_adjacent_intervals (fun i _ => ?_)
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 + i ≤ 1 + (i + 1)))]
        exact Real.continuousOn_log.mono fun x hx =>
          (lt_of_lt_of_le (by positivity : (0 : ℝ) < ((1 + i : ℕ) : ℝ)) hx.1).ne'
      have h_n : 1 + (n - 1) = n := by omega
      rw [h_n, Nat.cast_one] at h_sub
      rw [h_sub]
      refine Finset.sum_nbij' (fun i => 1 + i) (fun k => k - 1)
        (fun i hi => by simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega)
        (fun k hk => by simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega)
        (fun i _ => by omega)
        (fun k hk => by simp only [Finset.mem_Ico] at hk; omega)
        (fun i _ => by congr 2)
    rw [h_split]
    have h_piece : ∀ k ∈ Finset.Ico 1 n,
        ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log x ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have h_le_k1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have h_int_k : IntervalIntegrable Real.log volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le h_le_k1]
        exact Real.continuousOn_log.mono fun x hx =>
          (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k)) hx.1).ne'
      have h_mono : ∀ x ∈ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          Real.log x ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
        intro x hx
        exact Real.log_le_log (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k)) hx.1.le) hx.2
      have h_le' := intervalIntegral.integral_mono_on_of_le_Ioo h_le_k1 h_int_k
        intervalIntegrable_const (fun x hx => h_mono x ⟨hx.1, hx.2.le⟩)
      simpa [Nat.cast_add, Nat.cast_one] using h_le'
    calc ∑ k ∈ Finset.Ico 1 n, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log x
        ≤ ∑ k ∈ Finset.Ico 1 n, Real.log ((k + 1 : ℕ) : ℝ) := Finset.sum_le_sum h_piece
      _ = ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) := by
          refine Finset.sum_nbij' (fun k => k + 1) (fun k => k - 1)
            (fun k hk => by simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_Icc]; omega)
            (fun k hk => by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_Ico]; omega)
            (fun k _ => by omega)
            (fun k hk => by simp only [Finset.mem_Icc] at hk; omega)
            (fun k _ => rfl)
      _ ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) ?_
          intro k hk _
          simp only [Finset.mem_Icc] at hk
          exact Real.log_nonneg (by exact_mod_cast hk.1)
  have h_ge : ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - n + 1 + Real.log (n : ℝ) := by
    rw [← h_int]
    have h_split : ∫ x in (1 : ℝ)..(n : ℝ), Real.log x =
        ∑ k ∈ Finset.Ico 1 n, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log x := by
      have h_sub : ∫ x in ((1 : ℕ) : ℝ)..((1 + (n - 1) : ℕ) : ℝ), Real.log x =
          ∑ i ∈ Finset.range (n - 1),
            ∫ x in ((1 + i : ℕ) : ℝ)..((1 + (i + 1) : ℕ) : ℝ), Real.log x := by
        symm
        refine intervalIntegral.sum_integral_adjacent_intervals (fun i _ => ?_)
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 + i ≤ 1 + (i + 1)))]
        exact Real.continuousOn_log.mono fun x hx =>
          (lt_of_lt_of_le (by positivity : (0 : ℝ) < ((1 + i : ℕ) : ℝ)) hx.1).ne'
      have h_n : 1 + (n - 1) = n := by omega
      rw [h_n, Nat.cast_one] at h_sub
      rw [h_sub]
      refine Finset.sum_nbij' (fun i => 1 + i) (fun k => k - 1)
        (fun i hi => by simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega)
        (fun k hk => by simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega)
        (fun i _ => by omega)
        (fun k hk => by simp only [Finset.mem_Ico] at hk; omega)
        (fun i _ => by congr 2)
    have h_piece : ∀ k ∈ Finset.Ico 1 n,
        Real.log (k : ℝ) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log x := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have h_le_k1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have h_int_k : IntervalIntegrable Real.log volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le h_le_k1]
        exact Real.continuousOn_log.mono fun x hx =>
          (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k)) hx.1).ne'
      have h_mono : ∀ x ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
          Real.log (k : ℝ) ≤ Real.log x := by
        intro x hx
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) hx.1.le
      have h_le' := intervalIntegral.integral_mono_on_of_le_Ioo h_le_k1
        intervalIntegrable_const h_int_k h_mono
      simpa [Nat.cast_add, Nat.cast_one] using h_le'
    have h_sum_ico : ∑ k ∈ Finset.Ico 1 n, Real.log (k : ℝ) ≤
        ∫ x in (1 : ℝ)..(n : ℝ), Real.log x := by
      rw [h_split]
      exact Finset.sum_le_sum h_piece
    have h_icc_eq : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hn_not : n ∉ Finset.Ico 1 n := by simp
    rw [h_icc_eq, Finset.sum_insert hn_not]
    linarith
  rw [abs_le]
  constructor <;> linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]

/-- For `n ≥ 1`, `∑ k ∈ Icc 1 n, log k = ∑ p ∈ primes(n), (∑ k ∈ Icc 1 n, k.factorization p) * log p`. -/
lemma sum_log_eq_sum_prime_factorization (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (∑ k ∈ Finset.Icc 1 n, (k.factorization p : ℝ)) * Real.log (p : ℝ) := by
  have h_each : ∀ k ∈ Finset.Icc 1 n,
      Real.log (k : ℝ) =
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (k.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk0 : k ≠ 0 := by omega
    have h_prod : k = ∏ p ∈ k.primeFactors, p ^ (k.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hk0
      rw [Nat.prod_factorization_eq_prod_primeFactors] at h
      exact h.symm
    have h_log : Real.log (k : ℝ) =
        ∑ p ∈ k.primeFactors, (k.factorization p : ℝ) * Real.log (p : ℝ) := by
      conv_lhs => rw [h_prod]
      push_cast
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [Real.log_pow]
      · intro p hp
        have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
    rw [h_log]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ k := Nat.le_of_dvd hk.1 hp_dvd
      exact ⟨⟨hp_pr.one_lt.le, hp_le.trans hk.2⟩, hp_pr⟩
    · intro p _ hp_not
      have h0 : k.factorization p = 0 := by
        rw [← Nat.support_factorization] at hp_not
        exact Finsupp.notMem_support_iff.mp hp_not
      simp [h0]
  rw [Finset.sum_congr rfl h_each, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]

/-- For `p.Prime` and `n ≥ 1`, `n / p ≤ ∑ k ∈ Icc 1 n, k.factorization p ≤ n / p + n / (p * (p - 1))`
in `ℝ`. -/
lemma sum_factorization_bounds {p n : ℕ} (hp : p.Prime) :
    ((n / p : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (k.factorization p : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 n, (k.factorization p : ℝ) ≤
        ((n / p : ℕ) : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have h_dvd_count : ∀ d : ℕ, 1 ≤ d →
      ∑ k ∈ Finset.Icc 1 n, (if d ∣ k then (1 : ℝ) else 0) = ((n / d : ℕ) : ℝ) := by
    intro d hd
    have h_nat : ∑ k ∈ Finset.Icc 1 n, (if d ∣ k then 1 else 0) = n / d := by
      rw [← Finset.card_filter]
      have h_eq' : (Finset.Icc 1 n).filter (d ∣ ·) = (Finset.Icc 1 (n / d)).image (d * ·) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hm1, hmn⟩, ⟨t, rfl⟩⟩
          refine ⟨t, ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩, rfl⟩
          by_contra ht0; have : t = 0 := by omega
          subst this; omega
        · rintro ⟨t, ⟨ht1, htn⟩, rfl⟩
          have h_le_n : t * d ≤ n := (Nat.le_div_iff_mul_le hd).mp htn
          exact ⟨⟨Nat.mul_pos hd ht1, by linarith⟩, ⟨t, rfl⟩⟩
      rw [h_eq', Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0))]
      simp
    exact_mod_cast h_nat
  -- Lower bound: `if p ∣ k then 1 else 0 ≤ k.factorization p`
  have h_lower : ((n / p : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (k.factorization p : ℝ) := by
    rw [← h_dvd_count p hp.pos]
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    split_ifs with hpk
    · have hk0 : k ≠ 0 := by omega
      have h1 : 1 ≤ k.factorization p := (hp.pow_dvd_iff_le_factorization hk0).mp (by simpa using hpk)
      exact_mod_cast h1
    · positivity
  -- Upper bound: `k.factorization p = ∑ m ∈ Icc 1 (n + 1), if p ^ m ∣ k then 1 else 0`
  have h_upper : ∑ k ∈ Finset.Icc 1 n, (k.factorization p : ℝ) ≤
      ((n / p : ℕ) : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    let B := n + 1
    have h_fact_eq : ∀ k ∈ Finset.Icc 1 n,
        (k.factorization p : ℝ) = ∑ m ∈ Finset.Icc 1 B, (if p ^ m ∣ k then (1 : ℝ) else 0) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      have h_le_B : k.factorization p ≤ B := by
        have h1 : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
        have h2 : p ^ k.factorization p ≤ k := Nat.le_of_dvd hk.1 h1
        have h3 : k.factorization p < p ^ k.factorization p := by
          calc k.factorization p < 2 ^ k.factorization p := Nat.lt_two_pow_self
            _ ≤ p ^ k.factorization p := Nat.pow_le_pow_left hp2 _
        omega
      have h_nat : k.factorization p = ∑ m ∈ Finset.Icc 1 B, (if p ^ m ∣ k then 1 else 0) := by
        rw [← Finset.card_filter]
        have h_flt : (Finset.Icc 1 B).filter (p ^ · ∣ k) = Finset.Icc 1 (k.factorization p) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hk0]
          omega
        rw [h_flt]
        simp
      exact_mod_cast h_nat
    rw [Finset.sum_congr rfl h_fact_eq, Finset.sum_comm]
    have h_split : Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_split, Finset.sum_insert (by simp)]
    have h1 : ∑ k ∈ Finset.Icc 1 n, (if p ^ 1 ∣ k then (1 : ℝ) else 0) = ((n / p : ℕ) : ℝ) := by
      simpa using h_dvd_count p hp.pos
    rw [h1]
    gcongr
    have h_tail : ∀ m ∈ Finset.Icc 2 B,
        ∑ k ∈ Finset.Icc 1 n, (if p ^ m ∣ k then (1 : ℝ) else 0) ≤ (n : ℝ) / (p : ℝ) ^ m := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      rw [h_dvd_count (p ^ m) (pow_pos hp.pos m)]
      have h_le : ((n / p ^ m : ℕ) : ℝ) * (p : ℝ) ^ m ≤ n := by
        exact_mod_cast Nat.div_mul_le_self n (p ^ m)
      exact (le_div_iff₀ (pow_pos hp_pos m)).mpr h_le
    calc ∑ m ∈ Finset.Icc 2 B, ∑ k ∈ Finset.Icc 1 n, (if p ^ m ∣ k then (1 : ℝ) else 0)
        ≤ ∑ m ∈ Finset.Icc 2 B, (n : ℝ) / (p : ℝ) ^ m := Finset.sum_le_sum h_tail
      _ = (n : ℝ) * ∑ m ∈ Finset.Icc 2 B, ((p : ℝ)⁻¹) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [div_eq_mul_inv, inv_pow]
      _ ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have h_sum_le : ∑ m ∈ Finset.Icc 2 B, ((p : ℝ)⁻¹) ^ m ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            -- `∑_{m=2}^B (1/p)^m ≤ 1 / (p * (p - 1))`
            have h_geom : ∑ m ∈ Finset.Icc 2 B, ((p : ℝ)⁻¹) ^ m ≤
                ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) := by
              have h_shift : ∑ m ∈ Finset.Icc 2 B, ((p : ℝ)⁻¹) ^ m =
                  ((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range (B - 1), ((p : ℝ)⁻¹) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_nbij' (fun m => m - 2) (fun j => j + 2)
                  (fun m hm => by simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega)
                  (fun j hj => by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
                  (fun m hm => by simp only [Finset.mem_Icc] at hm; omega)
                  (fun j _ => by omega)
                  (fun m hm => by
                    simp only [Finset.mem_Icc] at hm
                    rw [← pow_add]
                    congr 1; omega)
              rw [h_shift]
              have hp_inv_lt : (p : ℝ)⁻¹ < 1 := by
                rw [inv_lt_one_iff₀]; right; exact_mod_cast hp.one_lt
              have h_sum_lt : ∑ j ∈ Finset.range (B - 1), ((p : ℝ)⁻¹) ^ j ≤
                  1 / (1 - (p : ℝ)⁻¹) := by
                rw [geom_sum_eq hp_inv_lt.ne]
                have h_neg : (p : ℝ)⁻¹ ^ (B - 1) - 1 ≤ 0 :=
                  sub_nonpos.mpr (pow_le_one₀ (by positivity) hp_inv_lt.le)
                have h_den : (p : ℝ)⁻¹ - 1 < 0 := sub_neg.mpr hp_inv_lt
                rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_div_iff_of_pos_right (sub_pos.mpr hp_inv_lt)]
                linarith [pow_nonneg (inv_nonneg.mpr hp_pos.le) (B - 1)]
              calc ((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range (B - 1), ((p : ℝ)⁻¹) ^ j
                  ≤ ((p : ℝ)⁻¹) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) :=
                      mul_le_mul_of_nonneg_left h_sum_lt (by positivity)
                _ = ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) := by ring
            have h_alg : ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              field_simp [hp_pos.ne', hp1_pos.ne']
            exact h_geom.trans_eq h_alg
          calc (n : ℝ) * ∑ m ∈ Finset.Icc 2 B, ((p : ℝ)⁻¹) ^ m
              ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_left h_sum_le (Nat.cast_nonneg n)
            _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
  exact ⟨h_lower, h_upper⟩

/-- Mertens' first theorem: `∑_{p ≤ n} log p / p = log n + O(1)`. -/
theorem mertens_first :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log (n : ℝ)| ≤ C := by
  -- `∑_{m=2}^∞ log m / (m * (m - 1))` is bounded by `12`:
  -- since `log m ≤ 2 * √m` and `m - 1 ≥ m / 2`, `log m / (m * (m - 1)) ≤ 4 / m^(3/2)`,
  -- and `∑_{m=2}^n 1 / m^(3/2) ≤ ∫_1^n x^(-3/2) dx ≤ 2`.
  have h_tail_bound : ∀ n : ℕ,
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
    intro n
    have h_each : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 * ((p : ℝ) ^ (-(3 / 2 : ℝ))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      have hp_pos : (0 : ℝ) < p := by positivity
      have h_log_sqrt : Real.log (p : ℝ) ≤ 2 * Real.sqrt p := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
        have h2 : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt p) := by
          rw [← Real.log_rpow (Real.sqrt_pos.mpr hp_pos), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hp_pos.le]
          norm_num
        linarith
      have hp1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      have h_den : (p : ℝ) ^ 2 / 2 ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have h_pow : (p : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt p = (p : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
        norm_num
      have h_rpow_pos : 0 < (p : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      rw [div_le_iff₀ (mul_pos hp_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1))]
      calc Real.log (p : ℝ)
          ≤ 2 * Real.sqrt p := h_log_sqrt
        _ = 4 * ((p : ℝ) ^ (-(3 / 2 : ℝ)) * ((p : ℝ) ^ 2 / 2)) := by
            rw [Real.rpow_neg hp_pos.le, ← h_pow]
            field_simp [h_rpow_pos.ne']
            ring
        _ ≤ 4 * ((p : ℝ) ^ (-(3 / 2 : ℝ)) * ((p : ℝ) * ((p : ℝ) - 1))) := by
            gcongr
        _ = 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) * ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum h_each
      _ ≤ ∑ m ∈ Finset.Icc 2 (max n 2), 4 * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            exact ⟨hp.2.two_le, hp.1.2.trans (le_max_left n 2)⟩
          · intro m _ _; positivity
      _ = 4 * ∑ m ∈ Finset.Icc 2 (max n 2), (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ 4 * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          -- Compare with `∫_1^{max n 2} x^(-3/2) dx = 2 - 2 / √(max n 2) ≤ 2`
          have h_piece : ∀ m ∈ Finset.Icc 2 (max n 2),
              (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤
                ∫ x in ((m - 1 : ℕ) : ℝ)..(m : ℝ), x ^ (-(3 / 2 : ℝ)) := by
            intro m hm
            simp only [Finset.mem_Icc] at hm
            have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
            have h_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
            have h_int : IntervalIntegrable (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) volume
                ((m - 1 : ℕ) : ℝ) (m : ℝ) := by
              refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le h_le]
              exact ContinuousOn.rpow_const continuousOn_id fun x hx =>
                Or.inl (lt_of_lt_of_le hm1_pos hx.1).ne'
            have h_mono : ∀ x ∈ Set.Ioo ((m - 1 : ℕ) : ℝ) (m : ℝ),
                (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) := by
              intro x hx
              have hx_pos : 0 < x := lt_of_lt_of_le hm1_pos hx.1.le
              rw [Real.rpow_neg (by positivity), Real.rpow_neg hx_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
                (Real.rpow_le_rpow hx_pos.le hx.2.le (by norm_num))
            have h_le' := intervalIntegral.integral_mono_on_of_le_Ioo h_le
              intervalIntegrable_const h_int h_mono
            simpa [show (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 by
              have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : m = m - 1 + 1)
              linarith] using h_le'
          have h_sum_int : ∑ m ∈ Finset.Icc 2 (max n 2),
              ∫ x in ((m - 1 : ℕ) : ℝ)..(m : ℝ), x ^ (-(3 / 2 : ℝ)) =
              ∫ x in (1 : ℝ)..((max n 2 : ℕ) : ℝ), x ^ (-(3 / 2 : ℝ)) := by
            have h_shift : ∑ m ∈ Finset.Icc 2 (max n 2),
                ∫ x in ((m - 1 : ℕ) : ℝ)..(m : ℝ), x ^ (-(3 / 2 : ℝ)) =
                ∑ k ∈ Finset.range (max n 2 - 1),
                  ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-(3 / 2 : ℝ)) := by
              refine Finset.sum_nbij' (fun m => m - 2) (fun k => k + 2)
                (fun m hm => by simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega)
                (fun k hk => by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
                (fun m hm => by simp only [Finset.mem_Icc] at hm; omega)
                (fun k _ => by omega)
                (fun m hm => by
                  simp only [Finset.mem_Icc] at hm
                  congr 2 <;> omega)
            rw [h_shift]
            have h_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
              (f := fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (a := fun k : ℕ => ((k + 1 : ℕ) : ℝ))
              (n := max n 2 - 1) (fun k _ => by
                refine ContinuousOn.intervalIntegrable ?_
                rw [Set.uIcc_of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))]
                exact ContinuousOn.rpow_const continuousOn_id fun x hx =>
                  Or.inl (lt_of_lt_of_le (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hx.1).ne')
            rw [h_adj]
            congr 2
            · simp
            · omega
          have h_rpow : ∫ x in (1 : ℝ)..((max n 2 : ℕ) : ℝ), x ^ (-(3 / 2 : ℝ)) ≤ 2 := by
            have h_not_zero : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) ((max n 2 : ℕ) : ℝ) := by
              rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ max n 2))]
              intro h0
              linarith [h0.1]
            rw [integral_rpow (Or.inr ⟨by norm_num, h_not_zero⟩)]
            have h_exp : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
            rw [h_exp, Real.one_rpow]
            have h_nonneg : 0 ≤ ((max n 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
            linarith
          exact (Finset.sum_le_sum h_piece).trans (h_sum_int.le.trans h_rpow)
      _ = 8 := by norm_num
  refine ⟨11 + Real.log 4, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 := sum_log_div_self_sub_log_le n (by omega)
  have h2 := sum_log_eq_sum_prime_factorization n
  have h_sum_bounds :
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ≤
        (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) +
          8 * (n : ℝ) := by
    rw [h2]
    constructor
    · refine Finset.sum_le_sum fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      exact mul_le_mul_of_nonneg_right (sum_factorization_bounds hp.2).1
        (Real.log_nonneg (by exact_mod_cast hp.1.1))
    · calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
            (∑ k ∈ Finset.Icc 1 n, (k.factorization p : ℝ)) * Real.log (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              (((n / p : ℕ) : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp
            exact mul_le_mul_of_nonneg_right (sum_factorization_bounds hp.2).2
              (Real.log_nonneg (by exact_mod_cast hp.1.1))
        _ = (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) +
              (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
                Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) +
              8 * (n : ℝ) := by
            exact add_le_add_right
              ((mul_le_mul_of_nonneg_left (h_tail_bound n) (Nat.cast_nonneg n)).trans_eq (by ring)) _
  have h_theta : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ Real.log 4 * n := by
    have h_eq : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta n := by
      simp only [Chebyshev.theta, Nat.floor_natCast]
      congr 1
    rw [h_eq]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have h_div_diff :
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n : ℝ) / p) * Real.log (p : ℝ) -
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        Real.log 4 * n := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (((n : ℝ) / p) * Real.log (p : ℝ) - ((n / p : ℕ) : ℝ) * Real.log (p : ℝ))
        ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
          have h_frac : (n : ℝ) / p - ((n / p : ℕ) : ℝ) ≤ 1 := by
            have h_lt_nat : n < n / p * p + p := Nat.lt_div_mul_add hp.2.pos
            have h_lt : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast h_lt_nat
            rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
            linarith
          have h_log_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.1.1)
          rw [← sub_mul]
          exact mul_le_of_le_one_left h_log_nn h_frac
      _ ≤ Real.log 4 * n := h_theta
  have h_div_nonneg :
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n : ℝ) / p) * Real.log (p : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have h_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := by
      rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self n p
    exact mul_le_mul_of_nonneg_right h_le (Real.log_nonneg (by exact_mod_cast hp.1.1))
  have h_sum_mul :
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n : ℝ) / p) * Real.log (p : ℝ) =
        (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  have h_log_le_n : Real.log (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hn_pos
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [abs_le] at h1 ⊢
  rw [h_sum_mul] at h_div_diff h_div_nonneg
  constructor
  · have h_step : (n : ℝ) * (Real.log (n : ℝ) - 11) ≤
        (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
      linarith [h1.1, h_sum_bounds.2, h_div_nonneg, h_log_le_n]
    have h_div := le_of_mul_le_mul_left h_step hn_pos
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  · have h_step : (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        (n : ℝ) * (Real.log (n : ℝ) + (2 + Real.log 4)) := by
      linarith [h1.2, h_sum_bounds.1, h_div_diff, h_log_le_n]
    have h_div := le_of_mul_le_mul_left h_step hn_pos
    linarith

end Mertens

/-! ### Euler product lower bound -/

theorem prod_one_sub_inv_le (N : ℕ) (hN : 2 ≤ N) :
    ∏ p ∈ (Finset.range N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log N := by
  have hlogpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  let f : ℕ → ℝ := fun n => (n : ℝ)⁻¹
  have hf₁ : f 1 = 1 := by simp [f]
  have hmul : ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n _; simp only [f, Nat.cast_mul, mul_inv_rev]; ring
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ ↦ ‖f (p ^ n)‖) := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have : (fun n : ℕ ↦ ‖f (p ^ n)‖) = fun n : ℕ => ((p : ℝ)⁻¹) ^ n := by
      funext n; simp [f, inv_pow]
    rw [this]
    exact summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨-, hS⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf₁ hmul hsum N
  have hprim : N.primesBelow = (Finset.range N).filter Nat.Prime := rfl
  have hfac : ∀ p ∈ N.primesBelow, ∑' n : ℕ, f (p ^ n) = (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    rw [hprim, Finset.mem_filter] at hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
    have : (fun n : ℕ ↦ f (p ^ n)) = fun n : ℕ => ((p : ℝ)⁻¹) ^ n := by
      funext n; simp [f, inv_pow]
    rw [this, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
    simp
  rw [Finset.prod_congr rfl hfac] at hS
  have hsub : ∀ n ∈ Finset.Ico 1 N, n ∈ N.smoothNumbers := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Nat.mem_smoothNumbers']
    intro p hp hpn
    exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpn) hn.2
  have hle := sum_le_hasSum ((Finset.Ico 1 N).subtype (· ∈ N.smoothNumbers))
    (fun i _ => by simp [f]) hS
  rw [Finset.sum_subtype_of_mem (fun m : ℕ => f m) hsub] at hle
  have hharm : Real.log N ≤ ∑ n ∈ Finset.Ico 1 N, f n := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h := log_add_one_le_harmonic M
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [f]
    push_cast at h ⊢
    simpa [add_comm, Finset.sum_range_succ'] using h
  have hP : 0 < ∏ p ∈ (Finset.range N).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
    have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hp1
    exact inv_pos.mpr (by linarith)
  have hge : Real.log N ≤ ∏ p ∈ (Finset.range N).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [hprim] at hle; linarith
  rw [Finset.prod_inv_distrib] at hge hP
  rw [le_inv_comm₀ hlogpos] at hge
  · simpa [one_div] using hge
  · simpa using hP

/-! ### Mertens' second-type bound -/

/-- `∑_{p ≤ n} log p / p`. -/
noncomputable def primeSumLog (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

/-- `∑_{p ≤ n} 1 / p`. -/
noncomputable def primeSumInv (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, 1 / (p : ℝ)

lemma primeSumInv_succ (n : ℕ) (hn : 1 ≤ n) :
    primeSumInv (n + 1) =
      primeSumInv n + (primeSumLog (n + 1) - primeSumLog n) / Real.log ((n + 1 : ℕ) : ℝ) := by
  have hL : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  unfold primeSumInv primeSumLog
  simp only [Finset.sum_filter]
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  by_cases hp : (n + 1).Prime
  · simp only [hp, ite_true, add_sub_cancel_left]
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · simp [hp]

lemma primeSum_step (n : ℕ) (hn : 2 ≤ n) (C : ℝ)
    (hS : primeSumLog n ≤ Real.log n + C)
    (ih : primeSumInv n ≤ primeSumLog n / Real.log n + Real.log (Real.log n)
        - Real.log (Real.log 2) + C * (1 / Real.log 2 - 1 / Real.log n)) :
    primeSumInv (n + 1) ≤ primeSumLog (n + 1) / Real.log ((n + 1 : ℕ) : ℝ)
        + Real.log (Real.log ((n + 1 : ℕ) : ℝ))
        - Real.log (Real.log 2) + C * (1 / Real.log 2 - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  rw [primeSumInv_succ n (by omega)]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlt : Real.log n < Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_lt_log hn0 (by push_cast; linarith)
  set L0 := Real.log n
  set L1 := Real.log ((n + 1 : ℕ) : ℝ)
  have hL1 : 0 < L1 := by linarith
  have hll : 1 - L0 / L1 ≤ Real.log L1 - Real.log L0 := by
    have := Real.one_sub_inv_le_log_of_pos (x := L1 / L0) (by positivity)
    rw [Real.log_div hL1.ne' hL0.ne'] at this
    simpa [inv_div] using this
  have hx : 0 ≤ 1 / L0 - 1 / L1 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hL0 hlt.le)
  have hkey : (primeSumLog n - C) * (1 / L0 - 1 / L1) ≤ 1 - L0 / L1 := by
    have h1 : (primeSumLog n - C) * (1 / L0 - 1 / L1) ≤ L0 * (1 / L0 - 1 / L1) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    have h2 : L0 * (1 / L0 - 1 / L1) = 1 - L0 / L1 := by field_simp
    linarith
  have e1 : primeSumLog n / L0 = primeSumLog n * (1 / L0) := by ring
  have e2 : (primeSumLog (n + 1) - primeSumLog n) / L1
      = (primeSumLog (n + 1) - primeSumLog n) * (1 / L1) := by ring
  have e3 : primeSumLog (n + 1) / L1 = primeSumLog (n + 1) * (1 / L1) := by ring
  rw [e1] at ih
  rw [e2, e3]
  nlinarith [hkey, hll, ih]

theorem sum_inv_primes_le : ∃ a b : ℝ, 0 < a ∧ ∀ N : ℕ, 3 ≤ N →
    ∑ p ∈ (Finset.range N).filter Nat.Prime, 1 / (p : ℝ) ≤ a * Real.log (Real.log N) + b := by
  obtain ⟨C, hC0, hC⟩ := mertens_first
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1, 1 - Real.log (Real.log 2) + C / Real.log 2, one_pos, ?_⟩
  intro N hN
  have hset : (Finset.range N).filter Nat.Prime = (Finset.Icc 1 (N - 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [hset]
  change primeSumInv (N - 1) ≤ _
  have hbound : ∀ n : ℕ, 2 ≤ n → primeSumInv n ≤ primeSumLog n / Real.log n
      + Real.log (Real.log n) - Real.log (Real.log 2) + C * (1 / Real.log 2 - 1 / Real.log n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h2 : primeSumInv 2 = 1 / 2 := by
        unfold primeSumInv
        have : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
        rw [this]; simp
      have h3 : primeSumLog 2 = Real.log 2 / 2 := by
        unfold primeSumLog
        have : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
        rw [this]; simp
      rw [h2, h3]
      simp only [Nat.cast_ofNat]
      have : Real.log 2 / 2 / Real.log 2 = 1 / 2 := by field_simp
      rw [this]; simp
    | succ n hn ih =>
      refine primeSum_step n hn C ?_ ih
      · have := hC n hn
        have := (abs_le.mp this).2
        unfold primeSumLog; linarith
  have hM : 2 ≤ N - 1 := by omega
  have h1 := hbound (N - 1) hM
  have hMpos : 0 < Real.log ((N - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N - 1))
  have hS : primeSumLog (N - 1) ≤ Real.log ((N - 1 : ℕ) : ℝ) + C := by
    have := (abs_le.mp (hC (N - 1) hM)).2
    unfold primeSumLog; linarith
  have h2 : primeSumLog (N - 1) / Real.log ((N - 1 : ℕ) : ℝ) ≤ 1 + C / Real.log ((N - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hMpos]
    have : (1 + C / Real.log ((N - 1 : ℕ) : ℝ)) * Real.log ((N - 1 : ℕ) : ℝ)
        = Real.log ((N - 1 : ℕ) : ℝ) + C := by field_simp
    linarith
  have h3 : Real.log (Real.log ((N - 1 : ℕ) : ℝ)) ≤ Real.log (Real.log N) := by
    apply Real.log_le_log hMpos
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < N - 1))
    exact_mod_cast (by omega : N - 1 ≤ N)
  have e : C * (1 / Real.log 2 - 1 / Real.log ((N - 1 : ℕ) : ℝ))
      = C / Real.log 2 - C / Real.log ((N - 1 : ℕ) : ℝ) := by ring
  rw [e] at h1
  linarith


end Euler

section Sieve





lemma bonferroni_upper (M r : ℕ) (hr : Even r) :
    (if M = 0 then (1 : ℝ) else 0) ≤ ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (M.choose j : ℝ) := by
  cases M with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    · simp
  | succ m =>
    have h := Int.alternating_sum_range_choose_eq_choose (n := m) (m := r)
    have h' : ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) =
        (-1) ^ r * (m.choose r : ℝ) := by exact_mod_cast h
    rw [h', hr.neg_one_pow]
    simp

/-- Number of `n ∈ [1, N]` with `q ∣ n(n+2)`-type residue condition for all `q ∈ T`. -/
abbrev cntT (N : ℕ) (T : Finset ℕ) : ℕ :=
  ((Icc 1 N).filter (fun n => ∀ q ∈ T, n % q = 0 ∨ (n + 2) % q = 0)).card

theorem sieve_upper (P : Finset ℕ) (N r : ℕ) (hr : Even r)
    (hcount : ∀ T ⊆ P, |(cntT N T : ℝ) - (N : ℝ) * ∏ q ∈ T, (2 / (q : ℝ))| ≤ 2 ^ T.card) :
    (((Icc 1 N).filter (fun n => ∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0))).card : ℝ) ≤
      (N : ℝ) * ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, ∏ q ∈ T, (2 / (q : ℝ)) +
      ∑ j ∈ range (r + 1), (2 : ℝ) ^ j * (P.card.choose j : ℝ) := by
  classical
  have h1 : ∀ n : ℕ, (if (∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0)) then (1 : ℝ) else 0) ≤
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P,
        (if (∀ q ∈ T, n % q = 0 ∨ (n + 2) % q = 0) then (1 : ℝ) else 0) := by
    intro n
    set B := P.filter (fun q => n % q = 0 ∨ (n + 2) % q = 0) with hB
    have hinner : ∀ j, ∑ T ∈ powersetCard j P,
        (if (∀ q ∈ T, n % q = 0 ∨ (n + 2) % q = 0) then (1 : ℝ) else 0) =
        (B.card.choose j : ℝ) := by
      intro j
      rw [Finset.sum_boole]
      have : (powersetCard j P).filter (fun T => ∀ q ∈ T, n % q = 0 ∨ (n + 2) % q = 0) =
          powersetCard j B := by
        ext T
        simp only [mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨⟨hTP, hTc⟩, hc⟩
          exact ⟨fun q hq => mem_filter.mpr ⟨hTP hq, hc q hq⟩, hTc⟩
        · rintro ⟨hTB, hTc⟩
          exact ⟨⟨fun q hq => (mem_filter.mp (hTB hq)).1, hTc⟩,
            fun q hq => (mem_filter.mp (hTB hq)).2⟩
      rw [this, card_powersetCard]
    have hind : (if (∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0)) then (1 : ℝ) else 0) =
        (if B.card = 0 then (1 : ℝ) else 0) := by
      have : (∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0)) ↔ B.card = 0 := by
        rw [Finset.card_eq_zero, hB, Finset.filter_eq_empty_iff]
      simp only [this]
    rw [hind]
    have hb := bonferroni_upper B.card r hr
    refine hb.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hinner j]
  have h2 : (((Icc 1 N).filter (fun n => ∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0))).card : ℝ) =
      ∑ n ∈ Icc 1 N, (if (∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0)) then (1 : ℝ) else 0) :=
    (Finset.sum_boole _ _).symm
  have h3 : ∑ n ∈ Icc 1 N, ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P,
        (if (∀ q ∈ T, n % q = 0 ∨ (n + 2) % q = 0) then (1 : ℝ) else 0) =
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, (cntT N T : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_boole]
  have hj : ∀ j ∈ range (r + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, (cntT N T : ℝ) ≤
      (N : ℝ) * ((-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, ∏ q ∈ T, (2 / (q : ℝ))) +
        (2 : ℝ) ^ j * (P.card.choose j : ℝ) := by
    intro j _
    have hT : ∀ T ∈ powersetCard j P, (-1 : ℝ) ^ j * (cntT N T : ℝ) ≤
        (N : ℝ) * ((-1 : ℝ) ^ j * ∏ q ∈ T, (2 / (q : ℝ))) + 2 ^ j := by
      intro T hT'
      rw [mem_powersetCard] at hT'
      have hb := hcount T hT'.1
      rw [hT'.2] at hb
      have habs : |(-1 : ℝ) ^ j| = 1 := by simp
      have hle : (-1 : ℝ) ^ j * ((cntT N T : ℝ) - (N : ℝ) * ∏ q ∈ T, (2 / (q : ℝ))) ≤ 2 ^ j := by
        calc _ ≤ |(-1 : ℝ) ^ j * ((cntT N T : ℝ) - (N : ℝ) * ∏ q ∈ T, (2 / (q : ℝ)))| :=
              le_abs_self _
          _ = |(cntT N T : ℝ) - (N : ℝ) * ∏ q ∈ T, (2 / (q : ℝ))| := by
              rw [abs_mul, habs, one_mul]
          _ ≤ 2 ^ j := hb
      have e : (-1 : ℝ) ^ j * (cntT N T : ℝ) =
          (-1 : ℝ) ^ j * ((cntT N T : ℝ) - (N : ℝ) * ∏ q ∈ T, (2 / (q : ℝ))) +
            (N : ℝ) * ((-1 : ℝ) ^ j * ∏ q ∈ T, (2 / (q : ℝ))) := by ring
      rw [e]
      linarith
    calc (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, (cntT N T : ℝ)
        = ∑ T ∈ powersetCard j P, (-1 : ℝ) ^ j * (cntT N T : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ∑ T ∈ powersetCard j P,
          ((N : ℝ) * ((-1 : ℝ) ^ j * ∏ q ∈ T, (2 / (q : ℝ))) + 2 ^ j) :=
          Finset.sum_le_sum hT
      _ = (N : ℝ) * ((-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, ∏ q ∈ T, (2 / (q : ℝ))) +
            (2 : ℝ) ^ j * (P.card.choose j : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
            card_powersetCard, nsmul_eq_mul]
          ring
  calc (((Icc 1 N).filter (fun n => ∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0))).card : ℝ)
      = ∑ n ∈ Icc 1 N, (if (∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0)) then (1 : ℝ) else 0) := h2
    _ ≤ ∑ n ∈ Icc 1 N, ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P,
        (if (∀ q ∈ T, n % q = 0 ∨ (n + 2) % q = 0) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun n _ => h1 n
    _ = ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, (cntT N T : ℝ) := h3
    _ ≤ ∑ j ∈ range (r + 1), ((N : ℝ) * ((-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P,
          ∏ q ∈ T, (2 / (q : ℝ))) + (2 : ℝ) ^ j * (P.card.choose j : ℝ)) :=
        Finset.sum_le_sum hj
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]




lemma binom_ineq (σ a : ℝ) (hσ : 0 ≤ σ) (ha : 0 ≤ a) :
    ∀ n : ℕ, σ ^ (n + 1) + ((n : ℝ) + 1) * a * σ ^ n ≤ (σ + a) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := binom_ineq σ a hσ ha n
    have hpos : 0 ≤ ((n : ℝ) + 1) * a ^ 2 * σ ^ n := by positivity
    have hd : (σ + a) * (σ ^ (n + 1) + ((n : ℝ) + 1) * a * σ ^ n) -
        (σ ^ (n + 1 + 1) + (((n + 1 : ℕ) : ℝ) + 1) * a * σ ^ (n + 1)) =
        ((n : ℝ) + 1) * a ^ 2 * σ ^ n := by push_cast; ring
    calc σ ^ (n + 1 + 1) + (((n + 1 : ℕ) : ℝ) + 1) * a * σ ^ (n + 1)
        ≤ (σ + a) * (σ ^ (n + 1) + ((n : ℝ) + 1) * a * σ ^ n) := by linarith
      _ ≤ (σ + a) * (σ + a) ^ (n + 1) := by gcongr
      _ = (σ + a) ^ (n + 1 + 1) := by ring

lemma esymm_le (a : ℕ → ℝ) (ha : ∀ q, 0 ≤ a q) (P : Finset ℕ) (j : ℕ) :
    ∑ T ∈ powersetCard j P, ∏ q ∈ T, a q ≤ (∑ q ∈ P, a q) ^ j / (j.factorial : ℝ) := by
  classical
  induction P using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert q P hq ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hdisj : Disjoint (powersetCard (j + 1) P) ((powersetCard j P).image (insert q)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hT2
        exact hq ((mem_powersetCard.mp hT1).1 (mem_insert_self q S))
      have hinj : Set.InjOn (insert q) ((powersetCard j P : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
        intro S1 h1 S2 h2 h
        have hS1 : q ∉ S1 := fun hm => hq ((mem_powersetCard.mp h1).1 hm)
        have hS2 : q ∉ S2 := fun hm => hq ((mem_powersetCard.mp h2).1 hm)
        have := congrArg (fun S => S.erase q) h
        simpa [erase_insert hS1, erase_insert hS2] using this
      rw [powersetCard_succ_insert hq, sum_union hdisj, sum_image hinj]
      have e : ∑ S ∈ powersetCard j P, ∏ x ∈ insert q S, a x =
          a q * ∑ S ∈ powersetCard j P, ∏ x ∈ S, a x := by
        rw [mul_sum]
        refine sum_congr rfl fun S hS => ?_
        rw [prod_insert (fun hm => hq ((mem_powersetCard.mp hS).1 hm))]
      rw [e, sum_insert hq]
      have ih1 := ih (j + 1)
      have ih2 := ih j
      set σ := ∑ x ∈ P, a x with hσdef
      have hσ : 0 ≤ σ := sum_nonneg fun x _ => ha x
      have hb := binom_ineq σ (a q) hσ (ha q) j
      have hf : (((j + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
      calc ∑ T ∈ powersetCard (j + 1) P, ∏ q ∈ T, a q +
            a q * ∑ S ∈ powersetCard j P, ∏ x ∈ S, a x
          ≤ σ ^ (j + 1) / (((j + 1).factorial : ℕ) : ℝ) + a q * (σ ^ j / (j.factorial : ℝ)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left ih2 (ha q))
        _ = (σ ^ (j + 1) + ((j : ℝ) + 1) * a q * σ ^ j) / (((j + 1).factorial : ℕ) : ℝ) := by
            rw [hf]
            field_simp
        _ ≤ (σ + a q) ^ (j + 1) / (((j + 1).factorial : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hb (by positivity)
        _ = (a q + σ) ^ (j + 1) / (((j + 1).factorial : ℕ) : ℝ) := by rw [add_comm σ (a q)]

lemma prod_one_sub_eq (a : ℕ → ℝ) (P : Finset ℕ) :
    ∏ q ∈ P, (1 - a q) =
      ∑ j ∈ range (P.card + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, ∏ q ∈ T, a q := by
  classical
  have h1 : ∏ q ∈ P, (1 - a q) = ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ q ∈ T, a q := by
    have : ∀ q, (1 - a q) = 1 + (-a q) := fun q => by ring
    simp_rw [this]
    rw [prod_one_add]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_neg]
  rw [h1, ← sum_fiberwise_of_maps_to (s := P.powerset) (t := range (P.card + 1))
    (g := Finset.card) ?_]
  · refine sum_congr rfl fun j _ => ?_
    rw [← powersetCard_eq_filter, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [(mem_powersetCard.mp hT).2]
  · intro T hT
    rw [mem_range, Nat.lt_succ_iff]
    exact card_le_card (mem_powerset.mp hT)

lemma alt_sum_le (a : ℕ → ℝ) (ha : ∀ q, 0 ≤ a q) (P : Finset ℕ) (r : ℕ)
    (hr : Real.exp 2 * (∑ q ∈ P, a q) ≤ (r : ℝ) + 1) :
    ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, ∏ q ∈ T, a q ≤
      ∏ q ∈ P, (1 - a q) + 2 * Real.exp (-((r : ℝ) + 1)) := by
  classical
  set e : ℕ → ℝ := fun j => ∑ T ∈ powersetCard j P, ∏ q ∈ T, a q with he
  set F : ℕ → ℝ := fun j => (-1 : ℝ) ^ j * e j with hF
  have hzero : ∀ j, P.card < j → F j = 0 := by
    intro j hj
    simp only [hF, he]
    rw [Finset.powersetCard_eq_empty.mpr hj]
    simp
  have hprod : ∏ q ∈ P, (1 - a q) = ∑ j ∈ range (r + 1 + P.card), F j := by
    rw [prod_one_sub_eq]
    refine sum_subset (range_subset_range.mpr (by omega)) ?_
    intro j _ hj
    exact hzero j (by simpa using hj)
  rw [sum_range_add] at hprod
  have htail : ∑ m ∈ range P.card, F (r + 1 + m) ≥ - (2 * Real.exp (-((r : ℝ) + 1))) := by
    have hbound : ∀ m, |F (r + 1 + m)| ≤ Real.exp (-((r : ℝ) + 1)) * (1 / 2) ^ m := by
      intro m
      set k := r + 1 + m with hk
      have hσ : 0 ≤ ∑ q ∈ P, a q := sum_nonneg fun q _ => ha q
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hkpos : (0 : ℝ) < k := by linarith
      have habs : |F k| = e k := by
        simp only [hF, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact abs_of_nonneg (sum_nonneg fun T _ => prod_nonneg fun q _ => ha q)
      rw [habs]
      have h1 := esymm_le a ha P k
      have h2 := Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
      have hfpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hkk : 0 < (k : ℝ) ^ k := by positivity
      have h3 : (∑ q ∈ P, a q) ^ k / (k.factorial : ℝ) ≤
          ((∑ q ∈ P, a q) * Real.exp 1 / k) ^ k := by
        rw [div_pow, mul_pow, ← Real.exp_natCast_mul, mul_one]
        rw [div_le_div_iff₀ hfpos hkk]
        have : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := by
          rw [div_le_iff₀ hfpos] at h2
          exact h2
        calc (∑ q ∈ P, a q) ^ k * (k : ℝ) ^ k
            ≤ (∑ q ∈ P, a q) ^ k * (Real.exp (k : ℝ) * (k.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = (∑ q ∈ P, a q) ^ k * Real.exp (k : ℝ) * (k.factorial : ℝ) := by ring
      have h4 : (∑ q ∈ P, a q) * Real.exp 1 / k ≤ Real.exp (-1) := by
        rw [div_le_iff₀ hkpos]
        have hkr : (r : ℝ) + 1 ≤ k := by
          rw [hk]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        have e1 : Real.exp (-1) * Real.exp 2 = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        calc (∑ q ∈ P, a q) * Real.exp 1
            = Real.exp (-1) * (Real.exp 2 * (∑ q ∈ P, a q)) := by rw [← e1]; ring
          _ ≤ Real.exp (-1) * k := by
              apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
              linarith
      have h5 : ((∑ q ∈ P, a q) * Real.exp 1 / k) ^ k ≤ Real.exp (-1) ^ k := by
        apply pow_le_pow_left₀ (by positivity) h4
      have h6 : Real.exp (-1) ^ k = Real.exp (-((r : ℝ) + 1)) * (Real.exp (-1)) ^ m := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, hk]
        congr 1
        push_cast
        ring
      have h7 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) this
      calc e k ≤ (∑ q ∈ P, a q) ^ k / (k.factorial : ℝ) := h1
        _ ≤ ((∑ q ∈ P, a q) * Real.exp 1 / k) ^ k := h3
        _ ≤ Real.exp (-1) ^ k := h5
        _ = Real.exp (-((r : ℝ) + 1)) * (Real.exp (-1)) ^ m := h6
        _ ≤ Real.exp (-((r : ℝ) + 1)) * (1 / 2) ^ m := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            exact pow_le_pow_left₀ (Real.exp_pos _).le h7 m
    have hsum : ∑ m ∈ range P.card, |F (r + 1 + m)| ≤ 2 * Real.exp (-((r : ℝ) + 1)) := by
      calc ∑ m ∈ range P.card, |F (r + 1 + m)|
          ≤ ∑ m ∈ range P.card, Real.exp (-((r : ℝ) + 1)) * (1 / 2) ^ m :=
            sum_le_sum fun m _ => hbound m
        _ = Real.exp (-((r : ℝ) + 1)) * ∑ m ∈ range P.card, (1 / 2 : ℝ) ^ m := by
            rw [mul_sum]
        _ ≤ Real.exp (-((r : ℝ) + 1)) * 2 :=
            mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (Real.exp_pos _).le
        _ = 2 * Real.exp (-((r : ℝ) + 1)) := by ring
    have := abs_sum_le_sum_abs (fun m => F (r + 1 + m)) (range P.card)
    have h8 : -(∑ m ∈ range P.card, |F (r + 1 + m)|) ≤ ∑ m ∈ range P.card, F (r + 1 + m) := by
      have := neg_abs_le (∑ m ∈ range P.card, F (r + 1 + m))
      linarith
    linarith
  have : ∑ j ∈ range (r + 1), F j =
      ∏ q ∈ P, (1 - a q) - ∑ m ∈ range P.card, F (r + 1 + m) := by linarith
  calc ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, ∏ q ∈ T, a q
      = ∑ j ∈ range (r + 1), F j := rfl
    _ = ∏ q ∈ P, (1 - a q) - ∑ m ∈ range P.card, F (r + 1 + m) := this
    _ ≤ ∏ q ∈ P, (1 - a q) + 2 * Real.exp (-((r : ℝ) + 1)) := by linarith


/-- Basic Brun pure-sieve estimate with all parameters explicit. -/
theorem twin_count_basic (a b : ℝ)
    (hcount : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ 3 ≤ q) → ∀ N : ℕ,
      |(cntT N T : ℝ) - (N : ℝ) * ∏ q ∈ T, (2 / (q : ℝ))| ≤ 2 ^ T.card)
    (hprod : ∀ N : ℕ, 2 ≤ N →
      ∏ p ∈ (range N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log N)
    (hsum : ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ (range N).filter Nat.Prime, 1 / (p : ℝ) ≤ a * Real.log (Real.log N) + b)
    (N z r : ℕ) (hz : 3 ≤ z) (hr : Even r)
    (hσ : Real.exp 2 * (2 * (a * Real.log (Real.log z) + b)) ≤ (r : ℝ) + 1) :
    (((Icc 1 N).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (z : ℝ) + (N : ℝ) * (4 / (Real.log z) ^ 2 + 2 * Real.exp (-((r : ℝ) + 1))) +
        ((r : ℝ) + 1) * (3 * (z : ℝ)) ^ r := by
  classical
  set P : Finset ℕ := (range z).filter (fun p => p.Prime ∧ 3 ≤ p) with hPdef
  have hP : ∀ q ∈ P, q.Prime ∧ 3 ≤ q := by
    intro q hq
    exact (mem_filter.mp hq).2
  have hPz : ∀ q ∈ P, q < z := fun q hq => mem_range.mp (mem_filter.mp hq).1
  -- Step 1: reduce to the sieve set
  have hS1 : (((Icc 1 N).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (z : ℝ) + (((Icc 1 N).filter (fun n => ∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0))).card : ℝ) := by
    have hsub : (Icc 1 N).filter (fun p => p.Prime ∧ (p + 2).Prime) ⊆
        range z ∪ (Icc 1 N).filter (fun n => ∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0)) := by
      intro p hp
      rw [mem_filter] at hp
      by_cases hpz : p < z
      · exact mem_union_left _ (mem_range.mpr hpz)
      · refine mem_union_right _ (mem_filter.mpr ⟨hp.1, ?_⟩)
        intro q hq hcond
        obtain ⟨hqp, hq3⟩ := hP q hq
        have hqz := hPz q hq
        rcases hcond with h | h
        · have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h
          rcases (Nat.Prime.eq_one_or_self_of_dvd hp.2.1 q hdvd) with h1 | h1
          · omega
          · omega
        · have hdvd : q ∣ p + 2 := Nat.dvd_of_mod_eq_zero h
          rcases (Nat.Prime.eq_one_or_self_of_dvd hp.2.2 q hdvd) with h1 | h1
          · omega
          · omega
    have hc := card_le_card hsub
    have hc2 := card_union_le (range z)
      ((Icc 1 N).filter (fun n => ∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0)))
    rw [card_range] at hc2
    have : ((Icc 1 N).filter (fun p => p.Prime ∧ (p + 2).Prime)).card ≤
        z + ((Icc 1 N).filter (fun n => ∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0))).card :=
      hc.trans hc2
    exact_mod_cast this
  -- Step 2: sieve inequality
  have hS2 := sieve_upper P N r hr (fun T hT => hcount T (fun q hq => hP q (hT hq)) N)
  -- Step 3: alternating sum bound
  have hσP : Real.exp 2 * (∑ q ∈ P, (2 / (q : ℝ))) ≤ (r : ℝ) + 1 := by
    have hsub : ∑ q ∈ P, (2 / (q : ℝ)) ≤
        2 * ∑ p ∈ (range z).filter Nat.Prime, 1 / (p : ℝ) := by
      rw [mul_sum]
      calc ∑ q ∈ P, (2 / (q : ℝ)) = ∑ q ∈ P, 2 * (1 / (q : ℝ)) := by
            refine sum_congr rfl fun q _ => by ring
        _ ≤ ∑ q ∈ (range z).filter Nat.Prime, 2 * (1 / (q : ℝ)) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => by positivity)
            intro q hq
            rw [mem_filter] at hq ⊢
            exact ⟨hq.1, hq.2.1⟩
    have h3 := hsum z hz
    have hexp : 0 ≤ Real.exp 2 := (Real.exp_pos _).le
    calc Real.exp 2 * (∑ q ∈ P, (2 / (q : ℝ)))
        ≤ Real.exp 2 * (2 * ∑ p ∈ (range z).filter Nat.Prime, 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hsub hexp
      _ ≤ Real.exp 2 * (2 * (a * Real.log (Real.log z) + b)) :=
          mul_le_mul_of_nonneg_left (by linarith) hexp
      _ ≤ (r : ℝ) + 1 := hσ
  have hS3 := alt_sum_le (fun q : ℕ => 2 / (q : ℝ)) (fun q => by positivity) P r hσP
  -- Step 4: product bound
  have hprodP : ∏ q ∈ P, (1 - 2 / (q : ℝ)) ≤ 4 / (Real.log z) ^ 2 := by
    have h2 : (2 : ℕ) < z := by omega
    have hPr : (range z).filter Nat.Prime = insert 2 P := by
      ext p
      simp only [hPdef, mem_filter, mem_range, mem_insert]
      constructor
      · rintro ⟨hpz, hpp⟩
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · exact Or.inr ⟨hpz, hpp, by have := hpp.two_le; omega⟩
      · rintro (rfl | ⟨hpz, hpp, _⟩)
        · exact ⟨h2, Nat.prime_two⟩
        · exact ⟨hpz, hpp⟩
    have h2P : 2 ∉ P := by
      intro h
      have := (hP 2 h).2
      omega
    have hpr := hprod z (by omega)
    rw [hPr, prod_insert h2P] at hpr
    have hnn : 0 ≤ ∏ q ∈ P, (1 - 1 / (q : ℝ)) :=
      prod_nonneg fun q hq => by
        have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (hP q hq).2
        rw [sub_nonneg, div_le_one (by linarith)]
        linarith
    have hlogpos : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hP1 : ∏ q ∈ P, (1 - 1 / (q : ℝ)) ≤ 2 / Real.log z := by
      have : (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
      rw [this] at hpr
      have h' : 1 / 2 * ∏ q ∈ P, (1 - 1 / (q : ℝ)) ≤ 1 / Real.log z := hpr
      calc ∏ q ∈ P, (1 - 1 / (q : ℝ)) ≤ 2 * (1 / Real.log z) := by linarith
        _ = 2 / Real.log z := by ring
    calc ∏ q ∈ P, (1 - 2 / (q : ℝ))
        ≤ ∏ q ∈ P, (1 - 1 / (q : ℝ)) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun q hq => ?_) (fun q hq => ?_)
          · have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (hP q hq).2
            rw [sub_nonneg, div_le_one (by linarith)]
            linarith
          · have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (hP q hq).2
            have hqpos : (0 : ℝ) < q := by linarith
            have : (1 - 1 / (q : ℝ)) ^ 2 - (1 - 2 / (q : ℝ)) = 1 / (q : ℝ) ^ 2 := by
              field_simp
              ring
            have h0 : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
            linarith
      _ = (∏ q ∈ P, (1 - 1 / (q : ℝ))) ^ 2 := by rw [prod_pow]
      _ ≤ (2 / Real.log z) ^ 2 := pow_le_pow_left₀ hnn hP1 2
      _ = 4 / (Real.log z) ^ 2 := by rw [div_pow]; norm_num
  -- Step 5: error term bound
  have hE : ∑ j ∈ range (r + 1), (2 : ℝ) ^ j * (P.card.choose j : ℝ) ≤
      ((r : ℝ) + 1) * (3 * (z : ℝ)) ^ r := by
    have hPcard : P.card ≤ z := by
      calc P.card ≤ (range z).card := card_le_card (filter_subset _ _)
        _ = z := card_range z
    have hz1 : (1 : ℝ) ≤ 3 * (z : ℝ) := by
      have : (3 : ℝ) ≤ z := by exact_mod_cast hz
      linarith
    have hterm : ∀ j ∈ range (r + 1), (2 : ℝ) ^ j * (P.card.choose j : ℝ) ≤ (3 * (z : ℝ)) ^ r := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hch : (P.card.choose j : ℝ) ≤ (P.card : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow P.card j
      calc (2 : ℝ) ^ j * (P.card.choose j : ℝ) ≤ (2 : ℝ) ^ j * (P.card : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left hch (by positivity)
        _ = (2 * (P.card : ℝ)) ^ j := by rw [mul_pow]
        _ ≤ (3 * (z : ℝ)) ^ j := by
            apply pow_le_pow_left₀ (by positivity)
            have : (P.card : ℝ) ≤ z := by exact_mod_cast hPcard
            have : (0 : ℝ) ≤ z := Nat.cast_nonneg z
            linarith
        _ ≤ (3 * (z : ℝ)) ^ r := pow_le_pow_right₀ hz1 hjr
    calc ∑ j ∈ range (r + 1), (2 : ℝ) ^ j * (P.card.choose j : ℝ)
        ≤ ∑ j ∈ range (r + 1), (3 * (z : ℝ)) ^ r := sum_le_sum hterm
      _ = ((r : ℝ) + 1) * (3 * (z : ℝ)) ^ r := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  -- Combine
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (((Icc 1 N).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ)
      ≤ (z : ℝ) + (((Icc 1 N).filter (fun n => ∀ q ∈ P, ¬ (n % q = 0 ∨ (n + 2) % q = 0))).card : ℝ) :=
        hS1
    _ ≤ (z : ℝ) + ((N : ℝ) * ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P,
          ∏ q ∈ T, (2 / (q : ℝ)) +
        ∑ j ∈ range (r + 1), (2 : ℝ) ^ j * (P.card.choose j : ℝ)) := by linarith
    _ ≤ (z : ℝ) + ((N : ℝ) * (∏ q ∈ P, (1 - 2 / (q : ℝ)) + 2 * Real.exp (-((r : ℝ) + 1))) +
        ((r : ℝ) + 1) * (3 * (z : ℝ)) ^ r) := by
        have := mul_le_mul_of_nonneg_left hS3 hN0
        linarith
    _ ≤ (z : ℝ) + (N : ℝ) * (4 / (Real.log z) ^ 2 + 2 * Real.exp (-((r : ℝ) + 1))) +
        ((r : ℝ) + 1) * (3 * (z : ℝ)) ^ r := by
        have := mul_le_mul_of_nonneg_left hprodP hN0
        nlinarith [this]

lemma six_le_exp_two : (6 : ℝ) ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

/-- Constant controlling the number of sieve levels. -/
noncomputable abbrev Kc (a1 b1 : ℝ) : ℝ := 4 * Real.exp 2 * (a1 + b1) + 2

set_option maxHeartbeats 1000000 in
theorem twin_count_param (a1 b1 : ℝ) (ha1 : 1 ≤ a1) (hb1 : 0 ≤ b1)
    (hcount : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ 3 ≤ q) → ∀ N : ℕ,
      |(cntT N T : ℝ) - (N : ℝ) * ∏ q ∈ T, (2 / (q : ℝ))| ≤ 2 ^ T.card)
    (hprod : ∀ N : ℕ, 2 ≤ N →
      ∏ p ∈ (range N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log N)
    (hsum : ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ (range N).filter Nat.Prime, 1 / (p : ℝ) ≤ a1 * Real.log (Real.log N) + b1)
    (x : ℝ) (hx1 : 1 < x) (hy : Real.exp 1 ≤ Real.log x)
    (H1 : 4 * Kc a1 b1 * Real.log (Real.log x) * Real.log 3 ≤ Real.log x)
    (H3 : 2 * (Real.log x) ^ (⌈2 * Kc a1 b1⌉₊ + 2) ≤ Real.exp (3 * Real.log x / 4)) :
    (((Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (256 * Kc a1 b1 ^ 2 + 3) * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
  set y := Real.log x with hydef
  set L := Real.log y with hLdef
  set K := Kc a1 b1 with hK
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hypos]
    exact hy
  have hexp_y : Real.exp y = x := Real.exp_log hxpos
  have hexp_L : Real.exp L = y := Real.exp_log hypos
  have e2pos : 0 < Real.exp 2 := Real.exp_pos 2
  have e2ge : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hK2 : 2 ≤ K := by
    have : 0 ≤ 4 * Real.exp 2 * (a1 + b1) := by positivity
    rw [hK]
    unfold Kc
    linarith
  -- parameters
  set S : ℝ := 2 * (a1 * L + b1) with hS
  have hSge : 2 * L ≤ S := by
    rw [hS]; nlinarith
  have hSpos : 0 < S := by linarith
  set c : ℕ := ⌈Real.exp 2 * S⌉₊ with hc
  have hcge : Real.exp 2 * S ≤ c := Nat.le_ceil _
  have hclt : (c : ℝ) < Real.exp 2 * S + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc1 : 1 ≤ c := Nat.ceil_pos.mpr (by positivity)
  have hc1' : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  set r : ℕ := 2 * c with hr
  have hr_even : Even r := ⟨c, by omega⟩
  have hrc : (r : ℝ) = 2 * c := by rw [hr]; push_cast; ring
  have hr2 : (2 : ℝ) ≤ r := by rw [hrc]; linarith
  have hrpos : (0 : ℝ) < r := by linarith
  have hrK : (r : ℝ) ≤ K * L := by
    have h1 : (r : ℝ) ≤ 2 * (Real.exp 2 * S + 1) := by rw [hrc]; linarith
    have h2 : 2 * (Real.exp 2 * S + 1) = 4 * Real.exp 2 * (a1 * L) + 4 * Real.exp 2 * b1 + 2 := by
      rw [hS]; ring
    have h3 : K * L = 4 * Real.exp 2 * (a1 * L) + 4 * Real.exp 2 * b1 * L + 2 * L := by
      rw [hK]; unfold Kc; ring
    have h4 : 4 * Real.exp 2 * b1 ≤ 4 * Real.exp 2 * b1 * L := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) e2pos.le) hb1
      nlinarith
    linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  set t : ℝ := Real.exp (y / (4 * r)) with ht
  have hytr : Real.log 3 ≤ y / (4 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hrK (by positivity : 0 ≤ 4 * Real.log 3)
    nlinarith
  have ht3 : 3 ≤ t := by
    rw [ht]
    calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (y / (4 * r)) := Real.exp_le_exp.mpr hytr
  set z : ℕ := ⌊t⌋₊ with hz
  have hz3 : 3 ≤ z := Nat.le_floor (by exact_mod_cast ht3)
  have hzt : (z : ℝ) ≤ t := Nat.floor_le (by positivity)
  have hzlow : t - 1 < z := Nat.sub_one_lt_floor t
  have hz3r : (3 : ℝ) ≤ z := by exact_mod_cast hz3
  have hzpos : (0 : ℝ) < z := by linarith
  have hlogt : Real.log t = y / (4 * r) := Real.log_exp _
  have hlogt1 : 1 ≤ Real.log t := by rw [hlogt]; linarith
  have h23 : 2 * t / 3 ≤ z := by linarith
  have hlogz : Real.log t / 2 ≤ Real.log z := by
    have h1 : Real.log (2 * t / 3) ≤ Real.log z := Real.log_le_log (by positivity) h23
    have h2 : Real.log (2 * t / 3) = Real.log t - Real.log (3 / 2) := by
      rw [show 2 * t / 3 = t / (3 / 2) by field_simp, Real.log_div (by positivity) (by norm_num)]
    have h3 : Real.log (3 / 2) ≤ 1 / 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      linarith
    linarith
  have hlogz' : y / (8 * r) ≤ Real.log z := by
    rw [hlogt] at hlogz
    have : y / (4 * r) / 2 = y / (8 * r) := by rw [div_div]; congr 1; ring
    linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogz_le : Real.log z ≤ y := by
    calc Real.log z ≤ Real.log t := Real.log_le_log hzpos hzt
      _ = y / (4 * r) := hlogt
      _ ≤ y := div_le_self hypos.le (by linarith)
  have hLL : Real.log (Real.log z) ≤ L := Real.log_le_log hlogz_pos hlogz_le
  have hσ : Real.exp 2 * (2 * (a1 * Real.log (Real.log z) + b1)) ≤ (r : ℝ) + 1 := by
    calc Real.exp 2 * (2 * (a1 * Real.log (Real.log z) + b1))
        ≤ Real.exp 2 * (2 * (a1 * L + b1)) := by
          gcongr
      _ = Real.exp 2 * S := rfl
      _ ≤ c := hcge
      _ ≤ (r : ℝ) + 1 := by rw [hrc]; linarith
  have hb := twin_count_basic a1 b1 hcount hprod hsum ⌊x⌋₊ z r hz3 hr_even hσ
  -- Bounds
  have hN : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hN0 : (0 : ℝ) ≤ ⌊x⌋₊ := Nat.cast_nonneg _
  have hlogz_sq : 4 / (Real.log z) ^ 2 ≤ 256 * (r : ℝ) ^ 2 / y ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : y ≤ 8 * r * Real.log z := by
      rw [div_le_iff₀ (by positivity)] at hlogz'
      linarith
    have := pow_le_pow_left₀ hypos.le h8 2
    nlinarith
  have hy2 : Real.exp (2 * L) = y ^ 2 := by
    rw [show 2 * L = L + L by ring, Real.exp_add, hexp_L]; ring
  have hexpr : 2 * Real.exp (-((r : ℝ) + 1)) ≤ 2 / y ^ 2 := by
    have h2L : 2 * L ≤ (r : ℝ) + 1 := by
      have h1 : S ≤ Real.exp 2 * S := le_mul_of_one_le_left hSpos.le e2ge
      have h2 : (c : ℝ) ≤ r := by rw [hrc]; linarith
      linarith
    have h1 : Real.exp (-((r : ℝ) + 1)) ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(2 * L)) = (y ^ 2)⁻¹ := by rw [Real.exp_neg, hy2]
    rw [h2] at h1
    calc 2 * Real.exp (-((r : ℝ) + 1)) ≤ 2 * (y ^ 2)⁻¹ := by linarith
      _ = 2 / y ^ 2 := by rw [div_eq_mul_inv]
  have hz_exp : (z : ℝ) ≤ Real.exp (y / 8) := by
    calc (z : ℝ) ≤ t := hzt
      _ ≤ Real.exp (y / 8) := by
          rw [ht]
          apply Real.exp_le_exp.mpr
          apply div_le_div_of_nonneg_left hypos.le (by norm_num)
          linarith
  set n : ℕ := ⌈2 * K⌉₊ with hn
  have hynge : 1 ≤ y := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow : ((r : ℝ) + 1) * (3 * (z : ℝ)) ^ r ≤ y ^ n * Real.exp (y / 4) := by
    have h1 : (3 * (z : ℝ)) ^ r ≤ 3 ^ r * Real.exp (y / 4) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (z : ℝ) ^ r ≤ t ^ r := pow_le_pow_left₀ hzpos.le hzt r
        _ = Real.exp (y / 4) := by
            rw [ht, ← Real.exp_natCast_mul]
            congr 1
            field_simp
    have h2 : (r : ℝ) + 1 ≤ 2 ^ r := by
      have := Nat.lt_two_pow_self (n := r)
      exact_mod_cast this
    have h3 : ((r : ℝ) + 1) * 3 ^ r ≤ y ^ n := by
      calc ((r : ℝ) + 1) * 3 ^ r ≤ 2 ^ r * 3 ^ r :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 6 ^ r := by rw [← mul_pow]; norm_num
        _ ≤ (Real.exp 2) ^ r := by
            exact pow_le_pow_left₀ (by norm_num) six_le_exp_two r
        _ = Real.exp (2 * r) := by rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ Real.exp (n * L) := by
            apply Real.exp_le_exp.mpr
            have h1 : (2 * K) ≤ n := Nat.le_ceil _
            have h2' : (2 : ℝ) * r ≤ 2 * (K * L) := by linarith
            have h3 : 2 * K * L ≤ n * L := mul_le_mul_of_nonneg_right h1 (by linarith)
            linarith
        _ = y ^ n := by rw [Real.exp_natCast_mul, hexp_L]
    calc ((r : ℝ) + 1) * (3 * (z : ℝ)) ^ r
        ≤ ((r : ℝ) + 1) * (3 ^ r * Real.exp (y / 4)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (((r : ℝ) + 1) * 3 ^ r) * Real.exp (y / 4) := by ring
      _ ≤ y ^ n * Real.exp (y / 4) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  -- Combine
  set u : ℝ := x / y ^ 2 with hu
  have hupos : 0 < u := by positivity
  have hmain : 2 * (y ^ n * Real.exp (y / 4)) ≤ u := by
    have hyn : 0 < y ^ n := by positivity
    have h := H3
    have hexp34 : Real.exp (3 * y / 4) * Real.exp (y / 4) = x := by
      rw [← Real.exp_add, show 3 * y / 4 + y / 4 = y by ring, hexp_y]
    calc 2 * (y ^ n * Real.exp (y / 4)) = (2 * y ^ (n + 2)) * Real.exp (y / 4) / y ^ 2 := by
          rw [eq_div_iff (by positivity)]
          ring
      _ ≤ Real.exp (3 * y / 4) * Real.exp (y / 4) / y ^ 2 := by
          gcongr
      _ = u := by rw [hexp34]
  have hexp8 : Real.exp (y / 8) ≤ y ^ n * Real.exp (y / 4) := by
    have h1 : Real.exp (y / 8) ≤ Real.exp (y / 4) := Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 ≤ y ^ n := one_le_pow₀ hynge
    calc Real.exp (y / 8) ≤ Real.exp (y / 4) := h1
      _ = 1 * Real.exp (y / 4) := (one_mul _).symm
      _ ≤ y ^ n * Real.exp (y / 4) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hr2le : (r : ℝ) ^ 2 ≤ (K * L) ^ 2 := pow_le_pow_left₀ hrpos.le hrK 2
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hxu : x * (1 / y ^ 2) = u := by rw [hu]; ring
  calc (((Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ)
      ≤ (z : ℝ) + (⌊x⌋₊ : ℝ) * (4 / (Real.log z) ^ 2 + 2 * Real.exp (-((r : ℝ) + 1))) +
        ((r : ℝ) + 1) * (3 * (z : ℝ)) ^ r := hb
    _ ≤ Real.exp (y / 8) + x * (256 * (r : ℝ) ^ 2 / y ^ 2 + 2 / y ^ 2) +
        y ^ n * Real.exp (y / 4) := by
        have h1 : (⌊x⌋₊ : ℝ) * (4 / (Real.log z) ^ 2 + 2 * Real.exp (-((r : ℝ) + 1))) ≤
            x * (256 * (r : ℝ) ^ 2 / y ^ 2 + 2 / y ^ 2) := by
          have hs : 4 / (Real.log z) ^ 2 + 2 * Real.exp (-((r : ℝ) + 1)) ≤
              256 * (r : ℝ) ^ 2 / y ^ 2 + 2 / y ^ 2 := add_le_add hlogz_sq hexpr
          have hs0 : 0 ≤ 256 * (r : ℝ) ^ 2 / y ^ 2 + 2 / y ^ 2 := by positivity
          calc (⌊x⌋₊ : ℝ) * (4 / (Real.log z) ^ 2 + 2 * Real.exp (-((r : ℝ) + 1)))
              ≤ (⌊x⌋₊ : ℝ) * (256 * (r : ℝ) ^ 2 / y ^ 2 + 2 / y ^ 2) :=
                mul_le_mul_of_nonneg_left hs hN0
            _ ≤ x * (256 * (r : ℝ) ^ 2 / y ^ 2 + 2 / y ^ 2) :=
                mul_le_mul_of_nonneg_right hN hs0
        have h2 : (z : ℝ) ≤ Real.exp (y / 8) := hz_exp
        linarith
    _ ≤ (256 * K ^ 2 + 3) * x * L ^ 2 / y ^ 2 := by
        have e1 : x * (256 * (r : ℝ) ^ 2 / y ^ 2 + 2 / y ^ 2) = (256 * (r : ℝ) ^ 2 + 2) * u := by
          rw [hu]; field_simp
        have e2 : (256 * K ^ 2 + 3) * x * L ^ 2 / y ^ 2 = (256 * K ^ 2 + 3) * L ^ 2 * u := by
          rw [hu]; field_simp
        rw [e1, e2]
        have hA : (256 * (r : ℝ) ^ 2 + 2) * u ≤ (256 * (K * L) ^ 2 + 2) * u :=
          mul_le_mul_of_nonneg_right (by linarith) hupos.le
        have hB : Real.exp (y / 8) + y ^ n * Real.exp (y / 4) ≤ u := by linarith
        have hC : (256 * (K * L) ^ 2 + 2) * u + u ≤ (256 * K ^ 2 + 3) * L ^ 2 * u := by
          have : (256 * (K * L) ^ 2 + 2 + 1) ≤ (256 * K ^ 2 + 3) * L ^ 2 := by
            have : (256 * (K * L) ^ 2 + 2 + 1) = 256 * K ^ 2 * L ^ 2 + 3 := by ring
            rw [this]
            nlinarith [sq_nonneg K]
          nlinarith
        linarith

lemma eventually_conditions (K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℝ in Filter.atTop, 1 < x ∧ Real.exp 1 ≤ Real.log x ∧
      4 * K * Real.log (Real.log x) * Real.log 3 ≤ Real.log x ∧
      2 * (Real.log x) ^ (⌈2 * K⌉₊ + 2) ≤ Real.exp (3 * Real.log x / 4) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set c1 : ℝ := 4 * K * Real.log 3 with hc1
  have hc1pos : 0 < c1 := by positivity
  set m : ℕ := ⌈2 * K⌉₊ + 2 with hm
  have hA : ∀ᶠ y : ℝ in Filter.atTop, Real.exp 1 ≤ y := Filter.eventually_ge_atTop _
  have hB : ∀ᶠ y : ℝ in Filter.atTop, ‖Real.log y‖ ≤ (1 / c1) * ‖y‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  set ε : ℝ := 1 / (2 * (4 / 3 : ℝ) ^ m) with hε
  have hεpos : 0 < ε := by positivity
  have hC0 : ∀ᶠ w : ℝ in Filter.atTop, ‖w ^ m‖ ≤ ε * ‖Real.exp w‖ :=
    (Real.isLittleO_pow_exp_atTop (n := m)).bound hεpos
  have htend : Filter.Tendsto (fun y : ℝ => 3 / 4 * y) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
  have hC : ∀ᶠ y : ℝ in Filter.atTop, ‖(3 / 4 * y) ^ m‖ ≤ ε * ‖Real.exp (3 / 4 * y)‖ :=
    htend.eventually hC0
  have hE : ∀ᶠ y : ℝ in Filter.atTop,
      Real.exp 1 ≤ y ∧ c1 * Real.log y ≤ y ∧ 2 * y ^ m ≤ Real.exp (3 * y / 4) := by
    filter_upwards [hA, hB, hC] with y hy1 hy2 hy3
    have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy1
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg (by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith)
    refine ⟨hy1, ?_, ?_⟩
    · rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hypos.le] at hy2
      calc c1 * Real.log y ≤ c1 * ((1 / c1) * y) := mul_le_mul_of_nonneg_left hy2 hc1pos.le
        _ = y := by field_simp
    · have hw : 0 ≤ 3 / 4 * y := by positivity
      rw [Real.norm_of_nonneg (pow_nonneg hw m), Real.norm_of_nonneg (Real.exp_pos _).le] at hy3
      have e1 : (3 * y / 4) = 3 / 4 * y := by ring
      rw [e1]
      have e2 : y ^ m = (4 / 3 : ℝ) ^ m * (3 / 4 * y) ^ m := by
        rw [← mul_pow]; congr 1; ring
      calc 2 * y ^ m = 2 * ((4 / 3 : ℝ) ^ m * (3 / 4 * y) ^ m) := by rw [← e2]
        _ ≤ 2 * ((4 / 3 : ℝ) ^ m * (ε * Real.exp (3 / 4 * y))) := by
            gcongr
        _ = Real.exp (3 / 4 * y) := by
            rw [hε]; field_simp
  have hF := Real.tendsto_log_atTop.eventually hE
  filter_upwards [Filter.eventually_gt_atTop 1, hF] with x hx1 hx2
  obtain ⟨h1, h2, h3⟩ := hx2
  refine ⟨hx1, h1, ?_, h3⟩
  calc 4 * K * Real.log (Real.log x) * Real.log 3 = c1 * Real.log (Real.log x) := by
        rw [hc1]; ring
    _ ≤ Real.log x := h2

/-- Brun's pure sieve bound for twin primes: `π₂(x) ≪ x (log log x)² / (log x)²`. -/
theorem twin_prime_count_le_of_inputs (a b : ℝ)
    (hcount : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ 3 ≤ q) → ∀ N : ℕ,
      |(cntT N T : ℝ) - (N : ℝ) * ∏ q ∈ T, (2 / (q : ℝ))| ≤ 2 ^ T.card)
    (hprod : ∀ N : ℕ, 2 ≤ N →
      ∏ p ∈ (range N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log N)
    (hsum : ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ (range N).filter Nat.Prime, 1 / (p : ℝ) ≤ a * Real.log (Real.log N) + b) :
    ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X ≤ x →
      (((Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
        C * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
  have hsum1 : ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ (range N).filter Nat.Prime, 1 / (p : ℝ) ≤
        max a 1 * Real.log (Real.log N) + max b 0 := by
    intro N hN
    have h := hsum N hN
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogN : 1 ≤ Real.log N := by
      have h3 : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have := Real.exp_one_lt_d9
        linarith
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hN3
      linarith
    have hLL : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hlogN
    have h1 : a * Real.log (Real.log N) ≤ max a 1 * Real.log (Real.log N) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hLL
    have h2 : b ≤ max b 0 := le_max_left _ _
    linarith
  set a1 := max a 1 with ha1
  set b1 := max b 0 with hb1
  have ha1' : 1 ≤ a1 := le_max_right _ _
  have hb1' : 0 ≤ b1 := le_max_right _ _
  have hK : 0 < Kc a1 b1 := by
    unfold Kc
    have : 0 ≤ 4 * Real.exp 2 * (a1 + b1) := by positivity
    linarith
  have hev := eventually_conditions (Kc a1 b1) hK
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨256 * Kc a1 b1 ^ 2 + 3, X, by positivity, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hX x hx
  exact twin_count_param a1 b1 ha1' hb1' hcount hprod hsum1 x h1 h2 h3 h4


end Sieve

section SummableSection



/-- Indicator-weighted reciprocal on twin primes. -/
noncomputable def tg (n : ℕ) : ℝ := if n.Prime ∧ (n + 2).Prime then 1 / (n : ℝ) else 0

lemma tg_nonneg (n : ℕ) : 0 ≤ tg n := by
  unfold tg; split_ifs <;> positivity

lemma block (K : ℕ) :
    ∑ i ∈ Ico (2 ^ K) (2 ^ (K + 1)), tg i ≤
      (((Icc 1 (2 ^ (K + 1))).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) / 2 ^ K := by
  have h1 : ∀ i ∈ Ico (2 ^ K) (2 ^ (K + 1)), tg i ≤
      (if (i.Prime ∧ (i + 2).Prime) then (1 : ℝ) else 0) * (1 / 2 ^ K) := by
    intro i hi
    rw [mem_Ico] at hi
    unfold tg
    split_ifs
    · rw [one_mul]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hi.1
    · simp
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul, sum_boole, ← div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Ico (2 ^ K) (2 ^ (K + 1))).filter (fun p => p.Prime ∧ (p + 2).Prime) ⊆
      (Icc 1 (2 ^ (K + 1))).filter (fun p => p.Prime ∧ (p + 2).Prime) := by
    apply filter_subset_filter
    intro i hi
    rw [mem_Ico] at hi
    rw [mem_Icc]
    exact ⟨le_trans Nat.one_le_two_pow hi.1, hi.2.le⟩
  exact_mod_cast card_le_card hsub

lemma log_sq_div_le (y : ℝ) (hy : 1 ≤ y) :
    (Real.log y) ^ 2 / y ^ 2 ≤ 16 * y ^ (-(3 / 2 : ℝ)) := by
  have hy0 : 0 < y := by linarith
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy
  have h1 : Real.log y ≤ y ^ ((1 : ℝ) / 4) / (1 / 4) :=
    Real.log_le_rpow_div hy0.le (by norm_num)
  have h2 : (Real.log y) ^ 2 ≤ 16 * y ^ ((1 : ℝ) / 2) := by
    have h3 : (Real.log y) ^ 2 ≤ (y ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 2 :=
      pow_le_pow_left₀ hl h1 2
    have h4 : (y ^ ((1 : ℝ) / 4)) ^ 2 = y ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    calc (Real.log y) ^ 2 ≤ (y ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 2 := h3
      _ = 16 * (y ^ ((1 : ℝ) / 4)) ^ 2 := by ring
      _ = 16 * y ^ ((1 : ℝ) / 2) := by rw [h4]
  have h5 : y ^ (-(3 / 2 : ℝ)) = y ^ ((1 : ℝ) / 2) / y ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_sub hy0]; norm_num
  rw [h5, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h2 (by positivity)

lemma summable_e : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)))) := by
  have := (Real.summable_nat_rpow (p := -(3 / 2 : ℝ))).2 (by norm_num)
  have h2 := (summable_nat_add_iff 1).2 this
  simpa using h2

lemma tg_summable (C X : ℝ) (_hC : 0 < C)
    (h : ∀ x : ℝ, X ≤ x → (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ)
      ≤ C * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) :
    Summable tg := by
  obtain ⟨K0, hK0⟩ := exists_nat_gt (max X 3)
  -- d k, the bound for large k
  set L := Real.log 2 with hL
  have hLpos : 0 < L := Real.log_pos (by norm_num)
  set d : ℕ → ℝ := fun k => 32 * C * (L ^ (-(3 / 2 : ℝ))) * (((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) with hd
  have hdsum : Summable d := summable_e.mul_left _
  have hd0 : ∀ k, 0 ≤ d k := fun k => by simp only [hd]; positivity
  set b : ℕ → ℝ := fun k => d k + (if k < K0 then 1 else 0) with hb
  have hbsum : Summable b := by
    refine hdsum.add ?_
    refine summable_of_ne_finset_zero (s := range K0) ?_
    intro k hk
    rw [mem_range] at hk
    simp [hk]
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    simp only [hb]; have := hd0 k; split_ifs <;> linarith
  have hblock : ∀ k, ∑ i ∈ Ico (2 ^ k) (2 ^ (k + 1)), tg i ≤ b k := by
    intro k
    by_cases hk : k < K0
    · -- trivial bound by 1
      have hb1 : (1 : ℝ) ≤ b k := by
        simp only [hb, hk, ite_true]; have := hd0 k; linarith
      refine le_trans ?_ hb1
      refine (sum_le_sum (g := fun _ => (1 / 2 ^ k : ℝ)) ?_).trans ?_
      · intro i hi
        rw [mem_Ico] at hi
        unfold tg
        split_ifs
        · apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast hi.1
        · positivity
      · rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        have : (2 ^ (k + 1) - 2 ^ k : ℕ) = 2 ^ k := by
          rw [pow_succ]; omega
        rw [this]; push_cast
        rw [mul_one_div_cancel (by positivity)]
    · have hk := not_lt.mp hk
      have hb2 : d k ≤ b k := by
        simp only [hb]; split_ifs
        linarith
      refine le_trans ?_ hb2
      refine (block k).trans ?_
      have hkx : (2 : ℝ) ^ (k + 1) ≥ 3 := by
        have h1 : (K0 : ℝ) ≤ k := by exact_mod_cast hk
        have h2 : (k : ℝ) + 1 ≤ 2 ^ (k + 1) := by
          have := Nat.lt_two_pow_self (n := k + 1)
          exact_mod_cast this.le
        have := le_max_right X 3
        linarith
      have hXx : X ≤ (2 : ℝ) ^ (k + 1) := by
        have h1 : (K0 : ℝ) ≤ k := by exact_mod_cast hk
        have h2 : (k : ℝ) + 1 ≤ 2 ^ (k + 1) := by
          have := Nat.lt_two_pow_self (n := k + 1)
          exact_mod_cast this.le
        have := le_max_left X 3
        linarith
      have hh := h ((2 ^ (k + 1) : ℕ) : ℝ) (by push_cast; exact hXx)
      rw [Nat.floor_natCast] at hh
      push_cast at hh
      set x : ℝ := 2 ^ (k + 1) with hx
      have hlogx : Real.log x = ((k : ℝ) + 1) * L := by
        rw [hx, Real.log_pow]; push_cast; rfl
      have hy1 : 1 ≤ Real.log x := by
        have : Real.exp 1 ≤ x := by
          have := Real.exp_one_lt_d9; linarith
        simpa using Real.log_le_log (Real.exp_pos 1) this
      have hlb := log_sq_div_le (Real.log x) hy1
      have hxpos : 0 < x := by positivity
      have hlx : 0 < Real.log x := by linarith
      calc (_ : ℝ) / 2 ^ k ≤ C * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 / 2 ^ k :=
            div_le_div_of_nonneg_right hh (by positivity)
        _ = 2 * C * ((Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) := by
            rw [hx, pow_succ]; field_simp
        _ ≤ 2 * C * (16 * (Real.log x) ^ (-(3 / 2 : ℝ))) := by gcongr
        _ = d k := by
            rw [hlogx, Real.mul_rpow (by positivity) hLpos.le]
            simp only [hd]; ring
  refine summable_of_sum_range_le tg_nonneg (c := ∑' k, b k) ?_
  intro n
  -- n ≤ 2^n; bound partial sum over range (2^m)
  have key : ∀ m, ∑ i ∈ range (2 ^ m), tg i ≤ ∑ k ∈ range m, b k := by
    intro m
    induction m with
    | zero => simp [tg]
    | succ m ih =>
      rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)),
        sum_range_succ]
      exact add_le_add ih (hblock m)
  calc ∑ i ∈ range n, tg i ≤ ∑ i ∈ range (2 ^ n), tg i := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact range_subset_range.2 (Nat.lt_two_pow_self).le
        · intro i _ _; exact tg_nonneg i
    _ ≤ ∑ k ∈ range n, b k := key n
    _ ≤ ∑' k, b k := hbsum.sum_le_tsum _ (fun k _ => hb0 k)

theorem summable_of_twin_count_bound (C X : ℝ) (hC : 0 < C)
    (h : ∀ x : ℝ, X ≤ x → (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤ C * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) :
    Summable (fun p : {p : ℕ // p.Prime ∧ (p + 2).Prime} => (1 : ℝ) / p) := by
  have hs := tg_summable C X hC h
  have : tg = Set.indicator {p : ℕ | p.Prime ∧ (p + 2).Prime} (fun n : ℕ => (1 : ℝ) / n) := by
    funext n
    simp only [tg, Set.indicator, Set.mem_ofPred_eq]
  rw [this] at hs
  exact (summable_subtype_iff_indicator (s := {p : ℕ | p.Prime ∧ (p + 2).Prime})
    (f := fun n : ℕ => (1 : ℝ) / n)).2 hs


end SummableSection

/-- **Brun's sieve bound for twin primes**: there exist `C > 0` and `X` such that for all
`x ≥ X`, the number of twin primes `p ≤ x` satisfies
`π₂(x) ≤ C * x * (log (log x)) ^ 2 / (log x) ^ 2`. -/
theorem twin_prime_count_le :
    ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
        C * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
  obtain ⟨a, b, _, hsum⟩ := sum_inv_primes_le
  exact twin_prime_count_le_of_inputs a b count_conditions prod_one_sub_inv_le hsum

/-- **Brun's theorem** (`Q844612`): the sum of the reciprocals of all twin primes converges. -/
theorem bruns_theorem :
    Summable (fun p : {p : ℕ // p.Prime ∧ (p + 2).Prime} => (1 : ℝ) / p) := by
  obtain ⟨C, X, hC, hbound⟩ := twin_prime_count_le
  exact summable_of_twin_count_bound C X hC hbound

end BrunsTheorem
