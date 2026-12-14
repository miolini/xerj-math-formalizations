/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Set.Card

/-!
# Strassmann's Theorem and the Skolem-Mahler-Lech Theorem

This file formalizes **Strassmann's theorem** for restricted power series over the `p`-adic integers
`ℤ_[p]`, and deduces the **Skolem-Mahler-Lech theorem** for `p`-adic exponential sums.

## Main Results

- `StrassmannSkolemMahlerLech.strassmann_card_zeros_le`: If `a : ℕ → ℤ_[p]` tends to `0`,
  `a N ≠ 0`, and `∀ n > N, ‖a n‖ < ‖a N‖`, then `{x : ℤ_[p] | evalSeries a x = 0}` is finite
  of cardinality at most `N`.
- `StrassmannSkolemMahlerLech.strassmann_finite_zeros`: Every nonzero restricted power series
  over `ℤ_[p]` has only finitely many zeros in `ℤ_[p]`.
- `StrassmannSkolemMahlerLech.strassmann_eq_zero_of_infinite_zeros`: A restricted power series
  over `ℤ_[p]` with infinitely many zeros vanishes identically.
- `StrassmannSkolemMahlerLech.skolem_mahler_lech_one_add`: For `q = if p = 2 then 4 else p`,
  any `p`-adic exponential sum `∑ i ∈ s, c i * (1 + q * α i) ^ n` either vanishes for all
  `n : ℕ` or has only finitely many zeros in `ℕ`.
- `StrassmannSkolemMahlerLech.skolem_mahler_lech_units`: For any `p`-adic units `β i`
  (`‖β i‖ = 1`), the zero set of `∑ i ∈ s, c i * (β i) ^ n` in `ℕ` is, on each residue class
  modulo `M = if p = 2 then 2 else p - 1`, either all of `ℕ` or finite.
-/

@[expose] public section

namespace StrassmannSkolemMahlerLech

open Filter

section Strassmann

variable {p : ℕ} [Fact p.Prime]

/-- Evaluation of a `p`-adic power series `∑' n, a n * x ^ n` at `x : ℤ_[p]`. -/
noncomputable def evalSeries (a : ℕ → ℤ_[p]) (x : ℤ_[p]) : ℤ_[p] :=
  ∑' n : ℕ, a n * x ^ n

private lemma tendsto_mul_pow_zero {a : ℕ → ℤ_[p]} (ha : Tendsto a atTop (nhds 0))
    (x : ℤ_[p]) : Tendsto (fun n => a n * x ^ n) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at ha ⊢
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ha
  calc ‖a n * x ^ n‖ ≤ ‖a n‖ * ‖x ^ n‖ := norm_mul_le _ _
    _ ≤ ‖a n‖ * 1 := by
        gcongr
        calc ‖x ^ n‖ ≤ ‖x‖ ^ n := norm_pow_le _ _
          _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg _) (PadicInt.norm_le_one x) n
          _ = 1 := one_pow n
    _ = ‖a n‖ := mul_one _

/-- Any restricted power series over `ℤ_[p]` (with `a n → 0`) is summable at every `x : ℤ_[p]`. -/
theorem summable_evalSeries {a : ℕ → ℤ_[p]} (ha : Tendsto a atTop (nhds 0)) (x : ℤ_[p]) :
    Summable fun n => a n * x ^ n := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_mul_pow_zero ha x

private lemma norm_sum_le_of_forall_le {ι : Type*} [DecidableEq ι] {f : ι → ℤ_[p]}
    (s : Finset ι) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => simp [hc0]
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (hc a) ih)

private lemma norm_tsum_le_of_forall_le {ι : Type*} {f : ι → ℤ_[p]} (hf : Summable f)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i, ‖f i‖ ≤ c) : ‖∑' i, f i‖ ≤ c := by
  classical
  have hmem : (∑' i, f i) ∈ Metric.closedBall (0 : ℤ_[p]) c := by
    refine Metric.isClosed_closedBall.mem_of_tendsto hf.hasSum ?_
    refine Eventually.of_forall fun s => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_sum_le_of_forall_le s hc0 hc
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

private lemma norm_tsum_lt_of_tendsto_zero {f : ℕ → ℤ_[p]} (hf : Tendsto f atTop (nhds 0))
    {B : ℝ} (hB_pos : 0 < B) (h_lt : ∀ n, ‖f n‖ < B) :
    ‖∑' n, f n‖ < B := by
  have hsum : Summable f := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop]
    exact hf
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at hf
  obtain ⟨K, hK⟩ := hf (B / 2) (half_pos hB_pos)
  let K' : ℕ := max K 1
  have h0 : 0 ∈ Finset.range K' := Finset.mem_range.mpr (by omega)
  let c : ℝ := max (B / 2) ((Finset.range K').sup' ⟨0, h0⟩ fun n => ‖f n‖)
  have hc_lt : c < B := by
    refine max_lt (half_lt_self hB_pos) ?_
    obtain ⟨m, _, hmeq⟩ := Finset.exists_mem_eq_sup' ⟨0, h0⟩ (fun n => ‖f n‖)
    rw [hmeq]
    exact h_lt m
  have hc_nonneg : 0 ≤ c := le_trans (by linarith) (le_max_left _ _)
  have hc_le : ∀ n, ‖f n‖ ≤ c := by
    intro n
    by_cases hn : n < K'
    · exact le_trans (Finset.le_sup' (fun m => ‖f m‖) (Finset.mem_range.mpr hn)) (le_max_right _ _)
    · have hK_le : K ≤ n := by omega
      have hdist := hK n hK_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
      exact le_trans hdist.le (le_max_left _ _)
  exact lt_of_le_of_lt (norm_tsum_le_of_forall_le hsum hc_nonneg hc_le) hc_lt

private noncomputable def factorCoeff (a : ℕ → ℤ_[p]) (r : ℤ_[p]) (k : ℕ) : ℤ_[p] :=
  ∑' j : ℕ, a (k + 1 + j) * r ^ j

private lemma factorCoeff_tendsto_zero {a : ℕ → ℤ_[p]} (ha : Tendsto a atTop (nhds 0))
    (r : ℤ_[p]) : Tendsto (factorCoeff a r) atTop (nhds 0) := by
  have ha_norm := ha
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at ha_norm
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := ha_norm (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have ha_shift : Tendsto (fun j => a (k + 1 + j)) atTop (nhds 0) := by
    have heq : (fun j => a (k + 1 + j)) = (a ∘ fun j => j + (k + 1)) :=
      funext fun j => congrArg a (Nat.add_comm _ _)
    rw [heq]
    exact ha.comp (tendsto_add_atTop_nat (k + 1))
  have hsum : Summable (fun j => a (k + 1 + j) * r ^ j) :=
    summable_evalSeries ha_shift r
  have hbound : ∀ j, ‖a (k + 1 + j) * r ^ j‖ ≤ ε / 2 := by
    intro j
    have hj := hK (k + 1 + j) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hj
    calc ‖a (k + 1 + j) * r ^ j‖ ≤ ‖a (k + 1 + j)‖ * ‖r ^ j‖ := norm_mul_le _ _
      _ ≤ ‖a (k + 1 + j)‖ * 1 := by
          gcongr
          calc ‖r ^ j‖ ≤ ‖r‖ ^ j := norm_pow_le _ _
            _ ≤ 1 ^ j := pow_le_pow_left₀ (norm_nonneg _) (PadicInt.norm_le_one r) j
            _ = 1 := one_pow j
      _ = ‖a (k + 1 + j)‖ := mul_one _
      _ ≤ ε / 2 := hj.le
  exact lt_of_le_of_lt (norm_tsum_le_of_forall_le hsum (by positivity) hbound) (half_lt_self hε)

private lemma factorCoeff_rec {a : ℕ → ℤ_[p]} (ha : Tendsto a atTop (nhds 0))
    (r : ℤ_[p]) (k : ℕ) :
    factorCoeff a r k = a (k + 1) + r * factorCoeff a r (k + 1) := by
  have ha_shift : Tendsto (fun j => a (k + 1 + j)) atTop (nhds 0) := by
    have heq : (fun j => a (k + 1 + j)) = (a ∘ fun j => j + (k + 1)) :=
      funext fun j => congrArg a (Nat.add_comm _ _)
    rw [heq]
    exact ha.comp (tendsto_add_atTop_nat (k + 1))
  have hsum := summable_evalSeries ha_shift r
  rw [factorCoeff, hsum.tsum_eq_zero_add]
  simp only [Nat.add_zero, pow_zero, mul_one]
  congr 1
  have ha_shift1 : Tendsto (fun j => a (k + 1 + 1 + j)) atTop (nhds 0) := by
    have heq : (fun j => a (k + 1 + 1 + j)) = (a ∘ fun j => j + (k + 1 + 1)) :=
      funext fun j => congrArg a (Nat.add_comm _ _)
    rw [heq]
    exact ha.comp (tendsto_add_atTop_nat (k + 1 + 1))
  have hsum1 := summable_evalSeries ha_shift1 r
  rw [factorCoeff, ← (hsum1.hasSum.mul_left r).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [pow_succ']
  ring_nf

private lemma evalSeries_eq_zero_add {a : ℕ → ℤ_[p]} (ha : Tendsto a atTop (nhds 0))
    (r : ℤ_[p]) : evalSeries a r = a 0 + r * factorCoeff a r 0 := by
  have hsum := summable_evalSeries ha r
  rw [evalSeries, hsum.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  congr 1
  have ha_shift : Tendsto (fun j => a (0 + 1 + j)) atTop (nhds 0) := by
    have heq : (fun j => a (0 + 1 + j)) = (a ∘ fun j => j + 1) :=
      funext fun j => congrArg a (by dsimp only; rw [Nat.zero_add, Nat.add_comm])
    rw [heq]
    exact ha.comp (tendsto_add_atTop_nat 1)
  have hsum1 := summable_evalSeries ha_shift r
  rw [factorCoeff, ← (hsum1.hasSum.mul_left r).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [pow_succ', zero_add]
  ring_nf

private lemma evalSeries_sub_eq_mul {a : ℕ → ℤ_[p]} (ha : Tendsto a atTop (nhds 0))
    (r x : ℤ_[p]) :
    evalSeries a x - evalSeries a r = (x - r) * evalSeries (factorCoeff a r) x := by
  have hb := factorCoeff_tendsto_zero ha r
  have hsum_b := summable_evalSeries hb x
  have hsum_a := summable_evalSeries ha x
  have hx_mul : x * evalSeries (factorCoeff a r) x =
      ∑' k : ℕ, factorCoeff a r k * x ^ (k + 1) := by
    rw [evalSeries, ← (hsum_b.hasSum.mul_left x).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [pow_succ']
    ring
  have hr_mul : r * evalSeries (factorCoeff a r) x =
      r * factorCoeff a r 0 + ∑' k : ℕ, (r * factorCoeff a r (k + 1)) * x ^ (k + 1) := by
    rw [evalSeries, ← (hsum_b.hasSum.mul_left r).tsum_eq]
    have hsum_rb : Summable (fun k => r * (factorCoeff a r k * x ^ k)) := hsum_b.mul_left r
    rw [hsum_rb.tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    congr 1
    refine tsum_congr fun k => ?_
    ring
  have hsum_xk1 : Summable (fun k : ℕ => factorCoeff a r k * x ^ (k + 1)) := by
    have := hsum_b.mul_left x
    refine this.congr fun k => ?_
    rw [pow_succ']; ring
  have hsum_rxk1 : Summable (fun k : ℕ => (r * factorCoeff a r (k + 1)) * x ^ (k + 1)) := by
    have hsum_b1 : Summable (fun k => factorCoeff a r (k + 1) * x ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_b
    have := hsum_b1.mul_left r
    refine this.congr fun k => ?_
    ring
  have hsub_series : (∑' k : ℕ, factorCoeff a r k * x ^ (k + 1)) -
      (∑' k : ℕ, (r * factorCoeff a r (k + 1)) * x ^ (k + 1)) =
      ∑' k : ℕ, a (k + 1) * x ^ (k + 1) := by
    rw [← hsum_xk1.tsum_sub hsum_rxk1]
    refine tsum_congr fun k => ?_
    rw [factorCoeff_rec ha r k]
    ring
  calc evalSeries a x - evalSeries a r
      = (a 0 + ∑' k : ℕ, a (k + 1) * x ^ (k + 1)) - (a 0 + r * factorCoeff a r 0) := by
        rw [evalSeries_eq_zero_add ha r]
        congr 1
        rw [evalSeries, hsum_a.tsum_eq_zero_add]
        simp only [pow_zero, mul_one]
    _ = (∑' k : ℕ, a (k + 1) * x ^ (k + 1)) - r * factorCoeff a r 0 := by ring
    _ = ((∑' k : ℕ, factorCoeff a r k * x ^ (k + 1)) -
          (∑' k : ℕ, (r * factorCoeff a r (k + 1)) * x ^ (k + 1))) - r * factorCoeff a r 0 := by
        rw [hsub_series]
    _ = x * evalSeries (factorCoeff a r) x - r * evalSeries (factorCoeff a r) x := by
        rw [hx_mul, hr_mul]; ring
    _ = (x - r) * evalSeries (factorCoeff a r) x := by ring

/-- **Strassmann's theorem (quantitative form)**:
If `a : ℕ → ℤ_[p]` tends to `0`, `a N ≠ 0`, and `∀ n > N, ‖a n‖ < ‖a N‖`, then the zero set
`{x : ℤ_[p] | evalSeries a x = 0}` is finite of cardinality at most `N`. -/
theorem strassmann_card_zeros_le (N : ℕ) {a : ℕ → ℤ_[p]} (ha : Tendsto a atTop (nhds 0))
    (haN : a N ≠ 0) (hmax : ∀ n > N, ‖a n‖ < ‖a N‖) :
    {x : ℤ_[p] | evalSeries a x = 0}.Finite ∧
      Set.ncard {x : ℤ_[p] | evalSeries a x = 0} ≤ N := by
  induction N generalizing a with
  | zero =>
    have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.mpr haN
    have hno_root : ∀ x : ℤ_[p], evalSeries a x ≠ 0 := by
      intro x
      have hsum := summable_evalSeries ha x
      have htail_lt : ‖∑' k : ℕ, a (k + 1) * x ^ (k + 1)‖ < ‖a 0‖ := by
        refine norm_tsum_lt_of_tendsto_zero ?_ ha0_pos fun k => ?_
        · exact (tendsto_mul_pow_zero ha x).comp (tendsto_add_atTop_nat 1)
        · calc ‖a (k + 1) * x ^ (k + 1)‖ ≤ ‖a (k + 1)‖ * ‖x ^ (k + 1)‖ := norm_mul_le _ _
            _ ≤ ‖a (k + 1)‖ * 1 := by
                gcongr
                calc ‖x ^ (k + 1)‖ ≤ ‖x‖ ^ (k + 1) := norm_pow_le _ _
                  _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) (PadicInt.norm_le_one x) _
                  _ = 1 := one_pow _
            _ = ‖a (k + 1)‖ := mul_one _
            _ < ‖a 0‖ := hmax (k + 1) (by omega)
      have heval : evalSeries a x = a 0 + ∑' k : ℕ, a (k + 1) * x ^ (k + 1) := by
        rw [evalSeries, hsum.tsum_eq_zero_add]
        simp only [pow_zero, mul_one]
      intro hzero
      rw [heval, add_eq_zero_iff_eq_neg] at hzero
      have hnorm_eq : ‖a 0‖ = ‖∑' k : ℕ, a (k + 1) * x ^ (k + 1)‖ := by
        rw [hzero, norm_neg]
      linarith
    have hempty : {x : ℤ_[p] | evalSeries a x = 0} = ∅ := by
      ext x
      simp [hno_root x]
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  | succ N ih =>
    by_cases hroots : ∃ r : ℤ_[p], evalSeries a r = 0
    · obtain ⟨r, hr⟩ := hroots
      let b := factorCoeff a r
      have hb_tendsto : Tendsto b atTop (nhds 0) := factorCoeff_tendsto_zero ha r
      have haN1_pos : 0 < ‖a (N + 1)‖ := norm_pos_iff.mpr haN
      have hb_tail_lt : ∀ k ≥ N + 1, ‖b k‖ < ‖a (N + 1)‖ := by
        intro k hk
        refine norm_tsum_lt_of_tendsto_zero ?_ haN1_pos fun j => ?_
        · refine tendsto_mul_pow_zero ?_ r
          have heq : (fun j => a (k + 1 + j)) = (a ∘ fun j => j + (k + 1)) :=
            funext fun j => congrArg a (Nat.add_comm _ _)
          rw [heq]
          exact ha.comp (tendsto_add_atTop_nat (k + 1))
        · calc ‖a (k + 1 + j) * r ^ j‖ ≤ ‖a (k + 1 + j)‖ * ‖r ^ j‖ := norm_mul_le _ _
            _ ≤ ‖a (k + 1 + j)‖ * 1 := by
                gcongr
                calc ‖r ^ j‖ ≤ ‖r‖ ^ j := norm_pow_le _ _
                  _ ≤ 1 ^ j := pow_le_pow_left₀ (norm_nonneg _) (PadicInt.norm_le_one r) j
                  _ = 1 := one_pow j
            _ = ‖a (k + 1 + j)‖ := mul_one _
            _ < ‖a (N + 1)‖ := hmax (k + 1 + j) (by omega)
      have hbN_norm : ‖b N‖ = ‖a (N + 1)‖ := by
        have hrec := factorCoeff_rec ha r N
        have hr_lt : ‖r * b (N + 1)‖ < ‖a (N + 1)‖ := by
          calc ‖r * b (N + 1)‖ ≤ ‖r‖ * ‖b (N + 1)‖ := norm_mul_le _ _
            _ ≤ 1 * ‖b (N + 1)‖ := by gcongr; exact PadicInt.norm_le_one r
            _ = ‖b (N + 1)‖ := one_mul _
            _ < ‖a (N + 1)‖ := hb_tail_lt (N + 1) le_rfl
        change b N = a (N + 1) + r * b (N + 1) at hrec
        rw [hrec]
        have hne_norm : ‖a (N + 1)‖ ≠ ‖r * b (N + 1)‖ := ne_of_gt hr_lt
        rw [PadicInt.norm_add_eq_max_of_ne hne_norm, max_eq_left hr_lt.le]
      have hbN_ne : b N ≠ 0 := by
        rw [← norm_pos_iff, hbN_norm]
        exact haN1_pos
      have hb_max : ∀ k > N, ‖b k‖ < ‖b N‖ := by
        intro k hk
        rw [hbN_norm]
        exact hb_tail_lt k hk
      obtain ⟨hfin_b, hcard_b⟩ := ih hb_tendsto hbN_ne hb_max
      have hsub : {x : ℤ_[p] | evalSeries a x = 0} ⊆
          insert r {x : ℤ_[p] | evalSeries b x = 0} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        have hfac := evalSeries_sub_eq_mul ha r x
        rw [hx, hr, sub_zero] at hfac
        rcases mul_eq_zero.mp hfac.symm with hxr | hbx
        · exact Or.inl (sub_eq_zero.mp hxr)
        · exact Set.mem_insert_of_mem r hbx
      refine ⟨(hfin_b.insert r).subset hsub, ?_⟩
      calc Set.ncard {x : ℤ_[p] | evalSeries a x = 0}
          ≤ Set.ncard (insert r {x : ℤ_[p] | evalSeries b x = 0}) :=
            Set.ncard_le_ncard hsub (hfin_b.insert r)
        _ ≤ Set.ncard {x : ℤ_[p] | evalSeries b x = 0} + 1 := Set.ncard_insert_le _ _
        _ ≤ N + 1 := Nat.add_le_add_right hcard_b 1
    · push Not at hroots
      have hempty : {x : ℤ_[p] | evalSeries a x = 0} = ∅ := by
        ext x; simp [hroots x]
      rw [hempty]
      exact ⟨Set.finite_empty, by simp⟩

/-- **Strassmann's theorem**: Every nonzero restricted power series over `ℤ_[p]` has only
finitely many zeros in `ℤ_[p]`. -/
theorem strassmann_finite_zeros {a : ℕ → ℤ_[p]} (ha : Tendsto a atTop (nhds 0))
    (hne : ∃ n, a n ≠ 0) :
    {x : ℤ_[p] | evalSeries a x = 0}.Finite := by
  obtain ⟨n₀, hn₀⟩ := hne
  have hn₀_pos : 0 < ‖a n₀‖ := norm_pos_iff.mpr hn₀
  have ha_norm := ha
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at ha_norm
  obtain ⟨K, hK⟩ := ha_norm ‖a n₀‖ hn₀_pos
  let s : Finset ℕ := Finset.range (max K (n₀ + 1))
  have hs_ne : s.Nonempty := ⟨n₀, Finset.mem_range.mpr (by omega)⟩
  let M : ℝ := s.sup' hs_ne (fun n => ‖a n‖)
  let maxSet : Finset ℕ := s.filter (fun n => ‖a n‖ = M)
  have hmaxSet_ne : maxSet.Nonempty := by
    obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup' hs_ne (fun n => ‖a n‖)
    exact ⟨m, Finset.mem_filter.mpr ⟨hm_mem, hm_eq.symm⟩⟩
  let N : ℕ := maxSet.max' hmaxSet_ne
  have hN_mem : N ∈ maxSet := Finset.max'_mem maxSet hmaxSet_ne
  have hN_norm : ‖a N‖ = M := (Finset.mem_filter.mp hN_mem).2
  have hn₀_le_M : ‖a n₀‖ ≤ M := Finset.le_sup' (fun n => ‖a n‖) (Finset.mem_range.mpr (by omega))
  have haN_ne : a N ≠ 0 := by
    rw [← norm_pos_iff, hN_norm]
    exact lt_of_lt_of_le hn₀_pos hn₀_le_M
  have hmax : ∀ n > N, ‖a n‖ < ‖a N‖ := by
    intro n hn
    rw [hN_norm]
    by_cases hn_s : n ∈ s
    · have hle : ‖a n‖ ≤ M := Finset.le_sup' (fun m => ‖a m‖) hn_s
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hn_max : n ∈ maxSet := Finset.mem_filter.mpr ⟨hn_s, heq⟩
      have := Finset.le_max' maxSet n hn_max
      omega
    · have hn_K : K ≤ n := by
        rw [Finset.mem_range] at hn_s
        omega
      have hdist := hK n hn_K
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
      exact lt_of_lt_of_le hdist hn₀_le_M
  exact (strassmann_card_zeros_le N ha haN_ne hmax).1

/-- A restricted power series over `ℤ_[p]` with infinitely many zeros vanishes identically. -/
theorem strassmann_eq_zero_of_infinite_zeros {a : ℕ → ℤ_[p]} (ha : Tendsto a atTop (nhds 0))
    (hinf : {x : ℤ_[p] | evalSeries a x = 0}.Infinite) :
    ∀ n, a n = 0 := by
  by_contra hne
  push Not at hne
  exact hinf (strassmann_finite_zeros ha hne)

end Strassmann

section SkolemMahlerLech

variable {p : ℕ} [Fact p.Prime]

/-- The modulus `q(p) = 4` if `p = 2` and `q(p) = p` if `p` is odd, ensuring convergence of
`(1 + q(p) * α)^x` on `ℤ_[p]`. -/
def qMod (p : ℕ) : ℕ :=
  if p = 2 then 4 else p

private lemma norm_qMod_pow (k : ℕ) :
    ‖((qMod p : ℚ_[p]) ^ k)‖ =
      (p : ℝ) ^ (- ((k * (if p = 2 then 2 else 1) : ℕ) : ℤ)) := by
  by_cases hp2 : p = 2
  · subst hp2
    have h4 : (qMod 2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 2 := by
      simp [qMod]; norm_num
    rw [h4, ← pow_mul, Padic.norm_p_pow]
    simp [mul_comm]
  · have hq : (qMod p : ℚ_[p]) = (p : ℚ_[p]) := by simp [qMod, hp2]
    rw [hq, Padic.norm_p_pow]
    simp [hp2]

private lemma norm_q_pow_div_factorial_le (α : ℤ_[p]) (k : ℕ) :
    ‖((qMod p : ℚ_[p]) * (α : ℚ_[p])) ^ k / ((Nat.factorial k : ℕ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (- ((k / 2 : ℕ) : ℤ)) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h_num : ‖((qMod p : ℚ_[p]) * (α : ℚ_[p])) ^ k‖ ≤
      (p : ℝ) ^ (- ((k * (if p = 2 then 2 else 1) : ℕ) : ℤ)) := by
    rw [mul_pow, norm_mul, norm_qMod_pow]
    refine mul_le_of_le_one_right (zpow_nonneg hp_pos.le _) ?_
    calc ‖(α : ℚ_[p]) ^ k‖ ≤ ‖(α : ℚ_[p])‖ ^ k := norm_pow_le _ _
      _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg _) (PadicInt.norm_le_one α) k
      _ = 1 := one_pow k
  have hk_ne : ((Nat.factorial k : ℕ) : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h_inv : ‖((Nat.factorial k : ℕ) : ℚ_[p])‖⁻¹ =
      (p : ℝ) ^ ((multiplicity p (Nat.factorial k) : ℕ) : ℤ) := by
    rw [Padic.norm_eq_zpow_neg_valuation hk_ne, ← zpow_neg, neg_neg, Padic.valuation_natCast]
  rw [div_eq_mul_inv, norm_mul, norm_inv, h_inv]
  calc ‖((qMod p : ℚ_[p]) * (α : ℚ_[p])) ^ k‖ *
          (p : ℝ) ^ ((multiplicity p (Nat.factorial k) : ℕ) : ℤ)
      ≤ (p : ℝ) ^ (- ((k * (if p = 2 then 2 else 1) : ℕ) : ℤ)) *
          (p : ℝ) ^ ((multiplicity p (Nat.factorial k) : ℕ) : ℤ) := by
        exact mul_le_mul_of_nonneg_right h_num (zpow_nonneg hp_pos.le _)
    _ = (p : ℝ) ^ (- ((k * (if p = 2 then 2 else 1) : ℕ) : ℤ) +
          ((multiplicity p (Nat.factorial k) : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hp_pos.ne']
    _ ≤ (p : ℝ) ^ (- ((k / 2 : ℕ) : ℤ)) := by
        refine zpow_le_zpow_right₀ hp_gt1.le ?_
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hmult := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hk0
          by_cases hp2 : p = 2
          · subst hp2
            simp only [↓reduceIte] at *
            have hlt : multiplicity 2 (Nat.factorial k) < k := by simpa using hmult
            omega
          · simp only [hp2, ↓reduceIte]
            have hp3 : 3 ≤ p := by
              have := (Fact.out : p.Prime).two_le
              omega
            have h2mult : 2 * multiplicity p (Nat.factorial k) < k := by
              calc 2 * multiplicity p (Nat.factorial k)
                  ≤ (p - 1) * multiplicity p (Nat.factorial k) := by gcongr; omega
                _ < k := hmult
            omega

private noncomputable def qPowDivFact (α : ℤ_[p]) (k : ℕ) : ℤ_[p] :=
  ⟨((qMod p : ℚ_[p]) * (α : ℚ_[p])) ^ k / ((Nat.factorial k : ℕ) : ℚ_[p]), by
    refine le_trans (norm_q_pow_div_factorial_le α k) ?_
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)⟩

private lemma norm_qPowDivFact_le (α : ℤ_[p]) (k : ℕ) :
    ‖qPowDivFact α k‖ ≤ (p : ℝ) ^ (- ((k / 2 : ℕ) : ℤ)) :=
  norm_q_pow_div_factorial_le α k

private lemma factorial_mul_qPowDivFact (α : ℤ_[p]) (k : ℕ) :
    ((Nat.factorial k : ℕ) : ℤ_[p]) * qPowDivFact α k = ((qMod p : ℤ_[p]) * α) ^ k := by
  apply PadicInt.ext
  rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_pow]
  have hk_ne : ((Nat.factorial k : ℕ) : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  change ((Nat.factorial k : ℕ) : ℚ_[p]) *
      (((qMod p : ℚ_[p]) * (α : ℚ_[p])) ^ k / ((Nat.factorial k : ℕ) : ℚ_[p])) =
      ((qMod p : ℚ_[p]) * (α : ℚ_[p])) ^ k
  exact mul_div_cancel₀ _ hk_ne

private lemma tendsto_qPowDivFact_zero (α : ℤ_[p]) :
    Tendsto (qPowDivFact α) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (norm_qPowDivFact_le α) ?_
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hpow : Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_inv_lt1
  have hdiv2 : Tendsto (fun k : ℕ => k / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b => ⟨2 * b, fun k hk => by omega⟩
  refine (hpow.comp hdiv2).congr fun k => ?_
  simp only [Function.comp_apply, zpow_neg, zpow_natCast, inv_pow]

private noncomputable def fallingPoly (p : ℕ) [Fact p.Prime] (k : ℕ) : Polynomial ℤ_[p] :=
  ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℤ_[p]))

private lemma natDegree_fallingPoly_le (k : ℕ) :
    (fallingPoly p k).natDegree ≤ k := by
  rw [fallingPoly]
  calc (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℤ_[p]))).natDegree
      ≤ ∑ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℤ_[p])).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact Polynomial.natDegree_X_sub_C_le _
    _ = k := by simp

private lemma coeff_fallingPoly_eq_zero_of_lt {k m : ℕ} (hkm : k < m) :
    (fallingPoly p k).coeff m = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_fallingPoly_le k) hkm)

private lemma eval_fallingPoly_nat (k n : ℕ) :
    (fallingPoly p k).eval (n : ℤ_[p]) = ∏ j ∈ Finset.range k, ((n : ℤ_[p]) - (j : ℤ_[p])) := by
  simp [fallingPoly, Polynomial.eval_prod]

private lemma eval_fallingPoly_eq_zero_of_lt {k n : ℕ} (hnk : n < k) :
    (fallingPoly p k).eval (n : ℤ_[p]) = 0 := by
  rw [eval_fallingPoly_nat]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp)

private lemma eval_fallingPoly_eq_choose_mul_factorial {k n : ℕ} (hkn : k ≤ n) :
    (fallingPoly p k).eval (n : ℤ_[p]) =
      (n.choose k : ℤ_[p]) * ((Nat.factorial k : ℕ) : ℤ_[p]) := by
  rw [eval_fallingPoly_nat]
  have hprod : ∏ j ∈ Finset.range k, ((n : ℤ_[p]) - (j : ℤ_[p])) =
      ((∏ j ∈ Finset.range k, (n - j) : ℕ) : ℤ_[p]) := by
    push_cast
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := le_trans (Finset.mem_range.mp hj).le hkn
    rw [Nat.cast_sub hj_le]
  rw [hprod]
  norm_cast
  rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

private noncomputable def expOneAddCoeff (α : ℤ_[p]) (m : ℕ) : ℤ_[p] :=
  ∑' k : ℕ, qPowDivFact α k * (fallingPoly p k).coeff m

private lemma expOneAddCoeff_tendsto_zero (α : ℤ_[p]) :
    Tendsto (expOneAddCoeff α) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hq := tendsto_qPowDivFact_zero α
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at hq
  obtain ⟨K, hK⟩ := hq (ε / 2) (half_pos hε)
  refine ⟨K, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hsum : Summable (fun k => qPowDivFact α k * (fallingPoly p k).coeff m) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_qPowDivFact_zero α))
    calc ‖qPowDivFact α k * (fallingPoly p k).coeff m‖
        ≤ ‖qPowDivFact α k‖ * ‖(fallingPoly p k).coeff m‖ := norm_mul_le _ _
      _ ≤ ‖qPowDivFact α k‖ * 1 := by gcongr; exact PadicInt.norm_le_one _
      _ = ‖qPowDivFact α k‖ := mul_one _
  have hbound : ∀ k, ‖qPowDivFact α k * (fallingPoly p k).coeff m‖ ≤ ε / 2 := by
    intro k
    by_cases hk : k < m
    · rw [coeff_fallingPoly_eq_zero_of_lt hk, mul_zero, norm_zero]
      positivity
    · have hk_ge : K ≤ k := by omega
      have hdist := hK k hk_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
      calc ‖qPowDivFact α k * (fallingPoly p k).coeff m‖
          ≤ ‖qPowDivFact α k‖ * ‖(fallingPoly p k).coeff m‖ := norm_mul_le _ _
        _ ≤ ‖qPowDivFact α k‖ * 1 := by gcongr; exact PadicInt.norm_le_one _
        _ = ‖qPowDivFact α k‖ := mul_one _
        _ ≤ ε / 2 := hdist.le
  exact lt_of_le_of_lt (norm_tsum_le_of_forall_le hsum (by positivity) hbound) (half_lt_self hε)

private lemma summable_expOneAdd_prod (α : ℤ_[p]) (n : ℕ) :
    Summable (fun km : ℕ × ℕ =>
      qPowDivFact α km.2 * (fallingPoly p km.2).coeff km.1 * (n : ℤ_[p]) ^ km.1) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hq := tendsto_qPowDivFact_zero α
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at hq
  obtain ⟨K, hK⟩ := hq ε hε
  let B : Finset (ℕ × ℕ) := (Finset.range K).sigma (fun k => Finset.range (k + 1)) |>.map
    ⟨fun ⟨k, m⟩ => (m, k), fun ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h => by simp_all⟩
  rw [Filter.eventually_cofinite]
  refine (B.finite_toSet).subset fun km hkm => ?_
  simp only [Set.mem_ofPred_eq, not_lt] at hkm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hkm
  by_contra hnotB
  by_cases hk : km.2 < K
  · have hm : km.2 < km.1 := by
      by_contra hle
      apply hnotB
      rw [Finset.mem_coe, Finset.mem_map]
      refine ⟨⟨km.2, km.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk,
        Finset.mem_range.mpr (by dsimp only; omega)⟩, rfl⟩
    simp only [coeff_fallingPoly_eq_zero_of_lt hm, mul_zero, zero_mul, norm_zero] at hkm
    linarith
  · have hdist := hK km.2 (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    have hnorm : ‖qPowDivFact α km.2 * (fallingPoly p km.2).coeff km.1 * (n : ℤ_[p]) ^ km.1‖ ≤
        ‖qPowDivFact α km.2‖ := by
      calc ‖(qPowDivFact α km.2 * (fallingPoly p km.2).coeff km.1) * (n : ℤ_[p]) ^ km.1‖
          ≤ ‖qPowDivFact α km.2 * (fallingPoly p km.2).coeff km.1‖ * ‖(n : ℤ_[p]) ^ km.1‖ :=
            norm_mul_le _ _
        _ ≤ (‖qPowDivFact α km.2‖ * ‖(fallingPoly p km.2).coeff km.1‖) *
              ‖(n : ℤ_[p]) ^ km.1‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖qPowDivFact α km.2‖ * 1 * 1 := by
            gcongr
            · exact PadicInt.norm_le_one _
            · calc ‖(n : ℤ_[p]) ^ km.1‖ ≤ ‖(n : ℤ_[p])‖ ^ km.1 := norm_pow_le _ _
                _ ≤ 1 ^ km.1 := pow_le_pow_left₀ (norm_nonneg _) (PadicInt.norm_le_one _) _
                _ = 1 := one_pow _
        _ = ‖qPowDivFact α km.2‖ := by ring
    linarith

private lemma evalSeries_expOneAddCoeff_nat (α : ℤ_[p]) (n : ℕ) :
    evalSeries (expOneAddCoeff α) (n : ℤ_[p]) = (1 + (qMod p : ℤ_[p]) * α) ^ n := by
  let F : ℕ × ℕ → ℤ_[p] := fun km =>
    qPowDivFact α km.2 * (fallingPoly p km.2).coeff km.1 * (n : ℤ_[p]) ^ km.1
  have hF_sum : Summable F := summable_expOneAdd_prod α n
  have hsum_inner : ∀ m : ℕ, Summable (fun k => qPowDivFact α k * (fallingPoly p k).coeff m) := by
    intro m
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_qPowDivFact_zero α))
    calc ‖qPowDivFact α k * (fallingPoly p k).coeff m‖
        ≤ ‖qPowDivFact α k‖ * ‖(fallingPoly p k).coeff m‖ := norm_mul_le _ _
      _ ≤ ‖qPowDivFact α k‖ * 1 := by gcongr; exact PadicInt.norm_le_one _
      _ = ‖qPowDivFact α k‖ := mul_one _
  have h_swap : (∑' m : ℕ, ∑' k : ℕ, F (m, k)) = ∑' k : ℕ, ∑' m : ℕ, F (m, k) :=
    (Summable.tsum_comm (f := fun m k => F (m, k)) hF_sum).symm
  have h_step1 : evalSeries (expOneAddCoeff α) (n : ℤ_[p]) = ∑' m : ℕ, ∑' k : ℕ, F (m, k) := by
    refine tsum_congr fun m => ?_
    exact ((hsum_inner m).hasSum.mul_right ((n : ℤ_[p]) ^ m)).tsum_eq.symm
  have h_step2 : (∑' k : ℕ, ∑' m : ℕ, F (m, k)) =
      ∑' k : ℕ, qPowDivFact α k * (fallingPoly p k).eval (n : ℤ_[p]) := by
    refine tsum_congr fun k => ?_
    have htsum_eq : ∑' m : ℕ, F (m, k) = ∑ m ∈ Finset.range (k + 1), F (m, k) := by
      refine tsum_eq_sum fun m hm => ?_
      have hkm : k < m := by rw [Finset.mem_range] at hm; omega
      simp only [F, coeff_fallingPoly_eq_zero_of_lt hkm, mul_zero, zero_mul]
    rw [htsum_eq]
    have hsum_eval : ∑ m ∈ Finset.range (k + 1), F (m, k) =
        qPowDivFact α k * ∑ m ∈ Finset.range (k + 1),
          (fallingPoly p k).coeff m * (n : ℤ_[p]) ^ m := by
      simp only [F, mul_assoc, Finset.mul_sum]
    rw [hsum_eval]
    congr 1
    exact (Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (natDegree_fallingPoly_le k)
      (Nat.lt_succ_self k)) (n : ℤ_[p])).symm
  have h_step3 : (∑' k : ℕ, qPowDivFact α k * (fallingPoly p k).eval (n : ℤ_[p])) =
      ∑ k ∈ Finset.range (n + 1), qPowDivFact α k * (fallingPoly p k).eval (n : ℤ_[p]) := by
    refine tsum_eq_sum fun k hk => ?_
    rw [eval_fallingPoly_eq_zero_of_lt (by rw [Finset.mem_range] at hk; omega), mul_zero]
  have h_step4 : (∑ k ∈ Finset.range (n + 1),
        qPowDivFact α k * (fallingPoly p k).eval (n : ℤ_[p])) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ_[p]) * ((qMod p : ℤ_[p]) * α) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [eval_fallingPoly_eq_choose_mul_factorial hkn]
    calc qPowDivFact α k * ((n.choose k : ℤ_[p]) * ((Nat.factorial k : ℕ) : ℤ_[p]))
        = (n.choose k : ℤ_[p]) * (((Nat.factorial k : ℕ) : ℤ_[p]) * qPowDivFact α k) := by ring
      _ = (n.choose k : ℤ_[p]) * ((qMod p : ℤ_[p]) * α) ^ k := by
          rw [factorial_mul_qPowDivFact]
  have h_step5 : (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ_[p]) * ((qMod p : ℤ_[p]) * α) ^ k) =
      (1 + (qMod p : ℤ_[p]) * α) ^ n := by
    rw [add_comm 1, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm]
  rw [h_step1, h_swap, h_step2, h_step3, h_step4, h_step5]

/-- **Skolem-Mahler-Lech theorem (`1 + q α` case)**:
For any finite `p`-adic exponential sum `f(n) = ∑ i ∈ s, c i * (1 + qMod p * α i) ^ n`,
either `f(n) = 0` for all `n : ℕ` or `{n : ℕ | f n = 0}` is finite. -/
theorem skolem_mahler_lech_one_add {ι : Type*} (s : Finset ι)
    (c α : ι → ℤ_[p]) :
    (∀ n : ℕ, ∑ i ∈ s, c i * (1 + (qMod p : ℤ_[p]) * α i) ^ n = 0) ∨
      {n : ℕ | ∑ i ∈ s, c i * (1 + (qMod p : ℤ_[p]) * α i) ^ n = 0}.Finite := by
  let a : ℕ → ℤ_[p] := fun m => ∑ i ∈ s, c i * expOneAddCoeff (α i) m
  have ha_tendsto : Tendsto a atTop (nhds 0) := by
    classical
    change Tendsto (fun m => ∑ i ∈ s, c i * expOneAddCoeff (α i) m) atTop (nhds 0)
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      have hi : Tendsto (fun m => c i * expOneAddCoeff (α i) m) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := c i)).mul (expOneAddCoeff_tendsto_zero (α i))
      simpa using hi.add ih
  have ha_eval : ∀ n : ℕ,
      evalSeries a (n : ℤ_[p]) = ∑ i ∈ s, c i * (1 + (qMod p : ℤ_[p]) * α i) ^ n := by
    intro n
    have hsum_i : ∀ i, Summable (fun m => c i * expOneAddCoeff (α i) m * (n : ℤ_[p]) ^ m) := by
      intro i
      refine summable_evalSeries ?_ (n : ℤ_[p])
      simpa using (tendsto_const_nhds (x := c i)).mul (expOneAddCoeff_tendsto_zero (α i))
    calc evalSeries a (n : ℤ_[p])
        = ∑' m : ℕ, ∑ i ∈ s, (c i * expOneAddCoeff (α i) m * (n : ℤ_[p]) ^ m) := by
          refine tsum_congr fun m => ?_
          simp [a, Finset.sum_mul]
      _ = ∑ i ∈ s, ∑' m : ℕ, (c i * expOneAddCoeff (α i) m * (n : ℤ_[p]) ^ m) :=
          Summable.tsum_finsetSum fun i _ => hsum_i i
      _ = ∑ i ∈ s, c i * evalSeries (expOneAddCoeff (α i)) (n : ℤ_[p]) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsum_e : Summable (fun m => expOneAddCoeff (α i) m * (n : ℤ_[p]) ^ m) :=
            summable_evalSeries (expOneAddCoeff_tendsto_zero (α i)) (n : ℤ_[p])
          rw [evalSeries, ← (hsum_e.hasSum.mul_left (c i)).tsum_eq]
          exact tsum_congr fun m => mul_assoc _ _ _
      _ = ∑ i ∈ s, c i * (1 + (qMod p : ℤ_[p]) * α i) ^ n := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [evalSeries_expOneAddCoeff_nat]
  by_cases hne : ∃ m, a m ≠ 0
  · right
    have hfin := strassmann_finite_zeros ha_tendsto hne
    have hinj : Function.Injective (Nat.cast : ℕ → ℤ_[p]) := Nat.cast_injective
    refine (hfin.preimage hinj.injOn).subset ?_
    intro n hn
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hn ⊢
    rw [ha_eval n]
    exact hn
  · left
    push Not at hne
    intro n
    rw [← ha_eval n, evalSeries]
    simp [hne]

/-- The residue period `M(p) = 2` if `p = 2` and `M(p) = p - 1` if `p` is odd. -/
def unitPeriod (p : ℕ) : ℕ :=
  if p = 2 then 2 else p - 1

private lemma exists_one_add_qMod_of_norm_eq_one {u : ℤ_[p]} (hu : ‖u‖ = 1) :
    ∃ α : ℤ_[p], u ^ unitPeriod p = 1 + (qMod p : ℤ_[p]) * α := by
  have hu_not_mem : u ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
    linarith
  have htoZMod_ne : PadicInt.toZMod u ≠ 0 := by
    intro h0
    apply hu_not_mem
    rw [← PadicInt.ker_toZMod]
    exact h0
  have hpow1 : (PadicInt.toZMod u) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one htoZMod_ne
  have hker : u ^ (p - 1) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_one, hpow1, sub_self]
  rw [PadicInt.ker_toZMod] at hker
  have hspan : u ^ (p - 1) - 1 ∈ Ideal.span {(p : ℤ_[p])} := by
    rwa [← PadicInt.maximalIdeal_eq_span_p]
  rw [Ideal.mem_span_singleton] at hspan
  obtain ⟨β, hβ⟩ := hspan
  by_cases hp2 : p = 2
  · subst hp2
    have hu_eq : u = 1 + 2 * β := by
      have : u ^ (2 - 1) - 1 = 2 * β := by simpa using hβ
      linear_combination this
    refine ⟨β + β ^ 2, ?_⟩
    simp only [unitPeriod, qMod, ↓reduceIte]
    rw [hu_eq]
    push_cast
    ring
  · refine ⟨β, ?_⟩
    simp only [unitPeriod, qMod, hp2, ↓reduceIte]
    linear_combination hβ

/-- **Skolem-Mahler-Lech theorem for `p`-adic units**:
For any `p`-adic units `β i` (`‖β i‖ = 1`), on each residue class `r` modulo `unitPeriod p`,
the zero set `{m : ℕ | ∑ i ∈ s, c i * (β i) ^ (m * unitPeriod p + r) = 0}` is either all of `ℕ`
or finite. -/
theorem skolem_mahler_lech_units {ι : Type*} (s : Finset ι)
    (c β : ι → ℤ_[p]) (hβ : ∀ i ∈ s, ‖β i‖ = 1) (r : ℕ) :
    (∀ m : ℕ, ∑ i ∈ s, c i * (β i) ^ (m * unitPeriod p + r) = 0) ∨
      {m : ℕ | ∑ i ∈ s, c i * (β i) ^ (m * unitPeriod p + r) = 0}.Finite := by
  have hex : ∀ i : ι, ∃ α : ℤ_[p],
      i ∈ s → (β i) ^ unitPeriod p = 1 + (qMod p : ℤ_[p]) * α := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨α, hα⟩ := exists_one_add_qMod_of_norm_eq_one (hβ i hi)
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose α hα using hex
  have heq : ∀ m : ℕ,
      ∑ i ∈ s, c i * (β i) ^ (m * unitPeriod p + r) =
        ∑ i ∈ s, (c i * (β i) ^ r) * (1 + (qMod p : ℤ_[p]) * α i) ^ m := by
    intro m
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pow_add, pow_mul', hα i hi]
    ring
  simpa only [heq] using skolem_mahler_lech_one_add s (fun i => c i * (β i) ^ r) α

end SkolemMahlerLech

end StrassmannSkolemMahlerLech
