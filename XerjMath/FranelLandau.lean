module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Franel-Landau theorem

This file formalizes the Franel-Landau theorem (`Q1396592`) on the Farey sequence and the Mertens
function `M(n) = ∑ m ∈ Icc 1 n, μ(m)`:

* `FranelLandau.franel_identity`: Franel's exact L² identity relating the Farey discrepancies
  `δ_k = r_k - (k + 1) / N` to `∑ j, k ≤ n, M(n / j) M(n / k) gcd(j, k)^2 / (j * k)`.
* `FranelLandau.landau_l1_ineq`: Landau's L¹ bound `|M(n)| ≤ 2 π ∑ |δ_k|` for `n ≥ 2`.
* `FranelLandau.landau_l2_ineq`: Landau's L² bound `M(n)^2 ≤ 2 π^2 (N ∑ δ_k^2 + 1 / 12)` for
  `n ≥ 1`.
* `FranelLandau.franel_landau_iff`: For every `ε > 0`, the Mertens bound `|M(n)| = O(n^{1/2 + ε})`,
  the L² Farey discrepancy bound `∑ δ_k^2 = O(n^{-1 + 2ε})`, and the L¹ Farey discrepancy bound
  `∑ |δ_k| = O(n^{1/2 + ε})` are mutually equivalent.
-/

namespace FranelLandau

open scoped ArithmeticFunction.Moebius
open MeasureTheory intervalIntegral

public section

/-- The set of Farey fractions of order `n` in `(0, 1]`, i.e., reduced fractions `a / q` with
`1 ≤ a ≤ q ≤ n` and `Nat.Coprime a q`. -/
def fareySet (n : ℕ) : Finset ℚ :=
  (Finset.Icc 1 n).biUnion fun q =>
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).image (fun a : ℕ => (a : ℚ) / q)

/-- The Farey sequence of order `n` in `(0, 1]`, sorted in strictly increasing order. -/
def fareySeq (n : ℕ) : List ℚ :=
  (fareySet n).sort (· ≤ ·)

/-- The `k`-th Farey discrepancy `r_k - (k + 1) / N` (0-indexed, for `0 ≤ k < N`). -/
noncomputable def fareyDiscrepancy (n : ℕ) (k : ℕ) : ℝ :=
  ((fareySeq n).getD k 0 : ℝ) - ((k : ℝ) + 1) / ((fareySet n).card : ℝ)

/-- The Mertens function `M(n) = ∑ m ∈ Finset.Icc 1 n, μ(m)`. -/
def mertens (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.moebius m

end

/-! ### Basic properties of `fareySet`, `fareySeq`, and `mertens` -/

private lemma rat_nat_div_den {a b : ℕ} (hb : 0 < b) (h : Nat.Coprime a b) :
    ((a : ℚ) / b).den = b := by
  have hb' : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have h' : Nat.Coprime (a : ℤ).natAbs (b : ℤ).natAbs := by simpa using h
  have hd := Rat.den_div_eq_of_coprime hb' h'
  simpa using hd

private lemma rat_nat_div_num {a b : ℕ} (hb : 0 < b) (h : Nat.Coprime a b) :
    ((a : ℚ) / b).num = a := by
  have hden := rat_nat_div_den hb h
  have hq : (((a : ℚ) / b).num : ℚ) / (((a : ℚ) / b).den : ℚ) = (a : ℚ) / b :=
    Rat.num_div_den _
  rw [hden] at hq
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have h_mul : (((a : ℚ) / b).num : ℚ) = (a : ℚ) := by
    field_simp [hb0] at hq
    exact hq
  exact_mod_cast h_mul

private lemma mem_fareySet_iff {n : ℕ} {r : ℚ} :
    r ∈ fareySet n ↔ 0 < r ∧ r ≤ 1 ∧ r.den ≤ n := by
  constructor
  · intro hr
    simp only [fareySet, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_filter] at hr
    rcases hr with ⟨q, ⟨hq1, hqn⟩, a, ⟨⟨ha1, haq⟩, hac⟩, rfl⟩
    refine ⟨div_pos (by exact_mod_cast ha1) (by exact_mod_cast hq1), ?_, ?_⟩
    · rw [div_le_one (by exact_mod_cast hq1)]
      exact_mod_cast haq
    · rw [rat_nat_div_den (by omega) hac]
      exact hqn
  · rintro ⟨hr_pos, hr_le1, hr_den⟩
    simp only [fareySet, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_filter]
    refine ⟨r.den, ⟨r.pos, hr_den⟩, r.num.natAbs, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      exact Int.natAbs_pos.mpr hnum_pos.ne'
    · have h1 : (r.num : ℚ) / (r.den : ℚ) ≤ 1 := by
        rwa [Rat.num_div_den]
      have hden_pos : (0 : ℚ) < r.den := by exact_mod_cast r.pos
      rw [div_le_one hden_pos] at h1
      have h2 : r.num ≤ (r.den : ℤ) := by exact_mod_cast h1
      have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      omega
    · exact r.reduced
    · have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      have h_eq : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
      rw [← Int.cast_natCast (R := ℚ) r.num.natAbs, h_eq, Rat.num_div_den]

private lemma one_mem_fareySet {n : ℕ} (hn : 1 ≤ n) : (1 : ℚ) ∈ fareySet n := by
  rw [mem_fareySet_iff]
  exact ⟨zero_lt_one, le_rfl, by simpa using hn⟩

private lemma fareySet_card_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (fareySet n).card :=
  Finset.card_pos.mpr ⟨1, one_mem_fareySet hn⟩

private lemma fareySeq_length {n : ℕ} : (fareySeq n).length = (fareySet n).card :=
  Finset.length_sort _

private lemma fareySeq_strictMono {n : ℕ} :
    ∀ ⦃i j : ℕ⦄, i < j → j < (fareySeq n).length →
      (fareySeq n).getD i 0 < (fareySeq n).getD j 0 := by
  intro i j hij hj
  have hi : i < (fareySeq n).length := hij.trans hj
  have hsorted : (fareySeq n).Pairwise (· ≤ ·) := (fareySet n).pairwise_sort (· ≤ ·)
  have hnodup : (fareySeq n).Nodup := (fareySet n).sort_nodup _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some]
  exact lt_of_le_of_ne (hsorted.rel_get_of_lt hij) (hnodup.getElem_inj_iff.not.mpr hij.ne)

private lemma fareySeq_mem_iff {n : ℕ} {r : ℚ} : r ∈ fareySeq n ↔ r ∈ fareySet n :=
  Finset.mem_sort _

private lemma fareySet_card_eq_sum_totient (n : ℕ) :
    (fareySet n).card = ∑ q ∈ Finset.Icc 1 n, Nat.totient q := by
  have h_disj : ∀ q₁ ∈ Finset.Icc 1 n, ∀ q₂ ∈ Finset.Icc 1 n, q₁ ≠ q₂ →
      Disjoint
        (((Finset.Icc 1 q₁).filter (fun a => Nat.Coprime a q₁)).image (fun a : ℕ => (a : ℚ) / q₁))
        (((Finset.Icc 1 q₂).filter (fun a => Nat.Coprime a q₂)).image (fun a : ℕ => (a : ℚ) / q₂)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
    rcases hr₁ with ⟨a₁, ⟨_, hac₁⟩, rfl⟩
    rcases hr₂ with ⟨a₂, ⟨_, hac₂⟩, heq⟩
    have hq1_pos : 0 < q₁ := (Finset.mem_Icc.mp hq₁).1
    have hq2_pos : 0 < q₂ := (Finset.mem_Icc.mp hq₂).1
    have h_den1 : ((a₁ : ℚ) / q₁).den = q₁ := rat_nat_div_den hq1_pos hac₁
    have h_den2 : ((a₂ : ℚ) / q₂).den = q₂ := rat_nat_div_den hq2_pos hac₂
    rw [heq, h_den1] at h_den2
    exact hne h_den2
  rw [fareySet, Finset.card_biUnion h_disj]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq_pos : 0 < q := (Finset.mem_Icc.mp hq).1
  rw [Finset.card_image_of_injOn]
  · rw [Nat.totient_eq_card_coprime]
    by_cases hq1 : q = 1
    · subst hq1; decide
    · have h_eq : (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q) =
          (Finset.range q).filter (fun a => Nat.Coprime q a) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm]
        constructor
        · rintro ⟨⟨ha1, haq⟩, hac⟩
          refine ⟨?_, hac⟩
          by_contra h_ge
          have : a = q := by omega
          subst this
          rw [Nat.coprime_self] at hac
          exact hq1 hac
        · rintro ⟨haq, hac⟩
          refine ⟨⟨?_, haq.le⟩, hac⟩
          by_contra h_le
          have : a = 0 := by omega
          subst this
          rw [Nat.coprime_zero_right] at hac
          exact hq1 hac
      rw [h_eq]
  · intro a₁ ha₁ a₂ ha₂ heq
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have h_mul : (a₁ : ℚ) = (a₂ : ℚ) := by
      field_simp [hq0] at heq
      exact heq
    exact_mod_cast h_mul

private lemma fareySet_card_le_sq (n : ℕ) : (fareySet n).card ≤ n ^ 2 := by
  rw [fareySet_card_eq_sum_totient]
  calc ∑ q ∈ Finset.Icc 1 n, Nat.totient q
    _ ≤ ∑ _q ∈ Finset.Icc 1 n, n := by
        refine Finset.sum_le_sum fun q hq => ?_
        exact (Nat.totient_le q).trans (Finset.mem_Icc.mp hq).2
    _ = (Finset.Icc 1 n).card * n := Finset.sum_const _
    _ = n * n := by simp
    _ = n ^ 2 := (sq n).symm

private lemma fareySet_card_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 / 8 ≤ ((fareySet n).card : ℝ) := by
  -- Count pairs (a, b) ∈ Icc 1 n ×ˢ Icc 1 n by d = gcd a b.
  let S := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  have hS_card : S.card = n ^ 2 := by
    simp [S, Finset.card_product, sq]
  have h_part : S.card = ∑ d ∈ Finset.Icc 1 n, (S.filter (fun p => Nat.gcd p.1 p.2 = d)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, S, Finset.mem_product]
      constructor
      · intro h
        refine ⟨Nat.gcd a b, ⟨Nat.gcd_pos_of_pos_left _ h.1.1, ?_⟩, h, rfl⟩
        exact (Nat.gcd_le_left _ h.1.1).trans h.1.2
      · rintro ⟨d, _, h, _⟩
        exact h
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  -- For d = 1, #{(a,b) ∈ Icc 1 n × Icc 1 n | gcd a b = 1} ≤ 2 * (fareySet n).card
  have hd1_le : (S.filter (fun p => Nat.gcd p.1 p.2 = 1)).card ≤ 2 * (fareySet n).card := by
    have h_sub : S.filter (fun p => Nat.gcd p.1 p.2 = 1) ⊆
        ((fareySet n).image (fun r => (r.num.natAbs, r.den))) ∪
        ((fareySet n).image (fun r => (r.den, r.num.natAbs))) := by
      intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S, Finset.mem_union,
        Finset.mem_image] at hab ⊢
      rcases hab with ⟨⟨⟨ha1, han⟩, ⟨hb1, hbn⟩⟩, hgcd⟩
      by_cases hab_le : a ≤ b
      · left
        refine ⟨(a : ℚ) / b, mem_fareySet_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · exact div_pos (by exact_mod_cast ha1) (by exact_mod_cast hb1)
        · rw [div_le_one (by exact_mod_cast hb1)]; exact_mod_cast hab_le
        · rw [rat_nat_div_den (by omega) hgcd]; exact hbn
        · have h_den := rat_nat_div_den (by omega) hgcd
          have h_num := rat_nat_div_num (by omega) hgcd
          ext <;> simp [h_num, h_den]
      · right
        have hba : b ≤ a := by omega
        have hgcd' : Nat.gcd b a = 1 := by rw [Nat.gcd_comm]; exact hgcd
        refine ⟨(b : ℚ) / a, mem_fareySet_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · exact div_pos (by exact_mod_cast hb1) (by exact_mod_cast ha1)
        · rw [div_le_one (by exact_mod_cast ha1)]; exact_mod_cast hba
        · rw [rat_nat_div_den (by omega) hgcd']; exact han
        · have h_den := rat_nat_div_den (by omega) hgcd'
          have h_num := rat_nat_div_num (by omega) hgcd'
          ext <;> simp [h_num, h_den]
    calc (S.filter (fun p => Nat.gcd p.1 p.2 = 1)).card
      _ ≤ (((fareySet n).image (fun r => (r.num.natAbs, r.den))) ∪
            ((fareySet n).image (fun r => (r.den, r.num.natAbs)))).card :=
          Finset.card_le_card h_sub
      _ ≤ ((fareySet n).image (fun r => (r.num.natAbs, r.den))).card +
            ((fareySet n).image (fun r => (r.den, r.num.natAbs))).card :=
          Finset.card_union_le _ _
      _ ≤ (fareySet n).card + (fareySet n).card := by
          gcongr <;> exact Finset.card_image_le
      _ = 2 * (fareySet n).card := (two_mul _).symm
  -- For d ≥ 1, #{(a,b) ∈ Icc 1 n × Icc 1 n | gcd a b = d} ≤ (n / d)^2
  have hd_le : ∀ d : ℕ, 1 ≤ d →
      (S.filter (fun p => Nat.gcd p.1 p.2 = d)).card ≤ (n / d) ^ 2 := by
    intro d hd
    have h_sub : S.filter (fun p => Nat.gcd p.1 p.2 = d) ⊆
        (Finset.Icc 1 (n / d) ×ˢ Finset.Icc 1 (n / d)).image (fun p => (d * p.1, d * p.2)) := by
      intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S,
        Finset.mem_image] at hab ⊢
      rcases hab with ⟨⟨⟨ha1, han⟩, ⟨hb1, hbn⟩⟩, hgcd⟩
      have hd_a : d ∣ a := hgcd ▸ Nat.gcd_dvd_left a b
      have hd_b : d ∣ b := hgcd ▸ Nat.gcd_dvd_right a b
      refine ⟨(a / d, b / d), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd ha1 hd_a) hd
      · exact Nat.div_le_div_right han
      · exact Nat.div_pos (Nat.le_of_dvd hb1 hd_b) hd
      · exact Nat.div_le_div_right hbn
      · ext <;> simp [Nat.mul_div_cancel' hd_a, Nat.mul_div_cancel' hd_b]
    calc (S.filter (fun p => Nat.gcd p.1 p.2 = d)).card
      _ ≤ ((Finset.Icc 1 (n / d) ×ˢ Finset.Icc 1 (n / d)).image
            (fun p => (d * p.1, d * p.2))).card := Finset.card_le_card h_sub
      _ ≤ (Finset.Icc 1 (n / d) ×ˢ Finset.Icc 1 (n / d)).card := Finset.card_image_le
      _ = (n / d) ^ 2 := by simp [Finset.card_product, sq]
  -- Split Icc 1 n = insert 1 (Icc 2 n)
  have h_split : ∑ d ∈ Finset.Icc 1 n, (S.filter (fun p => Nat.gcd p.1 p.2 = d)).card =
      (S.filter (fun p => Nat.gcd p.1 p.2 = 1)).card +
      ∑ d ∈ Finset.Icc 2 n, (S.filter (fun p => Nat.gcd p.1 p.2 = d)).card := by
    have h_eq : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_eq, Finset.sum_insert (by simp)]
  have h_tail : ∑ d ∈ Finset.Icc 2 n, ((n / d : ℕ) : ℝ) ^ 2 ≤ 3 / 4 * (n : ℝ) ^ 2 := by
    have h_bound_d : ∀ d : ℕ, 2 ≤ d → ((n / d : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
      intro d hd
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have h1 : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self n d
      calc ((n / d : ℕ) : ℝ) ^ 2
        _ ≤ ((n : ℝ) / (d : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = (n : ℝ) ^ 2 / (d : ℝ) ^ 2 := by ring
    have h_inv_sq : ∑ d ∈ Finset.Icc 2 n, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 4 := by
      by_cases hn2 : n < 2
      · have : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this, Finset.sum_empty]
        norm_num
      · have hn2' : 2 ≤ n := by omega
        have h_eq : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h_eq, Finset.sum_insert (by simp)]
        have h_tele : ∑ d ∈ Finset.Icc 3 n, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 2 := by
          calc ∑ d ∈ Finset.Icc 3 n, (1 : ℝ) / (d : ℝ) ^ 2
            _ ≤ ∑ d ∈ Finset.Icc 3 n, ((1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hd).1
                have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
                have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
                  have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
                  linarith
                rw [div_sub_div _ _ hd1.ne' hd0.ne', one_mul, mul_one]
                have h_sub : (d : ℝ) - ((d : ℝ) - 1) = 1 := by ring
                rw [h_sub]
                refine div_le_div_of_nonneg_left zero_le_one (mul_pos hd1 hd0) ?_
                nlinarith
            _ = ∑ d ∈ Finset.Ico 3 (n + 1), ((1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ)) := rfl
            _ ≤ 1 / 2 := by
                by_cases hn3 : n < 3
                · have : Finset.Ico 3 (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
                  rw [this, Finset.sum_empty]; norm_num
                · have h_tele_gen : ∀ m : ℕ, 3 ≤ m →
                      ∑ d ∈ Finset.Ico 3 (m + 1), ((1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
                        1 / 2 - 1 / (m : ℝ) := by
                    intro m hm
                    induction m, hm using Nat.le_induction with
                    | base => simp; norm_num
                    | succ k hk ih =>
                      rw [Finset.sum_Ico_succ_top (by omega : 3 ≤ k + 1), ih]
                      push_cast
                      ring
                  rw [h_tele_gen n (by omega)]
                  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                  have : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one hn_pos.le
                  linarith
        simp only [one_div] at h_tele ⊢
        norm_num
        linarith
    calc ∑ d ∈ Finset.Icc 2 n, ((n / d : ℕ) : ℝ) ^ 2
      _ ≤ ∑ d ∈ Finset.Icc 2 n, (n : ℝ) ^ 2 / (d : ℝ) ^ 2 :=
          Finset.sum_le_sum fun d hd => h_bound_d d (Finset.mem_Icc.mp hd).1
      _ = (n : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 n, (1 : ℝ) / (d : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (n : ℝ) ^ 2 * (3 / 4) :=
          mul_le_mul_of_nonneg_left h_inv_sq (sq_nonneg _)
      _ = 3 / 4 * (n : ℝ) ^ 2 := by ring
  have h_real : (n : ℝ) ^ 2 ≤ 2 * ((fareySet n).card : ℝ) +
      ∑ d ∈ Finset.Icc 2 n, ((n / d : ℕ) : ℝ) ^ 2 := by
    have h1 : (n ^ 2 : ℕ) ≤ 2 * (fareySet n).card + ∑ d ∈ Finset.Icc 2 n, (n / d) ^ 2 := by
      calc n ^ 2
        _ = S.card := hS_card.symm
        _ = (S.filter (fun p => Nat.gcd p.1 p.2 = 1)).card +
              ∑ d ∈ Finset.Icc 2 n, (S.filter (fun p => Nat.gcd p.1 p.2 = d)).card := by
            rw [h_part, h_split]
        _ ≤ 2 * (fareySet n).card + ∑ d ∈ Finset.Icc 2 n, (n / d) ^ 2 := by
            gcongr with d hd
            exact hd_le d (by have := (Finset.mem_Icc.mp hd).1; omega)
    exact_mod_cast h1
  linarith

private lemma sum_moebius_divisors {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius d = if k = 1 then 1 else 0 := by
  have h := congr_fun (congr_arg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) k
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun d e =>
      ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at h
  have h_eq : ∑ d ∈ k.divisors,
        ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (k / d) =
      ∑ d ∈ k.divisors, ArithmeticFunction.moebius d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hkd : k / d ≠ 0 := by
      have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hd_le : d ≤ k := Nat.le_of_dvd hk hd_dvd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hk
      exact (Nat.div_pos hd_le hd_pos).ne'
    simp [ArithmeticFunction.zeta_apply, hkd]
  rw [h_eq] at h
  simpa only [ArithmeticFunction.one_apply] using h

private lemma sum_moebius_mul_div (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.moebius d * ((n / d : ℕ) : ℤ) = 1 := by
  have h1 : ∀ d ∈ Finset.Icc 1 n,
      ArithmeticFunction.moebius d * ((n / d : ℕ) : ℤ) =
        ∑ k ∈ Finset.Icc 1 n, if d ∣ k then ArithmeticFunction.moebius d else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter]
    have h_card : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
      have h_eq : (Finset.Icc 1 n).filter (fun k => d ∣ k) =
          (Finset.Icc 1 (n / d)).image (fun m => d * m) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hk1, hkn⟩, ⟨m, rfl⟩⟩
          refine ⟨m, ⟨?_, ?_⟩, rfl⟩
          · by_contra hm0
            have : m = 0 := by omega
            subst this; simp at hk1
          · rw [Nat.le_div_iff_mul_le hd1]; linarith
        · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
          refine ⟨⟨Nat.mul_pos hd1 hm1, ?_⟩, dvd_mul_right d m⟩
          exact (Nat.mul_le_mul_left d hmn).trans (Nat.mul_div_le n d)
      rw [h_eq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
        Nat.card_Icc]
      simp
    rw [Finset.sum_const, nsmul_eq_mul, h_card, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ k ∈ Finset.Icc 1 n,
      (∑ d ∈ Finset.Icc 1 n, if d ∣ k then ArithmeticFunction.moebius d else 0) =
        if k = 1 then 1 else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [← Finset.sum_filter]
    have h_div : (Finset.Icc 1 n).filter (fun d => d ∣ k) = k.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hdk⟩; exact ⟨hdk, by omega⟩
      · rintro ⟨hdk, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hk1, (Nat.le_of_dvd hk1 hdk).trans hkn⟩, hdk⟩
    rw [h_div]
    exact sum_moebius_divisors hk1
  rw [Finset.sum_congr rfl h2]
  simp [Finset.sum_ite_eq', hn]

private lemma sum_moebius_swap {R : Type*} [AddCommMonoid R] [Module ℤ R] (n : ℕ) (f : ℕ → R) :
    ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.moebius d • ∑ m ∈ Finset.Icc 1 (n / d), f m =
      ∑ m ∈ Finset.Icc 1 n, mertens (n / m) • f m := by
  simp_rw [Finset.smul_sum, mertens, Finset.sum_smul]
  -- Both sides are sums over {(d, m) | 1 ≤ d, 1 ≤ m, d * m ≤ n}
  have h_lhs : ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d),
        ArithmeticFunction.moebius d • f m =
      ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 * p.2 ≤ n),
        ArithmeticFunction.moebius p.1 • f p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hm1, hmd⟩
      have hmn : m ≤ n := hmd.trans (Nat.div_le_self n d)
      exact ⟨⟨hm1, hmn⟩, (Nat.le_div_iff_mul_le hd1).mp hmd |>.trans' (Nat.mul_comm d m ▸ le_rfl)⟩
    · rintro ⟨⟨hm1, _⟩, hdm⟩
      exact ⟨hm1, (Nat.le_div_iff_mul_le hd1).mpr (Nat.mul_comm d m ▸ hdm)⟩
  have h_rhs : ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 (n / m),
        ArithmeticFunction.moebius d • f m =
      ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 * p.2 ≤ n),
        ArithmeticFunction.moebius p.1 • f p.2 := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hd1, hdm⟩
      have hdn : d ≤ n := hdm.trans (Nat.div_le_self n m)
      exact ⟨⟨hd1, hdn⟩, (Nat.le_div_iff_mul_le hm1).mp hdm⟩
    · rintro ⟨⟨hd1, _⟩, hdm⟩
      exact ⟨hd1, (Nat.le_div_iff_mul_le hm1).mpr hdm⟩
  rw [h_lhs, h_rhs]

/-! ### Counting function `fareyCount` and L² norm of discrepancy -/

private noncomputable def fareyCount (n : ℕ) (t : ℝ) : ℝ :=
  (((fareySet n).filter (fun r : ℚ => (r : ℝ) ≤ t)).card : ℝ)

private lemma fareyCount_one {n : ℕ} : fareyCount n 1 = ((fareySet n).card : ℝ) := by
  unfold fareyCount
  congr 2
  rw [Finset.filter_eq_self]
  intro r hr
  have hr1 : r ≤ 1 := (mem_fareySet_iff.mp hr).2.1
  exact_mod_cast hr1

private lemma fareyCount_eq_sum_moebius {n : ℕ} (_hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    fareyCount n t =
      ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ Finset.Icc 1 (n / d), (Nat.floor ((m : ℝ) * t) : ℝ) := by
  have h_part : ((fareySet n).filter (fun r : ℚ => (r : ℝ) ≤ t)).card =
      ∑ q ∈ Finset.Icc 1 n,
        ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q ∧ (a : ℝ) ≤ (q : ℝ) * t)).card := by
    have h_disj : ∀ q₁ ∈ Finset.Icc 1 n, ∀ q₂ ∈ Finset.Icc 1 n, q₁ ≠ q₂ →
        Disjoint
          (((Finset.Icc 1 q₁).filter (fun a => Nat.Coprime a q₁ ∧ (a : ℝ) ≤ (q₁ : ℝ) * t)).image
            (fun a : ℕ => (a : ℚ) / q₁))
          (((Finset.Icc 1 q₂).filter (fun a => Nat.Coprime a q₂ ∧ (a : ℝ) ≤ (q₂ : ℝ) * t)).image
            (fun a : ℕ => (a : ℚ) / q₂)) := by
      intro q₁ hq₁ q₂ hq₂ hne
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      rcases hr₁ with ⟨a₁, ⟨_, hac₁, _⟩, rfl⟩
      rcases hr₂ with ⟨a₂, ⟨_, hac₂, _⟩, heq⟩
      have h_den1 := rat_nat_div_den (Finset.mem_Icc.mp hq₁).1 hac₁
      have h_den2 := rat_nat_div_den (Finset.mem_Icc.mp hq₂).1 hac₂
      rw [heq, h_den1] at h_den2
      exact hne h_den2
    have h_eq : (fareySet n).filter (fun r : ℚ => (r : ℝ) ≤ t) =
        (Finset.Icc 1 n).biUnion fun q =>
          ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q ∧ (a : ℝ) ≤ (q : ℝ) * t)).image
            (fun a : ℕ => (a : ℚ) / q) := by
      ext r
      simp only [Finset.mem_filter, fareySet, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, a, ⟨ha, hac⟩, rfl⟩, hrt⟩
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.1
        have hrt' : (a : ℝ) / q ≤ t := by simpa only [Rat.cast_div, Rat.cast_natCast] using hrt
        rw [div_le_iff₀ hq_pos] at hrt'
        exact ⟨q, hq, a, ⟨ha, hac, by linarith⟩, rfl⟩
      · rintro ⟨q, hq, a, ⟨ha, hac, hrt'⟩, rfl⟩
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.1
        refine ⟨⟨q, hq, a, ⟨ha, hac⟩, rfl⟩, ?_⟩
        simpa only [Rat.cast_div, Rat.cast_natCast, div_le_iff₀ hq_pos, mul_comm t] using hrt'
    rw [h_eq, Finset.card_biUnion h_disj]
    refine Finset.sum_congr rfl fun q hq => Finset.card_image_of_injOn ?_
    intro a₁ _ a₂ _ heq
    have hq0 : (q : ℚ) ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; exact_mod_cast (by omega : q ≠ 0)
    have : (a₁ : ℚ) = (a₂ : ℚ) := by field_simp [hq0] at heq; exact heq
    exact_mod_cast this
  unfold fareyCount
  rw [h_part, Nat.cast_sum]
  -- Rewrite each q-term using Möbius inversion over gcd a q
  have h_q_term : ∀ q ∈ Finset.Icc 1 n,
      (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q ∧ (a : ℝ) ≤ (q : ℝ) * t)).card : ℝ) =
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (Nat.floor ((q / d : ℕ) * t) : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have h_int : (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q ∧ (a : ℝ) ≤ (q : ℝ) * t)).card : ℤ) =
        ∑ a ∈ Finset.Icc 1 q, if (a : ℝ) ≤ (q : ℝ) * t then
          ∑ d ∈ (Nat.gcd a q).divisors, ArithmeticFunction.moebius d else 0 := by
      have h_lhs : (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q ∧ (a : ℝ) ≤ (q : ℝ) * t)).card : ℤ) =
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => (a : ℝ) ≤ (q : ℝ) * t),
            if Nat.Coprime a q then (1 : ℤ) else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one, Finset.filter_filter]
        congr 2; ext a; simp [and_comm]
      rw [h_lhs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha => ?_
      split_ifs with hat hcop
      · have h1 := sum_moebius_divisors (Nat.gcd_pos_of_pos_left q (Finset.mem_Icc.mp ha).1)
        split_ifs at h1 with h_eq
        · exact h1.symm
        · exact absurd (Nat.coprime_iff_gcd_eq_one.mp hcop) h_eq
      · have h1 := sum_moebius_divisors (Nat.gcd_pos_of_pos_left q (Finset.mem_Icc.mp ha).1)
        split_ifs at h1 with h_eq
        · exact absurd (Nat.coprime_iff_gcd_eq_one.mpr h_eq) hcop
        · exact h1.symm
      · rfl
    have h_swap : (∑ a ∈ Finset.Icc 1 q, if (a : ℝ) ≤ (q : ℝ) * t then
          ∑ d ∈ (Nat.gcd a q).divisors, ArithmeticFunction.moebius d else 0) =
        ∑ d ∈ q.divisors, ArithmeticFunction.moebius d *
          ((Nat.floor ((q / d : ℕ) * t) : ℕ) : ℤ) := by
      have h_inner : ∀ a ∈ Finset.Icc 1 q,
          (if (a : ℝ) ≤ (q : ℝ) * t then
            ∑ d ∈ (Nat.gcd a q).divisors, ArithmeticFunction.moebius d else 0) =
          ∑ d ∈ q.divisors, if d ∣ a ∧ (a : ℝ) ≤ (q : ℝ) * t then
            ArithmeticFunction.moebius d else 0 := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        by_cases hat : (a : ℝ) ≤ (q : ℝ) * t
        · simp only [hat, ite_true, and_true]
          rw [← Finset.sum_filter]
          congr 1
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
          constructor
          · rintro ⟨⟨hda, hdq⟩, _⟩; exact ⟨⟨hdq, by omega⟩, hda⟩
          · rintro ⟨⟨hdq, _⟩, hda⟩; exact ⟨⟨hda, hdq⟩, (Nat.gcd_pos_of_pos_left q ha1).ne'⟩
        · simp only [hat, and_false, ite_false, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl h_inner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hq1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      -- Card of {a ∈ Icc 1 q | d ∣ a ∧ (a : ℝ) ≤ q * t} = Nat.floor ((q / d : ℕ) * t)
      have h_bij : (Finset.Icc 1 q).filter (fun a => d ∣ a ∧ (a : ℝ) ≤ (q : ℝ) * t) =
          (Finset.Icc 1 (Nat.floor ((q / d : ℕ) * t))).image (fun m => d * m) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨ha1, haq⟩, ⟨m, rfl⟩, hmt⟩
          refine ⟨m, ⟨?_, ?_⟩, rfl⟩
          · by_contra hm0
            have : m = 0 := by omega
            subst this; simp at ha1
          · rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) ht0)]
            have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
            have hq_eq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
            rw [hq_eq] at hmt
            push_cast at hmt
            nlinarith
        · rintro ⟨m, ⟨hm1, hmf⟩, rfl⟩
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
          have hmt : (m : ℝ) ≤ ((q / d : ℕ) : ℝ) * t :=
            (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) ht0)).mp hmf
          have hm_le_qd : m ≤ q / d := by
            have : (m : ℝ) ≤ ((q / d : ℕ) : ℝ) :=
              hmt.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ht1)
            exact_mod_cast this
          refine ⟨⟨Nat.mul_pos hd1 hm1, (Nat.mul_le_mul_left d hm_le_qd).trans (Nat.mul_div_le q d)⟩,
            dvd_mul_right d m, ?_⟩
          have hq_eq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
          rw [hq_eq]
          push_cast
          nlinarith
      rw [h_bij, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
        Nat.card_Icc]
      simp
    have h_real : (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q ∧ (a : ℝ) ≤ (q : ℝ) * t)).card : ℝ) =
        ((∑ d ∈ q.divisors, ArithmeticFunction.moebius d *
          ((Nat.floor ((q / d : ℕ) * t) : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h_int.trans h_swap
    rw [h_real]
    push_cast
    rfl
  rw [Finset.sum_congr rfl h_q_term]
  -- Now swap ∑ q ∈ Icc 1 n and ∑ d ∈ q.divisors
  have h_swap_qd : (∑ q ∈ Finset.Icc 1 n, ∑ d ∈ q.divisors,
        (ArithmeticFunction.moebius d : ℝ) * (Nat.floor ((q / d : ℕ) * t) : ℝ)) =
      ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ Finset.Icc 1 (n / d), (Nat.floor ((m : ℝ) * t) : ℝ) := by
    have h_lhs : (∑ q ∈ Finset.Icc 1 n, ∑ d ∈ q.divisors,
          (ArithmeticFunction.moebius d : ℝ) * (Nat.floor ((q / d : ℕ) * t) : ℝ)) =
        ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) *
          ∑ m ∈ Finset.Icc 1 (n / d), (Nat.floor ((m : ℝ) * t) : ℝ) := by
      have h_each_q : ∀ q ∈ Finset.Icc 1 n,
          (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
            (Nat.floor ((q / d : ℕ) * t) : ℝ)) =
          ∑ d ∈ Finset.Icc 1 n, if d ∣ q then
            (ArithmeticFunction.moebius d : ℝ) * (Nat.floor ((q / d : ℕ) * t) : ℝ) else 0 := by
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqn : q ≤ n := (Finset.mem_Icc.mp hq).2
        rw [← Finset.sum_filter]
        congr 1
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdq, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdq hq1, (Nat.le_of_dvd hq1 hdq).trans hqn⟩, hdq⟩
        · rintro ⟨⟨_, _⟩, hdq⟩
          exact ⟨hdq, (by omega : q ≠ 0)⟩
      rw [Finset.sum_congr rfl h_each_q, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter, Finset.mul_sum]
      have h_img : (Finset.Icc 1 n).filter (fun q => d ∣ q) =
          (Finset.Icc 1 (n / d)).image (fun m => d * m) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hq1, hqn⟩, ⟨m, rfl⟩⟩
          refine ⟨m, ⟨Nat.pos_of_ne_zero fun hm0 => by simp [hm0] at hq1, ?_⟩, rfl⟩
          rw [Nat.le_div_iff_mul_le hd1]; linarith
        · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hd1 hm1, (Nat.mul_le_mul_left d hmn).trans (Nat.mul_div_le n d)⟩,
            dvd_mul_right d m⟩
      rw [h_img, Finset.sum_image]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.mul_div_cancel_left m hd1]
      · intro m₁ _ m₂ _ heq
        exact mul_left_cancel₀ (by omega : d ≠ 0) heq
    exact h_lhs
  exact h_swap_qd

private lemma fareyCount_sub_linear_eq {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    fareyCount n t - ((fareySet n).card : ℝ) * t + 1 / 2 =
      - ∑ m ∈ Finset.Icc 1 n, (mertens (n / m) : ℝ) * (Int.fract ((m : ℝ) * t) - 1 / 2) := by
  have hN : ((fareySet n).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ Finset.Icc 1 (n / d), (m : ℝ) := by
    rw [← fareyCount_one, fareyCount_eq_sum_moebius hn zero_le_one le_rfl]
    simp
  rw [fareyCount_eq_sum_moebius hn ht0 ht1, hN, Finset.sum_mul]
  have h_sub : (∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) *
          ∑ m ∈ Finset.Icc 1 (n / d), (Nat.floor ((m : ℝ) * t) : ℝ)) -
        (∑ d ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius d : ℝ) *
          ∑ m ∈ Finset.Icc 1 (n / d), (m : ℝ)) * t) =
      - ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) *
          ∑ m ∈ Finset.Icc 1 (n / d), (Int.fract ((m : ℝ) * t) - 1 / 2) - 1 / 2 := by
    have h_one : ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) *
          ∑ _m ∈ Finset.Icc 1 (n / d), (1 / 2 : ℝ) = 1 / 2 := by
      have h_sum1 : ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) * ((n / d : ℕ) : ℝ) = 1 := by
        have h_sum1' := congr_arg (Int.cast (R := ℝ)) (sum_moebius_mul_div n hn)
        push_cast at h_sum1'
        exact h_sum1'
      calc ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) *
            ∑ _m ∈ Finset.Icc 1 (n / d), (1 / 2 : ℝ)
        _ = (∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) * ((n / d : ℕ) : ℝ)) * (1 / 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_const, Nat.card_Icc]
            simp only [Nat.add_succ_sub_one, add_zero, nsmul_eq_mul]
            ring
        _ = 1 / 2 := by rw [h_sum1, one_mul]
    nth_rw 2 [← h_one]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h_inner : (ArithmeticFunction.moebius d : ℝ) *
          ∑ m ∈ Finset.Icc 1 (n / d), (Nat.floor ((m : ℝ) * t) : ℝ) -
        (ArithmeticFunction.moebius d : ℝ) * (∑ m ∈ Finset.Icc 1 (n / d), (m : ℝ)) * t =
        -((ArithmeticFunction.moebius d : ℝ) *
          ∑ m ∈ Finset.Icc 1 (n / d), (Int.fract ((m : ℝ) * t) - 1 / 2)) -
        (ArithmeticFunction.moebius d : ℝ) * ∑ _m ∈ Finset.Icc 1 (n / d), (1 / 2 : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h_fract : (Nat.floor ((m : ℝ) * t) : ℝ) = (m : ℝ) * t - Int.fract ((m : ℝ) * t) := by
        have h_nn : 0 ≤ (m : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht0
        have h_fl : ((Nat.floor ((m : ℝ) * t) : ℕ) : ℤ) = ⌊(m : ℝ) * t⌋ := by
          symm
          rw [Int.floor_eq_iff]
          exact ⟨by exact_mod_cast Nat.floor_le h_nn, by exact_mod_cast Nat.lt_floor_add_one _⟩
        rw [Int.fract, ← h_fl]
        push_cast
        ring
      rw [h_fract]
      ring
    exact h_inner
  rw [h_sub]
  have h_swap := sum_moebius_swap (R := ℝ) n (fun m => Int.fract ((m : ℝ) * t) - 1 / 2)
  simp only [zsmul_eq_mul] at h_swap
  linarith

private lemma fareyDiscrepancy_sum_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k = 0 := by
  set N := (fareySet n).card
  have hN_pos : 0 < N := fareySet_card_pos hn
  have h1_mem : (1 : ℚ) ∈ fareySet n := one_mem_fareySet hn
  have h_symm : ∀ r : ℚ, r ∈ (fareySet n).erase 1 → 1 - r ∈ (fareySet n).erase 1 := by
    intro r hr
    rw [Finset.mem_erase, mem_fareySet_iff] at hr ⊢
    rcases hr with ⟨hr_ne1, hr_pos, hr_le1, hr_den⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h_eq; apply hr_pos.ne'; linarith
    · linarith [lt_of_le_of_ne hr_le1 hr_ne1]
    · linarith
    · have h_num_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      have h_a_lt_q : r.num.natAbs < r.den := by
        have h1 : (r.num : ℚ) / (r.den : ℚ) < 1 := by
          rw [Rat.num_div_den]; exact lt_of_le_of_ne hr_le1 hr_ne1
        have hden_pos : (0 : ℚ) < r.den := by exact_mod_cast r.pos
        rw [div_lt_one hden_pos] at h1
        have h2 : r.num < (r.den : ℤ) := by exact_mod_cast h1
        omega
      have h_eq : (1 - r) = ((r.den - r.num.natAbs : ℕ) : ℚ) / (r.den : ℚ) := by
        have h_nat : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg h_num_pos.le
        have h_sub : ((r.den - r.num.natAbs : ℕ) : ℚ) = (r.den : ℚ) - (r.num : ℚ) := by
          rw [Nat.cast_sub h_a_lt_q.le, ← Int.cast_natCast (R := ℚ) r.num.natAbs, h_nat]
        rw [h_sub, sub_div, div_self (by exact_mod_cast r.pos.ne'), Rat.num_div_den]
      have h_cop : Nat.Coprime (r.den - r.num.natAbs) r.den := by
        rw [Nat.coprime_iff_gcd_eq_one]
        refine Nat.eq_one_of_dvd_one ?_
        rw [← r.reduced.gcd_eq_one]
        refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have h_sub_eq : r.den - (r.den - r.num.natAbs) = r.num.natAbs := by omega
        have hdvd : (r.den - r.num.natAbs).gcd r.den ∣ r.den - (r.den - r.num.natAbs) :=
          Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        rwa [h_sub_eq] at hdvd
      rw [h_eq, rat_nat_div_den r.pos h_cop]
      exact hr_den
  have h_sum_erase : ∑ r ∈ (fareySet n).erase 1, (r : ℝ) = ((N : ℝ) - 1) / 2 := by
    have h_inv : ∑ r ∈ (fareySet n).erase 1, ((1 - r : ℚ) : ℝ) =
        ∑ r ∈ (fareySet n).erase 1, (r : ℝ) := by
      refine Finset.sum_nbij (fun r => 1 - r) (fun r hr => h_symm r hr)
        (fun a _ b _ hab => by linarith) ?_ (fun _ _ => rfl)
      intro y hy
      refine ⟨1 - y, h_symm y hy, by ring⟩
    have h_add : 2 * ∑ r ∈ (fareySet n).erase 1, (r : ℝ) =
        ∑ _r ∈ (fareySet n).erase 1, (1 : ℝ) := by
      calc 2 * ∑ r ∈ (fareySet n).erase 1, (r : ℝ)
        _ = (∑ r ∈ (fareySet n).erase 1, (r : ℝ)) +
              (∑ r ∈ (fareySet n).erase 1, ((1 - r : ℚ) : ℝ)) := by
            rw [h_inv, two_mul]
        _ = ∑ r ∈ (fareySet n).erase 1, ((r : ℝ) + ((1 - r : ℚ) : ℝ)) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ _r ∈ (fareySet n).erase 1, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    rw [Finset.sum_const, Finset.card_erase_of_mem h1_mem, nsmul_eq_mul, mul_one,
      Nat.cast_sub hN_pos, Nat.cast_one] at h_add
    linarith
  have h_sum_set : ∑ r ∈ fareySet n, (r : ℝ) = ((N : ℝ) + 1) / 2 := by
    rw [← Finset.add_sum_erase _ _ h1_mem, Rat.cast_one, h_sum_erase]
    ring
  have h_sum_seq : ∑ k ∈ Finset.range N, ((fareySeq n).getD k 0 : ℝ) = ((N : ℝ) + 1) / 2 := by
    have h_eq : ∑ k ∈ Finset.range N, ((fareySeq n).getD k 0 : ℝ) =
        ((fareySeq n).map (fun r : ℚ => (r : ℝ))).sum := by
      have h_len : N = (fareySeq n).length := fareySeq_length.symm
      rw [h_len]
      induction (fareySeq n) with
      | nil => simp
      | cons a l ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero]
        simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
        rw [add_comm (a : ℝ), ← ih]
    have h_rat_sum : ((fareySeq n).map (fun r : ℚ => (r : ℝ))).sum = ((fareySeq n).sum : ℝ) := by
      induction (fareySeq n) with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Rat.cast_add]
    rw [h_eq, h_rat_sum]
    have h_perm : (fareySeq n).sum = ∑ r ∈ fareySet n, r := by
      have h_sort := congr_arg Multiset.sum ((fareySet n).sort_eq (· ≤ ·))
      rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
      exact (Multiset.sum_coe (fareySeq n)).symm.trans h_sort
    rw [h_perm]
    push_cast
    exact h_sum_set
  have h_sum_idx : ∑ k ∈ Finset.range N, ((k : ℝ) + 1) / (N : ℝ) = ((N : ℝ) + 1) / 2 := by
    rw [← Finset.sum_div]
    have h_id : ∑ k ∈ Finset.range N, ((k : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      have h1 : 2 * ∑ k ∈ Finset.range N, (k + 1) = N * (N + 1) := by
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          ring
      have h2 : (2 : ℝ) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) := by
        exact_mod_cast h1
      linarith
    rw [h_id]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    field_simp [hN0]
  unfold fareyDiscrepancy
  rw [Finset.sum_sub_distrib, h_sum_seq, h_sum_idx, sub_self]

private lemma fareySeq_last_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (fareySeq n).getD ((fareySet n).card - 1) 0 = 1 := by
  set N := (fareySet n).card
  have hN_pos : 0 < N := fareySet_card_pos hn
  have h_len : (fareySeq n).length = N := fareySeq_length
  have h_lt : N - 1 < (fareySeq n).length := by omega
  have h_mem : (fareySeq n).getD (N - 1) 0 ∈ fareySet n := by
    rw [← fareySeq_mem_iff]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h_lt, Option.getD_some]
    exact List.getElem_mem h_lt
  have h_le1 : (fareySeq n).getD (N - 1) 0 ≤ 1 := (mem_fareySet_iff.mp h_mem).2.1
  have h1_mem_seq : (1 : ℚ) ∈ fareySeq n := fareySeq_mem_iff.mpr (one_mem_fareySet hn)
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp h1_mem_seq
  have hk_le : k ≤ N - 1 := by omega
  have h_ge1 : 1 ≤ (fareySeq n).getD (N - 1) 0 := by
    by_cases h_eq : k = N - 1
    · subst h_eq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h_lt, Option.getD_some]
      exact hk_eq.ge
    · have h_lt_k : k < N - 1 := by omega
      have h_strict := fareySeq_strictMono h_lt_k h_lt
      have hk_getD : (fareySeq n).getD k 0 = 1 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
        exact hk_eq
      rw [hk_getD] at h_strict
      exact h_strict.le
  exact le_antisymm h_le1 h_ge1

private lemma fareyDiscrepancy_last {n : ℕ} (hn : 1 ≤ n) :
    fareyDiscrepancy n ((fareySet n).card - 1) = 0 := by
  unfold fareyDiscrepancy
  rw [fareySeq_last_eq_one hn]
  have hN_pos : 0 < (fareySet n).card := fareySet_card_pos hn
  have h_cast : (((fareySet n).card - 1 : ℕ) : ℝ) + 1 = ((fareySet n).card : ℝ) := by
    rw [Nat.cast_sub hN_pos, Nat.cast_one]
    ring
  rw [h_cast, Rat.cast_one, div_self (by exact_mod_cast hN_pos.ne'), sub_self]

private lemma integral_fareyCount_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..1, (fareyCount n t - ((fareySet n).card : ℝ) * t + 1 / 2) ^ 2 =
      ((fareySet n).card : ℝ) *
        (∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2) + 1 / 12 := by
  set N := (fareySet n).card
  have hN_pos : 0 < N := fareySet_card_pos hn
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  let r : ℕ → ℝ := fun k => if k = 0 then 0 else ((fareySeq n).getD (k - 1) 0 : ℝ)
  have hr0 : r 0 = 0 := rfl
  have hrN : r N = 1 := by
    dsimp [r]
    simp only [hN_pos.ne', ↓reduceIte]
    rw [fareySeq_last_eq_one hn, Rat.cast_one]
  have hr_mono : ∀ k < N, r k < r (k + 1) := by
    intro k hk
    dsimp [r]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true]
      have h0_lt : 0 < (fareySeq n).length := by rw [fareySeq_length]; exact hN_pos
      have h_mem : (fareySeq n).getD 0 0 ∈ fareySet n := by
        rw [← fareySeq_mem_iff]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt, Option.getD_some]
        exact List.getElem_mem h0_lt
      exact_mod_cast (mem_fareySet_iff.mp h_mem).1
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      simp only [hk0, ↓reduceIte]
      have h_lt : k < (fareySeq n).length := by rw [fareySeq_length]; exact hk
      have h_strict := fareySeq_strictMono (n := n) (by omega : k - 1 < k) h_lt
      exact_mod_cast h_strict
  have h_piece : ∀ k < N,
      ∫ t in r k..r (k + 1), (fareyCount n t - (N : ℝ) * t + 1 / 2) ^ 2 =
        (((k : ℝ) + 1 / 2 - (N : ℝ) * r k) ^ 3 -
          ((k : ℝ) + 1 / 2 - (N : ℝ) * r (k + 1)) ^ 3) / (3 * (N : ℝ)) := by
    intro k hk
    have hrk_lt : r k < r (k + 1) := hr_mono k hk
    have h_eq_on : ∀ t ∈ Set.Ioo (r k) (r (k + 1)),
        (fareyCount n t - (N : ℝ) * t + 1 / 2) ^ 2 = ((k : ℝ) - (N : ℝ) * t + 1 / 2) ^ 2 := by
      intro t ht
      have h_cnt : fareyCount n t = (k : ℝ) := by
        unfold fareyCount
        have h_filt : (fareySet n).filter (fun q : ℚ => (q : ℝ) ≤ t) =
            ((Finset.range k).image (fun j => (fareySeq n).getD j 0)) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨hq_mem, hqt⟩
            have hq_seq : q ∈ fareySeq n := fareySeq_mem_iff.mpr hq_mem
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hq_seq
            have hj_N : j < N := by simpa only [fareySeq_length] using hj_lt
            have hj_getD : (fareySeq n).getD j 0 = q := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt,
                Option.getD_some]
              exact hj_eq
            refine ⟨j, ?_, hj_getD⟩
            by_contra hj_ge
            have hkj : k ≤ j := by omega
            have hr_le_q : r (k + 1) ≤ (q : ℝ) := by
              dsimp [r]
              rw [← hj_getD]
              by_cases h_eq : k = j
              · subst h_eq; rfl
              · have := fareySeq_strictMono (n := n) (by omega : k < j)
                  (by rw [fareySeq_length]; exact hj_N)
                exact_mod_cast this.le
            linarith [ht.2]
          · rintro ⟨j, hj_k, rfl⟩
            have hj_N : j < N := hj_k.trans hk
            have hj_len : j < (fareySeq n).length := by rw [fareySeq_length]; exact hj_N
            have h_mem : (fareySeq n).getD j 0 ∈ fareySet n := by
              rw [← fareySeq_mem_iff]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len,
                Option.getD_some]
              exact List.getElem_mem hj_len
            refine ⟨h_mem, ?_⟩
            have h_le_rk : ((fareySeq n).getD j 0 : ℝ) ≤ r k := by
              dsimp [r]
              have hk0 : k ≠ 0 := by omega
              simp only [hk0, ↓reduceIte]
              by_cases h_eq : j = k - 1
              · subst h_eq; rfl
              · have := fareySeq_strictMono (n := n) (by omega : j < k - 1)
                  (by rw [fareySeq_length]; omega)
                exact_mod_cast this.le
            linarith [ht.1]
        rw [h_filt, Finset.card_image_of_injOn, Finset.card_range]
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := fareySeq_strictMono hlt (by rw [fareySeq_length]; exact hj₂.trans hk)
          exact this.ne heq
        · have := fareySeq_strictMono hlt (by rw [fareySeq_length]; exact hj₁.trans hk)
          exact this.ne heq.symm
      rw [h_cnt]
    have h_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (r k) (r (k + 1)) →
        (fareyCount n t - (N : ℝ) * t + 1 / 2) ^ 2 = ((k : ℝ) - (N : ℝ) * t + 1 / 2) ^ 2 := by
      have h_ne : ∀ᵐ t ∂volume, t ≠ r (k + 1) := ae_iff.mpr (by simp)
      filter_upwards [h_ne] with t ht_ne ht_mem
      rw [Set.uIoc_of_le hrk_lt.le] at ht_mem
      exact h_eq_on t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
    rw [intervalIntegral.integral_congr_ae h_ae]
    let F : ℝ → ℝ := fun t => -(((k : ℝ) + 1 / 2 - (N : ℝ) * t) ^ 3) / (3 * (N : ℝ))
    have h_deriv : ∀ t ∈ Set.uIcc (r k) (r (k + 1)),
        HasDerivAt F (((k : ℝ) - (N : ℝ) * t + 1 / 2) ^ 2) t := by
      intro t _
      have h_lin : HasDerivAt (fun x : ℝ => (k : ℝ) + 1 / 2 - (N : ℝ) * x) (-(N : ℝ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (N : ℝ)).const_sub ((k : ℝ) + 1 / 2)
      have h_pow := (h_lin.pow 3).neg.div_const (3 * (N : ℝ))
      convert h_pow using 1
      field_simp [hN_ne]
      ring
    have h_cont : Continuous (fun t : ℝ => ((k : ℝ) - (N : ℝ) * t + 1 / 2) ^ 2) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (h_cont.intervalIntegrable (r k) (r (k + 1)))]
    dsimp [F]
    ring
  have h_int_pieces : ∀ k ∈ Finset.range N,
      IntervalIntegrable (fun t => (fareyCount n t - (N : ℝ) * t + 1 / 2) ^ 2)
        volume (r k) (r (k + 1)) := by
    intro k hk
    have hk' : k < N := Finset.mem_range.mp hk
    have hrk_lt : r k < r (k + 1) := hr_mono k hk'
    have h_cont : Continuous (fun t : ℝ => ((k : ℝ) - (N : ℝ) * t + 1 / 2) ^ 2) := by fun_prop
    refine h_cont.intervalIntegrable (r k) (r (k + 1)) |>.congr_ae ?_
    have h_ne : ∀ᵐ t ∂volume, t ≠ r (k + 1) := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_of_ae h_ne, ae_restrict_mem measurableSet_uIoc] with t ht_ne ht_mem
    rw [Set.uIoc_of_le hrk_lt.le] at ht_mem
    -- same as h_eq_on
    have h_eq_on : ∀ u ∈ Set.Ioo (r k) (r (k + 1)),
        (fareyCount n u - (N : ℝ) * u + 1 / 2) ^ 2 = ((k : ℝ) - (N : ℝ) * u + 1 / 2) ^ 2 := by
      intro u hu
      have h_cnt : fareyCount n u = (k : ℝ) := by
        unfold fareyCount
        have h_filt : (fareySet n).filter (fun q : ℚ => (q : ℝ) ≤ u) =
            ((Finset.range k).image (fun j => (fareySeq n).getD j 0)) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨hq_mem, hqu⟩
            have hq_seq : q ∈ fareySeq n := fareySeq_mem_iff.mpr hq_mem
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hq_seq
            have hj_N : j < N := by simpa only [fareySeq_length] using hj_lt
            have hj_getD : (fareySeq n).getD j 0 = q := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt,
                Option.getD_some]
              exact hj_eq
            refine ⟨j, ?_, hj_getD⟩
            by_contra hj_ge
            have hkj : k ≤ j := by omega
            have hr_le_q : r (k + 1) ≤ (q : ℝ) := by
              dsimp [r]
              rw [← hj_getD]
              by_cases h_eq : k = j
              · subst h_eq; rfl
              · have := fareySeq_strictMono (n := n) (by omega : k < j)
                  (by rw [fareySeq_length]; exact hj_N)
                exact_mod_cast this.le
            linarith [hu.2]
          · rintro ⟨j, hj_k, rfl⟩
            have hj_N : j < N := hj_k.trans hk'
            have hj_len : j < (fareySeq n).length := by rw [fareySeq_length]; exact hj_N
            have h_mem : (fareySeq n).getD j 0 ∈ fareySet n := by
              rw [← fareySeq_mem_iff]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len,
                Option.getD_some]
              exact List.getElem_mem hj_len
            refine ⟨h_mem, ?_⟩
            have h_le_rk : ((fareySeq n).getD j 0 : ℝ) ≤ r k := by
              dsimp [r]
              have hk0 : k ≠ 0 := by omega
              simp only [hk0, ↓reduceIte]
              by_cases h_eq : j = k - 1
              · subst h_eq; rfl
              · have := fareySeq_strictMono (n := n) (by omega : j < k - 1)
                  (by rw [fareySeq_length]; omega)
                exact_mod_cast this.le
            linarith [hu.1]
        rw [h_filt, Finset.card_image_of_injOn, Finset.card_range]
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := fareySeq_strictMono hlt (by rw [fareySeq_length]; exact hj₂.trans hk')
          exact this.ne heq
        · have := fareySeq_strictMono hlt (by rw [fareySeq_length]; exact hj₁.trans hk')
          exact this.ne heq.symm
      rw [h_cnt]
    exact (h_eq_on t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩).symm
  have h_int_01 : ∫ t in (0 : ℝ)..1, (fareyCount n t - (N : ℝ) * t + 1 / 2) ^ 2 =
      ∫ t in r 0..r N, (fareyCount n t - (N : ℝ) * t + 1 / 2) ^ 2 := by
    rw [hr0, hrN]
  rw [h_int_01, ← intervalIntegral.sum_integral_adjacent_intervals
    (fun k hk => h_int_pieces k (Finset.mem_range.mpr hk))]
  rw [Finset.sum_congr rfl fun k hk => h_piece k (Finset.mem_range.mp hk)]
  rw [← Finset.sum_div]
  let δ_ext : ℕ → ℝ := fun k => if k = 0 then 0 else fareyDiscrepancy n (k - 1)
  have hδ0 : δ_ext 0 = 0 := rfl
  have hδN : δ_ext N = 0 := by
    dsimp [δ_ext]
    simp only [hN_pos.ne', ↓reduceIte]
    exact fareyDiscrepancy_last hn
  have h_term : ∀ k < N,
      ((k : ℝ) + 1 / 2 - (N : ℝ) * r k) ^ 3 - ((k : ℝ) + 1 / 2 - (N : ℝ) * r (k + 1)) ^ 3 =
        ((N : ℝ) ^ 3 * δ_ext (k + 1) ^ 3 - (N : ℝ) ^ 3 * δ_ext k ^ 3) +
        3 / 2 * (N : ℝ) ^ 2 * (δ_ext (k + 1) ^ 2 + δ_ext k ^ 2) +
        3 / 4 * (N : ℝ) * (δ_ext (k + 1) - δ_ext k) + 1 / 4 := by
    intro k hk
    have h_rk : (k : ℝ) - (N : ℝ) * r k = -(N : ℝ) * δ_ext k := by
      dsimp [r, δ_ext, fareyDiscrepancy]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte]
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have h_cast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]; ring
        rw [h_cast, show (fareySet n).card = N from rfl]
        field_simp [hN_ne]
        ring
    have h_rk1 : (k : ℝ) + 1 - (N : ℝ) * r (k + 1) = -(N : ℝ) * δ_ext (k + 1) := by
      dsimp [r, δ_ext, fareyDiscrepancy]
      rw [show (fareySet n).card = N from rfl]
      field_simp [hN_ne]
      ring
    have h1 : (k : ℝ) + 1 / 2 - (N : ℝ) * r k = -(N : ℝ) * δ_ext k + 1 / 2 := by linarith
    have h2 : (k : ℝ) + 1 / 2 - (N : ℝ) * r (k + 1) = -(N : ℝ) * δ_ext (k + 1) - 1 / 2 := by
      linarith
    rw [h1, h2]
    ring
  rw [Finset.sum_congr rfl fun k hk => h_term k (Finset.mem_range.mp hk)]
  simp only [Finset.sum_add_distrib]
  have h_tele1 : ∑ k ∈ Finset.range N, ((N : ℝ) ^ 3 * δ_ext (k + 1) ^ 3 - (N : ℝ) ^ 3 * δ_ext k ^ 3) =
      0 := by
    rw [Finset.sum_range_sub (fun k => (N : ℝ) ^ 3 * δ_ext k ^ 3) N, hδ0, hδN]
    ring
  have h_tele2 : ∑ k ∈ Finset.range N, 3 / 4 * (N : ℝ) * (δ_ext (k + 1) - δ_ext k) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_range_sub δ_ext N, hδ0, hδN, sub_self, mul_zero]
  have h_sq_sum : ∑ k ∈ Finset.range N, 3 / 2 * (N : ℝ) ^ 2 * (δ_ext (k + 1) ^ 2 + δ_ext k ^ 2) =
      3 * (N : ℝ) ^ 2 * ∑ k ∈ Finset.range N, fareyDiscrepancy n k ^ 2 := by
    rw [← Finset.mul_sum]
    have h_sum_eq : ∑ k ∈ Finset.range N, δ_ext (k + 1) ^ 2 =
        ∑ k ∈ Finset.range N, fareyDiscrepancy n k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rfl
    have h_sum_eq2 : ∑ k ∈ Finset.range N, δ_ext k ^ 2 =
        ∑ k ∈ Finset.range N, fareyDiscrepancy n k ^ 2 := by
      have h_s := Finset.sum_range_sub (fun k => δ_ext k ^ 2) N
      rw [Finset.sum_sub_distrib, hδN, hδ0, h_sum_eq] at h_s
      linarith
    rw [Finset.sum_add_distrib, h_sum_eq, h_sum_eq2]
    ring
  rw [h_tele1, h_tele2, h_sq_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN_ne]
  ring

/-! ### Franel's sawtooth integral and `franel_identity` -/

private lemma measurable_fract_sub_half (m : ℕ) :
    Measurable (fun t : ℝ => Int.fract ((m : ℝ) * t) - 1 / 2) :=
  (measurable_fract.comp (measurable_const.mul measurable_id)).sub measurable_const

private lemma intervalIntegrable_fract_sub_half (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Int.fract ((m : ℝ) * t) - 1 / 2) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
    (measurable_fract_sub_half m).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_le]
  have h0 : 0 ≤ Int.fract ((m : ℝ) * t) := Int.fract_nonneg _
  have h1 : Int.fract ((m : ℝ) * t) < 1 := Int.fract_lt_one _
  constructor <;> linarith

private lemma intervalIntegrable_fract_mul (m k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2)) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
    ((measurable_fract_sub_half m).mul (measurable_fract_sub_half k)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul]
  have hm : |Int.fract ((m : ℝ) * t) - 1 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Int.fract_nonneg ((m : ℝ) * t), Int.fract_lt_one ((m : ℝ) * t)]
  have hk : |Int.fract ((k : ℝ) * t) - 1 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Int.fract_nonneg ((k : ℝ) * t), Int.fract_lt_one ((k : ℝ) * t)]
  calc |Int.fract ((m : ℝ) * t) - 1 / 2| * |Int.fract ((k : ℝ) * t) - 1 / 2|
    _ ≤ 1 * |Int.fract ((k : ℝ) * t) - 1 / 2| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hk zero_le_one
    _ = 1 := one_mul 1

private lemma integral_fract_sub_half_sq :
    ∫ t in (0 : ℝ)..1, (Int.fract t - 1 / 2) ^ 2 = 1 / 12 := by
  have h_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      (Int.fract t - 1 / 2) ^ 2 = (t - 1 / 2) ^ 2 := by
    have h_ne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [h_ne] with t ht_ne ht_mem
    rw [Set.uIoc_of_le zero_le_one] at ht_mem
    rw [Int.fract_eq_self.mpr ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 ht_ne⟩]
  rw [intervalIntegral.integral_congr_ae h_ae]
  let F : ℝ → ℝ := fun t => (t - 1 / 2) ^ 3 / 3
  have h_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((t - 1 / 2) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
    have h2 := (h1.pow 3).div_const 3
    convert h2 using 1
    ring
  have h_cont : Continuous (fun t : ℝ => (t - 1 / 2) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (h_cont.intervalIntegrable 0 1)]
  dsimp [F]
  norm_num

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h_add := intervalIntegral.integral_add
      (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_apply] at h_add
    rw [h_add, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_fract_mul_coprime {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : Nat.Coprime m k) :
    ∫ t in (0 : ℝ)..1,
      (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) =
      1 / (12 * (m : ℝ) * (k : ℝ)) := by
  let M : ℕ := m * k
  have hM_pos : 0 < M := Nat.mul_pos hm hk
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  let b : ℕ → ℝ := fun j => (j : ℝ) / (M : ℝ)
  have hb0 : b 0 = 0 := by simp [b]
  have hbM : b M = 1 := by simp [b, div_self hM_ne]
  have h_int_adj : ∫ t in (0 : ℝ)..1,
        (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) =
      ∑ j ∈ Finset.range M, ∫ t in b j..b (j + 1),
        (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) := by
    have h01 : ∫ t in (0 : ℝ)..1,
          (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) =
        ∫ t in b 0..b M,
          (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) := by
      rw [hb0, hbM]
    rw [h01, ← intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ => intervalIntegrable_fract_mul m k (b j) (b (j + 1)))]
  have h_piece : ∀ j ∈ Finset.range M,
      ∫ t in b j..b (j + 1),
        (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) =
      (1 / (M : ℝ)) * ∫ u in (0 : ℝ)..1,
        ((((j % k : ℕ) : ℝ) + u) / (k : ℝ) - 1 / 2) *
          ((((j % m : ℕ) : ℝ) + u) / (m : ℝ) - 1 / 2) := by
    intro j _
    let f : ℝ → ℝ := fun t =>
      (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2)
    have h_sub1 : ∫ t in b j..b (j + 1), f t =
        (1 / (M : ℝ)) * ∫ u in (0 : ℝ)..1, f ((u + (j : ℝ)) / (M : ℝ)) := by
      have h_b1 : b (j + 1) = (M : ℝ)⁻¹ * 1 + b j := by
        dsimp [b]; push_cast; ring
      have h_b0 : b j = (M : ℝ)⁻¹ * 0 + b j := by
        dsimp [b]; ring
      have h_comp := intervalIntegral.integral_comp_mul_add (f := f) (c := (1 : ℝ) / (M : ℝ))
        (a := (0 : ℝ)) (b := (1 : ℝ)) (one_div_ne_zero hM_ne) (b j)
      simp only [one_div, inv_inv, ← h_b0, ← h_b1, smul_eq_mul] at h_comp
      have h_eq : (1 / (M : ℝ)) * ∫ u in (0 : ℝ)..1, f (1 / (M : ℝ) * u + b j) =
          ∫ x in b j..b (j + 1), f x := by
        rw [one_div] at *
        rw [h_comp, ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]
      rw [← h_eq]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp [b]
      congr 1
      ring
    rw [h_sub1]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have h_ne0 : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    have h_ne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [h_ne0, h_ne1] with u hu0 hu1 hu_mem
    rw [Set.uIoc_of_le zero_le_one] at hu_mem
    have hu_pos : 0 < u := lt_of_le_of_ne hu_mem.1.le (Ne.symm hu0)
    have hu_lt1 : u < 1 := lt_of_le_of_ne hu_mem.2 hu1
    have h_fract_m : Int.fract ((m : ℝ) * ((u + (j : ℝ)) / (M : ℝ))) =
        (((j % k : ℕ) : ℝ) + u) / (k : ℝ) := by
      have h_split : (m : ℝ) * ((u + (j : ℝ)) / (M : ℝ)) =
          ((j / k : ℕ) : ℝ) + (((j % k : ℕ) : ℝ) + u) / (k : ℝ) := by
        have hj_div : (j : ℝ) = (k : ℝ) * ((j / k : ℕ) : ℝ) + ((j % k : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod j k).symm
        dsimp [M]
        push_cast
        rw [hj_div]
        field_simp [hm_ne, hk_ne]
        ring
      rw [h_split, Int.fract_natCast_add, Int.fract_eq_self]
      constructor
      · positivity
      · rw [div_lt_one (by exact_mod_cast (by omega : 0 < k))]
        have h_mod : ((j % k : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
          have : j % k + 1 ≤ k := Nat.mod_lt j (by omega)
          have : ((j % k : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        linarith
    have h_fract_k : Int.fract ((k : ℝ) * ((u + (j : ℝ)) / (M : ℝ))) =
        (((j % m : ℕ) : ℝ) + u) / (m : ℝ) := by
      have h_split : (k : ℝ) * ((u + (j : ℝ)) / (M : ℝ)) =
          ((j / m : ℕ) : ℝ) + (((j % m : ℕ) : ℝ) + u) / (m : ℝ) := by
        have hj_div : (j : ℝ) = (m : ℝ) * ((j / m : ℕ) : ℝ) + ((j % m : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod j m).symm
        dsimp [M]
        push_cast
        rw [hj_div]
        field_simp [hm_ne, hk_ne]
        ring
      rw [h_split, Int.fract_natCast_add, Int.fract_eq_self]
      constructor
      · positivity
      · rw [div_lt_one (by exact_mod_cast (by omega : 0 < m))]
        have h_mod : ((j % m : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
          have : j % m + 1 ≤ m := Nat.mod_lt j (by omega)
          have : ((j % m : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        linarith
    dsimp [f]
    rw [h_fract_m, h_fract_k]
  rw [h_int_adj, Finset.sum_congr rfl h_piece, ← Finset.mul_sum]
  have h_swap_sum :
      (∑ j ∈ Finset.range M, ∫ u in (0 : ℝ)..1,
        ((((j % k : ℕ) : ℝ) + u) / (k : ℝ) - 1 / 2) *
          ((((j % m : ℕ) : ℝ) + u) / (m : ℝ) - 1 / 2)) =
      ∫ u in (0 : ℝ)..1,
        ∑ j ∈ Finset.range M,
          ((((j % k : ℕ) : ℝ) + u) / (k : ℝ) - 1 / 2) *
            ((((j % m : ℕ) : ℝ) + u) / (m : ℝ) - 1 / 2) := by
    symm
    refine intervalIntegral_finset_sum (Finset.range M) _ 0 1 fun j _ => ?_
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [h_swap_sum]
  -- For each u, ∑ j ∈ range (m * k), ... = (u - 1 / 2)^2 by CRT
  have h_crt_sum : ∀ u : ℝ,
      (∑ j ∈ Finset.range M,
        ((((j % k : ℕ) : ℝ) + u) / (k : ℝ) - 1 / 2) *
          ((((j % m : ℕ) : ℝ) + u) / (m : ℝ) - 1 / 2)) =
      (u - 1 / 2) ^ 2 := by
    intro u
    have h_bij :
        (∑ j ∈ Finset.range M,
          ((((j % k : ℕ) : ℝ) + u) / (k : ℝ) - 1 / 2) *
            ((((j % m : ℕ) : ℝ) + u) / (m : ℝ) - 1 / 2)) =
        ∑ p ∈ Finset.range k ×ˢ Finset.range m,
          ((((p.1 : ℕ) : ℝ) + u) / (k : ℝ) - 1 / 2) *
            ((((p.2 : ℕ) : ℝ) + u) / (m : ℝ) - 1 / 2) := by
      have h_inj : Set.InjOn (fun j => (j % k, j % m)) (Finset.range M) := by
        have h_case : ∀ a b, a < M → b < M → a % k = b % k → a % m = b % m → a ≤ b → a = b := by
          intro a b _ hb h1 h2 hle
          have hk_dvd : k ∣ b - a :=
            Nat.dvd_iff_mod_eq_zero.mpr (Nat.modEq_iff_dvd' hle |>.mp h1 |> Nat.dvd_iff_mod_eq_zero.mp)
          have hm_dvd : m ∣ b - a :=
            Nat.dvd_iff_mod_eq_zero.mpr (Nat.modEq_iff_dvd' hle |>.mp h2 |> Nat.dvd_iff_mod_eq_zero.mp)
          have hM_dvd : M ∣ b - a := hmk.mul_dvd_of_dvd_of_dvd hm_dvd hk_dvd
          have h_lt : b - a < M := by omega
          have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hM_dvd h_lt
          omega
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
        have h1 : j₁ % k = j₂ % k := congr_arg Prod.fst heq
        have h2 : j₁ % m = j₂ % m := congr_arg Prod.snd heq
        rcases le_total j₁ j₂ with hle | hle
        · exact h_case j₁ j₂ hj₁ hj₂ h1 h2 hle
        · exact (h_case j₂ j₁ hj₂ hj₁ h1.symm h2.symm hle).symm
      have h_img : (Finset.range M).image (fun j => (j % k, j % m)) =
          Finset.range k ×ˢ Finset.range m := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro p hp
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_product] at hp ⊢
          rcases hp with ⟨j, _, rfl⟩
          exact ⟨Nat.mod_lt j hk, Nat.mod_lt j hm⟩
        · rw [Finset.card_image_of_injOn h_inj, Finset.card_product, Finset.card_range,
            Finset.card_range, Finset.card_range, mul_comm k m]
      rw [← h_img, Finset.sum_image h_inj]
    rw [h_bij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have h_sum_mod : ∀ q : ℕ, 1 ≤ q →
        ∑ a ∈ Finset.range q, ((((a : ℕ) : ℝ) + u) / (q : ℝ) - 1 / 2) = u - 1 / 2 := by
      intro q hq
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have h_id : ∑ a ∈ Finset.range q, (a : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
        have h1 : ∀ r : ℕ, 2 * ∑ a ∈ Finset.range r, a = r * (r - 1) := by
          intro r
          induction r with
          | zero => simp
          | succ s ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            cases s with
            | zero => simp
            | succ t => simp; ring
        have h2 : (2 : ℝ) * ∑ a ∈ Finset.range q, (a : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
          have h2' : ((2 * ∑ a ∈ Finset.range q, a : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) := by
            exact_mod_cast h1 q
          have h_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
            rw [Nat.cast_sub hq, Nat.cast_one]
          push_cast at h2'
          rwa [h_sub] at h2'
        linarith
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_id]
      field_simp [hq_ne]
      ring
    rw [h_sum_mod k hk, h_sum_mod m hm, ← sq]
  simp_rw [h_crt_sum]
  have h_sq_int : ∫ u in (0 : ℝ)..1, (u - 1 / 2) ^ 2 = 1 / 12 := by
    have h_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 3 / 3) ((u - 1 / 2) ^ 2) u := by
      intro u _
      have h1 := ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).pow 3 |>.div_const 3
      convert h1 using 1
      · ext x; simp only [Pi.pow_apply, id_eq]
      · simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  rw [h_sq_int]
  dsimp [M]
  push_cast
  ring

private lemma integral_fract_mul_gcd {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1,
      (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) =
      (Nat.gcd m k : ℝ) ^ 2 / (12 * (m : ℝ) * (k : ℝ)) := by
  let g := Nat.gcd m k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hm
  have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  let m' := m / g
  let k' := k / g
  have hm_eq : m = g * m' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm
  have hk_eq : k = g * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)).symm
  have hm'1 : 1 ≤ m' := Nat.div_pos (Nat.gcd_le_left k hm) hg_pos
  have hk'1 : 1 ≤ k' := Nat.div_pos (Nat.gcd_le_right m hk) hg_pos
  have h_cop : Nat.Coprime m' k' := Nat.coprime_div_gcd_div_gcd hg_pos
  let b : ℕ → ℝ := fun j => (j : ℝ) / (g : ℝ)
  have hb0 : b 0 = 0 := by simp [b]
  have hbg : b g = 1 := by simp [b, div_self hg_ne]
  have h_int_adj : ∫ t in (0 : ℝ)..1,
        (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) =
      ∑ j ∈ Finset.range g, ∫ t in b j..b (j + 1),
        (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) := by
    have h01 : ∫ t in (0 : ℝ)..1,
          (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) =
        ∫ t in b 0..b g,
          (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) := by
      rw [hb0, hbg]
    rw [h01, ← intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ => intervalIntegrable_fract_mul m k (b j) (b (j + 1)))]
  have h_piece : ∀ j ∈ Finset.range g,
      ∫ t in b j..b (j + 1),
        (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2) =
      (1 / (g : ℝ)) * ∫ u in (0 : ℝ)..1,
        (Int.fract ((m' : ℝ) * u) - 1 / 2) * (Int.fract ((k' : ℝ) * u) - 1 / 2) := by
    intro j _
    let f : ℝ → ℝ := fun t =>
      (Int.fract ((m : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2)
    have h_b1 : b (j + 1) = (g : ℝ)⁻¹ * 1 + b j := by
      dsimp [b]; push_cast; ring
    have h_b0 : b j = (g : ℝ)⁻¹ * 0 + b j := by
      dsimp [b]; ring
    have h_comp := intervalIntegral.integral_comp_mul_add (f := f) (c := (1 : ℝ) / (g : ℝ))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (one_div_ne_zero hg_ne) (b j)
    simp only [one_div, inv_inv, ← h_b0, ← h_b1, smul_eq_mul] at h_comp
    have h_eq : ∫ x in b j..b (j + 1), f x =
        (1 / (g : ℝ)) * ∫ u in (0 : ℝ)..1, f (1 / (g : ℝ) * u + b j) := by
      rw [one_div] at *
      rw [h_comp, ← mul_assoc, inv_mul_cancel₀ hg_ne, one_mul]
    rw [h_eq]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [f, b]
    have hm_arg : (m : ℝ) * (1 / (g : ℝ) * u + (j : ℝ) / (g : ℝ)) =
        ((m' * j : ℕ) : ℝ) + (m' : ℝ) * u := by
      have hm_r : (m : ℝ) = (g : ℝ) * (m' : ℝ) := by exact_mod_cast hm_eq
      rw [hm_r]
      push_cast
      field_simp [hg_ne]
      ring
    have hk_arg : (k : ℝ) * (1 / (g : ℝ) * u + (j : ℝ) / (g : ℝ)) =
        ((k' * j : ℕ) : ℝ) + (k' : ℝ) * u := by
      have hk_r : (k : ℝ) = (g : ℝ) * (k' : ℝ) := by exact_mod_cast hk_eq
      rw [hk_r]
      push_cast
      field_simp [hg_ne]
      ring
    rw [hm_arg, hk_arg, Int.fract_natCast_add, Int.fract_natCast_add]
  rw [h_int_adj, Finset.sum_congr rfl h_piece, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hg_ne, one_mul]
  rw [integral_fract_mul_coprime hm'1 hk'1 h_cop]
  have hm_r : (m : ℝ) = (g : ℝ) * (m' : ℝ) := by exact_mod_cast hm_eq
  have hk_r : (k : ℝ) = (g : ℝ) * (k' : ℝ) := by exact_mod_cast hk_eq
  rw [hm_r, hk_r]
  have hm'_ne : (m' : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' ≠ 0)
  have hk'_ne : (k' : ℝ) ≠ 0 := by exact_mod_cast (by omega : k' ≠ 0)
  field_simp [hg_ne, hm'_ne, hk'_ne]
  rfl

public section

/-- **Franel's identity**: for any `n ≥ 1`,
`12 * N * ∑ k < N, δ_k^2 + 1 = ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, M(n/j) M(n/k) gcd(j, k)^2 / (j * k)`. -/
theorem franel_identity {n : ℕ} (hn : 1 ≤ n) :
    12 * ((fareySet n).card : ℝ) *
        (∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2) + 1 =
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        (mertens (n / j) : ℝ) * (mertens (n / k) : ℝ) *
          ((Nat.gcd j k : ℝ) ^ 2 / ((j : ℝ) * (k : ℝ))) := by
  have h_lhs : 12 * ∫ t in (0 : ℝ)..1, (fareyCount n t - ((fareySet n).card : ℝ) * t + 1 / 2) ^ 2 =
      12 * ((fareySet n).card : ℝ) *
        (∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2) + 1 := by
    rw [integral_fareyCount_sq hn]
    ring
  rw [← h_lhs]
  have h_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      (fareyCount n t - ((fareySet n).card : ℝ) * t + 1 / 2) ^ 2 =
      (∑ m ∈ Finset.Icc 1 n, (mertens (n / m) : ℝ) * (Int.fract ((m : ℝ) * t) - 1 / 2)) ^ 2 := by
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [fareyCount_sub_linear_eq hn ht.1.le ht.2, neg_sq]
  rw [intervalIntegral.integral_congr_ae h_ae]
  have h_expand : ∀ t : ℝ,
      (∑ m ∈ Finset.Icc 1 n, (mertens (n / m) : ℝ) * (Int.fract ((m : ℝ) * t) - 1 / 2)) ^ 2 =
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        ((mertens (n / j) : ℝ) * (mertens (n / k) : ℝ)) *
          ((Int.fract ((j : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2)) := by
    intro t
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h_expand]
  rw [intervalIntegral_finset_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [intervalIntegral_finset_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [intervalIntegral.integral_const_mul,
        integral_fract_mul_gcd (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1]
      ring
    · intro k _
      exact (intervalIntegrable_fract_mul j k 0 1).const_mul _
  · intro j _
    have h_sum := IntervalIntegrable.sum (Finset.Icc 1 n) (f := fun k t =>
      ((mertens (n / j) : ℝ) * (mertens (n / k) : ℝ)) *
        ((Int.fract ((j : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2))) fun k _ =>
      (intervalIntegrable_fract_mul j k 0 1).const_mul _
    convert h_sum using 1
    ext t
    simp only [Finset.sum_apply]

end

/-! ### Landau's L² and L¹ inequalities -/

private lemma integral_sin_two_pi_sq :
    ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t) ^ 2 = 1 / 2 := by
  let F : ℝ → ℝ := fun t => t / 2 - Real.sin (4 * Real.pi * t) / (8 * Real.pi)
  have h_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.sin (2 * Real.pi * t) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => 4 * Real.pi * x) (4 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
    have h3 : HasDerivAt (fun x : ℝ => Real.sin (4 * Real.pi * x) / (8 * Real.pi))
        (Real.cos (4 * Real.pi * t) * (4 * Real.pi) / (8 * Real.pi)) t :=
      ((Real.hasDerivAt_sin (4 * Real.pi * t)).comp t h2).div_const (8 * Real.pi)
    have h_sub := h1.sub h3
    convert h_sub using 1
    have h_cos : Real.cos (4 * Real.pi * t) = 1 - 2 * Real.sin (2 * Real.pi * t) ^ 2 := by
      have h_two : 4 * Real.pi * t = 2 * (2 * Real.pi * t) := by ring
      rw [h_two, Real.cos_two_mul, Real.cos_sq']
      ring
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [h_cos]
    field_simp [hpi]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp [F]
  have h4pi : Real.sin (4 * Real.pi * 1) = 0 := by
    rw [mul_one, show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  simp only [mul_zero, zero_div, sub_zero, Real.sin_zero]
  rw [h4pi]; ring

private lemma exp_two_pi_div_ne_one {m : ℕ} (hm : 2 ≤ m) :
    Complex.exp (2 * Real.pi / (m : ℝ) * Complex.I) ≠ 1 := by
  intro h_eq
  have h_re : (Complex.exp (2 * Real.pi / (m : ℝ) * Complex.I)).re = 1 := by rw [h_eq]; simp
  have h_re' : (Complex.exp (2 * Real.pi / (m : ℝ) * Complex.I)).re =
      Real.cos (2 * Real.pi / (m : ℝ)) := by
    rw [show (2 : ℂ) * ↑Real.pi / ↑(m : ℝ) = ↑(2 * Real.pi / (m : ℝ)) by push_cast; rfl,
      Complex.exp_ofReal_mul_I_re]
  rw [h_re'] at h_re
  have h_pos : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  have h_le_pi : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < m))]
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have h_lt1 : Real.cos (2 * Real.pi / (m : ℝ)) < Real.cos 0 :=
    Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h_pos.le, h_le_pi⟩ h_pos
  rw [Real.cos_zero] at h_lt1
  linarith

private lemma exp_two_pi_div_pow {m : ℕ} (hm : 1 ≤ m) :
    Complex.exp (2 * Real.pi / (m : ℝ) * Complex.I) ^ m = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [← Complex.exp_natCast_mul]
  rw [show (m : ℂ) * (2 * ↑Real.pi / ↑(m : ℝ) * Complex.I) = 2 * ↑Real.pi * Complex.I by
    push_cast; field_simp [hm_ne]]
  exact Complex.exp_two_pi_mul_I

private lemma sum_sin_roots_of_unity {m : ℕ} (hm : 2 ≤ m) (u : ℝ) :
    ∑ j ∈ Finset.range m, Real.sin (2 * Real.pi * ((u + (j : ℝ)) / (m : ℝ))) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  let ζ : ℂ := Complex.exp (2 * Real.pi / (m : ℝ) * Complex.I)
  have hζ_ne1 : ζ ≠ 1 := exp_two_pi_div_ne_one hm
  have hζ_pow : ζ ^ m = 1 := exp_two_pi_div_pow (by omega)
  have h_geom : ∑ j ∈ Finset.range m, ζ ^ j = 0 := by
    rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div]
  let w : ℂ := Complex.exp (2 * Real.pi * u / (m : ℝ) * Complex.I)
  have h_mul : w * ∑ j ∈ Finset.range m, ζ ^ j = 0 := by rw [h_geom, mul_zero]
  rw [Finset.mul_sum] at h_mul
  have h_im := congr_arg Complex.im h_mul
  simp only [Complex.im_sum, Complex.zero_im] at h_im
  rw [← h_im]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_exp : w * ζ ^ j =
      Complex.exp (↑(2 * Real.pi * ((u + (j : ℝ)) / (m : ℝ))) * Complex.I) := by
    dsimp [w, ζ]
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hm_ne]
  rw [h_exp, Complex.exp_ofReal_mul_I_im]

private lemma integral_fract_mul_sin {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1, (Int.fract ((m : ℝ) * t) - 1 / 2) * Real.sin (2 * Real.pi * t) =
      if m = 1 then -1 / (2 * Real.pi) else 0 := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.cast_one, one_mul, ite_true]
    have h_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        (Int.fract t - 1 / 2) * Real.sin (2 * Real.pi * t) =
          (t - 1 / 2) * Real.sin (2 * Real.pi * t) := by
      have h_ne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [h_ne] with t ht_ne ht_mem
      rw [Set.uIoc_of_le zero_le_one] at ht_mem
      rw [Int.fract_eq_self.mpr ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 ht_ne⟩]
    rw [intervalIntegral.integral_congr_ae h_ae]
    let F : ℝ → ℝ := fun t =>
      -(t - 1 / 2) * Real.cos (2 * Real.pi * t) / (2 * Real.pi) +
        Real.sin (2 * Real.pi * t) / (2 * Real.pi) ^ 2
    have h_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((t - 1 / 2) * Real.sin (2 * Real.pi * t)) t := by
      intro t _
      have h_arg : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have h_cos := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t h_arg
      have h_sin := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h_arg
      have h_lin : HasDerivAt (fun x : ℝ => -(x - 1 / 2)) (-1) t :=
        ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).neg
      have h_prod := (h_lin.mul h_cos).div_const (2 * Real.pi)
      have h_term2 := h_sin.div_const ((2 * Real.pi) ^ 2)
      have h_sum := h_prod.add h_term2
      convert h_sum using 1
      · ext x; dsimp [F]
      · simp only [Function.comp_apply]
        field_simp [Real.pi_ne_zero]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    dsimp [F]
    simp only [mul_one, mul_zero, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    ring
  · have hm2 : 2 ≤ m := by omega
    simp only [hm1, ite_false]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    let b : ℕ → ℝ := fun j => (j : ℝ) / (m : ℝ)
    have hb0 : b 0 = 0 := by simp [b]
    have hbm : b m = 1 := by simp [b, div_self hm_ne]
    have h_int_j : ∀ j : ℕ, IntervalIntegrable
        (fun t => (Int.fract ((m : ℝ) * t) - 1 / 2) * Real.sin (2 * Real.pi * t))
        volume (b j) (b (j + 1)) := fun j =>
      (intervalIntegrable_fract_sub_half m (b j) (b (j + 1))).mul_continuousOn
        (Continuous.continuousOn (by fun_prop))
    have h01 : ∫ t in (0 : ℝ)..1,
          (Int.fract ((m : ℝ) * t) - 1 / 2) * Real.sin (2 * Real.pi * t) =
        ∫ t in b 0..b m,
          (Int.fract ((m : ℝ) * t) - 1 / 2) * Real.sin (2 * Real.pi * t) := by
      rw [hb0, hbm]
    rw [h01, ← intervalIntegral.sum_integral_adjacent_intervals (fun j _ => h_int_j j)]
    have h_piece : ∀ j ∈ Finset.range m,
        ∫ t in b j..b (j + 1),
          (Int.fract ((m : ℝ) * t) - 1 / 2) * Real.sin (2 * Real.pi * t) =
        (1 / (m : ℝ)) * ∫ u in (0 : ℝ)..1,
          (u - 1 / 2) * Real.sin (2 * Real.pi * ((u + (j : ℝ)) / (m : ℝ))) := by
      intro j _
      let f : ℝ → ℝ := fun t =>
        (Int.fract ((m : ℝ) * t) - 1 / 2) * Real.sin (2 * Real.pi * t)
      have h_b1 : b (j + 1) = (m : ℝ)⁻¹ * 1 + b j := by dsimp [b]; push_cast; ring
      have h_b0 : b j = (m : ℝ)⁻¹ * 0 + b j := by dsimp [b]; ring
      have h_comp := intervalIntegral.integral_comp_mul_add (f := f) (c := (1 : ℝ) / (m : ℝ))
        (a := (0 : ℝ)) (b := (1 : ℝ)) (one_div_ne_zero hm_ne) (b j)
      simp only [one_div, inv_inv, ← h_b0, ← h_b1, smul_eq_mul] at h_comp
      have h_eq : ∫ x in b j..b (j + 1), f x =
          (1 / (m : ℝ)) * ∫ u in (0 : ℝ)..1, f (1 / (m : ℝ) * u + b j) := by
        rw [one_div] at *
        rw [h_comp, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
      rw [h_eq]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have h_ne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [h_ne1] with u hu1 hu_mem
      rw [Set.uIoc_of_le zero_le_one] at hu_mem
      have hu_lt1 : u < 1 := lt_of_le_of_ne hu_mem.2 hu1
      have h_arg : (m : ℝ) * (1 / (m : ℝ) * u + b j) = (j : ℝ) + u := by
        dsimp [b]; field_simp [hm_ne]; ring
      have h_sin_arg : 1 / (m : ℝ) * u + b j = (u + (j : ℝ)) / (m : ℝ) := by
        dsimp [b]; ring
      dsimp [f]
      rw [h_arg, add_comm (j : ℝ) u, Int.fract_add_natCast]
      rw [Int.fract_eq_self.mpr ⟨hu_mem.1.le, hu_lt1⟩, h_sin_arg]
    rw [Finset.sum_congr rfl h_piece, ← Finset.mul_sum]
    rw [← intervalIntegral_finset_sum (Finset.range m)
      (fun j u => (u - 1 / 2) * Real.sin (2 * Real.pi * ((u + (j : ℝ)) / (m : ℝ)))) 0 1
      (fun j _ => Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have h_zero : ∀ u : ℝ,
        (∑ j ∈ Finset.range m, (u - 1 / 2) * Real.sin (2 * Real.pi * ((u + (j : ℝ)) / (m : ℝ)))) = 0 := by
      intro u
      rw [← Finset.mul_sum, sum_sin_roots_of_unity hm2 u, mul_zero]
    simp_rw [h_zero]
    simp

public section

/-- **Landau's L² inequality**: for any `n ≥ 1`,
`M(n)^2 ≤ 2 π^2 (N ∑ δ_k^2 + 1 / 12)`. -/
theorem landau_l2_ineq {n : ℕ} (hn : 1 ≤ n) :
    (mertens n : ℝ) ^ 2 ≤
      2 * Real.pi ^ 2 *
        (((fareySet n).card : ℝ) *
          (∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2) + 1 / 12) := by
  let g : ℝ → ℝ := fun t => fareyCount n t - ((fareySet n).card : ℝ) * t + 1 / 2
  let g_alt : ℝ → ℝ := fun t =>
    - ∑ m ∈ Finset.Icc 1 n, (mertens (n / m) : ℝ) * (Int.fract ((m : ℝ) * t) - 1 / 2)
  have hg_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → g t = g_alt t := by
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact fareyCount_sub_linear_eq hn ht.1.le ht.2
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have h_alt_int : IntervalIntegrable g_alt volume 0 1 := by
      refine IntervalIntegrable.neg ?_
      have h_sum := IntervalIntegrable.sum (Finset.Icc 1 n)
        (f := fun m t => (mertens (n / m) : ℝ) * (Int.fract ((m : ℝ) * t) - 1 / 2))
        (fun m _ => (intervalIntegrable_fract_sub_half m 0 1).const_mul _)
      convert h_sum using 1
      ext t
      simp only [Finset.sum_apply]
    exact h_alt_int.congr_ae (by
      filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_mem measurableSet_uIoc] with t ht ht_mem
      exact (ht ht_mem).symm)
  let h : ℝ → ℝ := fun t => Real.sin (2 * Real.pi * t)
  have hh_int : IntervalIntegrable h volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have h_gh : ∫ t in (0 : ℝ)..1, g t * h t = (mertens n : ℝ) / (2 * Real.pi) := by
    have h_ae_gh : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → g t * h t = g_alt t * h t := by
      filter_upwards [hg_ae] with t ht ht_mem
      rw [ht ht_mem]
    rw [intervalIntegral.integral_congr_ae h_ae_gh]
    dsimp [g_alt, h]
    simp_rw [neg_mul, Finset.sum_mul]
    rw [intervalIntegral.integral_neg, intervalIntegral_finset_sum]
    · have h_each : ∀ m ∈ Finset.Icc 1 n,
          ∫ t in (0 : ℝ)..1, (mertens (n / m) : ℝ) *
            (Int.fract ((m : ℝ) * t) - 1 / 2) * Real.sin (2 * Real.pi * t) =
          if m = 1 then -(mertens n : ℝ) / (2 * Real.pi) else 0 := by
        intro m hm
        rw [show (fun t => (mertens (n / m) : ℝ) * (Int.fract ((m : ℝ) * t) - 1 / 2) *
              Real.sin (2 * Real.pi * t)) =
            fun t => (mertens (n / m) : ℝ) *
              ((Int.fract ((m : ℝ) * t) - 1 / 2) * Real.sin (2 * Real.pi * t)) from by ext t; ring]
        rw [intervalIntegral.integral_const_mul,
          integral_fract_mul_sin (Finset.mem_Icc.mp hm).1]
        split_ifs with hm1
        · subst hm1; simp; ring
        · simp
      rw [Finset.sum_congr rfl h_each, Finset.sum_ite_eq']
      simp [hn]
      ring
    · intro m _
      simpa only [mul_assoc] using ((intervalIntegrable_fract_sub_half m 0 1).mul_continuousOn
        (Continuous.continuousOn (by fun_prop))).const_mul _
  have hg2_int : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 := by
    have h_alt2 : IntervalIntegrable (fun t => g_alt t ^ 2) volume 0 1 := by
      have h_exp : ∀ t : ℝ, g_alt t ^ 2 =
          ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
            ((mertens (n / j) : ℝ) * (mertens (n / k) : ℝ)) *
              ((Int.fract ((j : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2)) := by
        intro t
        dsimp [g_alt]
        rw [neg_sq, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [h_exp]
      have h_sum := IntervalIntegrable.sum (Finset.Icc 1 n) (f := fun j t =>
        ∑ k ∈ Finset.Icc 1 n, ((mertens (n / j) : ℝ) * (mertens (n / k) : ℝ)) *
          ((Int.fract ((j : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2)))
        (fun j _ => by
          have h_in := IntervalIntegrable.sum (Finset.Icc 1 n) (f := fun k t =>
            ((mertens (n / j) : ℝ) * (mertens (n / k) : ℝ)) *
              ((Int.fract ((j : ℝ) * t) - 1 / 2) * (Int.fract ((k : ℝ) * t) - 1 / 2)))
            (fun k _ => (intervalIntegrable_fract_mul j k 0 1).const_mul _)
          convert h_in using 1; ext t; simp only [Finset.sum_apply])
      convert h_sum using 1; ext t; simp only [Finset.sum_apply]
    exact h_alt2.congr_ae (by
      filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_mem measurableSet_uIoc] with t ht_eq ht_mem
      rw [ht_eq ht_mem])
  let c : ℝ := 2 * (∫ t in (0 : ℝ)..1, g t * h t)
  have h_gh_int : IntervalIntegrable (fun t => g t * h t) volume 0 1 :=
    hg_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have hh2_int : IntervalIntegrable (fun t => h t ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have h_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (g t - c * h t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have h_expand : ∫ t in (0 : ℝ)..1, (g t - c * h t) ^ 2 =
      (∫ t in (0 : ℝ)..1, g t ^ 2) - 2 * c * (∫ t in (0 : ℝ)..1, g t * h t) +
        c ^ 2 * (∫ t in (0 : ℝ)..1, h t ^ 2) := by
    have h_fn : (fun t => (g t - c * h t) ^ 2) =
        fun t => g t ^ 2 - 2 * c * (g t * h t) + c ^ 2 * h t ^ 2 := by
      ext t; ring
    have h_sub_int : IntervalIntegrable (fun t => g t ^ 2 - 2 * c * (g t * h t)) volume 0 1 := by
      simpa only [mul_assoc] using hg2_int.sub (h_gh_int.const_mul (2 * c))
    rw [h_fn, intervalIntegral.integral_add h_sub_int (hh2_int.const_mul (c ^ 2))]
    have h_sub_eq : ∫ t in (0 : ℝ)..1, (g t ^ 2 - 2 * c * (g t * h t)) =
        (∫ t in (0 : ℝ)..1, g t ^ 2) - 2 * c * (∫ t in (0 : ℝ)..1, g t * h t) := by
      have h_sub_int' : IntervalIntegrable (fun t => 2 * c * (g t * h t)) volume 0 1 := by
        simpa only [mul_assoc] using h_gh_int.const_mul (2 * c)
      rw [intervalIntegral.integral_sub hg2_int h_sub_int']
      have h_cm : ∫ t in (0 : ℝ)..1, 2 * c * (g t * h t) = 2 * c * ∫ t in (0 : ℝ)..1, g t * h t :=
        intervalIntegral.integral_const_mul (2 * c) (fun t => g t * h t)
      rw [h_cm]
    rw [h_sub_eq, intervalIntegral.integral_const_mul]
  rw [h_expand, integral_sin_two_pi_sq, h_gh] at h_nonneg
  dsimp [c] at h_nonneg
  rw [h_gh] at h_nonneg
  have hg2_val : ∫ t in (0 : ℝ)..1, g t ^ 2 =
      ((fareySet n).card : ℝ) *
        (∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2) + 1 / 12 :=
    integral_fareyCount_sq hn
  rw [hg2_val] at h_nonneg
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : 2 * ((mertens n : ℝ) / (2 * Real.pi)) ^ 2 = (mertens n : ℝ) ^ 2 / (2 * Real.pi ^ 2) := by
    field_simp [hpi]
  have h_rearrange : (mertens n : ℝ) ^ 2 / (2 * Real.pi ^ 2) ≤
      ((fareySet n).card : ℝ) *
        (∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2) + 1 / 12 := by
    have h_simp :
        2 * (2 * ((mertens n : ℝ) / (2 * Real.pi)) * ((mertens n : ℝ) / (2 * Real.pi))) -
          (2 * ((mertens n : ℝ) / (2 * Real.pi))) ^ 2 * (1 / 2) =
        (mertens n : ℝ) ^ 2 / (2 * Real.pi ^ 2) := by
      field_simp [hpi]; ring
    linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h_rearrange

end

private lemma sum_coprime_exp_eq_moebius (q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (q : ℂ))) =
      (ArithmeticFunction.moebius q : ℂ) := by
  let c : ℕ → ℂ := fun d =>
    ∑ a ∈ (Finset.Icc 1 d).filter (fun a => Nat.Coprime a d),
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (d : ℂ)))
  have h_sum_div : ∀ d : ℕ, 1 ≤ d → ∑ e ∈ d.divisors, c e = if d = 1 then 1 else 0 := by
    intro d hd
    have h_exp_sum : ∑ a ∈ Finset.Icc 1 d,
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (d : ℂ))) =
        if d = 1 then 1 else 0 := by
      by_cases hd1 : d = 1
      · subst hd1; simp [Complex.exp_two_pi_mul_I]
      · have hd2 : 2 ≤ d := by omega
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        let ζ : ℂ := Complex.exp (2 * Real.pi / (d : ℝ) * Complex.I)
        have hζ_ne1 : ζ ≠ 1 := exp_two_pi_div_ne_one hd2
        have hζ_pow : ζ ^ d = 1 := exp_two_pi_div_pow (by omega)
        have h_geom : ∑ j ∈ Finset.range d, ζ ^ j = 0 := by
          rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div]
        have h_shift : ∑ a ∈ Finset.Icc 1 d,
              Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (d : ℂ))) =
            ζ * ∑ j ∈ Finset.range d, ζ ^ j := by
          rw [Finset.mul_sum]
          have h_bij : Finset.Icc 1 d = (Finset.range d).image (fun j => j + 1) := by
            ext a
            simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ⟨ha1, had⟩; exact ⟨a - 1, by omega, by omega⟩
            · rintro ⟨j, hjd, rfl⟩; omega
          rw [h_bij, Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [ζ]
          rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
          congr 1
          push_cast
          field_simp [hd_ne]
          ring
        rw [h_shift, h_geom, mul_zero]
        simp [hd1]
    rw [← h_exp_sum]
    -- Partition a ∈ Icc 1 d by e = d / gcd a d ∈ d.divisors
    have h_part : ∑ a ∈ Finset.Icc 1 d,
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (d : ℂ))) =
        ∑ e ∈ d.divisors, c e := by
      have h_disj : ∀ e₁ ∈ d.divisors, ∀ e₂ ∈ d.divisors, e₁ ≠ e₂ →
          Disjoint
            (((Finset.Icc 1 e₁).filter (fun a => Nat.Coprime a e₁)).image (fun a => (d / e₁) * a))
            (((Finset.Icc 1 e₂).filter (fun a => Nat.Coprime a e₂)).image (fun a => (d / e₂) * a)) := by
        intro e₁ he₁ e₂ he₂ hne
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
        rcases hx₁ with ⟨a₁, ⟨ha₁1, ha₁e⟩, rfl⟩
        rcases hx₂ with ⟨a₂, ⟨ha₂1, ha₂e⟩, heq⟩
        have he₁_dvd : e₁ ∣ d := Nat.dvd_of_mem_divisors he₁
        have he₂_dvd : e₂ ∣ d := Nat.dvd_of_mem_divisors he₂
        have h_g1 : Nat.gcd ((d / e₁) * a₁) d = d / e₁ := by
          have : d = (d / e₁) * e₁ := (Nat.div_mul_cancel he₁_dvd).symm
          conv_lhs => rhs; rw [this]
          rw [Nat.gcd_mul_left, ha₁e.gcd_eq_one, mul_one]
        have h_g2 : Nat.gcd ((d / e₂) * a₂) d = d / e₂ := by
          have : d = (d / e₂) * e₂ := (Nat.div_mul_cancel he₂_dvd).symm
          conv_lhs => rhs; rw [this]
          rw [Nat.gcd_mul_left, ha₂e.gcd_eq_one, mul_one]
        rw [heq, h_g1] at h_g2
        have h_e1_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos he₁_dvd hd
        have h_e2_pos : 0 < e₂ := Nat.pos_of_dvd_of_pos he₂_dvd hd
        have h_mul : (d / e₁) * e₁ = (d / e₂) * e₂ := by
          rw [Nat.div_mul_cancel he₁_dvd, Nat.div_mul_cancel he₂_dvd]
        rw [h_g2] at h_mul
        have h_de2_pos : 0 < d / e₂ := Nat.div_pos (Nat.le_of_dvd hd he₂_dvd) h_e2_pos
        exact hne (Nat.eq_of_mul_eq_mul_left h_de2_pos h_mul)
      have h_eq_set : Finset.Icc 1 d = d.divisors.biUnion fun e =>
          ((Finset.Icc 1 e).filter (fun a => Nat.Coprime a e)).image (fun a => (d / e) * a) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · rintro ⟨hx1, hxd⟩
          let g := Nat.gcd x d
          have hg_dvd_x : g ∣ x := Nat.gcd_dvd_left x d
          have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right x d
          have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hx1
          let e := d / g
          have he_dvd : e ∣ d := Nat.div_dvd_of_dvd hg_dvd_d
          have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
          have h_de : d / e = g := Nat.div_div_self hg_dvd_d (by omega : d ≠ 0)
          refine ⟨e, ⟨he_dvd, (by omega : d ≠ 0)⟩, x / g, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact Nat.div_pos (Nat.le_of_dvd hx1 hg_dvd_x) hg_pos
          · exact Nat.div_le_div_right hxd
          · exact Nat.coprime_div_gcd_div_gcd hg_pos
          · rw [h_de, Nat.mul_div_cancel' hg_dvd_x]
        · rintro ⟨e, ⟨he_dvd, _⟩, a, ⟨⟨ha1, hae⟩, _⟩, rfl⟩
          have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hd
          have h_de_pos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd hd he_dvd) he_pos
          exact ⟨Nat.mul_pos h_de_pos ha1, (Nat.mul_le_mul_left (d / e) hae).trans
            (Nat.div_mul_le_self d e)⟩
      rw [h_eq_set, Finset.sum_biUnion h_disj]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_dvd : e ∣ d := Nat.dvd_of_mem_divisors he
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hd
      have h_de_pos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd hd he_dvd) he_pos
      rw [Finset.sum_image]
      · dsimp [c]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        have he_ne : (e : ℂ) ≠ 0 := by exact_mod_cast he_pos.ne'
        have hd_eq : (d : ℂ) = ((d / e : ℕ) : ℂ) * (e : ℂ) := by
          exact_mod_cast (Nat.div_mul_cancel he_dvd).symm
        conv_lhs => rhs; lhs; rw [Nat.cast_mul]
        conv_lhs => rhs; rhs; rw [hd_eq]
        have h_de_ne : ((d / e : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h_de_pos.ne'
        field_simp [h_de_ne, he_ne]
      · intro a₁ _ a₂ _ heq
        exact mul_left_cancel₀ h_de_pos.ne' heq
    exact h_part.symm
  -- Apply Möbius inversion: c q = ∑ d ∈ q.divisors, μ (q / d) * ∑ e ∈ d.divisors, c e
  have h_inv : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) * ∑ e ∈ d.divisors, c e =
      c q := by
    have h_each : ∀ d ∈ q.divisors,
        (ArithmeticFunction.moebius (q / d) : ℂ) * ∑ e ∈ d.divisors, c e =
          ∑ e ∈ q.divisors, if e ∣ d then (ArithmeticFunction.moebius (q / d) : ℂ) * c e else 0 := by
      intro d hd
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext e
      simp only [Nat.mem_divisors, Finset.mem_filter]
      constructor
      · rintro ⟨hed, _⟩
        exact ⟨⟨hed.trans (Nat.dvd_of_mem_divisors hd), (by omega : q ≠ 0)⟩, hed⟩
      · rintro ⟨⟨_, _⟩, hed⟩
        exact ⟨hed, (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hq).ne'⟩
    rw [Finset.sum_congr rfl h_each, Finset.sum_comm]
    have h_inner : ∀ e ∈ q.divisors,
        (∑ d ∈ q.divisors, if e ∣ d then (ArithmeticFunction.moebius (q / d) : ℂ) * c e else 0) =
          if e = q then c q else 0 := by
      intro e he
      have he_dvd : e ∣ q := Nat.dvd_of_mem_divisors he
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hq
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      have h_filt_eq : (q.divisors.filter (fun d => e ∣ d)).image (fun d => q / d) =
          (q / e).divisors := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨d, ⟨⟨hdq, _⟩, hed⟩, rfl⟩
          have h_m_dvd : q / d ∣ q / e := by
            obtain ⟨k, hk_eq⟩ := hed
            obtain ⟨m', hm'⟩ := hdq
            refine ⟨k, ?_⟩
            rw [hm', hk_eq]
            have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
              have : q = 0 := by rw [hm', hk_eq, hk0]; simp
              omega
            rw [Nat.mul_div_cancel_left _ (Nat.mul_pos he_pos hk_pos),
              mul_assoc, Nat.mul_div_cancel_left _ he_pos, mul_comm]
          exact ⟨h_m_dvd, (Nat.div_pos (Nat.le_of_dvd hq he_dvd) he_pos).ne'⟩
        · rintro ⟨hm_dvd, _⟩
          have hm_pos : 0 < m :=
            Nat.pos_of_dvd_of_pos hm_dvd (Nat.div_pos (Nat.le_of_dvd hq he_dvd) he_pos)
          let k := (q / e) / m
          have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd
            (Nat.div_pos (Nat.le_of_dvd hq he_dvd) he_pos) hm_dvd) hm_pos
          refine ⟨e * k, ⟨⟨?_, (by omega : q ≠ 0)⟩, dvd_mul_right e k⟩, ?_⟩
          · refine ⟨m, ?_⟩
            have h1 : k * m = q / e := Nat.div_mul_cancel hm_dvd
            calc q = e * (q / e) := (Nat.mul_div_cancel' he_dvd).symm
              _ = e * (k * m) := by rw [h1]
              _ = e * k * m := by ring
          · have h1 : k * m = q / e := Nat.div_mul_cancel hm_dvd
            have hq_eq : q = (e * k) * m := by
              calc q = e * (q / e) := (Nat.mul_div_cancel' he_dvd).symm
                _ = e * (k * m) := by rw [h1]
                _ = (e * k) * m := by ring
            conv_lhs => lhs; rw [hq_eq]
            exact Nat.mul_div_cancel_left m (Nat.mul_pos he_pos hk_pos)
      have h_inj_div : Set.InjOn (fun d => q / d) (q.divisors.filter (fun d => e ∣ d)) := by
        intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd₁ hd₂
        have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁.1.1 hq
        have hd2_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂.1.1 hq
        have h_mul : d₁ * (q / d₁) = d₂ * (q / d₂) := by
          rw [Nat.mul_div_cancel' hd₁.1.1, Nat.mul_div_cancel' hd₂.1.1]
        conv_lhs at h_mul => rhs; rw [heq]
        have hqd2_pos : 0 < q / d₂ := Nat.div_pos (Nat.le_of_dvd hq hd₂.1.1) hd2_pos
        exact Nat.eq_of_mul_eq_mul_right hqd2_pos h_mul
      have h_sum_m : (∑ d ∈ q.divisors.filter (fun d => e ∣ d),
            (ArithmeticFunction.moebius (q / d) : ℂ)) =
          ∑ m ∈ (q / e).divisors, (ArithmeticFunction.moebius m : ℂ) := by
        rw [← h_filt_eq, Finset.sum_image h_inj_div]
      rw [h_sum_m]
      have h_moeb := congr_arg (Int.cast (R := ℂ))
        (sum_moebius_divisors (Nat.div_pos (Nat.le_of_dvd hq he_dvd) he_pos))
      push_cast at h_moeb
      rw [h_moeb]
      by_cases heq : e = q
      · subst heq; simp [Nat.div_self hq]
      · have h_ne1 : q / e ≠ 1 := by
          intro h1
          have h_eq : q = e * (q / e) := (Nat.mul_div_cancel' he_dvd).symm
          rw [h1, mul_one] at h_eq
          exact heq h_eq.symm
        simp [heq, h_ne1]
    have hq0 : q ≠ 0 := by omega
    rw [Finset.sum_congr rfl h_inner, Finset.sum_ite_eq']
    simp [Nat.mem_divisors, hq0]
  change c q = _
  rw [← h_inv]
  have h_each_d : ∀ d ∈ q.divisors,
      (ArithmeticFunction.moebius (q / d) : ℂ) * ∑ e ∈ d.divisors, c e =
        if d = 1 then (ArithmeticFunction.moebius q : ℂ) else 0 := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hq
    rw [h_sum_div d hd_pos]
    split_ifs with hd1
    · subst hd1; simp
    · simp
  have hq0 : q ≠ 0 := by omega
  rw [Finset.sum_congr rfl h_each_d, Finset.sum_ite_eq']
  simp [Nat.mem_divisors, hq0]

public section

/-- **Landau's L¹ inequality**: for any `n ≥ 2`,
`|M(n)| ≤ 2 π ∑ k < N, |δ_k|`. -/
theorem landau_l1_ineq {n : ℕ} (hn : 2 ≤ n) :
    |(mertens n : ℝ)| ≤
      2 * Real.pi * ∑ k ∈ Finset.range (fareySet n).card, |fareyDiscrepancy n k| := by
  set N := (fareySet n).card
  have hn1 : 1 ≤ n := by omega
  have hN2 : 2 ≤ N := by
    have h1 : (1 : ℚ) ∈ fareySet n := one_mem_fareySet hn1
    have h2 : (1 / 2 : ℚ) ∈ fareySet n := by
      rw [mem_fareySet_iff]
      refine ⟨by norm_num, by norm_num, ?_⟩
      simpa using hn
    have h_sub : ({(1 / 2 : ℚ), 1} : Finset ℚ) ⊆ fareySet n := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    have h_card : ({(1 / 2 : ℚ), 1} : Finset ℚ).card = 2 := by
      rw [Finset.card_pair (by norm_num)]
    calc 2 = ({(1 / 2 : ℚ), 1} : Finset ℚ).card := h_card.symm
      _ ≤ (fareySet n).card := Finset.card_le_card h_sub
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h_sum_farey : ∑ r ∈ fareySet n,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℝ)) = (mertens n : ℂ) := by
    have h_disj : ∀ q₁ ∈ Finset.Icc 1 n, ∀ q₂ ∈ Finset.Icc 1 n, q₁ ≠ q₂ →
        Disjoint
          (((Finset.Icc 1 q₁).filter (fun a => Nat.Coprime a q₁)).image (fun a : ℕ => (a : ℚ) / q₁))
          (((Finset.Icc 1 q₂).filter (fun a => Nat.Coprime a q₂)).image (fun a : ℕ => (a : ℚ) / q₂)) := by
      intro q₁ hq₁ q₂ hq₂ hne
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      rcases hr₁ with ⟨a₁, ⟨_, hac₁⟩, rfl⟩
      rcases hr₂ with ⟨a₂, ⟨_, hac₂⟩, heq⟩
      have h_den1 := rat_nat_div_den (Finset.mem_Icc.mp hq₁).1 hac₁
      have h_den2 := rat_nat_div_den (Finset.mem_Icc.mp hq₂).1 hac₂
      rw [heq, h_den1] at h_den2
      exact hne h_den2
    rw [fareySet, Finset.sum_biUnion h_disj]
    unfold mertens
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    rw [Finset.sum_image]
    · convert sum_coprime_exp_eq_moebius q hq1 using 2 with a
      simp [Rat.cast_div, Rat.cast_natCast]
    · intro a₁ _ a₂ _ heq
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have : (a₁ : ℚ) = (a₂ : ℚ) := by field_simp [hq0] at heq; exact heq
      exact_mod_cast this
  have h_sum_seq : ∑ k ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (((fareySeq n).getD k 0 : ℚ) : ℝ)) =
      (mertens n : ℂ) := by
    have h_eq : ∑ k ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (((fareySeq n).getD k 0 : ℚ) : ℝ)) =
        ((fareySeq n).map (fun r : ℚ => Complex.exp (2 * Real.pi * Complex.I * (r : ℝ)))).sum := by
      have h_len : N = (fareySeq n).length := fareySeq_length.symm
      rw [h_len]
      induction (fareySeq n) with
      | nil => simp
      | cons a l ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero]
        simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
        rw [add_comm _ (Complex.exp _), ← ih]
    rw [h_eq]
    have h_perm : ((fareySeq n).map (fun r : ℚ =>
          Complex.exp (2 * Real.pi * Complex.I * (r : ℝ)))).sum =
        ∑ r ∈ fareySet n, Complex.exp (2 * Real.pi * Complex.I * (r : ℝ)) := by
      have h_sort := congr_arg Multiset.sum
        (congr_arg (Multiset.map (fun r : ℚ => Complex.exp (2 * Real.pi * Complex.I * (r : ℝ))))
          ((fareySet n).sort_eq (· ≤ ·)))
      rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe]
      exact h_sort
    rw [h_perm, h_sum_farey]
  have h_sum_zero : ∑ k ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1) / (N : ℝ))) = 0 := by
    let ζ : ℂ := Complex.exp (2 * Real.pi / (N : ℝ) * Complex.I)
    have hζ_ne1 : ζ ≠ 1 := exp_two_pi_div_ne_one hN2
    have hζ_pow : ζ ^ N = 1 := exp_two_pi_div_pow (by omega)
    have h_geom : ∑ k ∈ Finset.range N, ζ ^ k = 0 := by
      rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div]
    have h_mul : ζ * ∑ k ∈ Finset.range N, ζ ^ k = 0 := by rw [h_geom, mul_zero]
    rw [Finset.mul_sum] at h_mul
    rw [← h_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [ζ]
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    field_simp [hN_ne]
    ring
  have h_diff : (mertens n : ℂ) = ∑ k ∈ Finset.range N,
      (Complex.exp (2 * Real.pi * Complex.I * (((fareySeq n).getD k 0 : ℚ) : ℝ)) -
       Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1) / (N : ℝ)))) := by
    rw [Finset.sum_sub_distrib, h_sum_seq, h_sum_zero, sub_zero]
  have h_norm : |(mertens n : ℝ)| = ‖(mertens n : ℂ)‖ := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h_norm, h_diff]
  calc ‖∑ k ∈ Finset.range N,
        (Complex.exp (2 * Real.pi * Complex.I * (((fareySeq n).getD k 0 : ℚ) : ℝ)) -
         Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1) / (N : ℝ))))‖
    _ ≤ ∑ k ∈ Finset.range N,
        ‖Complex.exp (2 * Real.pi * Complex.I * (((fareySeq n).getD k 0 : ℚ) : ℝ)) -
         Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1) / (N : ℝ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, (2 * Real.pi * |fareyDiscrepancy n k|) := by
        refine Finset.sum_le_sum fun k _ => ?_
        let θ₁ : ℝ := 2 * Real.pi * (((fareySeq n).getD k 0 : ℚ) : ℝ)
        let θ₂ : ℝ := 2 * Real.pi * (((k : ℝ) + 1) / (N : ℝ))
        have h_arg1 : Complex.I * ↑θ₂ + Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ) =
            2 * ↑Real.pi * Complex.I * ↑(((fareySeq n).getD k 0 : ℚ) : ℝ) := by
          dsimp [θ₁, θ₂]; push_cast; ring
        have h_arg2 : Complex.I * ↑θ₂ =
            2 * ↑Real.pi * Complex.I * (((k : ℝ) : ℂ) + 1) / ↑(N : ℝ) := by
          dsimp [θ₂]; push_cast; ring
        have h_eq : Complex.exp (2 * Real.pi * Complex.I * (((fareySeq n).getD k 0 : ℚ) : ℝ)) -
              Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1) / (N : ℝ))) =
            Complex.exp (Complex.I * θ₂) * (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add, h_arg1, h_arg2]
          congr 1; congr 1; push_cast; ring
        rw [h_eq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
        have h_le := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ₁ - θ₂)
        rw [Real.norm_eq_abs] at h_le
        refine h_le.trans_eq ?_
        dsimp [θ₁, θ₂, fareyDiscrepancy]
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    _ = 2 * Real.pi * ∑ k ∈ Finset.range N, |fareyDiscrepancy n k| := by
        rw [Finset.mul_sum]

end

/-! ### Franel-Landau equivalence -/

private lemma sum_rpow_neg_one_sub_le {α : ℝ} (hα : 0 < α) (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ (-1 - α) ≤ 1 + 1 / α := by
  have h_split : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h_split, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
  refine add_le_add_right ?_ 1
  by_cases hn2 : n < 2
  · have : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    exact div_nonneg zero_le_one hα.le
  · have hn2' : 2 ≤ n := by omega
    have h_each : ∀ m ∈ Finset.Icc 2 n,
        (m : ℝ) ^ (-1 - α) ≤ ∫ x in ((m - 1 : ℕ) : ℝ)..(m : ℝ), x ^ (-1 - α) := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hm_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
      have h_int : IntervalIntegrable (fun x : ℝ => x ^ (-1 - α)) volume
          ((m - 1 : ℕ) : ℝ) (m : ℝ) := by
        refine intervalIntegrable_rpow (Or.inr fun hx => ?_)
        rw [Set.uIcc_of_le hm_le] at hx
        linarith [hx.1]
      have h_mono : ∀ x ∈ Set.Icc ((m - 1 : ℕ) : ℝ) (m : ℝ),
          (m : ℝ) ^ (-1 - α) ≤ x ^ (-1 - α) := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hm1_pos hx.1
        exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (by linarith)
      have h_const : ∫ _x in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (m : ℝ) ^ (-1 - α) =
          (m : ℝ) ^ (-1 - α) := by
        have h_diff : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
        rw [intervalIntegral.integral_const, h_diff, smul_eq_mul, one_mul]
      rw [← h_const]
      exact intervalIntegral.integral_mono_on hm_le intervalIntegrable_const h_int h_mono
    have h_sum_le : ∑ m ∈ Finset.Icc 2 n, (m : ℝ) ^ (-1 - α) ≤
        ∑ m ∈ Finset.Ico 2 (n + 1), ∫ x in ((m - 1 : ℕ) : ℝ)..(m : ℝ), x ^ (-1 - α) :=
      Finset.sum_le_sum h_each
    have h_adj : ∑ m ∈ Finset.Ico 2 (n + 1),
          ∫ x in ((m - 1 : ℕ) : ℝ)..(m : ℝ), x ^ (-1 - α) =
        ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-1 - α) := by
      have h_int_pieces : ∀ m ∈ Finset.Ico 2 (n + 1),
          IntervalIntegrable (fun x : ℝ => x ^ (-1 - α)) volume
            ((m - 1 : ℕ) : ℝ) (m : ℝ) := by
        intro m hm
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have hm_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
        refine intervalIntegrable_rpow (Or.inr fun hx => ?_)
        rw [Set.uIcc_of_le hm_le] at hx
        linarith [hx.1]
      -- Shift index k = m - 2 ∈ range (n - 1)
      have h_shift : ∑ m ∈ Finset.Ico 2 (n + 1),
            ∫ x in ((m - 1 : ℕ) : ℝ)..(m : ℝ), x ^ (-1 - α) =
          ∑ k ∈ Finset.range (n - 1),
            ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-1 - α) := by
        refine Finset.sum_nbij' (fun m => m - 2) (fun k => k + 2)
          (fun m hm => by simp only [Finset.mem_Ico] at hm; simp only [Finset.mem_range]; omega)
          (fun k hk => by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega)
          (fun m hm => by simp only [Finset.mem_Ico] at hm; omega)
          (fun k _ => by omega)
          (fun m hm => by
            simp only [Finset.mem_Ico] at hm
            congr 2 <;> omega)
      rw [h_shift]
      have h_sum_adj := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun x : ℝ => x ^ (-1 - α)) (a := fun k : ℕ => ((k + 1 : ℕ) : ℝ))
        (n := n - 1) (fun k _ => by
          have hk' := h_int_pieces (k + 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          have h1 : k + 2 - 1 = k + 1 := by omega
          have h2 : k + 2 = k + 1 + 1 := by omega
          rw [h1, h2] at hk'
          exact hk')
      rw [h_sum_adj]
      congr 2
      · simp
      · omega
    have h_rpow_int : ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-1 - α) =
        (1 - (n : ℝ) ^ (-α)) / α := by
      have h_ne : (-1 - α : ℝ) ≠ -1 := by linarith
      have h_not_zero : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (n : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hn)]
        intro h0
        linarith [h0.1]
      rw [integral_rpow (Or.inr ⟨h_ne, h_not_zero⟩)]
      have h_exp : -1 - α + 1 = -α := by ring
      rw [h_exp, Real.one_rpow]
      field_simp [hα.ne']
      ring
    refine h_sum_le.trans ?_
    rw [h_adj, h_rpow_int]
    have h_nn : 0 ≤ (n : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact div_le_div_of_nonneg_right (by linarith) hα.le

public section

/-- **Franel-Landau theorem**: for any `ε > 0`, the following three statements are equivalent:
1. `|M(n)| = O(n^{1/2 + ε})`,
2. `∑_{k < N} δ_k^2 = O(n^{-1 + 2ε})`,
3. `∑_{k < N} |δ_k| = O(n^{1/2 + ε})`. -/
theorem franel_landau_iff {ε : ℝ} (hε : 0 < ε) :
    ((∃ C > 0, ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε)) ↔
      (∃ C > 0, ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2 ≤
          C * (n : ℝ) ^ ((-1 : ℝ) + 2 * ε))) ∧
    ((∃ C > 0, ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2 ≤
          C * (n : ℝ) ^ ((-1 : ℝ) + 2 * ε)) ↔
      (∃ C > 0, ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (fareySet n).card, |fareyDiscrepancy n k| ≤
          C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε))) := by
  have h12 : ∀ (C : ℝ), 0 < C →
      (∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε)) →
      ∃ C' > 0, ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2 ≤
          C' * (n : ℝ) ^ ((-1 : ℝ) + 2 * ε) := by
    intro C hC_pos hM
    let K : ℝ := C ^ 2 * (1 + 1 / (2 * ε)) * (1 + 1 / ((1 / 2 : ℝ) + ε)) ^ 2
    have hK_pos : 0 < K := by positivity
    refine ⟨(2 / 3 : ℝ) * K, by positivity, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h_id := franel_identity hn
    have h_bound_M : ∀ m : ℕ, |(mertens m : ℝ)| ≤ C * (m : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
      intro m
      by_cases hm0 : m = 0
      · subst hm0; simp [mertens]; positivity
      · exact hM m (by omega)
    have h_rhs_le : ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          (mertens (n / j) : ℝ) * (mertens (n / k) : ℝ) *
            ((Nat.gcd j k : ℝ) ^ 2 / ((j : ℝ) * (k : ℝ))) ≤
        K * (n : ℝ) ^ ((1 : ℝ) + 2 * ε) := by
      have h_each_jk : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc 1 n,
          (mertens (n / j) : ℝ) * (mertens (n / k) : ℝ) *
            ((Nat.gcd j k : ℝ) ^ 2 / ((j : ℝ) * (k : ℝ))) ≤
          C ^ 2 * (n : ℝ) ^ ((1 : ℝ) + 2 * ε) *
            ((Nat.gcd j k : ℝ) ^ 2 / ((j : ℝ) ^ ((3 / 2 : ℝ) + ε) * (k : ℝ) ^ ((3 / 2 : ℝ) + ε))) := by
        intro j hj k hk
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
        have hMj : |(mertens (n / j) : ℝ)| ≤ C * ((n : ℝ) / (j : ℝ)) ^ ((1 / 2 : ℝ) + ε) := by
          refine (h_bound_M (n / j)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
          rw [le_div_iff₀ hj_pos]
          exact_mod_cast Nat.div_mul_le_self n j
        have hMk : |(mertens (n / k) : ℝ)| ≤ C * ((n : ℝ) / (k : ℝ)) ^ ((1 / 2 : ℝ) + ε) := by
          refine (h_bound_M (n / k)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
          rw [le_div_iff₀ hk_pos]
          exact_mod_cast Nat.div_mul_le_self n k
        have h_prod_abs : (mertens (n / j) : ℝ) * (mertens (n / k) : ℝ) ≤
            |(mertens (n / j) : ℝ)| * |(mertens (n / k) : ℝ)| := by
          rw [← abs_mul]
          exact le_abs_self _
        have h_gcd_nn : 0 ≤ (Nat.gcd j k : ℝ) ^ 2 / ((j : ℝ) * (k : ℝ)) := by positivity
        refine (mul_le_mul_of_nonneg_right h_prod_abs h_gcd_nn).trans ?_
        have h_MM : |(mertens (n / j) : ℝ)| * |(mertens (n / k) : ℝ)| ≤
            (C * ((n : ℝ) / (j : ℝ)) ^ ((1 / 2 : ℝ) + ε)) *
              (C * ((n : ℝ) / (k : ℝ)) ^ ((1 / 2 : ℝ) + ε)) :=
          mul_le_mul hMj hMk (abs_nonneg _) (by positivity)
        refine (mul_le_mul_of_nonneg_right h_MM h_gcd_nn).trans_eq ?_
        rw [Real.div_rpow hn_pos.le hj_pos.le, Real.div_rpow hn_pos.le hk_pos.le]
        have hj_exp : (j : ℝ) ^ ((3 / 2 : ℝ) + ε) = (j : ℝ) ^ ((1 / 2 : ℝ) + ε) * (j : ℝ) := by
          rw [show (3 / 2 : ℝ) + ε = ((1 / 2 : ℝ) + ε) + 1 by ring,
            Real.rpow_add hj_pos, Real.rpow_one]
        have hk_exp : (k : ℝ) ^ ((3 / 2 : ℝ) + ε) = (k : ℝ) ^ ((1 / 2 : ℝ) + ε) * (k : ℝ) := by
          rw [show (3 / 2 : ℝ) + ε = ((1 / 2 : ℝ) + ε) + 1 by ring,
            Real.rpow_add hk_pos, Real.rpow_one]
        have hn_exp : (n : ℝ) ^ ((1 : ℝ) + 2 * ε) =
            (n : ℝ) ^ ((1 / 2 : ℝ) + ε) * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
          rw [← Real.rpow_add hn_pos]
          congr 1; ring
        rw [hj_exp, hk_exp, hn_exp]
        have hj_r_ne : (j : ℝ) ^ ((1 / 2 : ℝ) + ε) ≠ 0 := (Real.rpow_pos_of_pos hj_pos _).ne'
        have hk_r_ne : (k : ℝ) ^ ((1 / 2 : ℝ) + ε) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
        field_simp [hj_pos.ne', hk_pos.ne', hj_r_ne, hk_r_ne]
      have h_sum1 : ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
            (mertens (n / j) : ℝ) * (mertens (n / k) : ℝ) *
              ((Nat.gcd j k : ℝ) ^ 2 / ((j : ℝ) * (k : ℝ))) ≤
          C ^ 2 * (n : ℝ) ^ ((1 : ℝ) + 2 * ε) *
            ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
              ((Nat.gcd j k : ℝ) ^ 2 / ((j : ℝ) ^ ((3 / 2 : ℝ) + ε) * (k : ℝ) ^ ((3 / 2 : ℝ) + ε))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk => h_each_jk j hj k hk
      -- Bound double sum by grouping by g = gcd j k ∈ Icc 1 n
      have h_sum2 : ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
            ((Nat.gcd j k : ℝ) ^ 2 / ((j : ℝ) ^ ((3 / 2 : ℝ) + ε) * (k : ℝ) ^ ((3 / 2 : ℝ) + ε))) ≤
          (∑ g ∈ Finset.Icc 1 n, (g : ℝ) ^ (-1 - 2 * ε)) *
            (∑ j' ∈ Finset.Icc 1 n, (j' : ℝ) ^ (-(3 / 2 : ℝ) - ε)) ^ 2 := by
        rw [← Finset.sum_product']
        let f_jk : ℕ × ℕ → ℝ := fun p =>
          (Nat.gcd p.1 p.2 : ℝ) ^ 2 /
            ((p.1 : ℝ) ^ ((3 / 2 : ℝ) + ε) * (p.2 : ℝ) ^ ((3 / 2 : ℝ) + ε))
        let f_gjk : ℕ × ℕ × ℕ → ℝ := fun t =>
          (t.1 : ℝ) ^ (-1 - 2 * ε) *
            ((t.2.1 : ℝ) ^ (-(3 / 2 : ℝ) - ε) * (t.2.2 : ℝ) ^ (-(3 / 2 : ℝ) - ε))
        have h_map : ∀ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
            (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2) ∈
              Finset.Icc 1 n ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n) := by
          intro ⟨j, k⟩ hp
          simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
          have hg_pos : 0 < Nat.gcd j k := Nat.gcd_pos_of_pos_left k hp.1.1
          refine ⟨⟨hg_pos, (Nat.gcd_le_left k hp.1.1).trans hp.1.2⟩,
            ⟨Nat.div_pos (Nat.gcd_le_left k hp.1.1) hg_pos, (Nat.div_le_self j _).trans hp.1.2⟩,
            ⟨Nat.div_pos (Nat.gcd_le_right j hp.2.1) hg_pos, (Nat.div_le_self k _).trans hp.2.2⟩⟩
        have h_inj : Set.InjOn (fun p : ℕ × ℕ =>
              (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))
            (Finset.Icc 1 n ×ˢ Finset.Icc 1 n) := by
          intro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ heq
          have hg : Nat.gcd j₁ k₁ = Nat.gcd j₂ k₂ := congr_arg Prod.fst heq
          have hj : j₁ / Nat.gcd j₁ k₁ = j₂ / Nat.gcd j₂ k₂ :=
            congr_arg (fun t => t.2.1) heq
          have hk : k₁ / Nat.gcd j₁ k₁ = k₂ / Nat.gcd j₂ k₂ :=
            congr_arg (fun t => t.2.2) heq
          have h1 : j₁ = Nat.gcd j₁ k₁ * (j₁ / Nat.gcd j₁ k₁) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left j₁ k₁)).symm
          have h2 : j₂ = Nat.gcd j₂ k₂ * (j₂ / Nat.gcd j₂ k₂) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left j₂ k₂)).symm
          have h3 : k₁ = Nat.gcd j₁ k₁ * (k₁ / Nat.gcd j₁ k₁) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right j₁ k₁)).symm
          have h4 : k₂ = Nat.gcd j₂ k₂ * (k₂ / Nat.gcd j₂ k₂) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right j₂ k₂)).symm
          rw [← hg] at hj hk h2 h4
          ext <;> dsimp
          · rw [h1, h2, hj]
          · rw [h3, h4, hk]
        have h_eq_term : ∀ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
            f_jk p = f_gjk (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2) := by
          intro ⟨j, k⟩ hp
          simp only [Finset.mem_product, Finset.mem_Icc] at hp
          have hg_pos : 0 < Nat.gcd j k := Nat.gcd_pos_of_pos_left k hp.1.1
          have hg_r : (0 : ℝ) < Nat.gcd j k := by exact_mod_cast hg_pos
          have hj'_pos : (0 : ℝ) < ((j / Nat.gcd j k : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_pos (Nat.gcd_le_left k hp.1.1) hg_pos
          have hk'_pos : (0 : ℝ) < ((k / Nat.gcd j k : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_pos (Nat.gcd_le_right j hp.2.1) hg_pos
          have hj_eq : (j : ℝ) = (Nat.gcd j k : ℝ) * ((j / Nat.gcd j k : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left j k)).symm
          have hk_eq : (k : ℝ) = (Nat.gcd j k : ℝ) * ((k / Nat.gcd j k : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right j k)).symm
          dsimp [f_jk, f_gjk]
          rw [hj_eq, hk_eq, Real.mul_rpow hg_r.le hj'_pos.le,
            Real.mul_rpow hg_r.le hk'_pos.le,
            show -(3 / 2 : ℝ) - ε = -((3 / 2 : ℝ) + ε) by ring,
            Real.rpow_neg hj'_pos.le, Real.rpow_neg hk'_pos.le]
          have h_g_exp : (Nat.gcd j k : ℝ) ^ (-1 - 2 * ε) =
              (Nat.gcd j k : ℝ) ^ 2 /
                ((Nat.gcd j k : ℝ) ^ ((3 / 2 : ℝ) + ε) * (Nat.gcd j k : ℝ) ^ ((3 / 2 : ℝ) + ε)) := by
            rw [← Real.rpow_add hg_r, ← Real.rpow_natCast (Nat.gcd j k : ℝ) 2,
              ← Real.rpow_sub hg_r]
            congr 1; ring
          rw [h_g_exp]
          have h_g_ne : (Nat.gcd j k : ℝ) ^ ((3 / 2 : ℝ) + ε) ≠ 0 :=
            (Real.rpow_pos_of_pos hg_r _).ne'
          field_simp [h_g_ne, (Real.rpow_pos_of_pos hj'_pos _).ne',
            (Real.rpow_pos_of_pos hk'_pos _).ne']
        have h_sum_sub : ∑ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n, f_jk p =
            ∑ t ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image
              (fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)),
              f_gjk t := by
          rw [Finset.sum_image (by simpa [Finset.coe_product] using h_inj)]
          exact Finset.sum_congr rfl h_eq_term
        rw [h_sum_sub]
        have h_sub_le : ∑ t ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image
              (fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)),
              f_gjk t ≤
            ∑ t ∈ Finset.Icc 1 n ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n), f_gjk t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro t ht
            rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
            exact h_map p hp
          · intro t _ _
            dsimp [f_gjk]
            positivity
        refine h_sub_le.trans_eq ?_
        rw [Finset.sum_product]
        simp_rw [Finset.sum_product, f_gjk, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      have h_g_bd := sum_rpow_neg_one_sub_le (by linarith : 0 < 2 * ε) n hn
      have h_j_bd := sum_rpow_neg_one_sub_le (by linarith : 0 < (1 / 2 : ℝ) + ε) n hn
      have h_j_eq : ∑ j' ∈ Finset.Icc 1 n, (j' : ℝ) ^ (-(3 / 2 : ℝ) - ε) =
          ∑ j' ∈ Finset.Icc 1 n, (j' : ℝ) ^ (-1 - ((1 / 2 : ℝ) + ε)) := by
        refine Finset.sum_congr rfl fun j' _ => by congr 1; ring
      rw [h_j_eq] at h_sum2
      have h_sum2' : ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
            ((Nat.gcd j k : ℝ) ^ 2 / ((j : ℝ) ^ ((3 / 2 : ℝ) + ε) * (k : ℝ) ^ ((3 / 2 : ℝ) + ε))) ≤
          (1 + 1 / (2 * ε)) * (1 + 1 / ((1 / 2 : ℝ) + ε)) ^ 2 := by
        refine h_sum2.trans ?_
        exact mul_le_mul h_g_bd (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (Nat.cast_nonneg _) _) h_j_bd 2) (sq_nonneg _) (by positivity)
      refine h_sum1.trans ?_
      refine (mul_le_mul_of_nonneg_left h_sum2' (by positivity)).trans_eq ?_
      dsimp [K]
      ring
    rw [← h_id] at h_rhs_le
    have h_N_lb := fareySet_card_lower_bound hn
    have h_sum_sq_nn : 0 ≤ ∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h_12N : (3 / 2 : ℝ) * (n : ℝ) ^ 2 *
          ∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2 ≤
        12 * ((fareySet n).card : ℝ) *
          ∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2 + 1 := by
      have h1 : (3 / 2 : ℝ) * (n : ℝ) ^ 2 ≤ 12 * ((fareySet n).card : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 h_sum_sq_nn
      linarith
    have h_le_K : (3 / 2 : ℝ) * (n : ℝ) ^ 2 *
          ∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2 ≤
        K * (n : ℝ) ^ ((1 : ℝ) + 2 * ε) := h_12N.trans h_rhs_le
    have hn2_pos : 0 < (3 / 2 : ℝ) * (n : ℝ) ^ 2 := by positivity
    rw [← le_div_iff₀' hn2_pos] at h_le_K
    refine h_le_K.trans_eq ?_
    have h_exp : (n : ℝ) ^ ((1 : ℝ) + 2 * ε) / (n : ℝ) ^ 2 = (n : ℝ) ^ ((-1 : ℝ) + 2 * ε) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
      congr 1; ring
    field_simp [hn_pos.ne']
    rw [← h_exp]
    field_simp [hn_pos.ne']
  have h23 : ∀ (C : ℝ), 0 < C →
      (∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2 ≤
          C * (n : ℝ) ^ ((-1 : ℝ) + 2 * ε)) →
      ∃ C' > 0, ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (fareySet n).card, |fareyDiscrepancy n k| ≤
          C' * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
    intro C hC_pos hL2
    refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC_pos, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    refine (Real.le_sqrt_of_sq_le (y := C * ((n : ℝ) ^ ((1 / 2 : ℝ) + ε)) ^ 2) ?_).trans_eq ?_
    · have h_cs := sq_sum_le_card_mul_sum_sq (s := Finset.range (fareySet n).card)
        (f := fun k => |fareyDiscrepancy n k|)
      simp only [Finset.card_range, sq_abs] at h_cs
      have hN_le : ((fareySet n).card : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast fareySet_card_le_sq n
      have h_l2 := hL2 n hn
      have h_prod : ((fareySet n).card : ℝ) *
            ∑ k ∈ Finset.range (fareySet n).card, fareyDiscrepancy n k ^ 2 ≤
          (n : ℝ) ^ 2 * (C * (n : ℝ) ^ ((-1 : ℝ) + 2 * ε)) :=
        mul_le_mul hN_le h_l2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      refine h_cs.trans (h_prod.trans_eq ?_)
      have h_exp : (n : ℝ) ^ 2 * (n : ℝ) ^ ((-1 : ℝ) + 2 * ε) =
          ((n : ℝ) ^ ((1 / 2 : ℝ) + ε)) ^ 2 := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos,
          ← Real.rpow_natCast ((n : ℝ) ^ ((1 / 2 : ℝ) + ε)) 2, ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      calc (n : ℝ) ^ 2 * (C * (n : ℝ) ^ ((-1 : ℝ) + 2 * ε))
        _ = C * ((n : ℝ) ^ 2 * (n : ℝ) ^ ((-1 : ℝ) + 2 * ε)) := by ring
        _ = C * ((n : ℝ) ^ ((1 / 2 : ℝ) + ε)) ^ 2 := by rw [h_exp]
    · rw [Real.sqrt_mul hC_pos.le, Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]
  have h31 : ∀ (C : ℝ), 0 < C →
      (∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (fareySet n).card, |fareyDiscrepancy n k| ≤
          C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε)) →
      ∃ C' > 0, ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C' * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
    intro C hC_pos hL1
    refine ⟨max 1 (2 * Real.pi * C), by positivity, fun n hn => ?_⟩
    by_cases hn2 : 2 ≤ n
    · refine (landau_l1_ineq hn2).trans ?_
      refine (mul_le_mul_of_nonneg_left (hL1 n hn) (by positivity)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hn1 : n = 1 := by omega
      subst hn1
      have hM1 : |(mertens 1 : ℝ)| = 1 := by simp [mertens]
      rw [hM1, Nat.cast_one, Real.one_rpow, mul_one]
      exact le_max_left _ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨C, hC, hM⟩; exact h12 C hC hM
  · rintro ⟨C, hC, hL2⟩
    obtain ⟨C₁, hC₁, hL1⟩ := h23 C hC hL2
    exact h31 C₁ hC₁ hL1
  · rintro ⟨C, hC, hL2⟩; exact h23 C hC hL2
  · rintro ⟨C, hC, hL1⟩
    obtain ⟨C₁, hC₁, hM⟩ := h31 C hC hL1
    exact h12 C₁ hC₁ hM

end

end FranelLandau
