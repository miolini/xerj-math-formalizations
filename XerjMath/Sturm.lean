module

public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Analysis.Polynomial.CauchyIndex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.List.SignVariations
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Polynomial.Order
import Mathlib.Tactic.Linarith

/-!
# Sturm's theorem and the Sturm–Tarski theorem

This file proves Sturm's theorem (`Q1632301` in the Xerj Math observatory) and the
Sturm–Tarski theorem for real polynomials using Mathlib's `Polynomial.sturmSeq`,
`List.signVariations`, and `RatFunc.cauchyIndex`.

Main results:

* `Polynomial.cauchyIndex_eq_sub_signVariations_sturmSeq`: for any `p q : ℝ[X]` and `a ≤ b`
  with `p.eval a ≠ 0` and `p.eval b ≠ 0`,
  `RatFunc.cauchyIndex (q.toRatFunc / p.toRatFunc) a b = V(p, q, a) - V(p, q, b)`, where
  `V(p, q, x) = ((sturmSeq p q).map (eval x)).signVariations`.
* `Polynomial.sturm_tarski`: the **Sturm–Tarski theorem** on `(a, b)`.
* `Polynomial.sturm_card_roots_Ioc`: **Sturm's theorem** — for any `p : ℝ[X]` and `a ≤ b`
  with `p.eval a ≠ 0` and `p.eval b ≠ 0`, the number of distinct real roots of `p` in
  `Set.Ioc a b` equals
  `((sturmSeq p (derivative p)).map (eval a)).signVariations -`
  `((sturmSeq p (derivative p)).map (eval b)).signVariations`.
* `Polynomial.sturm_card_roots_Ioo`: **Sturm's theorem** on `Set.Ioo a b`.
-/

open Polynomial Set SignType

namespace Sturm

private lemma two_mul_sign_ne_ite {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    2 * (if sign u = sign v then (0 : ℤ) else 1) = 1 - (sign (u * v) : ℤ) := by
  have hu' : sign u ≠ 0 := by rwa [ne_eq, sign_eq_zero_iff]
  have hv' : sign v ≠ 0 := by rwa [ne_eq, sign_eq_zero_iff]
  rw [sign_mul]
  cases hsu : sign u <;> cases hsv : sign v <;> simp_all

private lemma cauchyIndex_eq_sub_signVariations_of_forall_ne_zero {p q : ℝ[X]} {a b : ℝ}
    (hab : a ≤ b) (h : ∀ s ∈ sturmSeq p q, s.eval a ≠ 0 ∧ s.eval b ≠ 0) :
    RatFunc.cauchyIndex (q.toRatFunc / p.toRatFunc) a b =
      (((sturmSeq p q).map (eval a)).signVariations : ℤ) -
        (((sturmSeq p q).map (eval b)).signVariations : ℤ) := by
  induction p, q using sturmSeq.induct with
  | case1 q =>
    simp [sturmSeq_zero_left]
  | case2 p q hp ih =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp [sturmSeq_zero_right, hp]
    · have hp_mem : p ∈ sturmSeq p q := mem_sturmSeq_self hp
      have hq_mem : q ∈ sturmSeq p q := by
        rw [sturmSeq_cons hp]
        exact List.mem_cons_of_mem _ (mem_sturmSeq_self hq)
      have hpa : p.eval a ≠ 0 := (h p hp_mem).1
      have hpb : p.eval b ≠ 0 := (h p hp_mem).2
      have hqa : q.eval a ≠ 0 := (h q hq_mem).1
      have hqb : q.eval b ≠ 0 := (h q hq_mem).2
      have htail : ∀ s ∈ sturmSeq q (-p % q), s.eval a ≠ 0 ∧ s.eval b ≠ 0 := fun s hs =>
        h s (by rw [sturmSeq_cons hp]; exact List.mem_cons_of_mem _ hs)
      have hih := ih htail
      have hmod : RatFunc.cauchyIndex ((-p % q).toRatFunc / q.toRatFunc) a b =
          -RatFunc.cauchyIndex (p.toRatFunc / q.toRatFunc) a b := by
        have h1 := congr_fun (congr_fun (RatFunc.cauchyIndex_div_mod q (-p)) a) b
        rw [← h1]
        have h2 : (-p).toRatFunc / q.toRatFunc = -(p.toRatFunc / q.toRatFunc) := by
          simp [Polynomial.toRatFunc, neg_div]
        rw [h2, RatFunc.cauchyIndex_neg, Pi.neg_apply, Pi.neg_apply]
      have htwo := RatFunc.two_mul_cauchyIndex_div_add_cauchyIndex_div hab hpa hqa hpb hqb
      have hstep : ∀ x : ℝ, p.eval x ≠ 0 → q.eval x ≠ 0 →
          (((sturmSeq p q).map (eval x)).signVariations : ℤ) =
            (((sturmSeq q (-p % q)).map (eval x)).signVariations : ℤ) +
              (if sign (p.eval x) = sign (q.eval x) then 0 else 1) := by
        intro x hpx hqx
        rw [sturmSeq_cons hp, sturmSeq_cons hq, List.map_cons, List.map_cons]
        rw [List.signVariations_cons_cons_of_ne_zero _ hpx hqx]
        push_cast
        rfl
      have hVa := hstep a hpa hqa
      have hVb := hstep b hpb hqb
      have hta := two_mul_sign_ne_ite hpa hqa
      have htb := two_mul_sign_ne_ite hpb hqb
      rw [eval_mul, eval_mul] at htwo
      linarith

private lemma signVariations_sturmSeq_eq_of_no_roots {p q : ℝ[X]} {x y : ℝ}
    (hxy : x ≠ y) (hpx : p.eval x ≠ 0)
    (hno : ∀ s ∈ sturmSeq p q, ∀ t ∈ uIcc x y, t ≠ x → s.eval t ≠ 0) :
    ((sturmSeq p q).map (eval y)).signVariations =
      ((sturmSeq p q).map (eval x)).signVariations := by
  induction hn : (sturmSeq p q).length using Nat.strong_induction_on generalizing p q with
  | _ n ih =>
    rcases eq_or_ne p 0 with rfl | hp
    · simp [sturmSeq_zero_left]
    rcases eq_or_ne q 0 with rfl | hq
    · simp [sturmSeq_zero_right, hp]
    have hp_mem : p ∈ sturmSeq p q := mem_sturmSeq_self hp
    have hq_mem : q ∈ sturmSeq p q := by
      rw [sturmSeq_cons hp]
      exact List.mem_cons_of_mem _ (mem_sturmSeq_self hq)
    have hpy : p.eval y ≠ 0 := hno p hp_mem y right_mem_uIcc hxy.symm
    have hqy : q.eval y ≠ 0 := hno q hq_mem y right_mem_uIcc hxy.symm
    have hsign_p : sign (p.eval y) = sign (p.eval x) := by
      refine (sign_eval_eq_of_forall_ne_zero fun t ht => ?_).symm
      by_cases htx : t = x
      · rwa [htx, IsRoot.def]
      · exact hno p hp_mem t ht htx
    by_cases hqx : q.eval x = 0
    · set r : ℝ[X] := -p % q
      have hrx : r.eval x = -p.eval x := by
        have hdiv := congrArg (eval x) (EuclideanDomain.mod_add_div' (-p) q)
        simp only [eval_add, eval_mul, eval_neg, hqx, mul_zero, add_zero] at hdiv
        exact hdiv
      have hrx_ne : r.eval x ≠ 0 := by
        rw [hrx]
        exact neg_ne_zero.mpr hpx
      have hr : r ≠ 0 := by
        intro hr0
        rw [hr0, eval_zero] at hrx_ne
        exact hrx_ne rfl
      have hr_mem : r ∈ sturmSeq p q := by
        rw [sturmSeq_cons hp, sturmSeq_cons hq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_sturmSeq_self hr))
      have hry : r.eval y ≠ 0 := hno r hr_mem y right_mem_uIcc hxy.symm
      have hsign_r : sign (r.eval y) = sign (r.eval x) := by
        refine (sign_eval_eq_of_forall_ne_zero fun t ht => ?_).symm
        by_cases htx : t = x
        · rwa [htx, IsRoot.def]
        · exact hno r hr_mem t ht htx
      have hlen : (sturmSeq r (-q % r)).length < n := by
        rw [← hn, sturmSeq_cons hp, sturmSeq_cons hq]
        change (r.sturmSeq (-q % r)).length < (p :: q :: r.sturmSeq (-q % r)).length
        simp
      have hno_r : ∀ s ∈ sturmSeq r (-q % r), ∀ t ∈ uIcc x y, t ≠ x → s.eval t ≠ 0 := fun s hs =>
        hno s (by rw [sturmSeq_cons hp, sturmSeq_cons hq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
      have hih := ih _ hlen hrx_ne hno_r rfl
      have htail_eq : ((sturmSeq r (-q % r)).map (eval y)).signVariations =
          ((sturmSeq r (-q % r)).map (eval x)).signVariations := hih
      rw [sturmSeq_cons hr] at htail_eq
      simp only [List.map_cons] at htail_eq
      rw [sturmSeq_cons hp, sturmSeq_cons hq]
      change ((p :: q :: r.sturmSeq (-q % r)).map (eval y)).signVariations =
        ((p :: q :: r.sturmSeq (-q % r)).map (eval x)).signVariations
      rw [sturmSeq_cons hr]
      simp only [List.map_cons]
      rw [hqx, List.signVariations_cons_zero_cons,
        List.signVariations_cons_cons_of_ne_zero _ hpx hrx_ne,
        List.signVariations_cons_cons_of_ne_zero _ hpy hqy,
        List.signVariations_cons_cons_of_ne_zero _ hqy hry, htail_eq]
      have hsp : sign (p.eval x) ≠ 0 := by rwa [ne_eq, sign_eq_zero_iff]
      have hsq : sign (q.eval y) ≠ 0 := by rwa [ne_eq, sign_eq_zero_iff]
      have hsr : sign (r.eval x) = -sign (p.eval x) := by
        rw [hrx, show -(p.eval x) = (-1 : ℝ) * p.eval x by ring, sign_mul]
        simp
      rw [hsign_p, hsign_r, hsr]
      cases h1 : sign (p.eval x) <;> cases h2 : sign (q.eval y) <;> simp_all
    · have hsign_q : sign (q.eval y) = sign (q.eval x) := by
        refine (sign_eval_eq_of_forall_ne_zero fun t ht => ?_).symm
        by_cases htx : t = x
        · rwa [htx, IsRoot.def]
        · exact hno q hq_mem t ht htx
      have hlen : (sturmSeq q (-p % q)).length < n := by
        rw [← hn, sturmSeq_cons hp]
        simp
      have hno_q : ∀ s ∈ sturmSeq q (-p % q), ∀ t ∈ uIcc x y, t ≠ x → s.eval t ≠ 0 := fun s hs =>
        hno s (by rw [sturmSeq_cons hp]; exact List.mem_cons_of_mem _ hs)
      have hih := ih _ hlen hqx hno_q rfl
      rw [sturmSeq_cons hp, sturmSeq_cons hq]
      simp only [List.map_cons]
      rw [List.signVariations_cons_cons_of_ne_zero _ hpx hqx,
        List.signVariations_cons_cons_of_ne_zero _ hpy hqy]
      rw [sturmSeq_cons hq] at hih
      simp only [List.map_cons] at hih
      rw [hih, hsign_p, hsign_q]

private lemma exists_right_no_roots (L : List ℝ[X]) (hL : ∀ s ∈ L, s ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ a' ∈ Ioo a b, ∀ s ∈ L, ∀ t ∈ Ioc a a', s.eval t ≠ 0 := by
  let S : Finset ℝ := (L.flatMap (fun s => s.roots.toFinset.toList)).toFinset.filter (fun r => a < r)
  by_cases hS : S.Nonempty
  · set m := S.min' hS
    have hm_mem : m ∈ S := S.min'_mem hS
    have hm_gt : a < m := (Finset.mem_filter.mp hm_mem).2
    refine ⟨(a + min m b) / 2, ⟨by linarith [lt_min hm_gt hab], by linarith [min_le_right m b, lt_min hm_gt hab]⟩, ?_⟩
    intro s hs t ht heval
    have ht_gt : a < t := ht.1
    have ht_lt : t < m := by linarith [ht.2, min_le_left m b, lt_min hm_gt hab]
    have ht_mem : t ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨?_, ht_gt⟩
      rw [List.mem_toFinset, List.mem_flatMap]
      refine ⟨s, hs, ?_⟩
      rw [Finset.mem_toList, Multiset.mem_toFinset, mem_roots (hL s hs)]
      exact heval
    exact not_lt_of_ge (S.min'_le t ht_mem) ht_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    intro s hs t ht heval
    have ht_mem : t ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨?_, ht.1⟩
      rw [List.mem_toFinset, List.mem_flatMap]
      refine ⟨s, hs, ?_⟩
      rw [Finset.mem_toList, Multiset.mem_toFinset, mem_roots (hL s hs)]
      exact heval
    rw [hS] at ht_mem
    exact Finset.notMem_empty t ht_mem

private lemma exists_left_no_roots (L : List ℝ[X]) (hL : ∀ s ∈ L, s ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ b' ∈ Ioo a b, ∀ s ∈ L, ∀ t ∈ Ico b' b, s.eval t ≠ 0 := by
  let S : Finset ℝ := (L.flatMap (fun s => s.roots.toFinset.toList)).toFinset.filter (fun r => r < b)
  by_cases hS : S.Nonempty
  · set m := S.max' hS
    have hm_mem : m ∈ S := S.max'_mem hS
    have hm_lt : m < b := (Finset.mem_filter.mp hm_mem).2
    refine ⟨(max m a + b) / 2, ⟨by linarith [le_max_right m a, max_lt hm_lt hab], by linarith [max_lt hm_lt hab]⟩, ?_⟩
    intro s hs t ht heval
    have ht_lt : t < b := ht.2
    have ht_gt : m < t := by linarith [ht.1, le_max_left m a, max_lt hm_lt hab]
    have ht_mem : t ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨?_, ht_lt⟩
      rw [List.mem_toFinset, List.mem_flatMap]
      refine ⟨s, hs, ?_⟩
      rw [Finset.mem_toList, Multiset.mem_toFinset, mem_roots (hL s hs)]
      exact heval
    exact not_lt_of_ge (S.le_max' t ht_mem) ht_gt
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    intro s hs t ht heval
    have ht_mem : t ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨?_, ht.2⟩
      rw [List.mem_toFinset, List.mem_flatMap]
      refine ⟨s, hs, ?_⟩
      rw [Finset.mem_toList, Multiset.mem_toFinset, mem_roots (hL s hs)]
      exact heval
    rw [hS] at ht_mem
    exact Finset.notMem_empty t ht_mem

end Sturm

public section

namespace Polynomial

/-- For any real polynomials `p, q` and `a ≤ b` with `p.eval a ≠ 0` and `p.eval b ≠ 0`,
the Cauchy index of `q / p` on `(a, b)` equals the loss of sign variations of the Sturm
sequence `Polynomial.sturmSeq p q` from `a` to `b`. -/
theorem cauchyIndex_eq_sub_signVariations_sturmSeq {p q : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hpa : p.eval a ≠ 0) (hpb : p.eval b ≠ 0) :
    RatFunc.cauchyIndex (q.toRatFunc / p.toRatFunc) a b =
      (((sturmSeq p q).map (eval a)).signVariations : ℤ) -
        (((sturmSeq p q).map (eval b)).signVariations : ℤ) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rw [RatFunc.cauchyIndex_eq_zero_of_le _ le_rfl, sub_self]
  have hp : p ≠ 0 := by rintro rfl; simp at hpa
  have hne : ∀ s ∈ sturmSeq p q, s ≠ 0 := fun _ hs => ne_zero_of_mem_sturmSeq hs
  obtain ⟨a', ha', hno_a⟩ := Sturm.exists_right_no_roots (sturmSeq p q) hne hab'
  obtain ⟨b', hb', hno_b⟩ := Sturm.exists_left_no_roots (sturmSeq p q) hne ha'.2
  have hVa : ((sturmSeq p q).map (eval a')).signVariations =
      ((sturmSeq p q).map (eval a)).signVariations := by
    refine Sturm.signVariations_sturmSeq_eq_of_no_roots ha'.1.ne hpa fun s hs t ht hta => ?_
    rw [uIcc_of_le ha'.1.le] at ht
    exact hno_a s hs t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩
  have hVb : ((sturmSeq p q).map (eval b')).signVariations =
      ((sturmSeq p q).map (eval b)).signVariations := by
    refine Sturm.signVariations_sturmSeq_eq_of_no_roots hb'.2.ne' hpb fun s hs t ht htb => ?_
    rw [uIcc_comm, uIcc_of_le hb'.2.le] at ht
    exact hno_b s hs t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  have hci : RatFunc.cauchyIndex (q.toRatFunc / p.toRatFunc) a b =
      RatFunc.cauchyIndex (q.toRatFunc / p.toRatFunc) a' b' := by
    refine RatFunc.cauchyIndex_congr_of_eval_denom_ne_zero ?_ ?_ ?_
    · exact Ioo_subset_Ioo ha'.1.le hb'.2.le
    · intro x hx h0
      exact hno_a p (mem_sturmSeq_self hp) x hx
        (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd q p) h0)
    · intro x hx h0
      exact hno_b p (mem_sturmSeq_self hp) x hx
        (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd q p) h0)
  have hmid : ∀ s ∈ sturmSeq p q, s.eval a' ≠ 0 ∧ s.eval b' ≠ 0 := fun s hs =>
    ⟨hno_a s hs a' ⟨ha'.1, le_rfl⟩, hno_b s hs b' ⟨le_rfl, hb'.2⟩⟩
  rw [hci, ← hVa, ← hVb]
  exact Sturm.cauchyIndex_eq_sub_signVariations_of_forall_ne_zero hb'.1.le hmid

/-- **Sturm–Tarski theorem**: for any real polynomials `p, q` and `a ≤ b` with `p.eval a ≠ 0`
and `p.eval b ≠ 0`, the Tarski query `∑ x ∈ p.roots.toFinset with x ∈ Ioo a b, sign (q.eval x)`
equals the loss of sign variations of `sturmSeq p (derivative p * q)` from `a` to `b`. -/
theorem sturm_tarski {p q : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hpa : p.eval a ≠ 0) (hpb : p.eval b ≠ 0) :
    ∑ x ∈ p.roots.toFinset with x ∈ Ioo a b, (sign (q.eval x) : ℤ) =
      (((sturmSeq p (derivative p * q)).map (eval a)).signVariations : ℤ) -
        (((sturmSeq p (derivative p * q)).map (eval b)).signVariations : ℤ) := by
  rw [RatFunc.sum_sign_eval_eq_cauchyIndex]
  exact cauchyIndex_eq_sub_signVariations_sturmSeq hab hpa hpb

/-- **Sturm's theorem** (open interval `(a, b)` form): for any real polynomial `p` and `a ≤ b`
with `p.eval a ≠ 0` and `p.eval b ≠ 0`, the number of distinct real roots of `p` in `Set.Ioo a b`
equals the difference in sign variations of `Polynomial.sturmSeq p (derivative p)` at `a` and `b`. -/
theorem sturm_card_roots_Ioo {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hpa : p.eval a ≠ 0) (hpb : p.eval b ≠ 0) :
    (p.roots.toFinset.filter (· ∈ Ioo a b)).card =
      ((sturmSeq p (derivative p)).map (eval a)).signVariations -
        ((sturmSeq p (derivative p)).map (eval b)).signVariations := by
  have h := sturm_tarski (q := 1) hab hpa hpb
  simp only [mul_one, eval_one, sign_one, coe_one, Finset.sum_const, nsmul_eq_mul] at h
  omega

/-- **Sturm's theorem** (half-open interval `(a, b]` form): for any real polynomial `p` and
`a ≤ b` with `p.eval a ≠ 0` and `p.eval b ≠ 0`, the number of distinct real roots of `p` in
`Set.Ioc a b` equals the difference in sign variations of `Polynomial.sturmSeq p (derivative p)`
at `a` and `b`. -/
theorem sturm_card_roots_Ioc {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hpa : p.eval a ≠ 0) (hpb : p.eval b ≠ 0) :
    (p.roots.toFinset.filter (· ∈ Ioc a b)).card =
      ((sturmSeq p (derivative p)).map (eval a)).signVariations -
        ((sturmSeq p (derivative p)).map (eval b)).signVariations := by
  have hp : p ≠ 0 := by rintro rfl; simp at hpa
  have hfilter : p.roots.toFinset.filter (· ∈ Ioc a b) = p.roots.toFinset.filter (· ∈ Ioo a b) := by
    ext x
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨hx0, hax, hxb⟩
      refine ⟨hx0, hax, lt_of_le_of_ne hxb ?_⟩
      rintro rfl
      exact hpb hx0
    · rintro ⟨hx0, hax, hxb⟩
      exact ⟨hx0, hax, hxb.le⟩
  rw [hfilter]
  exact sturm_card_roots_Ioo hab hpa hpb

end Polynomial

end
