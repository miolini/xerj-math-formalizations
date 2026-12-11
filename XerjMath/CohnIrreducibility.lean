module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cohn's irreducibility criterion

This file proves Cohn's irreducibility criterion (`Q2269888` in the Xerj Math observatory)
and its generalization to arbitrary bases `b ≥ 3`:

* `Polynomial.irreducible_of_eval_prime_of_coeff_le`: if `b ≥ 3`, `f : ℤ[X]` satisfies
  `0 ≤ f.coeff i ≤ (b - 1) * (b - 2)` for all `i`, and `(f.eval b).natAbs` is prime, then
  `Irreducible f`.
* `Polynomial.irreducible_of_digits_eval_prime`: if `b ≥ 3`, `f : ℤ[X]` has base-`b` digit
  coefficients `0 ≤ f.coeff i ≤ b - 1`, and `(f.eval b).natAbs` is prime, then `Irreducible f`.
* `Polynomial.cohn_irreducible`: **Cohn's irreducibility criterion** — if `f : ℤ[X]` has
  decimal digit coefficients `0 ≤ f.coeff i ≤ 9` and `(f.eval 10).natAbs` is prime, then
  `Irreducible f`.
* `Polynomial.cohn_irreducible_of_prime_eval`: **Cohn's irreducibility criterion** stated
  with `f.eval 10 = (p : ℤ)` for a prime `p : ℕ`.
-/

open Polynomial

namespace CohnIrreducibility

private lemma one_lt_norm_sub_of_isRoot {b : ℤ} (hb : 3 ≤ b) {f : ℤ[X]} (hf : f ≠ 0)
    (hcoeff : ∀ i, 0 ≤ f.coeff i ∧ f.coeff i ≤ (b - 1) * (b - 2))
    {z : ℂ} (hz : (f.map (Int.castRingHom ℂ)).IsRoot z) :
    1 < ‖(b : ℂ) - z‖ := by
  by_contra hle
  push Not at hle
  have hbR : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hz_re : (b : ℝ) - 1 ≤ z.re := by
    have h1 : ((b : ℂ) - z).re ≤ ‖(b : ℂ) - z‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.intCast_re] at h1
    linarith
  have hz_norm : (b : ℝ) - 1 ≤ ‖z‖ := le_trans hz_re (Complex.re_le_norm z)
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm
    linarith
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  set n := f.natDegree
  have hlead_pos : (1 : ℝ) ≤ (f.coeff n : ℝ) := by
    have hne : f.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hnn : 0 ≤ f.coeff n := (hcoeff n).1
    have h1 : (1 : ℤ) ≤ f.coeff n := by omega
    exact_mod_cast h1
  have heval0 : ∑ i ∈ Finset.range (n + 1), (f.coeff i : ℂ) * z ^ i = 0 := by
    rw [IsRoot.def, eval_map, eval₂_eq_sum_range] at hz
    simpa [n] using hz
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · rw [Finset.sum_range_one, pow_zero, mul_one] at heval0
      have hre := congrArg Complex.re heval0
      simp only [Complex.intCast_re, Complex.zero_re] at hre
      linarith
    · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one] at heval0
      have hre := congrArg Complex.re heval0
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        zero_mul, sub_zero, Complex.zero_re] at hre
      have h0 : (0 : ℝ) ≤ (f.coeff 0 : ℝ) := by exact_mod_cast (hcoeff 0).1
      nlinarith
  · have hdiv : ∑ i ∈ Finset.range (n + 1), (f.coeff i : ℂ) * z⁻¹ ^ (n - i) = 0 := by
      have hmul := congrArg (· * z⁻¹ ^ n) heval0
      rw [zero_mul, Finset.sum_mul] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hi_le : i ≤ n := Nat.le_of_lt_succ hi
      have hpow : z ^ i * z⁻¹ ^ n = z⁻¹ ^ (n - i) := by
        rw [inv_pow, inv_pow]
        conv_lhs => rw [show n = i + (n - i) by omega]
        rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hz_ne), one_mul]
      rw [mul_assoc, hpow]
    have hsplit : (f.coeff n : ℂ) + (f.coeff (n - 1) : ℂ) * z⁻¹ +
        ∑ i ∈ Finset.range (n - 1), (f.coeff i : ℂ) * z⁻¹ ^ (n - i) = 0 := by
      have hn1 : n = (n - 1) + 1 := by omega
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hdiv
      conv_lhs at hdiv => rw [hn1, Finset.sum_range_succ]
      rw [← hn1, show n - (n - 1) = 1 by omega, pow_one] at hdiv
      rw [← hdiv]
      ring
    have hre := congrArg Complex.re hsplit
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
      zero_mul, sub_zero, Complex.zero_re] at hre
    have hzinv_re : 0 ≤ z⁻¹.re := by
      rw [Complex.inv_re]
      exact div_nonneg (by linarith) (Complex.normSq_nonneg z)
    have hc_n1 : (0 : ℝ) ≤ (f.coeff (n - 1) : ℝ) := by exact_mod_cast (hcoeff (n - 1)).1
    have hterm_n1 : 0 ≤ (f.coeff (n - 1) : ℝ) * z⁻¹.re := mul_nonneg hc_n1 hzinv_re
    have hsum_re : (∑ i ∈ Finset.range (n - 1), (f.coeff i : ℂ) * z⁻¹ ^ (n - i)).re =
        ∑ i ∈ Finset.range (n - 1), (f.coeff i : ℝ) * (z⁻¹ ^ (n - i)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.mul_re]
    rw [hsum_re] at hre
    set M : ℝ := ((b : ℝ) - 1) * ((b : ℝ) - 2)
    have hM_pos : 0 < M := mul_pos (by linarith) (by linarith)
    set r : ℝ := ‖z‖⁻¹
    have hr_pos : 0 < r := inv_pos.mpr hz_norm_pos
    have hr_le : r ≤ ((b : ℝ) - 1)⁻¹ := inv_anti₀ (by linarith) hz_norm
    have hr_lt_one : r < 1 := by
      have h1 : ((b : ℝ) - 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      linarith
    have hsum_bound :
        -(∑ i ∈ Finset.range (n - 1), (f.coeff i : ℝ) * (z⁻¹ ^ (n - i)).re) ≤
          M * ∑ i ∈ Finset.range (n - 1), r ^ (n - i) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hci_nn : (0 : ℝ) ≤ (f.coeff i : ℝ) := by exact_mod_cast (hcoeff i).1
      have hci_le : (f.coeff i : ℝ) ≤ M := by
        dsimp only [M]
        exact_mod_cast (hcoeff i).2
      have hre_le : -((z⁻¹ ^ (n - i)).re) ≤ r ^ (n - i) := by
        have h1 : -((z⁻¹ ^ (n - i)).re) ≤ ‖z⁻¹ ^ (n - i)‖ :=
          le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
        rw [norm_pow, norm_inv] at h1
        exact h1
      calc
        -((f.coeff i : ℝ) * (z⁻¹ ^ (n - i)).re)
          = (f.coeff i : ℝ) * -((z⁻¹ ^ (n - i)).re) := by ring
        _ ≤ (f.coeff i : ℝ) * r ^ (n - i) := mul_le_mul_of_nonneg_left hre_le hci_nn
        _ ≤ M * r ^ (n - i) := mul_le_mul_of_nonneg_right hci_le (pow_nonneg hr_pos.le _)
    have hgeom : ∑ i ∈ Finset.range (n - 1), r ^ (n - i) =
        r ^ 2 * ∑ j ∈ Finset.range (n - 1), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => n - 2 - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        refine ⟨n - 2 - j, ?_, ?_⟩
        · simp only [Finset.mem_range] at hj ⊢
          omega
        · simp only [Finset.mem_range] at hj
          omega
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [← pow_add]
        congr 1
        omega
    have hgeom_lt : ∑ j ∈ Finset.range (n - 1), r ^ j < (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt_one.ne]
      have hrn_pos : 0 < r ^ (n - 1) := pow_pos hr_pos _
      have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
      rw [show (r ^ (n - 1) - 1) / (r - 1) = (1 - r ^ (n - 1)) / (1 - r) by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]]
      rw [div_eq_mul_inv]
      have : 1 - r ^ (n - 1) < 1 := by linarith
      simpa using mul_lt_mul_of_pos_right this (inv_pos.mpr h1r_pos)
    have hr2_le : r ^ 2 / (1 - r) ≤ M⁻¹ := by
      have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
      have hb2 : (0 : ℝ) < (b : ℝ) - 2 := by linarith
      have h1r_ge : ((b : ℝ) - 2) / ((b : ℝ) - 1) ≤ 1 - r := by
        have : 1 - ((b : ℝ) - 1)⁻¹ = ((b : ℝ) - 2) / ((b : ℝ) - 1) := by
          field_simp [hb1.ne']
          ring
        linarith
      have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
      have hnum : r ^ 2 ≤ (((b : ℝ) - 1)⁻¹) ^ 2 := by
        nlinarith [hr_pos, hr_le]
      rw [div_le_iff₀ h1r_pos]
      have hM_inv : M⁻¹ * (((b : ℝ) - 2) / ((b : ℝ) - 1)) = (((b : ℝ) - 1)⁻¹) ^ 2 := by
        dsimp only [M]
        field_simp
      calc
        r ^ 2 ≤ (((b : ℝ) - 1)⁻¹) ^ 2 := hnum
        _ = M⁻¹ * (((b : ℝ) - 2) / ((b : ℝ) - 1)) := hM_inv.symm
        _ ≤ M⁻¹ * (1 - r) := mul_le_mul_of_nonneg_left h1r_ge (inv_nonneg.mpr hM_pos.le)
    have hlt1 : M * ∑ i ∈ Finset.range (n - 1), r ^ (n - i) < 1 := by
      rw [hgeom]
      have h1 : r ^ 2 * ∑ j ∈ Finset.range (n - 1), r ^ j < r ^ 2 / (1 - r) := by
        rw [div_eq_mul_inv]
        exact mul_lt_mul_of_pos_left hgeom_lt (pow_pos hr_pos 2)
      have h2 : M * (r ^ 2 * ∑ j ∈ Finset.range (n - 1), r ^ j) < M * M⁻¹ :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 hr2_le) hM_pos
      rwa [mul_inv_cancel₀ hM_pos.ne'] at h2
    linarith

private lemma one_lt_natAbs_eval_of_dvd {b : ℤ} (hb : 3 ≤ b) {f g : ℤ[X]}
    (hf : f ≠ 0) (hcoeff : ∀ i, 0 ≤ f.coeff i ∧ f.coeff i ≤ (b - 1) * (b - 2))
    (hdvd : g ∣ f) (hdeg : 1 ≤ g.natDegree) :
    1 < (g.eval b).natAbs := by
  have hg : g ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hdvd
    exact hf hdvd
  set i : ℤ →+* ℂ := Int.castRingHom ℂ
  have hi_inj : Function.Injective i := Int.cast_injective
  set gC : ℂ[X] := g.map i
  have hgC_ne : gC ≠ 0 := (Polynomial.map_ne_zero_iff hi_inj).mpr hg
  have hgC_deg : gC.natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hi_inj g
  have hsplits : gC.Splits := IsAlgClosed.splits gC
  have hprod : gC = C gC.leadingCoeff * (gC.roots.map fun α => X - C α).prod :=
    hsplits.eq_prod_roots
  have heval := congrArg (eval (b : ℂ)) hprod
  simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def,
    eval_sub, eval_X] at heval
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map fun x => ‖x‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih]
  have hnorm := congrArg (fun x : ℂ => ‖x‖) heval
  rw [norm_mul, hnorm_mprod, Multiset.map_map] at hnorm
  simp only [Function.comp_def] at hnorm
  have hgb : ‖gC.eval (b : ℂ)‖ = ((g.eval b).natAbs : ℝ) := by
    have h1 : gC.eval (b : ℂ) = ((g.eval b : ℤ) : ℂ) := by
      rw [eval_map]
      simp [i]
    rw [h1, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hlead : (1 : ℝ) ≤ ‖gC.leadingCoeff‖ := by
    have h1 : gC.leadingCoeff = ((g.leadingCoeff : ℤ) : ℂ) :=
      Polynomial.leadingCoeff_map_of_injective hi_inj g
    rw [h1, Complex.norm_intCast]
    have hne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
    have hpos : (1 : ℤ) ≤ |g.leadingCoeff| := Int.one_le_abs hne
    exact_mod_cast hpos
  have hroots_card : gC.roots.card = g.natDegree := by
    rw [← hgC_deg]
    exact hsplits.natDegree_eq_card_roots.symm
  have hroots_ne : gC.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hroots_card
    omega
  have hroot_gt : ∀ α ∈ gC.roots, 1 < ‖(b : ℂ) - α‖ := by
    intro α hα
    have hroot_g : gC.IsRoot α := (mem_roots hgC_ne).mp hα
    have hroot_f : (f.map i).IsRoot α := by
      obtain ⟨k, rfl⟩ := hdvd
      rw [Polynomial.map_mul, IsRoot.def, eval_mul, hroot_g.eq_zero, zero_mul]
    exact one_lt_norm_sub_of_isRoot hb hf hcoeff hroot_f
  have hprod_gt : 1 < (gC.roots.map fun α => ‖(b : ℂ) - α‖).prod := by
    have hpos : ∀ x ∈ gC.roots.map fun α => ‖(b : ℂ) - α‖, (1 : ℝ) < x := by
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨α, hα, rfl⟩ := hx
      exact hroot_gt α hα
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hne_map : (gC.roots.map fun α => ‖(b : ℂ) - α‖) ≠ 0 := by
      intro h0
      exact hroots_ne (Multiset.map_eq_zero.mp h0)
    clear hroots_ne hroots_card hα α
    induction s : (gC.roots.map fun α => ‖(b : ℂ) - α‖) using Multiset.induction_on with
    | empty => exact absurd s hne_map
    | cons a t ih =>
      rw [s] at hpos
      have ha : 1 < a := hpos a (Multiset.mem_cons_self a t)
      have ht : ∀ x ∈ t, 1 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.prod_cons]
      have ht_ge : 1 ≤ t.prod := Multiset.one_le_prod fun x hx => (ht x hx).le
      nlinarith
  have hgt_real : (1 : ℝ) < ((g.eval b).natAbs : ℝ) := by
    rw [← hgb, hnorm]
    nlinarith
  exact_mod_cast hgt_real

end CohnIrreducibility

public section

namespace Polynomial

/-- Generalized **Cohn's irreducibility criterion**: if `b ≥ 3`, `f : ℤ[X]` satisfies
`0 ≤ f.coeff i ≤ (b - 1) * (b - 2)` for every `i`, and `(f.eval b).natAbs` is prime, then
`f` is irreducible in `ℤ[X]`. -/
theorem irreducible_of_eval_prime_of_coeff_le {b : ℤ} (hb : 3 ≤ b) {f : ℤ[X]}
    (hcoeff : ∀ i, 0 ≤ f.coeff i ∧ f.coeff i ≤ (b - 1) * (b - 2))
    (hprime : (f.eval b).natAbs.Prime) :
    Irreducible f := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp only [eval_zero, Int.natAbs_zero] at hprime
    exact Nat.not_prime_zero hprime
  refine ⟨?_, ?_⟩
  · intro hunit
    obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.mp hunit
    have hval : ((C u).eval b).natAbs = 1 := by
      rw [eval_C]
      exact Int.isUnit_iff_natAbs_eq.mp hu
    exact hprime.ne_one hval
  · intro g h hgh
    have heval : (f.eval b).natAbs = (g.eval b).natAbs * (h.eval b).natAbs := by
      rw [hgh, eval_mul, Int.natAbs_mul]
    have hcases : (g.eval b).natAbs = 1 ∨ (h.eval b).natAbs = 1 := by
      rcases hprime.eq_one_or_self_of_dvd (g.eval b).natAbs ⟨(h.eval b).natAbs, heval⟩ with hg1 | hgp
      · exact Or.inl hg1
      · right
        rw [hgp] at heval
        have hp_pos : 0 < (f.eval b).natAbs := hprime.pos
        nlinarith
    rcases hcases with hg1 | hh1
    · left
      have hdeg0 : g.natDegree = 0 := by
        by_contra hne
        have hgt := CohnIrreducibility.one_lt_natAbs_eval_of_dvd hb hf hcoeff
          ⟨h, hgh⟩ (Nat.one_le_iff_ne_zero.mpr hne)
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hg1 ⊢
      rw [eval_C] at hg1
      exact Polynomial.isUnit_C.mpr (Int.isUnit_iff_natAbs_eq.mpr hg1)
    · right
      have hdeg0 : h.natDegree = 0 := by
        by_contra hne
        have hgt := CohnIrreducibility.one_lt_natAbs_eval_of_dvd hb hf hcoeff
          ⟨g, by rw [hgh, mul_comm]⟩ (Nat.one_le_iff_ne_zero.mpr hne)
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hh1 ⊢
      rw [eval_C] at hh1
      exact Polynomial.isUnit_C.mpr (Int.isUnit_iff_natAbs_eq.mpr hh1)

/-- Base-`b` **Cohn's irreducibility criterion** (for any base `b ≥ 3`): if `f : ℤ[X]` has
base-`b` digit coefficients `0 ≤ f.coeff i ≤ b - 1` and `(f.eval b).natAbs` is prime, then
`f` is irreducible in `ℤ[X]`. -/
theorem irreducible_of_digits_eval_prime {b : ℤ} (hb : 3 ≤ b) {f : ℤ[X]}
    (hcoeff : ∀ i, 0 ≤ f.coeff i ∧ f.coeff i ≤ b - 1)
    (hprime : (f.eval b).natAbs.Prime) :
    Irreducible f :=
  irreducible_of_eval_prime_of_coeff_le hb
    (fun i => ⟨(hcoeff i).1, le_trans (hcoeff i).2 (by nlinarith)⟩) hprime

/-- **Cohn's irreducibility criterion**: if `f : ℤ[X]` has decimal digit coefficients
`0 ≤ f.coeff i ≤ 9` and `(f.eval 10).natAbs` is prime, then `f` is irreducible in `ℤ[X]`. -/
theorem cohn_irreducible {f : ℤ[X]}
    (hcoeff : ∀ i, 0 ≤ f.coeff i ∧ f.coeff i ≤ 9)
    (hprime : (f.eval 10).natAbs.Prime) :
    Irreducible f :=
  irreducible_of_digits_eval_prime (b := 10) (by decide) hcoeff hprime

/-- **Cohn's irreducibility criterion** (prime value form): if `f : ℤ[X]` has decimal digit
coefficients `0 ≤ f.coeff i ≤ 9` and `f.eval 10 = (p : ℤ)` for a prime `p : ℕ`, then `f` is
irreducible in `ℤ[X]`. -/
theorem cohn_irreducible_of_prime_eval {f : ℤ[X]} {p : ℕ}
    (hcoeff : ∀ i, 0 ≤ f.coeff i ∧ f.coeff i ≤ 9)
    (hp : p.Prime) (heval : f.eval 10 = (p : ℤ)) :
    Irreducible f :=
  cohn_irreducible hcoeff (by simpa [heval] using hp)

end Polynomial

end
