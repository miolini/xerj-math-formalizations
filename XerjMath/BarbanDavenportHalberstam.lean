/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import XerjMath.BrunTitchmarsh

/-!
# Barban-Davenport-Halberstam Theorem (Gallagher's Large-Sieve Mean-Square Bound)

This file formalizes Gallagher's large-sieve mean-square variance bound and the
Barban-Davenport-Halberstam variance inequality for general complex sequences and
for prime indicators, building directly on `BrunTitchmarsh.arithmetic_large_sieve`.

## Main Declarations

* `BarbanDavenportHalberstam.gallagher_unrestricted_variance`: Exact Parseval identity
  relating the unrestricted residue-class variance mod `q` to nonzero harmonic sums
  `∑ b ∈ (Finset.range q).erase 0, ‖T (b / q)‖ ^ 2`.
* `BarbanDavenportHalberstam.coprime_variance_le_unrestricted`: Variance minimization
  showing that the reduced-residue variance mod `q` is at most the unrestricted variance.
* `BarbanDavenportHalberstam.barban_davenport_halberstam_weighted`: `q`-weighted
  Barban-Davenport-Halberstam bound `≤ Q * (Q ^ 2 + π * N) * ∑ ‖c n‖ ^ 2`.
* `BarbanDavenportHalberstam.barban_davenport_halberstam`: Unweighted
  Barban-Davenport-Halberstam bound
  `∑_{q ≤ Q} ∑_{(a, q) = 1} ‖S(c, q, a) - (1 / φ(q)) S_cop(c, q)‖ ^ 2 ≤ ((1 + log Q) / 2) * (Q ^ 2 + π * N) * ∑ ‖c n‖ ^ 2`.
* `BarbanDavenportHalberstam.barban_davenport_halberstam_primes`: Specialization to
  primes in `(0, N]` in reduced residue classes mod `q ≤ Q`.
-/

namespace BarbanDavenportHalberstam

public section

open Complex Real Finset

private lemma e_add (x y : ℝ) :
    BrunTitchmarsh.e (x + y) = BrunTitchmarsh.e x * BrunTitchmarsh.e y := by
  simp only [BrunTitchmarsh.e, mul_add, Complex.ofReal_add, Complex.exp_add]

private lemma e_sub (x y : ℝ) :
    BrunTitchmarsh.e (x - y) = BrunTitchmarsh.e x * star (BrunTitchmarsh.e y) := by
  simp only [BrunTitchmarsh.e, mul_sub, Complex.ofReal_sub, Complex.star_def]
  rw [sub_eq_add_neg, Complex.exp_add, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

private lemma e_int_eq_one (k : ℤ) : BrunTitchmarsh.e (k : ℝ) = 1 := by
  simp only [BrunTitchmarsh.e]
  rw [show (2 * ↑Real.pi * Complex.I * ↑(k : ℝ) : ℂ) = ↑k * (2 * ↑Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma sum_e_zmod_eq {q : ℕ} (hq : 0 < q) (n m : ℤ) :
    ∑ b ∈ Finset.range q, BrunTitchmarsh.e (((n - m : ℤ) : ℝ) * (b : ℝ) / q) =
      if (n : ZMod q) = (m : ZMod q) then (q : ℂ) else 0 := by
  have h_pow : ∀ b : ℕ, BrunTitchmarsh.e (((n - m : ℤ) : ℝ) * (b : ℝ) / q) =
      (BrunTitchmarsh.e (((n - m : ℤ) : ℝ) / q)) ^ b := by
    intro b
    induction b with
    | zero => simp [BrunTitchmarsh.e]
    | succ b ih =>
      rw [pow_succ, ← ih, ← e_add]
      congr 1
      push_cast
      ring
  simp_rw [h_pow]
  by_cases h_eq : (n : ZMod q) = (m : ZMod q)
  · simp only [h_eq, ↓reduceIte]
    have h_dvd : (q : ℤ) ∣ (n - m) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h_eq, sub_self]
    obtain ⟨k, hk⟩ := h_dvd
    have h_e1 : BrunTitchmarsh.e (((n - m : ℤ) : ℝ) / q) = 1 := by
      rw [hk, Int.cast_mul, Int.cast_natCast]
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      rw [mul_div_cancel_left₀ _ hq0]
      exact e_int_eq_one k
    rw [h_e1]
    simp
  · simp only [h_eq, ↓reduceIte]
    have h_ndvd : ¬ ((q : ℤ) ∣ (n - m)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact h_eq
    have h_ne1 : BrunTitchmarsh.e (((n - m : ℤ) : ℝ) / q) ≠ 1 := by
      intro h1
      simp only [BrunTitchmarsh.e] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h_mul : (2 * Real.pi * Complex.I : ℂ) * (((((n - m : ℤ) : ℝ) / q : ℝ) : ℂ)) =
          k * (2 * Real.pi * Complex.I) := hk
      have h_pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h_eq_c : (((n - m : ℤ) : ℝ) / q : ℂ) = (k : ℂ) := by
        refine mul_left_cancel₀ h_pi ?_
        push_cast at h_mul ⊢
        rw [mul_comm (k : ℂ)] at h_mul
        exact h_mul
      have h_eq_r : ((n - m : ℤ) : ℝ) / q = k := by exact_mod_cast h_eq_c
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have h_int : (n - m : ℤ) = k * q := by
        have h1 : ((n - m : ℤ) : ℝ) = (k : ℝ) * q := (div_eq_iff hq0).mp h_eq_r
        exact_mod_cast h1
      exact h_ndvd ⟨k, by linarith⟩
    rw [geom_sum_eq h_ne1]
    have h_q_one : (BrunTitchmarsh.e (((n - m : ℤ) : ℝ) / q)) ^ q = 1 := by
      rw [← h_pow q]
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      rw [mul_div_cancel_right₀ _ hq0]
      exact e_int_eq_one (n - m)
    rw [h_q_one, sub_self, zero_div]

/-- **Gallagher's unrestricted residue-class Parseval identity**:
for `q ≥ 1`, `M : ℤ`, `N : ℕ`, and `c : ℤ → ℂ`,
`∑ a ∈ Finset.range q, ‖∑ n ∈ Ioc M (M + N) with (n : ZMod q) = a, c n - (1 / q) * ∑ n ∈ Ioc M (M + N), c n‖ ^ 2 = (1 / q) * ∑ b ∈ (Finset.range q).erase 0, ‖∑ n ∈ Ioc M (M + N), c n * e (n * b / q)‖ ^ 2`. -/
theorem gallagher_unrestricted_variance {q : ℕ} (hq : 1 ≤ q) (M : ℤ) (N : ℕ) (c : ℤ → ℂ) :
    ∑ a ∈ Finset.range q,
        ‖(∑ n ∈ Finset.Ioc M (M + N) with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
          (1 / (q : ℂ)) * ∑ n ∈ Finset.Ioc M (M + N), c n‖ ^ 2 =
      (1 / (q : ℝ)) * ∑ b ∈ (Finset.range q).erase 0,
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * BrunTitchmarsh.e ((n : ℝ) * (b : ℝ) / q)‖ ^ 2 := by
  have hq_pos : 0 < q := by omega
  have hq_r_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hq_c_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let I := Finset.Ioc M (M + N)
  let T : ℝ → ℂ := fun α => ∑ n ∈ I, c n * BrunTitchmarsh.e ((n : ℝ) * α)
  have h_dft : ∀ a : ℕ,
      (q : ℂ) * ((∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
        (1 / (q : ℂ)) * ∑ n ∈ I, c n) =
      ∑ b ∈ (Finset.range q).erase 0,
        BrunTitchmarsh.e (-((a : ℝ) * (b : ℝ) / q)) * T ((b : ℝ) / q) := by
    intro a
    have h_all : ∑ b ∈ Finset.range q,
        BrunTitchmarsh.e (-((a : ℝ) * (b : ℝ) / q)) * T ((b : ℝ) / q) =
        (q : ℂ) * ∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n := by
      have h_swap : ∑ b ∈ Finset.range q,
          BrunTitchmarsh.e (-((a : ℝ) * (b : ℝ) / q)) * T ((b : ℝ) / q) =
          ∑ n ∈ I, c n *
            ∑ b ∈ Finset.range q, BrunTitchmarsh.e (((n - a : ℤ) : ℝ) * (b : ℝ) / q) := by
        conv_lhs =>
          arg 2; ext b; simp only [T, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs =>
          arg 2; ext n; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [show BrunTitchmarsh.e (-((a : ℝ) * (b : ℝ) / q)) *
              (c n * BrunTitchmarsh.e ((n : ℝ) * ((b : ℝ) / q))) =
            c n * (BrunTitchmarsh.e ((n : ℝ) * (b : ℝ) / q) *
              BrunTitchmarsh.e (-((a : ℝ) * (b : ℝ) / q))) by rw [mul_div_assoc']; ring]
        congr 1
        rw [← e_add]
        congr 1
        push_cast
        ring
      rw [h_swap]
      simp_rw [sum_e_zmod_eq hq_pos]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hna : (n : ZMod q) = (a : ZMod q)
      · simp [hna, mul_comm]
      · simp [hna]
    rw [← Finset.add_sum_erase (Finset.range q) _ (Finset.mem_range.mpr hq_pos)] at h_all
    have h_b0 : BrunTitchmarsh.e (-((a : ℝ) * (0 : ℕ) / q)) * T ((0 : ℕ) / q) =
        ∑ n ∈ I, c n := by
      simp [T, BrunTitchmarsh.e]
    rw [h_b0] at h_all
    have h_mul : (q : ℂ) * ((1 / (q : ℂ)) * ∑ n ∈ I, c n) = ∑ n ∈ I, c n := by
      field_simp [hq_c_ne]
    rw [mul_sub, h_mul, ← h_all]
    ring
  have h_parseval : ∑ a ∈ Finset.range q,
      ‖(q : ℂ) * ((∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
        (1 / (q : ℂ)) * ∑ n ∈ I, c n)‖ ^ 2 =
      (q : ℝ) * ∑ b ∈ (Finset.range q).erase 0, ‖T ((b : ℝ) / q)‖ ^ 2 := by
    have h_eq_c : ((∑ a ∈ Finset.range q,
        ‖∑ b ∈ (Finset.range q).erase 0,
          BrunTitchmarsh.e (-((a : ℝ) * (b : ℝ) / q)) * T ((b : ℝ) / q)‖ ^ 2 : ℝ) : ℂ) =
        ((q : ℝ) * ∑ b ∈ (Finset.range q).erase 0, ‖T ((b : ℝ) / q)‖ ^ 2 : ℝ) := by
      push_cast
      have h_lhs : ∑ a ∈ Finset.range q,
          (‖∑ b ∈ (Finset.range q).erase 0,
            BrunTitchmarsh.e (-((a : ℝ) * (b : ℝ) / q)) * T ((b : ℝ) / q)‖ ^ 2 : ℂ) =
          ∑ b₁ ∈ (Finset.range q).erase 0, ∑ b₂ ∈ (Finset.range q).erase 0,
            T ((b₁ : ℝ) / q) * star (T ((b₂ : ℝ) / q)) *
              ∑ a ∈ Finset.range q, BrunTitchmarsh.e (((b₂ - b₁ : ℤ) : ℝ) * (a : ℝ) / q) := by
        have h_term : ∀ a : ℕ,
            (‖∑ b ∈ (Finset.range q).erase 0,
              BrunTitchmarsh.e (-((a : ℝ) * (b : ℝ) / q)) * T ((b : ℝ) / q)‖ ^ 2 : ℂ) =
            ∑ b₁ ∈ (Finset.range q).erase 0, ∑ b₂ ∈ (Finset.range q).erase 0,
              T ((b₁ : ℝ) / q) * star (T ((b₂ : ℝ) / q)) *
                BrunTitchmarsh.e (((b₂ - b₁ : ℤ) : ℝ) * (a : ℝ) / q) := by
          intro a
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
            ← Complex.star_def, star_sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [star_mul,
            show star (T ((b₂ : ℝ) / q)) * star (BrunTitchmarsh.e (-((a : ℝ) * (b₂ : ℝ) / q))) *
                  (BrunTitchmarsh.e (-((a : ℝ) * (b₁ : ℝ) / q)) * T ((b₁ : ℝ) / q)) =
                T ((b₁ : ℝ) / q) * star (T ((b₂ : ℝ) / q)) *
                  (BrunTitchmarsh.e (-((a : ℝ) * (b₁ : ℝ) / q)) *
                    star (BrunTitchmarsh.e (-((a : ℝ) * (b₂ : ℝ) / q)))) by ring,
            ← e_sub]
          congr 2
          push_cast
          ring
        simp_rw [h_term]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [← Finset.mul_sum]
      rw [h_lhs]
      simp_rw [sum_e_zmod_eq hq_pos]
      have h_diag : ∑ b₁ ∈ (Finset.range q).erase 0, ∑ b₂ ∈ (Finset.range q).erase 0,
          T ((b₁ : ℝ) / q) * star (T ((b₂ : ℝ) / q)) *
            (if ((b₂ : ℤ) : ZMod q) = ((b₁ : ℤ) : ZMod q) then (q : ℂ) else 0) =
          (q : ℂ) * ∑ b ∈ (Finset.range q).erase 0, (‖T ((b : ℝ) / q)‖ ^ 2 : ℂ) := by
        symm
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_congr rfl fun b₁ hb₁ => ?_
        have hb₁_lt : b₁ < q := Finset.mem_range.mp (Finset.mem_erase.mp hb₁).2
        have h_single : ∑ b₂ ∈ (Finset.range q).erase 0,
            T ((b₁ : ℝ) / q) * star (T ((b₂ : ℝ) / q)) *
              (if ((b₂ : ℤ) : ZMod q) = ((b₁ : ℤ) : ZMod q) then (q : ℂ) else 0) =
            T ((b₁ : ℝ) / q) * star (T ((b₁ : ℝ) / q)) * (q : ℂ) := by
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro b₂ hb₂ hb₂_ne
            have hb₂_lt : b₂ < q := Finset.mem_range.mp (Finset.mem_erase.mp hb₂).2
            have h_ne_z : ((b₂ : ℤ) : ZMod q) ≠ ((b₁ : ℤ) : ZMod q) := by
              intro h_eq
              have h_val := congrArg ZMod.val h_eq
              simp only [Int.cast_natCast] at h_val
              have : NeZero q := ⟨hq_pos.ne'⟩
              rw [ZMod.val_natCast_of_lt hb₂_lt, ZMod.val_natCast_of_lt hb₁_lt] at h_val
              exact hb₂_ne h_val
            simp only [h_ne_z, ↓reduceIte, mul_zero]
          · intro h_abs; exact (h_abs hb₁).elim
        rw [h_single, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
        ring
      exact h_diag
    have h_eq_r : ∑ a ∈ Finset.range q,
        ‖∑ b ∈ (Finset.range q).erase 0,
          BrunTitchmarsh.e (-((a : ℝ) * (b : ℝ) / q)) * T ((b : ℝ) / q)‖ ^ 2 =
        (q : ℝ) * ∑ b ∈ (Finset.range q).erase 0, ‖T ((b : ℝ) / q)‖ ^ 2 := by
      exact_mod_cast h_eq_c
    simp_rw [h_dft]
    exact h_eq_r
  have h_pull : ∑ a ∈ Finset.range q,
      ‖(q : ℂ) * ((∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
        (1 / (q : ℂ)) * ∑ n ∈ I, c n)‖ ^ 2 =
      (q : ℝ) ^ 2 * ∑ a ∈ Finset.range q,
        ‖(∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
          (1 / (q : ℂ)) * ∑ n ∈ I, c n‖ ^ 2 := by
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, Complex.norm_natCast, mul_pow]
  rw [h_pull] at h_parseval
  have hq_sq_ne : (q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hq_r_pos.ne'
  calc ∑ a ∈ Finset.range q,
        ‖(∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
          (1 / (q : ℂ)) * ∑ n ∈ I, c n‖ ^ 2
      = ((q : ℝ) ^ 2 * ∑ a ∈ Finset.range q,
          ‖(∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
            (1 / (q : ℂ)) * ∑ n ∈ I, c n‖ ^ 2) / (q : ℝ) ^ 2 :=
          (mul_div_cancel_left₀ _ hq_sq_ne).symm
    _ = ((q : ℝ) * ∑ b ∈ (Finset.range q).erase 0, ‖T ((b : ℝ) / q)‖ ^ 2) / (q : ℝ) ^ 2 := by
          rw [h_parseval]
    _ = (1 / (q : ℝ)) * ∑ b ∈ (Finset.range q).erase 0,
          ‖∑ n ∈ Finset.Ioc M (M + N), c n * BrunTitchmarsh.e ((n : ℝ) * (b : ℝ) / q)‖ ^ 2 := by
          have h_T_eq : ∀ b : ℕ, T ((b : ℝ) / q) =
              ∑ n ∈ Finset.Ioc M (M + N), c n * BrunTitchmarsh.e ((n : ℝ) * (b : ℝ) / q) := by
            intro b
            simp only [T, I, mul_div_assoc']
          simp_rw [h_T_eq]
          field_simp [hq_r_pos.ne']

/-- Variance minimization on a finite nonempty set `S`: the sample mean
`μ = (1 / S.card) * ∑ a ∈ S, f a` minimizes `∑ a ∈ S, ‖f a - z‖ ^ 2` over all `z : ℂ`. -/
private lemma variance_min_at_mean {S : Finset ℕ} (hS : 0 < S.card) (f : ℕ → ℂ) (z : ℂ) :
    ∑ a ∈ S, ‖f a - (1 / (S.card : ℂ)) * ∑ b ∈ S, f b‖ ^ 2 ≤
      ∑ a ∈ S, ‖f a - z‖ ^ 2 := by
  let μ : ℂ := (1 / (S.card : ℂ)) * ∑ b ∈ S, f b
  have hS_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have h_sum_zero : ∑ a ∈ S, (f a - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp [μ]
    field_simp [hS_ne]
    ring
  have h_expand : ∀ a : ℕ,
      (‖f a - z‖ ^ 2 : ℝ) =
        ‖f a - μ‖ ^ 2 + ‖μ - z‖ ^ 2 + 2 * ((f a - μ) * star (μ - z)).re := by
    intro a
    have h_split : f a - z = (f a - μ) + (μ - z) := by ring
    rw [h_split]
    have h1 : (‖(f a - μ) + (μ - z)‖ ^ 2 : ℂ) =
        ‖f a - μ‖ ^ 2 + ‖μ - z‖ ^ 2 +
          ((f a - μ) * star (μ - z) + star (f a - μ) * (μ - z)) := by
      simp only [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        ← Complex.star_def, star_add]
      ring
    have h_re_sq : ∀ r : ℝ, ((r : ℂ) ^ 2).re = r ^ 2 := fun r => by norm_cast
    have h2 := congrArg Complex.re h1
    simp only [Complex.add_re, h_re_sq] at h2
    have h3 : (star (f a - μ) * (μ - z)).re = ((f a - μ) * star (μ - z)).re := by
      have : star (f a - μ) * (μ - z) = star ((f a - μ) * star (μ - z)) := by
        simp [star_mul, mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    linarith
  have h_sum_expand : ∑ a ∈ S, ‖f a - z‖ ^ 2 =
      ∑ a ∈ S, ‖f a - μ‖ ^ 2 + (S.card : ℝ) * ‖μ - z‖ ^ 2 := by
    simp_rw [h_expand, Finset.sum_add_distrib]
    have h_cross : ∑ a ∈ S, 2 * ((f a - μ) * star (μ - z)).re = 0 := by
      rw [← Finset.mul_sum]
      have h_re_sum : ∑ a ∈ S, ((f a - μ) * star (μ - z)).re =
          ((∑ a ∈ S, (f a - μ)) * star (μ - z)).re := by
        rw [Finset.sum_mul]
        simp [Complex.re_sum]
      rw [h_re_sum, h_sum_zero, zero_mul, Complex.zero_re, mul_zero]
    rw [h_cross, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [h_sum_expand]
  have h_nonneg : 0 ≤ (S.card : ℝ) * ‖μ - z‖ ^ 2 := by positivity
  linarith

/-- **Coprime variance bound mod `q`**:
for `q ≥ 1`, `M : ℤ`, `N : ℕ`, and `c : ℤ → ℂ`, the reduced-residue variance mod `q`
is bounded by the unrestricted variance mod `q`, hence by `(1 / q)` times the sum over
nonzero harmonics `b ∈ (Finset.range q).erase 0`. -/
theorem coprime_variance_le_unrestricted {q : ℕ} (hq : 1 ≤ q) (M : ℤ) (N : ℕ) (c : ℤ → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖(∑ n ∈ Finset.Ioc M (M + N) with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
          (1 / (q.totient : ℂ)) *
            ∑ n ∈ Finset.Ioc M (M + N) with Nat.Coprime n.natAbs q, c n‖ ^ 2 ≤
      (1 / (q : ℝ)) * ∑ b ∈ (Finset.range q).erase 0,
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * BrunTitchmarsh.e ((n : ℝ) * (b : ℝ) / q)‖ ^ 2 := by
  let I := Finset.Ioc M (M + N)
  let U := (Finset.range q).filter (fun a => Nat.Coprime a q)
  have hq_pos : 0 < q := by omega
  have hU_card : U.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp [U, Nat.coprime_comm]
  have hU_pos : 0 < U.card := by
    rw [hU_card]
    exact Nat.totient_pos.mpr hq_pos
  have h_cop_isUnit : ∀ n : ℤ, Nat.Coprime n.natAbs q ↔ IsUnit ((n : ℤ) : ZMod q) := by
    intro n
    rcases Int.natAbs_eq n with h_eq | h_eq
    · conv_rhs => rw [h_eq]
      rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    · conv_rhs => rw [h_eq]
      rw [Int.cast_neg, Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime n.natAbs q).symm.trans
        ⟨fun h => h.neg, fun h => by simpa using h.neg⟩
  have h_sum_U : ∑ a ∈ U, ∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n =
      ∑ n ∈ I with Nat.Coprime n.natAbs q, c n := by
    have h_maps : ∀ n ∈ I.filter (fun n : ℤ => Nat.Coprime n.natAbs q),
        ZMod.val ((n : ℤ) : ZMod q) ∈ U := by
      intro n hn
      have h_unit : IsUnit ((n : ℤ) : ZMod q) := (h_cop_isUnit n).mp (Finset.mem_filter.mp hn).2
      have : NeZero q := ⟨hq_pos.ne'⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact h_unit
    rw [← Finset.sum_fiberwise_of_maps_to h_maps c]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha_cop
    congr 1
    ext n
    simp only [Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨hnI, h_eq⟩
      have : NeZero q := ⟨hq_pos.ne'⟩
      refine ⟨hnI, (h_cop_isUnit n).mpr (h_eq ▸ ha_unit), ?_⟩
      rw [h_eq]
      exact ZMod.val_natCast_of_lt ha_lt
    · rintro ⟨hnI, _, h_val⟩
      have : NeZero q := ⟨hq_pos.ne'⟩
      have h_cast := congrArg (Nat.cast (R := ZMod q)) h_val
      rw [ZMod.natCast_zmod_val] at h_cast
      exact ⟨hnI, h_cast⟩
  let f : ℕ → ℂ := fun a => ∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n
  have h_min := variance_min_at_mean hU_pos f ((1 / (q : ℂ)) * ∑ n ∈ I, c n)
  rw [hU_card, h_sum_U] at h_min
  refine h_min.trans ?_
  have h_sub : ∑ a ∈ U, ‖f a - (1 / (q : ℂ)) * ∑ n ∈ I, c n‖ ^ 2 ≤
      ∑ a ∈ Finset.range q, ‖f a - (1 / (q : ℂ)) * ∑ n ∈ I, c n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  exact h_sub.trans_eq (gallagher_unrestricted_variance hq M N c)

/-- Upper harmonic bound: for `m : ℕ` with `1 ≤ m`,
`∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / k ≤ 1 + Real.log m`. -/
private lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / k ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have h_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log m := by
      have h_x_pos : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm_pos hm1_pos
      have h1 := Real.log_le_sub_one_of_pos h_x_pos
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hm1_pos.ne']
        ring
      rw [h2] at h1
      linarith
    push_cast at h_step ⊢
    linarith

/-- Helper grouping `(q, b)` with `q ∈ Icc 1 Q` and `b ∈ (range q).erase 0` by reduced
fraction `(r, b')` with `r ∈ Icc 1 Q`, `b' ∈ (range r).filter (Nat.Coprime · r)`, and
multiplier `k ∈ Icc 1 (Q / r)` such that `q = k * r` and `b = k * b'`. -/
private lemma gcd_sum_grouping (Q : ℕ) (_hQ : 1 ≤ Q) (w : ℕ → ℝ) (hw_nonneg : ∀ q, 0 ≤ w q)
    (g : ℝ → ℝ) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hw_bound : ∀ r ∈ Finset.Icc 2 Q,
      ∑ k ∈ Finset.Icc 1 (Q / r), w (k * r) ≤ 1) :
    ∑ q ∈ Finset.Icc 1 Q, w q *
        ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) ≤
      ∑ r ∈ Finset.Icc 1 Q,
        ∑ b' ∈ (Finset.range r).filter (fun b => Nat.Coprime b r), g ((b' : ℝ) / r) := by
  let R_set := Finset.Icc 2 Q
  let B_set : ℕ → Finset ℕ := fun r => (Finset.range r).filter (fun b => Nat.Coprime b r)
  let T_pairs := (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).erase 0)
  have h_lhs_eq : ∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) =
      ∑ p ∈ T_pairs, w p.1 * g ((p.2 : ℝ) / p.1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
  rw [h_lhs_eq]
  let decomp : (Σ _ : ℕ, ℕ) → Σ r : ℕ, { b' : ℕ // True } := fun ⟨q, b⟩ =>
    let d := Nat.gcd b q
    ⟨q / d, ⟨b / d, trivial⟩⟩
  let decomp' : (Σ _ : ℕ, ℕ) → Σ _ : ℕ, ℕ := fun ⟨q, b⟩ =>
    let d := Nat.gcd b q
    ⟨q / d, b / d⟩
  have h_mem_decomp : ∀ p ∈ T_pairs, decomp' p ∈ R_set.sigma B_set := by
    rintro ⟨q, b⟩ hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨hq_Icc, hb_er⟩ := hp
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_Icc).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq_Icc).2
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb_er).1
    have hbq : b < q := Finset.mem_range.mp (Finset.mem_erase.mp hb_er).2
    set d := Nat.gcd b q
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right b (by omega)
    have hd_dvd_b : d ∣ b := Nat.gcd_dvd_left b q
    have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right b q
    have hr_le : q / d ≤ Q := le_trans (Nat.div_le_self q d) hqQ
    have h_b'_lt : b / d < q / d := by
      have h1 : d * (b / d) < d * (q / d) := by
        rw [Nat.mul_div_cancel' hd_dvd_b, Nat.mul_div_cancel' hd_dvd_q]
        exact hbq
      exact Nat.lt_of_mul_lt_mul_left h1
    have h_b'_pos : 0 < b / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hd_dvd_b) hd_pos
    have hr_ge2 : 2 ≤ q / d := by omega
    have hcop_b'r : Nat.Coprime (b / d) (q / d) :=
      Nat.coprime_div_gcd_div_gcd hd_pos
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hr_ge2, hr_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h_b'_lt, hcop_b'r⟩⟩
  have h_fiber_bound : ∀ x ∈ R_set.sigma B_set,
      ∑ p ∈ T_pairs with decomp' p = x,
        w p.1 * g ((p.2 : ℝ) / p.1) ≤
      g ((x.2 : ℝ) / x.1) := by
    rintro ⟨r, b'⟩ hx
    rw [Finset.mem_sigma] at hx
    obtain ⟨hr_Icc, hb'_mem⟩ := hx
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr_Icc).1
    have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr_Icc).2
    let F := T_pairs.filter (fun p => decomp' p = ⟨r, b'⟩)
    have h_map_sub : F ⊆ (Finset.Icc 1 (Q / r)).image (fun k => (⟨k * r, k * b'⟩ : Σ _ : ℕ, ℕ)) := by
      intro p hp
      obtain ⟨hpT, h_eq⟩ := Finset.mem_filter.mp hp
      rcases p with ⟨q, b⟩
      have hr_eq : Nat.gcd b q |> fun d => q / d = r := congrArg Sigma.fst h_eq
      have hb'_eq : b / Nat.gcd b q = b' := by
        have h1 := congrArg Sigma.snd h_eq
        simpa [decomp'] using h1
      rw [Finset.mem_sigma] at hpT
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hpT.1).1
      have hqQ : q ≤ Q := (Finset.mem_Icc.mp hpT.1).2
      set k := Nat.gcd b q
      have hk_pos : 1 ≤ k := Nat.gcd_pos_of_pos_right b (by omega)
      have hq_eq : k * r = q := by
        rw [← hr_eq]
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_right b q)
      have hb_eq : k * b' = b := by
        rw [← hb'_eq]
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_left b q)
      have hk_le : k ≤ Q / r := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        linarith [hq_eq]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
        Sigma.ext hq_eq (heq_of_eq hb_eq)⟩
    have h_inj : ∀ k₁ ∈ Finset.Icc 1 (Q / r), ∀ k₂ ∈ Finset.Icc 1 (Q / r),
        (⟨k₁ * r, k₁ * b'⟩ : Σ _ : ℕ, ℕ) = ⟨k₂ * r, k₂ * b'⟩ → k₁ = k₂ := by
      intro k₁ _ k₂ _ h_eq
      have h1 : k₁ * r = k₂ * r := congrArg Sigma.fst h_eq
      exact mul_right_cancel₀ (by omega : r ≠ 0) h1
    have h_val_eq : ∀ k ∈ Finset.Icc 1 (Q / r),
        w (k * r) * g (((k * b' : ℕ) : ℝ) / ((k * r : ℕ) : ℝ)) =
          w (k * r) * g ((b' : ℝ) / r) := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      congr 2
      push_cast
      rw [mul_div_mul_left _ _ hk_pos.ne']
    calc ∑ p ∈ F, w p.1 * g ((p.2 : ℝ) / p.1)
        ≤ ∑ p ∈ (Finset.Icc 1 (Q / r)).image (fun k => (⟨k * r, k * b'⟩ : Σ _ : ℕ, ℕ)),
            w p.1 * g ((p.2 : ℝ) / p.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_map_sub
            (fun p _ _ => mul_nonneg (hw_nonneg p.1) (hg_nonneg _))
      _ = ∑ k ∈ Finset.Icc 1 (Q / r),
            w (k * r) * g (((k * b' : ℕ) : ℝ) / ((k * r : ℕ) : ℝ)) :=
          Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h => h_inj k₁ hk₁ k₂ hk₂ h)
      _ = ∑ k ∈ Finset.Icc 1 (Q / r), w (k * r) * g ((b' : ℝ) / r) :=
          Finset.sum_congr rfl h_val_eq
      _ = (∑ k ∈ Finset.Icc 1 (Q / r), w (k * r)) * g ((b' : ℝ) / r) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * g ((b' : ℝ) / r) :=
          mul_le_mul_of_nonneg_right (hw_bound r hr_Icc) (hg_nonneg _)
      _ = g ((b' : ℝ) / r) := one_mul _
  calc ∑ p ∈ T_pairs, w p.1 * g ((p.2 : ℝ) / p.1)
      = ∑ x ∈ R_set.sigma B_set,
          ∑ p ∈ T_pairs with decomp' p = x, w p.1 * g ((p.2 : ℝ) / p.1) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to h_mem_decomp _
    _ ≤ ∑ x ∈ R_set.sigma B_set, g ((x.2 : ℝ) / x.1) :=
        Finset.sum_le_sum h_fiber_bound
    _ = ∑ r ∈ R_set, ∑ b' ∈ B_set r, g ((b' : ℝ) / r) := by
        symm
        exact Finset.sum_sigma' R_set B_set (fun r b' => g ((b' : ℝ) / r))
    _ ≤ ∑ r ∈ Finset.Icc 1 Q, ∑ b' ∈ B_set r, g ((b' : ℝ) / r) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun r hr => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
            (Finset.mem_Icc.mp hr).2⟩)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => hg_nonneg _)

/-- **Barban-Davenport-Halberstam theorem (`q`-weighted form)**:
for `Q ≥ 1`, `M : ℤ`, `N : ℕ`, and any sequence `c : ℤ → ℂ`,
`∑ q ∈ Icc 1 Q, q * ∑ a ∈ (range q).filter (Nat.Coprime · q), ‖S(c, q, a) - (1 / φ(q)) S_cop(c, q)‖ ^ 2 ≤ Q * (Q ^ 2 + π * N) * ∑ n ∈ Ioc M (M + N), ‖c n‖ ^ 2`. -/
theorem barban_davenport_halberstam_weighted {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) (c : ℤ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) *
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖(∑ n ∈ Finset.Ioc M (M + N) with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
            (1 / (q.totient : ℂ)) *
              ∑ n ∈ Finset.Ioc M (M + N) with Nat.Coprime n.natAbs q, c n‖ ^ 2 ≤
      (Q : ℝ) * ((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
  let I := Finset.Ioc M (M + N)
  let g : ℝ → ℝ := fun α => ‖∑ n ∈ I, c n * BrunTitchmarsh.e ((n : ℝ) * α)‖ ^ 2
  have h_step1 : ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) *
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖(∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
          (1 / (q.totient : ℂ)) * ∑ n ∈ I with Nat.Coprime n.natAbs q, c n‖ ^ 2 ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have h_var := coprime_variance_le_unrestricted hq1 M N c
    have h_eq_g : ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) =
        ∑ b ∈ (Finset.range q).erase 0,
          ‖∑ n ∈ I, c n * BrunTitchmarsh.e ((n : ℝ) * (b : ℝ) / q)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [g, mul_div_assoc']
    calc (q : ℝ) * ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ‖(∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
              (1 / (q.totient : ℂ)) * ∑ n ∈ I with Nat.Coprime n.natAbs q, c n‖ ^ 2
        ≤ (q : ℝ) * ((1 / (q : ℝ)) * ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q)) := by
          rw [h_eq_g]
          exact mul_le_mul_of_nonneg_left h_var hq_pos.le
      _ = ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) := by
          field_simp [hq_pos.ne']
  have h_group := gcd_sum_grouping Q hQ (fun _ => 1 / (Q : ℝ)) (fun _ => by positivity) g
    (fun _ => sq_nonneg _) (fun r hr => by
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have h_le_Q : ((Q / r : ℕ) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast Nat.div_le_self Q r
      calc ((Q / r + 1 - 1 : ℕ) : ℝ) * (1 / (Q : ℝ))
          = ((Q / r : ℕ) : ℝ) / (Q : ℝ) := by
            rw [Nat.add_sub_cancel (Q / r) 1, mul_one_div]
        _ ≤ (Q : ℝ) / (Q : ℝ) := div_le_div_of_nonneg_right h_le_Q hQ_pos.le
        _ = 1 := div_self hQ_pos.ne')
  have h_ls : ∑ r ∈ Finset.Icc 1 Q,
      ∑ b' ∈ (Finset.range r).filter (fun b => Nat.Coprime b r), g ((b' : ℝ) / r) ≤
      ((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ I, ‖c n‖ ^ 2 := by
    simpa only [g, I, mul_div_assoc'] using BrunTitchmarsh.arithmetic_large_sieve hQ M N c
  have h_group_Q : ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) ≤
      (Q : ℝ) * ∑ r ∈ Finset.Icc 1 Q,
        ∑ b' ∈ (Finset.range r).filter (fun b => Nat.Coprime b r), g ((b' : ℝ) / r) := by
    have h1 := mul_le_mul_of_nonneg_left h_group hQ_pos.le
    have h_lhs_eq : (Q : ℝ) * ∑ q ∈ Finset.Icc 1 Q, (1 / (Q : ℝ)) *
        ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      field_simp [hQ_pos.ne']
    rw [h_lhs_eq] at h1
    exact h1
  calc ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) *
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖(∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
            (1 / (q.totient : ℂ)) * ∑ n ∈ I with Nat.Coprime n.natAbs q, c n‖ ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) := h_step1
    _ ≤ (Q : ℝ) * ∑ r ∈ Finset.Icc 1 Q,
          ∑ b' ∈ (Finset.range r).filter (fun b => Nat.Coprime b r), g ((b' : ℝ) / r) := h_group_Q
    _ ≤ (Q : ℝ) * (((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ I, ‖c n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h_ls hQ_pos.le
    _ = (Q : ℝ) * ((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ I, ‖c n‖ ^ 2 := by ring

/-- **Barban-Davenport-Halberstam theorem (unweighted Gallagher mean-square bound)**:
for `Q ≥ 1`, `M : ℤ`, `N : ℕ`, and any sequence `c : ℤ → ℂ`,
`∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (Nat.Coprime · q), ‖S(c, q, a) - (1 / φ(q)) S_cop(c, q)‖ ^ 2 ≤ ((1 + Real.log Q) / 2) * (Q ^ 2 + π * N) * ∑ n ∈ Ioc M (M + N), ‖c n‖ ^ 2`. -/
theorem barban_davenport_halberstam {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) (c : ℤ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖(∑ n ∈ Finset.Ioc M (M + N) with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
            (1 / (q.totient : ℂ)) *
              ∑ n ∈ Finset.Ioc M (M + N) with Nat.Coprime n.natAbs q, c n‖ ^ 2 ≤
      ((1 + Real.log Q) / 2) * ((Q : ℝ) ^ 2 + Real.pi * N) *
        ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  have hQ_ge1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_log_nonneg : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
  let C : ℝ := (1 + Real.log Q) / 2
  have hC_pos : 0 < C := by positivity
  let I := Finset.Ioc M (M + N)
  let g : ℝ → ℝ := fun α => ‖∑ n ∈ I, c n * BrunTitchmarsh.e ((n : ℝ) * α)‖ ^ 2
  have h_step1 : ∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖(∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
          (1 / (q.totient : ℂ)) * ∑ n ∈ I with Nat.Coprime n.natAbs q, c n‖ ^ 2 ≤
      ∑ q ∈ Finset.Icc 1 Q, (1 / (q : ℝ)) * ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have h_eq_g : ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) =
        ∑ b ∈ (Finset.range q).erase 0,
          ‖∑ n ∈ I, c n * BrunTitchmarsh.e ((n : ℝ) * (b : ℝ) / q)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [g, mul_div_assoc']
    rw [h_eq_g]
    exact coprime_variance_le_unrestricted (Finset.mem_Icc.mp hq).1 M N c
  have h_group := gcd_sum_grouping Q hQ (fun q => (1 / (q : ℝ)) / C)
    (fun q => div_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg q)) hC_pos.le) g
    (fun _ => sq_nonneg _) (fun r hr => by
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      by_cases hm : Q / r = 0
      · simp [hm]
      · have hm1 : 1 ≤ Q / r := Nat.pos_of_ne_zero hm
        have h_harm := harmonic_le_one_add_log (Q / r) hm1
        have hm_le_Q : ((Q / r : ℕ) : ℝ) ≤ Q := by exact_mod_cast Nat.div_le_self Q r
        have hm_pos : (0 : ℝ) < (Q / r : ℕ) := Nat.cast_pos.mpr hm1
        have h_log_le : Real.log ((Q / r : ℕ) : ℝ) ≤ Real.log Q :=
          Real.log_le_log hm_pos hm_le_Q
        have h_eq_sum : ∑ k ∈ Finset.Icc 1 (Q / r), (1 / ((k * r : ℕ) : ℝ)) / C =
            (1 / ((r : ℝ) * C)) * ∑ k ∈ Finset.Icc 1 (Q / r), (1 : ℝ) / k := by
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.cast_mul]
          field_simp
        rw [h_eq_sum]
        calc (1 / ((r : ℝ) * C)) * ∑ k ∈ Finset.Icc 1 (Q / r), (1 : ℝ) / k
            ≤ (1 / ((r : ℝ) * C)) * (1 + Real.log Q) :=
              mul_le_mul_of_nonneg_left (h_harm.trans (by linarith)) (by positivity)
          _ ≤ (1 / (2 * C)) * (1 + Real.log Q) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          _ = 1 := by
              dsimp [C]
              have h1_pos : 0 < 1 + Real.log Q := by linarith
              field_simp [h1_pos.ne'])
  have h_ls : ∑ r ∈ Finset.Icc 1 Q,
      ∑ b' ∈ (Finset.range r).filter (fun b => Nat.Coprime b r), g ((b' : ℝ) / r) ≤
      ((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ I, ‖c n‖ ^ 2 := by
    simpa only [g, I, mul_div_assoc'] using BrunTitchmarsh.arithmetic_large_sieve hQ M N c
  have h_group_C : ∑ q ∈ Finset.Icc 1 Q, (1 / (q : ℝ)) *
        ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) ≤
      C * ∑ r ∈ Finset.Icc 1 Q,
        ∑ b' ∈ (Finset.range r).filter (fun b => Nat.Coprime b r), g ((b' : ℝ) / r) := by
    have h1 := mul_le_mul_of_nonneg_left h_group hC_pos.le
    have h_lhs_eq : C * ∑ q ∈ Finset.Icc 1 Q, ((1 / (q : ℝ)) / C) *
        ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) =
        ∑ q ∈ Finset.Icc 1 Q, (1 / (q : ℝ)) *
          ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      field_simp [hC_pos.ne']
    rwa [h_lhs_eq] at h1
  calc ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖(∑ n ∈ I with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
            (1 / (q.totient : ℂ)) * ∑ n ∈ I with Nat.Coprime n.natAbs q, c n‖ ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q, (1 / (q : ℝ)) *
          ∑ b ∈ (Finset.range q).erase 0, g ((b : ℝ) / q) := h_step1
    _ ≤ C * ∑ r ∈ Finset.Icc 1 Q,
          ∑ b' ∈ (Finset.range r).filter (fun b => Nat.Coprime b r), g ((b' : ℝ) / r) := h_group_C
    _ ≤ C * (((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ I, ‖c n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h_ls hC_pos.le
    _ = ((1 + Real.log Q) / 2) * ((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ I, ‖c n‖ ^ 2 := by
        dsimp [C]; ring

/-- **Barban-Davenport-Halberstam theorem for primes**:
for `Q ≥ 1` and `N : ℕ`, writing `π(N; q, a)` for the number of primes `p ≤ N` with
`p ≡ a [MOD q]` and `π_cop(N; q)` for the number of primes `p ≤ N` coprime to `q`,
`∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (Nat.Coprime · q), (π(N; q, a) - π_cop(N; q) / φ(q)) ^ 2 ≤ ((1 + Real.log Q) / 2) * (Q ^ 2 + π * N) * N`. -/
theorem barban_davenport_halberstam_primes {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ((((Finset.Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) -
            (((Finset.Ioc 0 N).filter (fun p => p.Prime ∧ Nat.Coprime p q)).card : ℝ) /
              q.totient) ^ 2 ≤
      ((1 + Real.log Q) / 2) * ((Q : ℝ) ^ 2 + Real.pi * N) * N := by
  let c : ℤ → ℂ := fun n => if 0 < n ∧ n.natAbs.Prime then 1 else 0
  have h_bdh := barban_davenport_halberstam hQ 0 N c
  have h_c_sum : ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + N), ‖c n‖ ^ 2 ≤ (N : ℝ) := by
    calc ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + N), ‖c n‖ ^ 2
        ≤ ∑ _ ∈ Finset.Ioc (0 : ℤ) (0 + N), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hn : 0 < n ∧ n.natAbs.Prime <;> simp [c, hn]
      _ = ((Finset.Ioc (0 : ℤ) (0 + N)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (N : ℝ) := by
          rw [Int.card_Ioc]
          have : (0 : ℤ) + N - 0 = N := by omega
          rw [this]
          simp
  have h_lhs_eq : ∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ((((Finset.Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) -
          (((Finset.Ioc 0 N).filter (fun p => p.Prime ∧ Nat.Coprime p q)).card : ℝ) /
            q.totient) ^ 2 =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖(∑ n ∈ Finset.Ioc (0 : ℤ) (0 + N) with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) -
            (1 / (q.totient : ℂ)) *
              ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + N) with Nat.Coprime n.natAbs q, c n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun a ha => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have h_s1 : (∑ n ∈ Finset.Ioc (0 : ℤ) (0 + N) with ((n : ℤ) : ZMod q) = (a : ZMod q), c n) =
        (((Finset.Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℂ) := by
      have h_filt : (Finset.Ioc (0 : ℤ) (0 + N)).filter (fun n => ((n : ℤ) : ZMod q) = (a : ZMod q) ∧
          (0 < n ∧ n.natAbs.Prime)) =
          ((Finset.Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).image (Int.ofNat) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Int.ofNat_eq_natCast]
        constructor
        · rintro ⟨⟨hn0, hnN⟩, h_zmod, _, hp⟩
          refine ⟨n.natAbs, ⟨⟨?_, ?_⟩, hp, ?_⟩, Int.natAbs_of_nonneg hn0.le⟩
          · omega
          · omega
          · rw [← ZMod.natCast_eq_natCast_iff]
            have h_eq_z : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn0.le
            rw [← h_eq_z] at h_zmod
            simpa using h_zmod
        · rintro ⟨p, ⟨⟨hp0, hpN⟩, hp, hmod⟩, rfl⟩
          refine ⟨⟨by omega, by omega⟩, ?_, by omega, by simpa using hp⟩
          rw [← ZMod.natCast_eq_natCast_iff] at hmod
          simpa using hmod
      have h_sum_filt : ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + N) with ((n : ℤ) : ZMod q) = (a : ZMod q), c n =
          ∑ _ ∈ (Finset.Ioc (0 : ℤ) (0 + N)).filter (fun n => ((n : ℤ) : ZMod q) = (a : ZMod q) ∧
            (0 < n ∧ n.natAbs.Prime)), (1 : ℂ) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h1 : ((n : ℤ) : ZMod q) = (a : ZMod q) <;>
          by_cases h2 : 0 < n ∧ n.natAbs.Prime <;>
          simp [c, h1, h2]
      rw [h_sum_filt, h_filt, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h)]
    have h_s2 : (∑ n ∈ Finset.Ioc (0 : ℤ) (0 + N) with Nat.Coprime n.natAbs q, c n) =
        (((Finset.Ioc 0 N).filter (fun p => p.Prime ∧ Nat.Coprime p q)).card : ℂ) := by
      have h_filt : (Finset.Ioc (0 : ℤ) (0 + N)).filter (fun n => Nat.Coprime n.natAbs q ∧
          (0 < n ∧ n.natAbs.Prime)) =
          ((Finset.Ioc 0 N).filter (fun p => p.Prime ∧ Nat.Coprime p q)).image (Int.ofNat) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Int.ofNat_eq_natCast]
        constructor
        · rintro ⟨⟨hn0, hnN⟩, h_cop, _, hp⟩
          exact ⟨n.natAbs, ⟨⟨by omega, by omega⟩, hp, h_cop⟩, Int.natAbs_of_nonneg hn0.le⟩
        · rintro ⟨p, ⟨⟨hp0, hpN⟩, hp, hcop⟩, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by simpa using hcop, by omega, by simpa using hp⟩
      have h_sum_filt : ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + N) with Nat.Coprime n.natAbs q, c n =
          ∑ _ ∈ (Finset.Ioc (0 : ℤ) (0 + N)).filter (fun n => Nat.Coprime n.natAbs q ∧
            (0 < n ∧ n.natAbs.Prime)), (1 : ℂ) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h1 : Nat.Coprime n.natAbs q <;>
          by_cases h2 : 0 < n ∧ n.natAbs.Prime <;>
          simp [c, h1, h2]
      rw [h_sum_filt, h_filt, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h)]
    rw [h_s1, h_s2]
    have h_real_norm : ∀ x y : ℝ, ‖(x : ℂ) - (1 / (q.totient : ℂ)) * (y : ℂ)‖ ^ 2 =
        (x - y / q.totient) ^ 2 := by
      intro x y
      have h_eq : (x : ℂ) - (1 / (q.totient : ℂ)) * (y : ℂ) = ((x - y / q.totient : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (h_real_norm _ _).symm
  rw [h_lhs_eq]
  have hQ_ge1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_log_nonneg : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
  exact h_bdh.trans (mul_le_mul_of_nonneg_left h_c_sum (by positivity))

end

end BarbanDavenportHalberstam
