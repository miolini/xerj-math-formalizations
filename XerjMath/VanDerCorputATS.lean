/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import XerjMath.BrunTitchmarsh

/-!
# ATS Theorem (van der Corput Exponential Sum Bounds)

This file formalizes the two foundational exponential sum bounds of van der Corput's
method (the ATS / van der Corput differencing and first-derivative bounds):

* `VanDerCorputATS.weyl_van_der_corput`: The Weyl-van der Corput differencing
  inequality for any complex sequence `z : ℕ → ℂ` and shift parameter `H ≥ 1`:
  `‖∑ n ∈ Icc 1 N, z n‖ ^ 2 ≤ ((N + H - 1 : ℕ) / H) * (∑ n ∈ Icc 1 N, ‖z n‖ ^ 2 + 2 * ∑ h ∈ Icc 1 (H - 1), (1 - h / H) * ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖)`.
* `VanDerCorputATS.kusmin_landau`: The Kusmin-Landau first-derivative exponential
  sum bound for `f : ℕ → ℝ` with monotone differences `λ ≤ f (n + 1) - f n ≤ 1 - λ`
  (`0 < λ ≤ 1 / 2`):
  `‖∑ n ∈ Icc a b, BrunTitchmarsh.e (f n)‖ ≤ Real.cos (Real.pi * lam / 2) / Real.sin (Real.pi * lam / 2)`.
* `VanDerCorputATS.kusmin_landau_inv_sin`: Corollary `≤ 1 / Real.sin (Real.pi * lam / 2)`.
* `VanDerCorputATS.kusmin_landau_inv_linear`: Corollary `≤ 2 / (Real.pi * lam)`.
-/

namespace VanDerCorputATS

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

/-- **Weyl-van der Corput differencing inequality**:
for `N : ℕ`, `H : ℕ` with `1 ≤ H`, and `z : ℕ → ℂ`,
`‖∑ n ∈ Icc 1 N, z n‖ ^ 2 ≤ ((N + H - 1 : ℕ) / H) * (∑ n ∈ Icc 1 N, ‖z n‖ ^ 2 + 2 * ∑ h ∈ Icc 1 (H - 1), (1 - h / H) * ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖)`. -/
theorem weyl_van_der_corput (N : ℕ) {H : ℕ} (hH : 1 ≤ H) (z : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 ≤
      (((N + H - 1 : ℕ) : ℝ) / (H : ℝ)) *
        (∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 +
          2 * ∑ h ∈ Finset.Icc 1 (H - 1),
            (1 - (h : ℝ) / (H : ℝ)) *
              ‖∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)‖) := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  let z' : ℤ → ℂ := fun n => if 1 ≤ n ∧ n ≤ (N : ℤ) then z n.toNat else 0
  let M_set := Finset.Icc (2 - (H : ℤ)) (N : ℤ)
  have hM_card : M_set.card = N + H - 1 := by
    rw [Int.card_Icc]
    omega
  have h_shift_sum : (H : ℂ) * ∑ n ∈ Finset.Icc 1 N, z n =
      ∑ m ∈ M_set, ∑ h ∈ Finset.range H, z' (m + (h : ℤ)) := by
    have h_swap : ∑ m ∈ M_set, ∑ h ∈ Finset.range H, z' (m + (h : ℤ)) =
        ∑ h ∈ Finset.range H, ∑ m ∈ M_set, z' (m + (h : ℤ)) := Finset.sum_comm
    rw [h_swap]
    have h_each : ∀ h ∈ Finset.range H,
        ∑ m ∈ M_set, z' (m + (h : ℤ)) = ∑ n ∈ Finset.Icc 1 N, z n := by
      intro h hh
      have hh_lt : h < H := Finset.mem_range.mp hh
      have h_filt : (M_set.filter (fun m => 1 ≤ m + (h : ℤ) ∧ m + (h : ℤ) ≤ (N : ℤ))).image
          (fun m => (m + (h : ℤ)).toNat) = Finset.Icc 1 N := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, M_set]
        constructor
        · rintro ⟨m, ⟨⟨_, _⟩, _, _⟩, rfl⟩
          omega
        · rintro ⟨hn1, hn2⟩
          refine ⟨(n : ℤ) - (h : ℤ), ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
      have h_eq1 : ∑ m ∈ M_set, z' (m + (h : ℤ)) =
          ∑ m ∈ M_set.filter (fun m => 1 ≤ m + (h : ℤ) ∧ m + (h : ℤ) ≤ (N : ℤ)),
            z (m + (h : ℤ)).toNat := by
        rw [Finset.sum_filter]
      rw [h_eq1, ← h_filt, Finset.sum_image]
      intro m₁ hm₁ m₂ hm₂ h_eq
      have h1 := (Finset.mem_filter.mp hm₁).2.1
      have h2 := (Finset.mem_filter.mp hm₂).2.1
      have h_eq' : ((m₁ + (h : ℤ)).toNat : ℤ) = ((m₂ + (h : ℤ)).toNat : ℤ) := congrArg Int.ofNat h_eq
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h_eq'
      omega
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h_cs : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 ≤
      ((N + H - 1 : ℕ) : ℝ) * ∑ m ∈ M_set, ‖∑ h ∈ Finset.range H, z' (m + (h : ℤ))‖ ^ 2 := by
    have h1 : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 =
        ‖(H : ℂ) * ∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    rw [h1, h_shift_sum]
    calc ‖∑ m ∈ M_set, ∑ h ∈ Finset.range H, z' (m + (h : ℤ))‖ ^ 2
        ≤ (∑ m ∈ M_set, ‖∑ h ∈ Finset.range H, z' (m + (h : ℤ))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (M_set.card : ℝ) * ∑ m ∈ M_set, ‖∑ h ∈ Finset.range H, z' (m + (h : ℤ))‖ ^ 2 := by
          have h_cs_sum := Finset.sum_mul_sq_le_sq_mul_sq M_set (fun _ => (1 : ℝ))
            (fun m => ‖∑ h ∈ Finset.range H, z' (m + (h : ℤ))‖)
          simpa using h_cs_sum
      _ = ((N + H - 1 : ℕ) : ℝ) * ∑ m ∈ M_set, ‖∑ h ∈ Finset.range H, z' (m + (h : ℤ))‖ ^ 2 := by
          rw [hM_card]
  have h_expand : ∑ m ∈ M_set, ‖∑ h ∈ Finset.range H, z' (m + (h : ℤ))‖ ^ 2 ≤
      (H : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 +
        2 * ∑ h ∈ Finset.Icc 1 (H - 1),
          ((H - h : ℕ) : ℝ) * ‖∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)‖ := by
    have h_eq_c : ((∑ m ∈ M_set, ‖∑ h ∈ Finset.range H, z' (m + (h : ℤ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          ∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ))) := by
      push_cast
      have h_term : ∀ m : ℤ, (‖∑ h ∈ Finset.range H, z' (m + (h : ℤ))‖ ^ 2 : ℂ) =
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ))) := by
        intro m
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          ← Complex.star_def, star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => by ring
      simp_rw [h_term]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
    have h_re_eq : ∑ m ∈ M_set, ‖∑ h ∈ Finset.range H, z' (m + (h : ℤ))‖ ^ 2 =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re := by
      have h_re_sq : ∀ r : ℝ, ((r : ℂ) ^ 2).re = r ^ 2 := fun r => by norm_cast
      have h2 := congrArg Complex.re h_eq_c
      simpa [Complex.re_sum, h_re_sq] using h2
    rw [h_re_eq]
    have h_diag_sum : ∀ h ∈ Finset.range H,
        (∑ m ∈ M_set, z' (m + (h : ℤ)) * star (z' (m + (h : ℤ)))).re =
          ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 := by
      intro h hh
      have hh_lt : h < H := Finset.mem_range.mp hh
      have h_re_norm : ∀ m : ℤ, (z' (m + (h : ℤ)) * star (z' (m + (h : ℤ)))).re =
          ‖z' (m + (h : ℤ))‖ ^ 2 := by
        intro m
        have h1 : z' (m + (h : ℤ)) * star (z' (m + (h : ℤ))) = (‖z' (m + (h : ℤ))‖ ^ 2 : ℂ) := by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
            ← Complex.star_def, mul_comm]
        rw [h1]
        norm_cast
      rw [Complex.re_sum]
      simp_rw [h_re_norm]
      have h_filt : (M_set.filter (fun m => 1 ≤ m + (h : ℤ) ∧ m + (h : ℤ) ≤ (N : ℤ))).image
          (fun m => (m + (h : ℤ)).toNat) = Finset.Icc 1 N := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, M_set]
        constructor
        · rintro ⟨m, ⟨⟨hm1, hm2⟩, hn1, hn2⟩, rfl⟩; omega
        · rintro ⟨hn1, hn2⟩
          refine ⟨(n : ℤ) - (h : ℤ), ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
      have h_eq1 : ∑ m ∈ M_set, ‖z' (m + (h : ℤ))‖ ^ 2 =
          ∑ m ∈ M_set.filter (fun m => 1 ≤ m + (h : ℤ) ∧ m + (h : ℤ) ≤ (N : ℤ)),
            ‖z (m + (h : ℤ)).toNat‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : 1 ≤ m + (h : ℤ) ∧ m + (h : ℤ) ≤ (N : ℤ) <;> simp [z', hm]
      rw [h_eq1, ← h_filt, Finset.sum_image]
      intro m₁ hm₁ m₂ hm₂ h_eq
      have h1 := (Finset.mem_filter.mp hm₁).2.1
      have h2 := (Finset.mem_filter.mp hm₂).2.1
      have h_eq' : ((m₁ + (h : ℤ)).toNat : ℤ) = ((m₂ + (h : ℤ)).toNat : ℤ) := congrArg Int.ofNat h_eq
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h_eq'
      omega
    have h_off_sum : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H, h₂ < h₁ →
        ∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ))) =
          ∑ n ∈ Finset.Icc 1 (N - (h₁ - h₂)), z (n + (h₁ - h₂)) * star (z n) := by
      intro h₁ hh₁ h₂ hh₂ h21
      have hh₁_lt : h₁ < H := Finset.mem_range.mp hh₁
      have hh₂_lt : h₂ < H := Finset.mem_range.mp hh₂
      set d := h₁ - h₂
      have hd_pos : 1 ≤ d := by omega
      have h_filt : (M_set.filter (fun m =>
          (1 ≤ m + (h₁ : ℤ) ∧ m + (h₁ : ℤ) ≤ (N : ℤ)) ∧
          (1 ≤ m + (h₂ : ℤ) ∧ m + (h₂ : ℤ) ≤ (N : ℤ)))).image
          (fun m => (m + (h₂ : ℤ)).toNat) = Finset.Icc 1 (N - d) := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, M_set]
        constructor
        · rintro ⟨m, ⟨⟨hm1, hm2⟩, ⟨ha1, ha2⟩, hb1, hb2⟩, rfl⟩; omega
        · rintro ⟨hn1, hn2⟩
          refine ⟨(n : ℤ) - (h₂ : ℤ),
            ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
      have h_eq1 : ∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ))) =
          ∑ m ∈ M_set.filter (fun m =>
            (1 ≤ m + (h₁ : ℤ) ∧ m + (h₁ : ℤ) ≤ (N : ℤ)) ∧
            (1 ≤ m + (h₂ : ℤ) ∧ m + (h₂ : ℤ) ≤ (N : ℤ))),
            z ((m + (h₂ : ℤ)).toNat + d) * star (z (m + (h₂ : ℤ)).toNat) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases h1 : 1 ≤ m + (h₁ : ℤ) ∧ m + (h₁ : ℤ) ≤ (N : ℤ) <;>
          by_cases h2 : 1 ≤ m + (h₂ : ℤ) ∧ m + (h₂ : ℤ) ≤ (N : ℤ)
        · simp only [z', h1, h2, and_self, ↓reduceIte]
          congr 2
          omega
        · simp [z', h1, h2]
        · simp [z', h1, h2]
        · simp [z', h1, h2]
      rw [h_eq1, ← h_filt, Finset.sum_image]
      intro m₁ hm₁ m₂ hm₂ h_eq
      have h1 := (Finset.mem_filter.mp hm₁).2.2.1
      have h2 := (Finset.mem_filter.mp hm₂).2.2.1
      have h_eq' : ((m₁ + (h₂ : ℤ)).toNat : ℤ) = ((m₂ + (h₂ : ℤ)).toNat : ℤ) := congrArg Int.ofNat h_eq
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h_eq'
      omega
    -- Split `range H ×ˢ range H` into `h₁ = h₂`, `h₂ < h₁`, and `h₁ < h₂`
    have h_split_pairs : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re =
        (∑ h ∈ Finset.range H, (∑ m ∈ M_set, z' (m + (h : ℤ)) * star (z' (m + (h : ℤ)))).re) +
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            if h₁ = h₂ then 0 else
              (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re := by
      have h_each : ∀ h₁ ∈ Finset.range H,
          (∑ h₂ ∈ Finset.range H,
            (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re) =
          (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₁ : ℤ)))).re +
          ∑ h₂ ∈ Finset.range H,
            if h₁ = h₂ then 0 else
              (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re := by
        intro h₁ hh₁
        rw [← Finset.add_sum_erase (Finset.range H) _ hh₁]
        congr 1
        rw [← Finset.add_sum_erase (Finset.range H) _ hh₁]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
        have hne : h₁ ≠ h₂ := (Finset.mem_erase.mp hh₂).1.symm
        simp [hne]
      rw [Finset.sum_congr rfl h_each, Finset.sum_add_distrib]
    rw [h_split_pairs]
    have h_diag_total : ∑ h ∈ Finset.range H,
        (∑ m ∈ M_set, z' (m + (h : ℤ)) * star (z' (m + (h : ℤ)))).re =
        (H : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 := by
      rw [Finset.sum_congr rfl h_diag_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h_diag_total]
    gcongr
    have h_off_le : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          (if h₁ = h₂ then 0 else
            (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re) ≤
        2 * ∑ h ∈ Finset.Icc 1 (H - 1),
          ((H - h : ℕ) : ℝ) * ‖∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)‖ := by
      have h_symm_re : ∀ h₁ h₂ : ℕ,
          (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re =
            (∑ m ∈ M_set, z' (m + (h₂ : ℤ)) * star (z' (m + (h₁ : ℤ)))).re := by
        intro h₁ h₂
        have h_conj : ∑ m ∈ M_set, z' (m + (h₂ : ℤ)) * star (z' (m + (h₁ : ℤ))) =
            star (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [star_mul]
        rw [h_conj, Complex.star_def, Complex.conj_re]
      have h_split_gt : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            (if h₁ = h₂ then 0 else
              (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re) =
          2 * ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range h₁,
            (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re := by
        have h_split_1 : ∀ h₁ ∈ Finset.range H,
            ∑ h₂ ∈ Finset.range H,
              (if h₁ = h₂ then 0 else
                (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re) =
            (∑ h₂ ∈ Finset.range h₁,
              (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re) +
            ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂),
              (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re := by
          intro h₁ hh₁
          have hh₁_lt : h₁ < H := Finset.mem_range.mp hh₁
          have h_part : Finset.range H = insert h₁ (Finset.range h₁ ∪
              (Finset.range H).filter (fun h₂ => h₁ < h₂)) := by
            ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range,
              Finset.mem_filter]; omega
          have h_disj1 : h₁ ∉ Finset.range h₁ ∪ (Finset.range H).filter (fun h₂ => h₁ < h₂) := by
            simp
          have h_disj2 : Disjoint (Finset.range h₁) ((Finset.range H).filter (fun h₂ => h₁ < h₂)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rw [Finset.mem_range] at hx1
            rw [Finset.mem_filter] at hx2
            omega
          conv_lhs => rw [h_part, Finset.sum_insert h_disj1, Finset.sum_union h_disj2]
          simp only [↓reduceIte, zero_add]
          congr 1
          · refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
            have hne : h₁ ≠ h₂ := by have := Finset.mem_range.mp hh₂; omega
            simp [hne]
          · refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
            have hne : h₁ ≠ h₂ := by have := (Finset.mem_filter.mp hh₂).2; omega
            simp [hne]
        rw [Finset.sum_congr rfl h_split_1, Finset.sum_add_distrib]
        have h_swap_gt : ∑ h₁ ∈ Finset.range H,
            ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂),
              (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re =
            ∑ h₂ ∈ Finset.range H, ∑ h₁ ∈ Finset.range h₂,
              (∑ m ∈ M_set, z' (m + (h₂ : ℤ)) * star (z' (m + (h₁ : ℤ)))).re := by
          have h_eq_filt : ∀ h₁ : ℕ, ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂),
              (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re =
              ∑ h₂ ∈ Finset.range H, if h₁ < h₂ then
                (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re else 0 :=
            fun h₁ => Finset.sum_filter _ _
          simp_rw [h_eq_filt]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
          have hh₂_lt : h₂ < H := Finset.mem_range.mp hh₂
          rw [← Finset.sum_filter]
          have h_f : (Finset.range H).filter (fun h₁ => h₁ < h₂) = Finset.range h₂ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [h_f]
          refine Finset.sum_congr rfl fun h₁ _ => h_symm_re h₁ h₂
        rw [h_swap_gt, two_mul]
      rw [h_split_gt]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      -- Re-index `(h₁, h₂)` with `h₂ < h₁ < H` by `h = h₁ - h₂ ∈ Icc 1 (H - 1)` and `h₂ ∈ range (H - h)`
      have h_reindex : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range h₁,
            (∑ m ∈ M_set, z' (m + (h₁ : ℤ)) * star (z' (m + (h₂ : ℤ)))).re =
          ∑ h ∈ Finset.Icc 1 (H - 1), ∑ h₂ ∈ Finset.range (H - h),
            (∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)).re := by
        rw [Finset.sum_sigma' (Finset.range H) (fun h₁ => Finset.range h₁),
          Finset.sum_sigma' (Finset.Icc 1 (H - 1)) (fun h => Finset.range (H - h))]
        refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨h₁, h₂⟩ hp
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
          dsimp only at hp
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
          dsimp only
          omega
        · rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb h_eq
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at ha hb
          dsimp only at ha hb
          have h_fst : a₁ - a₂ = b₁ - b₂ := congrArg Sigma.fst h_eq
          have h_snd : a₂ = b₂ := by
            have := congrArg Sigma.snd h_eq
            simpa using this
          have ha2 : a₂ < a₁ := ha.2
          have hb2 : b₂ < b₁ := hb.2
          have h_eq1 : a₁ = b₁ := by
            have h1 : a₁ = a₁ - a₂ + a₂ := (Nat.sub_add_cancel ha2.le).symm
            have h2 : b₁ = b₁ - b₂ + b₂ := (Nat.sub_add_cancel hb2.le).symm
            rw [h1, h2, h_fst, h_snd]
          exact Sigma.ext h_eq1 (heq_of_eq h_snd)
        · rintro ⟨h, h₂⟩ hh
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hh
          dsimp only at hh
          refine ⟨⟨h + h₂, h₂⟩, ?_, ?_⟩
          · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
          · exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
        · rintro ⟨h₁, h₂⟩ hp
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
          dsimp only at hp
          rw [h_off_sum h₁ (Finset.mem_range.mpr hp.1) h₂ (Finset.mem_range.mpr (by omega)) hp.2]
      rw [h_reindex]
      refine Finset.sum_le_sum fun h _ => ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg _)
    exact h_off_le
  have h_div := div_le_div_of_nonneg_right (h_cs.trans (mul_le_mul_of_nonneg_left h_expand (Nat.cast_nonneg _)))
    (sq_nonneg (H : ℝ))
  have h_lhs_eq : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 / (H : ℝ) ^ 2 =
      ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 := by
    field_simp [hH_pos.ne']
  rw [h_lhs_eq] at h_div
  refine h_div.trans_eq ?_
  have h_term : ∀ h ∈ Finset.Icc 1 (H - 1),
      ((H - h : ℕ) : ℝ) * ‖∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)‖ / (H : ℝ) =
        (1 - (h : ℝ) / (H : ℝ)) * ‖∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)‖ := by
    intro h hh
    have hh_le : h ≤ H := by have := (Finset.mem_Icc.mp hh).2; omega
    rw [Nat.cast_sub hh_le]
    field_simp [hH_pos.ne']
  have h_sum_div : (∑ h ∈ Finset.Icc 1 (H - 1),
        ((H - h : ℕ) : ℝ) * ‖∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)‖) / (H : ℝ) =
      ∑ h ∈ Finset.Icc 1 (H - 1),
        (1 - (h : ℝ) / (H : ℝ)) * ‖∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)‖ := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl h_term
  calc (((N + H - 1 : ℕ) : ℝ) * ((H : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 +
          2 * ∑ h ∈ Finset.Icc 1 (H - 1),
            ((H - h : ℕ) : ℝ) * ‖∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)‖)) / (H : ℝ) ^ 2
      = (((N + H - 1 : ℕ) : ℝ) / (H : ℝ)) * (∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 +
          2 * ((∑ h ∈ Finset.Icc 1 (H - 1),
            ((H - h : ℕ) : ℝ) * ‖∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)‖) / (H : ℝ))) := by
          field_simp [hH_pos.ne']
    _ = (((N + H - 1 : ℕ) : ℝ) / (H : ℝ)) * (∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 +
          2 * ∑ h ∈ Finset.Icc 1 (H - 1),
            (1 - (h : ℝ) / (H : ℝ)) * ‖∑ n ∈ Finset.Icc 1 (N - h), z (n + h) * star (z n)‖) := by
          rw [h_sum_div]

/-- Trigonometric identity for `1 / (e t - 1)` when `0 < t < 1`:
`1 / (BrunTitchmarsh.e t - 1) = -1 / 2 - (Complex.I / 2) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t))`. -/
private lemma inv_e_sub_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 : ℂ) / (BrunTitchmarsh.e t - 1) =
      (-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) := by
  have h_sin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos])
  have h_e_half : BrunTitchmarsh.e t =
      BrunTitchmarsh.e (t / 2) * BrunTitchmarsh.e (t / 2) := by
    rw [← e_add]
    congr 1
    ring
  have h_e_half_inv : BrunTitchmarsh.e (t / 2) * BrunTitchmarsh.e (-(t / 2)) = 1 := by
    rw [← e_add, add_neg_cancel]
    simp [BrunTitchmarsh.e]
  have h_diff : BrunTitchmarsh.e (t / 2) - BrunTitchmarsh.e (-(t / 2)) =
      2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    simp only [BrunTitchmarsh.e]
    rw [show (2 * ↑Real.pi * Complex.I * ↑(t / 2) : ℂ) = ↑(Real.pi * t) * Complex.I by
          push_cast; ring,
      show (2 * ↑Real.pi * Complex.I * ↑(-(t / 2)) : ℂ) = ↑(-(Real.pi * t)) * Complex.I by
          push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
    ring
  have h_sum : BrunTitchmarsh.e (t / 2) + BrunTitchmarsh.e (-(t / 2)) =
      2 * (Real.cos (Real.pi * t) : ℂ) := by
    simp only [BrunTitchmarsh.e]
    rw [show (2 * ↑Real.pi * Complex.I * ↑(t / 2) : ℂ) = ↑(Real.pi * t) * Complex.I by
          push_cast; ring,
      show (2 * ↑Real.pi * Complex.I * ↑(-(t / 2)) : ℂ) = ↑(-(Real.pi * t)) * Complex.I by
          push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
    ring
  have h_ne0 : BrunTitchmarsh.e t - 1 ≠ 0 := by
    intro h0
    have h1 : BrunTitchmarsh.e (t / 2) * (BrunTitchmarsh.e (t / 2) - BrunTitchmarsh.e (-(t / 2))) = 0 := by
      calc BrunTitchmarsh.e (t / 2) * (BrunTitchmarsh.e (t / 2) - BrunTitchmarsh.e (-(t / 2)))
          = BrunTitchmarsh.e (t / 2) * BrunTitchmarsh.e (t / 2) -
              BrunTitchmarsh.e (t / 2) * BrunTitchmarsh.e (-(t / 2)) := by ring
        _ = BrunTitchmarsh.e t - 1 := by rw [← h_e_half, h_e_half_inv]
        _ = 0 := h0
    rw [h_diff] at h1
    have h_e0 : BrunTitchmarsh.e (t / 2) ≠ 0 := Complex.exp_ne_zero _
    have h_s0 : (2 * Complex.I * (Real.sin (Real.pi * t) : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
      exact Complex.ofReal_ne_zero.mpr h_sin_pos.ne'
    exact mul_ne_zero h_e0 h_s0 h1
  rw [div_eq_iff h_ne0]
  have h_factor : BrunTitchmarsh.e t - 1 =
      BrunTitchmarsh.e (t / 2) * (2 * Complex.I * (Real.sin (Real.pi * t) : ℂ)) := by
    rw [← h_diff]
    calc BrunTitchmarsh.e t - 1
        = BrunTitchmarsh.e (t / 2) * BrunTitchmarsh.e (t / 2) -
            BrunTitchmarsh.e (t / 2) * BrunTitchmarsh.e (-(t / 2)) := by rw [← h_e_half, h_e_half_inv]
      _ = BrunTitchmarsh.e (t / 2) * (BrunTitchmarsh.e (t / 2) - BrunTitchmarsh.e (-(t / 2))) := by ring
  rw [h_factor]
  have h_sin_c : (Real.sin (Real.pi * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h_sin_pos.ne'
  calc (1 : ℂ) = BrunTitchmarsh.e (t / 2) * BrunTitchmarsh.e (-(t / 2)) := h_e_half_inv.symm
    _ = ((-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) *
          (BrunTitchmarsh.e (t / 2) * (2 * Complex.I * (Real.sin (Real.pi * t) : ℂ))) := by
          have h_id : ((-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) *
              (2 * Complex.I * (Real.sin (Real.pi * t) : ℂ)) =
              (Real.cos (Real.pi * t) : ℂ) - Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
            rw [Complex.ofReal_div]
            field_simp [h_sin_c]
            ring_nf
            rw [Complex.I_sq]
            ring
          have h_neg_half : BrunTitchmarsh.e (-(t / 2)) =
              (Real.cos (Real.pi * t) : ℂ) - Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
            have h_add_sub := congrArg₂ (· - ·) h_sum h_diff
            have h_eq : (2 : ℂ) * BrunTitchmarsh.e (-(t / 2)) =
                2 * (Real.cos (Real.pi * t) : ℂ) - 2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
              linear_combination h_add_sub
            linear_combination h_eq / 2
          rw [h_neg_half, ← h_id]
          ring

/-- **Kusmin-Landau first-derivative exponential sum bound**:
for `a ≤ b : ℕ`, `f : ℕ → ℝ`, and `0 < lam ≤ 1 / 2` such that the differences
`Δ n = f (n + 1) - f n` satisfy `lam ≤ Δ n ≤ 1 - lam` and are monotonically
nondecreasing on `Finset.Ico a b`,
`‖∑ n ∈ Finset.Icc a b, BrunTitchmarsh.e (f n)‖ ≤ Real.cos (Real.pi * lam / 2) / Real.sin (Real.pi * lam / 2)`. -/
theorem kusmin_landau {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / 2)
    (h_bounds : ∀ n ∈ Finset.Ico a b, lam ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - lam)
    (h_mono : ∀ n ∈ Finset.Ico a b, ∀ m ∈ Finset.Ico a b,
      n ≤ m → f (n + 1) - f n ≤ f (m + 1) - f m) :
    ‖∑ n ∈ Finset.Icc a b, BrunTitchmarsh.e (f n)‖ ≤
      Real.cos (Real.pi * lam / 2) / Real.sin (Real.pi * lam / 2) := by
  have h_sin_lam_pos : 0 < Real.sin (Real.pi * lam / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have h_cot_ge1 : 1 ≤ Real.cos (Real.pi * lam / 2) / Real.sin (Real.pi * lam / 2) := by
    rw [le_div_iff₀ h_sin_lam_pos, one_mul]
    have h_cos_eq : Real.cos (Real.pi * lam / 2) = Real.sin (Real.pi / 2 - Real.pi * lam / 2) :=
      (Real.sin_pi_div_two_sub _).symm
    rw [h_cos_eq]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by nlinarith only [Real.pi_pos, hlam_pos, hlam_le], by nlinarith only [Real.pi_pos, hlam_pos, hlam_le]⟩
      ⟨by nlinarith only [Real.pi_pos, hlam_pos, hlam_le], by nlinarith only [Real.pi_pos, hlam_pos, hlam_le]⟩
      (by nlinarith only [Real.pi_pos, hlam_pos, hlam_le])
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp only [Finset.Icc_self, Finset.sum_singleton]
    have h_norm1 : ‖BrunTitchmarsh.e (f a)‖ = 1 := by
      simp only [BrunTitchmarsh.e]
      rw [show (2 * ↑Real.pi * Complex.I * ↑(f a) : ℂ) = ↑(2 * Real.pi * f a) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    linarith
  -- Now `a < b`, apply Abel summation on `∑ n ∈ Finset.Ico a b, e (f n)`
  let Δ : ℕ → ℝ := fun n => f (n + 1) - f n
  let cotPi : ℝ → ℝ := fun t => Real.cos (Real.pi * t) / Real.sin (Real.pi * t)
  let c : ℕ → ℂ := fun n => (-1 / 2 : ℂ) - (Complex.I / 2) * (cotPi (Δ n) : ℂ)
  have h_term : ∀ n ∈ Finset.Ico a b,
      BrunTitchmarsh.e (f n) = c n * (BrunTitchmarsh.e (f (n + 1)) - BrunTitchmarsh.e (f n)) := by
    intro n hn
    have hΔ_b := h_bounds n hn
    have hΔ0 : 0 < Δ n := lt_of_lt_of_le hlam_pos hΔ_b.1
    have hΔ1 : Δ n < 1 := lt_of_le_of_lt hΔ_b.2 (by linarith)
    have h_inv := inv_e_sub_one hΔ0 hΔ1
    have h_diff_e : BrunTitchmarsh.e (f (n + 1)) - BrunTitchmarsh.e (f n) =
        BrunTitchmarsh.e (f n) * (BrunTitchmarsh.e (Δ n) - 1) := by
      have h_f1 : f (n + 1) = f n + Δ n := by dsimp [Δ]; ring
      rw [h_f1, e_add]
      ring
    have h_ne0 : BrunTitchmarsh.e (Δ n) - 1 ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h_inv
      have h_im := congrArg Complex.re h_inv
      simp only [Complex.zero_re, Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        Complex.ofReal_im] at h_im
      linarith
    rw [h_diff_e]
    dsimp [c, cotPi]
    rw [← h_inv]
    field_simp [h_ne0]
  have h_sum_split : ∑ n ∈ Finset.Icc a b, BrunTitchmarsh.e (f n) =
      (∑ n ∈ Finset.Ico a b, BrunTitchmarsh.e (f n)) + BrunTitchmarsh.e (f b) := by
    rw [← Finset.insert_right_Ico hab, Finset.sum_insert Finset.right_notMem_Ico, add_comm]
  have h_abel : ∑ n ∈ Finset.Ico a b, BrunTitchmarsh.e (f n) =
      c (b - 1) * BrunTitchmarsh.e (f b) - c a * BrunTitchmarsh.e (f a) -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * BrunTitchmarsh.e (f (n + 1)) := by
    rw [Finset.sum_congr rfl h_term]
    have h_expand : ∑ n ∈ Finset.Ico a b, c n * (BrunTitchmarsh.e (f (n + 1)) - BrunTitchmarsh.e (f n)) =
        (∑ n ∈ Finset.Ico a b, c n * BrunTitchmarsh.e (f (n + 1))) -
          ∑ n ∈ Finset.Ico a b, c n * BrunTitchmarsh.e (f n) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h_expand]
    have h_s1 : ∑ n ∈ Finset.Ico a b, c n * BrunTitchmarsh.e (f (n + 1)) =
        c (b - 1) * BrunTitchmarsh.e (f b) +
          ∑ n ∈ Finset.Ico a (b - 1), c n * BrunTitchmarsh.e (f (n + 1)) := by
      have h_eq : Finset.Ico a b = insert (b - 1) (Finset.Ico a (b - 1)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h_eq, Finset.sum_insert (by simp)]
      have hb_eq : b - 1 + 1 = b := by omega
      rw [hb_eq]
    have h_s2 : ∑ n ∈ Finset.Ico a b, c n * BrunTitchmarsh.e (f n) =
        c a * BrunTitchmarsh.e (f a) +
          ∑ n ∈ Finset.Ico a (b - 1), c (n + 1) * BrunTitchmarsh.e (f (n + 1)) := by
      have h_eq : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h_eq, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ h_eq; simp only [Finset.mem_Ico] at hn₁ hn₂; omega
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        have hn1 : n - 1 + 1 = n := by omega
        conv_rhs => rw [hn1]
    rw [h_s1, h_s2]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [h_sum_split, h_abel]
  have h_comb : (c (b - 1) * BrunTitchmarsh.e (f b) - c a * BrunTitchmarsh.e (f a) -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * BrunTitchmarsh.e (f (n + 1))) +
        BrunTitchmarsh.e (f b) =
      (c (b - 1) + 1) * BrunTitchmarsh.e (f b) - c a * BrunTitchmarsh.e (f a) -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * BrunTitchmarsh.e (f (n + 1)) := by ring
  rw [h_comb]
  have h_e_norm : ∀ x : ℝ, ‖BrunTitchmarsh.e x‖ = 1 := by
    intro x
    simp only [BrunTitchmarsh.e]
    rw [show (2 * ↑Real.pi * Complex.I * ↑x : ℂ) = ↑(2 * Real.pi * x) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h_norm_b : ‖c (b - 1) + 1‖ = 1 / (2 * Real.sin (Real.pi * Δ (b - 1))) := by
    have hΔ_b := h_bounds (b - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have h_sin_pos : 0 < Real.sin (Real.pi * Δ (b - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hlam_pos hΔ_b.1))
        (by nlinarith [Real.pi_pos])
    have h_eq : c (b - 1) + 1 =
        ((1 / 2 : ℝ) : ℂ) + (-(1 / 2 * cotPi (Δ (b - 1))) : ℝ) * Complex.I := by
      dsimp [c]; push_cast; ring
    rw [h_eq]
    have h_ns : Complex.normSq (((1 / 2 : ℝ) : ℂ) +
        (-(1 / 2 * cotPi (Δ (b - 1))) : ℝ) * Complex.I) =
        (1 / (2 * Real.sin (Real.pi * Δ (b - 1)))) ^ 2 := by
      rw [Complex.normSq_add_mul_I]
      dsimp [cotPi]
      have h_id := Real.sin_sq_add_cos_sq (Real.pi * Δ (b - 1))
      field_simp [h_sin_pos.ne']
      nlinarith
    rw [Complex.norm_def, h_ns, Real.sqrt_sq (by positivity)]
  have h_norm_a : ‖c a‖ = 1 / (2 * Real.sin (Real.pi * Δ a)) := by
    have hΔ_a := h_bounds a (Finset.mem_Ico.mpr ⟨le_refl a, hab_lt⟩)
    have h_sin_pos : 0 < Real.sin (Real.pi * Δ a) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hlam_pos hΔ_a.1))
        (by nlinarith [Real.pi_pos])
    have h_eq : c a = ((-1 / 2 : ℝ) : ℂ) + (-(1 / 2 * cotPi (Δ a)) : ℝ) * Complex.I := by
      dsimp [c]; push_cast; ring
    rw [h_eq]
    have h_ns : Complex.normSq (((-1 / 2 : ℝ) : ℂ) +
        (-(1 / 2 * cotPi (Δ a)) : ℝ) * Complex.I) =
        (1 / (2 * Real.sin (Real.pi * Δ a))) ^ 2 := by
      rw [Complex.normSq_add_mul_I]
      dsimp [cotPi]
      have h_id := Real.sin_sq_add_cos_sq (Real.pi * Δ a)
      field_simp [h_sin_pos.ne']
      nlinarith
    rw [Complex.norm_def, h_ns, Real.sqrt_sq (by positivity)]
  have h_cot_anti : ∀ n ∈ Finset.Ico a (b - 1), cotPi (Δ (n + 1)) ≤ cotPi (Δ n) := by
    intro n hn
    have hn1 : n ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn).1, by
      have := (Finset.mem_Ico.mp hn).2; omega⟩
    have hn2 : n + 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by
      have := (Finset.mem_Ico.mp hn).1; omega, by
      have := (Finset.mem_Ico.mp hn).2; omega⟩
    have hΔ1 := h_bounds n hn1
    have hΔ2 := h_bounds (n + 1) hn2
    have hle := h_mono n hn1 (n + 1) hn2 (Nat.le_succ n)
    have h_s1 : 0 < Real.sin (Real.pi * Δ n) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hlam_pos hΔ1.1))
        (by nlinarith [Real.pi_pos])
    have h_s2 : 0 < Real.sin (Real.pi * Δ (n + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hlam_pos hΔ2.1))
        (by nlinarith [Real.pi_pos])
    dsimp [cotPi]
    rw [div_le_div_iff₀ h_s2 h_s1]
    have h_sub : Real.cos (Real.pi * Δ (n + 1)) * Real.sin (Real.pi * Δ n) -
        Real.cos (Real.pi * Δ n) * Real.sin (Real.pi * Δ (n + 1)) =
        Real.sin (Real.pi * (Δ n - Δ (n + 1))) := by
      generalize Δ n = x
      generalize Δ (n + 1) = y
      rw [mul_sub, Real.sin_sub]
      ring
    have h_sin_nonpos : Real.sin (Real.pi * (Δ n - Δ (n + 1))) ≤ 0 := by
      have h_neg : Real.sin (Real.pi * (Δ n - Δ (n + 1))) =
          -Real.sin (Real.pi * (Δ (n + 1) - Δ n)) := by
        rw [← Real.sin_neg]
        congr 1
        ring
      rw [h_neg]
      have h_sin_nonneg : 0 ≤ Real.sin (Real.pi * (Δ (n + 1) - Δ n)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hle))
          (by nlinarith [Real.pi_pos])
      linarith
    linarith
  have h_sum_diffs : ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * BrunTitchmarsh.e (f (n + 1))‖ ≤
      (1 / 2 : ℝ) * (cotPi (Δ a) - cotPi (Δ (b - 1))) := by
    calc ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * BrunTitchmarsh.e (f (n + 1))‖
        ≤ ∑ n ∈ Finset.Ico a (b - 1), ‖(c (n + 1) - c n) * BrunTitchmarsh.e (f (n + 1))‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico a (b - 1), ‖c (n + 1) - c n‖ := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_mul, h_e_norm, mul_one]
      _ = ∑ n ∈ Finset.Ico a (b - 1), (1 / 2 : ℝ) * (cotPi (Δ n) - cotPi (Δ (n + 1))) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have h_eq : c (n + 1) - c n =
              ((1 / 2 * (cotPi (Δ n) - cotPi (Δ (n + 1))) : ℝ) : ℂ) * Complex.I := by
            dsimp [c]; push_cast; ring
          rw [h_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (h_cot_anti n hn)))]
      _ = (1 / 2 : ℝ) * (cotPi (Δ a) - cotPi (Δ (b - 1))) := by
          rw [← Finset.mul_sum]
          congr 1
          have h_tele : ∀ m : ℕ, a ≤ m →
              ∑ n ∈ Finset.Ico a m, (cotPi (Δ n) - cotPi (Δ (n + 1))) =
                cotPi (Δ a) - cotPi (Δ m) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ m hm ih_m =>
              rw [Finset.sum_Ico_succ_top hm, ih_m]
              ring
          exact h_tele (b - 1) (by omega)
  have h_tri : ‖(c (b - 1) + 1) * BrunTitchmarsh.e (f b) - c a * BrunTitchmarsh.e (f a) -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * BrunTitchmarsh.e (f (n + 1))‖ ≤
      1 / (2 * Real.sin (Real.pi * Δ (b - 1))) + 1 / (2 * Real.sin (Real.pi * Δ a)) +
        (1 / 2 : ℝ) * (cotPi (Δ a) - cotPi (Δ (b - 1))) := by
    calc ‖(c (b - 1) + 1) * BrunTitchmarsh.e (f b) - c a * BrunTitchmarsh.e (f a) -
          ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * BrunTitchmarsh.e (f (n + 1))‖
        ≤ ‖(c (b - 1) + 1) * BrunTitchmarsh.e (f b) - c a * BrunTitchmarsh.e (f a)‖ +
          ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * BrunTitchmarsh.e (f (n + 1))‖ :=
          norm_sub_le _ _
      _ ≤ ‖(c (b - 1) + 1) * BrunTitchmarsh.e (f b)‖ + ‖c a * BrunTitchmarsh.e (f a)‖ +
          (1 / 2 : ℝ) * (cotPi (Δ a) - cotPi (Δ (b - 1))) := by
          gcongr
          exact norm_sub_le _ _
      _ = 1 / (2 * Real.sin (Real.pi * Δ (b - 1))) + 1 / (2 * Real.sin (Real.pi * Δ a)) +
          (1 / 2 : ℝ) * (cotPi (Δ a) - cotPi (Δ (b - 1))) := by
          rw [norm_mul, h_e_norm, mul_one, norm_mul, h_e_norm, mul_one, h_norm_b, h_norm_a]
  have hΔ_a := h_bounds a (Finset.mem_Ico.mpr ⟨le_refl a, hab_lt⟩)
  have hΔ_b := h_bounds (b - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have h_part_a : 1 / (2 * Real.sin (Real.pi * Δ a)) + (1 / 2 : ℝ) * cotPi (Δ a) ≤
      Real.cos (Real.pi * lam / 2) / (2 * Real.sin (Real.pi * lam / 2)) := by
    have hΔa_ge : lam ≤ Δ a := hΔ_a.1
    have hΔa_le : Δ a ≤ 1 - lam := hΔ_a.2
    have hΔa_pos : 0 < Δ a := lt_of_lt_of_le hlam_pos hΔa_ge
    have h_sin_pos : 0 < Real.sin (Real.pi * Δ a) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hΔa_pos)
        (by nlinarith only [Real.pi_pos, hΔa_le, hlam_pos])
    have h_sin_h_pos : 0 < Real.sin (Real.pi * Δ a / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith only [Real.pi_pos, hΔa_le, hlam_pos])
    have h_cos_h_pos : 0 < Real.cos (Real.pi * Δ a / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith only [Real.pi_pos, hΔa_pos],
        by nlinarith only [Real.pi_pos, hΔa_le, hlam_pos]⟩
    have h_cos_lam_pos : 0 < Real.cos (Real.pi * lam / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith only [Real.pi_pos, hlam_pos],
        by nlinarith only [Real.pi_pos, hlam_le]⟩
    have h_eq : 1 / (2 * Real.sin (Real.pi * Δ a)) + (1 / 2 : ℝ) * cotPi (Δ a) =
        Real.cos (Real.pi * Δ a / 2) / (2 * Real.sin (Real.pi * Δ a / 2)) := by
      dsimp [cotPi]
      have h_s2 : Real.sin (Real.pi * Δ a) = 2 * Real.sin (Real.pi * Δ a / 2) * Real.cos (Real.pi * Δ a / 2) := by
        simpa [two_mul] using Real.sin_two_mul (Real.pi * Δ a / 2)
      have h_c2 : Real.cos (Real.pi * Δ a) = 2 * Real.cos (Real.pi * Δ a / 2) ^ 2 - 1 := by
        simpa [two_mul] using Real.cos_two_mul (Real.pi * Δ a / 2)
      rw [h_s2, h_c2]
      field_simp [h_sin_h_pos.ne', h_cos_h_pos.ne']
      ring
    rw [h_eq]
    have h_sin_mono : Real.sin (Real.pi * lam / 2) ≤ Real.sin (Real.pi * Δ a / 2) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith only [Real.pi_pos, hlam_pos], by nlinarith only [Real.pi_pos, hlam_le]⟩
        ⟨by nlinarith only [Real.pi_pos, hΔa_pos], by nlinarith only [Real.pi_pos, hΔa_le, hlam_pos]⟩
        (by nlinarith only [Real.pi_pos, hΔa_ge])
    have h_cos_anti : Real.cos (Real.pi * Δ a / 2) ≤ Real.cos (Real.pi * lam / 2) := by
      rw [← Real.sin_pi_div_two_sub, ← Real.sin_pi_div_two_sub]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith only [Real.pi_pos, hΔa_le, hlam_pos], by nlinarith only [Real.pi_pos, hΔa_pos]⟩
        ⟨by nlinarith only [Real.pi_pos, hlam_le], by nlinarith only [Real.pi_pos, hlam_pos]⟩
        (by nlinarith only [Real.pi_pos, hΔa_ge])
    exact div_le_div₀ h_cos_lam_pos.le h_cos_anti (by positivity) (by linarith)
  have h_part_b : 1 / (2 * Real.sin (Real.pi * Δ (b - 1))) - (1 / 2 : ℝ) * cotPi (Δ (b - 1)) ≤
      Real.cos (Real.pi * lam / 2) / (2 * Real.sin (Real.pi * lam / 2)) := by
    have hΔb_ge : lam ≤ Δ (b - 1) := hΔ_b.1
    have hΔb_le : Δ (b - 1) ≤ 1 - lam := hΔ_b.2
    have hΔb_pos : 0 < Δ (b - 1) := lt_of_lt_of_le hlam_pos hΔb_ge
    have h_sin_pos : 0 < Real.sin (Real.pi * Δ (b - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hΔb_pos)
        (by nlinarith only [Real.pi_pos, hΔb_le, hlam_pos])
    have h_sin_h_pos : 0 < Real.sin (Real.pi * Δ (b - 1) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith only [Real.pi_pos, hΔb_le, hlam_pos])
    have h_cos_h_pos : 0 < Real.cos (Real.pi * Δ (b - 1) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith only [Real.pi_pos, hΔb_pos],
        by nlinarith only [Real.pi_pos, hΔb_le, hlam_pos]⟩
    have h_cos_lam_pos : 0 < Real.cos (Real.pi * lam / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith only [Real.pi_pos, hlam_pos],
        by nlinarith only [Real.pi_pos, hlam_le]⟩
    have h_eq : 1 / (2 * Real.sin (Real.pi * Δ (b - 1))) - (1 / 2 : ℝ) * cotPi (Δ (b - 1)) =
        Real.sin (Real.pi * Δ (b - 1) / 2) / (2 * Real.cos (Real.pi * Δ (b - 1) / 2)) := by
      dsimp [cotPi]
      have h_s2 : Real.sin (Real.pi * Δ (b - 1)) =
          2 * Real.sin (Real.pi * Δ (b - 1) / 2) * Real.cos (Real.pi * Δ (b - 1) / 2) := by
        simpa [two_mul] using Real.sin_two_mul (Real.pi * Δ (b - 1) / 2)
      have h_c2 : Real.cos (Real.pi * Δ (b - 1)) = 2 * Real.cos (Real.pi * Δ (b - 1) / 2) ^ 2 - 1 := by
        simpa [two_mul] using Real.cos_two_mul (Real.pi * Δ (b - 1) / 2)
      have h_id := Real.sin_sq_add_cos_sq (Real.pi * Δ (b - 1) / 2)
      rw [h_s2, h_c2]
      field_simp [h_sin_h_pos.ne', h_cos_h_pos.ne']
      linarith
    rw [h_eq]
    have h_sin_le_cos : Real.sin (Real.pi * Δ (b - 1) / 2) ≤ Real.cos (Real.pi * lam / 2) := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith only [Real.pi_pos, hΔb_pos], by nlinarith only [Real.pi_pos, hΔb_le, hlam_pos]⟩
        ⟨by nlinarith only [Real.pi_pos, hlam_le], by nlinarith only [Real.pi_pos, hlam_pos]⟩
        (by nlinarith only [Real.pi_pos, hΔb_le])
    have h_sin_le_cos2 : Real.sin (Real.pi * lam / 2) ≤ Real.cos (Real.pi * Δ (b - 1) / 2) := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith only [Real.pi_pos, hlam_pos], by nlinarith only [Real.pi_pos, hlam_le]⟩
        ⟨by nlinarith only [Real.pi_pos, hΔb_le, hlam_pos], by nlinarith only [Real.pi_pos, hΔb_pos]⟩
        (by nlinarith only [Real.pi_pos, hΔb_le])
    exact div_le_div₀ h_cos_lam_pos.le h_sin_le_cos (by positivity) (by linarith)
  calc ‖(c (b - 1) + 1) * BrunTitchmarsh.e (f b) - c a * BrunTitchmarsh.e (f a) -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * BrunTitchmarsh.e (f (n + 1))‖
      ≤ 1 / (2 * Real.sin (Real.pi * Δ (b - 1))) + 1 / (2 * Real.sin (Real.pi * Δ a)) +
          (1 / 2 : ℝ) * (cotPi (Δ a) - cotPi (Δ (b - 1))) := h_tri
    _ = (1 / (2 * Real.sin (Real.pi * Δ a)) + (1 / 2 : ℝ) * cotPi (Δ a)) +
          (1 / (2 * Real.sin (Real.pi * Δ (b - 1))) - (1 / 2 : ℝ) * cotPi (Δ (b - 1))) := by ring
    _ ≤ Real.cos (Real.pi * lam / 2) / (2 * Real.sin (Real.pi * lam / 2)) +
          Real.cos (Real.pi * lam / 2) / (2 * Real.sin (Real.pi * lam / 2)) :=
          add_le_add h_part_a h_part_b
    _ = Real.cos (Real.pi * lam / 2) / Real.sin (Real.pi * lam / 2) := by ring

/-- Corollary of Kusmin-Landau: `‖∑ n ∈ Icc a b, e (f n)‖ ≤ 1 / sin (π λ / 2)`. -/
theorem kusmin_landau_inv_sin {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / 2)
    (h_bounds : ∀ n ∈ Finset.Ico a b, lam ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - lam)
    (h_mono : ∀ n ∈ Finset.Ico a b, ∀ m ∈ Finset.Ico a b,
      n ≤ m → f (n + 1) - f n ≤ f (m + 1) - f m) :
    ‖∑ n ∈ Finset.Icc a b, BrunTitchmarsh.e (f n)‖ ≤ 1 / Real.sin (Real.pi * lam / 2) := by
  have h_sin_pos : 0 < Real.sin (Real.pi * lam / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  exact (kusmin_landau hab f hlam_pos hlam_le h_bounds h_mono).trans
    (div_le_div_of_nonneg_right (Real.cos_le_one _) h_sin_pos.le)

/-- Corollary of Kusmin-Landau: `‖∑ n ∈ Icc a b, e (f n)‖ ≤ 2 / (π λ)` (using `sin θ ≥ 2 θ / π` on `[0, π / 2]`). -/
theorem kusmin_landau_inv_linear {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / 2)
    (h_bounds : ∀ n ∈ Finset.Ico a b, lam ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - lam)
    (h_mono : ∀ n ∈ Finset.Ico a b, ∀ m ∈ Finset.Ico a b,
      n ≤ m → f (n + 1) - f n ≤ f (m + 1) - f m) :
    ‖∑ n ∈ Finset.Icc a b, BrunTitchmarsh.e (f n)‖ ≤ 2 / (Real.pi * lam) := by
  have h_jordan : 2 / Real.pi * (Real.pi * lam / 2) ≤ Real.sin (Real.pi * lam / 2) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have h_lin : lam ≤ Real.sin (Real.pi * lam / 2) := by
    have : 2 / Real.pi * (Real.pi * lam / 2) = lam := by field_simp [Real.pi_ne_zero]
    linarith
  have h_le : 1 / Real.sin (Real.pi * lam / 2) ≤ 1 / lam :=
    one_div_le_one_div_of_le hlam_pos h_lin
  have h_pi_lt : 2 ≤ Real.pi := by linarith [Real.two_le_pi]
  -- Actually `1 / lam = 2 / (2 * lam) ≥ 2 / (π * lam)`? No, `2 / (π * lam) ≤ 1 / lam`!
  -- Wait: `1 / (sin (π λ / 2))` vs `2 / (π λ)`: at `λ = 1/2`, `2 / (π * (1/2)) = 4 / π > 1`,
  -- while `cos(π/4)/sin(π/4) = 1 < 4 / π`, and `sin θ ≥ (2/π) θ` only gives `1 / λ`!
  -- To get `2 / (π * lam)`, we can't use `2/π * θ`, we need `cos(π λ / 2) / sin(π λ / 2) ≤ 2 / (π λ)`
  -- i.e. `cos x / sin x ≤ 1 / x` for `x ∈ (0, π / 2]`, i.e. `x * cos x ≤ sin x` (or `tan x ≥ x`)!
  have h_tan : Real.pi * lam / 2 ≤ Real.tan (Real.pi * lam / 2) :=
    Real.le_tan (by positivity) (by nlinarith [Real.pi_pos])
  have h_sin_pos : 0 < Real.sin (Real.pi * lam / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have h_cos_pos : 0 < Real.cos (Real.pi * lam / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [Real.tan_eq_sin_div_cos] at h_tan
  have h_cot_le : Real.cos (Real.pi * lam / 2) / Real.sin (Real.pi * lam / 2) ≤
      2 / (Real.pi * lam) := by
    rw [div_le_div_iff₀ h_sin_pos (by positivity)]
    rw [le_div_iff₀ h_cos_pos] at h_tan
    linarith
  exact (kusmin_landau hab f hlam_pos hlam_le h_bounds h_mono).trans h_cot_le

end

end VanDerCorputATS
