/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Pompeiu's Theorem

This file formalizes **Pompeiu's theorem** (and **van Schooten's theorem**) for an equilateral
triangle `A, B, C` in `ℂ`:
1. `pompeiu_ineq_A`, `pompeiu_ineq_B`, `pompeiu_ineq_C`: for any equilateral triangle `A, B, C`
   of side length `s > 0` and any point `P : ℂ`, `dist P A ≤ dist P B + dist P C` (and its
   cyclic permutations), so `PA, PB, PC` form the sides of a possibly degenerate triangle.
2. `van_schooten`: equality holds in one of the three Pompeiu inequalities if and only if
   `P` lies on the circumcircle of `ΔABC` (`dist P O = R`, where `O = (A + B + C) / 3` and
   `R = s / √3`).
-/

namespace PompeiuTheorem

public section

/-- An equilateral triangle `A, B, C` in `ℂ` of side length `s`: `dist A B = s`,
`dist B C = s`, `dist C A = s`. -/
@[expose] public def IsEquilateral (A B C : ℂ) (s : ℝ) : Prop :=
  dist A B = s ∧ dist B C = s ∧ dist C A = s

/-- **Pompeiu's theorem (first inequality)**: for any equilateral triangle `A, B, C` of side
length `s > 0` and any `P : ℂ`, `dist P A ≤ dist P B + dist P C`. -/
public theorem pompeiu_ineq_A {A B C P : ℂ} {s : ℝ} (hs : 0 < s)
    (hEq : IsEquilateral A B C s) :
    dist P A ≤ dist P B + dist P C := by
  have hid : (B - C) * (P - A) = -((C - A) * (P - B) + (A - B) * (P - C)) := by ring
  have h1 : s * dist P A = ‖(B - C) * (P - A)‖ := by
    rw [norm_mul, ← dist_eq_norm, ← dist_eq_norm, hEq.2.1]
  have h2 : ‖(B - C) * (P - A)‖ ≤ s * (dist P B + dist P C) := by
    rw [hid, norm_neg]
    calc ‖(C - A) * (P - B) + (A - B) * (P - C)‖
        ≤ ‖(C - A) * (P - B)‖ + ‖(A - B) * (P - C)‖ := norm_add_le _ _
      _ = ‖C - A‖ * ‖P - B‖ + ‖A - B‖ * ‖P - C‖ := by rw [norm_mul, norm_mul]
      _ = s * dist P B + s * dist P C := by
          rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hEq.2.2, hEq.1]
      _ = s * (dist P B + dist P C) := by ring
  exact le_of_mul_le_mul_left (h1.trans_le h2) hs

/-- **Pompeiu's theorem (second inequality)**: `dist P B ≤ dist P C + dist P A`. -/
public theorem pompeiu_ineq_B {A B C P : ℂ} {s : ℝ} (hs : 0 < s)
    (hEq : IsEquilateral A B C s) :
    dist P B ≤ dist P C + dist P A :=
  pompeiu_ineq_A hs ⟨hEq.2.1, hEq.2.2, hEq.1⟩

/-- **Pompeiu's theorem (third inequality)**: `dist P C ≤ dist P A + dist P B`. -/
public theorem pompeiu_ineq_C {A B C P : ℂ} {s : ℝ} (hs : 0 < s)
    (hEq : IsEquilateral A B C s) :
    dist P C ≤ dist P A + dist P B :=
  pompeiu_ineq_A hs ⟨hEq.2.2, hEq.1, hEq.2.1⟩

private lemma triangle_eq_iff_im_eq_zero {z₁ z₂ z₃ : ℂ} (hsum : z₁ + z₂ + z₃ = 0) :
    (‖z₁‖ = ‖z₂‖ + ‖z₃‖ ∨ ‖z₂‖ = ‖z₃‖ + ‖z₁‖ ∨ ‖z₃‖ = ‖z₁‖ + ‖z₂‖) ↔
      (z₂ * starRingEnd ℂ z₃).im = 0 := by
  have him : (z₂ * starRingEnd ℂ z₃).im = 0 ↔
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℂ) * z₂ + (b : ℂ) * z₃ = 0 := by
    constructor
    · intro h
      by_cases hz₃ : z₃ = 0
      · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hz₃]⟩
      · have hns : Complex.normSq z₃ ≠ 0 := (Complex.normSq_pos.mpr hz₃).ne'
        refine ⟨Complex.normSq z₃, -((z₂ * starRingEnd ℂ z₃).re), Or.inl hns, ?_⟩
        have hmul : z₂.re * z₃.im = z₂.im * z₃.re := by
          simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
          linarith
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
            Complex.zero_re]
          calc (z₃.re * z₃.re + z₃.im * z₃.im) * z₂.re +
                -(z₂.re * z₃.re - z₂.im * -z₃.im) * z₃.re
              = z₃.im * (z₂.re * z₃.im - z₂.im * z₃.re) := by ring
            _ = 0 := by rw [hmul]; ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, Complex.normSq_apply, Complex.zero_im, Complex.mul_re,
            Complex.conj_re, Complex.conj_im]
          calc (z₃.re * z₃.re + z₃.im * z₃.im) * z₂.im +
                -(z₂.re * z₃.re - z₂.im * -z₃.im) * z₃.im
              = z₃.re * (z₂.im * z₃.re - z₂.re * z₃.im) := by ring
            _ = 0 := by rw [hmul]; ring
    · rintro ⟨a, b, hab, hlin⟩
      by_cases ha : a = 0
      · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
        rw [ha, Complex.ofReal_zero, zero_mul, zero_add] at hlin
        have hz₃ : z₃ = 0 := (mul_eq_zero.mp hlin).resolve_left (Complex.ofReal_ne_zero.mpr hb)
        simp [hz₃]
      · have hz₂ : z₂ = ((-b / a : ℝ) : ℂ) * z₃ := by
          have h1 : (a : ℂ) * z₂ = -(b : ℂ) * z₃ := by
            calc (a : ℂ) * z₂ = (a : ℂ) * z₂ + (b : ℂ) * z₃ - (b : ℂ) * z₃ := by ring
              _ = -(b : ℂ) * z₃ := by rw [hlin, zero_sub]; ring
          have h2 : z₂ = ((-b / a : ℝ) : ℂ) * z₃ := by
            push_cast at h1 ⊢
            have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
            field_simp [ha']
            linear_combination h1
          exact h2
        rw [hz₂, mul_assoc, Complex.mul_conj]
        simp
  rw [him]
  constructor
  · rintro (h | h | h)
    · have hz₁ : z₁ = -(z₂ + z₃) := by linear_combination hsum
      rw [hz₁, norm_neg] at h
      have hsq : ‖z₂ + z₃‖ ^ 2 = (‖z₂‖ + ‖z₃‖) ^ 2 := by rw [h]
      have hre : ‖z₂ + z₃‖ ^ 2 = ‖z₂‖ ^ 2 + 2 * (z₂ * starRingEnd ℂ z₃).re + ‖z₃‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hre_eq : (z₂ * starRingEnd ℂ z₃).re = ‖z₂‖ * ‖z₃‖ := by nlinarith [hsq, hre]
      have him_sq : (z₂ * starRingEnd ℂ z₃).im ^ 2 = 0 := by
        have hns : Complex.normSq (z₂ * starRingEnd ℂ z₃) = ‖z₂‖ ^ 2 * ‖z₃‖ ^ 2 := by
          rw [Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_apply, sq, sq, hre_eq] at hns
        linarith
      have him0 : (z₂ * starRingEnd ℂ z₃).im = 0 := sq_eq_zero_iff.mp him_sq
      exact (him.mp him0)
    · have hz₂ : z₂ = -(z₃ + z₁) := by linear_combination hsum
      have hsq : ‖z₃ + z₁‖ ^ 2 = (‖z₃‖ + ‖z₁‖) ^ 2 := by
        rw [show ‖z₃ + z₁‖ = ‖-(z₃ + z₁)‖ from (norm_neg _).symm, ← hz₂, h]
      have hre : ‖z₃ + z₁‖ ^ 2 = ‖z₃‖ ^ 2 + 2 * (z₃ * starRingEnd ℂ z₁).re + ‖z₁‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hre_eq : (z₃ * starRingEnd ℂ z₁).re = ‖z₃‖ * ‖z₁‖ := by nlinarith [hsq, hre]
      have him_sq : (z₃ * starRingEnd ℂ z₁).im ^ 2 = 0 := by
        have hns : Complex.normSq (z₃ * starRingEnd ℂ z₁) = ‖z₃‖ ^ 2 * ‖z₁‖ ^ 2 := by
          rw [Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_apply, sq, sq, hre_eq] at hns
        linarith
      have him0 : (z₃ * starRingEnd ℂ z₁).im = 0 := sq_eq_zero_iff.mp him_sq
      have him_eq : (z₂ * starRingEnd ℂ z₃).im = (z₃ * starRingEnd ℂ z₁).im := by
        rw [hz₂]
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      exact (him.mp (him_eq.trans him0))
    · have hz₃ : z₃ = -(z₁ + z₂) := by linear_combination hsum
      have hsq : ‖z₁ + z₂‖ ^ 2 = (‖z₁‖ + ‖z₂‖) ^ 2 := by
        rw [show ‖z₁ + z₂‖ = ‖-(z₁ + z₂)‖ from (norm_neg _).symm, ← hz₃, h]
      have hre : ‖z₁ + z₂‖ ^ 2 = ‖z₁‖ ^ 2 + 2 * (z₁ * starRingEnd ℂ z₂).re + ‖z₂‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hre_eq : (z₁ * starRingEnd ℂ z₂).re = ‖z₁‖ * ‖z₂‖ := by nlinarith [hsq, hre]
      have him_sq : (z₁ * starRingEnd ℂ z₂).im ^ 2 = 0 := by
        have hns : Complex.normSq (z₁ * starRingEnd ℂ z₂) = ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 := by
          rw [Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_apply, sq, sq, hre_eq] at hns
        linarith
      have him0 : (z₁ * starRingEnd ℂ z₂).im = 0 := sq_eq_zero_iff.mp him_sq
      have him_eq : (z₂ * starRingEnd ℂ z₃).im = (z₁ * starRingEnd ℂ z₂).im := by
        rw [hz₃]
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      exact (him.mp (him_eq.trans him0))
  · rintro ⟨a, b, hab, hlin⟩
    have hz₁ : z₁ = -(z₂ + z₃) := by linear_combination hsum
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
      rw [ha, Complex.ofReal_zero, zero_mul, zero_add] at hlin
      have hz₃ : z₃ = 0 := (mul_eq_zero.mp hlin).resolve_left (Complex.ofReal_ne_zero.mpr hb)
      left; rw [hz₁, hz₃, add_zero, norm_neg, norm_zero, add_zero]
    · have hz₂ : z₂ = ((-b / a : ℝ) : ℂ) * z₃ := by
        have h1 : (a : ℂ) * z₂ = -(b : ℂ) * z₃ := by
          calc (a : ℂ) * z₂ = (a : ℂ) * z₂ + (b : ℂ) * z₃ - (b : ℂ) * z₃ := by ring
            _ = -(b : ℂ) * z₃ := by rw [hlin, zero_sub]; ring
        push_cast at h1 ⊢
        have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
        field_simp [ha']
        linear_combination h1
      set c : ℝ := -b / a
      rw [hz₁, hz₂]
      have hadd : -((c : ℂ) * z₃ + z₃) = ((-(c + 1) : ℝ) : ℂ) * z₃ := by push_cast; ring
      rw [hadd, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      rcases le_total c (-1) with hc1 | hc1
      · right; left
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        ring
      · rcases le_total c 0 with hc0 | hc0
        · right; right
          rw [abs_of_nonpos (by linarith), abs_of_nonpos hc0]
          ring
        · left
          rw [abs_of_nonpos (by linarith), abs_of_nonneg hc0]
          ring

/-- **van Schooten's theorem (Pompeiu equality iff circumcircle)**: for an equilateral
triangle `A, B, C` of circumcenter `O = (A + B + C) / 3` and circumradius `R > 0`
(`B - O = ω * (A - O)`, `C - O = ω^2 * (A - O)` where `ω = -1/2 + i √3 / 2`), equality holds
in one of the three Pompeiu inequalities if and only if `P` lies on the circumcircle
(`dist P O = R`). -/
public theorem van_schooten {O A B C P : ℂ} {R : ℝ} (hR : 0 < R) (hAO : dist A O = R)
    (hB : B - O = (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) * (A - O))
    (hC : C - O = (⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) * (A - O)) :
    (dist P A = dist P B + dist P C ∨
      dist P B = dist P C + dist P A ∨
      dist P C = dist P A + dist P B) ↔ dist P O = R := by
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  let ω₂ : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩
  have hω_sq : ω ^ 2 = ω₂ := by
    apply Complex.ext <;> simp only [ω, ω₂, sq, Complex.mul_re, Complex.mul_im]
    · ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    · ring
  have hω_cube : ω ^ 3 = 1 := by
    rw [pow_succ, hω_sq]
    apply Complex.ext <;> simp only [ω, ω₂, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im]
    · ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    · ring
  have hω_sum : 1 + ω + ω₂ = 0 := by
    apply Complex.ext <;> simp only [ω, ω₂, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.zero_re, Complex.zero_im] <;> ring
  have hω_norm : ‖ω‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [ω]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hω₂_norm : ‖ω₂‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [ω₂]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hω_conj : starRingEnd ℂ ω = ω₂ := by
    apply Complex.ext <;> simp [ω, ω₂]
  have hω₂_conj : starRingEnd ℂ ω₂ = ω := by
    apply Complex.ext <;> simp [ω, ω₂]
  let z₁ : ℂ := ω₂ * (P - A)
  let z₂ : ℂ := P - B
  let z₃ : ℂ := ω * (P - C)
  have hz_sum : z₁ + z₂ + z₃ = 0 := by
    have hB' : B = O + ω * (A - O) := by linear_combination hB
    have hC' : C = O + ω₂ * (A - O) := by linear_combination hC
    dsimp [z₁, z₂, z₃]
    rw [hB', hC']
    have h1 : ω * ω₂ = 1 := by rw [← hω_sq, ← pow_succ']; exact hω_cube
    calc ω₂ * (P - A) + (P - (O + ω * (A - O))) + ω * (P - (O + ω₂ * (A - O)))
        = (1 + ω + ω₂) * (P - O) - (ω₂ + ω + ω * ω₂) * (A - O) := by ring
      _ = 0 * (P - O) - (ω₂ + ω + 1) * (A - O) := by rw [hω_sum, h1]
      _ = 0 := by rw [show ω₂ + ω + 1 = 1 + ω + ω₂ by ring, hω_sum]; ring
  have hn₁ : ‖z₁‖ = dist P A := by
    simp only [z₁, norm_mul, hω₂_norm, one_mul, dist_eq_norm]
  have hn₂ : ‖z₂‖ = dist P B := by
    simp only [z₂, dist_eq_norm]
  have hn₃ : ‖z₃‖ = dist P C := by
    simp only [z₃, norm_mul, hω_norm, one_mul, dist_eq_norm]
  rw [← hn₁, ← hn₂, ← hn₃, triangle_eq_iff_im_eq_zero hz_sum]
  let Q : ℂ := P - O
  let u : ℂ := A - O
  have hu : ‖u‖ = R := by simpa [u, dist_eq_norm] using hAO
  have hP_B : P - B = Q - ω * u := by
    have hB' : B = O + ω * (A - O) := by linear_combination hB
    rw [hB']; simp only [Q, u]; ring
  have hP_C : P - C = Q - ω₂ * u := by
    have hC' : C = O + ω₂ * (A - O) := by linear_combination hC
    rw [hC']; simp only [Q, u]; ring
  have hprod : z₂ * starRingEnd ℂ z₃ =
      ω₂ * ((Complex.normSq Q : ℝ) : ℂ) - Q * starRingEnd ℂ u - u * starRingEnd ℂ Q +
        ((Complex.normSq u : ℝ) : ℂ) * ω := by
    dsimp [z₂, z₃]
    rw [hP_B, hP_C, map_mul, map_sub, map_mul, hω_conj, hω₂_conj]
    have h1 : ω * ω₂ = 1 := by rw [← hω_sq, ← pow_succ']; exact hω_cube
    have h2 : ω₂ * ω = 1 := by rw [mul_comm, h1]
    calc (Q - ω * u) * (ω₂ * (starRingEnd ℂ Q - ω * starRingEnd ℂ u))
        = ω₂ * (Q * starRingEnd ℂ Q) - (ω₂ * ω) * (Q * starRingEnd ℂ u) -
            (ω * ω₂) * (u * starRingEnd ℂ Q) + (ω * ω₂) * (u * starRingEnd ℂ u) * ω := by ring
      _ = ω₂ * ((Complex.normSq Q : ℝ) : ℂ) - Q * starRingEnd ℂ u - u * starRingEnd ℂ Q +
            ((Complex.normSq u : ℝ) : ℂ) * ω := by
          rw [h1, h2, Complex.mul_conj, Complex.mul_conj]; ring
  have him_eq : (z₂ * starRingEnd ℂ z₃).im = (R ^ 2 - dist P O ^ 2) * (Real.sqrt 3 / 2) := by
    rw [hprod]
    have hQ : Complex.normSq Q = dist P O ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm]
    have hu_ns : Complex.normSq u = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hu]
    have hconj_im : (Q * starRingEnd ℂ u + u * starRingEnd ℂ Q).im = 0 := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [show ω₂ * ((Complex.normSq Q : ℝ) : ℂ) - Q * starRingEnd ℂ u - u * starRingEnd ℂ Q +
        ((Complex.normSq u : ℝ) : ℂ) * ω =
        ω₂ * ((Complex.normSq Q : ℝ) : ℂ) - (Q * starRingEnd ℂ u + u * starRingEnd ℂ Q) +
          ((Complex.normSq u : ℝ) : ℂ) * ω by ring]
    simp only [Complex.add_im, Complex.sub_im, hconj_im, sub_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_mul, hQ, hu_ns]
    have hω_im : ω.im = Real.sqrt 3 / 2 := rfl
    have hω₂_im : ω₂.im = -(Real.sqrt 3 / 2) := rfl
    rw [hω_im, hω₂_im]
    ring
  rw [him_eq, mul_eq_zero]
  have hs3 : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  simp only [hs3, or_false, sub_eq_zero]
  constructor
  · intro h
    exact (sq_eq_sq₀ dist_nonneg hR.le).mp h.symm
  · intro h
    rw [h]

end

end PompeiuTheorem
