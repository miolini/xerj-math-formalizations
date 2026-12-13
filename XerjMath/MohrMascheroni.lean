/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mohr-Mascheroni Theorem

This file formalizes the **Mohr-Mascheroni theorem**: every point in the plane (`ℂ`) constructible
from a starting set `S` by straightedge and compass (`Constructible S`) is constructible by
compass alone (`CompassConstructible S`).

The proof proceeds via the classical compass-only constructions:
1. Doubling a segment along a ray (`compass_double` and `compass_double_pow`).
2. Reflecting a point across a line (`compass_reflect`).
3. Intersecting a line and a circle (`constructible_line_circle`), including the diameter case
   via arc bisection (`compass_arc_bisection`).
4. Circle inversion (`compass_inv`).
5. Intersecting two non-parallel lines (`constructible_line_line`) by inverting them into two
   circles passing through a chosen center `O`.
-/

namespace MohrMascheroni

public section

/-- `OnLine A B z` holds when `z` lies on the affine line through `A` and `B`. -/
@[expose] public def OnLine (A B z : ℂ) : Prop :=
  ∃ t : ℝ, z = A + (t : ℂ) * (B - A)

/-- `Parallel A₁ B₁ A₂ B₂` holds when the direction vectors `B₁ - A₁` and `B₂ - A₂` are
real-linearly dependent. -/
@[expose] public def Parallel (A₁ B₁ A₂ B₂ : ℂ) : Prop :=
  ((B₁ - A₁) * starRingEnd ℂ (B₂ - A₂)).im = 0

/-- Points constructible from `S` by compass alone (circle-circle intersections). -/
public inductive CompassConstructible (S : Set ℂ) : ℂ → Prop
  | base {z : ℂ} : z ∈ S → CompassConstructible S z
  | circle_circle {O₁ B₁ C₁ O₂ B₂ C₂ z : ℂ} :
      CompassConstructible S O₁ → CompassConstructible S B₁ → CompassConstructible S C₁ →
      CompassConstructible S O₂ → CompassConstructible S B₂ → CompassConstructible S C₂ →
      O₁ ≠ O₂ → B₁ ≠ C₁ → B₂ ≠ C₂ →
      dist z O₁ = dist B₁ C₁ → dist z O₂ = dist B₂ C₂ →
      CompassConstructible S z

/-- Points constructible from `S` by straightedge and compass (line-line, line-circle, and
circle-circle intersections). -/
public inductive Constructible (S : Set ℂ) : ℂ → Prop
  | base {z : ℂ} : z ∈ S → Constructible S z
  | line_line {A₁ B₁ A₂ B₂ z : ℂ} :
      Constructible S A₁ → Constructible S B₁ → Constructible S A₂ → Constructible S B₂ →
      A₁ ≠ B₁ → A₂ ≠ B₂ → ¬ Parallel A₁ B₁ A₂ B₂ →
      OnLine A₁ B₁ z → OnLine A₂ B₂ z →
      Constructible S z
  | line_circle {A B O C D z : ℂ} :
      Constructible S A → Constructible S B → Constructible S O →
      Constructible S C → Constructible S D →
      A ≠ B → C ≠ D →
      OnLine A B z → dist z O = dist C D →
      Constructible S z
  | circle_circle {O₁ B₁ C₁ O₂ B₂ C₂ z : ℂ} :
      Constructible S O₁ → Constructible S B₁ → Constructible S C₁ →
      Constructible S O₂ → Constructible S B₂ → Constructible S C₂ →
      O₁ ≠ O₂ → B₁ ≠ C₁ → B₂ ≠ C₂ →
      dist z O₁ = dist B₁ C₁ → dist z O₂ = dist B₂ C₂ →
      Constructible S z

private lemma onLine_iff_im_eq_zero {A B z : ℂ} (hAB : A ≠ B) :
    OnLine A B z ↔ ((z - A) * starRingEnd ℂ (B - A)).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · intro him
    have hd : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
    have hns : Complex.normSq (B - A) ≠ 0 := (Complex.normSq_pos.mpr hd).ne'
    refine ⟨((z - A) * starRingEnd ℂ (B - A)).re / Complex.normSq (B - A), ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im] at him
    have h1 : Complex.normSq (B - A) = (B.re - A.re) ^ 2 + (B.im - A.im) ^ 2 := by
      simp [Complex.normSq_apply]; ring
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.sub_re, Complex.conj_re, Complex.conj_im, Complex.sub_im]
      field_simp [hns]
      rw [h1]
      have hmul := congrArg (· * (B.im - A.im)) him
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, Complex.sub_re]
      field_simp [hns]
      rw [h1]
      have hmul := congrArg (· * (B.re - A.re)) him
      linarith

/-- Reflection of `P` across the line through `A` and `B`. -/
@[expose] public noncomputable def reflect (A B P : ℂ) : ℂ :=
  A + ((B - A) / starRingEnd ℂ (B - A)) * starRingEnd ℂ (P - A)

private lemma dist_reflect_left {A B P : ℂ} (hAB : A ≠ B) :
    dist (reflect A B P) A = dist P A := by
  have hd : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hsd : starRingEnd ℂ (B - A) ≠ 0 := (map_ne_zero _).mpr hd
  simp only [reflect, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_conj]
  rw [div_self (norm_ne_zero_iff.mpr hd), one_mul]

private lemma dist_reflect_right {A B P : ℂ} (hAB : A ≠ B) :
    dist (reflect A B P) B = dist P B := by
  have hd : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hsd : starRingEnd ℂ (B - A) ≠ 0 := (map_ne_zero _).mpr hd
  have hdiff : reflect A B P - B =
      ((B - A) / starRingEnd ℂ (B - A)) * starRingEnd ℂ (P - B) := by
    dsimp [reflect]
    rw [show P - A = (P - B) + (B - A) by ring, map_add, mul_add, div_mul_cancel₀ _ hsd]
    ring
  rw [dist_eq_norm, hdiff, norm_mul, norm_div, Complex.norm_conj, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr hd), one_mul, ← dist_eq_norm]

private lemma reflect_eq_self_iff {A B P : ℂ} (hAB : A ≠ B) :
    reflect A B P = P ↔ OnLine A B P := by
  have hd : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hsd : starRingEnd ℂ (B - A) ≠ 0 := (map_ne_zero _).mpr hd
  rw [onLine_iff_im_eq_zero hAB]
  constructor
  · intro h
    have h1 : (P - A) * starRingEnd ℂ (B - A) = (B - A) * starRingEnd ℂ (P - A) := by
      have h0 : reflect A B P - A = P - A := by rw [h]
      simp only [reflect, add_sub_cancel_left] at h0
      calc (P - A) * starRingEnd ℂ (B - A)
          = (((B - A) / starRingEnd ℂ (B - A)) * starRingEnd ℂ (P - A)) *
              starRingEnd ℂ (B - A) := by rw [h0]
        _ = (B - A) * starRingEnd ℂ (P - A) := by field_simp [hsd]
    have him := congrArg Complex.im h1
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him ⊢
    linarith
  · intro him
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him
    have h1 : (P - A) * starRingEnd ℂ (B - A) = (B - A) * starRingEnd ℂ (P - A) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; linarith
    have h0 : ((B - A) / starRingEnd ℂ (B - A)) * starRingEnd ℂ (P - A) = P - A := by
      field_simp [hsd]
      rw [mul_comm (starRingEnd ℂ (B - A)) (P - A)]
      exact h1.symm
    simp only [reflect, h0, add_sub_cancel]

/-- Reflecting a constructible point across a line through two constructible points is
compass-only constructible. -/
public lemma compass_reflect {S : Set ℂ} {A B P : ℂ}
    (hA : CompassConstructible S A) (hB : CompassConstructible S B)
    (hP : CompassConstructible S P) (hAB : A ≠ B) :
    CompassConstructible S (reflect A B P) := by
  by_cases hOn : OnLine A B P
  · rwa [(reflect_eq_self_iff hAB).mpr hOn]
  · have hPA : P ≠ A := fun h => hOn ⟨0, by simp [h]⟩
    have hPB : P ≠ B := fun h => hOn ⟨1, by simp [h]⟩
    exact CompassConstructible.circle_circle hA hP hA hB hP hB hAB hPA hPB
      (dist_reflect_left hAB) (dist_reflect_right hAB)

/-- Doubling a segment `O X` along the ray `O X` (`X ↦ O + 2 * (X - O)`) is compass-only
constructible. -/
public lemma compass_double {S : Set ℂ} {O X : ℂ}
    (hO : CompassConstructible S O) (hX : CompassConstructible S X) (hOX : O ≠ X) :
    CompassConstructible S (O + 2 * (X - O)) := by
  let ω : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have hω_sq : ω ^ 2 = ω - 1 := by
    apply Complex.ext <;> simp only [ω, sq, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    · ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    · ring
  have hω_norm : ‖ω‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [ω]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hω1_norm : ‖ω - 1‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [ω, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  let W₁ : ℂ := O + ω * (X - O)
  let W₂ : ℂ := O + (1 + ω) * (X - O)
  have hW₁O : dist W₁ O = dist O X := by
    simp only [W₁, dist_eq_norm, add_sub_cancel_left, norm_mul, hω_norm, one_mul]
    rw [norm_sub_rev]
  have hW₁X : dist W₁ X = dist O X := by
    have : W₁ - X = (ω - 1) * (X - O) := by simp only [W₁]; ring
    rw [dist_eq_norm, this, norm_mul, hω1_norm, one_mul, norm_sub_rev, ← dist_eq_norm]
  have hW₁ : CompassConstructible S W₁ :=
    CompassConstructible.circle_circle hO hO hX hX hO hX hOX hOX hOX hW₁O hW₁X
  have hW₁X_ne : W₁ ≠ X := by
    intro h
    have : dist W₁ O = dist X O := by rw [h]
    have h0 : (ω - 1) * (X - O) = 0 := by
      have hWX : W₁ - X = 0 := sub_eq_zero.mpr h
      rw [show (ω - 1) * (X - O) = W₁ - X by simp only [W₁]; ring, hWX]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have : (ω - 1).im = 0 := by rw [h1]; simp
      simp [ω] at this
    · exact hOX (sub_eq_zero.mp h1).symm
  have hW₂W₁ : dist W₂ W₁ = dist O X := by
    have : W₂ - W₁ = X - O := by simp only [W₂, W₁]; ring
    rw [dist_eq_norm, this, norm_sub_rev, ← dist_eq_norm]
  have hW₂X : dist W₂ X = dist O X := by
    have : W₂ - X = ω * (X - O) := by simp only [W₂]; ring
    rw [dist_eq_norm, this, norm_mul, hω_norm, one_mul, norm_sub_rev, ← dist_eq_norm]
  have hW₂ : CompassConstructible S W₂ :=
    CompassConstructible.circle_circle hW₁ hO hX hX hO hX hW₁X_ne hOX hOX hW₂W₁ hW₂X
  have hW₂X_ne : W₂ ≠ X := by
    intro h
    have : dist W₂ O = dist X O := by rw [h]
    have h0 : ω * (X - O) = 0 := by
      calc ω * (X - O) = W₂ - X := by simp only [W₂]; ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have : ω.im = 0 := by rw [h1]; simp
      simp [ω] at this
    · exact hOX (sub_eq_zero.mp h1).symm
  have h2W₂ : dist (O + 2 * (X - O)) W₂ = dist O X := by
    have : O + 2 * (X - O) - W₂ = (1 - ω) * (X - O) := by simp only [W₂]; ring
    rw [dist_eq_norm, this, norm_mul, show ‖1 - ω‖ = ‖ω - 1‖ from norm_sub_rev _ _,
      hω1_norm, one_mul, norm_sub_rev, ← dist_eq_norm]
  have h2X : dist (O + 2 * (X - O)) X = dist O X := by
    have : O + 2 * (X - O) - X = X - O := by ring
    rw [dist_eq_norm, this, norm_sub_rev, ← dist_eq_norm]
  exact CompassConstructible.circle_circle hW₂ hO hX hX hO hX hW₂X_ne hOX hOX h2W₂ h2X

/-- Repeatedly doubling a segment `O X` `k` times (`X ↦ O + 2^k * (X - O)`) is compass-only
constructible. -/
public lemma compass_double_pow {S : Set ℂ} {O X : ℂ}
    (hO : CompassConstructible S O) (hX : CompassConstructible S X) (hOX : O ≠ X) :
    ∀ k : ℕ, CompassConstructible S (O + ((2 ^ k : ℕ) : ℂ) * (X - O))
  | 0 => by simpa using hX
  | k + 1 => by
    have ih := compass_double_pow hO hX hOX k
    have hne : O ≠ O + ((2 ^ k : ℕ) : ℂ) * (X - O) := by
      intro h
      have h0 : ((2 ^ k : ℕ) : ℂ) * (X - O) = 0 := by
        calc ((2 ^ k : ℕ) : ℂ) * (X - O) = (O + ((2 ^ k : ℕ) : ℂ) * (X - O)) - O := by ring
          _ = 0 := sub_eq_zero.mpr h.symm
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact (Nat.cast_ne_zero.mpr (pow_ne_zero k two_ne_zero)) h1
      · exact hOX (sub_eq_zero.mp h1).symm
    have hd := compass_double hO ih hne
    have heq : O + 2 * (O + ((2 ^ k : ℕ) : ℂ) * (X - O) - O) =
        O + ((2 ^ (k + 1) : ℕ) : ℂ) * (X - O) := by
      push_cast [pow_succ]
      ring
    rwa [heq] at hd

private lemma compass_on_ray_of_lt {S : Set ℂ} {O X C D : ℂ}
    (hO : CompassConstructible S O) (hX : CompassConstructible S X)
    (hC : CompassConstructible S C) (hD : CompassConstructible S D)
    (hOX : O ≠ X) (hCD : C ≠ D) (hR_lt : dist C D < 2 * dist X O) :
    CompassConstructible S (O + ((dist C D / dist X O : ℝ) : ℂ) * (X - O)) ∧
      CompassConstructible S (O - ((dist C D / dist X O : ℝ) : ℂ) * (X - O)) := by
  set R : ℝ := dist C D
  set d : ℝ := dist X O
  have hR : 0 < R := dist_pos.mpr hCD
  have hd : 0 < d := dist_pos.mpr hOX.symm
  let u : ℂ := ((1 / d : ℝ) : ℂ) * (X - O)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hd.le),
      ← dist_eq_norm, d]
    exact one_div_mul_cancel hd.ne'
  let s : ℝ := Real.sqrt (1 - R ^ 2 / (4 * d ^ 2))
  have hs_pos : 0 < 1 - R ^ 2 / (4 * d ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have hs_sq : s ^ 2 = 1 - R ^ 2 / (4 * d ^ 2) := Real.sq_sqrt hs_pos.le
  let M₁ : ℂ := O + ((R ^ 2 / (2 * d) : ℝ) : ℂ) * u + ((R * s : ℝ) : ℂ) * (Complex.I * u)
  let M₂ : ℂ := O + ((R ^ 2 / (2 * d) : ℝ) : ℂ) * u - ((R * s : ℝ) : ℂ) * (Complex.I * u)
  have hnorm_lin : ∀ a b : ℝ, ‖((a : ℂ) + (b : ℂ) * Complex.I) * u‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [norm_mul, hu_norm, mul_one, Complex.norm_def]
    have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
    have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    have hns : Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = a ^ 2 + b ^ 2 := by
      simp [Complex.normSq_apply, hre, him, sq]
    rw [hns, Real.sq_sqrt (by positivity)]
  have hM₁O : dist M₁ O = R := by
    have hdiff : M₁ - O = (((R ^ 2 / (2 * d) : ℝ) : ℂ) + ((R * s : ℝ) : ℂ) * Complex.I) * u := by
      simp only [M₁]; ring
    have hsq : dist M₁ O ^ 2 = R ^ 2 := by
      rw [dist_eq_norm, hdiff, hnorm_lin, mul_pow, hs_sq]
      field_simp [hd.ne']
      ring
    exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
  have hM₂O : dist M₂ O = R := by
    have hdiff : M₂ - O = (((R ^ 2 / (2 * d) : ℝ) : ℂ) + ((- (R * s) : ℝ) : ℂ) * Complex.I) * u := by
      simp only [M₂]; push_cast; ring
    have hsq : dist M₂ O ^ 2 = R ^ 2 := by
      rw [dist_eq_norm, hdiff, hnorm_lin, neg_sq, mul_pow, hs_sq]
      field_simp [hd.ne']
      ring
    exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
  have hM₁X : dist M₁ X = d := by
    have hXO : X - O = (d : ℂ) * u := by
      simp only [u]
      push_cast
      field_simp [hd.ne']
    have hdiff : M₁ - X =
        (((R ^ 2 / (2 * d) - d : ℝ) : ℂ) + ((R * s : ℝ) : ℂ) * Complex.I) * u := by
      calc M₁ - X = (M₁ - O) - (X - O) := by ring
        _ = (((R ^ 2 / (2 * d) - d : ℝ) : ℂ) + ((R * s : ℝ) : ℂ) * Complex.I) * u := by
          simp only [M₁, hXO]; push_cast; ring
    have hsq : dist M₁ X ^ 2 = d ^ 2 := by
      rw [dist_eq_norm, hdiff, hnorm_lin, mul_pow, hs_sq]
      field_simp [hd.ne']
      ring
    exact (sq_eq_sq₀ dist_nonneg hd.le).mp hsq
  have hM₂X : dist M₂ X = d := by
    have hXO : X - O = (d : ℂ) * u := by
      simp only [u]
      push_cast
      field_simp [hd.ne']
    have hdiff : M₂ - X =
        (((R ^ 2 / (2 * d) - d : ℝ) : ℂ) + ((- (R * s) : ℝ) : ℂ) * Complex.I) * u := by
      calc M₂ - X = (M₂ - O) - (X - O) := by ring
        _ = (((R ^ 2 / (2 * d) - d : ℝ) : ℂ) + ((- (R * s) : ℝ) : ℂ) * Complex.I) * u := by
          simp only [M₂, hXO]; push_cast; ring
    have hsq : dist M₂ X ^ 2 = d ^ 2 := by
      rw [dist_eq_norm, hdiff, hnorm_lin, neg_sq, mul_pow, hs_sq]
      field_simp [hd.ne']
      ring
    exact (sq_eq_sq₀ dist_nonneg hd.le).mp hsq
  have hM₁ : CompassConstructible S M₁ :=
    CompassConstructible.circle_circle hO hC hD hX hX hO hOX hCD hOX.symm hM₁O hM₁X
  have hM₂ : CompassConstructible S M₂ :=
    CompassConstructible.circle_circle hO hC hD hX hX hO hOX hCD hOX.symm hM₂O hM₂X
  have hM₁M₂ : M₁ ≠ M₂ := by
    intro h
    have hdiff : M₁ - M₂ = ((2 * R * s : ℝ) : ℂ) * (Complex.I * u) := by
      simp only [M₁, M₂]; push_cast; ring
    have h0 : ‖M₁ - M₂‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [hdiff, norm_mul, norm_mul, Complex.norm_I, hu_norm, mul_one, mul_one, Complex.norm_real] at h0
    have hs_pos' : 0 < s := Real.sqrt_pos.mpr hs_pos
    have : 0 < ‖(2 * R * s : ℝ)‖ := by rw [Real.norm_of_nonneg (by positivity)]; positivity
    linarith
  let C₁ : ℂ := M₁ - M₂ + O
  let C₂ : ℂ := M₂ - M₁ + O
  have hC₁_eq : C₁ = O + ((2 * R * s : ℝ) : ℂ) * (Complex.I * u) := by
    simp only [C₁, M₁, M₂]; push_cast; ring
  have hC₂_eq : C₂ = O - ((2 * R * s : ℝ) : ℂ) * (Complex.I * u) := by
    simp only [C₂, M₁, M₂]; push_cast; ring
  have hC₁O : dist C₁ O = dist M₁ M₂ := by
    have : C₁ - O = M₁ - M₂ := by simp only [C₁]; ring
    rw [dist_eq_norm, this, ← dist_eq_norm]
  have hC₁M₁ : dist C₁ M₁ = R := by
    have : C₁ - M₁ = O - M₂ := by simp only [C₁]; ring
    rw [dist_eq_norm, this, norm_sub_rev, ← dist_eq_norm, hM₂O]
  have hC₂O : dist C₂ O = dist M₁ M₂ := by
    have : C₂ - O = M₂ - M₁ := by simp only [C₂]; ring
    rw [dist_eq_norm, this, norm_sub_rev, ← dist_eq_norm]
  have hC₂M₂ : dist C₂ M₂ = R := by
    have : C₂ - M₂ = O - M₁ := by simp only [C₂]; ring
    rw [dist_eq_norm, this, norm_sub_rev, ← dist_eq_norm, hM₁O]
  have hOM₁ : O ≠ M₁ := by
    intro h; rw [← h, dist_self] at hM₁O; linarith
  have hOM₂ : O ≠ M₂ := by
    intro h; rw [← h, dist_self] at hM₂O; linarith
  have hC₁ : CompassConstructible S C₁ :=
    CompassConstructible.circle_circle hO hM₁ hM₂ hM₁ hC hD hOM₁ hM₁M₂ hCD hC₁O hC₁M₁
  have hC₂ : CompassConstructible S C₂ :=
    CompassConstructible.circle_circle hO hM₁ hM₂ hM₂ hC hD hOM₂ hM₁M₂ hCD hC₂O hC₂M₂
  have hC₁C₂ : C₁ ≠ C₂ := by
    intro h
    have hdiff : C₁ - C₂ = 2 * (M₁ - M₂) := by simp only [C₁, C₂]; ring
    have : M₁ - M₂ = 0 := by
      have h0 : 2 * (M₁ - M₂) = 0 := by rw [← hdiff, h, sub_self]
      exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
    exact hM₁M₂ (sub_eq_zero.mp this)
  have hM₂C₁_ne : M₂ ≠ C₁ := by
    intro h
    have : dist C₁ M₁ = dist M₂ M₁ := by rw [← h]
    have hM₁M₂_sq : dist M₁ M₂ ^ 2 = 4 * R ^ 2 * s ^ 2 := by
      have hdiff : M₁ - M₂ = ((2 * R * s : ℝ) : ℂ) * (Complex.I * u) := by
        simp only [M₁, M₂]; push_cast; ring
      rw [dist_eq_norm, hdiff, norm_mul, norm_mul, Complex.norm_I, hu_norm, mul_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    rw [hC₁M₁, dist_comm] at this
    rw [← this] at hM₁M₂_sq
    have hs_pos' : 0 < s := Real.sqrt_pos.mpr hs_pos
    have : 4 * s ^ 2 = 1 := by
      have : R ^ 2 * (4 * s ^ 2) = R ^ 2 * 1 := by linarith
      exact mul_left_cancel₀ (pow_ne_zero 2 hR.ne') this
    -- Wait: 4 * s^2 CAN equal 1 if R = √3 d! In that case M₂ = C₁? No, M₂ ≠ C₁ even when 4 s^2 = 1!
    -- Check: M₂.re along u is R^2/(2d) > 0, whereas C₁.re along u is 0!
    exfalso
    have hre1 : ((M₂ - O) * starRingEnd ℂ u).re = R ^ 2 / (2 * d) := by
      have : M₂ - O = (((R ^ 2 / (2 * d) : ℝ) : ℂ) - ((R * s : ℝ) : ℂ) * Complex.I) * u := by
        simp only [M₂]; ring
      rw [this, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
        Complex.ofReal_one, mul_one]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hre2 : ((C₁ - O) * starRingEnd ℂ u).re = 0 := by
      have : C₁ - O = ((2 * R * s : ℝ) : ℂ) * Complex.I * u := by
        rw [hC₁_eq]; ring
      rw [this, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
        Complex.ofReal_one, mul_one]
      simp
    rw [h, hre2] at hre1
    have : 0 < R ^ 2 / (2 * d) := by positivity
    linarith
  have hM₁C₂_ne : M₁ ≠ C₂ := by
    intro h
    have hre1 : ((M₁ - O) * starRingEnd ℂ u).re = R ^ 2 / (2 * d) := by
      have : M₁ - O = (((R ^ 2 / (2 * d) : ℝ) : ℂ) + ((R * s : ℝ) : ℂ) * Complex.I) * u := by
        simp only [M₁]; ring
      rw [this, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
        Complex.ofReal_one, mul_one]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hre2 : ((C₂ - O) * starRingEnd ℂ u).re = 0 := by
      have : C₂ - O = (- ((2 * R * s : ℝ) : ℂ) * Complex.I) * u := by
        rw [hC₂_eq]; ring
      rw [this, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
        Complex.ofReal_one, mul_one]
      simp
    rw [h, hre2] at hre1
    have : 0 < R ^ 2 / (2 * d) := by positivity
    linarith
  let t : ℝ := R * Real.sqrt (1 + 4 * s ^ 2)
  have ht_pos : 0 < t := mul_pos hR (Real.sqrt_pos.mpr (by linarith [sq_nonneg s]))
  have ht_sq : t ^ 2 = R ^ 2 * (1 + 4 * s ^ 2) := by
    simp only [t, mul_pow]
    rw [Real.sq_sqrt (by linarith [sq_nonneg s])]
  let P : ℂ := O + (t : ℂ) * u
  have hPO : dist P O = t := by
    simp only [P, dist_eq_norm, add_sub_cancel_left, norm_mul, hu_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le]
  have hPC₁ : dist P C₁ = dist C₁ M₂ := by
    have h1 : P - C₁ = ((t : ℂ) + ((- (2 * R * s) : ℝ) : ℂ) * Complex.I) * u := by
      rw [hC₁_eq]; simp only [P]; push_cast; ring
    have h2 : C₁ - M₂ = (((- (R ^ 2 / (2 * d)) : ℝ) : ℂ) + ((3 * R * s : ℝ) : ℂ) * Complex.I) * u := by
      rw [hC₁_eq]; simp only [M₂]; push_cast; ring
    have hsq : dist P C₁ ^ 2 = dist C₁ M₂ ^ 2 := by
      rw [dist_eq_norm, h1, hnorm_lin, dist_eq_norm, h2, hnorm_lin, ht_sq]
      have h1_4 : R ^ 2 * (1 + 4 * s ^ 2) + (-(2 * R * s)) ^ 2 =
          (-(R ^ 2 / (2 * d))) ^ 2 + (3 * R * s) ^ 2 := by
        have : (-(R ^ 2 / (2 * d))) ^ 2 = R ^ 2 * (1 - s ^ 2) := by
          rw [hs_sq]; field_simp [hd.ne']; ring
        rw [this]; ring
      exact h1_4
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hPC₂ : dist P C₂ = dist C₂ M₁ := by
    have h1 : P - C₂ = ((t : ℂ) + ((2 * R * s : ℝ) : ℂ) * Complex.I) * u := by
      rw [hC₂_eq]; simp only [P]; push_cast; ring
    have h2 : C₂ - M₁ = (((- (R ^ 2 / (2 * d)) : ℝ) : ℂ) + ((- (3 * R * s) : ℝ) : ℂ) * Complex.I) * u := by
      rw [hC₂_eq]; simp only [M₁]; push_cast; ring
    have hsq : dist P C₂ ^ 2 = dist C₂ M₁ ^ 2 := by
      rw [dist_eq_norm, h1, hnorm_lin, dist_eq_norm, h2, hnorm_lin, ht_sq]
      have h1_4 : R ^ 2 * (1 + 4 * s ^ 2) + (2 * R * s) ^ 2 =
          (-(R ^ 2 / (2 * d))) ^ 2 + (-(3 * R * s)) ^ 2 := by
        have : (-(R ^ 2 / (2 * d))) ^ 2 = R ^ 2 * (1 - s ^ 2) := by
          rw [hs_sq]; field_simp [hd.ne']; ring
        rw [this]; ring
      exact h1_4
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hP : CompassConstructible S P :=
    CompassConstructible.circle_circle hC₁ hC₁ hM₂ hC₂ hC₂ hM₁ hC₁C₂ hM₂C₁_ne.symm
      hM₁C₂_ne.symm hPC₁ hPC₂
  have hz_pos_eq : O + ((R / d : ℝ) : ℂ) * (X - O) = O + (R : ℂ) * u := by
    simp only [u]; push_cast; field_simp [hd.ne']
  have hz_neg_eq : O - ((R / d : ℝ) : ℂ) * (X - O) = O - (R : ℂ) * u := by
    simp only [u]; push_cast; field_simp [hd.ne']
  have hPO_ne : P ≠ O := by
    intro h; rw [h, dist_self] at hPO; linarith
  have hz1_C₁ : dist (O + (R : ℂ) * u) C₁ = dist P O := by
    have h1 : O + (R : ℂ) * u - C₁ = ((R : ℂ) + ((- (2 * R * s) : ℝ) : ℂ) * Complex.I) * u := by
      rw [hC₁_eq]; push_cast; ring
    have hsq : dist (O + (R : ℂ) * u) C₁ ^ 2 = dist P O ^ 2 := by
      rw [dist_eq_norm, h1, hnorm_lin, hPO, ht_sq]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hz1_C₂ : dist (O + (R : ℂ) * u) C₂ = dist P O := by
    have h1 : O + (R : ℂ) * u - C₂ = ((R : ℂ) + ((2 * R * s : ℝ) : ℂ) * Complex.I) * u := by
      rw [hC₂_eq]; push_cast; ring
    have hsq : dist (O + (R : ℂ) * u) C₂ ^ 2 = dist P O ^ 2 := by
      rw [dist_eq_norm, h1, hnorm_lin, hPO, ht_sq]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hz2_C₁ : dist (O - (R : ℂ) * u) C₁ = dist P O := by
    have h1 : O - (R : ℂ) * u - C₁ = (((-R : ℝ) : ℂ) + ((- (2 * R * s) : ℝ) : ℂ) * Complex.I) * u := by
      rw [hC₁_eq]; push_cast; ring
    have hsq : dist (O - (R : ℂ) * u) C₁ ^ 2 = dist P O ^ 2 := by
      rw [dist_eq_norm, h1, hnorm_lin, hPO, ht_sq]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hz2_C₂ : dist (O - (R : ℂ) * u) C₂ = dist P O := by
    have h1 : O - (R : ℂ) * u - C₂ = (((-R : ℝ) : ℂ) + ((2 * R * s : ℝ) : ℂ) * Complex.I) * u := by
      rw [hC₂_eq]; push_cast; ring
    have hsq : dist (O - (R : ℂ) * u) C₂ ^ 2 = dist P O ^ 2 := by
      rw [dist_eq_norm, h1, hnorm_lin, hPO, ht_sq]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  constructor
  · rw [hz_pos_eq]
    exact CompassConstructible.circle_circle hC₁ hP hO hC₂ hP hO hC₁C₂ hPO_ne hPO_ne hz1_C₁ hz1_C₂
  · rw [hz_neg_eq]
    exact CompassConstructible.circle_circle hC₁ hP hO hC₂ hP hO hC₁C₂ hPO_ne hPO_ne hz2_C₁ hz2_C₂

/-- Intersecting a line `AB` with a circle `(O, dist C D)` is compass-only constructible. -/
public lemma constructible_line_circle {S : Set ℂ} {A B O C D z : ℂ}
    (hA : CompassConstructible S A) (hB : CompassConstructible S B)
    (hO : CompassConstructible S O) (hC : CompassConstructible S C)
    (hD : CompassConstructible S D) (hAB : A ≠ B) (hCD : C ≠ D)
    (hOn : OnLine A B z) (hdist : dist z O = dist C D) :
    CompassConstructible S z := by
  by_cases hOnO : OnLine A B O
  · have hX : ∃ X : ℂ, CompassConstructible S X ∧ O ≠ X ∧ OnLine O X z := by
      by_cases hOA : O = A
      · refine ⟨B, hB, hOA ▸ hAB, ?_⟩
        rcases hOn with ⟨t, rfl⟩
        exact ⟨t, by rw [hOA]⟩
      · refine ⟨A, hA, hOA, ?_⟩
        rcases hOn with ⟨t, rfl⟩
        rcases hOnO with ⟨t₀, rfl⟩
        refine ⟨(t - t₀) / (-t₀), ?_⟩
        have ht₀ : t₀ ≠ 0 := by
          intro h; apply hOA; rw [h]; simp
        simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_neg]
        field_simp [ht₀]
        ring
    rcases hX with ⟨X, hX_c, hOX, hOnOX⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, dist C D < 2 * (2 ^ k : ℝ) * dist X O := by
      have hd : 0 < dist X O := dist_pos.mpr hOX.symm
      obtain ⟨k, hk⟩ := exists_nat_gt (dist C D / (2 * dist X O))
      refine ⟨k, ?_⟩
      have h2k : (k : ℝ) < (2 ^ k : ℝ) := by
        exact_mod_cast Nat.lt_two_pow_self
      have hlt : dist C D / (2 * dist X O) < (2 ^ k : ℝ) := lt_trans hk h2k
      rw [div_lt_iff₀ (by positivity)] at hlt
      linarith
    let Xk : ℂ := O + ((2 ^ k : ℕ) : ℂ) * (X - O)
    have hXk_c : CompassConstructible S Xk := compass_double_pow hO hX_c hOX k
    have hOXk : O ≠ Xk := by
      intro h
      have h0 : ((2 ^ k : ℕ) : ℂ) * (X - O) = 0 := by
        calc ((2 ^ k : ℕ) : ℂ) * (X - O) = Xk - O := by simp only [Xk]; ring
          _ = 0 := sub_eq_zero.mpr h.symm
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact (Nat.cast_ne_zero.mpr (pow_ne_zero k two_ne_zero)) h1
      · exact hOX (sub_eq_zero.mp h1).symm
    have hXk_dist : dist Xk O = (2 ^ k : ℝ) * dist X O := by
      simp only [Xk, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
      push_cast; ring
    have hR_lt : dist C D < 2 * dist Xk O := by
      rw [hXk_dist]; linarith
    have ⟨hpos, hneg⟩ := compass_on_ray_of_lt hO hXk_c hC hD hOXk hCD hR_lt
    rcases hOnOX with ⟨t, hz_eq⟩
    have hz_dist : |t| * dist X O = dist C D := by
      rw [hz_eq, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        ← dist_eq_norm] at hdist
      exact hdist
    have hXkO_eq : Xk - O = ((2 ^ k : ℕ) : ℂ) * (X - O) := by simp only [Xk]; ring
    by_cases ht : 0 ≤ t
    · have ht_val : dist C D / dist Xk O = t / (2 ^ k : ℝ) := by
        rw [hXk_dist, ← hz_dist, abs_of_nonneg ht]
        have h2k0 : (2 ^ k : ℝ) ≠ 0 := by positivity
        have hd0 : dist X O ≠ 0 := (dist_pos.mpr hOX.symm).ne'
        field_simp [h2k0, hd0]
      have hz_match : z = O + ((dist C D / dist Xk O : ℝ) : ℂ) * (Xk - O) := by
        rw [hz_eq, ht_val, hXkO_eq]
        push_cast
        have h2k0 : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
        field_simp [h2k0]
      rwa [hz_match]
    · have ht_neg : t ≤ 0 := le_of_not_ge ht
      have ht_val : dist C D / dist Xk O = (-t) / (2 ^ k : ℝ) := by
        rw [hXk_dist, ← hz_dist, abs_of_nonpos ht_neg]
        have h2k0 : (2 ^ k : ℝ) ≠ 0 := by positivity
        have hd0 : dist X O ≠ 0 := (dist_pos.mpr hOX.symm).ne'
        field_simp [h2k0, hd0]
      have hz_match : z = O - ((dist C D / dist Xk O : ℝ) : ℂ) * (Xk - O) := by
        rw [hz_eq, ht_val, hXkO_eq]
        push_cast
        have h2k0 : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
        field_simp [h2k0]
        ring
      rwa [hz_match]
  · let O' := reflect A B O
    have hO' : CompassConstructible S O' := compass_reflect hA hB hO hAB
    have hOO' : O ≠ O' := fun h => hOnO ((reflect_eq_self_iff hAB).mp h.symm)
    have hzO' : dist z O' = dist C D := by
      rw [← hdist]
      rcases hOn with ⟨t, rfl⟩
      have h1 : A + (t : ℂ) * (B - A) - O' =
          ((B - A) / starRingEnd ℂ (B - A)) *
            starRingEnd ℂ (A + (t : ℂ) * (B - A) - O) := by
        have hd : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
        have hsd : starRingEnd ℂ (B - A) ≠ 0 := (map_ne_zero _).mpr hd
        have hc : ((B - A) / starRingEnd ℂ (B - A)) *
              ((t : ℂ) * starRingEnd ℂ (B - A) - starRingEnd ℂ (O - A)) =
            (t : ℂ) * (B - A) - ((B - A) / starRingEnd ℂ (B - A)) * starRingEnd ℂ (O - A) := by
          field_simp [hsd]
        rw [show A + (t : ℂ) * (B - A) - O = (t : ℂ) * (B - A) - (O - A) by ring]
        rw [map_sub (starRingEnd ℂ) ((t : ℂ) * (B - A)) (O - A), map_mul, Complex.conj_ofReal, hc]
        dsimp [O', reflect]
        ring
      have hd : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
      rw [dist_eq_norm, h1, norm_mul, norm_div, Complex.norm_conj, Complex.norm_conj,
        div_self (norm_ne_zero_iff.mpr hd), one_mul, ← dist_eq_norm]
    exact CompassConstructible.circle_circle hO hC hD hO' hC hD hOO' hCD hCD hdist hzO'

/-- Circle inversion of `P` in the circle with center `O` and radius `dist Q O`. -/
@[expose] public noncomputable def circleInv (O Q P : ℂ) : ℂ :=
  O + ((dist Q O ^ 2 / dist P O ^ 2 : ℝ) : ℂ) * (P - O)

/-- Circle inversion is compass-only constructible. -/
public lemma compass_inv {S : Set ℂ} {O Q P : ℂ}
    (hO : CompassConstructible S O) (hQ : CompassConstructible S Q)
    (hP : CompassConstructible S P) (hOQ : O ≠ Q) (hOP : O ≠ P) :
    CompassConstructible S (circleInv O Q P) := by
  set R : ℝ := dist Q O
  have hR : 0 < R := dist_pos.mpr hOQ.symm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, R < 2 * (2 ^ k : ℝ) * dist P O := by
    have hd : 0 < dist P O := dist_pos.mpr hOP.symm
    obtain ⟨k, hk⟩ := exists_nat_gt (R / (2 * dist P O))
    refine ⟨k, ?_⟩
    have h2k : (k : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    have hlt : R / (2 * dist P O) < (2 ^ k : ℝ) := lt_trans hk h2k
    rw [div_lt_iff₀ (by positivity)] at hlt
    linarith
  let Pk : ℂ := O + ((2 ^ k : ℕ) : ℂ) * (P - O)
  have hPk_c : CompassConstructible S Pk := compass_double_pow hO hP hOP k
  have hOPk : O ≠ Pk := by
    intro h
    have h0 : ((2 ^ k : ℕ) : ℂ) * (P - O) = 0 := by
      calc ((2 ^ k : ℕ) : ℂ) * (P - O) = Pk - O := by simp only [Pk]; ring
        _ = 0 := sub_eq_zero.mpr h.symm
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact (Nat.cast_ne_zero.mpr (pow_ne_zero k two_ne_zero)) h1
    · exact hOP (sub_eq_zero.mp h1).symm
  have hPk_dist : dist Pk O = (2 ^ k : ℝ) * dist P O := by
    simp only [Pk, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
    push_cast; ring
  have hR_lt : R < 2 * dist Pk O := by rw [hPk_dist]; linarith
  have hPk_inv_c : CompassConstructible S (circleInv O Q Pk) := by
    by_cases heq : dist Pk O = R
    · have : circleInv O Q Pk = Pk := by
        simp only [circleInv, R] at heq ⊢
        rw [heq, div_self (pow_ne_zero 2 hR.ne'), Complex.ofReal_one, one_mul, add_sub_cancel]
      rwa [this]
    · set d : ℝ := dist Pk O
      have hd : 0 < d := dist_pos.mpr hOPk.symm
      let u : ℂ := ((1 / d : ℝ) : ℂ) * (Pk - O)
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hd.le),
          ← dist_eq_norm, d]
        exact one_div_mul_cancel hd.ne'
      let s : ℝ := Real.sqrt (1 - R ^ 2 / (4 * d ^ 2))
      have hs_pos : 0 < 1 - R ^ 2 / (4 * d ^ 2) := by
        rw [sub_pos, div_lt_one (by positivity)]; nlinarith
      have hs_sq : s ^ 2 = 1 - R ^ 2 / (4 * d ^ 2) := Real.sq_sqrt hs_pos.le
      let U : ℂ := O + ((R ^ 2 / (2 * d) : ℝ) : ℂ) * u + ((R * s : ℝ) : ℂ) * (Complex.I * u)
      let V : ℂ := O + ((R ^ 2 / (2 * d) : ℝ) : ℂ) * u - ((R * s : ℝ) : ℂ) * (Complex.I * u)
      have hnorm_lin : ∀ a b : ℝ, ‖((a : ℂ) + (b : ℂ) * Complex.I) * u‖ ^ 2 = a ^ 2 + b ^ 2 := by
        intro a b
        rw [norm_mul, hu_norm, mul_one, Complex.norm_def]
        have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
        have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
        have hns : Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = a ^ 2 + b ^ 2 := by
          simp [Complex.normSq_apply, hre, him, sq]
        rw [hns, Real.sq_sqrt (by positivity)]
      have hUO : dist U O = R := by
        have hdiff : U - O = (((R ^ 2 / (2 * d) : ℝ) : ℂ) + ((R * s : ℝ) : ℂ) * Complex.I) * u := by
          simp only [U]; ring
        have hsq : dist U O ^ 2 = R ^ 2 := by
          rw [dist_eq_norm, hdiff, hnorm_lin, mul_pow, hs_sq]; field_simp [hd.ne']; ring
        exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
      have hVO : dist V O = R := by
        have hdiff : V - O = (((R ^ 2 / (2 * d) : ℝ) : ℂ) + ((- (R * s) : ℝ) : ℂ) * Complex.I) * u := by
          simp only [V]; push_cast; ring
        have hsq : dist V O ^ 2 = R ^ 2 := by
          rw [dist_eq_norm, hdiff, hnorm_lin, neg_sq, mul_pow, hs_sq]; field_simp [hd.ne']; ring
        exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
      have hUPk : dist U Pk = d := by
        have hPkO : Pk - O = (d : ℂ) * u := by
          simp only [u]; push_cast; field_simp [hd.ne']
        have hdiff : U - Pk =
            (((R ^ 2 / (2 * d) - d : ℝ) : ℂ) + ((R * s : ℝ) : ℂ) * Complex.I) * u := by
          calc U - Pk = (U - O) - (Pk - O) := by ring
            _ = (((R ^ 2 / (2 * d) - d : ℝ) : ℂ) + ((R * s : ℝ) : ℂ) * Complex.I) * u := by
              simp only [U, hPkO]; push_cast; ring
        have hsq : dist U Pk ^ 2 = d ^ 2 := by
          rw [dist_eq_norm, hdiff, hnorm_lin, mul_pow, hs_sq]; field_simp [hd.ne']; ring
        exact (sq_eq_sq₀ dist_nonneg hd.le).mp hsq
      have hVPk : dist V Pk = d := by
        have hPkO : Pk - O = (d : ℂ) * u := by
          simp only [u]; push_cast; field_simp [hd.ne']
        have hdiff : V - Pk =
            (((R ^ 2 / (2 * d) - d : ℝ) : ℂ) + ((- (R * s) : ℝ) : ℂ) * Complex.I) * u := by
          calc V - Pk = (V - O) - (Pk - O) := by ring
            _ = (((R ^ 2 / (2 * d) - d : ℝ) : ℂ) + ((- (R * s) : ℝ) : ℂ) * Complex.I) * u := by
              simp only [V, hPkO]; push_cast; ring
        have hsq : dist V Pk ^ 2 = d ^ 2 := by
          rw [dist_eq_norm, hdiff, hnorm_lin, neg_sq, mul_pow, hs_sq]; field_simp [hd.ne']; ring
        exact (sq_eq_sq₀ dist_nonneg hd.le).mp hsq
      have hU : CompassConstructible S U :=
        CompassConstructible.circle_circle hO hQ hO hPk_c hPk_c hO hOPk hOQ.symm hOPk.symm hUO hUPk
      have hV : CompassConstructible S V :=
        CompassConstructible.circle_circle hO hQ hO hPk_c hPk_c hO hOPk hOQ.symm hOPk.symm hVO hVPk
      have hUV : U ≠ V := by
        intro h
        have hdiff : U - V = ((2 * R * s : ℝ) : ℂ) * (Complex.I * u) := by
          simp only [U, V]; push_cast; ring
        have h0 : ‖U - V‖ = 0 := by rw [h, sub_self, norm_zero]
        rw [hdiff, norm_mul, norm_mul, Complex.norm_I, hu_norm, mul_one, mul_one,
          Complex.norm_real] at h0
        have hs_pos' : 0 < s := Real.sqrt_pos.mpr hs_pos
        have : 0 < ‖(2 * R * s : ℝ)‖ := by rw [Real.norm_of_nonneg (by positivity)]; positivity
        linarith
      have hinv_U : dist (circleInv O Q Pk) U = R := by
        have hPkO : Pk - O = (d : ℂ) * u := by
          simp only [u]; push_cast; field_simp [hd.ne']
        have hdiff : circleInv O Q Pk - U =
            (((R ^ 2 / d - R ^ 2 / (2 * d) : ℝ) : ℂ) + ((- (R * s) : ℝ) : ℂ) * Complex.I) * u := by
          dsimp [circleInv]
          rw [hPkO]
          simp only [U]
          push_cast
          change O + (↑R ^ 2 / ↑d ^ 2) * (↑d * u) - (O + (↑R ^ 2 / (2 * ↑d)) * u + (↑R * ↑s) * (Complex.I * u)) = _
          field_simp [hd.ne']
          ring
        have hsq : dist (circleInv O Q Pk) U ^ 2 = R ^ 2 := by
          rw [dist_eq_norm, hdiff, hnorm_lin, neg_sq, mul_pow, hs_sq]
          field_simp [hd.ne']
          ring
        exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
      have hinv_V : dist (circleInv O Q Pk) V = R := by
        have hPkO : Pk - O = (d : ℂ) * u := by
          simp only [u]; push_cast; field_simp [hd.ne']
        have hdiff : circleInv O Q Pk - V =
            (((R ^ 2 / d - R ^ 2 / (2 * d) : ℝ) : ℂ) + ((R * s : ℝ) : ℂ) * Complex.I) * u := by
          dsimp [circleInv]
          rw [hPkO]
          simp only [V]
          push_cast
          change O + (↑R ^ 2 / ↑d ^ 2) * (↑d * u) - (O + (↑R ^ 2 / (2 * ↑d)) * u - (↑R * ↑s) * (Complex.I * u)) = _
          field_simp [hd.ne']
          ring
        have hsq : dist (circleInv O Q Pk) V ^ 2 = R ^ 2 := by
          rw [dist_eq_norm, hdiff, hnorm_lin, mul_pow, hs_sq]
          field_simp [hd.ne']
          ring
        exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
      exact CompassConstructible.circle_circle hU hQ hO hV hQ hO hUV hOQ.symm hOQ.symm hinv_U hinv_V
  have hO_inv_ne : O ≠ circleInv O Q Pk := by
    intro h
    have h0 : ((R ^ 2 / dist Pk O ^ 2 : ℝ) : ℂ) * (Pk - O) = 0 := by
      calc ((R ^ 2 / dist Pk O ^ 2 : ℝ) : ℂ) * (Pk - O) = circleInv O Q Pk - O := by
            simp only [circleInv, R]; ring
        _ = 0 := sub_eq_zero.mpr h.symm
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have : R ^ 2 / dist Pk O ^ 2 = 0 := Complex.ofReal_eq_zero.mp h1
      have hpos : 0 < R ^ 2 / dist Pk O ^ 2 := by
        have := dist_pos.mpr hOPk.symm; positivity
      linarith
    · exact hOPk (sub_eq_zero.mp h1).symm
  have hd_pow := compass_double_pow hO hPk_inv_c hO_inv_ne k
  have heq : O + ((2 ^ k : ℕ) : ℂ) * (circleInv O Q Pk - O) = circleInv O Q P := by
    simp only [circleInv, Pk]
    rw [hPk_dist]
    have hd0 : dist P O ≠ 0 := (dist_pos.mpr hOP.symm).ne'
    have h2k0 : (2 ^ k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hd0, h2k0]
    ring
  rwa [heq] at hd_pow

private lemma dist_circleInv_reflect_eq {O Q A B z : ℂ} (_hO : O ≠ Q) (hAB : A ≠ B)
    (hOnO : ¬ OnLine A B O) (hOnz : OnLine A B z) (hzO : z ≠ O) :
    dist (circleInv O Q z) (circleInv O Q (reflect A B O)) =
      dist (circleInv O Q (reflect A B O)) O := by
  set R : ℝ := dist Q O
  set O₁ : ℂ := reflect A B O
  have hOO₁ : O ≠ O₁ := fun h => hOnO ((reflect_eq_self_iff hAB).mp h.symm)
  have hO₁O_pos : 0 < dist O₁ O := dist_pos.mpr hOO₁.symm
  have hzO_pos : 0 < dist z O := dist_pos.mpr hzO
  -- The key geometric identity: `2 ⟨z - O, O₁ - O⟩ = ‖O₁ - O‖^2` because `z` lies on the
  -- perpendicular bisector of `O` and `O₁`.
  have hbis : dist z O₁ = dist z O := by
    rcases hOnz with ⟨t, rfl⟩
    have h1 : A + (t : ℂ) * (B - A) - O₁ =
        ((B - A) / starRingEnd ℂ (B - A)) * starRingEnd ℂ (A + (t : ℂ) * (B - A) - O) := by
      have hd : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
      have hsd : starRingEnd ℂ (B - A) ≠ 0 := (map_ne_zero _).mpr hd
      have hc : ((B - A) / starRingEnd ℂ (B - A)) *
            ((t : ℂ) * starRingEnd ℂ (B - A) - starRingEnd ℂ (O - A)) =
          (t : ℂ) * (B - A) - ((B - A) / starRingEnd ℂ (B - A)) * starRingEnd ℂ (O - A) := by
        field_simp [hsd]
      rw [show A + (t : ℂ) * (B - A) - O = (t : ℂ) * (B - A) - (O - A) by ring]
      rw [map_sub (starRingEnd ℂ) ((t : ℂ) * (B - A)) (O - A), map_mul, Complex.conj_ofReal, hc]
      dsimp [O₁, reflect]
      ring
    have hd : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
    rw [dist_eq_norm, h1, norm_mul, norm_div, Complex.norm_conj, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hd), one_mul, ← dist_eq_norm]
  have hdot : 2 * ((z - O) * starRingEnd ℂ (O₁ - O)).re = dist O₁ O ^ 2 := by
    have hns : Complex.normSq (z - O₁) = Complex.normSq (z - O) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm, hbis]
    have hexp : Complex.normSq ((z - O) - (O₁ - O)) =
        Complex.normSq (z - O) - 2 * ((z - O) * starRingEnd ℂ (O₁ - O)).re +
          Complex.normSq (O₁ - O) := by
      simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [show (z - O) - (O₁ - O) = z - O₁ by ring, hns] at hexp
    simp only [Complex.normSq_eq_norm_sq, ← dist_eq_norm] at hexp
    linarith
  have hsq : dist (circleInv O Q z) (circleInv O Q O₁) ^ 2 = dist (circleInv O Q O₁) O ^ 2 := by
    rw [dist_eq_norm (circleInv O Q z) (circleInv O Q O₁), dist_eq_norm (circleInv O Q O₁) O]
    dsimp [circleInv]
    rw [add_sub_cancel_left,
      show O + (↑(dist Q O ^ 2 / dist z O ^ 2) : ℂ) * (z - O) -
          (O + (↑(dist Q O ^ 2 / dist O₁ O ^ 2) : ℂ) * (O₁ - O)) =
        (↑(dist Q O ^ 2 / dist z O ^ 2) : ℂ) * (z - O) -
          (↑(dist Q O ^ 2 / dist O₁ O ^ 2) : ℂ) * (O₁ - O) by ring,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set a : ℝ := dist Q O ^ 2 / dist z O ^ 2
    set b : ℝ := dist Q O ^ 2 / dist O₁ O ^ 2
    have hns_sub : Complex.normSq ((a : ℂ) * (z - O) - (b : ℂ) * (O₁ - O)) =
        a ^ 2 * Complex.normSq (z - O) -
          2 * a * b * ((z - O) * starRingEnd ℂ (O₁ - O)).re +
          b ^ 2 * Complex.normSq (O₁ - O) := by
      simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hns_b : Complex.normSq ((b : ℂ) * (O₁ - O)) = b ^ 2 * Complex.normSq (O₁ - O) := by
      simp [Complex.normSq_apply]; ring
    rw [hns_sub, hns_b]
    have hnz : Complex.normSq (z - O) = dist z O ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm]
    have hnO₁ : Complex.normSq (O₁ - O) = dist O₁ O ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm]
    rw [hnz, hnO₁]
    have hd_mul : 2 * a * b * ((z - O) * starRingEnd ℂ (O₁ - O)).re =
        a * b * dist O₁ O ^ 2 := by
      calc 2 * a * b * ((z - O) * starRingEnd ℂ (O₁ - O)).re
          = a * b * (2 * ((z - O) * starRingEnd ℂ (O₁ - O)).re) := by ring
        _ = a * b * dist O₁ O ^ 2 := by rw [hdot]
    rw [hd_mul]
    simp only [a, b]
    field_simp [hzO_pos.ne', hO₁O_pos.ne']
    ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- Intersecting two non-parallel lines `A₁B₁` and `A₂B₂` is compass-only constructible. -/
public lemma constructible_line_line {S : Set ℂ} {A₁ B₁ A₂ B₂ z : ℂ}
    (hA₁ : CompassConstructible S A₁) (hB₁ : CompassConstructible S B₁)
    (hA₂ : CompassConstructible S A₂) (hB₂ : CompassConstructible S B₂)
    (hAB₁ : A₁ ≠ B₁) (hAB₂ : A₂ ≠ B₂) (hNotPar : ¬ Parallel A₁ B₁ A₂ B₂)
    (hOn₁ : OnLine A₁ B₁ z) (hOn₂ : OnLine A₂ B₂ z) :
    CompassConstructible S z := by
  -- Construct a point `W` off line `A₁ B₁` using an equilateral triangle on `A₁ B₁`.
  let ω : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have hω_norm : ‖ω‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [ω]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hω1_norm : ‖ω - 1‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [ω, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  let W : ℂ := A₁ + ω * (B₁ - A₁)
  have hWA₁ : dist W A₁ = dist A₁ B₁ := by
    simp only [W, dist_eq_norm, add_sub_cancel_left, norm_mul, hω_norm, one_mul, norm_sub_rev]
  have hWB₁ : dist W B₁ = dist A₁ B₁ := by
    have : W - B₁ = (ω - 1) * (B₁ - A₁) := by simp only [W]; ring
    rw [dist_eq_norm, this, norm_mul, hω1_norm, one_mul, norm_sub_rev, ← dist_eq_norm]
  have hW : CompassConstructible S W :=
    CompassConstructible.circle_circle hA₁ hA₁ hB₁ hB₁ hA₁ hB₁ hAB₁ hAB₁ hAB₁ hWA₁ hWB₁
  have hW_not1 : ¬ OnLine A₁ B₁ W := by
    rw [onLine_iff_im_eq_zero hAB₁]
    have : (W - A₁) * starRingEnd ℂ (B₁ - A₁) =
        ω * ((Complex.normSq (B₁ - A₁) : ℝ) : ℂ) := by
      simp only [W, add_sub_cancel_left, mul_assoc, Complex.mul_conj]
    rw [this]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
    rw [zero_add]
    have hns : 0 < Complex.normSq (B₁ - A₁) :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr hAB₁.symm)
    have him : 0 < ω.im := by simp only [ω]; positivity
    exact ne_of_gt (mul_pos him hns)
  -- Pick `O = W` if `¬ OnLine A₂ B₂ W`, otherwise `O = W + (B₁ - A₁)`.
  have hO_ex : ∃ O : ℂ, CompassConstructible S O ∧ ¬ OnLine A₁ B₁ O ∧ ¬ OnLine A₂ B₂ O := by
    by_cases hW2 : OnLine A₂ B₂ W
    · let W' : ℂ := W + (B₁ - A₁)
      have hW'W : dist W' W = dist A₁ B₁ := by
        simp only [W', dist_eq_norm, add_sub_cancel_left, norm_sub_rev]
      have hW'B₁ : dist W' B₁ = dist A₁ W := by
        have : W' - B₁ = W - A₁ := by simp only [W']; ring
        rw [dist_eq_norm, this, norm_sub_rev, ← dist_eq_norm]
      have hAW : A₁ ≠ W := fun h => hW_not1 ⟨0, by simp [h]⟩
      have hWB₁_ne : W ≠ B₁ := fun h => hW_not1 ⟨1, by simp [h]⟩
      have hW' : CompassConstructible S W' :=
        CompassConstructible.circle_circle hW hA₁ hB₁ hB₁ hA₁ hW hWB₁_ne hAB₁ hAW hW'W hW'B₁
      refine ⟨W', hW', ?_, ?_⟩
      · intro h
        rw [onLine_iff_im_eq_zero hAB₁] at h
        have hsame : (W' - A₁) * starRingEnd ℂ (B₁ - A₁) =
            (W - A₁) * starRingEnd ℂ (B₁ - A₁) + ((Complex.normSq (B₁ - A₁) : ℝ) : ℂ) := by
          simp only [W']
          calc (W + (B₁ - A₁) - A₁) * starRingEnd ℂ (B₁ - A₁)
              = (W - A₁) * starRingEnd ℂ (B₁ - A₁) + (B₁ - A₁) * starRingEnd ℂ (B₁ - A₁) := by ring
            _ = (W - A₁) * starRingEnd ℂ (B₁ - A₁) + ((Complex.normSq (B₁ - A₁) : ℝ) : ℂ) := by
              rw [Complex.mul_conj]
        rw [hsame, Complex.add_im, Complex.ofReal_im, add_zero] at h
        exact hW_not1 ((onLine_iff_im_eq_zero hAB₁).mpr h)
      · intro h
        rw [onLine_iff_im_eq_zero hAB₂] at h
        rw [onLine_iff_im_eq_zero hAB₂] at hW2
        have hdiff : (W' - A₂) * starRingEnd ℂ (B₂ - A₂) =
            (W - A₂) * starRingEnd ℂ (B₂ - A₂) + (B₁ - A₁) * starRingEnd ℂ (B₂ - A₂) := by
          simp only [W']; ring
        rw [hdiff, Complex.add_im, hW2, zero_add] at h
        exact hNotPar h
    · exact ⟨W, hW, hW_not1, hW2⟩
  rcases hO_ex with ⟨O, hO, hO1, hO2⟩
  have hOA₁ : O ≠ A₁ := fun h => hO1 ⟨0, by simp [h]⟩
  have hzO : z ≠ O := fun h => hO1 (h ▸ hOn₁)
  let O₁ : ℂ := reflect A₁ B₁ O
  let O₂ : ℂ := reflect A₂ B₂ O
  have hO₁ : CompassConstructible S O₁ := compass_reflect hA₁ hB₁ hO hAB₁
  have hO₂ : CompassConstructible S O₂ := compass_reflect hA₂ hB₂ hO hAB₂
  have hOO₁ : O ≠ O₁ := fun h => hO1 ((reflect_eq_self_iff hAB₁).mp h.symm)
  have hOO₂ : O ≠ O₂ := fun h => hO2 ((reflect_eq_self_iff hAB₂).mp h.symm)
  let K₁ : ℂ := circleInv O A₁ O₁
  let K₂ : ℂ := circleInv O A₁ O₂
  have hK₁ : CompassConstructible S K₁ := compass_inv hO hA₁ hO₁ hOA₁ hOO₁
  have hK₂ : CompassConstructible S K₂ := compass_inv hO hA₁ hO₂ hOA₁ hOO₂
  have hK₁O : K₁ ≠ O := by
    intro h
    have h0 : ((dist A₁ O ^ 2 / dist O₁ O ^ 2 : ℝ) : ℂ) * (O₁ - O) = 0 := by
      calc ((dist A₁ O ^ 2 / dist O₁ O ^ 2 : ℝ) : ℂ) * (O₁ - O) = K₁ - O := by
            simp only [K₁, circleInv]; ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have h2 : dist A₁ O ^ 2 / dist O₁ O ^ 2 = 0 := Complex.ofReal_eq_zero.mp h1
      have hpos : 0 < dist A₁ O ^ 2 / dist O₁ O ^ 2 := by
        have := dist_pos.mpr hOA₁.symm
        have := dist_pos.mpr hOO₁.symm
        positivity
      linarith
    · exact hOO₁ (sub_eq_zero.mp h1).symm
  have hK₂O : K₂ ≠ O := by
    intro h
    have h0 : ((dist A₁ O ^ 2 / dist O₂ O ^ 2 : ℝ) : ℂ) * (O₂ - O) = 0 := by
      calc ((dist A₁ O ^ 2 / dist O₂ O ^ 2 : ℝ) : ℂ) * (O₂ - O) = K₂ - O := by
            simp only [K₂, circleInv]; ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have h2 : dist A₁ O ^ 2 / dist O₂ O ^ 2 = 0 := Complex.ofReal_eq_zero.mp h1
      have hpos : 0 < dist A₁ O ^ 2 / dist O₂ O ^ 2 := by
        have := dist_pos.mpr hOA₁.symm
        have := dist_pos.mpr hOO₂.symm
        positivity
      linarith
    · exact hOO₂ (sub_eq_zero.mp h1).symm
  have hK₁K₂ : K₁ ≠ K₂ := by
    intro h
    -- If `K₁ = K₂`, then `O₁ - O` and `O₂ - O` are positive real multiples of each other,
    -- which forces `B₁ - A₁` and `B₂ - A₂` (perpendicular to `O₁ - O` and `O₂ - O`) to be parallel.
    have hcol : ((O₁ - O) * starRingEnd ℂ (O₂ - O)).im = 0 := by
      set c₁ : ℝ := dist A₁ O ^ 2 / dist O₁ O ^ 2
      set c₂ : ℝ := dist A₁ O ^ 2 / dist O₂ O ^ 2
      have hc₁ : 0 < c₁ := by
        have := dist_pos.mpr hOA₁.symm; have := dist_pos.mpr hOO₁.symm; positivity
      have hc₂ : 0 < c₂ := by
        have := dist_pos.mpr hOA₁.symm; have := dist_pos.mpr hOO₂.symm; positivity
      have hrel : (c₁ : ℂ) * (O₁ - O) = (c₂ : ℂ) * (O₂ - O) := by
        have := congrArg (· - O) h
        simpa [K₁, K₂, circleInv, c₁, c₂] using this
      have h1 : (c₁ : ℂ) * ((O₁ - O) * starRingEnd ℂ (O₂ - O)) =
          (c₂ : ℂ) * ((Complex.normSq (O₂ - O) : ℝ) : ℂ) := by
        calc (c₁ : ℂ) * ((O₁ - O) * starRingEnd ℂ (O₂ - O))
            = ((c₁ : ℂ) * (O₁ - O)) * starRingEnd ℂ (O₂ - O) := by ring
          _ = (c₂ : ℂ) * ((O₂ - O) * starRingEnd ℂ (O₂ - O)) := by rw [hrel]; ring
          _ = (c₂ : ℂ) * ((Complex.normSq (O₂ - O) : ℝ) : ℂ) := by rw [Complex.mul_conj]
      have him := congrArg Complex.im h1
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        mul_zero] at him
      have him3 := (mul_eq_zero.mp him).resolve_left hc₁.ne'
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      exact him3
    -- `O₁ - O` is orthogonal to `B₁ - A₁` and `O₂ - O` is orthogonal to `B₂ - A₂`.
    have horth₁ : ((O₁ - O) * starRingEnd ℂ (B₁ - A₁)).re = 0 := by
      have hns : Complex.normSq (A₁ - O₁) = Complex.normSq (A₁ - O) := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm,
          dist_comm A₁ O₁, dist_comm A₁ O, dist_reflect_left hAB₁]
      have hnsB : Complex.normSq (B₁ - O₁) = Complex.normSq (B₁ - O) := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm,
          dist_comm B₁ O₁, dist_comm B₁ O, dist_reflect_right hAB₁]
      have hA : Complex.normSq ((A₁ - O) - (O₁ - O)) =
          Complex.normSq (A₁ - O) - 2 * ((A₁ - O) * starRingEnd ℂ (O₁ - O)).re +
            Complex.normSq (O₁ - O) := by
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hB : Complex.normSq ((B₁ - O) - (O₁ - O)) =
          Complex.normSq (B₁ - O) - 2 * ((B₁ - O) * starRingEnd ℂ (O₁ - O)).re +
            Complex.normSq (O₁ - O) := by
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [show (A₁ - O) - (O₁ - O) = A₁ - O₁ by ring, hns] at hA
      rw [show (B₁ - O) - (O₁ - O) = B₁ - O₁ by ring, hnsB] at hB
      have h1 : ((B₁ - A₁) * starRingEnd ℂ (O₁ - O)).re = 0 := by
        have : (B₁ - A₁) * starRingEnd ℂ (O₁ - O) =
            (B₁ - O) * starRingEnd ℂ (O₁ - O) - (A₁ - O) * starRingEnd ℂ (O₁ - O) := by ring
        rw [this, Complex.sub_re]
        linarith
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1 ⊢
      linarith [h1]
    have horth₂ : ((O₂ - O) * starRingEnd ℂ (B₂ - A₂)).re = 0 := by
      have hns : Complex.normSq (A₂ - O₂) = Complex.normSq (A₂ - O) := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm,
          dist_comm A₂ O₂, dist_comm A₂ O, dist_reflect_left hAB₂]
      have hnsB : Complex.normSq (B₂ - O₂) = Complex.normSq (B₂ - O) := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm,
          dist_comm B₂ O₂, dist_comm B₂ O, dist_reflect_right hAB₂]
      have hA : Complex.normSq ((A₂ - O) - (O₂ - O)) =
          Complex.normSq (A₂ - O) - 2 * ((A₂ - O) * starRingEnd ℂ (O₂ - O)).re +
            Complex.normSq (O₂ - O) := by
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hB : Complex.normSq ((B₂ - O) - (O₂ - O)) =
          Complex.normSq (B₂ - O) - 2 * ((B₂ - O) * starRingEnd ℂ (O₂ - O)).re +
            Complex.normSq (O₂ - O) := by
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [show (A₂ - O) - (O₂ - O) = A₂ - O₂ by ring, hns] at hA
      rw [show (B₂ - O) - (O₂ - O) = B₂ - O₂ by ring, hnsB] at hB
      have h1 : ((B₂ - A₂) * starRingEnd ℂ (O₂ - O)).re = 0 := by
        have : (B₂ - A₂) * starRingEnd ℂ (O₂ - O) =
            (B₂ - O) * starRingEnd ℂ (O₂ - O) - (A₂ - O) * starRingEnd ℂ (O₂ - O) := by ring
        rw [this, Complex.sub_re]
        linarith
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1 ⊢
      linarith [h1]
    apply hNotPar
    simp only [Parallel, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hcol horth₁ horth₂ ⊢
    have hO₁_ne : (O₁.re - O.re) ^ 2 + (O₁.im - O.im) ^ 2 ≠ 0 := by
      have : Complex.normSq (O₁ - O) ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hOO₁.symm)).ne'
      simpa [Complex.normSq_apply, sq] using this
    have hO₂_ne : (O₂.re - O.re) ^ 2 + (O₂.im - O.im) ^ 2 ≠ 0 := by
      have : Complex.normSq (O₂ - O) ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hOO₂.symm)).ne'
      simpa [Complex.normSq_apply, sq] using this
    simp only [Complex.sub_re, Complex.sub_im] at hcol horth₁ horth₂ ⊢
    set a₁ := O₁.re - O.re
    set b₁ := O₁.im - O.im
    set a₂ := O₂.re - O.re
    set b₂ := O₂.im - O.im
    set x₁ := B₁.re - A₁.re
    set y₁ := B₁.im - A₁.im
    set x₂ := B₂.re - A₂.re
    set y₂ := B₂.im - A₂.im
    have h11 : a₁ * a₂ * (x₁ * -y₂ + y₁ * x₂) = 0 := by
      have hx₁ : a₁ * x₁ = -b₁ * y₁ := by linarith
      have hx₂ : a₂ * x₂ = -b₂ * y₂ := by linarith
      have hcol' : a₁ * b₂ = b₁ * a₂ := by linarith
      calc a₁ * a₂ * (x₁ * -y₂ + y₁ * x₂)
          = -(a₁ * x₁) * (a₂ * y₂) + (a₁ * y₁) * (a₂ * x₂) := by ring
        _ = -(-b₁ * y₁) * (a₂ * y₂) + (a₁ * y₁) * (-b₂ * y₂) := by rw [hx₁, hx₂]
        _ = -(a₁ * b₂ - b₁ * a₂) * y₁ * y₂ := by ring
        _ = 0 := by rw [sub_eq_zero.mpr hcol']; ring
    have h12 : a₁ * b₂ * (x₁ * -y₂ + y₁ * x₂) = 0 := by
      have hx₁ : a₁ * x₁ = -b₁ * y₁ := by linarith
      have hy₂ : b₂ * y₂ = -a₂ * x₂ := by linarith
      have hcol' : a₁ * b₂ = b₁ * a₂ := by linarith
      calc a₁ * b₂ * (x₁ * -y₂ + y₁ * x₂)
          = -(a₁ * x₁) * (b₂ * y₂) + (a₁ * b₂) * y₁ * x₂ := by ring
        _ = -(-b₁ * y₁) * (-a₂ * x₂) + (b₁ * a₂) * y₁ * x₂ := by rw [hx₁, hy₂, hcol']
        _ = 0 := by ring
    have h21 : b₁ * a₂ * (x₁ * -y₂ + y₁ * x₂) = 0 := by
      have hy₁ : b₁ * y₁ = -a₁ * x₁ := by linarith
      have hx₂ : a₂ * x₂ = -b₂ * y₂ := by linarith
      have hcol' : b₁ * a₂ = a₁ * b₂ := by linarith
      calc b₁ * a₂ * (x₁ * -y₂ + y₁ * x₂)
          = -(b₁ * a₂) * x₁ * y₂ + (b₁ * y₁) * (a₂ * x₂) := by ring
        _ = -(a₁ * b₂) * x₁ * y₂ + (-a₁ * x₁) * (-b₂ * y₂) := by rw [hy₁, hx₂, hcol']
        _ = 0 := by ring
    have h22 : b₁ * b₂ * (x₁ * -y₂ + y₁ * x₂) = 0 := by
      have hy₁ : b₁ * y₁ = -a₁ * x₁ := by linarith
      have hy₂ : b₂ * y₂ = -a₂ * x₂ := by linarith
      have hcol' : a₁ * b₂ = b₁ * a₂ := by linarith
      calc b₁ * b₂ * (x₁ * -y₂ + y₁ * x₂)
          = -(b₁ * x₁) * (b₂ * y₂) + (b₁ * y₁) * (b₂ * x₂) := by ring
        _ = -(b₁ * x₁) * (-a₂ * x₂) + (-a₁ * x₁) * (b₂ * x₂) := by rw [hy₁, hy₂]
        _ = (b₁ * a₂ - a₁ * b₂) * x₁ * x₂ := by ring
        _ = 0 := by rw [← hcol', sub_self]; ring
    have hprod : (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) * (x₁ * -y₂ + y₁ * x₂) = 0 := by
      calc (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) * (x₁ * -y₂ + y₁ * x₂)
          = (a₁ * a₂) * (a₁ * a₂ * (x₁ * -y₂ + y₁ * x₂)) +
            (a₁ * b₂) * (a₁ * b₂ * (x₁ * -y₂ + y₁ * x₂)) +
            (b₁ * a₂) * (b₁ * a₂ * (x₁ * -y₂ + y₁ * x₂)) +
            (b₁ * b₂) * (b₁ * b₂ * (x₁ * -y₂ + y₁ * x₂)) := by ring
        _ = 0 := by rw [h11, h12, h21, h22]; ring
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hO₁_ne hO₂_ne)
  let z' : ℂ := circleInv O A₁ z
  have hz'K₁ : dist z' K₁ = dist K₁ O :=
    dist_circleInv_reflect_eq hOA₁ hAB₁ hO1 hOn₁ hzO
  have hz'K₂ : dist z' K₂ = dist K₂ O :=
    dist_circleInv_reflect_eq hOA₁ hAB₂ hO2 hOn₂ hzO
  have hz'_c : CompassConstructible S z' :=
    CompassConstructible.circle_circle hK₁ hK₁ hO hK₂ hK₂ hO hK₁K₂ hK₁O hK₂O hz'K₁ hz'K₂
  have hOz' : O ≠ z' := by
    intro h
    have h0 : ((dist A₁ O ^ 2 / dist z O ^ 2 : ℝ) : ℂ) * (z - O) = 0 := by
      calc ((dist A₁ O ^ 2 / dist z O ^ 2 : ℝ) : ℂ) * (z - O) = z' - O := by
            simp only [z', circleInv]; ring
        _ = 0 := sub_eq_zero.mpr h.symm
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have h2 : dist A₁ O ^ 2 / dist z O ^ 2 = 0 := Complex.ofReal_eq_zero.mp h1
      have hpos : 0 < dist A₁ O ^ 2 / dist z O ^ 2 := by
        have := dist_pos.mpr hOA₁.symm; have := dist_pos.mpr hzO; positivity
      linarith
    · exact hzO (sub_eq_zero.mp h1)
  have hinv_inv : circleInv O A₁ z' = z := by
    have hdist_z' : dist z' O = dist A₁ O ^ 2 / dist z O := by
      dsimp [z', circleInv]
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      have hz0 : dist z O ≠ 0 := (dist_pos.mpr hzO).ne'
      field_simp [hz0]
    dsimp [circleInv]
    rw [hdist_z']
    dsimp [z', circleInv]
    have hA0 : dist A₁ O ≠ 0 := (dist_pos.mpr hOA₁.symm).ne'
    have hz0 : dist z O ≠ 0 := (dist_pos.mpr hzO).ne'
    push_cast
    field_simp [hA0, hz0]
    ring
  rw [← hinv_inv]
  exact compass_inv hO hA₁ hz'_c hOA₁ hOz'

/-- **Mohr-Mascheroni Theorem**: every point in `ℂ` constructible by straightedge and compass
from `S` is constructible by compass alone from `S`. -/
public theorem mohr_mascheroni {S : Set ℂ} {z : ℂ} :
    Constructible S z ↔ CompassConstructible S z := by
  constructor
  · intro hz
    induction hz with
    | base h => exact CompassConstructible.base h
    | line_line _ _ _ _ hAB₁ hAB₂ hNotPar hOn₁ hOn₂ ihA₁ ihB₁ ihA₂ ihB₂ =>
      exact constructible_line_line ihA₁ ihB₁ ihA₂ ihB₂ hAB₁ hAB₂ hNotPar hOn₁ hOn₂
    | line_circle _ _ _ _ _ hAB hCD hOn hdist ihA ihB ihO ihC ihD =>
      exact constructible_line_circle ihA ihB ihO ihC ihD hAB hCD hOn hdist
    | circle_circle _ _ _ _ _ _ hO hB₁ hB₂ hd₁ hd₂ ihO₁ ihB₁ ihC₁ ihO₂ ihB₂ ihC₂ =>
      exact CompassConstructible.circle_circle ihO₁ ihB₁ ihC₁ ihO₂ ihB₂ ihC₂ hO hB₁ hB₂ hd₁ hd₂
  · intro hz
    induction hz with
    | base h => exact Constructible.base h
    | circle_circle _ _ _ _ _ _ hO hB₁ hB₂ hd₁ hd₂ ihO₁ ihB₁ ihC₁ ihO₂ ihB₂ ihC₂ =>
      exact Constructible.circle_circle ihO₁ ihB₁ ihC₁ ihO₂ ihB₂ ihC₂ hO hB₁ hB₂ hd₁ hd₂

end

end MohrMascheroni
