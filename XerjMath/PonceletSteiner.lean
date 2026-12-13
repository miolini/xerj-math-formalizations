/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Poncelet-Steiner Theorem

This file formalizes the **Poncelet-Steiner theorem**: given a single fixed circle `C₀` of
radius `R₀ > 0` centered at `O : ℂ` (with `O ∈ S`), every point in `ℂ` constructible from `S`
by straightedge and compass (`Constructible S`) is constructible by straightedge alone using
the fixed circle `C₀` (`StraightedgeConstructible S O R₀`).

The proof proceeds via:
1. Parallel to a bisected segment (`straightedge_parallel_of_midpoint`).
2. Constructing an inscribed rectangle `X₁ Z X₂ Z₂` in `C₀` centered at `O`, giving parallels
   in two perpendicular directions, midpoints of arbitrary segments (`straightedge_midpoint`),
   parallels to arbitrary lines (`straightedge_parallel`), and perpendiculars (`straightedge_perp`).
3. Vector addition/parallelogram completion (`straightedge_vadd`) and length transfer
   (`straightedge_transfer_length`).
4. Arbitrary line-circle intersections via homothety onto `C₀` (`straightedge_line_circle`).
5. Arbitrary circle-circle intersections via the radical axis and `straightedge_line_circle`
   (`straightedge_circle_circle`), yielding `poncelet_steiner`.
-/

namespace PonceletSteiner

public section

/-- `OnLine A B z` holds when `z` lies on the affine line through `A` and `B`. -/
@[expose] public def OnLine (A B z : ℂ) : Prop :=
  ∃ t : ℝ, z = A + (t : ℂ) * (B - A)

/-- `Parallel A₁ B₁ A₂ B₂` holds when `B₁ - A₁` and `B₂ - A₂` are real-linearly dependent. -/
@[expose] public def Parallel (A₁ B₁ A₂ B₂ : ℂ) : Prop :=
  ((B₁ - A₁) * starRingEnd ℂ (B₂ - A₂)).im = 0

/-- Points constructible from `S` by straightedge alone together with a single fixed circle of
center `O` and radius `R₀` (line-line intersections and line-`C₀` intersections). -/
public inductive StraightedgeConstructible (S : Set ℂ) (O : ℂ) (R₀ : ℝ) : ℂ → Prop
  | base {z : ℂ} : z ∈ S → StraightedgeConstructible S O R₀ z
  | center : StraightedgeConstructible S O R₀ O
  | line_line {A₁ B₁ A₂ B₂ z : ℂ} :
      StraightedgeConstructible S O R₀ A₁ → StraightedgeConstructible S O R₀ B₁ →
      StraightedgeConstructible S O R₀ A₂ → StraightedgeConstructible S O R₀ B₂ →
      A₁ ≠ B₁ → A₂ ≠ B₂ → ¬ Parallel A₁ B₁ A₂ B₂ →
      OnLine A₁ B₁ z → OnLine A₂ B₂ z →
      StraightedgeConstructible S O R₀ z
  | line_fixed_circle {A B z : ℂ} :
      StraightedgeConstructible S O R₀ A → StraightedgeConstructible S O R₀ B →
      A ≠ B → OnLine A B z → dist z O = R₀ →
      StraightedgeConstructible S O R₀ z

/-- Points constructible from `S` by full straightedge and compass. -/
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

private lemma parallel_comm {A₁ B₁ A₂ B₂ : ℂ} :
    Parallel A₁ B₁ A₂ B₂ ↔ Parallel A₂ B₂ A₁ B₁ := by
  simp only [Parallel, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  constructor <;> intro h <;> linarith

private lemma parallel_symm_left {A B C D : ℂ} :
    Parallel A B C D ↔ Parallel B A C D := by
  simp only [Parallel, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]
  constructor <;> intro h <;> linarith

private lemma parallel_iff_exists_smul {A₁ B₁ A₂ B₂ : ℂ} (h₂ : A₂ ≠ B₂) :
    Parallel A₁ B₁ A₂ B₂ ↔ ∃ t : ℝ, B₁ - A₁ = (t : ℂ) * (B₂ - A₂) := by
  constructor
  · intro him
    have hd : B₂ - A₂ ≠ 0 := sub_ne_zero.mpr h₂.symm
    have hns : Complex.normSq (B₂ - A₂) ≠ 0 := (Complex.normSq_pos.mpr hd).ne'
    refine ⟨((B₁ - A₁) * starRingEnd ℂ (B₂ - A₂)).re / Complex.normSq (B₂ - A₂), ?_⟩
    simp only [Parallel, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im] at him
    have h1 : Complex.normSq (B₂ - A₂) = (B₂.re - A₂.re) ^ 2 + (B₂.im - A₂.im) ^ 2 := by
      simp [Complex.normSq_apply]; ring
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re, Complex.conj_re, Complex.conj_im, Complex.sub_im]
      field_simp [hns]
      rw [h1]
      have hmul := congrArg (· * (B₂.im - A₂.im)) him
      linarith
    · simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.sub_re]
      field_simp [hns]
      rw [h1]
      have hmul := congrArg (· * (B₂.re - A₂.re)) him
      linarith
  · rintro ⟨t, ht⟩
    simp only [Parallel, ht, mul_assoc, Complex.mul_conj]
    simp

private lemma onLine_iff_parallel {A B z : ℂ} (hAB : A ≠ B) :
    OnLine A B z ↔ Parallel A z A B := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [Parallel, add_sub_cancel_left]
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · intro h
    exact ((parallel_iff_exists_smul hAB).mp h).imp fun t ht => by
      calc z = A + (z - A) := by ring
        _ = A + (t : ℂ) * (B - A) := by rw [ht]

private lemma exists_line_inter {A₁ B₁ A₂ B₂ : ℂ}
    (_h1 : A₁ ≠ B₁) (_h2 : A₂ ≠ B₂) (hnp : ¬ Parallel A₁ B₁ A₂ B₂) :
    ∃ z : ℂ, OnLine A₁ B₁ z ∧ OnLine A₂ B₂ z := by
  set x₁ := B₁.re - A₁.re
  set y₁ := B₁.im - A₁.im
  set x₂ := B₂.re - A₂.re
  set y₂ := B₂.im - A₂.im
  have hdet : x₁ * y₂ - y₁ * x₂ ≠ 0 := by
    intro h0
    apply hnp
    simp only [Parallel, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im]
    change x₁ * -y₂ + y₁ * x₂ = 0
    linarith
  have hdet' : y₂ * x₁ - x₂ * y₁ ≠ 0 := fun h0 => by
    rw [mul_comm y₂ x₁, mul_comm x₂ y₁] at h0
    exact hdet h0
  let t : ℝ := ((A₂.re - A₁.re) * y₂ - (A₂.im - A₁.im) * x₂) / (x₁ * y₂ - y₁ * x₂)
  let s : ℝ := ((A₂.re - A₁.re) * y₁ - (A₂.im - A₁.im) * x₁) / (x₁ * y₂ - y₁ * x₂)
  refine ⟨A₁ + (t : ℂ) * (B₁ - A₁), ⟨t, rfl⟩, ⟨s, ?_⟩⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.sub_im]
    change A₁.re + t * x₁ = A₂.re + s * x₂
    dsimp [t, s]
    field_simp [hdet, hdet']
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.sub_re, Complex.sub_im]
    change A₁.im + t * y₁ = A₂.im + s * y₂
    dsimp [t, s]
    field_simp [hdet, hdet']
    ring

private lemma straightedge_line_inter {S : Set ℂ} {O : ℂ} {R₀ : ℝ} {A₁ B₁ A₂ B₂ : ℂ}
    (hA₁ : StraightedgeConstructible S O R₀ A₁) (hB₁ : StraightedgeConstructible S O R₀ B₁)
    (hA₂ : StraightedgeConstructible S O R₀ A₂) (hB₂ : StraightedgeConstructible S O R₀ B₂)
    (h1 : A₁ ≠ B₁) (h2 : A₂ ≠ B₂) (hnp : ¬ Parallel A₁ B₁ A₂ B₂) :
    ∃ z : ℂ, StraightedgeConstructible S O R₀ z ∧ OnLine A₁ B₁ z ∧ OnLine A₂ B₂ z := by
  obtain ⟨z, hz1, hz2⟩ := exists_line_inter h1 h2 hnp
  exact ⟨z, StraightedgeConstructible.line_line hA₁ hB₁ hA₂ hB₂ h1 h2 hnp hz1 hz2, hz1, hz2⟩

private lemma exists_diameter_inter {O A : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀) (hOA : O ≠ A) :
    ∃ X₁ X₂ : ℂ, X₁ ≠ X₂ ∧ (X₁ + X₂) / 2 = O ∧ dist X₁ O = R₀ ∧ dist X₂ O = R₀ ∧
      OnLine O A X₁ ∧ OnLine O A X₂ := by
  let d := dist A O
  have hd : 0 < d := dist_pos.mpr hOA.symm
  let u : ℂ := ((R₀ / d : ℝ) : ℂ) * (A - O)
  refine ⟨O + u, O - u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hu : u = 0 := by
      have h2 : (2 : ℂ) * u = 0 := by
        calc (2 : ℂ) * u = (O + u) - (O - u) := by ring
          _ = 0 := sub_eq_zero.mpr h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have : ‖u‖ = R₀ := by
      simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hR₀ hd).le,
        ← dist_eq_norm, d]
      exact div_mul_cancel₀ R₀ hd.ne'
    rw [hu, norm_zero] at this
    linarith
  · ring
  · rw [dist_eq_norm, add_sub_cancel_left]
    simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hR₀ hd).le,
      ← dist_eq_norm, d]
    exact div_mul_cancel₀ R₀ hd.ne'
  · rw [dist_eq_norm, show O - u - O = -u by ring, norm_neg]
    simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hR₀ hd).le,
      ← dist_eq_norm, d]
    exact div_mul_cancel₀ R₀ hd.ne'
  · exact ⟨R₀ / d, by simp [u]⟩
  · exact ⟨-(R₀ / d), by simp only [u]; push_cast; ring⟩

/-- Given `A, M, B` with `M = (A + B) / 2`, `A ≠ B`, `P ∉ AB`, and an auxiliary point `D` on
`line P M` with `D ≠ P`, `D ≠ M`, `D ≠ 2 * M - P`, we can construct `R ≠ P` with
`Parallel P R A B`. -/
private lemma straightedge_parallel_of_midpoint_aux {S : Set ℂ} {O : ℂ} {R₀ : ℝ}
    {A M B P D : ℂ}
    (hA : StraightedgeConstructible S O R₀ A) (hM : StraightedgeConstructible S O R₀ M)
    (hB : StraightedgeConstructible S O R₀ B) (hP : StraightedgeConstructible S O R₀ P)
    (hD : StraightedgeConstructible S O R₀ D)
    (hAB : A ≠ B) (hmid : M = (A + B) / 2) (hnot : ¬ OnLine A B P)
    (hDP : D ≠ P) (hDM : D ≠ M) (hD_refl : D ≠ 2 * M - P)
    (hD_on : OnLine P M D) :
    ∃ R : ℂ, StraightedgeConstructible S O R₀ R ∧ R ≠ P ∧ Parallel P R A B := by
  -- Express `A = M - u`, `B = M + u`, `P = M + v`, `D = M + t * v` with `t ≠ 0, 1, -1`.
  let u : ℂ := B - M
  let v : ℂ := P - M
  have hu_eq_A : A = M - u := by
    calc A = 2 * ((A + B) / 2) - B := by ring
      _ = 2 * M - B := by rw [hmid]
      _ = M - u := by simp only [u]; ring
  have hu_eq_B : B = M + u := by simp only [u]; ring
  have hv_eq_P : P = M + v := by simp only [v]; ring
  have hu_ne : u ≠ 0 := by
    intro h
    apply hAB
    rw [hu_eq_A, hu_eq_B, h, sub_zero, add_zero]
  have h_indep : ∀ α β : ℝ, (α : ℂ) * u + (β : ℂ) * v = 0 → α = 0 ∧ β = 0 := by
    intro α β hlin
    by_cases hβ : β = 0
    · rw [hβ, Complex.ofReal_zero, zero_mul, add_zero] at hlin
      have hα : α = 0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right hu_ne)
      exact ⟨hα, hβ⟩
    · exfalso
      apply hnot
      refine ⟨(1 - α / β) / 2, ?_⟩
      have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
      have hv_expr : v = ((-α / β : ℝ) : ℂ) * u := by
        push_cast
        field_simp [hβc]
        linear_combination hlin
      rw [hu_eq_A, hu_eq_B, hv_eq_P, hv_expr]
      push_cast
      field_simp [hβc]
      ring
  obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, D = M + (t : ℂ) * v := by
    rcases hD_on with ⟨s, hs⟩
    refine ⟨1 - s, ?_⟩
    rw [hs, hv_eq_P]
    push_cast
    ring
  have ht0 : t ≠ 0 := by
    intro h; apply hDM; rw [ht_eq, h]; simp
  have ht1 : t ≠ 1 := by
    intro h; apply hDP; rw [ht_eq, h, hv_eq_P]; simp
  have ht_neg1 : t ≠ -1 := by
    intro h; apply hD_refl; rw [ht_eq, h, hv_eq_P]; push_cast; ring
  have h1t : 1 + t ≠ 0 := by
    intro h; apply ht_neg1; linarith
  -- Construct `E = line A D ∩ line P B` and `F = line B D ∩ line P A`.
  have hAD_ne : A ≠ D := by
    intro h
    have : (-1 : ℝ) • u + (-t : ℝ) • v = 0 := by
      have : (A - D : ℂ) = 0 := sub_eq_zero.mpr h
      rw [hu_eq_A, ht_eq] at this
      simpa using by linear_combination this
    have := (h_indep (-1) (-t) (by simpa using this)).1
    norm_num at this
  have hPB_ne : P ≠ B := by
    intro h; apply hnot; exact ⟨1, by rw [h]; simp⟩
  have hBD_ne : B ≠ D := by
    intro h
    have : (1 : ℝ) • u + (-t : ℝ) • v = 0 := by
      have : (B - D : ℂ) = 0 := sub_eq_zero.mpr h
      rw [hu_eq_B, ht_eq] at this
      simpa using by linear_combination this
    have := (h_indep 1 (-t) (by simpa using this)).1
    norm_num at this
  have hPA_ne : P ≠ A := by
    intro h; apply hnot; exact ⟨0, by rw [h]; simp⟩
  have hnp_AD_PB : ¬ Parallel A D P B := by
    intro h
    obtain ⟨k, hk⟩ := (parallel_iff_exists_smul hPB_ne).mp h
    have hlin : ((1 - k : ℝ) : ℂ) * u + ((t + k : ℝ) : ℂ) * v = 0 := by
      have h0 : (D - A) - (k : ℂ) * (B - P) = 0 := sub_eq_zero.mpr hk
      rw [hu_eq_A, hu_eq_B, hv_eq_P, ht_eq] at h0
      calc ((1 - k : ℝ) : ℂ) * u + ((t + k : ℝ) : ℂ) * v
          = (M + (t : ℂ) * v - (M - u)) - (k : ℂ) * (M + u - (M + v)) := by push_cast; ring
        _ = 0 := h0
    obtain ⟨h1k, htk⟩ := h_indep (1 - k) (t + k) hlin
    apply ht_neg1
    linarith
  have hnp_BD_PA : ¬ Parallel B D P A := by
    intro h
    obtain ⟨k, hk⟩ := (parallel_iff_exists_smul hPA_ne).mp h
    have hlin : (((-1 + k) : ℝ) : ℂ) * u + ((t + k : ℝ) : ℂ) * v = 0 := by
      have h0 : (D - B) - (k : ℂ) * (A - P) = 0 := sub_eq_zero.mpr hk
      rw [hu_eq_A, hu_eq_B, hv_eq_P, ht_eq] at h0
      calc (((-1 + k) : ℝ) : ℂ) * u + ((t + k : ℝ) : ℂ) * v
          = (M + (t : ℂ) * v - (M + u)) - (k : ℂ) * (M - u - (M + v)) := by push_cast; ring
        _ = 0 := h0
    obtain ⟨h1k, htk⟩ := h_indep (-1 + k) (t + k) hlin
    apply ht_neg1
    linarith
  let c : ℝ := (2 * t) / (1 + t)
  have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero ht0) h1t
  have hc1 : c ≠ 1 := by
    intro h
    apply ht1
    have h1 : 2 * t = 1 + t := (div_eq_one_iff_eq h1t).mp h
    linarith
  let E : ℂ := M + ((1 - c : ℝ) : ℂ) * u + (c : ℂ) * v
  let F : ℂ := M + ((c - 1 : ℝ) : ℂ) * u + (c : ℂ) * v
  have h1tc : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast h1t
  have hE_AD : OnLine A D E := by
    refine ⟨2 / (1 + t), ?_⟩
    rw [hu_eq_A, ht_eq]
    simp only [E, c]
    push_cast
    field_simp [h1tc]
    ring
  have hE_PB : OnLine P B E := by
    refine ⟨1 - c, ?_⟩
    rw [hv_eq_P, hu_eq_B]
    simp only [E]
    push_cast
    ring
  have hF_BD : OnLine B D F := by
    refine ⟨2 / (1 + t), ?_⟩
    rw [hu_eq_B, ht_eq]
    simp only [F, c]
    push_cast
    field_simp [h1tc]
    ring
  have hF_PA : OnLine P A F := by
    refine ⟨1 - c, ?_⟩
    rw [hv_eq_P, hu_eq_A]
    simp only [F]
    push_cast
    ring
  have hE : StraightedgeConstructible S O R₀ E :=
    StraightedgeConstructible.line_line hA hD hP hB hAD_ne hPB_ne hnp_AD_PB hE_AD hE_PB
  have hF : StraightedgeConstructible S O R₀ F :=
    StraightedgeConstructible.line_line hB hD hP hA hBD_ne hPA_ne hnp_BD_PA hF_BD hF_PA
  -- Construct `M₂ = line P M ∩ line E F = M + c * v`.
  let M₂ : ℂ := M + (c : ℂ) * v
  have hPM_ne : P ≠ M := fun h => hnot ⟨1 / 2, by rw [h, hmid]; push_cast; ring⟩
  have hEF_ne : E ≠ F := by
    intro h
    have : ((2 * (1 - c) : ℝ) : ℂ) * u + (0 : ℝ) * v = 0 := by
      have h0 : E - F = 0 := sub_eq_zero.mpr h
      dsimp only [E, F] at h0
      calc ((2 * (1 - c) : ℝ) : ℂ) * u + (0 : ℝ) * v
          = (M + ((1 - c : ℝ) : ℂ) * u + (c : ℂ) * v) -
              (M + ((c - 1 : ℝ) : ℂ) * u + (c : ℂ) * v) := by push_cast; ring
        _ = 0 := h0
    have h2c := (h_indep (2 * (1 - c)) 0 (by simpa using this)).1
    apply hc1
    linarith
  have hnp_PM_EF : ¬ Parallel P M E F := by
    intro h
    obtain ⟨k, hk⟩ := (parallel_iff_exists_smul hEF_ne).mp h
    have hlin : (((-(2 * (c - 1) * k) : ℝ) : ℂ) * u + (-1 : ℝ) * v) = 0 := by
      have h0 : (M - P) - (k : ℂ) * (F - E) = 0 := sub_eq_zero.mpr hk
      rw [hv_eq_P] at h0
      dsimp only [E, F] at h0
      calc ((-(2 * (c - 1) * k) : ℝ) : ℂ) * u + (-1 : ℝ) * v
          = (M - (M + v)) - (k : ℂ) * ((M + ((c - 1 : ℝ) : ℂ) * u + (c : ℂ) * v) -
              (M + ((1 - c : ℝ) : ℂ) * u + (c : ℂ) * v)) := by push_cast; ring
        _ = 0 := h0
    have := (h_indep (-(2 * (c - 1) * k)) (-1) (by simpa using hlin)).2
    norm_num at this
  have hM₂_PM : OnLine P M M₂ := by
    refine ⟨1 - c, ?_⟩
    rw [hv_eq_P]
    simp only [M₂]
    push_cast
    ring
  have hM₂_EF : OnLine E F M₂ := by
    refine ⟨1 / 2, ?_⟩
    simp only [E, F, M₂]
    push_cast
    ring
  have hM₂ : StraightedgeConstructible S O R₀ M₂ :=
    StraightedgeConstructible.line_line hP hM hE hF hPM_ne hEF_ne hnp_PM_EF hM₂_PM hM₂_EF
  -- Finally, `R = line M F ∩ line B M₂ = M + (1 - 1/c) * u + v`.
  let R : ℂ := M + ((1 - 1 / c : ℝ) : ℂ) * u + v
  have hMF_ne : M ≠ F := by
    intro h
    have : ((c - 1 : ℝ) : ℂ) * u + (c : ℂ) * v = 0 := by
      have h0 : F - M = 0 := sub_eq_zero.mpr h.symm
      dsimp only [F] at h0
      calc ((c - 1 : ℝ) : ℂ) * u + (c : ℂ) * v
          = (M + ((c - 1 : ℝ) : ℂ) * u + (c : ℂ) * v) - M := by ring
        _ = 0 := h0
    exact hc0 (h_indep (c - 1) c this).2
  have hBM₂_ne : B ≠ M₂ := by
    intro h
    have : (-1 : ℝ) * u + (c : ℂ) * v = 0 := by
      have h0 : M₂ - B = 0 := sub_eq_zero.mpr h.symm
      rw [hu_eq_B] at h0
      dsimp only [M₂] at h0
      calc (-1 : ℝ) * u + (c : ℂ) * v = (M + (c : ℂ) * v) - (M + u) := by push_cast; ring
        _ = 0 := h0
    exact hc0 (h_indep (-1) c (by simpa using this)).2
  have hnp_MF_BM₂ : ¬ Parallel M F B M₂ := by
    intro h
    obtain ⟨k, hk⟩ := (parallel_iff_exists_smul hBM₂_ne).mp h
    have hlin : (((c - 1 + k : ℝ) : ℂ) * u + ((c * (1 - k) : ℝ) : ℂ) * v) = 0 := by
      have h0 : (F - M) - (k : ℂ) * (M₂ - B) = 0 := sub_eq_zero.mpr hk
      rw [hu_eq_B] at h0
      dsimp only [F, M₂] at h0
      calc ((c - 1 + k : ℝ) : ℂ) * u + ((c * (1 - k) : ℝ) : ℂ) * v
          = (M + ((c - 1 : ℝ) : ℂ) * u + (c : ℂ) * v - M) -
              (k : ℂ) * (M + (c : ℂ) * v - (M + u)) := by push_cast; ring
        _ = 0 := h0
    obtain ⟨h1k, hck⟩ := h_indep (c - 1 + k) (c * (1 - k)) hlin
    have hk1 : k = 1 := by
      have := (mul_eq_zero.mp hck).resolve_left hc0
      linarith
    apply hc0
    linarith
  have hR_MF : OnLine M F R := by
    refine ⟨1 / c, ?_⟩
    simp only [F, R]
    push_cast
    field_simp [hc0]
    ring
  have hR_BM₂ : OnLine B M₂ R := by
    refine ⟨1 / c, ?_⟩
    rw [hu_eq_B]
    simp only [M₂, R]
    push_cast
    field_simp [hc0]
    ring
  have hR : StraightedgeConstructible S O R₀ R :=
    StraightedgeConstructible.line_line hM hF hB hM₂ hMF_ne hBM₂_ne hnp_MF_BM₂ hR_MF hR_BM₂
  have hRP : R ≠ P := by
    intro h
    have : ((1 - 1 / c : ℝ) : ℂ) * u + (0 : ℝ) * v = 0 := by
      have h0 : R - P = 0 := sub_eq_zero.mpr h
      rw [hv_eq_P] at h0
      dsimp only [R] at h0
      calc ((1 - 1 / c : ℝ) : ℂ) * u + (0 : ℝ) * v
          = (M + ((1 - 1 / c : ℝ) : ℂ) * u + v) - (M + v) := by push_cast; ring
        _ = 0 := h0
    have h1c := (h_indep (1 - 1 / c) 0 (by simpa using this)).1
    apply hc1
    have : 1 / c = 1 := by linarith
    exact (div_eq_one_iff_eq hc0).mp this |>.symm
  have hpar : Parallel P R A B := by
    rw [parallel_iff_exists_smul hAB]
    refine ⟨(1 - 1 / c) / 2, ?_⟩
    rw [hu_eq_A, hu_eq_B, hv_eq_P]
    simp only [R]
    push_cast
    ring
  exact ⟨R, hR, hRP, hpar⟩

/-- Three non-collinear diameters of the fixed circle `(O, R₀)`. -/
private structure FixedCircleBasis (S : Set ℂ) (O : ℂ) (R₀ : ℝ) where
  A₀ : ℂ
  A₀' : ℂ
  B₀ : ℂ
  B₀' : ℂ
  C₀ : ℂ
  C₀' : ℂ
  hA₀ : StraightedgeConstructible S O R₀ A₀
  hA₀' : StraightedgeConstructible S O R₀ A₀'
  hB₀ : StraightedgeConstructible S O R₀ B₀
  hB₀' : StraightedgeConstructible S O R₀ B₀'
  hC₀ : StraightedgeConstructible S O R₀ C₀
  hC₀' : StraightedgeConstructible S O R₀ C₀'
  hA_dist : dist A₀ O = R₀
  hA'_dist : dist A₀' O = R₀
  hB_dist : dist B₀ O = R₀
  hB'_dist : dist B₀' O = R₀
  hC_dist : dist C₀ O = R₀
  hC'_dist : dist C₀' O = R₀
  hA_mid : (A₀ + A₀') / 2 = O
  hB_mid : (B₀ + B₀') / 2 = O
  hC_mid : (C₀ + C₀') / 2 = O
  hA_ne : A₀ ≠ A₀'
  hB_ne : B₀ ≠ B₀'
  hC_ne : C₀ ≠ C₀'
  hAB : ¬ Parallel O A₀ O B₀
  hBC : ¬ Parallel O B₀ O C₀
  hCA : ¬ Parallel O C₀ O A₀

private lemma exists_fixedCircleBasis {S : Set ℂ} {O : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {P₁ P₂ P₃ : ℂ}
    (hP₁ : StraightedgeConstructible S O R₀ P₁) (hP₂ : StraightedgeConstructible S O R₀ P₂)
    (hP₃ : StraightedgeConstructible S O R₀ P₃)
    (hO1 : O ≠ P₁) (hO2 : O ≠ P₂) (hO3 : O ≠ P₃)
    (h12 : ¬ OnLine O P₁ P₂) (h23 : ¬ OnLine O P₂ P₃) (h31 : ¬ OnLine O P₃ P₁) :
    Nonempty (FixedCircleBasis S O R₀) := by
  obtain ⟨A₀, A₀', hAne, hAmid, hAd, hA'd, hAon, hA'on⟩ := exists_diameter_inter hR₀ hO1
  obtain ⟨B₀, B₀', hBne, hBmid, hBd, hB'd, hBon, hB'on⟩ := exists_diameter_inter hR₀ hO2
  obtain ⟨C₀, C₀', hCne, hCmid, hCd, hC'd, hCon, hC'on⟩ := exists_diameter_inter hR₀ hO3
  have hO := StraightedgeConstructible.center (S := S) (O := O) (R₀ := R₀)
  have hA₀c := StraightedgeConstructible.line_fixed_circle hO hP₁ hO1 hAon hAd
  have hA₀'c := StraightedgeConstructible.line_fixed_circle hO hP₁ hO1 hA'on hA'd
  have hB₀c := StraightedgeConstructible.line_fixed_circle hO hP₂ hO2 hBon hBd
  have hB₀'c := StraightedgeConstructible.line_fixed_circle hO hP₂ hO2 hB'on hB'd
  have hC₀c := StraightedgeConstructible.line_fixed_circle hO hP₃ hO3 hCon hCd
  have hC₀'c := StraightedgeConstructible.line_fixed_circle hO hP₃ hO3 hC'on hC'd
  have hOA₀ : O ≠ A₀ := fun h => by rw [h, dist_self] at hAd; linarith
  have hOB₀ : O ≠ B₀ := fun h => by rw [h, dist_self] at hBd; linarith
  have hOC₀ : O ≠ C₀ := fun h => by rw [h, dist_self] at hCd; linarith
  have hnp : ∀ {X Y P Q : ℂ}, O ≠ X → O ≠ Y → O ≠ P → O ≠ Q →
      OnLine O X P → OnLine O Y Q → ¬ OnLine O X Y → ¬ Parallel O P O Q := by
    intro X Y P Q hOX hOY hOP hOQ ⟨t, ht⟩ ⟨s, hs⟩ hnot hpar
    apply hnot
    obtain ⟨k, hk⟩ := (parallel_iff_exists_smul hOQ).mp hpar
    have ht0 : t ≠ 0 := by intro h; apply hOP; rw [ht, h]; simp
    have hs0 : s ≠ 0 := by intro h; apply hOQ; rw [hs, h]; simp
    have hk0 : k ≠ 0 := by
      intro h; apply hOP; rw [h, Complex.ofReal_zero, zero_mul] at hk
      exact (sub_eq_zero.mp hk).symm
    refine ⟨t / (k * s), ?_⟩
    have h1 : (t : ℂ) * (X - O) = ((k * s : ℝ) : ℂ) * (Y - O) := by
      have hP' : P - O = (t : ℂ) * (X - O) := by rw [ht]; ring
      have hQ' : Q - O = (s : ℂ) * (Y - O) := by rw [hs]; ring
      rw [← hP', hk, hQ']; push_cast; ring
    have hks : (k * s : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hk0 hs0
    have h2 : Y - O = ((t / (k * s) : ℝ) : ℂ) * (X - O) := by
      push_cast at h1 ⊢
      field_simp [hks]
      linear_combination -h1
    calc Y = O + (Y - O) := by ring
      _ = O + ((t / (k * s) : ℝ) : ℂ) * (X - O) := by rw [h2]
  exact
    ⟨{ A₀ := A₀, A₀' := A₀', B₀ := B₀, B₀' := B₀', C₀ := C₀, C₀' := C₀'
       hA₀ := hA₀c, hA₀' := hA₀'c, hB₀ := hB₀c, hB₀' := hB₀'c, hC₀ := hC₀c, hC₀' := hC₀'c
       hA_dist := hAd, hA'_dist := hA'd, hB_dist := hBd, hB'_dist := hB'd
       hC_dist := hCd, hC'_dist := hC'd, hA_mid := hAmid, hB_mid := hBmid, hC_mid := hCmid
       hA_ne := hAne, hB_ne := hBne, hC_ne := hCne
       hAB := hnp hO1 hO2 hOA₀ hOB₀ hAon hBon h12
       hBC := hnp hO2 hO3 hOB₀ hOC₀ hBon hCon h23
       hCA := hnp hO3 hO1 hOC₀ hOA₀ hCon hAon h31 }⟩

private lemma chord_inter_circle_eq {O U W D : ℂ} {R₀ : ℝ}
    (hUW : U ≠ W) (hU : dist U O = R₀) (hW : dist W O = R₀) (hD_on : OnLine U W D)
    (hD_dist : dist D O = R₀) : D = U ∨ D = W := by
  rcases hD_on with ⟨t, rfl⟩
  have hsq : ∀ P : ℂ, dist P O = R₀ → Complex.normSq (P - O) = R₀ ^ 2 := fun P hP => by
    rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, hP]
  have h1 := hsq U hU
  have h2 := hsq W hW
  have h3 := hsq (U + (t : ℂ) * (W - U)) hD_dist
  have hns : Complex.normSq (W - U) ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hUW.symm)).ne'
  have hdot : 2 * ((U - O) * starRingEnd ℂ (W - U)).re = -Complex.normSq (W - U) := by
    have h4 : Complex.normSq ((U - O) + (W - U)) =
        Complex.normSq (U - O) + 2 * ((U - O) * starRingEnd ℂ (W - U)).re +
          Complex.normSq (W - U) := by
      simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [show (U - O) + (W - U) = W - O by ring, h2, h1] at h4
    linarith
  have h5 : Complex.normSq ((U - O) + (t : ℂ) * (W - U)) =
      Complex.normSq (U - O) + 2 * t * ((U - O) * starRingEnd ℂ (W - U)).re +
        t ^ 2 * Complex.normSq (W - U) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [show U + (t : ℂ) * (W - U) - O = (U - O) + (t : ℂ) * (W - U) by ring] at h3
  rw [h3, h1] at h5
  have hmul : 2 * t * ((U - O) * starRingEnd ℂ (W - U)).re = -t * Complex.normSq (W - U) := by
    have := congrArg (· * t) hdot
    linarith
  have hquad : t * (t - 1) * Complex.normSq (W - U) = 0 := by linarith
  have ht01 : t * (t - 1) = 0 := (mul_eq_zero.mp hquad).resolve_right hns
  rcases mul_eq_zero.mp ht01 with rfl | h1t
  · left; simp
  · right; rw [sub_eq_zero.mp h1t]; simp

private lemma chord_not_through_center {O U W : ℂ} {R₀ : ℝ}
    (hU : dist U O = R₀) (hW : dist W O = R₀) (hUW_anti : (U + W) / 2 ≠ O) :
    ¬ OnLine U W O := by
  rintro ⟨t, ht⟩
  have hsq : ∀ P : ℂ, dist P O = R₀ → Complex.normSq (P - O) = R₀ ^ 2 := fun P hP => by
    rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, hP]
  have h1 := hsq U hU
  have h2 := hsq W hW
  have hUO : U - O = -(t : ℂ) * (W - U) := by
    have : O - U = (t : ℂ) * (W - U) := by rw [ht]; ring
    linear_combination -this
  have hWO : W - O = ((1 - t : ℝ) : ℂ) * (W - U) := by
    rw [show W - O = (W - U) + (U - O) by ring, hUO]; push_cast; ring
  have hns : Complex.normSq (W - U) ≠ 0 := by
    intro h0
    have hWU : W = U := sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)
    have h0' : (t : ℂ) * (W - U) = 0 := by rw [hWU, sub_self, mul_zero]
    apply hUW_anti
    rw [hWU]
    have hO : O = U := by rw [ht, hWU]; simp
    rw [hO]; ring
  have ht_sq : t ^ 2 * Complex.normSq (W - U) = (1 - t) ^ 2 * Complex.normSq (W - U) := by
    have h1' : Complex.normSq (U - O) = t ^ 2 * Complex.normSq (W - U) := by
      rw [hUO, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal]; ring
    have h2' : Complex.normSq (W - O) = (1 - t) ^ 2 * Complex.normSq (W - U) := by
      rw [hWO, Complex.normSq_mul, Complex.normSq_ofReal]; ring
    linarith [h1, h2]
  have ht_half : t = 1 / 2 := by
    have : t ^ 2 = (1 - t) ^ 2 := mul_right_cancel₀ hns ht_sq
    linarith
  apply hUW_anti
  have hO' : O = (U + W) / 2 := by
    rw [ht, ht_half]; push_cast; ring
  exact hO'.symm

private lemma straightedge_parallel_diameter {S : Set ℂ} {O : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (B : FixedCircleBasis S O R₀) {X X' P : ℂ}
    (hX : StraightedgeConstructible S O R₀ X) (hX' : StraightedgeConstructible S O R₀ X')
    (hP : StraightedgeConstructible S O R₀ P)
    (hX_ne : X ≠ X') (hmid : (X + X') / 2 = O) (hnot : ¬ OnLine X X' P) :
    ∃ R : ℂ, StraightedgeConstructible S O R₀ R ∧ R ≠ P ∧ Parallel P R X X' := by
  have hO := StraightedgeConstructible.center (S := S) (O := O) (R₀ := R₀)
  have hPO : P ≠ O := fun h => hnot ⟨1 / 2, by rw [h, ← hmid]; push_cast; ring⟩
  by_cases hP_dist : dist P O = R₀
  · -- `P` lies on `C₀`. Pick two directions `U, V` among `{B.A₀, B.B₀, B.C₀}` not parallel to `O P`.
    have h_uv : ∃ U V V' : ℂ,
        StraightedgeConstructible S O R₀ U ∧ StraightedgeConstructible S O R₀ V ∧
        StraightedgeConstructible S O R₀ V' ∧
        dist U O = R₀ ∧ dist V O = R₀ ∧ dist V' O = R₀ ∧
        (V + V') / 2 = O ∧ V ≠ V' ∧
        ¬ Parallel P O O U ∧ ¬ Parallel P O O V ∧ ¬ Parallel O U O V := by
      have hOB₀_ne : O ≠ B.B₀ := fun h => by have hd := B.hB_dist; rw [← h, dist_self] at hd; linarith
      have hOA₀_ne : O ≠ B.A₀ := fun h => by have hd := B.hA_dist; rw [← h, dist_self] at hd; linarith
      have hOC₀_ne : O ≠ B.C₀ := fun h => by have hd := B.hC_dist; rw [← h, dist_self] at hd; linarith
      have hpar_trans : ∀ {X Y : ℂ}, O ≠ X → O ≠ Y →
          Parallel P O O X → Parallel P O O Y → Parallel O X O Y := by
        intro X Y hOX hOY hPX hPY
        obtain ⟨t, ht⟩ := (parallel_iff_exists_smul hPO).mp (parallel_comm.mp hPX)
        obtain ⟨s, hs⟩ := (parallel_iff_exists_smul hOY).mp hPY
        have hs0 : s ≠ 0 := by
          intro h0; apply hPO; rw [h0, Complex.ofReal_zero, zero_mul] at hs
          exact (sub_eq_zero.mp hs).symm
        rw [parallel_iff_exists_smul hOY]
        refine ⟨t * s, ?_⟩
        rw [ht, hs]; push_cast; ring
      by_cases hA : Parallel P O O B.A₀
      · have hB : ¬ Parallel P O O B.B₀ := fun hB' => B.hAB (hpar_trans hOA₀_ne hOB₀_ne hA hB')
        have hC : ¬ Parallel P O O B.C₀ := fun hC' =>
          B.hCA (parallel_comm.mp (hpar_trans hOA₀_ne hOC₀_ne hA hC'))
        exact ⟨B.B₀, B.C₀, B.C₀', B.hB₀, B.hC₀, B.hC₀', B.hB_dist, B.hC_dist, B.hC'_dist,
          B.hC_mid, B.hC_ne, hB, hC, B.hBC⟩
      · by_cases hB' : Parallel P O O B.B₀
        · have hC : ¬ Parallel P O O B.C₀ := fun hC' => B.hBC (hpar_trans hOB₀_ne hOC₀_ne hB' hC')
          exact ⟨B.A₀, B.C₀, B.C₀', B.hA₀, B.hC₀, B.hC₀', B.hA_dist, B.hC_dist, B.hC'_dist,
            B.hC_mid, B.hC_ne, hA, hC, fun h => B.hCA (parallel_comm.mp h)⟩
        · exact ⟨B.A₀, B.B₀, B.B₀', B.hA₀, B.hB₀, B.hB₀', B.hA_dist, B.hB_dist, B.hB'_dist,
            B.hB_mid, B.hB_ne, hA, hB', B.hAB⟩
    rcases h_uv with ⟨U, V, V', hUc, hVc, hV'c, hUd, hVd, hV'd, hVmid, hVne, hPU, hPV, hUV⟩
    have hUV_ne : U ≠ V := by
      intro h; apply hUV; rw [h]; simp [Parallel, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have hUV'_ne : U ≠ V' := by
      intro h; apply hUV
      have hV' : V' - O = -(V - O) := by
        have : V + V' = 2 * O := by linear_combination 2 * hVmid
        linear_combination this
      rw [parallel_iff_exists_smul (fun h0 => by rw [← h0, dist_self] at hVd; linarith)]
      refine ⟨-1, ?_⟩
      rw [h, hV']; push_cast; ring
    -- `U V ⊥ U V'`, so `P O` cannot be parallel to both `U V` and `U V'`.
    have h_not_both : ¬ (Parallel P O U V ∧ Parallel P O U V') := by
      rintro ⟨h1, h2⟩
      obtain ⟨k₁, hk₁⟩ := (parallel_iff_exists_smul hUV_ne).mp h1
      obtain ⟨k₂, hk₂⟩ := (parallel_iff_exists_smul hUV'_ne).mp h2
      have hk₁0 : k₁ ≠ 0 := by
        intro h0; apply hPO; rw [h0, Complex.ofReal_zero, zero_mul] at hk₁
        exact (sub_eq_zero.mp hk₁).symm
      have hk₂0 : k₂ ≠ 0 := by
        intro h0; apply hPO; rw [h0, Complex.ofReal_zero, zero_mul] at hk₂
        exact (sub_eq_zero.mp hk₂).symm
      -- `V - U` and `V' - U` are orthogonal (`⟪V - U, V' - U⟫ = 0`) because `dist U O = R₀` and `V' = 2 O - V`.
      have horth : ((V - U) * starRingEnd ℂ (V' - U)).re = 0 := by
        have hV' : V' - O = -(V - O) := by
          have : V + V' = 2 * O := by linear_combination 2 * hVmid
          linear_combination this
        have hnsU : Complex.normSq (U - O) = R₀ ^ 2 := by
          rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, hUd]
        have hnsV : Complex.normSq (V - O) = R₀ ^ 2 := by
          rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, hVd]
        have hexp : (V - U) * starRingEnd ℂ (V' - U) =
            ((V - O) - (U - O)) * starRingEnd ℂ (-(V - O) - (U - O)) := by
          rw [show V - U = (V - O) - (U - O) by ring, show V' - U = -(V - O) - (U - O) by
            rw [← hV']; ring]
        rw [hexp]
        simp only [map_sub, map_neg, Complex.mul_re, Complex.sub_re, Complex.sub_im,
          Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
        rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hnsU hnsV
        linarith
      have hsame : V - U = ((k₂ / k₁ : ℝ) : ℂ) * (V' - U) := by
        have hk₁c : (k₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₁0
        push_cast
        field_simp [hk₁c]
        linear_combination -hk₁ + hk₂
      rw [hsame, mul_assoc, Complex.mul_conj] at horth
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at horth
      have hns_pos : 0 < Complex.normSq (V' - U) :=
        Complex.normSq_pos.mpr (sub_ne_zero.mpr hUV'_ne.symm)
      have hk_ratio : k₂ / k₁ = 0 := (mul_eq_zero.mp horth).resolve_right hns_pos.ne'
      exact hk₂0 ((div_eq_zero_iff.mp hk_ratio).resolve_right hk₁0)
    have hW_ex : ∃ W : ℂ, StraightedgeConstructible S O R₀ W ∧ U ≠ W ∧ dist W O = R₀ ∧
        (U + W) / 2 ≠ O ∧ ¬ Parallel P O U W ∧ OnLine O V W := by
      by_cases h1 : Parallel P O U V
      · refine ⟨V', hV'c, hUV'_ne, hV'd, ?_, fun h2 => h_not_both ⟨h1, h2⟩, ⟨-1, ?_⟩⟩
        · intro hanti
          apply hUV
          rw [parallel_iff_exists_smul (fun h0 => by rw [← h0, dist_self] at hVd; linarith)]
          refine ⟨1, ?_⟩
          have hV'1 : V' - O = -(V - O) := by
            have : V + V' = 2 * O := by linear_combination 2 * hVmid
            linear_combination this
          have hU1 : U + V' = 2 * O := by linear_combination 2 * hanti
          push_cast
          linear_combination hU1 - hV'1
        · have : V + V' = 2 * O := by linear_combination 2 * hVmid
          push_cast; linear_combination this
      · refine ⟨V, hVc, hUV_ne, hVd, ?_, h1, ⟨1, by simp⟩⟩
        intro hanti
        apply hUV
        rw [parallel_iff_exists_smul (fun h0 => by rw [← h0, dist_self] at hVd; linarith)]
        refine ⟨-1, ?_⟩
        have hU1 : U + V = 2 * O := by linear_combination 2 * hanti
        push_cast
        linear_combination hU1
    rcases hW_ex with ⟨W, hWc, hUW_ne, hWd, hUW_anti, hnp, hOVW⟩
    obtain ⟨D, hDc, hD_PO, hD_UW⟩ := straightedge_line_inter hP hO hUc hWc hPO hUW_ne hnp
    have hDO : D ≠ O := fun h => chord_not_through_center hUd hWd hUW_anti (h ▸ hD_UW)
    have hnot_on_C0 : dist D O ≠ R₀ := by
      intro hD_dist
      rcases chord_inter_circle_eq hUW_ne hUd hWd hD_UW hD_dist with hDU | hDW
      · apply hPU
        rcases hD_PO with ⟨t, ht⟩
        rw [parallel_comm, parallel_iff_exists_smul hPO]
        refine ⟨-(1 - t), ?_⟩
        rw [hDU] at ht
        rw [ht]; push_cast; ring
      · apply hPV
        rcases hD_PO with ⟨t, ht⟩
        rcases hOVW with ⟨s, hs⟩
        have hs0 : s ≠ 0 := by intro h0; apply hDO; rw [hDW, hs, h0]; simp
        rw [parallel_comm, parallel_iff_exists_smul hPO]
        refine ⟨-(1 - t) / s, ?_⟩
        have h1 : (V - O) * (s : ℂ) = (-(1 - (t : ℂ))) * (O - P) := by
          have hW1 : W - O = (s : ℂ) * (V - O) := by rw [hs]; ring
          have hW2 : W - O = (-(1 - (t : ℂ))) * (O - P) := by rw [← hDW, ht]; ring
          calc (V - O) * (s : ℂ) = W - O := by rw [hW1]; ring
            _ = (-(1 - (t : ℂ))) * (O - P) := hW2
        have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
        push_cast
        field_simp [hsc]
        linear_combination h1
    have hDP : D ≠ P := fun h => hnot_on_C0 (h ▸ hP_dist)
    have hD_refl : D ≠ 2 * O - P := by
      intro h
      apply hnot_on_C0
      rw [h, dist_eq_norm, show 2 * O - P - O = -(P - O) by ring, norm_neg, ← dist_eq_norm,
        hP_dist]
    exact straightedge_parallel_of_midpoint_aux hX hO hX' hP hDc hX_ne hmid.symm hnot hDP hDO hD_refl hD_PO
  · obtain ⟨D₁, _, _, _, hD₁d, _, hD₁_on, _⟩ := exists_diameter_inter hR₀ hPO.symm
    have hD₁c : StraightedgeConstructible S O R₀ D₁ :=
      StraightedgeConstructible.line_fixed_circle hO hP hPO.symm hD₁_on hD₁d
    have hD₁_on' : OnLine P O D₁ := by
      rcases hD₁_on with ⟨t, ht⟩
      exact ⟨1 - t, by rw [ht]; push_cast; ring⟩
    have hD₁P : D₁ ≠ P := fun h => hP_dist (h ▸ hD₁d)
    have hD₁O : D₁ ≠ O := fun h => by rw [h, dist_self] at hD₁d; linarith
    have hD₁_refl : D₁ ≠ 2 * O - P := by
      intro h
      apply hP_dist
      have h1 : dist D₁ O = dist P O := by
        rw [h, dist_eq_norm, dist_eq_norm, show 2 * O - P - O = -(P - O) by ring, norm_neg]
      rw [← h1, hD₁d]
    exact straightedge_parallel_of_midpoint_aux hX hO hX' hP hD₁c hX_ne hmid.symm hnot hD₁P hD₁O
      hD₁_refl hD₁_on'
private lemma straightedge_parallel_diameter_dir {S : Set ℂ} {O : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (B_basis : FixedCircleBasis S O R₀) {U₁ U₂ Q : ℂ}
    (hU₁ : StraightedgeConstructible S O R₀ U₁) (hU₂ : StraightedgeConstructible S O R₀ U₂)
    (hU_ne : U₁ ≠ U₂) (hU_mid : (U₁ + U₂) / 2 = O) (_hU_dist : dist U₁ O = R₀)
    (hQ : StraightedgeConstructible S O R₀ Q) :
    ∃ Q', StraightedgeConstructible S O R₀ Q' ∧ Q' ≠ Q ∧ Parallel Q Q' U₁ U₂ := by
  by_cases hOn : OnLine U₁ U₂ Q
  · by_cases hQU : Q = U₁
    · refine ⟨U₂, hU₂, hQU ▸ hU_ne.symm, ?_⟩
      rw [hQU]; simp [Parallel, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    · refine ⟨U₁, hU₁, Ne.symm hQU, ?_⟩
      obtain ⟨t, ht⟩ := hOn
      rw [parallel_iff_exists_smul hU_ne]
      exact ⟨-t, by rw [ht]; push_cast; ring⟩
  · exact straightedge_parallel_diameter hR₀ B_basis hU₁ hU₂ hQ hU_ne hU_mid hOn

private lemma straightedge_midpoint_of_dirs {S : Set ℂ} {O : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (B_basis : FixedCircleBasis S O R₀) {U₁ U₂ V₁ V₂ A B : ℂ}
    (hU₁ : StraightedgeConstructible S O R₀ U₁) (hU₂ : StraightedgeConstructible S O R₀ U₂)
    (hV₁ : StraightedgeConstructible S O R₀ V₁) (hV₂ : StraightedgeConstructible S O R₀ V₂)
    (hU_ne : U₁ ≠ U₂) (hV_ne : V₁ ≠ V₂)
    (hU_mid : (U₁ + U₂) / 2 = O) (hV_mid : (V₁ + V₂) / 2 = O)
    (hU_dist : dist U₁ O = R₀) (hV_dist : dist V₁ O = R₀)
    (hnp_UV : ¬ Parallel U₁ U₂ V₁ V₂)
    (hA : StraightedgeConstructible S O R₀ A) (hB : StraightedgeConstructible S O R₀ B)
    (hAB : A ≠ B) (hparU : ¬ Parallel A B U₁ U₂) (hparV : ¬ Parallel A B V₁ V₂) :
    StraightedgeConstructible S O R₀ ((A + B) / 2) := by
  obtain ⟨A', hA'c, hAA'_ne, hpar_AA'⟩ :=
    straightedge_parallel_diameter_dir hR₀ B_basis hU₁ hU₂ hU_ne hU_mid hU_dist hA
  obtain ⟨B', hB'c, hBB'_ne, hpar_BB'⟩ :=
    straightedge_parallel_diameter_dir hR₀ B_basis hV₁ hV₂ hV_ne hV_mid hV_dist hB
  obtain ⟨A'', hA''c, hAA''_ne, hpar_AA''⟩ :=
    straightedge_parallel_diameter_dir hR₀ B_basis hV₁ hV₂ hV_ne hV_mid hV_dist hA
  obtain ⟨B'', hB''c, hBB''_ne, hpar_BB''⟩ :=
    straightedge_parallel_diameter_dir hR₀ B_basis hU₁ hU₂ hU_ne hU_mid hU_dist hB
  have hnp_AA'_BB' : ¬ Parallel A A' B B' := by
    intro h
    apply hnp_UV
    obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hU_ne).mp hpar_AA'
    obtain ⟨t₂, ht₂⟩ := (parallel_iff_exists_smul hV_ne).mp hpar_BB'
    obtain ⟨s, hs⟩ := (parallel_iff_exists_smul hBB'_ne.symm).mp h
    have ht₁0 : t₁ ≠ 0 := by
      intro h0; apply hAA'_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht₁
      exact sub_eq_zero.mp ht₁
    rw [parallel_iff_exists_smul hV_ne]
    refine ⟨(s * t₂) / t₁, ?_⟩
    have ht₁c : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁0
    push_cast; field_simp [ht₁c]
    rw [mul_comm (U₂ - U₁), ← ht₁, hs, ht₂]; ring
  have hnp_BB''_AA'' : ¬ Parallel B B'' A A'' := by
    intro h
    apply hnp_UV
    obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hU_ne).mp hpar_BB''
    obtain ⟨t₂, ht₂⟩ := (parallel_iff_exists_smul hV_ne).mp hpar_AA''
    obtain ⟨s, hs⟩ := (parallel_iff_exists_smul hAA''_ne.symm).mp h
    have ht₁0 : t₁ ≠ 0 := by
      intro h0; apply hBB''_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht₁
      exact sub_eq_zero.mp ht₁
    rw [parallel_iff_exists_smul hV_ne]
    refine ⟨(s * t₂) / t₁, ?_⟩
    have ht₁c : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁0
    push_cast; field_simp [ht₁c]
    rw [mul_comm (U₂ - U₁), ← ht₁, hs, ht₂]; ring
  obtain ⟨C, hCc, hC_AA', hC_BB'⟩ :=
    straightedge_line_inter hA hA'c hB hB'c hAA'_ne.symm hBB'_ne.symm hnp_AA'_BB'
  obtain ⟨D, hDc, hD_BB'', hD_AA''⟩ :=
    straightedge_line_inter hB hB''c hA hA''c hBB''_ne.symm hAA''_ne.symm hnp_BB''_AA''
  have hCD_sum : C + D = A + B := by
    rcases hC_AA' with ⟨t₁, ht₁⟩
    rcases hC_BB' with ⟨t₂, ht₂⟩
    rcases hD_BB'' with ⟨s₁, hs₁⟩
    rcases hD_AA'' with ⟨s₂, hs₂⟩
    obtain ⟨α₁, hα₁⟩ := (parallel_iff_exists_smul hU_ne).mp hpar_AA'
    obtain ⟨α₂, hα₂⟩ := (parallel_iff_exists_smul hV_ne).mp hpar_BB'
    obtain ⟨β₁, hβ₁⟩ := (parallel_iff_exists_smul hU_ne).mp hpar_BB''
    obtain ⟨β₂, hβ₂⟩ := (parallel_iff_exists_smul hV_ne).mp hpar_AA''
    let uA := U₂ - U₁
    let uB := V₂ - V₁
    have h_indep : ∀ p q : ℝ, (p : ℂ) * uA + (q : ℂ) * uB = 0 → p = 0 ∧ q = 0 := by
      intro p q hpq
      by_cases hq : q = 0
      · rw [hq, Complex.ofReal_zero, zero_mul, add_zero] at hpq
        have huA : uA ≠ 0 := sub_ne_zero.mpr hU_ne.symm
        exact ⟨Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hpq).resolve_right huA), hq⟩
      · exfalso; apply hnp_UV
        rw [parallel_iff_exists_smul hV_ne]
        by_cases hp : p = 0
        · rw [hp, Complex.ofReal_zero, zero_mul, zero_add] at hpq
          have huB : uB ≠ 0 := sub_ne_zero.mpr hV_ne.symm
          exact absurd (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hpq).resolve_right huB)) hq
        · refine ⟨-q / p, ?_⟩
          have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
          push_cast; field_simp [hpc]; linear_combination hpq
    have hBA_C : B - A = ((t₁ * α₁ : ℝ) : ℂ) * uA - ((t₂ * α₂ : ℝ) : ℂ) * uB := by
      have hC1 : C - A = ((t₁ * α₁ : ℝ) : ℂ) * uA := by
        rw [ht₁, hα₁]; simp only [uA]; push_cast; ring
      have hC2 : C - B = ((t₂ * α₂ : ℝ) : ℂ) * uB := by
        rw [ht₂, hα₂]; simp only [uB]; push_cast; ring
      linear_combination hC1 - hC2
    have hBA_D : B - A = (-(s₁ * β₁ : ℝ) : ℂ) * uA + ((s₂ * β₂ : ℝ) : ℂ) * uB := by
      have hD1 : D - B = ((s₁ * β₁ : ℝ) : ℂ) * uA := by
        rw [hs₁, hβ₁]; simp only [uA]; push_cast; ring
      have hD2 : D - A = ((s₂ * β₂ : ℝ) : ℂ) * uB := by
        rw [hs₂, hβ₂]; simp only [uB]; push_cast; ring
      linear_combination hD2 - hD1
    have hdiff : ((t₁ * α₁ + s₁ * β₁ : ℝ) : ℂ) * uA +
        ((-(t₂ * α₂) - s₂ * β₂ : ℝ) : ℂ) * uB = 0 := by
      simp only [uA, uB] at hBA_C hBA_D ⊢
      push_cast at hBA_C hBA_D ⊢
      linear_combination -hBA_C + hBA_D
    obtain ⟨hA_eq, _⟩ := h_indep (t₁ * α₁ + s₁ * β₁) (-(t₂ * α₂) - s₂ * β₂) hdiff
    have hC1 : C - A = ((t₁ * α₁ : ℝ) : ℂ) * uA := by
      rw [ht₁, hα₁]; simp only [uA]; push_cast; ring
    have hD1 : D - B = ((s₁ * β₁ : ℝ) : ℂ) * uA := by
      rw [hs₁, hβ₁]; simp only [uA]; push_cast; ring
    have hCD0 : (C - A) + (D - B) = 0 := by
      rw [hC1, hD1, ← add_mul, ← Complex.ofReal_add, hA_eq, Complex.ofReal_zero, zero_mul]
    linear_combination hCD0
  have hC_not : ¬ OnLine A B C := by
    intro h
    obtain ⟨t, ht⟩ := h
    obtain ⟨t₁, ht₁⟩ := hC_AA'
    obtain ⟨α₁, hα₁⟩ := (parallel_iff_exists_smul hU_ne).mp hpar_AA'
    by_cases ht₁0 : t₁ = 0
    · have hCA : C = A := by rw [ht₁, ht₁0]; simp
      obtain ⟨t₂, ht₂⟩ := hC_BB'
      obtain ⟨α₂, hα₂⟩ := (parallel_iff_exists_smul hV_ne).mp hpar_BB'
      apply hparV
      rw [parallel_iff_exists_smul hV_ne]
      refine ⟨-(t₂ * α₂), ?_⟩
      have hC2 : C - B = ((t₂ * α₂ : ℝ) : ℂ) * (V₂ - V₁) := by
        rw [ht₂, hα₂]; push_cast; ring
      rw [hCA] at hC2
      push_cast at hC2 ⊢; linear_combination -hC2
    · apply hparU
      rw [parallel_iff_exists_smul hU_ne]
      by_cases ht0 : t = 0
      · exfalso; apply ht₁0
        have hC1 : C = A := by rw [ht, ht0]; simp
        have hmul : (t₁ : ℂ) * (A' - A) = 0 := calc
          (t₁ : ℂ) * (A' - A) = (A + (t₁ : ℂ) * (A' - A)) - A := by ring
          _ = C - A := by rw [← ht₁]
          _ = 0 := by rw [hC1, sub_self]
        exact Complex.ofReal_eq_zero.mp
          ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hAA'_ne))
      · refine ⟨(t₁ * α₁) / t, ?_⟩
        have hC1 : C - A = ((t₁ * α₁ : ℝ) : ℂ) * (U₂ - U₁) := by
          rw [ht₁, hα₁]; push_cast; ring
        have hC2 : C - A = (t : ℂ) * (B - A) := by rw [ht]; ring
        have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
        push_cast at hC1 ⊢; field_simp [htc]; linear_combination -hC2 + hC1
  have hCD_ne : C ≠ D := by
    intro h
    apply hC_not
    refine ⟨1 / 2, ?_⟩
    have h2C : 2 * C = A + B := by rw [← hCD_sum, h]; ring
    push_cast; linear_combination h2C / 2
  have hnp_AB_CD : ¬ Parallel A B C D := by
    intro h
    apply hC_not
    obtain ⟨m, hm⟩ := (parallel_iff_exists_smul hAB).mp (parallel_comm.mp h)
    have hMC : C - (A + B) / 2 = ((-m / 2 : ℝ) : ℂ) * (B - A) := by
      have h1 : C - D = 2 * (C - (A + B) / 2) := by
        calc C - D = 2 * (C - (A + B) / 2) - (C + D - (A + B)) := by ring
          _ = 2 * (C - (A + B) / 2) := by rw [hCD_sum, sub_self, sub_zero]
      have h2 : D - C = (m : ℂ) * (B - A) := hm
      push_cast; linear_combination -(h1 + h2) / 2
    refine ⟨(1 - m) / 2, ?_⟩
    push_cast at hMC ⊢; linear_combination hMC
  let M : ℂ := (A + B) / 2
  have hM_AB : OnLine A B M := ⟨1 / 2, by simp only [M]; push_cast; ring⟩
  have hM_CD : OnLine C D M := ⟨1 / 2, by
    have h1 : C + D = 2 * M := by simp only [M, hCD_sum]; ring
    have h2 : C + (1 / 2 : ℂ) * (D - C) = (C + D) / 2 := by ring
    rw [show (↑(1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring, h2, h1]; ring⟩
  exact StraightedgeConstructible.line_line hA hB hCc hDc hAB hCD_ne hnp_AB_CD hM_AB hM_CD

private lemma straightedge_midpoint {S : Set ℂ} {O : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (B_basis : FixedCircleBasis S O R₀) {A B : ℂ}
    (hA : StraightedgeConstructible S O R₀ A) (hB : StraightedgeConstructible S O R₀ B)
    (hAB : A ≠ B) :
    StraightedgeConstructible S O R₀ ((A + B) / 2) := by
  have hnp_diam : ∀ {X₁ X₂ Y₁ Y₂ : ℂ}, (X₁ + X₂) / 2 = O → (Y₁ + Y₂) / 2 = O →
      dist X₁ O = R₀ → dist Y₁ O = R₀ → ¬ Parallel O X₁ O Y₁ → ¬ Parallel X₁ X₂ Y₁ Y₂ := by
    intro X₁ X₂ Y₁ Y₂ hXm hYm hXd hYd hXY hpar
    apply hXY
    have hX' : X₂ - X₁ = -2 * (X₁ - O) := by
      have : X₁ + X₂ = 2 * O := by linear_combination 2 * hXm
      linear_combination this
    have hY' : Y₂ - Y₁ = -2 * (Y₁ - O) := by
      have : Y₁ + Y₂ = 2 * O := by linear_combination 2 * hYm
      linear_combination this
    have hOY : O ≠ Y₁ := fun h0 => by rw [← h0, dist_self] at hYd; linarith
    have hY_ne : Y₁ ≠ Y₂ := fun h0 => by
      rw [← h0] at hY'; have : -2 * (Y₁ - O) = 0 := by rw [← hY', sub_self]
      have : Y₁ - O = 0 := (mul_eq_zero.mp this).resolve_left (by norm_num)
      exact hOY (sub_eq_zero.mp this).symm
    obtain ⟨t, ht⟩ := (parallel_iff_exists_smul hY_ne).mp hpar
    rw [parallel_iff_exists_smul hOY]
    refine ⟨t, ?_⟩
    rw [hX', hY'] at ht
    linear_combination -ht / 2
  have hnp_AB : ¬ Parallel B_basis.A₀ B_basis.A₀' B_basis.B₀ B_basis.B₀' :=
    hnp_diam B_basis.hA_mid B_basis.hB_mid B_basis.hA_dist B_basis.hB_dist B_basis.hAB
  have hnp_BC : ¬ Parallel B_basis.B₀ B_basis.B₀' B_basis.C₀ B_basis.C₀' :=
    hnp_diam B_basis.hB_mid B_basis.hC_mid B_basis.hB_dist B_basis.hC_dist B_basis.hBC
  have hnp_CA : ¬ Parallel B_basis.C₀ B_basis.C₀' B_basis.A₀ B_basis.A₀' :=
    hnp_diam B_basis.hC_mid B_basis.hA_mid B_basis.hC_dist B_basis.hA_dist B_basis.hCA
  have hpar_trans_not : ∀ {X₁ X₂ Y₁ Y₂ : ℂ}, X₁ ≠ X₂ → Y₁ ≠ Y₂ → ¬ Parallel X₁ X₂ Y₁ Y₂ →
      Parallel A B X₁ X₂ → ¬ Parallel A B Y₁ Y₂ := by
    intro X₁ X₂ Y₁ Y₂ hX hY hXY hAX hAY
    apply hXY
    obtain ⟨t, ht⟩ := (parallel_iff_exists_smul hX).mp hAX
    obtain ⟨s, hs⟩ := (parallel_iff_exists_smul hY).mp hAY
    have ht0 : t ≠ 0 := by
      intro h0; apply hAB; rw [h0, Complex.ofReal_zero, zero_mul] at ht
      exact (sub_eq_zero.mp ht).symm
    rw [parallel_iff_exists_smul hY]
    refine ⟨s / t, ?_⟩
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    push_cast; field_simp [htc]; linear_combination hs - ht
  by_cases h1 : Parallel A B B_basis.A₀ B_basis.A₀'
  · have h2 : ¬ Parallel A B B_basis.B₀ B_basis.B₀' :=
      hpar_trans_not B_basis.hA_ne B_basis.hB_ne hnp_AB h1
    have h3 : ¬ Parallel A B B_basis.C₀ B_basis.C₀' :=
      hpar_trans_not B_basis.hA_ne B_basis.hC_ne (fun h => hnp_CA (parallel_comm.mp h)) h1
    exact straightedge_midpoint_of_dirs hR₀ B_basis B_basis.hB₀ B_basis.hB₀' B_basis.hC₀
      B_basis.hC₀' B_basis.hB_ne B_basis.hC_ne B_basis.hB_mid B_basis.hC_mid B_basis.hB_dist
      B_basis.hC_dist hnp_BC hA hB hAB h2 h3
  · by_cases h2 : Parallel A B B_basis.B₀ B_basis.B₀'
    · have h3 : ¬ Parallel A B B_basis.C₀ B_basis.C₀' :=
        hpar_trans_not B_basis.hB_ne B_basis.hC_ne hnp_BC h2
      exact straightedge_midpoint_of_dirs hR₀ B_basis B_basis.hC₀ B_basis.hC₀' B_basis.hA₀
        B_basis.hA₀' B_basis.hC_ne B_basis.hA_ne B_basis.hC_mid B_basis.hA_mid B_basis.hC_dist
        B_basis.hA_dist hnp_CA hA hB hAB h3 h1
    · exact straightedge_midpoint_of_dirs hR₀ B_basis B_basis.hA₀ B_basis.hA₀' B_basis.hB₀
        B_basis.hB₀' B_basis.hA_ne B_basis.hB_ne B_basis.hA_mid B_basis.hB_mid B_basis.hA_dist
        B_basis.hB_dist hnp_AB hA hB hAB h1 h2

/-- Constructing a point `R ≠ P` such that `P R ∥ A B` for any `A ≠ B` and `P`. -/
private lemma straightedge_parallel {S : Set ℂ} {O : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (B_basis : FixedCircleBasis S O R₀) {A B P : ℂ}
    (hA : StraightedgeConstructible S O R₀ A) (hB : StraightedgeConstructible S O R₀ B)
    (hP : StraightedgeConstructible S O R₀ P) (hAB : A ≠ B) :
    ∃ R : ℂ, StraightedgeConstructible S O R₀ R ∧ R ≠ P ∧ Parallel P R A B := by
  by_cases hOnP : OnLine A B P
  · by_cases hPA : P = A
    · refine ⟨B, hB, hPA ▸ hAB.symm, ?_⟩
      rw [hPA]; simp [Parallel, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    · refine ⟨A, hA, Ne.symm hPA, ?_⟩
      obtain ⟨t, ht⟩ := hOnP
      rw [parallel_iff_exists_smul hAB]
      exact ⟨-t, by rw [ht]; push_cast; ring⟩
  · let M := (A + B) / 2
    have hM := straightedge_midpoint hR₀ B_basis hA hB hAB
    have hPM : P ≠ M := fun h => hOnP ⟨1 / 2, by rw [h]; simp only [M]; push_cast; ring⟩
    let D := (P + M) / 2
    have hD := straightedge_midpoint hR₀ B_basis hP hM hPM
    have hDP : D ≠ P := fun h => hPM (by linear_combination -2 * h)
    have hDM : D ≠ M := fun h => hPM (by linear_combination 2 * h)
    have hD_refl : D ≠ 2 * M - P := by
      intro h
      apply hPM
      dsimp only [D, M] at h ⊢
      have h3 : 3 * P = 3 * ((A + B) / 2) := by linear_combination 2 * h
      linear_combination h3 / 3
    have hD_on : OnLine P M D := ⟨1 / 2, by simp only [D]; push_cast; ring⟩
    exact straightedge_parallel_of_midpoint_aux hA hM hB hP hD hAB rfl hOnP hDP hDM hD_refl hD_on

private lemma straightedge_vadd_noncollinear {S : Set ℂ} {O : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (B_basis : FixedCircleBasis S O R₀) {A B C : ℂ}
    (hA : StraightedgeConstructible S O R₀ A) (hB : StraightedgeConstructible S O R₀ B)
    (hC : StraightedgeConstructible S O R₀ C) (hAB : A ≠ B) (hAC : A ≠ C)
    (hNot : ¬ OnLine A B C) :
    StraightedgeConstructible S O R₀ (C + (B - A)) := by
  obtain ⟨C', hC'c, hCC'_ne, hpar_CC'⟩ := straightedge_parallel hR₀ B_basis hA hB hC hAB
  obtain ⟨B', hB'c, hBB'_ne, hpar_BB'⟩ := straightedge_parallel hR₀ B_basis hA hC hB hAC
  have hnp : ¬ Parallel C C' B B' := by
    intro h
    apply hNot
    obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hAB).mp hpar_CC'
    obtain ⟨t₂, ht₂⟩ := (parallel_iff_exists_smul hAC).mp hpar_BB'
    obtain ⟨s, hs⟩ := (parallel_iff_exists_smul hBB'_ne.symm).mp h
    have ht₁0 : t₁ ≠ 0 := by
      intro h0; apply hCC'_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht₁
      exact sub_eq_zero.mp ht₁
    have ht₂0 : t₂ ≠ 0 := by
      intro h0; apply hBB'_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht₂
      exact sub_eq_zero.mp ht₂
    refine ⟨t₁ / (s * t₂), ?_⟩
    have h1 : (t₁ : ℂ) * (B - A) = ((s * t₂ : ℝ) : ℂ) * (C - A) := by
      rw [← ht₁, hs, ht₂]; push_cast; ring
    have h2 : C - A = ((t₁ / (s * t₂) : ℝ) : ℂ) * (B - A) := by
      have hs0 : s ≠ 0 := by
        intro h0; apply hCC'_ne; rw [h0, Complex.ofReal_zero, zero_mul] at hs
        exact sub_eq_zero.mp hs
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
      have ht₂c : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₂0
      push_cast at h1 ⊢; field_simp [hsc, ht₂c]; linear_combination -h1
    calc C = A + (C - A) := by ring
      _ = A + (((t₁ / (s * t₂) : ℝ) : ℂ) * (B - A)) := by rw [h2]
  have h1 : OnLine C C' (C + (B - A)) := by
    obtain ⟨t, ht⟩ := (parallel_iff_exists_smul hAB).mp hpar_CC'
    have ht0 : t ≠ 0 := by
      intro h0; apply hCC'_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht
      exact sub_eq_zero.mp ht
    refine ⟨1 / t, ?_⟩
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    push_cast; field_simp [htc]; rw [ht]; ring
  have h2 : OnLine B B' (C + (B - A)) := by
    obtain ⟨t, ht⟩ := (parallel_iff_exists_smul hAC).mp hpar_BB'
    have ht0 : t ≠ 0 := by
      intro h0; apply hBB'_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht
      exact sub_eq_zero.mp ht
    refine ⟨1 / t, ?_⟩
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    push_cast; field_simp [htc]; rw [ht]; ring
  exact StraightedgeConstructible.line_line hC hC'c hB hB'c hCC'_ne.symm hBB'_ne.symm hnp h1 h2

/-- Translating a point `C` by the vector `B - A` (`C + (B - A)`). -/
private lemma straightedge_vadd {S : Set ℂ} {O : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (B_basis : FixedCircleBasis S O R₀) {A B C : ℂ}
    (hA : StraightedgeConstructible S O R₀ A) (hB : StraightedgeConstructible S O R₀ B)
    (hC : StraightedgeConstructible S O R₀ C) :
    StraightedgeConstructible S O R₀ (C + (B - A)) := by
  by_cases hAB : A = B
  · rw [hAB, sub_self, add_zero]; exact hC
  · by_cases hAC : A = C
    · rw [← hAC, add_sub_cancel]; exact hB
    · by_cases hNot : ¬ OnLine A B C
      · exact straightedge_vadd_noncollinear hR₀ B_basis hA hB hC hAB hAC hNot
      · rw [not_not] at hNot
        have hexW : ∃ W : ℂ, StraightedgeConstructible S O R₀ W ∧ ¬ OnLine A B W := by
          by_cases h1 : ¬ OnLine A B B_basis.A₀
          · exact ⟨B_basis.A₀, B_basis.hA₀, h1⟩
          · by_cases h2 : ¬ OnLine A B B_basis.A₀'
            · exact ⟨B_basis.A₀', B_basis.hA₀', h2⟩
            · by_cases h3 : ¬ OnLine A B B_basis.B₀
              · exact ⟨B_basis.B₀, B_basis.hB₀, h3⟩
              · exfalso
                rw [not_not] at h1 h2 h3
                apply B_basis.hAB
                obtain ⟨t₁, ht₁⟩ := h1
                obtain ⟨t₂, ht₂⟩ := h2
                obtain ⟨t₃, ht₃⟩ := h3
                have hO_on : OnLine A B O := ⟨(t₁ + t₂) / 2, by
                  rw [← B_basis.hA_mid, ht₁, ht₂]; push_cast; ring⟩
                obtain ⟨t₀, ht₀⟩ := hO_on
                have hOA : O ≠ B_basis.A₀ := fun h => by
                  have hd := B_basis.hA_dist; rw [← h, dist_self] at hd; linarith
                have hOB : O ≠ B_basis.B₀ := fun h => by
                  have hd := B_basis.hB_dist; rw [← h, dist_self] at hd; linarith
                have ht₃0 : t₃ - t₀ ≠ 0 := by
                  intro h0; apply hOB
                  have ht_eq : t₃ = t₀ := sub_eq_zero.mp h0
                  exact ht₀.trans (by rw [← ht_eq, ← ht₃])
                rw [parallel_iff_exists_smul hOB]
                refine ⟨(t₁ - t₀) / (t₃ - t₀), ?_⟩
                have hc : ((t₃ - t₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₃0
                have hB₀O : B_basis.B₀ - O = ((t₃ - t₀ : ℝ) : ℂ) * (B - A) := by
                  rw [ht₃, ht₀]; push_cast; ring
                have hA₀O : B_basis.A₀ - O = ((t₁ - t₀ : ℝ) : ℂ) * (B - A) := by
                  rw [ht₁, ht₀]; push_cast; ring
                rw [hB₀O, hA₀O]
                push_cast at hc ⊢; field_simp [hc]
        obtain ⟨W, hW, hW_not⟩ := hexW
        have hW' : StraightedgeConstructible S O R₀ (W + (B - A)) :=
          straightedge_vadd_noncollinear hR₀ B_basis hA hB hW hAB
            (fun h => hW_not ⟨0, by rw [h]; push_cast; ring⟩) hW_not
        have hC_not_W : ¬ OnLine W (W + (B - A)) C := by
          intro h
          apply hW_not
          obtain ⟨t, ht⟩ := h
          obtain ⟨s, hs⟩ := hNot
          refine ⟨s - t, ?_⟩
          have hW_eq : W = C - (t : ℂ) * (B - A) := by
            rw [ht]; ring
          rw [hW_eq, hs]; push_cast; ring
        have hWW' : W ≠ W + (B - A) := fun h => hAB (by linear_combination h)
        have hWC : W ≠ C := fun h => hW_not (h ▸ hNot)
        have hres := straightedge_vadd_noncollinear hR₀ B_basis hW hW' hC hWW' hWC hC_not_W
        have heq : C + (W + (B - A) - W) = C + (B - A) := by ring
        rwa [heq] at hres

/-- Constructing a point `Q ≠ P` such that `P Q ⊥ A B`. -/
private lemma straightedge_perp {S : Set ℂ} {O : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (B_basis : FixedCircleBasis S O R₀) {A B P : ℂ}
    (hA : StraightedgeConstructible S O R₀ A) (hB : StraightedgeConstructible S O R₀ B)
    (hP : StraightedgeConstructible S O R₀ P) (hAB : A ≠ B) :
    ∃ Q : ℂ, StraightedgeConstructible S O R₀ Q ∧ Q ≠ P ∧
      ((Q - P) * starRingEnd ℂ (B - A)).re = 0 := by
  have hO : StraightedgeConstructible S O R₀ O := StraightedgeConstructible.center
  have hexU : ∃ U U' : ℂ, StraightedgeConstructible S O R₀ U ∧
      StraightedgeConstructible S O R₀ U' ∧ (U + U') / 2 = O ∧ dist U O = R₀ ∧
      ¬ Parallel A B O U := by
    by_cases h1 : ¬ Parallel A B O B_basis.A₀
    · exact ⟨B_basis.A₀, B_basis.A₀', B_basis.hA₀, B_basis.hA₀', B_basis.hA_mid,
        B_basis.hA_dist, h1⟩
    · refine ⟨B_basis.B₀, B_basis.B₀', B_basis.hB₀, B_basis.hB₀', B_basis.hB_mid,
        B_basis.hB_dist, ?_⟩
      intro h2
      apply B_basis.hAB
      rw [not_not] at h1
      have hOA : O ≠ B_basis.A₀ := fun h => by
        have hd := B_basis.hA_dist; rw [← h, dist_self] at hd; linarith
      have hOB : O ≠ B_basis.B₀ := fun h => by
        have hd := B_basis.hB_dist; rw [← h, dist_self] at hd; linarith
      obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hOA).mp h1
      obtain ⟨t₂, ht₂⟩ := (parallel_iff_exists_smul hOB).mp h2
      have ht₁0 : t₁ ≠ 0 := by
        intro h0; apply hAB; rw [h0, Complex.ofReal_zero, zero_mul] at ht₁
        exact (sub_eq_zero.mp ht₁).symm
      rw [parallel_iff_exists_smul hOB]
      refine ⟨t₂ / t₁, ?_⟩
      have htc : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁0
      push_cast; field_simp [htc]; linear_combination ht₂ - ht₁
  obtain ⟨U, U', hUc, hU'c, hU_mid, hU_dist, hnp_OU⟩ := hexU
  have hOU : O ≠ U := fun h => by rw [← h, dist_self] at hU_dist; linarith
  obtain ⟨R, hRc, hRU_ne, hpar_UR⟩ := straightedge_parallel hR₀ B_basis hA hB hUc hAB
  by_cases htan : ((U - O) * starRingEnd ℂ (R - U)).re = 0
  · obtain ⟨Q, hQc, hQP, hpar_PQ⟩ := straightedge_parallel hR₀ B_basis hO hUc hP hOU
    refine ⟨Q, hQc, hQP, ?_⟩
    obtain ⟨α, hα⟩ := (parallel_iff_exists_smul hOU).mp hpar_PQ
    obtain ⟨β, hβ⟩ := (parallel_iff_exists_smul hRU_ne.symm).mp (parallel_comm.mp hpar_UR)
    rw [hα, hβ]
    have hre : ((U - O) * (↑β * starRingEnd ℂ (R - U))).re =
        β * ((U - O) * starRingEnd ℂ (R - U)).re := by
      have : (U - O) * (↑β * starRingEnd ℂ (R - U)) =
          ↑β * ((U - O) * starRingEnd ℂ (R - U)) := by ring
      rw [this, Complex.re_ofReal_mul]
    rw [map_mul, Complex.conj_ofReal]
    have : (↑α * (U - O)) * (↑β * starRingEnd ℂ (R - U)) =
        ↑α * ((U - O) * (↑β * starRingEnd ℂ (R - U))) := by ring
    rw [this, Complex.re_ofReal_mul, hre, htan, mul_zero, mul_zero]
  · let t : ℝ := -2 * ((U - O) * starRingEnd ℂ (R - U)).re / Complex.normSq (R - U)
    let Z : ℂ := U + (t : ℂ) * (R - U)
    have hRU_ns : Complex.normSq (R - U) ≠ 0 :=
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hRU_ne)).ne'
    have ht0 : t ≠ 0 := by
      simp only [t]
      exact div_ne_zero (mul_ne_zero (by norm_num) htan) hRU_ns
    have hZ_on : OnLine U R Z := ⟨t, rfl⟩
    have hZ_dist : dist Z O = R₀ := by
      rw [dist_eq_norm, ← hU_dist, dist_eq_norm]
      have hsq : Complex.normSq (Z - O) = Complex.normSq (U - O) := by
        have hZO : Z - O = (U - O) + (t : ℂ) * (R - U) := by simp only [Z]; ring
        have h_add : ∀ a b : ℂ, Complex.normSq (a + b) =
            Complex.normSq a + 2 * (a * starRingEnd ℂ b).re + Complex.normSq b := by
          intro a b
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.conj_re, Complex.conj_im]
          ring
        rw [hZO, h_add, Complex.normSq_mul, Complex.normSq_ofReal]
        have hcross : (2 : ℝ) * (t * ((U - O) * starRingEnd ℂ (R - U)).re) +
            t * t * Complex.normSq (R - U) = 0 := by
          simp only [t]
          field_simp [hRU_ns]
          ring
        have hre_eq : ((U - O) * starRingEnd ℂ ((t : ℂ) * (R - U))).re =
            t * ((U - O) * starRingEnd ℂ (R - U)).re := by
          rw [map_mul, Complex.conj_ofReal]
          have : (U - O) * (↑t * starRingEnd ℂ (R - U)) =
              ↑t * ((U - O) * starRingEnd ℂ (R - U)) := by ring
          rw [this, Complex.re_ofReal_mul]
        linarith [hre_eq, hcross]
      have h_norm_sq : ‖Z - O‖ ^ 2 = ‖U - O‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hsq]
      nlinarith [norm_nonneg (Z - O), norm_nonneg (U - O)]
    have hZc : StraightedgeConstructible S O R₀ Z :=
      StraightedgeConstructible.line_fixed_circle hUc hRc hRU_ne.symm hZ_on hZ_dist
    have hZU' : U' ≠ Z := by
      intro h
      apply hnp_OU
      have hZ_eq : Z - U = -2 * (U - O) := by
        have : U + U' = 2 * O := by linear_combination 2 * hU_mid
        rw [← h]; linear_combination this
      obtain ⟨β, hβ⟩ := (parallel_iff_exists_smul hRU_ne.symm).mp (parallel_comm.mp hpar_UR)
      rw [parallel_iff_exists_smul hOU]
      refine ⟨-2 * β / t, ?_⟩
      have h1 : (t : ℂ) * (R - U) = Z - U := by simp only [Z]; ring
      have h2 : (t : ℂ) * (R - U) = -2 * (U - O) := h1.trans hZ_eq
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      rw [hβ]; push_cast; field_simp [htc]; linear_combination (β : ℂ) * h2
    obtain ⟨Q, hQc, hQP, hpar_PQ⟩ := straightedge_parallel hR₀ B_basis hU'c hZc hP hZU'
    refine ⟨Q, hQc, hQP, ?_⟩
    obtain ⟨α, hα⟩ := (parallel_iff_exists_smul hZU').mp hpar_PQ
    obtain ⟨β, hβ⟩ := (parallel_iff_exists_smul hRU_ne.symm).mp (parallel_comm.mp hpar_UR)
    have hZU_eq : Z - U = (t : ℂ) * (R - U) := by simp only [Z]; ring
    have hRU_eq : B - A = ((β / t : ℝ) : ℂ) * (Z - U) := by
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      push_cast; field_simp [htc]; rw [hβ, hZU_eq]; ring
    have hthales : ((Z - U') * starRingEnd ℂ (Z - U)).re = 0 := by
      have hU'O : U' - O = -(U - O) := by linear_combination 2 * hU_mid
      have h1 : Z - U' = (Z - O) + (U - O) := by
        rw [show Z - U' = (Z - O) - (U' - O) by ring, hU'O]; ring
      have h2 : Z - U = (Z - O) - (U - O) := by ring
      rw [h1, h2, map_sub, add_mul, mul_sub, mul_sub, Complex.add_re, Complex.sub_re,
        Complex.sub_re, Complex.mul_conj', Complex.mul_conj']
      simp only [← Complex.ofReal_pow, Complex.ofReal_re]
      have hns : ‖Z - O‖ ^ 2 = ‖U - O‖ ^ 2 := by
        rw [← dist_eq_norm, ← dist_eq_norm, hZ_dist, hU_dist]
      have hsym : ((U - O) * starRingEnd ℂ (Z - O)).re =
          ((Z - O) * starRingEnd ℂ (U - O)).re := by
        rw [← Complex.conj_re ((U - O) * starRingEnd ℂ (Z - O)), map_mul, Complex.conj_conj,
          mul_comm]
      linarith
    rw [hα, hRU_eq, map_mul, Complex.conj_ofReal]
    have : (↑α * (Z - U')) * (↑(β / t) * starRingEnd ℂ (Z - U)) =
        ↑(α * (β / t)) * ((Z - U') * starRingEnd ℂ (Z - U)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, hthales, mul_zero]

private lemma straightedge_transfer_origin_noncollinear {S : Set ℂ} {O : ℂ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (B_basis : FixedCircleBasis S O R₀) {E Y : ℂ}
    (hE : StraightedgeConstructible S O R₀ E) (hY : StraightedgeConstructible S O R₀ Y)
    (hOE : O ≠ E) (hOY : O ≠ Y) (hnp : ¬ Parallel O E O Y) :
    StraightedgeConstructible S O R₀ (O + ((dist E O / dist Y O : ℝ) : ℂ) * (Y - O)) := by
  have hO : StraightedgeConstructible S O R₀ O := StraightedgeConstructible.center
  have hdE_pos : 0 < dist E O := dist_pos.mpr hOE.symm
  have hdY_pos : 0 < dist Y O := dist_pos.mpr hOY.symm
  let E₁ : ℂ := O + ((R₀ / dist E O : ℝ) : ℂ) * (E - O)
  let Y₁ : ℂ := O + ((R₀ / dist Y O : ℝ) : ℂ) * (Y - O)
  have hE₁_on : OnLine O E E₁ := ⟨R₀ / dist E O, rfl⟩
  have hY₁_on : OnLine O Y Y₁ := ⟨R₀ / dist Y O, rfl⟩
  have hE₁_dist : dist E₁ O = R₀ := by
    rw [dist_eq_norm]
    simp only [E₁, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hR₀ hdE_pos).le]
    rw [← dist_eq_norm]
    field_simp [hdE_pos.ne']
  have hY₁_dist : dist Y₁ O = R₀ := by
    rw [dist_eq_norm]
    simp only [Y₁, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hR₀ hdY_pos).le]
    rw [← dist_eq_norm]
    field_simp [hdY_pos.ne']
  have hE₁c : StraightedgeConstructible S O R₀ E₁ :=
    StraightedgeConstructible.line_fixed_circle hO hE hOE hE₁_on hE₁_dist
  have hY₁c : StraightedgeConstructible S O R₀ Y₁ :=
    StraightedgeConstructible.line_fixed_circle hO hY hOY hY₁_on hY₁_dist
  have hE₁Y₁ : E₁ ≠ Y₁ := by
    intro h
    apply hnp
    rw [parallel_iff_exists_smul hOY]
    refine ⟨(dist E O / dist Y O), ?_⟩
    have h1 : ((R₀ / dist E O : ℝ) : ℂ) * (E - O) = ((R₀ / dist Y O : ℝ) : ℂ) * (Y - O) := by
      have : E₁ - O = Y₁ - O := by rw [h]
      simpa only [E₁, Y₁, add_sub_cancel_left] using this
    have hR₀c : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀.ne'
    have hdEc : (dist E O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdE_pos.ne'
    have hdYc : (dist Y O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdY_pos.ne'
    push_cast at h1 ⊢; field_simp [hR₀c, hdEc, hdYc] at h1 ⊢; linear_combination h1
  obtain ⟨R, hRc, hRE_ne, hpar_ER⟩ := straightedge_parallel hR₀ B_basis hE₁c hY₁c hE hE₁Y₁
  have hnp_ER_OY : ¬ Parallel E R O Y := by
    intro h
    apply hnp
    obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hE₁Y₁).mp hpar_ER
    obtain ⟨t₂, ht₂⟩ := (parallel_iff_exists_smul hOY).mp h
    have ht₁0 : t₁ ≠ 0 := by
      intro h0; apply hRE_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht₁
      exact sub_eq_zero.mp ht₁
    have h1 : E₁ - O = ((R₀ / dist E O : ℝ) : ℂ) * (E - O) := by simp only [E₁]; ring
    have h2 : Y₁ - O = ((R₀ / dist Y O : ℝ) : ℂ) * (Y - O) := by simp only [Y₁]; ring
    have h3 : E₁ - Y₁ = ((-t₂ / t₁ : ℝ) : ℂ) * (Y - O) := by
      have ht₁c : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁0
      push_cast; field_simp [ht₁c]
      have h1' : (E₁ - Y₁) * (t₁ : ℂ) = -(t₂ : ℂ) * (Y - O) := by
        rw [show (E₁ - Y₁) * (t₁ : ℂ) = -((t₁ : ℂ) * (Y₁ - E₁)) by ring, ← ht₁, ht₂]; ring
      linear_combination h1'
    rw [parallel_iff_exists_smul hOY]
    refine ⟨(dist E O / R₀) * (R₀ / dist Y O - t₂ / t₁), ?_⟩
    have hR₀c : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀.ne'
    have hdEc : (dist E O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdE_pos.ne'
    have hdYc : (dist Y O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdY_pos.ne'
    have h4 : E₁ - O = (Y₁ - O) + (E₁ - Y₁) := by ring
    rw [h1, h2, h3] at h4
    push_cast at h4 ⊢; field_simp [hR₀c, hdEc, hdYc] at h4 ⊢; linear_combination h4
  let Z : ℂ := O + ((dist E O / dist Y O : ℝ) : ℂ) * (Y - O)
  have hZ_OY : OnLine O Y Z := ⟨dist E O / dist Y O, rfl⟩
  have hZ_ER : OnLine E R Z := by
    obtain ⟨t, ht⟩ := (parallel_iff_exists_smul hE₁Y₁).mp hpar_ER
    have ht0 : t ≠ 0 := by
      intro h0; apply hRE_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht
      exact sub_eq_zero.mp ht
    refine ⟨(dist E O / R₀) / t, ?_⟩
    have hR₀c : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀.ne'
    have hdEc : (dist E O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdE_pos.ne'
    have hdYc : (dist Y O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdY_pos.ne'
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    rw [ht]; simp only [Z, E₁, Y₁]
    push_cast; field_simp [hR₀c, hdEc, hdYc, htc]; ring
  exact StraightedgeConstructible.line_line hE hRc hO hY hRE_ne.symm hOY hnp_ER_OY hZ_ER hZ_OY

/-- Transferring the length `dist C D` onto the ray from `O₁` through `X`. -/
private lemma straightedge_transfer_length {S : Set ℂ} {O : ℂ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (B_basis : FixedCircleBasis S O R₀) {O₁ X C D : ℂ}
    (hO₁ : StraightedgeConstructible S O R₀ O₁) (hX : StraightedgeConstructible S O R₀ X)
    (hC : StraightedgeConstructible S O R₀ C) (hD : StraightedgeConstructible S O R₀ D)
    (hO₁X : O₁ ≠ X) (hCD : C ≠ D) :
    StraightedgeConstructible S O R₀
      (O₁ + ((dist C D / dist X O₁ : ℝ) : ℂ) * (X - O₁)) := by
  have hO : StraightedgeConstructible S O R₀ O := StraightedgeConstructible.center
  let E : ℂ := O + (D - C)
  let Y : ℂ := O + (X - O₁)
  have hE : StraightedgeConstructible S O R₀ E := straightedge_vadd hR₀ B_basis hC hD hO
  have hY : StraightedgeConstructible S O R₀ Y := straightedge_vadd hR₀ B_basis hO₁ hX hO
  have hOE : O ≠ E := fun h => hCD (by
    have : D - C = 0 := by simp only [E] at h; linear_combination -h
    exact (sub_eq_zero.mp this).symm)
  have hOY : O ≠ Y := fun h => hO₁X (by
    have : X - O₁ = 0 := by simp only [Y] at h; linear_combination -h
    exact (sub_eq_zero.mp this).symm)
  have hdE : dist E O = dist C D := by
    simp only [E, dist_eq_norm, add_sub_cancel_left]; rw [norm_sub_rev]
  have hdY : dist Y O = dist X O₁ := by
    simp only [Y, dist_eq_norm, add_sub_cancel_left]
  have hZ_at_O : StraightedgeConstructible S O R₀
      (O + ((dist E O / dist Y O : ℝ) : ℂ) * (Y - O)) := by
    by_cases hnp : ¬ Parallel O E O Y
    · exact straightedge_transfer_origin_noncollinear hR₀ B_basis hE hY hOE hOY hnp
    · rw [not_not] at hnp
      have hexW : ∃ W : ℂ, StraightedgeConstructible S O R₀ W ∧ O ≠ W ∧
          ¬ Parallel O E O W := by
        by_cases h1 : ¬ Parallel O E O B_basis.A₀
        · have hOA : O ≠ B_basis.A₀ := fun h => by
            have hd := B_basis.hA_dist; rw [← h, dist_self] at hd; linarith
          exact ⟨B_basis.A₀, B_basis.hA₀, hOA, h1⟩
        · have hOB : O ≠ B_basis.B₀ := fun h => by
            have hd := B_basis.hB_dist; rw [← h, dist_self] at hd; linarith
          refine ⟨B_basis.B₀, B_basis.hB₀, hOB, ?_⟩
          intro h2
          apply B_basis.hAB
          rw [not_not] at h1
          have hOA : O ≠ B_basis.A₀ := fun h => by
            have hd := B_basis.hA_dist; rw [← h, dist_self] at hd; linarith
          obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hOA).mp h1
          obtain ⟨t₂, ht₂⟩ := (parallel_iff_exists_smul hOB).mp h2
          have ht₁0 : t₁ ≠ 0 := by
            intro h0; apply hOE; rw [h0, Complex.ofReal_zero, zero_mul] at ht₁
            exact (sub_eq_zero.mp ht₁).symm
          rw [parallel_iff_exists_smul hOB]
          refine ⟨t₂ / t₁, ?_⟩
          have htc : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁0
          push_cast; field_simp [htc]; linear_combination ht₂ - ht₁
      obtain ⟨W, hW, hOW, hnp_EW⟩ := hexW
      have hnp_WY : ¬ Parallel O W O Y := by
        intro h
        apply hnp_EW
        obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hOY).mp hnp
        obtain ⟨t₂, ht₂⟩ := (parallel_iff_exists_smul hOY).mp h
        have ht₂0 : t₂ ≠ 0 := by
          intro h0; apply hOW; rw [h0, Complex.ofReal_zero, zero_mul] at ht₂
          exact (sub_eq_zero.mp ht₂).symm
        rw [parallel_iff_exists_smul hOW]
        refine ⟨t₁ / t₂, ?_⟩
        have htc : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₂0
        push_cast; field_simp [htc]; rw [ht₁, ht₂]; ring
      let Z₁ : ℂ := O + ((dist E O / dist W O : ℝ) : ℂ) * (W - O)
      have hZ₁ : StraightedgeConstructible S O R₀ Z₁ :=
        straightedge_transfer_origin_noncollinear hR₀ B_basis hE hW hOE hOW hnp_EW
      have hdW_pos : 0 < dist W O := dist_pos.mpr hOW.symm
      have hdE_pos : 0 < dist E O := dist_pos.mpr hOE.symm
      have hOZ₁ : O ≠ Z₁ := by
        intro h
        have h1 : ((dist E O / dist W O : ℝ) : ℂ) * (W - O) = 0 := by
          simp only [Z₁] at h; linear_combination -h
        rcases mul_eq_zero.mp h1 with h2 | h2
        · have := Complex.ofReal_eq_zero.mp h2
          exact (div_pos hdE_pos hdW_pos).ne' this
        · exact hOW (sub_eq_zero.mp h2).symm
      have hnp_Z₁Y : ¬ Parallel O Z₁ O Y := by
        intro h
        apply hnp_WY
        obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hOY).mp h
        rw [parallel_iff_exists_smul hOY]
        refine ⟨t₁ * (dist W O / dist E O), ?_⟩
        have hZ₁O : Z₁ - O = ((dist E O / dist W O : ℝ) : ℂ) * (W - O) := by simp only [Z₁]; ring
        have h1 : Z₁ - O = (t₁ : ℂ) * (Y - O) := ht₁
        have hdEc : (dist E O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdE_pos.ne'
        have hdWc : (dist W O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdW_pos.ne'
        rw [hZ₁O] at h1
        push_cast at h1 ⊢; field_simp [hdEc, hdWc] at h1 ⊢; linear_combination h1
      have hZ₂ := straightedge_transfer_origin_noncollinear hR₀ B_basis hZ₁ hY hOZ₁ hOY hnp_Z₁Y
      have hdZ₁ : dist Z₁ O = dist E O := by
        rw [dist_eq_norm]
        simp only [Z₁, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_pos hdE_pos hdW_pos).le]
        rw [← dist_eq_norm]
        field_simp [hdW_pos.ne']
      rwa [hdZ₁] at hZ₂
  have hres := straightedge_vadd hR₀ B_basis hO hZ_at_O hO₁
  have heq : O₁ + ((O + ((dist E O / dist Y O : ℝ) : ℂ) * (Y - O)) - O) =
      O₁ + ((dist C D / dist X O₁ : ℝ) : ℂ) * (X - O₁) := by
    simp only [Y, add_sub_cancel_left, hdE, hdY]
  rwa [heq] at hres

/-- Homothety centered at `O` with ratio `dist X₂ O / dist X₁ O`. -/
private lemma straightedge_homothety {S : Set ℂ} {O : ℂ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (B_basis : FixedCircleBasis S O R₀) {X₁ X₂ P : ℂ}
    (hX₁ : StraightedgeConstructible S O R₀ X₁) (hX₂ : StraightedgeConstructible S O R₀ X₂)
    (hP : StraightedgeConstructible S O R₀ P) (hOX₁ : O ≠ X₁) (hOX₂ : O ≠ X₂) :
    StraightedgeConstructible S O R₀
      (O + ((dist X₂ O / dist X₁ O : ℝ) : ℂ) * (P - O)) := by
  have hO : StraightedgeConstructible S O R₀ O := StraightedgeConstructible.center
  by_cases hOP : O = P
  · rw [← hOP, sub_self, mul_zero, add_zero]; exact hO
  · have hexW : ∃ W : ℂ, StraightedgeConstructible S O R₀ W ∧ O ≠ W ∧
        ¬ Parallel O P O W := by
      by_cases h1 : ¬ Parallel O P O B_basis.A₀
      · have hOA : O ≠ B_basis.A₀ := fun h => by
          have hd := B_basis.hA_dist; rw [← h, dist_self] at hd; linarith
        exact ⟨B_basis.A₀, B_basis.hA₀, hOA, h1⟩
      · have hOB : O ≠ B_basis.B₀ := fun h => by
          have hd := B_basis.hB_dist; rw [← h, dist_self] at hd; linarith
        refine ⟨B_basis.B₀, B_basis.hB₀, hOB, ?_⟩
        intro h2
        apply B_basis.hAB
        rw [not_not] at h1
        have hOA : O ≠ B_basis.A₀ := fun h => by
          have hd := B_basis.hA_dist; rw [← h, dist_self] at hd; linarith
        obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hOA).mp h1
        obtain ⟨t₂, ht₂⟩ := (parallel_iff_exists_smul hOB).mp h2
        have ht₁0 : t₁ ≠ 0 := by
          intro h0; apply hOP; rw [h0, Complex.ofReal_zero, zero_mul] at ht₁
          exact (sub_eq_zero.mp ht₁).symm
        rw [parallel_iff_exists_smul hOB]
        refine ⟨t₂ / t₁, ?_⟩
        have htc : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁0
        push_cast; field_simp [htc]; linear_combination ht₂ - ht₁
    obtain ⟨W, hW, hOW, hnp_PW⟩ := hexW
    let E₁ : ℂ := O + ((dist X₁ O / dist W O : ℝ) : ℂ) * (W - O)
    let E₂ : ℂ := O + ((dist X₂ O / dist W O : ℝ) : ℂ) * (W - O)
    have hE₁ : StraightedgeConstructible S O R₀ E₁ := by
      simpa only [dist_comm O X₁] using
        straightedge_transfer_length hR₀ B_basis hO hW hO hX₁ hOW hOX₁
    have hE₂ : StraightedgeConstructible S O R₀ E₂ := by
      simpa only [dist_comm O X₂] using
        straightedge_transfer_length hR₀ B_basis hO hW hO hX₂ hOW hOX₂
    have hd₁_pos : 0 < dist X₁ O := dist_pos.mpr hOX₁.symm
    have hd₂_pos : 0 < dist X₂ O := dist_pos.mpr hOX₂.symm
    have hdW_pos : 0 < dist W O := dist_pos.mpr hOW.symm
    have hdWc : (dist W O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdW_pos.ne'
    have hE₁P : E₁ ≠ P := by
      intro h
      apply hnp_PW
      rw [parallel_iff_exists_smul hOW]
      refine ⟨dist X₁ O / dist W O, ?_⟩
      rw [← h]; simp only [E₁]; ring
    obtain ⟨R, hRc, hRE₂_ne, hpar_E₂R⟩ := straightedge_parallel hR₀ B_basis hE₁ hP hE₂ hE₁P
    have hnp_E₂R_OP : ¬ Parallel E₂ R O P := by
      intro h
      apply hnp_PW
      obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hE₁P).mp hpar_E₂R
      obtain ⟨t₂, ht₂⟩ := (parallel_iff_exists_smul hOP).mp h
      have ht₁0 : t₁ ≠ 0 := by
        intro h0; apply hRE₂_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht₁
        exact sub_eq_zero.mp ht₁
      have h1 : (t₁ : ℂ) * (P - E₁) = (t₂ : ℂ) * (P - O) := by rw [← ht₁, ht₂]
      have hE₁O : E₁ - O = ((dist X₁ O / dist W O : ℝ) : ℂ) * (W - O) := by simp only [E₁]; ring
      have h2 : ((t₁ - t₂ : ℝ) : ℂ) * (P - O) = (t₁ : ℂ) * (E₁ - O) := by
        push_cast; linear_combination h1
      have ht₁₂ : t₁ - t₂ ≠ 0 := by
        intro h0
        rw [h0, Complex.ofReal_zero, zero_mul] at h2
        rcases mul_eq_zero.mp h2.symm with h3 | h3
        · exact ht₁0 (Complex.ofReal_eq_zero.mp h3)
        · rw [hE₁O] at h3
          rcases mul_eq_zero.mp h3 with h4 | h4
          · have := Complex.ofReal_eq_zero.mp h4
            exact (div_pos hd₁_pos hdW_pos).ne' this
          · exact hOW (sub_eq_zero.mp h4).symm
      rw [parallel_iff_exists_smul hOW]
      refine ⟨(t₁ / (t₁ - t₂)) * (dist X₁ O / dist W O), ?_⟩
      have ht₁₂c : ((t₁ - t₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁₂
      rw [hE₁O] at h2
      push_cast at ht₁₂c h2 ⊢; field_simp [ht₁₂c, hdWc] at h2 ⊢; linear_combination h2
    let Z : ℂ := O + ((dist X₂ O / dist X₁ O : ℝ) : ℂ) * (P - O)
    have hZ_OP : OnLine O P Z := ⟨dist X₂ O / dist X₁ O, rfl⟩
    have hZ_E₂R : OnLine E₂ R Z := by
      obtain ⟨t, ht⟩ := (parallel_iff_exists_smul hE₁P).mp hpar_E₂R
      have ht0 : t ≠ 0 := by
        intro h0; apply hRE₂_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht
        exact sub_eq_zero.mp ht
      refine ⟨(dist X₂ O / dist X₁ O) / t, ?_⟩
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have hd₁c : (dist X₁ O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₁_pos.ne'
      have hR : R = E₂ + (t : ℂ) * (P - E₁) := by linear_combination ht
      rw [hR]; simp only [Z, E₂, E₁]
      push_cast; field_simp [htc, hd₁c, hdWc]; ring
    exact StraightedgeConstructible.line_line hE₂ hRc hO hP hRE₂_ne.symm hOP hnp_E₂R_OP hZ_E₂R hZ_OP

/-- Line-circle intersection using the fixed circle `C₀`. -/
private lemma straightedge_line_circle {S : Set ℂ} {O : ℂ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (B_basis : FixedCircleBasis S O R₀) {A B O' C D z : ℂ}
    (hA : StraightedgeConstructible S O R₀ A) (hB : StraightedgeConstructible S O R₀ B)
    (hO' : StraightedgeConstructible S O R₀ O') (hC : StraightedgeConstructible S O R₀ C)
    (hD : StraightedgeConstructible S O R₀ D)
    (hAB : A ≠ B) (hCD : C ≠ D) (hz_on : OnLine A B z) (hz_dist : dist z O' = dist C D) :
    StraightedgeConstructible S O R₀ z := by
  have hO : StraightedgeConstructible S O R₀ O := StraightedgeConstructible.center
  let A_t : ℂ := O + (A - O')
  let B_t : ℂ := O + (B - O')
  let z_t : ℂ := O + (z - O')
  have hA_t : StraightedgeConstructible S O R₀ A_t := straightedge_vadd hR₀ B_basis hO' hA hO
  have hB_t : StraightedgeConstructible S O R₀ B_t := straightedge_vadd hR₀ B_basis hO' hB hO
  have hAB_t : A_t ≠ B_t := fun h => hAB (by simp only [A_t, B_t] at h; linear_combination h)
  have hOA₀ : O ≠ B_basis.A₀ := fun h => by
    have hd := B_basis.hA_dist; rw [← h, dist_self] at hd; linarith
  let E : ℂ := O + ((dist C D / dist B_basis.A₀ O : ℝ) : ℂ) * (B_basis.A₀ - O)
  have hE : StraightedgeConstructible S O R₀ E :=
    straightedge_transfer_length hR₀ B_basis hO B_basis.hA₀ hC hD hOA₀ hCD
  have hOE : O ≠ E := fun h => hCD (by
    have h1 : ((dist C D / dist B_basis.A₀ O : ℝ) : ℂ) * (B_basis.A₀ - O) = 0 := by
      simp only [E] at h; linear_combination -h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have h3 := Complex.ofReal_eq_zero.mp h2
      have h4 : dist C D = 0 := by
        rcases div_eq_zero_iff.mp h3 with h5 | h5
        · exact h5
        · exfalso; rw [B_basis.hA_dist] at h5; linarith
      exact dist_eq_zero.mp h4
    · exact (hOA₀ (sub_eq_zero.mp h2).symm).elim)
  have hdE : dist E O = dist C D := by
    rw [dist_eq_norm]
    have hdA₀_pos : 0 < dist B_basis.A₀ O := dist_pos.mpr hOA₀.symm
    simp only [E, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos (dist_pos.mpr hCD) hdA₀_pos).le]
    rw [← dist_eq_norm]
    field_simp [hdA₀_pos.ne']
  let A' : ℂ := O + ((dist B_basis.A₀ O / dist E O : ℝ) : ℂ) * (A_t - O)
  let B' : ℂ := O + ((dist B_basis.A₀ O / dist E O : ℝ) : ℂ) * (B_t - O)
  let z' : ℂ := O + ((dist B_basis.A₀ O / dist E O : ℝ) : ℂ) * (z_t - O)
  have hA' : StraightedgeConstructible S O R₀ A' :=
    straightedge_homothety hR₀ B_basis hE B_basis.hA₀ hA_t hOE hOA₀
  have hB' : StraightedgeConstructible S O R₀ B' :=
    straightedge_homothety hR₀ B_basis hE B_basis.hA₀ hB_t hOE hOA₀
  have hd_pos : 0 < dist B_basis.A₀ O := dist_pos.mpr hOA₀.symm
  have hdE_pos : 0 < dist E O := dist_pos.mpr hOE.symm
  have hA'B' : A' ≠ B' := by
    intro h
    apply hAB_t
    have h1 : ((dist B_basis.A₀ O / dist E O : ℝ) : ℂ) * (A_t - B_t) = 0 := by
      simp only [A', B'] at h; linear_combination h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (Complex.ofReal_eq_zero.mp h2) (div_pos hd_pos hdE_pos).ne'
    · exact sub_eq_zero.mp h2
  have hz'_on : OnLine A' B' z' := by
    obtain ⟨t, ht⟩ := hz_on
    refine ⟨t, ?_⟩
    simp only [z', A', B', z_t, A_t, B_t]
    rw [ht]; push_cast; ring
  have hz'_dist : dist z' O = R₀ := by
    rw [dist_eq_norm]
    simp only [z', z_t, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hd_pos hdE_pos).le]
    rw [← dist_eq_norm, hdE, hz_dist, B_basis.hA_dist]
    field_simp [(dist_pos.mpr hCD).ne']
  have hz'c : StraightedgeConstructible S O R₀ z' :=
    StraightedgeConstructible.line_fixed_circle hA' hB' hA'B' hz'_on hz'_dist
  have hz_tc : StraightedgeConstructible S O R₀ z_t := by
    have h1 := straightedge_homothety hR₀ B_basis B_basis.hA₀ hE hz'c hOA₀ hOE
    have heq : O + ((dist E O / dist B_basis.A₀ O : ℝ) : ℂ) * (z' - O) = z_t := by
      simp only [z']
      have hdc : (dist B_basis.A₀ O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      have hdEc : (dist E O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdE_pos.ne'
      push_cast; field_simp [hdc, hdEc]; ring
    rwa [heq] at h1
  have hz_res := straightedge_vadd hR₀ B_basis hO hO' hz_tc
  have heq : z_t + (O' - O) = z := by simp only [z_t]; ring
  rwa [heq] at hz_res

/-- Constructing `O₁ + ((dist A₁ B₁ * dist A₂ B₂ / dist A₃ B₃) / dist X O₁) * (X - O₁)`. -/
private lemma straightedge_mul_div {S : Set ℂ} {O : ℂ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (B_basis : FixedCircleBasis S O R₀) {A₁ B₁ A₂ B₂ A₃ B₃ O₁ X : ℂ}
    (hA₁ : StraightedgeConstructible S O R₀ A₁) (hB₁ : StraightedgeConstructible S O R₀ B₁)
    (hA₂ : StraightedgeConstructible S O R₀ A₂) (hB₂ : StraightedgeConstructible S O R₀ B₂)
    (hA₃ : StraightedgeConstructible S O R₀ A₃) (hB₃ : StraightedgeConstructible S O R₀ B₃)
    (hO₁ : StraightedgeConstructible S O R₀ O₁) (hX : StraightedgeConstructible S O R₀ X)
    (h₁ : A₁ ≠ B₁) (h₂ : A₂ ≠ B₂) (h₃ : A₃ ≠ B₃) (hOX : O₁ ≠ X) :
    StraightedgeConstructible S O R₀
      (O₁ + (((dist A₁ B₁ * dist A₂ B₂ / dist A₃ B₃) / dist X O₁ : ℝ) : ℂ) * (X - O₁)) := by
  have hO : StraightedgeConstructible S O R₀ O := StraightedgeConstructible.center
  let W := B_basis.A₀
  let Y := B_basis.B₀
  have hOW : O ≠ W := fun h => by
    dsimp only [W] at h
    have hd := B_basis.hA_dist; rw [← h, dist_self] at hd; linarith
  have hOY : O ≠ Y := fun h => by
    dsimp only [Y] at h
    have hd := B_basis.hB_dist; rw [← h, dist_self] at hd; linarith
  have ha_pos : 0 < dist A₁ B₁ := dist_pos.mpr h₁
  have hb_pos : 0 < dist A₂ B₂ := dist_pos.mpr h₂
  have hc_pos : 0 < dist A₃ B₃ := dist_pos.mpr h₃
  have hW_pos : 0 < dist W O := dist_pos.mpr hOW.symm
  have hY_pos : 0 < dist Y O := dist_pos.mpr hOY.symm
  let P : ℂ := O + ((dist A₃ B₃ / dist W O : ℝ) : ℂ) * (W - O)
  let Q : ℂ := O + ((dist A₁ B₁ / dist W O : ℝ) : ℂ) * (W - O)
  let S' : ℂ := O + ((dist A₂ B₂ / dist Y O : ℝ) : ℂ) * (Y - O)
  have hPc : StraightedgeConstructible S O R₀ P :=
    straightedge_transfer_length hR₀ B_basis hO B_basis.hA₀ hA₃ hB₃ hOW h₃
  have hQc : StraightedgeConstructible S O R₀ Q :=
    straightedge_transfer_length hR₀ B_basis hO B_basis.hA₀ hA₁ hB₁ hOW h₁
  have hSc : StraightedgeConstructible S O R₀ S' :=
    straightedge_transfer_length hR₀ B_basis hO B_basis.hB₀ hA₂ hB₂ hOY h₂
  have hPS' : P ≠ S' := by
    intro h
    apply B_basis.hAB
    rw [parallel_iff_exists_smul hOY]
    refine ⟨dist A₂ B₂ / dist Y O * (dist W O / dist A₃ B₃), ?_⟩
    have h1 : ((dist A₃ B₃ / dist W O : ℝ) : ℂ) * (W - O) =
        ((dist A₂ B₂ / dist Y O : ℝ) : ℂ) * (Y - O) := by
      have : P - O = S' - O := by rw [h]
      simpa only [P, S', add_sub_cancel_left] using this
    have hac : (dist A₃ B₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hWc : (dist W O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW_pos.ne'
    have hYc : (dist Y O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
    push_cast at h1 ⊢; field_simp [hac, hWc, hYc] at h1 ⊢; linear_combination h1
  obtain ⟨R, hRc, hRQ_ne, hpar_QR⟩ := straightedge_parallel hR₀ B_basis hPc hSc hQc hPS'
  have hnp_QR_OY : ¬ Parallel Q R O Y := by
    intro h
    apply B_basis.hAB
    obtain ⟨t₁, ht₁⟩ := (parallel_iff_exists_smul hPS').mp hpar_QR
    obtain ⟨t₂, ht₂⟩ := (parallel_iff_exists_smul hOY).mp h
    have ht₁0 : t₁ ≠ 0 := by
      intro h0; apply hRQ_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht₁
      exact sub_eq_zero.mp ht₁
    have h1 : (t₁ : ℂ) * (S' - P) = (t₂ : ℂ) * (Y - O) := by rw [← ht₁, ht₂]
    have h2 : S' - P = ((dist A₂ B₂ / dist Y O : ℝ) : ℂ) * (Y - O) -
        ((dist A₃ B₃ / dist W O : ℝ) : ℂ) * (W - O) := by simp only [P, S']; ring
    rw [h2] at h1
    rw [parallel_iff_exists_smul hOY]
    refine ⟨(dist W O / dist A₃ B₃) * (dist A₂ B₂ / dist Y O - t₂ / t₁), ?_⟩
    have htc : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁0
    have hcc : (dist A₃ B₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hWc : (dist W O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW_pos.ne'
    have hYc : (dist Y O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
    push_cast at h1 ⊢; field_simp [htc, hcc, hWc, hYc] at h1 ⊢; linear_combination -h1
  let T : ℂ := O + (((dist A₁ B₁ * dist A₂ B₂ / dist A₃ B₃) / dist Y O : ℝ) : ℂ) * (Y - O)
  have hT_OY : OnLine O Y T := ⟨(dist A₁ B₁ * dist A₂ B₂ / dist A₃ B₃) / dist Y O, rfl⟩
  have hT_QR : OnLine Q R T := by
    obtain ⟨t, ht⟩ := (parallel_iff_exists_smul hPS').mp hpar_QR
    have ht0 : t ≠ 0 := by
      intro h0; apply hRQ_ne; rw [h0, Complex.ofReal_zero, zero_mul] at ht
      exact sub_eq_zero.mp ht
    refine ⟨(dist A₁ B₁ / dist A₃ B₃) / t, ?_⟩
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have hcc : (dist A₃ B₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hWc : (dist W O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW_pos.ne'
    have hYc : (dist Y O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
    have hR : R = Q + (t : ℂ) * (S' - P) := by linear_combination ht
    rw [hR]; simp only [T, Q, S', P]
    push_cast; field_simp [htc, hcc, hWc, hYc]; ring
  have hTc : StraightedgeConstructible S O R₀ T :=
    StraightedgeConstructible.line_line hQc hRc hO B_basis.hB₀ hRQ_ne.symm hOY hnp_QR_OY hT_QR hT_OY
  have hdT : dist T O = dist A₁ B₁ * dist A₂ B₂ / dist A₃ B₃ := by
    rw [dist_eq_norm]
    have hnonneg : 0 ≤ (dist A₁ B₁ * dist A₂ B₂ / dist A₃ B₃) / dist Y O :=
      div_nonneg (div_nonneg (mul_nonneg ha_pos.le hb_pos.le) hc_pos.le) hY_pos.le
    simp only [T, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    rw [← dist_eq_norm]
    field_simp [hY_pos.ne']
  have hres := straightedge_transfer_length hR₀ B_basis hO₁ hX hO hTc hOX (fun h => by
    have h1 : dist T O = 0 := by rw [← h, dist_self]
    rw [hdT] at h1
    exact (div_pos (mul_pos ha_pos hb_pos) hc_pos).ne' h1)
  have heq : dist O T = dist A₁ B₁ * dist A₂ B₂ / dist A₃ B₃ := by rw [dist_comm, hdT]
  rwa [heq] at hres

/-- Circle-circle intersection using the fixed circle `C₀`. -/
private lemma straightedge_circle_circle {S : Set ℂ} {O : ℂ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (B_basis : FixedCircleBasis S O R₀) {O₁ B₁ C₁ O₂ B₂ C₂ z : ℂ}
    (hO₁ : StraightedgeConstructible S O R₀ O₁) (hB₁ : StraightedgeConstructible S O R₀ B₁)
    (hC₁ : StraightedgeConstructible S O R₀ C₁) (hO₂ : StraightedgeConstructible S O R₀ O₂)
    (hB₂ : StraightedgeConstructible S O R₀ B₂) (hC₂ : StraightedgeConstructible S O R₀ C₂)
    (hO₁O₂ : O₁ ≠ O₂) (h₁ : B₁ ≠ C₁) (h₂ : B₂ ≠ C₂)
    (hz₁ : dist z O₁ = dist B₁ C₁) (hz₂ : dist z O₂ = dist B₂ C₂) :
    StraightedgeConstructible S O R₀ z := by
  let d := dist O₁ O₂
  let R₁ := dist B₁ C₁
  let R₂ := dist B₂ C₂
  have hd_pos : 0 < d := dist_pos.mpr hO₁O₂
  have hR₁_pos : 0 < R₁ := dist_pos.mpr h₁
  have hR₂_pos : 0 < R₂ := dist_pos.mpr h₂
  have hd_comm : dist O₂ O₁ = d := dist_comm O₂ O₁
  let M : ℂ := (O₁ + O₂) / 2
  let T₁ : ℂ := O₁ + (((R₁ * R₁ / d) / d : ℝ) : ℂ) * (O₂ - O₁)
  let T₂ : ℂ := O₁ + (((R₂ * R₂ / d) / d : ℝ) : ℂ) * (O₂ - O₁)
  have hMc : StraightedgeConstructible S O R₀ M := straightedge_midpoint hR₀ B_basis hO₁ hO₂ hO₁O₂
  have hT₁c : StraightedgeConstructible S O R₀ T₁ := by
    simpa only [hd_comm] using
      straightedge_mul_div hR₀ B_basis hB₁ hC₁ hB₁ hC₁ hO₁ hO₂ hO₁ hO₂ h₁ h₁ hO₁O₂ hO₁O₂
  have hT₂c : StraightedgeConstructible S O R₀ T₂ := by
    simpa only [hd_comm] using
      straightedge_mul_div hR₀ B_basis hB₂ hC₂ hB₂ hC₂ hO₁ hO₂ hO₁ hO₂ h₂ h₂ hO₁O₂ hO₁O₂
  have hO₁T₁ : O₁ ≠ T₁ := by
    intro h
    have h1 : (((R₁ * R₁ / d) / d : ℝ) : ℂ) * (O₂ - O₁) = 0 := by
      simp only [T₁] at h; linear_combination -h
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact (div_pos (div_pos (mul_pos hR₁_pos hR₁_pos) hd_pos) hd_pos).ne'
        (Complex.ofReal_eq_zero.mp h3)
    · exact hO₁O₂ (sub_eq_zero.mp h3).symm
  have hO₁T₂ : O₁ ≠ T₂ := by
    intro h
    have h1 : (((R₂ * R₂ / d) / d : ℝ) : ℂ) * (O₂ - O₁) = 0 := by
      simp only [T₂] at h; linear_combination -h
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact (div_pos (div_pos (mul_pos hR₂_pos hR₂_pos) hd_pos) hd_pos).ne'
        (Complex.ofReal_eq_zero.mp h3)
    · exact hO₁O₂ (sub_eq_zero.mp h3).symm
  let P₁ : ℂ := (O₁ + T₁) / 2
  let P₂ : ℂ := (O₁ + T₂) / 2
  have hP₁c : StraightedgeConstructible S O R₀ P₁ := straightedge_midpoint hR₀ B_basis hO₁ hT₁c hO₁T₁
  have hP₂c : StraightedgeConstructible S O R₀ P₂ := straightedge_midpoint hR₀ B_basis hO₁ hT₂c hO₁T₂
  let H : ℂ := M + (P₁ - P₂)
  have hHc : StraightedgeConstructible S O R₀ H := straightedge_vadd hR₀ B_basis hP₂c hP₁c hMc
  obtain ⟨H', hH'c, hHH', hperp⟩ := straightedge_perp hR₀ B_basis hO₁ hO₂ hHc hO₁O₂
  have hH_eq : H = O₁ + (((d ^ 2 + R₁ ^ 2 - R₂ ^ 2) / (2 * d ^ 2) : ℝ) : ℂ) * (O₂ - O₁) := by
    simp only [H, M, P₁, P₂, T₁, T₂]
    have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    push_cast; field_simp [hdc]; ring
  have hz_perp : ((z - H) * starRingEnd ℂ (O₂ - O₁)).re = 0 := by
    have h_add : ∀ a b : ℂ, Complex.normSq (a - b) =
        Complex.normSq a - 2 * (a * starRingEnd ℂ b).re + Complex.normSq b := by
      intro a b
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    have hzo₂ : Complex.normSq (z - O₂) =
        Complex.normSq (z - O₁) - 2 * ((z - O₁) * starRingEnd ℂ (O₂ - O₁)).re +
          Complex.normSq (O₂ - O₁) := by
      rw [show z - O₂ = (z - O₁) - (O₂ - O₁) by ring, h_add]
    have hns1 : Complex.normSq (z - O₁) = R₁ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, hz₁]
    have hns2 : Complex.normSq (z - O₂) = R₂ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, hz₂]
    have hnsd : Complex.normSq (O₂ - O₁) = d ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, dist_comm]
    have hdot1 : ((z - O₁) * starRingEnd ℂ (O₂ - O₁)).re = (d ^ 2 + R₁ ^ 2 - R₂ ^ 2) / 2 := by
      linarith
    have hdot2 : ((H - O₁) * starRingEnd ℂ (O₂ - O₁)).re = (d ^ 2 + R₁ ^ 2 - R₂ ^ 2) / 2 := by
      rw [hH_eq, add_sub_cancel_left]
      have : ((((d ^ 2 + R₁ ^ 2 - R₂ ^ 2) / (2 * d ^ 2) : ℝ) : ℂ) * (O₂ - O₁)) *
          starRingEnd ℂ (O₂ - O₁) =
          (((d ^ 2 + R₁ ^ 2 - R₂ ^ 2) / (2 * d ^ 2) : ℝ) : ℂ) *
            ((O₂ - O₁) * starRingEnd ℂ (O₂ - O₁)) := by ring
      rw [this, Complex.re_ofReal_mul, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
        ← dist_eq_norm, dist_comm]
      change ((d ^ 2 + R₁ ^ 2 - R₂ ^ 2) / (2 * d ^ 2)) * d ^ 2 = (d ^ 2 + R₁ ^ 2 - R₂ ^ 2) / 2
      field_simp [hd_pos.ne']
    rw [show z - H = (z - O₁) - (H - O₁) by ring, sub_mul, Complex.sub_re, hdot1, hdot2, sub_self]
  have hz_on : OnLine H H' z := by
    let v := z - H
    let w := H' - H
    let u := O₂ - O₁
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hHH'
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hO₁O₂.symm
    have hw_ns : Complex.normSq w ≠ 0 := (Complex.normSq_pos.mpr hw_ne).ne'
    let t : ℝ := (v * starRingEnd ℂ w).re / Complex.normSq w
    refine ⟨t, ?_⟩
    have h_diff_zero : v - (t : ℂ) * w = 0 := by
      let r := v - (t : ℂ) * w
      have hr_u : (r * starRingEnd ℂ u).re = 0 := by
        have : r * starRingEnd ℂ u =
            v * starRingEnd ℂ u - (t : ℂ) * (w * starRingEnd ℂ u) := by simp only [r]; ring
        rw [this, Complex.sub_re, Complex.re_ofReal_mul, hz_perp, hperp, mul_zero, sub_zero]
      have hr_w : (r * starRingEnd ℂ w).re = 0 := by
        have h1 : (w * starRingEnd ℂ w).re = Complex.normSq w := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
        have : r * starRingEnd ℂ w =
            v * starRingEnd ℂ w - (t : ℂ) * (w * starRingEnd ℂ w) := by simp only [r]; ring
        rw [this, Complex.sub_re, Complex.re_ofReal_mul, h1]
        simp only [t]; field_simp [hw_ns]; ring
      have h_ortho_zero : ∀ a b : ℂ, b ≠ 0 → (a * starRingEnd ℂ b).re = 0 →
          (a * starRingEnd ℂ u).re = 0 →
          (b * starRingEnd ℂ u).re = 0 → a = 0 := by
        intro a b hb hab hau hbu
        have h_det : (b.re * u.im - b.im * u.re) = 0 → False := by
          intro hdet
          apply hu_ne
          have hbu' : b.re * u.re + b.im * u.im = 0 := by
            simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
              using hbu
          have h_norm : (b.re ^ 2 + b.im ^ 2) * u.re = 0 := by
            linear_combination b.re * hbu' - b.im * hdet
          have h_norm2 : (b.re ^ 2 + b.im ^ 2) * u.im = 0 := by
            linear_combination b.im * hbu' + b.re * hdet
          have hb2 : b.re ^ 2 + b.im ^ 2 ≠ 0 := by
            intro h0
            apply hb
            apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> nlinarith
          exact Complex.ext ((mul_eq_zero.mp h_norm).resolve_left hb2)
            ((mul_eq_zero.mp h_norm2).resolve_left hb2)
        have hab' : a.re * b.re + a.im * b.im = 0 := by
          simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
            using hab
        have hau' : a.re * u.re + a.im * u.im = 0 := by
          simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
            using hau
        by_contra ha
        have hdet0 : b.re * u.im - b.im * u.re = 0 := by
          have ha_re : a.re * (b.re * u.im - b.im * u.re) = 0 := by
            linear_combination u.im * hab' - b.im * hau'
          have ha_im : a.im * (b.re * u.im - b.im * u.re) = 0 := by
            linear_combination -u.re * hab' + b.re * hau'
          by_contra hnz
          exact ha (Complex.ext ((mul_eq_zero.mp ha_re).resolve_right hnz)
            ((mul_eq_zero.mp ha_im).resolve_right hnz))
        exact h_det hdet0
      exact h_ortho_zero r w hw_ne hr_w hr_u hperp
    calc z = H + v := by simp only [v]; ring
      _ = H + (t : ℂ) * w := by rw [sub_eq_zero.mp h_diff_zero]
  exact straightedge_line_circle hR₀ B_basis hHc hH'c hO₁ hB₁ hC₁ hHH'.symm h₁ hz_on hz₁

/-- Every point constructible by straightedge and fixed circle is compass-and-straightedge
constructible, provided the center `O` and radius `R₀` are constructible. -/
public theorem straightedge_subset_constructible {S : Set ℂ} {O : ℂ} {R₀ : ℝ}
    (hR₀_pos : 0 < R₀) (hO : Constructible S O)
    (hR₀ : ∃ A B : ℂ, Constructible S A ∧ Constructible S B ∧ dist A B = R₀)
    {z : ℂ} (hz : StraightedgeConstructible S O R₀ z) : Constructible S z := by
  induction hz with
  | base h => exact Constructible.base h
  | center => exact hO
  | line_line _ _ _ _ hAB hCD hnp h1 h2 ih1 ih2 ih3 ih4 =>
    exact Constructible.line_line ih1 ih2 ih3 ih4 hAB hCD hnp h1 h2
  | line_fixed_circle _ _ hAB h1 h2 ih1 ih2 =>
    obtain ⟨U, V, hU, hV, hUV⟩ := hR₀
    have hUV_ne : U ≠ V := fun h => by rw [h, dist_self] at hUV; linarith
    exact Constructible.line_circle ih1 ih2 hO hU hV hAB hUV_ne h1 (h2.trans hUV.symm)

/-- Every compass-and-straightedge constructible point is constructible by straightedge alone
with the fixed circle `C₀ = {z | dist z O = R₀}`, given three non-collinear-with-`O` directions
constructible from `S` and `(C₀, O)`. -/
public theorem constructible_subset_straightedge {S : Set ℂ} {O : ℂ} {R₀ : ℝ}
    (hR₀ : 0 < R₀)
    (h_basis : ∃ P₁ P₂ P₃ : ℂ,
      StraightedgeConstructible S O R₀ P₁ ∧
      StraightedgeConstructible S O R₀ P₂ ∧
      StraightedgeConstructible S O R₀ P₃ ∧
      O ≠ P₁ ∧ O ≠ P₂ ∧ O ≠ P₃ ∧
      ¬ OnLine O P₁ P₂ ∧ ¬ OnLine O P₂ P₃ ∧ ¬ OnLine O P₃ P₁)
    {z : ℂ} (hz : Constructible S z) : StraightedgeConstructible S O R₀ z := by
  obtain ⟨P₁, P₂, P₃, hP₁, hP₂, hP₃, hO₁, hO₂, hO₃, h₁₂, h₂₃, h₃₁⟩ := h_basis
  obtain ⟨B_basis⟩ := exists_fixedCircleBasis hR₀ hP₁ hP₂ hP₃ hO₁ hO₂ hO₃ h₁₂ h₂₃ h₃₁
  induction hz with
  | base h => exact StraightedgeConstructible.base h
  | line_line _ _ _ _ hAB hCD hnp h1 h2 ih1 ih2 ih3 ih4 =>
    exact StraightedgeConstructible.line_line ih1 ih2 ih3 ih4 hAB hCD hnp h1 h2
  | line_circle _ _ _ _ _ hAB hCD h1 h2 ih1 ih2 ihO ihC ihD =>
    exact straightedge_line_circle hR₀ B_basis ih1 ih2 ihO ihC ihD hAB hCD h1 h2
  | circle_circle _ _ _ _ _ _ hO₁₂ h₁ h₂ hd₁ hd₂ ihO₁ ihB₁ ihC₁ ihO₂ ihB₂ ihC₂ =>
    exact straightedge_circle_circle hR₀ B_basis ihO₁ ihB₁ ihC₁ ihO₂ ihB₂ ihC₂ hO₁₂ h₁ h₂ hd₁ hd₂

/-- **Poncelet-Steiner theorem** (Q1186134): every compass-and-straightedge constructible point
can be constructed using a straightedge alone together with a single fixed circle of center `O`
and radius `R₀ > 0` (given `O`, `R₀`, and three non-collinear-with-`O` directions). -/
public theorem poncelet_steiner {S : Set ℂ} {O : ℂ} {R₀ : ℝ}
    (hR₀_pos : 0 < R₀)
    (hO : Constructible S O)
    (hR₀_len : ∃ A B : ℂ, Constructible S A ∧ Constructible S B ∧ dist A B = R₀)
    (h_basis : ∃ P₁ P₂ P₃ : ℂ,
      StraightedgeConstructible S O R₀ P₁ ∧
      StraightedgeConstructible S O R₀ P₂ ∧
      StraightedgeConstructible S O R₀ P₃ ∧
      O ≠ P₁ ∧ O ≠ P₂ ∧ O ≠ P₃ ∧
      ¬ OnLine O P₁ P₂ ∧ ¬ OnLine O P₂ P₃ ∧ ¬ OnLine O P₃ P₁)
    (z : ℂ) : Constructible S z ↔ StraightedgeConstructible S O R₀ z :=
  ⟨constructible_subset_straightedge hR₀_pos h_basis,
   straightedge_subset_constructible hR₀_pos hO hR₀_len⟩

end

end PonceletSteiner
