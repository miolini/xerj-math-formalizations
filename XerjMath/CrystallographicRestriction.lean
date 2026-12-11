module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crystallographic restriction theorem

This file proves the crystallographic restriction theorem (`Q3527223` in the Xerj Math observatory /
Mathlib 1000+ list) in both trigonometric (trace) form and matrix / lattice-automorphism form
in dimensions 2 and 3:

* `CrystallographicRestriction.two_mul_cos_two_pi_div_mem_int`: if `0 < k` and
  `2 * cos (2π / k) ∈ ℤ`, then `k ∈ {1, 2, 3, 4, 6}`.
* `CrystallographicRestriction.one_add_two_mul_cos_two_pi_div_mem_int`: if `0 < k` and
  `1 + 2 * cos (2π / k) ∈ ℤ`, then `k ∈ {1, 2, 3, 4, 6}` (the 3D rotation trace condition).
* `CrystallographicRestriction.crystallographic_restriction_2d`: every finite-order integer
  `2 × 2` matrix `A : Matrix (Fin 2) (Fin 2) ℤ` satisfies `orderOf A ∈ {1, 2, 3, 4, 6}`.
* `CrystallographicRestriction.crystallographic_restriction_3d`: every finite-order integer
  `3 × 3` matrix `A : Matrix (Fin 3) (Fin 3) ℤ` satisfies `orderOf A ∈ {1, 2, 3, 4, 6}`.
* `CrystallographicRestriction.crystallographic_restriction_gl2` and
  `CrystallographicRestriction.crystallographic_restriction_gl3`: the corresponding statements for
  finite-order elements of `GL (Fin 2) ℤ` and `GL (Fin 3) ℤ`.
-/

open Matrix Polynomial Real

namespace CrystallographicRestriction

/-! ### Helper lemmas for the trigonometric trace condition -/

private lemma cos_two_pi_div_eq_cases {k : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hcos : Real.cos (2 * Real.pi / (k : ℝ)) = Real.cos θ) :
    2 * Real.pi / (k : ℝ) = θ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmem : 2 * Real.pi / (k : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hk_pos]
    nlinarith [Real.pi_pos]
  exact Real.strictAntiOn_cos.injOn hmem hθ hcos

public section

/-- **2D trigonometric trace condition**: if `0 < k` and `2 * cos (2π / k)` is an integer,
then `k ∈ {1, 2, 3, 4, 6}`. -/
theorem two_mul_cos_two_pi_div_mem_int {k : ℕ} (hk : 0 < k)
    (hint : ∃ m : ℤ, 2 * Real.cos (2 * Real.pi / (k : ℝ)) = m) :
    k ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨m, hm⟩ := hint
  have hlo : (-2 : ℤ) ≤ m := by
    have : (-2 : ℝ) ≤ (m : ℝ) := by linarith [Real.neg_one_le_cos (2 * Real.pi / (k : ℝ))]
    exact_mod_cast this
  have hhi : m ≤ 2 := by
    have : (m : ℝ) ≤ 2 := by linarith [Real.cos_le_one (2 * Real.pi / (k : ℝ))]
    exact_mod_cast this
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  interval_cases m
  · have hcos : Real.cos (2 * Real.pi / (k : ℝ)) = Real.cos Real.pi := by
      rw [Real.cos_pi]; push_cast at hm; linarith
    have heq := cos_two_pi_div_eq_cases hk2 ⟨hpi.le, le_rfl⟩ hcos
    have hk_eq : (k : ℝ) = 2 := by
      rw [div_eq_iff hk_pos.ne'] at heq
      nlinarith
    have : k = 2 := by exact_mod_cast hk_eq
    subst this; decide
  · have hcos : Real.cos (2 * Real.pi / (k : ℝ)) = Real.cos (2 * Real.pi / 3) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      push_cast at hm; linarith
    have heq := cos_two_pi_div_eq_cases hk2 ⟨by positivity, by linarith⟩ hcos
    have hk_eq : (k : ℝ) = 3 := by
      rw [div_eq_div_iff hk_pos.ne' (by norm_num)] at heq
      nlinarith
    have : k = 3 := by exact_mod_cast hk_eq
    subst this; decide
  · have hcos : Real.cos (2 * Real.pi / (k : ℝ)) = Real.cos (Real.pi / 2) := by
      rw [Real.cos_pi_div_two]; push_cast at hm; linarith
    have heq := cos_two_pi_div_eq_cases hk2 ⟨by positivity, by linarith⟩ hcos
    have hk_eq : (k : ℝ) = 4 := by
      rw [div_eq_div_iff hk_pos.ne' (by norm_num)] at heq
      nlinarith
    have : k = 4 := by exact_mod_cast hk_eq
    subst this; decide
  · have hcos : Real.cos (2 * Real.pi / (k : ℝ)) = Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]; push_cast at hm; linarith
    have heq := cos_two_pi_div_eq_cases hk2 ⟨by positivity, by linarith⟩ hcos
    have hk_eq : (k : ℝ) = 6 := by
      rw [div_eq_div_iff hk_pos.ne' (by norm_num)] at heq
      nlinarith
    have : k = 6 := by exact_mod_cast hk_eq
    subst this; decide
  · have hcos : Real.cos (2 * Real.pi / (k : ℝ)) = Real.cos 0 := by
      rw [Real.cos_zero]; push_cast at hm; linarith
    have heq := cos_two_pi_div_eq_cases hk2 ⟨le_rfl, hpi.le⟩ hcos
    have : (0 : ℝ) < 2 * Real.pi / (k : ℝ) := by positivity
    linarith

/-- **3D trigonometric trace condition**: if `0 < k` and `1 + 2 * cos (2π / k)` is an integer,
then `k ∈ {1, 2, 3, 4, 6}`. -/
theorem one_add_two_mul_cos_two_pi_div_mem_int {k : ℕ} (hk : 0 < k)
    (hint : ∃ m : ℤ, 1 + 2 * Real.cos (2 * Real.pi / (k : ℝ)) = m) :
    k ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  obtain ⟨m, hm⟩ := hint
  refine two_mul_cos_two_pi_div_mem_int hk ⟨m - 1, ?_⟩
  push_cast
  linarith

end

/-! ### Helper lemmas for integer matrices of finite order -/

private lemma separable_X_pow_sub_one {k : ℕ} (hk : 0 < k) :
    Polynomial.Separable ((X : ℂ[X]) ^ k - 1) := by
  rw [Polynomial.Separable]
  have hder : Polynomial.derivative ((X : ℂ[X]) ^ k - 1) = C (k : ℂ) * X ^ (k - 1) := by
    simp [Polynomial.derivative_X_pow]
  rw [hder]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine ⟨-1, C ((k : ℂ)⁻¹) * X, ?_⟩
  have hpow : X * X ^ (k - 1) = (X : ℂ[X]) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  calc (-1 : ℂ[X]) * (X ^ k - 1) + C (k : ℂ)⁻¹ * X * (C (k : ℂ) * X ^ (k - 1))
      = -(X ^ k) + 1 + C ((k : ℂ)⁻¹ * (k : ℂ)) * (X * X ^ (k - 1)) := by
        rw [map_mul]; ring
    _ = -(X ^ k) + 1 + 1 * X ^ k := by rw [inv_mul_cancel₀ hk0, map_one, hpow]
    _ = 1 := by ring

private lemma dvd_X_pow_sub_one_of_separable {p : ℂ[X]} (hsep : p.Separable)
    {m : ℕ} (hroots : ∀ z : ℂ, p.IsRoot z → z ^ m = 1) :
    p ∣ (X : ℂ[X]) ^ m - 1 := by
  have hp0 : p ≠ 0 := hsep.ne_zero
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hfac := hsplit.eq_prod_roots
  rw [hfac]
  have hunit : IsUnit (C p.leadingCoeff) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0))
  rw [hunit.mul_left_dvd]
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hsep
  have hprod_eq : (Multiset.map (fun x => X - C x) p.roots).prod =
      ∏ a ∈ p.roots.toFinset, (X - C a) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  rw [hprod_eq]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro a ha b hb hab
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
  · intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0] at ha
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact sub_eq_zero.mpr (hroots a ha)

private lemma complex_pow_eq_one_of_roots {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {k : ℕ} (hk : 0 < k) (hAk : A ^ k = 1)
    {m : ℕ} (hroots : ∀ z : ℂ, (A.map (Int.castRingHom ℂ)).charpoly.IsRoot z → z ^ m = 1) :
    A ^ m = 1 := by
  let B : Matrix (Fin n) (Fin n) ℂ := A.map (Int.castRingHom ℂ)
  have hBk : B ^ k = 1 := by
    change (A.map (Int.castRingHom ℂ)) ^ k = 1
    rw [← RingHom.mapMatrix_apply, ← map_pow, hAk, map_one]
  have haeval_k : Polynomial.aeval B ((X : ℂ[X]) ^ k - 1) = 0 := by
    simp [hBk]
  have hdvd_k : minpoly ℂ B ∣ (X : ℂ[X]) ^ k - 1 := minpoly.dvd ℂ B haeval_k
  have hsep : (minpoly ℂ B).Separable :=
    (separable_X_pow_sub_one hk).of_dvd hdvd_k
  have hdvd_char : minpoly ℂ B ∣ B.charpoly :=
    minpoly.dvd ℂ B (Matrix.aeval_self_charpoly B)
  have hdvd_m : minpoly ℂ B ∣ (X : ℂ[X]) ^ m - 1 := by
    refine dvd_X_pow_sub_one_of_separable hsep fun z hz => hroots z ?_
    obtain ⟨q, hq⟩ := hdvd_char
    rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hz, zero_mul]
  have haeval_m : Polynomial.aeval B ((X : ℂ[X]) ^ m - 1) = 0 := by
    obtain ⟨q, hq⟩ := hdvd_m
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  have hBm : B ^ m = 1 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at haeval_m
    exact sub_eq_zero.mp haeval_m
  ext i j
  have hij := congr_fun (congr_fun hBm i) j
  have hpow : (B ^ m) i j = ((A ^ m) i j : ℂ) := by
    have : B ^ m = (A ^ m).map (Int.castRingHom ℂ) := by
      change (A.map (Int.castRingHom ℂ)) ^ m = (A ^ m).map (Int.castRingHom ℂ)
      rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
    rw [this, Matrix.map_apply, Int.coe_castRingHom]
  rw [hpow] at hij
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) i j = (((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℂ) := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1] at hij
  exact Int.cast_injective hij

private lemma charpoly_root_pow_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {k : ℕ} (hAk : A ^ k = 1) {z : ℂ}
    (hz : (A.map (Int.castRingHom ℂ)).charpoly.IsRoot z) :
    z ^ k = 1 := by
  let B : Matrix (Fin n) (Fin n) ℂ := A.map (Int.castRingHom ℂ)
  have hBk : B ^ k = 1 := by
    change (A.map (Int.castRingHom ℂ)) ^ k = 1
    rw [← RingHom.mapMatrix_apply, ← map_pow, hAk, map_one]
  have hdet : (Matrix.scalar (Fin n) z - B).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hz
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hBv : B.mulVec v = z • v := by
    have h1 : (Matrix.scalar (Fin n) z - B).mulVec v = z • v - B.mulVec v := by
      ext i
      simp [Matrix.sub_mulVec, Matrix.scalar_apply]
    rw [h1] at hv
    exact (sub_eq_zero.mp hv).symm
  have hpow : ∀ m : ℕ, (B ^ m).mulVec v = (z ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, mul_comm,
        ← pow_succ']
  have hkv := hpow k
  rw [hBk, Matrix.one_mulVec] at hkv
  have hsub : (z ^ k - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← hkv, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)

private lemma norm_eq_one_of_pow_eq_one {z : ℂ} {k : ℕ} (hk : 0 < k) (hz : z ^ k = 1) :
    ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ k = 1 := by
    rw [← norm_pow, hz, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖z‖ ^ k < 1 ^ k := pow_lt_pow_left₀ hlt (norm_nonneg z) hk.ne'
    rw [one_pow] at this
    linarith
  · have : 1 ^ k < ‖z‖ ^ k := pow_lt_pow_left₀ hgt zero_le_one hk.ne'
    rw [one_pow] at this
    linarith

private lemma quadratic_unit_roots_pow_four_or_six {l₁ l₂ : ℂ} {t d : ℤ}
    (hsum : l₁ + l₂ = (t : ℂ)) (hprod : l₁ * l₂ = (d : ℂ))
    (hd : d = 1 ∨ d = -1) (h1 : ‖l₁‖ = 1) (h2 : ‖l₂‖ = 1) :
    (l₁ ^ 4 = 1 ∧ l₂ ^ 4 = 1) ∨ (l₁ ^ 6 = 1 ∧ l₂ ^ 6 = 1) := by
  have hroot : ∀ z : ℂ, (z = l₁ ∨ z = l₂) → z ^ 2 = (t : ℂ) * z - (d : ℂ) := by
    rintro z (rfl | rfl) <;> linear_combination z * hsum - hprod
  have ht_abs : |(t : ℝ)| ≤ 2 := by
    have : ‖(t : ℂ)‖ ≤ 2 := by
      rw [← hsum]
      calc ‖l₁ + l₂‖ ≤ ‖l₁‖ + ‖l₂‖ := norm_add_le l₁ l₂
        _ = 2 := by rw [h1, h2]; norm_num
    simpa [Complex.norm_intCast] using this
  have ht_lo : (-2 : ℤ) ≤ t := by
    have : (-2 : ℝ) ≤ (t : ℝ) := by linarith [neg_abs_le (t : ℝ)]
    exact_mod_cast this
  have ht_hi : t ≤ 2 := by
    have : (t : ℝ) ≤ 2 := by linarith [le_abs_self (t : ℝ)]
    exact_mod_cast this
  rcases hd with rfl | rfl
  · interval_cases t
    · left
      have hsq : ∀ z : ℂ, (z = l₁ ∨ z = l₂) → z = -1 := fun z hz => by
        have h := hroot z hz
        push_cast at h
        have hfac : (z + 1) ^ 2 = 0 := by linear_combination h
        have := sq_eq_zero_iff.mp hfac
        linear_combination this
      rw [hsq l₁ (Or.inl rfl), hsq l₂ (Or.inr rfl)]
      norm_num
    · right
      have h3 : ∀ z : ℂ, (z = l₁ ∨ z = l₂) → z ^ 3 = 1 := fun z hz => by
        have h := hroot z hz
        push_cast at h
        linear_combination (z - 1) * h
      have h6 : ∀ z : ℂ, (z = l₁ ∨ z = l₂) → z ^ 6 = 1 := fun z hz => by
        rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3 z hz, one_pow]
      exact ⟨h6 l₁ (Or.inl rfl), h6 l₂ (Or.inr rfl)⟩
    · left
      have h4 : ∀ z : ℂ, (z = l₁ ∨ z = l₂) → z ^ 4 = 1 := fun z hz => by
        have h := hroot z hz
        push_cast at h
        linear_combination (z ^ 2 - 1) * h
      exact ⟨h4 l₁ (Or.inl rfl), h4 l₂ (Or.inr rfl)⟩
    · right
      have h3 : ∀ z : ℂ, (z = l₁ ∨ z = l₂) → z ^ 3 = -1 := fun z hz => by
        have h := hroot z hz
        push_cast at h
        linear_combination (z + 1) * h
      have h6 : ∀ z : ℂ, (z = l₁ ∨ z = l₂) → z ^ 6 = 1 := fun z hz => by
        rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3 z hz]; norm_num
      exact ⟨h6 l₁ (Or.inl rfl), h6 l₂ (Or.inr rfl)⟩
    · left
      have hsq : ∀ z : ℂ, (z = l₁ ∨ z = l₂) → z = 1 := fun z hz => by
        have h := hroot z hz
        push_cast at h
        have hfac : (z - 1) ^ 2 = 0 := by linear_combination h
        have := sq_eq_zero_iff.mp hfac
        linear_combination this
      rw [hsq l₁ (Or.inl rfl), hsq l₂ (Or.inr rfl)]
      norm_num
  · left
    have hconj : starRingEnd ℂ l₁ = l₁⁻¹ := by
      have hmul : l₁ * starRingEnd ℂ l₁ = 1 := by
        rw [Complex.mul_conj, ← Complex.sq_norm, h1]; norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    have hl₂ : l₂ = -l₁⁻¹ := by
      have hne : l₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; norm_num at h1
      push_cast at hprod
      rw [eq_neg_iff_add_eq_zero]
      have : l₁ * (l₂ + l₁⁻¹) = 0 := by
        rw [mul_add, hprod, mul_inv_cancel₀ hne]; ring
      exact (mul_eq_zero.mp this).resolve_left hne
    have him : l₁.im = 0 := by
      have hsum_im : (l₁ + l₂).im = 0 := by rw [hsum, Complex.intCast_im]
      rw [hl₂, ← hconj] at hsum_im
      simp only [Complex.add_im, Complex.neg_im, Complex.conj_im] at hsum_im
      linarith
    have hre_sq : l₁.re ^ 2 = 1 := by
      have : Complex.normSq l₁ = 1 := by rw [← Complex.sq_norm, h1]; norm_num
      rw [Complex.normSq_apply, him] at this
      nlinarith
    have hl₁_sq : l₁ ^ 2 = 1 := by
      apply Complex.ext
      · simp only [sq, Complex.mul_re, him, mul_zero, sub_zero, Complex.one_re]
        nlinarith
      · simp [sq, Complex.mul_im, him]
    have hl₂_sq : l₂ ^ 2 = 1 := by
      rw [hl₂, neg_sq, inv_pow, hl₁_sq, inv_one]
    exact ⟨by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hl₁_sq, one_pow],
      by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hl₂_sq, one_pow]⟩

private lemma det_eq_one_or_neg_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {k : ℕ} (hk : 0 < k) (hAk : A ^ k = 1) :
    A.det = 1 ∨ A.det = -1 := by
  have hpow : A.det ^ k = 1 := by
    rw [← Matrix.det_pow, hAk, Matrix.det_one]
  rw [← Nat.sub_add_cancel hk, pow_succ'] at hpow
  exact Int.eq_one_or_neg_one_of_mul_eq_one hpow

private lemma orderOf_mem_of_pow_four_or_six {M : Type*} [Monoid M] {a : M}
    (h : a ^ 4 = 1 ∨ a ^ 6 = 1) :
    orderOf a ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  rcases h with h4 | h6
  · have hdvd : orderOf a ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    have hle : orderOf a ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < orderOf a := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
    interval_cases h_ord : orderOf a
    · decide
    · decide
    · exfalso; norm_num at hdvd
    · decide
  · have hdvd : orderOf a ∣ 6 := orderOf_dvd_of_pow_eq_one h6
    have hle : orderOf a ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < orderOf a := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
    interval_cases h_ord : orderOf a
    · decide
    · decide
    · decide
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · decide

private lemma charpoly_fin2_eq (B : Matrix (Fin 2) (Fin 2) ℂ) :
    B.charpoly = X ^ 2 - C B.trace * X + C B.det := by
  have hdeg : B.charpoly.natDegree = 2 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hmonic : B.charpoly.Monic := Matrix.charpoly_monic B
  have h0 : B.charpoly.coeff 0 = B.det := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
    simp [Matrix.det_neg]
  have h1 : B.charpoly.coeff 1 = -B.trace := by
    have := Matrix.trace_eq_neg_charpoly_coeff B
    simp only [Fintype.card_fin] at this
    change B.trace = -B.charpoly.coeff 1 at this
    linear_combination this
  ext i
  match i with
  | 0 => simp [h0]
  | 1 => simp [h1]
  | 2 =>
    have h2 : B.charpoly.coeff 2 = 1 := by
      have hl : B.charpoly.coeff B.charpoly.natDegree = 1 := hmonic.leadingCoeff
      rwa [hdeg] at hl
    simp [h2]
  | i + 3 =>
    have hgt : B.charpoly.natDegree < i + 3 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

public section

/-- **Crystallographic restriction theorem (2D)**: every integer `2 × 2` matrix of finite order
has order in `{1, 2, 3, 4, 6}`. -/
theorem crystallographic_restriction_2d {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hfin : IsOfFinOrder A) :
    orderOf A ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  have hk : 0 < orderOf A := hfin.orderOf_pos
  have hAk : A ^ orderOf A = 1 := pow_orderOf_eq_one A
  have hd : A.det = 1 ∨ A.det = -1 := det_eq_one_or_neg_one hk hAk
  let B : Matrix (Fin 2) (Fin 2) ℂ := A.map (Int.castRingHom ℂ)
  have hchar : B.charpoly = X ^ 2 - C (A.trace : ℂ) * X + C (A.det : ℂ) := by
    rw [charpoly_fin2_eq]
    have htr : B.trace = (A.trace : ℂ) := by
      simp [B, Matrix.trace, Matrix.diag]
    have hdet : B.det = (A.det : ℂ) := by
      have := (Int.castRingHom ℂ).map_det A
      simpa [B] using this.symm
    rw [htr, hdet]
  have hsplit : B.charpoly.Splits := IsAlgClosed.splits B.charpoly
  have hcard : B.charpoly.roots.card = 2 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit]
    simp [Matrix.charpoly_natDegree_eq_dim]
  obtain ⟨l₁, l₂, hroots_eq⟩ := Multiset.card_eq_two.mp hcard
  have hfac : B.charpoly = (X - C l₁) * (X - C l₂) := by
    have h := hsplit.eq_prod_roots_of_monic (Matrix.charpoly_monic B)
    rw [hroots_eq] at h
    simpa [Multiset.prod_cons, mul_one] using h
  have hsum : l₁ + l₂ = (A.trace : ℂ) := by
    have h1' : ((X - C l₁) * (X - C l₂)).coeff 1 = -(l₁ + l₂) := by
      have : (X - C l₁) * (X - C l₂) = X ^ 2 - C (l₁ + l₂) * X + C (l₁ * l₂) := by
        simp only [map_add, map_mul]; ring
      rw [this]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    have h1'' : (X ^ 2 - C (A.trace : ℂ) * X + C (A.det : ℂ)).coeff 1 = -(A.trace : ℂ) := by
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    have hc := congr_arg (fun p : ℂ[X] => p.coeff 1) (hchar.symm.trans hfac)
    rw [h1'', h1'] at hc
    linear_combination hc
  have hprod : l₁ * l₂ = (A.det : ℂ) := by
    have h0' : ((X - C l₁) * (X - C l₂)).coeff 0 = l₁ * l₂ := by
      have : (X - C l₁) * (X - C l₂) = X ^ 2 - C (l₁ + l₂) * X + C (l₁ * l₂) := by
        simp only [map_add, map_mul]; ring
      rw [this]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    have h0'' : (X ^ 2 - C (A.trace : ℂ) * X + C (A.det : ℂ)).coeff 0 = (A.det : ℂ) := by
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    have hc := congr_arg (fun p : ℂ[X] => p.coeff 0) (hchar.symm.trans hfac)
    rw [h0'', h0'] at hc
    exact hc.symm
  have hroot1 : B.charpoly.IsRoot l₁ := by rw [hfac]; simp [Polynomial.IsRoot]
  have hroot2 : B.charpoly.IsRoot l₂ := by rw [hfac]; simp [Polynomial.IsRoot]
  have hn1 : ‖l₁‖ = 1 := norm_eq_one_of_pow_eq_one hk (charpoly_root_pow_eq_one hAk hroot1)
  have hn2 : ‖l₂‖ = 1 := norm_eq_one_of_pow_eq_one hk (charpoly_root_pow_eq_one hAk hroot2)
  have hpow46 := quadratic_unit_roots_pow_four_or_six hsum hprod hd hn1 hn2
  apply orderOf_mem_of_pow_four_or_six
  rcases hpow46 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · left
    refine complex_pow_eq_one_of_roots hk hAk fun z hz => ?_
    rw [hfac, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl <;> assumption
  · right
    refine complex_pow_eq_one_of_roots hk hAk fun z hz => ?_
    rw [hfac, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl <;> assumption

/-- **Crystallographic restriction theorem (3D)**: every integer `3 × 3` matrix of finite order
has order in `{1, 2, 3, 4, 6}`. -/
theorem crystallographic_restriction_3d {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hfin : IsOfFinOrder A) :
    orderOf A ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  have hk : 0 < orderOf A := hfin.orderOf_pos
  have hAk : A ^ orderOf A = 1 := pow_orderOf_eq_one A
  have hd : A.det = 1 ∨ A.det = -1 := det_eq_one_or_neg_one hk hAk
  let B : Matrix (Fin 3) (Fin 3) ℂ := A.map (Int.castRingHom ℂ)
  have hBchar : B.charpoly = A.charpoly.map (Int.castRingHom ℂ) := by
    have := Matrix.charpoly_map A (Int.castRingHom ℂ)
    simpa [B] using this
  have hsplit : B.charpoly.Splits := IsAlgClosed.splits B.charpoly
  have hcard : B.charpoly.roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit]
    simp [Matrix.charpoly_natDegree_eq_dim]
  obtain ⟨l₁, l₂, l₃, hroots_eq⟩ := Multiset.card_eq_three.mp hcard
  have hfac : B.charpoly = (X - C l₁) * (X - C l₂) * (X - C l₃) := by
    have h := hsplit.eq_prod_roots_of_monic (Matrix.charpoly_monic B)
    rw [hroots_eq] at h
    simpa [Multiset.prod_cons, mul_one, mul_assoc] using h
  have hroot1 : B.charpoly.IsRoot l₁ := by rw [hfac]; simp [Polynomial.IsRoot]
  have hroot2 : B.charpoly.IsRoot l₂ := by rw [hfac]; simp [Polynomial.IsRoot]
  have hroot3 : B.charpoly.IsRoot l₃ := by rw [hfac]; simp [Polynomial.IsRoot]
  have hn1 : ‖l₁‖ = 1 := norm_eq_one_of_pow_eq_one hk (charpoly_root_pow_eq_one hAk hroot1)
  have hn2 : ‖l₂‖ = 1 := norm_eq_one_of_pow_eq_one hk (charpoly_root_pow_eq_one hAk hroot2)
  have hn3 : ‖l₃‖ = 1 := norm_eq_one_of_pow_eq_one hk (charpoly_root_pow_eq_one hAk hroot3)
  have htr_eq : l₁ + l₂ + l₃ = (A.trace : ℂ) := by
    have h2 := congr_arg (fun p : ℂ[X] => p.coeff 2) hfac
    have htrB : B.charpoly.coeff 2 = -B.trace := by
      have := Matrix.trace_eq_neg_charpoly_coeff B
      simp only [Fintype.card_fin] at this
      change B.trace = -B.charpoly.coeff 2 at this
      linear_combination this
    have htrBA : B.trace = (A.trace : ℂ) := by simp [B, Matrix.trace, Matrix.diag]
    have hexp : ((X - C l₁) * (X - C l₂) * (X - C l₃)).coeff 2 = -(l₁ + l₂ + l₃) := by
      have : (X - C l₁) * (X - C l₂) * (X - C l₃) =
          X ^ 3 - C (l₁ + l₂ + l₃) * X ^ 2 +
          C (l₁ * l₂ + l₂ * l₃ + l₃ * l₁) * X - C (l₁ * l₂ * l₃) := by
        simp only [map_add, map_mul]; ring
      rw [this]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    rw [htrB, htrBA, hexp] at h2
    linear_combination h2
  have hdet_eq : l₁ * l₂ * l₃ = (A.det : ℂ) := by
    have h0 := congr_arg (fun p : ℂ[X] => p.coeff 0) hfac
    have hdetB : B.charpoly.coeff 0 = -B.det := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
      simp [Matrix.det_neg]
      ring
    have hdetBA : B.det = (A.det : ℂ) := by
      have := (Int.castRingHom ℂ).map_det A
      simpa [B] using this.symm
    have hexp : ((X - C l₁) * (X - C l₂) * (X - C l₃)).coeff 0 = -(l₁ * l₂ * l₃) := by
      have : (X - C l₁) * (X - C l₂) * (X - C l₃) =
          X ^ 3 - C (l₁ + l₂ + l₃) * X ^ 2 +
          C (l₁ * l₂ + l₂ * l₃ + l₃ * l₁) * X - C (l₁ * l₂ * l₃) := by
        simp only [map_add, map_mul]; ring
      rw [this]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    rw [hdetB, hdetBA, hexp] at h0
    linear_combination h0
  have hsum_real : (l₁ + l₂ + l₃).im = 0 := by rw [htr_eq, Complex.intCast_im]
  have hconj_root : ∀ z : ℂ, B.charpoly.IsRoot z → B.charpoly.IsRoot (starRingEnd ℂ z) := by
    intro z hz
    rw [hBchar, Polynomial.IsRoot.def, Polynomial.eval_map] at hz ⊢
    have hmap : Polynomial.eval₂ (Int.castRingHom ℂ) (starRingEnd ℂ z) A.charpoly =
        starRingEnd ℂ (Polynomial.eval₂ (Int.castRingHom ℂ) z A.charpoly) := by
      rw [Polynomial.hom_eval₂]
      congr 1
      ext n
      simp
    rw [hmap, hz, map_zero]
  have hexists_real : ∃ i ∈ ({l₁, l₂, l₃} : Finset ℂ), i = 1 ∨ i = -1 := by
    have hreal_pm : ∀ z : ℂ, ‖z‖ = 1 → starRingEnd ℂ z = z → z = 1 ∨ z = -1 := by
      intro z hzn hzc
      have him : z.im = 0 := by
        have := congr_arg Complex.im hzc
        simp only [Complex.conj_im] at this
        linarith
      have hre : z.re ^ 2 = 1 := by
        have : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hzn]; norm_num
        rw [Complex.normSq_apply, him] at this
        nlinarith
      rcases sq_eq_one_iff.mp hre with h1 | hm1
      · left; exact Complex.ext h1 (by simpa using him)
      · right; exact Complex.ext hm1 (by simpa using him)
    by_cases hc1 : starRingEnd ℂ l₁ = l₁
    · exact ⟨l₁, by simp, hreal_pm l₁ hn1 hc1⟩
    · by_cases hc2 : starRingEnd ℂ l₂ = l₂
      · exact ⟨l₂, by simp, hreal_pm l₂ hn2 hc2⟩
      · by_cases hc3 : starRingEnd ℂ l₃ = l₃
        · exact ⟨l₃, by simp, hreal_pm l₃ hn3 hc3⟩
        · exfalso
          have h1c := hconj_root l₁ hroot1
          have h2c := hconj_root l₂ hroot2
          have h3c := hconj_root l₃ hroot3
          rw [hfac, Polynomial.IsRoot.def] at h1c h2c h3c
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at h1c h2c h3c
          rcases h1c with (h11 | h12) | h13
          · exact hc1 h11
          · have him12 : l₂.im = -l₁.im := by
              have := congr_arg Complex.im h12; simpa using this.symm
            rcases h3c with (h31 | h32) | h33
            · have h3eq : l₃ = l₂ := by
                have := congr_arg (starRingEnd ℂ) h31
                simpa [h12] using this
              have him3 : l₃.im = -l₁.im := by rw [h3eq, him12]
              simp only [Complex.add_im] at hsum_real
              have him1 : l₁.im = 0 := by linarith
              exact hc1 (by apply Complex.ext <;> simp [him1])
            · have h3eq : l₃ = l₁ := by
                have := congr_arg (starRingEnd ℂ) h32
                have h12' : starRingEnd ℂ l₂ = l₁ := by
                  simpa using (congr_arg (starRingEnd ℂ) h12).symm
                simpa [h12'] using this
              have him3 : l₃.im = l₁.im := by rw [h3eq]
              simp only [Complex.add_im] at hsum_real
              have him1 : l₁.im = 0 := by linarith
              exact hc1 (by apply Complex.ext <;> simp [him1])
            · exact hc3 h33
          · have him13 : l₃.im = -l₁.im := by
              have := congr_arg Complex.im h13; simpa using this.symm
            rcases h2c with (h21 | h22) | h23
            · have h2eq : l₂ = l₃ := by
                have := congr_arg (starRingEnd ℂ) h21
                simpa [h13] using this
              have him2 : l₂.im = -l₁.im := by rw [h2eq, him13]
              simp only [Complex.add_im] at hsum_real
              have him1 : l₁.im = 0 := by linarith
              exact hc1 (by apply Complex.ext <;> simp [him1])
            · exact hc2 h22
            · have h2eq : l₂ = l₁ := by
                have := congr_arg (starRingEnd ℂ) h23
                have h13' : starRingEnd ℂ l₃ = l₁ := by
                  simpa using (congr_arg (starRingEnd ℂ) h13).symm
                simpa [h13'] using this
              have him2 : l₂.im = l₁.im := by rw [h2eq]
              simp only [Complex.add_im] at hsum_real
              have him1 : l₁.im = 0 := by linarith
              exact hc1 (by apply Complex.ext <;> simp [him1])
  have hfinish : ∀ (r μ₁ μ₂ : ℂ), (r = 1 ∨ r = -1) →
      ‖μ₁‖ = 1 → ‖μ₂‖ = 1 →
      r + μ₁ + μ₂ = (A.trace : ℂ) → r * μ₁ * μ₂ = (A.det : ℂ) →
      (∀ z : ℂ, B.charpoly.IsRoot z → z = r ∨ z = μ₁ ∨ z = μ₂) →
      orderOf A ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
    intro r μ₁ μ₂ hr hm1 hm2 hsum3 hprod3 hcover
    obtain ⟨ri, hri, hr_eq⟩ : ∃ ri : ℤ, (ri = 1 ∨ ri = -1) ∧ r = (ri : ℂ) := by
      rcases hr with rfl | rfl
      · exact ⟨1, Or.inl rfl, by norm_num⟩
      · exact ⟨-1, Or.inr rfl, by norm_num⟩
    have hsum2 : μ₁ + μ₂ = ((A.trace - ri : ℤ) : ℂ) := by
      push_cast; rw [← hr_eq]; linear_combination hsum3
    have hprod2 : μ₁ * μ₂ = ((ri * A.det : ℤ) : ℂ) := by
      rw [Int.cast_mul]
      rcases hri with rfl | rfl
      · simp only [hr_eq, Int.cast_one] at hprod3 ⊢; linear_combination hprod3
      · simp only [hr_eq, Int.cast_neg, Int.cast_one] at hprod3 ⊢; linear_combination -hprod3
    have hd2 : ri * A.det = 1 ∨ ri * A.det = -1 := by
      rcases hri with rfl | rfl <;> rcases hd with h | h <;> simp [h]
    have hpow46 := quadratic_unit_roots_pow_four_or_six hsum2 hprod2 hd2 hm1 hm2
    have hr4 : r ^ 4 = 1 := by rcases hr with rfl | rfl <;> norm_num
    have hr6 : r ^ 6 = 1 := by rcases hr with rfl | rfl <;> norm_num
    apply orderOf_mem_of_pow_four_or_six
    rcases hpow46 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · left
      refine complex_pow_eq_one_of_roots hk hAk fun z hz => ?_
      rcases hcover z hz with rfl | rfl | rfl <;> assumption
    · right
      refine complex_pow_eq_one_of_roots hk hAk fun z hz => ?_
      rcases hcover z hz with rfl | rfl | rfl <;> assumption
  have hcover_base : ∀ z : ℂ, B.charpoly.IsRoot z → z = l₁ ∨ z = l₂ ∨ z = l₃ := by
    intro z hz
    rw [hfac, Polynomial.IsRoot.def] at hz
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hz
    tauto
  obtain ⟨r, hr_mem, hr_pm⟩ := hexists_real
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
  rcases hr_mem with rfl | rfl | rfl
  · exact hfinish r l₂ l₃ hr_pm hn2 hn3 htr_eq hdet_eq hcover_base
  · exact hfinish r l₁ l₃ hr_pm hn1 hn3 (by linear_combination htr_eq)
      (by linear_combination hdet_eq) (fun z hz => by have := hcover_base z hz; tauto)
  · exact hfinish r l₁ l₂ hr_pm hn1 hn2 (by linear_combination htr_eq)
      (by linear_combination hdet_eq) (fun z hz => by have := hcover_base z hz; tauto)

/-- **Crystallographic restriction theorem for `GL (Fin 2) ℤ`**: every finite-order element of
`GL (Fin 2) ℤ` has order in `{1, 2, 3, 4, 6}`. -/
theorem crystallographic_restriction_gl2 {A : Matrix.GeneralLinearGroup (Fin 2) ℤ}
    (hfin : IsOfFinOrder A) :
    orderOf A ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  have hval : IsOfFinOrder (A : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    obtain ⟨n, hn, hpow⟩ := hfin
    refine ⟨n, hn, ?_⟩
    have := congr_arg Units.val hpow
    simpa [Units.val_pow_eq_pow_val] using this
  have hord : orderOf A = orderOf (A : Matrix (Fin 2) (Fin 2) ℤ) :=
    (orderOf_units (y := A)).symm
  rw [hord]
  exact crystallographic_restriction_2d hval

/-- **Crystallographic restriction theorem for `GL (Fin 3) ℤ`**: every finite-order element of
`GL (Fin 3) ℤ` has order in `{1, 2, 3, 4, 6}`. -/
theorem crystallographic_restriction_gl3 {A : Matrix.GeneralLinearGroup (Fin 3) ℤ}
    (hfin : IsOfFinOrder A) :
    orderOf A ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  have hval : IsOfFinOrder (A : Matrix (Fin 3) (Fin 3) ℤ) := by
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    obtain ⟨n, hn, hpow⟩ := hfin
    refine ⟨n, hn, ?_⟩
    have := congr_arg Units.val hpow
    simpa [Units.val_pow_eq_pow_val] using this
  have hord : orderOf A = orderOf (A : Matrix (Fin 3) (Fin 3) ℤ) :=
    (orderOf_units (y := A)).symm
  rw [hord]
  exact crystallographic_restriction_3d hval

end

end CrystallographicRestriction
