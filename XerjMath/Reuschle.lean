module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Reuschle

open Complex
open scoped BigOperators

/-- Forward chord segment length `a(R, d, φ) = √(R² - d² sin² φ) + d cos φ`
from an interior point `P` at distance `d < R` from the circle center, along direction `φ`. -/
noncomputable def segA (R d φ : ℝ) : ℝ :=
  Real.sqrt (R ^ 2 - d ^ 2 * Real.sin φ ^ 2) + d * Real.cos φ

/-- Backward chord segment length `b(R, d, φ) = √(R² - d² sin² φ) - d cos φ`. -/
noncomputable def segB (R d φ : ℝ) : ℝ :=
  Real.sqrt (R ^ 2 - d ^ 2 * Real.sin φ ^ 2) - d * Real.cos φ

/-- Geometric chord-segment characterization: for a circle of radius `R > 0` centered at `O`,
an interior point `P` with `O - P = d • (cos α₀, sin α₀)` (`0 ≤ d < R`), and a unit vector
`u = (cos(α₀ + φ), sin(α₀ + φ))`, the two intersection parameters `t₁ ≥ 0 ≥ -t₂` of the
ray `P + t u` with the circle `‖X - O‖ = R` satisfy `t₁ = segA R d φ` and `t₂ = segB R d φ`. -/
theorem chord_segment_formula {R d φ : ℝ} (hd0 : 0 ≤ d) (hdR : d < R) :
    let a := segA R d φ
    let b := segB R d φ
    0 < a ∧ 0 < b ∧
      a ^ 2 - 2 * d * Real.cos φ * a + (d ^ 2 - R ^ 2) = 0 ∧
      (-b) ^ 2 - 2 * d * Real.cos φ * (-b) + (d ^ 2 - R ^ 2) = 0 ∧
      a * b = R ^ 2 - d ^ 2 := by
  intro a b
  have hR : 0 < R := lt_of_le_of_lt hd0 hdR
  have hrad_pos : 0 < R ^ 2 - d ^ 2 * Real.sin φ ^ 2 := by
    have hsin : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
    have hd2 : d ^ 2 * Real.sin φ ^ 2 ≤ d ^ 2 := mul_le_of_le_one_right (sq_nonneg d) hsin
    have hdR2 : d ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hdR
    linarith
  have hsq : Real.sqrt (R ^ 2 - d ^ 2 * Real.sin φ ^ 2) ^ 2 = R ^ 2 - d ^ 2 * Real.sin φ ^ 2 :=
    Real.sq_sqrt hrad_pos.le
  have hlt : |d * Real.cos φ| < Real.sqrt (R ^ 2 - d ^ 2 * Real.sin φ ^ 2) := by
    have hcos_lt : (d * Real.cos φ) ^ 2 < R ^ 2 - d ^ 2 * Real.sin φ ^ 2 := by
      have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hdR2 : d ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hdR
      nlinarith
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hcos_lt
  have hpos_a : 0 < a := by
    dsimp only [a, segA]
    linarith [neg_abs_le (d * Real.cos φ)]
  have hpos_b : 0 < b := by
    dsimp only [b, segB]
    linarith [le_abs_self (d * Real.cos φ)]
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hqa : a ^ 2 - 2 * d * Real.cos φ * a + (d ^ 2 - R ^ 2) = 0 := by
    dsimp only [a, segA]
    linear_combination hsq - d ^ 2 * hcs
  have hqb : (-b) ^ 2 - 2 * d * Real.cos φ * -b + (d ^ 2 - R ^ 2) = 0 := by
    dsimp only [b, segB]
    linear_combination hsq - d ^ 2 * hcs
  have hpow : a * b = R ^ 2 - d ^ 2 := by
    dsimp only [a, segA, b, segB]
    linear_combination hsq - d ^ 2 * hcs
  exact ⟨hpos_a, hpos_b, hqa, hqb, hpow⟩

private lemma segA_sq_add_segB_sq (R d φ : ℝ) (hd0 : 0 ≤ d) (hdR : d < R) :
    segA R d φ ^ 2 + segB R d φ ^ 2 = 2 * R ^ 2 + 2 * d ^ 2 * Real.cos (2 * φ) := by
  have hsin : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
  have hdR2 : d ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hdR
  have hrad_nn : 0 ≤ R ^ 2 - d ^ 2 * Real.sin φ ^ 2 := by
    nlinarith [sq_nonneg d]
  have hsq : Real.sqrt (R ^ 2 - d ^ 2 * Real.sin φ ^ 2) ^ 2 = R ^ 2 - d ^ 2 * Real.sin φ ^ 2 :=
    Real.sq_sqrt hrad_nn
  have hcos2 : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := Real.cos_two_mul' φ
  simp only [segA, segB]
  linear_combination 2 * hsq - 2 * d ^ 2 * hcos2

private lemma sum_cos_eq_zero {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    ∑ k : Fin n, Real.cos (α + (k : ℝ) * (2 * Real.pi / n)) = 0 := by
  set ζ : ℂ := Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * I)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζn : ζ ^ n = 1 := by
    simp only [ζ, ← Complex.exp_natCast_mul]
    have hmul : (n : ℂ) * (((2 * Real.pi / n : ℝ) : ℂ) * I) = (2 * Real.pi : ℂ) * I := by
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have harg : Real.cos (2 * Real.pi / n) = 1 := by
      have h := congrArg Complex.re h1
      dsimp only [ζ] at h
      rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h
      exact h
    have hpos : 0 < (2 * Real.pi / n : ℝ) := by positivity
    have hlt : (2 * Real.pi / n : ℝ) < 2 * Real.pi := by
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      exact div_lt_self (by positivity) hn1
    have hlt1 : Real.cos (2 * Real.pi / n) < 1 := by
      rw [← Real.cos_zero]
      by_cases hpi : 2 * Real.pi / n ≤ Real.pi
      · exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpos.le, hpi⟩ hpos
      · push Not at hpi
        have hsymm : Real.cos (2 * Real.pi / n) = Real.cos (2 * Real.pi - 2 * Real.pi / n) := by
          rw [Real.cos_two_pi_sub]
        rw [hsymm]
        exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
          ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  have hsum_geom : ∑ k : Fin n, ζ ^ (k : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ_ne, hζn, sub_self, zero_div]
  have hsum_exp : ∑ k : Fin n, Complex.exp (((α + (k : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I) = 0 := by
    have hterm : ∀ k : Fin n,
        Complex.exp (((α + (k : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I) =
          Complex.exp ((α : ℂ) * I) * ζ ^ (k : ℕ) := by
      intro k
      simp only [ζ, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum, hsum_geom, mul_zero]
  have hre := congrArg Complex.re hsum_exp
  simp only [Complex.re_sum, Complex.zero_re] at hre
  have hcos : ∀ k : Fin n,
      (Complex.exp (((α + (k : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I)).re =
        Real.cos (α + (k : ℝ) * (2 * Real.pi / n)) := fun k => by
    rw [Complex.exp_ofReal_mul_I_re]
  simpa only [hcos] using hre

/-- **Reuschle's theorem** (general `n ≥ 2` sum of squares):
For `n ≥ 2` chords through an interior point `P` at distance `d < R` from the center,
spaced at equal angles `π / n`, the sum of squares of all `2 n` chord segments is
`∑ k : Fin n, (a_k² + b_k²) = 2 n R²`, independent of `P` and `θ`. -/
theorem reuschle_sum_sq {n : ℕ} (hn : 2 ≤ n) {R d : ℝ} (hd0 : 0 ≤ d) (hdR : d < R) (θ : ℝ) :
    ∑ k : Fin n,
        (segA R d (θ + (k : ℝ) * Real.pi / n) ^ 2 +
          segB R d (θ + (k : ℝ) * Real.pi / n) ^ 2) =
      2 * n * R ^ 2 := by
  have hterm : ∀ k : Fin n,
      segA R d (θ + (k : ℝ) * Real.pi / n) ^ 2 + segB R d (θ + (k : ℝ) * Real.pi / n) ^ 2 =
        2 * R ^ 2 + 2 * d ^ 2 * Real.cos (2 * θ + (k : ℝ) * (2 * Real.pi / n)) := by
    intro k
    rw [segA_sq_add_segB_sq R d _ hd0 hdR]
    have harg : 2 * (θ + (k : ℝ) * Real.pi / n) = 2 * θ + (k : ℝ) * (2 * Real.pi / n) := by ring
    rw [harg]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, sum_cos_eq_zero hn (2 * θ), mul_zero, add_zero]
  ring

/-- **Archimedes' orthogonal chords lemma** (`n = 2` special case of Reuschle's theorem):
For two perpendicular chords through an interior point `P` at distance `d < R`,
`a₀² + b₀² + a₁² + b₁² = 4 R²`. -/
theorem archimedes_orthogonal_chords {R d : ℝ} (hd0 : 0 ≤ d) (hdR : d < R) (θ : ℝ) :
    segA R d θ ^ 2 + segB R d θ ^ 2 +
        segA R d (θ + Real.pi / 2) ^ 2 + segB R d (θ + Real.pi / 2) ^ 2 =
      4 * R ^ 2 := by
  have h := reuschle_sum_sq (n := 2) le_rfl hd0 hdR θ
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    zero_mul, zero_div, add_zero, one_mul] at h
  linarith

/-- **Reuschle's alternating-sum identity** for `n = 2 m` with `m ≥ 2` (even `n ≥ 4`):
the alternating sum of chord-segment squares vanishes,
`∑ k : Fin (2 * m), (-1 : ℝ) ^ (k : ℕ) * (a_k² + b_k²) = 0`. -/
theorem reuschle_alternating_sum_sq {m : ℕ} (hm : 2 ≤ m) {R d : ℝ} (hd0 : 0 ≤ d) (hdR : d < R)
    (θ : ℝ) :
    ∑ k : Fin (2 * m), (-1 : ℝ) ^ (k : ℕ) *
        (segA R d (θ + (k : ℝ) * Real.pi / (2 * m)) ^ 2 +
          segB R d (θ + (k : ℝ) * Real.pi / (2 * m)) ^ 2) = 0 := by
  let g : ℕ → ℝ := fun k =>
    segA R d (θ + (k : ℝ) * Real.pi / (2 * m)) ^ 2 +
      segB R d (θ + (k : ℝ) * Real.pi / (2 * m)) ^ 2
  have hsplit : ∑ k : Fin (2 * m), (-1 : ℝ) ^ (k : ℕ) * g k =
      (∑ j : Fin m, g (2 * j)) - ∑ j : Fin m, g (2 * j + 1) := by
    let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
      { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun k => (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
        left_inv := fun ⟨⟨j, hj⟩, ⟨b, hb⟩⟩ => by
          ext <;> dsimp <;> omega
        right_inv := fun ⟨k, hk⟩ => by
          ext; dsimp; omega }
    rw [← Fintype.sum_equiv e (fun p => (-1 : ℝ) ^ ((e p : ℕ)) * g (e p))
      (fun k => (-1 : ℝ) ^ (k : ℕ) * g k) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    have he0 : ∀ j : Fin m, (e (j, 0) : ℕ) = 2 * (j : ℕ) := fun _ => rfl
    have he1 : ∀ j : Fin m, (e (j, 1) : ℕ) = 2 * (j : ℕ) + 1 := fun _ => rfl
    simp_rw [he0, he1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
      neg_mul, one_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have heven : ∑ j : Fin m, g (2 * j) = 2 * m * R ^ 2 := by
    have heq : (fun j : Fin m => g (2 * j)) =
        fun j : Fin m =>
          segA R d (θ + (j : ℝ) * Real.pi / m) ^ 2 +
            segB R d (θ + (j : ℝ) * Real.pi / m) ^ 2 := by
      funext j
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : θ + ((2 * (j : ℕ) : ℕ) : ℝ) * Real.pi / (2 * m) =
          θ + (j : ℝ) * Real.pi / m := by
        push_cast
        field_simp [hm_ne]
      simp only [g, harg]
    rw [heq]
    exact reuschle_sum_sq hm hd0 hdR θ
  have hodd : ∑ j : Fin m, g (2 * j + 1) = 2 * m * R ^ 2 := by
    have heq : (fun j : Fin m => g (2 * j + 1)) =
        fun j : Fin m =>
          segA R d ((θ + Real.pi / (2 * m)) + (j : ℝ) * Real.pi / m) ^ 2 +
            segB R d ((θ + Real.pi / (2 * m)) + (j : ℝ) * Real.pi / m) ^ 2 := by
      funext j
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : θ + ((2 * (j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (2 * m) =
          (θ + Real.pi / (2 * m)) + (j : ℝ) * Real.pi / m := by
        push_cast
        field_simp [hm_ne]
        ring
      simp only [g, harg]
    rw [heq]
    exact reuschle_sum_sq hm hd0 hdR (θ + Real.pi / (2 * m))
  change ∑ k : Fin (2 * m), (-1 : ℝ) ^ (k : ℕ) * g k = 0
  rw [hsplit, heven, hodd, sub_self]

end Reuschle
