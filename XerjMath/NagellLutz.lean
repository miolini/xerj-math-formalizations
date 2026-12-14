module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nagell-Lutz Theorem

This file formalizes **the Nagell-Lutz theorem** (`Q3527132`) for an elliptic curve in short
Weierstrass form `y² = x³ + a x + b` with integer coefficients `a, b : ℤ` and nonzero
discriminant `4 a³ + 27 b² ≠ 0`:

1. `NagellLutz.shortWeierstrass`: the affine Weierstrass curve `y² = x³ + a x + b` over `ℚ`.
2. `NagellLutz.nagell_lutz_integrality`: every rational torsion point `P = (x, y)` has integer
   coordinates `x, y ∈ ℤ`, proved via the `p`-adic valuation filtration `E(p^r)` in
   `(t, s) = (x / y, 1 / y)` coordinates.
3. `NagellLutz.nagell_lutz_divisibility`: if `P = (x₀, y₀)` is a torsion point with `y₀ ≠ 0`,
   then `y₀² ∣ (4 a³ + 27 b²)`.
4. `NagellLutz.nagell_lutz`: combined statement of integrality and divisibility.
-/

public section

namespace NagellLutz

open WeierstrassCurve Affine

/-- The short Weierstrass curve `y² = x³ + a x + b` over `ℚ` for `a, b : ℤ`. -/
def shortWeierstrass (a b : ℤ) : WeierstrassCurve.Affine ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

private lemma equation_iff_short (a b : ℤ) (x y : ℚ) :
    (shortWeierstrass a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp [shortWeierstrass, WeierstrassCurve.Affine.equation_iff]

private lemma negY_short (a b : ℤ) (x y : ℚ) :
    (shortWeierstrass a b).negY x y = -y := by
  simp [shortWeierstrass, WeierstrassCurve.Affine.negY]

section PadicFiltration

/-- `ValGe p k q` holds when `q = 0` or `k ≤ padicValRat p q`. -/
private def ValGe (p : ℕ) (k : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ k ≤ padicValRat p q

private lemma valGe_zero (p : ℕ) (k : ℤ) : ValGe p k 0 :=
  Or.inl rfl

private lemma valGe_mono {p : ℕ} {k₁ k₂ : ℤ} {q : ℚ} (hk : k₁ ≤ k₂) (h : ValGe p k₂ q) :
    ValGe p k₁ q :=
  h.elim Or.inl fun hq => Or.inr (le_trans hk hq)

private lemma valGe_mono_left {p : ℕ} {k₁ k₂ : ℤ} {q : ℚ} (h : ValGe p k₂ q)
    (hk : k₁ ≤ k₂) : ValGe p k₁ q :=
  valGe_mono hk h

private lemma valGe_neg {p : ℕ} {k : ℤ} {q : ℚ} (h : ValGe p k q) : ValGe p k (-q) := by
  rcases h with rfl | hq
  · exact Or.inl neg_zero
  · right; rwa [padicValRat.neg]

private lemma valGe_add {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ} {q r : ℚ}
    (hq : ValGe p k q) (hr : ValGe p k r) : ValGe p k (q + r) := by
  by_cases hqr : q + r = 0
  · exact Or.inl hqr
  · rcases hq with rfl | hq
    · rcases hr with rfl | hr
      · exact absurd (add_zero 0) hqr
      · right; simpa using hr
    · rcases hr with rfl | hr
      · right; simpa using hq
      · right
        exact le_trans (le_min hq hr) (padicValRat.min_le_padicValRat_add hqr)

private lemma valGe_sub {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ} {q r : ℚ}
    (hq : ValGe p k q) (hr : ValGe p k r) : ValGe p k (q - r) := by
  rw [sub_eq_add_neg]
  exact valGe_add hq (valGe_neg hr)

private lemma valGe_mul {p : ℕ} [Fact (Nat.Prime p)] {k₁ k₂ : ℤ} {q r : ℚ}
    (hq : ValGe p k₁ q) (hr : ValGe p k₂ r) : ValGe p (k₁ + k₂) (q * r) := by
  rcases hq with rfl | hq
  · simp [valGe_zero]
  · rcases hr with rfl | hr
    · simp [valGe_zero]
    · by_cases hq0 : q = 0
      · subst hq0; simp [valGe_zero]
      · by_cases hr0 : r = 0
        · subst hr0; simp [valGe_zero]
        · right; rw [padicValRat.mul hq0 hr0]; exact add_le_add hq hr

private lemma valGe_int {p : ℕ} (z : ℤ) : ValGe p 0 (z : ℚ) := by
  by_cases hz : (z : ℚ) = 0
  · exact Or.inl hz
  · right; rw [padicValRat.of_int]; exact Nat.cast_nonneg _

private lemma valGe_nat {p : ℕ} (n : ℕ) : ValGe p 0 (n : ℚ) := by
  simpa using valGe_int (p := p) (n : ℤ)

private lemma valGe_int_mul {p : ℕ} [Fact (Nat.Prime p)] (z : ℤ) {k : ℤ} {q : ℚ}
    (h : ValGe p k q) : ValGe p k ((z : ℚ) * q) :=
  valGe_mono_left (valGe_mul (valGe_int z) h) (by linarith)

private lemma valGe_sq {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ} {q : ℚ}
    (h : ValGe p k q) : ValGe p (2 * k) (q ^ 2) := by
  rw [sq]
  exact valGe_mono_left (valGe_mul h h) (by linarith)

private lemma valGe_cube {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ} {q : ℚ}
    (h : ValGe p k q) : ValGe p (3 * k) (q ^ 3) := by
  rw [pow_three]
  exact valGe_mono_left (valGe_mul h (valGe_mul h h)) (by linarith)

private lemma valGe_mul_le {p : ℕ} [Fact (Nat.Prime p)] {k k₁ k₂ : ℤ} {q r : ℚ}
    (h1 : ValGe p k₁ q) (h2 : ValGe p k₂ r) (hk : k ≤ k₁ + k₂) : ValGe p k (q * r) :=
  valGe_mono_left (valGe_mul h1 h2) hk

private lemma valGe_div_unit {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ} {n d : ℚ}
    (hn : ValGe p k n) (hd : padicValRat p d = 0) (hd0 : d ≠ 0) :
    ValGe p k (n / d) := by
  rcases hn with rfl | hn
  · simp [valGe_zero]
  · by_cases hn0 : n = 0
    · subst hn0; simp [valGe_zero]
    · right; rw [padicValRat.div hn0 hd0, hd, sub_zero]; exact hn

private lemma padicValRat_add_unit_eq_zero {p : ℕ} [Fact (Nat.Prime p)] {u : ℚ}
    (hu : ValGe p 1 u) : padicValRat p (1 + u) = 0 ∧ (1 + u ≠ 0) := by
  have hu0 : 1 + u ≠ 0 := by
    intro h
    have hueq : u = -1 := by linarith
    rcases hu with h0 | h1
    · rw [h0] at hueq; norm_num at hueq
    · rw [hueq, padicValRat.neg, padicValRat.one] at h1; omega
  refine ⟨?_, hu0⟩
  rcases hu with rfl | h1
  · simp
  · by_cases hu_zero : u = 0
    · subst hu_zero; simp
    · rw [padicValRat.add_eq_min hu0 one_ne_zero hu_zero]
      · simp only [padicValRat.one]
        exact min_eq_left (by omega)
      · simp only [padicValRat.one]
        omega

private lemma padicValRat_sub_unit_eq_zero {p : ℕ} [Fact (Nat.Prime p)] {u : ℚ}
    (hu : ValGe p 1 u) : padicValRat p (1 - u) = 0 ∧ (1 - u ≠ 0) := by
  rw [sub_eq_add_neg]
  exact padicValRat_add_unit_eq_zero (valGe_neg hu)

private lemma eq_zero_of_valGe_lt {p : ℕ} {k : ℤ} {q : ℚ}
    (hq : ValGe p k q) (hlt : padicValRat p q < k) : q = 0 := by
  rcases hq with rfl | hge
  · rfl
  · omega

private lemma den_eq_one_of_forall_valGe {x : ℚ}
    (hx : ∀ p : ℕ, Nat.Prime p → ValGe p 0 x) : x.den = 1 := by
  by_contra hne
  have h1 : 1 < x.den := lt_of_le_of_ne x.pos (Ne.symm hne)
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd h1.ne'
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hval := hx p hp
  rcases hval with hx0 | hxge
  · rw [hx0] at hne; exact hne rfl
  · have hnum0 : x.num ≠ 0 := by
      intro h0
      have : x = 0 := Rat.num_eq_zero.mp h0
      rw [this] at hne; exact hne rfl
    have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
    have hndvd : ¬ (p ∣ x.num.natAbs) := fun h =>
      hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hdvd)
    have hvp_num : padicValInt p x.num = 0 := by
      simp [padicValInt, multiplicity_eq_zero_of_not_dvd hndvd]
    have hvp_den : 1 ≤ padicValNat p x.den := by
      simpa [padicValNat] using one_le_multiplicity_of_dvd x.pos.ne' hdvd
    have hrat : padicValRat p x = (padicValInt p x.num : ℤ) - (padicValNat p x.den : ℤ) := by
      conv_lhs => rw [← Rat.num_div_den x]
      rw [padicValRat.div (Int.cast_ne_zero.mpr hnum0) (Nat.cast_ne_zero.mpr x.pos.ne'),
        padicValRat.of_int, padicValRat.of_nat]
      simp [padicValNat]
    rw [hrat, hvp_num] at hxge
    omega

/-- If `(x, y)` lies on `y² = x³ + a x + b` and either `v_p(x) < 0` or `v_p(y) < 0`,
then `y ≠ 0` and there exists `r ≥ 1` with `v_p(x) = -2r` and `v_p(y) = -3r`. -/
private lemma curve_val_eq {p : ℕ} [Fact (Nat.Prime p)] {a b : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + a * x + b)
    (hnot : ¬ ValGe p 0 x ∨ ¬ ValGe p 0 y) :
    y ≠ 0 ∧ ∃ r : ℤ, 1 ≤ r ∧ padicValRat p x = -2 * r ∧ padicValRat p y = -3 * r := by
  have hx0 : x ≠ 0 := by
    intro hx0
    subst hx0
    have hy2 : y ^ 2 = b := by linarith
    have hy0 : ¬ ValGe p 0 y := by
      rcases hnot with h | h
      · exact absurd (valGe_zero p 0) h
      · exact h
    have hy_ne : y ≠ 0 := fun h => hy0 (h ▸ valGe_zero p 0)
    have hvy_neg : padicValRat p y < 0 := by
      by_contra hge
      exact hy0 (Or.inr (not_lt.mp hge))
    have hvp2 : padicValRat p (y ^ 2) = 2 * padicValRat p y := by
      rw [padicValRat.pow]
      ring
    rw [hy2] at hvp2
    have hb_ne : (b : ℚ) ≠ 0 := by
      intro h0
      rw [h0] at hy2
      exact hy_ne (eq_zero_of_pow_eq_zero hy2)
    rcases valGe_int (p := p) b with hb0' | hbge
    · exact absurd hb0' hb_ne
    · omega
  have hx_neg : padicValRat p x < 0 := by
    by_contra hxge
    have hx_val : ValGe p 0 x := Or.inr (not_lt.mp hxge)
    have hy_not : ¬ ValGe p 0 y := hnot.elim (fun h => absurd hx_val h) id
    have hy_ne : y ≠ 0 := fun h => hy_not (h ▸ valGe_zero p 0)
    have hrhs : ValGe p 0 (x ^ 3 + a * x + b) := by
      refine valGe_add (valGe_add ?_ (valGe_int_mul a hx_val)) (valGe_int b)
      exact valGe_mono_left (valGe_cube hx_val) (by linarith)
    rw [← heq] at hrhs
    rcases hrhs with h0 | hge
    · exact hy_ne (eq_zero_of_pow_eq_zero h0)
    · rw [padicValRat.pow] at hge
      have hvy_neg : padicValRat p y < 0 := by
        by_contra hge'; exact hy_not (Or.inr (not_lt.mp hge'))
      omega
  have hy_ne : y ≠ 0 := by
    intro hy0
    subst hy0
    have h0 : x ^ 3 + a * x + b = 0 := by linarith
    have hx3 : x ^ 3 = -(a * x + b) := by linarith
    have hvx3 : padicValRat p (x ^ 3) = 3 * padicValRat p x := by
      rw [padicValRat.pow]; ring
    have hrhs : ValGe p (padicValRat p x) (-(a * x + b)) := by
      refine valGe_neg (valGe_add (valGe_int_mul a (Or.inr le_rfl)) ?_)
      exact valGe_mono (le_of_lt hx_neg) (valGe_int b)
    rw [← hx3] at hrhs
    rcases hrhs with h0' | hge
    · exact hx0 (eq_zero_of_pow_eq_zero h0')
    · rw [hvx3] at hge
      omega
  have hv_rhs : padicValRat p (x ^ 3 + a * x + b) = 3 * padicValRat p x := by
    have hv1 : padicValRat p (x ^ 3) = 3 * padicValRat p x := by
      rw [padicValRat.pow]; ring
    have haxb : ValGe p (padicValRat p x) (a * x + b) :=
      valGe_add (valGe_int_mul a (Or.inr le_rfl))
        (valGe_mono (le_of_lt hx_neg) (valGe_int b))
    by_cases hab0 : (a : ℚ) * x + b = 0
    · rw [add_assoc, hab0, add_zero, hv1]
    · have hab_ge : padicValRat p x ≤ padicValRat p (a * x + b) :=
        haxb.resolve_left hab0
      have hne0 : x ^ 3 + ((a : ℚ) * x + b) ≠ 0 := by
        have hsum_eq : x ^ 3 + ((a : ℚ) * x + b) = y ^ 2 := by linarith
        rw [hsum_eq]; exact pow_ne_zero 2 hy_ne
      rw [add_assoc, padicValRat.add_eq_min hne0
        (pow_ne_zero 3 hx0) hab0 (by rw [hv1]; omega)]
      rw [hv1]
      exact min_eq_left (by omega)
  have hv_eq : 2 * padicValRat p y = 3 * padicValRat p x := by
    have h1 : padicValRat p (y ^ 2) = 2 * padicValRat p y := by
      rw [padicValRat.pow]; ring
    rw [← h1, heq, hv_rhs]
  have hdvd : (2 : ℤ) ∣ padicValRat p x := by omega
  rcases hdvd with ⟨k, hk⟩
  refine ⟨hy_ne, -k, by omega, by omega, by omega⟩

private lemma vieta_sum_div {a b : ℤ} {α β t₁ t₂ t₃ : ℚ}
    (hβ : β ≠ 0) (hs1 : α * t₁ + β ≠ 0) (hs2 : α * t₂ + β ≠ 0)
    (hC : 1 + (a : ℚ) * α ^ 2 + b * α ^ 3 ≠ 0)
    (hsum : t₁ + t₂ + t₃ = -(2 * a * α * β + 3 * b * α ^ 2 * β) / (1 + a * α ^ 2 + b * α ^ 3))
    (hpair : t₁ * t₂ + t₂ * t₃ + t₃ * t₁ =
      (a * β ^ 2 + 3 * b * α * β ^ 2 - α) / (1 + a * α ^ 2 + b * α ^ 3))
    (hprod : t₁ * t₂ * t₃ = -(b * β ^ 3 - β) / (1 + a * α ^ 2 + b * α ^ 3)) :
    (α * t₃ + β) * (α ^ 2 / β ^ 2 - t₁ / (α * t₁ + β) - t₂ / (α * t₂ + β)) = t₃ := by
  let C := 1 + (a : ℚ) * α ^ 2 + b * α ^ 3
  let D := 2 * (a : ℚ) * α * β + 3 * b * α ^ 2 * β
  let E := (a : ℚ) * β ^ 2 + 3 * b * α * β ^ 2 - α
  let F := (b : ℚ) * β ^ 3 - β
  have hC' : C ≠ 0 := hC
  have hS1 : C * (t₁ + t₂ + t₃) = -D := by
    dsimp only [C, D]; rw [hsum, mul_div_cancel₀ _ hC]
  have hS2 : C * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) = E := by
    dsimp only [C, E]; rw [hpair, mul_div_cancel₀ _ hC]
  have hS3 : C * (t₁ * t₂ * t₃) = -F := by
    dsimp only [C, F]; rw [hprod, mul_div_cancel₀ _ hC]
  have hnum : (3 * α ^ 2 * (t₁ * t₂ * t₃) + 2 * α * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
      β ^ 2 * (t₁ + t₂ + t₃)) * C = α ^ 2 * β := by
    calc
      (3 * α ^ 2 * (t₁ * t₂ * t₃) + 2 * α * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
          β ^ 2 * (t₁ + t₂ + t₃)) * C
        = 3 * α ^ 2 * (C * (t₁ * t₂ * t₃)) + 2 * α * β * (C * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁)) +
            β ^ 2 * (C * (t₁ + t₂ + t₃)) := by ring
      _ = 3 * α ^ 2 * (-F) + 2 * α * β * E + β ^ 2 * (-D) := by rw [hS1, hS2, hS3]
      _ = α ^ 2 * β := by dsimp only [D, E, F]; ring
  have hden : (α ^ 3 * (t₁ * t₂ * t₃) + α ^ 2 * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
      α * β ^ 2 * (t₁ + t₂ + t₃) + β ^ 3) * C = β ^ 3 := by
    calc
      (α ^ 3 * (t₁ * t₂ * t₃) + α ^ 2 * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
          α * β ^ 2 * (t₁ + t₂ + t₃) + β ^ 3) * C
        = α ^ 3 * (C * (t₁ * t₂ * t₃)) + α ^ 2 * β * (C * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁)) +
            α * β ^ 2 * (C * (t₁ + t₂ + t₃)) + β ^ 3 * C := by ring
      _ = α ^ 3 * (-F) + α ^ 2 * β * E + α * β ^ 2 * (-D) + β ^ 3 * C := by rw [hS1, hS2, hS3]
      _ = β ^ 3 := by dsimp only [C, D, E, F]; ring
  have hs3_ne : α * t₃ + β ≠ 0 := by
    intro h0
    have hprod_den : (α * t₁ + β) * (α * t₂ + β) * (α * t₃ + β) = 0 := by rw [h0, mul_zero]
    have hexp : (α * t₁ + β) * (α * t₂ + β) * (α * t₃ + β) =
        α ^ 3 * (t₁ * t₂ * t₃) + α ^ 2 * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
          α * β ^ 2 * (t₁ + t₂ + t₃) + β ^ 3 := by ring
    rw [hprod_den] at hexp
    have : (0 : ℚ) = β ^ 3 := by rw [← hden, ← hexp, zero_mul]
    exact pow_ne_zero 3 hβ this.symm
  have hfrac_sum : t₁ / (α * t₁ + β) + t₂ / (α * t₂ + β) + t₃ / (α * t₃ + β) = α ^ 2 / β ^ 2 := by
    have h1 : t₁ / (α * t₁ + β) + t₂ / (α * t₂ + β) + t₃ / (α * t₃ + β) =
        (3 * α ^ 2 * (t₁ * t₂ * t₃) + 2 * α * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
          β ^ 2 * (t₁ + t₂ + t₃)) /
        (α ^ 3 * (t₁ * t₂ * t₃) + α ^ 2 * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
          α * β ^ 2 * (t₁ + t₂ + t₃) + β ^ 3) := by
      rw [div_add_div _ _ hs1 hs2, div_add_div _ _ (mul_ne_zero hs1 hs2) hs3_ne]
      congr 1 <;> ring
    rw [h1]
    have hden_ne : α ^ 3 * (t₁ * t₂ * t₃) + α ^ 2 * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
        α * β ^ 2 * (t₁ + t₂ + t₃) + β ^ 3 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hden
      exact pow_ne_zero 3 hβ hden.symm
    rw [div_eq_div_iff hden_ne (pow_ne_zero 2 hβ)]
    have hnum' : (3 * α ^ 2 * (t₁ * t₂ * t₃) + 2 * α * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
        β ^ 2 * (t₁ + t₂ + t₃)) * β ^ 2 * C =
        α ^ 2 * (α ^ 3 * (t₁ * t₂ * t₃) + α ^ 2 * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
        α * β ^ 2 * (t₁ + t₂ + t₃) + β ^ 3) * C := by
      calc
        (3 * α ^ 2 * (t₁ * t₂ * t₃) + 2 * α * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
            β ^ 2 * (t₁ + t₂ + t₃)) * β ^ 2 * C
          = ((3 * α ^ 2 * (t₁ * t₂ * t₃) + 2 * α * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
              β ^ 2 * (t₁ + t₂ + t₃)) * C) * β ^ 2 := by ring
        _ = (α ^ 2 * β) * β ^ 2 := by rw [hnum]
        _ = α ^ 2 * β ^ 3 := by ring
        _ = α ^ 2 * ((α ^ 3 * (t₁ * t₂ * t₃) + α ^ 2 * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
              α * β ^ 2 * (t₁ + t₂ + t₃) + β ^ 3) * C) := by rw [hden]
        _ = α ^ 2 * (α ^ 3 * (t₁ * t₂ * t₃) + α ^ 2 * β * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) +
              α * β ^ 2 * (t₁ + t₂ + t₃) + β ^ 3) * C := by ring
    exact mul_right_cancel₀ hC' hnum'
  have hsub : α ^ 2 / β ^ 2 - t₁ / (α * t₁ + β) - t₂ / (α * t₂ + β) = t₃ / (α * t₃ + β) := by
    linarith
  rw [hsub]
  field_simp [hs3_ne]

/-- Key `(t, s)`-coordinate approximation for `P₁ + P₂` on `y² = x³ + a x + b` inside `E(p^r)`. -/
private lemma add_t_approx {p : ℕ} [Fact (Nat.Prime p)] {a b : ℤ} {r : ℤ} (hr : 1 ≤ r)
    {x₁ y₁ x₂ y₂ x₃ y₃ : ℚ}
    (heq1 : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b)
    (heq2 : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hy1 : y₁ ≠ 0) (hy2 : y₂ ≠ 0)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = -y₂))
    (hx3 : x₃ = (shortWeierstrass a b).addX x₁ x₂ ((shortWeierstrass a b).slope x₁ x₂ y₁ y₂))
    (hy3 : y₃ = (shortWeierstrass a b).addY x₁ x₂ y₁ ((shortWeierstrass a b).slope x₁ x₂ y₁ y₂))
    (ht1 : ValGe p r (x₁ / y₁)) (hs1 : ValGe p (3 * r) (1 / y₁))
    (ht2 : ValGe p r (x₂ / y₂)) (hs2 : ValGe p (3 * r) (1 / y₂)) :
    y₃ ≠ 0 ∧ ValGe p (5 * r) (x₃ / y₃ - (x₁ / y₁ + x₂ / y₂)) ∧ ValGe p (3 * r) (1 / y₃) := by
  let t₁ := x₁ / y₁
  let s₁ := 1 / y₁
  let t₂ := x₂ / y₂
  let s₂ := 1 / y₂
  have hts1 : s₁ = t₁ ^ 3 + a * t₁ * s₁ ^ 2 + b * s₁ ^ 3 := by
    dsimp only [t₁, s₁]
    field_simp [hy1]
    linarith
  have hts2 : s₂ = t₂ ^ 3 + a * t₂ * s₂ ^ 2 + b * s₂ ^ 3 := by
    dsimp only [t₂, s₂]
    field_simp [hy2]
    linarith
  have hx1_eq : x₁ = t₁ / s₁ := by dsimp only [t₁, s₁]; field_simp [hy1]
  have hy1_eq : y₁ = 1 / s₁ := by dsimp only [s₁]; field_simp [hy1]
  have hx2_eq : x₂ = t₂ / s₂ := by dsimp only [t₂, s₂]; field_simp [hy2]
  have hy2_eq : y₂ = 1 / s₂ := by dsimp only [s₂]; field_simp [hy2]
  have hs1_ne : s₁ ≠ 0 := one_div_ne_zero hy1
  have hs2_ne : s₂ ≠ 0 := one_div_ne_zero hy2
  have hα_exists : ∃ α : ℚ, ValGe p (2 * r) α ∧
      (let β := s₁ - α * t₁
       ValGe p (3 * r) β ∧
       1 + (a : ℚ) * α ^ 2 + b * α ^ 3 ≠ 0 ∧
       padicValRat p (1 + (a : ℚ) * α ^ 2 + b * α ^ 3) = 0 ∧
       (let t₃ := -(t₁ + t₂ + (2 * a * α * β + 3 * b * α ^ 2 * β) / (1 + a * α ^ 2 + b * α ^ 3))
        let s₃ := α * t₃ + β
        s₃ ≠ 0 ∧ x₃ / y₃ = -t₃ ∧ 1 / y₃ = -s₃)) := by
    by_cases h12 : x₁ = x₂
    · have hy12 : y₁ = y₂ := by
        have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [heq1, heq2, h12]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact h
        · exact absurd ⟨h12, h⟩ hxy
      have ht12 : t₁ = t₂ := by dsimp only [t₁, t₂]; rw [h12, hy12]
      have hs12 : s₁ = s₂ := by dsimp only [s₁, s₂]; rw [hy12]
      let denom := 1 - 2 * (a : ℚ) * t₁ * s₁ - 3 * b * s₁ ^ 2
      have hden_ge : ValGe p (4 * r) (2 * (a : ℚ) * t₁ * s₁ + 3 * b * s₁ ^ 2) := by
        refine valGe_add ?_ ?_
        · exact valGe_mono_left
            (valGe_mul (valGe_mul (valGe_mul (valGe_int 2) (valGe_int a)) ht1) hs1) (by linarith)
        · exact valGe_mono_left
            (valGe_mul (valGe_mul (valGe_int 3) (valGe_int b)) (valGe_sq hs1))
            (by linarith)
      have hden_eq : denom = 1 - (2 * (a : ℚ) * t₁ * s₁ + 3 * b * s₁ ^ 2) := by dsimp only [denom]; ring
      obtain ⟨hden_vp, hden_ne⟩ := padicValRat_sub_unit_eq_zero (valGe_mono (by omega) hden_ge)
      rw [← hden_eq] at hden_vp hden_ne
      let α := (3 * t₁ ^ 2 + a * s₁ ^ 2) / denom
      have hα_ge : ValGe p (2 * r) α := by
        refine valGe_div_unit ?_ hden_vp hden_ne
        refine valGe_add ?_ ?_
        · exact valGe_mono_left (valGe_mul (valGe_int 3) (valGe_sq ht1)) (by linarith)
        · exact valGe_mono_left (valGe_mul (valGe_int a) (valGe_sq hs1)) (by linarith)
      refine ⟨α, hα_ge, ?_⟩
      dsimp only
      let β := s₁ - α * t₁
      have hβ_ge : ValGe p (3 * r) β :=
        valGe_sub hs1 (valGe_mono_left (valGe_mul hα_ge ht1) (by linarith))
      have hcub_ge : ValGe p (4 * r) ((a : ℚ) * α ^ 2 + b * α ^ 3) := by
        refine valGe_add ?_ ?_
        · exact valGe_mono_left (valGe_mul (valGe_int a) (valGe_sq hα_ge)) (by linarith)
        · exact valGe_mono_left (valGe_mul (valGe_int b) (valGe_cube hα_ge)) (by linarith)
      have hcub_eq : 1 + (a : ℚ) * α ^ 2 + b * α ^ 3 = 1 + ((a : ℚ) * α ^ 2 + b * α ^ 3) := by ring
      obtain ⟨hcub_vp, hcub_ne⟩ := padicValRat_add_unit_eq_zero (valGe_mono (by omega) hcub_ge)
      rw [← hcub_eq] at hcub_vp hcub_ne
      refine ⟨hβ_ge, hcub_ne, hcub_vp, ?_⟩
      let t₃ := -(t₁ + t₂ + (2 * (a : ℚ) * α * β + 3 * b * α ^ 2 * β) / (1 + a * α ^ 2 + b * α ^ 3))
      let s₃ := α * t₃ + β
      have hβ_eq : β = -2 * s₁ / denom := by
        dsimp only [β, α]
        field_simp [hden_ne]
        linear_combination 3 * hts1
      have hβ_ne : β ≠ 0 := by
        rw [hβ_eq]
        exact div_ne_zero (mul_ne_zero (by norm_num) hs1_ne) hden_ne
      have hlam_eq : (shortWeierstrass a b).slope x₁ x₂ y₁ y₂ = -α / β := by
        rw [h12, hy12]
        have hy_ne_neg : y₂ ≠ (shortWeierstrass a b).negY x₂ y₂ := by
          rw [negY_short]
          intro h
          have : y₂ = 0 := by linarith
          exact hy2 this
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
        simp only [WeierstrassCurve.Affine.negY, shortWeierstrass]
        rw [hx2_eq, hy2_eq, ← ht12, ← hs12, hβ_eq]
        dsimp only [α]
        field_simp [hs1_ne, hden_ne]
        ring
      have hP1 : (1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * t₁ ^ 3 +
          (2 * a * α * β + 3 * b * α ^ 2 * β) * t₁ ^ 2 +
          (a * β ^ 2 + 3 * b * α * β ^ 2 - α) * t₁ + (b * β ^ 3 - β) = 0 := by
        have hs1_ab : s₁ = α * t₁ + β := by dsimp only [β]; ring
        linear_combination -hts1 + (1 + a * (α * t₁ + β + s₁) + b * ((α * t₁ + β) ^ 2 + (α * t₁ + β) * s₁ + s₁ ^ 2)) * hs1_ab
      have hP1' : 3 * (1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * t₁ ^ 2 +
          2 * (2 * a * α * β + 3 * b * α ^ 2 * β) * t₁ +
          (a * β ^ 2 + 3 * b * α * β ^ 2 - α) = 0 := by
        have hα_clear : α * denom = 3 * t₁ ^ 2 + a * s₁ ^ 2 := by
          dsimp only [α]; field_simp [hden_ne]
        have hs1_ab : s₁ = α * t₁ + β := by dsimp only [β]; ring
        dsimp only [denom] at hα_clear
        rw [hs1_ab] at hα_clear
        dsimp only [β] at hα_clear ⊢
        linear_combination -hα_clear
      have hsum : t₁ + t₂ + t₃ = -(2 * (a : ℚ) * α * β + 3 * b * α ^ 2 * β) /
          (1 + a * α ^ 2 + b * α ^ 3) := by
        dsimp only [t₃]; ring
      have hpair : t₁ * t₂ + t₂ * t₃ + t₃ * t₁ =
          ((a : ℚ) * β ^ 2 + 3 * b * α * β ^ 2 - α) / (1 + a * α ^ 2 + b * α ^ 3) := by
        apply eq_div_of_mul_eq hcub_ne
        have ht3_clear : (1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * t₃ =
            -((1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * (t₁ + t₂) + (2 * a * α * β + 3 * b * α ^ 2 * β)) := by
          dsimp only [t₃]
          rw [mul_neg, mul_add, mul_div_cancel₀ _ hcub_ne]
        rw [← ht12] at ht3_clear ⊢
        dsimp only [β] at ht3_clear hP1' ⊢
        linear_combination (2 * t₁) * ht3_clear - hP1'
      have hprod : t₁ * t₂ * t₃ = -((b : ℚ) * β ^ 3 - β) / (1 + a * α ^ 2 + b * α ^ 3) := by
        apply eq_div_of_mul_eq hcub_ne
        have ht3_clear : (1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * t₃ =
            -((1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * (t₁ + t₂) + (2 * a * α * β + 3 * b * α ^ 2 * β)) := by
          dsimp only [t₃]
          rw [mul_neg, mul_add, mul_div_cancel₀ _ hcub_ne]
        rw [← ht12] at ht3_clear ⊢
        dsimp only [β] at ht3_clear hP1 hP1' ⊢
        linear_combination (t₁ ^ 2) * ht3_clear + hP1 - t₁ * hP1'
      have hvieta := vieta_sum_div hβ_ne (by dsimp only [β]; ring_nf; exact hs1_ne)
        (by dsimp only [β]; rw [← ht12]; ring_nf; exact hs1_ne) hcub_ne hsum hpair hprod
      have hs3_eq : s₃ = α * t₃ + β := rfl
      have hx3_eq : x₃ = α ^ 2 / β ^ 2 - t₁ / (α * t₁ + β) - t₂ / (α * t₂ + β) := by
        rw [hx3, WeierstrassCurve.Affine.addX, hlam_eq, hx1_eq, hx2_eq]
        simp only [shortWeierstrass]
        have hs1_ab : α * t₁ + β = s₁ := by dsimp only [β]; ring
        have hs2_ab : α * t₂ + β = s₂ := by dsimp only [β]; rw [← ht12, ← hs12]; ring
        rw [← hs1_ab, ← hs2_ab]
        ring_nf
      have hst3 : s₃ * x₃ = t₃ := by rw [hs3_eq, hx3_eq]; exact hvieta
      have hy3_eq : y₃ = (α * x₃ - 1) / β := by
        rw [hy3, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.negY, ← hx3]
        simp only [shortWeierstrass] at hlam_eq ⊢
        rw [hlam_eq, hy1_eq, hx1_eq]
        have hs1_ab : s₁ = α * t₁ + β := by dsimp only [β]; ring
        field_simp [hβ_ne, hs1_ne]
        rw [hs1_ab]
        ring
      have hsy3 : s₃ * y₃ = -1 := by
        rw [hy3_eq]
        field_simp [hβ_ne]
        linear_combination α * hst3
      have hs3_ne : s₃ ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hsy3; norm_num at hsy3
      have hy3_ne : y₃ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hsy3; norm_num at hsy3
      refine ⟨hs3_ne, ?_, ?_⟩
      · rw [div_eq_iff hy3_ne]
        have h1 : x₃ = t₃ / s₃ := eq_div_of_mul_eq hs3_ne (by linarith [hst3])
        have h2 : y₃ = -1 / s₃ := eq_div_of_mul_eq hs3_ne (by linarith [hsy3])
        rw [h1, h2]; field_simp [hs3_ne]; dsimp only [t₃, β]; ring
      · rw [div_eq_iff hy3_ne]
        rw [show (-(α * -(t₁ + t₂ + (2 * (a : ℚ) * α * (s₁ - α * t₁) + 3 * b * α ^ 2 * (s₁ - α * t₁)) /
            (1 + a * α ^ 2 + b * α ^ 3)) + (s₁ - α * t₁))) * y₃ = -(s₃ * y₃) by
          dsimp only [s₃, t₃, β]; ring]
        rw [hsy3]; norm_num
    · -- Distinct `x₁ ≠ x₂` case:
      have ht_ne : t₁ ≠ t₂ := by
        intro ht
        have hdiff : s₁ - s₂ = (s₁ - s₂) * (a * t₁ * (s₁ + s₂) + b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) := by
          calc
            s₁ - s₂ = (t₁ ^ 3 - t₂ ^ 3) + a * (t₁ * s₁ ^ 2 - t₂ * s₂ ^ 2) + b * (s₁ ^ 3 - s₂ ^ 3) := by
              linarith
            _ = (s₁ - s₂) * (a * t₁ * (s₁ + s₂) + b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) := by
              rw [ht]; ring
        have hs12_ne : s₁ - s₂ ≠ 0 := by
          intro hs0
          have hs_eq : s₁ = s₂ := sub_eq_zero.mp hs0
          apply h12
          rw [hx1_eq, hx2_eq, ht, hs_eq]
        have h1_eq : 1 = a * t₁ * (s₁ + s₂) + b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) := by
          exact mul_left_cancel₀ hs12_ne (by linarith)
        have hrhs_ge : ValGe p (4 * r) (a * t₁ * (s₁ + s₂) + b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) := by
          have hquad : ValGe p (6 * r) (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) :=
            valGe_add (valGe_add (valGe_mono_left (valGe_sq hs1) (by linarith))
              (valGe_mono_left (valGe_mul hs1 hs2) (by linarith)))
              (valGe_mono_left (valGe_sq hs2) (by linarith))
          refine valGe_add ?_ ?_
          · exact valGe_mono_left (valGe_mul (valGe_mul (valGe_int a) ht1) (valGe_add hs1 hs2)) (by linarith)
          · exact valGe_mono_left (valGe_mul (valGe_int b) hquad) (by linarith)
        rw [← h1_eq] at hrhs_ge
        rcases hrhs_ge with h0 | hge
        · norm_num at h0
        · simp only [padicValRat.one] at hge; omega
      let denom := 1 - a * t₁ * (s₂ + s₁) - b * (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2)
      have hden_ge : ValGe p (4 * r) (a * t₁ * (s₂ + s₁) + b * (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2)) := by
        have hquad : ValGe p (6 * r) (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2) :=
          valGe_add (valGe_add (valGe_mono_left (valGe_sq hs2) (by linarith))
            (valGe_mono_left (valGe_mul hs2 hs1) (by linarith)))
            (valGe_mono_left (valGe_sq hs1) (by linarith))
        refine valGe_add ?_ ?_
        · exact valGe_mono_left (valGe_mul (valGe_mul (valGe_int a) ht1) (valGe_add hs2 hs1)) (by linarith)
        · exact valGe_mono_left (valGe_mul (valGe_int b) hquad) (by linarith)
      have hden_eq : denom = 1 - (a * t₁ * (s₂ + s₁) + b * (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2)) := by
        dsimp only [denom]; ring
      obtain ⟨hden_vp, hden_ne⟩ := padicValRat_sub_unit_eq_zero (valGe_mono (by omega) hden_ge)
      rw [← hden_eq] at hden_vp hden_ne
      let α := (s₂ - s₁) / (t₂ - t₁)
      have hα_eq : α = (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 + a * s₂ ^ 2) / denom := by
        dsimp only [α]
        have hrel : (s₂ - s₁) * (1 - a * t₁ * (s₂ + s₁) - b * (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2)) =
            (t₂ - t₁) * (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 + a * s₂ ^ 2) := by
          calc
            (s₂ - s₁) * (1 - a * t₁ * (s₂ + s₁) - b * (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2))
              = (s₂ - s₁) - a * t₁ * (s₂ ^ 2 - s₁ ^ 2) - b * (s₂ ^ 3 - s₁ ^ 3) := by ring
            _ = (t₂ ^ 3 - t₁ ^ 3) + a * (t₂ - t₁) * s₂ ^ 2 := by linarith
            _ = (t₂ - t₁) * (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 + a * s₂ ^ 2) := by ring
        rw [div_eq_div_iff (sub_ne_zero.mpr ht_ne.symm) hden_ne]
        dsimp only [denom]
        linarith [hrel]
      have hα_ge : ValGe p (2 * r) α := by
        rw [hα_eq]
        refine valGe_div_unit ?_ hden_vp hden_ne
        refine valGe_add (valGe_add (valGe_add ?_ ?_) ?_) ?_
        · exact valGe_mono_left (valGe_sq ht2) (by linarith)
        · exact valGe_mono_left (valGe_mul ht2 ht1) (by linarith)
        · exact valGe_mono_left (valGe_sq ht1) (by linarith)
        · exact valGe_mono_left (valGe_mul (valGe_int a) (valGe_sq hs2)) (by linarith)
      refine ⟨α, hα_ge, ?_⟩
      dsimp only
      have hβ_ge : ValGe p (3 * r) (s₁ - α * t₁) :=
        valGe_sub hs1 (valGe_mono_left (valGe_mul hα_ge ht1) (by linarith))
      have hcub_ge : ValGe p (4 * r) ((a : ℚ) * α ^ 2 + b * α ^ 3) := by
        refine valGe_add ?_ ?_
        · exact valGe_mono_left (valGe_mul (valGe_int a) (valGe_sq hα_ge)) (by linarith)
        · exact valGe_mono_left (valGe_mul (valGe_int b) (valGe_cube hα_ge)) (by linarith)
      have hcub_eq : 1 + (a : ℚ) * α ^ 2 + b * α ^ 3 = 1 + ((a : ℚ) * α ^ 2 + b * α ^ 3) := by ring
      obtain ⟨hcub_vp, hcub_ne⟩ := padicValRat_add_unit_eq_zero (valGe_mono (by omega) hcub_ge)
      rw [← hcub_eq] at hcub_vp hcub_ne
      refine ⟨hβ_ge, hcub_ne, hcub_vp, ?_⟩
      let β := s₁ - α * t₁
      let t₃ := -(t₁ + t₂ + (2 * (a : ℚ) * α * β + 3 * b * α ^ 2 * β) / (1 + a * α ^ 2 + b * α ^ 3))
      let s₃ := α * t₃ + β
      have hβ_eq2 : β = s₂ - α * t₂ := by
        dsimp only [β, α]
        field_simp [sub_ne_zero.mpr ht_ne.symm]
        ring
      have hβ_ne : β ≠ 0 := by
        intro h0
        have hs1_ab : s₁ = α * t₁ := by linarith [show β = s₁ - α * t₁ from rfl]
        have hs2_ab : s₂ = α * t₂ := by linarith [hβ_eq2]
        apply h12
        rw [hx1_eq, hx2_eq, hs1_ab, hs2_ab]
        have ht1_ne : t₁ ≠ 0 := by
          intro ht0; rw [ht0, mul_zero] at hs1_ab; exact hs1_ne hs1_ab
        have ht2_ne : t₂ ≠ 0 := by
          intro ht0; rw [ht0, mul_zero] at hs2_ab; exact hs2_ne hs2_ab
        have hα_ne : α ≠ 0 := by
          intro hα0; rw [hα0, zero_mul] at hs1_ab; exact hs1_ne hs1_ab
        field_simp [hα_ne, ht1_ne, ht2_ne]
      have hlam_eq : (shortWeierstrass a b).slope x₁ x₂ y₁ y₂ = -α / β := by
        simp only [shortWeierstrass, WeierstrassCurve.Affine.slope_of_X_ne h12]
        have hs1_ab : s₁ = α * t₁ + β := by dsimp only [β]; ring
        have hs2_ab : s₂ = α * t₂ + β := by linarith [hβ_eq2]
        rw [hx1_eq, hx2_eq, hy1_eq, hy2_eq, hs1_ab, hs2_ab]
        have hs1_ab' : α * t₁ + β ≠ 0 := by rw [← hs1_ab]; exact hs1_ne
        have hs2_ab' : α * t₂ + β ≠ 0 := by rw [← hs2_ab]; exact hs2_ne
        field_simp [hs1_ab', hs2_ab', hβ_ne, sub_ne_zero.mpr ht_ne.symm]
        rw [show β * (α * t₂ + β - (α * t₁ + β)) = -α * (t₁ * (α * t₂ + β) - (α * t₁ + β) * t₂) by ring]
        have hden_lam : t₁ * (α * t₂ + β) - (α * t₁ + β) * t₂ ≠ 0 := by
          rw [show t₁ * (α * t₂ + β) - (α * t₁ + β) * t₂ = β * (t₁ - t₂) by ring]
          exact mul_ne_zero hβ_ne (sub_ne_zero.mpr ht_ne)
        exact mul_div_cancel_right₀ (-α) hden_lam
      have hP1 : (1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * t₁ ^ 3 +
          (2 * a * α * β + 3 * b * α ^ 2 * β) * t₁ ^ 2 +
          (a * β ^ 2 + 3 * b * α * β ^ 2 - α) * t₁ + (b * β ^ 3 - β) = 0 := by
        have hs1_ab : s₁ = α * t₁ + β := by dsimp only [β]; ring
        rw [hs1_ab] at hts1
        linear_combination -hts1
      have hP2 : (1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * t₂ ^ 3 +
          (2 * a * α * β + 3 * b * α ^ 2 * β) * t₂ ^ 2 +
          (a * β ^ 2 + 3 * b * α * β ^ 2 - α) * t₂ + (b * β ^ 3 - β) = 0 := by
        have hs2_ab : s₂ = α * t₂ + β := by linarith [hβ_eq2]
        rw [hs2_ab] at hts2
        linear_combination -hts2
      have hP12 : (1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) +
          (2 * a * α * β + 3 * b * α ^ 2 * β) * (t₁ + t₂) +
          (a * β ^ 2 + 3 * b * α * β ^ 2 - α) = 0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr ht_ne)
        linear_combination hP1 - hP2
      have hsum : t₁ + t₂ + t₃ = -(2 * (a : ℚ) * α * β + 3 * b * α ^ 2 * β) /
          (1 + a * α ^ 2 + b * α ^ 3) := by
        dsimp only [t₃]; ring
      have hpair : t₁ * t₂ + t₂ * t₃ + t₃ * t₁ =
          ((a : ℚ) * β ^ 2 + 3 * b * α * β ^ 2 - α) / (1 + a * α ^ 2 + b * α ^ 3) := by
        apply eq_div_of_mul_eq hcub_ne
        have ht3_clear : (1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * t₃ =
            -((1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * (t₁ + t₂) + (2 * a * α * β + 3 * b * α ^ 2 * β)) := by
          dsimp only [t₃]
          rw [mul_neg, mul_add, mul_div_cancel₀ _ hcub_ne]
        dsimp only [β] at ht3_clear hP12 ⊢
        linear_combination (t₁ + t₂) * ht3_clear - hP12
      have hprod : t₁ * t₂ * t₃ = -((b : ℚ) * β ^ 3 - β) / (1 + a * α ^ 2 + b * α ^ 3) := by
        apply eq_div_of_mul_eq hcub_ne
        have ht3_clear : (1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * t₃ =
            -((1 + (a : ℚ) * α ^ 2 + b * α ^ 3) * (t₁ + t₂) + (2 * a * α * β + 3 * b * α ^ 2 * β)) := by
          dsimp only [t₃]
          rw [mul_neg, mul_add, mul_div_cancel₀ _ hcub_ne]
        dsimp only [β] at ht3_clear hP1 hP12 ⊢
        linear_combination (t₁ * t₂) * ht3_clear + hP1 - t₁ * hP12
      have hs1_ab : α * t₁ + β = s₁ := by dsimp only [β]; ring
      have hs2_ab : α * t₂ + β = s₂ := by linarith [hβ_eq2]
      have hvieta := vieta_sum_div hβ_ne (hs1_ab ▸ hs1_ne) (hs2_ab ▸ hs2_ne) hcub_ne hsum hpair hprod
      have hs3_eq : s₃ = α * t₃ + β := rfl
      have hx3_eq : x₃ = α ^ 2 / β ^ 2 - t₁ / (α * t₁ + β) - t₂ / (α * t₂ + β) := by
        rw [hx3, WeierstrassCurve.Affine.addX, hlam_eq, hx1_eq, hx2_eq, ← hs1_ab, ← hs2_ab]
        simp only [shortWeierstrass]
        ring_nf
      have hst3 : s₃ * x₃ = t₃ := by rw [hs3_eq, hx3_eq]; exact hvieta
      have hy3_eq : y₃ = (α * x₃ - 1) / β := by
        rw [hy3, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.negY, ← hx3]
        simp only [shortWeierstrass] at hlam_eq ⊢
        rw [hlam_eq, hy1_eq, hx1_eq]
        field_simp [hβ_ne, hs1_ne]
        rw [← hs1_ab]
        ring
      have hsy3 : s₃ * y₃ = -1 := by
        rw [hy3_eq]
        field_simp [hβ_ne]
        linear_combination α * hst3
      have hs3_ne : s₃ ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hsy3; norm_num at hsy3
      have hy3_ne : y₃ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hsy3; norm_num at hsy3
      refine ⟨hs3_ne, ?_, ?_⟩
      · rw [div_eq_iff hy3_ne]
        have h1 : x₃ = t₃ / s₃ := eq_div_of_mul_eq hs3_ne (by linarith [hst3])
        have h2 : y₃ = -1 / s₃ := eq_div_of_mul_eq hs3_ne (by linarith [hsy3])
        rw [h1, h2]; field_simp [hs3_ne]; dsimp only [t₃, β]; ring
      · rw [div_eq_iff hy3_ne]
        rw [show (-(α * -(t₁ + t₂ + (2 * (a : ℚ) * α * (s₁ - α * t₁) + 3 * b * α ^ 2 * (s₁ - α * t₁)) /
            (1 + a * α ^ 2 + b * α ^ 3)) + (s₁ - α * t₁))) * y₃ = -(s₃ * y₃) by
          dsimp only [s₃, t₃, β]; ring]
        rw [hsy3]; norm_num
  rcases hα_exists with ⟨α, hα_ge, hβ_ge, hcub_ne, hcub_vp, hs3_ne, hxt, hys⟩
  have hy3_ne : y₃ ≠ 0 := by
    intro hy0
    rw [hy0, div_zero] at hys
    exact hs3_ne (neg_eq_zero.mp hys.symm)
  refine ⟨hy3_ne, ?_, ?_⟩
  · rw [hxt]
    dsimp only [t₁, t₂]
    have hdiff_eq : -(-(x₁ / y₁ + x₂ / y₂ +
        (2 * (a : ℚ) * α * (s₁ - α * (x₁ / y₁)) + 3 * b * α ^ 2 * (s₁ - α * (x₁ / y₁))) /
        (1 + a * α ^ 2 + b * α ^ 3))) - (x₁ / y₁ + x₂ / y₂) =
        (2 * (a : ℚ) * α * (s₁ - α * t₁) + 3 * b * α ^ 2 * (s₁ - α * t₁)) /
        (1 + a * α ^ 2 + b * α ^ 3) := by ring
    rw [hdiff_eq]
    refine valGe_div_unit ?_ hcub_vp hcub_ne
    refine valGe_add ?_ ?_
    · exact valGe_mono_left
        (valGe_mul (valGe_mul (valGe_mul (valGe_int 2) (valGe_int a)) hα_ge) hβ_ge) (by linarith)
    · exact valGe_mono_left
        (valGe_mul (valGe_mul (valGe_mul (valGe_int 3) (valGe_int b)) (valGe_sq hα_ge)) hβ_ge)
        (by linarith)
  · rw [hys]
    refine valGe_neg (valGe_add ?_ hβ_ge)
    have hquot : ValGe p (5 * r) ((2 * (a : ℚ) * α * (s₁ - α * t₁) +
        3 * b * α ^ 2 * (s₁ - α * t₁)) / (1 + a * α ^ 2 + b * α ^ 3)) := by
      refine valGe_div_unit (valGe_add ?_ ?_) hcub_vp hcub_ne
      · exact valGe_mono_left
          (valGe_mul (valGe_mul (valGe_mul (valGe_int 2) (valGe_int a)) hα_ge) hβ_ge) (by linarith)
      · exact valGe_mono_left
          (valGe_mul (valGe_mul (valGe_mul (valGe_int 3) (valGe_int b)) (valGe_sq hα_ge)) hβ_ge)
          (by linarith)
    have ht₃_ge : ValGe p r (-(t₁ + t₂ + (2 * (a : ℚ) * α * (s₁ - α * t₁) +
        3 * b * α ^ 2 * (s₁ - α * t₁)) / (1 + a * α ^ 2 + b * α ^ 3))) :=
      valGe_neg (valGe_add (valGe_add ht1 ht2) (valGe_mono (by omega) hquot))
    exact valGe_mono_left (valGe_mul hα_ge ht₃_ge) (by linarith)

private lemma no_torsion_in_filtration {p : ℕ} [Fact (Nat.Prime p)] {a b : ℤ}
    {x y : ℚ} {h : (shortWeierstrass a b).Nonsingular x y}
    (hnot : ¬ ValGe p 0 x ∨ ¬ ValGe p 0 y)
    (htors : ∃ m : ℕ, 0 < m ∧ m • (Point.some x y h) = 0) : False := by
  classical
  let P := Point.some x y h
  let m := Nat.find htors
  have hm_spec : 0 < m ∧ m • P = 0 := Nat.find_spec htors
  have hm_min : ∀ k : ℕ, 0 < k → k < m → k • P ≠ 0 := fun k hk0 hkm hk =>
    Nat.find_min htors hkm ⟨hk0, hk⟩
  have heq : y ^ 2 = x ^ 3 + a * x + b := (equation_iff_short a b x y).mp h.left
  obtain ⟨hy_ne, r, hr, hvx, hvy⟩ := curve_val_eq heq hnot
  have ht0 : ValGe p r (x / y) := by
    by_cases hx0 : x = 0
    · subst hx0; simp [valGe_zero]
    · right; rw [padicValRat.div hx0 hy_ne, hvx, hvy]; omega
  have hs0 : ValGe p (3 * r) (1 / y) := by
    right; rw [padicValRat.div one_ne_zero hy_ne, padicValRat.one, hvy]; omega
  have hind : ∀ k : ℕ, 1 ≤ k → k < m →
      ∃ xₖ yₖ : ℚ, ∃ hₖ : (shortWeierstrass a b).Nonsingular xₖ yₖ,
        k • P = Point.some xₖ yₖ hₖ ∧
        yₖ ≠ 0 ∧ ValGe p r (xₖ / yₖ) ∧ ValGe p (3 * r) (1 / yₖ) ∧
        ValGe p (5 * r) (xₖ / yₖ - k * (x / y)) := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with hk1 | hk_gt
      · have hk_eq : k = 0 := by omega
        subst hk_eq
        refine ⟨x, y, h, by simp [P], hy_ne, ht0, hs0, ?_⟩
        simp [valGe_zero]
      · have hk1 : 1 ≤ k := Nat.le_of_lt_succ hk_gt
        have hkm' : k < m := lt_trans (Nat.lt_succ_self k) hkm
        obtain ⟨xₖ, yₖ, hₖ, hPk, hyk_ne, htk, hsk, hdiff⟩ := ih hk1 hkm'
        have hsucc_ne : (k + 1) • P ≠ 0 := hm_min (k + 1) (by omega) hkm
        have hadd_ne : Point.some xₖ yₖ hₖ + Point.some x y h ≠ 0 := by
          rwa [← hPk, ← succ_nsmul]
        have hxy : ¬ (xₖ = x ∧ yₖ = (shortWeierstrass a b).negY x y) := by
          intro ⟨hx_eq, hy_eq⟩
          apply hadd_ne
          have hP_eq : Point.some xₖ yₖ hₖ = -Point.some x y h := by
            rw [Point.neg_some]
            congr 1
          rw [hP_eq, neg_add_cancel]
        have hxy' : ¬ (xₖ = x ∧ yₖ = -y) := by rwa [negY_short] at hxy
        have heqk : yₖ ^ 2 = xₖ ^ 3 + a * xₖ + b := (equation_iff_short a b xₖ yₖ).mp hₖ.left
        let x₃ := (shortWeierstrass a b).addX xₖ x ((shortWeierstrass a b).slope xₖ x yₖ y)
        let y₃ := (shortWeierstrass a b).addY xₖ x yₖ ((shortWeierstrass a b).slope xₖ x yₖ y)
        obtain ⟨hy3_ne, happrox, hs3⟩ :=
          add_t_approx hr heqk heq hyk_ne hy_ne hxy' rfl rfl htk hsk ht0 hs0
        have hadd_eq : Point.some xₖ yₖ hₖ + Point.some x y h =
            Point.some x₃ y₃ (nonsingular_add hₖ h hxy) := Point.add_some hxy
        refine ⟨x₃, y₃, nonsingular_add hₖ h hxy, ?_, hy3_ne, ?_, hs3, ?_⟩
        · rw [succ_nsmul, hPk, hadd_eq]
        · have hsub : x₃ / y₃ = (x₃ / y₃ - (xₖ / yₖ + x / y)) + (xₖ / yₖ + x / y) := by ring
          rw [hsub]
          exact valGe_add (valGe_mono (by omega) happrox) (valGe_add htk ht0)
        · have hsub : x₃ / y₃ - ↑(k + 1) * (x / y) =
              (x₃ / y₃ - (xₖ / yₖ + x / y)) + (xₖ / yₖ - ↑k * (x / y)) := by
            push_cast; ring
          rw [hsub]
          exact valGe_add happrox hdiff
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hm1 : m = 1 := by omega
    rw [hm1, one_nsmul] at hm_spec
    have h0 : Point.some x y h = 0 := hm_spec.2
    cases h0
  have hm_pred_ge1 : 1 ≤ m - 1 := by omega
  obtain ⟨xm, ym, hm_ns, hPm, hym_ne, _, _, hdiff⟩ := hind (m - 1) hm_pred_ge1 (by omega)
  have hPm_neg : (m - 1) • P = -P := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul, Nat.sub_add_cancel hm_spec.1, hm_spec.2]
  have hxy_neg : xm = x ∧ ym = -y := by
    rw [hPm, Point.neg_some] at hPm_neg
    have h1 := congr_arg (fun P => match P with | Point.zero => (0 : ℚ) | Point.some x _ _ => x) hPm_neg
    have h2 := congr_arg (fun P => match P with | Point.zero => (0 : ℚ) | Point.some _ y _ => y) hPm_neg
    dsimp only at h1 h2
    rw [negY_short] at h2
    exact ⟨h1, h2⟩
  have hval_m : ValGe p (5 * r) (-↑m * (x / y)) := by
    have h1 : xm / ym - ↑(m - 1) * (x / y) = -↑m * (x / y) := by
      rw [hxy_neg.1, hxy_neg.2, Nat.cast_sub hm_spec.1, Nat.cast_one]
      ring
    rwa [h1] at hdiff
  let q := m.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ m := Nat.minFac_dvd m
  have hmq_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm_spec.1 hq_dvd) hq.pos
  have hmq_lt : m / q < m := Nat.div_lt_self hm_spec.1 hq.one_lt
  obtain ⟨xq, yq, hq_ns, hQ_eq, hyq_ne, htq, hsq, _⟩ := hind (m / q) hmq_pos hmq_lt
  have hnot_Q : ¬ ValGe p 0 xq ∨ ¬ ValGe p 0 yq := by
    right
    intro h0
    rcases hsq with h0' | hge
    · exact one_div_ne_zero hyq_ne h0'
    · have : padicValRat p (1 / yq) = -padicValRat p yq := by
        rw [padicValRat.div one_ne_zero hyq_ne, padicValRat.one, zero_sub]
      rw [this] at hge
      rcases h0 with hy0 | hyge
      · exact hyq_ne hy0
      · omega
  have heqQ : yq ^ 2 = xq ^ 3 + a * xq + b := (equation_iff_short a b xq yq).mp hq_ns.left
  obtain ⟨hyq_ne', r', hr', hvxq, hvyq⟩ := curve_val_eq heqQ hnot_Q
  have htq0 : ValGe p r' (xq / yq) := by
    by_cases hx0 : xq = 0
    · subst hx0; simp [valGe_zero]
    · right; rw [padicValRat.div hx0 hyq_ne', hvxq, hvyq]; omega
  have hsq0 : ValGe p (3 * r') (1 / yq) := by
    right; rw [padicValRat.div one_ne_zero hyq_ne', padicValRat.one, hvyq]; omega
  have hindQ : ∀ k : ℕ, 1 ≤ k → k < q →
      ∃ xₖ yₖ : ℚ, ∃ hₖ : (shortWeierstrass a b).Nonsingular xₖ yₖ,
        k • Point.some xq yq hq_ns = Point.some xₖ yₖ hₖ ∧
        yₖ ≠ 0 ∧ ValGe p r' (xₖ / yₖ) ∧ ValGe p (3 * r') (1 / yₖ) ∧
        ValGe p (5 * r') (xₖ / yₖ - k * (xq / yq)) := by
    intro k hk hkq
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with hk1 | hk_gt
      · have hk_eq : k = 0 := by omega
        subst hk_eq
        refine ⟨xq, yq, hq_ns, by simp, hyq_ne', htq0, hsq0, ?_⟩
        simp [valGe_zero]
      · have hk1 : 1 ≤ k := Nat.le_of_lt_succ hk_gt
        have hkq' : k < q := lt_trans (Nat.lt_succ_self k) hkq
        obtain ⟨xₖ, yₖ, hₖ, hQk, hyk_ne, htk, hsk, hdiffQ⟩ := ih hk1 hkq'
        have hk_mul_lt : (k + 1) * (m / q) < m := by
          calc
            (k + 1) * (m / q) < q * (m / q) := Nat.mul_lt_mul_of_pos_right hkq hmq_pos
            _ = m := Nat.mul_div_cancel' hq_dvd
        have hadd_ne : Point.some xₖ yₖ hₖ + Point.some xq yq hq_ns ≠ 0 := by
          rw [← hQk, ← succ_nsmul, ← hQ_eq, ← mul_nsmul, mul_comm (m / q) (k + 1)]
          exact hm_min ((k + 1) * (m / q)) (Nat.mul_pos (by omega) hmq_pos) hk_mul_lt
        have hxy : ¬ (xₖ = xq ∧ yₖ = (shortWeierstrass a b).negY xq yq) := by
          intro ⟨hx_eq, hy_eq⟩
          apply hadd_ne
          have hP_eq : Point.some xₖ yₖ hₖ = -Point.some xq yq hq_ns := by
            rw [Point.neg_some]; congr 1
          rw [hP_eq, neg_add_cancel]
        have hxy' : ¬ (xₖ = xq ∧ yₖ = -yq) := by rwa [negY_short] at hxy
        have heqk : yₖ ^ 2 = xₖ ^ 3 + a * xₖ + b := (equation_iff_short a b xₖ yₖ).mp hₖ.left
        let x₃ := (shortWeierstrass a b).addX xₖ xq ((shortWeierstrass a b).slope xₖ xq yₖ yq)
        let y₃ := (shortWeierstrass a b).addY xₖ xq yₖ ((shortWeierstrass a b).slope xₖ xq yₖ yq)
        obtain ⟨hy3_ne, happrox, hs3⟩ :=
          add_t_approx hr' heqk heqQ hyk_ne hyq_ne' hxy' rfl rfl htk hsk htq0 hsq0
        have hadd_eq : Point.some xₖ yₖ hₖ + Point.some xq yq hq_ns =
            Point.some x₃ y₃ (nonsingular_add hₖ hq_ns hxy) := Point.add_some hxy
        refine ⟨x₃, y₃, nonsingular_add hₖ hq_ns hxy, ?_, hy3_ne, ?_, hs3, ?_⟩
        · rw [succ_nsmul, hQk, hadd_eq]
        · have hsub : x₃ / y₃ = (x₃ / y₃ - (xₖ / yₖ + xq / yq)) + (xₖ / yₖ + xq / yq) := by ring
          rw [hsub]
          exact valGe_add (valGe_mono (by omega) happrox) (valGe_add htk htq0)
        · have hsub : x₃ / y₃ - ↑(k + 1) * (xq / yq) =
              (x₃ / y₃ - (xₖ / yₖ + xq / yq)) + (xₖ / yₖ - ↑k * (xq / yq)) := by
            push_cast; ring
          rw [hsub]
          exact valGe_add happrox hdiffQ
  have hq_pred_ge1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  obtain ⟨xq', yq', _, hQq, _, _, _, hdiffQ⟩ := hindQ (q - 1) hq_pred_ge1 (by omega)
  have hQq_neg : (q - 1) • Point.some xq yq hq_ns = -Point.some xq yq hq_ns := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul, Nat.sub_add_cancel hq.pos, ← hQ_eq, ← mul_nsmul, mul_comm,
      Nat.mul_div_cancel' hq_dvd, hm_spec.2]
  have hxy_negQ : xq' = xq ∧ yq' = -yq := by
    rw [hQq, Point.neg_some] at hQq_neg
    have h1 := congr_arg (fun P => match P with | Point.zero => (0 : ℚ) | Point.some x _ _ => x) hQq_neg
    have h2 := congr_arg (fun P => match P with | Point.zero => (0 : ℚ) | Point.some _ y _ => y) hQq_neg
    dsimp only at h1 h2
    rw [negY_short] at h2
    exact ⟨h1, h2⟩
  have hval_q : ValGe p (5 * r') (-↑q * (xq / yq)) := by
    have h1 : xq' / yq' - ↑(q - 1) * (xq / yq) = -↑q * (xq / yq) := by
      rw [hxy_negQ.1, hxy_negQ.2, Nat.cast_sub hq.pos, Nat.cast_one]
      ring
    rwa [h1] at hdiffQ
  have hxq0 : xq ≠ 0 := by
    intro hx0; rw [hx0, padicValRat.zero] at hvxq; omega
  have hq_ne : (-↑q : ℚ) * (xq / yq) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.ne_zero)) (div_ne_zero hxq0 hyq_ne')
  rcases hval_q with h0 | hge
  · exact absurd h0 hq_ne
  · rw [padicValRat.mul (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.ne_zero))
      (div_ne_zero hxq0 hyq_ne'), padicValRat.neg, padicValRat.of_nat,
      padicValRat.div hxq0 hyq_ne', hvxq, hvyq] at hge
    have hvp_q : (multiplicity p q : ℤ) ≤ 1 := by
      by_cases hpq : p = q
      · subst hpq
        have h1 : multiplicity q q = 1 := by simp
        omega
      · have hndvd : ¬ (p ∣ q) := fun h => hpq (hq.eq_one_or_self_of_dvd p h |>.resolve_left (Fact.out : Nat.Prime p).ne_one)
        have h0 : multiplicity p q = 0 := multiplicity_eq_zero_of_not_dvd hndvd
        omega
    omega

/-- **Nagell-Lutz theorem (integrality)**: if `P = (x, y) ∈ ℚ × ℚ` is a torsion point on
`y² = x³ + a x + b` (`a, b : ℤ`), then `x, y ∈ ℤ`. -/
theorem nagell_lutz_integrality (a b : ℤ) {x y : ℚ}
    {h : (shortWeierstrass a b).Nonsingular x y}
    (htors : ∃ m : ℕ, 0 < m ∧ m • (Point.some x y h) = 0) :
    ∃ x₀ y₀ : ℤ, x = x₀ ∧ y = y₀ := by
  have hx_den : x.den = 1 := by
    refine den_eq_one_of_forall_valGe fun p hp => ?_
    have : Fact (Nat.Prime p) := ⟨hp⟩
    by_contra hnot
    exact no_torsion_in_filtration (Or.inl hnot) htors
  have hy_den : y.den = 1 := by
    refine den_eq_one_of_forall_valGe fun p hp => ?_
    have : Fact (Nat.Prime p) := ⟨hp⟩
    by_contra hnot
    exact no_torsion_in_filtration (Or.inr hnot) htors
  refine ⟨x.num, y.num, ?_, ?_⟩
  · conv_lhs => rw [← Rat.num_div_den x]
    rw [hx_den, Nat.cast_one, div_one]
  · conv_lhs => rw [← Rat.num_div_den y]
    rw [hy_den, Nat.cast_one, div_one]

/-- **Nagell-Lutz theorem (divisibility)**: if `P = (x₀, y₀)` with `x₀, y₀ : ℤ` is a torsion
point on `y² = x³ + a x + b` (`a, b : ℤ`) with `y₀ ≠ 0`, then `y₀² ∣ 4 a³ + 27 b²`. -/
theorem nagell_lutz_divisibility (a b : ℤ) {x₀ y₀ : ℤ}
    {h : (shortWeierstrass a b).Nonsingular (x₀ : ℚ) (y₀ : ℚ)}
    (htors : ∃ m : ℕ, 0 < m ∧ m • (Point.some (x₀ : ℚ) (y₀ : ℚ) h) = 0)
    (hy0 : y₀ ≠ 0) :
    y₀ ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 := by
  have heq : (y₀ : ℚ) ^ 2 = (x₀ : ℚ) ^ 3 + a * x₀ + b :=
    (equation_iff_short a b x₀ y₀).mp h.left
  have heqZ : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := by exact_mod_cast heq
  have hxy : ¬ ((x₀ : ℚ) = (x₀ : ℚ) ∧ (y₀ : ℚ) = (shortWeierstrass a b).negY x₀ y₀) := by
    intro ⟨_, hy⟩
    rw [negY_short] at hy
    have hyQ : (y₀ : ℚ) = 0 := by linarith
    exact hy0 (Int.cast_eq_zero.mp hyQ)
  let x₂ := (shortWeierstrass a b).addX x₀ x₀ ((shortWeierstrass a b).slope x₀ x₀ y₀ y₀)
  let y₂ := (shortWeierstrass a b).addY x₀ x₀ y₀ ((shortWeierstrass a b).slope x₀ x₀ y₀ y₀)
  have h2_eq : (2 : ℕ) • Point.some (x₀ : ℚ) (y₀ : ℚ) h =
      Point.some x₂ y₂ (nonsingular_add h h hxy) := by
    rw [two_nsmul]
    exact Point.add_some hxy
  have h2_tors : ∃ m : ℕ, 0 < m ∧ m • (Point.some x₂ y₂ (nonsingular_add h h hxy)) = 0 := by
    rcases htors with ⟨m, hm, hm0⟩
    refine ⟨m, hm, ?_⟩
    rw [← h2_eq, ← mul_nsmul, mul_comm, mul_nsmul, hm0, smul_zero]
  obtain ⟨x₂', _, hx₂_int, _⟩ := nagell_lutz_integrality a b h2_tors
  have hyQ : (y₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy0
  have hsl : (shortWeierstrass a b).slope x₀ x₀ y₀ y₀ =
      (3 * (x₀ : ℚ) ^ 2 + a) / (2 * y₀) := by
    have hy_ne_neg : (y₀ : ℚ) ≠ (shortWeierstrass a b).negY x₀ y₀ := by
      rw [negY_short]; intro h'; exact hyQ (by linarith)
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
    simp [shortWeierstrass]
    ring
  have hx₂_eq : (x₂' : ℚ) = ((3 * (x₀ : ℚ) ^ 2 + a) / (2 * y₀)) ^ 2 - 2 * x₀ := by
    rw [← hx₂_int]
    dsimp only [x₂]
    rw [WeierstrassCurve.Affine.addX, hsl]
    simp [shortWeierstrass]
    ring
  have hclearQ : (4 : ℚ) * (y₀ : ℚ) ^ 2 * (x₂' + 2 * x₀) = (3 * (x₀ : ℚ) ^ 2 + a) ^ 2 := by
    rw [hx₂_eq]
    field_simp [hyQ]
    ring
  have hclearZ : 4 * y₀ ^ 2 * (x₂' + 2 * x₀) = (3 * x₀ ^ 2 + a) ^ 2 := by exact_mod_cast hclearQ
  have hdvd : y₀ ^ 2 ∣ (3 * x₀ ^ 2 + a) ^ 2 := ⟨4 * (x₂' + 2 * x₀), by linarith⟩
  have hid : 4 * a ^ 3 + 27 * b ^ 2 =
      (-27 * x₀ ^ 3 - 27 * a * x₀ + 27 * b) * y₀ ^ 2 +
      (3 * x₀ ^ 2 + 4 * a) * (3 * x₀ ^ 2 + a) ^ 2 := by
    rw [heqZ]; ring
  rw [hid]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvd _)

/-- **Nagell-Lutz theorem**: if `P = (x, y) ∈ ℚ × ℚ` is a torsion point on `y² = x³ + a x + b`
(`a, b : ℤ`), then `x, y ∈ ℤ`, and if `y ≠ 0` then `y² ∣ 4 a³ + 27 b²`. -/
theorem nagell_lutz (a b : ℤ) {x y : ℚ}
    {h : (shortWeierstrass a b).Nonsingular x y}
    (htors : ∃ m : ℕ, 0 < m ∧ m • (Point.some x y h) = 0) :
    ∃ x₀ y₀ : ℤ, x = x₀ ∧ y = y₀ ∧ (y₀ ≠ 0 → y₀ ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2) := by
  obtain ⟨x₀, y₀, rfl, rfl⟩ := nagell_lutz_integrality a b htors
  refine ⟨x₀, y₀, rfl, rfl, fun hy0 => nagell_lutz_divisibility a b htors hy0⟩

end PadicFiltration

end NagellLutz

end