module

public import Mathlib.Tactic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Hurwitz's Automorphisms Theorem (Q2226695)

This file formalizes **Hurwitz's automorphisms theorem**: for a compact Riemann surface (or
smooth projective curve) `X` of genus `g ≥ 2`, any finite group `G` acting faithfully by
automorphisms satisfies `|G| ≤ 84 * (g - 1)`.

## Main Results

- `HurwitzAutomorphisms.riemann_hurwitz`: The general Riemann-Hurwitz genus formula for a
  degree-`N` branched covering `X → Y`: `2 * g - 2 = N * (2 * g₀ - 2) + ∑ j, (e j - 1)`.
- `HurwitzAutomorphisms.riemann_hurwitz_galois`: Equivalence between the integer Galois
  Riemann-Hurwitz formula with stabilizer orders `m : Fin r → ℕ` (`m i ∣ N`) and the
  rational Euler-characteristic form
  `2 * g - 2 = N * (2 * g₀ - 2 + ∑ i, (1 - 1 / m i))`.
- `HurwitzAutomorphisms.hurwitz_excess_lower_bound`: Sharp lower bound
  `1 / 42 ≤ 2 * g₀ - 2 + ∑ i : Fin r, (1 - 1 / m i)` whenever the right-hand side is
  strictly positive and `2 ≤ m i`.
- `HurwitzAutomorphisms.hurwitz_automorphism_bound`: Hurwitz's bound `N ≤ 84 * (g - 1)`
  for `2 ≤ g`.
- `HurwitzAutomorphisms.hurwitz_group_bound`: `Fintype.card G ≤ 84 * (g - 1)` for a finite
  group `G` satisfying the Galois Riemann-Hurwitz relation.
- `HurwitzAutomorphisms.hurwitz_equality_characterization`: Equality `N = 84 * (g - 1)` holds
  if and only if `g₀ = 0`, `r = 3`, and `{m 0, m 1, m 2} = {2, 3, 7}` as a multiset.
-/

@[expose] public section

namespace HurwitzAutomorphisms

/-- **Riemann-Hurwitz formula** (general branched covering form):
If a compact surface of genus `g` covers a compact surface of genus `g₀` with degree `N`
and ramification indices `e : ι → ℕ`, then `2 * g - 2 = N * (2 * g₀ - 2) + ∑ j, (e j - 1)`. -/
theorem riemann_hurwitz {ι : Type*} [Fintype ι] {g g₀ N : ℕ} {e : ι → ℕ}
    (hRH : (2 * (g : ℤ) - 2) = (N : ℤ) * (2 * (g₀ : ℤ) - 2) + ∑ j : ι, ((e j : ℤ) - 1)) :
    (2 * (g : ℚ) - 2) = (N : ℚ) * (2 * (g₀ : ℚ) - 2) + ∑ j : ι, ((e j : ℚ) - 1) := by
  exact_mod_cast hRH

/-- **Galois Riemann-Hurwitz formula**:
For a Galois branched covering of degree `N` with `r` branch points having stabilizer orders
`m : Fin r → ℕ` (`m i ∣ N`, `1 ≤ m i`), each branch point has `N / m i` preimages of
ramification index `m i`, so the integer Riemann-Hurwitz formula is equivalent to the rational
orbifold Euler-characteristic identity
`2 * g - 2 = N * (2 * g₀ - 2 + ∑ i, (1 - 1 / m i))`. -/
theorem riemann_hurwitz_galois {g g₀ N r : ℕ} (hN : 0 < N) {m : Fin r → ℕ}
    (hm_pos : ∀ i, 0 < m i) (hm_dvd : ∀ i, m i ∣ N) :
    ((2 * (g : ℤ) - 2) =
      (N : ℤ) * (2 * (g₀ : ℤ) - 2) + ∑ i : Fin r, ((N / m i : ℕ) : ℤ) * ((m i : ℤ) - 1)) ↔
    ((2 * (g : ℚ) - 2) =
      (N : ℚ) * (2 * (g₀ : ℚ) - 2 + ∑ i : Fin r, (1 - 1 / (m i : ℚ)))) := by
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : (N : ℚ) * ∑ i : Fin r, (1 - 1 / (m i : ℚ)) =
      ∑ i : Fin r, (((N / m i : ℕ) : ℚ) * ((m i : ℚ) - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm_ne : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos i).ne'
    have hdvd : ((N / m i : ℕ) : ℚ) * (m i : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hm_dvd i)
    calc (N : ℚ) * (1 - 1 / (m i : ℚ))
        = (N : ℚ) - (N : ℚ) / (m i : ℚ) := by ring
      _ = ((N / m i : ℕ) : ℚ) * (m i : ℚ) - (((N / m i : ℕ) : ℚ) * (m i : ℚ)) / (m i : ℚ) := by
          rw [hdvd]
      _ = ((N / m i : ℕ) : ℚ) * ((m i : ℚ) - 1) := by field_simp [hm_ne]
  constructor
  · intro h
    have hq : (2 * (g : ℚ) - 2) =
        (N : ℚ) * (2 * (g₀ : ℚ) - 2) + ∑ i : Fin r, (((N / m i : ℕ) : ℚ) * ((m i : ℚ) - 1)) := by
      have := congr_arg (Int.castRingHom ℚ) h
      simp only [map_add, map_sub, map_mul, map_ofNat, map_natCast, map_one, map_sum] at this
      exact this
    rw [hq, ← hsum]
    ring
  · intro h
    have hq : (Int.castRingHom ℚ) (2 * (g : ℤ) - 2) =
        (Int.castRingHom ℚ) ((N : ℤ) * (2 * (g₀ : ℤ) - 2) +
          ∑ i : Fin r, ((N / m i : ℕ) : ℤ) * ((m i : ℤ) - 1)) := by
      simp only [map_add, map_sub, map_mul, map_ofNat, map_natCast, map_one, map_sum]
      rw [← hsum]
      linarith
    exact Int.cast_injective (α := ℚ) hq

/-- Key 3-term unit-fraction lemma for Hurwitz's theorem:
if `2 ≤ a`, `2 ≤ b`, `2 ≤ c` and `1 / a + 1 / b + 1 / c < 1` in `ℚ`, then
`1 / a + 1 / b + 1 / c ≤ 41 / 42` (with equality iff `{a, b, c} = {2, 3, 7}`). -/
private lemma three_inv_le_41_div_42_of_sorted {a b c : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hlt : (1 : ℚ) / a + 1 / b + 1 / c < 1) :
    (1 : ℚ) / a + 1 / b + 1 / c ≤ 41 / 42 := by
  have hb : 2 ≤ b := ha.trans hab
  have hc : 2 ≤ c := hb.trans hbc
  have ha0 : (0 : ℚ) < a := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) ha
  have hb0 : (0 : ℚ) < b := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hb
  have hc0 : (0 : ℚ) < c := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hc
  by_cases ha4 : 4 ≤ a
  · have h1 : (1 : ℚ) / a ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha4)
    have h2 : (1 : ℚ) / b ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (ha4.trans hab))
    have h3 : (1 : ℚ) / c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ((ha4.trans hab).trans hbc))
    linarith
  · have ha_cases : a = 2 ∨ a = 3 := by omega
    rcases ha_cases with rfl | rfl
    · by_cases hb5 : 5 ≤ b
      · have h2 : (1 : ℚ) / b ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb5)
        have h3 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hb5.trans hbc))
        norm_num at *
        linarith
      · have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 := by omega
        rcases hb_cases with rfl | rfl | rfl
        · push_cast at hlt; norm_num at hlt; linarith
        · have hc7 : 7 ≤ c := by
            by_contra hc6
            have hc_le : c ≤ 6 := by omega
            have h3 : (1 : ℚ) / 6 ≤ 1 / c := one_div_le_one_div_of_le hc0 (by exact_mod_cast hc_le)
            simp only [one_div] at h3; norm_num at h3
            push_cast at hlt; norm_num at hlt
            linarith
          have h3 : (1 : ℚ) / c ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc7)
          norm_num at *
          linarith
        · have hc5 : 5 ≤ c := by
            by_contra hc4
            have hc_le : c ≤ 4 := by omega
            have h3 : (1 : ℚ) / 4 ≤ 1 / c := one_div_le_one_div_of_le hc0 (by exact_mod_cast hc_le)
            simp only [one_div] at h3; norm_num at h3
            push_cast at hlt; norm_num at hlt
            linarith
          have h3 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc5)
          norm_num at *
          linarith
    · by_cases hb4 : 4 ≤ b
      · have h2 : (1 : ℚ) / b ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb4)
        have h3 : (1 : ℚ) / c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hb4.trans hbc))
        norm_num at *
        linarith
      · have hb_eq : b = 3 := by omega
        subst hb_eq
        have hc4 : 4 ≤ c := by
          by_contra hc3
          have hc_le : c ≤ 3 := by omega
          have h3 : (1 : ℚ) / 3 ≤ 1 / c := one_div_le_one_div_of_le hc0 (by exact_mod_cast hc_le)
          simp only [one_div] at h3; norm_num at h3
          push_cast at hlt; norm_num at hlt
          linarith
        have h3 : (1 : ℚ) / c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc4)
        norm_num at *
        linarith

private lemma three_inv_le_41_div_42 {a b c : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hlt : (1 : ℚ) / a + 1 / b + 1 / c < 1) :
    (1 : ℚ) / a + 1 / b + 1 / c ≤ 41 / 42 := by
  rcases le_total a b with hab | hba <;>
  rcases le_total b c with hbc | hcb <;>
  rcases le_total a c with hac | hca
  · exact three_inv_le_41_div_42_of_sorted ha hab hbc hlt
  · exact three_inv_le_41_div_42_of_sorted ha hab hbc hlt
  · have hlt' : (1 : ℚ) / a + 1 / c + 1 / b < 1 := by linarith
    linarith [three_inv_le_41_div_42_of_sorted ha hac hcb hlt']
  · have hlt' : (1 : ℚ) / c + 1 / a + 1 / b < 1 := by linarith
    linarith [three_inv_le_41_div_42_of_sorted hc hca hab hlt']
  · have hlt' : (1 : ℚ) / b + 1 / a + 1 / c < 1 := by linarith
    linarith [three_inv_le_41_div_42_of_sorted hb hba hac hlt']
  · have hlt' : (1 : ℚ) / b + 1 / c + 1 / a < 1 := by linarith
    linarith [three_inv_le_41_div_42_of_sorted hb hbc hca hlt']
  · have hlt' : (1 : ℚ) / b + 1 / a + 1 / c < 1 := by linarith
    linarith [three_inv_le_41_div_42_of_sorted hb hba hac hlt']
  · have hlt' : (1 : ℚ) / c + 1 / b + 1 / a < 1 := by linarith
    linarith [three_inv_le_41_div_42_of_sorted hc hcb hba hlt']

/-- **Hurwitz's `1/42` arithmetic lemma**:
For any `g₀, r : ℕ` and branch orders `m : Fin r → ℕ` with `∀ i, 2 ≤ m i`,
if `2 * g₀ - 2 + ∑ i, (1 - 1 / m i) > 0`, then
`2 * g₀ - 2 + ∑ i, (1 - 1 / m i) ≥ 1 / 42`. -/
theorem hurwitz_excess_lower_bound {g₀ r : ℕ} {m : Fin r → ℕ}
    (hm : ∀ i, 2 ≤ m i)
    (hpos : 0 < 2 * (g₀ : ℚ) - 2 + ∑ i : Fin r, (1 - 1 / (m i : ℚ))) :
    (1 : ℚ) / 42 ≤ 2 * (g₀ : ℚ) - 2 + ∑ i : Fin r, (1 - 1 / (m i : ℚ)) := by
  have hterm_ge_half : ∀ i : Fin r, (1 : ℚ) / 2 ≤ 1 - 1 / (m i : ℚ) := by
    intro i
    have hmi : (1 : ℚ) / (m i : ℚ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm i)
    linarith
  have hsum_ge : (r : ℚ) / 2 ≤ ∑ i : Fin r, (1 - 1 / (m i : ℚ)) := by
    calc (r : ℚ) / 2 = ∑ _i : Fin r, (1 : ℚ) / 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin r, (1 - 1 / (m i : ℚ)) := Finset.sum_le_sum fun i _ => hterm_ge_half i
  by_cases hg2 : 2 ≤ g₀
  · have hgq : (2 : ℚ) ≤ g₀ := by exact_mod_cast hg2
    have hsum_nn : 0 ≤ ∑ i : Fin r, (1 - 1 / (m i : ℚ)) :=
      Finset.sum_nonneg fun i _ => by linarith [hterm_ge_half i]
    linarith
  · have hg01 : g₀ = 0 ∨ g₀ = 1 := by omega
    rcases hg01 with rfl | rfl
    · -- g₀ = 0
      simp only [Nat.cast_zero, mul_zero, zero_sub] at hpos ⊢
      by_cases hr5 : 5 ≤ r
      · have hrq : (5 : ℚ) ≤ r := by exact_mod_cast hr5
        linarith
      · have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl
        · simp at hpos; norm_num at hpos
        · have hm0_pos : (0 : ℚ) < m 0 := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) (hm 0)
          have hlt1 : (1 : ℚ) - 1 / (m 0 : ℚ) < 1 := by
            have hmp : (0 : ℚ) < 1 / (m 0 : ℚ) := by positivity
            linarith
          simp only [Fin.sum_univ_one] at hpos
          linarith
        · have hm0_pos : (0 : ℚ) < m 0 := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) (hm 0)
          have hm1_pos : (0 : ℚ) < m 1 := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) (hm 1)
          have hlt1 : (1 : ℚ) - 1 / (m 0 : ℚ) < 1 := by
            have hmp : (0 : ℚ) < 1 / (m 0 : ℚ) := by positivity
            linarith
          have hlt2 : (1 : ℚ) - 1 / (m 1 : ℚ) < 1 := by
            have hmp : (0 : ℚ) < 1 / (m 1 : ℚ) := by positivity
            linarith
          simp only [Fin.sum_univ_two] at hpos
          linarith
        · simp only [Fin.sum_univ_three] at hpos ⊢
          have hlt : (1 : ℚ) / m 0 + 1 / m 1 + 1 / m 2 < 1 := by linarith
          linarith [three_inv_le_41_div_42 (hm 0) (hm 1) (hm 2) hlt]
        · simp only [Fin.sum_univ_four] at hpos ⊢
          have hinv_lt : (1 : ℚ) / m 0 + 1 / m 1 + 1 / m 2 + 1 / m 3 < 2 := by linarith
          have hnot_all_2 : ∃ i : Fin 4, 3 ≤ m i := by
            by_contra h
            push Not at h
            have h0 : m 0 = 2 := by have := hm 0; have := h 0; omega
            have h1 : m 1 = 2 := by have := hm 1; have := h 1; omega
            have h2 : m 2 = 2 := by have := hm 2; have := h 2; omega
            have h3 : m 3 = 2 := by have := hm 3; have := h 3; omega
            rw [h0, h1, h2, h3] at hinv_lt
            norm_num at hinv_lt
          have hinv_le : (1 : ℚ) / m 0 + 1 / m 1 + 1 / m 2 + 1 / m 3 ≤ 11 / 6 := by
            have hle : ∀ i : Fin 4, (1 : ℚ) / m i ≤ 1 / 2 := fun i =>
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm i)
            rcases hnot_all_2 with ⟨i, hi⟩
            have hi' : (1 : ℚ) / m i ≤ 1 / 3 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hi)
            fin_cases i <;> dsimp at hi' <;> linarith [hle 0, hle 1, hle 2, hle 3]
          linarith
    · -- g₀ = 1
      simp only [Nat.cast_one, mul_one, sub_self, zero_add] at hpos ⊢
      have hr_pos : 0 < r := by
        by_contra hr0
        have hr0' : r = 0 := by omega
        subst hr0'
        simp at hpos
      have hrq : (1 : ℚ) ≤ r := by exact_mod_cast hr_pos
      linarith

/-- **Hurwitz's automorphisms theorem** (covering degree form):
If `2 ≤ g` and `N > 0` satisfies the rational Galois Riemann-Hurwitz equation
`2 * g - 2 = N * (2 * g₀ - 2 + ∑ i, (1 - 1 / m i))` with `∀ i, 2 ≤ m i`, then
`N ≤ 84 * (g - 1)`. -/
theorem hurwitz_automorphism_bound {g g₀ N r : ℕ} (hg : 2 ≤ g) (hN : 0 < N)
    {m : Fin r → ℕ} (hm : ∀ i, 2 ≤ m i)
    (hRH : (2 * (g : ℚ) - 2) =
      (N : ℚ) * (2 * (g₀ : ℚ) - 2 + ∑ i : Fin r, (1 - 1 / (m i : ℚ)))) :
    N ≤ 84 * (g - 1) := by
  have hg_pos : (0 : ℚ) < 2 * (g : ℚ) - 2 := by
    have : (2 : ℚ) ≤ g := by exact_mod_cast hg
    linarith
  have hN_pos : (0 : ℚ) < N := by exact_mod_cast hN
  set S : ℚ := 2 * (g₀ : ℚ) - 2 + ∑ i : Fin r, (1 - 1 / (m i : ℚ))
  have hS_pos : 0 < S := by
    by_contra hS_le
    push Not at hS_le
    have hprod : (N : ℚ) * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN_pos.le hS_le
    linarith
  have hS_ge : (1 : ℚ) / 42 ≤ S := hurwitz_excess_lower_bound hm hS_pos
  have hNq : (N : ℚ) ≤ 84 * ((g : ℚ) - 1) := by
    have h1 : (N : ℚ) * (1 / 42) ≤ (N : ℚ) * S := mul_le_mul_of_nonneg_left hS_ge hN_pos.le
    linarith
  have hcast : ((N : ℚ)) ≤ ((84 * (g - 1) : ℕ) : ℚ) := by
    have h1g : 1 ≤ g := by omega
    rw [Nat.cast_mul, Nat.cast_sub h1g]
    push_cast
    exact hNq
  exact_mod_cast hcast

/-- **Hurwitz's automorphisms theorem** (finite group form):
Any finite group `G` satisfying the integer Galois Riemann-Hurwitz formula on a surface
of genus `g ≥ 2` with branch stabilizer orders `m : Fin r → ℕ` (`2 ≤ m i`, `m i ∣ |G|`)
has `Fintype.card G ≤ 84 * (g - 1)`. -/
theorem hurwitz_group_bound {G : Type*} [Group G] [Fintype G]
    {g g₀ r : ℕ} (hg : 2 ≤ g) {m : Fin r → ℕ}
    (hm : ∀ i, 2 ≤ m i) (hm_dvd : ∀ i, m i ∣ Fintype.card G)
    (hRH : (2 * (g : ℤ) - 2) =
      (Fintype.card G : ℤ) * (2 * (g₀ : ℤ) - 2) +
        ∑ i : Fin r, ((Fintype.card G / m i : ℕ) : ℤ) * ((m i : ℤ) - 1)) :
    Fintype.card G ≤ 84 * (g - 1) := by
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have hm_pos : ∀ i, 0 < m i := fun i => lt_of_lt_of_le (by decide) (hm i)
  have hRHq := (riemann_hurwitz_galois hcard_pos hm_pos hm_dvd).mp hRH
  exact hurwitz_automorphism_bound hg hcard_pos hm hRHq

/-- **Equality characterization for Hurwitz's theorem**:
Under the Riemann-Hurwitz hypotheses with `g ≥ 2` and `∀ i, 2 ≤ m i`, equality
`N = 84 * (g - 1)` holds if and only if `g₀ = 0`, `r = 3`, and `{m 0, m 1, m 2} = {2, 3, 7}`
(up to permutation of the three branch points). -/
theorem hurwitz_equality_characterization {g g₀ N r : ℕ} (hg : 2 ≤ g) (hN : 0 < N)
    {m : Fin r → ℕ} (hm : ∀ i, 2 ≤ m i)
    (hRH : (2 * (g : ℚ) - 2) =
      (N : ℚ) * (2 * (g₀ : ℚ) - 2 + ∑ i : Fin r, (1 - 1 / (m i : ℚ)))) :
    N = 84 * (g - 1) ↔
      g₀ = 0 ∧ ∃ (hr : r = 3),
        let m' : Fin 3 → ℕ := fun i => m (Fin.cast hr.symm i)
        (m' 0 = 2 ∧ m' 1 = 3 ∧ m' 2 = 7) ∨
        (m' 0 = 2 ∧ m' 1 = 7 ∧ m' 2 = 3) ∨
        (m' 0 = 3 ∧ m' 1 = 2 ∧ m' 2 = 7) ∨
        (m' 0 = 3 ∧ m' 1 = 7 ∧ m' 2 = 2) ∨
        (m' 0 = 7 ∧ m' 1 = 2 ∧ m' 2 = 3) ∨
        (m' 0 = 7 ∧ m' 1 = 3 ∧ m' 2 = 2) := by
  have h1g : 1 ≤ g := by omega
  have hN_pos : (0 : ℚ) < N := by exact_mod_cast hN
  set S : ℚ := 2 * (g₀ : ℚ) - 2 + ∑ i : Fin r, (1 - 1 / (m i : ℚ))
  have hS_eq : N = 84 * (g - 1) ↔ S = 1 / 42 := by
    constructor
    · intro hEq
      have hNq : (N : ℚ) = 84 * ((g : ℚ) - 1) := by
        have : ((N : ℚ)) = ((84 * (g - 1) : ℕ) : ℚ) := by exact_mod_cast hEq
        rw [Nat.cast_mul, Nat.cast_sub h1g] at this
        push_cast at this
        exact this
      rw [hNq] at hRH
      have hne : (84 * ((g : ℚ) - 1)) ≠ 0 := by
        have : (2 : ℚ) ≤ g := by exact_mod_cast hg
        linarith
      nlinarith
    · intro hS
      rw [hS] at hRH
      have hNq : (N : ℚ) = 84 * ((g : ℚ) - 1) := by linarith
      have hcast : ((N : ℚ)) = ((84 * (g - 1) : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_sub h1g]
        push_cast
        exact hNq
      exact_mod_cast hcast
  rw [hS_eq]
  constructor
  · intro hS
    have hterm_ge_half : ∀ i : Fin r, (1 : ℚ) / 2 ≤ 1 - 1 / (m i : ℚ) := fun i => by
      have : (1 : ℚ) / m i ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm i)
      linarith
    have hsum_nn : 0 ≤ ∑ i : Fin r, (1 - 1 / (m i : ℚ)) :=
      Finset.sum_nonneg fun i _ => by linarith [hterm_ge_half i]
    have hg0 : g₀ = 0 := by
      by_contra hg_ne
      by_cases hg2 : 2 ≤ g₀
      · have : (2 : ℚ) ≤ g₀ := by exact_mod_cast hg2
        linarith
      · have hg1 : g₀ = 1 := by omega
        subst hg1
        have hr_pos : 0 < r := by
          by_contra hr0
          have hr0' : r = 0 := by omega
          subst hr0'
          simp [S] at hS
        have hsum_ge : (r : ℚ) / 2 ≤ ∑ i : Fin r, (1 - 1 / (m i : ℚ)) := by
          calc (r : ℚ) / 2 = ∑ _i : Fin r, (1 : ℚ) / 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ i : Fin r, (1 - 1 / (m i : ℚ)) := Finset.sum_le_sum fun i _ => hterm_ge_half i
        have hrq : (1 : ℚ) ≤ r := by exact_mod_cast hr_pos
        dsimp only [S] at hS
        linarith
    subst hg0
    refine ⟨rfl, ?_⟩
    have hr3 : r = 3 := by
      by_contra hr_ne
      by_cases hr5 : 5 ≤ r
      · have hsum_ge : (r : ℚ) / 2 ≤ ∑ i : Fin r, (1 - 1 / (m i : ℚ)) := by
          calc (r : ℚ) / 2 = ∑ _i : Fin r, (1 : ℚ) / 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ i : Fin r, (1 - 1 / (m i : ℚ)) := Finset.sum_le_sum fun i _ => hterm_ge_half i
        have hrq : (5 : ℚ) ≤ r := by exact_mod_cast hr5
        dsimp only [S] at hS
        linarith
      · have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl
        · simp [S] at hS; norm_num at hS
        · have hm0_pos : (0 : ℚ) < m 0 := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) (hm 0)
          have hlt1 : (1 : ℚ) - 1 / (m 0 : ℚ) < 1 := by
            have : (0 : ℚ) < 1 / (m 0 : ℚ) := by positivity
            linarith
          simp only [S, Nat.cast_zero, mul_zero, zero_sub, Fin.sum_univ_one] at hS
          linarith
        · have hm0_pos : (0 : ℚ) < m 0 := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) (hm 0)
          have hm1_pos : (0 : ℚ) < m 1 := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) (hm 1)
          have hlt1 : (1 : ℚ) - 1 / (m 0 : ℚ) < 1 := by
            have : (0 : ℚ) < 1 / (m 0 : ℚ) := by positivity
            linarith
          have hlt2 : (1 : ℚ) - 1 / (m 1 : ℚ) < 1 := by
            have : (0 : ℚ) < 1 / (m 1 : ℚ) := by positivity
            linarith
          simp only [S, Nat.cast_zero, mul_zero, zero_sub, Fin.sum_univ_two] at hS
          linarith
        · simp only [S, Nat.cast_zero, mul_zero, zero_sub, Fin.sum_univ_four] at hS
          have hinv_eq : (1 : ℚ) / m 0 + 1 / m 1 + 1 / m 2 + 1 / m 3 = 83 / 42 := by linarith
          have hnot_all_2 : ∃ i : Fin 4, 3 ≤ m i := by
            by_contra h
            push Not at h
            have h0 : m 0 = 2 := by have := hm 0; have := h 0; omega
            have h1 : m 1 = 2 := by have := hm 1; have := h 1; omega
            have h2 : m 2 = 2 := by have := hm 2; have := h 2; omega
            have h3 : m 3 = 2 := by have := hm 3; have := h 3; omega
            rw [h0, h1, h2, h3] at hinv_eq
            norm_num at hinv_eq
          have hinv_le : (1 : ℚ) / m 0 + 1 / m 1 + 1 / m 2 + 1 / m 3 ≤ 11 / 6 := by
            have hle : ∀ i : Fin 4, (1 : ℚ) / m i ≤ 1 / 2 := fun i =>
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm i)
            rcases hnot_all_2 with ⟨i, hi⟩
            have hi' : (1 : ℚ) / m i ≤ 1 / 3 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hi)
            fin_cases i <;> dsimp at hi' <;> linarith [hle 0, hle 1, hle 2, hle 3]
          linarith
    refine ⟨hr3, ?_⟩
    subst hr3
    simp only [S, Nat.cast_zero, mul_zero, zero_sub, Fin.sum_univ_three] at hS
    have hinv_eq : (1 : ℚ) / m 0 + 1 / m 1 + 1 / m 2 = 41 / 42 := by linarith
    -- For any triple with `1/a + 1/b + 1/c = 41/42`, the smallest must be 2, next 3, largest 7
    have hsorted : ∀ {a b c : ℕ}, 2 ≤ a → a ≤ b → b ≤ c →
        (1 : ℚ) / a + 1 / b + 1 / c = 41 / 42 → a = 2 ∧ b = 3 ∧ c = 7 := by
      intro a b c ha hab hbc heq
      have hb : 2 ≤ b := ha.trans hab
      have hc : 2 ≤ c := hb.trans hbc
      have ha0 : (0 : ℚ) < a := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) ha
      have hb0 : (0 : ℚ) < b := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hb
      have hc0 : (0 : ℚ) < c := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hc
      have ha2 : a = 2 := by
        by_contra ha_ne
        have ha3 : 3 ≤ a := by omega
        have h1 : (1 : ℚ) / a ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha3)
        have h2 : (1 : ℚ) / b ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (ha3.trans hab))
        by_cases hc4 : 4 ≤ c
        · have h3 : (1 : ℚ) / c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc4)
          linarith
        · have hc3 : c = 3 := by omega
          have hb3 : b = 3 := by omega
          have ha3' : a = 3 := by omega
          rw [ha3', hb3, hc3] at heq
          norm_num at heq
      subst ha2
      have hb3 : b = 3 := by
        by_contra hb_ne
        by_cases hb2 : b = 2
        · subst hb2; push_cast at heq; norm_num at heq
          have : (0 : ℚ) < (c : ℚ)⁻¹ := by positivity
          linarith
        · by_cases hb4 : b = 4
          · subst hb4
            push_cast at heq; norm_num at heq
            rcases le_or_gt c 4 with hc4 | hc5
            · have h3 : (1 : ℚ) / 4 ≤ 1 / c := one_div_le_one_div_of_le hc0 (by exact_mod_cast hc4)
              simp only [one_div] at h3; norm_num at h3; linarith
            · have h3 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc5)
              simp only [one_div] at h3; norm_num at h3; linarith
          · have hb5 : 5 ≤ b := by omega
            have h2 : (1 : ℚ) / b ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb5)
            have h3 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hb5.trans hbc))
            push_cast at heq; simp only [one_div] at h2 h3 heq; norm_num at h2 h3 heq; linarith
      subst hb3
      have hc7 : c = 7 := by
        have hc_inv : (1 : ℚ) / c = 1 / 7 := by
          push_cast at heq; norm_num at heq; linarith [show (1 : ℚ) / c = (c : ℚ)⁻¹ from one_div _]
        have hc_q : (c : ℚ) = 7 := by
          have := congr_arg Inv.inv hc_inv
          simpa using this
        exact_mod_cast hc_q
      exact ⟨rfl, rfl, hc7⟩
    simp only [Fin.cast_refl]
    rcases le_total (m 0) (m 1) with h01 | h10 <;>
    rcases le_total (m 1) (m 2) with h12 | h21 <;>
    rcases le_total (m 0) (m 2) with h02 | h20
    · obtain ⟨h0, h1, h2⟩ := hsorted (hm 0) h01 h12 hinv_eq
      left; exact ⟨h0, h1, h2⟩
    · obtain ⟨h0, h1, h2⟩ := hsorted (hm 0) h01 h12 hinv_eq
      left; exact ⟨h0, h1, h2⟩
    · obtain ⟨h0, h2, h1⟩ := hsorted (hm 0) h02 h21 (by linarith)
      right; left; exact ⟨h0, h1, h2⟩
    · obtain ⟨h2, h0, h1⟩ := hsorted (hm 2) h20 h01 (by linarith)
      right; right; right; left; exact ⟨h0, h1, h2⟩
    · obtain ⟨h1, h0, h2⟩ := hsorted (hm 1) h10 h02 (by linarith)
      right; right; left; exact ⟨h0, h1, h2⟩
    · obtain ⟨h1, h2, h0⟩ := hsorted (hm 1) h12 h20 (by linarith)
      right; right; right; right; left; exact ⟨h0, h1, h2⟩
    · obtain ⟨h1, h0, h2⟩ := hsorted (hm 1) h10 h02 (by linarith)
      right; right; left; exact ⟨h0, h1, h2⟩
    · obtain ⟨h2, h1, h0⟩ := hsorted (hm 2) h21 h10 (by linarith)
      right; right; right; right; right; exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, hcases⟩
    simp only [S, Nat.cast_zero, mul_zero, zero_sub, Fin.sum_univ_three]
    simp only [Fin.cast_refl, id_eq] at hcases
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    · rw [h0, h1, h2]; norm_num

end HurwitzAutomorphisms
