module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Jacobi's four-square theorem

This file proves Jacobi's four-square theorem (`Q3527095` in the Xerj Math observatory):

For every positive integer `n`, the number of ordered 4-tuples `(a, b, c, d) ∈ ℤ⁴` with
`a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n` equals `8 * ∑ d ∈ n.divisors.filter (¬ 4 ∣ ·), d`.

The proof follows Hurwitz's quaternion method:

1. Reduce all `n ≥ 1` to odd `n` via elementary bijections `r₄(2n) = 3 r₄(n)` for odd `n`
   and `r₄(2n) = r₄(n)` for even `n`.
2. Define the Hurwitz quaternion ring `Hurwitz` (represented via doubled coordinates
   `(a, b, c, d) ∈ ℤ⁴` of equal parity) with norm `N(α) = (a² + b² + c² + d²) / 4` and
   right Euclidean division.
3. Show that for odd `n`, `H(n) = 3 * r₄(n)`, so `r₄(n) = 8 * (H(n) / 24)` where `H(n) / 24`
   counts left-associate classes of Hurwitz quaternions of norm `n`.
4. Prove multiplicativity of `H(n) / 24` on coprime odd integers via right GCD, compute
   `H(p) / 24 = p + 1` for odd primes `p` via the ring isomorphism
   `Hurwitz / p · Hurwitz ≃+* M₂(ZMod p)`, and deduce `H(p^k) / 24 = ∑ i ≤ k, p^i` by
   induction on `k`.

Main results:

* `JacobiFourSquares.r4`: the representation count `r₄(n)`.
* `JacobiFourSquares.jacobi_four_squares`: `r4 n = 8 * ∑ d ∈ n.divisors.filter (¬ 4 ∣ ·), d`.
* `JacobiFourSquares.natCard_sum_four_squares`: `Nat.card` form over `Fin 4 → ℤ`.
-/

open Finset

namespace JacobiFourSquares

/-! ### Part 1: Representation count `r4` and reduction to odd `n` -/

private def S4 (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ
    Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
      fun x => x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = (n : ℤ)

private lemma mem_S4_iff {n : ℕ} {x : ℤ × ℤ × ℤ × ℤ} :
    x ∈ S4 n ↔ x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = (n : ℤ) := by
  simp only [S4, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have h1 : x.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]
  have h2 : x.2.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]
  have h3 : x.2.2.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.2]
  have h4 : x.2.2.2 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.1]
  have hle : ∀ t : ℤ, t ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ t ∧ t ≤ (n : ℤ) := by
    intro t ht
    have hnn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    constructor <;> nlinarith
  exact ⟨hle _ h1, hle _ h2, hle _ h3, hle _ h4⟩

private lemma sq_mod_four (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases this with h | h | h | h
  · left; rw [sq, Int.mul_emod, h]; norm_num
  · right; rw [sq, Int.mul_emod, h]; norm_num
  · left; rw [sq, Int.mul_emod, h]; norm_num
  · right; rw [sq, Int.mul_emod, h]; norm_num

private lemma parity_of_sum_four_sq_mod_four {a b c d : ℤ} {k : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k) :
    a % 2 = b % 2 ∧ b % 2 = c % 2 ∧ c % 2 = d % 2 := by
  have ha := sq_mod_four a
  have hb := sq_mod_four b
  have hc := sq_mod_four c
  have hd := sq_mod_four d
  have hsum : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 4 = 0 := by rw [h]; omega
  have h1 : a ^ 2 % 4 = b ^ 2 % 4 ∧ b ^ 2 % 4 = c ^ 2 % 4 ∧ c ^ 2 % 4 = d ^ 2 % 4 := by omega
  have hpar : ∀ t : ℤ, t ^ 2 % 4 = 0 ↔ t % 2 = 0 := by
    intro t
    have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases this with ht | ht | ht | ht <;> simp [sq, Int.mul_emod, ht] <;> omega
  have pa := hpar a; have pb := hpar b; have pc := hpar c; have pd := hpar d
  omega

private lemma card_S4_two_mul_of_even {n : ℕ} (hn : Even n) :
    (S4 (2 * n)).card = (S4 n).card := by
  obtain ⟨k, rfl⟩ := hn
  refine Finset.card_bij (fun x _ => ((x.1 + x.2.1) / 2, (x.1 - x.2.1) / 2,
      (x.2.2.1 + x.2.2.2) / 2, (x.2.2.1 - x.2.2.2) / 2)) ?_ ?_ ?_
  · intro ⟨a, b, c, d⟩ hx
    rw [mem_S4_iff] at hx ⊢
    dsimp only at hx ⊢
    have hk4 : ((2 * (k + k) : ℕ) : ℤ) = 4 * (k : ℤ) := by push_cast; ring
    have hpar := parity_of_sum_four_sq_mod_four (k := k) (hk4 ▸ hx)
    obtain ⟨u, hu⟩ : ∃ u : ℤ, a + b = 2 * u := ⟨(a + b) / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v : ℤ, a - b = 2 * v := ⟨(a - b) / 2, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w : ℤ, c + d = 2 * w := ⟨(c + d) / 2, by omega⟩
    obtain ⟨z, hz⟩ : ∃ z : ℤ, c - d = 2 * z := ⟨(c - d) / 2, by omega⟩
    rw [hu, hv, hw, hz]
    simp only [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    have hsq : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
        (a + b) ^ 2 + (a - b) ^ 2 + (c + d) ^ 2 + (c - d) ^ 2 := by ring
    rw [hu, hv, hw, hz, hx] at hsq
    push_cast at hsq ⊢
    linarith
  · intro ⟨a₁, b₁, c₁, d₁⟩ hx₁ ⟨a₂, b₂, c₂, d₂⟩ hx₂ heq
    rw [mem_S4_iff] at hx₁ hx₂
    dsimp only at hx₁ hx₂ heq
    have hk4 : ((2 * (k + k) : ℕ) : ℤ) = 4 * (k : ℤ) := by push_cast; ring
    have hp₁ := parity_of_sum_four_sq_mod_four (k := k) (hk4 ▸ hx₁)
    have hp₂ := parity_of_sum_four_sq_mod_four (k := k) (hk4 ▸ hx₂)
    simp only [Prod.mk.injEq] at heq ⊢
    omega
  · intro ⟨u, v, w, z⟩ hy
    rw [mem_S4_iff] at hy
    refine ⟨(u + v, u - v, w + z, w - z), ?_, ?_⟩
    · rw [mem_S4_iff]
      push_cast at hy ⊢
      nlinarith
    · simp only [Prod.mk.injEq]; omega

private lemma card_S4_two_mul_of_odd {n : ℕ} (hn : Odd n) :
    (S4 (2 * n)).card = 3 * (S4 n).card := by
  have h3 : (Finset.univ ×ˢ S4 n : Finset (Fin 3 × (ℤ × ℤ × ℤ × ℤ))).card = 3 * (S4 n).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← h3]
  symm
  let f : Fin 3 × (ℤ × ℤ × ℤ × ℤ) → ℤ × ℤ × ℤ × ℤ := fun ⟨idx, u, v, w, z⟩ =>
    match idx with
    | 0 => (u + v, u - v, w + z, w - z)
    | 1 => (u + v, w + z, u - v, w - z)
    | 2 => (u + v, w + z, w - z, u - v)
  refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
  · intro ⟨idx, u, v, w, z⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_S4_iff] at hp
    rw [mem_S4_iff]
    fin_cases idx <;> simp only [f] <;> push_cast at hp ⊢ <;> nlinarith
  · intro ⟨idx₁, u₁, v₁, w₁, z₁⟩ hp₁ ⟨idx₂, u₂, v₂, w₂, z₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_S4_iff] at hp₁ hp₂
    have hpar_neq : ∀ {u v w z : ℤ}, u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2 = (n : ℤ) →
        (u + v) % 2 ≠ (w + z) % 2 := by
      intro u v w z hsum hev
      obtain ⟨m, hm⟩ := hn
      have hsq : ∀ t : ℤ, t ^ 2 % 2 = t % 2 := by
        intro t
        have : t % 2 = 0 ∨ t % 2 = 1 := by omega
        rcases this with ht | ht <;> simp [sq, Int.mul_emod, ht]
      have h1 : (u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2) % 2 = 1 := by
        rw [hsum, hm]; push_cast; omega
      have h2 := hsq u; have h3 := hsq v; have h4 := hsq w; have h5 := hsq z
      omega
    have hneq₁ := hpar_neq hp₁
    have hneq₂ := hpar_neq hp₂
    fin_cases idx₁ <;> fin_cases idx₂ <;> simp only [f, Prod.mk.injEq] at heq
    · refine Prod.ext rfl (by simp only [Prod.mk.injEq]; omega)
    · omega
    · omega
    · omega
    · refine Prod.ext rfl (by simp only [Prod.mk.injEq]; omega)
    · omega
    · omega
    · omega
    · refine Prod.ext rfl (by simp only [Prod.mk.injEq]; omega)
  · intro ⟨a, b, c, d⟩ hx
    rw [mem_S4_iff] at hx
    obtain ⟨m, hm⟩ := hn
    have hmod4 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 4 = 2 := by
      rw [hx, hm]; push_cast; omega
    have ha := sq_mod_four a
    have hb := sq_mod_four b
    have hc := sq_mod_four c
    have hd := sq_mod_four d
    have hpar : ∀ t : ℤ, t ^ 2 % 4 = 0 ↔ t % 2 = 0 := by
      intro t
      have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
      rcases this with ht | ht | ht | ht <;> simp [sq, Int.mul_emod, ht] <;> omega
    have pa := hpar a; have pb := hpar b; have pc := hpar c; have pd := hpar d
    by_cases hab : a % 2 = b % 2
    · have hcd : c % 2 = d % 2 := by omega
      refine ⟨(0, (a + b) / 2, (a - b) / 2, (c + d) / 2, (c - d) / 2), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_S4_iff]
        obtain ⟨u, hu⟩ : 2 ∣ a + b := by omega
        obtain ⟨v, hv⟩ : 2 ∣ a - b := by omega
        obtain ⟨w, hw⟩ : 2 ∣ c + d := by omega
        obtain ⟨z, hz⟩ : 2 ∣ c - d := by omega
        rw [hu, hv, hw, hz]
        simp only [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
        have hsq : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
            (a + b) ^ 2 + (a - b) ^ 2 + (c + d) ^ 2 + (c - d) ^ 2 := by ring
        rw [hu, hv, hw, hz, hx] at hsq; push_cast at hsq; linarith
      · simp only [f, Prod.mk.injEq]; omega
    · by_cases hac : a % 2 = c % 2
      · have hbd : b % 2 = d % 2 := by omega
        refine ⟨(1, (a + c) / 2, (a - c) / 2, (b + d) / 2, (b - d) / 2), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_S4_iff]
          obtain ⟨u, hu⟩ : 2 ∣ a + c := by omega
          obtain ⟨v, hv⟩ : 2 ∣ a - c := by omega
          obtain ⟨w, hw⟩ : 2 ∣ b + d := by omega
          obtain ⟨z, hz⟩ : 2 ∣ b - d := by omega
          rw [hu, hv, hw, hz]
          simp only [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
          have hsq : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
              (a + c) ^ 2 + (a - c) ^ 2 + (b + d) ^ 2 + (b - d) ^ 2 := by ring
          rw [hu, hv, hw, hz, hx] at hsq; push_cast at hsq; linarith
        · simp only [f, Prod.mk.injEq]; omega
      · have had : a % 2 = d % 2 := by omega
        have hbc : b % 2 = c % 2 := by omega
        refine ⟨(2, (a + d) / 2, (a - d) / 2, (b + c) / 2, (b - c) / 2), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_S4_iff]
          obtain ⟨u, hu⟩ : 2 ∣ a + d := by omega
          obtain ⟨v, hv⟩ : 2 ∣ a - d := by omega
          obtain ⟨w, hw⟩ : 2 ∣ b + c := by omega
          obtain ⟨z, hz⟩ : 2 ∣ b - c := by omega
          rw [hu, hv, hw, hz]
          simp only [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
          have hsq : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
              (a + d) ^ 2 + (a - d) ^ 2 + (b + c) ^ 2 + (b - c) ^ 2 := by ring
          rw [hu, hv, hw, hz, hx] at hsq; push_cast at hsq; linarith
        · simp only [f, Prod.mk.injEq]; omega

private lemma sum_divisors_not_dvd_four_two_mul_of_even {n : ℕ} (hn : Even n) (hn0 : 0 < n) :
    ∑ d ∈ (2 * n).divisors.filter (fun d => ¬ 4 ∣ d), d =
      ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d := by
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, h4⟩
    refine ⟨⟨?_, by omega⟩, h4⟩
    obtain ⟨k, rfl⟩ := hn
    by_cases h2 : 2 ∣ d
    · obtain ⟨e, rfl⟩ := h2
      have he_odd : Odd e := by
        rw [Nat.odd_iff]
        omega
      have he_dvd : e ∣ 2 * k := by
        have h1 : 2 * e ∣ 2 * (2 * k) := by rwa [← two_mul] at hd
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h1
      have he_dvd_k : e ∣ k :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.dvd_of_dvd_mul_left he_dvd
      simpa [two_mul] using Nat.mul_dvd_mul_left 2 he_dvd_k
    · have hd_cop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
      exact hd_cop.dvd_of_dvd_mul_left hd
  · rintro ⟨⟨hd, _⟩, h4⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, h4⟩

private lemma sum_divisors_not_dvd_four_two_mul_of_odd {n : ℕ} (hn : Odd n) :
    ∑ d ∈ (2 * n).divisors.filter (fun d => ¬ 4 ∣ d), d =
      3 * ∑ d ∈ n.divisors, d := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have h2n_ne : 2 * n ≠ 0 := by omega
  have hsplit : (2 * n).divisors.filter (fun d => ¬ 4 ∣ d) =
      n.divisors ∪ n.divisors.image (2 * ·) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hd, _⟩, h4⟩
      by_cases h2 : 2 ∣ d
      · right
        obtain ⟨e, rfl⟩ := h2
        exact ⟨e, ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd, hn0⟩, rfl⟩
      · left
        have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
        exact ⟨hcop.dvd_of_dvd_mul_left hd, hn0⟩
    · rintro (⟨hd, _⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
      · refine ⟨⟨dvd_mul_of_dvd_right hd 2, h2n_ne⟩, ?_⟩
        intro h4
        have h2d : 2 ∣ d := dvd_trans (by decide : 2 ∣ 4) h4
        have h2n : 2 ∣ n := dvd_trans h2d hd
        obtain ⟨k, rfl⟩ := hn
        omega
      · refine ⟨⟨Nat.mul_dvd_mul_left 2 he, h2n_ne⟩, ?_⟩
        intro h4
        have h2e : 2 ∣ e := by
          obtain ⟨t, ht⟩ := h4
          exact ⟨t, by omega⟩
        have h2n : 2 ∣ n := dvd_trans h2e he
        obtain ⟨k, rfl⟩ := hn
        omega
  have hdisj : Disjoint n.divisors (n.divisors.image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Nat.mem_divisors] at hd1
    rw [Finset.mem_image] at hd2
    obtain ⟨e, _, rfl⟩ := hd2
    have h2n : 2 ∣ n := dvd_trans (dvd_mul_right 2 e) hd1.1
    obtain ⟨k, rfl⟩ := hn
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => by omega),
    ← Finset.mul_sum]
  ring

/-! ### Part 2: Hurwitz quaternions and right Euclidean division -/

private def hurwitzSubring : Subring (Quaternion ℚ) where
  carrier := {q | ∃ a b c d : ℤ,
    q = ⟨(a : ℚ) / 2, (b : ℚ) / 2, (c : ℚ) / 2, (d : ℚ) / 2⟩ ∧
    a % 2 = b % 2 ∧ b % 2 = c % 2 ∧ c % 2 = d % 2}
  one_mem' := ⟨2, 0, 0, 0, by ext <;> norm_num, by omega, by omega, by omega⟩
  zero_mem' := ⟨0, 0, 0, 0, by ext <;> norm_num, rfl, rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, d₁, rfl, h1, h2, h3⟩ ⟨a₂, b₂, c₂, d₂, rfl, k1, k2, k3⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, ?_, by omega, by omega, by omega⟩
    ext <;> simp [add_div]
  neg_mem' := by
    rintro _ ⟨a, b, c, d, rfl, h1, h2, h3⟩
    refine ⟨-a, -b, -c, -d, ?_, by omega, by omega, by omega⟩
    ext <;> simp [neg_div]
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, d₁, rfl, h1, h2, h3⟩ ⟨a₂, b₂, c₂, d₂, rfl, k1, k2, k3⟩
    have hexists : ∃ A B C D : ℤ,
        a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂ = 2 * A ∧
        a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂ = 2 * B ∧
        a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂ = 2 * C ∧
        a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂ = 2 * D ∧
        A % 2 = B % 2 ∧ B % 2 = C % 2 ∧ C % 2 = D % 2 := by
      have r1 : a₁ % 2 = 0 ∨ a₁ % 2 = 1 := by omega
      have r2 : a₂ % 2 = 0 ∨ a₂ % 2 = 1 := by omega
      rcases r1 with ha1 | ha1 <;> rcases r2 with ha2 | ha2
      · obtain ⟨x₁, rfl⟩ : ∃ x, a₁ = 2 * x := ⟨a₁ / 2, by omega⟩
        obtain ⟨y₁, rfl⟩ : ∃ x, b₁ = 2 * x := ⟨b₁ / 2, by omega⟩
        obtain ⟨z₁, rfl⟩ : ∃ x, c₁ = 2 * x := ⟨c₁ / 2, by omega⟩
        obtain ⟨w₁, rfl⟩ : ∃ x, d₁ = 2 * x := ⟨d₁ / 2, by omega⟩
        obtain ⟨x₂, rfl⟩ : ∃ x, a₂ = 2 * x := ⟨a₂ / 2, by omega⟩
        obtain ⟨y₂, rfl⟩ : ∃ x, b₂ = 2 * x := ⟨b₂ / 2, by omega⟩
        obtain ⟨z₂, rfl⟩ : ∃ x, c₂ = 2 * x := ⟨c₂ / 2, by omega⟩
        obtain ⟨w₂, rfl⟩ : ∃ x, d₂ = 2 * x := ⟨d₂ / 2, by omega⟩
        exact ⟨2 * (x₁ * x₂ - y₁ * y₂ - z₁ * z₂ - w₁ * w₂),
          2 * (x₁ * y₂ + y₁ * x₂ + z₁ * w₂ - w₁ * z₂),
          2 * (x₁ * z₂ - y₁ * w₂ + z₁ * x₂ + w₁ * y₂),
          2 * (x₁ * w₂ + y₁ * z₂ - z₁ * y₂ + w₁ * x₂),
          by ring, by ring, by ring, by ring, by omega, by omega, by omega⟩
      · obtain ⟨x₁, rfl⟩ : ∃ x, a₁ = 2 * x := ⟨a₁ / 2, by omega⟩
        obtain ⟨y₁, rfl⟩ : ∃ x, b₁ = 2 * x := ⟨b₁ / 2, by omega⟩
        obtain ⟨z₁, rfl⟩ : ∃ x, c₁ = 2 * x := ⟨c₁ / 2, by omega⟩
        obtain ⟨w₁, rfl⟩ : ∃ x, d₁ = 2 * x := ⟨d₁ / 2, by omega⟩
        obtain ⟨x₂, rfl⟩ : ∃ x, a₂ = 2 * x + 1 := ⟨a₂ / 2, by omega⟩
        obtain ⟨y₂, rfl⟩ : ∃ x, b₂ = 2 * x + 1 := ⟨b₂ / 2, by omega⟩
        obtain ⟨z₂, rfl⟩ : ∃ x, c₂ = 2 * x + 1 := ⟨c₂ / 2, by omega⟩
        obtain ⟨w₂, rfl⟩ : ∃ x, d₂ = 2 * x + 1 := ⟨d₂ / 2, by omega⟩
        refine ⟨2 * (x₁ * x₂ - y₁ * y₂ - z₁ * z₂ - w₁ * w₂) + (x₁ - y₁ - z₁ - w₁),
          2 * (x₁ * y₂ + y₁ * x₂ + z₁ * w₂ - w₁ * z₂) + (x₁ + y₁ + z₁ - w₁),
          2 * (x₁ * z₂ - y₁ * w₂ + z₁ * x₂ + w₁ * y₂) + (x₁ - y₁ + z₁ + w₁),
          2 * (x₁ * w₂ + y₁ * z₂ - z₁ * y₂ + w₁ * x₂) + (x₁ + y₁ - z₁ + w₁),
          by ring, by ring, by ring, by ring, by omega, by omega, by omega⟩
      · obtain ⟨x₁, rfl⟩ : ∃ x, a₁ = 2 * x + 1 := ⟨a₁ / 2, by omega⟩
        obtain ⟨y₁, rfl⟩ : ∃ x, b₁ = 2 * x + 1 := ⟨b₁ / 2, by omega⟩
        obtain ⟨z₁, rfl⟩ : ∃ x, c₁ = 2 * x + 1 := ⟨c₁ / 2, by omega⟩
        obtain ⟨w₁, rfl⟩ : ∃ x, d₁ = 2 * x + 1 := ⟨d₁ / 2, by omega⟩
        obtain ⟨x₂, rfl⟩ : ∃ x, a₂ = 2 * x := ⟨a₂ / 2, by omega⟩
        obtain ⟨y₂, rfl⟩ : ∃ x, b₂ = 2 * x := ⟨b₂ / 2, by omega⟩
        obtain ⟨z₂, rfl⟩ : ∃ x, c₂ = 2 * x := ⟨c₂ / 2, by omega⟩
        obtain ⟨w₂, rfl⟩ : ∃ x, d₂ = 2 * x := ⟨d₂ / 2, by omega⟩
        refine ⟨2 * (x₁ * x₂ - y₁ * y₂ - z₁ * z₂ - w₁ * w₂) + (x₂ - y₂ - z₂ - w₂),
          2 * (x₁ * y₂ + y₁ * x₂ + z₁ * w₂ - w₁ * z₂) + (y₂ + x₂ + w₂ - z₂),
          2 * (x₁ * z₂ - y₁ * w₂ + z₁ * x₂ + w₁ * y₂) + (z₂ - w₂ + x₂ + y₂),
          2 * (x₁ * w₂ + y₁ * z₂ - z₁ * y₂ + w₁ * x₂) + (w₂ + z₂ - y₂ + x₂),
          by ring, by ring, by ring, by ring, by omega, by omega, by omega⟩
      · obtain ⟨x₁, rfl⟩ : ∃ x, a₁ = 2 * x + 1 := ⟨a₁ / 2, by omega⟩
        obtain ⟨y₁, rfl⟩ : ∃ x, b₁ = 2 * x + 1 := ⟨b₁ / 2, by omega⟩
        obtain ⟨z₁, rfl⟩ : ∃ x, c₁ = 2 * x + 1 := ⟨c₁ / 2, by omega⟩
        obtain ⟨w₁, rfl⟩ : ∃ x, d₁ = 2 * x + 1 := ⟨d₁ / 2, by omega⟩
        obtain ⟨x₂, rfl⟩ : ∃ x, a₂ = 2 * x + 1 := ⟨a₂ / 2, by omega⟩
        obtain ⟨y₂, rfl⟩ : ∃ x, b₂ = 2 * x + 1 := ⟨b₂ / 2, by omega⟩
        obtain ⟨z₂, rfl⟩ : ∃ x, c₂ = 2 * x + 1 := ⟨c₂ / 2, by omega⟩
        obtain ⟨w₂, rfl⟩ : ∃ x, d₂ = 2 * x + 1 := ⟨d₂ / 2, by omega⟩
        refine ⟨2 * (x₁ * x₂ - y₁ * y₂ - z₁ * z₂ - w₁ * w₂) +
            (x₁ + x₂ - y₁ - y₂ - z₁ - z₂ - w₁ - w₂) - 1,
          2 * (x₁ * y₂ + y₁ * x₂ + z₁ * w₂ - w₁ * z₂) +
            (x₁ + y₂ + y₁ + x₂ + z₁ + w₂ - w₁ - z₂) + 1,
          2 * (x₁ * z₂ - y₁ * w₂ + z₁ * x₂ + w₁ * y₂) +
            (x₁ + z₂ - y₁ - w₂ + z₁ + x₂ + w₁ + y₂) + 1,
          2 * (x₁ * w₂ + y₁ * z₂ - z₁ * y₂ + w₁ * x₂) +
            (x₁ + w₂ + y₁ + z₂ - z₁ - y₂ + w₁ + x₂) + 1,
          by ring, by ring, by ring, by ring, by omega, by omega, by omega⟩
    obtain ⟨A, B, C, D, hA, hB, hC, hD, hpar_eq⟩ := hexists
    refine ⟨A, B, C, D, ?_, hpar_eq⟩
    have hAQ : (A : ℚ) / 2 = ((a₁ : ℚ) / 2) * ((a₂ : ℚ) / 2) - ((b₁ : ℚ) / 2) * ((b₂ : ℚ) / 2) -
        ((c₁ : ℚ) / 2) * ((c₂ : ℚ) / 2) - ((d₁ : ℚ) / 2) * ((d₂ : ℚ) / 2) := by
      have : (2 : ℚ) * (A : ℚ) = (a₁ : ℚ) * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂ := by exact_mod_cast hA.symm
      linarith
    have hBQ : (B : ℚ) / 2 = ((a₁ : ℚ) / 2) * ((b₂ : ℚ) / 2) + ((b₁ : ℚ) / 2) * ((a₂ : ℚ) / 2) +
        ((c₁ : ℚ) / 2) * ((d₂ : ℚ) / 2) - ((d₁ : ℚ) / 2) * ((c₂ : ℚ) / 2) := by
      have : (2 : ℚ) * (B : ℚ) = (a₁ : ℚ) * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂ := by exact_mod_cast hB.symm
      linarith
    have hCQ : (C : ℚ) / 2 = ((a₁ : ℚ) / 2) * ((c₂ : ℚ) / 2) - ((b₁ : ℚ) / 2) * ((d₂ : ℚ) / 2) +
        ((c₁ : ℚ) / 2) * ((a₂ : ℚ) / 2) + ((d₁ : ℚ) / 2) * ((b₂ : ℚ) / 2) := by
      have : (2 : ℚ) * (C : ℚ) = (a₁ : ℚ) * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂ := by exact_mod_cast hC.symm
      linarith
    have hDQ : (D : ℚ) / 2 = ((a₁ : ℚ) / 2) * ((d₂ : ℚ) / 2) + ((b₁ : ℚ) / 2) * ((c₂ : ℚ) / 2) -
        ((c₁ : ℚ) / 2) * ((b₂ : ℚ) / 2) + ((d₁ : ℚ) / 2) * ((a₂ : ℚ) / 2) := by
      have : (2 : ℚ) * (D : ℚ) = (a₁ : ℚ) * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂ := by exact_mod_cast hD.symm
      linarith
    ext <;> simp [hAQ, hBQ, hCQ, hDQ] <;> linarith

private abbrev Hurwitz := hurwitzSubring

private lemma conj_mem_hurwitz {q : Quaternion ℚ} (hq : q ∈ hurwitzSubring) :
    star q ∈ hurwitzSubring := by
  obtain ⟨a, b, c, d, rfl, h1, h2, h3⟩ := hq
  refine ⟨a, -b, -c, -d, ?_, by omega, by omega, by omega⟩
  ext <;> simp [neg_div]

private def hconj (α : Hurwitz) : Hurwitz := ⟨star α.1, conj_mem_hurwitz α.2⟩

private lemma normSq_eq_nat (α : Hurwitz) : ∃ n : ℕ, Quaternion.normSq α.1 = (n : ℚ) := by
  obtain ⟨a, b, c, d, hq, h1, h2, h3⟩ := α.2
  have hdiv : 4 ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    have : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases this with ha | ha
    · have : a ^ 2 % 4 = 0 := by
        obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x := ⟨a / 2, by omega⟩; ring_nf; omega
      have : b ^ 2 % 4 = 0 := by
        obtain ⟨x, rfl⟩ : ∃ x, b = 2 * x := ⟨b / 2, by omega⟩; ring_nf; omega
      have : c ^ 2 % 4 = 0 := by
        obtain ⟨x, rfl⟩ : ∃ x, c = 2 * x := ⟨c / 2, by omega⟩; ring_nf; omega
      have : d ^ 2 % 4 = 0 := by
        obtain ⟨x, rfl⟩ : ∃ x, d = 2 * x := ⟨d / 2, by omega⟩; ring_nf; omega
      omega
    · have : a ^ 2 % 4 = 1 := by
        obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x + 1 := ⟨a / 2, by omega⟩; ring_nf; omega
      have : b ^ 2 % 4 = 1 := by
        obtain ⟨x, rfl⟩ : ∃ x, b = 2 * x + 1 := ⟨b / 2, by omega⟩; ring_nf; omega
      have : c ^ 2 % 4 = 1 := by
        obtain ⟨x, rfl⟩ : ∃ x, c = 2 * x + 1 := ⟨c / 2, by omega⟩; ring_nf; omega
      have : d ^ 2 % 4 = 1 := by
        obtain ⟨x, rfl⟩ : ∃ x, d = 2 * x + 1 := ⟨d / 2, by omega⟩; ring_nf; omega
      omega
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : 0 ≤ k := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  refine ⟨k.toNat, ?_⟩
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have hns : Quaternion.normSq α.1 = ((a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 4 := by
    rw [hq, Quaternion.normSq_def']
    ring
  rw [hns]
  have hkQ : (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (k.toNat : ℚ) := by
    rw [← Int.cast_natCast, hk_eq]
    exact_mod_cast hk
  linarith

private noncomputable def hnorm (α : Hurwitz) : ℕ := (normSq_eq_nat α).choose

private lemma hnorm_cast (α : Hurwitz) : (hnorm α : ℚ) = Quaternion.normSq α.1 :=
  (normSq_eq_nat α).choose_spec.symm

private lemma hnorm_mul (α β : Hurwitz) : hnorm (α * β) = hnorm α * hnorm β := by
  have h : (hnorm (α * β) : ℚ) = (hnorm α * hnorm β : ℕ) := by
    rw [Nat.cast_mul, hnorm_cast, hnorm_cast, hnorm_cast]
    exact Quaternion.normSq.map_mul α.1 β.1
  exact_mod_cast h

private lemma hnorm_one : hnorm 1 = 1 := by
  have h : (hnorm 1 : ℚ) = (1 : ℕ) := by rw [hnorm_cast]; simp
  exact_mod_cast h

private lemma hnorm_zero : hnorm 0 = 0 := by
  have h : (hnorm 0 : ℚ) = (0 : ℕ) := by rw [hnorm_cast]; simp
  exact_mod_cast h

private lemma hnorm_natCast (n : ℕ) : hnorm (n : Hurwitz) = n ^ 2 := by
  have h : (hnorm (n : Hurwitz) : ℚ) = ((n ^ 2 : ℕ) : ℚ) := by
    rw [hnorm_cast]
    have hval : ((n : Hurwitz) : Quaternion ℚ) = (n : Quaternion ℚ) := by simp
    rw [hval, Quaternion.normSq_def']
    simp [sq]
  exact_mod_cast h

private lemma hnorm_conj (α : Hurwitz) : hnorm (hconj α) = hnorm α := by
  have h : (hnorm (hconj α) : ℚ) = (hnorm α : ℚ) := by
    rw [hnorm_cast, hnorm_cast, hconj, Quaternion.normSq_def', Quaternion.normSq_def']
    simp
  exact_mod_cast h

private lemma hnorm_eq_zero_iff (α : Hurwitz) : hnorm α = 0 ↔ α = 0 := by
  constructor
  · intro h
    have hq : Quaternion.normSq α.1 = 0 := by rw [← hnorm_cast, h, Nat.cast_zero]
    rw [Quaternion.normSq_def'] at hq
    have h1 : α.1.re = 0 := by nlinarith [sq_nonneg α.1.re, sq_nonneg α.1.imI, sq_nonneg α.1.imJ, sq_nonneg α.1.imK]
    have h2 : α.1.imI = 0 := by nlinarith [sq_nonneg α.1.re, sq_nonneg α.1.imI, sq_nonneg α.1.imJ, sq_nonneg α.1.imK]
    have h3 : α.1.imJ = 0 := by nlinarith [sq_nonneg α.1.re, sq_nonneg α.1.imI, sq_nonneg α.1.imJ, sq_nonneg α.1.imK]
    have h4 : α.1.imK = 0 := by nlinarith [sq_nonneg α.1.re, sq_nonneg α.1.imI, sq_nonneg α.1.imJ, sq_nonneg α.1.imK]
    apply Subtype.ext
    ext <;> simp [h1, h2, h3, h4]
  · rintro rfl
    exact hnorm_zero

private lemma mul_hconj (α : Hurwitz) : α * hconj α = (hnorm α : Hurwitz) := by
  apply Subtype.ext
  change α.1 * star α.1 = ((hnorm α : ℕ) : Quaternion ℚ)
  have h1 : α.1 * star α.1 = ⟨Quaternion.normSq α.1, 0, 0, 0⟩ := by
    ext <;> simp [Quaternion.normSq_def'] <;> ring
  rw [h1, ← hnorm_cast]
  ext <;> simp

private lemma hconj_mul (α : Hurwitz) : hconj α * α = (hnorm α : Hurwitz) := by
  apply Subtype.ext
  change star α.1 * α.1 = ((hnorm α : ℕ) : Quaternion ℚ)
  have h1 : star α.1 * α.1 = ⟨Quaternion.normSq α.1, 0, 0, 0⟩ := by
    ext <;> simp [Quaternion.normSq_def'] <;> ring
  rw [h1, ← hnorm_cast]
  ext <;> simp

private lemma hconj_mul_distrib (α β : Hurwitz) : hconj (α * β) = hconj β * hconj α := by
  apply Subtype.ext
  exact star_mul α.1 β.1

private lemma hnorm_eq_one_iff_isUnit (α : Hurwitz) : hnorm α = 1 ↔ IsUnit α := by
  constructor
  · intro h
    refine ⟨⟨α, hconj α, ?_, ?_⟩, rfl⟩
    · rw [mul_hconj, h, Nat.cast_one]
    · rw [hconj_mul, h, Nat.cast_one]
  · rintro ⟨u, rfl⟩
    have h : hnorm u.1 * hnorm u.2 = 1 := by
      rw [← hnorm_mul, u.val_inv, hnorm_one]
    exact Nat.eq_one_of_mul_eq_one_right h

private lemma right_euclidean_div (α β : Hurwitz) (hβ : β ≠ 0) :
    ∃ q r : Hurwitz, α = q * β + r ∧ hnorm r < hnorm β := by
  have hNpos : (0 : ℚ) < (hnorm β : ℚ) := by
    have : hnorm β ≠ 0 := mt (hnorm_eq_zero_iff β).mp hβ
    exact_mod_cast Nat.pos_of_ne_zero this
  let γ : Quaternion ℚ := ((hnorm β : ℚ)⁻¹ : ℚ) • (α.1 * star β.1)
  have hγ_mul : γ * β.1 = α.1 := by
    have h1 : α.1 * star β.1 * β.1 = (hnorm β : ℚ) • α.1 := by
      have hstar : star β.1 * β.1 = ⟨Quaternion.normSq β.1, 0, 0, 0⟩ := by
        ext <;> simp [Quaternion.normSq_def'] <;> ring
      rw [mul_assoc, hstar, ← hnorm_cast]
      ext <;> simp [mul_comm]
    calc
      γ * β.1 = (hnorm β : ℚ)⁻¹ • (α.1 * star β.1 * β.1) := by
        ext <;> simp [γ]
      _ = (hnorm β : ℚ)⁻¹ • ((hnorm β : ℚ) • α.1) := by rw [h1]
      _ = α.1 := by rw [inv_smul_smul₀ hNpos.ne']
  let nearestInt : ℚ → ℤ := fun x => Int.floor (x + 1 / 2)
  have hnear : ∀ x : ℚ, |x - (nearestInt x : ℚ)| ≤ 1 / 2 := by
    intro x
    have h1 : (nearestInt x : ℚ) ≤ x + 1 / 2 := Int.floor_le _
    have h2 : x + 1 / 2 < (nearestInt x : ℚ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  let x₀ : Quaternion ℚ := ⟨nearestInt γ.re, nearestInt γ.imI, nearestInt γ.imJ, nearestInt γ.imK⟩
  have hx₀_mem : x₀ ∈ hurwitzSubring := by
    refine ⟨2 * nearestInt γ.re, 2 * nearestInt γ.imI, 2 * nearestInt γ.imJ, 2 * nearestInt γ.imK,
      ?_, by omega, by omega, by omega⟩
    ext <;> simp [x₀]
  have hdiff_le : Quaternion.normSq (γ - x₀) ≤ 1 := by
    rw [Quaternion.normSq_def']
    have h1 := hnear γ.re; have h2 := hnear γ.imI; have h3 := hnear γ.imJ; have h4 := hnear γ.imK
    have s1 : (γ.re - (nearestInt γ.re : ℚ)) ^ 2 ≤ 1 / 4 := by
      have := abs_le.mp h1; nlinarith
    have s2 : (γ.imI - (nearestInt γ.imI : ℚ)) ^ 2 ≤ 1 / 4 := by
      have := abs_le.mp h2; nlinarith
    have s3 : (γ.imJ - (nearestInt γ.imJ : ℚ)) ^ 2 ≤ 1 / 4 := by
      have := abs_le.mp h3; nlinarith
    have s4 : (γ.imK - (nearestInt γ.imK : ℚ)) ^ 2 ≤ 1 / 4 := by
      have := abs_le.mp h4; nlinarith
    simp only [x₀]
    change (γ.re - ↑(nearestInt γ.re)) ^ 2 + (γ.imI - ↑(nearestInt γ.imI)) ^ 2 +
      (γ.imJ - ↑(nearestInt γ.imJ)) ^ 2 + (γ.imK - ↑(nearestInt γ.imK)) ^ 2 ≤ 1
    nlinarith
  by_cases hlt : Quaternion.normSq (γ - x₀) < 1
  · let q : Hurwitz := ⟨x₀, hx₀_mem⟩
    let r : Hurwitz := α - q * β
    refine ⟨q, r, by simp [r], ?_⟩
    have hr_val : r.1 = (γ - x₀) * β.1 := by
      change α.1 - x₀ * β.1 = (γ - x₀) * β.1
      rw [sub_mul, hγ_mul]
    have hnr : (hnorm r : ℚ) < (hnorm β : ℚ) := by
      rw [hnorm_cast, hr_val, Quaternion.normSq.map_mul, ← hnorm_cast]
      nlinarith
    exact_mod_cast hnr
  · have heq1 : Quaternion.normSq (γ - x₀) = 1 := le_antisymm hdiff_le (not_lt.mp hlt)
    have h1 := hnear γ.re; have h2 := hnear γ.imI; have h3 := hnear γ.imJ; have h4 := hnear γ.imK
    have s1 : (γ.re - (nearestInt γ.re : ℚ)) ^ 2 ≤ 1 / 4 := by have := abs_le.mp h1; nlinarith
    have s2 : (γ.imI - (nearestInt γ.imI : ℚ)) ^ 2 ≤ 1 / 4 := by have := abs_le.mp h2; nlinarith
    have s3 : (γ.imJ - (nearestInt γ.imJ : ℚ)) ^ 2 ≤ 1 / 4 := by have := abs_le.mp h3; nlinarith
    have s4 : (γ.imK - (nearestInt γ.imK : ℚ)) ^ 2 ≤ 1 / 4 := by have := abs_le.mp h4; nlinarith
    rw [Quaternion.normSq_def'] at heq1
    change (γ.re - ↑(nearestInt γ.re)) ^ 2 + (γ.imI - ↑(nearestInt γ.imI)) ^ 2 +
      (γ.imJ - ↑(nearestInt γ.imJ)) ^ 2 + (γ.imK - ↑(nearestInt γ.imK)) ^ 2 = 1 at heq1
    have e1 : (γ.re - (nearestInt γ.re : ℚ)) ^ 2 = 1 / 4 := by linarith
    have e2 : (γ.imI - (nearestInt γ.imI : ℚ)) ^ 2 = 1 / 4 := by linarith
    have e3 : (γ.imJ - (nearestInt γ.imJ : ℚ)) ^ 2 = 1 / 4 := by linarith
    have e4 : (γ.imK - (nearestInt γ.imK : ℚ)) ^ 2 = 1 / 4 := by linarith
    have half_odd : ∀ (t : ℚ) (k : ℤ), (t - (k : ℚ)) ^ 2 = 1 / 4 →
        ∃ m : ℤ, t = (m : ℚ) / 2 ∧ m % 2 = 1 := by
      intro t k ht
      have hsq : (t - (k : ℚ) - 1 / 2) * (t - (k : ℚ) + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hsq with h | h
      · exact ⟨2 * k + 1, by push_cast; linarith, by omega⟩
      · exact ⟨2 * k - 1, by push_cast; linarith, by omega⟩
    obtain ⟨m1, hm1, hp1⟩ := half_odd γ.re _ e1
    obtain ⟨m2, hm2, hp2⟩ := half_odd γ.imI _ e2
    obtain ⟨m3, hm3, hp3⟩ := half_odd γ.imJ _ e3
    obtain ⟨m4, hm4, hp4⟩ := half_odd γ.imK _ e4
    have hγ_mem : γ ∈ hurwitzSubring :=
      ⟨m1, m2, m3, m4, by ext <;> assumption, by omega, by omega, by omega⟩
    refine ⟨⟨γ, hγ_mem⟩, 0, ?_, ?_⟩
    · rw [add_zero]
      exact Subtype.ext hγ_mul.symm
    · rw [hnorm_zero]
      exact Nat.pos_of_ne_zero (mt (hnorm_eq_zero_iff β).mp hβ)

private lemma exists_right_gcd (α β : Hurwitz) :
    ∃ δ : Hurwitz, (∃ x, α = x * δ) ∧ (∃ y, β = y * δ) ∧ (∃ s t, δ = s * α + t * β) := by
  induction hn : hnorm β using Nat.strong_induction_on generalizing α β with
  | _ n ih =>
    rcases eq_or_ne β 0 with rfl | hβ
    · exact ⟨α, ⟨1, (one_mul α).symm⟩, ⟨0, (zero_mul α).symm⟩, ⟨1, 0, by simp⟩⟩
    · obtain ⟨q, r, hα, hr_lt⟩ := right_euclidean_div α β hβ
      rw [hn] at hr_lt
      obtain ⟨δ, ⟨x, hx⟩, ⟨y, hy⟩, ⟨s, t, hst⟩⟩ := ih (hnorm r) hr_lt β r rfl
      refine ⟨δ, ⟨q * x + y, ?_⟩, ⟨x, hx⟩, ⟨t, s - t * q, ?_⟩⟩
      · rw [hα, hx, hy]; noncomm_ring
      · have hr_eq : r = α - q * β := by rw [hα]; abel
        rw [hst, hr_eq]; noncomm_ring

/-! ### Part 3: Counting Hurwitz quaternions of odd norm and Lipschitz ratio 3 -/

private def ofDoubled (a b c d : ℤ) (h1 : a % 2 = b % 2) (h2 : b % 2 = c % 2)
    (h3 : c % 2 = d % 2) : Hurwitz :=
  ⟨⟨(a : ℚ) / 2, (b : ℚ) / 2, (c : ℚ) / 2, (d : ℚ) / 2⟩, ⟨a, b, c, d, rfl, h1, h2, h3⟩⟩

private def H4 (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(2 * (n : ℤ))) (2 * n) ×ˢ Finset.Icc (-(2 * (n : ℤ))) (2 * n) ×ˢ
    Finset.Icc (-(2 * (n : ℤ))) (2 * n) ×ˢ Finset.Icc (-(2 * (n : ℤ))) (2 * n)).filter
      fun x => x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = 4 * (n : ℤ) ∧
        x.1 % 2 = x.2.1 % 2 ∧ x.2.1 % 2 = x.2.2.1 % 2 ∧ x.2.2.1 % 2 = x.2.2.2 % 2

private lemma mem_H4_iff {n : ℕ} {x : ℤ × ℤ × ℤ × ℤ} :
    x ∈ H4 n ↔ x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = 4 * (n : ℤ) := by
  simp only [H4, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2.1
  · intro h
    refine ⟨?_, h, parity_of_sum_four_sq_mod_four h⟩
    have hle : ∀ t : ℤ, t ^ 2 ≤ 4 * (n : ℤ) → -(2 * (n : ℤ)) ≤ t ∧ t ≤ 2 * (n : ℤ) := by
      intro t ht
      have hnn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
      constructor <;> nlinarith
    exact ⟨hle _ (by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]),
      hle _ (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]),
      hle _ (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.2]),
      hle _ (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.1])⟩

private lemma card_H4_eq_three_mul_card_S4_of_odd {n : ℕ} (hn : Odd n) :
    (H4 n).card = 3 * (S4 n).card := by
  have h1 : (H4 n).card = (S4 (4 * n)).card := by
    refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
    · intro x hx
      rw [mem_H4_iff] at hx
      rw [mem_S4_iff]
      push_cast; exact hx
    · intro x hx
      rw [mem_S4_iff] at hx
      refine ⟨x, ?_, rfl⟩
      rw [mem_H4_iff]
      push_cast at hx; exact hx
  rw [h1, show 4 * n = 2 * (2 * n) by ring,
    card_S4_two_mul_of_even (even_two_mul n), card_S4_two_mul_of_odd hn]

private lemma card_H4_one : (H4 1).card = 24 := by
  have hS1 : (S4 1).card = 8 := by decide
  rw [card_H4_eq_three_mul_card_S4_of_odd odd_one, hS1]

private noncomputable def H4_to_Hurwitz (n : ℕ) (x : ℤ × ℤ × ℤ × ℤ) (hx : x ∈ H4 n) :
    {α : Hurwitz // hnorm α = n} :=
  have h := mem_H4_iff.mp hx
  have hp := parity_of_sum_four_sq_mod_four h
  ⟨ofDoubled x.1 x.2.1 x.2.2.1 x.2.2.2 hp.1 hp.2.1 hp.2.2, by
    have hq : (hnorm (ofDoubled x.1 x.2.1 x.2.2.1 x.2.2.2 hp.1 hp.2.1 hp.2.2) : ℚ) = (n : ℚ) := by
      rw [hnorm_cast, ofDoubled, Quaternion.normSq_def']
      have hQ : (x.1 : ℚ) ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = 4 * (n : ℚ) := by
        exact_mod_cast h
      linarith
    exact_mod_cast hq⟩

private noncomputable def hurwitzNormEquiv (n : ℕ) :
    {x // x ∈ H4 n} ≃ {α : Hurwitz // hnorm α = n} where
  toFun x := H4_to_Hurwitz n x.1 x.2
  invFun α :=
    ⟨((2 * α.1.1.re).num, (2 * α.1.1.imI).num, (2 * α.1.1.imJ).num, (2 * α.1.1.imK).num), by
      obtain ⟨a, b, c, d, hq, _, _, _⟩ := α.1.2
      have h2q : ∀ k : ℤ, ((2 : ℚ) * ((k : ℚ) / 2)).num = k := fun k => by
        rw [show (2 : ℚ) * ((k : ℚ) / 2) = (k : ℚ) by ring, Rat.num_intCast]
      have h1 : (2 * α.1.1.re).num = a := by rw [hq]; exact h2q a
      have h2 : (2 * α.1.1.imI).num = b := by rw [hq]; exact h2q b
      have h3 : (2 * α.1.1.imJ).num = c := by rw [hq]; exact h2q c
      have h4 : (2 * α.1.1.imK).num = d := by rw [hq]; exact h2q d
      rw [mem_H4_iff, h1, h2, h3, h4]
      have hns : Quaternion.normSq α.1.1 = (n : ℚ) := by rw [← hnorm_cast, α.2]
      rw [hq, Quaternion.normSq_def'] at hns
      have hQ : (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (n : ℚ) := by linarith
      exact_mod_cast hQ⟩
  left_inv := by
    rintro ⟨⟨a, b, c, d⟩, hx⟩
    have h2q : ∀ k : ℤ, ((2 : ℚ) * ((k : ℚ) / 2)).num = k := fun k => by
      rw [show (2 : ℚ) * ((k : ℚ) / 2) = (k : ℚ) by ring, Rat.num_intCast]
    apply Subtype.ext
    simp [H4_to_Hurwitz, ofDoubled, h2q]
  right_inv := by
    rintro ⟨α, hα⟩
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨a, b, c, d, hq, _, _, _⟩ := α.2
    have h2q : ∀ k : ℤ, ((2 : ℚ) * ((k : ℚ) / 2)).num = k := fun k => by
      rw [show (2 : ℚ) * ((k : ℚ) / 2) = (k : ℚ) by ring, Rat.num_intCast]
    simp [H4_to_Hurwitz, ofDoubled, hq, h2q]

private noncomputable instance (n : ℕ) : Fintype {α : Hurwitz // hnorm α = n} :=
  Fintype.ofEquiv {x // x ∈ H4 n} (hurwitzNormEquiv n)

private lemma card_hurwitzNorm (n : ℕ) :
    Fintype.card {α : Hurwitz // hnorm α = n} = (H4 n).card := by
  rw [Fintype.card_congr (hurwitzNormEquiv n).symm, Fintype.card_coe]

private lemma card_hurwitzNorm_one : Fintype.card {α : Hurwitz // hnorm α = 1} = 24 := by
  rw [card_hurwitzNorm, card_H4_one]

/-! ### Part 4: Left-associate classes of Hurwitz quaternions -/

private def LeftAssoc (α β : Hurwitz) : Prop :=
  ∃ u : Hurwitz, hnorm u = 1 ∧ α = u * β

private lemma leftAssoc_equiv : Equivalence LeftAssoc where
  refl α := ⟨1, hnorm_one, (one_mul α).symm⟩
  symm := by
    rintro α β ⟨u, hu, rfl⟩
    refine ⟨hconj u, by rwa [hnorm_conj], ?_⟩
    rw [← mul_assoc, hconj_mul, hu, Nat.cast_one, one_mul]
  trans := by
    rintro α β γ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * v, by rw [hnorm_mul, hu, hv, mul_one], (mul_assoc u v γ).symm⟩

private def leftAssocSetoid (n : ℕ) : Setoid {α : Hurwitz // hnorm α = n} where
  r x y := LeftAssoc x.1 y.1
  iseqv := ⟨fun x => leftAssoc_equiv.refl x.1,
    fun h => leftAssoc_equiv.symm h,
    fun h1 h2 => leftAssoc_equiv.trans h1 h2⟩

private abbrev NormClass (n : ℕ) := Quotient (leftAssocSetoid n)

private noncomputable instance (n : ℕ) : Fintype (NormClass n) :=
  Fintype.ofFinite (NormClass n)

private lemma hurwitz_cancel_nat {n : ℕ} (hn : 0 < n) {x y : Hurwitz}
    (h : x * (n : Hurwitz) = y * (n : Hurwitz)) : x = y := by
  have hQ : x.1 * (n : Quaternion ℚ) = y.1 * (n : Quaternion ℚ) := by
    simpa using congrArg Subtype.val h
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsmul : ∀ q : Quaternion ℚ, q * (n : Quaternion ℚ) = (n : ℚ) • q := fun q => by
    ext <;> simp [mul_comm]
  rw [hsmul, hsmul] at hQ
  exact Subtype.ext (smul_right_injective (Quaternion ℚ) hnQ hQ)

private noncomputable def numClasses (n : ℕ) : ℕ := Fintype.card (NormClass n)

private lemma card_hurwitzNorm_eq_24_mul_numClasses {n : ℕ} (hn : 0 < n) :
    Fintype.card {α : Hurwitz // hnorm α = n} = 24 * numClasses n := by
  classical
  have hfiber : ∀ c : NormClass n,
      (Finset.univ.filter (fun x : {α : Hurwitz // hnorm α = n} => Quotient.mk _ x = c)).card = 24 := by
    intro c
    obtain ⟨⟨α, hα⟩, rfl⟩ := Quotient.exists_rep c
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, hnorm_zero] at hα; omega
    rw [← card_hurwitzNorm_one]
    symm
    refine Finset.card_bij
      (fun (u : {u : Hurwitz // hnorm u = 1}) _ => (⟨u.1 * α, by rw [hnorm_mul, u.2, hα, one_mul]⟩ : {β : Hurwitz // hnorm β = n}))
      ?_ ?_ ?_
    · intro ⟨u, hu⟩ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Quotient.sound ⟨u, hu, rfl⟩
    · intro ⟨u₁, _⟩ _ ⟨u₂, _⟩ _ h
      have hmul : u₁ * α = u₂ * α := congrArg Subtype.val h
      have hcancel : u₁ * (α * hconj α) = u₂ * (α * hconj α) := by
        rw [← mul_assoc, ← mul_assoc, hmul]
      rw [mul_hconj, hα] at hcancel
      exact Subtype.ext (hurwitz_cancel_nat hn hcancel)
    · intro ⟨β, hβ⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨u, hu, rfl⟩ := Quotient.exact hmem
      exact ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := (Quotient.mk (leftAssocSetoid n))) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at hsum
  rw [hsum]
  calc
    ∑ c : NormClass n, (Finset.univ.filter fun x => Quotient.mk (leftAssocSetoid n) x = c).card
      = ∑ _c : NormClass n, 24 := Finset.sum_congr rfl fun c _ => hfiber c
    _ = 24 * numClasses n := by simp [numClasses, mul_comm]

private lemma card_S4_eq_eight_mul_numClasses_of_odd {n : ℕ} (hn : Odd n) :
    (S4 n).card = 8 * numClasses n := by
  have hn_pos : 0 < n := by obtain ⟨k, rfl⟩ := hn; omega
  have h1 := card_H4_eq_three_mul_card_S4_of_odd hn
  have h2 := card_hurwitzNorm_eq_24_mul_numClasses hn_pos
  rw [card_hurwitzNorm] at h2
  omega

private lemma numClasses_one : numClasses 1 = 1 := by
  have h := card_hurwitzNorm_eq_24_mul_numClasses (n := 1) (by decide)
  rw [card_hurwitzNorm_one] at h
  omega

/-! ### Part 5: Multiplicativity of `numClasses` on coprime integers -/

private lemma numClasses_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n)
    (hn : 0 < n) :
    numClasses (m * n) = numClasses m * numClasses n := by
  classical
  have hfactor : ∀ α : Hurwitz, hnorm α = m * n →
      ∃ β γ : Hurwitz, hnorm β = m ∧ hnorm γ = n ∧ α = β * γ := by
    intro α hα
    obtain ⟨γ, ⟨β, hβ⟩, ⟨δ, hδ⟩, ⟨s, t, hst⟩⟩ := exists_right_gcd α (n : Hurwitz)
    have hγ_dvd_n : hnorm γ ∣ n := by
      have h1 : hnorm γ ∣ m * n := ⟨hnorm β, by rw [← hα, hβ, hnorm_mul, mul_comm]⟩
      have h2 : hnorm γ ∣ n * n := ⟨hnorm δ, by rw [← sq, ← hnorm_natCast n, hδ, hnorm_mul, mul_comm]⟩
      have h3 : hnorm γ ∣ Nat.gcd (m * n) (n * n) := Nat.dvd_gcd h1 h2
      rwa [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at h3
    have hn_dvd_γ : n ∣ hnorm γ := by
      have hprod : γ * hconj γ = (hnorm γ : Hurwitz) := mul_hconj γ
      have hcomm : ∀ x : Hurwitz, x * (n : Hurwitz) = (n : Hurwitz) * x := fun x => by
        apply Subtype.ext; ext <;> simp [mul_comm]
      have hconj_lin : hconj (s * α + t * (n : Hurwitz)) = hconj α * hconj s + (n : Hurwitz) * hconj t := by
        apply Subtype.ext
        change star (s.1 * α.1 + t.1 * (n : Quaternion ℚ)) = star α.1 * star s.1 + (n : Quaternion ℚ) * star t.1
        rw [star_add, star_mul, star_mul, star_natCast]
      have hexp : γ * hconj γ =
          (s * (α * hconj α) * hconj s) +
          ((n : Hurwitz) * (t * hconj α * hconj s) +
           (s * α * hconj t) * (n : Hurwitz) +
           (n : Hurwitz) * ((n : Hurwitz) * (t * hconj t))) := by
        rw [hst, hconj_lin]
        have h1 : (t * (n : Hurwitz)) * (hconj α * hconj s) = (n : Hurwitz) * (t * hconj α * hconj s) := by
          rw [hcomm t, mul_assoc, mul_assoc]
        have h2 : (s * α) * ((n : Hurwitz) * hconj t) = (s * α * hconj t) * (n : Hurwitz) := by
          rw [← mul_assoc, hcomm (s * α), mul_assoc, hcomm (s * α * hconj t)]
        have h3 : (t * (n : Hurwitz)) * ((n : Hurwitz) * hconj t) =
            (n : Hurwitz) * ((n : Hurwitz) * (t * hconj t)) := by
          rw [hcomm t, mul_assoc, ← mul_assoc t, hcomm t, mul_assoc]
        calc
          (s * α + t * (n : Hurwitz)) * (hconj α * hconj s + (n : Hurwitz) * hconj t)
            = s * (α * hconj α) * hconj s + (t * (n : Hurwitz)) * (hconj α * hconj s) +
              (s * α) * ((n : Hurwitz) * hconj t) + (t * (n : Hurwitz)) * ((n : Hurwitz) * hconj t) := by
                noncomm_ring
          _ = _ := by rw [h1, h2, h3]; abel
      have hαc : α * hconj α = (m * n : ℕ) := by rw [mul_hconj, hα]
      rw [hαc, Nat.cast_mul] at hexp
      have hfactor_n : ∃ w : Hurwitz, (hnorm γ : Hurwitz) = (n : Hurwitz) * w := by
        refine ⟨s * (m : Hurwitz) * hconj s + t * hconj α * hconj s + s * α * hconj t +
          (n : Hurwitz) * (t * hconj t), ?_⟩
        rw [← hprod, hexp, hcomm (s * α * hconj t)]
        have h1 : s * ((m : Hurwitz) * (n : Hurwitz)) * hconj s =
            (n : Hurwitz) * (s * (m : Hurwitz) * hconj s) := by
          rw [← mul_assoc, hcomm (s * (m : Hurwitz)), mul_assoc]
        rw [h1]
        noncomm_ring
      obtain ⟨w, hw⟩ := hfactor_n
      have hw_norm := congrArg hnorm hw
      rw [hnorm_natCast, hnorm_mul, hnorm_natCast] at hw_norm
      have hsq : n ^ 2 ∣ (hnorm γ) ^ 2 := ⟨hnorm w, hw_norm⟩
      exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq
    have hγ_norm : hnorm γ = n := Nat.dvd_antisymm hγ_dvd_n hn_dvd_γ
    have hβ_norm : hnorm β = m := by
      have : hnorm β * n = m * n := by rw [← hγ_norm, ← hnorm_mul, ← hβ, hα, hγ_norm]
      exact Nat.eq_of_mul_eq_mul_right hn this
    exact ⟨β, γ, hβ_norm, hγ_norm, hβ⟩
  have huniq : ∀ {α β₁ γ₁ β₂ γ₂ : Hurwitz},
      hnorm β₁ = m → hnorm γ₁ = n → α = β₁ * γ₁ →
      hnorm β₂ = m → hnorm γ₂ = n → α = β₂ * γ₂ →
      LeftAssoc γ₁ γ₂ := by
    intro α β₁ γ₁ β₂ γ₂ hβ₁ hγ₁ h₁ hβ₂ hγ₂ h₂
    obtain ⟨δ, ⟨x, hx⟩, ⟨y, hy⟩, ⟨s, t, hst⟩⟩ := exists_right_gcd γ₁ γ₂
    have hδ_dvd_n : hnorm δ ∣ n := ⟨hnorm x, by rw [← hγ₁, hx, hnorm_mul, mul_comm]⟩
    -- Actually, show γ₁ divides rightGcd α n, and γ₂ divides rightGcd α n, which has norm n!
    obtain ⟨g, ⟨b, hb⟩, ⟨d, hd⟩, ⟨s₀, t₀, hst₀⟩⟩ := exists_right_gcd α (n : Hurwitz)
    have hg_norm : hnorm g = n := by
      have hg_dvd_n : hnorm g ∣ n := by
        have h1 : hnorm g ∣ m * n := ⟨hnorm b, by rw [← hβ₁, ← hγ₁, ← hnorm_mul, ← h₁, hb, hnorm_mul, mul_comm]⟩
        have h2 : hnorm g ∣ n * n := ⟨hnorm d, by rw [← sq, ← hnorm_natCast n, hd, hnorm_mul, mul_comm]⟩
        have h3 : hnorm g ∣ Nat.gcd (m * n) (n * n) := Nat.dvd_gcd h1 h2
        rwa [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at h3
      have hγ1_dvd_g : ∃ u, g = u * γ₁ := by
        refine ⟨s₀ * β₁ + t₀ * hconj γ₁, ?_⟩
        rw [hst₀, h₁, show (n : Hurwitz) = hconj γ₁ * γ₁ by rw [hconj_mul, hγ₁]]
        noncomm_ring
      obtain ⟨u, hu⟩ := hγ1_dvd_g
      have hn_dvd_g : n ∣ hnorm g := ⟨hnorm u, by rw [hu, hnorm_mul, hγ₁, mul_comm]⟩
      exact Nat.dvd_antisymm hg_dvd_n hn_dvd_g
    have h1g : LeftAssoc g γ₁ := by
      refine ⟨s₀ * β₁ + t₀ * hconj γ₁, ?_, ?_⟩
      · have heq : g = (s₀ * β₁ + t₀ * hconj γ₁) * γ₁ := by
          rw [hst₀, h₁, show (n : Hurwitz) = hconj γ₁ * γ₁ by rw [hconj_mul, hγ₁]]
          noncomm_ring
        have hnm := congrArg hnorm heq
        rw [hg_norm, hnorm_mul, hγ₁] at hnm
        exact Nat.eq_of_mul_eq_mul_right hn (by linarith)
      · rw [hst₀, h₁, show (n : Hurwitz) = hconj γ₁ * γ₁ by rw [hconj_mul, hγ₁]]
        noncomm_ring
    have h2g : LeftAssoc g γ₂ := by
      refine ⟨s₀ * β₂ + t₀ * hconj γ₂, ?_, ?_⟩
      · have heq : g = (s₀ * β₂ + t₀ * hconj γ₂) * γ₂ := by
          rw [hst₀, h₂, show (n : Hurwitz) = hconj γ₂ * γ₂ by rw [hconj_mul, hγ₂]]
          noncomm_ring
        have hnm := congrArg hnorm heq
        rw [hg_norm, hnorm_mul, hγ₂] at hnm
        exact Nat.eq_of_mul_eq_mul_right hn (by linarith)
      · rw [hst₀, h₂, show (n : Hurwitz) = hconj γ₂ * γ₂ by rw [hconj_mul, hγ₂]]
        noncomm_ring
    exact leftAssoc_equiv.trans (leftAssoc_equiv.symm h1g) h2g
  -- Build a bijection `NormClass (m * n) ≃ NormClass m × NormClass n` via fixing a rep of each `NormClass n`
  let repN : NormClass n → {γ : Hurwitz // hnorm γ = n} := fun c =>
    ⟨(Quotient.out c).1, (Quotient.out c).2⟩
  have hrepN : ∀ c : NormClass n, Quotient.mk (leftAssocSetoid n) (repN c) = c := fun c =>
    Quotient.out_eq c
  let mulMap : NormClass m × NormClass n → NormClass (m * n) := fun ⟨cm, cn⟩ =>
    Quotient.liftOn cm (fun β => Quotient.mk (leftAssocSetoid (m * n))
      ⟨β.1 * (repN cn).1, by rw [hnorm_mul, β.2, (repN cn).2]⟩) (by
        rintro ⟨β₁, hβ₁⟩ ⟨β₂, hβ₂⟩ ⟨u, hu, rfl⟩
        exact Quotient.sound ⟨u, hu, mul_assoc u β₂ (repN cn).1⟩)
  have hbij : Function.Bijective mulMap := by
    constructor
    · rintro ⟨cm₁, cn₁⟩ ⟨cm₂, cn₂⟩ h
      obtain ⟨⟨β₁, hβ₁⟩, rfl⟩ := Quotient.exists_rep cm₁
      obtain ⟨⟨β₂, hβ₂⟩, rfl⟩ := Quotient.exists_rep cm₂
      dsimp only [mulMap] at h
      obtain ⟨u, hu, heq⟩ := Quotient.exact h
      change β₁ * (repN cn₁).1 = u * (β₂ * (repN cn₂).1) at heq
      have hγ_assoc : LeftAssoc (repN cn₁).1 (repN cn₂).1 :=
        huniq hβ₁ (repN cn₁).2 rfl
          (show hnorm (u * β₂) = m by rw [hnorm_mul, hu, hβ₂, one_mul])
          (repN cn₂).2 (by rw [mul_assoc]; exact heq)
      have hcn : cn₁ = cn₂ := by
        rw [← hrepN cn₁, ← hrepN cn₂]
        exact Quotient.sound hγ_assoc
      subst hcn
      have hβ_eq : β₁ = u * β₂ := by
        have h1 : β₁ * ((repN cn₁).1 * hconj (repN cn₁).1) =
            (u * β₂) * ((repN cn₁).1 * hconj (repN cn₁).1) := by
          rw [← mul_assoc, ← mul_assoc, mul_assoc u, heq]
        rw [mul_hconj, (repN cn₁).2] at h1
        exact hurwitz_cancel_nat hn h1
      exact Prod.ext (Quotient.sound ⟨u, hu, hβ_eq⟩) rfl
    · intro c
      obtain ⟨⟨α, hα⟩, rfl⟩ := Quotient.exists_rep c
      obtain ⟨β, γ, hβ, hγ, rfl⟩ := hfactor α hα
      let cn : NormClass n := Quotient.mk (leftAssocSetoid n) ⟨γ, hγ⟩
      have hγ_rep : LeftAssoc γ (repN cn).1 := Quotient.exact (hrepN cn).symm
      obtain ⟨u, hu, hγ_eq⟩ := hγ_rep
      refine ⟨(Quotient.mk (leftAssocSetoid m) ⟨β * u, by rw [hnorm_mul, hβ, hu, mul_one]⟩, cn), ?_⟩
      dsimp only [mulMap]
      refine Quotient.sound ⟨1, hnorm_one, ?_⟩
      change (β * u) * (repN cn).1 = 1 * (β * γ)
      rw [one_mul, hγ_eq, mul_assoc]
  simpa only [numClasses, Fintype.card_prod] using (Fintype.card_of_bijective hbij).symm

/-! ### Part 6: Counting classes of odd prime norm `p` via `M₂(ZMod p)` -/

private lemma exists_sq_add_sq_eq_neg_one {p : ℕ} (hp : p.Prime) :
    ∃ x y : ZMod p, x ^ 2 + y ^ 2 = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let T : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => -1 - y ^ 2)
  have hcard : 2 * S.card > p := by
    have hle : p ≤ 2 * S.card - 1 := by
      have hfib : ∀ s ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card ≤ 2 := by
        intro s _
        by_cases h0 : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).Nonempty
        · obtain ⟨x₀, hx₀⟩ := h0
          rw [Finset.mem_filter] at hx₀
          have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = s) ⊆ {x₀, -x₀} := by
            intro x hx
            rw [Finset.mem_filter] at hx
            have hdiff : (x - x₀) * (x + x₀) = 0 := by linear_combination hx.2 - hx₀.2
            rcases mul_eq_zero.mp hdiff with h | h
            · simp [sub_eq_zero.mp h]
            · simp [eq_neg_of_add_eq_zero_left h]
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        · rw [Finset.not_nonempty_iff_eq_empty] at h0; simp [h0]
      have h0mem : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
      have h0fib : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0)).card = 1 := by
        have : Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0) = {0} := by
          ext x; simp
        rw [this, Finset.card_singleton]
      have hsum := Finset.card_eq_sum_card_fiberwise
        (f := fun x : ZMod p => x ^ 2) (s := Finset.univ) (t := S)
        (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
      rw [Finset.card_univ, ZMod.card] at hsum
      have hbound : ∑ s ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card ≤
          2 * S.card - 1 := by
        rw [← Finset.add_sum_erase _ _ h0mem, h0fib]
        have herase : ∑ s ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card ≤
            ∑ _s ∈ S.erase 0, 2 := Finset.sum_le_sum fun s hs => hfib s (Finset.mem_of_mem_erase hs)
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0mem] at herase
        have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0mem⟩
        omega
      omega
    have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩⟩
    omega
  have hTcard : T.card = S.card := by
    refine Finset.card_bij (fun y _ => -1 - y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, _, rfl⟩ := hy
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by ring⟩
    · intro a _ b _ h; linear_combination -h
    · intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨x, _, rfl⟩ := hs
      exact ⟨-1 - x ^ 2, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, by ring⟩
  have hnonempty : (S ∩ T).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hunion : (S ∪ T).card = S.card + T.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr h)]
    have hle : (S ∪ T).card ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ (S ∪ T)
    omega
  obtain ⟨z, hz⟩ := hnonempty
  rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hz
  obtain ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩ := hz
  exact ⟨x, y, by linear_combination hx - hy⟩

private lemma toZMod_half {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℤ) :
    ((((k : ℚ) / 2).num : ZMod p) * (((k : ℚ) / 2).den : ZMod p)⁻¹) =
      (k : ZMod p) * (2 : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have := hp.two_le; omega
  have hq : ((k : ℚ) / 2).num * 2 = k * (((k : ℚ) / 2).den : ℤ) := by
    have hden : (((k : ℚ) / 2).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((k : ℚ) / 2).den_nz
    have h1 : (((k : ℚ) / 2).num : ℚ) / (((k : ℚ) / 2).den : ℚ) = (k : ℚ) / 2 := Rat.num_div_den _
    have h2 : (((k : ℚ) / 2).num : ℚ) * 2 = (k : ℚ) * (((k : ℚ) / 2).den : ℚ) := by
      field_simp at h1; linarith
    exact_mod_cast h2
  have hden_ne : (((k : ℚ) / 2).den : ZMod p) ≠ 0 := by
    have hdvd : ((k : ℚ) / 2).den ∣ 2 := by
      have h1 : (k : ℚ) / 2 = Rat.divInt k 2 := by
        rw [Rat.divInt_eq_div]; rfl
      rw [h1]
      exact Int.ofNat_dvd.mp (Rat.den_dvd k 2)
    intro h0
    have := Nat.le_of_dvd (by decide) (dvd_trans ((ZMod.natCast_eq_zero_iff _ p).mp h0) hdvd)
    have := hp.two_le; omega
  have hZ : (((k : ℚ) / 2).num : ZMod p) * 2 = (k : ZMod p) * (((k : ℚ) / 2).den : ZMod p) := by
    have := congrArg (Int.cast (R := ZMod p)) hq
    simpa [Int.cast_mul, Int.cast_natCast] using this
  field_simp [h2ne, hden_ne]
  linear_combination hZ

private noncomputable def hurwitzToMat {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (x y : ZMod p) (hxy : x ^ 2 + y ^ 2 = -1) :
    Hurwitz →+* Matrix (Fin 2) (Fin 2) (ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have := hp.two_le; omega
  let toZMod : ℚ → ZMod p := fun q => (q.num : ZMod p) * (q.den : ZMod p)⁻¹
  let evalMat (q : Quaternion ℚ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    let a := toZMod q.re
    let b := toZMod q.imI
    let c := toZMod q.imJ
    let d := toZMod q.imK
    !![a + b * x + d * y, b * y - c - d * x;
       b * y + c - d * x, a - b * x - d * y]
  have htoZMod_half : ∀ k : ℤ, toZMod ((k : ℚ) / 2) = (k : ZMod p) * (2 : ZMod p)⁻¹ :=
    toZMod_half hp hp_odd
  refine
    { toFun := fun α => evalMat α.1
      map_one' := by
        have h1 : toZMod 1 = 1 := by simp [toZMod]
        have h0 : toZMod 0 = 0 := by simp [toZMod]
        ext i j; fin_cases i <;> fin_cases j <;> simp [evalMat, h1, h0]
      map_zero' := by
        have h0 : toZMod 0 = 0 := by simp [toZMod]
        ext i j; fin_cases i <;> fin_cases j <;> simp [evalMat, h0]
      map_add' := by
        rintro ⟨_, ⟨a₁, b₁, c₁, d₁, rfl, _, _, _⟩⟩ ⟨_, ⟨a₂, b₂, c₂, d₂, rfl, _, _, _⟩⟩
        have hadd : ∀ u v : ℤ, toZMod ((u : ℚ) / 2 + (v : ℚ) / 2) =
            toZMod ((u : ℚ) / 2) + toZMod ((v : ℚ) / 2) := by
          intro u v
          rw [← add_div, ← Int.cast_add, htoZMod_half, htoZMod_half, htoZMod_half, Int.cast_add, add_mul]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [evalMat, hadd] <;> ring
      map_mul' := by
        rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
        obtain ⟨a₁, b₁, c₁, d₁, rfl, h1, h2, h3⟩ := hq₁
        obtain ⟨a₂, b₂, c₂, d₂, rfl, k1, k2, k3⟩ := hq₂
        have hmul_mem := hurwitzSubring.mul_mem
          (⟨a₁, b₁, c₁, d₁, rfl, h1, h2, h3⟩ : _ ∈ hurwitzSubring)
          (⟨a₂, b₂, c₂, d₂, rfl, k1, k2, k3⟩ : _ ∈ hurwitzSubring)
        obtain ⟨A, B, C, D, hABCD, _, _, _⟩ := hmul_mem
        have hAQ : (A : ℚ) / 2 = ((a₁ : ℚ) / 2) * ((a₂ : ℚ) / 2) - ((b₁ : ℚ) / 2) * ((b₂ : ℚ) / 2) -
            ((c₁ : ℚ) / 2) * ((c₂ : ℚ) / 2) - ((d₁ : ℚ) / 2) * ((d₂ : ℚ) / 2) := by
          have := congrArg QuaternionAlgebra.re hABCD; dsimp at this; linarith
        have hBQ : (B : ℚ) / 2 = ((a₁ : ℚ) / 2) * ((b₂ : ℚ) / 2) + ((b₁ : ℚ) / 2) * ((a₂ : ℚ) / 2) +
            ((c₁ : ℚ) / 2) * ((d₂ : ℚ) / 2) - ((d₁ : ℚ) / 2) * ((c₂ : ℚ) / 2) := by
          have := congrArg QuaternionAlgebra.imI hABCD; dsimp at this; linarith
        have hCQ : (C : ℚ) / 2 = ((a₁ : ℚ) / 2) * ((c₂ : ℚ) / 2) - ((b₁ : ℚ) / 2) * ((d₂ : ℚ) / 2) +
            ((c₁ : ℚ) / 2) * ((a₂ : ℚ) / 2) + ((d₁ : ℚ) / 2) * ((b₂ : ℚ) / 2) := by
          have := congrArg QuaternionAlgebra.imJ hABCD; dsimp at this; linarith
        have hDQ : (D : ℚ) / 2 = ((a₁ : ℚ) / 2) * ((d₂ : ℚ) / 2) + ((b₁ : ℚ) / 2) * ((c₂ : ℚ) / 2) -
            ((c₁ : ℚ) / 2) * ((b₂ : ℚ) / 2) + ((d₁ : ℚ) / 2) * ((a₂ : ℚ) / 2) := by
          have := congrArg QuaternionAlgebra.imK hABCD; dsimp at this; linarith
        have hcastZ : ∀ (X : ℤ) (rhs : ℤ), 2 * X = rhs →
            (2 : ZMod p) * (X : ZMod p) = (rhs : ZMod p) := fun X rhs h => by
          have := congrArg (Int.cast (R := ZMod p)) h; simpa using this
        have hAZ : toZMod ((A : ℚ) / 2) =
            toZMod ((a₁ : ℚ) / 2) * toZMod ((a₂ : ℚ) / 2) - toZMod ((b₁ : ℚ) / 2) * toZMod ((b₂ : ℚ) / 2) -
            toZMod ((c₁ : ℚ) / 2) * toZMod ((c₂ : ℚ) / 2) - toZMod ((d₁ : ℚ) / 2) * toZMod ((d₂ : ℚ) / 2) := by
          simp only [htoZMod_half]
          have hI : 2 * A = a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂ := by
            have : (2 * A : ℚ) = a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂ := by linarith
            exact_mod_cast this
          have hZ := hcastZ A _ hI; push_cast at hZ
          have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
          linear_combination ((2 : ZMod p)⁻¹ ^ 2) * hZ - (A : ZMod p) * (2 : ZMod p)⁻¹ * hinv
        have hBZ : toZMod ((B : ℚ) / 2) =
            toZMod ((a₁ : ℚ) / 2) * toZMod ((b₂ : ℚ) / 2) + toZMod ((b₁ : ℚ) / 2) * toZMod ((a₂ : ℚ) / 2) +
            toZMod ((c₁ : ℚ) / 2) * toZMod ((d₂ : ℚ) / 2) - toZMod ((d₁ : ℚ) / 2) * toZMod ((c₂ : ℚ) / 2) := by
          simp only [htoZMod_half]
          have hI : 2 * B = a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂ := by
            have : (2 * B : ℚ) = a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂ := by linarith
            exact_mod_cast this
          have hZ := hcastZ B _ hI; push_cast at hZ
          have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
          linear_combination ((2 : ZMod p)⁻¹ ^ 2) * hZ - (B : ZMod p) * (2 : ZMod p)⁻¹ * hinv
        have hCZ : toZMod ((C : ℚ) / 2) =
            toZMod ((a₁ : ℚ) / 2) * toZMod ((c₂ : ℚ) / 2) - toZMod ((b₁ : ℚ) / 2) * toZMod ((d₂ : ℚ) / 2) +
            toZMod ((c₁ : ℚ) / 2) * toZMod ((a₂ : ℚ) / 2) + toZMod ((d₁ : ℚ) / 2) * toZMod ((b₂ : ℚ) / 2) := by
          simp only [htoZMod_half]
          have hI : 2 * C = a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂ := by
            have : (2 * C : ℚ) = a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂ := by linarith
            exact_mod_cast this
          have hZ := hcastZ C _ hI; push_cast at hZ
          have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
          linear_combination ((2 : ZMod p)⁻¹ ^ 2) * hZ - (C : ZMod p) * (2 : ZMod p)⁻¹ * hinv
        have hDZ : toZMod ((D : ℚ) / 2) =
            toZMod ((a₁ : ℚ) / 2) * toZMod ((d₂ : ℚ) / 2) + toZMod ((b₁ : ℚ) / 2) * toZMod ((c₂ : ℚ) / 2) -
            toZMod ((c₁ : ℚ) / 2) * toZMod ((b₂ : ℚ) / 2) + toZMod ((d₁ : ℚ) / 2) * toZMod ((a₂ : ℚ) / 2) := by
          simp only [htoZMod_half]
          have hI : 2 * D = a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂ := by
            have : (2 * D : ℚ) = a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂ := by linarith
            exact_mod_cast this
          have hZ := hcastZ D _ hI; push_cast at hZ
          have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
          linear_combination ((2 : ZMod p)⁻¹ ^ 2) * hZ - (D : ZMod p) * (2 : ZMod p)⁻¹ * hinv
        change evalMat (⟨(a₁ : ℚ) / 2, (b₁ : ℚ) / 2, (c₁ : ℚ) / 2, (d₁ : ℚ) / 2⟩ *
          ⟨(a₂ : ℚ) / 2, (b₂ : ℚ) / 2, (c₂ : ℚ) / 2, (d₂ : ℚ) / 2⟩) = _
        rw [hABCD]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [evalMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, hAZ, hBZ, hCZ, hDZ,
            Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · linear_combination (toZMod ((b₁ : ℚ) / 2) * toZMod ((b₂ : ℚ) / 2) +
            toZMod ((d₁ : ℚ) / 2) * toZMod ((d₂ : ℚ) / 2)) * (-hxy)
        · linear_combination (toZMod ((b₁ : ℚ) / 2) * toZMod ((d₂ : ℚ) / 2) -
            toZMod ((d₁ : ℚ) / 2) * toZMod ((b₂ : ℚ) / 2)) * hxy
        · linear_combination (toZMod ((d₁ : ℚ) / 2) * toZMod ((b₂ : ℚ) / 2) -
            toZMod ((b₁ : ℚ) / 2) * toZMod ((d₂ : ℚ) / 2)) * hxy
        · linear_combination (toZMod ((b₁ : ℚ) / 2) * toZMod ((b₂ : ℚ) / 2) +
            toZMod ((d₁ : ℚ) / 2) * toZMod ((d₂ : ℚ) / 2)) * (-hxy) }

private lemma hurwitzToMat_det {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (x y : ZMod p) (hxy : x ^ 2 + y ^ 2 = -1) (α : Hurwitz) :
    (hurwitzToMat hp hp_odd x y hxy α).det = (hnorm α : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have := hp.two_le; omega
  obtain ⟨a, b, c, d, hq, _, _, _⟩ := α.2
  have hnorm_eq : 4 * (hnorm α : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    have h1 : (hnorm α : ℚ) = Quaternion.normSq α.1 := hnorm_cast α
    rw [hq, Quaternion.normSq_def'] at h1
    have h2 : 4 * (hnorm α : ℚ) = (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by linarith
    exact_mod_cast h2
  have hnorm_Z : (4 : ZMod p) * (hnorm α : ZMod p) = (a : ZMod p) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    have := congrArg (Int.cast (R := ZMod p)) hnorm_eq
    simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using this
  have hhalf := toZMod_half hp hp_odd
  rw [Matrix.det_fin_two]
  simp only [hurwitzToMat, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hq,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hhalf]
  have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have hinv4 : (4 : ZMod p) * (2 : ZMod p)⁻¹ ^ 2 = 1 := by
    linear_combination (2 * (2 : ZMod p)⁻¹ + 1) * hinv
  linear_combination -((2 : ZMod p)⁻¹ ^ 2) * hnorm_Z +
    ((b : ZMod p) ^ 2 + (d : ZMod p) ^ 2) * (2 : ZMod p)⁻¹ ^ 2 * (-hxy) +
    (hnorm α : ZMod p) * hinv4

private lemma hurwitzToMat_ker_and_surj {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (x y : ZMod p) (hxy : x ^ 2 + y ^ 2 = -1) :
    (∀ α : Hurwitz, hurwitzToMat hp hp_odd x y hxy α = 0 ↔ ∃ γ : Hurwitz, α = (p : Hurwitz) * γ) ∧
    Function.Surjective (hurwitzToMat hp hp_odd x y hxy) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have := hp.two_le; omega
  have hhalf := toZMod_half hp hp_odd
  constructor
  · intro α
    constructor
    · intro h0
      obtain ⟨a, b, c, d, hq, h1, h2, h3⟩ := α.2
      have e00 := congr_fun (congr_fun h0 0) 0
      have e01 := congr_fun (congr_fun h0 0) 1
      have e10 := congr_fun (congr_fun h0 1) 0
      have e11 := congr_fun (congr_fun h0 1) 1
      simp only [hurwitzToMat, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hq,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.zero_apply, hhalf] at e00 e01 e10 e11
      have ha : (a : ZMod p) = 0 := by
        have h : (2 : ZMod p) * ((a : ZMod p) * (2 : ZMod p)⁻¹) = 0 := by linear_combination e00 + e11
        rwa [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one] at h
      have hc : (c : ZMod p) = 0 := by
        have h : (2 : ZMod p) * ((c : ZMod p) * (2 : ZMod p)⁻¹) = 0 := by linear_combination e10 - e01
        rwa [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one] at h
      rw [ha, zero_mul, zero_add] at e00
      rw [hc, zero_mul, sub_zero] at e01
      have hb : (b : ZMod p) = 0 := by
        have h : ((b : ZMod p) * (2 : ZMod p)⁻¹) * (x ^ 2 + y ^ 2) = 0 := by
          linear_combination x * e00 + y * e01
        rw [hxy, mul_neg_one, neg_eq_zero, mul_eq_zero] at h
        exact h.resolve_right (inv_ne_zero h2ne)
      have hd : (d : ZMod p) = 0 := by
        have h : ((d : ZMod p) * (2 : ZMod p)⁻¹) * (x ^ 2 + y ^ 2) = 0 := by
          linear_combination y * e00 - x * e01
        rw [hxy, mul_neg_one, neg_eq_zero, mul_eq_zero] at h
        exact h.resolve_right (inv_ne_zero h2ne)
      obtain ⟨a', ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
      obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
      obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc
      obtain ⟨d', hd'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (p : ℤ) = 2 * t + 1 := by
        have := hp.eq_two_or_odd.resolve_left hp_odd
        exact ⟨(p : ℤ) / 2, by omega⟩
      have hpar_mul : ∀ u v : ℤ, ((p : ℤ) * u) % 2 = ((p : ℤ) * v) % 2 → u % 2 = v % 2 := by
        intro u v huv
        have : (2 * (t * u) + u) % 2 = (2 * (t * v) + v) % 2 := by
          rw [ht] at huv; ring_nf at huv ⊢; exact huv
        omega
      have hp1 : a' % 2 = b' % 2 := hpar_mul a' b' (by rw [← ha', ← hb', h1])
      have hp2 : b' % 2 = c' % 2 := hpar_mul b' c' (by rw [← hb', ← hc', h2])
      have hp3 : c' % 2 = d' % 2 := hpar_mul c' d' (by rw [← hc', ← hd', h3])
      refine ⟨ofDoubled a' b' c' d' hp1 hp2 hp3, ?_⟩
      apply Subtype.ext
      rw [hq]
      ext <;> simp [ofDoubled, ha', hb', hc', hd', mul_div_assoc]
    · rintro ⟨γ, rfl⟩
      rw [map_mul, map_natCast]
      have hp0 : (p : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.natCast_apply]
      rw [hp0, zero_mul]
  · intro M
    let aZ : ZMod p := (M 0 0 + M 1 1) * (2 : ZMod p)⁻¹
    let cZ : ZMod p := (M 1 0 - M 0 1) * (2 : ZMod p)⁻¹
    let uZ : ZMod p := (M 0 0 - M 1 1) * (2 : ZMod p)⁻¹
    let vZ : ZMod p := (M 0 1 + M 1 0) * (2 : ZMod p)⁻¹
    let bZ : ZMod p := -(uZ * x + vZ * y)
    let dZ : ZMod p := -(uZ * y - vZ * x)
    let α : Hurwitz := ofDoubled (2 * aZ.val) (2 * bZ.val) (2 * cZ.val) (2 * dZ.val)
      (by omega) (by omega) (by omega)
    refine ⟨α, ?_⟩
    have h2 : ∀ z : ZMod p, ((2 * (z.val : ℤ) : ℤ) : ZMod p) * (2 : ZMod p)⁻¹ = z := by
      intro z
      push_cast
      rw [ZMod.natCast_zmod_val, mul_comm, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hurwitzToMat, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, α, ofDoubled,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hhalf, h2,
        aZ, bZ, cZ, dZ, uZ, vZ, Fin.zero_eta, Fin.mk_one]
    · linear_combination -((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) * hxy + (M 0 0) * hinv
    · linear_combination -((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹) * hxy + (M 0 1) * hinv
    · linear_combination -((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹) * hxy + (M 1 0) * hinv
    · linear_combination ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) * hxy + (M 1 1) * hinv

private lemma numClasses_prime {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    numClasses p = p + 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := exists_sq_add_sq_eq_neg_one hp
  let φ := hurwitzToMat hp hp_odd x y hxy
  have ⟨hker, hsurj⟩ := hurwitzToMat_ker_and_surj hp hp_odd x y hxy
  -- Projective line `P¹(ZMod p) ≃ Option (ZMod p)` has cardinality `p + 1`
  -- Map `α` of norm `p` to the unique generator of `ker (φ α)` in `Option (ZMod p)`:
  -- `some t` represents vector `(1, t)`, `none` represents vector `(0, 1)`.
  let toProj : Matrix (Fin 2) (Fin 2) (ZMod p) → Option (ZMod p) := fun M =>
    if M 0 1 ≠ 0 then some (-(M 0 0) * (M 0 1)⁻¹)
    else if M 1 1 ≠ 0 then some (-(M 1 0) * (M 1 1)⁻¹)
    else none
  have hmulVec_zero : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), M ≠ 0 → M.det = 0 →
      match toProj M with
      | some t => M 0 0 + M 0 1 * t = 0 ∧ M 1 0 + M 1 1 * t = 0
      | none => M 0 1 = 0 ∧ M 1 1 = 0 := by
    intro M hM hdet
    rw [Matrix.det_fin_two] at hdet
    dsimp only [toProj]
    split_ifs with h01 h11
    · refine ⟨by field_simp [h01]; ring, ?_⟩
      have h1 : M 0 1 * (M 1 0 + M 1 1 * (-(M 0 0) * (M 0 1)⁻¹)) = 0 := by
        have hinv : M 0 1 * (M 0 1)⁻¹ = 1 := mul_inv_cancel₀ h01
        linear_combination -hdet - M 1 1 * M 0 0 * hinv
      exact (mul_eq_zero.mp h1).resolve_left h01
    · have h01' : M 0 1 = 0 := not_not.mp h01
      refine ⟨?_, by field_simp [h11]; ring⟩
      have h00 : M 0 0 = 0 := by
        rw [h01', zero_mul, sub_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_right h11
      simp [h00, h01']
    · exact ⟨not_not.mp h01, not_not.mp h11⟩
  have hsame_proj : ∀ {M N : Matrix (Fin 2) (Fin 2) (ZMod p)},
      M ≠ 0 → M.det = 0 → N ≠ 0 → N.det = 0 →
      toProj M = toProj N → ∃ A : Matrix (Fin 2) (Fin 2) (ZMod p), M = A * N := by
    intro M N hM hMd hN hNd heq
    have hm := hmulVec_zero M hM hMd
    have hn := hmulVec_zero N hN hNd
    rw [heq] at hm
    cases h : toProj N with
    | none =>
      rw [h] at hm hn
      have hNne : N 0 0 ≠ 0 ∨ N 1 0 ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hN; ext i j; fin_cases i <;> fin_cases j <;> simp [hc.1, hc.2, hn.1, hn.2]
      rcases hNne with h0 | h1
      · refine ⟨!![M 0 0 * (N 0 0)⁻¹, 0; M 1 0 * (N 0 0)⁻¹, 0], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hm.1, hm.2, hn.1, hn.2,
            inv_mul_cancel_right₀ h0]
      · refine ⟨!![0, M 0 0 * (N 1 0)⁻¹; 0, M 1 0 * (N 1 0)⁻¹], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hm.1, hm.2, hn.1, hn.2,
            inv_mul_cancel_right₀ h1]
    | some t =>
      rw [h] at hm hn
      have hNne : N 0 1 ≠ 0 ∨ N 1 1 ≠ 0 := by
        by_contra hc
        push Not at hc
        have h00 : N 0 0 = 0 := by simpa [hc.1] using hn.1
        have h10 : N 1 0 = 0 := by simpa [hc.2] using hn.2
        apply hN; ext i j; fin_cases i <;> fin_cases j <;> simp [hc.1, hc.2, h00, h10]
      rcases hNne with h0 | h1
      · refine ⟨!![M 0 1 * (N 0 1)⁻¹, 0; M 1 1 * (N 0 1)⁻¹, 0], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, zero_mul, add_zero, Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · have hinv : (N 0 1)⁻¹ * N 0 1 = 1 := inv_mul_cancel₀ h0
          linear_combination hm.1 - M 0 1 * (N 0 1)⁻¹ * hn.1 + M 0 1 * t * hinv
        · exact (inv_mul_cancel_right₀ h0 (M 0 1)).symm
        · have hinv : (N 0 1)⁻¹ * N 0 1 = 1 := inv_mul_cancel₀ h0
          linear_combination hm.2 - M 1 1 * (N 0 1)⁻¹ * hn.1 + M 1 1 * t * hinv
        · exact (inv_mul_cancel_right₀ h0 (M 1 1)).symm
      · refine ⟨!![0, M 0 1 * (N 1 1)⁻¹; 0, M 1 1 * (N 1 1)⁻¹], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, zero_mul, zero_add, Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · have hinv : (N 1 1)⁻¹ * N 1 1 = 1 := inv_mul_cancel₀ h1
          linear_combination hm.1 - M 0 1 * (N 1 1)⁻¹ * hn.2 + M 0 1 * t * hinv
        · exact (inv_mul_cancel_right₀ h1 (M 0 1)).symm
        · have hinv : (N 1 1)⁻¹ * N 1 1 = 1 := inv_mul_cancel₀ h1
          linear_combination hm.2 - M 1 1 * (N 1 1)⁻¹ * hn.2 + M 1 1 * t * hinv
        · exact (inv_mul_cancel_right₀ h1 (M 1 1)).symm
  have hproj_mul : ∀ {A N : Matrix (Fin 2) (Fin 2) (ZMod p)},
      IsUnit A.det → N ≠ 0 → N.det = 0 → toProj (A * N) = toProj N := by
    intro A N hAd hN hNd
    have hAN_ne : A * N ≠ 0 := by
      intro h0
      have h1 : A⁻¹ * (A * N) = 0 := by rw [h0, mul_zero]
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAd, Matrix.one_mul] at h1
      exact hN h1
    have hAN_det : (A * N).det = 0 := by rw [Matrix.det_mul, hNd, mul_zero]
    have h1 := hmulVec_zero N hN hNd
    have h2 := hmulVec_zero (A * N) hAN_ne hAN_det
    cases hN' : toProj N with
    | none =>
      rw [hN'] at h1
      have hAN01 : (A * N) 0 1 = 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two, h1.1, h1.2]
      have hAN11 : (A * N) 1 1 = 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two, h1.1, h1.2]
      simp [toProj, hAN01, hAN11]
    | some t =>
      rw [hN'] at h1
      have hAN0 : (A * N) 0 0 + (A * N) 0 1 * t = 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination A 0 0 * h1.1 + A 0 1 * h1.2
      have hAN1 : (A * N) 1 0 + (A * N) 1 1 * t = 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination A 1 0 * h1.1 + A 1 1 * h1.2
      have hANne : (A * N) 0 1 ≠ 0 ∨ (A * N) 1 1 ≠ 0 := by
        by_contra hc
        push Not at hc
        have h00 : (A * N) 0 0 = 0 := by simpa [hc.1] using hAN0
        have h10 : (A * N) 1 0 = 0 := by simpa [hc.2] using hAN1
        apply hAN_ne; ext i j; fin_cases i <;> fin_cases j <;> simp [hc.1, hc.2, h00, h10]
      dsimp only [toProj]
      rcases hANne with h0 | h1'
      · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]; congr 1
        have : (A * N) 0 1 * t = -(A * N) 0 0 := eq_neg_of_add_eq_zero_right hAN0
        field_simp [h0]; linear_combination -this
      · split_ifs with h0
        · congr 1
          have : (A * N) 0 1 * t = -(A * N) 0 0 := eq_neg_of_add_eq_zero_right hAN0
          field_simp [h0]; linear_combination -this
        · congr 1
          have : (A * N) 1 1 * t = -(A * N) 1 0 := eq_neg_of_add_eq_zero_right hAN1
          field_simp [h1']; linear_combination -this
  have hφ_ne : ∀ α : Hurwitz, hnorm α = p → φ α ≠ 0 := by
    intro α hα h0
    obtain ⟨γ, rfl⟩ := (hker α).mp h0
    rw [hnorm_mul, hnorm_natCast] at hα
    have : p ^ 2 ∣ p := ⟨hnorm γ, hα.symm⟩
    have := Nat.le_of_dvd hp.pos this
    nlinarith [hp.two_le]
  have hφ_det : ∀ α : Hurwitz, hnorm α = p → (φ α).det = 0 := by
    intro α hα
    rw [hurwitzToMat_det, hα, ZMod.natCast_self]
  let f : NormClass p → Option (ZMod p) :=
    Quotient.lift (fun α => toProj (φ α.1)) (by
      rintro ⟨α₁, hα₁⟩ ⟨α₂, hα₂⟩ ⟨u, hu, rfl⟩
      rw [map_mul]
      have hud : IsUnit (φ u).det := by
        rw [hurwitzToMat_det, hu, Nat.cast_one]
        exact isUnit_one
      exact hproj_mul hud (hφ_ne α₂ hα₂) (hφ_det α₂ hα₂))
  have hbij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ heq
      obtain ⟨⟨α₁, hα₁⟩, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨⟨α₂, hα₂⟩, rfl⟩ := Quotient.exists_rep c₂
      obtain ⟨A, hA⟩ := hsame_proj (hφ_ne α₁ hα₁) (hφ_det α₁ hα₁) (hφ_ne α₂ hα₂) (hφ_det α₂ hα₂) heq
      obtain ⟨γ, hγ⟩ := hsurj A
      have hdiff : φ (α₁ - γ * α₂) = 0 := by rw [map_sub, map_mul, hγ, hA, sub_self]
      obtain ⟨δ, hδ⟩ := (hker _).mp hdiff
      have hα₁_eq : α₁ = (γ + δ * hconj α₂) * α₂ := by
        have h1 : α₁ = γ * α₂ + (p : Hurwitz) * δ := by rw [← hδ]; abel
        have hcomm : (p : Hurwitz) * δ = δ * (p : Hurwitz) := by
          apply Subtype.ext; ext <;> simp [mul_comm]
        rw [h1, hcomm, show (p : Hurwitz) = hconj α₂ * α₂ by rw [hconj_mul, hα₂]]
        noncomm_ring
      have hu : hnorm (γ + δ * hconj α₂) = 1 := by
        have := congrArg hnorm hα₁_eq
        rw [hα₁, hnorm_mul, hα₂] at this
        exact Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
      exact Quotient.sound ⟨γ + δ * hconj α₂, hu, hα₁_eq⟩
    · intro o
      let M : Matrix (Fin 2) (Fin 2) (ZMod p) := match o with
        | some t => !![-t, 1; 0, 0]
        | none => !![1, 0; 0, 0]
      have hM_ne : M ≠ 0 := by
        cases o <;> intro h0
        · have := congr_fun (congr_fun h0 0) 0; simp [M] at this
        · have := congr_fun (congr_fun h0 0) 1; simp [M] at this
      have hM_det : M.det = 0 := by
        cases o <;> simp [M, Matrix.det_fin_two]
      have hM_proj : toProj M = o := by
        cases o with
        | none => simp [M, toProj]
        | some t => simp [M, toProj]
      obtain ⟨γ, hγ⟩ := hsurj M
      obtain ⟨α, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, ⟨s, t, hst⟩⟩ := exists_right_gcd γ (p : Hurwitz)
      have hα_dvd_p2 : hnorm α ∣ p ^ 2 := ⟨hnorm y₀, by rw [← hnorm_natCast p, hy₀, hnorm_mul, mul_comm]⟩
      have hp_dvd_α : p ∣ hnorm α := by
        have hγ_det : (hnorm γ : ZMod p) = 0 := by
          rw [← hurwitzToMat_det hp hp_odd x y hxy, hγ, hM_det]
        have hp_dvd_γ : p ∣ hnorm γ := (ZMod.natCast_eq_zero_iff _ p).mp hγ_det
        obtain ⟨k, hk⟩ := hp_dvd_γ
        have hprod : α * hconj α = (hnorm α : Hurwitz) := mul_hconj α
        have hcomm : ∀ w : Hurwitz, w * (p : Hurwitz) = (p : Hurwitz) * w := fun w => by
          apply Subtype.ext; ext <;> simp [mul_comm]
        have hfactor_p : ∃ w : Hurwitz, (hnorm α : Hurwitz) = (p : Hurwitz) * w := by
          refine ⟨s * (k : Hurwitz) * hconj s + t * hconj γ * hconj s + s * γ * hconj t +
            (p : Hurwitz) * (t * hconj t), ?_⟩
          rw [← hprod, hst, show hconj (s * γ + t * (p : Hurwitz)) = hconj γ * hconj s + (p : Hurwitz) * hconj t by
            apply Subtype.ext
            change star (s.1 * γ.1 + t.1 * (p : Quaternion ℚ)) = star γ.1 * star s.1 + (p : Quaternion ℚ) * star t.1
            rw [star_add, star_mul, star_mul, star_natCast]]
          have hγc : γ * hconj γ = (p : Hurwitz) * (k : Hurwitz) := by rw [mul_hconj, hk, Nat.cast_mul]
          have h1 : s * ((p : Hurwitz) * (k : Hurwitz)) * hconj s =
              (p : Hurwitz) * (s * (k : Hurwitz) * hconj s) := by
            rw [← mul_assoc s, hcomm s]; noncomm_ring
          have h2 : s * γ * ((p : Hurwitz) * hconj t) = (p : Hurwitz) * (s * γ * hconj t) := by
            rw [← mul_assoc, hcomm (s * γ), mul_assoc]
          have h3 : t * (p : Hurwitz) * (hconj γ * hconj s) = (p : Hurwitz) * (t * hconj γ * hconj s) := by
            rw [hcomm t, mul_assoc, mul_assoc]
          have h4 : t * (p : Hurwitz) * ((p : Hurwitz) * hconj t) =
              (p : Hurwitz) * ((p : Hurwitz) * (t * hconj t)) := by
            rw [hcomm t, mul_assoc, ← mul_assoc t, hcomm t, mul_assoc]
          calc
            (s * γ + t * (p : Hurwitz)) * (hconj γ * hconj s + (p : Hurwitz) * hconj t)
              = s * (γ * hconj γ) * hconj s + s * γ * ((p : Hurwitz) * hconj t) +
                t * (p : Hurwitz) * (hconj γ * hconj s) +
                t * (p : Hurwitz) * ((p : Hurwitz) * hconj t) := by noncomm_ring
            _ = (p : Hurwitz) * (s * (k : Hurwitz) * hconj s + t * hconj γ * hconj s +
                s * γ * hconj t + (p : Hurwitz) * (t * hconj t)) := by
                  rw [hγc, h1, h2, h3, h4]; noncomm_ring
        obtain ⟨w, hw⟩ := hfactor_p
        have hw_norm := congrArg hnorm hw
        rw [hnorm_natCast, hnorm_mul, hnorm_natCast] at hw_norm
        exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨hnorm w, hw_norm⟩
      have hα_ne_p2 : hnorm α ≠ p ^ 2 := by
        intro h2
        have hy_one : hnorm y₀ = 1 := by
          have := congrArg hnorm hy₀
          rw [hnorm_natCast, hnorm_mul, h2] at this
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by linarith)
        have hγ_div_p : ∃ w, γ = (p : Hurwitz) * w := by
          have hα_eq : α = hconj y₀ * (p : Hurwitz) := by
            rw [hy₀, ← mul_assoc, hconj_mul, hy_one, Nat.cast_one, one_mul]
          refine ⟨x₀ * hconj y₀, ?_⟩
          have hcomm : ∀ w : Hurwitz, w * (p : Hurwitz) = (p : Hurwitz) * w := fun w => by
            apply Subtype.ext; ext <;> simp [mul_comm]
          rw [hx₀, hα_eq, ← mul_assoc, hcomm]
        exact hM_ne (hγ ▸ (hker γ).mpr hγ_div_p)
      have hα_norm : hnorm α = p := by
        obtain ⟨c, hc⟩ := hp_dvd_α
        rw [hc] at hα_dvd_p2 hα_ne_p2
        have hc_dvd : c ∣ p := by
          rw [sq] at hα_dvd_p2
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hα_dvd_p2
        rcases hp.eq_one_or_self_of_dvd c hc_dvd with rfl | rfl
        · rw [mul_one] at hc; exact hc
        · exfalso; exact hα_ne_p2 (by ring)
      refine ⟨Quotient.mk (leftAssocSetoid p) ⟨α, hα_norm⟩, ?_⟩
      change toProj (φ α) = o
      rw [← hM_proj]
      have hM_eq : M = φ x₀ * φ α := by rw [← hγ, hx₀, map_mul]
      have hφ_α_ne := hφ_ne α hα_norm
      have hφ_α_det := hφ_det α hα_norm
      -- `M = φ x₀ * φ α`, both nonzero of det 0, so they have the same right kernel (`toProj`)!
      have hker_sub : match toProj (φ α) with
          | some t => M 0 0 + M 0 1 * t = 0 ∧ M 1 0 + M 1 1 * t = 0
          | none => M 0 1 = 0 ∧ M 1 1 = 0 := by
        have h1 := hmulVec_zero (φ α) hφ_α_ne hφ_α_det
        cases hpa : toProj (φ α) with
        | none =>
          rw [hpa] at h1
          rw [hM_eq]
          exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, h1.1, h1.2],
            by simp [Matrix.mul_apply, Fin.sum_univ_two, h1.1, h1.2]⟩
        | some t =>
          rw [hpa] at h1
          rw [hM_eq]
          exact ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination φ x₀ 0 0 * h1.1 + φ x₀ 0 1 * h1.2,
            by simp only [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination φ x₀ 1 0 * h1.1 + φ x₀ 1 1 * h1.2⟩
      cases hpa : toProj (φ α) with
      | none =>
        rw [hpa] at hker_sub
        simp [toProj, hker_sub.1, hker_sub.2]
      | some t =>
        rw [hpa] at hker_sub
        have hMne1 : M 0 1 ≠ 0 ∨ M 1 1 ≠ 0 := by
          by_contra hc; push Not at hc
          have h00 : M 0 0 = 0 := by simpa [hc.1] using hker_sub.1
          have h10 : M 1 0 = 0 := by simpa [hc.2] using hker_sub.2
          apply hM_ne; ext i j; fin_cases i <;> fin_cases j <;> simp [hc.1, hc.2, h00, h10]
        dsimp only [toProj]
        rcases hMne1 with h0 | h1
        · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]; congr 1
          have : M 0 1 * t = -M 0 0 := eq_neg_of_add_eq_zero_right hker_sub.1
          field_simp [h0]; linear_combination this
        · split_ifs with h0
          · congr 1
            have : M 0 1 * t = -M 0 0 := eq_neg_of_add_eq_zero_right hker_sub.1
            field_simp [h0]; linear_combination this
          · congr 1
            have : M 1 1 * t = -M 1 0 := eq_neg_of_add_eq_zero_right hker_sub.2
            field_simp [h1]; linear_combination this
  have hcard := Fintype.card_of_bijective hbij
  simpa [numClasses, Fintype.card_option, ZMod.card] using hcard

/-! ### Part 7: Prime powers `p ^ k` and full odd-`n` formula -/

private lemma numClasses_prime_pow {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    numClasses (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [numClasses_one]
    | 1 =>
      rw [pow_one, numClasses_prime hp hp_odd, Finset.sum_range_succ, Finset.sum_range_one]
      simp [add_comm]
    | k + 2 =>
      -- Partition `NormClass (p ^ (k + 2))` into:
      -- (1) divisible by `p` (card = `numClasses (p ^ k)`)
      -- (2) not divisible by `p` (primitive): each has a unique right divisor `[π] ∈ NormClass p`,
      --     and `α = β * π` where `[β] ∈ NormClass (p ^ (k + 1))` is NOT right-divisible by `hconj π`
      --     (card for each `[π]` is `numClasses (p ^ (k + 1)) - numClasses (p ^ k)`).
      have hcomm : ∀ w : Hurwitz, w * (p : Hurwitz) = (p : Hurwitz) * w := fun w => by
        apply Subtype.ext; ext <;> simp [mul_comm]
      have hcancel_right : ∀ {x y z : Hurwitz}, z ≠ 0 → x * z = y * z → x = y := by
        intro x y z hz h
        have h1 : x * (z * hconj z) = y * (z * hconj z) := by rw [← mul_assoc, ← mul_assoc, h]
        rw [mul_hconj] at h1
        exact hurwitz_cancel_nat (Nat.pos_of_ne_zero (mt (hnorm_eq_zero_iff z).mp hz)) h1
      let isDivP : NormClass (p ^ (k + 2)) → Prop :=
        Quotient.lift (fun α => ∃ γ : Hurwitz, α.1 = γ * (p : Hurwitz)) (by
          rintro ⟨α₁, _⟩ ⟨α₂, _⟩ ⟨u, hu, rfl⟩
          simp only [eq_iff_iff]
          constructor
          · rintro ⟨γ, hγ⟩
            refine ⟨hconj u * γ, ?_⟩
            rw [mul_assoc, ← hγ, ← mul_assoc, hconj_mul, hu, Nat.cast_one, one_mul]
          · rintro ⟨γ, rfl⟩
            exact ⟨u * γ, (mul_assoc u γ _).symm⟩)
      let Sdiv := Finset.univ.filter (fun c : NormClass (p ^ (k + 2)) => isDivP c)
      let Sndiv := Finset.univ.filter (fun c : NormClass (p ^ (k + 2)) => ¬ isDivP c)
      have hcard_split : numClasses (p ^ (k + 2)) = Sdiv.card + Sndiv.card := by
        rw [numClasses, ← Finset.card_univ]
        exact (Finset.card_filter_add_card_filter_not _).symm
      -- Count `Sdiv` = `numClasses (p ^ k)`
      have hcard_div : Sdiv.card = numClasses (p ^ k) := by
        rw [numClasses, ← Finset.card_univ]
        symm
        let mulP : NormClass (p ^ k) → NormClass (p ^ (k + 2)) :=
          Quotient.lift (fun γ => Quotient.mk (leftAssocSetoid _)
            ⟨γ.1 * (p : Hurwitz), by rw [hnorm_mul, γ.2, hnorm_natCast]; ring⟩) (by
            rintro ⟨γ₁, _⟩ ⟨γ₂, _⟩ ⟨u, hu, rfl⟩
            exact Quotient.sound ⟨u, hu, mul_assoc u γ₂ _⟩)
        refine Finset.card_bij (fun c _ => mulP c) ?_ ?_ ?_
        · intro c _
          obtain ⟨⟨γ, hγ⟩, rfl⟩ := Quotient.exists_rep c
          simp only [Sdiv, Finset.mem_filter, Finset.mem_univ, true_and, mulP, Quotient.lift_mk]
          exact ⟨γ, rfl⟩
        · intro c₁ _ c₂ _ h
          obtain ⟨⟨γ₁, hγ₁⟩, rfl⟩ := Quotient.exists_rep c₁
          obtain ⟨⟨γ₂, hγ₂⟩, rfl⟩ := Quotient.exists_rep c₂
          obtain ⟨u, hu, heq⟩ := Quotient.exact h
          change γ₁ * (p : Hurwitz) = u * (γ₂ * (p : Hurwitz)) at heq
          rw [← mul_assoc] at heq
          exact Quotient.sound ⟨u, hu, hurwitz_cancel_nat hp.pos heq⟩
        · intro c hc
          obtain ⟨⟨α, hα⟩, rfl⟩ := Quotient.exists_rep c
          simp only [Sdiv, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          obtain ⟨γ, hγ⟩ := hc
          dsimp only at hγ
          have hγ_norm : hnorm γ = p ^ k := by
            have := congrArg hnorm hγ
            rw [hα, hnorm_mul, hnorm_natCast] at this
            have : hnorm γ * p ^ 2 = p ^ k * p ^ 2 := by rw [← this]; ring
            exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) this
          refine ⟨Quotient.mk (leftAssocSetoid _) ⟨γ, hγ_norm⟩, Finset.mem_univ _, ?_⟩
          refine Quotient.sound ⟨1, hnorm_one, ?_⟩
          change γ * (p : Hurwitz) = 1 * α
          rw [one_mul, hγ]
      -- For each `[π] ∈ NormClass p`, let `F π` be the set of `[β] ∈ NormClass (p ^ (k + 1))`
      -- such that `hconj π` does NOT right-divide `β`.
      let repP : NormClass p → {π : Hurwitz // hnorm π = p} := fun c =>
        ⟨(Quotient.out c).1, (Quotient.out c).2⟩
      have hrepP : ∀ c : NormClass p, Quotient.mk (leftAssocSetoid p) (repP c) = c := fun c =>
        Quotient.out_eq c
      let isDivConj (cp : NormClass p) : NormClass (p ^ (k + 1)) → Prop :=
        Quotient.lift (fun β => ∃ γ : Hurwitz, β.1 = γ * hconj (repP cp).1) (by
          rintro ⟨β₁, _⟩ ⟨β₂, _⟩ ⟨u, hu, rfl⟩
          simp only [eq_iff_iff]
          constructor
          · rintro ⟨γ, hγ⟩
            refine ⟨hconj u * γ, ?_⟩
            rw [mul_assoc, ← hγ, ← mul_assoc, hconj_mul, hu, Nat.cast_one, one_mul]
          · rintro ⟨γ, rfl⟩
            exact ⟨u * γ, (mul_assoc u γ _).symm⟩)
      have hcard_not_divConj : ∀ cp : NormClass p,
          (Finset.univ.filter (fun c : NormClass (p ^ (k + 1)) => ¬ isDivConj cp c)).card =
            numClasses (p ^ (k + 1)) - numClasses (p ^ k) := by
        intro cp
        have htotal := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (NormClass (p ^ (k + 1))))) (p := isDivConj cp)
        have hdivC : (Finset.univ.filter (fun c : NormClass (p ^ (k + 1)) => isDivConj cp c)).card =
            numClasses (p ^ k) := by
          rw [numClasses, ← Finset.card_univ]
          symm
          let mulC : NormClass (p ^ k) → NormClass (p ^ (k + 1)) :=
            Quotient.lift (fun γ => Quotient.mk (leftAssocSetoid _)
              ⟨γ.1 * hconj (repP cp).1, by rw [hnorm_mul, γ.2, hnorm_conj, (repP cp).2]; ring⟩) (by
              rintro ⟨γ₁, _⟩ ⟨γ₂, _⟩ ⟨u, hu, rfl⟩
              exact Quotient.sound ⟨u, hu, mul_assoc u γ₂ _⟩)
          have hπc_ne : hconj (repP cp).1 ≠ 0 := by
            intro h0
            have := congrArg hnorm h0
            rw [hnorm_conj, (repP cp).2, hnorm_zero] at this
            exact hp.ne_zero this
          refine Finset.card_bij (fun c _ => mulC c) ?_ ?_ ?_
          · intro c _
            obtain ⟨⟨γ, hγ⟩, rfl⟩ := Quotient.exists_rep c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mulC, Quotient.lift_mk]
            exact ⟨γ, rfl⟩
          · intro c₁ _ c₂ _ h
            obtain ⟨⟨γ₁, _⟩, rfl⟩ := Quotient.exists_rep c₁
            obtain ⟨⟨γ₂, _⟩, rfl⟩ := Quotient.exists_rep c₂
            obtain ⟨u, hu, heq⟩ := Quotient.exact h
            change γ₁ * hconj (repP cp).1 = u * (γ₂ * hconj (repP cp).1) at heq
            rw [← mul_assoc] at heq
            exact Quotient.sound ⟨u, hu, hcancel_right hπc_ne heq⟩
          · intro c hc
            obtain ⟨⟨β, hβ⟩, rfl⟩ := Quotient.exists_rep c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            obtain ⟨γ, hγ⟩ := hc
            dsimp only at hγ
            have hγ_norm : hnorm γ = p ^ k := by
              have := congrArg hnorm hγ
              rw [hβ, hnorm_mul, hnorm_conj, (repP cp).2] at this
              have : hnorm γ * p = p ^ k * p := by rw [← this]; ring
              exact Nat.eq_of_mul_eq_mul_right hp.pos this
            refine ⟨Quotient.mk (leftAssocSetoid _) ⟨γ, hγ_norm⟩, Finset.mem_univ _, ?_⟩
            refine Quotient.sound ⟨1, hnorm_one, ?_⟩
            change γ * hconj (repP cp).1 = 1 * β
            rw [one_mul, hγ]
        rw [Finset.card_univ] at htotal
        change (Finset.univ.filter (fun c => isDivConj cp c)).card +
            (Finset.univ.filter (fun c => ¬ isDivConj cp c)).card = numClasses (p ^ (k + 1)) at htotal
        omega
      -- Bijection between `Σ cp : NormClass p, {cβ // ¬ isDivConj cp cβ}` and `Sndiv`
      let pairs : Finset (NormClass p × NormClass (p ^ (k + 1))) :=
        Finset.univ.filter (fun x => ¬ isDivConj x.1 x.2)
      have hcard_pairs : pairs.card = numClasses p * (numClasses (p ^ (k + 1)) - numClasses (p ^ k)) := by
        have h1 : pairs = Finset.univ.biUnion fun cp : NormClass p =>
            (Finset.univ.filter fun cβ => ¬ isDivConj cp cβ).image (fun cβ => (cp, cβ)) := by
          ext ⟨cp, cβ⟩
          simp [pairs]
        rw [h1, Finset.card_biUnion]
        · calc
            ∑ cp : NormClass p, ((Finset.univ.filter fun cβ => ¬ isDivConj cp cβ).image (fun cβ => (cp, cβ))).card
              = ∑ cp : NormClass p, (Finset.univ.filter fun cβ => ¬ isDivConj cp cβ).card := by
                  refine Finset.sum_congr rfl fun cp _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
            _ = ∑ _cp : NormClass p, (numClasses (p ^ (k + 1)) - numClasses (p ^ k)) :=
                  Finset.sum_congr rfl fun cp _ => hcard_not_divConj cp
            _ = numClasses p * (numClasses (p ^ (k + 1)) - numClasses (p ^ k)) := by
                  simp [numClasses]
        · intro cp₁ _ cp₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          rw [Finset.mem_image] at hx₁ hx₂
          obtain ⟨_, _, rfl⟩ := hx₁
          obtain ⟨_, _, h⟩ := hx₂
          exact hne (Prod.mk.inj h).1.symm
      -- Show `pairs.card = Sndiv.card`
      have hcard_ndiv : Sndiv.card = pairs.card := by
        symm
        let prodMap : NormClass p × NormClass (p ^ (k + 1)) → NormClass (p ^ (k + 2)) :=
          fun ⟨cp, cβ⟩ => Quotient.liftOn cβ (fun β => Quotient.mk (leftAssocSetoid _)
            ⟨β.1 * (repP cp).1, by rw [hnorm_mul, β.2, (repP cp).2]; ring⟩) (by
            rintro ⟨β₁, _⟩ ⟨β₂, _⟩ ⟨u, hu, rfl⟩
            exact Quotient.sound ⟨u, hu, mul_assoc u β₂ _⟩)
        refine Finset.card_bij (fun x _ => prodMap x) ?_ ?_ ?_
        · rintro ⟨cp, cβ⟩ hx
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨⟨β, hβ⟩, rfl⟩ := Quotient.exists_rep cβ
          simp only [Sndiv, Finset.mem_filter, Finset.mem_univ, true_and, prodMap, Quotient.liftOn_mk]
          intro hdiv
          apply hx
          obtain ⟨γ, hγ⟩ := hdiv
          dsimp only at hγ
          refine ⟨γ, ?_⟩
          have hπ_ne : (repP cp).1 ≠ 0 := by
            intro h0; have := congrArg hnorm h0; rw [(repP cp).2, hnorm_zero] at this; exact hp.ne_zero this
          have h1 : β * (repP cp).1 = (γ * hconj (repP cp).1) * (repP cp).1 := by
            rw [mul_assoc, hconj_mul, (repP cp).2, ← hγ]
          exact hcancel_right hπ_ne h1
        · rintro ⟨cp₁, cβ₁⟩ hx₁ ⟨cp₂, cβ₂⟩ hx₂ heq
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          obtain ⟨⟨β₁, hβ₁⟩, rfl⟩ := Quotient.exists_rep cβ₁
          obtain ⟨⟨β₂, hβ₂⟩, rfl⟩ := Quotient.exists_rep cβ₂
          obtain ⟨u, hu, hmul⟩ := Quotient.exact heq
          change β₁ * (repP cp₁).1 = u * (β₂ * (repP cp₂).1) at hmul
          -- Both `repP cp₁` and `repP cp₂` right-divide `β₁ * repP cp₁` and `p`!
          -- Since `p` does not divide `β₁ * repP cp₁`, `rightGcd (β₁ * repP cp₁) p` has norm `p`!
          obtain ⟨g, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨s, t, hst⟩⟩ :=
            exists_right_gcd (β₁ * (repP cp₁).1) (p : Hurwitz)
          have hg_dvd_p2 : hnorm g ∣ p ^ 2 := ⟨hnorm a₂, by rw [← hnorm_natCast p, ha₂, hnorm_mul, mul_comm]⟩
          have hg_ne_p2 : hnorm g ≠ p ^ 2 := by
            intro h2
            have ha₂_one : hnorm a₂ = 1 := by
              have := congrArg hnorm ha₂
              rw [hnorm_natCast, hnorm_mul, h2] at this
              exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by linarith)
            have hg_eq : g = hconj a₂ * (p : Hurwitz) := by
              rw [ha₂, ← mul_assoc, hconj_mul, ha₂_one, Nat.cast_one, one_mul]
            apply hx₁
            have h1 : β₁ * (repP cp₁).1 = (a₁ * hconj a₂) * (p : Hurwitz) := by
              rw [ha₁, hg_eq, mul_assoc]
            refine ⟨a₁ * hconj a₂, ?_⟩
            have hπ_ne : (repP cp₁).1 ≠ 0 := by
              intro h0; have := congrArg hnorm h0; rw [(repP cp₁).2, hnorm_zero] at this; exact hp.ne_zero this
            have h2' : β₁ * (repP cp₁).1 = (a₁ * hconj a₂ * hconj (repP cp₁).1) * (repP cp₁).1 := by
              rw [mul_assoc, hconj_mul, (repP cp₁).2, ← h1]
            exact hcancel_right hπ_ne h2'
          have h1g : ∃ w, g = w * (repP cp₁).1 := by
            refine ⟨s * β₁ + t * hconj (repP cp₁).1, ?_⟩
            rw [hst, show (p : Hurwitz) = hconj (repP cp₁).1 * (repP cp₁).1 by rw [hconj_mul, (repP cp₁).2]]
            noncomm_ring
          have h2g : ∃ w, g = w * (repP cp₂).1 := by
            refine ⟨s * (u * β₂) + t * hconj (repP cp₂).1, ?_⟩
            rw [hst, hmul, ← mul_assoc,
              show (p : Hurwitz) = hconj (repP cp₂).1 * (repP cp₂).1 by rw [hconj_mul, (repP cp₂).2]]
            noncomm_ring
          obtain ⟨w₁, hw₁⟩ := h1g
          obtain ⟨w₂, hw₂⟩ := h2g
          have hg_norm : hnorm g = p := by
            have hp_dvd : p ∣ hnorm g := ⟨hnorm w₁, by rw [hw₁, hnorm_mul, (repP cp₁).2, mul_comm]⟩
            obtain ⟨c, hc⟩ := hp_dvd
            rw [hc] at hg_dvd_p2 hg_ne_p2
            have hc_dvd : c ∣ p := by rw [sq] at hg_dvd_p2; exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hg_dvd_p2
            rcases hp.eq_one_or_self_of_dvd c hc_dvd with rfl | rfl
            · rw [mul_one] at hc; exact hc
            · exfalso; exact hg_ne_p2 (by ring)
          have hw₁_one : hnorm w₁ = 1 := by
            have := congrArg hnorm hw₁
            rw [hg_norm, hnorm_mul, (repP cp₁).2] at this
            exact Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
          have hw₂_one : hnorm w₂ = 1 := by
            have := congrArg hnorm hw₂
            rw [hg_norm, hnorm_mul, (repP cp₂).2] at this
            exact Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
          have hcp_eq : cp₁ = cp₂ := by
            rw [← hrepP cp₁, ← hrepP cp₂]
            exact Quotient.sound (leftAssoc_equiv.trans (leftAssoc_equiv.symm ⟨w₁, hw₁_one, hw₁⟩)
              ⟨w₂, hw₂_one, hw₂⟩)
          subst hcp_eq
          have hπ_ne : (repP cp₁).1 ≠ 0 := by
            intro h0; have := congrArg hnorm h0; rw [(repP cp₁).2, hnorm_zero] at this; exact hp.ne_zero this
          rw [← mul_assoc] at hmul
          exact Prod.ext rfl (Quotient.sound ⟨u, hu, hcancel_right hπ_ne hmul⟩)
        · intro c hc
          obtain ⟨⟨α, hα⟩, rfl⟩ := Quotient.exists_rep c
          simp only [Sndiv, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          obtain ⟨π, ⟨β, hβ⟩, ⟨δ, hδ⟩, ⟨s, t, hst⟩⟩ := exists_right_gcd α (p : Hurwitz)
          have hπ_dvd_p2 : hnorm π ∣ p ^ 2 := ⟨hnorm δ, by rw [← hnorm_natCast p, hδ, hnorm_mul, mul_comm]⟩
          have hπ_ne_p2 : hnorm π ≠ p ^ 2 := by
            intro h2
            have hδ_one : hnorm δ = 1 := by
              have := congrArg hnorm hδ
              rw [hnorm_natCast, hnorm_mul, h2] at this
              exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by linarith)
            have hπ_eq : π = hconj δ * (p : Hurwitz) := by
              rw [hδ, ← mul_assoc, hconj_mul, hδ_one, Nat.cast_one, one_mul]
            exact hc ⟨β * hconj δ, by
              change α = β * hconj δ * (p : Hurwitz)
              rw [hβ, hπ_eq, mul_assoc]⟩
          have hp_dvd_π : p ∣ hnorm π := by
            have hprod : π * hconj π = (hnorm π : Hurwitz) := mul_hconj π
            have hαc : α * hconj α = (p : Hurwitz) * ((p ^ (k + 1) : ℕ) : Hurwitz) := by
              rw [mul_hconj, hα, ← Nat.cast_mul]; congr 1; ring
            have hfactor_p : ∃ w : Hurwitz, (hnorm π : Hurwitz) = (p : Hurwitz) * w := by
              refine ⟨s * ((p ^ (k + 1) : ℕ) : Hurwitz) * hconj s + t * hconj α * hconj s +
                s * α * hconj t + (p : Hurwitz) * (t * hconj t), ?_⟩
              rw [← hprod, hst, show hconj (s * α + t * (p : Hurwitz)) = hconj α * hconj s + (p : Hurwitz) * hconj t by
                apply Subtype.ext
                change star (s.1 * α.1 + t.1 * (p : Quaternion ℚ)) = star α.1 * star s.1 + (p : Quaternion ℚ) * star t.1
                rw [star_add, star_mul, star_mul, star_natCast]]
              have h1 : s * ((p : Hurwitz) * ((p ^ (k + 1) : ℕ) : Hurwitz)) * hconj s =
                  (p : Hurwitz) * (s * ((p ^ (k + 1) : ℕ) : Hurwitz) * hconj s) := by
                rw [← mul_assoc s, hcomm s]; noncomm_ring
              have h2 : s * α * ((p : Hurwitz) * hconj t) = (p : Hurwitz) * (s * α * hconj t) := by
                rw [← mul_assoc, hcomm (s * α), mul_assoc]
              have h3 : t * (p : Hurwitz) * (hconj α * hconj s) = (p : Hurwitz) * (t * hconj α * hconj s) := by
                rw [hcomm t, mul_assoc, mul_assoc]
              have h4 : t * (p : Hurwitz) * ((p : Hurwitz) * hconj t) =
                  (p : Hurwitz) * ((p : Hurwitz) * (t * hconj t)) := by
                rw [hcomm t, mul_assoc, ← mul_assoc t, hcomm t, mul_assoc]
              calc
                (s * α + t * (p : Hurwitz)) * (hconj α * hconj s + (p : Hurwitz) * hconj t)
                  = s * (α * hconj α) * hconj s + s * α * ((p : Hurwitz) * hconj t) +
                    t * (p : Hurwitz) * (hconj α * hconj s) +
                    t * (p : Hurwitz) * ((p : Hurwitz) * hconj t) := by noncomm_ring
                _ = (p : Hurwitz) * (s * ((p ^ (k + 1) : ℕ) : Hurwitz) * hconj s +
                    t * hconj α * hconj s + s * α * hconj t + (p : Hurwitz) * (t * hconj t)) := by
                      rw [hαc, h1, h2, h3, h4]; noncomm_ring
            obtain ⟨w, hw⟩ := hfactor_p
            have hw_norm := congrArg hnorm hw
            rw [hnorm_natCast, hnorm_mul, hnorm_natCast] at hw_norm
            exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨hnorm w, hw_norm⟩
          have hπ_norm : hnorm π = p := by
            obtain ⟨c', hc'⟩ := hp_dvd_π
            rw [hc'] at hπ_dvd_p2 hπ_ne_p2
            have hc_dvd : c' ∣ p := by rw [sq] at hπ_dvd_p2; exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hπ_dvd_p2
            rcases hp.eq_one_or_self_of_dvd c' hc_dvd with rfl | rfl
            · rw [mul_one] at hc'; exact hc'
            · exfalso; exact hπ_ne_p2 (by ring)
          have hβ_norm : hnorm β = p ^ (k + 1) := by
            have := congrArg hnorm hβ
            rw [hα, hnorm_mul, hπ_norm] at this
            have : hnorm β * p = p ^ (k + 1) * p := by rw [← this]; ring
            exact Nat.eq_of_mul_eq_mul_right hp.pos this
          let cp : NormClass p := Quotient.mk (leftAssocSetoid p) ⟨π, hπ_norm⟩
          obtain ⟨u, hu, hπ_rep⟩ := Quotient.exact (hrepP cp).symm
          dsimp only at hπ_rep
          let β' : Hurwitz := β * u
          have hβ'_norm : hnorm β' = p ^ (k + 1) := by rw [hnorm_mul, hβ_norm, hu, mul_one]
          refine ⟨(cp, Quotient.mk (leftAssocSetoid _) ⟨β', hβ'_norm⟩), ?_, ?_⟩
          · simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
            rintro ⟨γ, hγ⟩
            dsimp only at hγ
            apply hc
            refine ⟨γ, ?_⟩
            calc
              α = β * π := hβ
              _ = β * (u * (repP cp).1) := by rw [hπ_rep]
              _ = β' * (repP cp).1 := by rw [mul_assoc]
              _ = (γ * hconj (repP cp).1) * (repP cp).1 := by rw [hγ]
              _ = γ * (p : Hurwitz) := by rw [mul_assoc, hconj_mul, (repP cp).2]
          · refine Quotient.sound ⟨1, hnorm_one, ?_⟩
            change β' * (repP cp).1 = 1 * α
            rw [one_mul, hβ, hπ_rep, mul_assoc]
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [hcard_split, hcard_div, hcard_ndiv, hcard_pairs, numClasses_prime hp hp_odd, ih1, ih0]
      have hdiff : ∑ i ∈ Finset.range (k + 2), p ^ i - ∑ i ∈ Finset.range (k + 1), p ^ i = p ^ (k + 1) := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
      rw [hdiff]
      have hrhs : ∑ i ∈ Finset.range (k + 2 + 1), p ^ i =
          (∑ i ∈ Finset.range (k + 1), p ^ i) + p ^ (k + 1) + p ^ (k + 2) := by
        rw [show k + 2 + 1 = (k + 2) + 1 by rfl, Finset.sum_range_succ,
          show k + 2 = (k + 1) + 1 by rfl, Finset.sum_range_succ]
      rw [hrhs]
      ring

private lemma numClasses_eq_sum_divisors_of_odd {n : ℕ} (hn : Odd n) :
    numClasses n = ∑ d ∈ n.divisors, d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [numClasses_one]
    have hn_pos : 0 < n := by obtain ⟨k, rfl⟩ := hn; omega
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hp_odd : p ≠ 2 := by
      intro h2
      have : 2 ∣ n := h2 ▸ Nat.minFac_dvd n
      obtain ⟨k, rfl⟩ := hn; omega
    set k := n.factorization p
    set m := n / p ^ k
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    have hm_mul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
    have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn_pos.ne' (Nat.minFac_dvd n)
    have hcop : Nat.Coprime (p ^ k) m := by
      refine Nat.Coprime.pow_left k ?_
      rw [hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_ordCompl hp hn_pos.ne'
    have hm_odd : Odd m := by
      obtain ⟨t, ht⟩ := hn
      rw [Nat.odd_iff]
      by_contra h
      have h2m : 2 ∣ m := by omega
      have h2n : 2 ∣ n := dvd_trans h2m ⟨p ^ k, by rw [mul_comm, hm_mul]⟩
      omega
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_mul; omega
    have hm_lt : m < n := by
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
      calc
        m = 1 * m := (one_mul m).symm
        _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
        _ = n := hm_mul
    rw [← hm_mul, numClasses_mul_of_coprime hcop hm_pos,
      numClasses_prime_pow hp hp_odd k, ih m hm_lt hm_odd]
    have hdiv_pk : ∑ d ∈ (p ^ k).divisors, d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      rfl
    have hdiv_mul : (∑ d ∈ (p ^ k).divisors, d) * (∑ d ∈ m.divisors, d) =
        ∑ d ∈ (p ^ k * m).divisors, d := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun d _ => (Nat.gcd d (p ^ k), Nat.gcd d m)) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Nat.mem_divisors] at hd
        simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right _ _, (pow_pos hp.pos k).ne'⟩,
          ⟨Nat.gcd_dvd_right _ _, hm_pos.ne'⟩⟩
      · intro d₁ hd₁ d₂ hd₂ h
        rw [Nat.mem_divisors] at hd₁ hd₂
        have h1 : d₁ = Nat.gcd d₁ (p ^ k) * Nat.gcd d₁ m := by
          rw [← Nat.Coprime.gcd_mul _ hcop, Nat.gcd_eq_left hd₁.1]
        have h2 : d₂ = Nat.gcd d₂ (p ^ k) * Nat.gcd d₂ m := by
          rw [← Nat.Coprime.gcd_mul _ hcop, Nat.gcd_eq_left hd₂.1]
        have heq := Prod.mk.inj h
        rw [h1, h2, heq.1, heq.2]
      · rintro ⟨a, b⟩ hab
        simp only [Finset.mem_product, Nat.mem_divisors] at hab
        have hab_cop : Nat.Coprime a b := hcop.coprime_dvd_left hab.1.1 |>.coprime_dvd_right hab.2.1
        refine ⟨a * b, Nat.mem_divisors.mpr ⟨mul_dvd_mul hab.1.1 hab.2.1, mul_ne_zero (pow_pos hp.pos k).ne' hm_pos.ne'⟩, ?_⟩
        ext
        · have hb_cop : Nat.Coprime b (p ^ k) := (hcop.coprime_dvd_right hab.2.1).symm
          rw [hb_cop.gcd_mul_right_cancel, Nat.gcd_eq_left hab.1.1]
        · have ha_cop : Nat.Coprime a m := hcop.coprime_dvd_left hab.1.1
          rw [ha_cop.gcd_mul_left_cancel, Nat.gcd_eq_left hab.2.1]
      · intro d hd
        rw [Nat.mem_divisors] at hd
        rw [← Nat.Coprime.gcd_mul _ hcop, Nat.gcd_eq_left hd.1]
    rw [← hdiv_pk, hdiv_mul]

private lemma card_S4_eq_eight_mul_sum_divisors {n : ℕ} (hn : 0 < n) :
    (S4 n).card = 8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd n with hev | hodd
    · obtain ⟨m, hm⟩ := hev
      have hm_eq : n = 2 * m := by omega
      have hm_pos : 0 < m := by omega
      have hm_lt : m < n := by omega
      subst hm_eq
      rcases Nat.even_or_odd m with hm_ev | hm_odd
      · rw [card_S4_two_mul_of_even hm_ev, sum_divisors_not_dvd_four_two_mul_of_even hm_ev hm_pos]
        exact ih m hm_lt hm_pos
      · rw [card_S4_two_mul_of_odd hm_odd, sum_divisors_not_dvd_four_two_mul_of_odd hm_odd,
          card_S4_eq_eight_mul_numClasses_of_odd hm_odd, numClasses_eq_sum_divisors_of_odd hm_odd]
        ring
    · rw [card_S4_eq_eight_mul_numClasses_of_odd hodd, numClasses_eq_sum_divisors_of_odd hodd]
      congr 1
      refine (Finset.sum_congr ?_ fun _ _ => rfl).symm
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, and_iff_left_iff_imp]
      intro hd h4
      have h2n : 2 ∣ n := dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hd.1
      obtain ⟨k, rfl⟩ := hodd; omega

end JacobiFourSquares

public section

namespace JacobiFourSquares

/-- The number of representations of `n : ℕ` as a sum of four integer squares
`a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n`. -/
def r4 (n : ℕ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ
    Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
      fun x => x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = (n : ℤ)).card

/-- **Jacobi's four-square theorem**: for every positive integer `n`, the number of ordered
4-tuples `(a, b, c, d) ∈ ℤ⁴` with `a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n` equals `8` times the
sum of the divisors of `n` that are not divisible by `4`. -/
theorem jacobi_four_squares {n : ℕ} (hn : 0 < n) :
    r4 n = 8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d :=
  card_S4_eq_eight_mul_sum_divisors hn

/-- **Jacobi's four-square theorem** (`Nat.card` form): for every positive integer `n`, the
cardinality of `{x : Fin 4 → ℤ // ∑ i, x i ^ 2 = (n : ℤ)}` equals `8` times the sum of the
divisors of `n` that are not divisible by `4`. -/
theorem natCard_sum_four_squares {n : ℕ} (hn : 0 < n) :
    Nat.card {x : Fin 4 → ℤ // ∑ i, x i ^ 2 = (n : ℤ)} =
      8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d := by
  let e : {x : Fin 4 → ℤ // ∑ i, x i ^ 2 = (n : ℤ)} ≃ {x // x ∈ S4 n} :=
    { toFun := fun ⟨f, hf⟩ => ⟨(f 0, f 1, f 2, f 3), by
        rw [mem_S4_iff]
        simpa [Fin.sum_univ_four] using hf⟩
      invFun := fun ⟨x, hx⟩ => ⟨![x.1, x.2.1, x.2.2.1, x.2.2.2], by
        rw [mem_S4_iff] at hx
        simpa [Fin.sum_univ_four] using hx⟩
      left_inv := by
        rintro ⟨f, _⟩
        apply Subtype.ext
        ext i; fin_cases i <;> rfl
      right_inv := by
        rintro ⟨⟨a, b, c, d⟩, _⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_S4_eq_eight_mul_sum_divisors hn

end JacobiFourSquares

end
