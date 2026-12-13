module

public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Ordinal.Exponential

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Goodstein's Theorem

This file formalizes **Goodstein's theorem** (`Q1149185`) via transfinite induction on
`Ordinal` below `ε₀`.

For any base `b ≥ 2` and natural number `n`, we define:
* `Goodstein.heredBump b n`: the hereditary base-`b` representation of `n` with every
  occurrence of `b` (including inside exponents) replaced by `b + 1`.
* `Goodstein.toOrdinal b n`: the ordinal `< ε₀` obtained by replacing `b` with `ω = Ordinal.omega0`.
* `Goodstein.goodstein m k`: the `k`-th term of the Goodstein sequence starting at `m`
  (`goodstein m (k + 1) = heredBump (k + 2) (goodstein m k) - 1` while nonzero).

## Main Results

* `Goodstein.heredBump_strictMono`: `m < n → heredBump b m < heredBump b n`.
* `Goodstein.toOrdinal_strictMono`: `m < n → toOrdinal b m < toOrdinal b n`.
* `Goodstein.toOrdinal_heredBump`: `toOrdinal (b + 1) (heredBump b n) = toOrdinal b n`.
* `Goodstein.goodstein_ordinal_descent`: while `goodstein m k ≠ 0`,
  `toOrdinal (k + 3) (goodstein m (k + 1)) < toOrdinal (k + 2) (goodstein m k)`.
* `Goodstein.goodstein_theorem`: `∀ m : ℕ, ∃ k : ℕ, goodstein m k = 0`.
-/

public section

namespace Goodstein

open Ordinal

private lemma log_lt_self {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) : Nat.log b n < n := by
  have hpow : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b hn.ne'
  have h2 : Nat.log b n < 2 ^ Nat.log b n := Nat.lt_two_pow_self
  have hmono : 2 ^ Nat.log b n ≤ b ^ Nat.log b n := Nat.pow_le_pow_left hb _
  omega

private lemma mod_pow_log_lt {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) : n % b ^ Nat.log b n < n := by
  have h1 : n % b ^ Nat.log b n < b ^ Nat.log b n :=
    Nat.mod_lt _ (pow_pos (by omega) _)
  have h2 : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b hn.ne'
  omega

/-- Hereditary base-`b` bump: replaces every occurrence of base `b` (including in exponents)
with `b + 1`. Defined by strong recursion on `n` for `b ≥ 2`. -/
def heredBump (b n : ℕ) : ℕ :=
  if hb : 2 ≤ b then
    if hn : n = 0 then 0
    else
      let k := Nat.log b n
      let c := n / b ^ k
      let r := n % b ^ k
      have _hk : k < n := log_lt_self hb (Nat.pos_of_ne_zero hn)
      have _hr : r < n := mod_pow_log_lt hb (Nat.pos_of_ne_zero hn)
      c * (b + 1) ^ heredBump b k + heredBump b r
  else n
termination_by n

/-- Ordinal interpretation of `n` in hereditary base `b` (replacing `b` with `ω`). -/
noncomputable def toOrdinal (b n : ℕ) : Ordinal.{0} :=
  if hb : 2 ≤ b then
    if hn : n = 0 then 0
    else
      let k := Nat.log b n
      let c := n / b ^ k
      let r := n % b ^ k
      have _hk : k < n := log_lt_self hb (Nat.pos_of_ne_zero hn)
      have _hr : r < n := mod_pow_log_lt hb (Nat.pos_of_ne_zero hn)
      ω ^ toOrdinal b k * (c : Ordinal) + toOrdinal b r
  else 0
termination_by n

lemma heredBump_zero (b : ℕ) : heredBump b 0 = 0 := by
  conv_lhs => unfold heredBump
  split_ifs with hb hn
  · rfl
  · exact absurd rfl hn
  · rfl

lemma toOrdinal_zero (b : ℕ) : toOrdinal b 0 = 0 := by
  conv_lhs => unfold toOrdinal
  split_ifs with hb hn
  · rfl
  · exact absurd rfl hn
  · rfl

private lemma base_decomp_props {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    let k := Nat.log b n
    let c := n / b ^ k
    let r := n % b ^ k
    1 ≤ c ∧ c < b ∧ r < b ^ k ∧ n = c * b ^ k + r := by
  intro k c r
  have hpow_pos : 0 < b ^ k := pow_pos (by omega) _
  have hpow_le : b ^ k ≤ n := Nat.pow_log_le_self b hn.ne'
  have hc1 : 1 ≤ c := Nat.div_pos hpow_le hpow_pos
  have hlt : n < b ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hc_lt : c < b := by
    rw [Nat.div_lt_iff_lt_mul hpow_pos]
    simpa [pow_succ'] using hlt
  have hr_lt : r < b ^ k := Nat.mod_lt n hpow_pos
  have heq : n = c * b ^ k + r := by
    rw [mul_comm c (b ^ k)]
    exact (Nat.div_add_mod n (b ^ k)).symm
  exact ⟨hc1, hc_lt, hr_lt, heq⟩

private lemma heredBump_unfold {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    heredBump b n =
      (n / b ^ Nat.log b n) * (b + 1) ^ heredBump b (Nat.log b n) +
        heredBump b (n % b ^ Nat.log b n) := by
  conv_lhs => unfold heredBump
  simp only [hb, hn.ne', ↓reduceDIte]

private lemma toOrdinal_unfold {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    toOrdinal b n =
      ω ^ toOrdinal b (Nat.log b n) * ((n / b ^ Nat.log b n : ℕ) : Ordinal) +
        toOrdinal b (n % b ^ Nat.log b n) := by
  conv_lhs => unfold toOrdinal
  simp only [hb, hn.ne', ↓reduceDIte]

private lemma heredBump_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) : 0 < heredBump b n := by
  rw [heredBump_unfold hb hn]
  have ⟨hc1, _, _, _⟩ := base_decomp_props hb hn
  have hpow : 0 < (b + 1) ^ heredBump b (Nat.log b n) := pow_pos (by omega) _
  nlinarith

private lemma nat_log_pow_mul_add {B k c r : ℕ} (hB : 2 ≤ B) (hc1 : 1 ≤ c) (hcB : c < B)
    (hr : r < B ^ k) :
    Nat.log B (c * B ^ k + r) = k ∧
    (c * B ^ k + r) / B ^ k = c ∧
    (c * B ^ k + r) % B ^ k = r := by
  have hpow_pos : 0 < B ^ k := pow_pos (by omega) _
  have hlo : B ^ k ≤ c * B ^ k + r := by nlinarith
  have hhi : c * B ^ k + r < B ^ (k + 1) := by
    have h1 : c * B ^ k + r < (c + 1) * B ^ k := by linarith
    have h2 : (c + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ hcB
    rw [pow_succ']
    omega
  have hlog : Nat.log B (c * B ^ k + r) = k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hhi)
    · exact Nat.le_log_of_pow_le (by omega) hlo
  have hdiv : (c * B ^ k + r) / B ^ k = c := by
    rw [mul_comm c (B ^ k), Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hr, add_zero]
  have hmod : (c * B ^ k + r) % B ^ k = r := by
    rw [mul_comm c (B ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨hlog, hdiv, hmod⟩

private lemma heredBump_pow {b k : ℕ} (hb : 2 ≤ b) :
    heredBump b (b ^ k) = (b + 1) ^ heredBump b k := by
  have hpow_pos : 0 < b ^ k := pow_pos (by omega) _
  rw [heredBump_unfold hb hpow_pos]
  have hdec := nat_log_pow_mul_add hb (c := 1) (r := 0) (by omega) (by omega) hpow_pos
  simp only [one_mul, add_zero] at hdec
  rw [hdec.1, hdec.2.1, hdec.2.2, heredBump_zero, one_mul, add_zero]

private lemma toOrdinal_pow {b k : ℕ} (hb : 2 ≤ b) :
    toOrdinal b (b ^ k) = ω ^ toOrdinal b k := by
  have hpow_pos : 0 < b ^ k := pow_pos (by omega) _
  rw [toOrdinal_unfold hb hpow_pos]
  have hdec := nat_log_pow_mul_add hb (c := 1) (r := 0) (by omega) (by omega) hpow_pos
  simp only [one_mul, add_zero] at hdec
  rw [hdec.1, hdec.2.1, hdec.2.2, toOrdinal_zero, Nat.cast_one, mul_one, add_zero]

/-- Strict monotonicity of `heredBump b` and `toOrdinal b` proved jointly by strong
induction on `n`. -/
private lemma strictMono_aux (b : ℕ) (hb : 2 ≤ b) :
    ∀ n : ℕ, ∀ m < n, heredBump b m < heredBump b n ∧ toOrdinal b m < toOrdinal b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm_lt
    by_cases hm0 : m = 0
    · subst hm0
      have hn_pos : 0 < n := hm_lt
      refine ⟨?_, ?_⟩
      · rw [heredBump_zero]; exact heredBump_pos hb hn_pos
      · rw [toOrdinal_zero, toOrdinal_unfold hb hn_pos]
        have ⟨hc1, _, _, _⟩ := base_decomp_props hb hn_pos
        have h1 : 0 < ω ^ toOrdinal b (Nat.log b n) := opow_pos _ omega0_pos
        have h2 : (0 : Ordinal) < ((n / b ^ Nat.log b n : ℕ) : Ordinal) := by
          positivity
        have h3 : 0 < ω ^ toOrdinal b (Nat.log b n) * ((n / b ^ Nat.log b n : ℕ) : Ordinal) :=
          mul_pos h1 h2
        exact lt_of_lt_of_le h3 le_self_add
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hn_pos : 0 < n := lt_trans hm_pos hm_lt
      let k₁ := Nat.log b m
      let c₁ := m / b ^ k₁
      let r₁ := m % b ^ k₁
      let k₂ := Nat.log b n
      let c₂ := n / b ^ k₂
      let r₂ := n % b ^ k₂
      obtain ⟨hc1_lo, hc1_hi, hr1_lt, hm_eq⟩ := base_decomp_props hb hm_pos
      obtain ⟨hc2_lo, hc2_hi, hr2_lt, hn_eq⟩ := base_decomp_props hb hn_pos
      have hk1_le_k2 : k₁ ≤ k₂ := Nat.log_mono_right hm_lt.le
      have hr1_ih : heredBump b r₁ < (b + 1) ^ heredBump b k₁ ∧
          toOrdinal b r₁ < ω ^ toOrdinal b k₁ := by
        have hpow_le : b ^ k₁ ≤ m := Nat.pow_log_le_self b hm_pos.ne'
        have := ih (b ^ k₁) (lt_of_le_of_lt hpow_le hm_lt) r₁ hr1_lt
        rw [heredBump_pow hb, toOrdinal_pow hb] at this
        exact this
      rw [heredBump_unfold hb hm_pos, heredBump_unfold hb hn_pos,
        toOrdinal_unfold hb hm_pos, toOrdinal_unfold hb hn_pos]
      dsimp only [k₁, c₁, r₁, k₂, c₂, r₂] at *
      rcases lt_or_eq_of_le hk1_le_k2 with hk_lt | hk_eq
      · have hk2_lt_n : k₂ < n := log_lt_self hb hn_pos
        have hih_k := ih k₂ hk2_lt_n k₁ hk_lt
        refine ⟨?_, ?_⟩
        · have h1 : c₁ * (b + 1) ^ heredBump b k₁ + heredBump b r₁ <
              (c₁ + 1) * (b + 1) ^ heredBump b k₁ := by linarith [hr1_ih.1]
          have h2 : (c₁ + 1) * (b + 1) ^ heredBump b k₁ ≤
              (b + 1) * (b + 1) ^ heredBump b k₁ :=
            Nat.mul_le_mul_right _ (by dsimp only [c₁, k₁]; omega)
          have h3 : (b + 1) * (b + 1) ^ heredBump b k₁ =
              (b + 1) ^ (heredBump b k₁ + 1) := (pow_succ' _ _).symm
          have h4 : (b + 1) ^ (heredBump b k₁ + 1) ≤ (b + 1) ^ heredBump b k₂ :=
            Nat.pow_le_pow_right (by omega) hih_k.1
          have h5 : (b + 1) ^ heredBump b k₂ ≤ c₂ * (b + 1) ^ heredBump b k₂ + heredBump b r₂ := by
            have hle1 : 1 * (b + 1) ^ heredBump b k₂ ≤ c₂ * (b + 1) ^ heredBump b k₂ :=
              Nat.mul_le_mul_right _ hc2_lo
            omega
          dsimp only [k₁, c₁, r₁, k₂, c₂, r₂] at h1 h2 h3 h4 h5
          omega
        · have h1 : ω ^ toOrdinal b k₁ * (c₁ : Ordinal) + toOrdinal b r₁ <
              ω ^ toOrdinal b k₁ * (c₁ : Ordinal) + ω ^ toOrdinal b k₁ :=
            (add_lt_add_iff_left _).mpr hr1_ih.2
          have h2 : ω ^ toOrdinal b k₁ * (c₁ : Ordinal) + ω ^ toOrdinal b k₁ =
              ω ^ toOrdinal b k₁ * ((c₁ + 1 : ℕ) : Ordinal) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          have h3 : ω ^ toOrdinal b k₁ * ((c₁ + 1 : ℕ) : Ordinal) <
              ω ^ toOrdinal b k₁ * ω :=
            mul_lt_mul_of_pos_left (natCast_lt_omega0 (c₁ + 1)) (opow_pos _ omega0_pos)
          have h4 : ω ^ toOrdinal b k₁ * ω = ω ^ (toOrdinal b k₁ + 1) :=
            (opow_add_one _ _).symm
          have h5 : ω ^ (toOrdinal b k₁ + 1) ≤ ω ^ toOrdinal b k₂ :=
            opow_le_opow_right omega0_pos (Order.succ_le_of_lt hih_k.2)
          have h6 : ω ^ toOrdinal b k₂ ≤
              ω ^ toOrdinal b k₂ * (c₂ : Ordinal) + toOrdinal b r₂ := by
            have hle1 : ω ^ toOrdinal b k₂ ≤ ω ^ toOrdinal b k₂ * (c₂ : Ordinal) := by
              calc ω ^ toOrdinal b k₂ = ω ^ toOrdinal b k₂ * (1 : ℕ) := by simp
                _ ≤ ω ^ toOrdinal b k₂ * (c₂ : Ordinal) :=
                  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc2_lo) (opow_pos _ omega0_pos).le
            exact le_trans hle1 le_self_add
          rw [h2] at h1
          rw [h4] at h3
          exact lt_of_lt_of_le (lt_trans h1 h3) (le_trans h5 h6)
      · -- `k₁ = k₂`
        rw [← hk_eq]
        have hc1_le_c2 : c₁ ≤ c₂ := by
          dsimp only [c₁, c₂, k₁, k₂]
          rw [← hk_eq]
          exact Nat.div_le_div_right hm_lt.le
        rcases lt_or_eq_of_le hc1_le_c2 with hc_lt | hc_eq
        · refine ⟨?_, ?_⟩
          · have h1 : c₁ * (b + 1) ^ heredBump b k₁ + heredBump b r₁ <
                (c₁ + 1) * (b + 1) ^ heredBump b k₁ := by linarith [hr1_ih.1]
            have h2 : (c₁ + 1) * (b + 1) ^ heredBump b k₁ ≤
                c₂ * (b + 1) ^ heredBump b k₁ + heredBump b r₂ := by
              have : (c₁ + 1) * (b + 1) ^ heredBump b k₁ ≤ c₂ * (b + 1) ^ heredBump b k₁ :=
                Nat.mul_le_mul_right _ hc_lt
              omega
            dsimp only [k₁, c₁, r₁, k₂, c₂, r₂] at h1 h2
            rw [← hk_eq] at h2
            exact lt_of_lt_of_le h1 h2
          · have h1 : ω ^ toOrdinal b k₁ * (c₁ : Ordinal) + toOrdinal b r₁ <
                ω ^ toOrdinal b k₁ * (c₁ : Ordinal) + ω ^ toOrdinal b k₁ :=
              (add_lt_add_iff_left _).mpr hr1_ih.2
            have h2 : ω ^ toOrdinal b k₁ * (c₁ : Ordinal) + ω ^ toOrdinal b k₁ =
                ω ^ toOrdinal b k₁ * ((c₁ + 1 : ℕ) : Ordinal) := by
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
            have h3 : ω ^ toOrdinal b k₁ * ((c₁ + 1 : ℕ) : Ordinal) ≤
                ω ^ toOrdinal b k₁ * (c₂ : Ordinal) + toOrdinal b r₂ := by
              have hle : ω ^ toOrdinal b k₁ * ((c₁ + 1 : ℕ) : Ordinal) ≤
                  ω ^ toOrdinal b k₁ * (c₂ : Ordinal) :=
                mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc_lt) (opow_pos _ omega0_pos).le
              exact le_trans hle le_self_add
            rw [h2] at h1
            dsimp only [k₁, c₁, r₁, k₂, c₂, r₂] at h1 h3
            rw [← hk_eq] at h3
            exact lt_of_lt_of_le h1 h3
        · -- `c₁ = c₂`, so `r₁ < r₂`
          have hr_lt : r₁ < r₂ := by
            have heq1 : m = c₁ * b ^ k₁ + r₁ := hm_eq
            have heq2 : n = c₂ * b ^ k₁ + r₂ := by simpa [k₁, k₂, hk_eq] using hn_eq
            rw [hc_eq] at heq1
            omega
          have hr2_lt_n : r₂ < n := mod_pow_log_lt hb hn_pos
          have hr_ih := ih r₂ (by simpa [k₁, k₂, hk_eq] using hr2_lt_n) r₁ hr_lt
          dsimp only [k₁, c₁, r₁, k₂, c₂, r₂] at hc_eq hr_ih
          rw [← hk_eq] at hc_eq hr_ih
          rw [← hc_eq]
          refine ⟨?_, ?_⟩
          · exact Nat.add_lt_add_left hr_ih.1 _
          · exact (add_lt_add_iff_left _).mpr hr_ih.2

/-- Strict monotonicity of `heredBump b`: if `2 ≤ b` and `m < n`, then
`heredBump b m < heredBump b n`. -/
theorem heredBump_strictMono {b m n : ℕ} (hb : 2 ≤ b) (h : m < n) :
    heredBump b m < heredBump b n :=
  (strictMono_aux b hb n m h).1

/-- Strict monotonicity of `toOrdinal b`: if `2 ≤ b` and `m < n`, then
`toOrdinal b m < toOrdinal b n`. -/
theorem toOrdinal_strictMono {b m n : ℕ} (hb : 2 ≤ b) (h : m < n) :
    toOrdinal b m < toOrdinal b n :=
  (strictMono_aux b hb n m h).2

/-- **Base-Bump Ordinal Invariance**:
Replacing base `b` by `b + 1` throughout the hereditary base-`b` representation of `n`
preserves its Cantor-normal-form ordinal `toOrdinal`. -/
theorem toOrdinal_heredBump {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, toOrdinal (b + 1) (heredBump b n) = toOrdinal b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [heredBump_zero, toOrdinal_zero, toOrdinal_zero]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let k := Nat.log b n
      let c := n / b ^ k
      let r := n % b ^ k
      obtain ⟨hc1, hc_lt, hr_lt, _⟩ := base_decomp_props hb hn_pos
      have hr_bump_lt : heredBump b r < (b + 1) ^ heredBump b k := by
        rw [← heredBump_pow hb]
        exact heredBump_strictMono hb hr_lt
      have hc_lt' : c < b + 1 := Nat.lt_succ_of_lt hc_lt
      have hdec := nat_log_pow_mul_add (B := b + 1) (k := heredBump b k) (c := c)
        (r := heredBump b r) (by omega) hc1 hc_lt' hr_bump_lt
      have hbump_pos : 0 < heredBump b n := heredBump_pos hb hn_pos
      rw [heredBump_unfold hb hn_pos] at hbump_pos ⊢
      rw [toOrdinal_unfold (by omega : 2 ≤ b + 1) hbump_pos, hdec.1, hdec.2.1, hdec.2.2]
      rw [toOrdinal_unfold hb hn_pos]
      have hk_lt : k < n := log_lt_self hb hn_pos
      have hr_n_lt : r < n := mod_pow_log_lt hb hn_pos
      rw [ih k hk_lt, ih r hr_n_lt]

/-- The Goodstein sequence starting at `m`: `goodstein m 0 = m`, and
`goodstein m (k + 1) = heredBump (k + 2) (goodstein m k) - 1` while nonzero (and `0` once `0`). -/
def goodstein (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => if goodstein m k = 0 then 0 else heredBump (k + 2) (goodstein m k) - 1

/-- **Strict Ordinal Descent**:
As long as `goodstein m k ≠ 0`, the associated ordinal `toOrdinal (k + 2) (goodstein m k)`
strictly decreases at step `k + 1`. -/
theorem goodstein_ordinal_descent {m k : ℕ} (hk : goodstein m k ≠ 0) :
    toOrdinal (k + 3) (goodstein m (k + 1)) < toOrdinal (k + 2) (goodstein m k) := by
  conv_lhs => unfold goodstein
  simp only [hk, ↓reduceIte]
  have hb : 2 ≤ k + 2 := by omega
  have hpos : 0 < heredBump (k + 2) (goodstein m k) :=
    heredBump_pos hb (Nat.pos_of_ne_zero hk)
  have hlt : heredBump (k + 2) (goodstein m k) - 1 < heredBump (k + 2) (goodstein m k) := by
    omega
  calc toOrdinal (k + 3) (heredBump (k + 2) (goodstein m k) - 1)
      < toOrdinal (k + 3) (heredBump (k + 2) (goodstein m k)) :=
        toOrdinal_strictMono (by omega : 2 ≤ k + 3) hlt
    _ = toOrdinal (k + 2) (goodstein m k) := toOrdinal_heredBump hb (goodstein m k)

/-- **Goodstein's Theorem**:
Every Goodstein sequence `goodstein m` eventually terminates at `0`. -/
theorem goodstein_theorem (m : ℕ) : ∃ k : ℕ, goodstein m k = 0 := by
  by_contra hne
  push Not at hne
  have hdesc : ∀ k : ℕ,
      toOrdinal (k + 3) (goodstein m (k + 1)) < toOrdinal (k + 2) (goodstein m k) :=
    fun k => goodstein_ordinal_descent (hne k)
  let S : Set Ordinal.{0} := Set.range fun k : ℕ => toOrdinal (k + 2) (goodstein m k)
  obtain ⟨_, ⟨k, rfl⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{0})) S ⟨_, 0, rfl⟩
  exact hmin _ ⟨k + 1, rfl⟩ (hdesc k)

end Goodstein
