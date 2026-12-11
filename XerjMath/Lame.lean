module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Lamé's theorem

This file proves Lamé's theorem (`Q230848` in the Xerj Math observatory / Mathlib 1000+ list) on
the worst-case number of remainder steps of the Euclidean algorithm:

* `Nat.euclidSteps`: number of remainder steps of the Euclidean algorithm on `(a, b)`.
* `Nat.fib_le_of_euclidSteps`: for `0 < b < a`, `Nat.fib (euclidSteps a b + 1) ≤ b` and
  `Nat.fib (euclidSteps a b + 2) ≤ a`.
* `Nat.fib_euclidSteps_add_one_le`: for `0 < b ≤ a`, `Nat.fib (euclidSteps a b + 1) ≤ b`.
* `Nat.euclidSteps_fib`: sharpness on consecutive Fibonacci numbers,
  `euclidSteps (Nat.fib (n + 2)) (Nat.fib (n + 1)) = n` for `1 ≤ n`.
* `Nat.lame_pow_ten`: for `0 < b ≤ a` and `b < 10 ^ d` (`1 ≤ d`), `euclidSteps a b ≤ 5 * d`.
* `Nat.lame`: for `0 < b ≤ a`, `euclidSteps a b ≤ 5 * (Nat.digits 10 b).length`.
-/

namespace Lame

/-- For every `k ≥ 2`, `10 * Nat.fib k ≤ Nat.fib (k + 5)`. -/
private lemma ten_mul_fib_le_fib_add_five {k : ℕ} (hk : 2 ≤ k) :
    10 * Nat.fib k ≤ Nat.fib (k + 5) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h5 : Nat.fib (2 + m + 5) = 8 * Nat.fib (2 + m) + 5 * Nat.fib (1 + m) := by
    have h1 : Nat.fib (2 + m + 5) = Nat.fib (2 + m + 3) + Nat.fib (2 + m + 4) :=
      Nat.fib_add_two
    have h2 : Nat.fib (2 + m + 4) = Nat.fib (2 + m + 2) + Nat.fib (2 + m + 3) :=
      Nat.fib_add_two
    have h3 : Nat.fib (2 + m + 3) = Nat.fib (2 + m + 1) + Nat.fib (2 + m + 2) :=
      Nat.fib_add_two
    have h4 : Nat.fib (2 + m + 2) = Nat.fib (2 + m) + Nat.fib (2 + m + 1) :=
      Nat.fib_add_two
    have h0 : Nat.fib (2 + m + 1) = Nat.fib (1 + m) + Nat.fib (2 + m) := by
      have : 2 + m + 1 = (1 + m) + 2 := by omega
      rw [this, Nat.fib_add_two, show 1 + m + 1 = 2 + m by omega]
    omega
  have hle : Nat.fib (2 + m) ≤ 2 * Nat.fib (1 + m) := by
    have h0 : Nat.fib (2 + m) = Nat.fib m + Nat.fib (1 + m) := by
      have : 2 + m = m + 2 := by omega
      rw [this, Nat.fib_add_two, show m + 1 = 1 + m by omega]
    have hmono : Nat.fib m ≤ Nat.fib (1 + m) := Nat.fib_mono (by omega)
    omega
  omega

/-- For every `d ≥ 1`, `10 ^ d < Nat.fib (5 * d + 2)`. -/
private lemma ten_pow_lt_fib {d : ℕ} (hd : 1 ≤ d) : 10 ^ d < Nat.fib (5 * d + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 10 * Nat.fib (5 * (1 + k) + 2) ≤ Nat.fib (5 * (1 + (k + 1)) + 2) := by
      have heq : 5 * (1 + (k + 1)) + 2 = (5 * (1 + k) + 2) + 5 := by omega
      rw [heq]
      exact ten_mul_fib_le_fib_add_five (by omega)
    have hpow : 10 ^ (1 + (k + 1)) = 10 * 10 ^ (1 + k) := by
      rw [← add_assoc, pow_succ']
    omega

end Lame

public section

namespace Nat

/-- The number of remainder steps performed by the Euclidean algorithm on `(a, b)`:
`euclidSteps a 0 = 0`, `euclidSteps a (b + 1) = 1 + euclidSteps (b + 1) (a % (b + 1))`. -/
def euclidSteps : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, b + 1 => 1 + euclidSteps (b + 1) (a % (b + 1))
termination_by _ b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

@[simp]
theorem euclidSteps_zero (a : ℕ) : euclidSteps a 0 = 0 := by
  rw [euclidSteps]

theorem euclidSteps_of_pos (a : ℕ) {b : ℕ} (hb : 0 < b) :
    euclidSteps a b = 1 + euclidSteps b (a % b) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [euclidSteps]

/-- **Lamé's theorem** (sharp Fibonacci bound): if `0 < b < a`, then
`Nat.fib (euclidSteps a b + 1) ≤ b` and `Nat.fib (euclidSteps a b + 2) ≤ a`. -/
theorem fib_le_of_euclidSteps :
    ∀ {b a : ℕ}, 0 < b → b < a →
      Nat.fib (euclidSteps a b + 1) ≤ b ∧ Nat.fib (euclidSteps a b + 2) ≤ a := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a hb hba
    rw [euclidSteps_of_pos a hb]
    by_cases hr : a % b = 0
    · rw [hr, euclidSteps_zero]
      simp only [add_zero]
      have hfib2 : Nat.fib (1 + 1) = 1 := by decide
      have hfib3 : Nat.fib (1 + 2) = 2 := by decide
      rw [hfib2, hfib3]
      omega
    · have hr_pos : 0 < a % b := Nat.pos_of_ne_zero hr
      have hr_lt : a % b < b := Nat.mod_lt a hb
      obtain ⟨h1, h2⟩ := ih (a % b) hr_lt hr_pos hr_lt
      have hdiv : 1 ≤ a / b := Nat.div_pos hba.le hb
      have hba_mod : b + a % b ≤ a := by
        have hdm := Nat.div_add_mod a b
        have hmul : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b hdiv
        omega
      refine ⟨?_, ?_⟩
      · rw [show 1 + euclidSteps b (a % b) + 1 = euclidSteps b (a % b) + 2 by omega]
        exact h2
      · have hfib : Nat.fib (1 + euclidSteps b (a % b) + 2) =
            Nat.fib (euclidSteps b (a % b) + 1) + Nat.fib (euclidSteps b (a % b) + 2) := by
          rw [show 1 + euclidSteps b (a % b) + 2 = (euclidSteps b (a % b) + 1) + 2 by omega,
            Nat.fib_add_two]
        rw [hfib]
        omega

/-- **Lamé's theorem** (Fibonacci lower bound on `b`): for `0 < b ≤ a`,
`Nat.fib (euclidSteps a b + 1) ≤ b`. -/
theorem fib_euclidSteps_add_one_le {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    Nat.fib (euclidSteps a b + 1) ≤ b := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · rw [euclidSteps_of_pos b hb, Nat.mod_self, euclidSteps_zero]
    simpa using Nat.succ_le_of_lt hb
  · exact (fib_le_of_euclidSteps hb hlt).1

/-- Sharpness of Lamé's Fibonacci bound: consecutive Fibonacci numbers `(F_{n+2}, F_{n+1})` take
exact `n` remainder steps for every `n ≥ 1`. -/
theorem euclidSteps_fib {n : ℕ} (hn : 1 ≤ n) :
    euclidSteps (Nat.fib (n + 2)) (Nat.fib (n + 1)) = n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    rw [show 1 + 0 + 2 = 3 by decide, show 1 + 0 + 1 = 2 by decide,
      show Nat.fib 3 = 2 by decide, show Nat.fib 2 = 1 by decide,
      euclidSteps_of_pos 2 (by decide), show 2 % 1 = 0 by decide, euclidSteps_zero]
  | succ k ih =>
    have hpos : 0 < Nat.fib (1 + (k + 1) + 1) := Nat.fib_pos.mpr (by omega)
    rw [euclidSteps_of_pos _ hpos]
    have hadd : Nat.fib (1 + (k + 1) + 2) =
        Nat.fib (1 + (k + 1)) + Nat.fib (1 + (k + 1) + 1) := Nat.fib_add_two
    have hlt : Nat.fib (1 + (k + 1)) < Nat.fib (1 + (k + 1) + 1) :=
      Nat.fib_lt_fib_succ (by omega)
    have hmod : Nat.fib (1 + (k + 1) + 2) % Nat.fib (1 + (k + 1) + 1) = Nat.fib (1 + (k + 1)) := by
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have heq1 : 1 + (k + 1) + 1 = 1 + k + 2 := by omega
    have heq2 : 1 + (k + 1) = 1 + k + 1 := by omega
    rw [heq1, heq2, ih]
    omega

/-- **Lamé's theorem** (base-10 power form): if `0 < b ≤ a` and `b < 10 ^ d` (`1 ≤ d`), then
`euclidSteps a b ≤ 5 * d`. -/
theorem lame_pow_ten {a b d : ℕ} (hb : 0 < b) (hba : b ≤ a) (hd : 1 ≤ d) (hbd : b < 10 ^ d) :
    euclidSteps a b ≤ 5 * d := by
  have hfib_le : Nat.fib (euclidSteps a b + 1) ≤ b := fib_euclidSteps_add_one_le hb hba
  have hfib_lt : Nat.fib (euclidSteps a b + 1) < Nat.fib (5 * d + 2) :=
    lt_of_le_of_lt hfib_le (lt_trans hbd (Lame.ten_pow_lt_fib hd))
  by_cases h2 : 2 ≤ euclidSteps a b + 1
  · have hlt := (Nat.fib_lt_fib h2).mp hfib_lt
    omega
  · omega

/-- **Lamé's theorem** (1844, decimal-digit form): for `0 < b ≤ a`, the number of remainder steps
in the Euclidean algorithm on `(a, b)` is at most `5` times the number of base-10 digits of `b`. -/
theorem lame {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    euclidSteps a b ≤ 5 * (Nat.digits 10 b).length := by
  have hd : 1 ≤ (Nat.digits 10 b).length := by
    have hne : Nat.digits 10 b ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hb.ne'
    exact List.length_pos_iff.mpr hne
  have hbd : b < 10 ^ (Nat.digits 10 b).length := Nat.lt_base_pow_length_digits (by decide)
  exact lame_pow_ten hb hba hd hbd

end Nat

end
