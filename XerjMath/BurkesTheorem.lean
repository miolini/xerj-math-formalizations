module

public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Burke's Theorem (M/M/1 and M/M/s Queues)

This file formalizes **Burke's theorem** (`Q4998912`) in queueing theory for both
single-server (`M/M/1`) and multi-server (`M/M/s`) Markovian queues.

## Main Results

### M/M/1 Queue (`BurkesTheorem.MM1Queue`)
* `MM1Queue.pi_tsum_eq_one`: the geometric stationary distribution `π(n) = (1 - ρ) ρ^n`
  sums to `1`.
* `MM1Queue.detailed_balance`: `π(i) * q(i, j) = π(j) * q(j, i)` for all `i, j : ℕ`.
* `MM1Queue.reversed_rate_eq`: the time-reversed transition rates satisfy
  `q*(i, j) = (π(j) / π(i)) * q(j, i) = q(i, j)`.
* `MM1Queue.departure_flux_eq`: the steady-state departure flux equals `λ`
  (`∑' n, π(n + 1) * μ = λ`).
* `MM1Queue.post_departure_eq_stationary`: the post-departure queue length distribution
  `(π(n + 1) * μ) / λ` equals `π(n)` for every `n : ℕ`.

### M/M/s Queue (`BurkesTheorem.MMsQueue`)
* `MMsQueue.pi_tsum_eq_one`, `MMsQueue.detailed_balance`, `MMsQueue.reversed_rate_eq`,
  `MMsQueue.departure_flux_eq`, and `MMsQueue.post_departure_eq_stationary`: the full
  generalization to `s ≥ 1` parallel exponential servers.
-/

public section

namespace BurkesTheorem

/-- A stable `M/M/1` queue with Poisson arrival rate `lam > 0` and exponential service
rate `mu > lam`. -/
structure MM1Queue where
  lam : ℝ
  mu : ℝ
  lam_pos : 0 < lam
  lam_lt_mu : lam < mu

namespace MM1Queue

variable (Q : MM1Queue)

lemma mu_pos : 0 < Q.mu := lt_trans Q.lam_pos Q.lam_lt_mu

/-- Utilization `ρ = λ / μ ∈ (0, 1)`. -/
noncomputable def rho : ℝ := Q.lam / Q.mu

lemma rho_pos : 0 < Q.rho := div_pos Q.lam_pos Q.mu_pos

lemma rho_nonneg : 0 ≤ Q.rho := Q.rho_pos.le

lemma rho_lt_one : Q.rho < 1 := (div_lt_one Q.mu_pos).mpr Q.lam_lt_mu

/-- Stationary probability `π(n) = (1 - ρ) * ρ^n`. -/
noncomputable def pi (n : ℕ) : ℝ :=
  (1 - Q.rho) * Q.rho ^ n

lemma pi_pos (n : ℕ) : 0 < Q.pi n := by
  unfold pi
  exact mul_pos (sub_pos.mpr Q.rho_lt_one) (pow_pos Q.rho_pos n)

lemma pi_summable : Summable Q.pi :=
  (summable_geometric_of_lt_one Q.rho_nonneg Q.rho_lt_one).mul_left (1 - Q.rho)

/-- **Normalization**: `∑' n, π(n) = 1`. -/
theorem pi_tsum_eq_one : ∑' n : ℕ, Q.pi n = 1 := by
  unfold pi
  rw [tsum_mul_left, tsum_geometric_of_lt_one Q.rho_nonneg Q.rho_lt_one]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr Q.rho_lt_one.ne')

/-- Off-diagonal generator transition rates `q(i, j)` for the `M/M/1` birth-death CTMC. -/
noncomputable def rate (i j : ℕ) : ℝ :=
  if j = i + 1 then Q.lam else if i = j + 1 then Q.mu else 0

/-- **Detailed Balance (Time-Reversibility)**: `π(i) * q(i, j) = π(j) * q(j, i)` for all
states `i, j : ℕ`. -/
theorem detailed_balance (i j : ℕ) :
    Q.pi i * Q.rate i j = Q.pi j * Q.rate j i := by
  unfold rate pi rho
  have hμ : Q.mu ≠ 0 := Q.mu_pos.ne'
  by_cases h1 : j = i + 1
  · subst h1
    simp only [↓reduceIte, show ¬ (i = i + 1 + 1) by omega, pow_succ]
    field_simp
  · by_cases h2 : i = j + 1
    · subst h2
      simp only [h1, ↓reduceIte, pow_succ]
      field_simp
    · simp [h1, h2]

/-- Time-reversed CTMC transition rate `q*(i, j) = (π(j) / π(i)) * q(j, i)`. -/
noncomputable def reversedRate (i j : ℕ) : ℝ :=
  (Q.pi j / Q.pi i) * Q.rate j i

/-- **Burke's Time-Reversibility Theorem**: the time-reversed `M/M/1` queue has the exact
same transition rates `q*(i, j) = q(i, j)`, so departures form a Poisson process of rate `λ`. -/
theorem reversed_rate_eq (i j : ℕ) : Q.reversedRate i j = Q.rate i j := by
  unfold reversedRate
  have hpi : Q.pi i ≠ 0 := (Q.pi_pos i).ne'
  rw [div_mul_eq_mul_div, ← Q.detailed_balance i j, mul_div_cancel_left₀ _ hpi]

/-- **Burke's Output Rate Theorem**: the steady-state departure flux equals `λ`. -/
theorem departure_flux_eq : ∑' n : ℕ, Q.pi (n + 1) * Q.mu = Q.lam := by
  have hterm : ∀ n : ℕ, Q.pi (n + 1) * Q.mu = Q.pi n * Q.lam := fun n => by
    have hdb := Q.detailed_balance n (n + 1)
    have h1 : Q.rate n (n + 1) = Q.lam := by simp [rate]
    have h2 : Q.rate (n + 1) n = Q.mu := by simp [rate, show ¬ (n = n + 1 + 1) by omega]
    rw [h1, h2] at hdb
    exact hdb.symm
  simp_rw [hterm, tsum_mul_right, Q.pi_tsum_eq_one, one_mul]

/-- **Burke's Post-Departure Distribution Theorem**: conditioned on a departure event, the
post-departure queue length distribution `(π(n + 1) * μ) / λ` equals the stationary
distribution `π(n)` for every `n : ℕ`. -/
theorem post_departure_eq_stationary (n : ℕ) :
    (Q.pi (n + 1) * Q.mu) / Q.lam = Q.pi n := by
  have hdb := Q.detailed_balance n (n + 1)
  have h1 : Q.rate n (n + 1) = Q.lam := by simp [rate]
  have h2 : Q.rate (n + 1) n = Q.mu := by simp [rate, show ¬ (n = n + 1 + 1) by omega]
  rw [h1, h2] at hdb
  rw [← hdb, mul_div_cancel_right₀ _ Q.lam_pos.ne']

end MM1Queue

/-- A stable `M/M/s` multi-server queue with `s ≥ 1` servers, Poisson arrival rate `lam > 0`,
per-server service rate `mu > 0`, and `lam < s * mu`. -/
structure MMsQueue where
  s : ℕ
  s_pos : 0 < s
  lam : ℝ
  mu : ℝ
  lam_pos : 0 < lam
  mu_pos : 0 < mu
  lam_lt_total : lam < (s : ℝ) * mu

namespace MMsQueue

variable (Q : MMsQueue)

/-- Effective utilization `ρ_eff = λ / (s * μ) < 1`. -/
noncomputable def rhoEff : ℝ := Q.lam / ((Q.s : ℝ) * Q.mu)

lemma rhoEff_pos : 0 < Q.rhoEff :=
  div_pos Q.lam_pos (mul_pos (Nat.cast_pos.mpr Q.s_pos) Q.mu_pos)

lemma rhoEff_lt_one : Q.rhoEff < 1 :=
  (div_lt_one (mul_pos (Nat.cast_pos.mpr Q.s_pos) Q.mu_pos)).mpr Q.lam_lt_total

/-- Total service completion rate in state `n`: `min(n, s) * μ`. -/
noncomputable def serviceRate (n : ℕ) : ℝ :=
  (min n Q.s : ℕ) * Q.mu

lemma serviceRate_pos {n : ℕ} (hn : 0 < n) : 0 < Q.serviceRate n := by
  unfold serviceRate
  exact mul_pos (Nat.cast_pos.mpr (lt_min hn Q.s_pos)) Q.mu_pos

/-- Unnormalized stationary weights for `M/M/s`. -/
noncomputable def weight : ℕ → ℝ
  | 0 => 1
  | n + 1 => weight n * (Q.lam / Q.serviceRate (n + 1))

lemma weight_pos (n : ℕ) : 0 < Q.weight n := by
  induction n with
  | zero => exact one_pos
  | succ n ih =>
    unfold weight
    exact mul_pos ih (div_pos Q.lam_pos (Q.serviceRate_pos (Nat.succ_pos n)))

lemma weight_le_of_ge_s {n : ℕ} (hn : Q.s ≤ n) :
    Q.weight n ≤ Q.weight Q.s * Q.rhoEff ^ (n - Q.s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, weight, pow_succ, ← mul_assoc]
    have hserv : Q.serviceRate (Q.s + k + 1) = (Q.s : ℝ) * Q.mu := by
      unfold serviceRate
      rw [min_eq_right (by omega)]
    rw [hserv]
    change Q.weight (Q.s + k) * Q.rhoEff ≤ Q.weight Q.s * Q.rhoEff ^ k * Q.rhoEff
    exact mul_le_mul_of_nonneg_right (ih (Nat.le_add_right Q.s k)) Q.rhoEff_pos.le

lemma weight_summable : Summable Q.weight := by
  have hgeom : Summable (fun k : ℕ => Q.weight Q.s * Q.rhoEff ^ k) :=
    (summable_geometric_of_lt_one Q.rhoEff_pos.le Q.rhoEff_lt_one).mul_left _
  have hshift : Summable (fun k : ℕ => Q.weight (Q.s + k)) := by
    refine Summable.of_nonneg_of_le (fun k => (Q.weight_pos _).le) (fun k => ?_) hgeom
    simpa [Nat.add_sub_cancel_left] using Q.weight_le_of_ge_s (Nat.le_add_right Q.s k)
  exact (summable_nat_add_iff Q.s).mp (by simpa only [add_comm] using hshift)

/-- Normalization constant `Z = ∑' n, weight n > 0`. -/
noncomputable def normConst : ℝ := ∑' n : ℕ, Q.weight n

lemma normConst_pos : 0 < Q.normConst := by
  unfold normConst
  exact lt_of_lt_of_le (Q.weight_pos 0) (Q.weight_summable.le_tsum 0 (fun n _ => (Q.weight_pos n).le))

/-- Stationary probability distribution `π(n) = weight(n) / Z`. -/
noncomputable def pi (n : ℕ) : ℝ := Q.weight n / Q.normConst

lemma pi_pos (n : ℕ) : 0 < Q.pi n := div_pos (Q.weight_pos n) Q.normConst_pos

/-- **Normalization**: `∑' n, π(n) = 1`. -/
theorem pi_tsum_eq_one : ∑' n : ℕ, Q.pi n = 1 := by
  unfold pi
  rw [tsum_div_const, ← normConst, div_self Q.normConst_pos.ne']

/-- Off-diagonal generator transition rates `q(i, j)` for the `M/M/s` birth-death CTMC. -/
noncomputable def rate (i j : ℕ) : ℝ :=
  if j = i + 1 then Q.lam else if i = j + 1 then Q.serviceRate i else 0

/-- **Detailed Balance (Time-Reversibility)**: `π(i) * q(i, j) = π(j) * q(j, i)` for all
states `i, j : ℕ`. -/
theorem detailed_balance (i j : ℕ) :
    Q.pi i * Q.rate i j = Q.pi j * Q.rate j i := by
  unfold pi rate
  have hZ : Q.normConst ≠ 0 := Q.normConst_pos.ne'
  by_cases h1 : j = i + 1
  · subst h1
    simp only [↓reduceIte, show ¬ (i = i + 1 + 1) by omega, weight]
    have hserv : Q.serviceRate (i + 1) ≠ 0 := (Q.serviceRate_pos (Nat.succ_pos i)).ne'
    field_simp
  · by_cases h2 : i = j + 1
    · subst h2
      simp only [h1, ↓reduceIte, weight]
      have hserv : Q.serviceRate (j + 1) ≠ 0 := (Q.serviceRate_pos (Nat.succ_pos j)).ne'
      field_simp
    · simp [h1, h2]

/-- Time-reversed CTMC transition rate `q*(i, j) = (π(j) / π(i)) * q(j, i)`. -/
noncomputable def reversedRate (i j : ℕ) : ℝ :=
  (Q.pi j / Q.pi i) * Q.rate j i

/-- **Burke's Time-Reversibility Theorem (`M/M/s`)**: `q*(i, j) = q(i, j)`. -/
theorem reversed_rate_eq (i j : ℕ) : Q.reversedRate i j = Q.rate i j := by
  unfold reversedRate
  have hpi : Q.pi i ≠ 0 := (Q.pi_pos i).ne'
  rw [div_mul_eq_mul_div, ← Q.detailed_balance i j, mul_div_cancel_left₀ _ hpi]

/-- **Burke's Output Rate Theorem (`M/M/s`)**: the steady-state departure flux equals `λ`. -/
theorem departure_flux_eq : ∑' n : ℕ, Q.pi (n + 1) * Q.serviceRate (n + 1) = Q.lam := by
  have hterm : ∀ n : ℕ, Q.pi (n + 1) * Q.serviceRate (n + 1) = Q.pi n * Q.lam := fun n => by
    have hdb := Q.detailed_balance n (n + 1)
    have h1 : Q.rate n (n + 1) = Q.lam := by simp [rate]
    have h2 : Q.rate (n + 1) n = Q.serviceRate (n + 1) := by
      simp [rate, show ¬ (n = n + 1 + 1) by omega]
    rw [h1, h2] at hdb
    exact hdb.symm
  simp_rw [hterm, tsum_mul_right, Q.pi_tsum_eq_one, one_mul]

/-- **Burke's Post-Departure Distribution Theorem (`M/M/s`)**: the post-departure queue
length distribution equals `π(n)` for every `n : ℕ`. -/
theorem post_departure_eq_stationary (n : ℕ) :
    (Q.pi (n + 1) * Q.serviceRate (n + 1)) / Q.lam = Q.pi n := by
  have hdb := Q.detailed_balance n (n + 1)
  have h1 : Q.rate n (n + 1) = Q.lam := by simp [rate]
  have h2 : Q.rate (n + 1) n = Q.serviceRate (n + 1) := by
    simp [rate, show ¬ (n = n + 1 + 1) by omega]
  rw [h1, h2] at hdb
  rw [← hdb, mul_div_cancel_right₀ _ Q.lam_pos.ne']

end MMsQueue

end BurkesTheorem
