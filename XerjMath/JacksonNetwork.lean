module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jackson's Theorem (Open Queueing Networks)

This file formalizes **Jackson's theorem** (`Q2524990`) for open queueing networks
in probability and Markov chain theory.

An open Jackson network on a finite set of nodes `ι` consists of:
* external Poisson arrival rates `γ i ≥ 0`,
* exponential service rates `μ i > 0`,
* a substochastic routing matrix `P i j ≥ 0` with `∑ j, P i j ≤ 1` (where
  `exitProb i = 1 - ∑ j, P i j` is the probability of exiting the network after service at `i`).

## Main Results

* `JacksonNetwork.OpenJacksonNetwork.exists_unique_traffic_solution`: under the contraction
  condition `∀ j, ∑ i, P j i ≤ r` with `r < 1`, the traffic equations
  `λ i = γ i + ∑ j, λ j * P j i` have a unique nonnegative solution `λ : ι → ℝ`.
* `JacksonNetwork.OpenJacksonNetwork.productForm_summable` and
  `JacksonNetwork.OpenJacksonNetwork.productForm_tsum_eq_one`:
  when `ρ i = λ i / μ i < 1` for all `i`, the product-form weights
  `π(n) = ∏ i, (1 - ρ i) * (ρ i) ^ (n i)` are summable and sum to `1`.
* `JacksonNetwork.OpenJacksonNetwork.global_balance`: the product-form distribution satisfies
  the exact global balance equations of the open Jackson continuous-time Markov chain at every
  state `n : ι → ℕ`.
-/

public section

namespace JacksonNetwork

open scoped BigOperators ENNReal

/-- An open Jackson queueing network on a finite node set `ι`. -/
structure OpenJacksonNetwork (ι : Type*) [Fintype ι] where
  /-- External Poisson arrival rate into node `i`. -/
  γ : ι → ℝ
  γ_nonneg : ∀ i, 0 ≤ γ i
  /-- Exponential service rate at node `i`. -/
  μ : ι → ℝ
  μ_pos : ∀ i, 0 < μ i
  /-- Routing probability from node `i` to node `j`. -/
  P : ι → ι → ℝ
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_row_sum_le : ∀ i, ∑ j, P i j ≤ 1

namespace OpenJacksonNetwork

variable {ι : Type*} [Fintype ι] (N : OpenJacksonNetwork ι)

/-- Probability of exiting the network after completing service at node `i`. -/
def exitProb (i : ι) : ℝ :=
  1 - ∑ j, N.P i j

lemma exitProb_nonneg (i : ι) : 0 ≤ N.exitProb i := by
  unfold exitProb
  linarith [N.P_row_sum_le i]

/-- A vector `λ : ι → ℝ` satisfies the traffic equations `λ_i = γ_i + ∑_j λ_j P_{ji}`. -/
def IsTrafficSolution (lam : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i = N.γ i + ∑ j, lam j * N.P j i)

/-- **Total arrival = total exit** identity for any solution of the traffic equations:
`∑ i, γ i = ∑ i, λ i * exitProb i`. -/
lemma sum_gamma_eq_sum_lam_exitProb {lam : ι → ℝ} (hlam : N.IsTrafficSolution lam) :
    ∑ i, N.γ i = ∑ i, lam i * N.exitProb i := by
  have hsum : ∑ i, lam i = ∑ i, N.γ i + ∑ i, ∑ j, lam j * N.P j i := by
    calc
      ∑ i, lam i = ∑ i, (N.γ i + ∑ j, lam j * N.P j i) :=
        Finset.sum_congr rfl fun i _ => hlam.2 i
      _ = ∑ i, N.γ i + ∑ i, ∑ j, lam j * N.P j i := Finset.sum_add_distrib
  have hswap : ∑ i, ∑ j, lam j * N.P j i = ∑ j, lam j * ∑ i, N.P j i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap] at hsum
  have hexit : ∑ i, lam i * N.exitProb i = ∑ i, lam i - ∑ i, lam i * ∑ j, N.P i j := by
    simp only [exitProb, mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith

/-- Recursive terms of the Neumann series for the traffic equations:
`neumannTerm 0 = γ` and `neumannTerm (k + 1) i = ∑ j, neumannTerm k j * P j i`. -/
def neumannTerm : ℕ → ι → ℝ
  | 0, i => N.γ i
  | k + 1, i => ∑ j, neumannTerm k j * N.P j i

lemma neumannTerm_nonneg (k : ℕ) (i : ι) : 0 ≤ N.neumannTerm k i := by
  induction k generalizing i with
  | zero => exact N.γ_nonneg i
  | succ k ih =>
    simp only [neumannTerm]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (N.P_nonneg j i)

lemma neumannTerm_sum_le {r : ℝ} (hr_nonneg : 0 ≤ r) (hr_row : ∀ j, ∑ i, N.P j i ≤ r)
    (k : ℕ) :
    ∑ i, N.neumannTerm k i ≤ r ^ k * ∑ i, N.γ i := by
  induction k with
  | zero => simp [neumannTerm]
  | succ k ih =>
    calc
      ∑ i, N.neumannTerm (k + 1) i
          = ∑ i, ∑ j, N.neumannTerm k j * N.P j i := rfl
      _ = ∑ j, N.neumannTerm k j * ∑ i, N.P j i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
      _ ≤ ∑ j, N.neumannTerm k j * r := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hr_row j) (N.neumannTerm_nonneg k j)
      _ = r * ∑ j, N.neumannTerm k j := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ r * (r ^ k * ∑ i, N.γ i) :=
          mul_le_mul_of_nonneg_left ih hr_nonneg
      _ = r ^ (k + 1) * ∑ i, N.γ i := by ring

/-- **Existence and Uniqueness of Traffic Equation Solution**:
If every node's total outgoing routing probability is at most `r < 1` (e.g., every node has
exit probability `≥ 1 - r > 0`), then the traffic equations `λ = γ + Pᵀ λ` have a unique
nonnegative solution `λ : ι → ℝ`. -/
theorem exists_unique_traffic_solution {r : ℝ} (hr_lt : r < 1)
    (hr_row : ∀ j, ∑ i, N.P j i ≤ r) :
    ∃! lam : ι → ℝ, N.IsTrafficSolution lam := by
  by_cases hne : Nonempty ι
  · obtain ⟨j₀⟩ := hne
    have hr_nonneg : 0 ≤ r :=
      le_trans (Finset.sum_nonneg fun i _ => N.P_nonneg j₀ i) (hr_row j₀)
    have hgeom : Summable (fun k : ℕ => r ^ k * ∑ i, N.γ i) :=
      (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_right _
    have hsumm : ∀ i, Summable (fun k : ℕ => N.neumannTerm k i) := by
      intro i
      refine Summable.of_nonneg_of_le (fun k => N.neumannTerm_nonneg k i) (fun k => ?_) hgeom
      have hterm_le : N.neumannTerm k i ≤ ∑ m, N.neumannTerm k m :=
        Finset.single_le_sum (fun m _ => N.neumannTerm_nonneg k m) (Finset.mem_univ i)
      exact le_trans hterm_le (N.neumannTerm_sum_le hr_nonneg hr_row k)
    let lam : ι → ℝ := fun i => ∑' k, N.neumannTerm k i
    refine ⟨lam, ⟨?_, ?_⟩, ?_⟩
    · intro i
      exact tsum_nonneg fun k => N.neumannTerm_nonneg k i
    · intro i
      have hsplit : lam i = N.neumannTerm 0 i + ∑' k, N.neumannTerm (k + 1) i :=
        (hsumm i).tsum_eq_zero_add
      rw [hsplit]
      have h0 : N.neumannTerm 0 i = N.γ i := rfl
      rw [h0]
      congr 1
      have hmul : ∀ j, (∑' k, N.neumannTerm k j) * N.P j i =
          ∑' k, N.neumannTerm k j * N.P j i := fun j =>
        (tsum_mul_right).symm
      simp only [lam, hmul]
      rw [← Summable.tsum_finsetSum (fun j _ => (hsumm j).mul_right (N.P j i))]
      rfl
    · intro lam' hlam'
      have hdiff : ∑ i, |lam i - lam' i| ≤ r * ∑ j, |lam j - lam' j| := by
        calc
          ∑ i, |lam i - lam' i|
              = ∑ i, |(N.γ i + ∑ j, lam j * N.P j i) - (N.γ i + ∑ j, lam' j * N.P j i)| := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have h1 : lam i = N.γ i + ∑ j, lam j * N.P j i := by
                    have hsplit : lam i = N.neumannTerm 0 i + ∑' k, N.neumannTerm (k + 1) i :=
                      (hsumm i).tsum_eq_zero_add
                    rw [hsplit]
                    have h0 : N.neumannTerm 0 i = N.γ i := rfl
                    rw [h0]
                    congr 1
                    have hmul : ∀ j, (∑' k, N.neumannTerm k j) * N.P j i =
                        ∑' k, N.neumannTerm k j * N.P j i := fun j => (tsum_mul_right).symm
                    simp only [lam, hmul]
                    rw [← Summable.tsum_finsetSum (fun j _ => (hsumm j).mul_right (N.P j i))]
                    rfl
                  rw [h1, hlam'.2 i]
          _ = ∑ i, |∑ j, (lam j - lam' j) * N.P j i| := by
                refine Finset.sum_congr rfl fun i _ => ?_
                congr 1
                rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i, ∑ j, |(lam j - lam' j) * N.P j i| :=
                Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |lam j - lam' j| * ∑ i, N.P j i := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [abs_mul, abs_of_nonneg (N.P_nonneg j i)]
          _ ≤ ∑ j, |lam j - lam' j| * r :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (hr_row j) (abs_nonneg _)
          _ = r * ∑ j, |lam j - lam' j| := by rw [← Finset.sum_mul, mul_comm]
      have hzero : ∑ i, |lam i - lam' i| = 0 := by
        have hnonneg : 0 ≤ ∑ i, |lam i - lam' i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        nlinarith
      ext i
      have hi : |lam i - lam' i| = 0 := by
        have hle : |lam i - lam' i| ≤ ∑ m, |lam m - lam' m| :=
          Finset.single_le_sum (f := fun m => |lam m - lam' m|)
            (fun m _ => abs_nonneg _) (Finset.mem_univ i)
        linarith [abs_nonneg (lam i - lam' i)]
      exact sub_eq_zero.mp (abs_eq_zero.mp hi) |>.symm
  · rw [not_nonempty_iff] at hne
    refine ⟨fun i => False.elim (hne.false i), ⟨fun i => False.elim (hne.false i),
      fun i => False.elim (hne.false i)⟩, fun _ _ => funext fun i => False.elim (hne.false i)⟩

/-- Utilization `ρ i = λ i / μ i` at node `i`. -/
noncomputable def utilization (lam : ι → ℝ) (i : ι) : ℝ :=
  lam i / N.μ i

lemma utilization_nonneg {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (i : ι) :
    0 ≤ N.utilization lam i :=
  div_nonneg (hlam i) (N.μ_pos i).le

/-- Jackson's product-form stationary distribution at state `n : ι → ℕ`:
`π(n) = ∏ i, (1 - ρ i) * (ρ i) ^ (n i)`. -/
noncomputable def productForm (lam : ι → ℝ) (n : ι → ℕ) : ℝ :=
  ∏ i, (1 - N.utilization lam i) * (N.utilization lam i) ^ (n i)

lemma productForm_nonneg {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hρ : ∀ i, N.utilization lam i < 1) (n : ι → ℕ) :
    0 ≤ N.productForm lam n := by
  refine Finset.prod_nonneg fun i _ => mul_nonneg ?_ ?_
  · linarith [hρ i]
  · exact pow_nonneg (N.utilization_nonneg hlam i) _

private lemma ennreal_tsum_prod_fin :
    ∀ {M : ℕ} (f : Fin M → ℕ → ℝ≥0∞),
      (∑' n : Fin M → ℕ, ∏ i : Fin M, f i (n i)) = ∏ i : Fin M, ∑' k : ℕ, f i k
  | 0, _ => by
      simp
  | M + 1, f => by
      let e : (Fin (M + 1) → ℕ) ≃ ℕ × (Fin M → ℕ) :=
        { toFun := fun n => (n 0, fun i => n i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun n => by
            ext i
            refine Fin.cases ?_ ?_ i
            · rfl
            · intro j; rfl
          right_inv := fun p => by
            ext <;> simp }
      rw [← e.symm.tsum_eq (fun n : Fin (M + 1) → ℕ => ∏ i : Fin (M + 1), f i (n i))]
      have hprod : ∀ p : ℕ × (Fin M → ℕ),
          (∏ i : Fin (M + 1), f i (e.symm p i)) =
            f 0 p.1 * ∏ i : Fin M, f i.succ (p.2 i) := by
        intro p
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hprod]
      rw [tsum_prod' (f := fun p : ℕ × (Fin M → ℕ) => f 0 p.1 * ∏ i : Fin M, f i.succ (p.2 i))]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right, ennreal_tsum_prod_fin (fun i => f i.succ), Fin.prod_univ_succ]

lemma productForm_ennreal_tsum_eq_one {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hρ : ∀ i, N.utilization lam i < 1) :
    (∑' n : ι → ℕ, ENNReal.ofReal (N.productForm lam n)) = 1 := by
  let e : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) :=
    Equiv.piCongrLeft (fun _ => ℕ) (Fintype.equivFin ι)
  let σ := Fintype.equivFin ι
  rw [← e.symm.tsum_eq (fun n => ENNReal.ofReal (N.productForm lam n))]
  have hrewrite : ∀ m : Fin (Fintype.card ι) → ℕ,
      ENNReal.ofReal (N.productForm lam (e.symm m)) =
        ∏ k : Fin (Fintype.card ι),
          ENNReal.ofReal ((1 - N.utilization lam (σ.symm k)) *
            (N.utilization lam (σ.symm k)) ^ (m k)) := by
    intro m
    unfold productForm
    rw [← Equiv.prod_comp σ.symm]
    have hm : ∀ k : Fin (Fintype.card ι), e.symm m (σ.symm k) = m k := by
      intro k
      simp [e, σ, Equiv.piCongrLeft_symm_apply]
    simp_rw [hm]
    have hnonneg : ∀ k : Fin (Fintype.card ι),
        0 ≤ (1 - N.utilization lam (σ.symm k)) *
          (N.utilization lam (σ.symm k)) ^ (m k) := by
      intro k
      refine mul_nonneg (by linarith [hρ (σ.symm k)])
        (pow_nonneg (N.utilization_nonneg hlam (σ.symm k)) _)
    rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => hnonneg k)]
  simp_rw [hrewrite]
  rw [ennreal_tsum_prod_fin (fun k r =>
    ENNReal.ofReal ((1 - N.utilization lam (σ.symm k)) * (N.utilization lam (σ.symm k)) ^ r))]
  refine Finset.prod_eq_one fun k _ => ?_
  have hge0 : 0 ≤ N.utilization lam (σ.symm k) := N.utilization_nonneg hlam (σ.symm k)
  have hlt1 : N.utilization lam (σ.symm k) < 1 := hρ (σ.symm k)
  have hsumm_geom : Summable (fun r : ℕ =>
      (1 - N.utilization lam (σ.symm k)) * (N.utilization lam (σ.symm k)) ^ r) :=
    (summable_geometric_of_lt_one hge0 hlt1).mul_left _
  have htsum_real :
      ∑' r : ℕ, (1 - N.utilization lam (σ.symm k)) * (N.utilization lam (σ.symm k)) ^ r = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hge0 hlt1, mul_inv_cancel₀ (by linarith)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (by linarith) (pow_nonneg hge0 r))
    hsumm_geom, htsum_real, ENNReal.ofReal_one]

/-- **Normalization (Summability)**: when `ρ i < 1` for all `i`, the product-form weights
`π(n)` are summable over `ι → ℕ`. -/
theorem productForm_summable {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hρ : ∀ i, N.utilization lam i < 1) :
    Summable (N.productForm lam) := by
  refine summable_of_sum_le (c := (1 : ℝ)) (fun n => N.productForm_nonneg hlam hρ n) (fun s => ?_)
  have hle : ∑ n ∈ s, ENNReal.ofReal (N.productForm lam n) ≤
      ∑' n : ι → ℕ, ENNReal.ofReal (N.productForm lam n) :=
    sum_le_tsum s
  rw [N.productForm_ennreal_tsum_eq_one hlam hρ,
    ← ENNReal.ofReal_sum_of_nonneg (fun n _ => N.productForm_nonneg hlam hρ n),
    ← ENNReal.ofReal_one] at hle
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle

/-- **Normalization (Total Probability = 1)**: when `ρ i < 1` for all `i`,
`∑' n : ι → ℕ, π(n) = 1`. -/
theorem productForm_tsum_eq_one {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hρ : ∀ i, N.utilization lam i < 1) :
    ∑' n : ι → ℕ, N.productForm lam n = 1 := by
  have h := N.productForm_ennreal_tsum_eq_one hlam hρ
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => N.productForm_nonneg hlam hρ n)
    (N.productForm_summable hlam hρ)] at h
  have hnonneg : 0 ≤ ∑' n : ι → ℕ, N.productForm lam n :=
    tsum_nonneg fun n => N.productForm_nonneg hlam hρ n
  have h2 := congrArg ENNReal.toReal h
  simpa [ENNReal.toReal_ofReal hnonneg] using h2

section GlobalBalance

variable [DecidableEq ι]

/-- Increment the queue length at node `i` by `1`. -/
def incState (n : ι → ℕ) (i : ι) : ι → ℕ :=
  Function.update n i (n i + 1)

/-- Decrement the queue length at node `i` by `1`. -/
def decState (n : ι → ℕ) (i : ι) : ι → ℕ :=
  Function.update n i (n i - 1)

lemma productForm_incState_mul_mu {lam : ι → ℝ} (n : ι → ℕ) (i : ι) :
    N.productForm lam (incState n i) * N.μ i = lam i * N.productForm lam n := by
  unfold productForm incState utilization
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ k ∈ Finset.univ.erase i,
        (1 - lam k / N.μ k) * (lam k / N.μ k) ^ (Function.update n i (n i + 1) k) =
      ∏ k ∈ Finset.univ.erase i, (1 - lam k / N.μ k) * (lam k / N.μ k) ^ (n k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Function.update_self, pow_succ]
  have hμne : N.μ i ≠ 0 := (N.μ_pos i).ne'
  field_simp

lemma productForm_mul_mu_of_pos {lam : ι → ℝ} {n : ι → ℕ} {i : ι} (hi : 0 < n i) :
    N.productForm lam n * N.μ i = lam i * N.productForm lam (decState n i) := by
  have hdec : incState (decState n i) i = n := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp [incState, decState]
      omega
    · simp [incState, decState, hk]
  conv_lhs => rw [← hdec]
  exact N.productForm_incState_mul_mu (decState n i) i

/-- Total probability inflow rate into state `n` for the open Jackson CTMC under weight
function `π : (ι → ℕ) → ℝ`:
1. External arrivals into node `i` (from `decState n i`, when `0 < n i`),
2. Service completions at node `i` exiting the network (from `incState n i`),
3. Internal routing from node `j` to node `i` (from `incState (decState n i) j`, when `0 < n i`). -/
noncomputable def inflowRate (π : (ι → ℕ) → ℝ) (n : ι → ℕ) : ℝ :=
  (∑ i, if 0 < n i then N.γ i * π (decState n i) else 0) +
  (∑ i, N.μ i * N.exitProb i * π (incState n i)) +
  (∑ i, if 0 < n i then ∑ j, N.μ j * N.P j i * π (incState (decState n i) j) else 0)

/-- Total probability outflow rate out of state `n` for the open Jackson CTMC under weight
function `π : (ι → ℕ) → ℝ`:
1. External arrivals out of `n` at node `i`,
2. Service completions at node `i` (when `0 < n i`) either exiting or routing to some `j`. -/
noncomputable def outflowRate (π : (ι → ℕ) → ℝ) (n : ι → ℕ) : ℝ :=
  (∑ i, N.γ i * π n) +
  (∑ i, if 0 < n i then N.μ i * N.exitProb i * π n else 0) +
  (∑ i, if 0 < n i then ∑ j, N.μ i * N.P i j * π n else 0)

/-- **Jackson's Theorem (Global Balance)**:
For any solution `λ` of the traffic equations `λ_i = γ_i + ∑_j λ_j P_{ji}`, the product-form
weights `π(n) = ∏_i (1 - ρ_i) ρ_i^{n_i}` satisfy the exact global balance equation
`inflowRate π n = outflowRate π n` at every state `n : ι → ℕ`. -/
theorem global_balance {lam : ι → ℝ} (hlam : N.IsTrafficSolution lam) (n : ι → ℕ) :
    N.inflowRate (N.productForm lam) n = N.outflowRate (N.productForm lam) n := by
  unfold inflowRate outflowRate
  have hexit_in : ∑ i, N.μ i * N.exitProb i * N.productForm lam (incState n i) =
      (∑ i, lam i * N.exitProb i) * N.productForm lam n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      N.μ i * N.exitProb i * N.productForm lam (incState n i)
          = N.exitProb i * (N.productForm lam (incState n i) * N.μ i) := by ring
      _ = N.exitProb i * (lam i * N.productForm lam n) := by
          rw [N.productForm_incState_mul_mu]
      _ = lam i * N.exitProb i * N.productForm lam n := by ring
  have harr_out : ∑ i, N.γ i * N.productForm lam n =
      (∑ i, N.γ i) * N.productForm lam n := by
    rw [← Finset.sum_mul]
  have hsum_eq : (∑ i, lam i * N.exitProb i) * N.productForm lam n =
      (∑ i, N.γ i) * N.productForm lam n := by
    rw [N.sum_gamma_eq_sum_lam_exitProb hlam]
  have hroute_in : ∀ i, 0 < n i →
      N.γ i * N.productForm lam (decState n i) +
        ∑ j, N.μ j * N.P j i * N.productForm lam (incState (decState n i) j) =
      N.μ i * N.productForm lam n := by
    intro i hi
    have hinner : ∑ j, N.μ j * N.P j i * N.productForm lam (incState (decState n i) j) =
        (∑ j, lam j * N.P j i) * N.productForm lam (decState n i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        N.μ j * N.P j i * N.productForm lam (incState (decState n i) j)
            = N.P j i * (N.productForm lam (incState (decState n i) j) * N.μ j) := by ring
        _ = N.P j i * (lam j * N.productForm lam (decState n i)) := by
            rw [N.productForm_incState_mul_mu]
        _ = lam j * N.P j i * N.productForm lam (decState n i) := by ring
    rw [hinner, ← add_mul, ← hlam.2 i, mul_comm (N.μ i), N.productForm_mul_mu_of_pos hi]
  have hroute_out : ∀ i, 0 < n i →
      N.μ i * N.exitProb i * N.productForm lam n +
        ∑ j, N.μ i * N.P i j * N.productForm lam n =
      N.μ i * N.productForm lam n := by
    intro i _
    have hsumj : ∑ j, N.μ i * N.P i j * N.productForm lam n =
        N.μ i * (∑ j, N.P i j) * N.productForm lam n := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsumj]
    unfold exitProb
    ring
  have hlhs :
      (∑ i, if 0 < n i then N.γ i * N.productForm lam (decState n i) else 0) +
        (∑ i, if 0 < n i then
          ∑ j, N.μ j * N.P j i * N.productForm lam (incState (decState n i) j) else 0) =
      ∑ i, if 0 < n i then N.μ i * N.productForm lam n else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact hroute_in i hi
    · simp
  have hrhs :
      (∑ i, if 0 < n i then N.μ i * N.exitProb i * N.productForm lam n else 0) +
        (∑ i, if 0 < n i then ∑ j, N.μ i * N.P i j * N.productForm lam n else 0) =
      ∑ i, if 0 < n i then N.μ i * N.productForm lam n else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact hroute_out i hi
    · simp
  linarith [hexit_in, harr_out, hsum_eq, hlhs, hrhs]

end GlobalBalance

end OpenJacksonNetwork

end JacksonNetwork
