module

public import XerjMath.GordonNewell

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arrival Theorem (Sevcik-Mitrani / Lavenberg-Reiser)

This file formalizes the **Arrival Theorem** (`Q283690`, also known as the Random Observer
Property) for closed Gordon-Newell queueing networks (`GordonNewell.Network`).

In a closed queueing network with `M ≥ 1` exponential-server nodes and `N = K + 1` circulating
jobs in steady state (`GordonNewell.productDist`), consider a job jumping from node `i` to node `j`
(with `P i j > 0`), or more generally any job arriving at node `j`. At the instant of the jump,
the remaining `K = N - 1` jobs are in state `m : State M K` if and only if the pre-jump state
is `addJob m i : State M (K + 1)`.

## Main Results

* `ArrivalTheorem.arrival_theorem_link`: for any `m : State M K` and any link `(i, j)` with
  `net.P i j > 0`, the steady-state conditional probability of seeing state `m` on an `i → j`
  transition equals `GordonNewell.productDist net m` (the equilibrium distribution with `K = N - 1`
  jobs).
* `ArrivalTheorem.arrival_theorem_node`: for any `m : State M K` and any node `j`, the
  steady-state conditional probability of seeing state `m` upon arrival at node `j` (from any
  source node) equals `GordonNewell.productDist net m`.
* `ArrivalTheorem.arrival_expected_queue_length`: the expected queue length at node `j` seen by
  an arriving job in an `N`-job network equals the steady-state mean queue length `meanQueueLen`
  at node `j` in the `(N - 1)`-job network (the key identity behind Mean Value Analysis).
-/

public section

namespace ArrivalTheorem

open GordonNewell

/-- Add one job at node `i` to a `K`-job state `m`, yielding a `(K + 1)`-job state. -/
def addJob {M K : ℕ} (m : State M K) (i : Fin M) : State M (K + 1) :=
  ⟨Function.update m.1 i (m.1 i + 1), by
    have hsub := Finset.add_sum_erase Finset.univ
      (fun k => Function.update m.1 i (m.1 i + 1) k) (Finset.mem_univ i)
    have hsub_m := Finset.add_sum_erase Finset.univ m.1 (Finset.mem_univ i)
    have hcongr : ∑ k ∈ Finset.univ.erase i, Function.update m.1 i (m.1 i + 1) k =
        ∑ k ∈ Finset.univ.erase i, m.1 k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    simp only [Function.update_self] at hsub
    omega⟩

/-- Unnormalized product-form weight `∏ i, (e i / μ i) ^ (n i)`. -/
noncomputable def gnWeight {M : ℕ} (net : Network M) (n : Fin M → ℕ) : ℝ :=
  ∏ i : Fin M, (net.e i / net.μ i) ^ n i

private lemma gnWeight_pos {M : ℕ} (net : Network M) (n : Fin M → ℕ) : 0 < gnWeight net n :=
  Finset.prod_induction (fun i => (net.e i / net.μ i) ^ n i) (fun x => 0 < x)
    (fun _ _ ha hb => mul_pos ha hb) one_pos
    fun i _ => pow_pos (div_pos (net.e_pos i) (net.μ_pos i)) _

/-- Normalizing constant `G(N) = ∑ n : State M N, gnWeight net n.1`. -/
noncomputable def gnNormConst {M : ℕ} (net : Network M) (N : ℕ) : ℝ :=
  ∑ n : State M N, gnWeight net n.1

private lemma gnNormConst_pos {M : ℕ} (hM : 1 ≤ M) (net : Network M) (N : ℕ) :
    0 < gnNormConst net N := by
  let i0 : Fin M := ⟨0, hM⟩
  let n0 : State M N := ⟨fun i => if i = i0 then N else 0, by simp⟩
  exact Finset.sum_pos' (fun n _ => (gnWeight_pos net n.1).le)
    ⟨n0, Finset.mem_univ n0, gnWeight_pos net n0.1⟩

/-- Normalized Gordon-Newell product-form distribution `π(n) = G(N)⁻¹ * gnWeight net n.1`. -/
noncomputable def gnProductDist {M : ℕ} (net : Network M) {N : ℕ} (n : State M N) : ℝ :=
  (gnNormConst net N)⁻¹ * gnWeight net n.1

private lemma gnWeight_addJob {M K : ℕ} (net : Network M) (m : State M K) (i : Fin M) :
    gnWeight net (addJob m i).1 = (net.e i / net.μ i) * gnWeight net m.1 := by
  unfold gnWeight addJob
  have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
  rw [← Finset.mul_prod_erase Finset.univ _ hi_mem]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ hi_mem]
  have hprod : ∏ k ∈ Finset.univ.erase i, (net.e k / net.μ k) ^ Function.update m.1 i (m.1 i + 1) k =
      ∏ k ∈ Finset.univ.erase i, (net.e k / net.μ k) ^ m.1 k := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  dsimp only
  rw [hprod, Function.update_self, pow_succ]
  ring

/-- Steady-state probability flux of `i → j` transitions seeing remaining-job state `m`. -/
noncomputable def linkJumpFlux {M K : ℕ} (net : Network M) (i j : Fin M) (m : State M K) : ℝ :=
  gnProductDist net (addJob m i) * (net.μ i * net.P i j)

/-- Total steady-state rate of `i → j` transitions in the `(K + 1)`-job network. -/
noncomputable def totalLinkJumpFlux {M : ℕ} (net : Network M) (K : ℕ) (i j : Fin M) : ℝ :=
  ∑ m : State M K, linkJumpFlux net i j m

/-- Conditional steady-state distribution of the remaining `K` jobs seen by a job jumping
from node `i` to node `j`. -/
noncomputable def linkArrivalDist {M K : ℕ} (net : Network M) (i j : Fin M)
    (m : State M K) : ℝ :=
  linkJumpFlux net i j m / totalLinkJumpFlux net K i j

private lemma linkJumpFlux_eq {M K : ℕ} (net : Network M) (i j : Fin M) (m : State M K) :
    linkJumpFlux net i j m =
      ((gnNormConst net (K + 1))⁻¹ * net.e i * net.P i j) * gnWeight net m.1 := by
  unfold linkJumpFlux gnProductDist
  rw [gnWeight_addJob]
  have hμ_i : net.μ i ≠ 0 := (net.μ_pos i).ne'
  field_simp

/-- **Arrival Theorem (Link Form)**:
In a closed Gordon-Newell network with `M ≥ 1` nodes and `N = K + 1` jobs, for any link
`(i, j)` with `P i j > 0`, the steady-state distribution seen by a job jumping from `i` to `j`
equals `gnProductDist net m` (the equilibrium distribution of the `K`-job network). -/
theorem arrival_theorem_link {M K : ℕ} (hM : 1 ≤ M) (net : Network M) {i j : Fin M}
    (hP : 0 < net.P i j) (m : State M K) :
    linkArrivalDist net i j m = gnProductDist net m := by
  unfold linkArrivalDist totalLinkJumpFlux
  simp_rw [linkJumpFlux_eq]
  rw [← Finset.mul_sum]
  have hc_pos : 0 < (gnNormConst net (K + 1))⁻¹ * net.e i * net.P i j :=
    mul_pos (mul_pos (inv_pos.mpr (gnNormConst_pos hM net (K + 1))) (net.e_pos i)) hP
  have hG_eq : ∑ m' : State M K, gnWeight net m'.1 = gnNormConst net K := rfl
  have hG_pos : 0 < gnNormConst net K := gnNormConst_pos hM net K
  have hG1 : gnNormConst net (K + 1) ≠ 0 := (gnNormConst_pos hM net (K + 1)).ne'
  have he_i : net.e i ≠ 0 := (net.e_pos i).ne'
  rw [hG_eq]
  unfold gnProductDist
  field_simp [hG1, he_i]

/-- Steady-state probability flux of all arrivals at node `j` seeing remaining-job state `m`. -/
noncomputable def nodeArrivalFlux {M K : ℕ} (net : Network M) (j : Fin M) (m : State M K) : ℝ :=
  ∑ i : Fin M, linkJumpFlux net i j m

/-- Total steady-state arrival rate at node `j` in the `(K + 1)`-job network. -/
noncomputable def totalNodeArrivalFlux {M : ℕ} (net : Network M) (K : ℕ) (j : Fin M) : ℝ :=
  ∑ m : State M K, nodeArrivalFlux net j m

/-- Conditional steady-state distribution of the remaining `K` jobs seen by a job arriving
at node `j` (from any source node). -/
noncomputable def nodeArrivalDist {M K : ℕ} (net : Network M) (j : Fin M)
    (m : State M K) : ℝ :=
  nodeArrivalFlux net j m / totalNodeArrivalFlux net K j

private lemma nodeArrivalFlux_eq {M K : ℕ} (net : Network M) (j : Fin M) (m : State M K) :
    nodeArrivalFlux net j m =
      ((gnNormConst net (K + 1))⁻¹ * net.e j) * gnWeight net m.1 := by
  unfold nodeArrivalFlux
  simp_rw [linkJumpFlux_eq]
  rw [← Finset.sum_mul]
  have hsum : ∑ i : Fin M, (gnNormConst net (K + 1))⁻¹ * net.e i * net.P i j =
      (gnNormConst net (K + 1))⁻¹ * net.e j := by
    calc ∑ i : Fin M, (gnNormConst net (K + 1))⁻¹ * net.e i * net.P i j
        = (gnNormConst net (K + 1))⁻¹ * ∑ i : Fin M, net.e i * net.P i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = (gnNormConst net (K + 1))⁻¹ * net.e j := by rw [net.traffic_eq j]
  rw [hsum]

/-- **Arrival Theorem (Node Form)**:
In a closed Gordon-Newell network with `M ≥ 1` nodes and `N = K + 1` jobs, the steady-state
distribution seen by a job arriving at node `j` equals `gnProductDist net m`
(the equilibrium distribution of the `K`-job network). -/
theorem arrival_theorem_node {M K : ℕ} (hM : 1 ≤ M) (net : Network M) (j : Fin M)
    (m : State M K) :
    nodeArrivalDist net j m = gnProductDist net m := by
  unfold nodeArrivalDist totalNodeArrivalFlux
  simp_rw [nodeArrivalFlux_eq]
  rw [← Finset.mul_sum]
  have hc_pos : 0 < (gnNormConst net (K + 1))⁻¹ * net.e j :=
    mul_pos (inv_pos.mpr (gnNormConst_pos hM net (K + 1))) (net.e_pos j)
  have hG_eq : ∑ m' : State M K, gnWeight net m'.1 = gnNormConst net K := rfl
  have hG_pos : 0 < gnNormConst net K := gnNormConst_pos hM net K
  have hG1 : gnNormConst net (K + 1) ≠ 0 := (gnNormConst_pos hM net (K + 1)).ne'
  have he_j : net.e j ≠ 0 := (net.e_pos j).ne'
  rw [hG_eq]
  unfold gnProductDist
  field_simp [hG1, he_j]

/-- Steady-state mean queue length at node `j` in a `K`-job network. -/
noncomputable def meanQueueLen {M : ℕ} (net : Network M) (K : ℕ) (j : Fin M) : ℝ :=
  ∑ m : State M K, (m.1 j : ℝ) * gnProductDist net m

/-- **Mean Value Analysis (MVA) Arrival Identity**:
The expected number of jobs at node `j` seen by an arriving job in a `(K + 1)`-job network
equals the steady-state mean queue length `meanQueueLen net K j` of the `K`-job network. -/
theorem arrival_expected_queue_length {M K : ℕ} (hM : 1 ≤ M) (net : Network M) (j : Fin M) :
    ∑ m : State M K, (m.1 j : ℝ) * nodeArrivalDist net j m = meanQueueLen net K j := by
  unfold meanQueueLen
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [arrival_theorem_node hM net j m]

end ArrivalTheorem
