module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gordon-Newell Theorem

This file formalizes the **Gordon-Newell theorem** (`Q5586067`) for closed Markovian queueing
networks with `M` exponential-server nodes and `N` circulating jobs.

Given service rates `μ : Fin M → ℝ` (`μ i > 0`), routing probabilities `P : Fin M → Fin M → ℝ`
(`P i j ≥ 0`, `∑ j, P i j = 1`), and positive traffic-equation solution `e : Fin M → ℝ`
(`e i > 0`, `∑ i, e i * P i j = e j`), the product-form distribution
`π(n) = G(N)⁻¹ * ∏ i, (e i / μ i) ^ (n i)`
satisfies both **local (node-level) balance** and the **global balance equations** of the
continuous-time Markov chain on the state space `{n : Fin M → ℕ // ∑ i, n i = N}`.

## Main Results

* `GordonNewell.normConst_pos`: the normalizing constant `G(N)` is strictly positive when `M ≥ 1`.
* `GordonNewell.productDist_sum_one`: `∑ n, π(n) = 1`.
* `GordonNewell.gordon_newell_local_balance`: node-by-node local balance at every state `n`.
* `GordonNewell.gordon_newell_global_balance`: global balance `∑ m, π(m) * rate(m, n) = π(n) * ∑ m, rate(n, m)`.
* `GordonNewell.gordon_newell_generator_zero`: stationary equation `∑ m, π(m) * Q(m, n) = 0`.
-/

public section

namespace GordonNewell

/-- State of a closed queueing network with `M` nodes and `N` circulating jobs:
a vector `n : Fin M → ℕ` summing to `N`. -/
abbrev State (M N : ℕ) := {n : Fin M → ℕ // ∑ i : Fin M, n i = N}

def stateToBounded {M N : ℕ} (n : State M N) : Fin M → Fin (N + 1) :=
  fun i => ⟨n.1 i, by
    have hle : n.1 i ≤ ∑ j : Fin M, n.1 j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (n.1 j)) (Finset.mem_univ i)
    omega⟩

lemma stateToBounded_injective {M N : ℕ} :
    Function.Injective (stateToBounded (M := M) (N := N)) := by
  intro a b hab
  ext i
  have hi := congrFun hab i
  exact congrArg Fin.val hi

noncomputable instance instFintypeState (M N : ℕ) : Fintype (State M N) :=
  Fintype.ofInjective stateToBounded stateToBounded_injective

/-- Parameters of a closed Gordon-Newell queueing network with `M` nodes. -/
structure Network (M : ℕ) where
  μ : Fin M → ℝ
  μ_pos : ∀ i, 0 < μ i
  P : Fin M → Fin M → ℝ
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_row_sum : ∀ i, ∑ j : Fin M, P i j = 1
  e : Fin M → ℝ
  e_pos : ∀ i, 0 < e i
  traffic_eq : ∀ j, ∑ i : Fin M, e i * P i j = e j

/-- Move one job from node `i` to node `j` in state vector `n`. -/
def shiftVec {M : ℕ} (n : Fin M → ℕ) (i j : Fin M) : Fin M → ℕ :=
  Function.update (Function.update n i (n i - 1)) j (n j + 1)

lemma shiftVec_sum {M N : ℕ} {n : Fin M → ℕ} (hsum : ∑ k : Fin M, n k = N)
    {i j : Fin M} (hi : 1 ≤ n i) (hij : i ≠ j) :
    ∑ k : Fin M, shiftVec n i j k = N := by
  have h1 : ∑ k : Fin M, Function.update n i (n i - 1) k + 1 = N := by
    have hsub := Finset.add_sum_erase Finset.univ (fun k => Function.update n i (n i - 1) k)
      (Finset.mem_univ i)
    have hsub_n := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
    have hcongr : ∑ k ∈ Finset.univ.erase i, Function.update n i (n i - 1) k =
        ∑ k ∈ Finset.univ.erase i, n k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    simp only [Function.update_self] at hsub
    omega
  have h2 : ∑ k : Fin M, shiftVec n i j k =
      (∑ k : Fin M, Function.update n i (n i - 1) k) + 1 := by
    have hsub := Finset.add_sum_erase Finset.univ (shiftVec n i j) (Finset.mem_univ j)
    have hsub_u := Finset.add_sum_erase Finset.univ (fun k => Function.update n i (n i - 1) k)
      (Finset.mem_univ j)
    have hcongr : ∑ k ∈ Finset.univ.erase j, shiftVec n i j k =
        ∑ k ∈ Finset.univ.erase j, Function.update n i (n i - 1) k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    have hupd : Function.update n i (n i - 1) j = n j := Function.update_of_ne hij.symm _ _
    have h0 : shiftVec n i j j = n j + 1 := Function.update_self _ _ _
    rw [h0, hcongr] at hsub
    rw [hupd] at hsub_u
    omega
  omega

/-- Shift state `n : State M N` by moving one job from `i` to `j` (`i ≠ j`, `1 ≤ n.1 i`). -/
def shiftState {M N : ℕ} (n : State M N) {i j : Fin M} (hi : 1 ≤ n.1 i) (hij : i ≠ j) :
    State M N :=
  ⟨shiftVec n.1 i j, shiftVec_sum n.2 hi hij⟩

private lemma shiftVec_eq_iff {M : ℕ} {m n : Fin M → ℕ} {i j : Fin M}
    (hij : i ≠ j) (hm : 1 ≤ m i) :
    n = shiftVec m i j ↔ 1 ≤ n j ∧ m = shiftVec n j i := by
  constructor
  · rintro rfl
    refine ⟨by simp [shiftVec, Function.update_self], ?_⟩
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [shiftVec, Function.update_of_ne hij.symm]
    · by_cases hki : k = i
      · subst hki; simp [shiftVec, Function.update_of_ne hij]; omega
      · simp [shiftVec, Function.update_of_ne hkj, Function.update_of_ne hki]
  · rintro ⟨hnj, rfl⟩
    ext k
    by_cases hki : k = i
    · subst hki; simp [shiftVec, Function.update_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj; simp [shiftVec, Function.update_of_ne hij.symm]; omega
      · simp [shiftVec, Function.update_of_ne hki, Function.update_of_ne hkj]

/-- Unnormalized product-form weight `∏ i, (e i / μ i) ^ (n i)`. -/
noncomputable def weight {M : ℕ} (net : Network M) (n : Fin M → ℕ) : ℝ :=
  ∏ i : Fin M, (net.e i / net.μ i) ^ n i

lemma weight_pos {M : ℕ} (net : Network M) (n : Fin M → ℕ) : 0 < weight net n :=
  Finset.prod_induction (fun i => (net.e i / net.μ i) ^ n i) (fun x => 0 < x)
    (fun _ _ ha hb => mul_pos ha hb) one_pos
    fun i _ => pow_pos (div_pos (net.e_pos i) (net.μ_pos i)) _

/-- Normalizing constant `G(N) = ∑ n : State M N, weight net n.1`. -/
noncomputable def normConst {M : ℕ} (net : Network M) (N : ℕ) : ℝ :=
  ∑ n : State M N, weight net n.1

lemma normConst_pos {M : ℕ} (hM : 1 ≤ M) (net : Network M) (N : ℕ) :
    0 < normConst net N := by
  let i0 : Fin M := ⟨0, hM⟩
  let n0 : State M N := ⟨fun i => if i = i0 then N else 0, by simp⟩
  exact Finset.sum_pos' (fun n _ => (weight_pos net n.1).le)
    ⟨n0, Finset.mem_univ n0, weight_pos net n0.1⟩

/-- Normalized Gordon-Newell product-form distribution `π(n) = G(N)⁻¹ * weight net n.1`. -/
noncomputable def productDist {M : ℕ} (net : Network M) {N : ℕ} (n : State M N) : ℝ :=
  (normConst net N)⁻¹ * weight net n.1

lemma productDist_pos {M : ℕ} (hM : 1 ≤ M) (net : Network M) {N : ℕ} (n : State M N) :
    0 < productDist net n :=
  mul_pos (inv_pos.mpr (normConst_pos hM net N)) (weight_pos net n.1)

lemma productDist_sum_one {M : ℕ} (hM : 1 ≤ M) (net : Network M) (N : ℕ) :
    ∑ n : State M N, productDist net n = 1 := by
  unfold productDist
  rw [← Finset.mul_sum, show ∑ n : State M N, weight net n.1 = normConst net N from rfl,
    inv_mul_cancel₀ (normConst_pos hM net N).ne']

private lemma weight_shiftVec {M : ℕ} (net : Network M) {n : Fin M → ℕ}
    {i j : Fin M} (hi : 1 ≤ n i) (hij : i ≠ j) :
    weight net (shiftVec n i j) = weight net n * (net.μ i / net.e i) * (net.e j / net.μ j) := by
  unfold weight
  have h1 : ∀ k ∈ (Finset.univ.erase i).erase j,
      (net.e k / net.μ k) ^ shiftVec n i j k = (net.e k / net.μ k) ^ n k := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [shiftVec, Function.update_of_ne hkj, Function.update_of_ne hki]
  have hj_mem : j ∈ Finset.univ := Finset.mem_univ j
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hL : ∏ k : Fin M, (net.e k / net.μ k) ^ shiftVec n i j k =
      (net.e j / net.μ j) ^ (n j + 1) * (net.e i / net.μ i) ^ (n i - 1) *
        ∏ k ∈ (Finset.univ.erase j).erase i, (net.e k / net.μ k) ^ shiftVec n i j k := by
    rw [← Finset.mul_prod_erase Finset.univ _ hj_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem]
    simp only [shiftVec, Function.update_self, Function.update_of_ne hij]
    ring
  have hR : ∏ k : Fin M, (net.e k / net.μ k) ^ n k =
      (net.e j / net.μ j) ^ n j * (net.e i / net.μ i) ^ n i *
        ∏ k ∈ (Finset.univ.erase j).erase i, (net.e k / net.μ k) ^ n k := by
    rw [← Finset.mul_prod_erase Finset.univ _ hj_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem]
    ring
  have hprod_eq : ∏ k ∈ (Finset.univ.erase j).erase i, (net.e k / net.μ k) ^ shiftVec n i j k =
      ∏ k ∈ (Finset.univ.erase j).erase i, (net.e k / net.μ k) ^ n k := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Finset.erase_right_comm] at hk
    exact h1 k hk
  rw [hL, hR, hprod_eq]
  have hni : n i = (n i - 1) + 1 := by omega
  have he_i : net.e i ≠ 0 := (net.e_pos i).ne'
  have hμ_i : net.μ i ≠ 0 := (net.μ_pos i).ne'
  have he_j : net.e j ≠ 0 := (net.e_pos j).ne'
  have hμ_j : net.μ j ≠ 0 := (net.μ_pos j).ne'
  conv_rhs => rw [hni]
  rw [pow_succ, pow_succ]
  field_simp

/-- Off-diagonal CTMC transition rate from state `m` to state `n` (`0` if `m = n`). -/
noncomputable def rate {M N : ℕ} (net : Network M) (m n : State M N) : ℝ :=
  if m = n then 0 else
    ∑ i : Fin M, ∑ j : Fin M,
      if i ≠ j ∧ 1 ≤ m.1 i ∧ n.1 = shiftVec m.1 i j then net.μ i * net.P i j else 0

/-- CTMC generator matrix `Q(m, n)`: off-diagonal `rate net m n`, diagonal `-∑ k, rate net m k`. -/
noncomputable def generator {M N : ℕ} (net : Network M) (m n : State M N) : ℝ :=
  if m = n then -(∑ k : State M N, rate net m k) else rate net m n

private lemma rate_sum_out {M N : ℕ} (net : Network M) (n : State M N) :
    ∑ m : State M N, rate net n m =
      ∑ i : Fin M, if 1 ≤ n.1 i then
        ∑ j : Fin M, if i ≠ j then net.μ i * net.P i j else 0 else 0 := by
  have h1 : ∀ m : State M N, rate net n m =
      ∑ i : Fin M, ∑ j : Fin M,
        if i ≠ j ∧ 1 ≤ n.1 i ∧ m.1 = shiftVec n.1 i j then net.μ i * net.P i j else 0 := by
    intro m
    unfold rate
    split_ifs with hmn
    · subst hmn
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hc
      · rcases hc with ⟨hij, hi, heq⟩
        have hval := congrFun heq i
        simp only [shiftVec, Function.update_of_ne hij, Function.update_self] at hval
        omega
      · rfl
    · rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  split_ifs with hi
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · let m0 : State M N := shiftState n hi hij
      have hm0 : m0.1 = shiftVec n.1 i j := rfl
      rw [Finset.sum_eq_single m0]
      · simp [hm0, hij, hi]
      · intro m _ hm_ne
        have hne : m.1 ≠ shiftVec n.1 i j := fun h => hm_ne (Subtype.ext (h.trans hm0.symm))
        simp [hne]
      · intro hm0_mem; exact absurd (Finset.mem_univ m0) hm0_mem
    · refine Finset.sum_eq_zero fun m _ => ?_
      simp [hij]
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ?_
    simp [hi]

private lemma rate_incoming_node {M N : ℕ} (net : Network M) (n : State M N) (i : Fin M) :
    (∑ m : State M N, if m ≠ n then
        ∑ j : Fin M, if j ≠ i ∧ 1 ≤ m.1 j ∧ n.1 = shiftVec m.1 j i then
          productDist net m * (net.μ j * net.P j i) else 0
      else 0) =
    if 1 ≤ n.1 i then
      productDist net n * ∑ j : Fin M, if i ≠ j then net.μ i * net.P i j else 0
    else 0 := by
  have hswap : (∑ m : State M N, if m ≠ n then
        ∑ j : Fin M, if j ≠ i ∧ 1 ≤ m.1 j ∧ n.1 = shiftVec m.1 j i then
          productDist net m * (net.μ j * net.P j i) else 0
      else 0) =
      ∑ j : Fin M, ∑ m : State M N,
        if m ≠ n ∧ j ≠ i ∧ 1 ≤ m.1 j ∧ n.1 = shiftVec m.1 j i then
          productDist net m * (net.μ j * net.P j i) else 0 := by
    have h1 : ∀ m : State M N, (if m ≠ n then
          ∑ j : Fin M, if j ≠ i ∧ 1 ≤ m.1 j ∧ n.1 = shiftVec m.1 j i then
            productDist net m * (net.μ j * net.P j i) else 0
        else 0) =
        ∑ j : Fin M, if m ≠ n ∧ j ≠ i ∧ 1 ≤ m.1 j ∧ n.1 = shiftVec m.1 j i then
          productDist net m * (net.μ j * net.P j i) else 0 := by
      intro m
      split_ifs with hmn
      · simp [hmn]
      · simp [hmn]
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap]
  split_ifs with hni
  · have hterm : ∀ j : Fin M, (∑ m : State M N,
        if m ≠ n ∧ j ≠ i ∧ 1 ≤ m.1 j ∧ n.1 = shiftVec m.1 j i then
          productDist net m * (net.μ j * net.P j i) else 0) =
        if i ≠ j then productDist net n * (net.μ i / net.e i) * (net.e j * net.P j i) else 0 := by
      intro j
      split_ifs with hij
      · let m0 : State M N := shiftState n hni hij
        have hm0_vec : m0.1 = shiftVec n.1 i j := rfl
        have hm0_ne : m0 ≠ n := by
          intro heq
          have hval := congrArg (fun s : State M N => s.1 i) heq
          simp only [m0, shiftState, shiftVec, Function.update_of_ne hij, Function.update_self] at hval
          omega
        have hm0_j : 1 ≤ m0.1 j := by simp [m0, shiftState, shiftVec, Function.update_self]
        have hn_eq : n.1 = shiftVec m0.1 j i :=
          ((shiftVec_eq_iff hij hni).mp hm0_vec).2
        rw [Finset.sum_eq_single m0]
        · simp only [hm0_ne, hij.symm, hm0_j, hn_eq, ne_eq, not_false_eq_true, and_self,
            ↓reduceIte]
          unfold productDist
          rw [hm0_vec, weight_shiftVec net hni hij]
          have he_i : net.e i ≠ 0 := (net.e_pos i).ne'
          have hμ_j : net.μ j ≠ 0 := (net.μ_pos j).ne'
          field_simp
        · intro m _ hm_ne
          have hfalse : ¬ (m ≠ n ∧ j ≠ i ∧ 1 ≤ m.1 j ∧ n.1 = shiftVec m.1 j i) := by
            rintro ⟨_, _, hmj, hnm⟩
            have hm_eq : m.1 = shiftVec n.1 i j := ((shiftVec_eq_iff hij.symm hmj).mp hnm).2
            exact hm_ne (Subtype.ext (hm_eq.trans hm0_vec.symm))
          simp [hfalse]
        · intro hm0_mem; exact absurd (Finset.mem_univ m0) hm0_mem
      · refine Finset.sum_eq_zero fun m _ => ?_
        have hji : ¬ (j ≠ i) := fun h => hij h.symm
        simp [hji]
    simp_rw [hterm]
    have hsum_e : ∑ j : Fin M, (if i ≠ j then net.e j * net.P j i else 0) =
        net.e i * ∑ j : Fin M, (if i ≠ j then net.P i j else 0) := by
      have hL : ∑ j : Fin M, (if i ≠ j then net.e j * net.P j i else 0) =
          (∑ j : Fin M, net.e j * net.P j i) - net.e i * net.P i i := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => net.e j * net.P j i) (Finset.mem_univ i)]
        have hcongr : ∑ j ∈ Finset.univ.erase i, net.e j * net.P j i =
            ∑ j : Fin M, (if i ≠ j then net.e j * net.P j i else 0) := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr
          · ext j; simp [Finset.mem_erase, ne_comm]
          · intro _ _; rfl
        linarith
      have hR : ∑ j : Fin M, (if i ≠ j then net.P i j else 0) = 1 - net.P i i := by
        have hrow := net.P_row_sum i
        rw [← Finset.add_sum_erase Finset.univ (fun j => net.P i j) (Finset.mem_univ i)] at hrow
        have hcongr : ∑ j ∈ Finset.univ.erase i, net.P i j =
            ∑ j : Fin M, (if i ≠ j then net.P i j else 0) := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr
          · ext j; simp [Finset.mem_erase, ne_comm]
          · intro _ _; rfl
        linarith
      rw [hL, net.traffic_eq i, hR]
      ring
    have he_i : net.e i ≠ 0 := (net.e_pos i).ne'
    calc ∑ j : Fin M, (if i ≠ j then productDist net n * (net.μ i / net.e i) * (net.e j * net.P j i) else 0)
        = productDist net n * (net.μ i / net.e i) *
            ∑ j : Fin M, (if i ≠ j then net.e j * net.P j i else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
      _ = productDist net n * (net.μ i / net.e i) *
            (net.e i * ∑ j : Fin M, (if i ≠ j then net.P i j else 0)) := by rw [hsum_e]
      _ = productDist net n * ∑ j : Fin M, (if i ≠ j then net.μ i * net.P i j else 0) := by
            conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · field_simp
            · ring
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hc
    · rcases hc with ⟨_, hji, _, hnm⟩
      have hval := congrFun hnm i
      simp only [shiftVec, Function.update_self] at hval
      omega
    · rfl

/-- **Gordon-Newell Local Balance**:
For every state `n` and every node `i`, the probability flux into state `n` via arrivals at
node `i` equals the probability flux out of state `n` via departures from node `i`. -/
theorem gordon_newell_local_balance {M N : ℕ} (net : Network M) (n : State M N) (i : Fin M) :
    (∑ m : State M N, if m ≠ n then
        ∑ j : Fin M, if j ≠ i ∧ 1 ≤ m.1 j ∧ n.1 = shiftVec m.1 j i then
          productDist net m * (net.μ j * net.P j i) else 0
      else 0) =
    if 1 ≤ n.1 i then
      productDist net n * ∑ j : Fin M, if i ≠ j then net.μ i * net.P i j else 0
    else 0 :=
  rate_incoming_node net n i

/-- **Gordon-Newell Global Balance Theorem**:
The product-form distribution `π = productDist net` satisfies the global balance equations
`∑ m, π(m) * rate(m, n) = π(n) * ∑ m, rate(n, m)` for every state `n : State M N`. -/
theorem gordon_newell_global_balance {M N : ℕ} (net : Network M) (n : State M N) :
    ∑ m : State M N, productDist net m * rate net m n =
      productDist net n * ∑ m : State M N, rate net n m := by
  have hL : ∑ m : State M N, productDist net m * rate net m n =
      ∑ i : Fin M, ∑ m : State M N, if m ≠ n then
        ∑ j : Fin M, if j ≠ i ∧ 1 ≤ m.1 j ∧ n.1 = shiftVec m.1 j i then
          productDist net m * (net.μ j * net.P j i) else 0
      else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold rate
    by_cases hmn : m = n
    · simp [hmn]
    · simp only [hmn, ↓reduceIte, ne_eq, not_false_eq_true, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
  rw [hL, rate_sum_out]
  simp_rw [rate_incoming_node]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- **Stationarity of the CTMC Generator**:
`∑ m, π(m) * Q(m, n) = 0` for every state `n : State M N`. -/
theorem gordon_newell_generator_zero {M N : ℕ} (net : Network M) (n : State M N) :
    ∑ m : State M N, productDist net m * generator net m n = 0 := by
  have hsplit : ∀ m : State M N,
      productDist net m * generator net m n =
        productDist net m * rate net m n -
          (if m = n then productDist net n * ∑ k : State M N, rate net n k else 0) := by
    intro m
    unfold generator rate
    split_ifs with hmn
    · subst hmn; ring
    · ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [ite_true]
  rw [gordon_newell_global_balance, sub_self]

end GordonNewell
