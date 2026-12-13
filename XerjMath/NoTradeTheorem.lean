module

public import Mathlib

/-!
# The Milgrom-Stokey No-Trade Theorem

This file formalizes the **Milgrom-Stokey No-Trade Theorem** on a finite state space `Ω`:
given a strictly positive common prior `p : Ω → ℝ`, finitely many agents `i : Fin n` with
concave (or strictly concave) utility functions `u i : ℝ → ℝ`, an ex-ante Pareto-efficient
initial endowment `e : Fin n → Ω → ℝ`, and information partitions `Π : Fin n → Ω → Finset Ω`,
any feasible state-contingent net trade `t : Fin n → Ω → ℝ` that is interim individually
rational on a common-knowledge event `E` cannot strictly improve any agent's expected utility
on `E`, and under strict concavity must be identically zero (`t i ω = 0`) on `E`.
-/

@[expose] public section

namespace NoTradeTheorem

/-- An information partition `P : Ω → Finset Ω`: each state lies in its own cell, and
any state in a cell has the same cell. -/
def IsPartition {Ω : Type*} (P : Ω → Finset Ω) : Prop :=
  (∀ ω, ω ∈ P ω) ∧ ∀ ω ω', ω' ∈ P ω → P ω' = P ω

/-- An event `E : Finset Ω` is **common knowledge** (self-evident to every agent) if
whenever `ω ∈ E`, every agent's information cell `P i ω` is contained in `E`. -/
def IsCommonKnowledge {Ω : Type*} {n : ℕ} (P : Fin n → Ω → Finset Ω) (E : Finset Ω) : Prop :=
  ∀ i : Fin n, ∀ ω ∈ E, P i ω ⊆ E

/-- An allocation `e : Fin n → Ω → ℝ` is **ex-ante Pareto-efficient** with respect to prior `p`
and utilities `u` if no feasible allocation `x` (`∀ ω, ∑ i, x i ω = ∑ i, e i ω`) makes every
agent at least as well off ex-ante and at least one agent strictly better off. -/
def IsParetoEfficient {Ω : Type*} [Fintype Ω] {n : ℕ} (p : Ω → ℝ) (u : Fin n → ℝ → ℝ)
    (e : Fin n → Ω → ℝ) : Prop :=
  ∀ x : Fin n → Ω → ℝ, (∀ ω, ∑ i, x i ω = ∑ i, e i ω) →
    (∀ i, ∑ ω, p ω * u i (e i ω) ≤ ∑ ω, p ω * u i (x i ω)) →
    ∀ i, ∑ ω, p ω * u i (x i ω) = ∑ ω, p ω * u i (e i ω)

/-- Conditional expected utility of `x : Ω → ℝ` given information cell `C : Finset Ω`
under prior `p : Ω → ℝ`. -/
noncomputable def condExpUtil {Ω : Type*} (p : Ω → ℝ) (u : ℝ → ℝ) (x : Ω → ℝ)
    (C : Finset Ω) : ℝ :=
  (∑ ω ∈ C, p ω * u (x ω)) / ∑ ω ∈ C, p ω

private lemma sum_over_commonKnowledge {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Ω → Finset Ω} (hP : IsPartition P) {E : Finset Ω}
    (hE : ∀ ω ∈ E, P ω ⊆ E) (g : Ω → ℝ) :
    ∑ ω ∈ E, g ω = ∑ C ∈ E.image P, ∑ ω ∈ C, g ω := by
  have h_eq : E = (E.image P).biUnion id := by
    ext ω
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hω
      exact ⟨P ω, ⟨ω, hω, rfl⟩, hP.1 ω⟩
    · rintro ⟨C, ⟨ω', hω', rfl⟩, hω⟩
      exact hE ω' hω' hω
  have h_disj : (E.image P : Set (Finset Ω)).PairwiseDisjoint id := by
    intro C₁ hC1 C₂ hC2 hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hC1 hC2
    obtain ⟨ω₁, _, rfl⟩ := hC1
    obtain ⟨ω₂, _, rfl⟩ := hC2
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro ω h1 h2
    have heq1 := hP.2 ω₁ ω h1
    have heq2 := hP.2 ω₂ ω h2
    exact hne (heq1.symm.trans heq2)
  conv_lhs => rw [h_eq]
  exact Finset.sum_biUnion h_disj

/-- **Milgrom-Stokey No-Trade Theorem (general concave utilities)**:
If `e` is ex-ante Pareto-efficient and `t` is a feasible net trade (`∀ ω, ∑ i, t i ω = 0`)
that is interim individually rational for every agent on a common-knowledge event `E`, then
every agent's interim expected utility on `E` is unchanged (no agent strictly gains), and
in particular no agent can strictly gain ex-ante on `E`. -/
theorem no_trade_interim_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω)
    {u : Fin n → ℝ → ℝ} {e t : Fin n → Ω → ℝ}
    (h_eff : IsParetoEfficient p u e)
    {P : Fin n → Ω → Finset Ω} (hP : ∀ i, IsPartition (P i))
    {E : Finset Ω} (hE : IsCommonKnowledge P E)
    (ht_feas : ∀ ω, ∑ i, t i ω = 0)
    (ht_ir : ∀ i, ∀ ω ∈ E,
      condExpUtil p (u i) (e i) (P i ω) ≤ condExpUtil p (u i) (fun ω' => e i ω' + t i ω') (P i ω)) :
    ∀ i, ∀ ω ∈ E,
      condExpUtil p (u i) (fun ω' => e i ω' + t i ω') (P i ω) = condExpUtil p (u i) (e i) (P i ω) := by
  let t' : Fin n → Ω → ℝ := fun i ω => if ω ∈ E then t i ω else 0
  let x : Fin n → Ω → ℝ := fun i ω => e i ω + t' i ω
  have hx_feas : ∀ ω, ∑ i, x i ω = ∑ i, e i ω := by
    intro ω
    simp only [x, Finset.sum_add_distrib]
    have h_t' : ∑ i, t' i ω = 0 := by
      by_cases hω : ω ∈ E
      · simp [t', hω, ht_feas ω]
      · simp [t', hω]
    rw [h_t', add_zero]
  have h_cell_le : ∀ i, ∀ ω ∈ E,
      ∑ ω' ∈ P i ω, p ω' * u i (e i ω') ≤
        ∑ ω' ∈ P i ω, p ω' * u i (e i ω' + t i ω') := by
    intro i ω hω
    have h_pos : 0 < ∑ ω' ∈ P i ω, p ω' :=
      Finset.sum_pos (fun ω' _ => hp ω') ⟨ω, (hP i).1 ω⟩
    have h_ir := ht_ir i ω hω
    simpa only [condExpUtil, div_le_div_iff_of_pos_right h_pos] using h_ir
  have h_E_le : ∀ i,
      ∑ ω ∈ E, p ω * u i (e i ω) ≤ ∑ ω ∈ E, p ω * u i (e i ω + t i ω) := by
    intro i
    rw [sum_over_commonKnowledge (hP i) (hE i), sum_over_commonKnowledge (hP i) (hE i)]
    refine Finset.sum_le_sum fun C hC => ?_
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hC
    exact h_cell_le i ω hω
  have h_ex_ante_le : ∀ i, ∑ ω, p ω * u i (e i ω) ≤ ∑ ω, p ω * u i (x i ω) := by
    intro i
    have h_split1 : ∑ ω, p ω * u i (e i ω) =
        ∑ ω ∈ E, p ω * u i (e i ω) + ∑ ω ∈ Finset.univ \ E, p ω * u i (e i ω) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ E), add_comm]
    have h_split2 : ∑ ω, p ω * u i (x i ω) =
        ∑ ω ∈ E, p ω * u i (e i ω + t i ω) + ∑ ω ∈ Finset.univ \ E, p ω * u i (e i ω) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ E), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun ω hω => ?_
        simp [x, t', hω]
      · refine Finset.sum_congr rfl fun ω hω => ?_
        have hωE : ω ∉ E := (Finset.mem_sdiff.mp hω).2
        simp [x, t', hωE]
    rw [h_split1, h_split2]
    exact add_le_add_left (h_E_le i) _
  have h_ex_ante_eq := h_eff x hx_feas h_ex_ante_le
  intro i ω hω
  have h_E_eq : ∑ ω' ∈ E, p ω' * u i (e i ω' + t i ω') = ∑ ω' ∈ E, p ω' * u i (e i ω') := by
    have h_split1 : ∑ ω', p ω' * u i (e i ω') =
        ∑ ω' ∈ E, p ω' * u i (e i ω') + ∑ ω' ∈ Finset.univ \ E, p ω' * u i (e i ω') := by
      rw [← Finset.sum_sdiff (Finset.subset_univ E), add_comm]
    have h_split2 : ∑ ω', p ω' * u i (x i ω') =
        ∑ ω' ∈ E, p ω' * u i (e i ω' + t i ω') + ∑ ω' ∈ Finset.univ \ E, p ω' * u i (e i ω') := by
      rw [← Finset.sum_sdiff (Finset.subset_univ E), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun ω' hω' => ?_
        simp [x, t', hω']
      · refine Finset.sum_congr rfl fun ω' hω' => ?_
        have hω'E : ω' ∉ E := (Finset.mem_sdiff.mp hω').2
        simp [x, t', hω'E]
    have h_eq := h_ex_ante_eq i
    rw [h_split1, h_split2] at h_eq
    exact add_right_cancel h_eq
  rw [sum_over_commonKnowledge (hP i) (hE i), sum_over_commonKnowledge (hP i) (hE i)] at h_E_eq
  have h_cell_eq : ∑ ω' ∈ P i ω, p ω' * u i (e i ω' + t i ω') =
      ∑ ω' ∈ P i ω, p ω' * u i (e i ω') := by
    by_contra h_ne
    have h_lt : ∑ ω' ∈ P i ω, p ω' * u i (e i ω') <
        ∑ ω' ∈ P i ω, p ω' * u i (e i ω' + t i ω') :=
      lt_of_le_of_ne (h_cell_le i ω hω) (Ne.symm h_ne)
    have h_sum_lt : ∑ C ∈ E.image (P i), ∑ ω' ∈ C, p ω' * u i (e i ω') <
        ∑ C ∈ E.image (P i), ∑ ω' ∈ C, p ω' * u i (e i ω' + t i ω') := by
      refine Finset.sum_lt_sum ?_ ⟨P i ω, Finset.mem_image_of_mem _ hω, h_lt⟩
      intro C hC
      obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.mp hC
      exact h_cell_le i ω' hω'
    linarith
  simp only [condExpUtil, h_cell_eq]

/-- **Milgrom-Stokey No-Trade Theorem (strictly concave utilities)**:
Under the hypotheses of `no_trade_interim_eq`, if every agent's utility `u i` is strictly
concave on `ℝ`, then no trade occurs on the common-knowledge event `E`: `t i ω = 0` for all
`i` and all `ω ∈ E`. -/
theorem no_trade_theorem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω)
    {u : Fin n → ℝ → ℝ} (hu : ∀ i, StrictConcaveOn ℝ Set.univ (u i))
    {e t : Fin n → Ω → ℝ}
    (h_eff : IsParetoEfficient p u e)
    {P : Fin n → Ω → Finset Ω} (hP : ∀ i, IsPartition (P i))
    {E : Finset Ω} (hE : IsCommonKnowledge P E)
    (ht_feas : ∀ ω, ∑ i, t i ω = 0)
    (ht_ir : ∀ i, ∀ ω ∈ E,
      condExpUtil p (u i) (e i) (P i ω) ≤ condExpUtil p (u i) (fun ω' => e i ω' + t i ω') (P i ω)) :
    ∀ i, ∀ ω ∈ E, t i ω = 0 := by
  have h_interim_eq := no_trade_interim_eq hp h_eff hP hE ht_feas ht_ir
  let t' : Fin n → Ω → ℝ := fun i ω => if ω ∈ E then t i ω else 0
  let m : Fin n → Ω → ℝ := fun i ω => (1 / 2 : ℝ) * e i ω + (1 / 2 : ℝ) * (e i ω + t' i ω)
  have hm_feas : ∀ ω, ∑ i, m i ω = ∑ i, e i ω := by
    intro ω
    have h_t' : ∑ i, t' i ω = 0 := by
      by_cases hω : ω ∈ E
      · simp [t', hω, ht_feas ω]
      · simp [t', hω]
    have hm_eq : ∀ i, m i ω = e i ω + (1 / 2 : ℝ) * t' i ω := fun i => by simp [m]; ring
    simp_rw [hm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, h_t', mul_zero, add_zero]
  have h_pt_ge : ∀ i ω,
      (1 / 2 : ℝ) * u i (e i ω) + (1 / 2 : ℝ) * u i (e i ω + t' i ω) ≤ u i (m i ω) := by
    intro i ω
    have h_conc := (hu i).concaveOn
    simpa [m, smul_eq_mul] using h_conc.2 (Set.mem_univ (e i ω))
      (Set.mem_univ (e i ω + t' i ω)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h_E_eq : ∀ i, ∑ ω ∈ E, p ω * u i (e i ω + t i ω) = ∑ ω ∈ E, p ω * u i (e i ω) := by
    intro i
    rw [sum_over_commonKnowledge (hP i) (hE i), sum_over_commonKnowledge (hP i) (hE i)]
    refine Finset.sum_congr rfl fun C hC => ?_
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hC
    have h_pos : (∑ ω' ∈ P i ω, p ω') ≠ 0 :=
      (Finset.sum_pos (fun ω' _ => hp ω') ⟨ω, (hP i).1 ω⟩).ne'
    have h_eq := h_interim_eq i ω hω
    simpa only [condExpUtil, div_left_inj₀ h_pos] using h_eq
  have h_ex_ante_eq_t' : ∀ i, ∑ ω, p ω * u i (e i ω + t' i ω) = ∑ ω, p ω * u i (e i ω) := by
    intro i
    have h_split1 : ∑ ω, p ω * u i (e i ω) =
        ∑ ω ∈ E, p ω * u i (e i ω) + ∑ ω ∈ Finset.univ \ E, p ω * u i (e i ω) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ E), add_comm]
    have h_split2 : ∑ ω, p ω * u i (e i ω + t' i ω) =
        ∑ ω ∈ E, p ω * u i (e i ω + t i ω) + ∑ ω ∈ Finset.univ \ E, p ω * u i (e i ω) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ E), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun ω hω => ?_
        simp [t', hω]
      · refine Finset.sum_congr rfl fun ω hω => ?_
        have hωE : ω ∉ E := (Finset.mem_sdiff.mp hω).2
        simp [t', hωE]
    rw [h_split1, h_split2, h_E_eq i]
  have hm_ge : ∀ i, ∑ ω, p ω * u i (e i ω) ≤ ∑ ω, p ω * u i (m i ω) := by
    intro i
    calc
      ∑ ω, p ω * u i (e i ω)
          = (1 / 2 : ℝ) * ∑ ω, p ω * u i (e i ω) +
              (1 / 2 : ℝ) * ∑ ω, p ω * u i (e i ω + t' i ω) := by
            rw [h_ex_ante_eq_t' i]; ring
      _ = ∑ ω, p ω * ((1 / 2 : ℝ) * u i (e i ω) + (1 / 2 : ℝ) * u i (e i ω + t' i ω)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ω _ => ?_
            ring
      _ ≤ ∑ ω, p ω * u i (m i ω) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            exact mul_le_mul_of_nonneg_left (h_pt_ge i ω) (hp ω).le
  have hm_eq := h_eff m hm_feas hm_ge
  intro i ω hω
  by_contra ht_ne
  have h_ne_pt : e i ω ≠ e i ω + t' i ω := by
    intro h_eq
    apply ht_ne
    have : t' i ω = 0 := by linarith
    simpa [t', hω] using this
  have h_strict : (1 / 2 : ℝ) * u i (e i ω) + (1 / 2 : ℝ) * u i (e i ω + t' i ω) < u i (m i ω) := by
    simpa [m, smul_eq_mul] using (hu i).2 (Set.mem_univ (e i ω))
      (Set.mem_univ (e i ω + t' i ω)) h_ne_pt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h_sum_lt : ∑ ω', p ω' * ((1 / 2 : ℝ) * u i (e i ω') + (1 / 2 : ℝ) * u i (e i ω' + t' i ω')) <
      ∑ ω', p ω' * u i (m i ω') := by
    refine Finset.sum_lt_sum (fun ω' _ => mul_le_mul_of_nonneg_left (h_pt_ge i ω') (hp ω').le)
      ⟨ω, Finset.mem_univ ω, mul_lt_mul_of_pos_left h_strict (hp ω)⟩
  have h_lhs_eq : ∑ ω', p ω' * ((1 / 2 : ℝ) * u i (e i ω') + (1 / 2 : ℝ) * u i (e i ω' + t' i ω')) =
      ∑ ω', p ω' * u i (e i ω') := by
    calc
      ∑ ω', p ω' * ((1 / 2 : ℝ) * u i (e i ω') + (1 / 2 : ℝ) * u i (e i ω' + t' i ω'))
          = (1 / 2 : ℝ) * ∑ ω', p ω' * u i (e i ω') +
              (1 / 2 : ℝ) * ∑ ω', p ω' * u i (e i ω' + t' i ω') := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ω' _ => ?_
            ring
      _ = ∑ ω', p ω' * u i (e i ω') := by rw [h_ex_ante_eq_t' i]; ring
  rw [h_lhs_eq, hm_eq i] at h_sum_lt
  exact lt_irrefl _ h_sum_lt

end NoTradeTheorem
