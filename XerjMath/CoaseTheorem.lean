module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coase Theorem

This file formalizes the **Coase theorem** (`Q1050037`) in law and economics for `n ≥ 1`
agents with quasilinear utilities `u_i(x, t_i) = v_i(x) + t_i` over an action/externality
space `X` and zero-sum monetary transfers `∑ i, t_i = 0`.

## Main Results

* `CoaseTheorem.coase_pareto_iff_max_surplus`: an outcome `(x*, t*)` is Pareto efficient if
  and only if `x*` maximizes total social surplus `∑ i, v_i(x)` (independent of initial
  property-right entitlements `x₀`).
* `CoaseTheorem.coase_mutually_beneficial_transfers`: for any initial entitlement `x₀` and any
  surplus-maximizing `x*`, there exist balanced (`∑ t_i = 0`), individually rational
  (`v_i(x*) + t_i ≥ v_i(x₀)`) transfers moving from `x₀` to `x*`.
* `CoaseTheorem.coase_core_invariant`: every individually rational, Pareto-efficient (bargaining
  core) outcome achieves a surplus-maximizing real action `x*`, invariant to `x₀`.
* `CoaseTheorem.coase_nash_bargaining`: the equal-split surplus transfer maximizes the Nash
  bargaining product `∏ i, (u_i(o) - v_i(x₀))` over all individually rational outcomes (by
  AM-GM) and selects a surplus-maximizing `x*`.
* `CoaseTheorem.coase_two_agent`: explicit two-agent specialization with single transfer `t : ℝ`.
-/

public section

namespace CoaseTheorem

/-- A balanced outcome `(x, t)` for `n` agents over action space `X`: an action `x : X` and
monetary transfers `t : Fin n → ℝ` summing to `0`. -/
structure Outcome (X : Type*) (n : ℕ) where
  x : X
  t : Fin n → ℝ
  balanced : ∑ i : Fin n, t i = 0

/-- Quasilinear utility of agent `i` at outcome `o`: `v i o.x + o.t i`. -/
def utility {X : Type*} {n : ℕ} (v : Fin n → X → ℝ) (o : Outcome X n) (i : Fin n) : ℝ :=
  v i o.x + o.t i

/-- Total social surplus at action `x`: `∑ i, v i x`. -/
def totalSurplus {X : Type*} {n : ℕ} (v : Fin n → X → ℝ) (x : X) : ℝ :=
  ∑ i : Fin n, v i x

/-- `x` maximizes total social surplus. -/
def MaximizesSurplus {X : Type*} {n : ℕ} (v : Fin n → X → ℝ) (x : X) : Prop :=
  ∀ y : X, totalSurplus v y ≤ totalSurplus v x

/-- `o` is Pareto efficient if no balanced outcome makes every agent at least as well off and
at least one agent strictly better off. -/
def IsParetoEfficient {X : Type*} {n : ℕ} (v : Fin n → X → ℝ) (o : Outcome X n) : Prop :=
  ¬ ∃ o' : Outcome X n,
    (∀ i : Fin n, utility v o i ≤ utility v o' i) ∧
    (∃ i : Fin n, utility v o i < utility v o' i)

/-- `o` is individually rational relative to initial entitlement `x₀` if every agent gets at
least `v i x₀`. -/
def IsIndividuallyRational {X : Type*} {n : ℕ} (v : Fin n → X → ℝ) (x₀ : X)
    (o : Outcome X n) : Prop :=
  ∀ i : Fin n, v i x₀ ≤ utility v o i

/-- `o` is in the bargaining core relative to `x₀` if it is individually rational and Pareto
efficient. -/
def InBargainingCore {X : Type*} {n : ℕ} (v : Fin n → X → ℝ) (x₀ : X)
    (o : Outcome X n) : Prop :=
  IsIndividuallyRational v x₀ o ∧ IsParetoEfficient v o

lemma sum_utility {X : Type*} {n : ℕ} (v : Fin n → X → ℝ) (o : Outcome X n) :
    ∑ i : Fin n, utility v o i = totalSurplus v o.x := by
  unfold utility totalSurplus
  rw [Finset.sum_add_distrib, o.balanced, add_zero]

/-- **Coase Theorem (Part 1: Efficiency Equivalence / Invariance)**:
For `n ≥ 1` agents with quasilinear utilities, a balanced outcome `o` is Pareto efficient if
and only if `o.x` maximizes total social surplus `∑ i, v i x`. -/
theorem coase_pareto_iff_max_surplus {X : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → X → ℝ) (o : Outcome X n) :
    IsParetoEfficient v o ↔ MaximizesSurplus v o.x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro hpareto y
    by_contra hlt
    have hgt : totalSurplus v o.x < totalSurplus v y := not_le.mp hlt
    let Δ : ℝ := totalSurplus v y - totalSurplus v o.x
    have hΔ : 0 < Δ := sub_pos.mpr hgt
    let t' : Fin n → ℝ := fun i => o.t i + (v i o.x - v i y) + Δ / (n : ℝ)
    have ht'_bal : ∑ i : Fin n, t' i = 0 := by
      dsimp only [t']
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [o.balanced, zero_add]
      have hΔ_def : Δ = ∑ i : Fin n, v i y - ∑ i : Fin n, v i o.x := rfl
      rw [mul_div_cancel₀ _ hn_pos.ne', hΔ_def]
      ring
    let o' : Outcome X n := ⟨y, t', ht'_bal⟩
    apply hpareto
    refine ⟨o', fun i => ?_, ⟨⟨0, hn⟩, ?_⟩⟩
    · dsimp only [utility, o', t']
      linarith [div_pos hΔ hn_pos]
    · dsimp only [utility, o', t']
      linarith [div_pos hΔ hn_pos]
  · rintro hmax ⟨o', hle, i0, hlt⟩
    have hsum_lt : ∑ i : Fin n, utility v o i < ∑ i : Fin n, utility v o' i :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨i0, Finset.mem_univ i0, hlt⟩
    rw [sum_utility, sum_utility] at hsum_lt
    exact absurd (hmax o'.x) (not_le.mpr hsum_lt)

/-- **Coase Theorem (Part 2: Mutually Beneficial Transfers)**:
Given any initial entitlement `x₀` and any surplus-maximizing action `x*`, there exist
balanced, individually rational transfers `t*` moving the outcome from `x₀` to `x*`
(strictly improving every agent whenever `totalSurplus v x₀ < totalSurplus v x*`). -/
theorem coase_mutually_beneficial_transfers {X : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → X → ℝ) (x₀ xStar : X) (hmax : MaximizesSurplus v xStar) :
    ∃ o : Outcome X n,
      o.x = xStar ∧
      IsIndividuallyRational v x₀ o ∧
      IsParetoEfficient v o ∧
      (totalSurplus v x₀ < totalSurplus v xStar → ∀ i : Fin n, v i x₀ < utility v o i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let Δ : ℝ := totalSurplus v xStar - totalSurplus v x₀
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hmax x₀)
  let tStar : Fin n → ℝ := fun i => (v i x₀ - v i xStar) + Δ / (n : ℝ)
  have ht_bal : ∑ i : Fin n, tStar i = 0 := by
    dsimp only [tStar]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hΔ_def : Δ = ∑ i : Fin n, v i xStar - ∑ i : Fin n, v i x₀ := rfl
    rw [mul_div_cancel₀ _ hn_pos.ne', hΔ_def]
    ring
  let o : Outcome X n := ⟨xStar, tStar, ht_bal⟩
  refine ⟨o, rfl, fun i => ?_, (coase_pareto_iff_max_surplus hn v o).mpr hmax, fun hstrict i => ?_⟩
  · dsimp only [utility, o, tStar]
    linarith [div_nonneg hΔ hn_pos.le]
  · dsimp only [utility, o, tStar]
    have hΔ_pos : 0 < Δ := sub_pos.mpr hstrict
    linarith [div_pos hΔ_pos hn_pos]

/-- **Coase Theorem (Part 3: Bargaining Core Invariance)**:
Regardless of the initial property-right entitlement `x₀`, every outcome in the bargaining
core implements a social-surplus-maximizing action `o.x`. -/
theorem coase_core_invariant {X : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → X → ℝ) (x₀ : X) {o : Outcome X n} (hcore : InBargainingCore v x₀ o) :
    MaximizesSurplus v o.x :=
  (coase_pareto_iff_max_surplus hn v o).mp hcore.2

/-- **Coase Theorem (Part 4: Nash Bargaining Solution via AM-GM)**:
For any initial entitlement `x₀` and surplus-maximizing `x*`, the equal-split outcome `o*`
maximizes the Nash bargaining product `∏ i, (u_i(o) - v_i(x₀))` over all individually
rational balanced outcomes. -/
theorem coase_nash_bargaining {X : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → X → ℝ) (x₀ xStar : X) (hmax : MaximizesSurplus v xStar) :
    ∃ oStar : Outcome X n,
      oStar.x = xStar ∧
      IsIndividuallyRational v x₀ oStar ∧
      IsParetoEfficient v oStar ∧
      ∀ o : Outcome X n, IsIndividuallyRational v x₀ o →
        ∏ i : Fin n, (utility v o i - v i x₀) ≤ ∏ i : Fin n, (utility v oStar i - v i x₀) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let Δ : ℝ := totalSurplus v xStar - totalSurplus v x₀
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hmax x₀)
  let tStar : Fin n → ℝ := fun i => (v i x₀ - v i xStar) + Δ / (n : ℝ)
  have ht_bal : ∑ i : Fin n, tStar i = 0 := by
    dsimp only [tStar]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hΔ_def : Δ = ∑ i : Fin n, v i xStar - ∑ i : Fin n, v i x₀ := rfl
    rw [mul_div_cancel₀ _ hn_pos.ne', hΔ_def]
    ring
  let oStar : Outcome X n := ⟨xStar, tStar, ht_bal⟩
  refine ⟨oStar, rfl, fun i => ?_, (coase_pareto_iff_max_surplus hn v oStar).mpr hmax,
    fun o ho => ?_⟩
  · dsimp only [utility, oStar, tStar]
    linarith [div_nonneg hΔ hn_pos.le]
  · have hg_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ utility v o i - v i x₀ :=
      fun i _ => sub_nonneg.mpr (ho i)
    have hsum_le : ∑ i : Fin n, (utility v o i - v i x₀) ≤ Δ := by
      rw [Finset.sum_sub_distrib, sum_utility]
      have h1 : totalSurplus v o.x ≤ totalSurplus v xStar := hmax o.x
      have h2 : ∑ i : Fin n, v i x₀ = totalSurplus v x₀ := rfl
      linarith
    have ham_gm : (∏ i ∈ (Finset.univ : Finset (Fin n)), (utility v o i - v i x₀)) ≤
        ((∑ i ∈ (Finset.univ : Finset (Fin n)), (utility v o i - v i x₀)) / (n : ℝ)) ^ n := by
      have hpow := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ => (1 : ℝ) / (n : ℝ)) (fun i => utility v o i - v i x₀)
        (fun _ _ => by positivity)
        (by simp [hn_pos.ne']) hg_nn
      have hL : ∏ i ∈ (Finset.univ : Finset (Fin n)),
            (utility v o i - v i x₀) ^ ((1 : ℝ) / (n : ℝ)) =
          (∏ i ∈ (Finset.univ : Finset (Fin n)), (utility v o i - v i x₀)) ^
            ((1 : ℝ) / (n : ℝ)) := by
        have hprod_rpow : ∀ s : Finset (Fin n),
            (∀ i ∈ s, 0 ≤ utility v o i - v i x₀) →
            ∏ i ∈ s, (utility v o i - v i x₀) ^ ((1 : ℝ) / (n : ℝ)) =
              (∏ i ∈ s, (utility v o i - v i x₀)) ^ ((1 : ℝ) / (n : ℝ)) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)),
              ← Real.mul_rpow (hs a (Finset.mem_insert_self a s))
                (Finset.prod_nonneg fun i hi => hs i (Finset.mem_insert_of_mem hi))]
        exact hprod_rpow Finset.univ hg_nn
      have hR : ∑ i ∈ (Finset.univ : Finset (Fin n)),
            (1 : ℝ) / (n : ℝ) * (utility v o i - v i x₀) =
          (∑ i ∈ (Finset.univ : Finset (Fin n)), (utility v o i - v i x₀)) / (n : ℝ) := by
        rw [← Finset.mul_sum]
        ring
      rw [hL, hR] at hpow
      have hrhs_nn : 0 ≤ (∑ i : Fin n, (utility v o i - v i x₀)) / (n : ℝ) :=
        div_nonneg (Finset.sum_nonneg hg_nn) hn_pos.le
      have hpow_le := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg hg_nn) _) hpow n
      have hprod_nn : 0 ≤ ∏ i : Fin n, (utility v o i - v i x₀) := Finset.prod_nonneg hg_nn
      have hrpow_n : ((∏ i : Fin n, (utility v o i - v i x₀)) ^ ((1 : ℝ) / (n : ℝ))) ^ n =
          ∏ i : Fin n, (utility v o i - v i x₀) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, one_div_mul_cancel hn_pos.ne',
          Real.rpow_one]
      rwa [hrpow_n] at hpow_le
    have hstar_prod : ∏ i : Fin n, (utility v oStar i - v i x₀) = (Δ / (n : ℝ)) ^ n := by
      have hterm : ∀ i : Fin n, utility v oStar i - v i x₀ = Δ / (n : ℝ) := by
        intro i; dsimp only [utility, oStar, tStar]; ring
      simp_rw [hterm, Finset.prod_const, Finset.card_fin]
    have hdiv_le : (∑ i : Fin n, (utility v o i - v i x₀)) / (n : ℝ) ≤ Δ / (n : ℝ) :=
      div_le_div_of_nonneg_right hsum_le hn_pos.le
    have hrhs_nn : 0 ≤ (∑ i : Fin n, (utility v o i - v i x₀)) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg hg_nn) hn_pos.le
    rw [hstar_prod]
    exact le_trans ham_gm (pow_le_pow_left₀ hrhs_nn hdiv_le n)

/-- **Two-Agent Coase Theorem**:
For two agents with valuations `v₁, v₂ : X → ℝ`, any initial entitlement `x₀`, and any `x*`
maximizing `v₁ x + v₂ x`, there is a single transfer `t : ℝ` such that
`v₁ x* + t ≥ v₁ x₀` and `v₂ x* - t ≥ v₂ x₀`. -/
theorem coase_two_agent {X : Type*} (v₁ v₂ : X → ℝ) (x₀ xStar : X)
    (hmax : ∀ y : X, v₁ y + v₂ y ≤ v₁ xStar + v₂ xStar) :
    ∃ t : ℝ, v₁ x₀ ≤ v₁ xStar + t ∧ v₂ x₀ ≤ v₂ xStar - t := by
  let Δ := (v₁ xStar + v₂ xStar) - (v₁ x₀ + v₂ x₀)
  refine ⟨(v₁ x₀ - v₁ xStar) + Δ / 2, ?_, ?_⟩
  · have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hmax x₀)
    linarith
  · have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hmax x₀)
    dsimp only [Δ]
    linarith

end CoaseTheorem
