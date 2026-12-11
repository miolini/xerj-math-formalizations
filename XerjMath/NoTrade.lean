module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The Milgrom–Stokey No-Trade Theorem

This file formalizes the **No-trade theorem** (Milgrom & Stokey, 1982) in economics and
information theory: on a finite state space `Ω` with a strictly positive common prior `μ`, if
the initial allocation `e` is **ex-ante Pareto efficient**, then it cannot be **common knowledge**
that all agents weakly prefer a nonzero feasible net trade `t` given their private information.

More precisely:
1. Even without concavity, if a feasible net trade `t` is common knowledge to be weakly preferred
   by every agent given their private information, then every agent must be **indifferent** at
   every state in the common-knowledge event (`NoTrade.no_trade_indifference`).
2. When agents have **strictly concave** utility functions (`StrictConcaveOn ℝ Set.univ (u i)`),
   the net trade must be **identically zero** (`t i ω = 0` for every agent `i` and every state `ω`
   in the common-knowledge event: `NoTrade.milgrom_stokey_no_trade` and
   `NoTrade.milgrom_stokey_no_trade_global`).

## Main results

* `NoTrade.infoCell`: the information cell `P_i(ω)` of agent `i` at state `ω`.
* `NoTrade.IsSelfEvident` & `NoTrade.IsCommonKnowledgeEvent`: self-evident events for agent `i`
  and common-knowledge events (self-evident to every agent).
* `NoTrade.condExp` & `NoTrade.exAnteExp`: conditional expectation on an event and ex-ante
  expectation under the prior `μ`.
* `NoTrade.IsFeasibleTrade` & `NoTrade.IsExAnteParetoEfficient`: feasible zero-sum net trades
  and ex-ante Pareto efficiency of an initial allocation `e`.
* `NoTrade.law_of_total_expectation_selfEvident`: on any self-evident event `E` for agent `i`,
  `∑ ω ∈ E, μ ω * condExp μ (infoCell P i ω) f = ∑ ω ∈ E, μ ω * f ω`.
* `NoTrade.no_trade_indifference`: every agent is indifferent at every state in the
  common-knowledge event `E`.
* `NoTrade.milgrom_stokey_no_trade`: **Milgrom–Stokey no-trade theorem**: under strict concavity,
  `t i ω = 0` for all `i` and all `ω ∈ E`.
* `NoTrade.milgrom_stokey_no_trade_global`: specialization to `E = Finset.univ` (everywhere
  weakly preferred implies `t i ω = 0` everywhere).
-/

public section

namespace NoTrade

open Finset

variable {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I]

/-- The information cell `P_i(ω) = {ω' | P i ω ω'}` of agent `i` at state `ω`. -/
@[expose] def infoCell (P : I → Ω → Ω → Prop) [∀ i, DecidableRel (P i)] (i : I) (ω : Ω) : Finset Ω :=
  Finset.univ.filter fun ω' => P i ω ω'

/-- An event `E` is **self-evident** to agent `i` if it is a union of cells of `P i`. -/
@[expose] def IsSelfEvident (P : I → Ω → Ω → Prop) (i : I) (E : Finset Ω) : Prop :=
  ∀ ω ∈ E, ∀ ω', P i ω ω' → ω' ∈ E

/-- An event `E` is a **common-knowledge event** if it is self-evident to every agent `i`. -/
@[expose] def IsCommonKnowledgeEvent (P : I → Ω → Ω → Prop) (E : Finset Ω) : Prop :=
  ∀ i : I, IsSelfEvident P i E

/-- Ex-ante expectation `∑ ω, μ ω * f ω`. -/
@[expose] def exAnteExp (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ ω * f ω

/-- Conditional expectation `E[f | S] = (∑ ω ∈ S, μ ω * f ω) / (∑ ω ∈ S, μ ω)`. -/
@[expose] noncomputable def condExp (μ : Ω → ℝ) (S : Finset Ω) (f : Ω → ℝ) : ℝ :=
  (∑ ω ∈ S, μ ω * f ω) / (∑ ω ∈ S, μ ω)

/-- A net trade `t : I → Ω → ℝ` is **feasible** (market-clearing) if `∑ i, t i ω = 0` in every
state `ω`. -/
@[expose] def IsFeasibleTrade (t : I → Ω → ℝ) : Prop :=
  ∀ ω : Ω, ∑ i : I, t i ω = 0

/-- An initial allocation `e : I → Ω → ℝ` is **ex-ante Pareto efficient** if no feasible net trade
`t` makes every agent weakly better off ex-ante and at least one agent strictly better off ex-ante. -/
@[expose] def IsExAnteParetoEfficient (μ : Ω → ℝ) (u : I → ℝ → ℝ) (e : I → Ω → ℝ) : Prop :=
  ∀ t : I → Ω → ℝ, IsFeasibleTrade t →
    (∀ i : I, exAnteExp μ (fun ω => u i (e i ω)) ≤ exAnteExp μ (fun ω => u i (e i ω + t i ω))) →
    ∀ i : I, exAnteExp μ (fun ω => u i (e i ω + t i ω)) = exAnteExp μ (fun ω => u i (e i ω))

omit [DecidableEq Ω] [Fintype I] in
private lemma infoCell_eq_of_rel {P : I → Ω → Ω → Prop} [∀ i, DecidableRel (P i)]
    (hP : ∀ i, Equivalence (P i)) (i : I) {ω ω' : Ω} (h : P i ω ω') :
    infoCell P i ω = infoCell P i ω' := by
  ext x
  simp only [infoCell, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => (hP i).trans ((hP i).symm h) hx, fun hx => (hP i).trans h hx⟩

omit [Fintype Ω] [DecidableEq Ω] in
private lemma sum_pos_of_mem {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) {S : Finset Ω}
    {ω : Ω} (hω : ω ∈ S) : 0 < ∑ ω' ∈ S, μ ω' :=
  Finset.sum_pos' (fun ω' _ => (hμ ω').le) ⟨ω, hω, hμ ω⟩

omit [DecidableEq Ω] [Fintype I] in
/-- **Law of iterated expectations on a self-evident event**:
if `E` is self-evident to agent `i` (with equivalence partition `P i`) and `μ > 0`, then
`∑ ω ∈ E, μ ω * condExp μ (infoCell P i ω) f = ∑ ω ∈ E, μ ω * f ω`. -/
theorem law_of_total_expectation_selfEvident
    {P : I → Ω → Ω → Prop} [∀ i, DecidableRel (P i)]
    (hP : ∀ i, Equivalence (P i))
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω)
    {i : I} {E : Finset Ω} (hE : IsSelfEvident P i E) (f : Ω → ℝ) :
    ∑ ω ∈ E, μ ω * condExp μ (infoCell P i ω) f = ∑ ω ∈ E, μ ω * f ω := by
  have hterm : ∀ ω ∈ E,
      μ ω * condExp μ (infoCell P i ω) f =
        ∑ ω' ∈ E, if P i ω ω' then μ ω * (μ ω' * f ω') / (∑ x ∈ infoCell P i ω, μ x) else 0 := by
    intro ω hω
    unfold condExp
    rw [← mul_div_assoc, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    rw [← Finset.sum_filter]
    congr 1
    ext ω'
    simp only [infoCell, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨hE ω hω ω' h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' hω' => ?_
  have hmem : ω' ∈ infoCell P i ω' := by
    simp [infoCell, (hP i).refl ω']
  have hden_pos : 0 < ∑ x ∈ infoCell P i ω', μ x := sum_pos_of_mem hμ hmem
  have hinner :
      ∑ ω ∈ E, (if P i ω ω' then μ ω * (μ ω' * f ω') / (∑ x ∈ infoCell P i ω, μ x) else 0) =
        (∑ ω ∈ infoCell P i ω', μ ω) * (μ ω' * f ω') / (∑ x ∈ infoCell P i ω', μ x) := by
    rw [Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    have hfilt : E.filter (fun ω => P i ω ω') = infoCell P i ω' := by
      ext ω
      simp only [infoCell, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (hP i).symm h.2, fun h => ⟨hE ω' hω' ω h, (hP i).symm h⟩⟩
    rw [← Finset.sum_filter, hfilt]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hrel : P i ω' ω := (Finset.mem_filter.mp hω).2
    rw [infoCell_eq_of_rel hP i hrel]
  rw [hinner, mul_div_cancel_left₀ _ hden_pos.ne']

/-- **Milgrom–Stokey No-Trade Theorem (Indifference Part)**:
if the initial allocation `e` is ex-ante Pareto efficient and `t` is a feasible net trade that is
weakly preferred by every agent on a common-knowledge event `E` given their private information,
then every agent is indifferent at every state `ω ∈ E`. -/
theorem no_trade_indifference
    {P : I → Ω → Ω → Prop} [∀ i, DecidableRel (P i)]
    (hP : ∀ i, Equivalence (P i))
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω)
    {u : I → ℝ → ℝ} {e t : I → Ω → ℝ}
    (heff : IsExAnteParetoEfficient μ u e)
    (hfeas : IsFeasibleTrade t)
    {E : Finset Ω} (hCK : IsCommonKnowledgeEvent P E)
    (hpref : ∀ i : I, ∀ ω ∈ E,
      condExp μ (infoCell P i ω) (fun ω' => u i (e i ω')) ≤
        condExp μ (infoCell P i ω) (fun ω' => u i (e i ω' + t i ω'))) :
    ∀ i : I, ∀ ω ∈ E,
      condExp μ (infoCell P i ω) (fun ω' => u i (e i ω' + t i ω')) =
        condExp μ (infoCell P i ω) (fun ω' => u i (e i ω')) := by
  let tE : I → Ω → ℝ := fun i ω => if ω ∈ E then t i ω else 0
  have htE_feas : IsFeasibleTrade tE := by
    intro ω
    dsimp only [tE]
    by_cases hω : ω ∈ E
    · simp [hω, hfeas ω]
    · simp [hω]
  have hsum_le : ∀ i : I,
      ∑ ω ∈ E, μ ω * u i (e i ω) ≤ ∑ ω ∈ E, μ ω * u i (e i ω + t i ω) := by
    intro i
    rw [← law_of_total_expectation_selfEvident hP hμ (hCK i) (fun ω => u i (e i ω)),
      ← law_of_total_expectation_selfEvident hP hμ (hCK i) (fun ω => u i (e i ω + t i ω))]
    exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hpref i ω hω) (hμ ω).le
  have hex_le : ∀ i : I,
      exAnteExp μ (fun ω => u i (e i ω)) ≤ exAnteExp μ (fun ω => u i (e i ω + tE i ω)) := by
    intro i
    unfold exAnteExp
    rw [← Finset.sum_add_sum_compl E (fun ω => μ ω * u i (e i ω)),
      ← Finset.sum_add_sum_compl E (fun ω => μ ω * u i (e i ω + tE i ω))]
    have hE_eq : ∑ ω ∈ E, μ ω * u i (e i ω + tE i ω) = ∑ ω ∈ E, μ ω * u i (e i ω + t i ω) :=
      Finset.sum_congr rfl fun ω hω => by simp [tE, hω]
    have hEc_eq : ∑ ω ∈ Eᶜ, μ ω * u i (e i ω + tE i ω) = ∑ ω ∈ Eᶜ, μ ω * u i (e i ω) :=
      Finset.sum_congr rfl fun ω hω => by simp [tE, Finset.mem_compl.mp hω]
    rw [hE_eq, hEc_eq]
    linarith [hsum_le i]
  have hex_eq : ∀ i : I,
      exAnteExp μ (fun ω => u i (e i ω + tE i ω)) = exAnteExp μ (fun ω => u i (e i ω)) :=
    heff tE htE_feas hex_le
  intro i ω hω
  have hE_eq_sum : ∑ ω' ∈ E, μ ω' * u i (e i ω' + t i ω') = ∑ ω' ∈ E, μ ω' * u i (e i ω') := by
    have h := hex_eq i
    unfold exAnteExp at h
    rw [← Finset.sum_add_sum_compl E (fun ω' => μ ω' * u i (e i ω' + tE i ω')),
      ← Finset.sum_add_sum_compl E (fun ω' => μ ω' * u i (e i ω'))] at h
    have h1 : ∑ ω' ∈ E, μ ω' * u i (e i ω' + tE i ω') = ∑ ω' ∈ E, μ ω' * u i (e i ω' + t i ω') :=
      Finset.sum_congr rfl fun ω' hω' => by simp [tE, hω']
    have h2 : ∑ ω' ∈ Eᶜ, μ ω' * u i (e i ω' + tE i ω') = ∑ ω' ∈ Eᶜ, μ ω' * u i (e i ω') :=
      Finset.sum_congr rfl fun ω' hω' => by simp [tE, Finset.mem_compl.mp hω']
    rw [h1, h2] at h
    linarith
  have hdiff_zero : ∑ ω' ∈ E, μ ω' *
      (condExp μ (infoCell P i ω') (fun x => u i (e i x + t i x)) -
        condExp μ (infoCell P i ω') (fun x => u i (e i x))) = 0 := by
    have hsplit : ∑ ω' ∈ E, μ ω' *
        (condExp μ (infoCell P i ω') (fun x => u i (e i x + t i x)) -
          condExp μ (infoCell P i ω') (fun x => u i (e i x))) =
        (∑ ω' ∈ E, μ ω' * condExp μ (infoCell P i ω') (fun x => u i (e i x + t i x))) -
          ∑ ω' ∈ E, μ ω' * condExp μ (infoCell P i ω') (fun x => u i (e i x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω' _ => by ring
    rw [hsplit, law_of_total_expectation_selfEvident hP hμ (hCK i),
      law_of_total_expectation_selfEvident hP hμ (hCK i), hE_eq_sum, sub_self]
  have hnonneg : ∀ ω' ∈ E, 0 ≤ μ ω' *
      (condExp μ (infoCell P i ω') (fun x => u i (e i x + t i x)) -
        condExp μ (infoCell P i ω') (fun x => u i (e i x))) :=
    fun ω' hω' => mul_nonneg (hμ ω').le (sub_nonneg.mpr (hpref i ω' hω'))
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero ω hω
  have hsub0 := (mul_eq_zero.mp hterm0).resolve_left (hμ ω).ne'
  linarith

/-- **The Milgrom–Stokey No-Trade Theorem (1982)**:
on a finite state space `Ω` with strictly positive common prior `μ`, if agents have strictly
concave utility functions `u i`, the initial allocation `e` is ex-ante Pareto efficient, and it
is common knowledge on `E` that all agents weakly prefer a feasible net trade `t` given their
private information, then **no trade occurs on `E`**: `∀ i, ∀ ω ∈ E, t i ω = 0`. -/
theorem milgrom_stokey_no_trade
    {P : I → Ω → Ω → Prop} [∀ i, DecidableRel (P i)]
    (hP : ∀ i, Equivalence (P i))
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω)
    {u : I → ℝ → ℝ} (hconc : ∀ i : I, StrictConcaveOn ℝ Set.univ (u i))
    {e t : I → Ω → ℝ}
    (heff : IsExAnteParetoEfficient μ u e)
    (hfeas : IsFeasibleTrade t)
    {E : Finset Ω} (hCK : IsCommonKnowledgeEvent P E)
    (hpref : ∀ i : I, ∀ ω ∈ E,
      condExp μ (infoCell P i ω) (fun ω' => u i (e i ω')) ≤
        condExp μ (infoCell P i ω) (fun ω' => u i (e i ω' + t i ω'))) :
    ∀ i : I, ∀ ω ∈ E, t i ω = 0 := by
  let tE : I → Ω → ℝ := fun i ω => if ω ∈ E then t i ω else 0
  let tHalf : I → Ω → ℝ := fun i ω => (1 / 2 : ℝ) * tE i ω
  have htHalf_feas : IsFeasibleTrade tHalf := by
    intro ω
    dsimp only [tHalf, tE]
    rw [← Finset.mul_sum]
    by_cases hω : ω ∈ E
    · simp [hω, hfeas ω]
    · simp [hω]
  have hsum_le : ∀ i : I,
      exAnteExp μ (fun ω => u i (e i ω)) ≤ exAnteExp μ (fun ω => u i (e i ω + tE i ω)) := by
    intro i
    have hE_le : ∑ ω ∈ E, μ ω * u i (e i ω) ≤ ∑ ω ∈ E, μ ω * u i (e i ω + t i ω) := by
      rw [← law_of_total_expectation_selfEvident hP hμ (hCK i) (fun ω => u i (e i ω)),
        ← law_of_total_expectation_selfEvident hP hμ (hCK i) (fun ω => u i (e i ω + t i ω))]
      exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hpref i ω hω) (hμ ω).le
    unfold exAnteExp
    rw [← Finset.sum_add_sum_compl E (fun ω => μ ω * u i (e i ω)),
      ← Finset.sum_add_sum_compl E (fun ω => μ ω * u i (e i ω + tE i ω))]
    have h1 : ∑ ω ∈ E, μ ω * u i (e i ω + tE i ω) = ∑ ω ∈ E, μ ω * u i (e i ω + t i ω) :=
      Finset.sum_congr rfl fun ω hω => by simp [tE, hω]
    have h2 : ∑ ω ∈ Eᶜ, μ ω * u i (e i ω + tE i ω) = ∑ ω ∈ Eᶜ, μ ω * u i (e i ω) :=
      Finset.sum_congr rfl fun ω hω => by simp [tE, Finset.mem_compl.mp hω]
    rw [h1, h2]
    linarith
  have hmid : ∀ (i : I) (ω : Ω),
      (1 / 2 : ℝ) * u i (e i ω) + (1 / 2 : ℝ) * u i (e i ω + tE i ω) ≤
        u i (e i ω + tHalf i ω) := by
    intro i ω
    have harg : e i ω + tHalf i ω = (1 / 2 : ℝ) • e i ω + (1 / 2 : ℝ) • (e i ω + tE i ω) := by
      simp only [tHalf, smul_eq_mul]; ring
    rw [harg]
    exact (hconc i).concaveOn.2 trivial trivial (by norm_num) (by norm_num) (by norm_num)
  have hhalf_ge : ∀ i : I,
      exAnteExp μ (fun ω => u i (e i ω)) ≤ exAnteExp μ (fun ω => u i (e i ω + tHalf i ω)) := by
    intro i
    have h1 : (1 / 2 : ℝ) * exAnteExp μ (fun ω => u i (e i ω)) +
        (1 / 2 : ℝ) * exAnteExp μ (fun ω => u i (e i ω + tE i ω)) ≤
        exAnteExp μ (fun ω => u i (e i ω + tHalf i ω)) := by
      unfold exAnteExp
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have h2 := mul_le_mul_of_nonneg_left (hmid i ω) (hμ ω).le
      linarith
    linarith [hsum_le i]
  have hhalf_eq : ∀ i : I,
      exAnteExp μ (fun ω => u i (e i ω + tHalf i ω)) = exAnteExp μ (fun ω => u i (e i ω)) :=
    heff tHalf htHalf_feas hhalf_ge
  intro i ω₀ hω₀
  by_contra hne
  have harg : e i ω₀ + tHalf i ω₀ = (1 / 2 : ℝ) • e i ω₀ + (1 / 2 : ℝ) • (e i ω₀ + tE i ω₀) := by
    simp only [tHalf, smul_eq_mul]; ring
  have hne_end : e i ω₀ ≠ e i ω₀ + tE i ω₀ := by
    intro h
    have : tE i ω₀ = 0 := by linarith
    simp [tE, hω₀] at this
    exact hne this
  have hstrict_pt : (1 / 2 : ℝ) * u i (e i ω₀) + (1 / 2 : ℝ) * u i (e i ω₀ + tE i ω₀) <
      u i (e i ω₀ + tHalf i ω₀) := by
    rw [harg]
    exact (hconc i).2 trivial trivial hne_end (by norm_num) (by norm_num) (by norm_num)
  have hstrict_sum : (1 / 2 : ℝ) * exAnteExp μ (fun ω => u i (e i ω)) +
      (1 / 2 : ℝ) * exAnteExp μ (fun ω => u i (e i ω + tE i ω)) <
      exAnteExp μ (fun ω => u i (e i ω + tHalf i ω)) := by
    unfold exAnteExp
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
    · have h2 := mul_le_mul_of_nonneg_left (hmid i ω) (hμ ω).le
      linarith
    · have h2 := mul_lt_mul_of_pos_left hstrict_pt (hμ ω₀)
      linarith
  linarith [hsum_le i, hhalf_eq i]

/-- **Global Milgrom–Stokey No-Trade Theorem**:
if a feasible net trade `t` is weakly preferred by every agent at every state given their private
information (`E = Finset.univ`), and agents have strictly concave utilities with an ex-ante
Pareto efficient initial allocation `e`, then `t i ω = 0` for all `i` and `ω`. -/
theorem milgrom_stokey_no_trade_global
    {P : I → Ω → Ω → Prop} [∀ i, DecidableRel (P i)]
    (hP : ∀ i, Equivalence (P i))
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω)
    {u : I → ℝ → ℝ} (hconc : ∀ i : I, StrictConcaveOn ℝ Set.univ (u i))
    {e t : I → Ω → ℝ}
    (heff : IsExAnteParetoEfficient μ u e)
    (hfeas : IsFeasibleTrade t)
    (hpref : ∀ i : I, ∀ ω : Ω,
      condExp μ (infoCell P i ω) (fun ω' => u i (e i ω')) ≤
        condExp μ (infoCell P i ω) (fun ω' => u i (e i ω' + t i ω'))) :
    ∀ i : I, ∀ ω : Ω, t i ω = 0 :=
  fun i ω =>
    milgrom_stokey_no_trade hP hμ hconc heff hfeas (E := Finset.univ)
      (fun _ _ _ _ _ => Finset.mem_univ _)
      (fun j ω' _ => hpref j ω') i ω (Finset.mem_univ ω)

end NoTrade

end
