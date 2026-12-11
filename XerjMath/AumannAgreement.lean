/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Aumann's Agreement Theorem

This file formalizes **Aumann's agreement theorem** (Robert J. Aumann, *Agreeing to Disagree*,
Annals of Statistics 4(6):1236–1239, 1976; Xerj Math `Q4454919`):

Two Bayesian agents on a finite state space `Ω` with a common prior `μ : Ω → ℝ≥0` and
information partitions `P₁, P₂` (modeled as `Setoid Ω`) cannot "agree to disagree": if at some
state `ω₀` (whose common-knowledge cell has positive prior probability) it is common knowledge
that agent 1 assigns posterior probability `q₁` to an event `E` and agent 2 assigns posterior
probability `q₂` to `E`, then `q₁ = q₂` (and both equal `P(E | M)` where `M` is the
common-knowledge cell of `ω₀`).

## Main results

* `AumannAgreement.infoCell`: the information cell (equivalence class) of a state `ω` under a
  partition `P : Setoid Ω`.
* `AumannAgreement.commonMeet`: the meet of two information partitions (coarsest common
  coarsening), defined as the equivalence closure `Relation.EqvGen (fun x y => P₁.r x y ∨ P₂.r x y)`.
* `AumannAgreement.knows`, `AumannAgreement.mutualKnows`, `AumannAgreement.commonKnows`,
  `AumannAgreement.commonKnowsIter`: individual knowledge, mutual knowledge, partition-meet
  common knowledge, and iterated epistemic common knowledge (`⋂ n, (mutualKnows)^[n+1] F`).
* `AumannAgreement.commonKnows_iff_commonKnowsIter`: equivalence of Aumann's partition-meet
  definition of common knowledge and iterated mutual knowledge.
* `AumannAgreement.aumann_agreement`: Aumann's agreement theorem (2 agents, both partition-meet
  and iterated-knowledge forms), showing `q₁ = q₂` and `q₁ = condProb μ E (meetCell P₁ P₂ ω₀)`.
* `AumannAgreement.aumann_agreement_family`: generalization to an arbitrary family of agents
  `P : ι → Setoid Ω`.
-/

open scoped NNReal BigOperators

namespace AumannAgreement

public section

variable {Ω : Type*}

/-! ### Information partitions, knowledge, and common knowledge -/

/-- The information cell of state `ω` in an information partition `P : Setoid Ω`. -/
noncomputable def infoCell [Fintype Ω] (P : Setoid Ω) (ω : Ω) : Finset Ω :=
  by classical exact Finset.univ.filter (fun ω' => P.r ω ω')

/-- Agent with partition `P` knows event `F` at state `ω` iff `F` holds on the entire
information cell of `ω`. -/
def knows (P : Setoid Ω) (F : Set Ω) : Set Ω :=
  {ω | ∀ ω', P.r ω ω' → ω' ∈ F}

/-- Mutual knowledge: both agents `P₁` and `P₂` know event `F`. -/
def mutualKnows (P₁ P₂ : Setoid Ω) (F : Set Ω) : Set Ω :=
  knows P₁ F ∩ knows P₂ F

/-- The meet of two information partitions `P₁` and `P₂` (the coarsest common coarsening):
its equivalence relation is the equivalence closure of `P₁.r ∪ P₂.r`. -/
def commonMeet (P₁ P₂ : Setoid Ω) : Setoid Ω where
  r := Relation.EqvGen (fun x y => P₁.r x y ∨ P₂.r x y)
  iseqv := Relation.EqvGen.equivalence _

/-- The common-knowledge cell of state `ω` (its equivalence class in `commonMeet P₁ P₂`). -/
noncomputable def meetCell [Fintype Ω] (P₁ P₂ : Setoid Ω) (ω : Ω) : Finset Ω :=
  infoCell (commonMeet P₁ P₂) ω

/-- Aumann's partition-meet definition of common knowledge: event `F` is common knowledge at `ω`
iff `F` holds throughout the common-knowledge cell of `ω`. -/
def commonKnows (P₁ P₂ : Setoid Ω) (F : Set Ω) : Set Ω :=
  knows (commonMeet P₁ P₂) F

/-- Iterated epistemic definition of common knowledge: for every `n : ℕ`, `F` is `n + 1`-fold
mutually known (`K₁ F ∧ K₂ F`, `K₁(K₂ F) ∧ ...`, etc.). -/
def commonKnowsIter (P₁ P₂ : Setoid Ω) (F : Set Ω) : Set Ω :=
  ⋂ n : ℕ, (mutualKnows P₁ P₂)^[n + 1] F

/-- Equivalence between Aumann's partition-meet definition of common knowledge and the
iterated mutual-knowledge hierarchy. -/
theorem commonKnows_iff_commonKnowsIter (P₁ P₂ : Setoid Ω) (F : Set Ω) (ω : Ω) :
    ω ∈ commonKnows P₁ P₂ F ↔ ω ∈ commonKnowsIter P₁ P₂ F := by
  constructor
  · intro hω
    rw [commonKnowsIter, Set.mem_iInter]
    intro n
    have hgen : ∀ k : ℕ, ∀ x : Ω, x ∈ commonKnows P₁ P₂ F →
        x ∈ (mutualKnows P₁ P₂)^[k + 1] F := by
      intro k
      induction k with
      | zero =>
        intro x hx
        rw [Function.iterate_one]
        exact ⟨fun y hxy => hx y (Relation.EqvGen.rel x y (Or.inl hxy)),
               fun y hxy => hx y (Relation.EqvGen.rel x y (Or.inr hxy))⟩
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply']
        refine ⟨fun y hxy => ih y (fun z hyz => hx z (Relation.EqvGen.trans x y z
                  (Relation.EqvGen.rel x y (Or.inl hxy)) hyz)),
                fun y hxy => ih y (fun z hyz => hx z (Relation.EqvGen.trans x y z
                  (Relation.EqvGen.rel x y (Or.inr hxy)) hyz))⟩
    exact hgen n ω hω
  · intro hω
    rw [commonKnowsIter, Set.mem_iInter] at hω
    -- Show that `commonKnowsIter` is closed under `P₁.r` and `P₂.r`
    have hstep : ∀ x y : Ω, (P₁.r x y ∨ P₂.r x y) →
        (∀ n, x ∈ (mutualKnows P₁ P₂)^[n + 1] F) →
        (∀ n, y ∈ (mutualKnows P₁ P₂)^[n + 1] F) := by
      intro x y hxy hx n
      have hsucc := hx (n + 1)
      rw [Function.iterate_succ_apply'] at hsucc
      rcases hxy with h1 | h2
      · exact hsucc.1 y h1
      · exact hsucc.2 y h2
    have hmem_of_iter : ∀ x : Ω, (∀ n, x ∈ (mutualKnows P₁ P₂)^[n + 1] F) → x ∈ F := by
      intro x hx
      have h0 := hx 0
      rw [Function.iterate_one] at h0
      exact h0.1 x (P₁.iseqv.refl x)
    have hinv : ∀ x y : Ω, (commonMeet P₁ P₂).r x y →
        ((∀ n, x ∈ (mutualKnows P₁ P₂)^[n + 1] F) ↔
         (∀ n, y ∈ (mutualKnows P₁ P₂)^[n + 1] F)) := by
      intro x y hxy
      induction hxy with
      | rel a b hab =>
        refine ⟨hstep a b hab, hstep b a ?_⟩
        rcases hab with h1 | h2
        · exact Or.inl (P₁.iseqv.symm h1)
        · exact Or.inr (P₂.iseqv.symm h2)
      | refl a => exact Iff.rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    intro ω' hω'
    exact hmem_of_iter ω' ((hinv ω ω' hω').mp hω)

/-! ### Prior probability and conditional posteriors -/

/-- The prior probability of a finite set of states `S` under prior `μ : Ω → ℝ≥0`. -/
def prob (μ : Ω → ℝ≥0) (S : Finset Ω) : ℝ≥0 :=
  ∑ ω ∈ S, μ ω

/-- The conditional probability `P(E | C) = μ(E ∩ C) / μ(C)` of an event `E` given `C`. -/
noncomputable def condProb [Fintype Ω] (μ : Ω → ℝ≥0) (E : Set Ω) (C : Finset Ω) : ℝ≥0 :=
  by classical exact prob μ (C.filter (fun ω => ω ∈ E)) / prob μ C

/-- Agent `P`'s posterior probability for event `E` at state `ω`. -/
noncomputable def posterior [Fintype Ω] (μ : Ω → ℝ≥0) (P : Setoid Ω) (E : Set Ω) (ω : Ω) : ℝ≥0 :=
  condProb μ E (infoCell P ω)

/-! ### Core partition-sum lemma -/

private lemma mem_infoCell_iff [Fintype Ω] (P : Setoid Ω) (ω ω' : Ω) :
    ω' ∈ infoCell P ω ↔ P.r ω ω' := by
  classical
  simp [infoCell]

private lemma infoCell_eq_of_rel [Fintype Ω] (P : Setoid Ω) {ω₁ ω₂ : Ω} (h : P.r ω₁ ω₂) :
    infoCell P ω₁ = infoCell P ω₂ := by
  ext ω'
  rw [mem_infoCell_iff, mem_infoCell_iff]
  exact ⟨fun h1 => P.iseqv.trans (P.iseqv.symm h) h1, fun h2 => P.iseqv.trans h h2⟩

/-- If `M : Finset Ω` is a union of `P`-cells (i.e. closed under `P.r`) and every state `ω ∈ M`
has `posterior μ P E ω = q`, then `prob μ (M ∩ E) = q * prob μ M`. -/
theorem prob_inter_eq_mul_of_constant_posterior [Fintype Ω]
    (μ : Ω → ℝ≥0) (P : Setoid Ω) (E : Set Ω) (M : Finset Ω) (q : ℝ≥0)
    (hclosed : ∀ ω ∈ M, ∀ ω', P.r ω ω' → ω' ∈ M)
    (hconst : ∀ ω ∈ M, posterior μ P E ω = q) :
    (by classical exact prob μ (M.filter (fun ω => ω ∈ E))) = q * prob μ M := by
  classical
  -- Partition `M` into the distinct `P`-cells `{infoCell P ω | ω ∈ M}`
  let cells : Finset (Finset Ω) := M.image (infoCell P)
  have hdisj : Set.PairwiseDisjoint (cells : Set (Finset Ω)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
    obtain ⟨ω₁, _, rfl⟩ := hC₁
    obtain ⟨ω₂, _, rfl⟩ := hC₂
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_infoCell_iff] at hx1 hx2
    exact hne (infoCell_eq_of_rel P (P.iseqv.trans hx1 (P.iseqv.symm hx2)))
  have hbiUnion : cells.biUnion id = M := by
    ext x
    simp only [cells, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨C, ⟨ω, hω, rfl⟩, hx⟩
      rw [mem_infoCell_iff] at hx
      exact hclosed ω hω x hx
    · intro hx
      exact ⟨infoCell P x, ⟨x, hx, rfl⟩, (mem_infoCell_iff P x x).mpr (P.iseqv.refl x)⟩
  have hcell_eq : ∀ C ∈ cells,
      prob μ (C.filter (fun ω => ω ∈ E)) = q * prob μ C := by
    intro C hC
    rw [Finset.mem_image] at hC
    obtain ⟨ω, hω, rfl⟩ := hC
    by_cases hzero : prob μ (infoCell P ω) = 0
    · have hle : prob μ ((infoCell P ω).filter (fun x => x ∈ E)) ≤ prob μ (infoCell P ω) := by
        unfold prob
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      rw [hzero] at hle ⊢
      rw [mul_zero]
      exact le_antisymm hle zero_le
    · have hpost := hconst ω hω
      unfold posterior condProb at hpost
      have hdiv : prob μ ((infoCell P ω).filter (fun x => x ∈ E)) / prob μ (infoCell P ω) = q := by
        convert hpost
      exact (div_eq_iff hzero).mp hdiv
  have hfilter_biUnion :
      M.filter (fun ω => ω ∈ E) = cells.biUnion (fun C => C.filter (fun ω => ω ∈ E)) := by
    rw [← hbiUnion]
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
    exact ⟨fun ⟨⟨C, hC, hxC⟩, hxE⟩ => ⟨C, hC, hxC, hxE⟩,
           fun ⟨C, hC, hxC, hxE⟩ => ⟨⟨C, hC, hxC⟩, hxE⟩⟩
  have hdisj_filter : Set.PairwiseDisjoint (cells : Set (Finset Ω))
      (fun C => C.filter (fun ω => ω ∈ E)) := by
    intro C₁ hC₁ C₂ hC₂ hne
    exact (hdisj hC₁ hC₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_inter :
      prob μ (M.filter (fun ω => ω ∈ E)) =
        ∑ C ∈ cells, prob μ (C.filter (fun ω => ω ∈ E)) := by
    unfold prob
    rw [hfilter_biUnion, Finset.sum_biUnion hdisj_filter]
  have hsum_M : prob μ M = ∑ C ∈ cells, prob μ C := by
    unfold prob
    conv_lhs => rw [← hbiUnion]
    exact Finset.sum_biUnion hdisj
  rw [hsum_inter, hsum_M, Finset.mul_sum]
  exact Finset.sum_congr rfl hcell_eq

/-! ### Aumann's Agreement Theorem (2 agents) -/

/-- **Aumann's agreement theorem** (1976, partition-meet form):
On a finite state space `Ω` with common prior `μ : Ω → ℝ≥0` and two agents' information
partitions `P₁, P₂`, if at state `ω₀` the common-knowledge cell `M = meetCell P₁ P₂ ω₀` has
nonzero prior probability and it is common knowledge at `ω₀` that agent 1 assigns posterior `q₁`
and agent 2 assigns posterior `q₂` to event `E`, then `q₁ = q₂` (and both equal `P(E | M)`). -/
theorem aumann_agreement [Fintype Ω] (μ : Ω → ℝ≥0) (P₁ P₂ : Setoid Ω) (E : Set Ω)
    (ω₀ : Ω) (q₁ q₂ : ℝ≥0)
    (hpos : 0 < prob μ (meetCell P₁ P₂ ω₀))
    (hck₁ : ω₀ ∈ commonKnows P₁ P₂ {ω | posterior μ P₁ E ω = q₁})
    (hck₂ : ω₀ ∈ commonKnows P₁ P₂ {ω | posterior μ P₂ E ω = q₂}) :
    q₁ = q₂ ∧ q₁ = condProb μ E (meetCell P₁ P₂ ω₀) := by
  classical
  let M := meetCell P₁ P₂ ω₀
  have hcl₁ : ∀ ω ∈ M, ∀ ω', P₁.r ω ω' → ω' ∈ M := by
    intro ω hω ω' hrel
    dsimp only [M, meetCell] at hω ⊢
    rw [mem_infoCell_iff] at hω ⊢
    exact Relation.EqvGen.trans ω₀ ω ω' hω (Relation.EqvGen.rel ω ω' (Or.inl hrel))
  have hcl₂ : ∀ ω ∈ M, ∀ ω', P₂.r ω ω' → ω' ∈ M := by
    intro ω hω ω' hrel
    dsimp only [M, meetCell] at hω ⊢
    rw [mem_infoCell_iff] at hω ⊢
    exact Relation.EqvGen.trans ω₀ ω ω' hω (Relation.EqvGen.rel ω ω' (Or.inr hrel))
  have hconst₁ : ∀ ω ∈ M, posterior μ P₁ E ω = q₁ := by
    intro ω hω
    dsimp only [M, meetCell] at hω
    rw [mem_infoCell_iff] at hω
    exact hck₁ ω hω
  have hconst₂ : ∀ ω ∈ M, posterior μ P₂ E ω = q₂ := by
    intro ω hω
    dsimp only [M, meetCell] at hω
    rw [mem_infoCell_iff] at hω
    exact hck₂ ω hω
  have heq₁ := prob_inter_eq_mul_of_constant_posterior μ P₁ E M q₁ hcl₁ hconst₁
  have heq₂ := prob_inter_eq_mul_of_constant_posterior μ P₂ E M q₂ hcl₂ hconst₂
  have hne : prob μ M ≠ 0 := ne_of_gt hpos
  have hq₁_eq : q₁ = condProb μ E M := by
    unfold condProb
    symm
    exact (div_eq_iff hne).mpr (by convert heq₁)
  have hq₂_eq : q₂ = condProb μ E M := by
    unfold condProb
    symm
    exact (div_eq_iff hne).mpr (by convert heq₂)
  exact ⟨hq₁_eq.trans hq₂_eq.symm, hq₁_eq⟩

/-- **Aumann's agreement theorem (iterated epistemic common-knowledge form)**:
if `0 < μ ω₀` and it is common knowledge in the iterated mutual-knowledge sense
(`commonKnowsIter`) at `ω₀` that agent 1 assigns posterior `q₁` and agent 2 assigns posterior `q₂`
to event `E`, then `q₁ = q₂`. -/
theorem aumann_agreement_iter [Fintype Ω] (μ : Ω → ℝ≥0) (P₁ P₂ : Setoid Ω) (E : Set Ω)
    (ω₀ : Ω) (q₁ q₂ : ℝ≥0)
    (hpos : 0 < μ ω₀)
    (hck₁ : ω₀ ∈ commonKnowsIter P₁ P₂ {ω | posterior μ P₁ E ω = q₁})
    (hck₂ : ω₀ ∈ commonKnowsIter P₁ P₂ {ω | posterior μ P₂ E ω = q₂}) :
    q₁ = q₂ := by
  have hmem : ω₀ ∈ meetCell P₁ P₂ ω₀ :=
    (mem_infoCell_iff (commonMeet P₁ P₂) ω₀ ω₀).mpr (Relation.EqvGen.refl ω₀)
  have hMpos : 0 < prob μ (meetCell P₁ P₂ ω₀) := by
    unfold prob
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := μ) (fun _ _ => zero_le) hmem)
  exact (aumann_agreement μ P₁ P₂ E ω₀ q₁ q₂ hMpos
    ((commonKnows_iff_commonKnowsIter P₁ P₂ _ ω₀).mpr hck₁)
    ((commonKnows_iff_commonKnowsIter P₁ P₂ _ ω₀).mpr hck₂)).1

/-! ### Multi-agent generalization -/

/-- The meet of an arbitrary family of information partitions `P : ι → Setoid Ω`. -/
def commonMeetFamily {ι : Type*} (P : ι → Setoid Ω) : Setoid Ω where
  r := Relation.EqvGen (fun x y => ∃ i : ι, (P i).r x y)
  iseqv := Relation.EqvGen.equivalence _

/-- **Multi-agent Aumann agreement theorem**:
for any family of agents `P : ι → Setoid Ω` sharing a common prior `μ : Ω → ℝ≥0`, if at state `ω₀`
the common-knowledge cell `M = infoCell (commonMeetFamily P) ω₀` has positive prior probability
and it is common knowledge among all agents that each agent `i` assigns posterior `q i` to `E`,
then all agents agree (`∀ i j, q i = q j`) and every `q i` equals `P(E | M)`. -/
theorem aumann_agreement_family [Fintype Ω] {ι : Type*} (μ : Ω → ℝ≥0) (P : ι → Setoid Ω)
    (E : Set Ω) (ω₀ : Ω) (q : ι → ℝ≥0)
    (hpos : 0 < prob μ (infoCell (commonMeetFamily P) ω₀))
    (hck : ∀ i : ι, ω₀ ∈ knows (commonMeetFamily P) {ω | posterior μ (P i) E ω = q i}) :
    (∀ i j : ι, q i = q j) ∧ (∀ i : ι, q i = condProb μ E (infoCell (commonMeetFamily P) ω₀)) := by
  classical
  let M := infoCell (commonMeetFamily P) ω₀
  have hne : prob μ M ≠ 0 := ne_of_gt hpos
  have hall : ∀ i : ι, q i = condProb μ E M := by
    intro i
    have hcl : ∀ ω ∈ M, ∀ ω', (P i).r ω ω' → ω' ∈ M := by
      intro ω hω ω' hrel
      rw [mem_infoCell_iff] at hω ⊢
      exact Relation.EqvGen.trans ω₀ ω ω' hω (Relation.EqvGen.rel ω ω' ⟨i, hrel⟩)
    have hconst : ∀ ω ∈ M, posterior μ (P i) E ω = q i := by
      intro ω hω
      rw [mem_infoCell_iff] at hω
      exact hck i ω hω
    have heq := prob_inter_eq_mul_of_constant_posterior μ (P i) E M (q i) hcl hconst
    unfold condProb
    symm
    exact (div_eq_iff hne).mpr (by convert heq)
  exact ⟨fun i j => (hall i).trans (hall j).symm, hall⟩

end

end AumannAgreement
