/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic
public import XerjMath.CraigInterpolation

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Tactic

/-!
# Robinson's Joint Consistency Theorem (Q7352955)

This file formalizes **Robinson's joint consistency theorem** for classical propositional logic,
together with the **compactness theorem** (via Tychonoff's theorem on `α → Bool`) and the
**equivalence between Robinson's joint consistency theorem and Craig's interpolation theorem**
(modulo compactness).

## Main definitions and results

* `RobinsonConsistency.Sat`: satisfiability of a set of propositional formulas `T : Set (Form α)`.
* `RobinsonConsistency.FinSat`: finite satisfiability of `T`.
* `RobinsonConsistency.EntailsSet`: semantic entailment `T ⊨ₛ φ` from a set of formulas `T`.
* `RobinsonConsistency.conjList` / `RobinsonConsistency.conj`: finite conjunction of formulas,
  preserving signature bounds.
* `RobinsonConsistency.compactness`: **Propositional compactness theorem** (`FinSat T → Sat T`).
* `RobinsonConsistency.robinson_joint_consistency`: **Robinson's joint consistency theorem** —
  if `T₁` is a satisfiable `L₁`-theory, `T₂` is a satisfiable `L₂`-theory, and `T₁` and `T₂`
  agree on all `(L₁ ∩ L₂)`-consequences (`∀ θ, (θ.vars : Set α) ⊆ L₁ ∩ L₂ → (T₁ ⊨ₛ θ ↔ T₂ ⊨ₛ θ)`),
  then `T₁ ∪ T₂` is satisfiable.
* `RobinsonConsistency.robinson_joint_consistency_weak`: strengthened version assuming only that
  for every `(L₁ ∩ L₂)`-formula `θ`, `T₁ ⊨ₛ θ → ¬ (T₂ ⊨ₛ θ.neg)`.
* `RobinsonConsistency.robinson_joint_consistency_syntactic`: syntactic consistency version using
  `CraigInterpolation.Prov`.
* `RobinsonConsistency.robinson_iff_craig`: equivalence between Robinson's joint consistency
  property and Craig's interpolation property for any variable type `α`.
-/

namespace RobinsonConsistency

open CraigInterpolation

@[expose] public section

variable {α : Type*} [DecidableEq α]

/-! ### 1. Semantics, Finite Conjunctions, and Signatures -/

/-- A set of propositional formulas `T` is satisfiable if there is a Boolean valuation
making every formula in `T` true. -/
def Sat (T : Set (Form α)) : Prop :=
  ∃ v : α → Bool, ∀ φ ∈ T, φ.eval v = true

/-- A set of propositional formulas `T` is finitely satisfiable if every finite subset of `T`
is satisfiable. -/
def FinSat (T : Set (Form α)) : Prop :=
  ∀ Γ : Finset (Form α), (↑Γ : Set (Form α)) ⊆ T → Sat (↑Γ : Set (Form α))

/-- Semantic entailment from a set of formulas: `T ⊨ₛ φ` iff every valuation satisfying `T`
also satisfies `φ`. -/
def EntailsSet (T : Set (Form α)) (φ : Form α) : Prop :=
  ∀ v : α → Bool, (∀ ψ ∈ T, ψ.eval v = true) → φ.eval v = true

/-- Conjunction of a list of formulas. -/
def conjList : List (Form α) → Form α
  | [] => Form.top
  | φ :: l => Form.and φ (conjList l)

@[simp]
lemma eval_conjList {α : Type*} (v : α → Bool) (l : List (Form α)) :
    (conjList l).eval v = true ↔ ∀ φ ∈ l, φ.eval v = true := by
  induction l with
  | nil => simp [conjList]
  | cons φ l ih =>
    simp [conjList, ih]

lemma vars_conjList_subset (L : Set α) (l : List (Form α))
    (hl : ∀ φ ∈ l, (φ.vars : Set α) ⊆ L) :
    ((conjList l).vars : Set α) ⊆ L := by
  induction l with
  | nil =>
    simp [conjList, Form.top, Form.vars]
  | cons φ l ih =>
    have hφ : (φ.vars : Set α) ⊆ L := hl φ (by simp)
    have hl' : ((conjList l).vars : Set α) ⊆ L :=
      ih (fun ψ hψ => hl ψ (by simp [hψ]))
    intro x hx
    simp only [conjList, Form.and, Form.neg, Form.vars, Finset.mem_coe, Finset.mem_union,
      Finset.notMem_empty, or_false] at hx
    rcases hx with hx | hx
    · exact hφ hx
    · exact hl' hx

/-- Noncomputable finite conjunction of a `Finset (Form α)`. -/
noncomputable def conj (Γ : Finset (Form α)) : Form α :=
  conjList Γ.toList

omit [DecidableEq α] in
lemma eval_conj (v : α → Bool) (Γ : Finset (Form α)) :
    (conj Γ).eval v = true ↔ ∀ φ ∈ Γ, φ.eval v = true := by
  simp [conj, eval_conjList, Finset.mem_toList]

lemma vars_conj_subset (L : Set α) (Γ : Finset (Form α))
    (hΓ : ∀ φ ∈ Γ, (φ.vars : Set α) ⊆ L) :
    ((conj Γ).vars : Set α) ⊆ L := by
  apply vars_conjList_subset L Γ.toList
  intro φ hφ
  exact hΓ φ (Finset.mem_toList.mp hφ)

/-! ### 2. Compactness Theorem via Tychonoff's Theorem -/

omit [DecidableEq α] in
private lemma eval_continuous (φ : Form α) :
    @Continuous (α → Bool) Bool (Pi.topologicalSpace) ⊥ (fun v => φ.eval v) := by
  let _instTop : TopologicalSpace Bool := ⊥
  have _instDisc : DiscreteTopology Bool := ⟨rfl⟩
  induction φ with
  | bot => exact continuous_const
  | var a => exact continuous_apply a
  | imp φ ψ ihφ ihψ =>
    have hpair : Continuous (fun v : α → Bool => (φ.eval v, ψ.eval v)) :=
      ihφ.prodMk ihψ
    exact (continuous_of_discreteTopology (f := fun b : Bool × Bool => !b.1 || b.2)).comp hpair

/-- **Compactness theorem** for classical propositional logic: a set of formulas `T`
is satisfiable if every finite subset of `T` is satisfiable. -/
theorem compactness {T : Set (Form α)} (hfin : FinSat T) : Sat T := by
  let _instTop : TopologicalSpace Bool := ⊥
  have _instDisc : DiscreteTopology Bool := ⟨rfl⟩
  have _instCompB : CompactSpace Bool := Finite.compactSpace
  have _instCompPi : CompactSpace (α → Bool) := Pi.compactSpace
  let F : T → Set (α → Bool) := fun φ => {v | φ.1.eval v = true}
  have hclosed : ∀ φ : T, IsClosed (F φ) := fun φ =>
    isClosed_eq (eval_continuous φ.1) continuous_const
  have hne : (Set.univ ∩ ⋂ φ : T, F φ).Nonempty := by
    apply isCompact_univ.inter_iInter_nonempty F hclosed
    intro u
    let Γ : Finset (Form α) := u.image Subtype.val
    have hΓsub : (↑Γ : Set (Form α)) ⊆ T := by
      intro ψ hψ
      simp only [Γ, Finset.coe_image, Set.mem_image, Finset.mem_coe, Subtype.exists] at hψ
      rcases hψ with ⟨x, hx, _, rfl⟩
      exact hx
    obtain ⟨v, hv⟩ := hfin Γ hΓsub
    refine ⟨v, Set.mem_univ v, ?_⟩
    simp only [Set.mem_iInter, F, Set.mem_ofPred_eq]
    intro φ hφ
    apply hv φ.1
    simp only [Γ, Finset.mem_coe, Finset.mem_image]
    exact ⟨φ, hφ, rfl⟩
  obtain ⟨v, _, hv⟩ := hne
  refine ⟨v, fun ψ hψ => ?_⟩
  have := Set.mem_iInter.mp hv ⟨ψ, hψ⟩
  simpa [F] using this

/-- A set of formulas is satisfiable iff it is finitely satisfiable. -/
theorem sat_iff_finSat (T : Set (Form α)) : Sat T ↔ FinSat T :=
  ⟨fun ⟨v, hv⟩ _Γ hΓ => ⟨v, fun φ hφ => hv φ (hΓ hφ)⟩, compactness⟩

/-! ### 3. Robinson's Joint Consistency Theorem -/

/-- **Robinson's joint consistency theorem** (weak compatibility hypothesis):
if `T₁` is a satisfiable `L₁`-theory, `T₂` is a satisfiable `L₂`-theory, and there is no
`(L₁ ∩ L₂)`-formula `θ` such that `T₁ ⊨ₛ θ` and `T₂ ⊨ₛ ¬θ`, then `T₁ ∪ T₂` is satisfiable. -/
theorem robinson_joint_consistency_weak
    (L₁ L₂ : Set α) (T₁ T₂ : Set (Form α))
    (hL₁ : ∀ φ ∈ T₁, (φ.vars : Set α) ⊆ L₁)
    (hL₂ : ∀ φ ∈ T₂, (φ.vars : Set α) ⊆ L₂)
    (_hSat₁ : Sat T₁) (_hSat₂ : Sat T₂)
    (hCompat : ∀ θ : Form α, (θ.vars : Set α) ⊆ L₁ ∩ L₂ →
      EntailsSet T₁ θ → ¬ EntailsSet T₂ θ.neg) :
    Sat (T₁ ∪ T₂) := by
  classical
  apply compactness
  intro Γ hΓ
  let Γ₁ : Finset (Form α) := Γ.filter (· ∈ T₁)
  let Γ₂ : Finset (Form α) := Γ.filter (· ∈ T₂)
  have hΓ₁_sub : ∀ φ ∈ Γ₁, φ ∈ T₁ := fun φ hφ => (Finset.mem_filter.mp hφ).2
  have hΓ₂_sub : ∀ φ ∈ Γ₂, φ ∈ T₂ := fun φ hφ => (Finset.mem_filter.mp hφ).2
  by_contra hunsat
  have hent : (conj Γ₁).Entails (conj Γ₂).neg := by
    intro v hv1
    simp only [Form.eval_neg, Bool.not_eq_true']
    by_contra hv2
    have hv2' : (conj Γ₂).eval v = true := by
      cases h : (conj Γ₂).eval v
      · exact absurd h hv2
      · rfl
    apply hunsat
    refine ⟨v, fun φ hφ => ?_⟩
    rcases hΓ hφ with h1 | h2
    · exact (eval_conj v Γ₁).mp hv1 φ (Finset.mem_filter.mpr ⟨hφ, h1⟩)
    · exact (eval_conj v Γ₂).mp hv2' φ (Finset.mem_filter.mpr ⟨hφ, h2⟩)
  obtain ⟨θ, hθvars, hθ1, hθ2⟩ := craig_interpolation_semantic _ _ hent
  have hθ_sig : (θ.vars : Set α) ⊆ L₁ ∩ L₂ := by
    intro x hx
    have hx' := Finset.mem_inter.mp (hθvars (Finset.mem_coe.mp hx))
    refine ⟨?_, ?_⟩
    · apply vars_conj_subset L₁ Γ₁ (fun φ hφ => hL₁ φ (hΓ₁_sub φ hφ))
      exact Finset.mem_coe.mpr hx'.1
    · have hneg_vars : (conj Γ₂).neg.vars = (conj Γ₂).vars := by
        simp [Form.neg, Form.vars]
      rw [hneg_vars] at hx'
      apply vars_conj_subset L₂ Γ₂ (fun φ hφ => hL₂ φ (hΓ₂_sub φ hφ))
      exact Finset.mem_coe.mpr hx'.2
  have hT₁_ent : EntailsSet T₁ θ := by
    intro v hv
    apply hθ1
    rw [eval_conj]
    intro φ hφ
    exact hv φ (hΓ₁_sub φ hφ)
  have hT₂_ent : EntailsSet T₂ θ.neg := by
    intro v hv
    have h2 : (conj Γ₂).eval v = true := by
      rw [eval_conj]
      intro φ hφ
      exact hv φ (hΓ₂_sub φ hφ)
    by_contra hθv
    have hθv' : θ.eval v = true := by
      simp only [Form.eval_neg, Bool.not_eq_true'] at hθv
      cases h : θ.eval v
      · exact absurd h hθv
      · rfl
    have hneg2 := hθ2 v hθv'
    simp only [Form.eval_neg, h2] at hneg2
    contradiction
  exact hCompat θ hθ_sig hT₁_ent hT₂_ent

/-- **Robinson's joint consistency theorem**:
if `T₁` is a satisfiable `L₁`-theory, `T₂` is a satisfiable `L₂`-theory, and `T₁` and `T₂`
agree on all `(L₁ ∩ L₂)`-consequences (`∀ θ, (θ.vars : Set α) ⊆ L₁ ∩ L₂ → (T₁ ⊨ₛ θ ↔ T₂ ⊨ₛ θ)`),
then `T₁ ∪ T₂` is satisfiable. -/
theorem robinson_joint_consistency
    (L₁ L₂ : Set α) (T₁ T₂ : Set (Form α))
    (hL₁ : ∀ φ ∈ T₁, (φ.vars : Set α) ⊆ L₁)
    (hL₂ : ∀ φ ∈ T₂, (φ.vars : Set α) ⊆ L₂)
    (_hSat₁ : Sat T₁) (hSat₂ : Sat T₂)
    (hAgree : ∀ θ : Form α, (θ.vars : Set α) ⊆ L₁ ∩ L₂ →
      (EntailsSet T₁ θ ↔ EntailsSet T₂ θ)) :
    Sat (T₁ ∪ T₂) := by
  apply robinson_joint_consistency_weak L₁ L₂ T₁ T₂ hL₁ hL₂ _hSat₁ hSat₂
  intro θ hθ h1 h2
  have hT₂θ : EntailsSet T₂ θ := (hAgree θ hθ).mp h1
  obtain ⟨v, hv⟩ := hSat₂
  have hv1 := hT₂θ v hv
  have hv2 := h2 v hv
  simp [hv1] at hv2

/-- Syntactic consistency of a theory `T`: no finite conjunction of formulas in `T`
proves `⊥` in the Hilbert calculus `CraigInterpolation.Prov`. -/
def SynConsistent (T : Set (Form α)) : Prop :=
  ∀ Γ : Finset (Form α), (↑Γ : Set (Form α)) ⊆ T → ¬ Prov (conj Γ).neg

lemma synConsistent_iff_sat (T : Set (Form α)) : SynConsistent T ↔ Sat T := by
  constructor
  · intro hcons
    apply compactness
    intro Γ hΓ
    by_contra hunsat
    have hvalid : Form.Valid (conj Γ).neg := by
      intro v
      simp only [Form.eval_neg, Bool.not_eq_true']
      by_contra hv
      have hv' : (conj Γ).eval v = true := by
        cases h : (conj Γ).eval v
        · exact absurd h hv
        · rfl
      exact hunsat ⟨v, fun φ hφ => (eval_conj v Γ).mp hv' φ hφ⟩
    exact hcons Γ hΓ (completeness hvalid)
  · intro ⟨v, hv⟩ Γ hΓ hprov
    have hsound := soundness hprov v
    have hconj : (conj Γ).eval v = true := (eval_conj v Γ).mpr fun φ hφ => hv φ (hΓ hφ)
    simp [hconj] at hsound

/-- **Robinson's joint consistency theorem** (syntactic consistency form):
if `T₁` and `T₂` are syntactically consistent `L₁`- and `L₂`-theories agreeing on all
`(L₁ ∩ L₂)`-consequences, then `T₁ ∪ T₂` is syntactically consistent. -/
theorem robinson_joint_consistency_syntactic
    (L₁ L₂ : Set α) (T₁ T₂ : Set (Form α))
    (hL₁ : ∀ φ ∈ T₁, (φ.vars : Set α) ⊆ L₁)
    (hL₂ : ∀ φ ∈ T₂, (φ.vars : Set α) ⊆ L₂)
    (hCon₁ : SynConsistent T₁) (hCon₂ : SynConsistent T₂)
    (hAgree : ∀ θ : Form α, (θ.vars : Set α) ⊆ L₁ ∩ L₂ →
      (EntailsSet T₁ θ ↔ EntailsSet T₂ θ)) :
    SynConsistent (T₁ ∪ T₂) := by
  rw [synConsistent_iff_sat] at hCon₁ hCon₂ ⊢
  exact robinson_joint_consistency L₁ L₂ T₁ T₂ hL₁ hL₂ hCon₁ hCon₂ hAgree

/-! ### 4. Equivalence of Robinson's Joint Consistency and Craig's Interpolation -/

/-- Abstract statement of **Robinson's joint consistency property** for variable type `α`. -/
def RobinsonProperty (α : Type*) [DecidableEq α] : Prop :=
  ∀ (L₁ L₂ : Set α) (T₁ T₂ : Set (Form α)),
    (∀ φ ∈ T₁, (φ.vars : Set α) ⊆ L₁) →
    (∀ φ ∈ T₂, (φ.vars : Set α) ⊆ L₂) →
    Sat T₁ → Sat T₂ →
    (∀ θ : Form α, (θ.vars : Set α) ⊆ L₁ ∩ L₂ → (EntailsSet T₁ θ ↔ EntailsSet T₂ θ)) →
    Sat (T₁ ∪ T₂)

/-- Abstract statement of **Craig's interpolation property** for variable type `α`. -/
def CraigProperty (α : Type*) [DecidableEq α] : Prop :=
  ∀ {φ ψ : Form α}, φ.Entails ψ →
    ∃ θ : Form α, θ.vars ⊆ φ.vars ∩ ψ.vars ∧ φ.Entails θ ∧ θ.Entails ψ

/-- From **Craig's interpolation** (plus compactness), **Robinson's joint consistency** follows. -/
theorem robinson_of_craig (hCraig : CraigProperty α) : RobinsonProperty α := by
  intro L₁ L₂ T₁ T₂ hL₁ hL₂ hSat₁ hSat₂ hAgree
  classical
  apply compactness
  intro Γ hΓ
  let Γ₁ : Finset (Form α) := Γ.filter (· ∈ T₁)
  let Γ₂ : Finset (Form α) := Γ.filter (· ∈ T₂)
  have hΓ₁_sub : ∀ φ ∈ Γ₁, φ ∈ T₁ := fun φ hφ => (Finset.mem_filter.mp hφ).2
  have hΓ₂_sub : ∀ φ ∈ Γ₂, φ ∈ T₂ := fun φ hφ => (Finset.mem_filter.mp hφ).2
  by_contra hunsat
  have hent : (conj Γ₁).Entails (conj Γ₂).neg := by
    intro v hv1
    simp only [Form.eval_neg, Bool.not_eq_true']
    by_contra hv2
    have hv2' : (conj Γ₂).eval v = true := by
      cases h : (conj Γ₂).eval v
      · exact absurd h hv2
      · rfl
    apply hunsat
    refine ⟨v, fun φ hφ => ?_⟩
    rcases hΓ hφ with h1 | h2
    · exact (eval_conj v Γ₁).mp hv1 φ (Finset.mem_filter.mpr ⟨hφ, h1⟩)
    · exact (eval_conj v Γ₂).mp hv2' φ (Finset.mem_filter.mpr ⟨hφ, h2⟩)
  obtain ⟨θ, hθvars, hθ1, hθ2⟩ := hCraig hent
  have hθ_sig : (θ.vars : Set α) ⊆ L₁ ∩ L₂ := by
    intro x hx
    have hx' := Finset.mem_inter.mp (hθvars (Finset.mem_coe.mp hx))
    refine ⟨?_, ?_⟩
    · apply vars_conj_subset L₁ Γ₁ (fun φ hφ => hL₁ φ (hΓ₁_sub φ hφ))
      exact Finset.mem_coe.mpr hx'.1
    · have hneg_vars : (conj Γ₂).neg.vars = (conj Γ₂).vars := by
        simp [Form.neg, Form.vars]
      rw [hneg_vars] at hx'
      apply vars_conj_subset L₂ Γ₂ (fun φ hφ => hL₂ φ (hΓ₂_sub φ hφ))
      exact Finset.mem_coe.mpr hx'.2
  have hT₁_ent : EntailsSet T₁ θ := fun v hv =>
    hθ1 v ((eval_conj v Γ₁).mpr fun φ hφ => hv φ (hΓ₁_sub φ hφ))
  have hT₂_ent : EntailsSet T₂ θ := (hAgree θ hθ_sig).mp hT₁_ent
  obtain ⟨v, hv⟩ := hSat₂
  have hθv : θ.eval v = true := hT₂_ent v hv
  have hneg2 := hθ2 v hθv
  have h2 : (conj Γ₂).eval v = true := (eval_conj v Γ₂).mpr fun φ hφ => hv φ (hΓ₂_sub φ hφ)
  simp [h2] at hneg2

/-- From **Robinson's joint consistency** (plus compactness), **Craig's interpolation** follows. -/
theorem craig_of_robinson (hRob : RobinsonProperty α) : CraigProperty α := by
  intro φ ψ hent
  classical
  by_cases hφ_sat : ∃ v : α → Bool, φ.eval v = true
  · by_cases hψ_unsat : ∀ v : α → Bool, ψ.eval v = true
    · refine ⟨Form.top, ?_, ?_, ?_⟩
      · simp [Form.top, Form.vars]
      · intro v _; simp
      · intro v _; exact hψ_unsat v
    · let L₁ : Set α := (φ.vars : Set α)
      let L₂ : Set α := (ψ.vars : Set α)
      let T₀ : Set (Form α) := {θ : Form α | (θ.vars : Set α) ⊆ L₁ ∩ L₂ ∧ φ.Entails θ}
      have hT₀_unsat : ¬ Sat (T₀ ∪ {ψ.neg}) := by
        intro ⟨v, hv⟩
        let Th₀ : Set (Form α) := {χ : Form α | (χ.vars : Set α) ⊆ L₁ ∩ L₂ ∧ χ.eval v = true}
        let T₁ : Set (Form α) := insert φ Th₀
        let T₂ : Set (Form α) := insert ψ.neg Th₀
        have hL₁ : ∀ χ ∈ T₁, (χ.vars : Set α) ⊆ L₁ := by
          intro χ hχ
          rcases hχ with rfl | hχ
          · exact Set.Subset.rfl
          · exact hχ.1.trans Set.inter_subset_left
        have hL₂ : ∀ χ ∈ T₂, (χ.vars : Set α) ⊆ L₂ := by
          intro χ hχ
          rcases hχ with rfl | hχ
          · simp [L₂, Form.neg, Form.vars]
          · exact hχ.1.trans Set.inter_subset_right
        have hSat₁ : Sat T₁ := by
          apply compactness
          intro Δ hΔ
          by_contra hΔ_unsat
          let Δ₀ : Finset (Form α) := Δ.filter (· ∈ Th₀)
          have hΔ₀_sub : ∀ χ ∈ Δ₀, χ ∈ Th₀ := fun χ hχ => (Finset.mem_filter.mp hχ).2
          have hφ_ent_neg : φ.Entails (conj Δ₀).neg := by
            intro w hw
            simp only [Form.eval_neg, Bool.not_eq_true']
            by_contra hwΔ
            have hwΔ' : (conj Δ₀).eval w = true := by
              cases h : (conj Δ₀).eval w
              · exact absurd h hwΔ
              · rfl
            apply hΔ_unsat
            refine ⟨w, fun χ hχ => ?_⟩
            rcases hΔ hχ with rfl | hχ0
            · exact hw
            · exact (eval_conj w Δ₀).mp hwΔ' χ (Finset.mem_filter.mpr ⟨hχ, hχ0⟩)
          have hneg_in_T₀ : (conj Δ₀).neg ∈ T₀ := by
            refine ⟨?_, hφ_ent_neg⟩
            have hvars : ((conj Δ₀).neg.vars : Set α) = ((conj Δ₀).vars : Set α) := by
              simp [Form.neg, Form.vars]
            rw [hvars]
            exact vars_conj_subset (L₁ ∩ L₂) Δ₀ (fun χ hχ => (hΔ₀_sub χ hχ).1)
          have hv_neg : (conj Δ₀).neg.eval v = true := hv _ (Or.inl hneg_in_T₀)
          have hv_pos : (conj Δ₀).eval v = true :=
            (eval_conj v Δ₀).mpr fun χ hχ => (hΔ₀_sub χ hχ).2
          simp [hv_pos] at hv_neg
        have hSat₂ : Sat T₂ := by
          refine ⟨v, fun χ hχ => ?_⟩
          rcases hχ with rfl | hχ
          · exact hv _ (Or.inr rfl)
          · exact hχ.2
        have hAgree : ∀ θ : Form α, (θ.vars : Set α) ⊆ L₁ ∩ L₂ →
            (EntailsSet T₁ θ ↔ EntailsSet T₂ θ) := by
          intro θ hθ
          constructor
          · intro hT₁θ w hw
            by_cases hθv : θ.eval v = true
            · have hθ_in : θ ∈ Th₀ := ⟨hθ, hθv⟩
              exact hw θ (Or.inr hθ_in)
            · have hneg_in : θ.neg ∈ Th₀ := by
                refine ⟨?_, ?_⟩
                · simpa [Form.neg, Form.vars] using hθ
                · simp only [Form.eval_neg, Bool.not_eq_true']
                  cases h : θ.eval v
                  · rfl
                  · exact absurd h hθv
              obtain ⟨u, hu⟩ := hSat₁
              have h1 := hT₁θ u hu
              have h2 := hu θ.neg (Or.inr hneg_in)
              simp [h1] at h2
          · intro hT₂θ w hw
            by_cases hθv : θ.eval v = true
            · have hθ_in : θ ∈ Th₀ := ⟨hθ, hθv⟩
              exact hw θ (Or.inr hθ_in)
            · have hneg_in : θ.neg ∈ Th₀ := by
                refine ⟨?_, ?_⟩
                · simpa [Form.neg, Form.vars] using hθ
                · simp only [Form.eval_neg, Bool.not_eq_true']
                  cases h : θ.eval v
                  · rfl
                  · exact absurd h hθv
              have h1 := hT₂θ v (fun χ hχ => by
                rcases hχ with rfl | hχ
                · exact hv _ (Or.inr rfl)
                · exact hχ.2)
              exact absurd h1 hθv
        obtain ⟨w, hw⟩ := hRob L₁ L₂ T₁ T₂ hL₁ hL₂ hSat₁ hSat₂ hAgree
        have hwφ : φ.eval w = true := hw φ (Or.inl (Or.inl rfl))
        have hwψ : ψ.neg.eval w = true := hw ψ.neg (Or.inr (Or.inl rfl))
        have hwψ' : ψ.eval w = true := hent w hwφ
        simp [hwψ'] at hwψ
      have hfin_unsat : ¬ FinSat (T₀ ∪ {ψ.neg}) := fun h => hT₀_unsat (compactness h)
      simp only [FinSat, not_forall] at hfin_unsat
      rcases hfin_unsat with ⟨Γ, hΓ, hΓ_unsat⟩
      let Δ : Finset (Form α) := Γ.filter (· ∈ T₀)
      have hΔ_sub : ∀ δ ∈ Δ, δ ∈ T₀ := fun δ hδ => (Finset.mem_filter.mp hδ).2
      refine ⟨conj Δ, ?_, ?_, ?_⟩
      · have hsub : ((conj Δ).vars : Set α) ⊆ L₁ ∩ L₂ :=
          vars_conj_subset (L₁ ∩ L₂) Δ (fun δ hδ => (hΔ_sub δ hδ).1)
        intro x hx
        have hx' := hsub hx
        simpa [L₁, L₂] using hx'
      · intro v hv
        rw [eval_conj]
        intro δ hδ
        exact (hΔ_sub δ hδ).2 v hv
      · intro v hv
        by_contra hψv
        apply hΓ_unsat
        refine ⟨v, fun χ hχ => ?_⟩
        rcases hΓ hχ with h0 | hneg
        · exact (eval_conj v Δ).mp hv χ (Finset.mem_filter.mpr ⟨hχ, h0⟩)
        · rw [Set.mem_singleton_iff] at hneg
          rw [hneg]
          simp only [Form.eval_neg, Bool.not_eq_true']
          cases h : ψ.eval v
          · rfl
          · exact absurd h hψv
  · refine ⟨Form.bot, ?_, ?_, ?_⟩
    · simp
    · intro v hv
      exact absurd ⟨v, hv⟩ hφ_sat
    · intro v hv
      simp at hv

/-- **Equivalence theorem**: For any variable type `α`, Robinson's joint consistency theorem
is equivalent to Craig's interpolation theorem (via compactness). -/
theorem robinson_iff_craig : RobinsonProperty α ↔ CraigProperty α :=
  ⟨craig_of_robinson, robinson_of_craig⟩

end

end RobinsonConsistency
