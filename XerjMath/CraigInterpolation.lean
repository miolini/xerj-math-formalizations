/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic

/-!
# Craig's Interpolation Theorem (Q5180651)

This file formalizes **Craig's interpolation theorem** for classical propositional logic,
along with syntactic completeness and **Beth's definability theorem** as a corollary.

## Main definitions and results

* `CraigInterpolation.Form`: propositional formulas over a variable type `α` (`⊥`, `var`, `imp`,
  with derived `neg`, `top`, `or`, `and`, `iff`).
* `CraigInterpolation.Form.eval`: truth-value evaluation under a valuation `v : α → Bool`.
* `CraigInterpolation.Form.vars`: the finite set of propositional variables occurring in a formula.
* `CraigInterpolation.Form.Entails` (`φ ⊨ ψ`) and `CraigInterpolation.Form.Valid` (`⊨ φ`).
* `CraigInterpolation.Form.subst`: substituting a Boolean constant for a variable `p`.
* `CraigInterpolation.craig_interpolation_semantic`: constructive **Craig's interpolation
  theorem** — if `φ ⊨ ψ`, there exists an interpolant `θ` with `θ.vars ⊆ φ.vars ∩ ψ.vars`,
  `φ ⊨ θ`, and `θ ⊨ ψ`.
* `CraigInterpolation.Prov`: Hilbert-style classical propositional calculus (`K`, `S`, `EFQ`,
  `DNE`, `MP`), with `soundness`, `completeness`, and `craig_interpolation_syntactic`.
* `CraigInterpolation.beth_definability`: **Beth's definability theorem** — if a theory `Γ`
  implicitly defines variable `p` (i.e. `Γ ⋀ Γ[p↦p'] ⊨ (p ↔ p')` for a fresh `p'`), then `Γ`
  explicitly defines `p` via a formula `θ` with `θ.vars ⊆ Γ.vars \ {p}` and `Γ ⊨ (p ↔ θ)`.
-/

namespace CraigInterpolation

@[expose] public section

/-! ### 1. Propositional Formulas, Semantics, and Substitution -/

/-- Classical propositional formulas over a variable type `α`. -/
inductive Form (α : Type*) : Type _
  | bot : Form α
  | var (a : α) : Form α
  | imp (φ ψ : Form α) : Form α
  deriving DecidableEq

namespace Form

variable {α : Type*}

/-- Negation `¬φ` defined as `φ → ⊥`. -/
def neg (φ : Form α) : Form α :=
  imp φ bot

/-- Truth `⊤` defined as `⊥ → ⊥`. -/
def top : Form α :=
  imp bot bot

/-- Disjunction `φ ∨ ψ` defined as `(φ → ⊥) → ψ`. -/
def or (φ ψ : Form α) : Form α :=
  imp (neg φ) ψ

/-- Conjunction `φ ∧ ψ` defined as `¬(φ → ¬ψ)`. -/
def and (φ ψ : Form α) : Form α :=
  neg (imp φ (neg ψ))

/-- Biconditional `φ ↔ ψ` defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : Form α) : Form α :=
  and (imp φ ψ) (imp ψ φ)

/-- Evaluate a formula under a Boolean valuation `v : α → Bool`. -/
def eval (v : α → Bool) : Form α → Bool
  | bot => false
  | var a => v a
  | imp φ ψ => !(eval v φ) || eval v ψ

@[simp]
lemma eval_bot (v : α → Bool) : eval v (bot : Form α) = false := rfl

@[simp]
lemma eval_var (v : α → Bool) (a : α) : eval v (var a) = v a := rfl

@[simp]
lemma eval_imp (v : α → Bool) (φ ψ : Form α) :
    eval v (imp φ ψ) = (!(eval v φ) || eval v ψ) := rfl

@[simp]
lemma eval_neg (v : α → Bool) (φ : Form α) :
    eval v (neg φ) = !(eval v φ) := by
  simp [neg]

@[simp]
lemma eval_top (v : α → Bool) : eval v (top : Form α) = true := rfl

@[simp]
lemma eval_or (v : α → Bool) (φ ψ : Form α) :
    eval v (or φ ψ) = (eval v φ || eval v ψ) := by
  simp [or]

@[simp]
lemma eval_and (v : α → Bool) (φ ψ : Form α) :
    eval v (and φ ψ) = (eval v φ && eval v ψ) := by
  cases hφ : eval v φ <;> cases hψ : eval v ψ <;> simp [and, hφ, hψ]

@[simp]
lemma eval_iff (v : α → Bool) (φ ψ : Form α) :
    eval v (iff φ ψ) = (eval v φ == eval v ψ) := by
  cases hφ : eval v φ <;> cases hψ : eval v ψ <;> simp [iff, hφ, hψ]

/-- Semantic validity: `φ` evaluates to `true` under every valuation. -/
def Valid (φ : Form α) : Prop :=
  ∀ v : α → Bool, eval v φ = true

/-- Semantic entailment: every valuation satisfying `φ` also satisfies `ψ`. -/
def Entails (φ ψ : Form α) : Prop :=
  ∀ v : α → Bool, eval v φ = true → eval v ψ = true

lemma valid_imp_iff_entails (φ ψ : Form α) :
    Valid (imp φ ψ) ↔ Entails φ ψ := by
  constructor
  · intro h v hv
    have := h v
    simp only [eval_imp, hv, Bool.not_true, Bool.false_or] at this
    exact this
  · intro h v
    by_cases hv : eval v φ = true
    · simp [hv, h v hv]
    · simp only [Bool.not_eq_true] at hv
      simp [hv]

/-- The finite set of propositional variables occurring in a formula. -/
def vars [DecidableEq α] : Form α → Finset α
  | bot => ∅
  | var a => {a}
  | imp φ ψ => vars φ ∪ vars ψ

@[simp]
lemma vars_bot [DecidableEq α] : (bot : Form α).vars = ∅ := rfl

@[simp]
lemma vars_var [DecidableEq α] (a : α) : (var a).vars = {a} := rfl

@[simp]
lemma vars_imp [DecidableEq α] (φ ψ : Form α) : (imp φ ψ).vars = φ.vars ∪ ψ.vars := rfl

@[simp]
lemma vars_neg [DecidableEq α] (φ : Form α) : (neg φ).vars = φ.vars := by
  simp [neg]

@[simp]
lemma vars_top [DecidableEq α] : (top : Form α).vars = ∅ := by
  simp [top]

@[simp]
lemma vars_or [DecidableEq α] (φ ψ : Form α) : (or φ ψ).vars = φ.vars ∪ ψ.vars := by
  simp [or]

@[simp]
lemma vars_and [DecidableEq α] (φ ψ : Form α) : (and φ ψ).vars = φ.vars ∪ ψ.vars := by
  simp [and]

@[simp]
lemma vars_iff [DecidableEq α] (φ ψ : Form α) : (iff φ ψ).vars = φ.vars ∪ ψ.vars := by
  ext a
  simp only [iff, vars_and, vars_imp, Finset.mem_union]
  tauto

/-- Coincidence lemma: evaluation depends only on the values of variables in `φ.vars`. -/
lemma eval_eq_of_eqOn [DecidableEq α] {v w : α → Bool} (φ : Form α)
    (h : ∀ a ∈ φ.vars, v a = w a) : eval v φ = eval w φ := by
  induction φ with
  | bot => rfl
  | var a => exact h a (by simp)
  | imp φ ψ ih₁ ih₂ =>
    simp only [eval_imp]
    rw [ih₁ (fun a ha => h a (Finset.mem_union_left _ ha)),
        ih₂ (fun a ha => h a (Finset.mem_union_right _ ha))]

/-- Substitute variable `p` with a Boolean constant `b` (`top` or `bot`). -/
def subst [DecidableEq α] (p : α) (b : Bool) : Form α → Form α
  | bot => bot
  | var a => if a = p then (if b then top else bot) else var a
  | imp φ ψ => imp (subst p b φ) (subst p b ψ)

lemma eval_subst [DecidableEq α] (p : α) (b : Bool) (v : α → Bool) (φ : Form α) :
    eval v (φ.subst p b) = eval (fun a => if a = p then b else v a) φ := by
  induction φ with
  | bot => rfl
  | var a =>
    by_cases ha : a = p
    · subst ha
      cases b <;> simp [subst]
    · simp [subst, ha]
  | imp φ ψ ih₁ ih₂ =>
    simp [subst, ih₁, ih₂]

lemma vars_subst_subset [DecidableEq α] (p : α) (b : Bool) (φ : Form α) :
    (φ.subst p b).vars ⊆ φ.vars \ {p} := by
  induction φ with
  | bot => simp [subst]
  | var a =>
    by_cases ha : a = p
    · subst ha; cases b <;> simp [subst]
    · simp [subst, ha]
  | imp φ ψ ih₁ ih₂ =>
    intro a ha
    simp only [subst, vars_imp, Finset.mem_union] at ha
    rcases ha with ha | ha
    · have := ih₁ ha
      simp only [Finset.mem_sdiff, Finset.mem_singleton, vars_imp, Finset.mem_union] at this ⊢
      exact ⟨Or.inl this.1, this.2⟩
    · have := ih₂ ha
      simp only [Finset.mem_sdiff, Finset.mem_singleton, vars_imp, Finset.mem_union] at this ⊢
      exact ⟨Or.inr this.1, this.2⟩

/-- Rename variable `p` to `q` in a formula. -/
def rename [DecidableEq α] (p q : α) : Form α → Form α
  | bot => bot
  | var a => if a = p then var q else var a
  | imp φ ψ => imp (rename p q φ) (rename p q ψ)

lemma eval_rename [DecidableEq α] (p q : α) (v : α → Bool) (φ : Form α) :
    eval v (φ.rename p q) = eval (fun a => if a = p then v q else v a) φ := by
  induction φ with
  | bot => rfl
  | var a =>
    by_cases ha : a = p
    · simp [rename, ha]
    · simp [rename, ha]
  | imp φ ψ ih₁ ih₂ =>
    simp [rename, ih₁, ih₂]

lemma vars_rename_subset [DecidableEq α] (p q : α) (φ : Form α) :
    (φ.rename p q).vars ⊆ (φ.vars \ {p}) ∪ {q} := by
  induction φ with
  | bot => simp [rename]
  | var a =>
    by_cases ha : a = p
    · simp [rename, ha]
    · simp [rename, ha]
  | imp φ ψ ih₁ ih₂ =>
    intro a ha
    simp only [rename, vars_imp, Finset.mem_union] at ha
    rcases ha with ha | ha
    · have := ih₁ ha
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, vars_imp] at this ⊢
      rcases this with ⟨h1, h2⟩ | hq
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr hq
    · have := ih₂ ha
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, vars_imp] at this ⊢
      rcases this with ⟨h1, h2⟩ | hq
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr hq

end Form

/-! ### 2. Semantic Craig Interpolation (Constructive) -/

/-- Eliminate a variable `p` from `φ` by Boolean disjunction `φ[p := ⊤] ∨ φ[p := ⊥]`. -/
def elimVar {α : Type*} [DecidableEq α] (p : α) (φ : Form α) : Form α :=
  Form.or (φ.subst p true) (φ.subst p false)

lemma elimVar_vars_subset {α : Type*} [DecidableEq α] (p : α) (φ : Form α) :
    (elimVar p φ).vars ⊆ φ.vars \ {p} := by
  intro a ha
  simp only [elimVar, Form.vars_or, Finset.mem_union] at ha
  rcases ha with ha | ha
  · exact Form.vars_subst_subset p true φ ha
  · exact Form.vars_subst_subset p false φ ha

lemma entails_elimVar {α : Type*} [DecidableEq α] (p : α) (φ : Form α) :
    Form.Entails φ (elimVar p φ) := by
  intro v hv
  simp only [elimVar, Form.eval_or, Form.eval_subst, Bool.or_eq_true]
  by_cases hp : v p = true
  · left
    have hfun : (fun a => if a = p then true else v a) = v := by
      funext a
      by_cases ha : a = p
      · subst ha; simp [hp]
      · simp [ha]
    rw [hfun]
    exact hv
  · right
    simp only [Bool.not_eq_true] at hp
    have hfun : (fun a => if a = p then false else v a) = v := by
      funext a
      by_cases ha : a = p
      · subst ha; simp [hp]
      · simp [ha]
    rw [hfun]
    exact hv

lemma elimVar_entails_of_not_mem {α : Type*} [DecidableEq α] {p : α} {φ ψ : Form α}
    (hp : p ∉ ψ.vars) (h : Form.Entails φ ψ) :
    Form.Entails (elimVar p φ) ψ := by
  intro v hv
  simp only [elimVar, Form.eval_or, Form.eval_subst, Bool.or_eq_true] at hv
  rcases hv with ht | hf
  · have hψ : Form.eval (fun a => if a = p then true else v a) ψ = true := h _ ht
    have hEq : Form.eval (fun a => if a = p then true else v a) ψ = Form.eval v ψ :=
      Form.eval_eq_of_eqOn ψ (fun a ha => by
        have hne : a ≠ p := fun hap => hp (hap ▸ ha)
        simp [hne])
    rw [hEq] at hψ
    exact hψ
  · have hψ : Form.eval (fun a => if a = p then false else v a) ψ = true := h _ hf
    have hEq : Form.eval (fun a => if a = p then false else v a) ψ = Form.eval v ψ :=
      Form.eval_eq_of_eqOn ψ (fun a ha => by
        have hne : a ≠ p := fun hap => hp (hap ▸ ha)
        simp [hne])
    rw [hEq] at hψ
    exact hψ

/-- **Craig's Interpolation Theorem (Semantic Form, Constructive)**:
    If `φ ⊨ ψ`, then there exists an interpolant formula `θ` such that
    `θ.vars ⊆ φ.vars ∩ ψ.vars`, `φ ⊨ θ`, and `θ ⊨ ψ`. -/
theorem craig_interpolation_semantic {α : Type*} [DecidableEq α] (φ ψ : Form α)
    (h : Form.Entails φ ψ) :
    ∃ θ : Form α, θ.vars ⊆ φ.vars ∩ ψ.vars ∧ Form.Entails φ θ ∧ Form.Entails θ ψ := by
  suffices key : ∀ n : ℕ, ∀ φ' : Form α,
      (φ'.vars \ ψ.vars).card ≤ n →
      φ'.vars ∩ ψ.vars ⊆ φ.vars ∩ ψ.vars →
      Form.Entails φ φ' → Form.Entails φ' ψ →
      ∃ θ : Form α, θ.vars ⊆ φ.vars ∩ ψ.vars ∧ Form.Entails φ θ ∧ Form.Entails θ ψ by
    exact key (φ.vars \ ψ.vars).card φ le_rfl (fun _ ha => ha) (fun _ hv => hv) h
  intro n
  induction n with
  | zero =>
    intro φ' hcard hsub h1 h2
    have hempty : φ'.vars \ ψ.vars = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hvars : φ'.vars ⊆ ψ.vars := Finset.sdiff_eq_empty_iff_subset.mp hempty
    refine ⟨φ', ?_, h1, h2⟩
    intro a ha
    exact hsub (Finset.mem_inter.mpr ⟨ha, hvars ha⟩)
  | succ n ih =>
    intro φ' hcard hsub h1 h2
    by_cases hempty : (φ'.vars \ ψ.vars).Nonempty
    · rcases hempty with ⟨p, hp⟩
      have hp_mem : p ∈ φ'.vars := (Finset.mem_sdiff.mp hp).1
      have hp_not : p ∉ ψ.vars := (Finset.mem_sdiff.mp hp).2
      have hcard' : ((elimVar p φ').vars \ ψ.vars).card ≤ n := by
        have hsub_sdiff : (elimVar p φ').vars \ ψ.vars ⊆ (φ'.vars \ ψ.vars).erase p := by
          intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_erase] at ha ⊢
          have ha' := Finset.mem_sdiff.mp (elimVar_vars_subset p φ' ha.1)
          exact ⟨Finset.notMem_singleton.mp ha'.2, ha'.1, ha.2⟩
        have hlt : ((φ'.vars \ ψ.vars).erase p).card < (φ'.vars \ ψ.vars).card :=
          Finset.card_erase_lt_of_mem hp
        have hle := Finset.card_le_card hsub_sdiff
        omega
      have hsub' : (elimVar p φ').vars ∩ ψ.vars ⊆ φ.vars ∩ ψ.vars := by
        intro a ha
        simp only [Finset.mem_inter] at ha
        have ha' := (Finset.mem_sdiff.mp (elimVar_vars_subset p φ' ha.1)).1
        exact hsub (Finset.mem_inter.mpr ⟨ha', ha.2⟩)
      exact ih (elimVar p φ') hcard' hsub'
        (fun v hv => entails_elimVar p φ' v (h1 v hv))
        (elimVar_entails_of_not_mem hp_not h2)
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hvars : φ'.vars ⊆ ψ.vars := Finset.sdiff_eq_empty_iff_subset.mp hempty
      refine ⟨φ', ?_, h1, h2⟩
      intro a ha
      exact hsub (Finset.mem_inter.mpr ⟨ha, hvars ha⟩)

/-! ### 3. Hilbert Calculus, Completeness, and Syntactic Craig Interpolation -/

/-- Hilbert-style proof system for classical propositional calculus (`K`, `S`, `EFQ`, `DNE`,
    `MP`). -/
inductive Prov {α : Type*} : Form α → Prop
  | axK (φ ψ : Form α) : Prov (Form.imp φ (Form.imp ψ φ))
  | axS (φ ψ χ : Form α) :
      Prov (Form.imp (Form.imp φ (Form.imp ψ χ)) (Form.imp (Form.imp φ ψ) (Form.imp φ χ)))
  | axEFQ (φ : Form α) : Prov (Form.imp Form.bot φ)
  | axDNE (φ : Form α) : Prov (Form.imp (Form.neg (Form.neg φ)) φ)
  | mp {φ ψ : Form α} : Prov (Form.imp φ ψ) → Prov φ → Prov ψ

/-- Soundness of `Prov`: every provable formula is semantically valid. -/
theorem soundness {α : Type*} {φ : Form α} (h : Prov φ) : Form.Valid φ := by
  induction h with
  | axK φ ψ =>
    intro v
    cases hφ : Form.eval v φ <;> cases hψ : Form.eval v ψ <;> simp [hφ, hψ]
  | axS φ ψ χ =>
    intro v
    cases hφ : Form.eval v φ <;> cases hψ : Form.eval v ψ <;> cases hχ : Form.eval v χ <;>
      simp [hφ, hψ, hχ]
  | axEFQ φ =>
    intro v
    simp
  | axDNE φ =>
    intro v
    cases hφ : Form.eval v φ <;> simp [hφ]
  | mp _ _ ih₁ ih₂ =>
    intro v
    have h1 := ih₁ v
    have h2 := ih₂ v
    simp only [Form.eval_imp, h2, Bool.not_true, Bool.false_or] at h1
    exact h1

/-- Context-based Hilbert calculus for classical propositional logic. -/
inductive CtxProv {α : Type*} : List (Form α) → Form α → Prop
  | hyp {Γ : List (Form α)} {φ : Form α} : φ ∈ Γ → CtxProv Γ φ
  | axK {Γ : List (Form α)} (φ ψ : Form α) : CtxProv Γ (Form.imp φ (Form.imp ψ φ))
  | axS {Γ : List (Form α)} (φ ψ χ : Form α) :
      CtxProv Γ (Form.imp (Form.imp φ (Form.imp ψ χ))
        (Form.imp (Form.imp φ ψ) (Form.imp φ χ)))
  | axEFQ {Γ : List (Form α)} (φ : Form α) : CtxProv Γ (Form.imp Form.bot φ)
  | axDNE {Γ : List (Form α)} (φ : Form α) : CtxProv Γ (Form.imp (Form.neg (Form.neg φ)) φ)
  | mp {Γ : List (Form α)} {φ ψ : Form α} :
      CtxProv Γ (Form.imp φ ψ) → CtxProv Γ φ → CtxProv Γ ψ

private lemma ctxProv_id {α : Type*} (Γ : List (Form α)) (φ : Form α) :
    CtxProv Γ (Form.imp φ φ) :=
  CtxProv.mp (CtxProv.mp (CtxProv.axS φ (Form.imp φ φ) φ) (CtxProv.axK φ (Form.imp φ φ)))
    (CtxProv.axK φ φ)

private lemma ctxProv_weaken {α : Type*} {Γ Δ : List (Form α)} {φ : Form α}
    (hsub : ∀ χ ∈ Γ, χ ∈ Δ) (h : CtxProv Γ φ) : CtxProv Δ φ := by
  induction h generalizing Δ with
  | hyp hmem => exact CtxProv.hyp (hsub _ hmem)
  | axK φ ψ => exact CtxProv.axK φ ψ
  | axS φ ψ χ => exact CtxProv.axS φ ψ χ
  | axEFQ φ => exact CtxProv.axEFQ φ
  | axDNE φ => exact CtxProv.axDNE φ
  | mp _ _ ih₁ ih₂ => exact CtxProv.mp (ih₁ hsub) (ih₂ hsub)

private lemma deduction_theorem {α : Type*} {Γ : List (Form α)} {φ ψ : Form α}
    (h : CtxProv (φ :: Γ) ψ) : CtxProv Γ (Form.imp φ ψ) := by
  induction h with
  | hyp hmem =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ctxProv_id Γ _
    · exact CtxProv.mp (CtxProv.axK _ φ) (CtxProv.hyp hmem')
  | axK a b =>
    exact CtxProv.mp (CtxProv.axK _ φ) (CtxProv.axK a b)
  | axS a b c =>
    exact CtxProv.mp (CtxProv.axK _ φ) (CtxProv.axS a b c)
  | axEFQ a =>
    exact CtxProv.mp (CtxProv.axK _ φ) (CtxProv.axEFQ a)
  | axDNE a =>
    exact CtxProv.mp (CtxProv.axK _ φ) (CtxProv.axDNE a)
  | mp _ _ ih₁ ih₂ =>
    exact CtxProv.mp (CtxProv.mp (CtxProv.axS φ _ _) ih₁) ih₂

private lemma ctxProv_to_prov {α : Type*} {φ : Form α} (h : CtxProv [] φ) : Prov φ := by
  induction h with
  | hyp hmem => simp at hmem
  | axK φ ψ => exact Prov.axK φ ψ
  | axS φ ψ χ => exact Prov.axS φ ψ χ
  | axEFQ φ => exact Prov.axEFQ φ
  | axDNE φ => exact Prov.axDNE φ
  | mp _ _ ih₁ ih₂ => exact Prov.mp ih₁ ih₂

private lemma ctxProv_case_split {α : Type*} {Γ : List (Form α)} {p ψ : Form α}
    (h1 : CtxProv (p :: Γ) ψ) (h2 : CtxProv (Form.neg p :: Γ) ψ) : CtxProv Γ ψ := by
  have d1 : CtxProv Γ (Form.imp p ψ) := deduction_theorem h1
  have d2 : CtxProv Γ (Form.imp (Form.neg p) ψ) := deduction_theorem h2
  have hn1 : CtxProv (Form.neg ψ :: Γ) (Form.neg p) :=
    deduction_theorem (CtxProv.mp (CtxProv.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (CtxProv.mp (ctxProv_weaken (fun _ h => by simp [h]) d1) (CtxProv.hyp (List.mem_cons_self ..))))
  have hn2 : CtxProv (Form.neg ψ :: Γ) Form.bot :=
    CtxProv.mp (CtxProv.hyp (List.mem_cons_self ..))
      (CtxProv.mp (ctxProv_weaken (fun _ h => by simp [h]) d2) hn1)
  have hnn : CtxProv Γ (Form.neg (Form.neg ψ)) := deduction_theorem hn2
  exact CtxProv.mp (CtxProv.axDNE ψ) hnn

private lemma ctxProv_eval_truth {α : Type*} [DecidableEq α]
    (v : α → Bool) (Γ : List (Form α)) (φ : Form α)
    (hΓ : ∀ a ∈ φ.vars, (if v a then Form.var a else Form.neg (Form.var a)) ∈ Γ) :
    CtxProv Γ (if Form.eval v φ then φ else Form.neg φ) := by
  induction φ with
  | bot =>
    simp only [Form.eval_bot, Bool.false_eq_true, ↓reduceIte]
    exact ctxProv_id Γ Form.bot
  | var a =>
    simp only [Form.eval_var]
    exact CtxProv.hyp (hΓ a (by simp))
  | imp φ ψ ih₁ ih₂ =>
    have h1 := ih₁ (fun a ha => hΓ a (Finset.mem_union_left _ ha))
    have h2 := ih₂ (fun a ha => hΓ a (Finset.mem_union_right _ ha))
    cases hφ : Form.eval v φ <;> cases hψ : Form.eval v ψ
    · simp only [Form.eval_imp, hφ, hψ, Bool.not_false, Bool.true_or, ↓reduceIte]
      simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h1
      exact deduction_theorem (CtxProv.mp (CtxProv.axEFQ ψ)
        (CtxProv.mp (ctxProv_weaken (fun _ h => by simp [h]) h1) (CtxProv.hyp (List.mem_cons_self ..))))
    · simp only [Form.eval_imp, hφ, hψ, Bool.not_false, Bool.true_or, ↓reduceIte]
      simp only [hψ, ↓reduceIte] at h2
      exact deduction_theorem (ctxProv_weaken (fun _ h => by simp [h]) h2)
    · simp only [Form.eval_imp, hφ, hψ, Bool.not_true, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
      simp only [hφ, ↓reduceIte] at h1
      simp only [hψ, Bool.false_eq_true, ↓reduceIte] at h2
      exact deduction_theorem (CtxProv.mp (ctxProv_weaken (fun _ h => by simp [h]) h2)
        (CtxProv.mp (CtxProv.hyp (List.mem_cons_self ..)) (ctxProv_weaken (fun _ h => by simp [h]) h1)))
    · simp only [Form.eval_imp, hφ, hψ, Bool.not_true, Bool.false_or, ↓reduceIte]
      simp only [hψ, ↓reduceIte] at h2
      exact deduction_theorem (ctxProv_weaken (fun _ h => by simp [h]) h2)

/-- Completeness of `Prov`: every semantically valid formula is provable. -/
theorem completeness {α : Type*} [DecidableEq α] {φ : Form α} (h : Form.Valid φ) : Prov φ := by
  suffices key : ∀ (n : ℕ) (S : Finset α) (v : α → Bool) (Γ : List (Form α)),
      (φ.vars \ S).card ≤ n →
      (∀ a ∈ S, (if v a then Form.var a else Form.neg (Form.var a)) ∈ Γ) →
      CtxProv Γ φ by
    exact ctxProv_to_prov (key φ.vars.card ∅ (fun _ => false) [] (by simp) (fun _ ha => by simp at ha))
  intro n
  induction n with
  | zero =>
    intro S v Γ hcard hΓ
    have hempty : φ.vars \ S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hsub : φ.vars ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hval := ctxProv_eval_truth v Γ φ (fun a ha => hΓ a (hsub ha))
    simpa [h v] using hval
  | succ n ih =>
    intro S v Γ hcard hΓ
    by_cases hne : (φ.vars \ S).Nonempty
    · rcases hne with ⟨p, hp⟩
      have hpS : p ∉ S := (Finset.mem_sdiff.mp hp).2
      have hcard' : (φ.vars \ insert p S).card ≤ n := by
        have heq : φ.vars \ insert p S = (φ.vars \ S).erase p := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [heq]
        have hlt := Finset.card_erase_lt_of_mem hp
        omega
      let vT : α → Bool := fun a => if a = p then true else v a
      let vF : α → Bool := fun a => if a = p then false else v a
      have hT : CtxProv (Form.var p :: Γ) φ := ih (insert p S) vT (Form.var p :: Γ) hcard' (by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haS
        · simp [vT]
        · have hne' : a ≠ p := fun h => hpS (h ▸ haS)
          simp only [vT, hne', ↓reduceIte]
          exact List.mem_cons_of_mem _ (hΓ a haS))
      have hF : CtxProv (Form.neg (Form.var p) :: Γ) φ :=
        ih (insert p S) vF (Form.neg (Form.var p) :: Γ) hcard' (by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | haS
          · simp [vF]
          · have hne' : a ≠ p := fun h => hpS (h ▸ haS)
            simp only [vF, hne', ↓reduceIte]
            exact List.mem_cons_of_mem _ (hΓ a haS))
      exact ctxProv_case_split hT hF
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsub : φ.vars ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hne
      have hval := ctxProv_eval_truth v Γ φ (fun a ha => hΓ a (hsub ha))
      simpa [h v] using hval

/-- **Craig's Interpolation Theorem (Syntactic Form)**:
    If `⊢ φ → ψ`, then there exists an interpolant formula `θ` such that
    `θ.vars ⊆ φ.vars ∩ ψ.vars`, `⊢ φ → θ`, and `⊢ θ → ψ`. -/
theorem craig_interpolation_syntactic {α : Type*} [DecidableEq α] (φ ψ : Form α)
    (h : Prov (Form.imp φ ψ)) :
    ∃ θ : Form α, θ.vars ⊆ φ.vars ∩ ψ.vars ∧ Prov (Form.imp φ θ) ∧ Prov (Form.imp θ ψ) := by
  have hent : Form.Entails φ ψ := (Form.valid_imp_iff_entails φ ψ).mp (soundness h)
  obtain ⟨θ, hvars, h1, h2⟩ := craig_interpolation_semantic φ ψ hent
  refine ⟨θ, hvars, completeness ((Form.valid_imp_iff_entails φ θ).mpr h1),
    completeness ((Form.valid_imp_iff_entails θ ψ).mpr h2)⟩

/-! ### 4. Beth's Definability Theorem -/

/-- **Beth's Definability Theorem**:
    Suppose a propositional theory `Γ` implicitly defines variable `p` — that is, for a fresh
    variable `p' ∉ Γ.vars` (`p' ≠ p`), `Γ ∧ Γ[p ↦ p'] ⊨ (p ↔ p')`.
    Then `Γ` explicitly defines `p`: there exists a formula `θ` using only variables in
    `Γ.vars \ {p}` such that `Γ ⊨ (p ↔ θ)`. -/
theorem beth_definability {α : Type*} [DecidableEq α] (Γ : Form α) (p p' : α)
    (hp' : p' ∉ Γ.vars) (hne : p' ≠ p)
    (himp : Form.Entails (Form.and Γ (Γ.rename p p')) (Form.iff (Form.var p) (Form.var p'))) :
    ∃ θ : Form α, θ.vars ⊆ Γ.vars \ {p} ∧ Form.Entails Γ (Form.iff (Form.var p) θ) := by
  let φ := Form.and Γ (Form.var p)
  let ψ := Form.imp (Γ.rename p p') (Form.var p')
  have hent : Form.Entails φ ψ := by
    intro v hv
    simp only [φ, Form.eval_and, Form.eval_var, Bool.and_eq_true] at hv
    simp only [ψ, Form.eval_imp, Form.eval_var]
    by_cases hΓ' : Form.eval v (Γ.rename p p') = true
    · have hiff := himp v (by simp [Form.eval_and, hv.1, hΓ'])
      simp only [Form.eval_iff, Form.eval_var, hv.2, beq_iff_eq] at hiff
      simp [hΓ', ← hiff]
    · simp only [Bool.not_eq_true] at hΓ'
      simp [hΓ']
  obtain ⟨θ, hvars, h1, h2⟩ := craig_interpolation_semantic φ ψ hent
  have hθ_vars : θ.vars ⊆ Γ.vars \ {p} := by
    intro a ha
    have ha_inter := hvars ha
    have ha_φ := (Finset.mem_inter.mp ha_inter).1
    have ha_ψ := (Finset.mem_inter.mp ha_inter).2
    simp only [φ, Form.vars_and, Form.vars_var, Finset.mem_union, Finset.mem_singleton] at ha_φ
    simp only [ψ, Form.vars_imp, Form.vars_var, Finset.mem_union, Finset.mem_singleton] at ha_ψ
    have ha_ne_p : a ≠ p := by
      intro hap
      subst hap
      rcases ha_ψ with hren | hpp'
      · have hsub := Form.vars_rename_subset a p' Γ hren
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hsub
        rcases hsub with ⟨_, hne_a⟩ | heq
        · simp at hne_a
        · exact hne heq.symm
      · exact hne hpp'.symm
    refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr ha_ne_p⟩
    rcases ha_φ with haΓ | hap
    · exact haΓ
    · exact absurd hap ha_ne_p
  have hp'_not_θ : p' ∉ θ.vars := fun hp'θ => hp' (Finset.mem_sdiff.mp (hθ_vars hp'θ)).1
  refine ⟨θ, hθ_vars, fun v hvΓ => ?_⟩
  simp only [Form.eval_iff, Form.eval_var, beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hvp
    exact h1 v (by simp [φ, hvΓ, hvp])
  · intro hvθ
    let v' : α → Bool := fun a => if a = p' then v p else v a
    have hv'Γ' : Form.eval v' (Γ.rename p p') = true := by
      rw [Form.eval_rename]
      have hEq : Form.eval (fun a => if a = p then v' p' else v' a) Γ = Form.eval v Γ := by
        refine Form.eval_eq_of_eqOn Γ (fun a ha => ?_)
        have ha_ne_p' : a ≠ p' := fun h => hp' (h ▸ ha)
        by_cases hap : a = p
        · subst hap; simp [v']
        · simp [v', hap, ha_ne_p']
      rw [hEq]
      exact hvΓ
    have hv'θ : Form.eval v' θ = true := by
      have hEqθ : Form.eval v' θ = Form.eval v θ :=
        Form.eval_eq_of_eqOn θ (fun a ha => by
          have ha_ne_p' : a ≠ p' := fun h => hp'_not_θ (h ▸ ha)
          simp [v', ha_ne_p'])
      rw [hEqθ]
      exact hvθ
    have hv'ψ := h2 v' hv'θ
    simp only [ψ, Form.eval_imp, hv'Γ', Bool.not_true, Bool.false_or, Form.eval_var] at hv'ψ
    simpa [v'] using hv'ψ

end

end CraigInterpolation
