/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Cut-Elimination Theorem / Gentzen's Hauptsatz (Q376166)

This file formalizes **Gentzen's cut-elimination theorem (Hauptsatz)** for classical
propositional sequent calculus (`LK`), along with the **subformula property** and
**consistency** (`¬ LK [] []`).

## Main definitions and results

* `CutElimination.Form`: propositional formulas (`atom`, `bot`, `neg`, `conj`, `disj`, `imp`)
  with complexity measure `Form.size` and `Form.subformulas`.
* `CutElimination.LK`: classical propositional sequent calculus with structural rules
  (`wkL`, `wkR`, `ctrL`, `ctrR`, `permL`, `permR`) and unrestricted `cut`.
* `CutElimination.CutFree`: cut-free classical propositional sequent calculus.
* `CutElimination.cut_elimination`: **Gentzen's Hauptsatz** (`LK Γ Δ → CutFree Γ Δ`),
  proved via Gentzen's Mix rule (`mix_elim`) and cut-rank reduction (`cut_rank_elim`).
* `CutElimination.CutFreeSub` / `CutElimination.subformula_property`: every cut-free
  derivation of `Γ ⊢ Δ` uses only subformulas of formulas in `Γ` and `Δ`.
* `CutElimination.consistency`: `¬ LK [] []`.
-/

namespace CutElimination

@[expose] public section

/-! ### 1. Propositional Formulas and Subformulas -/

/-- Classical propositional formulas over atomic propositions `α`. -/
inductive Form (α : Type*) : Type _
  | atom (a : α) : Form α
  | bot : Form α
  | neg (φ : Form α) : Form α
  | conj (φ ψ : Form α) : Form α
  | disj (φ ψ : Form α) : Form α
  | imp (φ ψ : Form α) : Form α
  deriving DecidableEq

namespace Form

variable {α : Type*}

/-- Structural complexity (size) of a formula. -/
def size : Form α → ℕ
  | atom _ => 0
  | bot => 0
  | neg φ => φ.size + 1
  | conj φ ψ => φ.size + ψ.size + 1
  | disj φ ψ => φ.size + ψ.size + 1
  | imp φ ψ => φ.size + ψ.size + 1

/-- Finite set of all subformulas of a formula. -/
def subformulas [DecidableEq α] : Form α → Finset (Form α)
  | atom a => {atom a}
  | bot => {bot}
  | neg φ => insert (neg φ) φ.subformulas
  | conj φ ψ => insert (conj φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | disj φ ψ => insert (disj φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | imp φ ψ => insert (imp φ ψ) (φ.subformulas ∪ ψ.subformulas)

lemma self_mem_subformulas [DecidableEq α] (φ : Form α) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

lemma subformulas_trans [DecidableEq α] {φ ψ χ : Form α}
    (h1 : φ ∈ ψ.subformulas) (h2 : ψ ∈ χ.subformulas) : φ ∈ χ.subformulas := by
  induction χ with
  | atom a =>
    simp only [subformulas, Finset.mem_singleton] at h2
    subst h2; exact h1
  | bot =>
    simp only [subformulas, Finset.mem_singleton] at h2
    subst h2; exact h1
  | neg χ ih =>
    simp only [subformulas, Finset.mem_insert] at h2
    rcases h2 with rfl | h2
    · exact h1
    · exact Finset.mem_insert_of_mem (ih h2)
  | conj χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h2
    rcases h2 with rfl | h2 | h2
    · exact h1
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h2))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h2))
  | disj χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h2
    rcases h2 with rfl | h2 | h2
    · exact h1
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h2))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h2))
  | imp χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h2
    rcases h2 with rfl | h2 | h2
    · exact h1
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h2))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h2))

end Form

/-! ### 2. Sequent Calculus `LK` and `CutFree` -/

/-- Classical propositional sequent calculus `LK` with structural rules and unrestricted `cut`. -/
inductive LK {α : Type*} : List (Form α) → List (Form α) → Prop
  | ax (φ : Form α) : LK [φ] [φ]
  | botL : LK [.bot] []
  | wkL {Γ Δ : List (Form α)} (φ : Form α) : LK Γ Δ → LK (φ :: Γ) Δ
  | wkR {Γ Δ : List (Form α)} (φ : Form α) : LK Γ Δ → LK Γ (φ :: Δ)
  | ctrL {Γ Δ : List (Form α)} (φ : Form α) : LK (φ :: φ :: Γ) Δ → LK (φ :: Γ) Δ
  | ctrR {Γ Δ : List (Form α)} (φ : Form α) : LK Γ (φ :: φ :: Δ) → LK Γ (φ :: Δ)
  | permL {Γ Γ' Δ : List (Form α)} : List.Perm Γ Γ' → LK Γ Δ → LK Γ' Δ
  | permR {Γ Δ Δ' : List (Form α)} : List.Perm Δ Δ' → LK Γ Δ → LK Γ Δ'
  | negL {Γ Δ : List (Form α)} {φ : Form α} : LK Γ (φ :: Δ) → LK (.neg φ :: Γ) Δ
  | negR {Γ Δ : List (Form α)} {φ : Form α} : LK (φ :: Γ) Δ → LK Γ (.neg φ :: Δ)
  | conjL1 {Γ Δ : List (Form α)} {φ ψ : Form α} : LK (φ :: Γ) Δ → LK (.conj φ ψ :: Γ) Δ
  | conjL2 {Γ Δ : List (Form α)} {φ ψ : Form α} : LK (ψ :: Γ) Δ → LK (.conj φ ψ :: Γ) Δ
  | conjR {Γ Δ : List (Form α)} {φ ψ : Form α} :
      LK Γ (φ :: Δ) → LK Γ (ψ :: Δ) → LK Γ (.conj φ ψ :: Δ)
  | disjL {Γ Δ : List (Form α)} {φ ψ : Form α} :
      LK (φ :: Γ) Δ → LK (ψ :: Γ) Δ → LK (.disj φ ψ :: Γ) Δ
  | disjR1 {Γ Δ : List (Form α)} {φ ψ : Form α} : LK Γ (φ :: Δ) → LK Γ (.disj φ ψ :: Δ)
  | disjR2 {Γ Δ : List (Form α)} {φ ψ : Form α} : LK Γ (ψ :: Δ) → LK Γ (.disj φ ψ :: Δ)
  | impL {Γ Δ : List (Form α)} {φ ψ : Form α} :
      LK Γ (φ :: Δ) → LK (ψ :: Γ) Δ → LK (.imp φ ψ :: Γ) Δ
  | impR {Γ Δ : List (Form α)} {φ ψ : Form α} :
      LK (φ :: Γ) (ψ :: Δ) → LK Γ (.imp φ ψ :: Δ)
  | cut {Γ₁ Γ₂ Δ₁ Δ₂ : List (Form α)} (φ : Form α) :
      LK Γ₁ (φ :: Δ₁) → LK (φ :: Γ₂) Δ₂ → LK (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)

/-- Cut-free classical propositional sequent calculus. -/
inductive CutFree {α : Type*} : List (Form α) → List (Form α) → Prop
  | ax (φ : Form α) : CutFree [φ] [φ]
  | botL : CutFree [.bot] []
  | wkL {Γ Δ : List (Form α)} (φ : Form α) : CutFree Γ Δ → CutFree (φ :: Γ) Δ
  | wkR {Γ Δ : List (Form α)} (φ : Form α) : CutFree Γ Δ → CutFree Γ (φ :: Δ)
  | ctrL {Γ Δ : List (Form α)} (φ : Form α) : CutFree (φ :: φ :: Γ) Δ → CutFree (φ :: Γ) Δ
  | ctrR {Γ Δ : List (Form α)} (φ : Form α) : CutFree Γ (φ :: φ :: Δ) → CutFree Γ (φ :: Δ)
  | permL {Γ Γ' Δ : List (Form α)} : List.Perm Γ Γ' → CutFree Γ Δ → CutFree Γ' Δ
  | permR {Γ Δ Δ' : List (Form α)} : List.Perm Δ Δ' → CutFree Γ Δ → CutFree Γ Δ'
  | negL {Γ Δ : List (Form α)} {φ : Form α} : CutFree Γ (φ :: Δ) → CutFree (.neg φ :: Γ) Δ
  | negR {Γ Δ : List (Form α)} {φ : Form α} : CutFree (φ :: Γ) Δ → CutFree Γ (.neg φ :: Δ)
  | conjL1 {Γ Δ : List (Form α)} {φ ψ : Form α} : CutFree (φ :: Γ) Δ → CutFree (.conj φ ψ :: Γ) Δ
  | conjL2 {Γ Δ : List (Form α)} {φ ψ : Form α} : CutFree (ψ :: Γ) Δ → CutFree (.conj φ ψ :: Γ) Δ
  | conjR {Γ Δ : List (Form α)} {φ ψ : Form α} :
      CutFree Γ (φ :: Δ) → CutFree Γ (ψ :: Δ) → CutFree Γ (.conj φ ψ :: Δ)
  | disjL {Γ Δ : List (Form α)} {φ ψ : Form α} :
      CutFree (φ :: Γ) Δ → CutFree (ψ :: Γ) Δ → CutFree (.disj φ ψ :: Γ) Δ
  | disjR1 {Γ Δ : List (Form α)} {φ ψ : Form α} : CutFree Γ (φ :: Δ) → CutFree Γ (.disj φ ψ :: Δ)
  | disjR2 {Γ Δ : List (Form α)} {φ ψ : Form α} : CutFree Γ (ψ :: Δ) → CutFree Γ (.disj φ ψ :: Δ)
  | impL {Γ Δ : List (Form α)} {φ ψ : Form α} :
      CutFree Γ (φ :: Δ) → CutFree (ψ :: Γ) Δ → CutFree (.imp φ ψ :: Γ) Δ
  | impR {Γ Δ : List (Form α)} {φ ψ : Form α} :
      CutFree (φ :: Γ) (ψ :: Δ) → CutFree Γ (.imp φ ψ :: Δ)

/-! ### 3. Cut-Rank and Height-Indexed Derivations -/

/-- Derivation with cut-formulas strictly bounded in size by `k` and derivation height `h`.
In particular, `k = 0` corresponds to cut-free derivations. -/
private inductive Deriv {α : Type*} (k : ℕ) : ℕ → List (Form α) → List (Form α) → Prop
  | ax (φ : Form α) : Deriv k 0 [φ] [φ]
  | botL : Deriv k 0 [.bot] []
  | wkL {h : ℕ} {Γ Δ : List (Form α)} (φ : Form α) : Deriv k h Γ Δ → Deriv k (h + 1) (φ :: Γ) Δ
  | wkR {h : ℕ} {Γ Δ : List (Form α)} (φ : Form α) : Deriv k h Γ Δ → Deriv k (h + 1) Γ (φ :: Δ)
  | ctrL {h : ℕ} {Γ Δ : List (Form α)} (φ : Form α) : Deriv k h (φ :: φ :: Γ) Δ → Deriv k (h + 1) (φ :: Γ) Δ
  | ctrR {h : ℕ} {Γ Δ : List (Form α)} (φ : Form α) : Deriv k h Γ (φ :: φ :: Δ) → Deriv k (h + 1) Γ (φ :: Δ)
  | permL {h : ℕ} {Γ Γ' Δ : List (Form α)} : List.Perm Γ Γ' → Deriv k h Γ Δ → Deriv k (h + 1) Γ' Δ
  | permR {h : ℕ} {Γ Δ Δ' : List (Form α)} : List.Perm Δ Δ' → Deriv k h Γ Δ → Deriv k (h + 1) Γ Δ'
  | negL {h : ℕ} {Γ Δ : List (Form α)} {φ : Form α} :
      Deriv k h Γ (φ :: Δ) → Deriv k (h + 1) (.neg φ :: Γ) Δ
  | negR {h : ℕ} {Γ Δ : List (Form α)} {φ : Form α} :
      Deriv k h (φ :: Γ) Δ → Deriv k (h + 1) Γ (.neg φ :: Δ)
  | conjL1 {h : ℕ} {Γ Δ : List (Form α)} {φ ψ : Form α} :
      Deriv k h (φ :: Γ) Δ → Deriv k (h + 1) (.conj φ ψ :: Γ) Δ
  | conjL2 {h : ℕ} {Γ Δ : List (Form α)} {φ ψ : Form α} :
      Deriv k h (ψ :: Γ) Δ → Deriv k (h + 1) (.conj φ ψ :: Γ) Δ
  | conjR {h₁ h₂ : ℕ} {Γ Δ : List (Form α)} {φ ψ : Form α} :
      Deriv k h₁ Γ (φ :: Δ) → Deriv k h₂ Γ (ψ :: Δ) → Deriv k (max h₁ h₂ + 1) Γ (.conj φ ψ :: Δ)
  | disjL {h₁ h₂ : ℕ} {Γ Δ : List (Form α)} {φ ψ : Form α} :
      Deriv k h₁ (φ :: Γ) Δ → Deriv k h₂ (ψ :: Γ) Δ → Deriv k (max h₁ h₂ + 1) (.disj φ ψ :: Γ) Δ
  | disjR1 {h : ℕ} {Γ Δ : List (Form α)} {φ ψ : Form α} :
      Deriv k h Γ (φ :: Δ) → Deriv k (h + 1) Γ (.disj φ ψ :: Δ)
  | disjR2 {h : ℕ} {Γ Δ : List (Form α)} {φ ψ : Form α} :
      Deriv k h Γ (ψ :: Δ) → Deriv k (h + 1) Γ (.disj φ ψ :: Δ)
  | impL {h₁ h₂ : ℕ} {Γ Δ : List (Form α)} {φ ψ : Form α} :
      Deriv k h₁ Γ (φ :: Δ) → Deriv k h₂ (ψ :: Γ) Δ → Deriv k (max h₁ h₂ + 1) (.imp φ ψ :: Γ) Δ
  | impR {h : ℕ} {Γ Δ : List (Form α)} {φ ψ : Form α} :
      Deriv k h (φ :: Γ) (ψ :: Δ) → Deriv k (h + 1) Γ (.imp φ ψ :: Δ)
  | cut {h₁ h₂ : ℕ} {Γ₁ Γ₂ Δ₁ Δ₂ : List (Form α)} (φ : Form α) :
      φ.size < k → Deriv k h₁ Γ₁ (φ :: Δ₁) → Deriv k h₂ (φ :: Γ₂) Δ₂ →
      Deriv k (max h₁ h₂ + 1) (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)

section Helpers

variable {α : Type*}

private lemma deriv_mono_rank {k₁ k₂ h : ℕ} (hk : k₁ ≤ k₂) {Γ Δ : List (Form α)}
    (d : Deriv k₁ h Γ Δ) : Deriv k₂ h Γ Δ := by
  induction d with
  | ax φ => exact .ax φ
  | botL => exact .botL
  | wkL φ _ ih => exact .wkL φ ih
  | wkR φ _ ih => exact .wkR φ ih
  | ctrL φ _ ih => exact .ctrL φ ih
  | ctrR φ _ ih => exact .ctrR φ ih
  | permL p _ ih => exact .permL p ih
  | permR p _ ih => exact .permR p ih
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL1 _ ih => exact .conjL1 ih
  | conjL2 _ ih => exact .conjL2 ih
  | conjR _ _ ih₁ ih₂ => exact .conjR ih₁ ih₂
  | disjL _ _ ih₁ ih₂ => exact .disjL ih₁ ih₂
  | disjR1 _ ih => exact .disjR1 ih
  | disjR2 _ ih => exact .disjR2 ih
  | impL _ _ ih₁ ih₂ => exact .impL ih₁ ih₂
  | impR _ ih => exact .impR ih
  | cut φ hφ _ _ ih₁ ih₂ => exact .cut φ (lt_of_lt_of_le hφ hk) ih₁ ih₂

private lemma lk_to_deriv {Γ Δ : List (Form α)} (d : LK Γ Δ) :
    ∃ k h, Deriv k h Γ Δ := by
  induction d with
  | ax φ => exact ⟨0, 0, .ax φ⟩
  | botL => exact ⟨0, 0, .botL⟩
  | wkL φ _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .wkL φ d⟩
  | wkR φ _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .wkR φ d⟩
  | ctrL φ _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .ctrL φ d⟩
  | ctrR φ _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .ctrR φ d⟩
  | permL p _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .permL p d⟩
  | permR p _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .permR p d⟩
  | negL _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .negL d⟩
  | negR _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .negR d⟩
  | conjL1 _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .conjL1 d⟩
  | conjL2 _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .conjL2 d⟩
  | conjR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, h₁, d₁⟩; rcases ih₂ with ⟨k₂, h₂, d₂⟩
    exact ⟨max k₁ k₂, max h₁ h₂ + 1, .conjR (deriv_mono_rank (le_max_left _ _) d₁)
      (deriv_mono_rank (le_max_right _ _) d₂)⟩
  | disjL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, h₁, d₁⟩; rcases ih₂ with ⟨k₂, h₂, d₂⟩
    exact ⟨max k₁ k₂, max h₁ h₂ + 1, .disjL (deriv_mono_rank (le_max_left _ _) d₁)
      (deriv_mono_rank (le_max_right _ _) d₂)⟩
  | disjR1 _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .disjR1 d⟩
  | disjR2 _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .disjR2 d⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, h₁, d₁⟩; rcases ih₂ with ⟨k₂, h₂, d₂⟩
    exact ⟨max k₁ k₂, max h₁ h₂ + 1, .impL (deriv_mono_rank (le_max_left _ _) d₁)
      (deriv_mono_rank (le_max_right _ _) d₂)⟩
  | impR _ ih => rcases ih with ⟨k, h, d⟩; exact ⟨k, h + 1, .impR d⟩
  | cut φ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, h₁, d₁⟩; rcases ih₂ with ⟨k₂, h₂, d₂⟩
    let k := max (max k₁ k₂) (φ.size + 1)
    exact ⟨k, max h₁ h₂ + 1, .cut φ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      (deriv_mono_rank (le_trans (le_max_left _ _) (le_max_left _ _)) d₁)
      (deriv_mono_rank (le_trans (le_max_right _ _) (le_max_left _ _)) d₂)⟩

private lemma deriv_zero_to_cutFree {h : ℕ} {Γ Δ : List (Form α)} (d : Deriv 0 h Γ Δ) :
    CutFree Γ Δ := by
  induction d with
  | ax φ => exact .ax φ
  | botL => exact .botL
  | wkL φ _ ih => exact .wkL φ ih
  | wkR φ _ ih => exact .wkR φ ih
  | ctrL φ _ ih => exact .ctrL φ ih
  | ctrR φ _ ih => exact .ctrR φ ih
  | permL p _ ih => exact .permL p ih
  | permR p _ ih => exact .permR p ih
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL1 _ ih => exact .conjL1 ih
  | conjL2 _ ih => exact .conjL2 ih
  | conjR _ _ ih₁ ih₂ => exact .conjR ih₁ ih₂
  | disjL _ _ ih₁ ih₂ => exact .disjL ih₁ ih₂
  | disjR1 _ ih => exact .disjR1 ih
  | disjR2 _ ih => exact .disjR2 ih
  | impL _ _ ih₁ ih₂ => exact .impL ih₁ ih₂
  | impR _ ih => exact .impR ih
  | cut _ hφ _ _ => exact absurd hφ (Nat.not_lt_zero _)

private lemma wkL_list {k : ℕ} (L : List (Form α)) {Γ Δ : List (Form α)}
    (d : ∃ h, Deriv k h Γ Δ) : ∃ h, Deriv k h (L ++ Γ) Δ := by
  induction L with
  | nil => exact d
  | cons φ L ih =>
    obtain ⟨h, dh⟩ := ih
    exact ⟨h + 1, .wkL φ dh⟩

private lemma wkR_list {k : ℕ} (L : List (Form α)) {Γ Δ : List (Form α)}
    (d : ∃ h, Deriv k h Γ Δ) : ∃ h, Deriv k h Γ (L ++ Δ) := by
  induction L with
  | nil => exact d
  | cons φ L ih =>
    obtain ⟨h, dh⟩ := ih
    exact ⟨h + 1, .wkR φ dh⟩

private lemma ctrL_dup {k : ℕ} {φ : Form α} {Γ Δ : List (Form α)} (hmem : φ ∈ Γ)
    (d : ∃ h, Deriv k h (φ :: Γ) Δ) : ∃ h, Deriv k h Γ Δ := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hmem
  obtain ⟨h, dh⟩ := d
  have hp1 : List.Perm (φ :: (L₁ ++ φ :: L₂)) (φ :: φ :: (L₁ ++ L₂)) :=
    List.Perm.cons φ List.perm_middle
  have hp2 : List.Perm (φ :: (L₁ ++ L₂)) (L₁ ++ φ :: L₂) := List.perm_middle.symm
  exact ⟨h + 3, .permL hp2 (.ctrL φ (.permL hp1 dh))⟩

private lemma ctrR_dup {k : ℕ} {φ : Form α} {Γ Δ : List (Form α)} (hmem : φ ∈ Δ)
    (d : ∃ h, Deriv k h Γ (φ :: Δ)) : ∃ h, Deriv k h Γ Δ := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hmem
  obtain ⟨h, dh⟩ := d
  have hp1 : List.Perm (φ :: (L₁ ++ φ :: L₂)) (φ :: φ :: (L₁ ++ L₂)) :=
    List.Perm.cons φ List.perm_middle
  have hp2 : List.Perm (φ :: (L₁ ++ L₂)) (L₁ ++ φ :: L₂) := List.perm_middle.symm
  exact ⟨h + 3, .permR hp2 (.ctrR φ (.permR hp1 dh))⟩

private lemma deriv_subset_left_aux {k : ℕ} {Γ₁ Γ₂ L Δ : List (Form α)}
    (hsub : ∀ x ∈ Γ₁, x ∈ Γ₂) (d : ∃ h, Deriv k h (Γ₁ ++ L) Δ) :
    ∃ h, Deriv k h (Γ₂ ++ L) Δ := by
  induction Γ₁ generalizing L with
  | nil => exact wkL_list Γ₂ d
  | cons φ Γ₁ ih =>
    obtain ⟨h, dh⟩ := d
    have d1 : ∃ h', Deriv k h' (Γ₁ ++ (φ :: L)) Δ :=
      ⟨h + 1, .permL List.perm_middle.symm dh⟩
    obtain ⟨h', dh'⟩ := ih (fun x hx => hsub x (by simp [hx])) d1
    have d2 : ∃ h'', Deriv k h'' (φ :: (Γ₂ ++ L)) Δ :=
      ⟨h' + 1, .permL List.perm_middle dh'⟩
    exact ctrL_dup (List.mem_append_left L (hsub φ (by simp))) d2

private lemma deriv_subset_right_aux {k : ℕ} {Γ Δ₁ Δ₂ L : List (Form α)}
    (hsub : ∀ x ∈ Δ₁, x ∈ Δ₂) (d : ∃ h, Deriv k h Γ (Δ₁ ++ L)) :
    ∃ h, Deriv k h Γ (Δ₂ ++ L) := by
  induction Δ₁ generalizing L with
  | nil => exact wkR_list Δ₂ d
  | cons φ Δ₁ ih =>
    obtain ⟨h, dh⟩ := d
    have d1 : ∃ h', Deriv k h' Γ (Δ₁ ++ (φ :: L)) :=
      ⟨h + 1, .permR List.perm_middle.symm dh⟩
    obtain ⟨h', dh'⟩ := ih (fun x hx => hsub x (by simp [hx])) d1
    have d2 : ∃ h'', Deriv k h'' Γ (φ :: (Δ₂ ++ L)) :=
      ⟨h' + 1, .permR List.perm_middle dh'⟩
    exact ctrR_dup (List.mem_append_left L (hsub φ (by simp))) d2

private lemma deriv_subset {k : ℕ} {Γ₁ Γ₂ Δ₁ Δ₂ : List (Form α)}
    (hΓ : ∀ x ∈ Γ₁, x ∈ Γ₂) (hΔ : ∀ x ∈ Δ₁, x ∈ Δ₂)
    (d : ∃ h, Deriv k h Γ₁ Δ₁) : ∃ h, Deriv k h Γ₂ Δ₂ := by
  have d1 := deriv_subset_left_aux (L := []) hΓ (by simpa using d)
  have d2 := deriv_subset_right_aux (L := []) hΔ (by simpa using d1)
  simpa using d2

private lemma size_lt_neg {φ : Form α} : φ.size < (Form.neg φ).size := by
  simp [Form.size]

private lemma size_lt_conj_left {φ ψ : Form α} : φ.size < (Form.conj φ ψ).size := by
  simp [Form.size]

private lemma size_lt_conj_right {φ ψ : Form α} : ψ.size < (Form.conj φ ψ).size := by
  simp [Form.size]

private lemma size_lt_disj_left {φ ψ : Form α} : φ.size < (Form.disj φ ψ).size := by
  simp [Form.size]

private lemma size_lt_disj_right {φ ψ : Form α} : ψ.size < (Form.disj φ ψ).size := by
  simp [Form.size]

private lemma size_lt_imp_left {φ ψ : Form α} : φ.size < (Form.imp φ ψ).size := by
  simp [Form.size]

private lemma size_lt_imp_right {φ ψ : Form α} : ψ.size < (Form.imp φ ψ).size := by
  simp [Form.size]

private lemma deriv_pull_L {k : ℕ} {a : Form α} {L₁ L₂ Δ : List (Form α)}
    (d : ∃ h, Deriv k h (L₁ ++ a :: L₂) Δ) : ∃ h, Deriv k h (a :: (L₁ ++ L₂)) Δ :=
  ⟨d.choose + 1, .permL List.perm_middle d.choose_spec⟩

private lemma deriv_push_L {k : ℕ} {a : Form α} {L₁ L₂ Δ : List (Form α)}
    (d : ∃ h, Deriv k h (a :: (L₁ ++ L₂)) Δ) : ∃ h, Deriv k h (L₁ ++ a :: L₂) Δ :=
  ⟨d.choose + 1, .permL List.perm_middle.symm d.choose_spec⟩

private lemma deriv_pull_R {k : ℕ} {a : Form α} {Γ L₁ L₂ : List (Form α)}
    (d : ∃ h, Deriv k h Γ (L₁ ++ a :: L₂)) : ∃ h, Deriv k h Γ (a :: (L₁ ++ L₂)) :=
  ⟨d.choose + 1, .permR List.perm_middle d.choose_spec⟩

private lemma deriv_push_R {k : ℕ} {a : Form α} {Γ L₁ L₂ : List (Form α)}
    (d : ∃ h, Deriv k h Γ (a :: (L₁ ++ L₂))) : ∃ h, Deriv k h Γ (L₁ ++ a :: L₂) :=
  ⟨d.choose + 1, .permR List.perm_middle.symm d.choose_spec⟩

private lemma deriv_contract_double {k : ℕ} {Γ Δ : List (Form α)}
    (d : ∃ h, Deriv k h (Γ ++ Γ) (Δ ++ Δ)) : ∃ h, Deriv k h Γ Δ :=
  deriv_subset
    (fun _ hx => by rcases List.mem_append.mp hx with h | h <;> exact h)
    (fun _ hx => by rcases List.mem_append.mp hx with h | h <;> exact h) d

private lemma deriv_contract_triple {k : ℕ} {Γ Δ : List (Form α)}
    (d : ∃ h, Deriv k h ((Γ ++ Γ) ++ Γ) ((Δ ++ Δ) ++ Δ)) : ∃ h, Deriv k h Γ Δ :=
  deriv_subset
    (fun _ hx => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h <;> exact h
      · exact h)
    (fun _ hx => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h <;> exact h
      · exact h) d

private inductive RightPrincipal {k : ℕ} (φ : Form α) :
    ∀ {h : ℕ} {Γ Δ : List (Form α)}, Deriv k h Γ Δ → Prop
  | negR {h} (Γ Δ : List (Form α)) (a : Form α) (hφ : Form.neg a = φ) (d : Deriv k h (a :: Γ) Δ) :
      RightPrincipal φ (.negR d)
  | conjR {h₁ h₂} (Γ Δ : List (Form α)) (a b : Form α) (hφ : Form.conj a b = φ)
      (d₁ : Deriv k h₁ Γ (a :: Δ)) (d₂ : Deriv k h₂ Γ (b :: Δ)) :
      RightPrincipal φ (.conjR d₁ d₂)
  | disjR1 {h} (Γ Δ : List (Form α)) (a b : Form α) (hφ : Form.disj a b = φ) (d : Deriv k h Γ (a :: Δ)) :
      RightPrincipal φ (.disjR1 (ψ := b) d)
  | disjR2 {h} (Γ Δ : List (Form α)) (a b : Form α) (hφ : Form.disj a b = φ) (d : Deriv k h Γ (b :: Δ)) :
      RightPrincipal φ (.disjR2 (φ := a) d)
  | impR {h} (Γ Δ : List (Form α)) (a b : Form α) (hφ : Form.imp a b = φ) (d : Deriv k h (a :: Γ) (b :: Δ)) :
      RightPrincipal φ (.impR d)

private lemma mix_elim_d2 [DecidableEq α] {k m : ℕ} {φ : Form α} (hφ : φ.size ≤ k)
    (ih : ∀ {h₁' h₂' : ℕ} {Γ₁' Δ₁' Γ₂' Δ₂' : List (Form α)},
      h₁' + h₂' ≤ m → Deriv k h₁' Γ₁' Δ₁' → Deriv k h₂' Γ₂' Δ₂' →
      ∃ h, Deriv k h (Γ₁' ++ Γ₂'.filter (· != φ)) (Δ₁'.filter (· != φ) ++ Δ₂'))
    {h₁ h₂ : ℕ} {Γ₁ Δ₁ Γ₂ Δ₂ : List (Form α)}
    (hm : h₁ + h₂ ≤ m + 1)
    (d₁ : Deriv k h₁ Γ₁ Δ₁) (hp₁ : RightPrincipal φ d₁)
    (d₂ : Deriv k h₂ Γ₂ Δ₂) (hmem₂ : φ ∈ Γ₂) :
    ∃ h, Deriv k h (Γ₁ ++ Γ₂.filter (· != φ)) (Δ₁.filter (· != φ) ++ Δ₂) := by
  cases d₂ with
  | ax ψ =>
    simp only [List.mem_singleton] at hmem₂
    subst hmem₂
    refine deriv_subset (fun x hx => ?_) (fun x hx => ?_) ⟨h₁, d₁⟩
    · simp [hx]
    · by_cases hxφ : x = φ
      · subst hxφ; simp
      · simp [hxφ, hx]
  | botL =>
    cases hp₁ with
    | negR _ _ _ h _ => rw [← h] at hmem₂; simp at hmem₂
    | conjR _ _ _ _ h _ _ => rw [← h] at hmem₂; simp at hmem₂
    | disjR1 _ _ _ _ h _ => rw [← h] at hmem₂; simp at hmem₂
    | disjR2 _ _ _ _ h _ => rw [← h] at hmem₂; simp at hmem₂
    | impR _ _ _ _ h _ => rw [← h] at hmem₂; simp at hmem₂
  | @wkL h₂' Γ₂' _ ψ d₂' =>
    by_cases hψ : ψ = φ
    · subst hψ
      obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh ⊢
      exact ⟨h, dh⟩
    · obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
      have hne : (ψ != φ) = true := by simp [hψ]
      simp only [List.filter_cons, hne, ↓reduceIte]
      exact deriv_push_L ⟨h + 1, .wkL ψ dh⟩
  | @wkR h₂' _ Δ₂' ψ d₂' =>
    obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
    exact deriv_push_R ⟨h + 1, .wkR ψ dh⟩
  | @ctrL h₂' Γ₂' _ ψ d₂' =>
    by_cases hψ : ψ = φ
    · subst hψ
      obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh ⊢
      exact ⟨h, dh⟩
    · obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
      have hne : (ψ != φ) = true := by simp [hψ]
      simp only [List.filter_cons, hne, ↓reduceIte] at dh ⊢
      refine deriv_subset (Γ₂ := Γ₁ ++ ψ :: Γ₂'.filter (· != φ)) (Δ₂ := Δ₁.filter (· != φ) ++ Δ₂)
        (fun x hx => by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
        (fun x hx => hx) ⟨h, dh⟩
  | @ctrR h₂' _ Δ₂' ψ d₂' =>
    obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
    refine deriv_subset (Γ₂ := Γ₁ ++ Γ₂.filter (· != φ)) (Δ₂ := Δ₁.filter (· != φ) ++ ψ :: Δ₂')
      (fun x hx => hx)
      (fun x hx => by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      ⟨h, dh⟩
  | @permL h₂' Γ₂' _ _ p d₂' =>
    obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
    exact ⟨h + 1, .permL ((p.filter _).append_left _) dh⟩
  | @permR h₂' _ Δ₂' _ p d₂' =>
    obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
    exact ⟨h + 1, .permR (p.append_left _) dh⟩
  | @negR h₂' Γ₂' Δ₂' b d₂' =>
    obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
    by_cases hb : b = φ
    · subst hb
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh
      exact deriv_push_R ⟨h + 1, .wkR (.neg b) dh⟩
    · have hne : (b != φ) = true := by simp [hb]
      simp only [List.filter_cons, hne, ↓reduceIte] at dh
      have dh' := deriv_pull_L ⟨h, dh⟩
      exact deriv_push_R ⟨dh'.choose + 1, .negR dh'.choose_spec⟩
  | @conjR h₂a h₂b Γ₂' Δ₂' a b d₂a d₂b =>
    obtain ⟨ha, dha⟩ := ih (by omega) d₁ d₂a
    obtain ⟨hb, dhb⟩ := ih (by omega) d₁ d₂b
    have dha' := deriv_pull_R ⟨ha, dha⟩
    have dhb' := deriv_pull_R ⟨hb, dhb⟩
    exact deriv_push_R ⟨max dha'.choose dhb'.choose + 1, .conjR dha'.choose_spec dhb'.choose_spec⟩
  | @disjR1 h₂' Γ₂' Δ₂' a b d₂' =>
    obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
    have dh' := deriv_pull_R ⟨h, dh⟩
    exact deriv_push_R ⟨dh'.choose + 1, .disjR1 dh'.choose_spec⟩
  | @disjR2 h₂' Γ₂' Δ₂' a b d₂' =>
    obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
    have dh' := deriv_pull_R ⟨h, dh⟩
    exact deriv_push_R ⟨dh'.choose + 1, .disjR2 dh'.choose_spec⟩
  | @impR h₂' _ Δ₂' a b d₂' =>
    obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
    by_cases ha : a = φ
    · subst ha
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh
      have dh1 := deriv_pull_R ⟨h, dh⟩
      have dh2 : ∃ h', Deriv k h' (a :: (Γ₁ ++ Γ₂.filter (· != a))) (b :: (Δ₁.filter (· != a) ++ Δ₂')) :=
        ⟨dh1.choose + 1, .wkL a dh1.choose_spec⟩
      exact deriv_push_R ⟨dh2.choose + 1, .impR dh2.choose_spec⟩
    · have hne : (a != φ) = true := by simp [ha]
      simp only [List.filter_cons, hne, ↓reduceIte] at dh
      have dh1 := deriv_pull_L ⟨h, dh⟩
      have dh2 := deriv_pull_R dh1
      exact deriv_push_R ⟨dh2.choose + 1, .impR dh2.choose_spec⟩
  | @cut h₂a h₂b Γ₂a Γ₂b Δ₂a Δ₂b ψ hψ d₂a d₂b =>
    obtain ⟨ha, dha⟩ := ih (by omega) d₁ d₂a
    obtain ⟨hb, dhb⟩ := ih (by omega) d₁ d₂b
    by_cases hψφ : ψ = φ
    · subst hψφ
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dhb
      refine deriv_subset (Γ₂ := Γ₁ ++ (Γ₂a ++ Γ₂b).filter (· != ψ))
        (Δ₂ := Δ₁.filter (· != ψ) ++ (Δ₂a ++ Δ₂b)) (fun x hx => ?_) (fun x hx => ?_) ⟨hb, dhb⟩
      · simp only [List.mem_append, List.mem_filter, List.filter_append] at hx ⊢
        rcases hx with h | ⟨h, hne⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h, hne⟩)
      · simp only [List.mem_append, List.mem_filter] at hx ⊢
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · have hne : (ψ != φ) = true := by simp [hψφ]
      simp only [List.filter_cons, hne, ↓reduceIte] at dhb
      have dha' := deriv_pull_R ⟨ha, dha⟩
      have dhb' := deriv_pull_L ⟨hb, dhb⟩
      have dcut : ∃ h, Deriv k h ((Γ₁ ++ Γ₂a.filter (· != φ)) ++ (Γ₁ ++ Γ₂b.filter (· != φ)))
          ((Δ₁.filter (· != φ) ++ Δ₂a) ++ (Δ₁.filter (· != φ) ++ Δ₂b)) :=
        ⟨max dha'.choose dhb'.choose + 1, .cut ψ hψ dha'.choose_spec dhb'.choose_spec⟩
      refine deriv_subset (Γ₂ := Γ₁ ++ (Γ₂a ++ Γ₂b).filter (· != φ))
        (Δ₂ := Δ₁.filter (· != φ) ++ (Δ₂a ++ Δ₂b)) (fun x hx => ?_) (fun x hx => ?_) dcut
      · simp only [List.mem_append, List.mem_filter, List.filter_append] at hx ⊢
        rcases hx with (h | ⟨h, hne⟩) | (h | ⟨h, hne⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h, hne⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h, hne⟩)
      · simp only [List.mem_append, List.mem_filter] at hx ⊢
        rcases hx with (h | h) | (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  | @negL h₂' Γ₂' _ b d₂' =>
    by_cases hprin₂ : Form.neg b = φ
    · cases hp₁ with
      | negR _ Δ₁' a hprin₁ d₁' =>
        have hab : a = b := by
          rw [← hprin₁] at hprin₂
          injection hprin₂ with hba
          exact hba.symm
        subst hab
        have ha_lt : a.size < k := lt_of_lt_of_le (by rw [← hprin₁]; exact size_lt_neg) hφ
        obtain ⟨hb1, dhb1⟩ := ih (by omega) d₁' (.negL d₂')
        obtain ⟨hb2, dhb2⟩ := ih (by omega) (.negR d₁') d₂'
        rw [← hprin₁] at dhb1 dhb2 ⊢
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dhb1 dhb2 ⊢
        have dhb2' := deriv_pull_R ⟨hb2, dhb2⟩
        have dcut : ∃ h, Deriv k h
            ((Γ₁ ++ Γ₂'.filter (· != Form.neg a)) ++ (Γ₁ ++ Γ₂'.filter (· != Form.neg a)))
            ((Δ₁'.filter (· != Form.neg a) ++ Δ₂) ++ (Δ₁'.filter (· != Form.neg a) ++ Δ₂)) :=
          ⟨max dhb2'.choose hb1 + 1, .cut a ha_lt dhb2'.choose_spec dhb1⟩
        exact deriv_contract_double dcut
      | conjR _ _ _ _ h _ _ => rw [← h] at hprin₂; cases hprin₂
      | disjR1 _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | disjR2 _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | impR _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
    · have hne : (Form.neg b != φ) = true := by simp [hprin₂]
      obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
      simp only [List.filter_cons, hne, ↓reduceIte]
      have dh' := deriv_pull_R ⟨h, dh⟩
      exact deriv_push_L ⟨dh'.choose + 1, .negL dh'.choose_spec⟩
  | @conjL1 h₂' Γ₂' _ a b d₂' =>
    by_cases hprin₂ : Form.conj a b = φ
    · cases hp₁ with
      | conjR _ Δ₁' a' b' hprin₁ d₁a d₁b =>
        have hab : a' = a ∧ b' = b := by
          rw [← hprin₁] at hprin₂
          injection hprin₂ with ha' hb'
          exact ⟨ha'.symm, hb'.symm⟩
        obtain ⟨ha', hb'⟩ := hab
        subst a' b'
        have ha_lt : a.size < k := lt_of_lt_of_le (by rw [← hprin₁]; exact size_lt_conj_left) hφ
        obtain ⟨h1, dh1⟩ := ih (by omega) d₁a (.conjL1 (ψ := b) d₂')
        obtain ⟨h2, dh2⟩ := ih (by omega) (.conjR d₁a d₁b) d₂'
        rw [← hprin₁] at dh1 dh2 ⊢
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh1 dh2 ⊢
        have dh1' : ∃ h, Deriv k h (Γ₁ ++ Γ₂'.filter (· != Form.conj a b))
            (a :: (Δ₁'.filter (· != Form.conj a b) ++ Δ₂)) := by
          by_cases ha : a = Form.conj a b
          · have hsz := congrArg Form.size ha; simp [Form.size] at hsz; omega
          · have hne : (a != Form.conj a b) = true := by simp [ha]
            simp only [hne, ↓reduceIte, List.cons_append] at dh1
            exact ⟨h1, dh1⟩
        have dh2' : ∃ h, Deriv k h (a :: (Γ₁ ++ Γ₂'.filter (· != Form.conj a b)))
            (Δ₁'.filter (· != Form.conj a b) ++ Δ₂) := by
          by_cases ha : a = Form.conj a b
          · have hsz := congrArg Form.size ha; simp [Form.size] at hsz; omega
          · have hne : (a != Form.conj a b) = true := by simp [ha]
            simp only [hne, ↓reduceIte] at dh2
            exact deriv_pull_L ⟨h2, dh2⟩
        have dcut : ∃ h, Deriv k h
            ((Γ₁ ++ Γ₂'.filter (· != Form.conj a b)) ++ (Γ₁ ++ Γ₂'.filter (· != Form.conj a b)))
            ((Δ₁'.filter (· != Form.conj a b) ++ Δ₂) ++ (Δ₁'.filter (· != Form.conj a b) ++ Δ₂)) :=
          ⟨max dh1'.choose dh2'.choose + 1, .cut a ha_lt dh1'.choose_spec dh2'.choose_spec⟩
        exact deriv_contract_double dcut
      | negR _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | disjR1 _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | disjR2 _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | impR _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
    · have hne : (Form.conj a b != φ) = true := by simp [hprin₂]
      obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
      simp only [List.filter_cons, hne, ↓reduceIte]
      have dh' : ∃ h', Deriv k h' (a :: (Γ₁ ++ Γ₂'.filter (· != φ))) (Δ₁.filter (· != φ) ++ Δ₂) := by
        by_cases ha : a = φ
        · subst ha
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh
          exact ⟨h + 1, .wkL a dh⟩
        · have hne' : (a != φ) = true := by simp [ha]
          simp only [List.filter_cons, hne', ↓reduceIte] at dh
          exact deriv_pull_L ⟨h, dh⟩
      exact deriv_push_L ⟨dh'.choose + 1, .conjL1 dh'.choose_spec⟩
  | @conjL2 h₂' Γ₂' _ a b d₂' =>
    by_cases hprin₂ : Form.conj a b = φ
    · cases hp₁ with
      | conjR _ Δ₁' a' b' hprin₁ d₁a d₁b =>
        have hab : a' = a ∧ b' = b := by
          rw [← hprin₁] at hprin₂
          injection hprin₂ with ha' hb'
          exact ⟨ha'.symm, hb'.symm⟩
        obtain ⟨ha', hb'⟩ := hab
        subst a' b'
        have hb_lt : b.size < k := lt_of_lt_of_le (by rw [← hprin₁]; exact size_lt_conj_right) hφ
        obtain ⟨h1, dh1⟩ := ih (by omega) d₁b (.conjL2 (φ := a) d₂')
        obtain ⟨h2, dh2⟩ := ih (by omega) (.conjR d₁a d₁b) d₂'
        rw [← hprin₁] at dh1 dh2 ⊢
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh1 dh2 ⊢
        have dh1' : ∃ h, Deriv k h (Γ₁ ++ Γ₂'.filter (· != Form.conj a b))
            (b :: (Δ₁'.filter (· != Form.conj a b) ++ Δ₂)) := by
          by_cases hb : b = Form.conj a b
          · have hsz := congrArg Form.size hb; simp [Form.size] at hsz; omega
          · have hne : (b != Form.conj a b) = true := by simp [hb]
            simp only [hne, ↓reduceIte, List.cons_append] at dh1
            exact ⟨h1, dh1⟩
        have dh2' : ∃ h, Deriv k h (b :: (Γ₁ ++ Γ₂'.filter (· != Form.conj a b)))
            (Δ₁'.filter (· != Form.conj a b) ++ Δ₂) := by
          by_cases hb : b = Form.conj a b
          · have hsz := congrArg Form.size hb; simp [Form.size] at hsz; omega
          · have hne : (b != Form.conj a b) = true := by simp [hb]
            simp only [hne, ↓reduceIte] at dh2
            exact deriv_pull_L ⟨h2, dh2⟩
        have dcut : ∃ h, Deriv k h
            ((Γ₁ ++ Γ₂'.filter (· != Form.conj a b)) ++ (Γ₁ ++ Γ₂'.filter (· != Form.conj a b)))
            ((Δ₁'.filter (· != Form.conj a b) ++ Δ₂) ++ (Δ₁'.filter (· != Form.conj a b) ++ Δ₂)) :=
          ⟨max dh1'.choose dh2'.choose + 1, .cut b hb_lt dh1'.choose_spec dh2'.choose_spec⟩
        exact deriv_contract_double dcut
      | negR _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | disjR1 _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | disjR2 _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | impR _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
    · have hne : (Form.conj a b != φ) = true := by simp [hprin₂]
      obtain ⟨h, dh⟩ := ih (by omega) d₁ d₂'
      simp only [List.filter_cons, hne, ↓reduceIte]
      have dh' : ∃ h', Deriv k h' (b :: (Γ₁ ++ Γ₂'.filter (· != φ))) (Δ₁.filter (· != φ) ++ Δ₂) := by
        by_cases hb : b = φ
        · subst hb
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh
          exact ⟨h + 1, .wkL b dh⟩
        · have hne' : (b != φ) = true := by simp [hb]
          simp only [List.filter_cons, hne', ↓reduceIte] at dh
          exact deriv_pull_L ⟨h, dh⟩
      exact deriv_push_L ⟨dh'.choose + 1, .conjL2 dh'.choose_spec⟩
  | @disjL h₂a h₂b Γ₂' _ a b d₂a d₂b =>
    by_cases hprin₂ : Form.disj a b = φ
    · cases hp₁ with
      | disjR1 _ Δ₁' a' b' hprin₁ d₁' =>
        have hab : a' = a ∧ b' = b := by
          rw [← hprin₁] at hprin₂
          injection hprin₂ with ha' hb'
          exact ⟨ha'.symm, hb'.symm⟩
        obtain ⟨ha', hb'⟩ := hab
        subst a' b'
        have ha_lt : a.size < k := lt_of_lt_of_le (by rw [← hprin₁]; exact size_lt_disj_left) hφ
        obtain ⟨h1, dh1⟩ := ih (by omega) d₁' (.disjL d₂a d₂b)
        obtain ⟨h2, dh2⟩ := ih (by omega) (.disjR1 (ψ := b) d₁') d₂a
        rw [← hprin₁] at dh1 dh2 ⊢
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh1 dh2 ⊢
        have dh1' : ∃ h, Deriv k h (Γ₁ ++ Γ₂'.filter (· != Form.disj a b))
            (a :: (Δ₁'.filter (· != Form.disj a b) ++ Δ₂)) := by
          by_cases ha : a = Form.disj a b
          · have hsz := congrArg Form.size ha; simp [Form.size] at hsz; omega
          · have hne : (a != Form.disj a b) = true := by simp [ha]
            simp only [hne, ↓reduceIte, List.cons_append] at dh1
            exact ⟨h1, dh1⟩
        have dh2' : ∃ h, Deriv k h (a :: (Γ₁ ++ Γ₂'.filter (· != Form.disj a b)))
            (Δ₁'.filter (· != Form.disj a b) ++ Δ₂) := by
          by_cases ha : a = Form.disj a b
          · have hsz := congrArg Form.size ha; simp [Form.size] at hsz; omega
          · have hne : (a != Form.disj a b) = true := by simp [ha]
            simp only [hne, ↓reduceIte] at dh2
            exact deriv_pull_L ⟨h2, dh2⟩
        have dcut : ∃ h, Deriv k h
            ((Γ₁ ++ Γ₂'.filter (· != Form.disj a b)) ++ (Γ₁ ++ Γ₂'.filter (· != Form.disj a b)))
            ((Δ₁'.filter (· != Form.disj a b) ++ Δ₂) ++ (Δ₁'.filter (· != Form.disj a b) ++ Δ₂)) :=
          ⟨max dh1'.choose dh2'.choose + 1, .cut a ha_lt dh1'.choose_spec dh2'.choose_spec⟩
        exact deriv_contract_double dcut
      | disjR2 _ Δ₁' a' b' hprin₁ d₁' =>
        have hab : a' = a ∧ b' = b := by
          rw [← hprin₁] at hprin₂
          injection hprin₂ with ha' hb'
          exact ⟨ha'.symm, hb'.symm⟩
        obtain ⟨ha', hb'⟩ := hab
        subst a' b'
        have hb_lt : b.size < k := lt_of_lt_of_le (by rw [← hprin₁]; exact size_lt_disj_right) hφ
        obtain ⟨h1, dh1⟩ := ih (by omega) d₁' (.disjL d₂a d₂b)
        obtain ⟨h2, dh2⟩ := ih (by omega) (.disjR2 (φ := a) d₁') d₂b
        rw [← hprin₁] at dh1 dh2 ⊢
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh1 dh2 ⊢
        have dh1' : ∃ h, Deriv k h (Γ₁ ++ Γ₂'.filter (· != Form.disj a b))
            (b :: (Δ₁'.filter (· != Form.disj a b) ++ Δ₂)) := by
          by_cases hb : b = Form.disj a b
          · have hsz := congrArg Form.size hb; simp [Form.size] at hsz; omega
          · have hne : (b != Form.disj a b) = true := by simp [hb]
            simp only [hne, ↓reduceIte, List.cons_append] at dh1
            exact ⟨h1, dh1⟩
        have dh2' : ∃ h, Deriv k h (b :: (Γ₁ ++ Γ₂'.filter (· != Form.disj a b)))
            (Δ₁'.filter (· != Form.disj a b) ++ Δ₂) := by
          by_cases hb : b = Form.disj a b
          · have hsz := congrArg Form.size hb; simp [Form.size] at hsz; omega
          · have hne : (b != Form.disj a b) = true := by simp [hb]
            simp only [hne, ↓reduceIte] at dh2
            exact deriv_pull_L ⟨h2, dh2⟩
        have dcut : ∃ h, Deriv k h
            ((Γ₁ ++ Γ₂'.filter (· != Form.disj a b)) ++ (Γ₁ ++ Γ₂'.filter (· != Form.disj a b)))
            ((Δ₁'.filter (· != Form.disj a b) ++ Δ₂) ++ (Δ₁'.filter (· != Form.disj a b) ++ Δ₂)) :=
          ⟨max dh1'.choose dh2'.choose + 1, .cut b hb_lt dh1'.choose_spec dh2'.choose_spec⟩
        exact deriv_contract_double dcut
      | negR _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | conjR _ _ _ _ h _ _ => rw [← h] at hprin₂; cases hprin₂
      | impR _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
    · have hne : (Form.disj a b != φ) = true := by simp [hprin₂]
      obtain ⟨ha, dha⟩ := ih (by omega) d₁ d₂a
      obtain ⟨hb, dhb⟩ := ih (by omega) d₁ d₂b
      simp only [List.filter_cons, hne, ↓reduceIte]
      have dha' : ∃ h', Deriv k h' (a :: (Γ₁ ++ Γ₂'.filter (· != φ))) (Δ₁.filter (· != φ) ++ Δ₂) := by
        by_cases ha_eq : a = φ
        · subst ha_eq
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dha
          exact ⟨ha + 1, .wkL a dha⟩
        · have hne' : (a != φ) = true := by simp [ha_eq]
          simp only [List.filter_cons, hne', ↓reduceIte] at dha
          exact deriv_pull_L ⟨ha, dha⟩
      have dhb' : ∃ h', Deriv k h' (b :: (Γ₁ ++ Γ₂'.filter (· != φ))) (Δ₁.filter (· != φ) ++ Δ₂) := by
        by_cases hb_eq : b = φ
        · subst hb_eq
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dhb
          exact ⟨hb + 1, .wkL b dhb⟩
        · have hne' : (b != φ) = true := by simp [hb_eq]
          simp only [List.filter_cons, hne', ↓reduceIte] at dhb
          exact deriv_pull_L ⟨hb, dhb⟩
      exact deriv_push_L ⟨max dha'.choose dhb'.choose + 1, .disjL dha'.choose_spec dhb'.choose_spec⟩
  | @impL h₂a h₂b Γ₂' _ a b d₂a d₂b =>
    by_cases hprin₂ : Form.imp a b = φ
    · cases hp₁ with
      | impR _ Δ₁' a' b' hprin₁ d₁' =>
        have hab : a' = a ∧ b' = b := by
          rw [← hprin₁] at hprin₂
          injection hprin₂ with ha' hb'
          exact ⟨ha'.symm, hb'.symm⟩
        obtain ⟨ha', hb'⟩ := hab
        subst a' b'
        have ha_lt : a.size < k := lt_of_lt_of_le (by rw [← hprin₁]; exact size_lt_imp_left) hφ
        have hb_lt : b.size < k := lt_of_lt_of_le (by rw [← hprin₁]; exact size_lt_imp_right) hφ
        obtain ⟨h1, dh1⟩ := ih (by omega) (.impR d₁') d₂a
        obtain ⟨h2, dh2⟩ := ih (by omega) (.impR d₁') d₂b
        obtain ⟨h3, dh3⟩ := ih (by omega) d₁' (.impL d₂a d₂b)
        rw [← hprin₁] at dh1 dh2 dh3 ⊢
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh1 dh2 dh3 ⊢
        have dh1' := deriv_pull_R ⟨h1, dh1⟩
        have dh3' : ∃ h, Deriv k h (a :: (Γ₁ ++ Γ₂'.filter (· != Form.imp a b)))
            (b :: (Δ₁'.filter (· != Form.imp a b) ++ Δ₂)) := by
          by_cases hb : b = Form.imp a b
          · have hsz := congrArg Form.size hb; simp [Form.size] at hsz; omega
          · have hne : (b != Form.imp a b) = true := by simp [hb]
            simp only [hne, ↓reduceIte, List.cons_append] at dh3
            exact ⟨h3, dh3⟩
        have dcut1 : ∃ h, Deriv k h
            ((Γ₁ ++ Γ₂'.filter (· != Form.imp a b)) ++ (Γ₁ ++ Γ₂'.filter (· != Form.imp a b)))
            (b :: ((Δ₁'.filter (· != Form.imp a b) ++ Δ₂) ++ (Δ₁'.filter (· != Form.imp a b) ++ Δ₂))) :=
          deriv_pull_R ⟨max dh1'.choose dh3'.choose + 1, .cut a ha_lt dh1'.choose_spec dh3'.choose_spec⟩
        have dh2' : ∃ h, Deriv k h (b :: (Γ₁ ++ Γ₂'.filter (· != Form.imp a b)))
            (Δ₁'.filter (· != Form.imp a b) ++ Δ₂) := by
          by_cases hb : b = Form.imp a b
          · have hsz := congrArg Form.size hb; simp [Form.size] at hsz; omega
          · have hne : (b != Form.imp a b) = true := by simp [hb]
            simp only [hne, ↓reduceIte] at dh2
            exact deriv_pull_L ⟨h2, dh2⟩
        have dcut2 : ∃ h, Deriv k h
            (((Γ₁ ++ Γ₂'.filter (· != Form.imp a b)) ++ (Γ₁ ++ Γ₂'.filter (· != Form.imp a b))) ++
              (Γ₁ ++ Γ₂'.filter (· != Form.imp a b)))
            (((Δ₁'.filter (· != Form.imp a b) ++ Δ₂) ++ (Δ₁'.filter (· != Form.imp a b) ++ Δ₂)) ++
              (Δ₁'.filter (· != Form.imp a b) ++ Δ₂)) :=
          ⟨max dcut1.choose dh2'.choose + 1, .cut b hb_lt dcut1.choose_spec dh2'.choose_spec⟩
        exact deriv_contract_triple dcut2
      | negR _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | conjR _ _ _ _ h _ _ => rw [← h] at hprin₂; cases hprin₂
      | disjR1 _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
      | disjR2 _ _ _ _ h _ => rw [← h] at hprin₂; cases hprin₂
    · have hne : (Form.imp a b != φ) = true := by simp [hprin₂]
      obtain ⟨ha, dha⟩ := ih (by omega) d₁ d₂a
      obtain ⟨hb, dhb⟩ := ih (by omega) d₁ d₂b
      simp only [List.filter_cons, hne, ↓reduceIte]
      have dha' := deriv_pull_R ⟨ha, dha⟩
      have dhb' : ∃ h', Deriv k h' (b :: (Γ₁ ++ Γ₂'.filter (· != φ))) (Δ₁.filter (· != φ) ++ Δ₂) := by
        by_cases hb_eq : b = φ
        · subst hb_eq
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dhb
          exact ⟨hb + 1, .wkL b dhb⟩
        · have hne' : (b != φ) = true := by simp [hb_eq]
          simp only [List.filter_cons, hne', ↓reduceIte] at dhb
          exact deriv_pull_L ⟨hb, dhb⟩
      exact deriv_push_L ⟨max dha'.choose dhb'.choose + 1, .impL dha'.choose_spec dhb'.choose_spec⟩

private lemma mix_elim [DecidableEq α] {k : ℕ} {φ : Form α} (hφ : φ.size ≤ k) :
    ∀ (m : ℕ) {h₁ h₂ : ℕ} {Γ₁ Δ₁ Γ₂ Δ₂ : List (Form α)},
      h₁ + h₂ ≤ m →
      Deriv k h₁ Γ₁ Δ₁ →
      Deriv k h₂ Γ₂ Δ₂ →
      ∃ h, Deriv k h (Γ₁ ++ Γ₂.filter (· != φ)) (Δ₁.filter (· != φ) ++ Δ₂) := by
  intro m
  induction m with
  | zero =>
    intro h₁ h₂ Γ₁ Δ₁ Γ₂ Δ₂ hm d₁ d₂
    have hh₁ : h₁ = 0 := by omega
    have hh₂ : h₂ = 0 := by omega
    subst hh₁; subst hh₂
    cases d₁ with
    | ax ψ =>
      by_cases hψ : ψ = φ
      · rw [hψ] at *
        by_cases hmem : φ ∈ Γ₂
        · refine deriv_subset (fun x hx => ?_) (fun x hx => ?_) ⟨0, d₂⟩
          · by_cases hxφ : x = φ
            · subst hxφ; simp
            · simp [hxφ, hx]
          · simp [hx]
        · have hf : Γ₂.filter (· != φ) = Γ₂ :=
            List.filter_eq_self.mpr (fun x hx => by simp [ne_of_mem_of_not_mem hx hmem])
          rw [hf]
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            List.filter_nil, List.nil_append]
          exact wkL_list [φ] ⟨0, d₂⟩
      · have hf : [ψ].filter (· != φ) = [ψ] := by simp [hψ]
        rw [hf]
        exact deriv_subset (fun x hx => by simp_all) (fun x hx => by simp_all) ⟨0, .ax ψ⟩
    | botL =>
      simp only [List.filter_nil, List.nil_append]
      exact deriv_subset (fun x hx => by simp at hx; subst hx; simp) (fun x hx => by simp at hx) ⟨0, .botL⟩
  | succ m ih =>
    intro h₁ h₂ Γ₁ Δ₁ Γ₂ Δ₂ hm d₁ d₂
    by_cases hmem₁ : φ ∈ Δ₁
    · by_cases hmem₂ : φ ∈ Γ₂
      · cases d₁ with
        | ax ψ =>
          simp only [List.mem_singleton] at hmem₁
          subst hmem₁
          refine deriv_subset (fun x hx => ?_) (fun x hx => ?_) ⟨h₂, d₂⟩
          · by_cases hxφ : x = φ
            · subst hxφ; simp
            · simp [hxφ, hx]
          · simp [hx]
        | botL => simp at hmem₁
        | @wkL h₁' Γ₁' _ ψ d₁' =>
          obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
          exact ⟨h + 1, .wkL ψ dh⟩
        | @wkR h₁' _ Δ₁' ψ d₁' =>
          by_cases hψ : ψ = φ
          · subst hψ
            obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
            simpa [List.filter_cons] using ⟨h, dh⟩
          · obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
            have hne : (ψ != φ) = true := by simp [hψ]
            simp only [List.filter_cons, hne, ↓reduceIte, List.cons_append]
            exact ⟨h + 1, .wkR ψ dh⟩
        | @ctrL h₁' Γ₁' _ ψ d₁' =>
          obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
          exact ⟨h + 1, .ctrL ψ dh⟩
        | @ctrR h₁' _ Δ₁' ψ d₁' =>
          by_cases hψ : ψ = φ
          · subst hψ
            obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
            simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh ⊢
            exact ⟨h, dh⟩
          · obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
            have hne : (ψ != φ) = true := by simp [hψ]
            simp only [List.filter_cons, hne, ↓reduceIte, List.cons_append] at dh ⊢
            exact ⟨h + 1, .ctrR ψ dh⟩
        | @permL h₁' Γ₁' _ _ p d₁' =>
          obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
          exact ⟨h + 1, .permL (p.append_right _) dh⟩
        | @permR h₁' _ Δ₁' _ p d₁' =>
          obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
          exact ⟨h + 1, .permR ((p.filter _).append_right _) dh⟩
        | @negL h₁' Γ₁' _ a d₁' =>
          obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
          by_cases ha : a = φ
          · subst ha
            simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh
            exact ⟨h + 1, .wkL (.neg a) dh⟩
          · have hne : (a != φ) = true := by simp [ha]
            simp only [List.filter_cons, hne, ↓reduceIte, List.cons_append] at dh
            exact ⟨h + 1, .negL dh⟩
        | @conjL1 h₁' Γ₁' _ a b d₁' =>
          obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
          exact ⟨h + 1, .conjL1 dh⟩
        | @conjL2 h₁' Γ₁' _ a b d₁' =>
          obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
          exact ⟨h + 1, .conjL2 dh⟩
        | @disjL h₁a h₁b Γ₁' _ a b d₁a d₁b =>
          obtain ⟨ha, dha⟩ := ih (by omega) d₁a d₂
          obtain ⟨hb, dhb⟩ := ih (by omega) d₁b d₂
          exact ⟨max ha hb + 1, .disjL dha dhb⟩
        | @impL h₁a h₁b Γ₁' _ a b d₁a d₁b =>
          obtain ⟨ha, dha⟩ := ih (by omega) d₁a d₂
          obtain ⟨hb, dhb⟩ := ih (by omega) d₁b d₂
          by_cases haφ : a = φ
          · subst haφ
            simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dha
            exact ⟨ha + 1, .wkL (.imp a b) dha⟩
          · have hne : (a != φ) = true := by simp [haφ]
            simp only [List.filter_cons, hne, ↓reduceIte, List.cons_append] at dha
            exact ⟨max ha hb + 1, .impL dha dhb⟩
        | @cut h₁a h₁b Γ₁a Γ₁b Δ₁a Δ₁b ψ hψ d₁a d₁b =>
          obtain ⟨ha, dha⟩ := ih (by omega) d₁a d₂
          obtain ⟨hb, dhb⟩ := ih (by omega) d₁b d₂
          by_cases hψφ : ψ = φ
          · subst hψφ
            simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dha
            refine deriv_subset (Γ₂ := (Γ₁a ++ Γ₁b) ++ Γ₂.filter (· != ψ))
              (Δ₂ := (Δ₁a ++ Δ₁b).filter (· != ψ) ++ Δ₂) (fun x hx => ?_) (fun x hx => ?_) ⟨ha, dha⟩
            · simp only [List.mem_append, List.mem_filter] at hx ⊢; tauto
            · simp only [List.mem_append, List.mem_filter, List.filter_append] at hx ⊢; tauto
          · have hne : (ψ != φ) = true := by simp [hψφ]
            simp only [List.filter_cons, hne, ↓reduceIte, List.cons_append] at dha
            have dcut : ∃ h, Deriv k h ((Γ₁a ++ Γ₂.filter (· != φ)) ++ (Γ₁b ++ Γ₂.filter (· != φ)))
                ((Δ₁a.filter (· != φ) ++ Δ₂) ++ (Δ₁b.filter (· != φ) ++ Δ₂)) :=
              ⟨max ha hb + 1, .cut ψ hψ dha dhb⟩
            refine deriv_subset (fun x hx => ?_) (fun x hx => ?_) dcut
            · simp only [List.mem_append, List.mem_filter] at hx ⊢
              rcases hx with (h | h) | (h | h) <;> tauto
            · simp only [List.mem_append, List.mem_filter, List.filter_append] at hx ⊢
              rcases hx with (h | h) | (h | h) <;> tauto
        | @negR h₁' _ Δ₁' a d₁' =>
          by_cases hprin₁ : Form.neg a = φ
          · exact mix_elim_d2 hφ (fun hle => ih hle) hm (.negR d₁') (.negR _ _ _ hprin₁ d₁') d₂ hmem₂
          · have hne : (Form.neg a != φ) = true := by simp [hprin₁]
            obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
            simp only [List.filter_cons, hne, ↓reduceIte, List.cons_append]
            exact ⟨h + 1, .negR dh⟩
        | @conjR h₁a h₁b _ Δ₁' a b d₁a d₁b =>
          by_cases hprin₁ : Form.conj a b = φ
          · exact mix_elim_d2 hφ (fun hle => ih hle) hm (.conjR d₁a d₁b) (.conjR _ _ _ _ hprin₁ d₁a d₁b) d₂ hmem₂
          · have hne : (Form.conj a b != φ) = true := by simp [hprin₁]
            obtain ⟨ha, dha⟩ := ih (by omega) d₁a d₂
            obtain ⟨hb, dhb⟩ := ih (by omega) d₁b d₂
            simp only [List.filter_cons, hne, ↓reduceIte, List.cons_append]
            have dha' : ∃ h, Deriv k h (Γ₁ ++ Γ₂.filter (· != φ)) (a :: (Δ₁'.filter (· != φ) ++ Δ₂)) := by
              by_cases ha_eq : a = φ
              · subst ha_eq
                simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dha
                exact ⟨ha + 1, .wkR a dha⟩
              · have hne' : (a != φ) = true := by simp [ha_eq]
                simp only [List.filter_cons, hne', ↓reduceIte, List.cons_append] at dha
                exact ⟨ha, dha⟩
            have dhb' : ∃ h, Deriv k h (Γ₁ ++ Γ₂.filter (· != φ)) (b :: (Δ₁'.filter (· != φ) ++ Δ₂)) := by
              by_cases hb_eq : b = φ
              · subst hb_eq
                simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dhb
                exact ⟨hb + 1, .wkR b dhb⟩
              · have hne' : (b != φ) = true := by simp [hb_eq]
                simp only [List.filter_cons, hne', ↓reduceIte, List.cons_append] at dhb
                exact ⟨hb, dhb⟩
            exact ⟨max dha'.choose dhb'.choose + 1, .conjR dha'.choose_spec dhb'.choose_spec⟩
        | @disjR1 h₁' _ Δ₁' a b d₁' =>
          by_cases hprin₁ : Form.disj a b = φ
          · exact mix_elim_d2 hφ (fun hle => ih hle) hm (.disjR1 d₁') (.disjR1 _ _ _ _ hprin₁ d₁') d₂ hmem₂
          · have hne : (Form.disj a b != φ) = true := by simp [hprin₁]
            obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
            simp only [List.filter_cons, hne, ↓reduceIte, List.cons_append]
            have dh' : ∃ h', Deriv k h' (Γ₁ ++ Γ₂.filter (· != φ)) (a :: (Δ₁'.filter (· != φ) ++ Δ₂)) := by
              by_cases ha_eq : a = φ
              · subst ha_eq
                simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh
                exact ⟨h + 1, .wkR a dh⟩
              · have hne' : (a != φ) = true := by simp [ha_eq]
                simp only [List.filter_cons, hne', ↓reduceIte, List.cons_append] at dh
                exact ⟨h, dh⟩
            exact ⟨dh'.choose + 1, .disjR1 dh'.choose_spec⟩
        | @disjR2 h₁' _ Δ₁' a b d₁' =>
          by_cases hprin₁ : Form.disj a b = φ
          · exact mix_elim_d2 hφ (fun hle => ih hle) hm (.disjR2 d₁') (.disjR2 _ _ _ _ hprin₁ d₁') d₂ hmem₂
          · have hne : (Form.disj a b != φ) = true := by simp [hprin₁]
            obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
            simp only [List.filter_cons, hne, ↓reduceIte, List.cons_append]
            have dh' : ∃ h', Deriv k h' (Γ₁ ++ Γ₂.filter (· != φ)) (b :: (Δ₁'.filter (· != φ) ++ Δ₂)) := by
              by_cases hb_eq : b = φ
              · subst hb_eq
                simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh
                exact ⟨h + 1, .wkR b dh⟩
              · have hne' : (b != φ) = true := by simp [hb_eq]
                simp only [List.filter_cons, hne', ↓reduceIte, List.cons_append] at dh
                exact ⟨h, dh⟩
            exact ⟨dh'.choose + 1, .disjR2 dh'.choose_spec⟩
        | @impR h₁' _ Δ₁' a b d₁' =>
          by_cases hprin₁ : Form.imp a b = φ
          · exact mix_elim_d2 hφ (fun hle => ih hle) hm (.impR d₁') (.impR _ _ _ _ hprin₁ d₁') d₂ hmem₂
          · have hne : (Form.imp a b != φ) = true := by simp [hprin₁]
            obtain ⟨h, dh⟩ := ih (by omega) d₁' d₂
            simp only [List.filter_cons, hne, ↓reduceIte, List.cons_append]
            have dh' : ∃ h', Deriv k h' (a :: (Γ₁ ++ Γ₂.filter (· != φ))) (b :: (Δ₁'.filter (· != φ) ++ Δ₂)) := by
              by_cases hb_eq : b = φ
              · subst hb_eq
                simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at dh
                exact ⟨h + 1, .wkR b dh⟩
              · have hne' : (b != φ) = true := by simp [hb_eq]
                simp only [List.filter_cons, hne', ↓reduceIte, List.cons_append] at dh
                exact ⟨h, dh⟩
            exact ⟨dh'.choose + 1, .impR dh'.choose_spec⟩
      · have hf : Γ₂.filter (· != φ) = Γ₂ :=
          List.filter_eq_self.mpr (fun x hx => by simp [ne_of_mem_of_not_mem hx hmem₂])
        rw [hf]
        exact deriv_subset (fun x hx => by simp [hx]) (fun x hx => by simp [hx]) ⟨h₂, d₂⟩
    · have hf : Δ₁.filter (· != φ) = Δ₁ :=
        List.filter_eq_self.mpr (fun x hx => by simp [ne_of_mem_of_not_mem hx hmem₁])
      rw [hf]
      exact deriv_subset (fun x hx => by simp [hx]) (fun x hx => by simp [hx]) ⟨h₁, d₁⟩

private lemma cut_rank_elim [DecidableEq α] {k h : ℕ} {Γ Δ : List (Form α)}
    (d : Deriv (k + 1) h Γ Δ) : ∃ h', Deriv k h' Γ Δ := by
  induction d with
  | ax φ => exact ⟨0, .ax φ⟩
  | botL => exact ⟨0, .botL⟩
  | wkL φ _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .wkL φ d'⟩
  | wkR φ _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .wkR φ d'⟩
  | ctrL φ _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .ctrL φ d'⟩
  | ctrR φ _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .ctrR φ d'⟩
  | permL p _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .permL p d'⟩
  | permR p _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .permR p d'⟩
  | negL _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .negL d'⟩
  | negR _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .negR d'⟩
  | conjL1 _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .conjL1 d'⟩
  | conjL2 _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .conjL2 d'⟩
  | conjR _ _ ih₁ ih₂ =>
    obtain ⟨h₁', d₁'⟩ := ih₁; obtain ⟨h₂', d₂'⟩ := ih₂
    exact ⟨max h₁' h₂' + 1, .conjR d₁' d₂'⟩
  | disjL _ _ ih₁ ih₂ =>
    obtain ⟨h₁', d₁'⟩ := ih₁; obtain ⟨h₂', d₂'⟩ := ih₂
    exact ⟨max h₁' h₂' + 1, .disjL d₁' d₂'⟩
  | disjR1 _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .disjR1 d'⟩
  | disjR2 _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .disjR2 d'⟩
  | impL _ _ ih₁ ih₂ =>
    obtain ⟨h₁', d₁'⟩ := ih₁; obtain ⟨h₂', d₂'⟩ := ih₂
    exact ⟨max h₁' h₂' + 1, .impL d₁' d₂'⟩
  | impR _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .impR d'⟩
  | @cut _ _ Γ₁ Γ₂ Δ₁ Δ₂ φ hφ _ _ ih₁ ih₂ =>
    obtain ⟨h₁', d₁'⟩ := ih₁; obtain ⟨h₂', d₂'⟩ := ih₂
    have hφ' : φ.size ≤ k := Nat.lt_succ_iff.mp hφ
    obtain ⟨hm, dm⟩ := mix_elim hφ' (h₁' + h₂') le_rfl d₁' d₂'
    refine deriv_subset (fun x hx => ?_) (fun x hx => ?_) ⟨hm, dm⟩
    · simp only [List.mem_append, List.mem_filter] at hx ⊢
      rcases hx with h | ⟨h, hne⟩
      · exact Or.inl h
      · simp only [List.mem_cons, bne_iff_ne, ne_eq] at h hne
        rcases h with rfl | h
        · exact absurd rfl hne
        · exact Or.inr h
    · simp only [List.mem_append, List.mem_filter] at hx ⊢
      rcases hx with ⟨h, hne⟩ | h
      · simp only [List.mem_cons, bne_iff_ne, ne_eq] at h hne
        rcases h with rfl | h
        · exact absurd rfl hne
        · exact Or.inl h
      · exact Or.inr h

end Helpers

/-! ### 4. Main Theorems: Cut Elimination, Subformula Property, and Consistency -/

/-- **Gentzen's Cut-Elimination Theorem (Hauptsatz)**:
every sequent derivable in `LK` (with `cut`) has a cut-free derivation in `CutFree`. -/
theorem cut_elimination {α : Type*} [DecidableEq α] {Γ Δ : List (Form α)}
    (d : LK Γ Δ) : CutFree Γ Δ := by
  obtain ⟨k, h, dk⟩ := lk_to_deriv d
  have hzero : ∀ k h, Deriv k h Γ Δ → ∃ h', Deriv 0 h' Γ Δ := by
    intro k
    induction k with
    | zero => intro h d0; exact ⟨h, d0⟩
    | succ k ih =>
      intro h dk1
      obtain ⟨h', dk0⟩ := cut_rank_elim dk1
      exact ih h' dk0
  obtain ⟨h0, d0⟩ := hzero k h dk
  exact deriv_zero_to_cutFree d0

/-- Cut-free sequent calculus restricted to formulas in a set `S : Finset (Form α)`. -/
inductive CutFreeSub {α : Type*} [DecidableEq α] (S : Finset (Form α)) :
    List (Form α) → List (Form α) → Prop
  | ax (φ : Form α) (hφ : φ ∈ S) : CutFreeSub S [φ] [φ]
  | botL (hbot : Form.bot ∈ S) : CutFreeSub S [.bot] []
  | wkL {Γ Δ : List (Form α)} (φ : Form α) (hφ : φ ∈ S) :
      CutFreeSub S Γ Δ → CutFreeSub S (φ :: Γ) Δ
  | wkR {Γ Δ : List (Form α)} (φ : Form α) (hφ : φ ∈ S) :
      CutFreeSub S Γ Δ → CutFreeSub S Γ (φ :: Δ)
  | ctrL {Γ Δ : List (Form α)} (φ : Form α) (hφ : φ ∈ S) :
      CutFreeSub S (φ :: φ :: Γ) Δ → CutFreeSub S (φ :: Γ) Δ
  | ctrR {Γ Δ : List (Form α)} (φ : Form α) (hφ : φ ∈ S) :
      CutFreeSub S Γ (φ :: φ :: Δ) → CutFreeSub S Γ (φ :: Δ)
  | permL {Γ Γ' Δ : List (Form α)} :
      List.Perm Γ Γ' → CutFreeSub S Γ Δ → CutFreeSub S Γ' Δ
  | permR {Γ Δ Δ' : List (Form α)} :
      List.Perm Δ Δ' → CutFreeSub S Γ Δ → CutFreeSub S Γ Δ'
  | negL {Γ Δ : List (Form α)} {φ : Form α} (h : Form.neg φ ∈ S) :
      CutFreeSub S Γ (φ :: Δ) → CutFreeSub S (.neg φ :: Γ) Δ
  | negR {Γ Δ : List (Form α)} {φ : Form α} (h : Form.neg φ ∈ S) :
      CutFreeSub S (φ :: Γ) Δ → CutFreeSub S Γ (.neg φ :: Δ)
  | conjL1 {Γ Δ : List (Form α)} {φ ψ : Form α} (h : Form.conj φ ψ ∈ S) :
      CutFreeSub S (φ :: Γ) Δ → CutFreeSub S (.conj φ ψ :: Γ) Δ
  | conjL2 {Γ Δ : List (Form α)} {φ ψ : Form α} (h : Form.conj φ ψ ∈ S) :
      CutFreeSub S (ψ :: Γ) Δ → CutFreeSub S (.conj φ ψ :: Γ) Δ
  | conjR {Γ Δ : List (Form α)} {φ ψ : Form α} (h : Form.conj φ ψ ∈ S) :
      CutFreeSub S Γ (φ :: Δ) → CutFreeSub S Γ (ψ :: Δ) → CutFreeSub S Γ (.conj φ ψ :: Δ)
  | disjL {Γ Δ : List (Form α)} {φ ψ : Form α} (h : Form.disj φ ψ ∈ S) :
      CutFreeSub S (φ :: Γ) Δ → CutFreeSub S (ψ :: Γ) Δ → CutFreeSub S (.disj φ ψ :: Γ) Δ
  | disjR1 {Γ Δ : List (Form α)} {φ ψ : Form α} (h : Form.disj φ ψ ∈ S) :
      CutFreeSub S Γ (φ :: Δ) → CutFreeSub S Γ (.disj φ ψ :: Δ)
  | disjR2 {Γ Δ : List (Form α)} {φ ψ : Form α} (h : Form.disj φ ψ ∈ S) :
      CutFreeSub S Γ (ψ :: Δ) → CutFreeSub S Γ (.disj φ ψ :: Δ)
  | impL {Γ Δ : List (Form α)} {φ ψ : Form α} (h : Form.imp φ ψ ∈ S) :
      CutFreeSub S Γ (φ :: Δ) → CutFreeSub S (ψ :: Γ) Δ → CutFreeSub S (.imp φ ψ :: Γ) Δ
  | impR {Γ Δ : List (Form α)} {φ ψ : Form α} (h : Form.imp φ ψ ∈ S) :
      CutFreeSub S (φ :: Γ) (ψ :: Δ) → CutFreeSub S Γ (.imp φ ψ :: Δ)

/-- All subformulas of formulas occurring in a list. -/
def subformulasList {α : Type*} [DecidableEq α] (L : List (Form α)) : Finset (Form α) :=
  L.foldr (fun φ acc => φ.subformulas ∪ acc) ∅

lemma mem_subformulasList {α : Type*} [DecidableEq α] {χ : Form α} {L : List (Form α)} :
    χ ∈ subformulasList L ↔ ∃ φ ∈ L, χ ∈ φ.subformulas := by
  induction L with
  | nil => simp [subformulasList]
  | cons φ L ih =>
    simp only [subformulasList, List.foldr_cons, Finset.mem_union, List.mem_cons] at ih ⊢
    constructor
    · rintro (h | h)
      · exact ⟨φ, Or.inl rfl, h⟩
      · obtain ⟨ψ, hψ, hχ⟩ := ih.mp h
        exact ⟨ψ, Or.inr hψ, hχ⟩
    · rintro ⟨ψ, rfl | hψ, hχ⟩
      · exact Or.inl hχ
      · exact Or.inr (ih.mpr ⟨ψ, hψ, hχ⟩)

private lemma cutFreeSub_mono {α : Type*} [DecidableEq α] {S₁ S₂ : Finset (Form α)}
    (hsub : S₁ ⊆ S₂) {Γ Δ : List (Form α)} (d : CutFreeSub S₁ Γ Δ) :
    CutFreeSub S₂ Γ Δ := by
  induction d with
  | ax φ hφ => exact .ax φ (hsub hφ)
  | botL hbot => exact .botL (hsub hbot)
  | wkL φ hφ _ ih => exact .wkL φ (hsub hφ) ih
  | wkR φ hφ _ ih => exact .wkR φ (hsub hφ) ih
  | ctrL φ hφ _ ih => exact .ctrL φ (hsub hφ) ih
  | ctrR φ hφ _ ih => exact .ctrR φ (hsub hφ) ih
  | permL p _ ih => exact .permL p ih
  | permR p _ ih => exact .permR p ih
  | negL h _ ih => exact .negL (hsub h) ih
  | negR h _ ih => exact .negR (hsub h) ih
  | conjL1 h _ ih => exact .conjL1 (hsub h) ih
  | conjL2 h _ ih => exact .conjL2 (hsub h) ih
  | conjR h _ _ ih₁ ih₂ => exact .conjR (hsub h) ih₁ ih₂
  | disjL h _ _ ih₁ ih₂ => exact .disjL (hsub h) ih₁ ih₂
  | disjR1 h _ ih => exact .disjR1 (hsub h) ih
  | disjR2 h _ ih => exact .disjR2 (hsub h) ih
  | impL h _ _ ih₁ ih₂ => exact .impL (hsub h) ih₁ ih₂
  | impR h _ ih => exact .impR (hsub h) ih

private lemma subformulasList_subset_of_subset {α : Type*} [DecidableEq α]
    {L₁ L₂ : List (Form α)} (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    subformulasList L₁ ⊆ subformulasList L₂ := by
  intro ψ hψ
  rw [mem_subformulasList] at hψ ⊢
  rcases hψ with ⟨χ, hχ, hψχ⟩
  exact ⟨χ, hsub χ hχ, hψχ⟩

private lemma subformulasList_cons_sub {α : Type*} [DecidableEq α]
    (φ : Form α) (L : List (Form α)) {ψ : Form α} (hψ : ψ ∈ φ.subformulas) :
    subformulasList (ψ :: L) ⊆ subformulasList (φ :: L) := by
  intro χ hχ
  rw [mem_subformulasList] at hχ ⊢
  rcases hχ with ⟨ξ, hξ, hχξ⟩
  simp only [List.mem_cons] at hξ
  rcases hξ with rfl | hξ
  · exact ⟨φ, by simp, Form.subformulas_trans hχξ hψ⟩
  · exact ⟨ξ, by simp [hξ], hχξ⟩

/-- **Subformula property**: every cut-free derivation of `Γ ⊢ Δ` can be carried out
using only subformulas of formulas in `Γ` and `Δ`. -/
theorem subformula_property {α : Type*} [DecidableEq α] {Γ Δ : List (Form α)}
    (d : CutFree Γ Δ) :
    CutFreeSub (subformulasList Γ ∪ subformulasList Δ) Γ Δ := by
  induction d with
  | ax φ =>
    exact .ax φ (Finset.mem_union_left _ (mem_subformulasList.mpr
      ⟨φ, by simp, Form.self_mem_subformulas φ⟩))
  | botL =>
    exact .botL (Finset.mem_union_left _ (mem_subformulasList.mpr
      ⟨Form.bot, by simp, Form.self_mem_subformulas Form.bot⟩))
  | @wkL Γ Δ φ _ ih =>
    have hmem : φ ∈ subformulasList (φ :: Γ) ∪ subformulasList Δ :=
      Finset.mem_union_left _ (mem_subformulasList.mpr
        ⟨φ, by simp, Form.self_mem_subformulas φ⟩)
    exact .wkL φ hmem (cutFreeSub_mono (Finset.union_subset_union_left
      (subformulasList_subset_of_subset (fun x hx => by simp [hx]))) ih)
  | @wkR Γ Δ φ _ ih =>
    have hmem : φ ∈ subformulasList Γ ∪ subformulasList (φ :: Δ) :=
      Finset.mem_union_right _ (mem_subformulasList.mpr
        ⟨φ, by simp, Form.self_mem_subformulas φ⟩)
    exact .wkR φ hmem (cutFreeSub_mono (Finset.union_subset_union_right
      (subformulasList_subset_of_subset (fun x hx => by simp [hx]))) ih)
  | @ctrL Γ Δ φ _ ih =>
    have hmem : φ ∈ subformulasList (φ :: Γ) ∪ subformulasList Δ :=
      Finset.mem_union_left _ (mem_subformulasList.mpr
        ⟨φ, by simp, Form.self_mem_subformulas φ⟩)
    exact .ctrL φ hmem (cutFreeSub_mono (Finset.union_subset_union_left
      (subformulasList_subset_of_subset (fun x hx => by simp_all))) ih)
  | @ctrR Γ Δ φ _ ih =>
    have hmem : φ ∈ subformulasList Γ ∪ subformulasList (φ :: Δ) :=
      Finset.mem_union_right _ (mem_subformulasList.mpr
        ⟨φ, by simp, Form.self_mem_subformulas φ⟩)
    exact .ctrR φ hmem (cutFreeSub_mono (Finset.union_subset_union_right
      (subformulasList_subset_of_subset (fun x hx => by simp_all))) ih)
  | @permL Γ Γ' Δ p _ ih =>
    exact .permL p (cutFreeSub_mono (Finset.union_subset_union_left
      (subformulasList_subset_of_subset (fun x hx => p.mem_iff.mp hx))) ih)
  | @permR Γ Δ Δ' p _ ih =>
    exact .permR p (cutFreeSub_mono (Finset.union_subset_union_right
      (subformulasList_subset_of_subset (fun x hx => p.mem_iff.mp hx))) ih)
  | @negL Γ Δ φ _ ih =>
    have hmem : Form.neg φ ∈ subformulasList (.neg φ :: Γ) ∪ subformulasList Δ :=
      Finset.mem_union_left _ (mem_subformulasList.mpr
        ⟨Form.neg φ, by simp, Form.self_mem_subformulas _⟩)
    have hsub : subformulasList Γ ∪ subformulasList (φ :: Δ) ⊆
        subformulasList (.neg φ :: Γ) ∪ subformulasList Δ := by
      intro χ hχ
      simp only [Finset.mem_union] at hχ
      rcases hχ with hχ | hχ
      · exact Finset.mem_union_left _ (subformulasList_subset_of_subset (fun x hx => by simp [hx]) hχ)
      · rw [mem_subformulasList] at hχ
        rcases hχ with ⟨ξ, hξ, hχξ⟩
        simp only [List.mem_cons] at hξ
        rcases hξ with rfl | hξ
        · exact Finset.mem_union_left _ (mem_subformulasList.mpr
            ⟨Form.neg ξ, by simp,
              Form.subformulas_trans hχξ (by simp [Form.subformulas]; exact Or.inr (Form.self_mem_subformulas ξ))⟩)
        · exact Finset.mem_union_right _ (mem_subformulasList.mpr ⟨ξ, hξ, hχξ⟩)
    exact .negL hmem (cutFreeSub_mono hsub ih)
  | @negR Γ Δ φ _ ih =>
    have hmem : Form.neg φ ∈ subformulasList Γ ∪ subformulasList (.neg φ :: Δ) :=
      Finset.mem_union_right _ (mem_subformulasList.mpr
        ⟨Form.neg φ, by simp, Form.self_mem_subformulas _⟩)
    have hsub : subformulasList (φ :: Γ) ∪ subformulasList Δ ⊆
        subformulasList Γ ∪ subformulasList (.neg φ :: Δ) := by
      intro χ hχ
      simp only [Finset.mem_union] at hχ
      rcases hχ with hχ | hχ
      · rw [mem_subformulasList] at hχ
        rcases hχ with ⟨ξ, hξ, hχξ⟩
        simp only [List.mem_cons] at hξ
        rcases hξ with rfl | hξ
        · exact Finset.mem_union_right _ (mem_subformulasList.mpr
            ⟨Form.neg ξ, by simp,
              Form.subformulas_trans hχξ (by simp [Form.subformulas]; exact Or.inr (Form.self_mem_subformulas ξ))⟩)
        · exact Finset.mem_union_left _ (mem_subformulasList.mpr ⟨ξ, hξ, hχξ⟩)
      · exact Finset.mem_union_right _ (subformulasList_subset_of_subset (fun x hx => by simp [hx]) hχ)
    exact .negR hmem (cutFreeSub_mono hsub ih)
  | @conjL1 Γ Δ φ ψ _ ih =>
    have hmem : Form.conj φ ψ ∈ subformulasList (.conj φ ψ :: Γ) ∪ subformulasList Δ :=
      Finset.mem_union_left _ (mem_subformulasList.mpr
        ⟨Form.conj φ ψ, by simp, Form.self_mem_subformulas _⟩)
    exact .conjL1 hmem (cutFreeSub_mono (Finset.union_subset_union_left
      (subformulasList_cons_sub (.conj φ ψ) Γ
        (by simp [Form.subformulas, Form.self_mem_subformulas]))) ih)
  | @conjL2 Γ Δ φ ψ _ ih =>
    have hmem : Form.conj φ ψ ∈ subformulasList (.conj φ ψ :: Γ) ∪ subformulasList Δ :=
      Finset.mem_union_left _ (mem_subformulasList.mpr
        ⟨Form.conj φ ψ, by simp, Form.self_mem_subformulas _⟩)
    exact .conjL2 hmem (cutFreeSub_mono (Finset.union_subset_union_left
      (subformulasList_cons_sub (.conj φ ψ) Γ
        (by simp [Form.subformulas, Form.self_mem_subformulas]))) ih)
  | @conjR Γ Δ φ ψ _ _ ih₁ ih₂ =>
    have hmem : Form.conj φ ψ ∈ subformulasList Γ ∪ subformulasList (.conj φ ψ :: Δ) :=
      Finset.mem_union_right _ (mem_subformulasList.mpr
        ⟨Form.conj φ ψ, by simp, Form.self_mem_subformulas _⟩)
    exact .conjR hmem
      (cutFreeSub_mono (Finset.union_subset_union_right
        (subformulasList_cons_sub (.conj φ ψ) Δ
          (by simp [Form.subformulas, Form.self_mem_subformulas]))) ih₁)
      (cutFreeSub_mono (Finset.union_subset_union_right
        (subformulasList_cons_sub (.conj φ ψ) Δ
          (by simp [Form.subformulas, Form.self_mem_subformulas]))) ih₂)
  | @disjL Γ Δ φ ψ _ _ ih₁ ih₂ =>
    have hmem : Form.disj φ ψ ∈ subformulasList (.disj φ ψ :: Γ) ∪ subformulasList Δ :=
      Finset.mem_union_left _ (mem_subformulasList.mpr
        ⟨Form.disj φ ψ, by simp, Form.self_mem_subformulas _⟩)
    exact .disjL hmem
      (cutFreeSub_mono (Finset.union_subset_union_left
        (subformulasList_cons_sub (.disj φ ψ) Γ
          (by simp [Form.subformulas, Form.self_mem_subformulas]))) ih₁)
      (cutFreeSub_mono (Finset.union_subset_union_left
        (subformulasList_cons_sub (.disj φ ψ) Γ
          (by simp [Form.subformulas, Form.self_mem_subformulas]))) ih₂)
  | @disjR1 Γ Δ φ ψ _ ih =>
    have hmem : Form.disj φ ψ ∈ subformulasList Γ ∪ subformulasList (.disj φ ψ :: Δ) :=
      Finset.mem_union_right _ (mem_subformulasList.mpr
        ⟨Form.disj φ ψ, by simp, Form.self_mem_subformulas _⟩)
    exact .disjR1 hmem (cutFreeSub_mono (Finset.union_subset_union_right
      (subformulasList_cons_sub (.disj φ ψ) Δ
        (by simp [Form.subformulas, Form.self_mem_subformulas]))) ih)
  | @disjR2 Γ Δ φ ψ _ ih =>
    have hmem : Form.disj φ ψ ∈ subformulasList Γ ∪ subformulasList (.disj φ ψ :: Δ) :=
      Finset.mem_union_right _ (mem_subformulasList.mpr
        ⟨Form.disj φ ψ, by simp, Form.self_mem_subformulas _⟩)
    exact .disjR2 hmem (cutFreeSub_mono (Finset.union_subset_union_right
      (subformulasList_cons_sub (.disj φ ψ) Δ
        (by simp [Form.subformulas, Form.self_mem_subformulas]))) ih)
  | @impL Γ Δ φ ψ _ _ ih₁ ih₂ =>
    have hmem : Form.imp φ ψ ∈ subformulasList (.imp φ ψ :: Γ) ∪ subformulasList Δ :=
      Finset.mem_union_left _ (mem_subformulasList.mpr
        ⟨Form.imp φ ψ, by simp, Form.self_mem_subformulas _⟩)
    have hsub1 : subformulasList Γ ∪ subformulasList (φ :: Δ) ⊆
        subformulasList (.imp φ ψ :: Γ) ∪ subformulasList Δ := by
      intro χ hχ
      simp only [Finset.mem_union] at hχ
      rcases hχ with hχ | hχ
      · exact Finset.mem_union_left _ (subformulasList_subset_of_subset (fun x hx => by simp [hx]) hχ)
      · rw [mem_subformulasList] at hχ
        rcases hχ with ⟨ξ, hξ, hχξ⟩
        simp only [List.mem_cons] at hξ
        rcases hξ with rfl | hξ
        · exact Finset.mem_union_left _ (mem_subformulasList.mpr
            ⟨Form.imp ξ ψ, by simp,
              Form.subformulas_trans hχξ (by simp [Form.subformulas]; exact Or.inr (Or.inl (Form.self_mem_subformulas ξ)))⟩)
        · exact Finset.mem_union_right _ (mem_subformulasList.mpr ⟨ξ, hξ, hχξ⟩)
    exact .impL hmem (cutFreeSub_mono hsub1 ih₁)
      (cutFreeSub_mono (Finset.union_subset_union_left
        (subformulasList_cons_sub (.imp φ ψ) Γ
          (by simp [Form.subformulas, Form.self_mem_subformulas]))) ih₂)
  | @impR Γ Δ φ ψ _ ih =>
    have hmem : Form.imp φ ψ ∈ subformulasList Γ ∪ subformulasList (.imp φ ψ :: Δ) :=
      Finset.mem_union_right _ (mem_subformulasList.mpr
        ⟨Form.imp φ ψ, by simp, Form.self_mem_subformulas _⟩)
    have hsub : subformulasList (φ :: Γ) ∪ subformulasList (ψ :: Δ) ⊆
        subformulasList Γ ∪ subformulasList (.imp φ ψ :: Δ) := by
      intro χ hχ
      simp only [Finset.mem_union] at hχ
      rcases hχ with hχ | hχ
      · rw [mem_subformulasList] at hχ
        rcases hχ with ⟨ξ, hξ, hχξ⟩
        simp only [List.mem_cons] at hξ
        rcases hξ with rfl | hξ
        · exact Finset.mem_union_right _ (mem_subformulasList.mpr
            ⟨Form.imp ξ ψ, by simp,
              Form.subformulas_trans hχξ (by simp [Form.subformulas]; exact Or.inr (Or.inl (Form.self_mem_subformulas ξ)))⟩)
        · exact Finset.mem_union_left _ (mem_subformulasList.mpr ⟨ξ, hξ, hχξ⟩)
      · exact Finset.mem_union_right _ (subformulasList_cons_sub (.imp φ ψ) Δ
          (by simp [Form.subformulas, Form.self_mem_subformulas]) hχ)
    exact .impR hmem (cutFreeSub_mono hsub ih)

private lemma cutFree_not_empty {α : Type*} {Γ Δ : List (Form α)} (d : CutFree Γ Δ) :
    Γ ≠ [] ∨ Δ ≠ [] := by
  induction d with
  | ax _ => exact Or.inl (by simp)
  | botL => exact Or.inl (by simp)
  | wkL _ _ _ => exact Or.inl (by simp)
  | wkR _ _ _ => exact Or.inr (by simp)
  | ctrL _ _ _ => exact Or.inl (by simp)
  | ctrR _ _ _ => exact Or.inr (by simp)
  | permL p _ ih =>
    rcases ih with h | h
    · exact Or.inl (fun hem => by rw [hem] at p; exact h p.eq_nil)
    · exact Or.inr h
  | permR p _ ih =>
    rcases ih with h | h
    · exact Or.inl h
    · exact Or.inr (fun hem => by rw [hem] at p; exact h p.eq_nil)
  | negL _ _ => exact Or.inl (by simp)
  | negR _ _ => exact Or.inr (by simp)
  | conjL1 _ _ => exact Or.inl (by simp)
  | conjL2 _ _ => exact Or.inl (by simp)
  | conjR _ _ _ _ => exact Or.inr (by simp)
  | disjL _ _ _ _ => exact Or.inl (by simp)
  | disjR1 _ _ => exact Or.inr (by simp)
  | disjR2 _ _ => exact Or.inr (by simp)
  | impL _ _ _ _ => exact Or.inl (by simp)
  | impR _ _ => exact Or.inr (by simp)

/-- **Consistency of `LK`**: the empty sequent `[] ⊢ []` is not derivable in `LK`. -/
theorem consistency {α : Type*} [DecidableEq α] : ¬ LK ([] : List (Form α)) [] := by
  intro d
  have hcf : CutFree ([] : List (Form α)) [] := cut_elimination d
  rcases cutFree_not_empty hcf with h | h <;> exact h rfl

end

end CutElimination
