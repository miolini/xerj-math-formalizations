module

public import Mathlib.Data.Set.Insert

/-!
# Deduction theorem (Hilbert-style propositional calculus)

This file proves the Deduction theorem (`Q1182249` in the Xerj Math observatory /
Mathlib 1000+ list) for classical Hilbert-style propositional logic:

* `DeductionTheorem.Formula`: propositional formulas built from atomic propositions `α`,
  falsum `⊥` (`bot`), and implication `→` (`imp`).
* `DeductionTheorem.Provable`: Hilbert-style derivability `Γ ⊢ φ` from hypotheses
  `Γ : Set (Formula α)` using the classical axiom schemas `(K)`, `(S)`, `(DN)` and Modus Ponens.
* `DeductionTheorem.provable_imp_self`: `Γ ⊢ φ → φ`.
* `DeductionTheorem.deduction_theorem`: `(insert φ Γ ⊢ ψ) ↔ (Γ ⊢ φ → ψ)`.
* `DeductionTheorem.deduction_list`: iterated deduction theorem for a finite list of hypotheses.
* `DeductionTheorem.Formula.eval`, `DeductionTheorem.soundness`, and
  `DeductionTheorem.consistency`: truth-table soundness and consistency of the Hilbert system.
-/

namespace DeductionTheorem

public section

/-- Propositional formulas over a type `α` of atomic propositions. -/
inductive Formula (α : Type*) where
  | atom (a : α)
  | bot
  | imp (φ ψ : Formula α)
  deriving DecidableEq

/-- Hilbert-style derivability `Provable Γ φ` from a set of hypotheses `Γ`, using the classical
axiom schemas `(K)`, `(S)`, double-negation elimination `(DN)`, and Modus Ponens. -/
inductive Provable {α : Type*} (Γ : Set (Formula α)) : Formula α → Prop where
  | ax {φ : Formula α} (h : φ ∈ Γ) : Provable Γ φ
  | axK (φ ψ : Formula α) : Provable Γ (φ.imp (ψ.imp φ))
  | axS (φ ψ χ : Formula α) :
      Provable Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | axDN (φ : Formula α) : Provable Γ (((φ.imp .bot).imp .bot).imp φ)
  | mp {φ ψ : Formula α} : Provable Γ (φ.imp ψ) → Provable Γ φ → Provable Γ ψ

/-- Monotonicity (weakening) of Hilbert derivability with respect to the hypothesis set. -/
theorem provable_mono {α : Type*} {Γ Δ : Set (Formula α)} {φ : Formula α}
    (hsub : Γ ⊆ Δ) (h : Provable Γ φ) : Provable Δ φ := by
  induction h with
  | ax hmem => exact .ax (hsub hmem)
  | axK φ ψ => exact .axK φ ψ
  | axS φ ψ χ => exact .axS φ ψ χ
  | axDN φ => exact .axDN φ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Identity theorem `Γ ⊢ φ → φ` derived from `(S)` and `(K)`. -/
theorem provable_imp_self {α : Type*} (Γ : Set (Formula α)) (φ : Formula α) :
    Provable Γ (φ.imp φ) := by
  have h1 : Provable Γ ((φ.imp ((φ.imp φ).imp φ)).imp ((φ.imp (φ.imp φ)).imp (φ.imp φ))) :=
    .axS φ (φ.imp φ) φ
  have h2 : Provable Γ (φ.imp ((φ.imp φ).imp φ)) := .axK φ (φ.imp φ)
  have h3 : Provable Γ ((φ.imp (φ.imp φ)).imp (φ.imp φ)) := .mp h1 h2
  have h4 : Provable Γ (φ.imp (φ.imp φ)) := .axK φ φ
  exact .mp h3 h4

/-- Forward direction of the Deduction theorem: if `insert φ Γ ⊢ ψ`, then `Γ ⊢ φ → ψ`. -/
theorem deduction_mp {α : Type*} {Γ : Set (Formula α)} {φ ψ : Formula α}
    (h : Provable (insert φ Γ) ψ) : Provable Γ (φ.imp ψ) := by
  induction h with
  | ax hmem =>
    rcases Set.mem_insert_iff.mp hmem with rfl | hΓ
    · exact provable_imp_self Γ _
    · exact .mp (.axK _ φ) (.ax hΓ)
  | axK ψ χ => exact .mp (.axK _ φ) (.axK ψ χ)
  | axS ψ χ θ => exact .mp (.axK _ φ) (.axS ψ χ θ)
  | axDN ψ => exact .mp (.axK _ φ) (.axDN ψ)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.axS φ _ _) ih1) ih2

/-- Converse direction of the Deduction theorem: if `Γ ⊢ φ → ψ`, then `insert φ Γ ⊢ ψ`. -/
theorem deduction_mpr {α : Type*} {Γ : Set (Formula α)} {φ ψ : Formula α}
    (h : Provable Γ (φ.imp ψ)) : Provable (insert φ Γ) ψ :=
  .mp (provable_mono (Set.subset_insert φ Γ) h) (.ax (Set.mem_insert φ Γ))

/-- **The Deduction theorem** for Hilbert-style propositional calculus:
`insert φ Γ ⊢ ψ` if and only if `Γ ⊢ φ → ψ`. -/
theorem deduction_theorem {α : Type*} {Γ : Set (Formula α)} {φ ψ : Formula α} :
    Provable (insert φ Γ) ψ ↔ Provable Γ (φ.imp ψ) :=
  ⟨deduction_mp, deduction_mpr⟩

/-- Iterated Deduction theorem for a finite list of hypotheses. -/
theorem deduction_list {α : Type*} (Γ : Set (Formula α)) (Δ : List (Formula α))
    (ψ : Formula α) :
    Provable (Δ.foldl (fun s a => insert a s) Γ) ψ ↔ Provable Γ (Δ.foldr Formula.imp ψ) := by
  induction Δ generalizing Γ with
  | nil => rfl
  | cons φ Δ ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    exact (ih (insert φ Γ)).trans deduction_theorem

/-- Boolean truth-table evaluation of a propositional formula under a valuation `v : α → Bool`. -/
def Formula.eval {α : Type*} (v : α → Bool) : Formula α → Bool
  | .atom a => v a
  | .bot => false
  | .imp φ ψ => !φ.eval v || ψ.eval v

/-- Soundness of the Hilbert calculus with respect to Boolean valuations: if `Γ ⊢ φ`, then every
valuation satisfying all formulas in `Γ` also satisfies `φ`. -/
theorem soundness {α : Type*} {Γ : Set (Formula α)} {φ : Formula α}
    (h : Provable Γ φ) (v : α → Bool) (hΓ : ∀ γ ∈ Γ, γ.eval v = true) :
    φ.eval v = true := by
  induction h with
  | ax hmem => exact hΓ _ hmem
  | axK φ ψ =>
    simp only [Formula.eval]
    cases φ.eval v <;> cases ψ.eval v <;> rfl
  | axS φ ψ χ =>
    simp only [Formula.eval]
    cases φ.eval v <;> cases ψ.eval v <;> cases χ.eval v <;> rfl
  | axDN φ =>
    simp only [Formula.eval]
    cases φ.eval v <;> rfl
  | mp _ _ ih1 ih2 =>
    simp only [Formula.eval] at ih1
    rw [ih2] at ih1
    simpa using ih1

/-- Consistency of the Hilbert calculus: `⊥` is not provable from the empty context. -/
theorem consistency {α : Type*} : ¬ Provable (∅ : Set (Formula α)) .bot := by
  intro h
  have hfalse := soundness h (fun _ => false) (fun _ hmem => (Set.notMem_empty _ hmem).elim)
  simp [Formula.eval] at hfalse

end

end DeductionTheorem
