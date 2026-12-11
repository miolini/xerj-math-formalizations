module

public import Mathlib.Data.Set.Insert

/-!
# Glivenko's theorem

This file proves Glivenko's theorem (`Q5299605` in the Xerj Math observatory / Mathlib 1000+ list)
relating classical propositional calculus (`CPC`) and intuitionistic propositional calculus (`IPC`):

* `Glivenko.Form`: propositional formulas over atomic propositions `α` with `var`, `bot`, `imp`,
  `and`, `or`, and derived negation `neg φ := φ.imp .bot`.
* `Glivenko.ProvIPC` and `Glivenko.ProvCPC`: Hilbert-style derivability from a hypothesis set `Γ`
  in intuitionistic propositional logic (`ProvIPC`) and classical propositional logic (`ProvCPC`,
  adding double-negation elimination `¬¬φ → φ`).
* `Glivenko.IPC` and `Glivenko.CPC`: theoremhood (derivability from `∅`).
* `Glivenko.glivenko_ctx`: contextual Glivenko's theorem,
  `ProvCPC Γ φ ↔ ProvIPC Γ φ.neg.neg`.
* `Glivenko.glivenko_theorem`: `CPC φ ↔ IPC φ.neg.neg`.
* `Glivenko.glivenko_neg`: `CPC φ.neg ↔ IPC φ.neg`.
* `Glivenko.glivenko_equiconsistent`: `CPC .bot ↔ IPC .bot`.
-/

namespace Glivenko

public section

/-- Propositional formulas over atomic propositions `α` with all standard connectives. -/
inductive Form (α : Type*) where
  | var (a : α)
  | bot
  | imp (φ ψ : Form α)
  | and (φ ψ : Form α)
  | or (φ ψ : Form α)
  deriving DecidableEq

/-- Derived negation `¬φ := φ → ⊥`. -/
abbrev Form.neg {α : Type*} (φ : Form α) : Form α :=
  φ.imp .bot

/-- Hilbert-style derivability in Intuitionistic Propositional Calculus (`IPC`) from context `Γ`. -/
inductive ProvIPC {α : Type*} (Γ : Set (Form α)) : Form α → Prop where
  | ax {φ : Form α} (h : φ ∈ Γ) : ProvIPC Γ φ
  | axK (φ ψ : Form α) : ProvIPC Γ (φ.imp (ψ.imp φ))
  | axS (φ ψ χ : Form α) : ProvIPC Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | axAndIntro (φ ψ : Form α) : ProvIPC Γ (φ.imp (ψ.imp (φ.and ψ)))
  | axAndElimL (φ ψ : Form α) : ProvIPC Γ ((φ.and ψ).imp φ)
  | axAndElimR (φ ψ : Form α) : ProvIPC Γ ((φ.and ψ).imp ψ)
  | axOrIntroL (φ ψ : Form α) : ProvIPC Γ (φ.imp (φ.or ψ))
  | axOrIntroR (φ ψ : Form α) : ProvIPC Γ (ψ.imp (φ.or ψ))
  | axOrElim (φ ψ χ : Form α) :
      ProvIPC Γ ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  | axEFQ (φ : Form α) : ProvIPC Γ (Form.bot.imp φ)
  | mp {φ ψ : Form α} : ProvIPC Γ (φ.imp ψ) → ProvIPC Γ φ → ProvIPC Γ ψ

/-- Hilbert-style derivability in Classical Propositional Calculus (`CPC`) from context `Γ`,
extending `IPC` with double-negation elimination `¬¬φ → φ`. -/
inductive ProvCPC {α : Type*} (Γ : Set (Form α)) : Form α → Prop where
  | ax {φ : Form α} (h : φ ∈ Γ) : ProvCPC Γ φ
  | axK (φ ψ : Form α) : ProvCPC Γ (φ.imp (ψ.imp φ))
  | axS (φ ψ χ : Form α) : ProvCPC Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | axAndIntro (φ ψ : Form α) : ProvCPC Γ (φ.imp (ψ.imp (φ.and ψ)))
  | axAndElimL (φ ψ : Form α) : ProvCPC Γ ((φ.and ψ).imp φ)
  | axAndElimR (φ ψ : Form α) : ProvCPC Γ ((φ.and ψ).imp ψ)
  | axOrIntroL (φ ψ : Form α) : ProvCPC Γ (φ.imp (φ.or ψ))
  | axOrIntroR (φ ψ : Form α) : ProvCPC Γ (ψ.imp (φ.or ψ))
  | axOrElim (φ ψ χ : Form α) :
      ProvCPC Γ ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  | axEFQ (φ : Form α) : ProvCPC Γ (Form.bot.imp φ)
  | axDNE (φ : Form α) : ProvCPC Γ (φ.neg.neg.imp φ)
  | mp {φ ψ : Form α} : ProvCPC Γ (φ.imp ψ) → ProvCPC Γ φ → ProvCPC Γ ψ

/-- Theoremhood in Intuitionistic Propositional Calculus (`∅ ⊢_IPC φ`). -/
abbrev IPC {α : Type*} (φ : Form α) : Prop := ProvIPC ∅ φ

/-- Theoremhood in Classical Propositional Calculus (`∅ ⊢_CPC φ`). -/
abbrev CPC {α : Type*} (φ : Form α) : Prop := ProvCPC ∅ φ

end

/-! ### Helper lemmas in IPC -/

private lemma provIPC_mono {α : Type*} {Γ Δ : Set (Form α)} {φ : Form α}
    (hsub : Γ ⊆ Δ) (h : ProvIPC Γ φ) : ProvIPC Δ φ := by
  induction h with
  | ax hmem => exact .ax (hsub hmem)
  | axK φ ψ => exact .axK φ ψ
  | axS φ ψ χ => exact .axS φ ψ χ
  | axAndIntro φ ψ => exact .axAndIntro φ ψ
  | axAndElimL φ ψ => exact .axAndElimL φ ψ
  | axAndElimR φ ψ => exact .axAndElimR φ ψ
  | axOrIntroL φ ψ => exact .axOrIntroL φ ψ
  | axOrIntroR φ ψ => exact .axOrIntroR φ ψ
  | axOrElim φ ψ χ => exact .axOrElim φ ψ χ
  | axEFQ φ => exact .axEFQ φ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

private lemma provIPC_imp_self {α : Type*} (Γ : Set (Form α)) (φ : Form α) :
    ProvIPC Γ (φ.imp φ) :=
  .mp (.mp (.axS φ (φ.imp φ) φ) (.axK φ (φ.imp φ))) (.axK φ φ)

private lemma provIPC_deduction {α : Type*} {Γ : Set (Form α)} {φ ψ : Form α}
    (h : ProvIPC (insert φ Γ) ψ) : ProvIPC Γ (φ.imp ψ) := by
  induction h with
  | ax hmem =>
    rcases Set.mem_insert_iff.mp hmem with rfl | hΓ
    · exact provIPC_imp_self Γ _
    · exact .mp (.axK _ φ) (.ax hΓ)
  | axK ψ χ => exact .mp (.axK _ φ) (.axK ψ χ)
  | axS ψ χ θ => exact .mp (.axK _ φ) (.axS ψ χ θ)
  | axAndIntro ψ χ => exact .mp (.axK _ φ) (.axAndIntro ψ χ)
  | axAndElimL ψ χ => exact .mp (.axK _ φ) (.axAndElimL ψ χ)
  | axAndElimR ψ χ => exact .mp (.axK _ φ) (.axAndElimR ψ χ)
  | axOrIntroL ψ χ => exact .mp (.axK _ φ) (.axOrIntroL ψ χ)
  | axOrIntroR ψ χ => exact .mp (.axK _ φ) (.axOrIntroR ψ χ)
  | axOrElim ψ χ θ => exact .mp (.axK _ φ) (.axOrElim ψ χ θ)
  | axEFQ ψ => exact .mp (.axK _ φ) (.axEFQ ψ)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.axS φ _ _) ih1) ih2

/-- Double-negation introduction in `IPC`: `Γ ⊢_IPC φ → ¬¬φ`. -/
private lemma provIPC_dni {α : Type*} (Γ : Set (Form α)) (φ : Form α) :
    ProvIPC Γ (φ.imp φ.neg.neg) := by
  apply provIPC_deduction
  apply provIPC_deduction
  exact .mp (.ax (Set.mem_insert _ _)) (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- Triple-negation elimination in `IPC`: `Γ ⊢_IPC ¬¬¬φ → ¬φ`. -/
private lemma provIPC_tne {α : Type*} (Γ : Set (Form α)) (φ : Form α) :
    ProvIPC Γ (φ.neg.neg.neg.imp φ.neg) := by
  apply provIPC_deduction
  apply provIPC_deduction
  have hnnn : ProvIPC (insert φ (insert φ.neg.neg.neg Γ)) φ.neg.neg.neg :=
    .ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hnn : ProvIPC (insert φ (insert φ.neg.neg.neg Γ)) φ.neg.neg :=
    .mp (provIPC_dni _ φ) (.ax (Set.mem_insert _ _))
  exact .mp hnnn hnn

/-- Double-negated Modus Ponens in `IPC`: `Γ ⊢_IPC ¬¬(φ → ψ) → ¬¬φ → ¬¬ψ`. -/
private lemma provIPC_nn_mp {α : Type*} (Γ : Set (Form α)) (φ ψ : Form α) :
    ProvIPC Γ ((φ.imp ψ).neg.neg.imp (φ.neg.neg.imp ψ.neg.neg)) := by
  apply provIPC_deduction
  apply provIPC_deduction
  apply provIPC_deduction
  have hnn_imp : ProvIPC (insert ψ.neg (insert φ.neg.neg (insert (φ.imp ψ).neg.neg Γ)))
      (φ.imp ψ).neg.neg :=
    .ax (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hnot_imp : ProvIPC (insert ψ.neg (insert φ.neg.neg (insert (φ.imp ψ).neg.neg Γ)))
      (φ.imp ψ).neg := by
    apply provIPC_deduction
    have hnn_phi : ProvIPC (insert (φ.imp ψ) (insert ψ.neg (insert φ.neg.neg
        (insert (φ.imp ψ).neg.neg Γ)))) φ.neg.neg :=
      .ax (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hnot_phi : ProvIPC (insert (φ.imp ψ) (insert ψ.neg (insert φ.neg.neg
        (insert (φ.imp ψ).neg.neg Γ)))) φ.neg := by
      apply provIPC_deduction
      let Δ := insert φ (insert (φ.imp ψ) (insert ψ.neg (insert φ.neg.neg
        (insert (φ.imp ψ).neg.neg Γ))))
      have hpsi : ProvIPC Δ ψ :=
        .mp (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.ax (Set.mem_insert _ _))
      have hnpsi : ProvIPC Δ ψ.neg :=
        .ax (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      exact .mp hnpsi hpsi
    exact .mp hnn_phi hnot_phi
  exact .mp hnn_imp hnot_imp

/-- Double-negated double-negation elimination in `IPC`: `Γ ⊢_IPC ¬¬(¬¬φ → φ)`. -/
private lemma provIPC_nn_dne {α : Type*} (Γ : Set (Form α)) (φ : Form α) :
    ProvIPC Γ (φ.neg.neg.imp φ).neg.neg := by
  apply provIPC_deduction
  have hnot_dne : ProvIPC (insert (φ.neg.neg.imp φ).neg Γ) (φ.neg.neg.imp φ).neg :=
    .ax (Set.mem_insert _ _)
  have hnot_phi : ProvIPC (insert (φ.neg.neg.imp φ).neg Γ) φ.neg := by
    apply provIPC_deduction
    have hdne : ProvIPC (insert φ (insert (φ.neg.neg.imp φ).neg Γ)) (φ.neg.neg.imp φ) :=
      .mp (.axK φ φ.neg.neg) (.ax (Set.mem_insert _ _))
    exact .mp (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hdne
  have hdne : ProvIPC (insert (φ.neg.neg.imp φ).neg Γ) (φ.neg.neg.imp φ) := by
    apply provIPC_deduction
    have hbot : ProvIPC (insert φ.neg.neg (insert (φ.neg.neg.imp φ).neg Γ)) .bot :=
      .mp (.ax (Set.mem_insert _ _)) (provIPC_mono (Set.subset_insert _ _) hnot_phi)
    exact .mp (.axEFQ φ) hbot
  exact .mp hnot_dne hdne

public section

/-- Every intuitionistic derivation is also a classical derivation. -/
theorem provIPC_to_provCPC {α : Type*} {Γ : Set (Form α)} {φ : Form α}
    (h : ProvIPC Γ φ) : ProvCPC Γ φ := by
  induction h with
  | ax hmem => exact .ax hmem
  | axK φ ψ => exact .axK φ ψ
  | axS φ ψ χ => exact .axS φ ψ χ
  | axAndIntro φ ψ => exact .axAndIntro φ ψ
  | axAndElimL φ ψ => exact .axAndElimL φ ψ
  | axAndElimR φ ψ => exact .axAndElimR φ ψ
  | axOrIntroL φ ψ => exact .axOrIntroL φ ψ
  | axOrIntroR φ ψ => exact .axOrIntroR φ ψ
  | axOrElim φ ψ χ => exact .axOrElim φ ψ χ
  | axEFQ φ => exact .axEFQ φ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- **Glivenko's theorem (contextual form)**: for any hypothesis set `Γ` and formula `φ`,
`φ` is classically provable from `Γ` if and only if `¬¬φ` is intuitionistically provable from `Γ`. -/
theorem glivenko_ctx {α : Type*} {Γ : Set (Form α)} {φ : Form α} :
    ProvCPC Γ φ ↔ ProvIPC Γ φ.neg.neg := by
  constructor
  · intro h
    induction h with
    | ax hmem => exact .mp (provIPC_dni Γ _) (.ax hmem)
    | axK φ ψ => exact .mp (provIPC_dni Γ _) (.axK φ ψ)
    | axS φ ψ χ => exact .mp (provIPC_dni Γ _) (.axS φ ψ χ)
    | axAndIntro φ ψ => exact .mp (provIPC_dni Γ _) (.axAndIntro φ ψ)
    | axAndElimL φ ψ => exact .mp (provIPC_dni Γ _) (.axAndElimL φ ψ)
    | axAndElimR φ ψ => exact .mp (provIPC_dni Γ _) (.axAndElimR φ ψ)
    | axOrIntroL φ ψ => exact .mp (provIPC_dni Γ _) (.axOrIntroL φ ψ)
    | axOrIntroR φ ψ => exact .mp (provIPC_dni Γ _) (.axOrIntroR φ ψ)
    | axOrElim φ ψ χ => exact .mp (provIPC_dni Γ _) (.axOrElim φ ψ χ)
    | axEFQ φ => exact .mp (provIPC_dni Γ _) (.axEFQ φ)
    | axDNE φ => exact provIPC_nn_dne Γ φ
    | mp _ _ ih1 ih2 => exact .mp (.mp (provIPC_nn_mp Γ _ _) ih1) ih2
  · intro h
    exact .mp (.axDNE φ) (provIPC_to_provCPC h)

/-- **Glivenko's theorem**: a propositional formula `φ` is a theorem of classical propositional
calculus (`CPC`) if and only if `¬¬φ` is a theorem of intuitionistic propositional calculus
(`IPC`). -/
theorem glivenko_theorem {α : Type*} {φ : Form α} :
    CPC φ ↔ IPC φ.neg.neg :=
  glivenko_ctx

/-- **Glivenko's theorem for negated formulas**: `¬φ` is classically provable if and only if `¬φ`
is intuitionistically provable. -/
theorem glivenko_neg {α : Type*} {φ : Form α} :
    CPC φ.neg ↔ IPC φ.neg := by
  constructor
  · intro h
    exact .mp (provIPC_tne ∅ φ) (glivenko_theorem.mp h)
  · exact provIPC_to_provCPC

/-- **Equiconsistency of `CPC` and `IPC`**: `⊥` is classically provable if and only if `⊥` is
intuitionistically provable. -/
theorem glivenko_equiconsistent {α : Type*} :
    CPC (Form.bot : Form α) ↔ IPC (Form.bot : Form α) := by
  constructor
  · intro h
    have hnn : IPC (Form.bot : Form α).neg.neg := glivenko_theorem.mp h
    exact .mp hnn (provIPC_imp_self ∅ .bot)
  · exact provIPC_to_provCPC

end

end Glivenko
