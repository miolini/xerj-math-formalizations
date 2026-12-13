module

public import Mathlib.ModelTheory.DirectLimit
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Data.Finset.Basic

/-!
# Craig's Interpolation Theorem

This file formalizes **Craig's interpolation theorem** for both:
1. **Propositional logic** (`CraigInterpolation.propositional_craig_interpolation`), proved
   constructively via variable elimination (`elimVar`).
2. **First-order logic** (`CraigInterpolation.firstOrder_craig_interpolation`), proved via
   compactness and Robinson's joint consistency lemma (`robinson_joint_consistency`) using
   alternating elementary chains and `DirectLimit`.
-/

noncomputable section

namespace CraigInterpolation

public section

/-! ### Part 1: Propositional Craig Interpolation -/

/-- Propositional formulas over a type `α` of propositional variables. -/
inductive PropFormula (α : Type*) where
  | var : α → PropFormula α
  | bot : PropFormula α
  | top : PropFormula α
  | neg : PropFormula α → PropFormula α
  | and : PropFormula α → PropFormula α → PropFormula α
  | or : PropFormula α → PropFormula α → PropFormula α
  deriving DecidableEq

namespace PropFormula

/-- Boolean evaluation of a propositional formula under a valuation `v : α → Bool`. -/
def eval {α : Type*} (v : α → Bool) : PropFormula α → Bool
  | var x => v x
  | bot => false
  | top => true
  | neg φ => !(eval v φ)
  | and φ ψ => eval v φ && eval v ψ
  | or φ ψ => eval v φ || eval v ψ

/-- The finite set of variables occurring in a propositional formula. -/
def vars {α : Type*} [DecidableEq α] : PropFormula α → Finset α
  | var x => {x}
  | bot => ∅
  | top => ∅
  | neg φ => vars φ
  | and φ ψ => vars φ ∪ vars ψ
  | or φ ψ => vars φ ∪ vars ψ

/-- Substitution of a formula `r` for a variable `x` in `φ`. -/
def subst {α : Type*} [DecidableEq α] (x : α) (r : PropFormula α) :
    PropFormula α → PropFormula α
  | var y => if y = x then r else var y
  | bot => bot
  | top => top
  | neg φ => neg (subst x r φ)
  | and φ ψ => and (subst x r φ) (subst x r ψ)
  | or φ ψ => or (subst x r φ) (subst x r ψ)

/-- Semantic entailment `φ ⊨ ψ` in propositional logic. -/
def Entails {α : Type*} (φ ψ : PropFormula α) : Prop :=
  ∀ v : α → Bool, eval v φ = true → eval v ψ = true

/-- Existential projection (variable elimination) of `x` from `φ`: `φ[⊤/x] ∨ φ[⊥/x]`. -/
def elimVar {α : Type*} [DecidableEq α] (x : α) (φ : PropFormula α) : PropFormula α :=
  or (subst x top φ) (subst x bot φ)

private lemma eval_subst {α : Type*} [DecidableEq α] (v : α → Bool) (x : α) (r φ : PropFormula α) :
    eval v (subst x r φ) = eval (Function.update v x (eval v r)) φ := by
  induction φ with
  | var y =>
    simp only [subst, eval]
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, eval]
  | bot => rfl
  | top => rfl
  | neg φ ih => simp [subst, eval, ih]
  | and φ ψ ih₁ ih₂ => simp [subst, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [subst, eval, ih₁, ih₂]

private lemma eval_eq_of_eqOn_vars {α : Type*} [DecidableEq α] {v w : α → Bool}
    {φ : PropFormula α} (h : ∀ y ∈ vars φ, v y = w y) : eval v φ = eval w φ := by
  induction φ with
  | var y => exact h y (Finset.mem_singleton_self y)
  | bot => rfl
  | top => rfl
  | neg φ ih => simp [eval, ih (fun y hy => h y hy)]
  | and φ ψ ih₁ ih₂ =>
    simp [eval, ih₁ (fun y hy => h y (Finset.mem_union_left _ hy)),
      ih₂ (fun y hy => h y (Finset.mem_union_right _ hy))]
  | or φ ψ ih₁ ih₂ =>
    simp [eval, ih₁ (fun y hy => h y (Finset.mem_union_left _ hy)),
      ih₂ (fun y hy => h y (Finset.mem_union_right _ hy))]

private lemma vars_subst_subset {α : Type*} [DecidableEq α] (x : α) (r φ : PropFormula α) :
    vars (subst x r φ) ⊆ (vars φ).erase x ∪ vars r := by
  induction φ with
  | var y =>
    by_cases hy : y = x
    · subst hy; simp [subst, vars]
    · simp only [subst, hy, ↓reduceIte, vars, Finset.singleton_subset_iff, Finset.mem_union,
        Finset.mem_erase]
      left; exact ⟨hy, Finset.mem_singleton_self y⟩
  | bot => simp [subst, vars]
  | top => simp [subst, vars]
  | neg φ ih => simpa [subst, vars] using ih
  | and φ ψ ih₁ ih₂ =>
    intro y hy
    simp only [subst, vars, Finset.mem_union, Finset.mem_erase] at hy ⊢
    rcases hy with h | h
    · have := ih₁ h; simp_all [Finset.mem_union, Finset.mem_erase]; tauto
    · have := ih₂ h; simp_all [Finset.mem_union, Finset.mem_erase]; tauto
  | or φ ψ ih₁ ih₂ =>
    intro y hy
    simp only [subst, vars, Finset.mem_union, Finset.mem_erase] at hy ⊢
    rcases hy with h | h
    · have := ih₁ h; simp_all [Finset.mem_union, Finset.mem_erase]; tauto
    · have := ih₂ h; simp_all [Finset.mem_union, Finset.mem_erase]; tauto

private lemma vars_elimVar_subset {α : Type*} [DecidableEq α] (x : α) (φ : PropFormula α) :
    vars (elimVar x φ) ⊆ (vars φ).erase x := by
  intro y hy
  simp only [elimVar, vars, Finset.mem_union] at hy
  rcases hy with h | h
  · have := vars_subst_subset x top φ h
    simpa [vars] using this
  · have := vars_subst_subset x bot φ h
    simpa [vars] using this

private lemma entails_elimVar {α : Type*} [DecidableEq α] (x : α) (φ : PropFormula α) :
    Entails φ (elimVar x φ) := by
  intro v hv
  simp only [elimVar, eval, Bool.or_eq_true, eval_subst]
  cases hvx : v x
  · right
    have h_upd : Function.update v x false = v := Function.update_eq_self_iff.mpr hvx.symm
    simpa [h_upd] using hv
  · left
    have h_upd : Function.update v x true = v := Function.update_eq_self_iff.mpr hvx.symm
    simpa [h_upd] using hv

private lemma elimVar_entails {α : Type*} [DecidableEq α] {x : α} {φ ψ : PropFormula α}
    (hx : x ∉ vars ψ) (h : Entails φ ψ) : Entails (elimVar x φ) ψ := by
  intro v hv
  simp only [elimVar, eval, Bool.or_eq_true, eval_subst] at hv
  rcases hv with hv1 | hv2
  · have hψ := h (Function.update v x true) hv1
    rw [← eval_eq_of_eqOn_vars (v := Function.update v x true) (w := v) (fun y hy => by
      have hyx : y ≠ x := fun heq => hx (heq ▸ hy)
      exact Function.update_of_ne hyx true v)]
    exact hψ
  · have hψ := h (Function.update v x false) hv2
    rw [← eval_eq_of_eqOn_vars (v := Function.update v x false) (w := v) (fun y hy => by
      have hyx : y ≠ x := fun heq => hx (heq ▸ hy)
      exact Function.update_of_ne hyx false v)]
    exact hψ

/-- **Propositional Craig interpolation theorem**:
if `φ ⊨ ψ`, then there exists an interpolant `θ` such that `vars θ ⊆ vars φ ∩ vars ψ`,
`φ ⊨ θ`, and `θ ⊨ ψ`. -/
theorem propositional_craig_interpolation {α : Type*} [DecidableEq α]
    {φ ψ : PropFormula α} (h : Entails φ ψ) :
    ∃ θ : PropFormula α, vars θ ⊆ vars φ ∩ vars ψ ∧ Entails φ θ ∧ Entails θ ψ := by
  have aux : ∀ (xs : List α) (χ : PropFormula α),
      (∀ x ∈ xs, x ∉ vars ψ) → Entails χ ψ →
      ∃ θ : PropFormula α, vars θ ⊆ vars χ \ xs.toFinset ∧ Entails χ θ ∧ Entails θ ψ := by
    intro xs
    induction xs with
    | nil =>
      intro χ _ hχ
      exact ⟨χ, by simp, fun _ hv => hv, hχ⟩
    | cons x xs ih =>
      intro χ hxs hχ
      have hx_not : x ∉ vars ψ := hxs x (by simp)
      have hxs_tail : ∀ y ∈ xs, y ∉ vars ψ := fun y hy => hxs y (by simp [hy])
      have h_elim := elimVar_entails hx_not hχ
      obtain ⟨θ, hvars, h1, h2⟩ := ih (elimVar x χ) hxs_tail h_elim
      refine ⟨θ, ?_, fun v hv => h1 v (entails_elimVar x χ v hv), h2⟩
      intro y hy
      have hy1 := hvars hy
      simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, not_or] at hy1 ⊢
      have hy2 := vars_elimVar_subset x χ hy1.1
      rw [Finset.mem_erase] at hy2
      exact ⟨hy2.2, ⟨hy2.1, hy1.2⟩⟩
  obtain ⟨θ, hvars, h1, h2⟩ := aux (vars φ \ vars ψ).toList φ
    (fun x hx => by
      rw [Finset.mem_toList, Finset.mem_sdiff] at hx
      exact hx.2)
    h
  refine ⟨θ, ?_, h1, h2⟩
  intro y hy
  have hy1 := hvars hy
  simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList, not_and, not_not] at hy1
  exact Finset.mem_inter.mpr ⟨hy1.1, hy1.2 hy1.1⟩

end PropFormula

/-! ### Part 2: First-Order Craig Interpolation -/

section FirstOrder

open FirstOrder Language

/-- Extend a first-order language `L₀` by extra function symbols `F` and relation symbols `R`. -/
def extendLanguage (L₀ : Language.{0, 0}) (F R : ℕ → Type) : Language.{0, 0} where
  Functions n := L₀.Functions n ⊕ F n
  Relations n := L₀.Relations n ⊕ R n

/-- Canonical embedding `L₀ →ᴸ extendLanguage L₀ F R`. -/
def lhomToExt (L₀ : Language.{0, 0}) (F R : ℕ → Type) : L₀ →ᴸ extendLanguage L₀ F R where
  onFunction _ f := Sum.inl f
  onRelation _ r := Sum.inl r

/-- Left embedding `extendLanguage L₀ F₁ R₁ →ᴸ extendLanguage L₀ (F₁ ⊕ F₂) (R₁ ⊕ R₂)`. -/
def lhomExtLeft (L₀ : Language.{0, 0}) (F₁ R₁ F₂ R₂ : ℕ → Type) :
    extendLanguage L₀ F₁ R₁ →ᴸ
      extendLanguage L₀ (fun n => F₁ n ⊕ F₂ n) (fun n => R₁ n ⊕ R₂ n) where
  onFunction _ f := match f with
    | Sum.inl f₀ => Sum.inl f₀
    | Sum.inr f₁ => Sum.inr (Sum.inl f₁)
  onRelation _ r := match r with
    | Sum.inl r₀ => Sum.inl r₀
    | Sum.inr r₁ => Sum.inr (Sum.inl r₁)

/-- Right embedding `extendLanguage L₀ F₂ R₂ →ᴸ extendLanguage L₀ (F₁ ⊕ F₂) (R₁ ⊕ R₂)`. -/
def lhomExtRight (L₀ : Language.{0, 0}) (F₁ R₁ F₂ R₂ : ℕ → Type) :
    extendLanguage L₀ F₂ R₂ →ᴸ
      extendLanguage L₀ (fun n => F₁ n ⊕ F₂ n) (fun n => R₁ n ⊕ R₂ n) where
  onFunction _ f := match f with
    | Sum.inl f₀ => Sum.inl f₀
    | Sum.inr f₂ => Sum.inr (Sum.inr f₂)
  onRelation _ r := match r with
    | Sum.inl r₀ => Sum.inl r₀
    | Sum.inr r₂ => Sum.inr (Sum.inr r₂)

@[instance_reducible]
private def amalgamateStructure {L₀ : Language.{0, 0}} {F₁ R₁ F₂ R₂ : ℕ → Type}
    {M₁ M₂ : Type} [S₁ : (extendLanguage L₀ F₁ R₁).Structure M₁]
    [S₂ : (extendLanguage L₀ F₂ R₂).Structure M₂]
    (e : @Language.Equiv L₀ M₁ M₂ ((lhomToExt L₀ F₁ R₁).reduct M₁)
      ((lhomToExt L₀ F₂ R₂).reduct M₂)) :
    (extendLanguage L₀ (fun n => F₁ n ⊕ F₂ n) (fun n => R₁ n ⊕ R₂ n)).Structure M₁ where
  funMap {_} f x := match f with
    | Sum.inl f₀ => S₁.funMap (Sum.inl f₀) x
    | Sum.inr (Sum.inl f₁) => S₁.funMap (Sum.inr f₁) x
    | Sum.inr (Sum.inr f₂) =>
      let _ := (lhomToExt L₀ F₁ R₁).reduct M₁
      let _ := (lhomToExt L₀ F₂ R₂).reduct M₂
      e.symm (S₂.funMap (Sum.inr f₂) (e ∘ x))
  RelMap {_} r x := match r with
    | Sum.inl r₀ => S₁.RelMap (Sum.inl r₀) x
    | Sum.inr (Sum.inl r₁) => S₁.RelMap (Sum.inr r₁) x
    | Sum.inr (Sum.inr r₂) =>
      let _ := (lhomToExt L₀ F₁ R₁).reduct M₁
      let _ := (lhomToExt L₀ F₂ R₂).reduct M₂
      S₂.RelMap (Sum.inr r₂) (e ∘ x)

private lemma amalgamate_isExpansionLeft {L₀ : Language.{0, 0}} {F₁ R₁ F₂ R₂ : ℕ → Type}
    {M₁ M₂ : Type} [S₁ : (extendLanguage L₀ F₁ R₁).Structure M₁]
    [S₂ : (extendLanguage L₀ F₂ R₂).Structure M₂]
    (e : @Language.Equiv L₀ M₁ M₂ ((lhomToExt L₀ F₁ R₁).reduct M₁)
      ((lhomToExt L₀ F₂ R₂).reduct M₂)) :
    @LHom.IsExpansionOn _ _ (lhomExtLeft L₀ F₁ R₁ F₂ R₂) M₁ S₁
      (amalgamateStructure e) := by
  let _ := amalgamateStructure e
  constructor
  · intro n f x; cases f <;> rfl
  · intro n r x; cases r <;> rfl

private lemma amalgamate_reduct_left_realize {L₀ : Language.{0, 0}} {F₁ R₁ F₂ R₂ : ℕ → Type}
    {M₁ M₂ : Type} (S₁ : (extendLanguage L₀ F₁ R₁).Structure M₁)
    [S₂ : (extendLanguage L₀ F₂ R₂).Structure M₂]
    (e : @Language.Equiv L₀ M₁ M₂ ((@LHom.reduct _ _ (lhomToExt L₀ F₁ R₁) M₁ S₁))
      ((lhomToExt L₀ F₂ R₂).reduct M₂))
    (φ : (extendLanguage L₀ F₁ R₁).Sentence) :
    @Sentence.Realize _ M₁ (@LHom.reduct _ _ (lhomExtLeft L₀ F₁ R₁ F₂ R₂) M₁ (@amalgamateStructure L₀ F₁ R₁ F₂ R₂ M₁ M₂ S₁ S₂ e)) φ ↔
      @Sentence.Realize _ M₁ S₁ φ := by
  let S_am := @amalgamateStructure L₀ F₁ R₁ F₂ R₂ M₁ M₂ S₁ S₂ e
  have h1 : @Sentence.Realize _ M₁
      (@LHom.reduct _ _ (lhomExtLeft L₀ F₁ R₁ F₂ R₂) M₁ S_am) φ ↔
      @Sentence.Realize _ M₁ S_am ((lhomExtLeft L₀ F₁ R₁ F₂ R₂).onSentence φ) := by
    let _ := @LHom.reduct _ _ (lhomExtLeft L₀ F₁ R₁ F₂ R₂) M₁ S_am
    let _ := S_am
    have _ : (lhomExtLeft L₀ F₁ R₁ F₂ R₂).IsExpansionOn M₁ := LHom.isExpansionOn_reduct _ _
    exact (LHom.realize_onSentence M₁ (lhomExtLeft L₀ F₁ R₁ F₂ R₂) φ).symm
  have h2 : @Sentence.Realize _ M₁ S_am ((lhomExtLeft L₀ F₁ R₁ F₂ R₂).onSentence φ) ↔
      @Sentence.Realize _ M₁ S₁ φ := by
    let _ := S₁
    let _ := S_am
    have _ : (lhomExtLeft L₀ F₁ R₁ F₂ R₂).IsExpansionOn M₁ := @amalgamate_isExpansionLeft L₀ F₁ R₁ F₂ R₂ M₁ M₂ S₁ S₂ e
    exact LHom.realize_onSentence M₁ (lhomExtLeft L₀ F₁ R₁ F₂ R₂) φ
  exact h1.trans h2

private lemma amalgamate_elementarilyEquivalent_left {L₀ : Language.{0, 0}} {F₁ R₁ F₂ R₂ : ℕ → Type}
    {M₁ M₂ : Type} (S₁ : (extendLanguage L₀ F₁ R₁).Structure M₁)
    [S₂ : (extendLanguage L₀ F₂ R₂).Structure M₂]
    (e : @Language.Equiv L₀ M₁ M₂ ((@LHom.reduct _ _ (lhomToExt L₀ F₁ R₁) M₁ S₁))
      ((lhomToExt L₀ F₂ R₂).reduct M₂)) :
    @Language.ElementarilyEquivalent (extendLanguage L₀ F₁ R₁) M₁ M₁
      (@LHom.reduct _ _ (lhomExtLeft L₀ F₁ R₁ F₂ R₂) M₁ (@amalgamateStructure L₀ F₁ R₁ F₂ R₂ M₁ M₂ S₁ S₂ e)) S₁ :=
  @Language.elementarilyEquivalent_iff _ M₁ M₁
    (@LHom.reduct _ _ (lhomExtLeft L₀ F₁ R₁ F₂ R₂) M₁ (@amalgamateStructure L₀ F₁ R₁ F₂ R₂ M₁ M₂ S₁ S₂ e)) S₁ |>.mpr
    fun φ => amalgamate_reduct_left_realize S₁ e φ

private def amalgamate_isoRight {L₀ : Language.{0, 0}} {F₁ R₁ F₂ R₂ : ℕ → Type}
    {M₁ M₂ : Type} [S₁ : (extendLanguage L₀ F₁ R₁).Structure M₁]
    [S₂ : (extendLanguage L₀ F₂ R₂).Structure M₂]
    (e : @Language.Equiv L₀ M₁ M₂ ((lhomToExt L₀ F₁ R₁).reduct M₁)
      ((lhomToExt L₀ F₂ R₂).reduct M₂)) :
    @Language.Equiv (extendLanguage L₀ F₂ R₂) M₁ M₂
      (@LHom.reduct _ _ (lhomExtRight L₀ F₁ R₁ F₂ R₂) M₁ (amalgamateStructure e)) S₂ := by
  let _ := amalgamateStructure e
  let _ := @LHom.reduct _ _ (lhomExtRight L₀ F₁ R₁ F₂ R₂) M₁ (amalgamateStructure e)
  let _ := (lhomToExt L₀ F₁ R₁).reduct M₁
  let _ := (lhomToExt L₀ F₂ R₂).reduct M₂
  refine ⟨e.toEquiv, ?_, ?_⟩
  · intro n f x
    cases f with
    | inl f₀ => exact e.map_fun' f₀ x
    | inr f₂ => exact e.apply_symm_apply _
  · intro n r x
    cases r with
    | inl r₀ => exact e.map_rel' r₀ x
    | inr r₂ => rfl

private lemma directLimit_realize_boundedFormula {L : Language.{0, 0}}
    (G : ℕ → Type) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G (fun i j h => (f i j h).toEmbedding)] :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (i : ℕ) (x : Fin n → G i),
      φ.Realize default
          (DirectLimit.of L ℕ G (fun i j h => (f i j h).toEmbedding) i ∘ x) ↔
        φ.Realize default x := by
  intro n φ
  induction φ with
  | falsum => intro i x; simp only [BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro i x
    let emb := DirectLimit.of L ℕ G (fun i j h => (f i j h).toEmbedding) i
    have h_sum : Sum.elim (default : Empty → Language.DirectLimit G (fun i j h => (f i j h).toEmbedding))
        (emb ∘ x) = emb ∘ Sum.elim default x := by
      ext z; rcases z with a | a; exact a.elim; rfl
    simp only [BoundedFormula.Realize]
    rw [h_sum, HomClass.realize_term, HomClass.realize_term, emb.injective.eq_iff]
  | rel R ts =>
    intro i x
    let emb := DirectLimit.of L ℕ G (fun i j h => (f i j h).toEmbedding) i
    have h_sum : Sum.elim (default : Empty → Language.DirectLimit G (fun i j h => (f i j h).toEmbedding))
        (emb ∘ x) = emb ∘ Sum.elim default x := by
      ext z; rcases z with a | a; exact a.elim; rfl
    have h_rt : ∀ t : L.Term (Empty ⊕ Fin _),
        Term.realize (Sum.elim (default : Empty → Language.DirectLimit G (fun i j h => (f i j h).toEmbedding))
          (emb ∘ x)) t = emb (Term.realize (Sum.elim default x) t) := by
      intro t
      rw [h_sum]
      exact HomClass.realize_term emb
    have h_rel := emb.map_rel' R (fun j => Term.realize (Sum.elim default x) (ts j))
    rw [BoundedFormula.Realize, BoundedFormula.Realize]
    convert h_rel using 2
    ext j
    exact h_rt (ts j)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro i x
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, ih₁ i x, ih₂ i x]
  | @all k φ ih =>
    intro i x
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h a
      have ha := h (DirectLimit.of L ℕ G (fun i j h => (f i j h).toEmbedding) i a)
      rw [← Fin.comp_snoc] at ha
      exact (ih i (Fin.snoc x a)).mp ha
    · intro h z
      obtain ⟨j, y, rfl⟩ := DirectLimit.exists_of z
      let m := max i j
      have him : i ≤ m := le_max_left i j
      have hjm : j ≤ m := le_max_right i j
      have hx_eq : DirectLimit.of L ℕ G (fun i j h => (f i j h).toEmbedding) i ∘ x =
          DirectLimit.of L ℕ G (fun i j h => (f i j h).toEmbedding) m ∘ (f i m him ∘ x) := by
        ext p
        exact (DirectLimit.of_f (hij := him)).symm
      have hy_eq : DirectLimit.of L ℕ G (fun i j h => (f i j h).toEmbedding) j y =
          DirectLimit.of L ℕ G (fun i j h => (f i j h).toEmbedding) m (f j m hjm y) :=
        (DirectLimit.of_f (hij := hjm)).symm
      rw [hx_eq, hy_eq, ← Fin.comp_snoc, ih m (Fin.snoc (f i m him ∘ x) (f j m hjm y))]
      have h_all : (φ.all).Realize default (f i m him ∘ x) := by
        have h_def : (f i m him ∘ (default : Empty → G i)) = default := by ext a; exact a.elim
        have h_map := (f i m him).map_boundedFormula φ.all (default : Empty → G i) x
        rw [h_def] at h_map
        exact h_map.mpr (by simpa [BoundedFormula.realize_all] using h)
      rw [BoundedFormula.realize_all] at h_all
      exact h_all (f j m hjm y)

private def termConsts {L : Language.{0, 0}} {α β : Type} [DecidableEq β] :
    L[[β]].Term α → Finset β
  | Term.var _ => ∅
  | @Term.func _ _ 0 (Sum.inr c) _ => {c}
  | @Term.func _ _ _ _ ts => Finset.univ.biUnion fun i => termConsts (ts i)

private def bfConsts {L : Language.{0, 0}} {α β : Type} [DecidableEq β] :
    ∀ {n : ℕ}, L[[β]].BoundedFormula α n → Finset β
  | _, BoundedFormula.falsum => ∅
  | _, BoundedFormula.equal t₁ t₂ => termConsts t₁ ∪ termConsts t₂
  | _, BoundedFormula.rel _ ts => Finset.univ.biUnion fun i => termConsts (ts i)
  | _, BoundedFormula.imp φ₁ φ₂ => bfConsts φ₁ ∪ bfConsts φ₂
  | _, BoundedFormula.all φ => bfConsts φ

private def unconstTerm {L : Language.{0, 0}} {M α : Type} {k : ℕ} :
    L[[M ⊕ Fin k]].Term α → L[[M]].Term (α ⊕ Fin k)
  | Term.var a => Term.var (Sum.inl a)
  | @Term.func _ _ 0 (Sum.inr (Sum.inr i)) _ => Term.var (Sum.inr i)
  | @Term.func _ _ 0 (Sum.inr (Sum.inl m)) _ => Constants.term (Sum.inr m)
  | @Term.func _ _ (_ + 1) (Sum.inr c) _ => PEmpty.elim c
  | @Term.func _ _ _ (Sum.inl f) ts => Term.func (Sum.inl f) fun j => unconstTerm (ts j)

private def unconstBF {L : Language.{0, 0}} {M : Type} {k : ℕ} :
    ∀ {n : ℕ}, L[[M ⊕ Fin k]].BoundedFormula Empty n →
      L[[M]].BoundedFormula (Fin k) n
  | _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, BoundedFormula.equal t₁ t₂ =>
    BoundedFormula.equal
      ((unconstTerm t₁).relabel (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl))
      ((unconstTerm t₂).relabel (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl))
  | _, BoundedFormula.rel R ts =>
    BoundedFormula.rel R fun i =>
      (unconstTerm (ts i)).relabel (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl)
  | _, BoundedFormula.imp φ₁ φ₂ => BoundedFormula.imp (unconstBF φ₁) (unconstBF φ₂)
  | _, BoundedFormula.all φ => BoundedFormula.all (unconstBF φ)

private lemma realize_unconstTerm {L : Language.{0, 0}} {M N α : Type} {k : ℕ}
    [L.Structure N] [S_M : L[[M]].Structure N] [(L.lhomWithConstants M).IsExpansionOn N]
    (v : Fin k → N) (w : α → N) (t : L[[M ⊕ Fin k]].Term α) :
    let c_M : M → N := fun m => S_M.funMap (n := 0) (Sum.inr m) default
    let _ := constantsOn.structure (Sum.elim c_M v)
    Term.realize (Sum.elim w v) (unconstTerm t) = @Term.realize L[[M ⊕ Fin k]] N _ _ w t := by
  let c_M : M → N := fun m => S_M.funMap (n := 0) (Sum.inr m) default
  let _ := constantsOn.structure (Sum.elim c_M v)
  induction t with
  | var a => rfl
  | @func n f ts ih =>
    cases f with
    | inl f₀ =>
      simp only [unconstTerm, Term.realize]
      have h1 : S_M.funMap (Sum.inl f₀) (fun j => Term.realize (Sum.elim w v) (unconstTerm (ts j))) =
          Structure.funMap f₀ (fun j => Term.realize (Sum.elim w v) (unconstTerm (ts j))) := by
        simp
      have h2 : @Structure.funMap L[[M ⊕ Fin k]] N _ n (Sum.inl f₀)
          (fun j => @Term.realize L[[M ⊕ Fin k]] N _ _ w (ts j)) =
          Structure.funMap f₀ (fun j => @Term.realize L[[M ⊕ Fin k]] N _ _ w (ts j)) := by
        simp
      rw [h1, h2]
      congr 1; funext j; exact ih j
    | inr c =>
      cases n with
      | zero =>
        cases c with
        | inl m =>
          simp only [unconstTerm, Constants.term, Term.realize]
          congr 1
          exact Subsingleton.elim _ _
        | inr i =>
          simp only [unconstTerm, Term.realize_var, Sum.elim_inr]
          rfl
      | succ n => exact PEmpty.elim c

private lemma realize_unconstBF {L : Language.{0, 0}} {M N : Type} {k : ℕ}
    [L.Structure N] [S_M : L[[M]].Structure N] [(L.lhomWithConstants M).IsExpansionOn N]
    (v : Fin k → N) :
    ∀ {n : ℕ} (φ : L[[M ⊕ Fin k]].BoundedFormula Empty n) (xs : Fin n → N),
      let c_M : M → N := fun m => S_M.funMap (n := 0) (Sum.inr m) default
      let _ := constantsOn.structure (Sum.elim c_M v)
      (unconstBF φ).Realize v xs ↔ φ.Realize default xs := by
  let c_M : M → N := fun m => S_M.funMap (n := 0) (Sum.inr m) default
  let _ := constantsOn.structure (Sum.elim c_M v)
  intro n φ
  induction φ with
  | falsum => intro xs; rfl
  | equal t₁ t₂ =>
    intro xs
    simp only [unconstBF, BoundedFormula.Realize]
    have ht : ∀ t : L[[M ⊕ Fin k]].Term (Empty ⊕ Fin _),
        Term.realize (Sum.elim v xs) (Term.relabel (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl) (unconstTerm t)) =
          Term.realize (Sum.elim (Sum.elim default xs) v) (unconstTerm t) := by
      intro t
      rw [Term.realize_relabel]
      congr 1; ext z; rcases z with (e | i) | j; exact e.elim; rfl; rfl
    rw [ht t₁, ht t₂, realize_unconstTerm, realize_unconstTerm]
  | rel R ts =>
    intro xs
    simp only [unconstBF, BoundedFormula.Realize]
    have ht : ∀ i,
        Term.realize (Sum.elim v xs) (Term.relabel (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl) (unconstTerm (ts i))) =
          Term.realize (Sum.elim (Sum.elim default xs) v) (unconstTerm (ts i)) := by
      intro i
      rw [Term.realize_relabel]
      congr 1; ext z; rcases z with (e | j) | j; exact e.elim; rfl; rfl
    simp_rw [ht, realize_unconstTerm]
    cases R with
    | inl R₀ =>
      have h1 : ∀ x, S_M.RelMap (Sum.inl R₀) x = Structure.RelMap R₀ x := fun x => by simp
      have h2 : ∀ x, @Structure.RelMap L[[M ⊕ Fin k]] N _ _ (Sum.inl R₀) x = Structure.RelMap R₀ x :=
        fun x => by simp
      change S_M.RelMap (Sum.inl R₀) _ ↔ @Structure.RelMap L[[M ⊕ Fin k]] N _ _ (Sum.inl R₀) _
      rw [h1, h2]
    | inr r₀ => cases r₀
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    simp only [unconstBF, BoundedFormula.realize_imp, ih₁ xs, ih₂ xs]
  | all φ ih =>
    intro xs
    simp only [unconstBF, BoundedFormula.realize_all]
    exact forall_congr' fun a => ih (Fin.snoc xs a)

private lemma lhomWithConstantsMap_reduct_realize {L : Language.{0, 0}} {α β N : Type}
    [L.Structure N] (g : β → N) (f : α → β) (φ : L[[α]].Sentence) :
    let _ := constantsOn.structure g
    let _ := constantsOn.structure (g ∘ f)
    N ⊨ (L.lhomWithConstantsMap f).onSentence φ ↔ N ⊨ φ := by
  let _ := constantsOn.structure g
  let _ := constantsOn.structure (g ∘ f)
  let _ : (LHom.constantsOnMap f).IsExpansionOn N :=
    constantsOnMap_isExpansionOn rfl
  have : (L.lhomWithConstantsMap f).IsExpansionOn N :=
    LHom.sumMap_isExpansionOn (LHom.id L) (LHom.constantsOnMap f) N
  exact (LHom.realize_onSentence N (L.lhomWithConstantsMap f) φ)

private lemma realize_term_constantsOn_eqOn {L : Language.{0, 0}} {α β γ N : Type}
    [L.Structure N] [DecidableEq α] (g₁ : α → N) (g₂ : β → N) (σ : α → β)
    (t : L[[α]].Term γ) (h_eq : ∀ c ∈ termConsts t, g₂ (σ c) = g₁ c) (w : γ → N) :
    let _ := constantsOn.structure g₂
    let _ := constantsOn.structure g₁
    @Term.realize L[[β]] N _ _ w ((L.lhomWithConstantsMap σ).onTerm t) =
      @Term.realize L[[α]] N _ _ w t := by
  let _ := constantsOn.structure g₂
  let _ := constantsOn.structure g₁
  induction t with
  | var a => rfl
  | @func n f ts ih =>
    cases f with
    | inl f₀ =>
      simp only [LHom.onTerm, Term.realize]
      have h1 : @Structure.funMap L[[β]] N _ n (Sum.inl f₀)
          (fun i => @Term.realize L[[β]] N _ _ w ((L.lhomWithConstantsMap σ).onTerm (ts i))) =
          Structure.funMap f₀
            (fun i => @Term.realize L[[β]] N _ _ w ((L.lhomWithConstantsMap σ).onTerm (ts i))) := by
        simp
      have h2 : @Structure.funMap L[[α]] N _ n (Sum.inl f₀)
          (fun i => @Term.realize L[[α]] N _ _ w (ts i)) =
          Structure.funMap f₀ (fun i => @Term.realize L[[α]] N _ _ w (ts i)) := by
        simp
      change Structure.funMap (L := L[[β]]) (Sum.inl f₀) _ =
        Structure.funMap (L := L[[α]]) (Sum.inl f₀) _
      rw [h1, h2]
      congr 1; funext i
      exact ih i fun c hc => h_eq c (by
        have hc' : c ∈ Finset.univ.biUnion (fun i => termConsts (ts i)) :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩
        cases n <;> exact hc')
    | inr c =>
      cases n with
      | zero =>
        simp only [LHom.onTerm, Term.realize]
        exact h_eq c (Finset.mem_singleton_self c)
      | succ n =>
        let _ := h_eq
        cases c

private lemma realize_bf_constantsOn_eqOn {L : Language.{0, 0}} {α β N : Type}
    [L.Structure N] [DecidableEq α] (g₁ : α → N) (g₂ : β → N) (σ : α → β) :
    ∀ {n : ℕ} (φ : L[[α]].BoundedFormula Empty n),
      (∀ c ∈ bfConsts φ, g₂ (σ c) = g₁ c) → ∀ (xs : Fin n → N),
      let _ := constantsOn.structure g₂
      let _ := constantsOn.structure g₁
      ((L.lhomWithConstantsMap σ).onBoundedFormula φ).Realize default xs ↔ φ.Realize default xs := by
  let _ := constantsOn.structure g₂
  let _ := constantsOn.structure g₁
  intro n φ
  induction φ with
  | falsum => intro _ _; rfl
  | equal t₁ t₂ =>
    intro h_eq xs
    simp only [LHom.onBoundedFormula, Term.bdEqual, BoundedFormula.Realize]
    rw [realize_term_constantsOn_eqOn g₁ g₂ σ t₁ (fun c hc => h_eq c (Finset.mem_union_left _ hc)),
      realize_term_constantsOn_eqOn g₁ g₂ σ t₂ (fun c hc => h_eq c (Finset.mem_union_right _ hc))]
  | rel R ts =>
    intro h_eq xs
    simp only [LHom.onBoundedFormula, BoundedFormula.Realize, Relations.boundedFormula]
    cases R with
    | inl R₀ =>
      have h1 : ∀ x, @Structure.RelMap L[[β]] N _ _ (Sum.inl R₀) x = Structure.RelMap R₀ x :=
        fun x => by simp
      have h2 : ∀ x, @Structure.RelMap L[[α]] N _ _ (Sum.inl R₀) x = Structure.RelMap R₀ x :=
        fun x => by simp
      change @Structure.RelMap L[[β]] N _ _ (Sum.inl R₀) _ ↔
        @Structure.RelMap L[[α]] N _ _ (Sum.inl R₀) _
      rw [h1, h2]
      refine iff_of_eq (congrArg (Structure.RelMap R₀) (funext fun i => ?_))
      exact realize_term_constantsOn_eqOn g₁ g₂ σ (ts i)
        (fun c hc => h_eq c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)) _
    | inr r₀ => cases r₀
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro h_eq xs
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_imp]
    have h1 := ih₁ (fun c hc => h_eq c (Finset.mem_union_left _ hc)) xs
    have h2 := ih₂ (fun c hc => h_eq c (Finset.mem_union_right _ hc)) xs
    dsimp only at h1 h2
    rw [h1, h2]
  | all φ ih =>
    intro h_eq xs
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_all]
    exact forall_congr' fun a => ih h_eq (Fin.snoc xs a)

private def unconstTerm₀ {L : Language.{0, 0}} {β α : Type} :
    L[[β]].Term α → L.Term (α ⊕ β)
  | Term.var a => Term.var (Sum.inl a)
  | @Term.func _ _ 0 (Sum.inr b) _ => Term.var (Sum.inr b)
  | @Term.func _ _ (_ + 1) (Sum.inr b) _ => PEmpty.elim b
  | @Term.func _ _ _ (Sum.inl f) ts => Term.func f fun j => unconstTerm₀ (ts j)

private def unconstBF₀ {L : Language.{0, 0}} {β : Type} :
    ∀ {n : ℕ}, L[[β]].BoundedFormula Empty n → L.BoundedFormula β n
  | _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, BoundedFormula.equal t₁ t₂ =>
    BoundedFormula.equal
      ((unconstTerm₀ t₁).relabel (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl))
      ((unconstTerm₀ t₂).relabel (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl))
  | _, BoundedFormula.rel R ts =>
    match R with
    | Sum.inl R₀ => BoundedFormula.rel R₀ fun i =>
        (unconstTerm₀ (ts i)).relabel (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl)
    | Sum.inr r₀ => nomatch r₀
  | _, BoundedFormula.imp φ₁ φ₂ => BoundedFormula.imp (unconstBF₀ φ₁) (unconstBF₀ φ₂)
  | _, BoundedFormula.all φ => BoundedFormula.all (unconstBF₀ φ)

private lemma realize_unconstTerm₀ {L : Language.{0, 0}} {β α N : Type}
    [L.Structure N] (g : β → N) (w : α → N) (t : L[[β]].Term α) :
    let _ := constantsOn.structure g
    Term.realize (Sum.elim w g) (unconstTerm₀ t) = @Term.realize L[[β]] N _ _ w t := by
  let _ := constantsOn.structure g
  induction t with
  | var a => rfl
  | @func n f ts ih =>
    cases f with
    | inl f₀ =>
      simp only [unconstTerm₀, Term.realize]
      have h2 : @Structure.funMap L[[β]] N _ n (Sum.inl f₀)
          (fun j => @Term.realize L[[β]] N _ _ w (ts j)) =
          Structure.funMap f₀ (fun j => @Term.realize L[[β]] N _ _ w (ts j)) := by simp
      rw [h2]
      congr 1; funext j; exact ih j
    | inr b =>
      cases n with
      | zero =>
        simp only [unconstTerm₀, Term.realize]
        rfl
      | succ n => cases b

private lemma realize_unconstBF₀ {L : Language.{0, 0}} {β N : Type}
    [L.Structure N] (g : β → N) :
    ∀ {n : ℕ} (φ : L[[β]].BoundedFormula Empty n) (xs : Fin n → N),
      let _ := constantsOn.structure g
      (unconstBF₀ φ).Realize g xs ↔ φ.Realize default xs := by
  let _ := constantsOn.structure g
  intro n φ
  induction φ with
  | falsum => intro xs; rfl
  | equal t₁ t₂ =>
    intro xs
    simp only [unconstBF₀, BoundedFormula.Realize]
    have ht : ∀ t : L[[β]].Term (Empty ⊕ Fin _),
        Term.realize (Sum.elim g xs) (Term.relabel (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl) (unconstTerm₀ t)) =
          Term.realize (Sum.elim (Sum.elim default xs) g) (unconstTerm₀ t) := by
      intro t
      rw [Term.realize_relabel]
      congr 1; ext z; rcases z with (e | i) | j; exact e.elim; rfl; rfl
    rw [ht t₁, ht t₂, realize_unconstTerm₀, realize_unconstTerm₀]
  | rel R ts =>
    intro xs
    cases R with
    | inl R₀ =>
      simp only [unconstBF₀, BoundedFormula.Realize]
      have ht : ∀ i,
          Term.realize (Sum.elim g xs) (Term.relabel (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl) (unconstTerm₀ (ts i))) =
            Term.realize (Sum.elim (Sum.elim default xs) g) (unconstTerm₀ (ts i)) := by
        intro i
        rw [Term.realize_relabel]
        congr 1; ext z; rcases z with (e | j) | j; exact e.elim; rfl; rfl
      have h2 : ∀ x, @Structure.RelMap L[[β]] N _ _ (Sum.inl R₀) x = Structure.RelMap R₀ x :=
        fun x => by simp
      change Structure.RelMap R₀ _ ↔ @Structure.RelMap L[[β]] N _ _ (Sum.inl R₀) _
      rw [h2]
      refine iff_of_eq (congrArg (Structure.RelMap R₀) (funext fun i => ?_))
      rw [ht i, realize_unconstTerm₀]
    | inr r₀ => cases r₀
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    simp only [unconstBF₀, BoundedFormula.realize_imp]
    have h1 := ih₁ xs
    have h2 := ih₂ xs
    dsimp only at h1 h2
    rw [h1, h2]
  | all φ ih =>
    intro xs
    simp only [unconstBF₀, BoundedFormula.realize_all]
    exact forall_congr' fun a => ih (Fin.snoc xs a)

private lemma bfConsts_inf {L : Language.{0, 0}} {β : Type} [DecidableEq β]
    (φ ψ : L[[β]].Sentence) : bfConsts (φ ⊓ ψ) ⊆ bfConsts φ ∪ bfConsts ψ := by
  intro c hc
  change c ∈ bfConsts ((φ.imp (ψ.imp BoundedFormula.falsum)).imp BoundedFormula.falsum) at hc
  simpa [bfConsts] using hc

private lemma bfConsts_foldr {L : Language.{0, 0}} {β : Type} [DecidableEq β]
    (l : List (L[[β]]).Sentence) :
    bfConsts (l.foldr (· ⊓ ·) ⊤) ⊆ l.foldr (fun φ acc => bfConsts φ ∪ acc) ∅ := by
  induction l with
  | nil => simp [bfConsts]
  | cons a l ih =>
    intro c hc
    simp only [List.foldr_cons] at hc ⊢
    have hc' := bfConsts_inf a (l.foldr (· ⊓ ·) ⊤) hc
    rw [Finset.mem_union] at hc' ⊢
    rcases hc' with h | h
    · left; exact h
    · right; exact ih h

private lemma elementary_amalgamation_step_aux {L₀ L₁ L₂ : Language.{0, 0}}
    (i₁₀ : L₀ →ᴸ L₁) (i₂₀ : L₀ →ᴸ L₂)
    {M N : Type} [Nonempty M] [Nonempty N] [L₁.Structure M] [L₂.Structure N]
    (f : @Language.ElementaryEmbedding L₀ M N (i₁₀.reduct M) (i₂₀.reduct N)) :
    ∃ (M' : Type) (_ : Nonempty M') (_ : L₁.Structure M') (j : M ↪ₑ[L₁] M')
      (g : @Language.ElementaryEmbedding L₀ N M' (i₂₀.reduct N) (i₁₀.reduct M')),
      ∀ m : M, g (f m) = j m := by
  classical
  let _ := i₁₀.reduct M
  let _ := i₂₀.reduct N
  let T : (L₁[[N]]).Theory :=
    (L₁.lhomWithConstantsMap f).onTheory (L₁.elementaryDiagram M) ∪
      (i₁₀.addConstants N).onTheory (L₀.elementaryDiagram N)
  have hT_fin : T.IsFinitelySatisfiable := by
    intro T₀ hT₀
    have h_split : ∀ (T₀' : Finset (L₁[[N]]).Sentence), (T₀' : Set _) ⊆ T →
        ∃ (s₁ : Finset (L₁[[M]]).Sentence) (s₀ : Finset (L₀[[N]]).Sentence),
        (↑s₁ : Set _) ⊆ L₁.elementaryDiagram M ∧
        (↑s₀ : Set _) ⊆ L₀.elementaryDiagram N ∧
        (T₀' : Set _) ⊆ (L₁.lhomWithConstantsMap f).onTheory ↑s₁ ∪ (i₁₀.addConstants N).onTheory ↑s₀ := by
      intro T₀'
      induction T₀' using Finset.induction_on with
      | empty => intro _; exact ⟨∅, ∅, by simp, by simp, by simp⟩
      | @insert χ T₀'' hχ ih =>
        intro hT₀''
        have h_sub : (↑T₀'' : Set _) ⊆ T := fun x hx => hT₀'' (Finset.mem_insert_of_mem hx)
        obtain ⟨s₁, s₀, hs₁, hs₀, h_cov⟩ := ih h_sub
        have hχ_mem : χ ∈ T := hT₀'' (Finset.mem_insert_self χ T₀'')
        rcases hχ_mem with ⟨χ₁, hχ₁, rfl⟩ | ⟨χ₀, hχ₀, rfl⟩
        · refine ⟨insert χ₁ s₁, s₀, ?_, hs₀, ?_⟩
          · intro x hx; rw [Finset.coe_insert, Set.mem_insert_iff] at hx
            rcases hx with rfl | hx; exact hχ₁; exact hs₁ hx
          · intro x hx; rw [Finset.coe_insert, Set.mem_insert_iff] at hx
            rcases hx with rfl | hx
            · left; exact ⟨χ₁, Finset.mem_insert_self _ _, rfl⟩
            · rcases h_cov hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
              · left; exact ⟨a, Finset.mem_insert_of_mem ha, rfl⟩
              · right; exact ⟨a, ha, rfl⟩
        · refine ⟨s₁, insert χ₀ s₀, hs₁, ?_, ?_⟩
          · intro x hx; rw [Finset.coe_insert, Set.mem_insert_iff] at hx
            rcases hx with rfl | hx; exact hχ₀; exact hs₀ hx
          · intro x hx; rw [Finset.coe_insert, Set.mem_insert_iff] at hx
            rcases hx with rfl | hx
            · right; exact ⟨χ₀, Finset.mem_insert_self _ _, rfl⟩
            · rcases h_cov hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
              · left; exact ⟨a, ha, rfl⟩
              · right; exact ⟨a, Finset.mem_insert_of_mem ha, rfl⟩
    obtain ⟨s₁, s₀, hs₁, hs₀, h_cov⟩ := h_split T₀ hT₀
    let C : Finset N := s₀.biUnion bfConsts
    let C_in : Finset N := C.filter (fun n => n ∈ Set.range f)
    let C_out : Finset N := C.filter (fun n => n ∉ Set.range f)
    let k₁ : ℕ := Fintype.card C_in
    let k₂ : ℕ := Fintype.card C_out
    let e_in : C_in ≃ Fin k₁ := Fintype.equivFin C_in
    let e_out : C_out ≃ Fin k₂ := Fintype.equivFin C_out
    let m_in : Unit ⊕ Fin k₁ → M := Sum.elim (fun _ => Classical.arbitrary M)
      (fun i => Classical.choose (Finset.mem_filter.mp (e_in.symm i).2).2)
    let n_out : Fin k₂ → N := fun i => (e_out.symm i : N)
    let σ : N → (Unit ⊕ Fin k₁) ⊕ Fin k₂ := fun n =>
      if h1 : n ∈ C_in then Sum.inl (Sum.inr (e_in ⟨n, h1⟩))
      else if h2 : n ∈ C_out then Sum.inr (e_out ⟨n, h2⟩)
      else Sum.inl (Sum.inl ())
    let conj₀ : (L₀[[N]]).Sentence := s₀.toList.foldr (· ⊓ ·) ⊤
    have h_N_conj₀ : N ⊨ conj₀ := by
      have h_fold : ∀ l : List (L₀[[N]]).Sentence, (∀ φ ∈ l, N ⊨ φ) → N ⊨ l.foldr (· ⊓ ·) ⊤ := by
        intro l hl
        induction l with
        | nil => exact Sentence.realize_top N
        | cons a l ih =>
          rw [List.foldr_cons, Sentence.realize_inf]
          exact ⟨hl a (by simp), ih (fun φ hφ => hl φ (by simp [hφ]))⟩
      exact h_fold s₀.toList (fun φ hφ => hs₀ (Finset.mem_toList.mp hφ))
    let g_N : (Unit ⊕ Fin k₁) ⊕ Fin k₂ → N := Sum.elim (fun x => f (m_in x)) n_out
    have h_gN_eqOn : ∀ n ∈ bfConsts conj₀, g_N (σ n) = n := by
      intro n hn
      have hnC : n ∈ C := by
        have h1 := bfConsts_foldr s₀.toList hn
        clear hn
        have h_mem : ∀ l : List (L₀[[N]]).Sentence,
            (∀ a ∈ l, a ∈ s₀) → n ∈ l.foldr (fun φ acc => bfConsts φ ∪ acc) ∅ → n ∈ C := by
          intro l hl hnl
          induction l with
          | nil => simp at hnl
          | cons a l ih =>
            simp only [List.foldr_cons, Finset.mem_union] at hnl
            rcases hnl with h | h
            · exact Finset.mem_biUnion.mpr ⟨a, hl a (by simp), h⟩
            · exact ih (fun x hx => hl x (by simp [hx])) h
        exact h_mem s₀.toList (fun a ha => Finset.mem_toList.mp ha) h1
      dsimp [σ, g_N]
      by_cases h1 : n ∈ C_in
      · simp only [h1, ↓reduceDIte, Sum.elim_inl, m_in, Sum.elim_inr]
        have he := Classical.choose_spec (Finset.mem_filter.mp (e_in.symm (e_in ⟨n, h1⟩)).2).2
        rw [Equiv.symm_apply_apply] at he
        simpa using he
      · have h2 : n ∈ C_out := Finset.mem_filter.mpr ⟨hnC, fun h_rng => h1 (Finset.mem_filter.mpr ⟨hnC, h_rng⟩)⟩
        simp only [h1, h2, ↓reduceDIte, Sum.elim_inr, n_out, Equiv.symm_apply_apply]
    have h_N_σ : let _ := constantsOn.structure g_N
        N ⊨ (L₀.lhomWithConstantsMap σ).onSentence conj₀ := by
      let _ := constantsOn.structure g_N
      exact (realize_bf_constantsOn_eqOn (L := L₀) id g_N σ conj₀ h_gN_eqOn default).mpr h_N_conj₀
    let ψ₀ : L₀.Formula ((Unit ⊕ Fin k₁) ⊕ Fin k₂) :=
      unconstBF₀ ((L₀.lhomWithConstantsMap σ).onSentence conj₀)
    have h_N_exs : (ψ₀.iExs (Fin k₂)).Realize (fun x => f (m_in x)) := by
      rw [Formula.realize_iExs]
      refine ⟨n_out, ?_⟩
      have h_u := (realize_unconstBF₀ (L := L₀) g_N ((L₀.lhomWithConstantsMap σ).onSentence conj₀) default).mpr h_N_σ
      exact h_u
    have h_M_exs : (ψ₀.iExs (Fin k₂)).Realize m_in := (f.map_formula (ψ₀.iExs (Fin k₂)) m_in).mp h_N_exs
    rw [Formula.realize_iExs] at h_M_exs
    obtain ⟨w, hw⟩ := h_M_exs
    let g_M : (Unit ⊕ Fin k₁) ⊕ Fin k₂ → M := Sum.elim m_in w
    have h_M_σ : let _ := constantsOn.structure g_M
        M ⊨ (L₀.lhomWithConstantsMap σ).onSentence conj₀ := by
      let _ := constantsOn.structure g_M
      have h_u := realize_unconstBF₀ (L := L₀) g_M ((L₀.lhomWithConstantsMap σ).onSentence conj₀) default
      dsimp only at h_u
      exact h_u.mp hw
    let τ : N → M := fun n =>
      if hn : n ∈ Set.range f then Classical.choose hn else g_M (σ n)
    let _ := constantsOn.structure τ
    have h_τ_f : τ ∘ f = id := by
      ext m
      dsimp [τ]
      have hm : f m ∈ Set.range f := ⟨m, rfl⟩
      simp only [hm, ↓reduceDIte]
      exact f.injective (Classical.choose_spec hm)
    have h_τ_eqOn : ∀ n ∈ bfConsts conj₀, τ n = g_M (σ n) := by
      intro n hn
      dsimp [τ]
      split_ifs with hn_rng
      · have hnC : n ∈ C := by
          have h1 := bfConsts_foldr s₀.toList hn
          clear hn
          have h_mem : ∀ l : List (L₀[[N]]).Sentence,
              (∀ a ∈ l, a ∈ s₀) → n ∈ l.foldr (fun φ acc => bfConsts φ ∪ acc) ∅ → n ∈ C := by
            intro l hl hnl
            induction l with
            | nil => simp at hnl
            | cons a l ih =>
              simp only [List.foldr_cons, Finset.mem_union] at hnl
              rcases hnl with h | h
              · exact Finset.mem_biUnion.mpr ⟨a, hl a (by simp), h⟩
              · exact ih (fun x hx => hl x (by simp [hx])) h
          exact h_mem s₀.toList (fun a ha => Finset.mem_toList.mp ha) h1
        have h1 : n ∈ C_in := Finset.mem_filter.mpr ⟨hnC, hn_rng⟩
        dsimp [σ, g_M]
        simp only [h1, ↓reduceDIte, Sum.elim_inl, m_in, Sum.elim_inr, Equiv.symm_apply_apply]
      · rfl
    have h_M_conj₀ : M ⊨ conj₀ := by
      have h_eq := realize_bf_constantsOn_eqOn (L := L₀) τ g_M σ conj₀ (fun n hn => (h_τ_eqOn n hn).symm) default
      dsimp only at h_eq
      exact h_eq.mp h_M_σ
    have h_M_s₀ : ∀ φ ∈ s₀, M ⊨ φ := by
      have h_unfold : ∀ l : List (L₀[[N]]).Sentence, M ⊨ l.foldr (· ⊓ ·) ⊤ → ∀ φ ∈ l, M ⊨ φ := by
        intro l hl φ hφ
        induction l with
        | nil => simp at hφ
        | cons a l ih =>
          rw [List.foldr_cons, Sentence.realize_inf] at hl
          rcases List.mem_cons.mp hφ with rfl | hφ
          · exact hl.1
          · exact ih hl.2 hφ
      exact fun φ hφ => h_unfold s₀.toList h_M_conj₀ φ (Finset.mem_toList.mpr hφ)
    have : M ⊨ (T₀ : (L₁[[N]]).Theory) := by
      let _ := constantsOn.structure τ
      refine ⟨fun χ hχ => ?_⟩
      rcases h_cov hχ with ⟨χ₁, hχ₁, rfl⟩ | ⟨χ₀, hχ₀, rfl⟩
      · have h_rel := lhomWithConstantsMap_reduct_realize τ f χ₁
        dsimp only at h_rel
        rw [h_rel]
        have h_m : @Sentence.Realize (L₁.withConstants M) M (L₁.withConstantsStructure M) χ₁ := hs₁ hχ₁
        rw [show constantsOn.structure (τ ∘ f) = constantsOn.structure (id : M → M) by rw [h_τ_f] ]
        exact h_m
      · have : (i₁₀.addConstants N).IsExpansionOn M := addConstants_expansion L₀ N i₁₀
        rw [LHom.realize_onSentence M (i₁₀.addConstants N) χ₀]
        exact h_M_s₀ χ₀ hχ₀
    exact Theory.Model.isSatisfiable M
  obtain ⟨M'⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hT_fin
  have : Nonempty M' := inferInstance
  let _ := (L₁.lhomWithConstants N).reduct M'
  have : (L₁.lhomWithConstants N).IsExpansionOn M' := LHom.isExpansionOn_reduct _ _
  have hM'_T : M' ⊨ T := inferInstance
  have hM'_diag₁ : M' ⊨ (L₁.lhomWithConstantsMap f).onTheory (L₁.elementaryDiagram M) :=
    ⟨fun χ ⟨φ, hφ, h_eq⟩ => h_eq ▸ Theory.realize_sentence_of_mem T (Set.mem_union_left _ ⟨φ, hφ, rfl⟩)⟩
  have hM'_diag₀ : M' ⊨ (i₁₀.addConstants N).onTheory (L₀.elementaryDiagram N) :=
    ⟨fun χ ⟨φ, hφ, h_eq⟩ => h_eq ▸ Theory.realize_sentence_of_mem T (Set.mem_union_right _ ⟨φ, hφ, rfl⟩)⟩
  let _ := i₁₀.reduct M'
  let _ := (L₁.lhomWithConstantsMap f).reduct M'
  have : (L₁.lhomWithConstantsMap f).IsExpansionOn M' := LHom.isExpansionOn_reduct _ _
  have : (L₁.lhomWithConstants M).IsExpansionOn M' := LHom.isExpansionOn_reduct _ _
  let _ := (i₁₀.addConstants N).reduct M'
  have : (i₁₀.addConstants N).IsExpansionOn M' := LHom.isExpansionOn_reduct _ _
  have : (L₀.lhomWithConstants N).IsExpansionOn M' := LHom.isExpansionOn_reduct _ _
  let j : M ↪ₑ[L₁] M' := by
    have : M' ⊨ L₁.elementaryDiagram M :=
      ⟨fun φ hφ => (LHom.realize_onSentence M' (L₁.lhomWithConstantsMap f) φ).mp
        (Theory.realize_sentence_of_mem ((L₁.lhomWithConstantsMap f).onTheory (L₁.elementaryDiagram M))
          ⟨φ, hφ, rfl⟩)⟩
    exact ElementaryEmbedding.ofModelsElementaryDiagram L₁ M M'
  let g : @Language.ElementaryEmbedding L₀ N M' (i₂₀.reduct N) (i₁₀.reduct M') := by
    have : M' ⊨ L₀.elementaryDiagram N :=
      ⟨fun φ hφ => (LHom.realize_onSentence M' (i₁₀.addConstants N) φ).mp
        (Theory.realize_sentence_of_mem ((i₁₀.addConstants N).onTheory (L₀.elementaryDiagram N))
          ⟨φ, hφ, rfl⟩)⟩
    exact ElementaryEmbedding.ofModelsElementaryDiagram L₀ N M'
  refine ⟨M', inferInstance, inferInstance, j, g, fun m => ?_⟩
  dsimp only [j, g, ElementaryEmbedding.ofModelsElementaryDiagram]
  have h1 := (i₁₀.addConstants N).map_onFunction (M := M') (n := 0) (Sum.inr (f m)) default
  have h2 := (L₁.lhomWithConstantsMap f).map_onFunction (M := M') (n := 0) (Sum.inr m) default
  exact h1.symm.trans h2

private lemma elementary_amalgamation_step0 {L₀ L₁ L₂ : Language.{0, 0}}
    (i₁₀ : L₀ →ᴸ L₁) (i₂₀ : L₀ →ᴸ L₂)
    {M₁ M₂ : Type} [Nonempty M₁] [Nonempty M₂] [L₁.Structure M₁] [L₂.Structure M₂]
    (h_eq : @Language.ElementarilyEquivalent L₀ M₁ M₂ (i₁₀.reduct M₁) (i₂₀.reduct M₂)) :
    ∃ (N₀ : Type) (_ : Nonempty N₀) (_ : L₂.Structure N₀),
      Nonempty (M₂ ↪ₑ[L₂] N₀) ∧
      Nonempty (@Language.ElementaryEmbedding L₀ M₁ N₀ (i₁₀.reduct M₁) (i₂₀.reduct N₀)) := by
  classical
  let _ := i₁₀.reduct M₁
  let _ := i₂₀.reduct M₂
  let T : (L₂[[M₂ ⊕ M₁]]).Theory :=
    (L₂.lhomWithConstantsMap Sum.inl).onTheory (L₂.elementaryDiagram M₂) ∪
      (i₂₀.addConstants (M₂ ⊕ M₁)).onTheory
        ((L₀.lhomWithConstantsMap Sum.inr).onTheory (L₀.elementaryDiagram M₁))
  have hT_fin : T.IsFinitelySatisfiable := by
    intro T₀ hT₀
    have h_split : ∀ (T₀' : Finset (L₂[[M₂ ⊕ M₁]]).Sentence), (T₀' : Set _) ⊆ T →
        ∃ (s₂ : Finset (L₂[[M₂]]).Sentence) (s₁ : Finset (L₀[[M₁]]).Sentence),
          (s₂ : Set _) ⊆ L₂.elementaryDiagram M₂ ∧
          (s₁ : Set _) ⊆ L₀.elementaryDiagram M₁ ∧
          (T₀' : Set _) ⊆ (L₂.lhomWithConstantsMap Sum.inl).onTheory (s₂ : Set _) ∪
            (i₂₀.addConstants (M₂ ⊕ M₁)).onTheory ((L₀.lhomWithConstantsMap Sum.inr).onTheory (s₁ : Set _)) := by
      intro T₀' hT₀'
      induction T₀' using Finset.induction_on with
      | empty => exact ⟨∅, ∅, by simp, by simp, by simp⟩
      | @insert φ T₀' hφ ih =>
        have hT₀'_sub : (T₀' : Set _) ⊆ T := Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hT₀'
        obtain ⟨s₂, s₁, hs₂, hs₁, hcov⟩ := ih hT₀'_sub
        have hφ_in : φ ∈ T := hT₀' (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        rcases hφ_in with ⟨χ₂, hχ₂, rfl⟩ | ⟨χ', ⟨χ₁, hχ₁, rfl⟩, rfl⟩
        · refine ⟨insert χ₂ s₂, s₁, ?_, hs₁, ?_⟩
          · rw [Finset.coe_insert]; exact Set.insert_subset hχ₂ hs₂
          · rw [Finset.coe_insert]
            rintro x (rfl | hx)
            · exact Or.inl ⟨χ₂, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩
            · rcases hcov hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
              · exact Or.inl ⟨a, Finset.mem_coe.mpr (Finset.mem_insert_of_mem ha), rfl⟩
              · exact Or.inr ⟨a, ha, rfl⟩
        · refine ⟨s₂, insert χ₁ s₁, hs₂, ?_, ?_⟩
          · rw [Finset.coe_insert]; exact Set.insert_subset hχ₁ hs₁
          · rw [Finset.coe_insert]
            rintro x (rfl | hx)
            · exact Or.inr ⟨_, ⟨χ₁, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩, rfl⟩
            · rcases hcov hx with ⟨a, ha, rfl⟩ | ⟨a, ⟨b, hb, rfl⟩, rfl⟩
              · exact Or.inl ⟨a, ha, rfl⟩
              · exact Or.inr ⟨_, ⟨b, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb), rfl⟩, rfl⟩
    obtain ⟨s₂, s₁, hs₂, hs₁, h_cov⟩ := h_split T₀ hT₀
    let C : Finset M₁ := s₁.biUnion bfConsts
    let k : ℕ := Fintype.card C
    let e : C ≃ Fin k := Fintype.equivFin C
    let m_in : Unit ⊕ Fin k → M₁ := Sum.elim (fun _ => Classical.arbitrary M₁) (fun i => (e.symm i).1)
    let σ : M₁ → Unit ⊕ Fin k := fun m => if h : m ∈ C then Sum.inr (e ⟨m, h⟩) else Sum.inl ()
    let conj₁ : (L₀[[M₁]]).Sentence := s₁.toList.foldr (· ⊓ ·) ⊤
    have h_M₁_conj₁ : M₁ ⊨ conj₁ := by
      have h_fold : ∀ l : List (L₀[[M₁]]).Sentence, (∀ φ ∈ l, φ ∈ s₁) → M₁ ⊨ l.foldr (· ⊓ ·) ⊤ := by
        intro l hl
        induction l with
        | nil => simp [Sentence.Realize]
        | cons a l ih =>
          rw [List.foldr_cons, Sentence.realize_inf]
          exact ⟨hs₁ (hl a (by simp)), ih (fun b hb => hl b (by simp [hb]))⟩
      exact h_fold s₁.toList (fun φ hφ => Finset.mem_toList.mp hφ)
    have h_mIn_eqOn : ∀ m ∈ bfConsts conj₁, m_in (σ m) = m := by
      intro m hm
      have hmC : m ∈ C := by
        have h1 := bfConsts_foldr s₁.toList hm
        clear hm
        have h_mem : ∀ l : List (L₀[[M₁]]).Sentence,
            (∀ a ∈ l, a ∈ s₁) → m ∈ l.foldr (fun φ acc => bfConsts φ ∪ acc) ∅ → m ∈ C := by
          intro l hl hml
          induction l with
          | nil => simp at hml
          | cons a l ih =>
            simp only [List.foldr_cons, Finset.mem_union] at hml
            rcases hml with h | h
            · exact Finset.mem_biUnion.mpr ⟨a, hl a (by simp), h⟩
            · exact ih (fun x hx => hl x (by simp [hx])) h
        exact h_mem s₁.toList (fun a ha => Finset.mem_toList.mp ha) h1
      dsimp [σ, m_in]
      simp [hmC]
    have h_M₁_σ : let _ := constantsOn.structure m_in; M₁ ⊨ (L₀.lhomWithConstantsMap σ).onSentence conj₁ := by
      let _ := constantsOn.structure m_in
      have h_eq1 := realize_bf_constantsOn_eqOn (L := L₀) (id : M₁ → M₁) m_in σ conj₁ h_mIn_eqOn default
      dsimp only at h_eq1
      exact h_eq1.mpr h_M₁_conj₁
    let ψ₀ : L₀.Formula (Unit ⊕ Fin k) := unconstBF₀ ((L₀.lhomWithConstantsMap σ).onSentence conj₁)
    let ψ_sent : L₀.Sentence := Formula.iExs (Unit ⊕ Fin k) (ψ₀.relabel Sum.inr)
    have h_M₁_sent : @Sentence.Realize L₀ M₁ (i₁₀.reduct M₁) ψ_sent := by
      dsimp only [ψ_sent, Sentence.Realize]
      rw [Formula.realize_iExs]
      refine ⟨m_in, ?_⟩
      rw [Formula.realize_relabel]
      have h_eq_fn : (Sum.elim (default : Empty → M₁) m_in) ∘ Sum.inr = m_in := by
        ext x; rfl
      rw [h_eq_fn]
      exact (realize_unconstBF₀ (L := L₀) (N := M₁) m_in _ default).mpr h_M₁_σ
    have h_M₂_sent : @Sentence.Realize L₀ M₂ (i₂₀.reduct M₂) ψ_sent :=
      (h_eq.realize_sentence ψ_sent).mp h_M₁_sent
    dsimp only [ψ_sent, Sentence.Realize] at h_M₂_sent
    rw [Formula.realize_iExs] at h_M₂_sent
    obtain ⟨w, hw⟩ := h_M₂_sent
    rw [Formula.realize_relabel] at hw
    have h_eq_fn2 : (Sum.elim (default : Empty → M₂) w) ∘ Sum.inr = w := by ext x; rfl
    rw [h_eq_fn2] at hw
    have h_M₂_σ : let _ := constantsOn.structure w; M₂ ⊨ (L₀.lhomWithConstantsMap σ).onSentence conj₁ :=
      (realize_unconstBF₀ (L := L₀) (N := M₂) w _ default).mp hw
    let τ : M₂ ⊕ M₁ → M₂ := Sum.elim id (fun m => w (σ m))
    let _ := constantsOn.structure τ
    have h_τ_inl : τ ∘ Sum.inl = id := rfl
    have h_τ_inr_eqOn : ∀ m ∈ bfConsts conj₁, τ (Sum.inr m) = w (σ m) := fun _ _ => rfl
    have h_M₂_conj₁ : M₂ ⊨ ((L₀.lhomWithConstantsMap (Sum.inr : M₁ → M₂ ⊕ M₁)).onSentence conj₁) := by
      have h_eq4 := realize_bf_constantsOn_eqOn (L := L₀) (fun m => w (σ m)) τ (Sum.inr : M₁ → M₂ ⊕ M₁) conj₁ (fun m _ => rfl) default
      have h_eq5 := realize_bf_constantsOn_eqOn (L := L₀) (fun m => w (σ m)) w σ conj₁ (fun m _ => rfl) default
      dsimp only at h_eq4 h_eq5
      exact h_eq4.mpr (h_eq5.mp h_M₂_σ)
    have h_M₂_s₁ : ∀ φ ∈ s₁, M₂ ⊨ ((L₀.lhomWithConstantsMap (Sum.inr : M₁ → M₂ ⊕ M₁)).onSentence φ) := by
      have h_M₂_conj₁_m : let _ := constantsOn.structure (fun m => w (σ m)); M₂ ⊨ conj₁ := by
        have h_eq5 := realize_bf_constantsOn_eqOn (L := L₀) (fun m => w (σ m)) w σ conj₁ (fun m _ => rfl) default
        exact h_eq5.mp h_M₂_σ
      have h_unfold : ∀ l : List (L₀[[M₁]]).Sentence,
          (let _ := constantsOn.structure (fun m => w (σ m)); M₂ ⊨ l.foldr (· ⊓ ·) ⊤) →
          ∀ φ ∈ l, let _ := constantsOn.structure (fun m => w (σ m)); M₂ ⊨ φ := by
        intro l hl φ hφ
        induction l with
        | nil => simp at hφ
        | cons a l ih =>
          rw [List.foldr_cons, Sentence.realize_inf] at hl
          rcases List.mem_cons.mp hφ with rfl | hφ
          · exact hl.1
          · exact ih hl.2 hφ
      intro φ hφ
      have h_phi := h_unfold s₁.toList h_M₂_conj₁_m φ (Finset.mem_toList.mpr hφ)
      have h_eq4 := realize_bf_constantsOn_eqOn (L := L₀) (fun m => w (σ m)) τ (Sum.inr : M₁ → M₂ ⊕ M₁) φ (fun m _ => rfl) default
      exact h_eq4.mpr h_phi
    have : M₂ ⊨ (T₀ : (L₂[[M₂ ⊕ M₁]]).Theory) := by
      refine ⟨fun χ hχ => ?_⟩
      rcases h_cov hχ with ⟨χ₂, hχ₂, rfl⟩ | ⟨χ', ⟨χ₁, hχ₁, rfl⟩, rfl⟩
      · have h_rel := lhomWithConstantsMap_reduct_realize τ Sum.inl χ₂
        dsimp only at h_rel
        rw [h_rel]
        have h_m : @Sentence.Realize (L₂.withConstants M₂) M₂ (L₂.withConstantsStructure M₂) χ₂ := hs₂ hχ₂
        rw [show constantsOn.structure (τ ∘ Sum.inl) = constantsOn.structure (id : M₂ → M₂) by rw [h_τ_inl] ]
        exact h_m
      · have : (i₂₀.addConstants (M₂ ⊕ M₁)).IsExpansionOn M₂ := addConstants_expansion L₀ (M₂ ⊕ M₁) i₂₀
        rw [LHom.realize_onSentence M₂ (i₂₀.addConstants (M₂ ⊕ M₁)) _]
        exact h_M₂_s₁ χ₁ hχ₁
    exact Theory.Model.isSatisfiable M₂
  obtain ⟨N₀⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hT_fin
  have : Nonempty N₀ := inferInstance
  let _ := (L₂.lhomWithConstants (M₂ ⊕ M₁)).reduct N₀
  have : (L₂.lhomWithConstants (M₂ ⊕ M₁)).IsExpansionOn N₀ := LHom.isExpansionOn_reduct _ _
  have hN₀_T : N₀ ⊨ T := inferInstance
  let _ := i₂₀.reduct N₀
  let _ := (L₂.lhomWithConstantsMap (Sum.inl : M₂ → M₂ ⊕ M₁)).reduct N₀
  have : (L₂.lhomWithConstantsMap (Sum.inl : M₂ → M₂ ⊕ M₁)).IsExpansionOn N₀ := LHom.isExpansionOn_reduct _ _
  have : (L₂.lhomWithConstants M₂).IsExpansionOn N₀ := LHom.isExpansionOn_reduct _ _
  let _ := (i₂₀.addConstants (M₂ ⊕ M₁)).reduct N₀
  have : (i₂₀.addConstants (M₂ ⊕ M₁)).IsExpansionOn N₀ := LHom.isExpansionOn_reduct _ _
  let _ := (L₀.lhomWithConstantsMap (Sum.inr : M₁ → M₂ ⊕ M₁)).reduct N₀
  have : (L₀.lhomWithConstantsMap (Sum.inr : M₁ → M₂ ⊕ M₁)).IsExpansionOn N₀ := LHom.isExpansionOn_reduct _ _
  have : (L₀.lhomWithConstants M₁).IsExpansionOn N₀ := LHom.isExpansionOn_reduct _ _
  let j : M₂ ↪ₑ[L₂] N₀ := by
    have : N₀ ⊨ L₂.elementaryDiagram M₂ :=
      ⟨fun φ hφ => (LHom.realize_onSentence N₀ (L₂.lhomWithConstantsMap Sum.inl) φ).mp
        (Theory.realize_sentence_of_mem T (Set.mem_union_left _ ⟨φ, hφ, rfl⟩))⟩
    exact ElementaryEmbedding.ofModelsElementaryDiagram L₂ M₂ N₀
  let f₀ : @Language.ElementaryEmbedding L₀ M₁ N₀ (i₁₀.reduct M₁) (i₂₀.reduct N₀) := by
    have : N₀ ⊨ L₀.elementaryDiagram M₁ :=
      Theory.Model.mk (fun φ hφ => by
        have h1 := hN₀_T.realize_of_mem _
          (Set.mem_union_right _ ⟨(L₀.lhomWithConstantsMap (Sum.inr : M₁ → M₂ ⊕ M₁)).onSentence φ,
            ⟨φ, hφ, rfl⟩, rfl⟩)
        rw [LHom.realize_onSentence N₀ (i₂₀.addConstants (M₂ ⊕ M₁)) _] at h1
        exact (LHom.realize_onSentence N₀ (L₀.lhomWithConstantsMap (Sum.inr : M₁ → M₂ ⊕ M₁)) φ).mp h1)
    exact ElementaryEmbedding.ofModelsElementaryDiagram L₀ M₁ N₀
  exact ⟨N₀, inferInstance, inferInstance, ⟨j⟩, ⟨f₀⟩⟩

private structure AmalgState {L₀ L₁ L₂ : Language.{0, 0}} (i₁₀ : L₀ →ᴸ L₁) (i₂₀ : L₀ →ᴸ L₂) where
  A : Type
  B : Type
  neA : Nonempty A
  neB : Nonempty B
  strA : L₁.Structure A
  strB : L₂.Structure B
  f : @Language.ElementaryEmbedding L₀ A B (i₁₀.reduct A) (i₂₀.reduct B)

private structure AmalgStep {L₀ L₁ L₂ : Language.{0, 0}} (i₁₀ : L₀ →ᴸ L₁) (i₂₀ : L₀ →ᴸ L₂)
    (s : AmalgState i₁₀ i₂₀) where
  next : AmalgState i₁₀ i₂₀
  jA : @Language.ElementaryEmbedding L₁ s.A next.A s.strA next.strA
  jB : @Language.ElementaryEmbedding L₂ s.B next.B s.strB next.strB
  g : @Language.ElementaryEmbedding L₀ s.B next.A (@LHom.reduct _ _ i₂₀ s.B s.strB)
        (@LHom.reduct _ _ i₁₀ next.A next.strA)
  h_left : ∀ a : s.A, g (s.f a) = jA a
  h_right : ∀ b : s.B, next.f (g b) = jB b

private noncomputable def amalgStep {L₀ L₁ L₂ : Language.{0, 0}} (i₁₀ : L₀ →ᴸ L₁) (i₂₀ : L₀ →ᴸ L₂)
    (s : AmalgState i₁₀ i₂₀) : AmalgStep i₁₀ i₂₀ s := by
  let _ := s.neA
  let _ := s.neB
  let _ := s.strA
  let _ := s.strB
  have hex1 := elementary_amalgamation_step_aux i₁₀ i₂₀ s.f
  let A' := Classical.choose hex1
  have h1 := Classical.choose_spec hex1
  let neA' : Nonempty A' := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let strA' : L₁.Structure A' := Classical.choose h2
  have h3 := Classical.choose_spec h2
  let jA : @Language.ElementaryEmbedding L₁ s.A A' s.strA strA' := Classical.choose h3
  have h4 := Classical.choose_spec h3
  let g : @Language.ElementaryEmbedding L₀ s.B A' (@LHom.reduct _ _ i₂₀ s.B s.strB)
      (@LHom.reduct _ _ i₁₀ A' strA') := Classical.choose h4
  have h_left : ∀ a : s.A, g (s.f a) = jA a := Classical.choose_spec h4
  have hex2 := elementary_amalgamation_step_aux i₂₀ i₁₀ g
  let B' := Classical.choose hex2
  have k1 := Classical.choose_spec hex2
  let neB' : Nonempty B' := Classical.choose k1
  have k2 := Classical.choose_spec k1
  let strB' : L₂.Structure B' := Classical.choose k2
  have k3 := Classical.choose_spec k2
  let jB : @Language.ElementaryEmbedding L₂ s.B B' s.strB strB' := Classical.choose k3
  have k4 := Classical.choose_spec k3
  let f' : @Language.ElementaryEmbedding L₀ A' B' (@LHom.reduct _ _ i₁₀ A' strA')
      (@LHom.reduct _ _ i₂₀ B' strB') := Classical.choose k4
  have h_right : ∀ b : s.B, f' (g b) = jB b := Classical.choose_spec k4
  exact ⟨⟨A', B', neA', neB', strA', strB', f'⟩, jA, jB, g, h_left, h_right⟩

private noncomputable def amalgChain {L₀ L₁ L₂ : Language.{0, 0}} (i₁₀ : L₀ →ᴸ L₁) (i₂₀ : L₀ →ᴸ L₂)
    (s₀ : AmalgState i₁₀ i₂₀) : ℕ → AmalgState i₁₀ i₂₀
  | 0 => s₀
  | n + 1 => (amalgStep i₁₀ i₂₀ (amalgChain i₁₀ i₂₀ s₀ n)).next

/-- **Model-level Robinson joint consistency**:
Two elementarily equivalent `L₀`-reducts of `L₁`- and `L₂`-structures can be jointly embedded
into a single structure over the amalgamated language `L₁ ∪_{L₀} L₂`. -/
private lemma robinson_joint_consistency_models {L₀ : Language.{0, 0}} {F₁ R₁ F₂ R₂ : ℕ → Type}
    (M₁ M₂ : Type) [Nonempty M₁] [Nonempty M₂]
    [(extendLanguage L₀ F₁ R₁).Structure M₁] [(extendLanguage L₀ F₂ R₂).Structure M₂]
    (h_eq : @Language.ElementarilyEquivalent L₀ M₁ M₂
      ((lhomToExt L₀ F₁ R₁).reduct M₁) ((lhomToExt L₀ F₂ R₂).reduct M₂)) :
    ∃ (M : Type) (_ : Nonempty M)
      (_ : (extendLanguage L₀ (fun n => F₁ n ⊕ F₂ n) (fun n => R₁ n ⊕ R₂ n)).Structure M),
      (@Language.ElementarilyEquivalent (extendLanguage L₀ F₁ R₁) M M₁
        ((lhomExtLeft L₀ F₁ R₁ F₂ R₂).reduct M) inferInstance) ∧
      (@Language.ElementarilyEquivalent (extendLanguage L₀ F₂ R₂) M M₂
        ((lhomExtRight L₀ F₁ R₁ F₂ R₂).reduct M) inferInstance) := by
  let L₁ := extendLanguage L₀ F₁ R₁
  let L₂ := extendLanguage L₀ F₂ R₂
  let i₁₀ := lhomToExt L₀ F₁ R₁
  let i₂₀ := lhomToExt L₀ F₂ R₂
  have h0 := elementary_amalgamation_step0 i₁₀ i₂₀ h_eq
  let N₀ := Classical.choose h0
  have h01 := Classical.choose_spec h0
  let neN₀ : Nonempty N₀ := Classical.choose h01
  have h02 := Classical.choose_spec h01
  let strN₀ : L₂.Structure N₀ := Classical.choose h02
  have h03 := Classical.choose_spec h02
  let j₀ : M₂ ↪ₑ[L₂] N₀ := Classical.choice h03.1
  let f₀ : @Language.ElementaryEmbedding L₀ M₁ N₀ (i₁₀.reduct M₁) (i₂₀.reduct N₀) :=
    Classical.choice h03.2
  let s₀ : AmalgState i₁₀ i₂₀ := ⟨M₁, N₀, inferInstance, neN₀, inferInstance, strN₀, f₀⟩
  let ch := amalgChain i₁₀ i₂₀ s₀
  let A : ℕ → Type := fun n => (ch n).A
  let B : ℕ → Type := fun n => (ch n).B
  let _ : ∀ n, Nonempty (A n) := fun n => (ch n).neA
  let _ : ∀ n, Nonempty (B n) := fun n => (ch n).neB
  let _ : ∀ n, L₁.Structure (A n) := fun n => (ch n).strA
  let _ : ∀ n, L₂.Structure (B n) := fun n => (ch n).strB
  let jA : ∀ n, A n ↪ₑ[L₁] A (n + 1) := fun n => (amalgStep i₁₀ i₂₀ (ch n)).jA
  let jB : ∀ n, B n ↪ₑ[L₂] B (n + 1) := fun n => (amalgStep i₁₀ i₂₀ (ch n)).jB
  let g_step : ∀ n, @Language.ElementaryEmbedding L₀ (B n) (A (n + 1))
      (i₂₀.reduct (B n)) (i₁₀.reduct (A (n + 1))) :=
    fun n => (amalgStep i₁₀ i₂₀ (ch n)).g
  have h_left : ∀ n (a : A n), g_step n ((ch n).f a) = jA n a :=
    fun n a => (amalgStep i₁₀ i₂₀ (ch n)).h_left a
  have h_right : ∀ n (b : B n), (ch (n + 1)).f (g_step n b) = jB n b :=
    fun n b => (amalgStep i₁₀ i₂₀ (ch n)).h_right b
  let fA : ∀ m n, m ≤ n → A m ↪[L₁] A n := DirectedSystem.natLERec (fun n => (jA n).toEmbedding)
  let fB : ∀ m n, m ≤ n → B m ↪[L₂] B n := DirectedSystem.natLERec (fun n => (jB n).toEmbedding)
  let jA_le : ∀ m n, m ≤ n → A m ↪ₑ[L₁] A n := fun m n h =>
    Nat.leRecOn h (@fun k e => (jA k).comp e) (ElementaryEmbedding.refl L₁ (A m))
  let jB_le : ∀ m n, m ≤ n → B m ↪ₑ[L₂] B n := fun m n h =>
    Nat.leRecOn h (@fun k e => (jB k).comp e) (ElementaryEmbedding.refl L₂ (B m))
  have hjA_coe : ∀ m n (h : m ≤ n) (x : A m), jA_le m n h x = fA m n h x := by
    intro m n h x
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => simp [jA_le, fA, DirectedSystem.natLERec, Nat.leRecOn_self]
    | succ k ih =>
      simp only [jA_le, fA, DirectedSystem.coe_natLERec] at ih ⊢
      rw [Nat.leRecOn_succ, Nat.leRecOn_succ]
      change jA (m + k) (jA_le m (m + k) (Nat.le_add_right m k) x) =
        jA (m + k) (Nat.leRecOn (Nat.le_add_right m k) (@fun k => (jA k).toEmbedding) x)
      rw [ih]
  have hjB_coe : ∀ m n (h : m ≤ n) (x : B m), jB_le m n h x = fB m n h x := by
    intro m n h x
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => simp [jB_le, fB, DirectedSystem.natLERec, Nat.leRecOn_self]
    | succ k ih =>
      simp only [jB_le, fB, DirectedSystem.coe_natLERec] at ih ⊢
      rw [Nat.leRecOn_succ, Nat.leRecOn_succ]
      change jB (m + k) (jB_le m (m + k) (Nat.le_add_right m k) x) =
        jB (m + k) (Nat.leRecOn (Nat.le_add_right m k) (@fun k => (jB k).toEmbedding) x)
      rw [ih]
  let A_ω := Language.DirectLimit A fA
  let B_ω := Language.DirectLimit B fB
  have h_comm_succ : ∀ n (a : A n), (ch (n + 1)).f (jA n a) = jB n ((ch n).f a) := by
    intro n a; rw [← h_left n a, h_right n ((ch n).f a)]
  have fA_self : ∀ m (a : A m), fA m m (le_refl m) a = a := by
    intro m a; simp [fA, DirectedSystem.coe_natLERec, Nat.leRecOn_self]
  have fA_succ : ∀ m n (h : m ≤ n) (a : A m), fA m (n + 1) (Nat.le_succ_of_le h) a = jA n (fA m n h a) := by
    intro m n h a; simp only [fA, DirectedSystem.coe_natLERec]; rw [Nat.leRecOn_succ]; rfl
  have fB_self : ∀ m (b : B m), fB m m (le_refl m) b = b := by
    intro m b; simp [fB, DirectedSystem.coe_natLERec, Nat.leRecOn_self]
  have fB_succ : ∀ m n (h : m ≤ n) (b : B m), fB m (n + 1) (Nat.le_succ_of_le h) b = jB n (fB m n h b) := by
    intro m n h b; simp only [fB, DirectedSystem.coe_natLERec]; rw [Nat.leRecOn_succ]; rfl
  have h_comm_le : ∀ m n (h : m ≤ n) (a : A m), (ch n).f (fA m n h a) = fB m n h ((ch m).f a) := by
    intro m n h a
    induction n, h using Nat.le_induction with
    | base => rw [fA_self, fB_self]
    | @succ n h ih => rw [fA_succ m n h, fB_succ m n h, h_comm_succ, ih]
  have h_comm_g_succ : ∀ n (b : B n), jA (n + 1) (g_step n b) = g_step (n + 1) (jB n b) := by
    intro n b; rw [← h_right n b, h_left (n + 1) (g_step n b)]
  have h_comm_g_le : ∀ m n (h : m ≤ n) (b : B m),
      fA (m + 1) (n + 1) (Nat.add_le_add_right h 1) (g_step m b) = g_step n (fB m n h b) := by
    intro m n h b
    induction n, h using Nat.le_induction with
    | base => rw [fA_self, fB_self]
    | @succ n h ih =>
      rw [fA_succ (m + 1) (n + 1) (Nat.add_le_add_right h 1), fB_succ m n h, ← h_comm_g_succ, ih]
  let toFun : Language.DirectLimit A fA → Language.DirectLimit B fB :=
    Quotient.lift (fun x : Language.Structure.Sigma fA =>
        Language.DirectLimit.of L₂ ℕ B fB x.1 ((ch x.1).f x.2))
      (fun x y xy => by
        obtain ⟨i, hx, hy⟩ := directed_of (· ≤ ·) x.1 y.1
        have h1 : fA x.1 i hx x.2 = fA y.1 i hy y.2 := (Language.DirectLimit.equiv_iff A fA hx hy).mp xy
        have h2 : (ch i).f (fA x.1 i hx x.2) = (ch i).f (fA y.1 i hy y.2) := congr_arg _ h1
        rw [h_comm_le x.1 i hx, h_comm_le y.1 i hy] at h2
        rw [← Language.DirectLimit.of_f (L := L₂) (f := fB) (hij := hx),
            ← Language.DirectLimit.of_f (L := L₂) (f := fB) (hij := hy), h2])
  let invFun : Language.DirectLimit B fB → Language.DirectLimit A fA :=
    Quotient.lift (fun x : Language.Structure.Sigma fB =>
        Language.DirectLimit.of L₁ ℕ A fA (x.1 + 1) (g_step x.1 x.2))
      (fun x y xy => by
        obtain ⟨i, hx, hy⟩ := directed_of (· ≤ ·) x.1 y.1
        have h1 : fB x.1 i hx x.2 = fB y.1 i hy y.2 := (Language.DirectLimit.equiv_iff B fB hx hy).mp xy
        have h2 : g_step i (fB x.1 i hx x.2) = g_step i (fB y.1 i hy y.2) := congr_arg _ h1
        rw [← h_comm_g_le x.1 i hx, ← h_comm_g_le y.1 i hy] at h2
        rw [← Language.DirectLimit.of_f (L := L₁) (f := fA) (hij := Nat.add_le_add_right hx 1),
            ← Language.DirectLimit.of_f (L := L₁) (f := fA) (hij := Nat.add_le_add_right hy 1), h2])
  have h_left_inv : Function.LeftInverse invFun toFun := by
    intro x
    obtain ⟨i, a, rfl⟩ := Language.DirectLimit.exists_of x
    rw [Language.DirectLimit.of_apply]
    have h_to : toFun ⟦Language.Structure.Sigma.mk fA i a⟧ =
        ⟦Language.Structure.Sigma.mk fB i ((ch i).f a)⟧ := rfl
    rw [h_to]
    have h_inv : invFun ⟦Language.Structure.Sigma.mk fB i ((ch i).f a)⟧ =
        Language.DirectLimit.of L₁ ℕ A fA (i + 1) (g_step i ((ch i).f a)) := rfl
    rw [h_inv, h_left i a]
    have h_step : jA i a = fA i (i + 1) (Nat.le_succ i) a := by
      simp [fA, DirectedSystem.coe_natLERec, Nat.leRecOn_succ, Nat.leRecOn_self]
    rw [h_step]
    exact Language.DirectLimit.of_f (L := L₁) (f := fA) (i := i) (j := i + 1) (hij := Nat.le_succ i)
  have h_right_inv : Function.RightInverse invFun toFun := by
    intro y
    obtain ⟨i, b, rfl⟩ := Language.DirectLimit.exists_of y
    rw [Language.DirectLimit.of_apply]
    have h_inv : invFun ⟦Language.Structure.Sigma.mk fB i b⟧ =
        ⟦Language.Structure.Sigma.mk fA (i + 1) (g_step i b)⟧ := rfl
    rw [h_inv]
    have h_to : toFun ⟦Language.Structure.Sigma.mk fA (i + 1) (g_step i b)⟧ =
        Language.DirectLimit.of L₂ ℕ B fB (i + 1) ((ch (i + 1)).f (g_step i b)) := rfl
    rw [h_to, h_right i b]
    have h_step : jB i b = fB i (i + 1) (Nat.le_succ i) b := by
      simp [fB, DirectedSystem.coe_natLERec, Nat.leRecOn_succ, Nat.leRecOn_self]
    rw [h_step]
    exact Language.DirectLimit.of_f (L := L₂) (f := fB) (i := i) (j := i + 1) (hij := Nat.le_succ i)
  let e_ω : @Language.Equiv L₀ (Language.DirectLimit A fA) (Language.DirectLimit B fB)
      (i₁₀.reduct (Language.DirectLimit A fA)) (i₂₀.reduct (Language.DirectLimit B fB)) :=
    @Language.Equiv.mk L₀ (Language.DirectLimit A fA) (Language.DirectLimit B fB)
      (i₁₀.reduct (Language.DirectLimit A fA)) (i₂₀.reduct (Language.DirectLimit B fB))
      ⟨toFun, invFun, h_left_inv, h_right_inv⟩
      (fun {n} F x => by
        let _ := i₁₀.reduct (Language.DirectLimit A fA)
        let _ := i₂₀.reduct (Language.DirectLimit B fB)
        obtain ⟨i, y, rfl⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq A fA x
        have h_to : ∀ j, toFun (⟦Language.Structure.Sigma.mk fA i (y j)⟧) =
            ⟦Language.Structure.Sigma.mk fB i ((ch i).f (y j))⟧ := fun _ => rfl
        have h_comp : toFun ∘ Quotient.mk _ ∘ Language.Structure.Sigma.mk fA i ∘ y =
            Quotient.mk _ ∘ Language.Structure.Sigma.mk fB i ∘ (fun j => (ch i).f (y j)) := by
          ext j; exact h_to j
        change toFun (Structure.funMap (L := L₁) (i₁₀.onFunction F) _) =
          Structure.funMap (L := L₂) (i₂₀.onFunction F) (toFun ∘ _)
        have h_fmA := Language.DirectLimit.funMap_quotient_mk'_sigma_mk' (L := L₁) (G := A) (f := fA)
          (F := i₁₀.onFunction F) (i := i) (x := y)
        erw [h_fmA]
        change Language.DirectLimit.of L₂ ℕ B fB i ((ch i).f (Structure.funMap (i₁₀.onFunction F) y)) = _
        erw [h_comp]
        rw [Language.DirectLimit.of_apply]
        have h_fm := Language.DirectLimit.funMap_quotient_mk'_sigma_mk' (L := L₂) (G := B) (f := fB)
          (F := i₂₀.onFunction F) (i := i) (x := fun j => (ch i).f (y j))
        erw [h_fm]
        congr 2
        let _ := i₁₀.reduct (ch i).A
        let _ := i₂₀.reduct (ch i).B
        exact (ch i).f.toHom.map_fun F y)
      (fun {n} R x => by
        let _ := i₁₀.reduct (Language.DirectLimit A fA)
        let _ := i₂₀.reduct (Language.DirectLimit B fB)
        obtain ⟨i, y, rfl⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq A fA x
        have h_comp : toFun ∘ Quotient.mk _ ∘ Language.Structure.Sigma.mk fA i ∘ y =
            Quotient.mk _ ∘ Language.Structure.Sigma.mk fB i ∘ (fun j => (ch i).f (y j)) := by
          ext j; rfl
        have h_rmB := Language.DirectLimit.relMap_quotient_mk'_sigma_mk' (L := L₂) (G := B) (f := fB)
          (R := i₂₀.onRelation R) (i := i) (x := fun j => (ch i).f (y j))
        have h_rmA := Language.DirectLimit.relMap_quotient_mk'_sigma_mk' (L := L₁) (G := A) (f := fA)
          (R := i₁₀.onRelation R) (i := i) (x := y)
        erw [h_comp, h_rmB, h_rmA]
        let _ := i₁₀.reduct (ch i).A
        let _ := i₂₀.reduct (ch i).B
        exact (ch i).f.toEmbedding.map_rel R y)
  let S_lim₁ : L₁.Structure (Language.DirectLimit A fA) := inferInstance
  let S_amalg : (extendLanguage L₀ (fun n => F₁ n ⊕ F₂ n) (fun n => R₁ n ⊕ R₂ n)).Structure (Language.DirectLimit A fA) :=
    @amalgamateStructure L₀ F₁ R₁ F₂ R₂ (Language.DirectLimit A fA) (Language.DirectLimit B fB) S_lim₁ inferInstance e_ω
  let jA_elem : ∀ m n, m ≤ n → A m ↪ₑ[L₁] A n := fun m n h =>
    { toFun := fA m n h
      map_formula' := fun {k} ψ xs => by
        have h_emb := (jA_le m n h).map_formula ψ xs
        have h_fn : ⇑(jA_le m n h) ∘ xs = ⇑(fA m n h) ∘ xs := funext (fun i => hjA_coe m n h (xs i))
        rw [h_fn] at h_emb
        exact h_emb }
  have h_dsA : DirectedSystem A (fun m n h => ⇑(jA_elem m n h).toEmbedding) := by
    change DirectedSystem A (fun i j h => ⇑(fA i j h))
    infer_instance
  let jB_elem : ∀ m n, m ≤ n → B m ↪ₑ[L₂] B n := fun m n h =>
    { toFun := fB m n h
      map_formula' := fun {k} ψ xs => by
        have h_emb := (jB_le m n h).map_formula ψ xs
        have h_fn : ⇑(jB_le m n h) ∘ xs = ⇑(fB m n h) ∘ xs := funext (fun i => hjB_coe m n h (xs i))
        rw [h_fn] at h_emb
        exact h_emb }
  have h_dsB : DirectedSystem B (fun m n h => ⇑(jB_elem m n h).toEmbedding) := by
    change DirectedSystem B (fun i j h => ⇑(fB i j h))
    infer_instance
  have h_Aω_M₁ : Language.DirectLimit A fA ≅[L₁] M₁ := by
    rw [Language.elementarilyEquivalent_iff]
    intro φ
    have h1 := @directLimit_realize_boundedFormula L₁ A _ jA_elem h_dsA 0 φ 0 default
    have h_def : (Language.DirectLimit.of L₁ ℕ A (fun i j h => (jA_elem i j h).toEmbedding) 0 ∘
        (default : Fin 0 → A 0)) = default := funext (fun a => Fin.elim0 a)
    rw [h_def] at h1
    exact h1
  have h_redR : @Language.ElementarilyEquivalent L₂ (Language.DirectLimit A fA) M₂
      (@LHom.reduct _ _ (lhomExtRight L₀ F₁ R₁ F₂ R₂) (Language.DirectLimit A fA) S_amalg) inferInstance := by
    let _ := @LHom.reduct _ _ (lhomExtRight L₀ F₁ R₁ F₂ R₂) (Language.DirectLimit A fA) S_amalg
    have _ : (lhomExtRight L₀ F₁ R₁ F₂ R₂).IsExpansionOn (Language.DirectLimit A fA) := LHom.isExpansionOn_reduct _ _
    have h_iso : @Language.ElementarilyEquivalent L₂ (Language.DirectLimit A fA) (Language.DirectLimit B fB)
        (@LHom.reduct _ _ (lhomExtRight L₀ F₁ R₁ F₂ R₂) (Language.DirectLimit A fA) S_amalg) inferInstance :=
      (amalgamate_isoRight e_ω).toElementaryEmbedding.elementarilyEquivalent
    have h_Bω_N₀ : Language.DirectLimit B fB ≅[L₂] N₀ := by
      rw [Language.elementarilyEquivalent_iff]
      intro φ
      have h1 := directLimit_realize_boundedFormula B jB_elem φ 0 default
      have h_def : (Language.DirectLimit.of L₂ ℕ B (fun i j h => (jB_elem i j h).toEmbedding) 0 ∘ (default : Fin 0 → N₀)) = default := by
        ext a; exact Fin.elim0 a
      erw [h_def] at h1
      exact h1
    exact h_iso.trans (h_Bω_N₀.trans j₀.elementarilyEquivalent.symm)
  have _ : Nonempty (Language.DirectLimit A fA) :=
    ⟨Language.DirectLimit.of L₁ ℕ A fA 0 (Classical.arbitrary M₁)⟩
  exact ⟨Language.DirectLimit A fA, inferInstance, S_amalg,
    @Language.ElementarilyEquivalent.trans L₁ (Language.DirectLimit A fA) (Language.DirectLimit A fA) M₁
      (@LHom.reduct _ _ (lhomExtLeft L₀ F₁ R₁ F₂ R₂) (Language.DirectLimit A fA) S_amalg) S_lim₁ inferInstance
      (amalgamate_elementarilyEquivalent_left S_lim₁ e_ω) h_Aω_M₁,
    h_redR⟩

/-- **Robinson's joint consistency theorem** (`Q1052021`):
If `T₁` is a satisfiable `L₁`-theory and `T₂` is a satisfiable `L₂`-theory whose `L₀`-parts
contain a complete `L₀`-theory `T₀`, then `T₁ ∪ T₂` is satisfiable in `L₁ ∪_{L₀} L₂`. -/
theorem robinson_joint_consistency {L₀ : Language.{0, 0}} {F₁ R₁ F₂ R₂ : ℕ → Type}
    {T₁ : (extendLanguage L₀ F₁ R₁).Theory} {T₂ : (extendLanguage L₀ F₂ R₂).Theory}
    (hT₁ : T₁.IsSatisfiable) (hT₂ : T₂.IsSatisfiable)
    (T₀ : L₀.Theory) (hT₀_complete : T₀.IsComplete)
    (hsub₁ : (lhomToExt L₀ F₁ R₁).onTheory T₀ ⊆ T₁)
    (hsub₂ : (lhomToExt L₀ F₂ R₂).onTheory T₀ ⊆ T₂) :
    ((lhomExtLeft L₀ F₁ R₁ F₂ R₂).onTheory T₁ ∪
      (lhomExtRight L₀ F₁ R₁ F₂ R₂).onTheory T₂).IsSatisfiable := by
  obtain ⟨M₁⟩ := hT₁
  obtain ⟨M₂⟩ := hT₂
  let _ := (lhomToExt L₀ F₁ R₁).reduct M₁
  let _ := (lhomToExt L₀ F₂ R₂).reduct M₂
  have _ : (lhomToExt L₀ F₁ R₁).IsExpansionOn M₁ := LHom.isExpansionOn_reduct _ _
  have _ : (lhomToExt L₀ F₂ R₂).IsExpansionOn M₂ := LHom.isExpansionOn_reduct _ _
  have hM₁_T₀ : @Theory.Model L₀ M₁ ((lhomToExt L₀ F₁ R₁).reduct M₁) T₀ := by
    refine ⟨fun θ hθ => ?_⟩
    rw [← LHom.realize_onSentence M₁ (lhomToExt L₀ F₁ R₁) θ]
    exact Theory.realize_sentence_of_mem T₁ (hsub₁ ⟨θ, hθ, rfl⟩)
  have hM₂_T₀ : @Theory.Model L₀ M₂ ((lhomToExt L₀ F₂ R₂).reduct M₂) T₀ := by
    refine ⟨fun θ hθ => ?_⟩
    rw [← LHom.realize_onSentence M₂ (lhomToExt L₀ F₂ R₂) θ]
    exact Theory.realize_sentence_of_mem T₂ (hsub₂ ⟨θ, hθ, rfl⟩)
  have h_eq : @Language.ElementarilyEquivalent L₀ M₁ M₂
      ((lhomToExt L₀ F₁ R₁).reduct M₁) ((lhomToExt L₀ F₂ R₂).reduct M₂) := by
    rw [Language.elementarilyEquivalent_iff]
    intro θ
    rcases hT₀_complete.2 θ with h | h
    · have h1 : @Sentence.Realize L₀ M₁ ((lhomToExt L₀ F₁ R₁).reduct M₁) θ :=
        Theory.ModelsBoundedFormula.realize_sentence h M₁
      have h2 : @Sentence.Realize L₀ M₂ ((lhomToExt L₀ F₂ R₂).reduct M₂) θ :=
        Theory.ModelsBoundedFormula.realize_sentence h M₂
      simp only [h1, h2]
    · have h1 : @Sentence.Realize L₀ M₁ ((lhomToExt L₀ F₁ R₁).reduct M₁) θ.not :=
        Theory.ModelsBoundedFormula.realize_sentence h M₁
      have h2 : @Sentence.Realize L₀ M₂ ((lhomToExt L₀ F₂ R₂).reduct M₂) θ.not :=
        Theory.ModelsBoundedFormula.realize_sentence h M₂
      simp only [Sentence.realize_not] at h1 h2
      simp only [h1, h2]
  obtain ⟨M, hneM, hstrM, h_redL, h_redR⟩ := robinson_joint_consistency_models M₁ M₂ h_eq
  have _ := hneM
  let _ := hstrM
  let _ := (lhomExtLeft L₀ F₁ R₁ F₂ R₂).reduct M
  let _ := (lhomExtRight L₀ F₁ R₁ F₂ R₂).reduct M
  have _ : (lhomExtLeft L₀ F₁ R₁ F₂ R₂).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  have _ : (lhomExtRight L₀ F₁ R₁ F₂ R₂).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  have : M ⊨ ((lhomExtLeft L₀ F₁ R₁ F₂ R₂).onTheory T₁ ∪
      (lhomExtRight L₀ F₁ R₁ F₂ R₂).onTheory T₂) := by
    refine ⟨fun χ hχ => ?_⟩
    rcases hχ with ⟨φ, hφ, rfl⟩ | ⟨ψ, hψ, rfl⟩
    · have h1 : @Sentence.Realize _ M ((lhomExtLeft L₀ F₁ R₁ F₂ R₂).reduct M) φ :=
        (h_redL.realize_sentence φ).mpr (Theory.realize_sentence_of_mem T₁ hφ)
      have _ : (lhomExtLeft L₀ F₁ R₁ F₂ R₂).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
      exact (LHom.realize_onSentence M (lhomExtLeft L₀ F₁ R₁ F₂ R₂) φ).mpr h1
    · have h2 : @Sentence.Realize _ M ((lhomExtRight L₀ F₁ R₁ F₂ R₂).reduct M) ψ :=
        (h_redR.realize_sentence ψ).mpr (Theory.realize_sentence_of_mem T₂ hψ)
      have _ : (lhomExtRight L₀ F₁ R₁ F₂ R₂).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
      exact (LHom.realize_onSentence M (lhomExtRight L₀ F₁ R₁ F₂ R₂) ψ).mpr h2
  exact Theory.Model.isSatisfiable M

/-- **First-order Craig interpolation theorem** (`Q1052021`):
If `φ` is an `L₁`-sentence and `ψ` is an `L₂`-sentence over languages `L₁, L₂` extending a common
sublanguage `L₀`, and `φ` entails `ψ` in the combined language `L₁ ∪_{L₀} L₂`, then there exists
an `L₀`-sentence `θ` such that `φ` entails `θ` in `L₁` and `θ` entails `ψ` in `L₂`. -/
theorem firstOrder_craig_interpolation {L₀ : Language.{0, 0}} {F₁ R₁ F₂ R₂ : ℕ → Type}
    (φ : (extendLanguage L₀ F₁ R₁).Sentence)
    (ψ : (extendLanguage L₀ F₂ R₂).Sentence)
    (h_ent : ({(lhomExtLeft L₀ F₁ R₁ F₂ R₂).onSentence φ} :
        (extendLanguage L₀ (fun n => F₁ n ⊕ F₂ n) (fun n => R₁ n ⊕ R₂ n)).Theory) ⊨ᵇ
      (lhomExtRight L₀ F₁ R₁ F₂ R₂).onSentence ψ) :
    ∃ θ : L₀.Sentence,
      ({φ} ⊨ᵇ (lhomToExt L₀ F₁ R₁).onSentence θ) ∧
      ({(lhomToExt L₀ F₂ R₂).onSentence θ} ⊨ᵇ ψ) := by
  classical
  by_contra h_no
  push Not at h_no
  let toExt₁ := lhomToExt L₀ F₁ R₁
  let toExt₂ := lhomToExt L₀ F₂ R₂
  let extL := lhomExtLeft L₀ F₁ R₁ F₂ R₂
  let extR := lhomExtRight L₀ F₁ R₁ F₂ R₂
  let T_cons : L₀.Theory := {θ | ({φ} ⊨ᵇ toExt₁.onSentence θ)}
  let T₂ : (extendLanguage L₀ F₂ R₂).Theory := insert ψ.not (toExt₂.onTheory T_cons)
  have hT₂_sat : T₂.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro S hS
    by_contra hS_unsat
    let S₀ : Finset L₀.Sentence :=
      (S.erase ψ.not).image (fun χ => if h : ∃ θ ∈ T_cons, toExt₂.onSentence θ = χ then Classical.choose h else ⊤)
    have hS₀_cons : ∀ θ ∈ S₀, θ ∈ T_cons := by
      intro θ hθ
      simp only [S₀, Finset.mem_image, Finset.mem_erase] at hθ
      obtain ⟨χ, ⟨hχ_ne, hχ_mem⟩, rfl⟩ := hθ
      have hχ_in := hS hχ_mem
      rcases hχ_in with rfl | ⟨θ', hθ', rfl⟩
      · exact (hχ_ne rfl).elim
      · have hex : ∃ θ ∈ T_cons, toExt₂.onSentence θ = toExt₂.onSentence θ' := ⟨θ', hθ', rfl⟩
        simp only [hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).1
    let θ_conj : L₀.Sentence := S₀.toList.foldr (· ⊓ ·) ⊤
    have h_phi_theta : ({φ} ⊨ᵇ toExt₁.onSentence θ_conj) := by
      intro M v xs
      have hM_φ : M ⊨ φ := Theory.realize_sentence_of_mem {φ} (Set.mem_singleton φ)
      let _ := toExt₁.reduct M
      have _ : toExt₁.IsExpansionOn M := LHom.isExpansionOn_reduct _ _
      have h_fold : ∀ l : List L₀.Sentence, (∀ α ∈ l, α ∈ T_cons) →
          @Sentence.Realize L₀ M (toExt₁.reduct M) (l.foldr (· ⊓ ·) ⊤) := by
        intro l hl
        induction l with
        | nil => simp [Sentence.Realize]
        | cons a l ih =>
          rw [List.foldr_cons, Sentence.realize_inf]
          have ha : M ⊨ toExt₁.onSentence a := (hl a (by simp)).realize_sentence M
          rw [LHom.realize_onSentence M toExt₁ a] at ha
          exact ⟨ha, ih (fun b hb => hl b (by simp [hb]))⟩
      have h_res := h_fold S₀.toList (fun a ha => hS₀_cons a (Finset.mem_toList.mp ha))
      rw [← LHom.realize_onSentence M toExt₁ θ_conj] at h_res
      rw [Subsingleton.elim v default, Subsingleton.elim xs default]
      exact h_res
    have h_theta_psi : ({toExt₂.onSentence θ_conj} ⊨ᵇ ψ) := by
      rw [Theory.models_iff_not_satisfiable]
      intro ⟨M⟩
      have hM_θ : M ⊨ toExt₂.onSentence θ_conj :=
        M.is_model.realize_of_mem _ (Set.mem_insert _ _)
      have hM_ψ : M ⊨ ψ.not :=
        M.is_model.realize_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      let _ := toExt₂.reduct M
      have _ : toExt₂.IsExpansionOn M := LHom.isExpansionOn_reduct _ _
      rw [LHom.realize_onSentence M toExt₂ θ_conj] at hM_θ
      have h_unfold : ∀ l : List L₀.Sentence,
          @Sentence.Realize L₀ M (toExt₂.reduct M) (l.foldr (· ⊓ ·) ⊤) →
          ∀ α ∈ l, M ⊨ toExt₂.onSentence α := by
        intro l hl α hα
        induction l with
        | nil => simp at hα
        | cons a l ih =>
          rw [List.foldr_cons, Sentence.realize_inf] at hl
          rcases List.mem_cons.mp hα with rfl | hα
          · exact (LHom.realize_onSentence M toExt₂ α).mpr hl.1
          · exact ih hl.2 hα
      have hM_S : M ⊨ (S : (extendLanguage L₀ F₂ R₂).Theory) := by
        refine ⟨fun χ hχ => ?_⟩
        by_cases h_eq : χ = ψ.not
        · subst h_eq; exact hM_ψ
        · rcases hS hχ with rfl | ⟨θ', hθ', rfl⟩
          · exact (h_eq rfl).elim
          · have hex : ∃ θ ∈ T_cons, toExt₂.onSentence θ = toExt₂.onSentence θ' := ⟨θ', hθ', rfl⟩
            let θ_ch := Classical.choose hex
            have h_mem_S₀ : θ_ch ∈ S₀ := by
              simp only [S₀, Finset.mem_image, Finset.mem_erase]
              exact ⟨toExt₂.onSentence θ', ⟨h_eq, hχ⟩, by simp only [hex, ↓reduceDIte]; rfl⟩
            have h_eq_ch : toExt₂.onSentence θ_ch = toExt₂.onSentence θ' := (Classical.choose_spec hex).2
            rw [← h_eq_ch]
            exact h_unfold S₀.toList hM_θ θ_ch (Finset.mem_toList.mpr h_mem_S₀)
      exact hS_unsat (Theory.Model.isSatisfiable M)
    exact h_no θ_conj h_phi_theta h_theta_psi
  obtain ⟨M₂⟩ := hT₂_sat
  let _ := toExt₂.reduct M₂
  have _ : toExt₂.IsExpansionOn M₂ := LHom.isExpansionOn_reduct _ _
  let T₀ : L₀.Theory := L₀.completeTheory M₂
  have hT₀_complete : T₀.IsComplete := Language.completeTheory.isComplete L₀ M₂
  let T₁ : (extendLanguage L₀ F₁ R₁).Theory := insert φ (toExt₁.onTheory T₀)
  have hT₁_sat : T₁.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro S hS
    by_contra hS_unsat
    let S₀ : Finset L₀.Sentence :=
      (S.erase φ).image (fun χ => if h : ∃ θ ∈ T₀, toExt₁.onSentence θ = χ then Classical.choose h else ⊤)
    have hS₀_T₀ : ∀ θ ∈ S₀, θ ∈ T₀ := by
      intro θ hθ
      simp only [S₀, Finset.mem_image, Finset.mem_erase] at hθ
      obtain ⟨χ, ⟨hχ_ne, hχ_mem⟩, rfl⟩ := hθ
      rcases hS hχ_mem with rfl | ⟨θ', hθ', rfl⟩
      · exact (hχ_ne rfl).elim
      · have hex : ∃ θ ∈ T₀, toExt₁.onSentence θ = toExt₁.onSentence θ' := ⟨θ', hθ', rfl⟩
        simp only [hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).1
    let θ_conj : L₀.Sentence := S₀.toList.foldr (· ⊓ ·) ⊤
    have h_not_in : θ_conj.not ∈ T_cons := by
      intro M v xs
      have hM_φ : M ⊨ φ := Theory.realize_sentence_of_mem {φ} (Set.mem_singleton φ)
      let _ := toExt₁.reduct M
      have _ : toExt₁.IsExpansionOn M := LHom.isExpansionOn_reduct _ _
      have h_res : @Sentence.Realize L₀ M (toExt₁.reduct M) θ_conj.not := by
        rw [Sentence.realize_not]
        intro hM_θ
        have h_unfold : ∀ l : List L₀.Sentence,
            @Sentence.Realize L₀ M (toExt₁.reduct M) (l.foldr (· ⊓ ·) ⊤) →
            ∀ α ∈ l, M ⊨ toExt₁.onSentence α := by
          intro l hl α hα
          induction l with
          | nil => simp at hα
          | cons a l ih =>
            rw [List.foldr_cons, Sentence.realize_inf] at hl
            rcases List.mem_cons.mp hα with rfl | hα
            · exact (LHom.realize_onSentence M toExt₁ α).mpr hl.1
            · exact ih hl.2 hα
        have hM_S : M ⊨ (S : (extendLanguage L₀ F₁ R₁).Theory) := by
          refine ⟨fun χ hχ => ?_⟩
          by_cases h_eq : χ = φ
          · subst h_eq; exact hM_φ
          · rcases hS hχ with rfl | ⟨θ', hθ', rfl⟩
            · exact (h_eq rfl).elim
            · have hex : ∃ θ ∈ T₀, toExt₁.onSentence θ = toExt₁.onSentence θ' := ⟨θ', hθ', rfl⟩
              let θ_ch := Classical.choose hex
              have h_mem_S₀ : θ_ch ∈ S₀ := by
                simp only [S₀, Finset.mem_image, Finset.mem_erase]
                exact ⟨toExt₁.onSentence θ', ⟨h_eq, hχ⟩, by simp only [hex, ↓reduceDIte]; rfl⟩
              have h_eq_ch : toExt₁.onSentence θ_ch = toExt₁.onSentence θ' := (Classical.choose_spec hex).2
              rw [← h_eq_ch]
              exact h_unfold S₀.toList hM_θ θ_ch (Finset.mem_toList.mpr h_mem_S₀)
        exact hS_unsat (Theory.Model.isSatisfiable M)
      rw [← LHom.realize_onSentence M toExt₁ θ_conj.not] at h_res
      rw [Subsingleton.elim v default, Subsingleton.elim xs default]
      exact h_res
    have hM₂_not : M₂ ⊨ toExt₂.onSentence θ_conj.not :=
      Theory.realize_sentence_of_mem T₂ (Set.mem_insert_of_mem _ ⟨θ_conj.not, h_not_in, rfl⟩)
    have hM₂_θ : @Sentence.Realize L₀ M₂ (toExt₂.reduct M₂) θ_conj := by
      have h_fold : ∀ l : List L₀.Sentence, (∀ α ∈ l, α ∈ T₀) →
          @Sentence.Realize L₀ M₂ (toExt₂.reduct M₂) (l.foldr (· ⊓ ·) ⊤) := by
        intro l hl
        induction l with
        | nil => simp [Sentence.Realize]
        | cons a l ih =>
          rw [List.foldr_cons, Sentence.realize_inf]
          exact ⟨hl a (by simp), ih (fun b hb => hl b (by simp [hb]))⟩
      exact h_fold S₀.toList (fun a ha => hS₀_T₀ a (Finset.mem_toList.mp ha))
    rw [LHom.realize_onSentence M₂ toExt₂ θ_conj.not, Sentence.realize_not] at hM₂_not
    exact hM₂_not hM₂_θ
  let T₂' : (extendLanguage L₀ F₂ R₂).Theory := insert ψ.not (toExt₂.onTheory T₀)
  have hT₂'_sat : T₂'.IsSatisfiable := by
    have : M₂ ⊨ T₂' := by
      refine ⟨fun χ hχ => ?_⟩
      rcases hχ with rfl | ⟨θ, hθ, rfl⟩
      · exact Theory.realize_sentence_of_mem T₂ (Set.mem_insert _ _)
      · have h1 : @Sentence.Realize L₀ M₂ (toExt₂.reduct M₂) θ := hθ
        exact (LHom.realize_onSentence (M := M₂) toExt₂ θ).mpr h1
    exact Theory.Model.isSatisfiable M₂
  have h_joint := robinson_joint_consistency hT₁_sat hT₂'_sat T₀ hT₀_complete
    (Set.subset_insert _ _) (Set.subset_insert _ _)
  obtain ⟨M⟩ := h_joint
  have hM_φ : M ⊨ extL.onSentence φ :=
    M.is_model.realize_of_mem _ (Set.mem_union_left _ ⟨φ, Set.mem_insert _ _, rfl⟩)
  have hM_not_ψ : M ⊨ extR.onSentence ψ.not :=
    M.is_model.realize_of_mem _ (Set.mem_union_right _ ⟨ψ.not, Set.mem_insert _ _, rfl⟩)
  have _ : M ⊨ ({extL.onSentence φ} :
      (extendLanguage L₀ (fun n => F₁ n ⊕ F₂ n) (fun n => R₁ n ⊕ R₂ n)).Theory) :=
    Theory.Model.mk (fun χ hχ => (Set.mem_singleton_iff.mp hχ) ▸ hM_φ)
  let _ := extR.reduct M
  have hM_ψ : M ⊨ extR.onSentence ψ := Theory.ModelsBoundedFormula.realize_sentence h_ent M
  have _ : extR.IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  rw [LHom.realize_onSentence M extR ψ.not, Sentence.realize_not] at hM_not_ψ
  exact hM_not_ψ (by rw [← LHom.realize_onSentence M extR ψ]; exact hM_ψ)

end FirstOrder

end

end CraigInterpolation

end

