module

public import Mathlib.ModelTheory.Satisfiability

/-!
# Conservativity Theorem (Extension by Definitions)

This file formalizes the conservativity theorem and eliminability of defined
symbols for extensions by definitions in first-order logic, using Mathlib's
`FirstOrder.Language`.

## Main Results

1. **Extension by a new relation symbol** (`extRel`, `relDefTheory`):
   - `rel_conservative`: `relDefTheory T φ ⊨ᵇ inclRel.onSentence σ ↔ T ⊨ᵇ σ`.
   - `rel_satisfiable_iff`: `Theory.IsSatisfiable (relDefTheory T φ) ↔ Theory.IsSatisfiable T`.
   - `rel_eliminable`: every formula in the extended language is semantically equivalent
     over `relDefTheory T φ` to a formula in `L`.

2. **Extension by a new function symbol** (`extFunc`, `funcDefTheory`):
   - Under `∀ (M : T.ModelType) (xs : Fin k → M), ∃! y : M, φ.Realize Empty.elim (Fin.snoc xs y)`:
   - `func_conservative`: `funcDefTheory T φ ⊨ᵇ inclFunc.onSentence σ ↔ T ⊨ᵇ σ`.
   - `func_satisfiable_iff`: `Theory.IsSatisfiable (funcDefTheory T φ) ↔ Theory.IsSatisfiable T`.
   - `func_eliminable`: every formula in the extended language is semantically equivalent
     over `funcDefTheory T φ` to a formula in `L`.
-/

public section

namespace ConservativityTheorem

open FirstOrder Language

universe u v w

section Helpers

/-- Existentially quantify the last `k` bound variables of a bounded formula. -/
@[expose] def exN {L : Language.{u, v}} {α : Type*} :
    ∀ (k : ℕ) {n : ℕ}, L.BoundedFormula α (n + k) → L.BoundedFormula α n
  | 0, _, φ => φ
  | k + 1, _, φ => exN k φ.ex

private lemma append_snoc {M : Type*} {n k : ℕ} (xs : Fin n → M) (ys : Fin k → M) (y : M) :
    Fin.snoc (Fin.append xs ys) y = Fin.append xs (Fin.snoc ys y) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    have hlast : (Fin.last (n.add k) : Fin (n.add k + 1)) = Fin.natAdd n (Fin.last k) := by
      ext; simp
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · intro j
    rw [Fin.snoc_castSucc]
    revert j
    refine Fin.addCases (fun a => ?_) (fun b => ?_)
    · rw [Fin.append_left]
      have hcast : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := by ext; rfl
      rw [hcast, Fin.append_left]
    · rw [Fin.append_right]
      have hnat : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := by ext; rfl
      rw [hnat, Fin.append_right, Fin.snoc_castSucc]

theorem realize_exN {L : Language.{u, v}} {α : Type*} {M : Type*} [L.Structure M]
    (k : ℕ) {n : ℕ} (φ : L.BoundedFormula α (n + k)) (v : α → M) (xs : Fin n → M) :
    (exN k φ).Realize v xs ↔ ∃ ys : Fin k → M, φ.Realize v (Fin.append xs ys) := by
  induction k generalizing n with
  | zero =>
    simp only [exN]
    have heq_app : ∀ (ys : Fin 0 → M), Fin.append xs ys = xs := by
      intro ys
      ext i
      let j : Fin n := ⟨i.1, by omega⟩
      have hi : i = Fin.castAdd 0 j := by ext; rfl
      rw [hi, Fin.append_left]
      rfl
    constructor
    · intro h
      refine ⟨finZeroElim, ?_⟩
      rwa [heq_app]
    · rintro ⟨ys, h⟩
      rwa [heq_app] at h
  | succ k ih =>
    simp only [exN, ih]
    constructor
    · rintro ⟨ys, h⟩
      rw [BoundedFormula.realize_ex] at h
      rcases h with ⟨y, hy⟩
      refine ⟨Fin.snoc ys y, ?_⟩
      rw [← append_snoc]
      exact hy
    · rintro ⟨ys, h⟩
      refine ⟨Fin.init ys, ?_⟩
      rw [BoundedFormula.realize_ex]
      refine ⟨ys (Fin.last k), ?_⟩
      rw [append_snoc, Fin.snoc_init_self]
      exact h

end Helpers

section RelationExtension

/-- Language `L` extended by a single `k`-ary relation symbol. -/
@[expose] def extRel (L : Language.{u, v}) (k : ℕ) : Language.{u, v} where
  Functions := L.Functions
  Relations n := L.Relations n ⊕ PLift (n = k)

/-- The canonical inclusion `L →ᴸ extRel L k`. -/
@[expose] def inclRel (L : Language.{u, v}) (k : ℕ) : L →ᴸ extRel L k where
  onFunction := fun {_} => id
  onRelation := fun {_} => Sum.inl

/-- The new `k`-ary relation symbol in `extRel L k`. -/
@[expose] def newRel (L : Language.{u, v}) (k : ℕ) : (extRel L k).Relations k :=
  Sum.inr ⟨rfl⟩

/-- The defining axiom `∀ x_0 ... x_{k-1}, R(x_0, ..., x_{k-1}) ↔ φ(x_0, ..., x_{k-1})`. -/
@[expose] def relDefAxiom {L : Language.{u, v}} {k : ℕ} (φ : L.BoundedFormula Empty k) :
    (extRel L k).Sentence :=
  (((newRel L k).boundedFormula (fun i => Term.var (Sum.inr i))).iff
    ((inclRel L k).onBoundedFormula φ)).alls

/-- The theory `T` together with the defining axiom for `newRel L k`. -/
@[expose] def relDefTheory {L : Language.{u, v}} {k : ℕ} (T : L.Theory)
    (φ : L.BoundedFormula Empty k) : (extRel L k).Theory :=
  (inclRel L k).onTheory T ∪ {relDefAxiom φ}

/-- Any `L`-structure `M` expands canonically to an `extRel L k`-structure
interpreting `newRel` by `φ`. -/
@[expose, instance_reducible] def relExpansionStruct {L : Language.{u, v}} {k : ℕ}
    (φ : L.BoundedFormula Empty k) (M : Type*) [inst : L.Structure M] :
    (extRel L k).Structure M where
  funMap := fun f xs => @Structure.funMap L M inst _ f xs
  RelMap := fun {_} R xs => match R with
    | Sum.inl r => @Structure.RelMap L M inst _ r xs
    | Sum.inr ⟨hn⟩ => φ.Realize Empty.elim (xs ∘ Fin.cast hn.symm)

lemma relExpansionStruct_isExpansion {L : Language.{u, v}} {k : ℕ}
    (φ : L.BoundedFormula Empty k) (M : Type*) [L.Structure M] :
    @LHom.IsExpansionOn L (extRel L k) (inclRel L k) M _ (relExpansionStruct φ M) := by
  let : (extRel L k).Structure M := relExpansionStruct φ M
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every model `M` of `T` expands to a model of `relDefTheory T φ`. -/
theorem relExpansion_models {L : Language.{u, v}} {k : ℕ} {T : L.Theory}
    (φ : L.BoundedFormula Empty k) (M : Type*) [L.Structure M] [M ⊨ T] :
    @Theory.Model (extRel L k) M (relExpansionStruct φ M) (relDefTheory T φ) := by
  let : (extRel L k).Structure M := relExpansionStruct φ M
  have : (inclRel L k).IsExpansionOn M := relExpansionStruct_isExpansion φ M
  constructor
  intro ψ hψ
  rcases hψ with ⟨ψ₀, hψ₀, rfl⟩ | hψ_eq
  · change ((inclRel L k).onBoundedFormula ψ₀).Realize default default
    rw [LHom.realize_onBoundedFormula]
    exact Theory.realize_sentence_of_mem T hψ₀
  · rw [Set.mem_singleton_iff.mp hψ_eq]
    change Formula.Realize (((newRel L k).boundedFormula (fun i => Term.var (Sum.inr i))).iff
      ((inclRel L k).onBoundedFormula φ)).alls default
    rw [BoundedFormula.realize_alls]
    intro xs
    simp only [BoundedFormula.realize_iff, Relations.boundedFormula,
      LHom.realize_onBoundedFormula]
    change φ.Realize Empty.elim (xs ∘ Fin.cast rfl) ↔ φ.Realize default xs
    have h1 : (Empty.elim : Empty → M) = default := funext fun x => Empty.elim x
    have h2 : xs ∘ Fin.cast rfl = xs := rfl
    rw [h1, h2]

/-- **Conservativity Theorem (Relation Extension)**: An `L`-sentence `σ` holds in all
models of `relDefTheory T φ` if and only if it holds in all models of `T`. -/
theorem rel_conservative {L : Language.{u, v}} {k : ℕ} (T : L.Theory)
    (φ : L.BoundedFormula Empty k) (σ : L.Sentence) :
    (relDefTheory T φ ⊨ᵇ (inclRel L k).onSentence σ) ↔ (T ⊨ᵇ σ) := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  constructor
  · intro h M
    let : (extRel L k).Structure M := relExpansionStruct φ M
    have : (inclRel L k).IsExpansionOn M := relExpansionStruct_isExpansion φ M
    have : M ⊨ relDefTheory T φ := relExpansion_models φ M
    have hsat := h { Carrier := M, is_model := inferInstance }
    change ((inclRel L k).onBoundedFormula σ).Realize default default at hsat
    rw [LHom.realize_onBoundedFormula] at hsat
    exact hsat
  · intro h M
    let : L.Structure M := (inclRel L k).reduct M
    have : (inclRel L k).IsExpansionOn M := LHom.isExpansionOn_reduct (inclRel L k) M
    have : M ⊨ T := by
      constructor
      intro ψ hψ
      have hmem : (inclRel L k).onSentence ψ ∈ relDefTheory T φ :=
        Set.mem_union_left _ ⟨ψ, hψ, rfl⟩
      have hsat := Theory.realize_sentence_of_mem (relDefTheory T φ) hmem (M := M)
      change ((inclRel L k).onBoundedFormula ψ).Realize default default at hsat
      rwa [LHom.realize_onBoundedFormula] at hsat
    have hsat := h { Carrier := M, is_model := inferInstance }
    change ((inclRel L k).onBoundedFormula σ).Realize default default
    rwa [LHom.realize_onBoundedFormula]

/-- **Satisfiability Equivalence (Relation Extension)**: `relDefTheory T φ` is
satisfiable if and only if `T` is satisfiable. -/
theorem rel_satisfiable_iff {L : Language.{u, v}} {k : ℕ} (T : L.Theory)
    (φ : L.BoundedFormula Empty k) :
    (relDefTheory T φ).IsSatisfiable ↔ T.IsSatisfiable := by
  constructor
  · rintro ⟨M⟩
    let : L.Structure M := (inclRel L k).reduct M
    have : (inclRel L k).IsExpansionOn M := LHom.isExpansionOn_reduct (inclRel L k) M
    have : M ⊨ T := by
      constructor
      intro ψ hψ
      have hmem : (inclRel L k).onSentence ψ ∈ relDefTheory T φ :=
        Set.mem_union_left _ ⟨ψ, hψ, rfl⟩
      have hsat := Theory.realize_sentence_of_mem (relDefTheory T φ) hmem (M := M)
      change ((inclRel L k).onBoundedFormula ψ).Realize default default at hsat
      rwa [LHom.realize_onBoundedFormula] at hsat
    exact ⟨{ Carrier := M, is_model := inferInstance }⟩
  · rintro ⟨M⟩
    let : (extRel L k).Structure M := relExpansionStruct φ M
    have : M ⊨ relDefTheory T φ := relExpansion_models φ M
    exact ⟨{ Carrier := M, is_model := inferInstance }⟩

/-- Cast a term in `extRel L k` to a term in `L` (since both have the same function symbols). -/
@[expose] def termFromExtRel {L : Language.{u, v}} {k : ℕ} {α : Type*} :
    (extRel L k).Term α → L.Term α
  | Term.var a => Term.var a
  | Term.func f ts => Term.func f (fun i => termFromExtRel (ts i))

theorem realize_termFromExtRel {L : Language.{u, v}} {k : ℕ} {α : Type*}
    {M : Type*} [(extRel L k).Structure M] [L.Structure M]
    [(inclRel L k).IsExpansionOn M] (t : (extRel L k).Term α) (v : α → M) :
    (termFromExtRel t).realize v = t.realize v := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    dsimp [termFromExtRel, Term.realize]
    simp only [ih]
    exact Eq.symm ((inclRel L k).map_onFunction f _)

/-- Eliminate all occurrences of `newRel L k` from an `extRel L k`-formula. -/
@[expose] noncomputable def elimRelFormula {L : Language.{u, v}} {k : ℕ}
    (φ : L.BoundedFormula Empty k) :
    ∀ {α : Type*} {n : ℕ}, (extRel L k).BoundedFormula α n → L.BoundedFormula α n
  | _, _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, _, BoundedFormula.equal t₁ t₂ =>
      BoundedFormula.equal (termFromExtRel t₁) (termFromExtRel t₂)
  | _, _, BoundedFormula.rel (Sum.inl r) ts =>
      BoundedFormula.rel r (fun i => termFromExtRel (ts i))
  | α, n, BoundedFormula.rel (Sum.inr ⟨hm⟩) ts =>
      let ts' : Fin k → L.Term (α ⊕ Fin n) := fun i => termFromExtRel (ts (Fin.cast hm.symm i))
      let conjEq : L.BoundedFormula α (n + k) :=
        BoundedFormula.iInf (fun i : Fin k =>
          (Term.var (Sum.inr (Fin.natAdd n i))).bdEqual ((ts' i).liftAt k n))
      let φ' : L.BoundedFormula α (n + k) := φ.relabel Empty.elim
      exN k (conjEq ⊓ φ')
  | _, _, BoundedFormula.imp ψ₁ ψ₂ =>
      BoundedFormula.imp (elimRelFormula φ ψ₁) (elimRelFormula φ ψ₂)
  | _, _, BoundedFormula.all ψ =>
      BoundedFormula.all (elimRelFormula φ ψ)

/-- **Eliminability of Defined Relation Symbols**: Every `(extRel L k)`-formula is
semantically equivalent over `relDefTheory T φ` to an `L`-formula `elimRelFormula φ ψ`. -/
theorem rel_eliminable {L : Language.{u, v}} {k : ℕ} {T : L.Theory}
    (φ : L.BoundedFormula Empty k) {α : Type*} :
    ∀ {n : ℕ} (ψ : (extRel L k).BoundedFormula α n)
      (M : (relDefTheory T φ).ModelType) (v : α → M) (xs : Fin n → M),
      ψ.Realize v xs ↔
        (letI : L.Structure M := (inclRel L k).reduct M
         (elimRelFormula φ ψ).Realize v xs) := by
  intro n ψ M v xs
  let : L.Structure M := (inclRel L k).reduct M
  have : (inclRel L k).IsExpansionOn M := LHom.isExpansionOn_reduct (inclRel L k) M
  revert xs
  induction ψ with
  | falsum => intro xs; rw [elimRelFormula]; simp only [BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro xs
    rw [elimRelFormula]
    dsimp [BoundedFormula.Realize]
    simp only [realize_termFromExtRel]
  | @rel n' m R ts =>
    intro xs
    rcases R with r | ⟨hm⟩
    · rw [elimRelFormula]
      dsimp [BoundedFormula.Realize]
      simp only [realize_termFromExtRel]
      rw [← (inclRel L k).map_onRelation r]
      rfl
    · revert ts
      rcases hm with ⟨hm⟩
      subst hm
      intro ts
      have hax : M ⊨ relDefAxiom φ :=
        Theory.realize_sentence_of_mem (relDefTheory T φ) (Set.mem_union_right _ rfl)
      change Formula.Realize (((newRel L m).boundedFormula (fun i => Term.var (Sum.inr i))).iff
        ((inclRel L m).onBoundedFormula φ)).alls default at hax
      rw [BoundedFormula.realize_alls] at hax
      have hspec := hax (fun i => (ts i).realize (Sum.elim v xs))
      simp only [BoundedFormula.realize_iff, Relations.boundedFormula,
        LHom.realize_onBoundedFormula] at hspec
      dsimp [BoundedFormula.Realize]
      dsimp [newRel, BoundedFormula.Realize] at hspec
      rw [hspec]
      simp only [elimRelFormula, realize_exN, BoundedFormula.realize_inf,
        BoundedFormula.realize_iInf, BoundedFormula.realize_bdEqual, Term.realize_var,
        BoundedFormula.realize_relabel]
      have heq_nat : ∀ (ys : Fin m → M), Fin.append xs ys ∘ Fin.natAdd n' = ys := by
        intro ys; ext i; rw [Function.comp_apply, Fin.append_right]
      have h_ts : ∀ (ys : Fin m → M) (i : Fin m),
          ((termFromExtRel (ts (Fin.cast rfl i))).liftAt m n').realize (Sum.elim v (Fin.append xs ys)) =
            (ts i).realize (Sum.elim v xs) := by
        intro ys i
        rw [Term.realize_liftAt, realize_termFromExtRel]
        congr 1
        ext j
        rcases j with a | j
        · rfl
        · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, j.isLt, ↓reduceIte]
          rw [Fin.append_left]
      constructor
      · intro hφ
        refine ⟨fun i => (ts i).realize (Sum.elim v xs), ?_, ?_⟩
        · intro i
          simp only [Sum.elim_inr, Fin.append_right, h_ts]
        · convert hφ using 2
          exact congrFun (heq_nat _) _
      · rintro ⟨ys, hys, hφ⟩
        have hyeq : ys = fun i => (ts i).realize (Sum.elim v xs) := by
          ext i
          have hi := hys i
          simp only [Sum.elim_inr, Fin.append_right, h_ts] at hi
          exact hi
        rw [← hyeq]
        convert hφ using 2
        exact (heq_nat ys).symm
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro xs
    simp only [elimRelFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | all ψ ih =>
    intro xs
    simp only [elimRelFormula, BoundedFormula.realize_all]
    exact forall_congr' fun x => ih (Fin.snoc xs x)

end RelationExtension

section FunctionExtension

/-- Language `L` extended by a single `k`-ary function symbol. -/
@[expose] def extFunc (L : Language.{u, v}) (k : ℕ) : Language.{u, v} where
  Functions n := L.Functions n ⊕ PLift (n = k)
  Relations := L.Relations

/-- The canonical inclusion `L →ᴸ extFunc L k`. -/
@[expose] def inclFunc (L : Language.{u, v}) (k : ℕ) : L →ᴸ extFunc L k where
  onFunction := fun {_} => Sum.inl
  onRelation := fun {_} => id

/-- The new `k`-ary function symbol in `extFunc L k`. -/
@[expose] def newFunc (L : Language.{u, v}) (k : ℕ) : (extFunc L k).Functions k :=
  Sum.inr ⟨rfl⟩

/-- The defining axiom `∀ x_0 ... x_{k-1}, ∃ y, y = newFunc(x) ∧ φ(x, y)`. -/
@[expose] def funcDefAxiom {L : Language.{u, v}} {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) :
    (extFunc L k).Sentence :=
  let f_lift : (extFunc L k).BoundedFormula Empty k :=
    (Term.bdEqual (Term.var (Sum.inr (Fin.last k)))
      (Term.func (newFunc L k) (fun i => Term.var (Sum.inr (Fin.castSucc i)))))
    ⊓ ((inclFunc L k).onBoundedFormula φ)
    |> BoundedFormula.ex
  f_lift.alls

/-- Simpler equivalent defining axiom: `∀ x_0 ... x_{k-1}, φ(x, newFunc(x))`. -/
lemma funcDefAxiom_realize_iff {L : Language.{u, v}} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (M : Type*) [(extFunc L k).Structure M]
    [L.Structure M] [(inclFunc L k).IsExpansionOn M] :
    M ⊨ funcDefAxiom φ ↔
      ∀ xs : Fin k → M,
        φ.Realize Empty.elim (Fin.snoc xs (Structure.funMap (newFunc L k) xs)) := by
  change Formula.Realize ((((Term.bdEqual (Term.var (Sum.inr (Fin.last k)))
      (Term.func (newFunc L k) (fun i => Term.var (Sum.inr (Fin.castSucc i)))))
    ⊓ ((inclFunc L k).onBoundedFormula φ)).ex).alls) default ↔ _
  simp only [BoundedFormula.realize_alls, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Term.realize_var,
    Term.realize_func, LHom.realize_onBoundedFormula]
  constructor
  · intro h xs
    rcases h xs with ⟨y, hy, hφ⟩
    have hy_eq : y = Structure.funMap (newFunc L k) xs := by
      simpa [Fin.snoc] using hy
    rw [← hy_eq]
    convert hφ using 2
  · intro h xs
    refine ⟨Structure.funMap (newFunc L k) xs, ?_, ?_⟩
    · simp [Fin.snoc]
    · convert h xs using 2

/-- The theory `T` together with the defining axiom for `newFunc L k`. -/
@[expose] def funcDefTheory {L : Language.{u, v}} {k : ℕ} (T : L.Theory)
    (φ : L.BoundedFormula Empty (k + 1)) : (extFunc L k).Theory :=
  (inclFunc L k).onTheory T ∪ {funcDefAxiom φ}

/-- Unique existence condition for `φ(x_0, ..., x_{k-1}, y)` over `T`. -/
@[expose] def ExistsUniqueDef {L : Language.{u, v}} {k : ℕ} (T : L.Theory)
    (φ : L.BoundedFormula Empty (k + 1)) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (xs : Fin k → M),
    ∃! y : M, φ.Realize Empty.elim (Fin.snoc xs y)

/-- Any model `M` of `T` expands to an `extFunc L k`-structure interpreting `newFunc`
as the unique witness of `φ`. -/
@[expose, instance_reducible] noncomputable def funcExpansionStruct {L : Language.{u, v}}
    {k : ℕ} {T : L.Theory} {φ : L.BoundedFormula Empty (k + 1)} (huniq : ExistsUniqueDef T φ)
    (M : Type (max u v)) [inst : L.Structure M] [M ⊨ T] : (extFunc L k).Structure M where
  funMap := fun {n} f xs => match f with
    | Sum.inl f₀ => @Structure.funMap L M inst _ f₀ xs
    | Sum.inr ⟨hn⟩ => by
        subst hn
        exact Classical.choose (huniq M xs).exists
  RelMap := fun R xs => @Structure.RelMap L M inst _ R xs

lemma funcExpansionStruct_isExpansion {L : Language.{u, v}} {k : ℕ} {T : L.Theory}
    {φ : L.BoundedFormula Empty (k + 1)} (huniq : ExistsUniqueDef T φ)
    (M : Type (max u v)) [L.Structure M] [M ⊨ T] :
    @LHom.IsExpansionOn L (extFunc L k) (inclFunc L k) M _ (funcExpansionStruct huniq M) := by
  let : (extFunc L k).Structure M := funcExpansionStruct huniq M
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem funcExpansion_models {L : Language.{u, v}} {k : ℕ} {T : L.Theory}
    {φ : L.BoundedFormula Empty (k + 1)} (huniq : ExistsUniqueDef T φ)
    (M : Type (max u v)) [L.Structure M] [M ⊨ T] :
    @Theory.Model (extFunc L k) M (funcExpansionStruct huniq M) (funcDefTheory T φ) := by
  let : (extFunc L k).Structure M := funcExpansionStruct huniq M
  have : (inclFunc L k).IsExpansionOn M := funcExpansionStruct_isExpansion huniq M
  constructor
  intro ψ hψ
  rcases hψ with ⟨ψ₀, hψ₀, rfl⟩ | hψ_eq
  · change ((inclFunc L k).onBoundedFormula ψ₀).Realize default default
    rw [LHom.realize_onBoundedFormula]
    exact Theory.realize_sentence_of_mem T hψ₀
  · rw [Set.mem_singleton_iff.mp hψ_eq]
    rw [funcDefAxiom_realize_iff]
    intro xs
    exact Classical.choose_spec (huniq M xs).exists

/-- **Conservativity Theorem (Function Extension)**: If `T` proves unique existence for `φ`,
then an `L`-sentence `σ` holds in all models of `funcDefTheory T φ` if and only if it
holds in all models of `T`. -/
theorem func_conservative {L : Language.{u, v}} {k : ℕ} (T : L.Theory)
    (φ : L.BoundedFormula Empty (k + 1)) (huniq : ExistsUniqueDef T φ) (σ : L.Sentence) :
    (funcDefTheory T φ ⊨ᵇ (inclFunc L k).onSentence σ) ↔ (T ⊨ᵇ σ) := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  constructor
  · intro h M
    let : (extFunc L k).Structure M := funcExpansionStruct huniq M
    have : (inclFunc L k).IsExpansionOn M := funcExpansionStruct_isExpansion huniq M
    have : M ⊨ funcDefTheory T φ := funcExpansion_models huniq M
    have hsat := h { Carrier := M, is_model := inferInstance }
    change ((inclFunc L k).onBoundedFormula σ).Realize default default at hsat
    rwa [LHom.realize_onBoundedFormula] at hsat
  · intro h M
    let : L.Structure M := (inclFunc L k).reduct M
    have : (inclFunc L k).IsExpansionOn M := LHom.isExpansionOn_reduct (inclFunc L k) M
    have : M ⊨ T := by
      constructor
      intro ψ hψ
      have hmem : (inclFunc L k).onSentence ψ ∈ funcDefTheory T φ :=
        Set.mem_union_left _ ⟨ψ, hψ, rfl⟩
      have hsat := Theory.realize_sentence_of_mem (funcDefTheory T φ) hmem (M := M)
      change ((inclFunc L k).onBoundedFormula ψ).Realize default default at hsat
      rwa [LHom.realize_onBoundedFormula] at hsat
    have hsat := h { Carrier := M, is_model := inferInstance }
    change ((inclFunc L k).onBoundedFormula σ).Realize default default
    rwa [LHom.realize_onBoundedFormula]

/-- **Satisfiability Equivalence (Function Extension)**: If `T` proves unique existence
for `φ`, then `funcDefTheory T φ` is satisfiable if and only if `T` is satisfiable. -/
theorem func_satisfiable_iff {L : Language.{u, v}} {k : ℕ} (T : L.Theory)
    (φ : L.BoundedFormula Empty (k + 1)) (huniq : ExistsUniqueDef T φ) :
    (funcDefTheory T φ).IsSatisfiable ↔ T.IsSatisfiable := by
  constructor
  · rintro ⟨M⟩
    let : L.Structure M := (inclFunc L k).reduct M
    have : (inclFunc L k).IsExpansionOn M := LHom.isExpansionOn_reduct (inclFunc L k) M
    have : M ⊨ T := by
      constructor
      intro ψ hψ
      have hmem : (inclFunc L k).onSentence ψ ∈ funcDefTheory T φ :=
        Set.mem_union_left _ ⟨ψ, hψ, rfl⟩
      have hsat := Theory.realize_sentence_of_mem (funcDefTheory T φ) hmem (M := M)
      change ((inclFunc L k).onBoundedFormula ψ).Realize default default at hsat
      rwa [LHom.realize_onBoundedFormula] at hsat
    exact ⟨{ Carrier := M, is_model := inferInstance }⟩
  · rintro ⟨M⟩
    let : (extFunc L k).Structure M := funcExpansionStruct huniq M
    have : M ⊨ funcDefTheory T φ := funcExpansion_models huniq M
    exact ⟨{ Carrier := M, is_model := inferInstance }⟩

/-- Relabel the `n₁` bound variables of a bounded formula along `g : Fin n₁ → Fin n₂`. -/
@[expose] def mapFin {L : Language.{u, v}} {α : Type*} :
    ∀ {n₁ n₂ : ℕ}, (Fin n₁ → Fin n₂) → L.BoundedFormula α n₁ → L.BoundedFormula α n₂
  | _, _, _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, _, g, BoundedFormula.equal t₁ t₂ =>
      BoundedFormula.equal (t₁.relabel (Sum.map id g)) (t₂.relabel (Sum.map id g))
  | _, _, g, BoundedFormula.rel R ts =>
      BoundedFormula.rel R (fun i => (ts i).relabel (Sum.map id g))
  | _, _, g, BoundedFormula.imp φ₁ φ₂ =>
      BoundedFormula.imp (mapFin g φ₁) (mapFin g φ₂)
  | _, n₂, g, BoundedFormula.all φ =>
      BoundedFormula.all (mapFin (Fin.snoc (Fin.castSucc ∘ g) (Fin.last n₂)) φ)

private lemma realize_term_mapFin {L : Language.{u, v}} {α M : Type*} [L.Structure M]
    {n₁ n₂ : ℕ} (g : Fin n₁ → Fin n₂) (t : L.Term (α ⊕ Fin n₁)) (v : α → M) (xs : Fin n₂ → M) :
    (t.relabel (Sum.map id g)).realize (Sum.elim v xs) = t.realize (Sum.elim v (xs ∘ g)) := by
  rw [Term.realize_relabel]
  congr 1
  ext j
  cases j <;> rfl

theorem realize_mapFin {L : Language.{u, v}} {α : Type*} {M : Type*} [L.Structure M]
    {n₁ n₂ : ℕ} (g : Fin n₁ → Fin n₂) (φ : L.BoundedFormula α n₁)
    (v : α → M) (xs : Fin n₂ → M) :
    (mapFin g φ).Realize v xs ↔ φ.Realize v (xs ∘ g) := by
  induction φ generalizing n₂ with
  | falsum => rfl
  | equal t₁ t₂ =>
    dsimp [mapFin, BoundedFormula.Realize]
    simp only [realize_term_mapFin]
  | rel R ts =>
    dsimp [mapFin, BoundedFormula.Realize]
    simp only [realize_term_mapFin]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [mapFin, BoundedFormula.realize_imp, ih₁, ih₂]
  | @all n' φ ih =>
    simp only [mapFin, BoundedFormula.realize_all]
    refine forall_congr' fun x => ?_
    have heq : Fin.snoc xs x ∘ Fin.snoc (Fin.castSucc ∘ g) (Fin.last n₂) =
        Fin.snoc (xs ∘ g) x := by
      ext j
      refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc]
    rw [ih _ (Fin.snoc xs x), heq]

/-- For a term `t` in `extFunc L k`, construct an `L`-formula `elimFuncTerm φ t` in
`n + 1` bound variables expressing `y = t`, where `y` is the last bound variable (`Fin.last n`). -/
@[expose] noncomputable def elimFuncTerm {L : Language.{u, v}} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) {α : Type*} {n : ℕ} :
    (extFunc L k).Term (α ⊕ Fin n) → L.BoundedFormula α (n + 1)
  | Term.var v =>
      let v' : α ⊕ Fin (n + 1) := match v with
        | Sum.inl a => Sum.inl a
        | Sum.inr i => Sum.inr (Fin.castSucc i)
      Term.bdEqual (Term.var (Sum.inr (Fin.last n))) (Term.var v')
  | @Term.func _ _ m (Sum.inl f) ts =>
      let embed (i : Fin m) : Fin (n + 1) → Fin (n + 1 + m) := fun j =>
        if h : (j : ℕ) < n then Fin.castAdd m j
        else Fin.natAdd (n + 1) i
      let conjArgs : L.BoundedFormula α (n + 1 + m) :=
        BoundedFormula.iInf (fun i : Fin m => mapFin (embed i) (elimFuncTerm φ (ts i)))
      let eqHead : L.BoundedFormula α (n + 1 + m) :=
        Term.bdEqual (Term.var (Sum.inr (Fin.castAdd m (Fin.last n))))
          (Term.func f (fun i => Term.var (Sum.inr (Fin.natAdd (n + 1) i))))
      exN m (conjArgs ⊓ eqHead)
  | @Term.func _ _ m (Sum.inr ⟨hm⟩) ts =>
      let embed (i : Fin m) : Fin (n + 1) → Fin (n + 1 + m) := fun j =>
        if h : (j : ℕ) < n then Fin.castAdd m j
        else Fin.natAdd (n + 1) i
      let conjArgs : L.BoundedFormula α (n + 1 + m) :=
        BoundedFormula.iInf (fun i : Fin m => mapFin (embed i) (elimFuncTerm φ (ts i)))
      let embedφ : Fin (k + 1) → Fin (n + 1 + m) := fun j =>
        if hj : (j : ℕ) < k then Fin.natAdd (n + 1) ⟨j, by omega⟩
        else Fin.castAdd m (Fin.last n)
      let φ' : L.BoundedFormula α (n + 1 + m) :=
        mapFin (fun j : Fin (0 + (k + 1)) => embedφ (Fin.cast (Nat.zero_add (k + 1)) j))
          (φ.relabel Empty.elim : L.BoundedFormula α (0 + (k + 1)))
      exN m (conjArgs ⊓ φ')

theorem realize_elimFuncTerm {L : Language.{u, v}} {k : ℕ} {T : L.Theory}
    (φ : L.BoundedFormula Empty (k + 1)) (huniq : ExistsUniqueDef T φ) {α : Type*}
    {M : (funcDefTheory T φ).ModelType.{u, v, max u v}} :
    ∀ {n : ℕ} (t : (extFunc L k).Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) (y : M),
      (letI : L.Structure M := (inclFunc L k).reduct M
       (elimFuncTerm φ t).Realize v (Fin.snoc xs y)) ↔
        y = t.realize (Sum.elim v xs) := by
  let : L.Structure M := (inclFunc L k).reduct M
  have : (inclFunc L k).IsExpansionOn M := LHom.isExpansionOn_reduct (inclFunc L k) M
  have hMT : M ⊨ T := by
    constructor
    intro ψ hψ
    have hmem : (inclFunc L k).onSentence ψ ∈ funcDefTheory T φ :=
      Set.mem_union_left _ ⟨ψ, hψ, rfl⟩
    have hsat := Theory.realize_sentence_of_mem (funcDefTheory T φ) hmem (M := M)
    change ((inclFunc L k).onBoundedFormula ψ).Realize default default at hsat
    rwa [LHom.realize_onBoundedFormula] at hsat
  have hax : M ⊨ funcDefAxiom φ :=
    Theory.realize_sentence_of_mem (funcDefTheory T φ) (Set.mem_union_right _ rfl)
  rw [funcDefAxiom_realize_iff] at hax
  intro n t v xs y
  induction t generalizing y with
  | var a =>
    rcases a with a | i
    · simp [elimFuncTerm]
    · simp [elimFuncTerm]
  | @func m f ts ih =>
    rcases f with f | ⟨hm⟩
    · simp only [elimFuncTerm, realize_exN, BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
        realize_mapFin]
      have heq_sub : ∀ (ys : Fin m → M) (i : Fin m),
          (Fin.append (Fin.snoc xs y) ys ∘ fun j : Fin (n + 1) =>
            if h : (j : ℕ) < n then Fin.castAdd m j else Fin.natAdd (n + 1) i) =
            Fin.snoc xs (ys i) := by
        intro ys i
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Function.comp_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          rw [Fin.append_right, Fin.snoc_last]
        · intro j₀
          simp only [Function.comp_apply, Fin.val_castSucc, j₀.isLt, ↓reduceDIte]
          rw [Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc]
      constructor
      · rintro ⟨ys, hys, hy⟩
        have hys' : ∀ i, ys i = (ts i).realize (Sum.elim v xs) := by
          intro i
          have hi := hys i
          rw [heq_sub ys i] at hi
          exact (ih i (ys i)).mp hi
        have hys_fun : ys = fun i => (ts i).realize (Sum.elim v xs) := funext hys'
        have hy' : y = Structure.funMap f ys := by
          simpa [Fin.snoc, Fin.append] using hy
        rw [hy', hys_fun]
        exact (LHom.map_onFunction (inclFunc L k) f _).symm
      · intro hy
        refine ⟨fun i => (ts i).realize (Sum.elim v xs), ?_, ?_⟩
        · intro i
          rw [heq_sub _ i]
          exact (ih i _).mpr rfl
        · have hy' : y = Structure.funMap f (fun i => (ts i).realize (Sum.elim v xs)) := by
            rw [hy]
            exact LHom.map_onFunction (inclFunc L k) f _
          simpa [Fin.snoc, Fin.append] using hy'
    · revert ts ih
      rcases hm with ⟨hm⟩
      subst hm
      intro ts ih
      simp only [elimFuncTerm, realize_exN, BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
        realize_mapFin, BoundedFormula.realize_relabel]
      have heq_sub : ∀ (ys : Fin m → M) (i : Fin m),
          (Fin.append (Fin.snoc xs y) ys ∘ fun j : Fin (n + 1) =>
            if h : (j : ℕ) < n then Fin.castAdd m j else Fin.natAdd (n + 1) i) =
            Fin.snoc xs (ys i) := by
        intro ys i
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Function.comp_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          rw [Fin.append_right, Fin.snoc_last]
        · intro j₀
          simp only [Function.comp_apply, Fin.val_castSucc, j₀.isLt, ↓reduceDIte]
          rw [Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have heq_φ : ∀ (ys : Fin m → M),
          (fun j : Fin (m + 1) =>
            (Fin.append (Fin.snoc xs y) ys)
              (if hj : (j : ℕ) < m then Fin.natAdd (n + 1) ⟨j, by omega⟩
               else Fin.castAdd m (Fin.last n))) = Fin.snoc ys y := by
        intro ys
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.append_left, Fin.snoc_last]
        · intro j₀
          simp only [Fin.val_castSucc, j₀.isLt, ↓reduceDIte, Fin.append_right, Fin.snoc_castSucc,
            Fin.eta]
      constructor
      · rintro ⟨ys, hys, hφ⟩
        have hys' : ∀ i, ys i = (ts i).realize (Sum.elim v xs) := by
          intro i
          have hi := hys i
          rw [heq_sub ys i] at hi
          exact (ih i (ys i)).mp hi
        have hys_fun : ys = fun i => (ts i).realize (Sum.elim v xs) := funext hys'
        have hφ' : φ.Realize Empty.elim (Fin.snoc ys y) := by
          convert hφ using 2
          ext j
          rw [Function.comp_apply, Function.comp_apply]
          have hcast_j : Fin.cast (Nat.zero_add (m + 1)) (Fin.natAdd 0 j) = j := by ext; simp
          have hj := congrFun (heq_φ ys) (Fin.cast (Nat.zero_add (m + 1)) (Fin.natAdd 0 j))
          simpa [hcast_j] using hj.symm
        have huniq_ys := huniq M ys
        have h_ax_ys := hax ys
        exact (huniq_ys.unique hφ' h_ax_ys).trans (by rw [hys_fun]; rfl)
      · intro hy
        refine ⟨fun i => (ts i).realize (Sum.elim v xs), ?_, ?_⟩
        · intro i
          rw [heq_sub _ i]
          exact (ih i _).mpr rfl
        · have h_ax_ts := hax (fun i => (ts i).realize (Sum.elim v xs))
          change y = Structure.funMap (newFunc L m) (fun i => (ts i).realize (Sum.elim v xs)) at hy
          rw [← hy] at h_ax_ts
          convert h_ax_ts using 2
          ext j
          rw [Function.comp_apply, Function.comp_apply]
          have hcast_j : Fin.cast (Nat.zero_add (m + 1)) (Fin.natAdd 0 j) = j := by ext; simp
          simpa [hcast_j] using congrFun (heq_φ (fun i => (ts i).realize (Sum.elim v xs)))
            (Fin.cast (Nat.zero_add (m + 1)) (Fin.natAdd 0 j))

/-- Eliminate all occurrences of `newFunc L k` from an `extFunc L k`-formula. -/
@[expose] noncomputable def elimFuncFormula {L : Language.{u, v}} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) :
    ∀ {α : Type*} {n : ℕ}, (extFunc L k).BoundedFormula α n → L.BoundedFormula α n
  | _, _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, _, BoundedFormula.equal t₁ t₂ =>
      BoundedFormula.ex (elimFuncTerm φ t₁ ⊓ elimFuncTerm φ t₂)
  | α, n, BoundedFormula.rel (l := m) R ts =>
      let embed (i : Fin m) : Fin (n + 1) → Fin (n + m) := fun j =>
        if h : (j : ℕ) < n then Fin.castAdd m ⟨j, h⟩
        else Fin.natAdd n i
      let conjArgs : L.BoundedFormula α (n + m) :=
        BoundedFormula.iInf (fun i : Fin m => mapFin (embed i) (elimFuncTerm φ (ts i)))
      let relHead : L.BoundedFormula α (n + m) :=
        BoundedFormula.rel R (fun i => Term.var (Sum.inr (Fin.natAdd n i)))
      exN m (conjArgs ⊓ relHead)
  | _, _, BoundedFormula.imp ψ₁ ψ₂ =>
      BoundedFormula.imp (elimFuncFormula φ ψ₁) (elimFuncFormula φ ψ₂)
  | _, _, BoundedFormula.all ψ =>
      BoundedFormula.all (elimFuncFormula φ ψ)

/-- **Eliminability of Defined Function Symbols**: If `T` proves unique existence for `φ`,
then every `(extFunc L k)`-formula is semantically equivalent over `funcDefTheory T φ`
to an `L`-formula `elimFuncFormula φ ψ`. -/
theorem func_eliminable {L : Language.{u, v}} {k : ℕ} {T : L.Theory}
    (φ : L.BoundedFormula Empty (k + 1)) (huniq : ExistsUniqueDef T φ) {α : Type*} :
    ∀ {n : ℕ} (ψ : (extFunc L k).BoundedFormula α n)
      (M : (funcDefTheory T φ).ModelType.{u, v, max u v}) (v : α → M) (xs : Fin n → M),
      ψ.Realize v xs ↔
        (letI : L.Structure M := (inclFunc L k).reduct M
         (elimFuncFormula φ ψ).Realize v xs) := by
  intro n ψ M v xs
  let : L.Structure M := (inclFunc L k).reduct M
  have : (inclFunc L k).IsExpansionOn M := LHom.isExpansionOn_reduct (inclFunc L k) M
  revert xs
  induction ψ with
  | falsum => intro xs; rw [elimFuncFormula]; simp only [BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro xs
    simp only [elimFuncFormula, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_elimFuncTerm φ huniq]
    constructor
    · intro h
      exact ⟨t₁.realize (Sum.elim v xs), rfl, h⟩
    · rintro ⟨y, rfl, h2⟩
      exact h2
  | @rel n' m R ts =>
    intro xs
    simp only [elimFuncFormula, realize_exN,
      BoundedFormula.realize_inf, BoundedFormula.realize_iInf, realize_mapFin]
    have heq_sub : ∀ (ys : Fin m → M) (i : Fin m),
        (Fin.append xs ys ∘ fun j : Fin (n' + 1) =>
          if h : (j : ℕ) < n' then Fin.castAdd m ⟨j, h⟩ else Fin.natAdd n' i) =
          Fin.snoc xs (ys i) := by
      intro ys i
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Function.comp_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
        rw [Fin.append_right, Fin.snoc_last]
      · intro j₀
        simp only [Function.comp_apply, Fin.val_castSucc, j₀.isLt, ↓reduceDIte]
        have hcast : (⟨(j₀ : ℕ), j₀.isLt⟩ : Fin n') = j₀ := Fin.eta j₀ j₀.isLt
        rw [hcast, Fin.append_left, Fin.snoc_castSucc]
    constructor
    · intro hR
      dsimp [BoundedFormula.Realize] at hR
      refine ⟨fun i => (ts i).realize (Sum.elim v xs), ?_, ?_⟩
      · intro i
        rw [heq_sub _ i]
        exact (realize_elimFuncTerm φ huniq (ts i) v xs _).mpr rfl
      · dsimp [BoundedFormula.Realize]
        have hmap := (inclFunc L k).map_onRelation R (fun i => (ts i).realize (Sum.elim v xs))
        have hR' : @Structure.RelMap L M ((inclFunc L k).reduct M) m R
            (fun i => (ts i).realize (Sum.elim v xs)) := hmap ▸ hR
        simpa [Fin.append] using hR'
    · rintro ⟨ys, hys, hR⟩
      dsimp [BoundedFormula.Realize] at hR
      have hys' : ∀ i, ys i = (ts i).realize (Sum.elim v xs) := by
        intro i
        have hi := hys i
        rw [heq_sub ys i] at hi
        exact (realize_elimFuncTerm φ huniq (ts i) v xs (ys i)).mp hi
      have hys_fun : ys = fun i => (ts i).realize (Sum.elim v xs) := funext hys'
      have hR' : @Structure.RelMap L M ((inclFunc L k).reduct M) m R ys := by
        simpa [Fin.append] using hR
      rw [hys_fun] at hR'
      dsimp [BoundedFormula.Realize]
      have hmap := (inclFunc L k).map_onRelation R (fun i => (ts i).realize (Sum.elim v xs))
      exact hmap.symm ▸ hR'
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro xs
    simp only [elimFuncFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | all ψ ih =>
    intro xs
    simp only [elimFuncFormula, BoundedFormula.realize_all]
    exact forall_congr' fun x => ih (Fin.snoc xs x)

end FunctionExtension

end ConservativityTheorem
