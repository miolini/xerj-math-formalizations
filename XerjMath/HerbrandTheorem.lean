module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions

/-!
# Herbrand's Theorem

This file formalizes **Herbrand's theorem** (`Q1930577`) in first-order logic.

For a first-order language `L` (without equality) containing at least one constant symbol
(`Nonempty (L.Functions 0)`), the Herbrand universe `GroundTerm L` consists of all closed
terms of `L`. Given a quantifier-free formula `φ : QFFormula L (Fin k)`:

* **Existential form (`HerbrandTheorem.herbrand_existential`)**:
  `∃ x₁ ... xₖ, φ(x₁, ..., xₖ)` is valid in every nonempty `L`-structure if and only if
  there exists a finite list of ground tuples `t₁, ..., tₘ : Fin k → GroundTerm L` such that
  the finite disjunction `⋁ i, φ(tᵢ)` is a propositional tautology.
* **Universal / unsatisfiability dual (`HerbrandTheorem.herbrand_unsatisfiable`)**:
  `∀ x₁ ... xₖ, ψ(x₁, ..., xₖ)` has no nonempty `L`-model if and only if some finite
  conjunction of ground instances `ψ(tᵢ)` is propositionally unsatisfiable.

The proof combines **propositional compactness** (via Tychonoff's theorem on the Cantor
space `GroundAtom L → Bool`) with the **Herbrand model construction**.
-/

public section

namespace HerbrandTheorem

/-- A first-order language (without equality), given by function and relation symbols
indexed by arity. -/
structure Language where
  Functions : ℕ → Type
  Relations : ℕ → Type

/-- First-order terms over language `L` with variables in `α`. -/
inductive Term (L : Language) (α : Type) : Type
  | var : α → Term L α
  | func : {n : ℕ} → L.Functions n → (Fin n → Term L α) → Term L α

/-- Closed (ground) terms of `L`, forming the Herbrand universe. -/
abbrev GroundTerm (L : Language) : Type := Term L Empty

instance instNonemptyGroundTerm (L : Language) [h : Nonempty (L.Functions 0)] :
    Nonempty (GroundTerm L) :=
  ⟨Term.func (Classical.arbitrary (L.Functions 0)) Fin.elim0⟩

/-- Simultaneous substitution of variables in a term. -/
def Term.subst {L : Language} {α β : Type} (σ : α → Term L β) : Term L α → Term L β
  | .var x => σ x
  | .func f ts => .func f (fun i => (ts i).subst σ)

/-- Quantifier-free formulas over `L` with free variables in `α`. -/
inductive QFFormula (L : Language) (α : Type) : Type
  | bot : QFFormula L α
  | rel : {n : ℕ} → L.Relations n → (Fin n → Term L α) → QFFormula L α
  | imp : QFFormula L α → QFFormula L α → QFFormula L α

namespace QFFormula

/-- Negation `¬ φ := φ → ⊥`. -/
def not {L : Language} {α : Type} (φ : QFFormula L α) : QFFormula L α :=
  .imp φ .bot

/-- Disjunction `φ ∨ ψ := (¬ φ) → ψ`. -/
def or {L : Language} {α : Type} (φ ψ : QFFormula L α) : QFFormula L α :=
  .imp (.not φ) ψ

/-- Finite disjunction of `m` formulas. -/
def bigOr {L : Language} {α : Type} : {m : ℕ} → (Fin m → QFFormula L α) → QFFormula L α
  | 0, _ => .bot
  | _ + 1, fs => .or (fs 0) (bigOr (fun i => fs i.succ))

/-- Simultaneous substitution of variables in a quantifier-free formula. -/
def subst {L : Language} {α β : Type} (σ : α → Term L β) : QFFormula L α → QFFormula L β
  | .bot => .bot
  | .rel r ts => .rel r (fun i => (ts i).subst σ)
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)

end QFFormula

/-- An `L`-structure on a carrier type `A`. -/
structure Structure (L : Language) (A : Type) where
  funMap : {n : ℕ} → L.Functions n → (Fin n → A) → A
  relMap : {n : ℕ} → L.Relations n → (Fin n → A) → Prop

/-- Evaluate a term in an `L`-structure `M` under variable assignment `v`. -/
def evalTerm {L : Language} {A α : Type} (M : Structure L A) (v : α → A) : Term L α → A
  | .var x => v x
  | .func f ts => M.funMap f (fun i => evalTerm M v (ts i))

/-- Evaluate a quantifier-free formula in an `L`-structure `M` under assignment `v`. -/
def evalQF {L : Language} {A α : Type} (M : Structure L A) (v : α → A) : QFFormula L α → Prop
  | .bot => False
  | .rel r ts => M.relMap r (fun i => evalTerm M v (ts i))
  | .imp φ ψ => evalQF M v φ → evalQF M v ψ

lemma evalTerm_subst {L : Language} {A α β : Type} (M : Structure L A)
    (v : β → A) (σ : α → Term L β) (t : Term L α) :
    evalTerm M v (t.subst σ) = evalTerm M (fun x => evalTerm M v (σ x)) t := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.subst, evalTerm]
    congr 1
    funext i
    exact ih i

lemma evalQF_subst {L : Language} {A α β : Type} (M : Structure L A)
    (v : β → A) (σ : α → Term L β) (φ : QFFormula L α) :
    evalQF M v (φ.subst σ) ↔ evalQF M (fun x => evalTerm M v (σ x)) φ := by
  induction φ with
  | bot => rfl
  | rel r ts =>
    simp only [QFFormula.subst, evalQF, evalTerm_subst]
  | imp φ ψ ihφ ihψ =>
    simp only [QFFormula.subst, evalQF, ihφ, ihψ]

/-- Ground atomic formulas of `L`, serving as propositional variables. -/
abbrev GroundAtom (L : Language) : Type :=
  Σ n : ℕ, L.Relations n × (Fin n → GroundTerm L)

/-- Boolean propositional evaluation of a ground formula under a truth assignment
`τ : GroundAtom L → Bool`. -/
def propEval {L : Language} (τ : GroundAtom L → Bool) : QFFormula L Empty → Bool
  | .bot => false
  | .rel r ts => τ ⟨_, r, ts⟩
  | .imp φ ψ => !(propEval τ φ) || propEval τ ψ

lemma propEval_not {L : Language} (τ : GroundAtom L → Bool) (φ : QFFormula L Empty) :
    propEval τ φ.not = !(propEval τ φ) := by
  simp [QFFormula.not, propEval]

lemma propEval_or {L : Language} (τ : GroundAtom L → Bool) (φ ψ : QFFormula L Empty) :
    propEval τ (φ.or ψ) = (propEval τ φ || propEval τ ψ) := by
  simp [QFFormula.or, propEval_not, propEval]

lemma propEval_bigOr_iff {L : Language} (τ : GroundAtom L → Bool) :
    ∀ {m : ℕ} (fs : Fin m → QFFormula L Empty),
      propEval τ (QFFormula.bigOr fs) = true ↔ ∃ i : Fin m, propEval τ (fs i) = true
  | 0, _ => by
      simp [QFFormula.bigOr, propEval]
  | _ + 1, fs => by
      simp only [QFFormula.bigOr, propEval_or, Bool.or_eq_true, propEval_bigOr_iff]
      constructor
      · rintro (h0 | ⟨i, hi⟩)
        · exact ⟨0, h0⟩
        · exact ⟨i.succ, hi⟩
      · rintro ⟨i, hi⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl hi
        · exact Or.inr ⟨j, hi⟩

/-- A ground formula is a propositional tautology if it evaluates to `true` under every
Boolean assignment to ground atoms. -/
def IsPropTautology {L : Language} (ψ : QFFormula L Empty) : Prop :=
  ∀ τ : GroundAtom L → Bool, propEval τ ψ = true

/-- A set of ground formulas is propositionally satisfiable if some Boolean assignment
makes every formula in the set `true`. -/
def IsPropSatisfiable {L : Language} (S : Set (QFFormula L Empty)) : Prop :=
  ∃ τ : GroundAtom L → Bool, ∀ ψ ∈ S, propEval τ ψ = true

private lemma isClosed_propEval_eq_true {L : Language} (ψ : QFFormula L Empty) :
    IsClosed {τ : GroundAtom L → Bool | propEval τ ψ = true} := by
  have hcont : Continuous (fun τ : GroundAtom L → Bool => propEval τ ψ) := by
    induction ψ with
    | bot => exact continuous_const
    | rel r ts => exact continuous_apply (⟨_, r, ts⟩ : GroundAtom L)
    | imp φ₁ φ₂ ih₁ ih₂ =>
      have hnot : Continuous (fun τ : GroundAtom L → Bool => !(propEval τ φ₁)) :=
        (continuous_of_discreteTopology (α := Bool) (β := Bool)).comp ih₁
      exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 || p.2)).comp
        (hnot.prodMk ih₂)
  exact IsClosed.preimage hcont (isClosed_discrete {true})

/-- **Propositional Compactness**: a set `S` of ground formulas is propositionally satisfiable
if and only if every finite subset of `S` is propositionally satisfiable. -/
theorem prop_compactness {L : Language} (S : Set (QFFormula L Empty)) :
    IsPropSatisfiable S ↔ ∀ F : Finset (QFFormula L Empty), ↑F ⊆ S → IsPropSatisfiable (F : Set (QFFormula L Empty)) := by
  constructor
  · rintro ⟨τ, hτ⟩ F hFS
    exact ⟨τ, fun ψ hψ => hτ ψ (hFS hψ)⟩
  · intro hfin
    classical
    by_cases hS : S.Nonempty
    · have : Nonempty S := hS.to_subtype
      let K : S → Set (GroundAtom L → Bool) := fun ψ => {τ | propEval τ ψ.1 = true}
      have hK_closed : ∀ ψ : S, IsClosed (K ψ) := fun ψ => isClosed_propEval_eq_true ψ.1
      have hK_inter : ∀ F : Finset S, (⋂ ψ ∈ F, K ψ).Nonempty := by
        intro F
        let F' : Finset (QFFormula L Empty) := F.image Subtype.val
        have hF'S : (F' : Set (QFFormula L Empty)) ⊆ S := by
          intro x hx
          simp only [F', Finset.mem_coe, Finset.mem_image] at hx
          rcases hx with ⟨ψ, _, rfl⟩
          exact ψ.2
        obtain ⟨τ, hτ⟩ := hfin F' hF'S
        refine ⟨τ, ?_⟩
        simp only [Set.mem_iInter, K, Set.mem_ofPred_eq]
        intro ψ hψ
        exact hτ ψ.1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hψ))
      obtain ⟨τ, -, hτ⟩ := isCompact_univ.inter_iInter_nonempty K hK_closed
        (fun F => by
          obtain ⟨τ, hτ⟩ := hK_inter F
          exact ⟨τ, Set.mem_univ τ, hτ⟩)
      refine ⟨τ, fun ψ hψ => ?_⟩
      have hmem := Set.mem_iInter.mp hτ ⟨ψ, hψ⟩
      simpa [K] using hmem
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨fun _ => false, fun _ h => False.elim h⟩

/-- The **Herbrand structure** on `GroundTerm L` induced by a Boolean valuation `τ`. -/
def herbrandStructure (L : Language) (τ : GroundAtom L → Bool) :
    Structure L (GroundTerm L) where
  funMap f ts := Term.func f ts
  relMap r ts := τ ⟨_, r, ts⟩ = true

lemma evalTerm_herbrand (L : Language) (τ : GroundAtom L → Bool) (t : GroundTerm L) :
    evalTerm (herbrandStructure L τ) Empty.elim t = t := by
  induction t with
  | var x => exact Empty.elim x
  | func f ts ih =>
    simp only [evalTerm, herbrandStructure]
    congr 1
    funext i
    exact ih i

lemma evalQF_herbrand (L : Language) (τ : GroundAtom L → Bool) (ψ : QFFormula L Empty) :
    evalQF (herbrandStructure L τ) Empty.elim ψ ↔ propEval τ ψ = true := by
  induction ψ with
  | bot => simp [evalQF, propEval]
  | rel r ts =>
    have hts : (fun i => evalTerm (herbrandStructure L τ) Empty.elim (ts i)) = ts := by
      funext i
      exact evalTerm_herbrand L τ (ts i)
    simp only [evalQF, propEval]
    change (herbrandStructure L τ).relMap r
      (fun i => evalTerm (herbrandStructure L τ) Empty.elim (ts i)) ↔ τ ⟨_, r, ts⟩ = true
    rw [hts]
    rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [evalQF, propEval, Bool.or_eq_true, Bool.not_eq_true', ih₁, ih₂]
    by_cases h1 : propEval τ φ₁ = true <;> by_cases h2 : propEval τ φ₂ = true <;> simp [h1, h2]

/-- **Herbrand's Theorem (Existential Form)**:
For a quantifier-free formula `φ` with `k` free variables in a language `L` with at least
one constant symbol, `∃ x₁ ... xₖ, φ(x₁, ..., xₖ)` is valid in all nonempty `L`-structures
if and only if some finite disjunction of ground instances `⋁_{i=1}^m φ(tᵢ)` is a
propositional tautology. -/
theorem herbrand_existential {L : Language} [Nonempty (L.Functions 0)] {k : ℕ}
    (φ : QFFormula L (Fin k)) :
    (∀ (A : Type) [Nonempty A] (M : Structure L A), ∃ v : Fin k → A, evalQF M v φ) ↔
      ∃ (m : ℕ) (ts : Fin m → Fin k → GroundTerm L),
        IsPropTautology (QFFormula.bigOr (fun i => φ.subst (ts i))) := by
  constructor
  · intro hvalid
    by_contra hno
    let S : Set (QFFormula L Empty) :=
      Set.range (fun (v : Fin k → GroundTerm L) => (φ.subst v).not)
    have hfin : ∀ F : Finset (QFFormula L Empty), ↑F ⊆ S → IsPropSatisfiable (F : Set (QFFormula L Empty)) := by
      intro F hFS
      classical
      let Flist := F.toList
      have hlen : ∀ i : Fin Flist.length, ∃ v : Fin k → GroundTerm L, Flist.get i = (φ.subst v).not := by
        intro i
        have hmem : Flist.get i ∈ (F : Set (QFFormula L Empty)) :=
          Finset.mem_coe.mpr (Finset.mem_toList.mp (List.get_mem Flist i))
        obtain ⟨v, hv⟩ := hFS hmem
        exact ⟨v, hv.symm⟩
      choose ts hts using hlen
      have hnot_taut : ¬ IsPropTautology (QFFormula.bigOr (fun i => φ.subst (ts i))) :=
        fun ht => hno ⟨Flist.length, ts, ht⟩
      unfold IsPropTautology at hnot_taut
      push Not at hnot_taut
      obtain ⟨τ, hτ⟩ := hnot_taut
      have hfalse : ∀ i : Fin Flist.length, propEval τ (φ.subst (ts i)) ≠ true := by
        intro i hi
        apply hτ
        exact (propEval_bigOr_iff τ (fun j => φ.subst (ts j))).mpr ⟨i, hi⟩
      refine ⟨τ, fun ψ hψ => ?_⟩
      have hmem : ψ ∈ Flist := Finset.mem_toList.mpr (Finset.mem_coe.mp hψ)
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      rw [← hi, hts i, propEval_not]
      cases hval : propEval τ (φ.subst (ts i))
      · rfl
      · exact False.elim (hfalse i hval)
    obtain ⟨τ, hτ⟩ := (prop_compactness S).mpr hfin
    obtain ⟨v, hv⟩ := hvalid (GroundTerm L) (herbrandStructure L τ)
    have hmem : (φ.subst v).not ∈ S := ⟨v, rfl⟩
    have htrue := hτ _ hmem
    rw [propEval_not, Bool.not_eq_true'] at htrue
    have hv' : evalQF (herbrandStructure L τ) Empty.elim (φ.subst v) := by
      rw [evalQF_subst]
      simpa [evalTerm_herbrand] using hv
    have hcontra := (evalQF_herbrand L τ (φ.subst v)).mp hv'
    rw [htrue] at hcontra
    cases hcontra
  · rintro ⟨m, ts, htaut⟩ A _ M
    classical
    let τ : GroundAtom L → Bool :=
      fun a => decide (M.relMap a.2.1 (fun j => evalTerm M Empty.elim (a.2.2 j)))
    have hprop_iff : ∀ ψ : QFFormula L Empty,
        propEval τ ψ = true ↔ evalQF M Empty.elim ψ := by
      intro ψ
      induction ψ with
      | bot => simp [propEval, evalQF]
      | rel r us =>
        simp [propEval, evalQF, τ]
      | imp ψ₁ ψ₂ ih₁ ih₂ =>
        simp only [propEval, evalQF, Bool.or_eq_true, Bool.not_eq_true']
        constructor
        · rintro (h1 | h2) hψ₁
          · exact False.elim (Bool.eq_false_iff.mp h1 (ih₁.mpr hψ₁))
          · exact ih₂.mp h2
        · intro himp
          by_cases h1 : evalQF M Empty.elim ψ₁
          · exact Or.inr (ih₂.mpr (himp h1))
          · exact Or.inl (Bool.eq_false_iff.mpr (mt ih₁.mp h1))
    have hdisj : propEval τ (QFFormula.bigOr (fun i => φ.subst (ts i))) = true := htaut τ
    obtain ⟨i, hi⟩ := (propEval_bigOr_iff τ (fun i => φ.subst (ts i))).mp hdisj
    have heval : evalQF M Empty.elim (φ.subst (ts i)) := (hprop_iff _).mp hi
    rw [evalQF_subst] at heval
    exact ⟨fun j => evalTerm M Empty.elim (ts i j), heval⟩

/-- **Herbrand's Theorem (Universal / Unsatisfiability Dual)**:
`∀ x₁ ... xₖ, ψ(x₁, ..., xₖ)` has no nonempty `L`-model if and only if some finite
collection of ground instances `{ψ(t₁), ..., ψ(tₘ)}` is propositionally unsatisfiable. -/
theorem herbrand_unsatisfiable {L : Language} [Nonempty (L.Functions 0)] {k : ℕ}
    (ψ : QFFormula L (Fin k)) :
    (¬ ∃ (A : Type) (_ : Nonempty A) (M : Structure L A), ∀ v : Fin k → A, evalQF M v ψ) ↔
      ∃ (m : ℕ) (ts : Fin m → Fin k → GroundTerm L),
        ¬ IsPropSatisfiable (Set.range (fun i => ψ.subst (ts i))) := by
  have hex := herbrand_existential (L := L) (ψ.not)
  have hlhs : (¬ ∃ (A : Type) (_ : Nonempty A) (M : Structure L A), ∀ v : Fin k → A, evalQF M v ψ) ↔
      (∀ (A : Type) [Nonempty A] (M : Structure L A), ∃ v : Fin k → A, evalQF M v ψ.not) := by
    constructor
    · intro h A hA M
      by_contra hno
      apply h
      refine ⟨A, hA, M, fun v => ?_⟩
      by_contra hv
      exact hno ⟨v, hv⟩
    · rintro h ⟨A, hA, M, hM⟩
      obtain ⟨v, hv⟩ := h A M
      exact hv (hM v)
  rw [hlhs, hex]
  constructor
  · rintro ⟨m, ts, htaut⟩
    refine ⟨m, ts, ?_⟩
    rintro ⟨τ, hτ⟩
    have hdisj := htaut τ
    obtain ⟨i, hi⟩ := (propEval_bigOr_iff τ (fun i => ψ.not.subst (ts i))).mp hdisj
    have hsub : ψ.not.subst (ts i) = (ψ.subst (ts i)).not := rfl
    rw [hsub, propEval_not, Bool.not_eq_true'] at hi
    have htrue := hτ (ψ.subst (ts i)) ⟨i, rfl⟩
    rw [hi] at htrue
    cases htrue
  · rintro ⟨m, ts, hunsat⟩
    refine ⟨m, ts, ?_⟩
    intro τ
    by_contra hfalse
    apply hunsat
    refine ⟨τ, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_contra hnot
    have hsub : (ψ.subst (ts i)).not = ψ.not.subst (ts i) := rfl
    have hi : propEval τ (ψ.not.subst (ts i)) = true := by
      rw [← hsub, propEval_not, Bool.not_eq_true']
      cases hval : propEval τ (ψ.subst (ts i))
      · rfl
      · exact False.elim (hnot hval)
    exact hfalse ((propEval_bigOr_iff τ (fun i => ψ.not.subst (ts i))).mpr ⟨i, hi⟩)

end HerbrandTheorem
