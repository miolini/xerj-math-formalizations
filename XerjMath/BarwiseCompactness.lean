/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# The Model Existence Theorem for `L_{ω₁,ω}` (Barwise / Maccabee-Karp)

This file formalizes the Model Existence Theorem for the countable infinitary logic `L_{ω₁,ω}`
(Q4865980, "Barwise compactness theorem", the model-theoretic core of Barwise compactness and
completeness).

## Setting

* `Signature`: a relational signature (relation symbols with finite arities).
* `Tm C`: terms are variables (indexed by `ℕ`) or constants from a set `C`.
* `Fml σ C`: formulas of `L_{ω₁,ω}(C)`: atomic formulas (relations and equality), negation,
  conjunctions over countable families `ℕ → Fml σ C`, and universal quantification over
  variables `x : ℕ`.
* `Interp σ C`: a (nonempty) interpretation, `Fml.Realize` is Tarski semantics.
* `ConsistencyProperty S`: the Maccabee-Karp-Barwise closure conditions on a family `S` of sets of
  sentences over the constants `C` (the constants play the role of Henkin witnesses).

## Main results

* `BarwiseCompactness.model_existence`: if `S` is a consistency property, `C` and the set of
  relation symbols are countable, and `s ∈ S` is a countable set of sentences, then `s` has a model
  with a countable domain, all of whose elements are named by constants.
* `BarwiseCompactness.satisfiable_iff_exists_consistencyProperty`: a countable set of sentences
  leaving infinitely many constants unused is satisfiable iff it belongs to some consistency
  property (the completeness criterion for countable fragments).
-/

namespace BarwiseCompactness

@[expose] public section

/-- A relational signature: a type of relation symbols together with their (finite) arities. -/
structure Signature where
  Rel : Type
  arity : Rel → ℕ

/-- Terms: variables indexed by `ℕ`, or constants from a set `C`. -/
inductive Tm (C : Type) : Type
  | var : ℕ → Tm C
  | con : C → Tm C

/-- Formulas of the infinitary logic `L_{ω₁,ω}` over a relational signature `σ` with constants `C`:
atomic formulas, negation, countable conjunction, and universal quantification. -/
inductive Fml (σ : Signature) (C : Type) : Type
  | rel (r : σ.Rel) (t : Fin (σ.arity r) → Tm C) : Fml σ C
  | eq (t u : Tm C) : Fml σ C
  | neg (φ : Fml σ C) : Fml σ C
  | conj (φs : ℕ → Fml σ C) : Fml σ C
  | all (x : ℕ) (φ : Fml σ C) : Fml σ C

variable {σ : Signature} {C : Type}

namespace Tm

/-- Substitute the constant `c` for the variable `x`. -/
def subst (x : ℕ) (c : C) : Tm C → Tm C
  | var y => if y = x then con c else var y
  | con d => con d

/-- Instantiate variables by constants according to the partial assignment `w`. -/
def inst (w : ℕ → Option C) : Tm C → Tm C
  | var y => match w y with
    | some c => con c
    | none => var y
  | con d => con d

/-- Free variables of a term. -/
def fv : Tm C → Set ℕ
  | var y => {y}
  | con _ => ∅

theorem inst_none (t : Tm C) : t.inst (fun _ => none) = t := by
  cases t <;> simp [inst]

theorem inst_subst (w : ℕ → Option C) (x : ℕ) (c : C) (t : Tm C) :
    (t.inst (Function.update w x none)).subst x c = t.inst (Function.update w x (some c)) := by
  cases t with
  | var y =>
    by_cases hy : y = x
    · subst hy; simp [inst, subst]
    · simp only [inst, Function.update_of_ne hy]
      cases w y <;> simp [subst, hy]
  | con d => simp [inst, subst]

theorem fv_subst (x : ℕ) (c : C) (t : Tm C) : (t.subst x c).fv ⊆ t.fv \ {x} := by
  cases t with
  | var y =>
    by_cases hy : y = x
    · simp [subst, hy, fv]
    · simp [subst, hy, fv]
  | con d => simp [subst, fv]

theorem eq_con_of_fv_eq_empty {t : Tm C} (h : t.fv = ∅) : ∃ c, t = con c := by
  cases t with
  | var y => simp [fv] at h
  | con d => exact ⟨d, rfl⟩

end Tm

namespace Fml

/-- Substitute the constant `c` for the free occurrences of the variable `x`. -/
def subst (x : ℕ) (c : C) : Fml σ C → Fml σ C
  | rel r t => rel r (fun i => (t i).subst x c)
  | eq t u => eq (t.subst x c) (u.subst x c)
  | neg φ => neg (φ.subst x c)
  | conj φs => conj (fun n => (φs n).subst x c)
  | all y φ => if y = x then all y φ else all y (φ.subst x c)

/-- Instantiate free variables by constants according to the partial assignment `w`. -/
def inst : Fml σ C → (ℕ → Option C) → Fml σ C
  | rel r t, w => rel r (fun i => (t i).inst w)
  | eq t u, w => eq (t.inst w) (u.inst w)
  | neg φ, w => neg (φ.inst w)
  | conj φs, w => conj (fun n => (φs n).inst w)
  | all y φ, w => all y (φ.inst (Function.update w y none))

/-- Free variables of a formula. -/
def fv : Fml σ C → Set ℕ
  | rel _ t => ⋃ i, (t i).fv
  | eq t u => t.fv ∪ u.fv
  | neg φ => φ.fv
  | conj φs => ⋃ n, (φs n).fv
  | all y φ => φ.fv \ {y}

/-- A formula is closed (a sentence) when it has no free variables. -/
def Closed (φ : Fml σ C) : Prop := φ.fv = ∅

theorem inst_none (φ : Fml σ C) : φ.inst (fun _ => none) = φ := by
  induction φ with
  | rel r t => simp [inst, Tm.inst_none]
  | eq t u => simp [inst, Tm.inst_none]
  | neg φ ih => simp [inst, ih]
  | conj φs ih => simp [inst, ih]
  | all y φ ih =>
    have : Function.update (fun _ : ℕ => (none : Option C)) y none = fun _ => none := by
      ext n; simp [Function.update]
    simp [inst, ih]

theorem inst_subst (x : ℕ) (c : C) (φ : Fml σ C) (w : ℕ → Option C) :
    (φ.inst (Function.update w x none)).subst x c = φ.inst (Function.update w x (some c)) := by
  induction φ generalizing w with
  | rel r t => simp [inst, subst, Tm.inst_subst]
  | eq t u => simp [inst, subst, Tm.inst_subst]
  | neg φ ih => simp [inst, subst, ih]
  | conj φs ih => simp [inst, subst, ih]
  | all y φ ih =>
    by_cases hy : y = x
    · subst hy
      simp [inst, subst]
    · have h1 : Function.update (Function.update w x none) y none =
          Function.update (Function.update w y none) x none :=
        Function.update_comm (Ne.symm hy) _ _ _
      have h2 : Function.update (Function.update w x (some c)) y none =
          Function.update (Function.update w y none) x (some c) :=
        Function.update_comm (Ne.symm hy) _ _ _
      simp only [inst, subst, hy, ite_false, h1, h2, ih]

theorem fv_subst (x : ℕ) (c : C) (φ : Fml σ C) : (φ.subst x c).fv ⊆ φ.fv \ {x} := by
  induction φ with
  | rel r t =>
    intro z hz
    simp only [subst, fv, Set.mem_iUnion, Set.mem_sdiff] at hz ⊢
    obtain ⟨i, hi⟩ := hz
    have := Tm.fv_subst x c _ hi
    rw [Set.mem_sdiff] at this
    exact ⟨⟨i, this.1⟩, this.2⟩
  | eq t u =>
    intro z hz
    simp only [subst, fv, Set.mem_union, Set.mem_sdiff] at hz ⊢
    rcases hz with h | h
    · have := Tm.fv_subst x c _ h
      rw [Set.mem_sdiff] at this
      exact ⟨Or.inl this.1, this.2⟩
    · have := Tm.fv_subst x c _ h
      rw [Set.mem_sdiff] at this
      exact ⟨Or.inr this.1, this.2⟩
  | neg φ ih => exact ih
  | conj φs ih =>
    intro z hz
    simp only [subst, fv, Set.mem_iUnion, Set.mem_sdiff] at hz ⊢
    obtain ⟨n, hn⟩ := hz
    have := ih n hn
    rw [Set.mem_sdiff] at this
    exact ⟨⟨n, this.1⟩, this.2⟩
  | all y φ ih =>
    by_cases hy : y = x
    · subst hy
      intro z hz
      simp only [subst, ite_true, fv, Set.mem_sdiff] at hz ⊢
      exact ⟨hz, hz.2⟩
    · intro z hz
      simp only [subst, hy, ite_false, fv, Set.mem_sdiff] at hz ⊢
      have := ih hz.1
      rw [Set.mem_sdiff] at this
      exact ⟨⟨this.1, hz.2⟩, this.2⟩

theorem closed_subst {x : ℕ} {φ : Fml σ C} (h : (all x φ).Closed) (c : C) :
    (φ.subst x c).Closed := by
  have h1 := fv_subst x c φ
  have h2 : φ.fv \ {x} = ∅ := h
  unfold Closed
  rw [h2] at h1
  exact Set.subset_empty_iff.mp h1

theorem closed_neg_iff {φ : Fml σ C} : (neg φ).Closed ↔ φ.Closed := Iff.rfl

theorem closed_conj_iff {φs : ℕ → Fml σ C} : (conj φs).Closed ↔ ∀ n, (φs n).Closed := by
  simp [Closed, fv, Set.iUnion_eq_empty]

theorem closed_rel_iff {r : σ.Rel} {t : Fin (σ.arity r) → Tm C} :
    (rel r t).Closed ↔ ∀ i, (t i).fv = ∅ := by
  simp [Closed, fv, Set.iUnion_eq_empty]

theorem closed_eq_iff {t u : Tm C} : (eq t u : Fml σ C).Closed ↔ t.fv = ∅ ∧ u.fv = ∅ := by
  simp [Closed, fv]

end Fml

/-- An interpretation: a nonempty domain, relations and values for the constants. -/
structure Interp (σ : Signature) (C : Type) where
  dom : Type
  nonempty : Nonempty dom
  rel : (r : σ.Rel) → (Fin (σ.arity r) → dom) → Prop
  con : C → dom

namespace Interp

/-- Evaluation of terms under an assignment of the variables. -/
def eval (M : Interp σ C) (v : ℕ → M.dom) : Tm C → M.dom
  | .var n => v n
  | .con c => M.con c

end Interp

namespace Fml

/-- Tarski semantics of `L_{ω₁,ω}`. -/
def Realize (M : Interp σ C) : Fml σ C → (ℕ → M.dom) → Prop
  | rel r t, v => M.rel r (fun i => M.eval v (t i))
  | eq t u, v => M.eval v t = M.eval v u
  | neg φ, v => ¬ φ.Realize M v
  | conj φs, v => ∀ n, (φs n).Realize M v
  | all x φ, v => ∀ a : M.dom, φ.Realize M (Function.update v x a)

theorem realize_subst (M : Interp σ C) (x : ℕ) (c : C) (φ : Fml σ C) (v : ℕ → M.dom) :
    (φ.subst x c).Realize M v ↔ φ.Realize M (Function.update v x (M.con c)) := by
  have ht : ∀ (v : ℕ → M.dom) (t : Tm C),
      M.eval v (t.subst x c) = M.eval (Function.update v x (M.con c)) t := by
    intro v t
    cases t with
    | var y =>
      by_cases hy : y = x
      · subst hy; simp [Tm.subst, Interp.eval]
      · simp [Tm.subst, Interp.eval, hy]
    | con d => simp [Tm.subst, Interp.eval]
  induction φ generalizing v with
  | rel r t => simp [subst, Realize, ht v]
  | eq t u => simp [subst, Realize, ht v]
  | neg φ ih => simp [subst, Realize, ih]
  | conj φs ih => simp [subst, Realize, ih]
  | all y φ ih =>
    by_cases hy : y = x
    · subst hy
      simp [subst, Realize]
    · simp only [subst, hy, ite_false, Realize]
      refine forall_congr' fun a => ?_
      exact (ih (Function.update v y a)).trans (by rw [Function.update_comm hy])

end Fml

/-- The ground atomic formula `R(c₁, …, cₙ)`. -/
def gRel (r : σ.Rel) (a : Fin (σ.arity r) → C) : Fml σ C := .rel r (fun i => .con (a i))

/-- The ground atomic formula `c = d`. -/
def gEq (c d : C) : Fml σ C := .eq (.con c) (.con d)

/-- A *consistency property* in the sense of Maccabee-Karp-Barwise: a family `S` of sets of
sentences over the constants `C` which is closed under the usual one-step "tableau" extensions.
The constants `C` supply the Henkin witnesses for the quantifier clauses. -/
structure ConsistencyProperty (S : Set (Set (Fml σ C))) : Prop where
  closed : ∀ s ∈ S, ∀ φ ∈ s, φ.Closed
  atom_rel : ∀ s ∈ S, ∀ (r : σ.Rel) (a : Fin (σ.arity r) → C),
    gRel r a ∈ s → Fml.neg (gRel r a) ∉ s
  atom_eq : ∀ s ∈ S, ∀ c d : C, gEq c d ∈ s → Fml.neg (gEq c d) ∉ s
  refl : ∀ s ∈ S, ∀ c : C, insert (gEq c c) s ∈ S
  subst_rel : ∀ s ∈ S, ∀ (r : σ.Rel) (a : Fin (σ.arity r) → C) (i : Fin (σ.arity r)) (d : C),
    gRel r a ∈ s → gEq (a i) d ∈ s → insert (gRel r (Function.update a i d)) s ∈ S
  subst_eq : ∀ s ∈ S, ∀ c d e : C, gEq c d ∈ s → gEq c e ∈ s → insert (gEq d e) s ∈ S
  negneg : ∀ s ∈ S, ∀ φ : Fml σ C, Fml.neg (Fml.neg φ) ∈ s → insert φ s ∈ S
  conj_pos : ∀ s ∈ S, ∀ φs : ℕ → Fml σ C, Fml.conj φs ∈ s → ∀ n, insert (φs n) s ∈ S
  conj_neg : ∀ s ∈ S, ∀ φs : ℕ → Fml σ C, Fml.neg (Fml.conj φs) ∈ s →
    ∃ n, insert (Fml.neg (φs n)) s ∈ S
  all_pos : ∀ s ∈ S, ∀ (x : ℕ) (φ : Fml σ C), Fml.all x φ ∈ s →
    ∀ c : C, insert (φ.subst x c) s ∈ S
  all_neg : ∀ s ∈ S, ∀ (x : ℕ) (φ : Fml σ C), Fml.neg (Fml.all x φ) ∈ s →
    ∃ c : C, insert (Fml.neg (φ.subst x c)) s ∈ S

/-- The subset closure of a consistency property is again a consistency property. -/
theorem ConsistencyProperty.subsetClosure {S : Set (Set (Fml σ C))} (hS : ConsistencyProperty S) :
    ConsistencyProperty {t | ∃ s ∈ S, t ⊆ s} where
  closed := fun t ⟨s, hs, hts⟩ φ hφ => hS.closed s hs φ (hts hφ)
  atom_rel := fun t ⟨s, hs, hts⟩ r a h h' => hS.atom_rel s hs r a (hts h) (hts h')
  atom_eq := fun t ⟨s, hs, hts⟩ c d h h' => hS.atom_eq s hs c d (hts h) (hts h')
  refl := fun t ⟨s, hs, hts⟩ c =>
    ⟨_, hS.refl s hs c, Set.insert_subset_insert hts⟩
  subst_rel := fun t ⟨s, hs, hts⟩ r a i d h1 h2 =>
    ⟨_, hS.subst_rel s hs r a i d (hts h1) (hts h2), Set.insert_subset_insert hts⟩
  subst_eq := fun t ⟨s, hs, hts⟩ c d e h1 h2 =>
    ⟨_, hS.subst_eq s hs c d e (hts h1) (hts h2), Set.insert_subset_insert hts⟩
  negneg := fun t ⟨s, hs, hts⟩ φ h =>
    ⟨_, hS.negneg s hs φ (hts h), Set.insert_subset_insert hts⟩
  conj_pos := fun t ⟨s, hs, hts⟩ φs h n =>
    ⟨_, hS.conj_pos s hs φs (hts h) n, Set.insert_subset_insert hts⟩
  conj_neg := fun t ⟨s, hs, hts⟩ φs h => by
    obtain ⟨n, hn⟩ := hS.conj_neg s hs φs (hts h)
    exact ⟨n, _, hn, Set.insert_subset_insert hts⟩
  all_pos := fun t ⟨s, hs, hts⟩ x φ h c =>
    ⟨_, hS.all_pos s hs x φ (hts h) c, Set.insert_subset_insert hts⟩
  all_neg := fun t ⟨s, hs, hts⟩ x φ h => by
    obtain ⟨c, hc⟩ := hS.all_neg s hs x φ (hts h)
    exact ⟨c, _, hc, Set.insert_subset_insert hts⟩

/-- The properties of the limit set built in the proof of the model existence theorem
(a Hintikka set for `L_{ω₁,ω}` with equality). -/
structure Hintikka (H : Set (Fml σ C)) : Prop where
  closed : ∀ φ ∈ H, φ.Closed
  atom_rel : ∀ (r : σ.Rel) (a : Fin (σ.arity r) → C), gRel r a ∈ H → Fml.neg (gRel r a) ∉ H
  atom_eq : ∀ c d : C, gEq c d ∈ H → Fml.neg (gEq c d) ∉ H
  refl : ∀ c : C, gEq c c ∈ H
  subst_rel : ∀ (r : σ.Rel) (a : Fin (σ.arity r) → C) (i : Fin (σ.arity r)) (d : C),
    gRel r a ∈ H → gEq (a i) d ∈ H → gRel r (Function.update a i d) ∈ H
  subst_eq : ∀ c d e : C, gEq c d ∈ H → gEq c e ∈ H → gEq d e ∈ H
  negneg : ∀ φ : Fml σ C, Fml.neg (Fml.neg φ) ∈ H → φ ∈ H
  conj_pos : ∀ φs : ℕ → Fml σ C, Fml.conj φs ∈ H → ∀ n, φs n ∈ H
  conj_neg : ∀ φs : ℕ → Fml σ C, Fml.neg (Fml.conj φs) ∈ H → ∃ n, Fml.neg (φs n) ∈ H
  all_pos : ∀ (x : ℕ) (φ : Fml σ C), Fml.all x φ ∈ H → ∀ c : C, φ.subst x c ∈ H
  all_neg : ∀ (x : ℕ) (φ : Fml σ C), Fml.neg (Fml.all x φ) ∈ H → ∃ c : C, Fml.neg (φ.subst x c) ∈ H

namespace Hintikka

variable {H : Set (Fml σ C)}

theorem symm (hH : Hintikka H) {c d : C} (h : gEq c d ∈ H) : gEq d c ∈ H :=
  hH.subst_eq c d c h (hH.refl c)

theorem trans (hH : Hintikka H) {a b c : C} (h1 : gEq a b ∈ H) (h2 : gEq b c ∈ H) :
    gEq a c ∈ H :=
  hH.subst_eq b a c (hH.symm h1) h2

/-- The Henkin congruence: `≈` is "`c = d ∈ H`". -/
def setoid (hH : Hintikka H) : Setoid C where
  r c d := gEq c d ∈ H
  iseqv := ⟨hH.refl, fun h => hH.symm h, fun h1 h2 => hH.trans h1 h2⟩

/-- Simultaneous replacement of the arguments of a ground relational atom. -/
theorem rel_congr (hH : Hintikka H) (r : σ.Rel) (a b : Fin (σ.arity r) → C)
    (hab : ∀ i, gEq (a i) (b i) ∈ H) (h : gRel r a ∈ H) : gRel r b ∈ H := by
  classical
  have key : ∀ T : Finset (Fin (σ.arity r)),
      gRel r (fun i => if i ∈ T then b i else a i) ∈ H := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : (fun i => if i ∈ (∅ : Finset (Fin (σ.arity r))) then b i else a i) = a := by
        funext i; simp
      rw [this]; exact h
    | insert j T hj ih =>
      have h1 : gEq ((fun i => if i ∈ T then b i else a i) j) (b j) ∈ H := by
        simpa [hj] using hab j
      have h2 := hH.subst_rel r _ j (b j) ih h1
      have : Function.update (fun i => if i ∈ T then b i else a i) j (b j) =
          fun i => if i ∈ insert j T then b i else a i := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      rw [this] at h2
      exact h2
  have := key Finset.univ
  simpa using this

/-- The canonical (Henkin) interpretation of a Hintikka set. -/
def henkin (hH : Hintikka H) (hC : Nonempty C) : Interp σ C where
  dom := Quotient hH.setoid
  nonempty := ⟨Quotient.mk _ (Classical.choice hC)⟩
  rel r f := gRel r (fun i => (f i).out) ∈ H
  con c := Quotient.mk _ c

theorem henkin_rel_iff (hH : Hintikka H) (hC : Nonempty C) (r : σ.Rel)
    (a : Fin (σ.arity r) → C) :
    (hH.henkin hC).rel r (fun i => Quotient.mk hH.setoid (a i)) ↔ gRel r a ∈ H := by
  have he : ∀ i, gEq ((Quotient.mk hH.setoid (a i)).out) (a i) ∈ H :=
    fun i => Quotient.mk_out (s := hH.setoid) (a i)
  constructor
  · intro h
    exact hH.rel_congr r _ a he h
  · intro h
    exact hH.rel_congr r a _ (fun i => hH.symm (he i)) h

/-- The variable assignment determined by a partial instantiation `w` and a default `v`. -/
def vw (M : Interp σ C) (w : ℕ → Option C) (v : ℕ → M.dom) : ℕ → M.dom :=
  fun n => (w n).elim (v n) M.con

theorem vw_update_some (M : Interp σ C) (w : ℕ → Option C) (v : ℕ → M.dom) (x : ℕ) (c : C) :
    vw M (Function.update w x (some c)) v = Function.update (vw M w v) x (M.con c) := by
  funext n
  by_cases hn : n = x
  · subst hn; simp [vw]
  · simp [vw, Function.update_of_ne hn]

theorem eval_of_inst (M : Interp σ C) (w : ℕ → Option C) (v : ℕ → M.dom) {t : Tm C} {a : C}
    (h : t.inst w = Tm.con a) : M.eval (vw M w v) t = M.con a := by
  cases t with
  | var y =>
    simp only [Tm.inst] at h
    cases hw : w y with
    | none => rw [hw] at h; simp at h
    | some c =>
      rw [hw] at h
      simp only [Tm.con.injEq] at h
      subst h
      simp [Interp.eval, vw, hw]
  | con d =>
    simp only [Tm.inst, Tm.con.injEq] at h
    subst h
    rfl

theorem truth_rel (hH : Hintikka H) (hC : Nonempty C) (r : σ.Rel)
    (t : Fin (σ.arity r) → Tm C) (w : ℕ → Option C) (v : ℕ → (hH.henkin hC).dom) :
    (((Fml.rel r t).inst w ∈ H → (Fml.rel r t).Realize (hH.henkin hC) (vw _ w v)) ∧
      (Fml.neg ((Fml.rel r t).inst w) ∈ H →
        ¬ (Fml.rel r t).Realize (hH.henkin hC) (vw _ w v))) := by
  have ground : ((Fml.rel r t).inst w).Closed → ∃ a : Fin (σ.arity r) → C,
      (∀ i, (t i).inst w = Tm.con (a i)) := by
    intro hcl
    have hcl' : ∀ i, ((t i).inst w).fv = ∅ := Fml.closed_rel_iff.mp hcl
    choose a ha using fun i => Tm.eq_con_of_fv_eq_empty (hcl' i)
    exact ⟨a, ha⟩
  have hrel : ∀ a : Fin (σ.arity r) → C, (∀ i, (t i).inst w = Tm.con (a i)) →
      ((Fml.rel r t).inst w = gRel r a ∧
        ((Fml.rel r t).Realize (hH.henkin hC) (vw _ w v) ↔ gRel r a ∈ H)) := by
    intro a ha
    refine ⟨?_, ?_⟩
    · simp only [Fml.inst, gRel]
      congr 1
      funext i
      exact ha i
    · have : (fun i => (hH.henkin hC).eval (vw _ w v) (t i)) =
          fun i => Quotient.mk hH.setoid (a i) := by
        funext i
        exact eval_of_inst _ w v (ha i)
      show (hH.henkin hC).rel r (fun i => (hH.henkin hC).eval (vw _ w v) (t i)) ↔ _
      rw [this]
      exact hH.henkin_rel_iff hC r a
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := ground (hH.closed _ h)
    obtain ⟨h1, h2⟩ := hrel a ha
    rw [h1] at h
    exact h2.mpr h
  · obtain ⟨a, ha⟩ := ground (Fml.closed_neg_iff.mp (hH.closed _ h))
    obtain ⟨h1, h2⟩ := hrel a ha
    rw [h1] at h
    intro hr
    exact hH.atom_rel r a (h2.mp hr) h

theorem truth_eq (hH : Hintikka H) (hC : Nonempty C) (t u : Tm C) (w : ℕ → Option C)
    (v : ℕ → (hH.henkin hC).dom) :
    (((Fml.eq t u : Fml σ C).inst w ∈ H →
        (Fml.eq t u : Fml σ C).Realize (hH.henkin hC) (vw _ w v)) ∧
      (Fml.neg ((Fml.eq t u : Fml σ C).inst w) ∈ H →
        ¬ (Fml.eq t u : Fml σ C).Realize (hH.henkin hC) (vw _ w v))) := by
  have ground : ((Fml.eq t u : Fml σ C).inst w).Closed →
      ∃ a b : C, t.inst w = Tm.con a ∧ u.inst w = Tm.con b := by
    intro hcl
    obtain ⟨h1, h2⟩ := Fml.closed_eq_iff.mp hcl
    obtain ⟨a, ha⟩ := Tm.eq_con_of_fv_eq_empty h1
    obtain ⟨b, hb⟩ := Tm.eq_con_of_fv_eq_empty h2
    exact ⟨a, b, ha, hb⟩
  have hreal : ∀ a b : C, t.inst w = Tm.con a → u.inst w = Tm.con b →
      ((Fml.eq t u : Fml σ C).inst w = gEq a b ∧
        ((Fml.eq t u : Fml σ C).Realize (hH.henkin hC) (vw _ w v) ↔ gEq a b ∈ H)) := by
    intro a b ha hb
    refine ⟨by simp only [Fml.inst, gEq, ha, hb], ?_⟩
    show (hH.henkin hC).eval (vw _ w v) t = (hH.henkin hC).eval (vw _ w v) u ↔ _
    rw [eval_of_inst _ w v ha, eval_of_inst _ w v hb]
    exact Quotient.eq (r := hH.setoid)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, ha, hb⟩ := ground (hH.closed _ h)
    obtain ⟨h1, h2⟩ := hreal a b ha hb
    rw [h1] at h
    exact h2.mpr h
  · obtain ⟨a, b, ha, hb⟩ := ground (Fml.closed_neg_iff.mp (hH.closed _ h))
    obtain ⟨h1, h2⟩ := hreal a b ha hb
    rw [h1] at h
    intro hr
    exact hH.atom_eq a b (h2.mp hr) h

/-- The truth lemma for the Henkin interpretation of a Hintikka set. -/
theorem truth_lemma (hH : Hintikka H) (hC : Nonempty C) (φ : Fml σ C) :
    ∀ (w : ℕ → Option C) (v : ℕ → (hH.henkin hC).dom),
      ((φ.inst w ∈ H → φ.Realize (hH.henkin hC) (vw _ w v)) ∧
        (Fml.neg (φ.inst w) ∈ H → ¬ φ.Realize (hH.henkin hC) (vw _ w v))) := by
  induction φ with
  | rel r t => intro w v; exact hH.truth_rel hC r t w v
  | eq t u => intro w v; exact hH.truth_eq hC t u w v
  | neg ψ ih =>
    intro w v
    obtain ⟨ih1, ih2⟩ := ih w v
    refine ⟨fun h => ih2 h, fun h => ?_⟩
    exact not_not.mpr (ih1 (hH.negneg _ h))
  | conj φs ih =>
    intro w v
    refine ⟨fun h n => (ih n w v).1 (hH.conj_pos _ h n), fun h => ?_⟩
    obtain ⟨n, hn⟩ := hH.conj_neg _ h
    exact fun hr => (ih n w v).2 hn (hr n)
  | all x ψ ih =>
    intro w v
    constructor
    · intro h a
      induction a using Quotient.inductionOn with
      | h c =>
        have h1 := hH.all_pos _ _ h c
        rw [Fml.inst_subst] at h1
        have h2 := (ih (Function.update w x (some c)) v).1 h1
        rw [vw_update_some] at h2
        exact h2
    · intro h hr
      obtain ⟨c, hc⟩ := hH.all_neg _ _ h
      rw [Fml.inst_subst] at hc
      have h2 := (ih (Function.update w x (some c)) v).2 hc
      rw [vw_update_some] at h2
      exact h2 (hr (Quotient.mk hH.setoid c))

/-- Every member of a Hintikka set holds in the Henkin interpretation, under every assignment. -/
theorem realize_of_mem (hH : Hintikka H) (hC : Nonempty C) {φ : Fml σ C} (hφ : φ ∈ H)
    (v : ℕ → (hH.henkin hC).dom) : φ.Realize (hH.henkin hC) v := by
  have h := (hH.truth_lemma hC φ (fun _ => none) v).1 (by rwa [Fml.inst_none])
  have hv : vw (hH.henkin hC) (fun _ => none) v = v := by funext n; rfl
  rwa [hv] at h

end Hintikka

/-! ### Building a Hintikka set from a consistency property -/

section Construction

variable {S : Set (Set (Fml σ C))}

/-- The direct subformulas of a formula, where the instances of the body of a universal
formula are also counted as subformulas. -/
def children : Fml σ C → Set (Fml σ C)
  | .neg φ => {φ}
  | .conj φs => Set.range φs
  | .all x φ => Set.range (fun c : C => φ.subst x c)
  | _ => ∅

/-- The candidate witnesses of a negated conjunction or negated universal formula. -/
def cand : Fml σ C → Set (Fml σ C)
  | .neg (.conj φs) => Set.range (fun n => Fml.neg (φs n))
  | .neg (.all x φ) => Set.range (fun c : C => Fml.neg (φ.subst x c))
  | _ => ∅

variable (σ C) in
/-- All ground atomic formulas. -/
def atoms : Set (Fml σ C) :=
  Set.range (fun p : (r : σ.Rel) × (Fin (σ.arity r) → C) => gRel p.1 p.2) ∪
    Set.range (fun p : C × C => gEq p.1 p.2)

/-- The `k`-th stage of the countable fragment generated by `s`. -/
def stage (s : Set (Fml σ C)) : ℕ → Set (Fml σ C)
  | 0 => s ∪ atoms σ C
  | k + 1 => stage s k ∪ Fml.neg '' stage s k ∪ ⋃ φ ∈ stage s k, children φ

/-- The countable fragment generated by `s`: closed under negation and `children`. -/
def gen (s : Set (Fml σ C)) : Set (Fml σ C) := ⋃ k, stage s k

theorem subset_gen (s : Set (Fml σ C)) : s ⊆ gen s :=
  fun _ h => Set.mem_iUnion.mpr ⟨0, Or.inl h⟩

theorem atoms_subset_gen (s : Set (Fml σ C)) : atoms σ C ⊆ gen s :=
  fun _ h => Set.mem_iUnion.mpr ⟨0, Or.inr h⟩

theorem neg_mem_gen {s : Set (Fml σ C)} {φ : Fml σ C} (h : φ ∈ gen s) : Fml.neg φ ∈ gen s := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
  exact Set.mem_iUnion.mpr ⟨k + 1, Or.inl (Or.inr ⟨φ, hk, rfl⟩)⟩

theorem children_subset_gen {s : Set (Fml σ C)} {φ : Fml σ C} (h : φ ∈ gen s) :
    children φ ⊆ gen s := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
  intro ψ hψ
  exact Set.mem_iUnion.mpr ⟨k + 1, Or.inr (Set.mem_iUnion₂.mpr ⟨φ, hk, hψ⟩)⟩

theorem cand_subset_gen {s : Set (Fml σ C)} {θ : Fml σ C} (hθ : θ ∈ gen s) : cand θ ⊆ gen s := by
  cases θ with
  | rel r t => intro χ hχ; simp [cand] at hχ
  | eq t u => intro χ hχ; simp [cand] at hχ
  | conj φs => intro χ hχ; simp [cand] at hχ
  | all x ψ => intro χ hχ; simp [cand] at hχ
  | neg ψ =>
    cases ψ with
    | rel r t => intro χ hχ; simp [cand] at hχ
    | eq t u => intro χ hχ; simp [cand] at hχ
    | neg ψ' => intro χ hχ; simp [cand] at hχ
    | conj φs =>
      rintro χ ⟨n, rfl⟩
      have h1 : Fml.conj φs ∈ gen s := children_subset_gen hθ (by simp [children])
      exact neg_mem_gen (children_subset_gen h1 ⟨n, rfl⟩)
    | all x ψ' =>
      rintro χ ⟨c, rfl⟩
      have h1 : Fml.all x ψ' ∈ gen s := children_subset_gen hθ (by simp [children])
      exact neg_mem_gen (children_subset_gen h1 ⟨c, rfl⟩)

theorem children_countable [Countable C] (φ : Fml σ C) : (children φ).Countable := by
  cases φ with
  | rel r t => simp [children]
  | eq t u => simp [children]
  | neg ψ => simp [children]
  | conj φs => exact Set.countable_range _
  | all x ψ => exact Set.countable_range _

theorem atoms_countable [Countable σ.Rel] [Countable C] : (atoms σ C).Countable :=
  (Set.countable_range _).union (Set.countable_range _)

theorem stage_countable [Countable σ.Rel] [Countable C] {s : Set (Fml σ C)} (hs : s.Countable) :
    ∀ k, (stage s k).Countable
  | 0 => hs.union atoms_countable
  | k + 1 => by
    have ih := stage_countable hs k
    exact (ih.union (ih.image _)).union (ih.biUnion fun φ _ => children_countable φ)

theorem gen_countable [Countable σ.Rel] [Countable C] {s : Set (Fml σ C)} (hs : s.Countable) :
    (gen s).Countable :=
  Set.countable_iUnion fun k => stage_countable hs k

open Classical in
/-- Add `θ` to `t` whenever this keeps us inside `S`. -/
noncomputable def ext1 (S : Set (Set (Fml σ C))) (θ : Fml σ C) (t : Set (Fml σ C)) :
    Set (Fml σ C) :=
  if insert θ t ∈ S then insert θ t else t

open Classical in
/-- One step of the construction: add `θ` if possible, then add a witness for `θ` if possible. -/
noncomputable def step (S : Set (Set (Fml σ C))) (θ : Fml σ C) (t : Set (Fml σ C)) :
    Set (Fml σ C) :=
  if h : ∃ ψ ∈ cand θ, insert ψ (ext1 S θ t) ∈ S then
    insert (Classical.choose h) (ext1 S θ t)
  else ext1 S θ t

/-- The chain of sets built by processing the formulas `f 0, f 1, …` in turn. -/
noncomputable def chain (S : Set (Set (Fml σ C))) (f : ℕ → Fml σ C) (s : Set (Fml σ C)) :
    ℕ → Set (Fml σ C)
  | 0 => s
  | n + 1 => step S (f n) (chain S f s n)

theorem ext1_mem {t : Set (Fml σ C)} (θ : Fml σ C) (ht : t ∈ S) : ext1 S θ t ∈ S := by
  unfold ext1
  split_ifs with h
  · exact h
  · exact ht

theorem subset_ext1 (θ : Fml σ C) (t : Set (Fml σ C)) : t ⊆ ext1 S θ t := by
  unfold ext1
  split_ifs
  · exact Set.subset_insert _ _
  · exact subset_rfl

theorem ext1_subset (θ : Fml σ C) (t : Set (Fml σ C)) : ext1 S θ t ⊆ insert θ t := by
  unfold ext1
  split_ifs
  · exact subset_rfl
  · exact Set.subset_insert _ _

theorem mem_ext1 {θ : Fml σ C} {t : Set (Fml σ C)} (h : insert θ t ∈ S) : θ ∈ ext1 S θ t := by
  unfold ext1
  classical
  simp [h]

theorem ext1_of_mem {θ : Fml σ C} {t : Set (Fml σ C)} (hθ : θ ∈ t) (ht : t ∈ S) :
    ext1 S θ t = t := by
  unfold ext1
  classical
  simp [Set.insert_eq_of_mem hθ, ht]

theorem step_mem {t : Set (Fml σ C)} (θ : Fml σ C) (ht : t ∈ S) : step S θ t ∈ S := by
  unfold step
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact ext1_mem θ ht

theorem subset_step (θ : Fml σ C) (t : Set (Fml σ C)) : t ⊆ step S θ t := by
  unfold step
  split_ifs
  · exact (subset_ext1 θ t).trans (Set.subset_insert _ _)
  · exact subset_ext1 θ t

theorem mem_step {θ : Fml σ C} {t : Set (Fml σ C)} (h : insert θ t ∈ S) : θ ∈ step S θ t := by
  unfold step
  split_ifs
  · exact Set.mem_insert_of_mem _ (mem_ext1 h)
  · exact mem_ext1 h

theorem step_subset (θ : Fml σ C) (t : Set (Fml σ C)) :
    step S θ t ⊆ insert θ t ∪ cand θ := by
  unfold step
  split_ifs with h
  · intro φ hφ
    rcases hφ with rfl | hφ
    · exact Or.inr (Classical.choose_spec h).1
    · exact Or.inl (ext1_subset θ t hφ)
  · exact fun φ hφ => Or.inl (ext1_subset θ t hφ)

theorem step_wit {θ : Fml σ C} {t : Set (Fml σ C)} (ht : t ∈ S) (hθ : θ ∈ t)
    (h : ∃ ψ ∈ cand θ, insert ψ t ∈ S) : ∃ ψ ∈ cand θ, ψ ∈ step S θ t := by
  obtain ⟨ψ, hψ, hψS⟩ := h
  have he := ext1_of_mem (S := S) hθ ht
  have h' : ∃ ψ ∈ cand θ, insert ψ (ext1 S θ t) ∈ S := ⟨ψ, hψ, by rwa [he]⟩
  refine ⟨Classical.choose h', (Classical.choose_spec h').1, ?_⟩
  classical
  unfold step
  simp [h']

theorem chain_mem {f : ℕ → Fml σ C} {s : Set (Fml σ C)} (hs : s ∈ S) :
    ∀ n, chain S f s n ∈ S
  | 0 => hs
  | n + 1 => step_mem _ (chain_mem hs n)

theorem chain_mono (f : ℕ → Fml σ C) (s : Set (Fml σ C)) :
    Monotone (chain S f s) :=
  monotone_nat_of_le_succ fun _ => subset_step _ _

theorem chain_subset_gen {f : ℕ → Fml σ C} {s : Set (Fml σ C)}
    (hf : ∀ n, f n ∈ gen s) : ∀ n, chain S f s n ⊆ gen s
  | 0 => subset_gen s
  | n + 1 => by
    intro φ hφ
    rcases step_subset (S := S) (f n) (chain S f s n) hφ with h | h
    · rcases h with rfl | h
      · exact hf n
      · exact chain_subset_gen hf n h
    · exact cand_subset_gen (hf n) h

/-- The Hintikka set extracted from a countable member of a (subset-closed) consistency property. -/
theorem exists_hintikka [Countable σ.Rel] [Countable C] [Nonempty C]
    (hS : ConsistencyProperty S) {s : Set (Fml σ C)} (hs : s ∈ S) (hc : s.Countable) :
    ∃ H : Set (Fml σ C), s ⊆ H ∧ Hintikka H := by
  classical
  have hGne : (gen s).Nonempty :=
    ⟨gEq (Classical.arbitrary C) (Classical.arbitrary C),
      atoms_subset_gen s (Or.inr ⟨(Classical.arbitrary C, Classical.arbitrary C), rfl⟩)⟩
  obtain ⟨f₀, hf₀⟩ := (gen_countable hc).exists_eq_range hGne
  let f : ℕ → Fml σ C := fun n => f₀ (Nat.unpair n).1
  have hf : ∀ n, f n ∈ gen s := fun n => by
    rw [hf₀]; exact ⟨_, rfl⟩
  have hfsurj : ∀ φ ∈ gen s, ∀ N, ∃ k, N ≤ k ∧ f k = φ := by
    intro φ hφ N
    rw [hf₀] at hφ
    obtain ⟨j, rfl⟩ := hφ
    refine ⟨Nat.pair j N, Nat.right_le_pair _ _, ?_⟩
    simp [f]
  set H : Set (Fml σ C) := ⋃ n, chain S f s n with hH
  have hmem : ∀ φ, φ ∈ H ↔ ∃ n, φ ∈ chain S f s n := fun φ => Set.mem_iUnion
  have hmemS : ∀ n, chain S f s n ∈ S := chain_mem hs
  have hHG : ∀ φ ∈ H, φ ∈ gen s := by
    intro φ hφ
    obtain ⟨n, hn⟩ := (hmem φ).mp hφ
    exact chain_subset_gen hf n hn
  have hmono : ∀ {n m : ℕ}, n ≤ m → chain S f s n ⊆ chain S f s m :=
    fun h => chain_mono f s h
  have hcommon : ∀ {φ ψ : Fml σ C}, φ ∈ H → ψ ∈ H →
      ∃ N, φ ∈ chain S f s N ∧ ψ ∈ chain S f s N := by
    intro φ ψ h1 h2
    obtain ⟨n1, hn1⟩ := (hmem φ).mp h1
    obtain ⟨n2, hn2⟩ := (hmem ψ).mp h2
    exact ⟨max n1 n2, hmono (le_max_left _ _) hn1, hmono (le_max_right _ _) hn2⟩
  -- Adding a formula
  have hadd : ∀ φ ∈ gen s, ∀ N, (∀ m, N ≤ m → insert φ (chain S f s m) ∈ S) → φ ∈ H := by
    intro φ hφ N hN
    obtain ⟨k, hk, hkφ⟩ := hfsurj φ hφ N
    have h1 : φ ∈ chain S f s (k + 1) := by
      show φ ∈ step S (f k) (chain S f s k)
      rw [hkφ]
      exact mem_step (hkφ ▸ hN k hk)
    exact (hmem φ).mpr ⟨k + 1, h1⟩
  -- Adding a witness
  have hwit : ∀ θ ∈ H, ∀ N, θ ∈ chain S f s N →
      (∀ m, N ≤ m → ∃ ψ ∈ cand θ, insert ψ (chain S f s m) ∈ S) → ∃ ψ ∈ cand θ, ψ ∈ H := by
    intro θ hθ N hθN hN
    obtain ⟨k, hk, hkθ⟩ := hfsurj θ (hHG θ hθ) N
    have hθk : θ ∈ chain S f s k := hmono hk hθN
    obtain ⟨ψ, hψ, hψk⟩ := step_wit (hmemS k) hθk (hN k hk)
    refine ⟨ψ, hψ, (hmem ψ).mpr ⟨k + 1, ?_⟩⟩
    show ψ ∈ step S (f k) (chain S f s k)
    rw [hkθ]
    exact hψk
  refine ⟨H, fun φ hφ => (hmem φ).mpr ⟨0, hφ⟩, ?_⟩
  refine
    { closed := ?_, atom_rel := ?_, atom_eq := ?_, refl := ?_, subst_rel := ?_, subst_eq := ?_,
      negneg := ?_, conj_pos := ?_, conj_neg := ?_, all_pos := ?_, all_neg := ?_ }
  · intro φ hφ
    obtain ⟨n, hn⟩ := (hmem φ).mp hφ
    exact hS.closed _ (hmemS n) φ hn
  · intro r a h1 h2
    obtain ⟨N, hN1, hN2⟩ := hcommon h1 h2
    exact hS.atom_rel _ (hmemS N) r a hN1 hN2
  · intro c d h1 h2
    obtain ⟨N, hN1, hN2⟩ := hcommon h1 h2
    exact hS.atom_eq _ (hmemS N) c d hN1 hN2
  · intro c
    exact hadd _ (atoms_subset_gen s (Or.inr ⟨(c, c), rfl⟩)) 0
      (fun m _ => hS.refl _ (hmemS m) c)
  · intro r a i d h1 h2
    obtain ⟨N, hN1, hN2⟩ := hcommon h1 h2
    exact hadd _ (atoms_subset_gen s (Or.inl ⟨⟨r, Function.update a i d⟩, rfl⟩)) N
      (fun m hm => hS.subst_rel _ (hmemS m) r a i d (hmono hm hN1) (hmono hm hN2))
  · intro c d e h1 h2
    obtain ⟨N, hN1, hN2⟩ := hcommon h1 h2
    exact hadd _ (atoms_subset_gen s (Or.inr ⟨(d, e), rfl⟩)) N
      (fun m hm => hS.subst_eq _ (hmemS m) c d e (hmono hm hN1) (hmono hm hN2))
  · intro φ h
    obtain ⟨N, hN⟩ := (hmem _).mp h
    have h1 : Fml.neg φ ∈ gen s := children_subset_gen (hHG _ h) (by simp [children])
    have h2 : φ ∈ gen s := children_subset_gen h1 (by simp [children])
    exact hadd φ h2 N (fun m hm => hS.negneg _ (hmemS m) φ (hmono hm hN))
  · intro φs h n
    obtain ⟨N, hN⟩ := (hmem _).mp h
    have h2 : φs n ∈ gen s := children_subset_gen (hHG _ h) ⟨n, rfl⟩
    exact hadd _ h2 N (fun m hm => hS.conj_pos _ (hmemS m) φs (hmono hm hN) n)
  · intro φs h
    obtain ⟨N, hN⟩ := (hmem _).mp h
    obtain ⟨ψ, hψ, hψH⟩ := hwit _ h N hN (fun m hm => by
      obtain ⟨n, hn⟩ := hS.conj_neg _ (hmemS m) φs (hmono hm hN)
      exact ⟨Fml.neg (φs n), by simp [cand], hn⟩)
    obtain ⟨n, rfl⟩ := hψ
    exact ⟨n, hψH⟩
  · intro x φ h c
    obtain ⟨N, hN⟩ := (hmem _).mp h
    have h2 : φ.subst x c ∈ gen s := children_subset_gen (hHG _ h) ⟨c, rfl⟩
    exact hadd _ h2 N (fun m hm => hS.all_pos _ (hmemS m) x φ (hmono hm hN) c)
  · intro x φ h
    obtain ⟨N, hN⟩ := (hmem _).mp h
    obtain ⟨ψ, hψ, hψH⟩ := hwit _ h N hN (fun m hm => by
      obtain ⟨c, hc⟩ := hS.all_neg _ (hmemS m) x φ (hmono hm hN)
      exact ⟨Fml.neg (φ.subst x c), by simp [cand], hc⟩)
    obtain ⟨c, rfl⟩ := hψ
    exact ⟨c, hψH⟩

end Construction

/-- **Model Existence Theorem** (Maccabee-Karp, Barwise) for `L_{ω₁,ω}`.  If `S` is a consistency
property over a countable set of constants `C`, then every countable `s ∈ S` has a model, which
may be taken to have a countable domain all of whose elements are named by constants. -/
theorem model_existence [Countable σ.Rel] [Countable C] [Nonempty C]
    {S : Set (Set (Fml σ C))} (hS : ConsistencyProperty S) {s : Set (Fml σ C)} (hs : s ∈ S)
    (hc : s.Countable) :
    ∃ M : Interp σ C, Countable M.dom ∧ (∀ a : M.dom, ∃ c : C, M.con c = a) ∧
      ∀ φ ∈ s, ∀ v : ℕ → M.dom, φ.Realize M v := by
  obtain ⟨H, hsH, hH⟩ := exists_hintikka hS.subsetClosure ⟨s, hs, subset_rfl⟩ hc
  have hCne : Nonempty C := inferInstance
  refine ⟨hH.henkin hCne, ?_, ?_, fun φ hφ v => hH.realize_of_mem hCne (hsH hφ) v⟩
  · show Countable (Quotient hH.setoid)
    infer_instance
  · intro a
    induction a using Quotient.inductionOn with
    | h c => exact ⟨c, rfl⟩

/-! ### The converse: satisfiable sets lie in a consistency property -/

namespace Tm

/-- Constants occurring in a term. -/
def consts : Tm C → Set C
  | var _ => ∅
  | con c => {c}

theorem consts_subst (x : ℕ) (c : C) (t : Tm C) : (t.subst x c).consts ⊆ t.consts ∪ {c} := by
  cases t with
  | var y =>
    by_cases hy : y = x
    · simp [subst, hy, consts]
    · simp [subst, hy, consts]
  | con d => simp [subst, consts]

end Tm

namespace Fml

/-- Constants occurring in a formula. -/
def consts : Fml σ C → Set C
  | rel _ t => ⋃ i, (t i).consts
  | eq t u => t.consts ∪ u.consts
  | neg φ => φ.consts
  | conj φs => ⋃ n, (φs n).consts
  | all _ φ => φ.consts

theorem consts_subst (x : ℕ) (c : C) (φ : Fml σ C) :
    (φ.subst x c).consts ⊆ φ.consts ∪ {c} := by
  induction φ with
  | rel r t =>
    intro z hz
    simp only [subst, consts, Set.mem_iUnion] at hz
    obtain ⟨i, hi⟩ := hz
    rcases Tm.consts_subst x c _ hi with h | h
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)
    · exact Or.inr h
  | eq t u =>
    intro z hz
    simp only [subst, consts, Set.mem_union] at hz
    rcases hz with h | h
    · rcases Tm.consts_subst x c _ h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rcases Tm.consts_subst x c _ h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | neg φ ih => exact ih
  | conj φs ih =>
    intro z hz
    simp only [subst, consts, Set.mem_iUnion] at hz
    obtain ⟨n, hn⟩ := hz
    rcases ih n hn with h | h
    · exact Or.inl (Set.mem_iUnion.mpr ⟨n, h⟩)
    · exact Or.inr h
  | all y φ ih =>
    by_cases hy : y = x
    · subst hy
      intro z hz
      simp only [subst, ite_true, consts] at hz
      exact Or.inl hz
    · intro z hz
      simp only [subst, hy, ite_false, consts] at hz
      exact ih hz

end Fml

/-- Redefine the value of one constant. -/
abbrev Interp.setCon [DecidableEq C] (M : Interp σ C) (c : C) (a : M.dom) : Interp σ C :=
  { M with con := Function.update M.con c a }

theorem Fml.realize_setCon [DecidableEq C] (M : Interp σ C) (c : C) (a : M.dom) (φ : Fml σ C)
    (hc : c ∉ φ.consts) (v : ℕ → M.dom) :
    φ.Realize (M.setCon c a) v ↔ φ.Realize M v := by
  have ht : ∀ (v : ℕ → M.dom) (t : Tm C), c ∉ t.consts →
      (M.setCon c a).eval v t = M.eval v t := by
    intro v t h
    cases t with
    | var y => rfl
    | con d =>
      have hd : d ≠ c := fun hdc => h (by simp [Tm.consts, hdc])
      simp [Interp.eval, Function.update_of_ne hd]
  induction φ generalizing v with
  | rel r t =>
    have : (fun i => (M.setCon c a).eval v (t i)) = fun i => M.eval v (t i) :=
      funext fun i => ht v _ (fun h => hc (Set.mem_iUnion.mpr ⟨i, h⟩))
    show M.rel r (fun i => (M.setCon c a).eval v (t i)) ↔ M.rel r (fun i => M.eval v (t i))
    rw [this]
  | eq t u =>
    have h1 := ht v t (fun h => hc (Or.inl h))
    have h2 := ht v u (fun h => hc (Or.inr h))
    show (M.setCon c a).eval v t = (M.setCon c a).eval v u ↔ M.eval v t = M.eval v u
    rw [h1, h2]
  | neg φ ih => exact not_congr (ih hc v)
  | conj φs ih =>
    refine forall_congr' fun n => ?_
    exact ih n (fun h => hc (Set.mem_iUnion.mpr ⟨n, h⟩)) v
  | all y φ ih =>
    refine forall_congr' fun b => ?_
    exact ih hc _

/-- Constants occurring in a set of formulas. -/
def usedConsts (t : Set (Fml σ C)) : Set C := ⋃ φ ∈ t, φ.consts

theorem consts_subset_usedConsts {t : Set (Fml σ C)} {φ : Fml σ C} (h : φ ∈ t) :
    φ.consts ⊆ usedConsts t :=
  Set.subset_biUnion_of_mem (u := fun φ => φ.consts) h

theorem usedConsts_insert (φ : Fml σ C) (t : Set (Fml σ C)) :
    usedConsts (insert φ t) = φ.consts ∪ usedConsts t := by
  simp [usedConsts]

variable (σ C) in
/-- The family of satisfiable sets of sentences which leave infinitely many constants unused. -/
def satFamily : Set (Set (Fml σ C)) :=
  {t | (∀ φ ∈ t, φ.Closed) ∧ (usedConsts t)ᶜ.Infinite ∧
    ∃ (M : Interp σ C) (v : ℕ → M.dom), ∀ φ ∈ t, φ.Realize M v}

theorem insert_mem_satFamily {t : Set (Fml σ C)} (ht : t ∈ satFamily σ C) {φ : Fml σ C}
    (hcl : φ.Closed) (F : Set C) (hF : F.Finite) (hφ : φ.consts ⊆ usedConsts t ∪ F)
    (M : Interp σ C) (v : ℕ → M.dom) (hM : ∀ ψ ∈ t, ψ.Realize M v) (hφM : φ.Realize M v) :
    insert φ t ∈ satFamily σ C := by
  obtain ⟨hcl', hinf, -⟩ := ht
  refine ⟨?_, ?_, M, v, ?_⟩
  · intro ψ hψ
    rcases hψ with rfl | hψ
    · exact hcl
    · exact hcl' ψ hψ
  · refine Set.Infinite.mono ?_ (hinf.sdiff hF)
    intro z hz
    simp only [usedConsts_insert, Set.mem_compl_iff, Set.mem_union, not_or]
    refine ⟨fun hzφ => ?_, hz.1⟩
    rcases hφ hzφ with h | h
    · exact hz.1 h
    · exact hz.2 h
  · intro ψ hψ
    rcases hψ with rfl | hψ
    · exact hφM
    · exact hM ψ hψ

theorem realize_gRel (M : Interp σ C) (r : σ.Rel) (a : Fin (σ.arity r) → C) (v : ℕ → M.dom) :
    (gRel r a).Realize M v ↔ M.rel r (fun i => M.con (a i)) := Iff.rfl

theorem realize_gEq (M : Interp σ C) (c d : C) (v : ℕ → M.dom) :
    (gEq c d).Realize M v ↔ M.con c = M.con d := Iff.rfl

theorem closed_gRel (r : σ.Rel) (a : Fin (σ.arity r) → C) : (gRel r a : Fml σ C).Closed := by
  simp [gRel, Fml.Closed, Fml.fv, Tm.fv]

theorem closed_gEq (c d : C) : (gEq c d : Fml σ C).Closed := by
  simp [gEq, Fml.Closed, Fml.fv, Tm.fv]

theorem consts_gEq (c d : C) : (gEq c d : Fml σ C).consts = {c, d} := by
  ext z
  simp [gEq, Fml.consts, Tm.consts, or_comm]

theorem consts_gRel (r : σ.Rel) (a : Fin (σ.arity r) → C) :
    (gRel r a : Fml σ C).consts = Set.range a := by
  ext z
  simp [gRel, Fml.consts, Tm.consts, eq_comm]

open Classical in
/-- Satisfiable sets of sentences leaving infinitely many constants unused form a consistency
property. -/
theorem consistencyProperty_satFamily : ConsistencyProperty (satFamily σ C) where
  closed := fun t ht => ht.1
  atom_rel := by
    rintro t ⟨-, -, M, v, hM⟩ r a h1 h2
    have h := hM _ h2
    simp only [Fml.Realize] at h
    exact h (hM _ h1)
  atom_eq := by
    rintro t ⟨-, -, M, v, hM⟩ c d h1 h2
    have h := hM _ h2
    simp only [Fml.Realize] at h
    exact h (hM _ h1)
  refl := by
    intro t ht c
    obtain ⟨-, -, M, v, hM⟩ := id ht
    exact insert_mem_satFamily ht (closed_gEq c c) {c} (Set.finite_singleton c)
      (by rw [consts_gEq]; intro z hz; simp at hz; simp [hz]) M v hM rfl
  subst_rel := by
    intro t ht r a i d h1 h2
    obtain ⟨-, -, M, v, hM⟩ := id ht
    have hcon : M.con (a i) = M.con d := hM _ h2
    refine insert_mem_satFamily ht (closed_gRel r _) {d} (Set.finite_singleton d) ?_ M v hM ?_
    · rw [consts_gRel]
      rintro z ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj; right; simp
      · left
        have := consts_subset_usedConsts h1
        rw [consts_gRel] at this
        simpa [Function.update_of_ne hj] using this ⟨j, rfl⟩
    · have h1' := hM _ h1
      have : (fun j => M.con (Function.update a i d j)) = fun j => M.con (a j) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hcon]
        · simp [Function.update_of_ne hj]
      show M.rel r (fun j => M.con (Function.update a i d j))
      rw [this]
      exact h1'
  subst_eq := by
    intro t ht c d e h1 h2
    obtain ⟨-, -, M, v, hM⟩ := id ht
    have h1' : M.con c = M.con d := hM _ h1
    have h2' : M.con c = M.con e := hM _ h2
    exact insert_mem_satFamily ht (closed_gEq d e) {d, e} (Set.toFinite _)
      (by rw [consts_gEq]; exact Set.subset_union_right) M v hM (h1'.symm.trans h2')
  negneg := by
    intro t ht φ h
    obtain ⟨hcl, -, M, v, hM⟩ := id ht
    refine insert_mem_satFamily ht (Fml.closed_neg_iff.mp (Fml.closed_neg_iff.mp (hcl _ h))) ∅ Set.finite_empty ?_ M v hM ?_
    · exact (consts_subset_usedConsts h).trans Set.subset_union_left
    · have := hM _ h
      simp only [Fml.Realize] at this
      exact not_not.mp this
  conj_pos := by
    intro t ht φs h n
    obtain ⟨hcl, -, M, v, hM⟩ := id ht
    refine insert_mem_satFamily ht (Fml.closed_conj_iff.mp (hcl _ h) n) ∅ Set.finite_empty ?_ M v
      hM (hM _ h n)
    exact (Set.subset_iUnion (fun n => (φs n).consts) n).trans
      ((consts_subset_usedConsts h).trans Set.subset_union_left)
  conj_neg := by
    intro t ht φs h
    obtain ⟨hcl, -, M, v, hM⟩ := id ht
    have h1 := hM _ h
    simp only [Fml.Realize] at h1
    obtain ⟨n, hn⟩ := not_forall.mp h1
    refine ⟨n, insert_mem_satFamily ht (Fml.closed_neg_iff.mpr
      (Fml.closed_conj_iff.mp (Fml.closed_neg_iff.mp (hcl _ h)) n)) ∅ Set.finite_empty ?_ M v hM hn⟩
    exact (Set.subset_iUnion (fun n => (φs n).consts) n).trans
      ((consts_subset_usedConsts h).trans Set.subset_union_left)
  all_pos := by
    intro t ht x φ h c
    obtain ⟨hcl, -, M, v, hM⟩ := id ht
    refine insert_mem_satFamily ht (Fml.closed_subst (hcl _ h) c) {c} (Set.finite_singleton c) ?_
      M v hM ((Fml.realize_subst M x c φ v).mpr (hM _ h (M.con c)))
    intro z hz
    rcases Fml.consts_subst x c φ hz with h' | h'
    · exact Or.inl (consts_subset_usedConsts h h')
    · exact Or.inr h'
  all_neg := by
    intro t ht x φ h
    obtain ⟨hcl, hinf, M, v, hM⟩ := id ht
    obtain ⟨c, hc⟩ := hinf.nonempty
    have h1 := hM _ h
    simp only [Fml.Realize] at h1
    obtain ⟨a, ha⟩ := not_forall.mp h1
    have hall : φ.consts ⊆ usedConsts t := by
      simpa [Fml.consts] using consts_subset_usedConsts h
    have hφc : c ∉ φ.consts := fun hmem => hc (hall hmem)
    have hMt : ∀ ψ ∈ t, ψ.Realize (M.setCon c a) v := by
      intro ψ hψ
      exact (Fml.realize_setCon M c a ψ (fun hm => hc (consts_subset_usedConsts hψ hm)) v).mpr
        (hM ψ hψ)
    refine ⟨c, insert_mem_satFamily ht
      (Fml.closed_neg_iff.mpr (Fml.closed_subst (Fml.closed_neg_iff.mp (hcl _ h)) c)) {c}
      (Set.finite_singleton c) ?_ (M.setCon c a) v hMt ?_⟩
    · intro z hz
      rcases Fml.consts_subst x c φ hz with h' | h'
      · exact Or.inl (hall h')
      · exact Or.inr h'
    · show ¬ (φ.subst x c).Realize (M.setCon c a) v
      rw [Fml.realize_subst]
      have hcon : (M.setCon c a).con c = a := by simp [Interp.setCon]
      rw [hcon, Fml.realize_setCon M c a φ hφc]
      exact ha

/-- **Completeness criterion for countable fragments** (Barwise): a countable set `T` of sentences
of `L_{ω₁,ω}(C)` which leaves infinitely many constants of `C` unused is satisfiable if and only if
it belongs to some consistency property. -/
theorem satisfiable_iff_exists_consistencyProperty [Countable σ.Rel] [Countable C] [Nonempty C]
    {T : Set (Fml σ C)} (hcl : ∀ φ ∈ T, φ.Closed) (hT : T.Countable)
    (hfree : (usedConsts T)ᶜ.Infinite) :
    (∃ (M : Interp σ C) (v : ℕ → M.dom), ∀ φ ∈ T, φ.Realize M v) ↔
      ∃ S : Set (Set (Fml σ C)), ConsistencyProperty S ∧ T ∈ S := by
  constructor
  · rintro ⟨M, v, hM⟩
    exact ⟨satFamily σ C, consistencyProperty_satFamily, hcl, hfree, M, v, hM⟩
  · rintro ⟨S, hS, hTS⟩
    obtain ⟨M, -, -, hM⟩ := model_existence hS hTS hT
    exact ⟨M, fun _ => Classical.choice M.nonempty, fun φ hφ => hM φ hφ _⟩

/-- **Downward Löwenheim-Skolem for countable fragments of `L_{ω₁,ω}`**: a satisfiable countable
set of sentences leaving infinitely many constants unused has a countable model all of whose
elements are named by constants. -/
theorem exists_countable_model [Countable σ.Rel] [Countable C] [Nonempty C]
    {T : Set (Fml σ C)} (hcl : ∀ φ ∈ T, φ.Closed) (hT : T.Countable)
    (hfree : (usedConsts T)ᶜ.Infinite)
    (hsat : ∃ (M : Interp σ C) (v : ℕ → M.dom), ∀ φ ∈ T, φ.Realize M v) :
    ∃ M : Interp σ C, Countable M.dom ∧ (∀ a : M.dom, ∃ c : C, M.con c = a) ∧
      ∀ φ ∈ T, ∀ v : ℕ → M.dom, φ.Realize M v := by
  obtain ⟨S, hS, hTS⟩ := (satisfiable_iff_exists_consistencyProperty hcl hT hfree).mp hsat
  exact model_existence hS hTS hT

end

end BarwiseCompactness
