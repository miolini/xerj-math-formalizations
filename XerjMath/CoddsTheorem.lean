module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Codd's Theorem (Equivalence of Relational Algebra and Relational Calculus)

This file formalizes **Codd's theorem** (1972) for finite relational databases:
positional **relational algebra** (`RA`) and **domain-independent relational calculus** (`RC`)
have the exact same expressive power under active-domain semantics.

## Main results

- `CoddsTheorem.Database`: finite relational database over relation symbols `Rel` with
  arities `arity : Rel → ℕ` and domain `D`.
- `CoddsTheorem.RA`: positional relational algebra with base relations, constants,
  equality/constant selection, injective projection, Cartesian product, union, difference,
  and column renaming.
- `CoddsTheorem.RC`: first-order relational calculus with truth, atomic relations, equality,
  constant equality, negation, conjunction, disjunction, and existential quantification.
- `CoddsTheorem.RC.IsDomainIndependent`: semantic domain-independence predicate.
- `CoddsTheorem.codd_ra_to_rc`: every `RA` expression `e : RA Rel arity D k` translates to a
  **domain-independent** `RC` formula `raToRC e` with the exact same semantics on all tuples.
- `CoddsTheorem.codd_rc_to_ra`: every `RC` formula `φ` (with free variables `< k`)
  translates to an `RA` expression `rcToRA DB cs k φ` with the exact same active-domain
  semantics (and for domain-independent `φ`, the exact same semantics over any finite domain
  containing the active domain and formula constants).
-/

public section

namespace CoddsTheorem

/-- A finite relational database over relation symbols `Rel` with arities `arity : Rel → ℕ`
and value domain `D`. -/
structure Database (Rel : Type*) (arity : Rel → ℕ) (D : Type*) where
  /-- Each relation symbol `R` maps to a finite set of `arity R`-tuples over `D`. -/
  rel : ∀ R : Rel, Finset (Fin (arity R) → D)

section RelationalAlgebra

variable {Rel : Type*} {arity : Rel → ℕ} {D : Type*}

/-- Positional **Relational Algebra** expressions of output arity `k : ℕ`. -/
inductive RA (Rel : Type*) (arity : Rel → ℕ) (D : Type*) : ℕ → Type _ where
  | rel (R : Rel) : RA Rel arity D (arity R)
  | const (c : D) : RA Rel arity D 1
  | selectEq {k : ℕ} (i j : Fin k) (e : RA Rel arity D k) : RA Rel arity D k
  | selectConst {k : ℕ} (i : Fin k) (c : D) (e : RA Rel arity D k) : RA Rel arity D k
  | project {k k' : ℕ} (π : Fin k' → Fin k) (hπ : Function.Injective π)
      (e : RA Rel arity D k) : RA Rel arity D k'
  | prod {k₁ k₂ : ℕ} (e₁ : RA Rel arity D k₁) (e₂ : RA Rel arity D k₂) :
      RA Rel arity D (k₁ + k₂)
  | union {k : ℕ} (e₁ e₂ : RA Rel arity D k) : RA Rel arity D k
  | diff {k : ℕ} (e₁ e₂ : RA Rel arity D k) : RA Rel arity D k
  | rename {k : ℕ} (σ : Fin k ≃ Fin k) (e : RA Rel arity D k) : RA Rel arity D k

/-- Evaluate a relational algebra expression `e : RA Rel arity D k` on database `DB`,
returning a finite set of `k`-tuples. -/
noncomputable def RA.eval [DecidableEq D] (DB : Database Rel arity D) :
    ∀ {k : ℕ}, RA Rel arity D k → Finset (Fin k → D)
  | _, .rel R => DB.rel R
  | _, .const c => {fun _ => c}
  | _, .selectEq i j e => (e.eval DB).filter fun t => t i = t j
  | _, .selectConst i c e => (e.eval DB).filter fun t => t i = c
  | _, .project π _ e => (e.eval DB).image fun t i => t (π i)
  | _, .prod e₁ e₂ =>
      ((e₁.eval DB) ×ˢ (e₂.eval DB)).image fun p => Fin.append p.1 p.2
  | _, .union e₁ e₂ => e₁.eval DB ∪ e₂.eval DB
  | _, .diff e₁ e₂ => e₁.eval DB \ e₂.eval DB
  | _, .rename σ e => (e.eval DB).image fun t i => t (σ i)

end RelationalAlgebra

section RelationalCalculus

/-- First-order **Relational Calculus** formulas with `ℕ`-indexed variables. -/
inductive RC (Rel : Type*) (arity : Rel → ℕ) (D : Type*) : Type _ where
  | tt : RC Rel arity D
  | atom (R : Rel) (args : Fin (arity R) → ℕ) : RC Rel arity D
  | eq (x y : ℕ) : RC Rel arity D
  | eqConst (x : ℕ) (c : D) : RC Rel arity D
  | neg (φ : RC Rel arity D) : RC Rel arity D
  | conj (φ ψ : RC Rel arity D) : RC Rel arity D
  | disj (φ ψ : RC Rel arity D) : RC Rel arity D
  | exists_ (x : ℕ) (φ : RC Rel arity D) : RC Rel arity D

variable {Rel : Type*} {arity : Rel → ℕ} {D : Type*}

/-- Constants appearing in a relational calculus formula `φ`. -/
def RC.consts [DecidableEq D] : RC Rel arity D → Finset D
  | .tt => ∅
  | .atom _ _ => ∅
  | .eq _ _ => ∅
  | .eqConst _ c => {c}
  | .neg φ => φ.consts
  | .conj φ ψ => φ.consts ∪ ψ.consts
  | .disj φ ψ => φ.consts ∪ ψ.consts
  | .exists_ _ φ => φ.consts

/-- Free variables of a relational calculus formula `φ`. -/
def RC.freeVars : RC Rel arity D → Finset ℕ
  | .tt => ∅
  | .atom _ args => Finset.univ.image args
  | .eq x y => {x, y}
  | .eqConst x _ => {x}
  | .neg φ => φ.freeVars
  | .conj φ ψ => φ.freeVars ∪ ψ.freeVars
  | .disj φ ψ => φ.freeVars ∪ ψ.freeVars
  | .exists_ x φ => φ.freeVars.erase x

/-- Active domain of a finite database `DB` (all values occurring in any tuple of any relation). -/
noncomputable def Database.activeDom [Fintype Rel] [DecidableEq D]
    (DB : Database Rel arity D) : Finset D :=
  Finset.univ.biUnion fun R => (DB.rel R).biUnion fun t => Finset.univ.image t

lemma Database.mem_activeDom_of_rel [Fintype Rel] [DecidableEq D]
    (DB : Database Rel arity D) {R : Rel} {t : Fin (arity R) → D}
    (ht : t ∈ DB.rel R) (i : Fin (arity R)) :
    t i ∈ DB.activeDom := by
  simp only [Database.activeDom, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨R, t, ht, i, rfl⟩

/-- Every tuple in `(e.eval DB)` has all its entries in `DB.activeDom` (or constants of `e`). -/
def RA.consts [DecidableEq D] : ∀ {k : ℕ}, RA Rel arity D k → Finset D
  | _, .rel _ => ∅
  | _, .const c => {c}
  | _, .selectEq _ _ e => e.consts
  | _, .selectConst _ c e => insert c e.consts
  | _, .project _ _ e => e.consts
  | _, .prod e₁ e₂ => e₁.consts ∪ e₂.consts
  | _, .union e₁ e₂ => e₁.consts ∪ e₂.consts
  | _, .diff e₁ e₂ => e₁.consts ∪ e₂.consts
  | _, .rename _ e => e.consts

lemma RA.eval_mem_activeDom [Fintype Rel] [DecidableEq D] (DB : Database Rel arity D) :
    ∀ {k : ℕ} (e : RA Rel arity D k) {t : Fin k → D},
      t ∈ e.eval DB → ∀ i : Fin k, t i ∈ DB.activeDom ∪ e.consts
  | _, .rel R, t, ht, i =>
    Finset.mem_union_left _ (DB.mem_activeDom_of_rel ht i)
  | _, .const c, t, ht, i => by
    simp only [RA.eval, Finset.mem_singleton] at ht
    subst ht
    simp [RA.consts]
  | _, .selectEq _ _ e, t, ht, i => by
    simp only [RA.eval, Finset.mem_filter] at ht
    exact RA.eval_mem_activeDom DB e ht.1 i
  | _, .selectConst _ c e, t, ht, i => by
    simp only [RA.eval, Finset.mem_filter] at ht
    have h := RA.eval_mem_activeDom DB e ht.1 i
    simp only [RA.consts, Finset.mem_union, Finset.mem_insert] at h ⊢
    rcases h with h | h <;> [left; right] <;> simp [h]
  | _, .project π _ e, t, ht, i => by
    simp only [RA.eval, Finset.mem_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact RA.eval_mem_activeDom DB e hs (π i)
  | _, .prod e₁ e₂, t, ht, i => by
    simp only [RA.eval, Finset.mem_image, Finset.mem_product] at ht
    obtain ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, rfl⟩ := ht
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      have h := RA.eval_mem_activeDom DB e₁ ht₁ j
      simp only [RA.consts, Finset.mem_union] at h ⊢
      rcases h with h | h <;> tauto
    · simp only [Fin.append_right]
      have h := RA.eval_mem_activeDom DB e₂ ht₂ j
      simp only [RA.consts, Finset.mem_union] at h ⊢
      rcases h with h | h <;> tauto
  | _, .union e₁ e₂, t, ht, i => by
    simp only [RA.eval, Finset.mem_union] at ht
    rcases ht with ht | ht
    · have h := RA.eval_mem_activeDom DB e₁ ht i
      simp only [RA.consts, Finset.mem_union] at h ⊢; tauto
    · have h := RA.eval_mem_activeDom DB e₂ ht i
      simp only [RA.consts, Finset.mem_union] at h ⊢; tauto
  | _, .diff e₁ e₂, t, ht, i => by
    simp only [RA.eval, Finset.mem_sdiff] at ht
    have h := RA.eval_mem_activeDom DB e₁ ht.1 i
    simp only [RA.consts, Finset.mem_union] at h ⊢; tauto
  | _, .rename σ e, t, ht, i => by
    simp only [RA.eval, Finset.mem_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact RA.eval_mem_activeDom DB e hs (σ i)

/-- Evaluate a relational calculus formula `φ` on `DB` over a finite domain `dom : Finset D`
under variable assignment `env : ℕ → D`. -/
def RC.eval [DecidableEq D] (DB : Database Rel arity D) (dom : Finset D) :
    (ℕ → D) → RC Rel arity D → Prop
  | _, .tt => True
  | env, .atom R args => (fun i => env (args i)) ∈ DB.rel R
  | env, .eq x y => env x = env y
  | env, .eqConst x c => env x = c
  | env, .neg φ => ¬φ.eval DB dom env
  | env, .conj φ ψ => φ.eval DB dom env ∧ ψ.eval DB dom env
  | env, .disj φ ψ => φ.eval DB dom env ∨ ψ.eval DB dom env
  | env, .exists_ x φ => ∃ d ∈ dom, φ.eval DB dom (Function.update env x d)

/-- Active-domain evaluation of `φ` on `DB` (domain `DB.activeDom ∪ φ.consts`). -/
noncomputable def RC.evalActive [Fintype Rel] [DecidableEq D]
    (DB : Database Rel arity D) (env : ℕ → D) (φ : RC Rel arity D) : Prop :=
  φ.eval DB (DB.activeDom ∪ φ.consts) env

/-- A relational calculus formula `φ` is **domain-independent** if for every database `DB`,
every two finite domains `dom₁, dom₂` containing `DB.activeDom ∪ φ.consts`, and every
assignment `env` mapping `φ.freeVars` into `dom₁ ∩ dom₂`, `φ` has the same truth value
over `dom₁` and `dom₂`. -/
def RC.IsDomainIndependent [Fintype Rel] [DecidableEq D] (φ : RC Rel arity D) : Prop :=
  ∀ (DB : Database Rel arity D) (dom₁ dom₂ : Finset D),
    DB.activeDom ∪ φ.consts ⊆ dom₁ →
    DB.activeDom ∪ φ.consts ⊆ dom₂ →
    ∀ env : ℕ → D, (∀ x ∈ φ.freeVars, env x ∈ dom₁ ∧ env x ∈ dom₂) →
      (φ.eval DB dom₁ env ↔ φ.eval DB dom₂ env)

/-- Evaluation of `φ` depends only on `env` restricted to `φ.freeVars`. -/
lemma RC.eval_congr_freeVars [DecidableEq D] (DB : Database Rel arity D) (dom : Finset D)
    {φ : RC Rel arity D} {env₁ env₂ : ℕ → D}
    (h : ∀ x ∈ φ.freeVars, env₁ x = env₂ x) :
    φ.eval DB dom env₁ ↔ φ.eval DB dom env₂ := by
  induction φ generalizing env₁ env₂ with
  | tt => simp [RC.eval]
  | atom R args =>
    simp only [RC.eval]
    have heq : (fun i => env₁ (args i)) = fun i => env₂ (args i) := by
      ext i; exact h (args i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [heq]
  | eq x y =>
    simp only [RC.eval]
    rw [h x (by simp [RC.freeVars]), h y (by simp [RC.freeVars])]
  | eqConst x c =>
    simp only [RC.eval]
    rw [h x (by simp [RC.freeVars])]
  | neg φ ih =>
    simp only [RC.eval]
    exact not_congr (ih fun x hx => h x hx)
  | conj φ ψ ih1 ih2 =>
    simp only [RC.eval]
    exact and_congr (ih1 fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 fun x hx => h x (Finset.mem_union_right _ hx))
  | disj φ ψ ih1 ih2 =>
    simp only [RC.eval]
    exact or_congr (ih1 fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 fun x hx => h x (Finset.mem_union_right _ hx))
  | exists_ x φ ih =>
    simp only [RC.eval]
    refine exists_congr fun d => and_congr_right fun _ => ih fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)

end RelationalCalculus

section RAToRC

variable {Rel : Type*} {arity : Rel → ℕ} {D : Type*}

/-- Shift all free and bound variables in an `RC` formula by `d : ℕ`. -/
def RC.shiftVars (d : ℕ) : RC Rel arity D → RC Rel arity D
  | .tt => .tt
  | .atom R args => .atom R (fun i => args i + d)
  | .eq x y => .eq (x + d) (y + d)
  | .eqConst x c => .eqConst (x + d) c
  | .neg φ => .neg (φ.shiftVars d)
  | .conj φ ψ => .conj (φ.shiftVars d) (ψ.shiftVars d)
  | .disj φ ψ => .disj (φ.shiftVars d) (ψ.shiftVars d)
  | .exists_ x φ => .exists_ (x + d) (φ.shiftVars d)

lemma RC.consts_shiftVars [DecidableEq D] (d : ℕ) (φ : RC Rel arity D) :
    (φ.shiftVars d).consts = φ.consts := by
  induction φ with
  | tt => rfl
  | atom => rfl
  | eq => rfl
  | eqConst => rfl
  | neg φ ih => exact ih
  | conj φ ψ ih1 ih2 => simp [RC.shiftVars, RC.consts, ih1, ih2]
  | disj φ ψ ih1 ih2 => simp [RC.shiftVars, RC.consts, ih1, ih2]
  | exists_ _ φ ih => exact ih

lemma RC.freeVars_shiftVars (d : ℕ) (φ : RC Rel arity D) :
    (φ.shiftVars d).freeVars = φ.freeVars.image (· + d) := by
  induction φ with
  | tt => simp [RC.shiftVars, RC.freeVars]
  | atom R args =>
    ext y
    simp [RC.shiftVars, RC.freeVars]
  | eq x y =>
    ext z; simp [RC.shiftVars, RC.freeVars]
  | eqConst x c =>
    ext z; simp [RC.shiftVars, RC.freeVars]
  | neg φ ih => exact ih
  | conj φ ψ ih1 ih2 =>
    simp [RC.shiftVars, RC.freeVars, ih1, ih2, Finset.image_union]
  | disj φ ψ ih1 ih2 =>
    simp [RC.shiftVars, RC.freeVars, ih1, ih2, Finset.image_union]
  | exists_ x φ ih =>
    ext z
    simp only [RC.shiftVars, RC.freeVars, ih, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hzx, y, hy, rfl⟩
      exact ⟨y, ⟨fun hyx => hzx (by subst hyx; rfl), hy⟩, rfl⟩
    · rintro ⟨y, ⟨hyx, hy⟩, rfl⟩
      exact ⟨fun h => hyx (by omega), y, hy, rfl⟩

lemma RC.eval_shiftVars [DecidableEq D] (DB : Database Rel arity D) (dom : Finset D)
    (d : ℕ) (env : ℕ → D) (φ : RC Rel arity D) :
    (φ.shiftVars d).eval DB dom env ↔ φ.eval DB dom (fun i => env (i + d)) := by
  induction φ generalizing env with
  | tt => simp [RC.shiftVars, RC.eval]
  | atom R args => simp [RC.shiftVars, RC.eval]
  | eq x y => simp [RC.shiftVars, RC.eval]
  | eqConst x c => simp [RC.shiftVars, RC.eval]
  | neg φ ih => simp [RC.shiftVars, RC.eval, ih]
  | conj φ ψ ih1 ih2 => simp [RC.shiftVars, RC.eval, ih1, ih2]
  | disj φ ψ ih1 ih2 => simp [RC.shiftVars, RC.eval, ih1, ih2]
  | exists_ x φ ih =>
    simp only [RC.shiftVars, RC.eval]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    rw [ih]
    refine RC.eval_congr_freeVars DB dom fun y _ => ?_
    by_cases hy : y = x
    · subst hy; simp
    · simp [Function.update_of_ne hy, Function.update_of_ne (by omega : y + d ≠ x + d)]

/-- Wrap existential quantifiers `∃ v_d ... v_{d+k-1}` around `φ`. -/
def existsShiftBlock (d : ℕ) : ℕ → RC Rel arity D → RC Rel arity D
  | 0, φ => φ
  | k + 1, φ => .exists_ (d + k) (existsShiftBlock d k φ)

lemma consts_existsShiftBlock [DecidableEq D] (d k : ℕ) (φ : RC Rel arity D) :
    (existsShiftBlock d k φ).consts = φ.consts := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

lemma freeVars_existsShiftBlock (d k : ℕ) (φ : RC Rel arity D) {x : ℕ} :
    x ∈ (existsShiftBlock d k φ).freeVars ↔ x ∈ φ.freeVars ∧ ¬(d ≤ x ∧ x < d + k) := by
  induction k with
  | zero => simp [existsShiftBlock]
  | succ k ih =>
    simp only [existsShiftBlock, RC.freeVars, Finset.mem_erase, ih]
    constructor
    · rintro ⟨hne, hmem, hnot⟩
      exact ⟨hmem, fun ⟨h1, h2⟩ => hnot ⟨h1, by omega⟩⟩
    · rintro ⟨hmem, hnot⟩
      exact ⟨by omega, hmem, fun ⟨h1, h2⟩ => hnot ⟨h1, by omega⟩⟩

lemma eval_existsShiftBlock [DecidableEq D] (DB : Database Rel arity D) (dom : Finset D)
    (d k : ℕ) (env : ℕ → D) (φ : RC Rel arity D) :
    (existsShiftBlock d k φ).eval DB dom env ↔
      ∃ t : Fin k → D, (∀ i, t i ∈ dom) ∧
        φ.eval DB dom (fun m => if h : d ≤ m ∧ m < d + k then t ⟨m - d, by omega⟩ else env m) := by
  induction k generalizing env with
  | zero =>
    simp only [existsShiftBlock]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      refine (RC.eval_congr_freeVars DB dom fun m _ => ?_).mp h
      split_ifs with hm
      · omega
      · rfl
    · rintro ⟨_, _, h⟩
      refine (RC.eval_congr_freeVars DB dom fun m _ => ?_).mp h
      split_ifs with hm
      · omega
      · rfl
  | succ k ih =>
    simp only [existsShiftBlock, RC.eval]
    constructor
    · rintro ⟨a, ha, h⟩
      rw [ih] at h
      obtain ⟨t, ht, hφ⟩ := h
      refine ⟨Fin.snoc t a, fun i => Fin.lastCases (by simpa using ha) (fun j => by simpa using ht j) i, ?_⟩
      refine (RC.eval_congr_freeVars DB dom fun m _ => ?_).mp hφ
      split_ifs with hm1 hm2
      · have hlt : m - d < k := by omega
        simp [Fin.snoc, hlt]
      · exfalso; omega
      · have hmk : m = d + k := by omega
        subst hmk
        simp only [Function.update_self]
        have hidx : (⟨d + k - d, by omega⟩ : Fin (k + 1)) = Fin.last k := by
          ext; simp
        rw [hidx, Fin.snoc_last]
      · have hmk : m ≠ d + k := by omega
        simp only [Function.update_of_ne hmk]
    · rintro ⟨t, ht, hφ⟩
      refine ⟨t (Fin.last k), ht (Fin.last k), ?_⟩
      rw [ih]
      refine ⟨Fin.init t, fun j => ht j.castSucc, ?_⟩
      refine (RC.eval_congr_freeVars DB dom fun m _ => ?_).mp hφ
      split_ifs with hm1 hm2
      · simp [Fin.init_def]
      · have hmk : m = d + k := by omega
        subst hmk
        simp only [Function.update_self]
        have hidx : (⟨d + k - d, by omega⟩ : Fin (k + 1)) = Fin.last k := by
          ext; simp
        rw [hidx]
      · exfalso; omega
      · have hmk : m ≠ d + k := by omega
        simp only [Function.update_of_ne hmk]

/-- Conjoin `∧_{i : Fin k'} (v_{i} = v_{π i + k'})` for projection/renaming. -/
def eqProjBlock {k : ℕ} (k' : ℕ) (π : Fin k' → Fin k) : RC Rel arity D :=
  (List.finRange k').foldr (fun i acc => .conj (.eq i.1 ((π i).1 + k')) acc) .tt

lemma consts_eqProjBlock [DecidableEq D] {k : ℕ} (k' : ℕ) (π : Fin k' → Fin k) :
    (eqProjBlock (Rel := Rel) (arity := arity) (D := D) k' π).consts = (∅ : Finset D) := by
  unfold eqProjBlock
  induction List.finRange k' with
  | nil => rfl
  | cons i l ih => simp [RC.consts, ih]

lemma eval_eqProjBlock [DecidableEq D] (DB : Database Rel arity D) (dom : Finset D)
    {k k' : ℕ} (π : Fin k' → Fin k) (env : ℕ → D) :
    (eqProjBlock k' π).eval DB dom env ↔ ∀ i : Fin k', env i.1 = env ((π i).1 + k') := by
  unfold eqProjBlock
  have hlist : ∀ (l : List (Fin k')),
      (l.foldr (fun i acc => RC.conj (RC.eq i.1 ((π i).1 + k')) acc) RC.tt).eval DB dom env ↔
        ∀ i ∈ l, env i.1 = env ((π i).1 + k') := by
    intro l
    induction l with
    | nil => simp [RC.eval]
    | cons a t ih => simp [RC.eval, ih]
  rw [hlist]
  simp

/-- Translate a relational algebra expression `e : RA Rel arity D k` to a
domain-independent relational calculus formula `raToRC e` with free variables in `{0, ..., k - 1}`. -/
def raToRC : ∀ {k : ℕ}, RA Rel arity D k → RC Rel arity D
  | _, .rel R => .atom R Fin.val
  | _, .const c => .eqConst 0 c
  | _, .selectEq i j e => .conj (raToRC e) (.eq i.1 j.1)
  | _, .selectConst i c e => .conj (raToRC e) (.eqConst i.1 c)
  | k', .project (k := k) π _ e =>
      existsShiftBlock k' k (.conj ((raToRC e).shiftVars k') (eqProjBlock k' π))
  | _, .prod (k₁ := k₁) e₁ e₂ => .conj (raToRC e₁) ((raToRC e₂).shiftVars k₁)
  | _, .union e₁ e₂ => .disj (raToRC e₁) (raToRC e₂)
  | _, .diff e₁ e₂ => .conj (raToRC e₁) (.neg (raToRC e₂))
  | k, .rename σ e =>
      existsShiftBlock k k (.conj ((raToRC e).shiftVars k) (eqProjBlock k σ))

lemma raToRC_consts [DecidableEq D] : ∀ {k : ℕ} (e : RA Rel arity D k),
    (raToRC e).consts = e.consts
  | _, .rel _ => rfl
  | _, .const _ => rfl
  | _, .selectEq _ _ e => by
    simp only [raToRC, RC.consts, RA.consts, raToRC_consts e, Finset.union_empty]
  | _, .selectConst _ c e => by
    simp only [raToRC, RC.consts, RA.consts, raToRC_consts e]
    ext x; simp
  | k', .project (k := k) π _ e => by
    simp only [raToRC, consts_existsShiftBlock, RC.consts, RC.consts_shiftVars, consts_eqProjBlock,
      Finset.union_empty]
    exact raToRC_consts e
  | _, .prod e₁ e₂ => by
    simp only [raToRC, RC.consts, RC.consts_shiftVars, RA.consts, raToRC_consts e₁,
      raToRC_consts e₂]
  | _, .union e₁ e₂ => by
    simp only [raToRC, RC.consts, RA.consts, raToRC_consts e₁, raToRC_consts e₂]
  | _, .diff e₁ e₂ => by
    simp only [raToRC, RC.consts, RA.consts, raToRC_consts e₁, raToRC_consts e₂]
  | k, .rename σ e => by
    simp only [raToRC, consts_existsShiftBlock, RC.consts, RC.consts_shiftVars, consts_eqProjBlock,
      Finset.union_empty]
    exact raToRC_consts e

lemma freeVars_eqProjBlock {k k' : ℕ} (π : Fin k' → Fin k) :
    ∀ x ∈ (eqProjBlock k' π : RC Rel arity D).freeVars, x < k' + k := by
  unfold eqProjBlock
  have hlist : ∀ (l : List (Fin k')) x,
      x ∈ (l.foldr (fun i acc => RC.conj (RC.eq i.1 ((π i).1 + k')) acc)
        (RC.tt : RC Rel arity D)).freeVars → x < k' + k := by
    intro l x hx
    induction l with
    | nil => simp [RC.freeVars] at hx
    | cons a t ih =>
      simp only [List.foldr_cons, RC.freeVars, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | hx
      · omega
      · omega
      · exact ih hx
  exact hlist (List.finRange k')

lemma raToRC_freeVars_lt : ∀ {k : ℕ} (e : RA Rel arity D k) {x : ℕ},
    x ∈ (raToRC e).freeVars → x < k := by
  intro k e
  induction e with
  | rel R =>
    intro x hx
    simp only [raToRC, RC.freeVars, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact i.isLt
  | const c =>
    intro x hx
    simp only [raToRC, RC.freeVars, Finset.mem_singleton] at hx
    omega
  | selectEq i j e ih =>
    intro x hx
    simp only [raToRC, RC.freeVars, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with hx | rfl | rfl
    · exact ih hx
    · exact i.isLt
    · exact j.isLt
  | selectConst i c e ih =>
    intro x hx
    simp only [raToRC, RC.freeVars, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih hx
    · exact i.isLt
  | @project k k' π _ e ih =>
    intro x hx
    rw [raToRC, freeVars_existsShiftBlock] at hx
    obtain ⟨hx_mem, hx_not⟩ := hx
    simp only [RC.freeVars, Finset.mem_union, RC.freeVars_shiftVars, Finset.mem_image] at hx_mem
    rcases hx_mem with ⟨y, hy, rfl⟩ | hx_eq
    · have := ih hy; omega
    · have := freeVars_eqProjBlock π x hx_eq; omega
  | @prod k₁ k₂ e₁ e₂ ih1 ih2 =>
    intro x hx
    simp only [raToRC, RC.freeVars, Finset.mem_union, RC.freeVars_shiftVars,
      Finset.mem_image] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Nat.lt_add_right k₂ (ih1 hx)
    · have := ih2 hy; omega
  | union e₁ e₂ ih1 ih2 =>
    intro x hx
    simp only [raToRC, RC.freeVars, Finset.mem_union] at hx
    rcases hx with hx | hx <;> [exact ih1 hx; exact ih2 hx]
  | diff e₁ e₂ ih1 ih2 =>
    intro x hx
    simp only [raToRC, RC.freeVars, Finset.mem_union] at hx
    rcases hx with hx | hx <;> [exact ih1 hx; exact ih2 hx]
  | @rename k σ e ih =>
    intro x hx
    rw [raToRC, freeVars_existsShiftBlock] at hx
    obtain ⟨hx_mem, hx_not⟩ := hx
    simp only [RC.freeVars, Finset.mem_union, RC.freeVars_shiftVars, Finset.mem_image] at hx_mem
    rcases hx_mem with ⟨y, hy, rfl⟩ | hx_eq
    · have := ih hy; omega
    · have := freeVars_eqProjBlock σ x hx_eq; omega

/-- **Codd's Theorem (`RA → RC`, Semantic Equivalence + Domain Independence)**:
for every `RA` expression `e : RA Rel arity D k`, every finite domain `dom` containing
`DB.activeDom ∪ e.consts`, and every assignment `env : ℕ → D`,
`(raToRC e).eval DB dom env ↔ (fun i : Fin k => env i.1) ∈ e.eval DB`.
In particular, `raToRC e` is domain-independent and agrees with `e.eval DB` under
active-domain semantics. -/
theorem codd_ra_to_rc_eval [Fintype Rel] [DecidableEq D] (DB : Database Rel arity D) :
    ∀ {k : ℕ} (e : RA Rel arity D k) (dom : Finset D),
      DB.activeDom ∪ e.consts ⊆ dom →
      ∀ env : ℕ → D,
        (raToRC e).eval DB dom env ↔ (fun i : Fin k => env i.1) ∈ e.eval DB
  | _, .rel R, _, _, env => by simp [raToRC, RC.eval, RA.eval]
  | _, .const c, _, _, env => by
    simp only [raToRC, RC.eval, RA.eval, Finset.mem_singleton]
    constructor
    · intro h; ext i; rw [Fin.eq_zero i]; exact h
    · intro h; exact congrFun h 0
  | _, .selectEq i j e, dom, hdom, env => by
    simp only [raToRC, RC.eval, RA.eval, Finset.mem_filter]
    exact and_congr (codd_ra_to_rc_eval DB e dom hdom env) Iff.rfl
  | _, .selectConst i c e, dom, hdom, env => by
    have hdom' : DB.activeDom ∪ e.consts ⊆ dom := by
      refine Finset.Subset.trans ?_ hdom
      intro x hx
      simp only [RA.consts, Finset.mem_union, Finset.mem_insert] at hx ⊢
      tauto
    simp only [raToRC, RC.eval, RA.eval, Finset.mem_filter]
    exact and_congr (codd_ra_to_rc_eval DB e dom hdom' env) Iff.rfl
  | k', .project (k := k) π _ e, dom, hdom, env => by
    have hdom' : DB.activeDom ∪ e.consts ⊆ dom := hdom
    simp only [raToRC, eval_existsShiftBlock, RC.eval, RC.eval_shiftVars, eval_eqProjBlock,
      RA.eval, Finset.mem_image]
    constructor
    · rintro ⟨t, _, hφ, hproj⟩
      have he : t ∈ e.eval DB := by
        have h_eval := (codd_ra_to_rc_eval DB e dom hdom' (fun j =>
          if h : k' ≤ j + k' ∧ j + k' < k' + k then t ⟨j + k' - k', by omega⟩ else env (j + k'))).mp
          ((RC.eval_congr_freeVars DB dom fun j hj => by rfl).mp hφ)
        convert h_eval using 1
        ext j
        split_ifs with h1
        · congr 1; ext; simp
        · exfalso; have := j.isLt; omega
      refine ⟨t, he, funext fun i => ?_⟩
      have hi := hproj i
      split_ifs at hi
      · exfalso; omega
      · exfalso; omega
      · simpa using hi.symm
      · exfalso; have := (π i).isLt; omega
    · rintro ⟨t, ht, happ⟩
      refine ⟨t, fun i => hdom' (RA.eval_mem_activeDom DB e ht i), ?_, ?_⟩
      · rw [codd_ra_to_rc_eval DB e dom hdom']
        convert ht using 1
        ext j
        split_ifs with h1
        · congr 1; ext; simp
        · exfalso; have := j.isLt; omega
      · intro i
        split_ifs
        · exfalso; omega
        · exfalso; omega
        · have happ_i := congrFun happ i
          rw [← happ_i]
          congr 1; ext; simp
        · exfalso; have := (π i).isLt; omega
  | _, .prod (k₁ := k₁) (k₂ := k₂) e₁ e₂, dom, hdom, env => by
    have hdom1 : DB.activeDom ∪ e₁.consts ⊆ dom := fun x hx => by
      apply hdom; simp only [RA.consts, Finset.mem_union] at hx ⊢; tauto
    have hdom2 : DB.activeDom ∪ e₂.consts ⊆ dom := fun x hx => by
      apply hdom; simp only [RA.consts, Finset.mem_union] at hx ⊢; tauto
    simp only [raToRC, RC.eval, RC.eval_shiftVars, RA.eval, Finset.mem_image, Finset.mem_product]
    rw [codd_ra_to_rc_eval DB e₁ dom hdom1 env,
      codd_ra_to_rc_eval DB e₂ dom hdom2 (fun i => env (i + k₁))]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(fun i => env i.1, fun i => env (i.1 + k₁)), ⟨h1, h2⟩, ?_⟩
      ext i
      refine Fin.addCases (fun j => by simp) (fun j => by simp [add_comm]) i
    · rintro ⟨⟨t₁, t₂⟩, ⟨h1, h2⟩, happ⟩
      have ht1 : (fun i : Fin k₁ => env i.1) = t₁ := by
        ext j; have := congrFun happ (Fin.castAdd k₂ j); simpa using this.symm
      have ht2 : (fun i : Fin k₂ => env (i.1 + k₁)) = t₂ := by
        ext j; have := congrFun happ (Fin.natAdd k₁ j); simpa [add_comm] using this.symm
      exact ⟨ht1 ▸ h1, ht2 ▸ h2⟩
  | _, .union e₁ e₂, dom, hdom, env => by
    have hdom1 : DB.activeDom ∪ e₁.consts ⊆ dom := fun x hx => by
      apply hdom; simp only [RA.consts, Finset.mem_union] at hx ⊢; tauto
    have hdom2 : DB.activeDom ∪ e₂.consts ⊆ dom := fun x hx => by
      apply hdom; simp only [RA.consts, Finset.mem_union] at hx ⊢; tauto
    simp only [raToRC, RC.eval, RA.eval, Finset.mem_union]
    exact or_congr (codd_ra_to_rc_eval DB e₁ dom hdom1 env)
      (codd_ra_to_rc_eval DB e₂ dom hdom2 env)
  | _, .diff e₁ e₂, dom, hdom, env => by
    have hdom1 : DB.activeDom ∪ e₁.consts ⊆ dom := fun x hx => by
      apply hdom; simp only [RA.consts, Finset.mem_union] at hx ⊢; tauto
    have hdom2 : DB.activeDom ∪ e₂.consts ⊆ dom := fun x hx => by
      apply hdom; simp only [RA.consts, Finset.mem_union] at hx ⊢; tauto
    simp only [raToRC, RC.eval, RA.eval, Finset.mem_sdiff]
    exact and_congr (codd_ra_to_rc_eval DB e₁ dom hdom1 env)
      (not_congr (codd_ra_to_rc_eval DB e₂ dom hdom2 env))
  | k, .rename σ e, dom, hdom, env => by
    have hdom' : DB.activeDom ∪ e.consts ⊆ dom := hdom
    simp only [raToRC, eval_existsShiftBlock, RC.eval, RC.eval_shiftVars, eval_eqProjBlock,
      RA.eval, Finset.mem_image]
    constructor
    · rintro ⟨t, _, hφ, hproj⟩
      have he : t ∈ e.eval DB := by
        have h_eval := (codd_ra_to_rc_eval DB e dom hdom' (fun j =>
          if h : k ≤ j + k ∧ j + k < k + k then t ⟨j + k - k, by omega⟩ else env (j + k))).mp hφ
        convert h_eval using 1
        ext j
        split_ifs with h1
        · congr 1; ext; simp
        · exfalso; have := j.isLt; omega
      refine ⟨t, he, funext fun i => ?_⟩
      have hi := hproj i
      split_ifs at hi
      · exfalso; omega
      · exfalso; omega
      · simpa using hi.symm
      · exfalso; have := (σ i).isLt; omega
    · rintro ⟨t, ht, happ⟩
      refine ⟨t, fun i => hdom' (RA.eval_mem_activeDom DB e ht i), ?_, ?_⟩
      · rw [codd_ra_to_rc_eval DB e dom hdom']
        convert ht using 1
        ext j
        split_ifs with h1
        · congr 1; ext; simp
        · exfalso; have := j.isLt; omega
      · intro i
        split_ifs
        · exfalso; omega
        · exfalso; omega
        · have happ_i := congrFun happ i
          rw [← happ_i]
          congr 1; ext; simp
        · exfalso; have := (σ i).isLt; omega

/-- **Codd's Theorem (`RA → RC`)**: every relational algebra expression `e` translates to a
domain-independent relational calculus formula `raToRC e` with identical active-domain semantics. -/
theorem codd_ra_to_rc [Fintype Rel] [DecidableEq D] {k : ℕ} (e : RA Rel arity D k) :
    (raToRC e).IsDomainIndependent ∧
      ∀ (DB : Database Rel arity D) (env : ℕ → D),
        (raToRC e).evalActive DB env ↔ (fun i : Fin k => env i.1) ∈ e.eval DB := by
  refine ⟨?_, fun DB env => ?_⟩
  · intro DB dom₁ dom₂ h₁ h₂ env _
    rw [raToRC_consts e] at h₁ h₂
    rw [codd_ra_to_rc_eval DB e dom₁ h₁ env, codd_ra_to_rc_eval DB e dom₂ h₂ env]
  · exact codd_ra_to_rc_eval DB e (DB.activeDom ∪ (raToRC e).consts)
      (by rw [raToRC_consts e]) env

end RAToRC

section RCToRA

variable {Rel : Type*} {arity : Rel → ℕ} {D : Type*}

/-- Empty unary relation `∅` constructed from `diff (const d₀) (const d₀)`. -/
def emptyRA (d₀ : D) : RA Rel arity D 1 :=
  .diff (.const d₀) (.const d₀)

lemma eval_emptyRA [DecidableEq D] (DB : Database Rel arity D) (d₀ : D) :
    (emptyRA (Rel := Rel) (arity := arity) d₀).eval DB = ∅ := by
  simp [emptyRA, RA.eval]

/-- Union of a list of unary `RA` expressions. -/
def unionList (d₀ : D) : List (RA Rel arity D 1) → RA Rel arity D 1
  | [] => emptyRA d₀
  | e :: es => .union e (unionList d₀ es)

lemma eval_unionList [DecidableEq D] (DB : Database Rel arity D) (d₀ : D)
    (es : List (RA Rel arity D 1)) (t : Fin 1 → D) :
    t ∈ (unionList d₀ es).eval DB ↔ ∃ e ∈ es, t ∈ e.eval DB := by
  induction es with
  | nil => simp [unionList, eval_emptyRA]
  | cons e es ih =>
    simp only [unionList, RA.eval, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨e', he', h⟩)
      · exact ⟨e, Or.inl rfl, h⟩
      · exact ⟨e', Or.inr he', h⟩
    · rintro ⟨e', rfl | he', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e', he', h⟩

/-- Unary `RA` expression computing the active domain `DB.activeDom ∪ cs`. -/
noncomputable def adomExpr [Fintype Rel] [DecidableEq D]
    (_DB : Database Rel arity D) (cs : Finset D) (d₀ : D) : RA Rel arity D 1 :=
  let relParts : List (RA Rel arity D 1) :=
    (Finset.univ : Finset Rel).toList.flatMap fun R =>
      (List.finRange (arity R)).map fun j =>
        (RA.rel R).project (fun _ => j) (fun a b _ => by rw [Fin.eq_zero a, Fin.eq_zero b])
  let constParts : List (RA Rel arity D 1) := cs.toList.map RA.const
  unionList d₀ (relParts ++ constParts)

lemma eval_adomExpr [Fintype Rel] [DecidableEq D]
    (DB : Database Rel arity D) (cs : Finset D) (d₀ : D) (t : Fin 1 → D) :
    t ∈ (adomExpr DB cs d₀).eval DB ↔ t 0 ∈ DB.activeDom ∪ cs := by
  unfold adomExpr
  rw [eval_unionList]
  simp only [List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_map, List.mem_finRange, Finset.mem_union, Database.activeDom, Finset.mem_biUnion,
    Finset.mem_image]
  constructor
  · rintro ⟨e, ⟨R, j, he_eq⟩ | ⟨c, hc, he_eq⟩, he⟩
    · rw [← he_eq] at he
      simp only [RA.eval, Finset.mem_image] at he
      obtain ⟨s, hs, hst⟩ := he
      left
      refine ⟨R, s, hs, j, ?_⟩
      exact congrFun hst 0
    · rw [← he_eq] at he
      simp only [RA.eval, Finset.mem_singleton] at he
      right
      have h0 : t 0 = c := congrFun he 0
      rwa [h0]
  · rintro (⟨R, s, hs, j, hj⟩ | htcs)
    · refine ⟨(RA.rel R).project (fun _ => j) _, Or.inl ⟨R, j, rfl⟩, ?_⟩
      simp only [RA.eval, Finset.mem_image]
      refine ⟨s, hs, funext fun i => ?_⟩
      rw [Fin.eq_zero i, hj]
    · refine ⟨RA.const (t 0), Or.inr ⟨t 0, htcs, rfl⟩, ?_⟩
      simp only [RA.eval, Finset.mem_singleton]
      ext i; rw [Fin.eq_zero i]

/-- `k`-fold Cartesian power of a unary `RA` expression `u`. -/
def prodPower (d₀ : D) (u : RA Rel arity D 1) : ∀ k : ℕ, RA Rel arity D k
  | 0 => (RA.const d₀).project Fin.elim0 (fun a => Fin.elim0 a)
  | k + 1 => .prod (prodPower d₀ u k) u

lemma eval_prodPower [DecidableEq D] (DB : Database Rel arity D) (d₀ : D)
    (u : RA Rel arity D 1) :
    ∀ {k : ℕ} (t : Fin k → D),
      t ∈ (prodPower d₀ u k).eval DB ↔ ∀ i : Fin k, (fun _ => t i) ∈ u.eval DB
  | 0, _ => by
    simp only [IsEmpty.forall_iff, iff_true, prodPower, RA.eval, Finset.mem_image,
      Finset.mem_singleton]
    exact ⟨fun _ => d₀, rfl, funext fun i => Fin.elim0 i⟩
  | k + 1, t => by
    simp only [prodPower, RA.eval, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, rfl⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        exact (eval_prodPower DB d₀ u t₁).mp ht₁ j
      · simp only [Fin.append_right]
        convert ht₂ using 1
        ext z; rw [Fin.eq_zero j, Fin.eq_zero z]
    · intro ht
      refine ⟨(fun j => t (Fin.castAdd 1 j), fun j => t (Fin.natAdd k j)), ⟨?_, ?_⟩, ?_⟩
      · exact (eval_prodPower DB d₀ u _).mpr fun j => ht (Fin.castAdd 1 j)
      · convert ht (Fin.natAdd k 0) using 1
        ext z; rw [Fin.eq_zero z]
      · ext i
        refine Fin.addCases (fun j => by simp) (fun j => by simp) i

/-- Filter `e : RA (k + arity R)` by equality `t (args j) = t (k + j)` for all `j` with `args j < k`. -/
def filterAtomAux (R : Rel) (args : Fin (arity R) → ℕ) (k : ℕ) :
    List (Fin (arity R)) → RA Rel arity D (k + arity R) → RA Rel arity D (k + arity R)
  | [], e => e
  | j :: js, e =>
      let e' := if h : args j < k then
          .selectEq (Fin.castAdd (arity R) ⟨args j, h⟩) (Fin.natAdd k j) e
        else e
      filterAtomAux R args k js e'

lemma eval_filterAtomAux [DecidableEq D] (DB : Database Rel arity D)
    (R : Rel) (args : Fin (arity R) → ℕ) (k : ℕ) (js : List (Fin (arity R)))
    (e : RA Rel arity D (k + arity R)) (t : Fin (k + arity R) → D) :
    t ∈ (filterAtomAux R args k js e).eval DB ↔
      t ∈ e.eval DB ∧ ∀ j ∈ js, ∀ h : args j < k,
        t (Fin.castAdd (arity R) ⟨args j, h⟩) = t (Fin.natAdd k j) := by
  induction js generalizing e with
  | nil => simp [filterAtomAux]
  | cons j js ih =>
    simp only [filterAtomAux, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    by_cases h : args j < k
    · simp only [h, ↓reduceDIte, RA.eval, Finset.mem_filter]
      tauto
    · simp only [h, ↓reduceDIte]
      tauto

/-- Translate an `RC` formula `φ` (whose free variables are `< k`) into an `RA` expression
of arity `k` over active domain `DB.activeDom ∪ cs`. -/
noncomputable def rcToRA [Fintype Rel] [DecidableEq D]
    (DB : Database Rel arity D) (cs : Finset D) (d₀ : D) :
    ∀ (k : ℕ), RC Rel arity D → RA Rel arity D k
  | k, .tt => prodPower d₀ (adomExpr DB cs d₀) k
  | k, .atom R args =>
      let U := prodPower d₀ (adomExpr DB cs d₀) k
      let prodR := RA.prod U (.rel R)
      let filtered := filterAtomAux R args k (List.finRange (arity R)) prodR
      filtered.project (Fin.castAdd (arity R)) (Fin.castAdd_injective k (arity R))
  | k, .eq x y =>
      let U := prodPower d₀ (adomExpr DB cs d₀) k
      if hx : x < k then if hy : y < k then .selectEq ⟨x, hx⟩ ⟨y, hy⟩ U else U else U
  | k, .eqConst x c =>
      let U := prodPower d₀ (adomExpr DB cs d₀) k
      if hx : x < k then .selectConst ⟨x, hx⟩ c U else U
  | k, .neg φ =>
      .diff (prodPower d₀ (adomExpr DB cs d₀) k) (rcToRA DB cs d₀ k φ)
  | k, .conj φ ψ =>
      let U := prodPower d₀ (adomExpr DB cs d₀) k
      .diff (rcToRA DB cs d₀ k φ) (.diff U (rcToRA DB cs d₀ k ψ))
  | k, .disj φ ψ =>
      .union (rcToRA DB cs d₀ k φ) (rcToRA DB cs d₀ k ψ)
  | k, .exists_ x φ =>
      let k' := max k (x + 1)
      let eφ := rcToRA DB cs d₀ k' φ
      if hx : x < k then
        let k₁ := k - 1
        have hk : k = k₁ + 1 := by omega
        let τ : Fin k ≃ Fin k := Equiv.swap ⟨x, hx⟩ (Fin.cast hk.symm (Fin.last k₁))
        let ι : Fin k₁ → Fin k' := fun i =>
          Fin.castLE (le_max_left k (x + 1)) (τ (Fin.cast hk.symm i.castSucc))
        have hι : Function.Injective ι := by
          intro a b hab
          have h1 : Fin.cast hk.symm a.castSucc = Fin.cast hk.symm b.castSucc :=
            τ.injective (Fin.castLE_injective (le_max_left k (x + 1)) hab)
          exact Fin.castSucc_injective k₁ (Fin.cast_injective _ h1)
        let e_proj : RA Rel arity D k₁ := eφ.project ι hι
        let e_prod : RA Rel arity D (k₁ + 1) := .prod e_proj (adomExpr DB cs d₀)
        let e_cast : RA Rel arity D k :=
          e_prod.project (Fin.cast hk) (Fin.cast_injective _)
        e_cast.rename τ
      else
        eφ.project (Fin.castLE (le_max_left k (x + 1))) (Fin.castLE_injective _)

/-- **Codd's Theorem (`RC → RA`, Active-Domain Equivalence)**:
for every `RC` formula `φ` with `∀ v ∈ φ.freeVars, v < k` and `φ.consts ⊆ cs`,
and every tuple `t : Fin k → D`,
`t ∈ (rcToRA DB cs d₀ k φ).eval DB ↔ (∀ i, t i ∈ DB.activeDom ∪ cs) ∧ φ.eval DB (DB.activeDom ∪ cs) (fun m => if h : m < k then t ⟨m, h⟩ else d₀)`. -/
theorem codd_rc_to_ra_eval [Fintype Rel] [DecidableEq D]
    (DB : Database Rel arity D) (cs : Finset D) (d₀ : D) :
    ∀ (φ : RC Rel arity D) (k : ℕ),
      (∀ v ∈ φ.freeVars, v < k) →
      ∀ (t : Fin k → D),
        t ∈ (rcToRA DB cs d₀ k φ).eval DB ↔
          (∀ i : Fin k, t i ∈ DB.activeDom ∪ cs) ∧
            φ.eval DB (DB.activeDom ∪ cs) (fun m => if h : m < k then t ⟨m, h⟩ else d₀) := by
  intro φ
  induction φ with
  | tt =>
    intro k _ t
    simp only [rcToRA, eval_prodPower, eval_adomExpr, RC.eval, and_true]
  | atom R args =>
    intro k hfv t
    simp only [rcToRA, RA.eval, Finset.mem_image, eval_filterAtomAux, Finset.mem_product,
      eval_prodPower, eval_adomExpr, List.mem_finRange, true_implies, RC.eval]
    constructor
    · rintro ⟨s, ⟨⟨⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, rfl⟩, happ⟩, hproj⟩⟩
      have ht₁_eq : t₁ = t := by
        ext i
        have := congrFun hproj i
        simpa [Fin.append_left] using this
      rw [ht₁_eq] at ht₁ happ
      refine ⟨ht₁, ?_⟩
      have harg : (fun j : Fin (arity R) => if h : args j < k then t ⟨args j, h⟩ else d₀) = t₂ := by
        ext j
        have hj_lt : args j < k := hfv (args j) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have happ_j := happ j hj_lt
        simp only [hj_lt, ↓reduceDIte, Fin.append_left, Fin.append_right] at happ_j ⊢
        exact happ_j
      rw [harg]
      exact ht₂
    · rintro ⟨ht, hrel⟩
      let s_R : Fin (arity R) → D := fun j =>
        if h : args j < k then t ⟨args j, h⟩ else d₀
      refine ⟨Fin.append t s_R, ⟨⟨⟨(t, s_R), ⟨ht, hrel⟩, rfl⟩, fun j hj => ?_⟩, ?_⟩⟩
      · simp only [Fin.append_left, Fin.append_right, s_R, hj, ↓reduceDIte]
      · ext i; simp [Fin.append_left]
  | eq x y =>
    intro k hfv t
    have hx : x < k := hfv x (by simp [RC.freeVars])
    have hy : y < k := hfv y (by simp [RC.freeVars])
    simp only [rcToRA, hx, hy, ↓reduceDIte, RA.eval, Finset.mem_filter, eval_prodPower,
      eval_adomExpr, RC.eval]
  | eqConst x c =>
    intro k hfv t
    have hx : x < k := hfv x (by simp [RC.freeVars])
    simp only [rcToRA, hx, ↓reduceDIte, RA.eval, Finset.mem_filter, eval_prodPower,
      eval_adomExpr, RC.eval]
  | neg φ ih =>
    intro k hfv t
    simp only [rcToRA, RA.eval, Finset.mem_sdiff, eval_prodPower, eval_adomExpr, RC.eval]
    rw [ih k hfv t]
    tauto
  | conj φ ψ ih1 ih2 =>
    intro k hfv t
    have hfv1 : ∀ v ∈ φ.freeVars, v < k := fun v hv => hfv v (Finset.mem_union_left _ hv)
    have hfv2 : ∀ v ∈ ψ.freeVars, v < k := fun v hv => hfv v (Finset.mem_union_right _ hv)
    simp only [rcToRA, RA.eval, Finset.mem_sdiff, eval_prodPower, eval_adomExpr, RC.eval]
    rw [ih1 k hfv1 t, ih2 k hfv2 t]
    tauto
  | disj φ ψ ih1 ih2 =>
    intro k hfv t
    have hfv1 : ∀ v ∈ φ.freeVars, v < k := fun v hv => hfv v (Finset.mem_union_left _ hv)
    have hfv2 : ∀ v ∈ ψ.freeVars, v < k := fun v hv => hfv v (Finset.mem_union_right _ hv)
    simp only [rcToRA, RA.eval, RC.eval]
    rw [Finset.mem_union, ih1 k hfv1 t, ih2 k hfv2 t]
    tauto
  | exists_ x φ ih =>
    intro k hfv t
    let k' := max k (x + 1)
    have hfv' : ∀ v ∈ φ.freeVars, v < k' := by
      intro v hv
      by_cases hvx : v = x
      · subst hvx; omega
      · exact Nat.lt_of_lt_of_le (hfv v (Finset.mem_erase.mpr ⟨hvx, hv⟩)) (le_max_left _ _)
    by_cases hx : x < k
    · -- `x < k`: project out `x`, product with `adomExpr`, cast and rename via `τ`
      have hk : k = (k - 1) + 1 := by omega
      let τ : Fin k ≃ Fin k := Equiv.swap ⟨x, hx⟩ (Fin.cast hk.symm (Fin.last (k - 1)))
      let ι : Fin (k - 1) → Fin k' := fun i =>
        Fin.castLE (le_max_left k (x + 1)) (τ (Fin.cast hk.symm i.castSucc))
      simp only [rcToRA, hx, ↓reduceDIte]
      simp only [RA.eval, Finset.mem_image, Finset.mem_product, eval_adomExpr]
      constructor
      · rintro ⟨t_cast, h_cast, ht_rename⟩
        rcases h_cast with ⟨t_prod, h_prod, ht_cast⟩
        rcases h_prod with ⟨⟨t₁, d_vec⟩, ⟨h_proj, hd⟩, ht_prod⟩
        rcases h_proj with ⟨s, h_s, ht₁⟩
        rw [ih k' hfv' s] at h_s
        obtain ⟨hs_dom, hφ_s⟩ := h_s
        have ht_vals : ∀ i : Fin k, t i ∈ DB.activeDom ∪ cs := by
          intro i
          have hi := congrFun ht_rename i
          rw [← hi]
          have hi2 := congrFun ht_cast (τ i)
          rw [← hi2, ← ht_prod]
          refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast hk (τ i))
          · simp only [Fin.append_left]
            have htj := congrFun ht₁ j
            dsimp at htj
            rw [← htj]
            exact hs_dom _
          · simp only [Fin.append_right]
            rw [Fin.eq_zero j]
            exact hd
        refine ⟨ht_vals, ?_⟩
        refine ⟨s ⟨x, by omega⟩, hs_dom ⟨x, by omega⟩, ?_⟩
        refine (RC.eval_congr_freeVars DB (DB.activeDom ∪ cs) fun v hv => ?_).mp hφ_s
        have hv_lt := hfv' v hv
        by_cases hvx : v = x
        · subst hvx
          simp [hv_lt, Function.update_self]
        · have hvk : v < k := hfv v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
          simp only [hv_lt, hvk, ↓reduceDIte, Function.update_of_ne hvx]
          -- Show `s ⟨v, hv_lt⟩ = t ⟨v, hvk⟩` via `τ`
          have hτ_ne : τ ⟨v, hvk⟩ ≠ Fin.cast hk.symm (Fin.last (k - 1)) := by
            intro heq
            have h1 : τ ⟨v, hvk⟩ = τ ⟨x, hx⟩ := by
              rw [heq]
              exact (Equiv.swap_apply_left _ _).symm
            exact hvx (Fin.ext_iff.mp (τ.injective h1))
          obtain ⟨j, hj⟩ : ∃ j : Fin (k - 1), Fin.cast hk.symm j.castSucc = τ ⟨v, hvk⟩ := by
            have hlt : (Fin.cast hk (τ ⟨v, hvk⟩)).1 < k - 1 := by
              have h1 := (Fin.cast hk (τ ⟨v, hvk⟩)).isLt
              have h2 : Fin.cast hk (τ ⟨v, hvk⟩) ≠ Fin.last (k - 1) := by
                intro hlast; apply hτ_ne
                exact Fin.ext (by simpa using congrArg Fin.val hlast)
              have h3 : (Fin.cast hk (τ ⟨v, hvk⟩)).1 ≠ k - 1 := fun h => h2 (Fin.ext h)
              omega
            refine ⟨⟨(Fin.cast hk (τ ⟨v, hvk⟩)).1, hlt⟩, ?_⟩
            ext; rfl
          have ht_v : t ⟨v, hvk⟩ = s (ι j) := by
            have hi1 := congrFun ht_rename ⟨v, hvk⟩
            have hi2 := congrFun ht_cast (τ ⟨v, hvk⟩)
            have hi3 := congrFun ht_prod (Fin.cast hk (τ ⟨v, hvk⟩))
            have hcast_eq : Fin.cast hk (τ ⟨v, hvk⟩) = j.castSucc := by
              ext; exact (congrArg Fin.val hj).symm
            rw [← hi1, ← hi2, ← hi3, hcast_eq, show j.castSucc = Fin.castAdd 1 j from rfl,
              Fin.append_left, ← ht₁]
          rw [ht_v]
          dsimp only [ι]
          rw [hj, Equiv.swap_apply_self]
          rfl
      · rintro ⟨ht_dom, d, hd, hφ⟩
        let s : Fin k' → D := fun i =>
          if hi : i.1 = x then d else if hik : i.1 < k then t ⟨i.1, hik⟩ else d₀
        have hs_eval : s ∈ (rcToRA DB cs d₀ k' φ).eval DB := by
          rw [ih k' hfv' s]
          refine ⟨fun i => ?_, ?_⟩
          · dsimp [s]
            split_ifs with hix hik
            · exact hd
            · exact ht_dom _
            · -- `i.1 = x` or `i.1 < k` covers all `i : Fin k'` since `k' = max k (x + 1)`
              exfalso; omega
          · refine (RC.eval_congr_freeVars DB (DB.activeDom ∪ cs) fun v hv => ?_).mp hφ
            have hv_lt := hfv' v hv
            by_cases hvx : v = x
            · subst hvx; simp [s, hv_lt, Function.update_self]
            · have hvk : v < k := hfv v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
              simp [s, hv_lt, hvk, hvx]
        refine ⟨fun i => Fin.append (fun j => s (ι j)) (fun _ => t ⟨x, hx⟩) (Fin.cast hk i),
          ⟨Fin.append (fun j => s (ι j)) (fun _ => t ⟨x, hx⟩),
            ⟨(fun j => s (ι j), fun _ => t ⟨x, hx⟩),
              ⟨⟨s, hs_eval, rfl⟩, ht_dom ⟨x, hx⟩⟩, rfl⟩,
            rfl⟩,
          funext fun i => ?_⟩
        · dsimp only
          by_cases hlast : Fin.cast hk (τ i) = Fin.last (k - 1)
          · rw [hlast, show Fin.last (k - 1) = Fin.natAdd (k - 1) 0 from rfl, Fin.append_right]
            have hτi : τ i = Fin.cast hk.symm (Fin.last (k - 1)) :=
              Fin.ext (by simpa using congrArg Fin.val hlast)
            have hi_eq : i = ⟨x, hx⟩ := by
              have := congrArg τ hτi
              simpa [τ] using this
            rw [hi_eq]
          · have hlt : (Fin.cast hk (τ i)).1 < k - 1 := by
              have h1 := (Fin.cast hk (τ i)).isLt
              have h2 : (Fin.cast hk (τ i)).1 ≠ k - 1 := fun h => hlast (Fin.ext h)
              omega
            let j : Fin (k - 1) := ⟨(Fin.cast hk (τ i)).1, hlt⟩
            have hj : Fin.cast hk (τ i) = j.castSucc := Fin.ext rfl
            rw [hj, show j.castSucc = Fin.castAdd 1 j from rfl, Fin.append_left]
            have hιj : (ι j).1 = i.1 := by
              have hτj : τ (Fin.cast hk.symm j.castSucc) = i := by
                have h1 : Fin.cast hk.symm j.castSucc = τ i := by
                  ext; exact (congrArg Fin.val hj).symm
                rw [h1]
                exact Equiv.swap_apply_self _ _ i
              simp [ι, hτj]
            have hne : (ι j).1 ≠ x := by
              rw [hιj]
              intro hix
              have hi_x : i = ⟨x, hx⟩ := Fin.ext hix
              subst hi_x
              have h1 : τ ⟨x, hx⟩ = Fin.cast hk.symm (Fin.last (k - 1)) :=
                Equiv.swap_apply_left _ _
              have h2 := congrArg (Fin.cast hk) h1
              rw [hj] at h2
              exact Fin.castSucc_ne_last j (by simp at h2)
            have hik : (ι j).1 < k := by rw [hιj]; exact i.isLt
            simp only [s, hne, ↓reduceDIte, hik]
            congr 1; exact Fin.ext hιj
    · -- `¬ x < k`: simply project `eφ` onto the first `k` coordinates
      simp only [rcToRA, hx, ↓reduceDIte, RA.eval, Finset.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rw [ih k' hfv' s] at hs
        obtain ⟨hs_dom, hφ_s⟩ := hs
        refine ⟨fun i => hs_dom (Fin.castLE (le_max_left k (x + 1)) i), ?_⟩
        refine ⟨s ⟨x, by omega⟩, hs_dom ⟨x, by omega⟩, ?_⟩
        refine (RC.eval_congr_freeVars DB (DB.activeDom ∪ cs) fun v hv => ?_).mp hφ_s
        have hv_lt := hfv' v hv
        by_cases hvx : v = x
        · subst hvx; simp [hv_lt, Function.update_self]
        · have hvk : v < k := hfv v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
          simp [hv_lt, hvk, hvx]
      · rintro ⟨ht_dom, d, hd, hφ⟩
        let s : Fin k' → D := fun i =>
          if hi : i.1 < k then t ⟨i.1, hi⟩ else d
        have hs_eval : s ∈ (rcToRA DB cs d₀ k' φ).eval DB := by
          rw [ih k' hfv' s]
          refine ⟨fun i => ?_, ?_⟩
          · dsimp [s]
            split_ifs with hik
            · exact ht_dom _
            · exact hd
          · refine (RC.eval_congr_freeVars DB (DB.activeDom ∪ cs) fun v hv => ?_).mp hφ
            have hv_lt := hfv' v hv
            by_cases hvx : v = x
            · subst hvx; simp [s, hv_lt, hx, Function.update_self]
            · have hvk : v < k := hfv v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
              simp [s, hv_lt, hvk, Function.update_of_ne hvx]
        refine ⟨s, hs_eval, funext fun i => ?_⟩
        simp [s, i.isLt]

/-- **Codd's Theorem (`RC → RA`)**: for any finite database `DB`, any `RC` formula `φ`
with free variables `< k`, and any `t : Fin k → D` with entries in `DB.activeDom ∪ φ.consts`,
`t ∈ (rcToRA DB φ.consts d₀ k φ).eval DB ↔ φ.evalActive DB (fun m => if h : m < k then t ⟨m, h⟩ else d₀)`.
Furthermore, if `φ` is domain-independent, then `(rcToRA DB φ.consts d₀ k φ).eval DB`
captures `φ.eval DB dom` on all `dom`-tuples for every finite `dom ⊇ DB.activeDom ∪ φ.consts`. -/
theorem codd_rc_to_ra [Fintype Rel] [DecidableEq D]
    (DB : Database Rel arity D) (d₀ : D) (φ : RC Rel arity D) (k : ℕ)
    (hfv : ∀ v ∈ φ.freeVars, v < k) :
    (∀ t : Fin k → D, t ∈ (rcToRA DB φ.consts d₀ k φ).eval DB ↔
      (∀ i : Fin k, t i ∈ DB.activeDom ∪ φ.consts) ∧
        φ.evalActive DB (fun m => if h : m < k then t ⟨m, h⟩ else d₀)) ∧
    (φ.IsDomainIndependent → ∀ dom : Finset D, DB.activeDom ∪ φ.consts ⊆ dom →
      ∀ t : Fin k → D, (∀ i : Fin k, t i ∈ DB.activeDom ∪ φ.consts) →
        (t ∈ (rcToRA DB φ.consts d₀ k φ).eval DB ↔
          φ.eval DB dom (fun m => if h : m < k then t ⟨m, h⟩ else d₀))) := by
  refine ⟨fun t => codd_rc_to_ra_eval DB φ.consts d₀ φ k hfv t, ?_⟩
  intro hdi dom hdom t ht
  rw [codd_rc_to_ra_eval DB φ.consts d₀ φ k hfv t]
  have heq : φ.eval DB (DB.activeDom ∪ φ.consts) (fun m => if h : m < k then t ⟨m, h⟩ else d₀) ↔
      φ.eval DB dom (fun m => if h : m < k then t ⟨m, h⟩ else d₀) := by
    refine hdi DB (DB.activeDom ∪ φ.consts) dom (Finset.Subset.refl _) hdom _ fun x hx => ?_
    have hxk := hfv x hx
    simp only [hxk, ↓reduceDIte]
    exact ⟨ht _, hdom (ht _)⟩
  exact ⟨fun h => heq.mp h.2, fun h => ⟨ht, heq.mpr h⟩⟩

end RCToRA

end CoddsTheorem

end