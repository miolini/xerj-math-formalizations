module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.BooleanAlgebra.Basic

import Mathlib.Data.Fintype.Prod

/-!
# Shannon's Expansion Theorem (Boole's Expansion Theorem)

This file formalizes **Shannon's expansion theorem** (also known as **Boole's expansion theorem**
or **Boole–Shannon decomposition**) both for Boolean functions `f : (ι → Bool) → Bool` and for
expressions over an arbitrary `BooleanAlgebra B`.

## Main results

### Boolean functions `f : (ι → Bool) → Bool`
* `ShannonExpansion.shannon_expansion`: disjunctive (minterm) single-variable expansion:
  `f x = ((x i && f (Function.update x i true)) || (!x i && f (Function.update x i false)))`.
* `ShannonExpansion.shannon_expansion_conj`: dual conjunctive (maxterm) single-variable expansion:
  `f x = ((x i || f (Function.update x i false)) && (!x i || f (Function.update x i true)))`.
* `ShannonExpansion.shannon_expansion_xor`: Reed–Muller / XOR single-variable expansion.
* `ShannonExpansion.shannon_iterated_dnf` & `ShannonExpansion.shannon_iterated_cnf`:
  iterated Shannon expansion over any finite subset of variables `S : Finset ι`.
* `ShannonExpansion.canonical_dnf` & `ShannonExpansion.canonical_cnf`:
  full canonical disjunctive and conjunctive normal form expansions over `[Fintype ι]`.

### General `BooleanAlgebra B` (Boole's expansion theorem)
* `ShannonExpansion.BoolExpr`: syntax of Boolean algebra expressions over variables `ι`, with
  `BoolExpr.eval` and `BoolExpr.subst`.
* `ShannonExpansion.boole_expansion`: for any `BooleanAlgebra B`, `e : BoolExpr ι`, `i : ι`, and
  `v : ι → B`, `e.eval v = (v i ⊓ (e.subst i .top).eval v) ⊔ ((v i)ᶜ ⊓ (e.subst i .bot).eval v)`.
* `ShannonExpansion.boole_expansion_conj`: dual conjunctive form in any `BooleanAlgebra B`.
* `ShannonExpansion.boole_expansion_iterated`: full iterated Boole expansion over any finite
  subset of variables `S : Finset ι` in any `BooleanAlgebra B`.
-/

public section

namespace ShannonExpansion

section BoolFunctions

variable {ι : Type*}

private lemma finset_sup_bool_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ a ∈ s, f a = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    change (f a || s.sup f) = true ↔ _
    rw [Bool.or_eq_true, ih]
    simp

private lemma finset_inf_bool_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.inf f = true ↔ ∀ a ∈ s, f a = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.inf_insert]
    change (f a && s.inf f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    simp

private lemma finset_sup_bool_eq_false {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = false ↔ ∀ a ∈ s, f a = false := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    change (f a || s.sup f) = false ↔ _
    rw [Bool.or_eq_false_iff, ih]
    simp

/-- **Shannon's expansion theorem (disjunctive / minterm form)**:
for any Boolean function `f : (ι → Bool) → Bool`, variable `i : ι`, and assignment `x : ι → Bool`,
`f x = ((x i && f (Function.update x i true)) || (!x i && f (Function.update x i false)))`. -/
theorem shannon_expansion [DecidableEq ι] (f : (ι → Bool) → Bool) (i : ι) (x : ι → Bool) :
    f x = ((x i && f (Function.update x i true)) ||
      (!x i && f (Function.update x i false))) := by
  cases h : x i with
  | true =>
    have hupd : Function.update x i true = x := by
      rw [← h, Function.update_eq_self]
    simp [hupd]
  | false =>
    have hupd : Function.update x i false = x := by
      rw [← h, Function.update_eq_self]
    simp [hupd]

/-- **Shannon's expansion theorem (conjunctive / maxterm dual form)**:
`f x = ((x i || f (Function.update x i false)) && (!x i || f (Function.update x i true)))`. -/
theorem shannon_expansion_conj [DecidableEq ι] (f : (ι → Bool) → Bool) (i : ι) (x : ι → Bool) :
    f x = ((x i || f (Function.update x i false)) &&
      (!x i || f (Function.update x i true))) := by
  cases h : x i with
  | true =>
    have hupd : Function.update x i true = x := by
      rw [← h, Function.update_eq_self]
    simp [hupd]
  | false =>
    have hupd : Function.update x i false = x := by
      rw [← h, Function.update_eq_self]
    simp [hupd]

/-- **Reed–Muller / XOR form of Shannon's expansion**:
`f x = xor (f (Function.update x i false)) (x i && xor (f (Function.update x i false)) (f (Function.update x i true)))`. -/
theorem shannon_expansion_xor [DecidableEq ι] (f : (ι → Bool) → Bool) (i : ι) (x : ι → Bool) :
    f x = xor (f (Function.update x i false))
      (x i && xor (f (Function.update x i false)) (f (Function.update x i true))) := by
  cases h : x i with
  | true =>
    have hupd : Function.update x i true = x := by
      rw [← h, Function.update_eq_self]
    simp only [Bool.true_and, hupd]
    cases f (Function.update x i false) <;> cases f x <;> rfl
  | false =>
    have hupd : Function.update x i false = x := by
      rw [← h, Function.update_eq_self]
    simp [hupd]

/-- Override an assignment `x : ι → Bool` on a finite subset `S : Finset ι` by `a : S → Bool`. -/
@[expose] def override [DecidableEq ι] (S : Finset ι) (x : ι → Bool) (a : S → Bool) : ι → Bool :=
  fun j => if h : j ∈ S then a ⟨j, h⟩ else x j

/-- The Boolean minterm indicator for a partial assignment `a : S → Bool` evaluated at `x`. -/
@[expose] def boolMinterm (S : Finset ι) (a : S → Bool) (x : ι → Bool) : Bool :=
  S.attach.inf fun j => if a j then x j.1 else !x j.1

/-- The Boolean maxterm clause for a partial assignment `a : S → Bool` evaluated at `x`. -/
@[expose] def boolMaxterm (S : Finset ι) (a : S → Bool) (x : ι → Bool) : Bool :=
  S.attach.sup fun j => if a j then !x j.1 else x j.1

private lemma boolMinterm_eq_true_iff (S : Finset ι) (a : S → Bool) (x : ι → Bool) :
    boolMinterm S a x = true ↔ ∀ j : S, x j.1 = a j := by
  rw [boolMinterm, finset_inf_bool_eq_true]
  simp only [Finset.mem_attach, true_implies]
  constructor
  · intro h j
    have hj := h j
    cases ha : a j with
    | true => simpa [ha] using hj
    | false => simpa [ha] using hj
  · intro h j
    rw [h j]
    cases a j <;> rfl

private lemma boolMaxterm_eq_false_iff (S : Finset ι) (a : S → Bool) (x : ι → Bool) :
    boolMaxterm S a x = false ↔ ∀ j : S, x j.1 = a j := by
  rw [boolMaxterm, finset_sup_bool_eq_false]
  simp only [Finset.mem_attach, true_implies]
  constructor
  · intro h j
    have hj := h j
    cases ha : a j with
    | true => simpa [ha] using hj
    | false => simpa [ha] using hj
  · intro h j
    rw [h j]
    cases a j <;> rfl

/-- **Iterated Shannon expansion (DNF form)** over any finite variable subset `S : Finset ι`:
`f x` equals the disjunction over all `a : S → Bool` of `boolMinterm S a x && f (override S x a)`. -/
theorem shannon_iterated_dnf [DecidableEq ι] (S : Finset ι)
    (f : (ι → Bool) → Bool) (x : ι → Bool) :
    f x = Finset.univ.sup (fun a : S → Bool => boolMinterm S a x && f (override S x a)) := by
  apply Bool.eq_iff_iff.mpr
  rw [finset_sup_bool_eq_true]
  simp only [Finset.mem_univ, true_and, Bool.and_eq_true, boolMinterm_eq_true_iff]
  constructor
  · intro hfx
    refine ⟨fun j => x j.1, fun _ => rfl, ?_⟩
    have hov : override S x (fun j => x j.1) = x := by
      funext j
      simp [override]
    rw [hov]
    exact hfx
  · rintro ⟨a, ha, hfa⟩
    have hov : override S x a = x := by
      funext j
      dsimp only [override]
      split_ifs with hj
      · exact (ha ⟨j, hj⟩).symm
      · rfl
    rwa [hov] at hfa

/-- **Iterated Shannon expansion (CNF form)** over any finite variable subset `S : Finset ι`:
`f x` equals the conjunction over all `a : S → Bool` of `boolMaxterm S a x || f (override S x a)`. -/
theorem shannon_iterated_cnf [DecidableEq ι] (S : Finset ι)
    (f : (ι → Bool) → Bool) (x : ι → Bool) :
    f x = Finset.univ.inf (fun a : S → Bool => boolMaxterm S a x || f (override S x a)) := by
  apply Bool.eq_iff_iff.mpr
  rw [finset_inf_bool_eq_true]
  simp only [Finset.mem_univ, true_implies, Bool.or_eq_true]
  constructor
  · intro hfx a
    by_cases ha : ∀ j : S, x j.1 = a j
    · right
      have hov : override S x a = x := by
        funext j
        dsimp only [override]
        split_ifs with hj
        · exact (ha ⟨j, hj⟩).symm
        · rfl
      rwa [hov]
    · left
      cases hm : boolMaxterm S a x with
      | true => rfl
      | false => exact (ha ((boolMaxterm_eq_false_iff S a x).mp hm)).elim
  · intro hall
    have h := hall (fun j => x j.1)
    have hmax : boolMaxterm S (fun j => x j.1) x = false :=
      (boolMaxterm_eq_false_iff S _ x).mpr fun _ => rfl
    have hov : override S x (fun j => x j.1) = x := by
      funext j
      simp [override]
    simp [hmax, hov] at h
    exact h

/-- **Canonical disjunctive normal form (DNF) expansion** for any Boolean function on `[Fintype ι]`. -/
theorem canonical_dnf [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) (x : ι → Bool) :
    f x = Finset.univ.sup (fun a : ι → Bool =>
      (Finset.univ.inf fun i => if a i then x i else !x i) && f a) := by
  apply Bool.eq_iff_iff.mpr
  rw [finset_sup_bool_eq_true]
  simp only [Finset.mem_univ, true_and, Bool.and_eq_true, finset_inf_bool_eq_true, true_implies]
  constructor
  · intro hfx
    refine ⟨x, fun i => ?_, hfx⟩
    cases x i <;> rfl
  · rintro ⟨a, ha, hfa⟩
    have hax : a = x := by
      funext i
      have hi := ha i
      cases hai : a i with
      | true => simpa [hai] using hi.symm
      | false => simpa [hai] using hi
    rwa [← hax]

/-- **Canonical conjunctive normal form (CNF) expansion** for any Boolean function on `[Fintype ι]`. -/
theorem canonical_cnf [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) (x : ι → Bool) :
    f x = Finset.univ.inf (fun a : ι → Bool =>
      (Finset.univ.sup fun i => if a i then !x i else x i) || f a) := by
  apply Bool.eq_iff_iff.mpr
  rw [finset_inf_bool_eq_true]
  simp only [Finset.mem_univ, true_implies, Bool.or_eq_true]
  constructor
  · intro hfx a
    by_cases hax : a = x
    · right; rwa [hax]
    · left
      rw [finset_sup_bool_eq_true]
      have hne : ∃ i, a i ≠ x i := by
        by_contra hall
        push Not at hall
        exact hax (funext hall)
      obtain ⟨i, hi⟩ := hne
      refine ⟨i, Finset.mem_univ i, ?_⟩
      cases hai : a i <;> cases hxi : x i <;> simp_all
  · intro hall
    have h := hall x
    have hsup : (Finset.univ.sup fun i => if x i then !x i else x i) = false := by
      rw [finset_sup_bool_eq_false]
      intro i _
      cases x i <;> rfl
    simp [hsup] at h
    exact h

end BoolFunctions

section BooleanAlgebra

variable {ι : Type*}

/-- Syntax of Boolean algebra expressions over variables `ι`. -/
inductive BoolExpr (ι : Type*)
  | var (i : ι)
  | top
  | bot
  | compl (e : BoolExpr ι)
  | sup (e₁ e₂ : BoolExpr ι)
  | inf (e₁ e₂ : BoolExpr ι)

/-- Evaluate a `BoolExpr ι` in any `BooleanAlgebra B` under a valuation `v : ι → B`. -/
@[expose] def BoolExpr.eval {B : Type*} [BooleanAlgebra B] (v : ι → B) : BoolExpr ι → B
  | .var i => v i
  | .top => ⊤
  | .bot => ⊥
  | .compl e => (e.eval v)ᶜ
  | .sup e₁ e₂ => e₁.eval v ⊔ e₂.eval v
  | .inf e₁ e₂ => e₁.eval v ⊓ e₂.eval v

/-- Substitute a Boolean expression `b` for variable `i` in `e`. -/
@[expose] def BoolExpr.subst [DecidableEq ι] : BoolExpr ι → ι → BoolExpr ι → BoolExpr ι
  | .var j, i, b => if j = i then b else .var j
  | .top, _, _ => .top
  | .bot, _, _ => .bot
  | .compl e, i, b => .compl (e.subst i b)
  | .sup e₁ e₂, i, b => .sup (e₁.subst i b) (e₂.subst i b)
  | .inf e₁ e₂, i, b => .inf (e₁.subst i b) (e₂.subst i b)

/-- Semantic substitution lemma: `(e.subst i b).eval v = e.eval (Function.update v i (b.eval v))`. -/
theorem BoolExpr.eval_subst {B : Type*} [BooleanAlgebra B] [DecidableEq ι]
    (i : ι) (b e : BoolExpr ι) (v : ι → B) :
    (e.subst i b).eval v = e.eval (Function.update v i (b.eval v)) := by
  induction e with
  | var j =>
    by_cases h : j = i
    · subst h; simp [BoolExpr.subst, BoolExpr.eval]
    · simp [BoolExpr.subst, BoolExpr.eval, h]
  | top => rfl
  | bot => rfl
  | compl e ih => simp [BoolExpr.subst, BoolExpr.eval, ih]
  | sup e₁ e₂ ih₁ ih₂ => simp [BoolExpr.subst, BoolExpr.eval, ih₁, ih₂]
  | inf e₁ e₂ ih₁ ih₂ => simp [BoolExpr.subst, BoolExpr.eval, ih₁, ih₂]

/-- **Boole's expansion theorem (general `BooleanAlgebra B`, disjunctive form)**:
for any Boolean algebra `B`, expression `e : BoolExpr ι`, variable `i : ι`, and valuation
`v : ι → B`,
`e.eval v = (v i ⊓ (e.subst i .top).eval v) ⊔ ((v i)ᶜ ⊓ (e.subst i .bot).eval v)`. -/
theorem boole_expansion {B : Type*} [BooleanAlgebra B] [DecidableEq ι]
    (e : BoolExpr ι) (i : ι) (v : ι → B) :
    e.eval v = (v i ⊓ (e.subst i .top).eval v) ⊔ ((v i)ᶜ ⊓ (e.subst i .bot).eval v) := by
  induction e with
  | var j =>
    by_cases h : j = i
    · subst h
      simp [BoolExpr.subst, BoolExpr.eval]
    · simp only [BoolExpr.subst, h, ↓reduceIte, BoolExpr.eval]
      rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
  | top =>
    simp [BoolExpr.subst, BoolExpr.eval]
  | bot =>
    simp [BoolExpr.subst, BoolExpr.eval]
  | compl e ih =>
    simp only [BoolExpr.subst, BoolExpr.eval]
    set x := v i
    set a := (e.subst i .top).eval v
    set b := (e.subst i .bot).eval v
    rw [ih, compl_sup, compl_inf, compl_inf, compl_compl]
    calc (xᶜ ⊔ aᶜ) ⊓ (x ⊔ bᶜ)
        = ((xᶜ ⊔ aᶜ) ⊓ x) ⊔ ((xᶜ ⊔ aᶜ) ⊓ bᶜ) := inf_sup_left _ _ _
      _ = ((xᶜ ⊓ x) ⊔ (aᶜ ⊓ x)) ⊔ ((xᶜ ⊓ bᶜ) ⊔ (aᶜ ⊓ bᶜ)) := by
          rw [inf_sup_right, inf_sup_right]
      _ = (x ⊓ aᶜ) ⊔ (xᶜ ⊓ bᶜ) ⊔ (aᶜ ⊓ bᶜ) := by
          rw [compl_inf_eq_bot, bot_sup_eq, inf_comm aᶜ x, sup_assoc]
      _ = (x ⊓ aᶜ) ⊔ (xᶜ ⊓ bᶜ) := by
          apply sup_eq_left.mpr
          have h1 : aᶜ ⊓ bᶜ = (x ⊔ xᶜ) ⊓ (aᶜ ⊓ bᶜ) := by rw [sup_compl_eq_top, top_inf_eq]
          rw [h1, inf_sup_right]
          exact sup_le_sup (inf_le_inf_left x inf_le_left) (inf_le_inf_left xᶜ inf_le_right)
  | sup e₁ e₂ ih₁ ih₂ =>
    simp only [BoolExpr.subst, BoolExpr.eval]
    rw [ih₁, ih₂, inf_sup_left, inf_sup_left]
    ac_rfl
  | inf e₁ e₂ ih₁ ih₂ =>
    simp only [BoolExpr.subst, BoolExpr.eval]
    set x := v i
    set a₁ := (e₁.subst i .top).eval v
    set b₁ := (e₁.subst i .bot).eval v
    set a₂ := (e₂.subst i .top).eval v
    set b₂ := (e₂.subst i .bot).eval v
    rw [ih₁, ih₂]
    calc ((x ⊓ a₁) ⊔ (xᶜ ⊓ b₁)) ⊓ ((x ⊓ a₂) ⊔ (xᶜ ⊓ b₂))
        = ((x ⊓ a₁) ⊓ (x ⊓ a₂)) ⊔ ((x ⊓ a₁) ⊓ (xᶜ ⊓ b₂)) ⊔
          (((xᶜ ⊓ b₁) ⊓ (x ⊓ a₂)) ⊔ ((xᶜ ⊓ b₁) ⊓ (xᶜ ⊓ b₂))) := by
          rw [inf_sup_left, inf_sup_right, inf_sup_right]
          ac_rfl
      _ = (x ⊓ (a₁ ⊓ a₂)) ⊔ (xᶜ ⊓ (b₁ ⊓ b₂)) := by
          have h1 : (x ⊓ a₁) ⊓ (x ⊓ a₂) = x ⊓ (a₁ ⊓ a₂) := by
            rw [inf_inf_inf_comm, inf_idem]
          have h2 : (x ⊓ a₁) ⊓ (xᶜ ⊓ b₂) = ⊥ := by
            rw [inf_inf_inf_comm, inf_compl_eq_bot, bot_inf_eq]
          have h3 : (xᶜ ⊓ b₁) ⊓ (x ⊓ a₂) = ⊥ := by
            rw [inf_inf_inf_comm, compl_inf_eq_bot, bot_inf_eq]
          have h4 : (xᶜ ⊓ b₁) ⊓ (xᶜ ⊓ b₂) = xᶜ ⊓ (b₁ ⊓ b₂) := by
            rw [inf_inf_inf_comm, inf_idem]
          rw [h1, h2, h3, h4, sup_bot_eq, bot_sup_eq]

/-- **Boole's expansion theorem (general `BooleanAlgebra B`, conjunctive dual form)**:
`e.eval v = (v i ⊔ (e.subst i .bot).eval v) ⊓ ((v i)ᶜ ⊔ (e.subst i .top).eval v)`. -/
theorem boole_expansion_conj {B : Type*} [BooleanAlgebra B] [DecidableEq ι]
    (e : BoolExpr ι) (i : ι) (v : ι → B) :
    e.eval v = (v i ⊔ (e.subst i .bot).eval v) ⊓ ((v i)ᶜ ⊔ (e.subst i .top).eval v) := by
  have h := boole_expansion (.compl e) i v
  simp only [BoolExpr.subst, BoolExpr.eval] at h
  have hc := congrArg compl h
  simp only [compl_compl, compl_sup, compl_inf] at hc
  rw [hc, inf_comm]

private lemma inf_finset_sup {α B : Type*} [BooleanAlgebra B]
    (s : Finset α) (x : B) (f : α → B) :
    x ⊓ s.sup f = s.sup fun a => x ⊓ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

/-- Minterm element in a `BooleanAlgebra B` for a partial assignment `a : S → Bool`. -/
@[expose] def algMinterm {B : Type*} [BooleanAlgebra B] (S : Finset ι)
    (a : S → Bool) (v : ι → B) : B :=
  S.attach.inf fun j => if a j then v j.1 else (v j.1)ᶜ

/-- Override a valuation `v : ι → B` on `S : Finset ι` by `⊤`/`⊥` according to `a : S → Bool`. -/
@[expose] def algOverride {B : Type*} [BooleanAlgebra B] [DecidableEq ι] (S : Finset ι)
    (v : ι → B) (a : S → Bool) : ι → B :=
  fun j => if h : j ∈ S then (if a ⟨j, h⟩ then ⊤ else ⊥) else v j

/-- **Iterated Boole's expansion theorem** over any finite subset of variables `S : Finset ι` in
any `BooleanAlgebra B`:
`e.eval v = Finset.univ.sup (fun a : S → Bool => algMinterm S a v ⊓ e.eval (algOverride S v a))`. -/
theorem boole_expansion_iterated {B : Type*} [BooleanAlgebra B] [DecidableEq ι]
    (S : Finset ι) (e : BoolExpr ι) (v : ι → B) :
    e.eval v = Finset.univ.sup (fun a : S → Bool =>
      algMinterm S a v ⊓ e.eval (algOverride S v a)) := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
    have huniq : ∀ a : (∅ : Finset ι) → Bool,
        algMinterm ∅ a v ⊓ e.eval (algOverride ∅ v a) = e.eval v := by
      intro a
      have hov : algOverride ∅ v a = v := by
        funext j; simp [algOverride]
      simp [algMinterm, hov]
    have hne : (Finset.univ : Finset ((∅ : Finset ι) → Bool)).Nonempty :=
      ⟨fun j => (Finset.notMem_empty j.1 j.2).elim, Finset.mem_univ _⟩
    simp_rw [huniq]
    exact (Finset.sup_const hne (e.eval v)).symm
  | @insert i S hi ih =>
    have hsingle := boole_expansion e i v
    rw [BoolExpr.eval_subst, BoolExpr.eval_subst] at hsingle
    simp only [BoolExpr.eval] at hsingle
    rw [hsingle, ih (Function.update v i ⊤), ih (Function.update v i ⊥),
      inf_finset_sup, inf_finset_sup]
    let split : (({x // x ∈ insert i S}) → Bool) ≃ Bool × ({x // x ∈ S} → Bool) :=
      { toFun := fun f => (f ⟨i, Finset.mem_insert_self i S⟩,
          fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        invFun := fun p j => if h : j.1 = i then p.1
          else p.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
        left_inv := fun f => by
          funext j
          dsimp only
          split_ifs with h
          · congr 1; exact Subtype.ext h.symm
          · rfl
        right_inv := fun ⟨b, a⟩ => by
          ext
          · simp
          · rename_i j
            have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
            simp [hne] }
    have hreind : Finset.univ.sup (fun a : {x // x ∈ insert i S} → Bool =>
          algMinterm (insert i S) a v ⊓ e.eval (algOverride (insert i S) v a)) =
        Finset.univ.sup (fun p : Bool × ({x // x ∈ S} → Bool) =>
          algMinterm (insert i S) (split.symm p) v ⊓
            e.eval (algOverride (insert i S) v (split.symm p))) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun f _ => ?_
        simpa using Finset.le_sup
          (f := fun p : Bool × ({x // x ∈ S} → Bool) =>
            algMinterm (insert i S) (split.symm p) v ⊓
              e.eval (algOverride (insert i S) v (split.symm p)))
          (Finset.mem_univ (split f))
      · refine Finset.sup_le fun p _ => ?_
        exact Finset.le_sup
          (f := fun a : {x // x ∈ insert i S} → Bool =>
            algMinterm (insert i S) a v ⊓ e.eval (algOverride (insert i S) v a))
          (Finset.mem_univ (split.symm p))
    have hsplit_sup : ∀ F : Bool × ({x // x ∈ S} → Bool) → B,
        Finset.univ.sup F =
          (Finset.univ.sup fun a => F (true, a)) ⊔ (Finset.univ.sup fun a => F (false, a)) := by
      intro F
      refine le_antisymm ?_ (sup_le ?_ ?_)
      · refine Finset.sup_le fun ⟨b, a⟩ _ => ?_
        cases b
        · exact le_sup_of_le_right (Finset.le_sup (f := fun a => F (false, a)) (Finset.mem_univ a))
        · exact le_sup_of_le_left (Finset.le_sup (f := fun a => F (true, a)) (Finset.mem_univ a))
      · exact Finset.sup_le fun a _ => Finset.le_sup (f := F) (Finset.mem_univ (true, a))
      · exact Finset.sup_le fun a _ => Finset.le_sup (f := F) (Finset.mem_univ (false, a))
    rw [hreind, hsplit_sup]
    congr 1
    · refine Finset.sup_congr rfl fun a _ => ?_
      have hmin : algMinterm (insert i S) (split.symm (true, a)) v =
          v i ⊓ algMinterm S a (Function.update v i ⊤) := by
        dsimp only [algMinterm]
        rw [Finset.attach_insert, Finset.inf_insert]
        congr 1
        · simp [split]
        · rw [Finset.inf_image]
          refine Finset.inf_congr rfl fun j _ => ?_
          have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
          simp [split, hne]
      have hov : algOverride (insert i S) v (split.symm (true, a)) =
          algOverride S (Function.update v i ⊤) a := by
        funext j
        dsimp only [algOverride, split]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · by_cases hjS : j ∈ S
          · simp [hji, hjS]
          · simp [hji, hjS]
      rw [hmin, hov, inf_assoc]
    · refine Finset.sup_congr rfl fun a _ => ?_
      have hmin : algMinterm (insert i S) (split.symm (false, a)) v =
          (v i)ᶜ ⊓ algMinterm S a (Function.update v i ⊥) := by
        dsimp only [algMinterm]
        rw [Finset.attach_insert, Finset.inf_insert]
        congr 1
        · simp [split]
        · rw [Finset.inf_image]
          refine Finset.inf_congr rfl fun j _ => ?_
          have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
          simp [split, hne]
      have hov : algOverride (insert i S) v (split.symm (false, a)) =
          algOverride S (Function.update v i ⊥) a := by
        funext j
        dsimp only [algOverride, split]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · by_cases hjS : j ∈ S
          · simp [hji, hjS]
          · simp [hji, hjS]
      rw [hmin, hov, inf_assoc]

end BooleanAlgebra

end ShannonExpansion

end
