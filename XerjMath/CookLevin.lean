module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CookLevin

/-!
# Cook's Theorem (Cook-Levin Theorem)

Formalization of propositional CNF formulas, `SAT`, nondeterministic Turing
machines (`NTM`), and the Cook-Levin reduction `cookLevinCNF M x T` from
`T`-step nondeterministic Turing machine acceptance to `SAT`, together with
correctness (`cook_levin`) and polynomial size (`cookLevinCNF_size_le`).
-/

section CNF

/-- A propositional literal over variable type `V`. -/
structure Literal (V : Type*) where
  var : V
  neg : Bool
  deriving DecidableEq, Repr

/-- Positive literal. -/
def Literal.pos {V : Type*} (v : V) : Literal V := ⟨v, false⟩

/-- Negative literal. -/
def Literal.negLit {V : Type*} (v : V) : Literal V := ⟨v, true⟩

/-- Evaluation of a literal under a truth assignment `σ : V → Bool`. -/
def Literal.eval {V : Type*} (σ : V → Bool) (l : Literal V) : Bool :=
  if l.neg then !(σ l.var) else σ l.var

@[simp]
lemma Literal.eval_pos {V : Type*} (σ : V → Bool) (v : V) :
    (Literal.pos v).eval σ = σ v := rfl

@[simp]
lemma Literal.eval_negLit {V : Type*} (σ : V → Bool) (v : V) :
    (Literal.negLit v).eval σ = !(σ v) := rfl

/-- A clause is a disjunction (list) of literals. -/
abbrev Clause (V : Type*) := List (Literal V)

/-- Evaluation of a clause under `σ`: true iff at least one literal is true. -/
def Clause.eval {V : Type*} (σ : V → Bool) (c : Clause V) : Bool :=
  c.any (fun l => l.eval σ)

lemma Clause.eval_eq_true {V : Type*} (σ : V → Bool) (c : Clause V) :
    c.eval σ = true ↔ ∃ l ∈ c, l.eval σ = true :=
  List.any_eq_true

/-- A CNF formula is a conjunction (list) of clauses. -/
abbrev CNF (V : Type*) := List (Clause V)

/-- Evaluation of a CNF formula under `σ`: true iff all clauses are true. -/
def CNF.eval {V : Type*} (σ : V → Bool) (φ : CNF V) : Bool :=
  φ.all (fun c => c.eval σ)

lemma CNF.eval_eq_true {V : Type*} (σ : V → Bool) (φ : CNF V) :
    φ.eval σ = true ↔ ∀ c ∈ φ, c.eval σ = true :=
  List.all_eq_true

lemma CNF.eval_append {V : Type*} (σ : V → Bool) (φ ψ : CNF V) :
    (φ ++ ψ).eval σ = (φ.eval σ && ψ.eval σ) := by
  simp [CNF.eval, List.all_append]

lemma CNF.eval_append_eq_true {V : Type*} (σ : V → Bool) (φ ψ : CNF V) :
    (φ ++ ψ).eval σ = true ↔ φ.eval σ = true ∧ ψ.eval σ = true := by
  simp [CNF.eval_append]

lemma CNF.eval_flatMap_eq_true {V α : Type*} (σ : V → Bool) (xs : List α) (f : α → CNF V) :
    CNF.eval σ (xs.flatMap f) = true ↔ ∀ x ∈ xs, CNF.eval σ (f x) = true := by
  simp only [CNF.eval_eq_true, List.mem_flatMap]
  constructor
  · intro h x hx c hc
    exact h c ⟨x, hx, hc⟩
  · rintro h c ⟨x, hx, hc⟩
    exact h x hx c hc

/-- A CNF formula is satisfiable (`SAT`) if some assignment makes it true. -/
def Satisfiable {V : Type*} (φ : CNF V) : Prop :=
  ∃ σ : V → Bool, φ.eval σ = true

/-- `SAT` predicate on CNF formulas. -/
abbrev SAT {V : Type*} (φ : CNF V) : Prop := Satisfiable φ

/-- At-least-one clause for a list of variables. -/
def atLeastOne {V : Type*} (vs : List V) : CNF V :=
  [vs.map Literal.pos]

/-- At-most-one clauses for a list of variables: all distinct pairs cannot both be true. -/
def atMostOne {V : Type*} [DecidableEq V] (vs : List V) : CNF V :=
  vs.flatMap fun u =>
    vs.flatMap fun v =>
      if u = v then [] else [[Literal.negLit u, Literal.negLit v]]

/-- Exactly-one CNF constraint for a list of variables. -/
def exactlyOne {V : Type*} [DecidableEq V] (vs : List V) : CNF V :=
  atLeastOne vs ++ atMostOne vs

lemma atLeastOne_eval_eq_true {V : Type*} (σ : V → Bool) (vs : List V) :
    (atLeastOne vs).eval σ = true ↔ ∃ v ∈ vs, σ v = true := by
  simp [atLeastOne, CNF.eval_eq_true, Clause.eval_eq_true]

lemma atMostOne_eval_eq_true {V : Type*} [DecidableEq V] (σ : V → Bool) (vs : List V) :
    (atMostOne vs).eval σ = true ↔
      ∀ u ∈ vs, ∀ v ∈ vs, σ u = true → σ v = true → u = v := by
  simp only [atMostOne, CNF.eval_flatMap_eq_true]
  constructor
  · intro h u hu v hv hσu hσv
    by_contra huv
    have h1 := h u hu v hv
    simp only [huv, ↓reduceIte, CNF.eval_eq_true, List.mem_singleton, forall_eq] at h1
    rw [Clause.eval_eq_true] at h1
    rcases h1 with ⟨l, hl, hle⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp_all
  · intro h u hu v hv
    by_cases huv : u = v
    · simp [huv, CNF.eval]
    · simp only [huv, ↓reduceIte, CNF.eval_eq_true, List.mem_singleton, forall_eq,
        Clause.eval_eq_true]
      by_cases hσu : σ u = true
      · have hσv : σ v ≠ true := fun hv' => huv (h u hu v hv hσu hv')
        refine ⟨Literal.negLit v, by simp, ?_⟩
        simp [Bool.eq_false_iff.mpr hσv]
      · refine ⟨Literal.negLit u, by simp, ?_⟩
        simp [Bool.eq_false_iff.mpr hσu]

lemma exactlyOne_eval_eq_true {V : Type*} [DecidableEq V] (σ : V → Bool) (vs : List V) :
    (exactlyOne vs).eval σ = true ↔
      (∃ v ∈ vs, σ v = true) ∧ (∀ u ∈ vs, ∀ v ∈ vs, σ u = true → σ v = true → u = v) := by
  rw [exactlyOne, CNF.eval_append_eq_true, atLeastOne_eval_eq_true, atMostOne_eval_eq_true]

private lemma sum_map_le_mul {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hf x (by simp)
    have hxs := ih (fun y hy => hf y (by simp [hy]))
    omega

lemma atMostOne_length_le {V : Type*} [DecidableEq V] (vs : List V) :
    (atMostOne vs).length ≤ vs.length * vs.length := by
  simp only [atMostOne, List.length_flatMap]
  refine sum_map_le_mul vs _ vs.length fun u _ => ?_
  refine le_trans (sum_map_le_mul vs _ 1 fun v _ => ?_) (by simp)
  split_ifs <;> simp

lemma exactlyOne_length_le {V : Type*} [DecidableEq V] (vs : List V) :
    (exactlyOne vs).length ≤ 1 + vs.length * vs.length := by
  simp only [exactlyOne, List.length_append, atLeastOne, List.length_singleton]
  have h := atMostOne_length_le vs
  omega

end CNF

section NTM

/-- Head movement direction for a Turing machine. -/
inductive Dir
  | L
  | S
  | R
  deriving DecidableEq, Repr

/-- New head position on a right-infinite tape indexed by `ℕ`. -/
def moveHead (h : ℕ) : Dir → ℕ
  | .L => h - 1
  | .S => h
  | .R => h + 1

lemma moveHead_le_succ (h : ℕ) (d : Dir) : moveHead h d ≤ h + 1 := by
  cases d
  · simp [moveHead]; omega
  · simp [moveHead]
  · simp [moveHead]

/-- A nondeterministic single-tape Turing machine with states `Q` and tape alphabet `Γ`. -/
structure NTM (Q Γ : Type*) where
  start : Q
  accept : Q
  blank : Γ
  step : Q → Γ → Q → Γ → Dir → Bool

/-- A configuration of an NTM: control state, head position, and tape contents. -/
structure Config (Q Γ : Type*) where
  state : Q
  head : ℕ
  tape : ℕ → Γ

/-- Initial configuration of `M` on input `x : List Γ`. -/
def initConfig {Q Γ : Type*} (M : NTM Q Γ) (x : List Γ) : Config Q Γ where
  state := M.start
  head := 0
  tape := fun j => if h : j < x.length then x[j] else M.blank

/-- One-step transition relation between NTM configurations. -/
def Step {Q Γ : Type*} (M : NTM Q Γ) (c₁ c₂ : Config Q Γ) : Prop :=
  ∃ d : Dir,
    M.step c₁.state (c₁.tape c₁.head) c₂.state (c₂.tape c₁.head) d = true ∧
    c₂.head = moveHead c₁.head d ∧
    ∀ j : ℕ, j ≠ c₁.head → c₂.tape j = c₁.tape j

/-- `M` accepts `x` within `T` steps if there is a `T`-step computation reaching `M.accept`. -/
def AcceptsWithin {Q Γ : Type*} (M : NTM Q Γ) (x : List Γ) (T : ℕ) : Prop :=
  ∃ run : Fin (T + 1) → Config Q Γ,
    run 0 = initConfig M x ∧
    (∀ t : Fin T, Step M (run t.castSucc) (run t.succ)) ∧
    ∃ t : Fin (T + 1), (run t).state = M.accept

lemma run_head_le {Q Γ : Type*} {M : NTM Q Γ} {x : List Γ} {T : ℕ}
    {run : Fin (T + 1) → Config Q Γ}
    (h0 : run 0 = initConfig M x)
    (hstep : ∀ t : Fin T, Step M (run t.castSucc) (run t.succ))
    (t : Fin (T + 1)) : (run t).head ≤ t.val := by
  induction t using Fin.induction with
  | zero => simp [h0, initConfig]
  | succ t ih =>
    rcases hstep t with ⟨d, _, hd, _⟩
    simp only [Fin.val_succ, hd]
    exact le_trans (moveHead_le_succ _ d) (Nat.succ_le_succ ih)

end NTM

section Reduction

/-- Boolean variables for the Cook-Levin tableau of a `T`-step computation. -/
inductive Var (Q Γ : Type*) (T : ℕ)
  | cell (t : Fin (T + 1)) (j : Fin (T + 1)) (a : Γ)
  | state (t : Fin (T + 1)) (q : Q)
  | head (t : Fin (T + 1)) (j : Fin (T + 1))
  deriving DecidableEq

/-- Enumerate all elements of a `Fintype` as a list. -/
noncomputable def allElems (α : Type*) [Fintype α] : List α :=
  (Finset.univ : Finset α).toList

lemma mem_allElems {α : Type*} [Fintype α] (a : α) : a ∈ allElems α := by
  simp [allElems]

lemma allElems_length {α : Type*} [Fintype α] :
    (allElems α).length = Fintype.card α := by
  simp [allElems]

/-- Well-formedness clauses: at each time `t`, unique state, unique head, and unique symbol per cell. -/
noncomputable def tableauWellFormed {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] (T : ℕ) : CNF (Var Q Γ T) :=
  (List.finRange (T + 1)).flatMap fun t =>
    exactlyOne ((allElems Q).map (Var.state t)) ++
    exactlyOne ((List.finRange (T + 1)).map (Var.head t)) ++
    (List.finRange (T + 1)).flatMap fun j =>
      exactlyOne ((allElems Γ).map (Var.cell t j))

/-- Initial configuration clauses at `t = 0`. -/
def initClauses {Q Γ : Type*} (M : NTM Q Γ) (x : List Γ) (T : ℕ) : CNF (Var Q Γ T) :=
  [[Literal.pos (Var.state 0 M.start)], [Literal.pos (Var.head 0 0)]] ++
  (List.finRange (T + 1)).map fun j =>
    [Literal.pos (Var.cell 0 j (if h : j.val < x.length then x[j.val] else M.blank))]

/-- Acceptance clause: `M.accept` is reached at some time `t ≤ T`. -/
def acceptClauses {Q Γ : Type*} (M : NTM Q Γ) (T : ℕ) : CNF (Var Q Γ T) :=
  [(List.finRange (T + 1)).map fun t => Literal.pos (Var.state t M.accept)]

/-- Tape inertia clauses: cells not under the head do not change from `t` to `t + 1`. -/
noncomputable def inertiaClauses {Q Γ : Type*} [Fintype Γ] (T : ℕ) : CNF (Var Q Γ T) :=
  (List.finRange T).flatMap fun t =>
    (List.finRange (T + 1)).flatMap fun j =>
      (allElems Γ).map fun a =>
        [Literal.pos (Var.head t.castSucc j),
         Literal.negLit (Var.cell t.castSucc j a),
         Literal.pos (Var.cell t.succ j a)]

/-- Transition validity check for `(q, a, j)` moving to `(q', b, j')`. -/
def isValidStep {Q Γ : Type*} (M : NTM Q Γ) {T : ℕ}
    (q : Q) (a : Γ) (j : Fin (T + 1)) (q' : Q) (b : Γ) (j' : Fin (T + 1)) : Bool :=
  [Dir.L, Dir.S, Dir.R].any fun d =>
    M.step q a q' b d && decide (moveHead j.val d = j'.val)

lemma isValidStep_eq_true {Q Γ : Type*} (M : NTM Q Γ) {T : ℕ}
    {q : Q} {a : Γ} {j : Fin (T + 1)} {q' : Q} {b : Γ} {j' : Fin (T + 1)} :
    isValidStep M q a j q' b j' = true ↔
      ∃ d : Dir, M.step q a q' b d = true ∧ moveHead j.val d = j'.val := by
  simp only [isValidStep, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨d, _, h1, h2⟩
    exact ⟨d, h1, h2⟩
  · rintro ⟨d, h1, h2⟩
    refine ⟨d, ?_, h1, h2⟩
    cases d <;> simp

/-- Transition clauses: forbid any 6-tuple `(q, a, j, q', b, j')` not matching a valid `M.step`. -/
noncomputable def transitionClauses {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    (M : NTM Q Γ) (T : ℕ) : CNF (Var Q Γ T) :=
  (List.finRange T).flatMap fun t =>
    (List.finRange (T + 1)).flatMap fun j =>
      (allElems Q).flatMap fun q =>
        (allElems Γ).flatMap fun a =>
          (allElems Q).flatMap fun q' =>
            (allElems Γ).flatMap fun b =>
              (List.finRange (T + 1)).flatMap fun j' =>
                if isValidStep M q a j q' b j' then []
                else [[Literal.negLit (Var.state t.castSucc q),
                       Literal.negLit (Var.head t.castSucc j),
                       Literal.negLit (Var.cell t.castSucc j a),
                       Literal.negLit (Var.state t.succ q'),
                       Literal.negLit (Var.head t.succ j'),
                       Literal.negLit (Var.cell t.succ j b)]]

/-- The Cook-Levin CNF formula for `M` accepting `x` within `T` steps. -/
noncomputable def cookLevinCNF {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : NTM Q Γ) (x : List Γ) (T : ℕ) : CNF (Var Q Γ T) :=
  tableauWellFormed T ++ initClauses M x T ++ acceptClauses M T ++
    inertiaClauses T ++ transitionClauses M T

/-! ### Correctness: Completeness (`AcceptsWithin → Satisfiable`) -/

private def tableauAssignment {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ] {T : ℕ}
    (run : Fin (T + 1) → Config Q Γ) : Var Q Γ T → Bool
  | .cell t j a => decide ((run t).tape j.val = a)
  | .state t q => decide ((run t).state = q)
  | .head t j => decide ((run t).head = j.val)

lemma cookLevinCNF_complete {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] {M : NTM Q Γ} {x : List Γ} {T : ℕ}
    (hacc : AcceptsWithin M x T) : Satisfiable (cookLevinCNF M x T) := by
  rcases hacc with ⟨run, h0, hstep, t_acc, ht_acc⟩
  let σ : Var Q Γ T → Bool := tableauAssignment run
  refine ⟨σ, ?_⟩
  simp only [cookLevinCNF, CNF.eval_append_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- tableauWellFormed
    simp only [tableauWellFormed, CNF.eval_flatMap_eq_true, CNF.eval_append_eq_true]
    intro t _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [exactlyOne_eval_eq_true]
      refine ⟨⟨Var.state t (run t).state, List.mem_map.mpr ⟨_, mem_allElems _, rfl⟩, by simp [σ, tableauAssignment]⟩, ?_⟩
      intro u hu v hv hσu hσv
      rcases List.mem_map.mp hu with ⟨q₁, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨q₂, _, rfl⟩
      simp only [σ, tableauAssignment, decide_eq_true_eq] at hσu hσv
      subst hσu hσv; rfl
    · rw [exactlyOne_eval_eq_true]
      have hhead : (run t).head < T + 1 :=
        Nat.lt_succ_of_le (le_trans (run_head_le h0 hstep t) (Nat.le_of_lt_succ t.isLt))
      let j₀ : Fin (T + 1) := ⟨(run t).head, hhead⟩
      refine ⟨⟨Var.head t j₀, List.mem_map.mpr ⟨j₀, List.mem_finRange _, rfl⟩, by simp [σ, tableauAssignment, j₀]⟩, ?_⟩
      intro u hu v hv hσu hσv
      rcases List.mem_map.mp hu with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨j₂, _, rfl⟩
      simp only [σ, tableauAssignment, decide_eq_true_eq] at hσu hσv
      have : j₁ = j₂ := Fin.ext (hσu.symm.trans hσv)
      subst this; rfl
    · intro j _
      rw [exactlyOne_eval_eq_true]
      refine ⟨⟨Var.cell t j ((run t).tape j.val), List.mem_map.mpr ⟨_, mem_allElems _, rfl⟩, by simp [σ, tableauAssignment]⟩, ?_⟩
      intro u hu v hv hσu hσv
      rcases List.mem_map.mp hu with ⟨a₁, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨a₂, _, rfl⟩
      simp only [σ, tableauAssignment, decide_eq_true_eq] at hσu hσv
      subst hσu hσv; rfl
  · -- initClauses
    rw [initClauses, CNF.eval_append_eq_true]
    refine ⟨?_, ?_⟩
    · rw [CNF.eval_eq_true]
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [Clause.eval_eq_true, σ, tableauAssignment, h0, initConfig]
    · rw [CNF.eval_eq_true]
      intro c hc
      rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
      simp [Clause.eval_eq_true, σ, tableauAssignment, h0, initConfig]
  · -- acceptClauses
    simp only [acceptClauses, CNF.eval_eq_true, List.mem_singleton, forall_eq, Clause.eval_eq_true]
    refine ⟨Literal.pos (Var.state t_acc M.accept), List.mem_map.mpr ⟨t_acc, List.mem_finRange _, rfl⟩, ?_⟩
    simp [σ, tableauAssignment, ht_acc]
  · -- inertiaClauses
    simp only [inertiaClauses, CNF.eval_flatMap_eq_true]
    intro t _ j _
    rw [CNF.eval_eq_true]
    intro c hc
    rcases List.mem_map.mp hc with ⟨a, _, rfl⟩
    rw [Clause.eval_eq_true]
    by_cases hhead : (run t.castSucc).head = j.val
    · refine ⟨Literal.pos (Var.head t.castSucc j), by simp, ?_⟩
      simp [σ, tableauAssignment, hhead]
    · by_cases ha : (run t.castSucc).tape j.val = a
      · rcases hstep t with ⟨d, _, _, h_inertia⟩
        have ha' : (run t.succ).tape j.val = a := by
          rw [h_inertia j.val (Ne.symm hhead), ha]
        refine ⟨Literal.pos (Var.cell t.succ j a), by simp, ?_⟩
        simp [σ, tableauAssignment, ha']
      · refine ⟨Literal.negLit (Var.cell t.castSucc j a), by simp, ?_⟩
        simp [σ, tableauAssignment, ha]
  · -- transitionClauses
    simp only [transitionClauses, CNF.eval_flatMap_eq_true]
    intro t _ j _ q _ a _ q' _ b _ j' _
    by_cases hval : isValidStep M q a j q' b j'
    · simp [hval, CNF.eval]
    · simp only [hval, Bool.false_eq_true, ↓reduceIte, CNF.eval_eq_true, List.mem_singleton,
        forall_eq, Clause.eval_eq_true]
      by_contra hall
      push Not at hall
      have h1 : σ (Var.state t.castSucc q) = true := by
        have := hall (Literal.negLit (Var.state t.castSucc q)) (by simp)
        simpa using this
      have h2 : σ (Var.head t.castSucc j) = true := by
        have := hall (Literal.negLit (Var.head t.castSucc j)) (by simp)
        simpa using this
      have h3 : σ (Var.cell t.castSucc j a) = true := by
        have := hall (Literal.negLit (Var.cell t.castSucc j a)) (by simp)
        simpa using this
      have h4 : σ (Var.state t.succ q') = true := by
        have := hall (Literal.negLit (Var.state t.succ q')) (by simp)
        simpa using this
      have h5 : σ (Var.head t.succ j') = true := by
        have := hall (Literal.negLit (Var.head t.succ j')) (by simp)
        simpa using this
      have h6 : σ (Var.cell t.succ j b) = true := by
        have := hall (Literal.negLit (Var.cell t.succ j b)) (by simp)
        simpa using this
      simp only [σ, tableauAssignment, decide_eq_true_eq] at h1 h2 h3 h4 h5 h6
      rcases hstep t with ⟨d, hδ, hd, _⟩
      apply hval
      rw [isValidStep_eq_true]
      refine ⟨d, ?_, ?_⟩
      · rw [← h1, ← h3, ← h4, ← h6, ← h2]
        exact hδ
      · rw [← h2, ← h5]
        exact hd.symm

/-! ### Correctness: Soundness (`Satisfiable → AcceptsWithin`) -/

lemma cookLevinCNF_sound {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] {M : NTM Q Γ} {x : List Γ} {T : ℕ}
    (hsat : Satisfiable (cookLevinCNF M x T)) : AcceptsWithin M x T := by
  rcases hsat with ⟨σ, hσ⟩
  simp only [cookLevinCNF, CNF.eval_append_eq_true] at hσ
  rcases hσ with ⟨⟨⟨⟨hwf, hinit⟩, hacc⟩, hinertia⟩, htrans⟩
  simp only [tableauWellFormed, CNF.eval_flatMap_eq_true, CNF.eval_append_eq_true] at hwf
  have hstate_ex : ∀ t : Fin (T + 1), ∃ q : Q, σ (Var.state t q) = true ∧
      ∀ q' : Q, σ (Var.state t q') = true → q' = q := by
    intro t
    have hw := (hwf t (List.mem_finRange t)).1.1
    rw [exactlyOne_eval_eq_true] at hw
    rcases hw with ⟨⟨v, hv, hσv⟩, huniq⟩
    rcases List.mem_map.mp hv with ⟨q, _, rfl⟩
    refine ⟨q, hσv, fun q' hσq' => ?_⟩
    have := huniq _ (List.mem_map.mpr ⟨q', mem_allElems _, rfl⟩) _ hv hσq' hσv
    exact Var.state.inj this |>.2
  have hhead_ex : ∀ t : Fin (T + 1), ∃ j : Fin (T + 1), σ (Var.head t j) = true ∧
      ∀ j' : Fin (T + 1), σ (Var.head t j') = true → j' = j := by
    intro t
    have hw := (hwf t (List.mem_finRange t)).1.2
    rw [exactlyOne_eval_eq_true] at hw
    rcases hw with ⟨⟨v, hv, hσv⟩, huniq⟩
    rcases List.mem_map.mp hv with ⟨j, _, rfl⟩
    refine ⟨j, hσv, fun j' hσj' => ?_⟩
    have := huniq _ (List.mem_map.mpr ⟨j', List.mem_finRange _, rfl⟩) _ hv hσj' hσv
    exact Var.head.inj this |>.2
  have hcell_ex : ∀ t j : Fin (T + 1), ∃ a : Γ, σ (Var.cell t j a) = true ∧
      ∀ a' : Γ, σ (Var.cell t j a') = true → a' = a := by
    intro t j
    have hw := (hwf t (List.mem_finRange t)).2 j (List.mem_finRange j)
    rw [exactlyOne_eval_eq_true] at hw
    rcases hw with ⟨⟨v, hv, hσv⟩, huniq⟩
    rcases List.mem_map.mp hv with ⟨a, _, rfl⟩
    refine ⟨a, hσv, fun a' hσa' => ?_⟩
    have := huniq _ (List.mem_map.mpr ⟨a', mem_allElems _, rfl⟩) _ hv hσa' hσv
    exact Var.cell.inj this |>.2.2
  choose q_fn hq_true hq_uniq using hstate_ex
  choose h_fn hh_true hh_uniq using hhead_ex
  choose c_fn hc_true hc_uniq using hcell_ex
  let run : Fin (T + 1) → Config Q Γ := fun t =>
    { state := q_fn t
      head := (h_fn t).val
      tape := fun k =>
        if hk : k < T + 1 then c_fn t ⟨k, hk⟩
        else if hx : k < x.length then x[k] else M.blank }
  refine ⟨run, ?_, ?_, ?_⟩
  · -- run 0 = initConfig M x
    rw [initClauses, CNF.eval_append_eq_true] at hinit
    rcases hinit with ⟨hinit1, hinit2⟩
    rw [CNF.eval_eq_true] at hinit1 hinit2
    have hs0 : σ (Var.state 0 M.start) = true := by
      have := hinit1 [Literal.pos (Var.state 0 M.start)] (by simp)
      simpa [Clause.eval_eq_true] using this
    have hh0 : σ (Var.head 0 0) = true := by
      have := hinit1 [Literal.pos (Var.head 0 0)] (by simp)
      simpa [Clause.eval_eq_true] using this
    have hq0 : q_fn 0 = M.start := (hq_uniq 0 M.start hs0).symm
    have hhd0 : h_fn 0 = 0 := (hh_uniq 0 0 hh0).symm
    have htape0 : run 0 = initConfig M x := by
      simp only [run, initConfig, hq0, hhd0, Fin.val_zero]
      congr 1
      funext k
      by_cases hk : k < T + 1
      · simp only [hk, ↓reduceDIte]
        have hc0 := hinit2 [Literal.pos (Var.cell 0 ⟨k, hk⟩ (if hx : k < x.length then x[k] else M.blank))]
          (List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩)
        simp only [Clause.eval_eq_true, List.mem_singleton, exists_eq_left, Literal.eval_pos] at hc0
        exact (hc_uniq 0 ⟨k, hk⟩ _ hc0).symm
      · simp only [hk, ↓reduceDIte]
    exact htape0
  · -- ∀ t : Fin T, Step M (run t.castSucc) (run t.succ)
    intro t
    let j := h_fn t.castSucc
    let j' := h_fn t.succ
    let q := q_fn t.castSucc
    let q' := q_fn t.succ
    let a := c_fn t.castSucc j
    let b := c_fn t.succ j
    simp only [transitionClauses, CNF.eval_flatMap_eq_true] at htrans
    have ht := htrans t (List.mem_finRange t) j (List.mem_finRange j)
      q (mem_allElems q) a (mem_allElems a) q' (mem_allElems q') b (mem_allElems b)
      j' (List.mem_finRange j')
    have hvalid : isValidStep M q a j q' b j' = true := by
      by_contra hnot
      have hnot' : isValidStep M q a j q' b j' = false := Bool.eq_false_iff.mpr hnot
      simp only [hnot', Bool.false_eq_true, ↓reduceIte, CNF.eval_eq_true, List.mem_singleton,
        forall_eq, Clause.eval_eq_true] at ht
      rcases ht with ⟨l, hl, hle⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [q, hq_true t.castSucc] at hle
      · simp [j, hh_true t.castSucc] at hle
      · simp [a, j, hc_true t.castSucc j] at hle
      · simp [q', hq_true t.succ] at hle
      · simp [j', hh_true t.succ] at hle
      · simp [b, j, hc_true t.succ j] at hle
    rw [isValidStep_eq_true] at hvalid
    rcases hvalid with ⟨d, hδ, hd⟩
    refine ⟨d, ?_, ?_, ?_⟩
    · simpa [run, j.isLt, q, q', a, b] using hδ
    · exact hd.symm
    · intro k hk
      simp only [run]
      by_cases hklt : k < T + 1
      · simp only [hklt, ↓reduceDIte]
        let jk : Fin (T + 1) := ⟨k, hklt⟩
        have hjk_ne : jk ≠ j := fun heq => hk (by simpa [jk, j] using congrArg Fin.val heq)
        have hhead_false : σ (Var.head t.castSucc jk) = false := by
          by_contra htrue
          have htrue' : σ (Var.head t.castSucc jk) = true := Bool.eq_true_of_not_eq_false htrue
          exact hjk_ne (hh_uniq t.castSucc jk htrue')
        simp only [inertiaClauses, CNF.eval_flatMap_eq_true] at hinertia
        have hi := hinertia t (List.mem_finRange t) jk (List.mem_finRange jk)
        rw [CNF.eval_eq_true] at hi
        have hi' := hi _ (List.mem_map.mpr ⟨c_fn t.castSucc jk, mem_allElems _, rfl⟩)
        rw [Clause.eval_eq_true] at hi'
        rcases hi' with ⟨l, hl, hle⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · simp [hhead_false] at hle
        · simp [hc_true t.castSucc jk] at hle
        · simp only [Literal.eval_pos] at hle
          exact (hc_uniq t.succ jk _ hle).symm
      · simp only [hklt, ↓reduceDIte]
  · -- acceptance
    simp only [acceptClauses, CNF.eval_eq_true, List.mem_singleton, forall_eq, Clause.eval_eq_true] at hacc
    rcases hacc with ⟨l, hl, hle⟩
    rcases List.mem_map.mp hl with ⟨t_acc, _, rfl⟩
    simp only [Literal.eval_pos] at hle
    exact ⟨t_acc, (hq_uniq t_acc M.accept hle).symm⟩

/-- **Cook-Levin Theorem**: `cookLevinCNF M x T` is satisfiable iff `M` accepts `x` within `T` steps. -/
theorem cook_levin {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : NTM Q Γ) (x : List Γ) (T : ℕ) :
    SAT (cookLevinCNF M x T) ↔ AcceptsWithin M x T :=
  ⟨cookLevinCNF_sound, cookLevinCNF_complete⟩

/-! ### Polynomial Size Bound -/

private lemma sum_map_eq_mul {α : Type*} (xs : List α) (c : ℕ) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ xs _ => simp [Nat.add_mul, Nat.add_comm]

/-- The number of clauses in `cookLevinCNF M x T` is polynomial in `T`, `|Q|`, and `|Γ|`. -/
theorem cookLevinCNF_size_le {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : NTM Q Γ) (x : List Γ) (T : ℕ) :
    (cookLevinCNF M x T).length ≤
      (T + 1) * (2 + Fintype.card Q * Fintype.card Q + (T + 1) * (T + 1) +
        (T + 1) * (1 + Fintype.card Γ * Fintype.card Γ)) +
      (2 + (T + 1)) + 1 +
      T * (T + 1) * Fintype.card Γ +
      T * (T + 1) * (T + 1) * (Fintype.card Q * Fintype.card Q) * (Fintype.card Γ * Fintype.card Γ) := by
  have hwf : (tableauWellFormed (Q := Q) (Γ := Γ) T).length ≤
      (T + 1) * (2 + Fintype.card Q * Fintype.card Q + (T + 1) * (T + 1) +
        (T + 1) * (1 + Fintype.card Γ * Fintype.card Γ)) := by
    simp only [tableauWellFormed, List.length_flatMap]
    refine le_trans (sum_map_le_mul _ _
      (2 + Fintype.card Q * Fintype.card Q + (T + 1) * (T + 1) +
        (T + 1) * (1 + Fintype.card Γ * Fintype.card Γ)) fun t _ => ?_) (by simp)
    simp only [List.length_append, List.length_flatMap]
    have h1 : (exactlyOne ((allElems Q).map (Var.state (Γ := Γ) t))).length ≤
        1 + Fintype.card Q * Fintype.card Q := by
      simpa [allElems_length] using exactlyOne_length_le ((allElems Q).map (Var.state (Γ := Γ) t))
    have h2 : (exactlyOne ((List.finRange (T + 1)).map (Var.head (Q := Q) (Γ := Γ) t))).length ≤
        1 + (T + 1) * (T + 1) := by
      simpa using exactlyOne_length_le ((List.finRange (T + 1)).map (Var.head (Q := Q) (Γ := Γ) t))
    have h3 : ((List.finRange (T + 1)).map fun j =>
        (exactlyOne ((allElems Γ).map (Var.cell (Q := Q) t j))).length).sum ≤
        (T + 1) * (1 + Fintype.card Γ * Fintype.card Γ) := by
      refine le_trans (sum_map_le_mul _ _ (1 + Fintype.card Γ * Fintype.card Γ) fun j _ => ?_) (by simp)
      simpa [allElems_length] using exactlyOne_length_le ((allElems Γ).map (Var.cell (Q := Q) t j))
    omega
  have hinit : (initClauses M x T).length = 2 + (T + 1) := by
    simp [initClauses]; omega
  have hacc : (acceptClauses M T).length = 1 := by
    simp [acceptClauses]
  have hinert : (inertiaClauses (Q := Q) (Γ := Γ) T).length = T * (T + 1) * Fintype.card Γ := by
    simp only [inertiaClauses, List.length_flatMap, List.length_map, allElems_length,
      sum_map_eq_mul, List.length_finRange]
    ring
  have htrans : (transitionClauses M T).length ≤
      T * (T + 1) * (T + 1) * (Fintype.card Q * Fintype.card Q) * (Fintype.card Γ * Fintype.card Γ) := by
    simp only [transitionClauses, List.length_flatMap]
    have hb : ∀ (t : Fin T) (j : Fin (T + 1)) (q : Q) (a : Γ) (q' : Q) (b : Γ),
        ((List.finRange (T + 1)).map fun j' =>
          (if isValidStep M q a j q' b j' then ([] : CNF (Var Q Γ T))
           else [[Literal.negLit (Var.state t.castSucc q),
                  Literal.negLit (Var.head t.castSucc j),
                  Literal.negLit (Var.cell t.castSucc j a),
                  Literal.negLit (Var.state t.succ q'),
                  Literal.negLit (Var.head t.succ j'),
                  Literal.negLit (Var.cell t.succ j b)]]).length).sum ≤ T + 1 := by
      intro t j q a q' b
      refine le_trans (sum_map_le_mul _ _ 1 fun j' _ => by split_ifs <;> simp) (by simp)
    have hb1 : ∀ (t : Fin T) (j : Fin (T + 1)) (q : Q) (a : Γ) (q' : Q),
        ((allElems Γ).map fun b => _).sum ≤ Fintype.card Γ * (T + 1) := fun t j q a q' =>
      le_trans (sum_map_le_mul _ _ (T + 1) fun b _ => hb t j q a q' b) (by simp [allElems_length])
    have hb2 : ∀ (t : Fin T) (j : Fin (T + 1)) (q : Q) (a : Γ),
        ((allElems Q).map fun q' => _).sum ≤ Fintype.card Q * (Fintype.card Γ * (T + 1)) := fun t j q a =>
      le_trans (sum_map_le_mul _ _ (Fintype.card Γ * (T + 1)) fun q' _ => hb1 t j q a q')
        (by simp [allElems_length])
    have hb3 : ∀ (t : Fin T) (j : Fin (T + 1)) (q : Q),
        ((allElems Γ).map fun a => _).sum ≤ Fintype.card Γ * (Fintype.card Q * (Fintype.card Γ * (T + 1))) := fun t j q =>
      le_trans (sum_map_le_mul _ _ (Fintype.card Q * (Fintype.card Γ * (T + 1))) fun a _ => hb2 t j q a)
        (by simp [allElems_length])
    have hb4 : ∀ (t : Fin T) (j : Fin (T + 1)),
        ((allElems Q).map fun q => _).sum ≤ Fintype.card Q * (Fintype.card Γ * (Fintype.card Q * (Fintype.card Γ * (T + 1)))) := fun t j =>
      le_trans (sum_map_le_mul _ _ (Fintype.card Γ * (Fintype.card Q * (Fintype.card Γ * (T + 1)))) fun q _ => hb3 t j q)
        (by simp [allElems_length])
    have hb5 : ∀ (t : Fin T),
        ((List.finRange (T + 1)).map fun j => _).sum ≤
          (T + 1) * (Fintype.card Q * (Fintype.card Γ * (Fintype.card Q * (Fintype.card Γ * (T + 1))))) := fun t =>
      le_trans (sum_map_le_mul _ _ (Fintype.card Q * (Fintype.card Γ * (Fintype.card Q * (Fintype.card Γ * (T + 1)))))
        fun j _ => hb4 t j) (by simp)
    have hb6 := sum_map_le_mul (List.finRange T) _
      ((T + 1) * (Fintype.card Q * (Fintype.card Γ * (Fintype.card Q * (Fintype.card Γ * (T + 1))))))
      fun t _ => hb5 t
    simp only [List.length_finRange] at hb6
    exact le_trans hb6 (by ring_nf; exact le_rfl)
  simp only [cookLevinCNF, List.length_append]
  omega

end Reduction

end CookLevin
