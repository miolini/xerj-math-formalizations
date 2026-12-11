module

public import Mathlib.Data.Fin.Basic

/-!
# Structured program theorem (Böhm–Jacopini theorem)

This file proves the structured program theorem (Böhm–Jacopini theorem, `Q2635326` in the
Xerj Math observatory / Mathlib 1000+ list), including the single-`while`-loop normal form
(the folk theorem):

* `StructuredProgram.FlowStep` and `StructuredProgram.Flowchart`: arbitrary finite control-flow
  graphs (unstructured `goto` flowcharts) over a data state `σ` and finite label set `Fin n`.
* `StructuredProgram.Flowchart.Eval` and `StructuredProgram.Flowchart.TerminatesWith`: big-step
  operational semantics for flowcharts.
* `StructuredProgram.Structured`, `StructuredProgram.Structured.Eval`, and
  `StructuredProgram.Structured.whileCount`: structured imperative programs built solely from
  `skip`, `assign`, sequencing (`seq`), `if-then-else` (`ite`), and `while` loops (`whileLoop`).
* `StructuredProgram.compileFlowchart`: explicit compilation of any flowchart into a structured
  program over `Option (Fin n) × σ` (adding a single program-counter variable) with
  `whileCount = 1`.
* `StructuredProgram.bohm_jacopini_simulation` and `StructuredProgram.bohm_jacopini_theorem`:
  exact bidirectional semantic equivalence between any finite flowchart and its single-`while`
  structured simulation.
-/

namespace StructuredProgram

public section

/-- A single control-flow instruction at a label of a flowchart over data state `σ` with `n`
labels (`Fin n`). -/
inductive FlowStep (σ : Type*) (n : ℕ) where
  | halt
  | assign (f : σ → σ) (next : Fin n)
  | branch (cond : σ → Bool) (thenLabel elseLabel : Fin n)

/-- A finite unstructured flowchart (arbitrary `goto` graph) over data state `σ` with `n`
labels and a designated entry label. -/
structure Flowchart (σ : Type*) (n : ℕ) where
  entry : Fin n
  body : Fin n → FlowStep σ n

/-- Single-step transition of a flowchart on `(pc, s) : Option (Fin n) × σ`, where `pc = none`
represents the halted state. -/
def Flowchart.step {σ : Type*} {n : ℕ} (F : Flowchart σ n) :
    Option (Fin n) × σ → Option (Fin n) × σ
  | (none, s) => (none, s)
  | (some l, s) =>
    match F.body l with
    | .halt => (none, s)
    | .assign f next => (some next, f s)
    | .branch cond l₁ l₂ => (some (if cond s then l₁ else l₂), s)

/-- Big-step operational semantics for flowcharts: `F.Eval (pc, s) s_fin` holds when starting
from `(pc, s)` eventually reaches the halted state `(none, s_fin)`. -/
inductive Flowchart.Eval {σ : Type*} {n : ℕ} (F : Flowchart σ n) :
    Option (Fin n) × σ → σ → Prop where
  | halt (s : σ) : F.Eval (none, s) s
  | step {l : Fin n} {s s_fin : σ} :
      F.Eval (F.step (some l, s)) s_fin → F.Eval (some l, s) s_fin

/-- A flowchart `F` terminates on input state `s₀` with output state `s_fin`. -/
def Flowchart.TerminatesWith {σ : Type*} {n : ℕ} (F : Flowchart σ n) (s₀ s_fin : σ) : Prop :=
  F.Eval (some F.entry, s₀) s_fin

/-- Structured imperative programs over state type `τ`, built exclusively from `skip`,
assignment, sequencing, `if-then-else`, and `while` loops (no `goto`). -/
inductive Structured (τ : Type*) where
  | skip
  | assign (f : τ → τ)
  | seq (p q : Structured τ)
  | ite (cond : τ → Bool) (p q : Structured τ)
  | whileLoop (cond : τ → Bool) (body : Structured τ)

/-- Number of `while` loops occurring in a structured program. -/
def Structured.whileCount {τ : Type*} : Structured τ → ℕ
  | .skip => 0
  | .assign _ => 0
  | .seq p q => p.whileCount + q.whileCount
  | .ite _ p q => p.whileCount + q.whileCount
  | .whileLoop _ body => body.whileCount + 1

/-- Big-step operational semantics for structured programs. -/
inductive Structured.Eval {τ : Type*} : Structured τ → τ → τ → Prop where
  | skip (s : τ) : Eval .skip s s
  | assign (f : τ → τ) (s : τ) : Eval (.assign f) s (f s)
  | seq {p q : Structured τ} {s₁ s₂ s₃ : τ} :
      Eval p s₁ s₂ → Eval q s₂ s₃ → Eval (.seq p q) s₁ s₃
  | iteTrue {c : τ → Bool} {p q : Structured τ} {s s' : τ} :
      c s = true → Eval p s s' → Eval (.ite c p q) s s'
  | iteFalse {c : τ → Bool} {p q : Structured τ} {s s' : τ} :
      c s = false → Eval q s s' → Eval (.ite c p q) s s'
  | whileFalse {c : τ → Bool} {body : Structured τ} {s : τ} :
      c s = false → Eval (.whileLoop c body) s s
  | whileTrue {c : τ → Bool} {body : Structured τ} {s₁ s₂ s₃ : τ} :
      c s₁ = true → Eval body s₁ s₂ → Eval (.whileLoop c body) s₂ s₃ →
        Eval (.whileLoop c body) s₁ s₃

/-- Determinism of flowchart big-step evaluation. -/
theorem flowchart_eval_deterministic {σ : Type*} {n : ℕ} {F : Flowchart σ n}
    {st : Option (Fin n) × σ} {s₁ s₂ : σ}
    (h1 : F.Eval st s₁) (h2 : F.Eval st s₂) : s₁ = s₂ := by
  induction h1 with
  | halt s =>
    cases h2
    rfl
  | step _ ih =>
    cases h2 with
    | step h2' => exact ih h2'

/-- Determinism of structured-program big-step evaluation. -/
theorem structured_eval_deterministic {τ : Type*} {p : Structured τ} {s s₁ s₂ : τ}
    (h1 : Structured.Eval p s s₁) (h2 : Structured.Eval p s s₂) : s₁ = s₂ := by
  induction h1 generalizing s₂ with
  | skip => cases h2; rfl
  | assign => cases h2; rfl
  | seq _ _ ih1 ih2 =>
    cases h2 with
    | seq h2a h2b =>
      have heq := ih1 h2a
      subst heq
      exact ih2 h2b
  | iteTrue hc _ ih =>
    cases h2 with
    | iteTrue _ h2' => exact ih h2'
    | iteFalse hc' _ => rw [hc] at hc'; contradiction
  | iteFalse hc _ ih =>
    cases h2 with
    | iteTrue hc' _ => rw [hc] at hc'; contradiction
    | iteFalse _ h2' => exact ih h2'
  | whileFalse hc =>
    cases h2 with
    | whileFalse _ => rfl
    | whileTrue hc' _ _ => rw [hc] at hc'; contradiction
  | whileTrue hc _ _ ih1 ih2 =>
    cases h2 with
    | whileFalse hc' => rw [hc] at hc'; contradiction
    | whileTrue _ h2a h2b =>
      have heq := ih1 h2a
      subst heq
      exact ih2 h2b

/-- Structured translation of a single flowchart instruction (zero `while` loops). -/
def compileStep {σ : Type*} {n : ℕ} : FlowStep σ n → Structured (Option (Fin n) × σ)
  | .halt => .assign fun (_, s) => (none, s)
  | .assign f next => .assign fun (_, s) => (some next, f s)
  | .branch cond l₁ l₂ =>
      .ite (fun (_, s) => cond s)
        (.assign fun (_, s) => (some l₁, s))
        (.assign fun (_, s) => (some l₂, s))

/-- Loop-free `if-then-else` chain dispatching on labels `< k` of a flowchart. -/
def dispatchAux {σ : Type*} {n : ℕ} (F : Flowchart σ n) :
    (k : ℕ) → k ≤ n → Structured (Option (Fin n) × σ)
  | 0, _ => .skip
  | k + 1, hk =>
      let lbl : Fin n := ⟨k, hk⟩
      .ite (fun (pc, _) => pc == some lbl)
        (compileStep (F.body lbl))
        (dispatchAux F k (Nat.le_of_succ_le hk))

/-- Loop-free dispatcher executing one step of flowchart `F` according to the program counter. -/
def dispatch {σ : Type*} {n : ℕ} (F : Flowchart σ n) : Structured (Option (Fin n) × σ) :=
  dispatchAux F n (Nat.le_refl n)

/-- Böhm–Jacopini compilation of an arbitrary finite flowchart `F` into a structured program
with a single `while` loop over `Option (Fin n) × σ`. -/
def compileFlowchart {σ : Type*} {n : ℕ} (F : Flowchart σ n) :
    Structured (Option (Fin n) × σ) :=
  .seq
    (.assign fun (_, s) => (some F.entry, s))
    (.whileLoop (fun (pc, _) => pc.isSome) (dispatch F))

end

/-! ### Helper lemmas for the compilation -/

private lemma compileStep_whileCount {σ : Type*} {n : ℕ} (s : FlowStep σ n) :
    (compileStep s).whileCount = 0 := by
  cases s <;> rfl

private lemma dispatchAux_whileCount {σ : Type*} {n : ℕ} (F : Flowchart σ n)
    (k : ℕ) (hk : k ≤ n) : (dispatchAux F k hk).whileCount = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [dispatchAux, Structured.whileCount, compileStep_whileCount, ih]

private lemma compileStep_eval {σ : Type*} {n : ℕ} (F : Flowchart σ n) (l : Fin n) (s : σ) :
    Structured.Eval (compileStep (F.body l)) (some l, s) (F.step (some l, s)) := by
  simp only [Flowchart.step]
  cases h : F.body l with
  | halt =>
    exact .assign _ _
  | assign f next =>
    exact .assign _ _
  | branch cond l₁ l₂ =>
    cases hc : cond s
    · simpa [compileStep, hc] using
        Structured.Eval.iteFalse (c := fun (_, s) => cond s) hc (.assign _ (some l, s))
    · simpa [compileStep, hc] using
        Structured.Eval.iteTrue (c := fun (_, s) => cond s) hc (.assign _ (some l, s))

private lemma dispatchAux_eval {σ : Type*} {n : ℕ} (F : Flowchart σ n)
    (k : ℕ) (hk : k ≤ n) (l : Fin n) (hl : l.val < k) (s : σ) :
    Structured.Eval (dispatchAux F k hk) (some l, s) (F.step (some l, s)) := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ hl).elim
  | succ k ih =>
    unfold dispatchAux
    by_cases hlk : l.val = k
    · have hlbl : l = ⟨k, hk⟩ := Fin.ext hlk
      subst hlbl
      exact .iteTrue (by simp) (compileStep_eval F ⟨k, hk⟩ s)
    · have hne : (some l == some (⟨k, hk⟩ : Fin n)) = false := by
        simp [Fin.ext_iff, hlk]
      exact .iteFalse hne (ih (Nat.le_of_succ_le hk) (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) hlk))

private lemma dispatch_eval {σ : Type*} {n : ℕ} (F : Flowchart σ n) (l : Fin n) (s : σ) :
    Structured.Eval (dispatch F) (some l, s) (F.step (some l, s)) :=
  dispatchAux_eval F n (Nat.le_refl n) l l.isLt s

private lemma while_eval_iff_flowchart_eval {σ : Type*} {n : ℕ} (F : Flowchart σ n)
    (st : Option (Fin n) × σ) (s_fin : σ) :
    Structured.Eval (.whileLoop (fun (pc, _) => pc.isSome) (dispatch F)) st (none, s_fin) ↔
      F.Eval st s_fin := by
  constructor
  · intro h
    generalize hP : Structured.whileLoop (fun (pc, _) => pc.isSome) (dispatch F) = P at h
    generalize hfin : (none, s_fin) = st_fin at h
    induction h with
    | whileFalse hc =>
      cases hP
      cases hfin
      exact .halt s_fin
    | @whileTrue _ _ st₁ st₂ st₃ hc hbody hrest _ ih2 =>
      cases hP
      cases st₁ with
      | mk pc s =>
        cases pc with
        | none => simp at hc
        | some l =>
          have hstep : st₂ = F.step (some l, s) :=
            structured_eval_deterministic hbody (dispatch_eval F l s)
          subst hstep
          exact .step (ih2 rfl hfin)
    | skip => cases hP
    | assign => cases hP
    | seq => cases hP
    | iteTrue => cases hP
    | iteFalse => cases hP
  · intro h
    induction h with
    | halt s =>
      exact .whileFalse rfl
    | step hnext ih =>
      exact .whileTrue rfl (dispatch_eval F _ _) ih

private lemma while_eval_halted {σ : Type*} {n : ℕ} (F : Flowchart σ n)
    {st st' : Option (Fin n) × σ}
    (h : Structured.Eval (.whileLoop (fun (pc, _) => pc.isSome) (dispatch F)) st st') :
    st'.1 = none := by
  generalize hP : Structured.whileLoop (fun (pc, _) => pc.isSome) (dispatch F) = P at h
  induction h with
  | whileFalse hc =>
    cases hP
    rename_i s
    cases s with
    | mk pc d =>
      cases pc with
      | none => rfl
      | some _ => simp at hc
  | whileTrue _ _ _ _ ih2 =>
    cases hP
    exact ih2 rfl
  | skip => cases hP
  | assign => cases hP
  | seq => cases hP
  | iteTrue => cases hP
  | iteFalse => cases hP

public section

/-- The compiled Böhm–Jacopini structured program uses exactly one `while` loop. -/
theorem compileFlowchart_whileCount {σ : Type*} {n : ℕ} (F : Flowchart σ n) :
    (compileFlowchart F).whileCount = 1 := by
  simp [compileFlowchart, dispatch, Structured.whileCount, dispatchAux_whileCount]

/-- **Exact simulation (Böhm–Jacopini)**: `compileFlowchart F` terminates at `(none, s_fin)`
from `(pc₀, s₀)` if and only if the original flowchart `F` terminates with `s_fin` on `s₀`. -/
theorem bohm_jacopini_simulation {σ : Type*} {n : ℕ} (F : Flowchart σ n)
    (pc₀ : Option (Fin n)) (s₀ s_fin : σ) :
    Structured.Eval (compileFlowchart F) (pc₀, s₀) (none, s_fin) ↔
      F.TerminatesWith s₀ s_fin := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
      cases h1
      exact (while_eval_iff_flowchart_eval F (some F.entry, s₀) s_fin).mp h2
  · intro h
    exact .seq (.assign _ _)
      ((while_eval_iff_flowchart_eval F (some F.entry, s₀) s_fin).mpr h)

/-- **Structured program theorem (Böhm–Jacopini / folk theorem)**: every finite flowchart `F`
over data state `σ` can be simulated by a structured program `P` (using only assignment,
sequencing, `if-then-else`, and a single `while` loop) over `Option (Fin n) × σ`. -/
theorem bohm_jacopini_theorem {σ : Type*} {n : ℕ} (F : Flowchart σ n) :
    ∃ P : Structured (Option (Fin n) × σ),
      P.whileCount = 1 ∧
      ∀ (pc₀ : Option (Fin n)) (s₀ s_fin : σ),
        (∃ pc', Structured.Eval P (pc₀, s₀) (pc', s_fin)) ↔ F.TerminatesWith s₀ s_fin := by
  refine ⟨compileFlowchart F, compileFlowchart_whileCount F, fun pc₀ s₀ s_fin => ?_⟩
  constructor
  · rintro ⟨pc', h⟩
    cases h with
    | seq h1 h2 =>
      cases h1
      have hpc : pc' = none := while_eval_halted F h2
      subst hpc
      exact (while_eval_iff_flowchart_eval F (some F.entry, s₀) s_fin).mp h2
  · intro h
    exact ⟨none, (bohm_jacopini_simulation F pc₀ s₀ s_fin).mpr h⟩

end

end StructuredProgram
