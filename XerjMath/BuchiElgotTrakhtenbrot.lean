/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases

/-!
# Büchi-Elgot-Trakhtenbrot Theorem

This file formalizes the Büchi-Elgot-Trakhtenbrot theorem (1960/1961), establishing the
equivalence between regular languages (recognized by deterministic finite automata) and languages
definable in Monadic Second-Order logic (`MSO`) over finite words.

Main definitions and theorems:

- `MSOFormula α k n`: Syntax of MSO formulas over finite words `List α` with `k` free
  first-order position variables (`Fin k`) and `n` free monadic second-order set variables
  (`Fin n`).
- `MSOFormula.Eval`: Semantics of `MSOFormula` on a word `w : List α` with variable
  assignments `vFO : Fin k → Fin w.length` and `vSO : Fin n → Set (Fin w.length)`.
- `dfa_to_mso`: Every language accepted by a finite-state `DFA α Q` is MSO-definable, by
  existentially quantifying set variables `X_q` encoding the accepting run.
- `mso_to_dfa`: Every MSO-definable language is accepted by a finite-state `DFA`, proved by
  structural induction on `MSOFormula` using product DFAs and `NFA.toDFA` (powerset
  construction) for first-order and second-order existential quantification.
- `buchi_elgot_trakhtenbrot`: Equivalence between DFA-regularity and MSO-definability.
-/

@[expose] public section

namespace BuchiElgotTrakhtenbrot

open Classical

section SyntaxSemantics

/-- Monadic Second-Order (`MSO`) formulas over finite words of `α`, with `k` free first-order
position variables and `n` free second-order set variables. -/
inductive MSOFormula (α : Type*) : ℕ → ℕ → Type _ where
  | lt {k n} : Fin k → Fin k → MSOFormula α k n
  | eq {k n} : Fin k → Fin k → MSOFormula α k n
  | label {k n} : α → Fin k → MSOFormula α k n
  | mem {k n} : Fin k → Fin n → MSOFormula α k n
  | bot {k n} : MSOFormula α k n
  | imp {k n} : MSOFormula α k n → MSOFormula α k n → MSOFormula α k n
  | existsFO {k n} : MSOFormula α (k + 1) n → MSOFormula α k n
  | existsSO {k n} : MSOFormula α k (n + 1) → MSOFormula α k n

namespace MSOFormula

/-- Negation `¬φ` as `φ → ⊥`. -/
def not {α : Type*} {k n : ℕ} (φ : MSOFormula α k n) : MSOFormula α k n :=
  φ.imp bot

/-- Truth `⊤` as `⊥ → ⊥`. -/
def top {α : Type*} {k n : ℕ} : MSOFormula α k n :=
  bot.imp bot

/-- Disjunction `φ ∨ ψ` as `¬φ → ψ`. -/
def or {α : Type*} {k n : ℕ} (φ ψ : MSOFormula α k n) : MSOFormula α k n :=
  φ.not.imp ψ

/-- Conjunction `φ ∧ ψ` as `¬(φ → ¬ψ)`. -/
def and {α : Type*} {k n : ℕ} (φ ψ : MSOFormula α k n) : MSOFormula α k n :=
  (φ.imp ψ.not).not

/-- Universal first-order quantifier `∀ x, φ`. -/
def allFO {α : Type*} {k n : ℕ} (φ : MSOFormula α (k + 1) n) : MSOFormula α k n :=
  (existsFO φ.not).not

/-- Semantics of an MSO formula on a word `w : List α` under first-order assignment
`vFO : Fin k → Fin w.length` and second-order assignment `vSO : Fin n → Set (Fin w.length)`. -/
def Eval {α : Type*} : ∀ {k n : ℕ}, MSOFormula α k n →
    (w : List α) → (Fin k → Fin w.length) → (Fin n → Set (Fin w.length)) → Prop
  | _, _, .lt i j, _, vFO, _ => vFO i < vFO j
  | _, _, .eq i j, _, vFO, _ => vFO i = vFO j
  | _, _, .label a i, w, vFO, _ => w.get (vFO i) = a
  | _, _, .mem i s, _, vFO, vSO => vFO i ∈ vSO s
  | _, _, .bot, _, _, _ => False
  | _, _, .imp φ ψ, w, vFO, vSO => (φ.Eval w vFO vSO) → (ψ.Eval w vFO vSO)
  | _, _, .existsFO φ, w, vFO, vSO => ∃ p : Fin w.length, φ.Eval w (Fin.snoc vFO p) vSO
  | _, _, .existsSO φ, w, vFO, vSO => ∃ S : Set (Fin w.length), φ.Eval w vFO (Fin.snoc vSO S)

@[simp]
lemma eval_not {α : Type*} {k n : ℕ} (φ : MSOFormula α k n) (w : List α)
    (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length)) :
    φ.not.Eval w vFO vSO ↔ ¬ φ.Eval w vFO vSO := Iff.rfl

@[simp]
lemma eval_top {α : Type*} {k n : ℕ} (w : List α)
    (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length)) :
    (top : MSOFormula α k n).Eval w vFO vSO ↔ True := by
  simp [top, Eval]

@[simp]
lemma eval_or {α : Type*} {k n : ℕ} (φ ψ : MSOFormula α k n) (w : List α)
    (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length)) :
    (φ.or ψ).Eval w vFO vSO ↔ φ.Eval w vFO vSO ∨ ψ.Eval w vFO vSO := by
  simp [or, not, Eval]; tauto

@[simp]
lemma eval_and {α : Type*} {k n : ℕ} (φ ψ : MSOFormula α k n) (w : List α)
    (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length)) :
    (φ.and ψ).Eval w vFO vSO ↔ φ.Eval w vFO vSO ∧ ψ.Eval w vFO vSO := by
  simp [and, not, Eval]

@[simp]
lemma eval_allFO {α : Type*} {k n : ℕ} (φ : MSOFormula α (k + 1) n) (w : List α)
    (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length)) :
    φ.allFO.Eval w vFO vSO ↔ ∀ p : Fin w.length, φ.Eval w (Fin.snoc vFO p) vSO := by
  simp [allFO, not, Eval]

/-- Big disjunction over a finite list of MSO formulas. -/
def disjList {α : Type*} {k n : ℕ} : List (MSOFormula α k n) → MSOFormula α k n
  | [] => bot
  | φ :: φs => φ.or (disjList φs)

@[simp]
lemma eval_disjList {α : Type*} {k n : ℕ} (φs : List (MSOFormula α k n)) (w : List α)
    (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length)) :
    (disjList φs).Eval w vFO vSO ↔ ∃ φ ∈ φs, φ.Eval w vFO vSO := by
  induction φs with
  | nil => simp [disjList, Eval]
  | cons φ φs ih => simp [disjList, ih]

/-- Big conjunction over a finite list of MSO formulas. -/
def conjList {α : Type*} {k n : ℕ} : List (MSOFormula α k n) → MSOFormula α k n
  | [] => top
  | φ :: φs => φ.and (conjList φs)

@[simp]
lemma eval_conjList {α : Type*} {k n : ℕ} (φs : List (MSOFormula α k n)) (w : List α)
    (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length)) :
    (conjList φs).Eval w vFO vSO ↔ ∀ φ ∈ φs, φ.Eval w vFO vSO := by
  induction φs with
  | nil => simp [conjList]
  | cons φ φs ih => simp [conjList, ih]

/-- Existential quantification over `m` second-order set variables. -/
def existsSOMany {α : Type*} {k : ℕ} : ∀ m : ℕ, MSOFormula α k m → MSOFormula α k 0
  | 0, φ => φ
  | m + 1, φ => existsSOMany m φ.existsSO

lemma eval_existsSOMany {α : Type*} {k : ℕ} (m : ℕ) (φ : MSOFormula α k m) (w : List α)
    (vFO : Fin k → Fin w.length) :
    (existsSOMany m φ).Eval w vFO Fin.elim0 ↔
      ∃ f : Fin m → Set (Fin w.length), φ.Eval w vFO f := by
  induction m with
  | zero =>
    simp only [existsSOMany]
    constructor
    · intro h; exact ⟨Fin.elim0, h⟩
    · rintro ⟨f, hf⟩
      convert hf
  | succ m ih =>
    simp only [existsSOMany, ih, Eval]
    constructor
    · rintro ⟨f, S, h⟩
      exact ⟨Fin.snoc f S, h⟩
    · rintro ⟨f, hf⟩
      refine ⟨Fin.init f, f (Fin.last m), ?_⟩
      convert hf
      exact Fin.snoc_init_self f

end MSOFormula

/-- The language of finite words `List α` defined by a closed MSO sentence `φ : MSOFormula α 0 0`. -/
def msoLanguage {α : Type*} (φ : MSOFormula α 0 0) : Language α :=
  {w : List α | φ.Eval w Fin.elim0 Fin.elim0}

/-- A language `L : Language α` is MSO-definable if `L = msoLanguage φ` for some MSO sentence `φ`. -/
def IsMSODefinable {α : Type*} (L : Language α) : Prop :=
  ∃ φ : MSOFormula α 0 0, msoLanguage φ = L

end SyntaxSemantics

section DFAToMSO

private lemma dfa_evalFrom_append {α Q : Type*} (M : DFA α Q) (q : Q) (u v : List α) :
    M.evalFrom q (u ++ v) = M.evalFrom (M.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp [DFA.evalFrom_cons, ih]

private lemma list_take_succ_eq {α : Type*} (w : List α) (i : ℕ) (hi : i < w.length) :
    w.take (i + 1) = w.take i ++ [w.get ⟨i, hi⟩] := by
  induction w generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.take_succ_cons, List.cons_append, List.get_cons_succ]
      congr 1
      exact ih i (Nat.lt_of_succ_lt_succ hi)

private lemma dfa_eval_take_succ {α Q : Type*} (M : DFA α Q) (w : List α)
    (i : ℕ) (hi : i < w.length) :
    M.eval (w.take (i + 1)) = M.step (M.eval (w.take i)) (w.get ⟨i, hi⟩) := by
  rw [list_take_succ_eq w i hi, DFA.eval, dfa_evalFrom_append, DFA.evalFrom_singleton]

/-- **DFA to MSO**: Every language accepted by a finite-state `DFA α Q` is MSO-definable. -/
theorem dfa_to_mso {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q] (M : DFA α Q) :
    IsMSODefinable M.accepts := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let m := Fintype.card Q
  let qs : List Q := (List.finRange m).map e.symm
  let as : List α := (Finset.univ : Finset α).toList
  -- Nonempty word formula: encode run states `X_q` (state after reading position `x`)
  -- At `k = 0, n = m`:
  -- 1. Partition: ∀ x, (⋁_q x ∈ X_q) ∧ (⋀_{q₁ ≠ q₂} ¬(x ∈ X_{q₁} ∧ x ∈ X_{q₂}))
  let partF : MSOFormula α 0 m :=
    MSOFormula.allFO <|
      (MSOFormula.disjList (qs.map fun q => MSOFormula.mem (Fin.last 0) (e q))).and
      (MSOFormula.conjList <| qs.flatMap fun q₁ => qs.map fun q₂ =>
        if q₁ = q₂ then MSOFormula.top
        else (MSOFormula.and (MSOFormula.mem (Fin.last 0) (e q₁))
          (MSOFormula.mem (Fin.last 0) (e q₂))).not)
  -- 2. First position `x`: `¬ ∃ y, y < x` → `⋁_a (Q_a(x) ∧ x ∈ X_{step start a})`
  let isFirst : MSOFormula α 1 m :=
    (MSOFormula.existsFO (MSOFormula.lt (Fin.last 1) 0)).not
  let startF : MSOFormula α 0 m :=
    MSOFormula.allFO <|
      isFirst.imp <|
        MSOFormula.disjList (as.map fun a =>
          (MSOFormula.label a (Fin.last 0)).and
            (MSOFormula.mem (Fin.last 0) (e (M.step M.start a))))
  -- 3. Successor step: `∀ x y, isSucc x y → ⋀_{q, a} (x ∈ X_q ∧ Q_a(y)) → y ∈ X_{step q a}`
  -- Here `0` is `x`, `1` is `y` inside the two `allFO`s.
  let isSucc : MSOFormula α 2 m :=
    (MSOFormula.lt 0 1).and
      (MSOFormula.existsFO ((MSOFormula.lt 0 (Fin.last 2)).and (MSOFormula.lt (Fin.last 2) 1))).not
  let stepF : MSOFormula α 0 m :=
    MSOFormula.allFO <| MSOFormula.allFO <|
      isSucc.imp <|
        MSOFormula.conjList <| qs.flatMap fun q => as.map fun a =>
          ((MSOFormula.mem 0 (e q)).and (MSOFormula.label a 1)).imp
            (MSOFormula.mem 1 (e (M.step q a)))
  -- 4. Last position `x`: `¬ ∃ y, x < y` → `⋁_{q ∈ accept} x ∈ X_q`
  let isLast : MSOFormula α 1 m :=
    (MSOFormula.existsFO (MSOFormula.lt 0 (Fin.last 1))).not
  let acceptF : MSOFormula α 0 m :=
    MSOFormula.allFO <|
      isLast.imp <|
        MSOFormula.disjList ((qs.filter (· ∈ M.accept)).map fun q =>
          MSOFormula.mem (Fin.last 0) (e q))
  let runF : MSOFormula α 0 0 :=
    MSOFormula.existsSOMany m (partF.and (startF.and (stepF.and acceptF)))
  -- Empty word formula: `∀ x, ⊥`
  let isEmptyF : MSOFormula α 0 0 := MSOFormula.allFO MSOFormula.bot
  let emptyBranch : MSOFormula α 0 0 :=
    if M.start ∈ M.accept then isEmptyF else MSOFormula.bot
  let nonemptyBranch : MSOFormula α 0 0 :=
    (MSOFormula.existsFO MSOFormula.top).and runF
  let φ : MSOFormula α 0 0 := emptyBranch.or nonemptyBranch
  refine ⟨φ, ?_⟩
  ext w
  simp only [msoLanguage, DFA.mem_accepts]
  change φ.Eval w Fin.elim0 Fin.elim0 ↔ M.eval w ∈ M.accept
  cases w with
  | nil =>
    have hne : ¬ (MSOFormula.existsFO MSOFormula.top : MSOFormula α 0 0).Eval [] Fin.elim0 Fin.elim0 := by
      simp [MSOFormula.Eval]
    have hemp : isEmptyF.Eval [] Fin.elim0 Fin.elim0 := by
      simp [isEmptyF, MSOFormula.Eval]
    simp only [φ, MSOFormula.eval_or, MSOFormula.eval_and, emptyBranch, nonemptyBranch,
      DFA.eval, DFA.evalFrom_nil]
    split_ifs with hacc
    · simp [hemp, hacc]
    · simp [hacc, MSOFormula.Eval]
  | cons hd tl =>
    let w := hd :: tl
    have h_not_empty : ¬ isEmptyF.Eval w Fin.elim0 Fin.elim0 := by
      simp only [isEmptyF, MSOFormula.eval_allFO, MSOFormula.Eval, not_forall, not_false_eq_true]
      exact ⟨⟨0, Nat.succ_pos _⟩, trivial⟩
    have h_empty_false : ¬ emptyBranch.Eval w Fin.elim0 Fin.elim0 := by
      dsimp [emptyBranch]
      split_ifs
      · exact h_not_empty
      · simp [MSOFormula.Eval]
    have h_nonempty_true : (MSOFormula.existsFO MSOFormula.top : MSOFormula α 0 0).Eval w Fin.elim0 Fin.elim0 := by
      simp only [MSOFormula.Eval, MSOFormula.eval_top]
      exact ⟨⟨0, Nat.succ_pos _⟩, trivial⟩
    dsimp only [φ]
    rw [MSOFormula.eval_or, eq_false h_empty_false]
    simp only [false_or]
    dsimp only [nonemptyBranch, runF]
    rw [MSOFormula.eval_and, MSOFormula.eval_existsSOMany, eq_true h_nonempty_true]
    simp only [true_and, MSOFormula.eval_and]
    have h_qs_mem : ∀ q : Q, q ∈ qs := fun q => by
      simp only [qs, List.mem_map, List.mem_finRange, true_and]
      exact ⟨e q, e.symm_apply_apply q⟩
    have h_as_mem : ∀ a : α, a ∈ as := fun a => by
      simp [as]
    constructor
    · rintro ⟨f, hpart, hstart, hstep, hacc⟩
      -- Prove by induction on `i < w.length` that `p ∈ f (e (M.eval (w.take (i + 1))))`.
      have h_run : ∀ (i : ℕ) (hi : i < w.length),
          (⟨i, hi⟩ : Fin w.length) ∈ f (e (M.eval (w.take (i + 1)))) := by
        intro i
        induction i with
        | zero =>
          intro hi
          simp only [startF, MSOFormula.eval_allFO, MSOFormula.Eval, isFirst,
            MSOFormula.eval_not, MSOFormula.eval_disjList, List.mem_map] at hstart
          have h0_first : ¬ ∃ y : Fin w.length, y < ⟨0, hi⟩ := by
            rintro ⟨y, hy⟩; exact Nat.not_lt_zero y.1 hy
          obtain ⟨ψ, ⟨a, _, rfl⟩, ha⟩ := hstart ⟨0, hi⟩ h0_first
          rw [MSOFormula.eval_and] at ha
          rcases ha with ⟨ha_lbl, ha_mem⟩
          simp only [MSOFormula.Eval, Fin.last, Fin.snoc] at ha_lbl ha_mem
          have h_take1 : w.take 1 = [w.get ⟨0, hi⟩] := by
            simp [w]
          have h_eq : w.get ⟨0, hi⟩ = a := ha_lbl
          rw [h_take1, DFA.eval, DFA.evalFrom_singleton, h_eq]
          exact ha_mem
        | succ i ih =>
          intro hi
          have hi_lt : i < w.length := Nat.lt_of_succ_lt hi
          have ih_i := ih hi_lt
          simp only [stepF, MSOFormula.eval_allFO, MSOFormula.Eval, isSucc,
            MSOFormula.eval_and, MSOFormula.eval_not, MSOFormula.eval_conjList,
            List.mem_flatMap, List.mem_map] at hstep
          have hsucc : (⟨i, hi_lt⟩ : Fin w.length) < ⟨i + 1, hi⟩ ∧
              ¬ ∃ z : Fin w.length, (⟨i, hi_lt⟩ : Fin w.length) < z ∧ z < ⟨i + 1, hi⟩ := by
            refine ⟨Nat.lt_succ_self i, ?_⟩
            rintro ⟨z, hz1, hz2⟩
            change i < z.1 at hz1
            change z.1 < i + 1 at hz2
            omega
          have hstep_i := hstep ⟨i, hi_lt⟩ ⟨i + 1, hi⟩ hsucc
          have h_mem_step := hstep_i _ ⟨M.eval (w.take (i + 1)), h_qs_mem _, w.get ⟨i + 1, hi⟩,
            h_as_mem _, rfl⟩ (by rw [MSOFormula.eval_and]; exact ⟨ih_i, rfl⟩)
          rw [dfa_eval_take_succ M w (i + 1) hi]
          exact h_mem_step
      have h_last_pos : ¬ ∃ y : Fin w.length, (⟨w.length - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ : Fin w.length) < y := by
        rintro ⟨y, hy⟩
        change w.length - 1 < y.1 at hy
        omega
      simp only [acceptF, MSOFormula.eval_allFO, MSOFormula.Eval, isLast, MSOFormula.eval_not,
        MSOFormula.eval_disjList, List.mem_map, List.mem_filter] at hacc
      obtain ⟨ψ, ⟨q, ⟨_, hq_acc⟩, rfl⟩, hq_mem⟩ :=
        hacc ⟨w.length - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ h_last_pos
      have h_run_last := h_run (w.length - 1) (Nat.sub_lt (Nat.succ_pos _) zero_lt_one)
      have h_take_all : w.take (w.length - 1 + 1) = w := by
        have h_len : w.length - 1 + 1 = w.length := by simp [w]
        rw [h_len, List.take_length]
      rw [h_take_all] at h_run_last
      -- By uniqueness of partition `hpart`, `q = M.eval w`.
      simp only [partF, MSOFormula.eval_allFO, MSOFormula.eval_and, MSOFormula.eval_conjList,
        List.mem_flatMap, List.mem_map] at hpart
      have h_uniq := (hpart ⟨w.length - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩).2
      by_cases hqe : q = M.eval w
      · rw [← hqe]; simpa using hq_acc
      · exfalso
        have h_bad := h_uniq _ ⟨q, h_qs_mem q, M.eval w, h_qs_mem _, rfl⟩
        simp only [hqe, ite_false, MSOFormula.eval_not, MSOFormula.eval_and, MSOFormula.Eval] at h_bad
        simp only [MSOFormula.Eval, Fin.last, Fin.snoc] at hq_mem
        exact h_bad (by simpa [Fin.last, Fin.snoc] using And.intro hq_mem h_run_last)
    · intro h_eval_acc
      let f : Fin m → Set (Fin w.length) :=
        fun j => {p : Fin w.length | e (M.eval (w.take (p.1 + 1))) = j}
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · -- partF
        simp only [partF, MSOFormula.eval_allFO, MSOFormula.eval_and, MSOFormula.eval_disjList,
          MSOFormula.eval_conjList, List.mem_map, List.mem_flatMap]
        intro p
        refine ⟨⟨_, ⟨M.eval (w.take (p.1 + 1)), h_qs_mem _, rfl⟩, ?_⟩, ?_⟩
        · change p ∈ f (e (M.eval (w.take (p.1 + 1))))
          rfl
        · intro ψ ⟨q₁, _, q₂, _, hψ⟩
          subst hψ
          split_ifs with hq
          · simp
          · simp only [MSOFormula.eval_not, MSOFormula.eval_and, MSOFormula.Eval, f]
            rintro ⟨h1, h2⟩
            exact hq (e.injective (h1.symm.trans h2))
      · -- startF
        simp only [startF, MSOFormula.eval_allFO, MSOFormula.Eval, isFirst,
          MSOFormula.eval_not, MSOFormula.eval_disjList, List.mem_map]
        intro p hp
        have hp0 : p.1 = 0 := by
          by_contra hne
          exact hp ⟨⟨0, Nat.succ_pos _⟩, Nat.pos_of_ne_zero hne⟩
        refine ⟨_, ⟨w.get p, h_as_mem _, rfl⟩, ?_⟩
        intro h_imp
        apply h_imp (by simp [MSOFormula.Eval, Fin.last, Fin.snoc]; rfl)
        change p ∈ f (e (M.step M.start (w.get p)))
        change e (M.eval (w.take (p.1 + 1))) = e (M.step M.start (w.get p))
        have h_take1 : w.take (p.1 + 1) = [w.get p] := by
          have : p = ⟨0, Nat.succ_pos _⟩ := Fin.ext hp0
          subst this
          simp [w]
        rw [h_take1, DFA.eval, DFA.evalFrom_singleton]
      · -- stepF
        simp only [stepF, MSOFormula.eval_allFO, MSOFormula.Eval, isSucc,
          MSOFormula.eval_and, MSOFormula.eval_not, MSOFormula.eval_conjList,
          List.mem_flatMap, List.mem_map]
        intro x y ⟨hxy, hno⟩ ψ ⟨q, _, a, _, hψ⟩
        subst hψ
        simp only [MSOFormula.Eval]
        rw [MSOFormula.eval_and]
        rintro ⟨hx_mem, hy_lbl⟩
        have hxy' : x.1 < y.1 := by simpa [Fin.snoc] using hxy
        have hno' : ¬ ∃ z : Fin w.length, x < z ∧ z < y := by
          rintro ⟨z, hz1, hz2⟩
          exact hno ⟨z, by simpa [Fin.snoc] using hz1, by simpa [Fin.snoc] using hz2⟩
        have hy_eq : y.1 = x.1 + 1 := by
          by_contra hne
          have hlt : x.1 + 1 < y.1 := Nat.lt_of_le_of_ne hxy' (Ne.symm hne)
          exact hno' ⟨⟨x.1 + 1, Nat.lt_trans hlt y.2⟩, Nat.lt_succ_self x.1, hlt⟩
        change x ∈ f (e q) at hx_mem
        change e (M.eval (w.take (x.1 + 1))) = e q at hx_mem
        have hq_eq : M.eval (w.take (x.1 + 1)) = q := e.injective hx_mem
        have hy_lbl' : w.get y = a := by simpa [MSOFormula.Eval, Fin.snoc] using hy_lbl
        change e (M.eval (w.take (y.1 + 1))) = e (M.step q a)
        rw [hy_eq, dfa_eval_take_succ M w (x.1 + 1) (hy_eq ▸ y.2), hq_eq]
        have hget : w.get ⟨x.1 + 1, hy_eq ▸ y.2⟩ = w.get y := by
          congr 1; exact Fin.ext hy_eq.symm
        rw [hget, hy_lbl']
      · -- acceptF
        simp only [acceptF, MSOFormula.eval_allFO, MSOFormula.Eval, isLast,
          MSOFormula.eval_not, MSOFormula.eval_disjList, List.mem_map, List.mem_filter]
        intro p hp
        have hp_last : p.1 + 1 = w.length := by
          by_contra hne
          have hlt : p.1 + 1 < w.length := Nat.lt_of_le_of_ne p.2 hne
          exact hp ⟨⟨p.1 + 1, hlt⟩, Nat.lt_succ_self p.1⟩
        refine ⟨_, ⟨M.eval w, ⟨h_qs_mem _, by simpa using h_eval_acc⟩, rfl⟩, ?_⟩
        change p ∈ f (e (M.eval w))
        change e (M.eval (w.take (p.1 + 1))) = e (M.eval w)
        rw [hp_last, List.take_length]

end DFAToMSO

section MSOToDFA

/-- Extended alphabet encoding a symbol of `α`, `k` first-order indicator bits, and `n`
second-order membership bits. -/
abbrev ExtAlphabet (α : Type*) (k n : ℕ) := α × (Fin k → Bool) × (Fin n → Bool)

/-- Encoding of `(w, vFO, vSO)` as a word over `ExtAlphabet α k n`. -/
noncomputable def encodeWord {α : Type*} {k n : ℕ} (w : List α)
    (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length)) :
    List (ExtAlphabet α k n) :=
  List.ofFn fun p : Fin w.length =>
    (w.get p, fun i => decide (vFO i = p), fun s => decide (p ∈ vSO s))

@[simp]
lemma encodeWord_length {α : Type*} {k n : ℕ} (w : List α)
    (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length)) :
    (encodeWord w vFO vSO).length = w.length := by
  simp [encodeWord]

lemma encodeWord_get {α : Type*} {k n : ℕ} (w : List α)
    (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length))
    (p : Fin (encodeWord w vFO vSO).length) :
    (encodeWord w vFO vSO).get p =
      (w.get ⟨p.1, by simpa using p.2⟩,
       fun i => decide (vFO i = ⟨p.1, by simpa using p.2⟩),
       fun s => decide (⟨p.1, by simpa using p.2⟩ ∈ vSO s)) := by
  rcases p with ⟨i, hi⟩
  simp [encodeWord, List.get_eq_getElem]

/-- Product of two DFAs accepting `D₁.accepts ∩ D₂.accepts` (or any boolean combination). -/
private noncomputable def boolDFA {β Q₁ Q₂ : Type*} (D₁ : DFA β Q₁) (D₂ : DFA β Q₂)
    (op : Prop → Prop → Prop) : DFA β (Q₁ × Q₂) where
  step q a := (D₁.step q.1 a, D₂.step q.2 a)
  start := (D₁.start, D₂.start)
  accept := {q | op (q.1 ∈ D₁.accept) (q.2 ∈ D₂.accept)}

private lemma evalFrom_boolDFA {β Q₁ Q₂ : Type*} (D₁ : DFA β Q₁) (D₂ : DFA β Q₂)
    (op : Prop → Prop → Prop) (q : Q₁ × Q₂) (u : List β) :
    (boolDFA D₁ D₂ op).evalFrom q u = (D₁.evalFrom q.1 u, D₂.evalFrom q.2 u) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons]
    exact ih (D₁.step q.1 a, D₂.step q.2 a)

private lemma mem_accepts_boolDFA {β Q₁ Q₂ : Type*} (D₁ : DFA β Q₁) (D₂ : DFA β Q₂)
    (op : Prop → Prop → Prop) (u : List β) :
    u ∈ (boolDFA D₁ D₂ op).accepts ↔ op (u ∈ D₁.accepts) (u ∈ D₂.accepts) := by
  simp only [DFA.mem_accepts, DFA.eval, evalFrom_boolDFA]
  rfl

private noncomputable def ltDFA {α : Type*} (k n : ℕ) (i j : Fin k) : DFA (ExtAlphabet α k n) (Fin 4) where
  step q c :=
    match q with
    | 0 => match c.2.1 i, c.2.1 j with
      | true, false => 1
      | false, false => 0
      | _, _ => 3
    | 1 => match c.2.1 i, c.2.1 j with
      | false, true => 2
      | false, false => 1
      | _, _ => 3
    | 2 => match c.2.1 i, c.2.1 j with
      | false, false => 2
      | _, _ => 3
    | 3 => 3
  start := 0
  accept := {2}

/-- Every MSO formula `φ : MSOFormula α k n` admits a finite-state DFA over `ExtAlphabet α k n`
that agrees with `φ.Eval` on all valid encodings `encodeWord w vFO vSO`. -/
private theorem mso_to_dfa_aux {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {k n : ℕ} (φ : MSOFormula α k n),
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA (ExtAlphabet α k n) Q),
        ∀ (w : List α) (vFO : Fin k → Fin w.length) (vSO : Fin n → Set (Fin w.length)),
          encodeWord w vFO vSO ∈ D.accepts ↔ φ.Eval w vFO vSO
  | k, n, .lt i j => by
    refine ⟨Fin 4, inferInstance, ltDFA k n i j, ?_⟩
    intro w vFO vSO
    simp only [DFA.mem_accepts, ltDFA, Set.mem_singleton_iff]
    let u := encodeWord w vFO vSO
    have hu_len : u.length = w.length := encodeWord_length w vFO vSO
    have h_take : ∀ (m : ℕ) (hm : m ≤ w.length),
        (ltDFA k n i j).eval (u.take m) =
          if m ≤ (vFO i).1 ∧ m ≤ (vFO j).1 then 0
          else if (vFO i).1 < (vFO j).1 then
            if m ≤ (vFO j).1 then 1 else 2
          else 3 := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [DFA.eval, DFA.evalFrom_nil, ltDFA]
      | succ m ih =>
        intro hm
        have hm_lt : m < u.length := by omega
        rw [list_take_succ_eq u m hm_lt, DFA.eval, dfa_evalFrom_append, DFA.evalFrom_singleton]
        change (ltDFA k n i j).step ((ltDFA k n i j).eval (u.take m)) (u.get ⟨m, hm_lt⟩) = _
        rw [ih (Nat.le_of_lt hm)]
        have hci : (u.get ⟨m, hm_lt⟩).2.1 i = decide ((vFO i).1 = m) := by
          simp [u, encodeWord, Fin.ext_iff]
        have hcj : (u.get ⟨m, hm_lt⟩).2.1 j = decide ((vFO j).1 = m) := by
          simp [u, encodeWord, Fin.ext_iff]
        dsimp only [ltDFA]
        rw [hci, hcj]
        by_cases hmi : m ≤ (vFO i).1 <;> by_cases hmj : m ≤ (vFO j).1 <;>
          by_cases hij : (vFO i).1 < (vFO j).1 <;>
          by_cases heqi : (vFO i).1 = m <;> by_cases heqj : (vFO j).1 = m <;>
          simp [hmi, hmj, hij, heqi, heqj] <;>
          (try omega) <;>
          split_ifs <;>
          (try omega) <;>
          rfl
    have h_all := h_take w.length (le_refl _)
    have h_utake : u.take w.length = u := by rw [← hu_len, List.take_length]
    rw [h_utake] at h_all
    change (ltDFA k n i j).eval u = 2 ↔ vFO i < vFO j
    rw [h_all]
    have h1 : ¬ w.length ≤ (vFO i).1 := Nat.not_le_of_lt (vFO i).2
    have h2 : ¬ w.length ≤ (vFO j).1 := Nat.not_le_of_lt (vFO j).2
    simp only [h1, h2, and_self, ite_false]
    split_ifs with hij
    · exact ⟨fun _ => hij, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h hij⟩
  | k, n, .eq i j => by
    refine ⟨Bool, inferInstance,
      { step := fun q c => q && (c.2.1 i == c.2.1 j)
        start := true
        accept := {true} }, ?_⟩
    intro w vFO vSO
    have h_inv : ∀ (q : Bool) (u : List (ExtAlphabet α k n)),
        ({ step := fun q c => q && (c.2.1 i == c.2.1 j)
           start := true
           accept := {true} } : DFA (ExtAlphabet α k n) Bool).evalFrom q u = true ↔
          (q = true ∧ ∀ p : Fin u.length, (u.get p).2.1 i = (u.get p).2.1 j) := by
      intro q u
      induction u generalizing q with
      | nil => simp [DFA.evalFrom_nil]
      | cons c u ih =>
        rw [DFA.evalFrom_cons, ih]
        cases q <;> simp [Fin.forall_fin_succ]
    simp only [DFA.mem_accepts, DFA.eval, Set.mem_singleton_iff, h_inv, true_and, MSOFormula.Eval]
    constructor
    · intro h
      by_cases hlen : w.length = 0
      · exact Fin.elim0 ((vFO i).cast hlen)
      · have h0 := h ⟨vFO i, by simp⟩
        simp only [encodeWord, List.get_ofFn] at h0
        have heq : (vFO i : ℕ) = vFO i := rfl
        have h1 : decide (vFO i = ⟨(vFO i).1, (vFO i).2⟩) = true := by simp
        have h2 : decide (vFO j = ⟨(vFO i).1, (vFO i).2⟩) = true := h0.symm.trans h1
        rw [decide_eq_true_eq] at h2
        exact h2.symm
    · intro heq p
      simp only [encodeWord_get]
      rw [heq]
  | k, n, .label a i => by
    refine ⟨Bool, inferInstance,
      { step := fun q c => q && (!c.2.1 i || decide (c.1 = a))
        start := true
        accept := {true} }, ?_⟩
    intro w vFO vSO
    have h_inv : ∀ (q : Bool) (u : List (ExtAlphabet α k n)),
        ({ step := fun q c => q && (!c.2.1 i || decide (c.1 = a))
           start := true
           accept := {true} } : DFA (ExtAlphabet α k n) Bool).evalFrom q u = true ↔
          (q = true ∧ ∀ p : Fin u.length, (u.get p).2.1 i = true → (u.get p).1 = a) := by
      intro q u
      induction u generalizing q with
      | nil => simp [DFA.evalFrom_nil]
      | cons c u ih =>
        rw [DFA.evalFrom_cons, ih]
        cases q
        · simp
        · simp only [Bool.true_and, Fin.forall_fin_succ, List.length_cons, List.get_cons_zero,
            true_and]
          by_cases hci : c.2.1 i = true <;> simp [hci]
    simp only [DFA.mem_accepts, DFA.eval, Set.mem_singleton_iff, h_inv, true_and, MSOFormula.Eval]
    constructor
    · intro h
      have h0 := h ⟨(vFO i).1, by simp⟩
      simp only [encodeWord_get] at h0
      exact h0 (by simp)
    · intro h p hp
      simp only [encodeWord_get] at hp ⊢
      rw [decide_eq_true_eq] at hp
      rw [← hp, h]
  | k, n, .mem i s => by
    refine ⟨Bool, inferInstance,
      { step := fun q c => q && (!c.2.1 i || c.2.2 s)
        start := true
        accept := {true} }, ?_⟩
    intro w vFO vSO
    have h_inv : ∀ (q : Bool) (u : List (ExtAlphabet α k n)),
        ({ step := fun q c => q && (!c.2.1 i || c.2.2 s)
           start := true
           accept := {true} } : DFA (ExtAlphabet α k n) Bool).evalFrom q u = true ↔
          (q = true ∧ ∀ p : Fin u.length, (u.get p).2.1 i = true → (u.get p).2.2 s = true) := by
      intro q u
      induction u generalizing q with
      | nil => simp [DFA.evalFrom_nil]
      | cons c u ih =>
        rw [DFA.evalFrom_cons, ih]
        cases q
        · simp
        · simp only [Bool.true_and, Fin.forall_fin_succ, List.length_cons, List.get_cons_zero,
            true_and]
          by_cases hci : c.2.1 i = true <;> simp [hci]
    simp only [DFA.mem_accepts, DFA.eval, Set.mem_singleton_iff, h_inv, true_and, MSOFormula.Eval]
    constructor
    · intro h
      have h0 := h ⟨(vFO i).1, by simp⟩
      simp only [encodeWord_get] at h0
      simpa using h0 (by simp)
    · intro h p hp
      simp only [encodeWord_get] at hp ⊢
      rw [decide_eq_true_eq] at hp
      rw [← hp]; simp [h]
  | k, n, .bot => by
    refine ⟨Unit, inferInstance,
      { step := fun _ _ => ()
        start := ()
        accept := ∅ }, ?_⟩
    intro w vFO vSO
    simp [DFA.mem_accepts, MSOFormula.Eval]
  | k, n, .imp φ₁ φ₂ => by
    obtain ⟨Q₁, inst₁, D₁, h₁⟩ := mso_to_dfa_aux φ₁
    obtain ⟨Q₂, inst₂, D₂, h₂⟩ := mso_to_dfa_aux φ₂
    refine ⟨Q₁ × Q₂, @instFintypeProd Q₁ Q₂ inst₁ inst₂, boolDFA D₁ D₂ (· → ·), ?_⟩
    intro w vFO vSO
    rw [mem_accepts_boolDFA, h₁, h₂]
    rfl
  | k, n, .existsFO ψ => by
    obtain ⟨Qψ, instψ, Dψ, hψ⟩ := mso_to_dfa_aux ψ
    let N : NFA (ExtAlphabet α k n) (Qψ × Bool) :=
      { step := fun ⟨q, b⟩ c =>
          match b with
          | false => {(Dψ.step q (c.1, Fin.snoc c.2.1 false, c.2.2), false),
                      (Dψ.step q (c.1, Fin.snoc c.2.1 true, c.2.2), true)}
          | true => {(Dψ.step q (c.1, Fin.snoc c.2.1 false, c.2.2), true)}
        start := {(Dψ.start, false)}
        accept := {⟨q, true⟩ | q ∈ Dψ.accept} }
    refine ⟨Set (Qψ × Bool), @Set.fintype (Qψ × Bool) (@instFintypeProd Qψ Bool instψ inferInstance),
      N.toDFA, ?_⟩
    intro w vFO vSO
    rw [NFA.toDFA_correct, NFA.mem_accepts]
    simp only [MSOFormula.Eval]
    have h_nfa : ∀ (q : Qψ) (b : Bool) (u : List (ExtAlphabet α k n)) (q' : Qψ),
        (q', true) ∈ N.evalFrom {(q, b)} u ↔
          ∃ bs : Fin u.length → Bool,
            ((b = false ∧ ∃! p : Fin u.length, bs p = true) ∨
             (b = true ∧ ∀ p : Fin u.length, bs p = false)) ∧
            Dψ.evalFrom q (List.ofFn fun p : Fin u.length =>
              ((u.get p).1, Fin.snoc (u.get p).2.1 (bs p), (u.get p).2.2)) = q' := by
      intro q b u
      induction u generalizing q b with
      | nil =>
        intro q'
        simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          refine ⟨Fin.elim0, Or.inr ⟨rfl, fun p => Fin.elim0 p⟩, rfl⟩
        · rintro ⟨bs, (⟨rfl, ⟨p, _, _⟩⟩ | ⟨rfl, hq_b⟩), hq⟩
          · exact Fin.elim0 p
          · simp only [List.length_nil, List.ofFn_zero, DFA.evalFrom_nil] at hq
            exact ⟨hq.symm, rfl⟩
      | cons c u ih =>
        intro q'
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton]
        cases b
        · simp only [N]
          rw [NFA.evalFrom_eq_biUnion_singleton]
          simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop]
          constructor
          · rintro ⟨⟨q₁, b₁⟩, (h0 | h1), hmem⟩
            · cases h0
              rw [ih] at hmem
              obtain ⟨bs, (⟨_, p, hp, huniq⟩ | ⟨hfalse, _⟩), hq⟩ := hmem
              · refine ⟨Fin.cons false bs, Or.inl ⟨by simp, p.succ, hp, fun r hr => ?_⟩, ?_⟩
                · cases r using Fin.cases with
                  | zero => simp at hr
                  | succ r' => exact congrArg Fin.succ (huniq r' hr)
                · simpa [DFA.evalFrom_cons] using hq
              · contradiction
            · cases h1
              rw [ih] at hmem
              obtain ⟨bs, (⟨htrue, _⟩ | ⟨_, hfalse⟩), hq⟩ := hmem
              · contradiction
              · refine ⟨Fin.cons true bs, Or.inl ⟨by simp, 0, rfl, fun r hr => ?_⟩, ?_⟩
                · cases r using Fin.cases with
                  | zero => rfl
                  | succ r' => simp [hfalse r'] at hr
                · simpa [DFA.evalFrom_cons] using hq
          · rintro ⟨bs, (⟨_, p, hp, huniq⟩ | ⟨hfalse, _⟩), hq⟩
            · cases p using Fin.cases with
              | zero =>
                refine ⟨(_, true), Or.inr rfl, ?_⟩
                rw [ih]
                refine ⟨fun r => bs r.succ, Or.inr ⟨rfl, fun r => ?_⟩, ?_⟩
                · by_contra hne
                  have hr_eq : bs r.succ = true := Bool.eq_true_of_not_eq_false hne
                  exact absurd (huniq r.succ hr_eq) (Fin.succ_ne_zero r)
                · simpa [DFA.evalFrom_cons, hp] using hq
              | succ p' =>
                refine ⟨(_, false), Or.inl rfl, ?_⟩
                rw [ih]
                have hbs0 : bs 0 = false := by
                  by_contra hne
                  have h0_eq : bs 0 = true := Bool.eq_true_of_not_eq_false hne
                  exact absurd (huniq 0 h0_eq) (Fin.succ_ne_zero p').symm
                refine ⟨fun r => bs r.succ, Or.inl ⟨rfl, p', hp, fun r hr => ?_⟩, ?_⟩
                · exact Fin.succ_inj.mp (huniq r.succ hr)
                · simpa [DFA.evalFrom_cons, hbs0] using hq
            · contradiction
        · simp only [N]
          rw [ih]
          constructor
          · rintro ⟨bs, (⟨hfalse, _⟩ | ⟨_, hfalse⟩), hq⟩
            · contradiction
            · refine ⟨Fin.cons false bs, Or.inr ⟨by simp, fun r => ?_⟩, ?_⟩
              · cases r using Fin.cases with
                | zero => rfl
                | succ r' => exact hfalse r'
              · simpa [DFA.evalFrom_cons] using hq
          · rintro ⟨bs, (⟨htrue, _⟩ | ⟨_, hfalse⟩), hq⟩
            · contradiction
            · refine ⟨fun r => bs r.succ, Or.inr ⟨rfl, fun r => hfalse r.succ⟩, ?_⟩
              simpa [DFA.evalFrom_cons, hfalse 0] using hq
    constructor
    · rintro ⟨⟨q', b'⟩, hacc, heval⟩
      obtain ⟨q', hq'_acc, heq_q⟩ := hacc
      cases heq_q
      rw [NFA.evalFrom_eq_biUnion_singleton] at heval
      simp only [N, Set.mem_iUnion, Set.mem_singleton_iff] at heval
      obtain ⟨_, rfl, heval⟩ := heval
      rw [h_nfa] at heval
      obtain ⟨bs, (⟨_, p, hp, huniq⟩ | ⟨hfalse, _⟩), hq⟩ := heval
      · have hp' : p.1 < w.length := by simpa using p.2
        refine ⟨⟨p.1, hp'⟩, ?_⟩
        rw [← hψ]
        simp only [DFA.mem_accepts, DFA.eval]
        convert hq'_acc using 1
        rw [← hq]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [encodeWord, List.get_eq_getElem, List.getElem_ofFn]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last]
          have hi_u : i < (encodeWord w vFO vSO).length := by simpa using hi2
          by_cases heqi : i = p.1
          · have hbf : ∀ h : i < (encodeWord w vFO vSO).length, bs ⟨i, h⟩ = true := fun h => by
              have hp_u : (⟨i, h⟩ : Fin (encodeWord w vFO vSO).length) = p := Fin.ext heqi
              rw [hp_u, hp]
            exact Eq.trans (by simp [heqi]) (hbf _).symm
          · have hne : (⟨i, hi_u⟩ : Fin (encodeWord w vFO vSO).length) ≠ p :=
              fun h => heqi (congrArg Fin.val h)
            have hbf : ∀ h : i < (encodeWord w vFO vSO).length, bs ⟨i, h⟩ = false := fun h => by
              by_contra hnt
              have heq_p : (⟨i, h⟩ : Fin (encodeWord w vFO vSO).length) = p :=
                huniq ⟨i, h⟩ (Bool.eq_true_of_not_eq_false hnt)
              exact hne (Fin.ext (congrArg Fin.val heq_p))
            exact Eq.trans (by simp [Fin.ext_iff, Ne.symm heqi]) (hbf _).symm
        · intro j'; simp
      · contradiction
    · rintro ⟨p, hp⟩
      rw [← hψ, DFA.mem_accepts, DFA.eval] at hp
      refine ⟨(Dψ.eval (encodeWord w (Fin.snoc vFO p) vSO), true), ⟨_, hp, rfl⟩, ?_⟩
      rw [NFA.evalFrom_eq_biUnion_singleton]
      simp only [N, Set.mem_iUnion, Set.mem_singleton_iff]
      refine ⟨(Dψ.start, false), rfl, ?_⟩
      rw [h_nfa]
      let p' : Fin (encodeWord w vFO vSO).length := ⟨p.1, by simp⟩
      refine ⟨fun r => decide (r = p'), Or.inl ⟨rfl, p', by simp, fun r hr => by simpa using hr⟩, ?_⟩
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [encodeWord, List.get_eq_getElem, List.getElem_ofFn]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last, p']
        by_cases hi : i = p.1
        · simp [hi]; rfl
        · rw [@decide_eq_false _ _ (fun h => hi (congrArg Fin.val h).symm)]
          exact @decide_eq_false _ (instDecidableEqFin _ _ _) (fun h => hi (congrArg Fin.val h))
      · intro j'; simp
  | k, n, .existsSO ψ => by
    obtain ⟨Qψ, instψ, Dψ, hψ⟩ := mso_to_dfa_aux ψ
    have := instψ
    let N : NFA (ExtAlphabet α k n) Qψ :=
      { step := fun q c =>
          {Dψ.step q (c.1, c.2.1, Fin.snoc c.2.2 false),
           Dψ.step q (c.1, c.2.1, Fin.snoc c.2.2 true)}
        start := {Dψ.start}
        accept := Dψ.accept }
    refine ⟨Set Qψ, @Set.fintype Qψ instψ, N.toDFA, ?_⟩
    intro w vFO vSO
    rw [NFA.toDFA_correct, NFA.mem_accepts]
    simp only [MSOFormula.Eval]
    have h_nfa : ∀ (q : Qψ) (u : List (ExtAlphabet α k n)) (q' : Qψ),
        q' ∈ N.evalFrom {q} u ↔
          ∃ bs : Fin u.length → Bool,
            Dψ.evalFrom q (List.ofFn fun p : Fin u.length =>
              ((u.get p).1, (u.get p).2.1, Fin.snoc (u.get p).2.2 (bs p))) = q' := by
      intro q u
      induction u generalizing q with
      | nil =>
        intro q'
        simp only [NFA.evalFrom_nil, Set.mem_singleton_iff]
        constructor
        · rintro rfl; exact ⟨Fin.elim0, rfl⟩
        · rintro ⟨_, hq⟩; exact hq.symm
      | cons c u ih =>
        intro q'
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.evalFrom_eq_biUnion_singleton]
        simp only [N, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop]
        constructor
        · rintro ⟨q₁, (rfl | rfl), hmem⟩
          · rw [ih] at hmem
            obtain ⟨bs, hq⟩ := hmem
            refine ⟨Fin.cons false bs, ?_⟩
            simpa [DFA.evalFrom_cons] using hq
          · rw [ih] at hmem
            obtain ⟨bs, hq⟩ := hmem
            refine ⟨Fin.cons true bs, ?_⟩
            simpa [DFA.evalFrom_cons] using hq
        · rintro ⟨bs, hq⟩
          cases hbs0 : bs 0
          · refine ⟨_, Or.inl rfl, ?_⟩
            rw [ih]
            refine ⟨fun r => bs r.succ, ?_⟩
            simpa [DFA.evalFrom_cons, hbs0] using hq
          · refine ⟨_, Or.inr rfl, ?_⟩
            rw [ih]
            refine ⟨fun r => bs r.succ, ?_⟩
            simpa [DFA.evalFrom_cons, hbs0] using hq
    constructor
    · rintro ⟨q', hq'_acc, heval⟩
      rw [NFA.evalFrom_eq_biUnion_singleton] at heval
      simp only [N, Set.mem_iUnion, Set.mem_singleton_iff] at heval
      obtain ⟨_, rfl, heval⟩ := heval
      rw [h_nfa] at heval
      obtain ⟨bs, hq⟩ := heval
      refine ⟨{p : Fin w.length | bs ⟨p.1, by simp⟩ = true}, ?_⟩
      rw [← hψ, DFA.mem_accepts, DFA.eval]
      convert hq'_acc using 1
      rw [← hq]
      congr 1
      refine List.ext_get (by simp) fun i hi1 hi2 => ?_
      simp only [encodeWord, List.get_ofFn]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last, Set.mem_ofPred_eq, Bool.decide_eq_true]
        exact congrArg bs (Fin.ext rfl)
      · intro j'
        simp only [Fin.snoc_castSucc, decide_eq_decide]
        exact iff_of_eq (congrArg (· ∈ vSO j') (Fin.ext rfl))
    · rintro ⟨S, hS⟩
      rw [← hψ, DFA.mem_accepts, DFA.eval] at hS
      refine ⟨Dψ.eval (encodeWord w vFO (Fin.snoc vSO S)), hS, ?_⟩
      rw [NFA.evalFrom_eq_biUnion_singleton]
      simp only [N, Set.mem_iUnion, Set.mem_singleton_iff]
      refine ⟨Dψ.start, rfl, ?_⟩
      rw [h_nfa]
      refine ⟨fun r => decide (⟨r.1, by simpa using r.2⟩ ∈ S), ?_⟩
      congr 1
      refine List.ext_get (by simp) fun i hi1 hi2 => ?_
      simp only [encodeWord, List.get_ofFn]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last, decide_eq_decide]
        exact iff_of_eq (congrArg (· ∈ S) (Fin.ext rfl))
      · intro j'
        simp only [Fin.snoc_castSucc, decide_eq_decide]
        exact iff_of_eq (congrArg (· ∈ vSO j') (Fin.ext rfl))

/-- **MSO to DFA**: Every MSO-definable language is accepted by a finite-state `DFA`. -/
theorem mso_to_dfa {α : Type*} [Fintype α] [DecidableEq α] (φ : MSOFormula α 0 0) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q), D.accepts = msoLanguage φ := by
  obtain ⟨Q, _, D, hD⟩ := mso_to_dfa_aux φ
  let D' : DFA α Q :=
    { step := fun q a => D.step q (a, Fin.elim0, Fin.elim0)
      start := D.start
      accept := D.accept }
  refine ⟨Q, inferInstance, D', ?_⟩
  ext w
  simp only [DFA.mem_accepts]
  change D'.eval w ∈ D'.accept ↔ φ.Eval w Fin.elim0 Fin.elim0
  rw [← hD w Fin.elim0 Fin.elim0, DFA.mem_accepts]
  have h_eval : D'.eval w = D.eval (encodeWord w Fin.elim0 Fin.elim0) := by
    have hgen : ∀ (q : Q) (u : List α),
        D'.evalFrom q u = D.evalFrom q (u.map fun a => (a, Fin.elim0, Fin.elim0)) := by
      intro q u
      induction u generalizing q with
      | nil => rfl
      | cons a u ih => simp [D', DFA.evalFrom_cons, ih]
    rw [DFA.eval, hgen, DFA.eval]
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, encodeWord, List.getElem_ofFn]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext j <;> exact Fin.elim0 j
  rw [h_eval]

end MSOToDFA

section MainTheorem

/-- **Büchi-Elgot-Trakhtenbrot theorem**:
Over any finite alphabet `α`, a language `L : Language α` is recognized by a finite-state
deterministic finite automaton if and only if it is definable in Monadic Second-Order logic (`MSO`). -/
theorem buchi_elgot_trakhtenbrot {α : Type*} [Fintype α] [DecidableEq α] (L : Language α) :
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q), D.accepts = L) ↔ IsMSODefinable L := by
  constructor
  · rintro ⟨Q, _, D, rfl⟩
    exact dfa_to_mso D
  · rintro ⟨φ, rfl⟩
    exact mso_to_dfa φ

end MainTheorem

end BuchiElgotTrakhtenbrot
