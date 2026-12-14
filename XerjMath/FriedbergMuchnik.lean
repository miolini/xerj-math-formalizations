/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Pairing

/-!
# Friedberg-Muchnik Theorem

This file formalizes the Friedberg-Muchnik theorem (1956/1957) via a finite-injury priority
construction. Given an indexed family of stage-bounded oracle computations `Φ_e^X(x)[s]`
(`OracleSystem`) satisfying the step-bound, use principle, and monotonicity axioms, the
construction produces two sets `A, B ⊆ ℕ` (limiting unions of finite stage approximations
`A_s, B_s`) that are Turing-incomparable: neither `A` is `O`-computable from `B` nor `B` is
`O`-computable from `A`, and every priority requirement is injured only finitely often.

Main definitions and theorems:

- `OracleSystem`: Indexed family of stage-bounded oracle computations `eval e X x s` with use
  function `use e X x s`, satisfying `step_bound`, `use_principle`, and `mono`.
- `Computes O e X S`: `Φ_e^X` totals and computes the characteristic function of `S ⊆ ℕ`.
- `stageState O s`, `setA O`, `setB O`: The finite-injury priority construction at stage `s` and
  its limiting sets `A = ⋃ s, A_s` and `B = ⋃ s, B_s`.
- `restraint_invariant`: At every stage `s` and for all `m < n`, `res s m ≤ wit s n`.
- `finite_injury`: Every requirement `n` acts at most finitely many times.
- `restraint_preservation`: Once no higher-priority requirement `m < n` acts after stage `s₀`,
  elements below `res (s₀ + 1) n` are never enumerated into `A` or `B` after stage `s₀`.
- `friedberg_muchnik`: Every requirement acts finitely often, `¬ Computes O e (setB O) (setA O)`,
  and `¬ Computes O e (setA O) (setB O)` for all `e`.
- `rePred_of_computable_stages`: If the stage membership predicate `(s, x) ↦ x ∈ A_s` is
  computable, then `⋃ s, A_s` is computably enumerable (`REPred`).
-/

public section

namespace FriedbergMuchnik

/-- An indexed family of stage-bounded oracle computations `Φ_e^X(x)[s]` with oracle-use
bound `use e X x s`. -/
structure OracleSystem where
  /-- Stage-bounded evaluation `Φ_e^X(x)[s]`: `some b` if halting within `s` steps with output `b`. -/
  eval : ℕ → (ℕ → Bool) → ℕ → ℕ → Option Bool
  /-- Oracle use `u(e, X, x, s)`: strict upper bound on oracle queries in `s` steps. -/
  use : ℕ → (ℕ → Bool) → ℕ → ℕ → ℕ
  /-- In `s` computation steps, all oracle queries lie below `s`. -/
  step_bound : ∀ e X x s, use e X x s ≤ s
  /-- Use principle: agreeing on `< use e X x s` yields the same output and use. -/
  use_principle : ∀ e X Y x s,
    (∀ z < use e X x s, X z = Y z) → eval e X x s = eval e Y x s ∧ use e X x s = use e Y x s
  /-- Monotonicity in the step bound `s`: halting persists with the same output and use. -/
  mono : ∀ e X x s t y, s ≤ t → eval e X x s = some y →
    eval e X x t = some y ∧ use e X x t = use e X x s

/-- Characteristic indicator of a set `S : Set ℕ` as `ℕ → Bool`. -/
noncomputable def setInd (S : Set ℕ) : ℕ → Bool :=
  fun z => @decide (z ∈ S) (Classical.propDecidable _)

/-- Characteristic indicator of a finite set `F : Finset ℕ`. -/
def finsetInd (F : Finset ℕ) : ℕ → Bool :=
  fun z => decide (z ∈ F)

/-- `Φ_e^X` totals and computes the characteristic function of `S : Set ℕ` in `O`. -/
def Computes (O : OracleSystem) (e : ℕ) (X : Set ℕ) (S : Set ℕ) : Prop :=
  ∀ x : ℕ, ∃ s : ℕ, O.eval e (setInd X) x s = some (setInd S x)

/-- State of the Friedberg-Muchnik priority construction at a stage. -/
structure State where
  /-- Current finite approximation to `A`. -/
  A : Finset ℕ
  /-- Current finite approximation to `B`. -/
  B : Finset ℕ
  /-- Witness parameter `k n` for requirement `n` (witness is `Nat.pair n (k n)`). -/
  k : ℕ → ℕ
  /-- Restraint imposed by requirement `n`. -/
  res : ℕ → ℕ

/-- Initial state at stage `0`. -/
def initState : State :=
  { A := ∅
    B := ∅
    k := fun _ => 0
    res := fun _ => 0 }

/-- Current witness assigned to requirement `n` in state `s`. -/
def wit (s : State) (n : ℕ) : ℕ :=
  Nat.pair n (s.k n)

/-- Whether requirement `n` requires attention at `stage` in state `s`.
Even `n = 2e` attacks `A ≠ Φ_e^B`; odd `n = 2e + 1` attacks `B ≠ Φ_e^A`. -/
def requiresAttention (O : OracleSystem) (stage : ℕ) (s : State) (n : ℕ) : Bool :=
  let x := wit s n
  if n % 2 = 0 then
    decide (x ∉ s.A) && (O.eval (n / 2) (finsetInd s.B) x stage == some false)
  else
    decide (x ∉ s.B) && (O.eval (n / 2) (finsetInd s.A) x stage == some false)

/-- Highest-priority requirement `n ≤ stage` requiring attention at `stage`. -/
def activeReq (O : OracleSystem) (stage : ℕ) (s : State) : Option ℕ :=
  (List.range (stage + 1)).find? (requiresAttention O stage s)

/-- Single step of the priority construction from `stage` to `stage + 1`. -/
def stepState (O : OracleSystem) (stage : ℕ) (s : State) : State :=
  match activeReq O stage s with
  | none => s
  | some n =>
    let x := wit s n
    let u :=
      if n % 2 = 0 then O.use (n / 2) (finsetInd s.B) x stage
      else O.use (n / 2) (finsetInd s.A) x stage
    let A' := if n % 2 = 0 then insert x s.A else s.A
    let B' := if n % 2 = 0 then s.B else insert x s.B
    let res' : ℕ → ℕ := fun m =>
      if m < n then s.res m
      else if m = n then u
      else 0
    let k' : ℕ → ℕ := fun m =>
      if m ≤ n then s.k m
      else s.k m + (Finset.range m).sup res' + 1
    { A := A', B := B', k := k', res := res' }

/-- State of the construction at stage `s`. -/
def stageState (O : OracleSystem) : ℕ → State
  | 0 => initState
  | s + 1 => stepState O s (stageState O s)

/-- The limiting set `A = ⋃ s, A_s`. -/
def setA (O : OracleSystem) : Set ℕ :=
  { x | ∃ s, x ∈ (stageState O s).A }

/-- The limiting set `B = ⋃ s, B_s`. -/
def setB (O : OracleSystem) : Set ℕ :=
  { x | ∃ s, x ∈ (stageState O s).B }

/-- Requirement `n` acts at stage `s`. -/
def ActsAt (O : OracleSystem) (n s : ℕ) : Prop :=
  activeReq O s (stageState O s) = some n

lemma activeReq_spec {O : OracleSystem} {stage : ℕ} {s : State} {n : ℕ}
    (h : activeReq O stage s = some n) :
    n ≤ stage ∧ requiresAttention O stage s n = true ∧
      ∀ m < n, requiresAttention O stage s m = false := by
  unfold activeReq at h
  rw [List.find?_eq_some_iff_getElem] at h
  rcases h with ⟨hsat, i, hi_len, hi_eq, hi_min⟩
  simp only [List.length_range, List.getElem_range] at hi_len hi_eq hi_min
  subst hi_eq
  refine ⟨Nat.lt_succ_iff.mp hi_len, hsat, fun m hm => ?_⟩
  have hnot := hi_min m hm
  simpa using hnot

lemma exists_actsAt_of_requiresAttention {O : OracleSystem} {stage n : ℕ}
    (hn : n ≤ stage) (hreq : requiresAttention O stage (stageState O stage) n = true) :
    ∃ m ≤ n, ActsAt O m stage := by
  unfold ActsAt activeReq
  cases hfind : (List.range (stage + 1)).find? (requiresAttention O stage (stageState O stage)) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind n (List.mem_range.mpr (Nat.lt_succ_of_le hn))
    simp [hreq] at hnone
  | some m =>
    refine ⟨m, ?_, rfl⟩
    by_contra hgt
    have hlt : n < m := Nat.lt_of_not_le hgt
    have hfalse := (activeReq_spec hfind).2.2 n hlt
    rw [hreq] at hfalse
    exact absurd hfalse (by decide)

lemma stageState_A_step (O : OracleSystem) (s : ℕ) :
    (stageState O s).A ⊆ (stageState O (s + 1)).A := by
  change (stageState O s).A ⊆ (stepState O s (stageState O s)).A
  unfold stepState
  cases activeReq O s (stageState O s) with
  | none => exact Finset.Subset.rfl
  | some n =>
    dsimp only
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.rfl

lemma stageState_B_step (O : OracleSystem) (s : ℕ) :
    (stageState O s).B ⊆ (stageState O (s + 1)).B := by
  change (stageState O s).B ⊆ (stepState O s (stageState O s)).B
  unfold stepState
  cases activeReq O s (stageState O s) with
  | none => exact Finset.Subset.rfl
  | some n =>
    dsimp only
    split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.subset_insert _ _

lemma stageState_A_mono (O : OracleSystem) {s t : ℕ} (h : s ≤ t) :
    (stageState O s).A ⊆ (stageState O t).A := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp h
    exact Finset.Subset.rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (stageState_A_step O t)

lemma stageState_B_mono (O : OracleSystem) {s t : ℕ} (h : s ≤ t) :
    (stageState O s).B ⊆ (stageState O t).B := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp h
    exact Finset.Subset.rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (stageState_B_step O t)

lemma k_step_mono (O : OracleSystem) (s n : ℕ) :
    (stageState O s).k n ≤ (stageState O (s + 1)).k n := by
  change (stageState O s).k n ≤ (stepState O s (stageState O s)).k n
  unfold stepState
  cases activeReq O s (stageState O s) with
  | none => exact le_rfl
  | some m =>
    dsimp only
    split_ifs <;> first | exact le_rfl | exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)

lemma k_mono (O : OracleSystem) {s t : ℕ} (h : s ≤ t) (n : ℕ) :
    (stageState O s).k n ≤ (stageState O t).k n := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp h
    exact le_rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (k_step_mono O t n)

lemma wit_eq_iff (s₁ s₂ : State) (n₁ n₂ : ℕ) :
    wit s₁ n₁ = wit s₂ n₂ ↔ n₁ = n₂ ∧ s₁.k n₁ = s₂.k n₂ :=
  Nat.pair_eq_pair

/-- Restraint invariant: at every stage `s`, every higher-priority restraint `res s m` (`m < n`)
is at most the current witness `wit s n`. -/
theorem restraint_invariant (O : OracleSystem) (s : ℕ) :
    ∀ m n : ℕ, m < n → (stageState O s).res m ≤ wit (stageState O s) n := by
  induction s with
  | zero =>
    intro m n _
    change 0 ≤ wit initState n
    exact Nat.zero_le _
  | succ s ih =>
    intro m n hmn
    change (stepState O s (stageState O s)).res m ≤ wit (stepState O s (stageState O s)) n
    unfold stepState
    cases hact : activeReq O s (stageState O s) with
    | none => exact ih m n hmn
    | some j =>
      dsimp only
      by_cases hjn : j < n
      · have hsup : (if m < j then (stageState O s).res m
            else if m = j then
              (if j % 2 = 0 then O.use (j / 2) (finsetInd (stageState O s).B) (wit (stageState O s) j) s
               else O.use (j / 2) (finsetInd (stageState O s).A) (wit (stageState O s) j) s)
            else 0) ≤
            (Finset.range n).sup (fun m =>
              if m < j then (stageState O s).res m
              else if m = j then
                (if j % 2 = 0 then O.use (j / 2) (finsetInd (stageState O s).B) (wit (stageState O s) j) s
                 else O.use (j / 2) (finsetInd (stageState O s).A) (wit (stageState O s) j) s)
              else 0) :=
          Finset.le_sup (f := fun m =>
            if m < j then (stageState O s).res m
            else if m = j then
              (if j % 2 = 0 then O.use (j / 2) (finsetInd (stageState O s).B) (wit (stageState O s) j) s
               else O.use (j / 2) (finsetInd (stageState O s).A) (wit (stageState O s) j) s)
            else 0) (Finset.mem_range.mpr hmn)
        have hnot_le : ¬ n ≤ j := Nat.not_le_of_lt hjn
        unfold wit
        simp only [hnot_le, ite_false]
        exact hsup.trans (Nat.le_add_left _ _ |>.trans (Nat.le_add_right _ _ |>.trans (Nat.right_le_pair n _)))
      · have hnj : n ≤ j := Nat.le_of_not_lt hjn
        have hmj : m < j := Nat.lt_of_lt_of_le hmn hnj
        simp only [hmj, ite_true, wit, hnj]
        exact ih m n hmn

lemma actsAt_mem_A_or_B {O : OracleSystem} {n s : ℕ} (h : ActsAt O n s) :
    (n % 2 = 0 → wit (stageState O s) n ∈ (stageState O (s + 1)).A) ∧
      (n % 2 ≠ 0 → wit (stageState O s) n ∈ (stageState O (s + 1)).B) := by
  change activeReq O s (stageState O s) = some n at h
  change (_ → wit (stageState O s) n ∈ (stepState O s (stageState O s)).A) ∧
    (_ → wit (stageState O s) n ∈ (stepState O s (stageState O s)).B)
  unfold stepState
  rw [h]
  dsimp only
  constructor
  · intro heven; simp [heven]
  · intro hodd; simp [hodd]

lemma mem_A_origin {O : OracleSystem} {s x : ℕ} (hx : x ∈ (stageState O s).A) :
    ∃ t < s, ∃ n, ActsAt O n t ∧ n % 2 = 0 ∧ x = wit (stageState O t) n := by
  induction s with
  | zero =>
    simp [stageState, initState] at hx
  | succ s ih =>
    change x ∈ (stepState O s (stageState O s)).A at hx
    unfold stepState at hx
    cases hact : activeReq O s (stageState O s) with
    | none =>
      rw [hact] at hx
      obtain ⟨t, ht, n, hacts, heven, rfl⟩ := ih hx
      exact ⟨t, Nat.lt_succ_of_lt ht, n, hacts, heven, rfl⟩
    | some n =>
      rw [hact] at hx
      dsimp only at hx
      split_ifs at hx with heven
      · rcases Finset.mem_insert.mp hx with rfl | hx_old
        · exact ⟨s, Nat.lt_succ_self s, n, hact, heven, rfl⟩
        · obtain ⟨t, ht, m, hacts, hmeven, rfl⟩ := ih hx_old
          exact ⟨t, Nat.lt_succ_of_lt ht, m, hacts, hmeven, rfl⟩
      · obtain ⟨t, ht, m, hacts, hmeven, rfl⟩ := ih hx
        exact ⟨t, Nat.lt_succ_of_lt ht, m, hacts, hmeven, rfl⟩

lemma mem_B_origin {O : OracleSystem} {s x : ℕ} (hx : x ∈ (stageState O s).B) :
    ∃ t < s, ∃ n, ActsAt O n t ∧ n % 2 ≠ 0 ∧ x = wit (stageState O t) n := by
  induction s with
  | zero =>
    simp [stageState, initState] at hx
  | succ s ih =>
    change x ∈ (stepState O s (stageState O s)).B at hx
    unfold stepState at hx
    cases hact : activeReq O s (stageState O s) with
    | none =>
      rw [hact] at hx
      obtain ⟨t, ht, n, hacts, hodd, rfl⟩ := ih hx
      exact ⟨t, Nat.lt_succ_of_lt ht, n, hacts, hodd, rfl⟩
    | some n =>
      rw [hact] at hx
      dsimp only at hx
      split_ifs at hx with heven
      · obtain ⟨t, ht, m, hacts, hmodd, rfl⟩ := ih hx
        exact ⟨t, Nat.lt_succ_of_lt ht, m, hacts, hmodd, rfl⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx_old
        · exact ⟨s, Nat.lt_succ_self s, n, hact, heven, rfl⟩
        · obtain ⟨t, ht, m, hacts, hmodd, rfl⟩ := ih hx_old
          exact ⟨t, Nat.lt_succ_of_lt ht, m, hacts, hmodd, rfl⟩

lemma k_eq_of_no_acts_lt {O : OracleSystem} {n s₀ s : ℕ} (hs : s₀ ≤ s)
    (hno : ∀ t, s₀ ≤ t → t < s → ∀ m < n, ¬ ActsAt O m t) :
    (stageState O s).k n = (stageState O s₀).k n := by
  induction s with
  | zero =>
    obtain rfl : s₀ = 0 := Nat.le_zero.mp hs
    rfl
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · rfl
    · have hs_le : s₀ ≤ s := Nat.lt_succ_iff.mp hlt
      have ih_s := ih hs_le (fun t ht1 ht2 => hno t ht1 (Nat.lt_succ_of_lt ht2))
      rw [← ih_s]
      change (stepState O s (stageState O s)).k n = (stageState O s).k n
      unfold stepState
      cases hact : activeReq O s (stageState O s) with
      | none => rfl
      | some m =>
        dsimp only
        have hnm : n ≤ m := by
          by_contra hlt_m
          exact hno s hs_le (Nat.lt_succ_self s) m (Nat.lt_of_not_le hlt_m) hact
        simp [hnm]

/-- If no requirement `m < n` acts at any stage `s ≥ s₀`, then `wit` for `n` is constant
from stage `s₀` onward. -/
lemma wit_eq_of_no_acts_lt {O : OracleSystem} {n s₀ s : ℕ} (hs : s₀ ≤ s)
    (hno : ∀ t ≥ s₀, ∀ m < n, ¬ ActsAt O m t) :
    wit (stageState O s) n = wit (stageState O s₀) n := by
  unfold wit
  rw [k_eq_of_no_acts_lt hs (fun t ht _ => hno t ht)]

/-- Restraint preservation: if requirement `n` acts at stage `s₀` and no `m < n` acts at any
stage `t ≥ s₀ + 1`, then `res s n = res (s₀ + 1) n` for all `s ≥ s₀ + 1`, no element
`< res (s₀ + 1) n` is enumerated into `A` or `B` at any stage `s ≥ s₀ + 1`, and the
oracle set for `n` (`B` if `n` is even, `A` if `n` is odd) agrees with stage `s₀` on
all `< res (s₀ + 1) n`. -/
theorem restraint_preservation {O : OracleSystem} {n s₀ : ℕ} (hact : ActsAt O n s₀)
    (hno : ∀ t ≥ s₀ + 1, ∀ m < n, ¬ ActsAt O m t) :
    (∀ s ≥ s₀ + 1, (stageState O s).res n = (stageState O (s₀ + 1)).res n) ∧
    (∀ s ≥ s₀ + 1, ∀ x < (stageState O (s₀ + 1)).res n,
      (x ∈ (stageState O s).A ↔ x ∈ (stageState O (s₀ + 1)).A) ∧
      (x ∈ (stageState O s).B ↔ x ∈ (stageState O (s₀ + 1)).B)) ∧
    (n % 2 = 0 → ∀ x < (stageState O (s₀ + 1)).res n,
      x ∈ setB O ↔ x ∈ (stageState O s₀).B) ∧
    (n % 2 ≠ 0 → ∀ x < (stageState O (s₀ + 1)).res n,
      x ∈ setA O ↔ x ∈ (stageState O s₀).A) := by
  have h_n_no_act : ∀ s ≥ s₀ + 1, ¬ ActsAt O n s := by
    intro s hs hact_s
    have hwit_0 : wit (stageState O (s₀ + 1)) n = wit (stageState O s₀) n := by
      unfold wit
      apply congrArg (Nat.pair n)
      change (stepState O s₀ (stageState O s₀)).k n = (stageState O s₀).k n
      unfold stepState
      rw [hact]
      simp
    have hwit_eq : wit (stageState O s) n = wit (stageState O s₀) n :=
      (wit_eq_of_no_acts_lt hs hno).trans hwit_0
    have hreq_s := (activeReq_spec hact_s).2.1
    have hmem := actsAt_mem_A_or_B hact
    unfold requiresAttention at hreq_s
    by_cases heven : n % 2 = 0
    · simp only [heven, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hreq_s
      have hin : wit (stageState O s) n ∈ (stageState O s).A := by
        rw [hwit_eq]
        exact stageState_A_mono O hs (hmem.1 heven)
      exact hreq_s.1 hin
    · simp only [heven, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hreq_s
      have hin : wit (stageState O s) n ∈ (stageState O s).B := by
        rw [hwit_eq]
        exact stageState_B_mono O hs (hmem.2 heven)
      exact hreq_s.1 hin
  have hres_eq : ∀ s ≥ s₀ + 1, (stageState O s).res n = (stageState O (s₀ + 1)).res n := by
    intro s hs
    induction s with
    | zero => omega
    | succ s ih =>
      rcases Nat.eq_or_lt_of_le hs with h_eq | hlt
      · rw [h_eq]
      · have hs_ge : s₀ + 1 ≤ s := Nat.lt_succ_iff.mp hlt
        rw [← ih hs_ge]
        change (stepState O s (stageState O s)).res n = (stageState O s).res n
        unfold stepState
        cases hact_s : activeReq O s (stageState O s) with
        | none => rfl
        | some j =>
          dsimp only
          have hnj : n ≤ j := by
            by_contra hlt_j
            exact hno s hs_ge j (Nat.lt_of_not_le hlt_j) hact_s
          rcases Nat.eq_or_lt_of_le hnj with rfl | hlt_j
          · exact absurd hact_s (h_n_no_act s hs_ge)
          · simp [hlt_j]
  have hstep_pres : ∀ s ≥ s₀ + 1, ∀ x < (stageState O (s₀ + 1)).res n,
      (x ∈ (stageState O s).A ↔ x ∈ (stageState O (s₀ + 1)).A) ∧
      (x ∈ (stageState O s).B ↔ x ∈ (stageState O (s₀ + 1)).B) := by
    intro s hs x hx
    induction s with
    | zero => omega
    | succ s ih =>
      rcases Nat.eq_or_lt_of_le hs with h_eq | hlt
      · rw [h_eq]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have hs_ge : s₀ + 1 ≤ s := Nat.lt_succ_iff.mp hlt
        have ih_s := ih hs_ge
        suffices hstep : (x ∈ (stageState O (s + 1)).A ↔ x ∈ (stageState O s).A) ∧
            (x ∈ (stageState O (s + 1)).B ↔ x ∈ (stageState O s).B) by
          exact ⟨hstep.1.trans ih_s.1, hstep.2.trans ih_s.2⟩
        change (x ∈ (stepState O s (stageState O s)).A ↔ x ∈ (stageState O s).A) ∧
          (x ∈ (stepState O s (stageState O s)).B ↔ x ∈ (stageState O s).B)
        unfold stepState
        cases hact_s : activeReq O s (stageState O s) with
        | none => exact ⟨Iff.rfl, Iff.rfl⟩
        | some j =>
          dsimp only
          have hnj : n < j := by
            by_contra hle_j
            rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle_j) with rfl | hlt_j
            · exact h_n_no_act s hs_ge hact_s
            · exact hno s hs_ge j hlt_j hact_s
          have hx_ne : x ≠ wit (stageState O s) j := by
            have hinv : (stageState O s).res n ≤ wit (stageState O s) j :=
              restraint_invariant O s n j hnj
            rw [hres_eq s hs_ge] at hinv
            omega
          split_ifs
          · exact ⟨by simp [Finset.mem_insert, hx_ne], Iff.rfl⟩
          · exact ⟨Iff.rfl, by simp [Finset.mem_insert, hx_ne]⟩
  refine ⟨hres_eq, hstep_pres, ?_, ?_⟩
  · intro heven x hx
    have hB0 : (stageState O (s₀ + 1)).B = (stageState O s₀).B := by
      change (stepState O s₀ (stageState O s₀)).B = (stageState O s₀).B
      unfold stepState
      rw [hact]
      simp [heven]
    constructor
    · rintro ⟨s, hxs⟩
      rcases le_or_gt (s₀ + 1) s with hs | hs
      · rw [← hB0]
        exact (hstep_pres s hs x hx).2.mp hxs
      · exact stageState_B_mono O (Nat.lt_succ_iff.mp hs) hxs
    · intro hxs
      exact ⟨s₀, hxs⟩
  · intro hodd x hx
    have hA0 : (stageState O (s₀ + 1)).A = (stageState O s₀).A := by
      change (stepState O s₀ (stageState O s₀)).A = (stageState O s₀).A
      unfold stepState
      rw [hact]
      simp [hodd]
    constructor
    · rintro ⟨s, hxs⟩
      rcases le_or_gt (s₀ + 1) s with hs | hs
      · rw [← hA0]
        exact (hstep_pres s hs x hx).1.mp hxs
      · exact stageState_A_mono O (Nat.lt_succ_iff.mp hs) hxs
    · intro hxs
      exact ⟨s₀, hxs⟩

/-- Finite-injury theorem: every requirement `n` acts at most finitely many times. -/
theorem finite_injury (O : OracleSystem) :
    ∀ n : ℕ, ∃ S : ℕ, ∀ s ≥ S, ¬ ActsAt O n s := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    choose f hf using fun m (hm : m < n) => ih m hm
    let S₀ : ℕ := (Finset.range n).sup fun m => if hm : m < n then f m hm else 0
    have hno_lt : ∀ s ≥ S₀, ∀ m < n, ¬ ActsAt O m s := by
      intro s hs m hm
      have hm_le : f m hm ≤ S₀ := by
        have hmem : m ∈ Finset.range n := Finset.mem_range.mpr hm
        have hle := Finset.le_sup (f := fun m => if hm : m < n then f m hm else 0) hmem
        simpa [hm] using hle
      exact hf m hm s (hm_le.trans hs)
    by_cases hex : ∃ s₀ ≥ S₀, ActsAt O n s₀
    · rcases hex with ⟨s₀, hs₀, hact⟩
      refine ⟨s₀ + 1, fun s hs hact_s => ?_⟩
      have hwit_0 : wit (stageState O (s₀ + 1)) n = wit (stageState O s₀) n := by
        unfold wit
        apply congrArg (Nat.pair n)
        change (stepState O s₀ (stageState O s₀)).k n = (stageState O s₀).k n
        unfold stepState
        rw [hact]
        simp
      have hwit_eq : wit (stageState O s) n = wit (stageState O s₀) n :=
        (wit_eq_of_no_acts_lt hs
          (fun t ht => hno_lt t (hs₀.trans (Nat.le_trans (Nat.le_succ s₀) ht)))).trans hwit_0
      have hreq_s := (activeReq_spec hact_s).2.1
      have hmem := actsAt_mem_A_or_B hact
      unfold requiresAttention at hreq_s
      by_cases heven : n % 2 = 0
      · simp only [heven, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hreq_s
        rw [hwit_eq] at hreq_s
        exact hreq_s.1 (stageState_A_mono O hs (hmem.1 heven))
      · simp only [heven, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hreq_s
        rw [hwit_eq] at hreq_s
        exact hreq_s.1 (stageState_B_mono O hs (hmem.2 heven))
    · push Not at hex
      exact ⟨S₀, hex⟩

lemma exists_stable_above (O : OracleSystem) (n : ℕ) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ m ≤ n, ¬ ActsAt O m s := by
  have hfin : ∀ m ≤ n, ∃ S, ∀ s ≥ S, ¬ ActsAt O m s := fun m _ => finite_injury O m
  choose f hf using hfin
  refine ⟨(Finset.range (n + 1)).sup (fun m => if hm : m ≤ n then f m hm else 0), fun s hs m hm => ?_⟩
  have hle : f m hm ≤ (Finset.range (n + 1)).sup (fun m => if hm : m ≤ n then f m hm else 0) := by
    have := Finset.le_sup (f := fun m => if hm : m ≤ n then f m hm else 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    simpa [hm] using this
  exact hf m hm s (hle.trans hs)

lemma finsetInd_agree_setInd_of_lt {F : Finset ℕ} {S : Set ℕ} {u : ℕ}
    (h : ∀ z < u, z ∈ S ↔ z ∈ F) :
    ∀ z < u, setInd S z = finsetInd F z := by
  intro z hz
  unfold setInd finsetInd
  by_cases hzS : z ∈ S
  · have hzF : z ∈ F := (h z hz).mp hzS
    simp [hzS, hzF]
  · have hzF : z ∉ F := mt (h z hz).mpr hzS
    simp [hzS, hzF]

lemma finsetInd_agree_setInd_limit {O : OracleSystem} (isA : Bool) (u : ℕ) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ z < u,
      (if isA then (z ∈ setA O ↔ z ∈ (stageState O s).A)
       else (z ∈ setB O ↔ z ∈ (stageState O s).B)) := by
  induction u with
  | zero =>
    exact ⟨0, fun _ _ _ hz => absurd hz (Nat.not_lt_zero _)⟩
  | succ u ih =>
    rcases ih with ⟨S₁, hS₁⟩
    by_cases hmem : (if isA then u ∈ setA O else u ∈ setB O)
    · have hex : ∃ s₂, (if isA then u ∈ (stageState O s₂).A else u ∈ (stageState O s₂).B) := by
        cases isA <;> simpa [setA, setB] using hmem
      rcases hex with ⟨s₂, hs₂⟩
      refine ⟨max S₁ s₂, fun s hs z hz => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
      · exact hS₁ s (le_trans (le_max_left _ _) hs) z hlt
      · cases isA
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmem hs₂ ⊢
          exact ⟨fun _ => stageState_B_mono O (le_trans (le_max_right _ _) hs) hs₂, fun _ => hmem⟩
        · simp only [↓reduceIte] at hmem hs₂ ⊢
          exact ⟨fun _ => stageState_A_mono O (le_trans (le_max_right _ _) hs) hs₂, fun _ => hmem⟩
    · refine ⟨S₁, fun s hs z hz => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
      · exact hS₁ s hs z hlt
      · cases isA
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
          exact ⟨fun h => absurd h hmem, fun h => absurd ⟨s, h⟩ hmem⟩
        · simp only [↓reduceIte] at hmem ⊢
          exact ⟨fun h => absurd h hmem, fun h => absurd ⟨s, h⟩ hmem⟩

/-- Every even requirement `R_{2e}` is satisfied: `setA O` is not `O`-computable from `setB O`. -/
theorem requirement_even_satisfied (O : OracleSystem) (e : ℕ) :
    ¬ Computes O e (setB O) (setA O) := by
  intro hcomp
  let n := 2 * e
  obtain ⟨S, hS⟩ := exists_stable_above O n
  let x := wit (stageState O S) n
  have hx_wit : ∀ s ≥ S, wit (stageState O s) n = x :=
    fun s hs => wit_eq_of_no_acts_lt hs (fun t ht m hm => hS t ht m (le_of_lt hm))
  obtain ⟨s₁, hs₁⟩ := hcomp x
  let u := O.use e (setInd (setB O)) x s₁
  obtain ⟨S_B, hSB⟩ := finsetInd_agree_setInd_limit false u
  let s₂ := max (max S S_B) (max s₁ n)
  have hs₂_S : S ≤ s₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs₂_SB : S_B ≤ s₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs₂_s₁ : s₁ ≤ s₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs₂_n : n ≤ s₂ := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_agree : ∀ z < u, setInd (setB O) z = finsetInd (stageState O s₂).B z :=
    finsetInd_agree_setInd_of_lt (fun z hz => by simpa using hSB s₂ hs₂_SB z hz)
  have h_eval_s₁ := (O.use_principle e (setInd (setB O)) (finsetInd (stageState O s₂).B) x s₁ h_agree).1
  rw [hs₁] at h_eval_s₁
  have h_eval_s₂ := (O.mono e (finsetInd (stageState O s₂).B) x s₁ s₂ (setInd (setA O) x) hs₂_s₁ h_eval_s₁.symm).1
  by_cases hxA : x ∈ setA O
  · obtain ⟨s₃, hxs₃⟩ := hxA
    obtain ⟨s₀, _, m, hacts, hmeven, hx_eq⟩ := mem_A_origin hxs₃
    have hmn : m = n := by
      have h1 : wit (stageState O s₀) m = wit (stageState O S) n := hx_eq.symm
      exact ((wit_eq_iff _ _ _ _).mp h1).1
    rw [hmn] at hacts hmeven hx_eq
    have hno_after : ∀ t ≥ s₀ + 1, ∀ j < n, ¬ ActsAt O j t := by
      intro t ht j hj hact_j
      rcases lt_or_ge t S with htS | htS
      · have hk_inc : (stageState O t).k n < (stageState O (t + 1)).k n := by
          change (stageState O t).k n < (stepState O t (stageState O t)).k n
          unfold stepState
          rw [hact_j]
          dsimp only
          have hnot : ¬ n ≤ j := Nat.not_le_of_lt hj
          simp [hnot]
          omega
        have hk_le1 : (stageState O s₀).k n ≤ (stageState O t).k n :=
          k_mono O (Nat.le_trans (Nat.le_succ s₀) ht) n
        have hk_le2 : (stageState O (t + 1)).k n ≤ (stageState O S).k n :=
          k_mono O htS n
        have hk_eq : (stageState O s₀).k n = (stageState O S).k n :=
          ((wit_eq_iff _ _ _ _).mp hx_eq.symm).2
        omega
      · exact hS t htS j (le_of_lt hj) hact_j
    have hpres := restraint_preservation hacts hno_after
    have hreq₀ := (activeReq_spec hacts).2.1
    unfold requiresAttention at hreq₀
    simp only [hmeven, ite_true, Bool.and_eq_true, beq_iff_eq] at hreq₀
    have h_res_val : (stageState O (s₀ + 1)).res n =
        O.use (n / 2) (finsetInd (stageState O s₀).B) (wit (stageState O s₀) n) s₀ := by
      change (stepState O s₀ (stageState O s₀)).res n = _
      unfold stepState
      rw [hacts]
      simp [hmeven]
    have h_agree_B : ∀ z < O.use (n / 2) (finsetInd (stageState O s₀).B) (wit (stageState O s₀) n) s₀,
        finsetInd (stageState O s₀).B z = setInd (setB O) z := by
      intro z hz
      rw [← h_res_val] at hz
      exact (finsetInd_agree_setInd_of_lt (hpres.2.2.1 hmeven) z hz).symm
    have h_use_eq := O.use_principle (n / 2) (finsetInd (stageState O s₀).B) (setInd (setB O))
      (wit (stageState O s₀) n) s₀ h_agree_B
    have h_eval_false : O.eval e (setInd (setB O)) x s₀ = some false := by
      have hn_div : n / 2 = e := by omega
      rw [hx_eq, ← hn_div, ← h_use_eq.1]
      exact hreq₀.2
    have h_mono1 := (O.mono e (setInd (setB O)) x s₀ (max s₀ s₁) false (le_max_left _ _) h_eval_false).1
    have h_mono2 := (O.mono e (setInd (setB O)) x s₁ (max s₀ s₁) (setInd (setA O) x) (le_max_right _ _) hs₁).1
    have h_true : setInd (setA O) x = true := by
      simp only [setInd, decide_eq_true_eq]
      exact ⟨s₃, hxs₃⟩
    rw [h_true] at h_mono2
    rw [h_mono1] at h_mono2
    exact Bool.false_ne_true (Option.some.inj h_mono2)
  · have hx_not_s₂ : x ∉ (stageState O s₂).A := fun h => hxA ⟨s₂, h⟩
    have h_false : setInd (setA O) x = false := by simp [setInd, hxA]
    rw [h_false] at h_eval_s₂
    have hreq_s₂ : requiresAttention O s₂ (stageState O s₂) n = true := by
      unfold requiresAttention
      have hn_even : n % 2 = 0 := by omega
      have hn_div : n / 2 = e := by omega
      simp only [hn_even, ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        hx_wit s₂ hs₂_S, hn_div]
      exact ⟨hx_not_s₂, h_eval_s₂⟩
    obtain ⟨m, hmn, hacts_m⟩ := exists_actsAt_of_requiresAttention hs₂_n hreq_s₂
    exact hS s₂ hs₂_S m hmn hacts_m

/-- Every odd requirement `R_{2e+1}` is satisfied: `setB O` is not `O`-computable from `setA O`. -/
theorem requirement_odd_satisfied (O : OracleSystem) (e : ℕ) :
    ¬ Computes O e (setA O) (setB O) := by
  intro hcomp
  let n := 2 * e + 1
  obtain ⟨S, hS⟩ := exists_stable_above O n
  let x := wit (stageState O S) n
  have hx_wit : ∀ s ≥ S, wit (stageState O s) n = x :=
    fun s hs => wit_eq_of_no_acts_lt hs (fun t ht m hm => hS t ht m (le_of_lt hm))
  obtain ⟨s₁, hs₁⟩ := hcomp x
  let u := O.use e (setInd (setA O)) x s₁
  obtain ⟨S_A, hSA⟩ := finsetInd_agree_setInd_limit true u
  let s₂ := max (max S S_A) (max s₁ n)
  have hs₂_S : S ≤ s₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs₂_SA : S_A ≤ s₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs₂_s₁ : s₁ ≤ s₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs₂_n : n ≤ s₂ := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_agree : ∀ z < u, setInd (setA O) z = finsetInd (stageState O s₂).A z :=
    finsetInd_agree_setInd_of_lt (fun z hz => by simpa using hSA s₂ hs₂_SA z hz)
  have h_eval_s₁ := (O.use_principle e (setInd (setA O)) (finsetInd (stageState O s₂).A) x s₁ h_agree).1
  rw [hs₁] at h_eval_s₁
  have h_eval_s₂ := (O.mono e (finsetInd (stageState O s₂).A) x s₁ s₂ (setInd (setB O) x) hs₂_s₁ h_eval_s₁.symm).1
  by_cases hxB : x ∈ setB O
  · obtain ⟨s₃, hxs₃⟩ := hxB
    obtain ⟨s₀, _, m, hacts, hmodd, hx_eq⟩ := mem_B_origin hxs₃
    have hmn : m = n := by
      have h1 : wit (stageState O s₀) m = wit (stageState O S) n := hx_eq.symm
      exact ((wit_eq_iff _ _ _ _).mp h1).1
    rw [hmn] at hacts hmodd hx_eq
    have hno_after : ∀ t ≥ s₀ + 1, ∀ j < n, ¬ ActsAt O j t := by
      intro t ht j hj hact_j
      rcases lt_or_ge t S with htS | htS
      · have hk_inc : (stageState O t).k n < (stageState O (t + 1)).k n := by
          change (stageState O t).k n < (stepState O t (stageState O t)).k n
          unfold stepState
          rw [hact_j]
          dsimp only
          have hnot : ¬ n ≤ j := Nat.not_le_of_lt hj
          simp [hnot]
          omega
        have hk_le1 : (stageState O s₀).k n ≤ (stageState O t).k n :=
          k_mono O (Nat.le_trans (Nat.le_succ s₀) ht) n
        have hk_le2 : (stageState O (t + 1)).k n ≤ (stageState O S).k n :=
          k_mono O htS n
        have hk_eq : (stageState O s₀).k n = (stageState O S).k n :=
          ((wit_eq_iff _ _ _ _).mp hx_eq.symm).2
        omega
      · exact hS t htS j (le_of_lt hj) hact_j
    have hpres := restraint_preservation hacts hno_after
    have hreq₀ := (activeReq_spec hacts).2.1
    unfold requiresAttention at hreq₀
    simp only [hmodd, ite_false, Bool.and_eq_true, beq_iff_eq] at hreq₀
    have h_res_val : (stageState O (s₀ + 1)).res n =
        O.use (n / 2) (finsetInd (stageState O s₀).A) (wit (stageState O s₀) n) s₀ := by
      change (stepState O s₀ (stageState O s₀)).res n = _
      unfold stepState
      rw [hacts]
      simp [hmodd]
    have h_agree_A : ∀ z < O.use (n / 2) (finsetInd (stageState O s₀).A) (wit (stageState O s₀) n) s₀,
        finsetInd (stageState O s₀).A z = setInd (setA O) z := by
      intro z hz
      rw [← h_res_val] at hz
      exact (finsetInd_agree_setInd_of_lt (hpres.2.2.2 hmodd) z hz).symm
    have h_use_eq := O.use_principle (n / 2) (finsetInd (stageState O s₀).A) (setInd (setA O))
      (wit (stageState O s₀) n) s₀ h_agree_A
    have h_eval_false : O.eval e (setInd (setA O)) x s₀ = some false := by
      have hn_div : n / 2 = e := by omega
      rw [hx_eq, ← hn_div, ← h_use_eq.1]
      exact hreq₀.2
    have h_mono1 := (O.mono e (setInd (setA O)) x s₀ (max s₀ s₁) false (le_max_left _ _) h_eval_false).1
    have h_mono2 := (O.mono e (setInd (setA O)) x s₁ (max s₀ s₁) (setInd (setB O) x) (le_max_right _ _) hs₁).1
    have h_true : setInd (setB O) x = true := by
      simp only [setInd, decide_eq_true_eq]
      exact ⟨s₃, hxs₃⟩
    rw [h_true] at h_mono2
    rw [h_mono1] at h_mono2
    exact Bool.false_ne_true (Option.some.inj h_mono2)
  · have hx_not_s₂ : x ∉ (stageState O s₂).B := fun h => hxB ⟨s₂, h⟩
    have h_false : setInd (setB O) x = false := by simp [setInd, hxB]
    rw [h_false] at h_eval_s₂
    have hreq_s₂ : requiresAttention O s₂ (stageState O s₂) n = true := by
      unfold requiresAttention
      have hn_odd : n % 2 ≠ 0 := by omega
      have hn_div : n / 2 = e := by omega
      simp only [hn_odd, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        hx_wit s₂ hs₂_S, hn_div]
      exact ⟨hx_not_s₂, h_eval_s₂⟩
    obtain ⟨m, hmn, hacts_m⟩ := exists_actsAt_of_requiresAttention hs₂_n hreq_s₂
    exact hS s₂ hs₂_S m hmn hacts_m

/-- **Friedberg-Muchnik Theorem**: For any stage-bounded oracle computation system `O`,
the limiting sets `A = setA O` and `B = setB O` satisfy:
1. Every priority requirement `n` acts only finitely many times (finite injury).
2. `A` is not `O`-computable from `B` (`∀ e, ¬ Computes O e B A`).
3. `B` is not `O`-computable from `A` (`∀ e, ¬ Computes O e A B`). -/
theorem friedberg_muchnik (O : OracleSystem) :
    (∀ n : ℕ, ∃ S : ℕ, ∀ s ≥ S, ¬ ActsAt O n s) ∧
    (∀ e : ℕ, ¬ Computes O e (setB O) (setA O)) ∧
    (∀ e : ℕ, ¬ Computes O e (setA O) (setB O)) :=
  ⟨finite_injury O, requirement_even_satisfied O, requirement_odd_satisfied O⟩

/-- If the stage-membership relation `(s, x) ↦ x ∈ A_s` is computable, then the limiting
union `⋃ s, A_s` is computably enumerable (`REPred`). -/
theorem rePred_of_computable_stages (stageMem : ℕ → ℕ → Bool)
    (hcomp : Computable₂ stageMem) :
    REPred (fun x => ∃ s, stageMem s x = true) := by
  let p : ℕ → ℕ →. Bool := fun x s => Part.some (stageMem s x)
  have hpart : Partrec (fun x => Nat.rfind (p x)) := by
    refine Partrec.rfind ?_
    exact (hcomp.comp Computable.snd Computable.fst).partrec
  refine hpart.dom_re.of_eq fun x => ?_
  rw [Nat.rfind_dom]
  simp [p]

end FriedbergMuchnik
