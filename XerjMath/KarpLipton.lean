/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Karp–Lipton Theorem (Q6373327)

This file formalizes the **Karp–Lipton theorem** (1980): if `SAT` has polynomial-size Boolean
circuits (`NP ⊆ P/poly`), then the polynomial hierarchy collapses to its second level
(`Π₂ ⊆ Σ₂`, and consequently `Σ₃ ⊆ Σ₂`).

## Main definitions and results

* `KarpLipton.Formula`: Boolean formulas over `n` variables, with `eval`, `size`, `subst`,
  and `IsSat`.
* `KarpLipton.isSat_iff_subst`: self-reducibility of `SAT` under variable substitution.
* `KarpLipton.reconstructWith`: self-reduction witness reconstruction from a `SAT` oracle.
* `KarpLipton.IsSelfReducible` & `KarpLipton.eval_reconstructWith_of_selfReducible`:
  any oracle passing the self-reducibility check (`D(φ) = true → D(φ[x₀←⊤]) ∨ D(φ[x₀←⊥])`)
  reconstructs a genuine satisfying assignment whenever `D(φ) = true`.
* `KarpLipton.Circuit`: straight-line Boolean circuits with `const`, `input`, `not`, `and`, `or`
  gates and computable evaluation `Circuit.eval`.
* `KarpLipton.encodeFormula`: concrete binary encoding of formulas into bitstrings of length
  `(k + 3) * s`.
* `KarpLipton.IsPolyBound` & `KarpLipton.SATInPPoly`: polynomial-size circuit families deciding
  `SAT`.
* `KarpLipton.AdviceCircuits` & `KarpLipton.sigma2Verifier`: bounded-size circuit advice and the
  computable `Σ₂` verifier that reconstructs a witness via self-reduction and checks it.
* `KarpLipton.karp_lipton_pi2_to_sigma2`: if `SATInPPoly`, every `Π₂` language admits an
  equivalent `Σ₂` characterization with polynomial-size circuit advice.
* `KarpLipton.karp_lipton_sigma3_to_sigma2`: consequent collapse `Σ₃ ⊆ Σ₂`.
-/

namespace KarpLipton

public section

/-! ### 1. Boolean Formulas and Self-Reducibility of SAT -/

/-- A Boolean formula over `n` variables indexed by `Fin n`. -/
inductive Formula (n : ℕ) : Type
  | const (b : Bool) : Formula n
  | var (i : Fin n) : Formula n
  | neg (φ : Formula n) : Formula n
  | and (φ ψ : Formula n) : Formula n
  | or (φ ψ : Formula n) : Formula n
  deriving DecidableEq

/-- Evaluate a Boolean formula under an assignment `a : Fin n → Bool`. -/
def Formula.eval {n : ℕ} : Formula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, a => a i
  | .neg φ, a => !(φ.eval a)
  | .and φ ψ, a => φ.eval a && ψ.eval a
  | .or φ ψ, a => φ.eval a || ψ.eval a

/-- The number of syntactic nodes in a Boolean formula. -/
def Formula.size {n : ℕ} : Formula n → ℕ
  | .const _ => 1
  | .var _ => 1
  | .neg φ => 1 + φ.size
  | .and φ ψ => 1 + φ.size + ψ.size
  | .or φ ψ => 1 + φ.size + ψ.size

/-- A Boolean formula is satisfiable if some truth assignment makes it evaluate to `true`. -/
def Formula.IsSat {n : ℕ} (φ : Formula n) : Prop :=
  ∃ a : Fin n → Bool, φ.eval a = true

/-- Evaluation of a closed (`0`-variable) formula. -/
def Formula.evalClosed (φ : Formula 0) : Bool :=
  φ.eval Fin.elim0

/-- Substitute variable `0` with the Boolean constant `b` and shift remaining variables down. -/
def Formula.subst {n : ℕ} : Formula (n + 1) → Bool → Formula n
  | .const c, _ => .const c
  | .var i, b => Fin.cases (.const b) Formula.var i
  | .neg φ, b => .neg (φ.subst b)
  | .and φ ψ, b => .and (φ.subst b) (ψ.subst b)
  | .or φ ψ, b => .or (φ.subst b) (ψ.subst b)

/-- Substitution preserves formula size exactly. -/
theorem Formula.size_subst {n : ℕ} (φ : Formula (n + 1)) (b : Bool) :
    (φ.subst b).size = φ.size := by
  induction φ with
  | const c => rfl
  | var i =>
    refine Fin.cases rfl (fun _ => rfl) i
  | neg φ ih => simp [Formula.subst, Formula.size, ih]
  | and φ ψ ih₁ ih₂ => simp [Formula.subst, Formula.size, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [Formula.subst, Formula.size, ih₁, ih₂]

/-- Evaluating a substituted formula agrees with evaluating the original formula on `Fin.cons`. -/
theorem Formula.eval_subst {n : ℕ} (φ : Formula (n + 1)) (b : Bool) (a : Fin n → Bool) :
    (φ.subst b).eval a = φ.eval (Fin.cons b a) := by
  induction φ with
  | const c => rfl
  | var i =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  | neg φ ih => simp [Formula.subst, Formula.eval, ih]
  | and φ ψ ih₁ ih₂ => simp [Formula.subst, Formula.eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [Formula.subst, Formula.eval, ih₁, ih₂]

/-- A closed (`0`-variable) formula is satisfiable iff `evalClosed` is `true`. -/
theorem Formula.isSat_zero_iff (φ : Formula 0) :
    φ.IsSat ↔ φ.evalClosed = true := by
  constructor
  · rintro ⟨a, ha⟩
    have hEq : a = Fin.elim0 := funext fun i => i.elim0
    simpa [Formula.evalClosed, hEq] using ha
  · intro h
    exact ⟨Fin.elim0, h⟩

/-- Self-reducibility of `SAT`: a formula on `n + 1` variables is satisfiable iff substituting
    variable `0` with `true` or `false` yields a satisfiable formula on `n` variables. -/
theorem isSat_iff_subst {n : ℕ} (φ : Formula (n + 1)) :
    φ.IsSat ↔ (φ.subst true).IsSat ∨ (φ.subst false).IsSat := by
  constructor
  · rintro ⟨a, ha⟩
    have hcons : Fin.cons (a 0) (fun i : Fin n => a i.succ) = a := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    cases hb : a 0
    · right
      refine ⟨fun i => a i.succ, ?_⟩
      have h' : Fin.cons false (fun i => a i.succ) = a := by rw [← hb]; exact hcons
      rw [Formula.eval_subst, h', ha]
    · left
      refine ⟨fun i => a i.succ, ?_⟩
      have h' : Fin.cons true (fun i => a i.succ) = a := by rw [← hb]; exact hcons
      rw [Formula.eval_subst, h', ha]
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact ⟨Fin.cons true a, by rwa [← Formula.eval_subst]⟩
    · exact ⟨Fin.cons false a, by rwa [← Formula.eval_subst]⟩

/-! ### 2. Self-Reduction Witness Reconstruction -/

/-- Reconstruct a candidate satisfying assignment for `φ : Formula n` using a family of
    decision oracles `D k` for `k < n`. At each step, query `D` on `φ[x₀ ← true]` to decide
    whether to set `x₀ := true` or `x₀ := false`, then recurse. -/
def reconstructWith :
    ∀ {n : ℕ}, ((k : ℕ) → k < n → Formula k → Bool) → Formula n → (Fin n → Bool)
  | 0, _, _ => Fin.elim0
  | n + 1, D, φ =>
      let b := D n (Nat.lt_succ_self n) (φ.subst true)
      Fin.cons b (reconstructWith (fun k hk => D k (Nat.lt_trans hk (Nat.lt_succ_self n)))
        (φ.subst b))

/-- The Karp–Lipton self-reducibility check on an oracle family `D` up to `n` variables and
    formula size `s`:
    1. On closed formulas of size `≤ s`, `D 0 φ = true` implies `φ.evalClosed = true`.
    2. On formulas of `k + 1 ≤ n` variables and size `≤ s`, `D (k + 1) φ = true` implies
       `D k (φ.subst true) = true ∨ D k (φ.subst false) = true`. -/
def IsSelfReducible (D : ∀ k, Formula k → Bool) (n s : ℕ) : Prop :=
  (∀ φ : Formula 0, φ.size ≤ s → D 0 φ = true → φ.evalClosed = true) ∧
  (∀ k < n, ∀ φ : Formula (k + 1), φ.size ≤ s →
    D (k + 1) φ = true → D k (φ.subst true) = true ∨ D k (φ.subst false) = true)

/-- Any oracle family passing the self-reducibility check reconstructs a genuine satisfying
    assignment whenever it accepts `φ`. -/
theorem eval_reconstructWith_of_selfReducible {D : ∀ k, Formula k → Bool} {n s : ℕ}
    (hSR : IsSelfReducible D n s) (φ : Formula n) (hsize : φ.size ≤ s)
    (hacc : D n φ = true) :
    φ.eval (reconstructWith (fun k _ => D k) φ) = true := by
  induction n with
  | zero =>
    exact hSR.1 φ hsize hacc
  | succ n ih =>
    have hSR' : IsSelfReducible D n s :=
      ⟨hSR.1, fun k hk => hSR.2 k (Nat.lt_trans hk (Nat.lt_succ_self n))⟩
    have hstep := hSR.2 n (Nat.lt_succ_self n) φ hsize hacc
    simp only [reconstructWith]
    rw [← Formula.eval_subst]
    cases hb : D n (φ.subst true)
    · have hfalse : D n (φ.subst false) = true := by
        rcases hstep with ht | hf
        · rw [hb] at ht; contradiction
        · exact hf
      exact ih hSR' (φ.subst false) (by rwa [Formula.size_subst]) hfalse
    · exact ih hSR' (φ.subst true) (by rwa [Formula.size_subst]) hb

/-- Any true `SAT` decider up to `(n, s)` automatically satisfies `IsSelfReducible`. -/
theorem isSelfReducible_of_decidesSAT {D : ∀ k, Formula k → Bool} {n s : ℕ}
    (hD : ∀ k ≤ n, ∀ φ : Formula k, φ.size ≤ s → (D k φ = true ↔ φ.IsSat)) :
    IsSelfReducible D n s := by
  refine ⟨?_, ?_⟩
  · intro φ hsize hacc
    exact (Formula.isSat_zero_iff φ).mp ((hD 0 (Nat.zero_le n) φ hsize).mp hacc)
  · intro k hk φ hsize hacc
    have hsat : φ.IsSat := (hD (k + 1) hk φ hsize).mp hacc
    rcases (isSat_iff_subst φ).mp hsat with ht | hf
    · left
      exact (hD k (Nat.le_of_lt hk) (φ.subst true) (by rwa [Formula.size_subst])).mpr ht
    · right
      exact (hD k (Nat.le_of_lt hk) (φ.subst false) (by rwa [Formula.size_subst])).mpr hf

/-- Witness reconstruction succeeds for every satisfiable formula whenever `D` decides `SAT`
    on strictly smaller variable counts `k < n`. -/
theorem eval_reconstructWith_of_decidesSAT {n s : ℕ}
    {D : (k : ℕ) → k < n → Formula k → Bool}
    (hD : ∀ k (hk : k < n), ∀ φ : Formula k, φ.size ≤ s → (D k hk φ = true ↔ φ.IsSat))
    (φ : Formula n) (hsize : φ.size ≤ s) (hsat : φ.IsSat) :
    φ.eval (reconstructWith D φ) = true := by
  induction n with
  | zero =>
    exact (Formula.isSat_zero_iff φ).mp hsat
  | succ n ih =>
    simp only [reconstructWith]
    rw [← Formula.eval_subst]
    have hD' : ∀ k (hk : k < n), ∀ ψ : Formula k, ψ.size ≤ s →
        (D k (Nat.lt_trans hk (Nat.lt_succ_self n)) ψ = true ↔ ψ.IsSat) :=
      fun k hk => hD k (Nat.lt_trans hk (Nat.lt_succ_self n))
    cases hb : D n (Nat.lt_succ_self n) (φ.subst true)
    · have hnottrue : ¬ (φ.subst true).IsSat := by
        intro ht
        have := (hD n (Nat.lt_succ_self n) (φ.subst true) (by rwa [Formula.size_subst])).mpr ht
        rw [hb] at this
        contradiction
      have hfalse : (φ.subst false).IsSat := by
        rcases (isSat_iff_subst φ).mp hsat with ht | hf
        · exact absurd ht hnottrue
        · exact hf
      exact ih hD' (φ.subst false) (by rwa [Formula.size_subst]) hfalse
    · have htrue : (φ.subst true).IsSat :=
        (hD n (Nat.lt_succ_self n) (φ.subst true) (by rwa [Formula.size_subst])).mp hb
      exact ih hD' (φ.subst true) (by rwa [Formula.size_subst]) htrue

/-! ### 3. Boolean Circuits, Formula Encoding, and Polynomial Bounds -/

/-- A gate at index `i` in a straight-line Boolean circuit with `m` primary input bits. -/
inductive Gate (m i : ℕ) : Type
  | const (b : Bool) : Gate m i
  | input (j : Fin m) : Gate m i
  | not (g : Fin i) : Gate m i
  | and (g₁ g₂ : Fin i) : Gate m i
  | or (g₁ g₂ : Fin i) : Gate m i
  deriving DecidableEq

/-- A straight-line Boolean circuit on `m` input bits. -/
structure Circuit (m : ℕ) : Type where
  /-- Number of gates in the circuit. -/
  size : ℕ
  /-- Gate specification at each gate index. -/
  gates : ∀ i : Fin size, Gate m i.val
  /-- Designated output gate (or `none` for the constant-`false` empty circuit). -/
  output : Option (Fin size)

/-- Evaluate gate `i` of circuit `C` on input bitstring `x : Fin m → Bool`. -/
def Circuit.evalAt {m : ℕ} (C : Circuit m) (x : Fin m → Bool) :
    (i : ℕ) → i < C.size → Bool
  | i, hi =>
      match C.gates ⟨i, hi⟩ with
      | .const b => b
      | .input j => x j
      | .not g => !(C.evalAt x g.val (Nat.lt_trans g.isLt hi))
      | .and g₁ g₂ =>
          C.evalAt x g₁.val (Nat.lt_trans g₁.isLt hi) &&
          C.evalAt x g₂.val (Nat.lt_trans g₂.isLt hi)
      | .or g₁ g₂ =>
          C.evalAt x g₁.val (Nat.lt_trans g₁.isLt hi) ||
          C.evalAt x g₂.val (Nat.lt_trans g₂.isLt hi)

/-- Evaluate circuit `C` on input bitstring `x : Fin m → Bool`. -/
def Circuit.eval {m : ℕ} (C : Circuit m) (x : Fin m → Bool) : Bool :=
  match C.output with
  | none => false
  | some o => C.evalAt x o.val o.isLt

/-- Prefix-free binary encoding of a `Formula k` as a `List Bool`. -/
def encodeFormulaList {k : ℕ} : Formula k → List Bool
  | .const false => [false, false, false]
  | .const true => [false, false, true]
  | .var i => [false, true, false] ++ List.ofFn (fun j : Fin k => decide (j = i))
  | .neg φ => [true, false, false] ++ encodeFormulaList φ
  | .and φ ψ => [true, false, true] ++ encodeFormulaList φ ++ encodeFormulaList ψ
  | .or φ ψ => [true, true, false] ++ encodeFormulaList φ ++ encodeFormulaList ψ

/-- Fixed input bit-length for formulas of `k` variables and size at most `s`. -/
def encLen (k s : ℕ) : ℕ :=
  (k + 3) * s

/-- Fixed-length binary encoding of `φ : Formula k` into `Fin (encLen k s) → Bool`. -/
def encodeFormula (k s : ℕ) (φ : Formula k) : Fin (encLen k s) → Bool :=
  let bits := encodeFormulaList φ
  fun i => bits.getD i.val false

/-- The bit-length of `encodeFormulaList φ` fits within `encLen k φ.size`. -/
theorem encodeFormulaList_length_le {k : ℕ} (φ : Formula k) :
    (encodeFormulaList φ).length ≤ encLen k φ.size := by
  unfold encLen
  induction φ with
  | const b =>
    cases b <;> simp [encodeFormulaList, Formula.size]
  | var i =>
    simp only [encodeFormulaList, Formula.size, List.length_append, List.length_cons,
      List.length_nil, List.length_ofFn]
    omega
  | neg φ ih =>
    simp only [encodeFormulaList, Formula.size, List.length_append, List.length_cons,
      List.length_nil]
    nlinarith
  | and φ ψ ih₁ ih₂ =>
    simp only [encodeFormulaList, Formula.size, List.length_append, List.length_cons,
      List.length_nil]
    nlinarith
  | or φ ψ ih₁ ih₂ =>
    simp only [encodeFormulaList, Formula.size, List.length_append, List.length_cons,
      List.length_nil]
    nlinarith

/-- A function `f : ℕ → ℕ` is polynomially bounded. -/
def IsPolyBound (f : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n : ℕ, f n ≤ c * n ^ d + c

private lemma pow_le_pow_add_one (n a b : ℕ) (hab : a ≤ b) : n ^ a ≤ n ^ b + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases a with
    | zero => simp
    | succ a => simp
  · exact le_trans (Nat.pow_le_pow_right hn hab) (Nat.le_succ _)

/-- Constant functions are polynomially bounded. -/
theorem IsPolyBound.const (k : ℕ) : IsPolyBound (fun _ => k) :=
  ⟨k, 0, fun _ => by simp⟩

/-- The identity function is polynomially bounded. -/
theorem IsPolyBound.id : IsPolyBound (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

/-- Pointwise dominance preserves polynomial boundedness. -/
theorem IsPolyBound.mono {f g : ℕ → ℕ} (hg : IsPolyBound g) (h : ∀ n, f n ≤ g n) :
    IsPolyBound f := by
  rcases hg with ⟨c, d, hcd⟩
  exact ⟨c, d, fun n => le_trans (h n) (hcd n)⟩

/-- Sums of polynomially bounded functions are polynomially bounded. -/
theorem IsPolyBound.add {f g : ℕ → ℕ} (hf : IsPolyBound f) (hg : IsPolyBound g) :
    IsPolyBound (fun n => f n + g n) := by
  rcases hf with ⟨c₁, d₁, h₁⟩
  rcases hg with ⟨c₂, d₂, h₂⟩
  refine ⟨2 * (c₁ + c₂), max d₁ d₂, fun n => ?_⟩
  have hp₁ := Nat.mul_le_mul_left c₁ (pow_le_pow_add_one n d₁ (max d₁ d₂) (le_max_left d₁ d₂))
  have hp₂ := Nat.mul_le_mul_left c₂ (pow_le_pow_add_one n d₂ (max d₁ d₂) (le_max_right d₁ d₂))
  calc f n + g n
      ≤ (c₁ * n ^ d₁ + c₁) + (c₂ * n ^ d₂ + c₂) := Nat.add_le_add (h₁ n) (h₂ n)
    _ ≤ (c₁ * (n ^ max d₁ d₂ + 1) + c₁) + (c₂ * (n ^ max d₁ d₂ + 1) + c₂) := by omega
    _ ≤ 2 * (c₁ + c₂) * n ^ max d₁ d₂ + 2 * (c₁ + c₂) := by
        have : (c₁ * (n ^ max d₁ d₂ + 1) + c₁) + (c₂ * (n ^ max d₁ d₂ + 1) + c₂) =
            (c₁ + c₂) * n ^ max d₁ d₂ + 2 * (c₁ + c₂) := by ring
        rw [this]
        have : (c₁ + c₂) * n ^ max d₁ d₂ ≤ 2 * (c₁ + c₂) * n ^ max d₁ d₂ :=
          Nat.mul_le_mul_right _ (by omega)
        omega

/-- Products of polynomially bounded functions are polynomially bounded. -/
theorem IsPolyBound.mul {f g : ℕ → ℕ} (hf : IsPolyBound f) (hg : IsPolyBound g) :
    IsPolyBound (fun n => f n * g n) := by
  rcases hf with ⟨c₁, d₁, h₁⟩
  rcases hg with ⟨c₂, d₂, h₂⟩
  refine ⟨4 * c₁ * c₂, d₁ + d₂, fun n => ?_⟩
  have hp₁ := Nat.mul_le_mul_left (c₁ * c₂) (pow_le_pow_add_one n d₁ (d₁ + d₂) (Nat.le_add_right d₁ d₂))
  have hp₂ := Nat.mul_le_mul_left (c₁ * c₂) (pow_le_pow_add_one n d₂ (d₁ + d₂) (Nat.le_add_left d₂ d₁))
  calc f n * g n
      ≤ (c₁ * n ^ d₁ + c₁) * (c₂ * n ^ d₂ + c₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = c₁ * c₂ * (n ^ d₁ * n ^ d₂) + c₁ * c₂ * n ^ d₁ + c₁ * c₂ * n ^ d₂ + c₁ * c₂ := by ring
    _ = c₁ * c₂ * n ^ (d₁ + d₂) + c₁ * c₂ * n ^ d₁ + c₁ * c₂ * n ^ d₂ + c₁ * c₂ := by
        rw [← pow_add]
    _ ≤ c₁ * c₂ * n ^ (d₁ + d₂) + c₁ * c₂ * (n ^ (d₁ + d₂) + 1) +
          c₁ * c₂ * (n ^ (d₁ + d₂) + 1) + c₁ * c₂ := by omega
    _ ≤ 4 * c₁ * c₂ * n ^ (d₁ + d₂) + 4 * c₁ * c₂ := by
        have : c₁ * c₂ * n ^ (d₁ + d₂) + c₁ * c₂ * (n ^ (d₁ + d₂) + 1) +
            c₁ * c₂ * (n ^ (d₁ + d₂) + 1) + c₁ * c₂ =
            3 * (c₁ * c₂ * n ^ (d₁ + d₂)) + 3 * (c₁ * c₂) := by ring
        rw [this]
        have h4 : 4 * c₁ * c₂ * n ^ (d₁ + d₂) + 4 * c₁ * c₂ =
            4 * (c₁ * c₂ * n ^ (d₁ + d₂)) + 4 * (c₁ * c₂) := by ring
        rw [h4]
        omega

/-- Fixed powers of polynomially bounded functions are polynomially bounded. -/
theorem IsPolyBound.pow {f : ℕ → ℕ} (hf : IsPolyBound f) (k : ℕ) :
    IsPolyBound (fun n => f n ^ k) := by
  induction k with
  | zero => simpa using IsPolyBound.const 1
  | succ k ih =>
    simpa [pow_succ] using ih.mul hf

/-- Compositions of polynomially bounded functions are polynomially bounded. -/
theorem IsPolyBound.comp {f g : ℕ → ℕ} (hf : IsPolyBound f) (hg : IsPolyBound g) :
    IsPolyBound (fun n => f (g n)) := by
  rcases hf with ⟨c, d, hcd⟩
  have hbound : IsPolyBound (fun n => c * g n ^ d + c) :=
    ((IsPolyBound.const c).mul (hg.pow d)).add (IsPolyBound.const c)
  exact hbound.mono (fun n => hcd (g n))

/-- `SAT ∈ P/poly`: there exists a polynomial-size circuit family deciding `SAT` on encoded
    Boolean formulas. -/
def SATInPPoly : Prop :=
  ∃ (p : ℕ → ℕ), IsPolyBound p ∧
  ∃ (C : ∀ k s : ℕ, Circuit (encLen k s)),
    (∀ k s, (C k s).size ≤ p (k + s)) ∧
    (∀ k s, ∀ φ : Formula k, φ.size ≤ s →
      ((C k s).eval (encodeFormula k s φ) = true ↔ φ.IsSat))

/-! ### 4. Advice Circuits, `Σ₂` Verifier, and Karp–Lipton Collapse -/

/-- A tuple of `n` Boolean circuits, one for each variable count `k < n`, each of gate count
    at most `bound`, used as the existential witness in the Karp–Lipton `Σ₂` verifier. -/
structure AdviceCircuits (n s bound : ℕ) : Type where
  circuit : (k : Fin n) → Circuit (encLen k.val s)
  size_le : ∀ k : Fin n, (circuit k).size ≤ bound

/-- Total gate count across all circuits in an `AdviceCircuits` witness. -/
def AdviceCircuits.totalSize {n s bound : ℕ} (A : AdviceCircuits n s bound) : ℕ :=
  ∑ k : Fin n, (A.circuit k).size

/-- The total gate count of `A : AdviceCircuits n s bound` is at most `n * bound`. -/
theorem AdviceCircuits.totalSize_le {n s bound : ℕ} (A : AdviceCircuits n s bound) :
    A.totalSize ≤ n * bound := by
  unfold AdviceCircuits.totalSize
  calc ∑ k : Fin n, (A.circuit k).size
      ≤ ∑ _k : Fin n, bound := Finset.sum_le_sum (fun k _ => A.size_le k)
    _ = n * bound := by simp

/-- Reconstruct a candidate satisfying assignment for `φ : Formula n` using circuit advice `A`. -/
def AdviceCircuits.reconstruct {n s bound : ℕ} (A : AdviceCircuits n s bound)
    (φ : Formula n) : Fin n → Bool :=
  reconstructWith (fun k hk ψ => (A.circuit ⟨k, hk⟩).eval (encodeFormula k s ψ)) φ

/-- The computable `Σ₂` verifier: reconstruct a candidate assignment for `φ` using the guessed
    circuit advice `A`, and directly check whether it satisfies `φ`. -/
def sigma2Verifier {n s bound : ℕ} (A : AdviceCircuits n s bound) (φ : Formula n) : Bool :=
  φ.eval (A.reconstruct φ)

/-- Soundness of the `Σ₂` verifier: if `sigma2Verifier A φ = true`, then `φ` is genuinely
    satisfiable (regardless of whether `A` is a valid `SAT` decider on other formulas). -/
theorem isSat_of_sigma2Verifier {n s bound : ℕ} (A : AdviceCircuits n s bound) (φ : Formula n)
    (h : sigma2Verifier A φ = true) : φ.IsSat :=
  ⟨A.reconstruct φ, h⟩

/-- **Karp–Lipton Theorem (`Π₂ ⊆ Σ₂`)**:
    Suppose `SAT ∈ P/poly` (`SATInPPoly`). For any `Π₂` language `L` on inputs `X` — expressed
    via a polynomial-size formula reduction `red` as
    `L x ↔ ∀ y : Fin (pY (inputSize x)) → Bool, (red x y).IsSat` —
    there exists a polynomial bound `B` (with total advice size `pZ * B` polynomially bounded)
    such that `L` is decided by the `Σ₂` predicate:
    `L x ↔ ∃ A : AdviceCircuits (pZ |x|) (pS |x|) (B |x|), ∀ y, sigma2Verifier A (red x y) = true`. -/
theorem karp_lipton_pi2_to_sigma2
    (hSAT : SATInPPoly)
    {X : Type*} (inputSize : X → ℕ)
    (pY pZ pS : ℕ → ℕ)
    (hpZ : IsPolyBound pZ) (hpS : IsPolyBound pS)
    (red : (x : X) → (Fin (pY (inputSize x)) → Bool) → Formula (pZ (inputSize x)))
    (hsize : ∀ x y, (red x y).size ≤ pS (inputSize x))
    (L : X → Prop)
    (hL : ∀ x, L x ↔ ∀ y : Fin (pY (inputSize x)) → Bool, (red x y).IsSat) :
    ∃ B : ℕ → ℕ, IsPolyBound B ∧ IsPolyBound (fun m => pZ m * B m) ∧
      ∀ x : X,
        L x ↔ ∃ A : AdviceCircuits (pZ (inputSize x)) (pS (inputSize x)) (B (inputSize x)),
                ∀ y : Fin (pY (inputSize x)) → Bool,
                  sigma2Verifier A (red x y) = true := by
  rcases hSAT with ⟨p, ⟨c, d, hcd⟩, C, hCsize, hCdec⟩
  let B : ℕ → ℕ := fun m => c * (pZ m + pS m) ^ d + c
  have hB : IsPolyBound B :=
    ((IsPolyBound.const c).mul ((hpZ.add hpS).pow d)).add (IsPolyBound.const c)
  refine ⟨B, hB, hpZ.mul hB, fun x => ?_⟩
  rw [hL x]
  constructor
  · intro hall
    let m := inputSize x
    let A : AdviceCircuits (pZ m) (pS m) (B m) :=
      { circuit := fun k => C k.val (pS m)
        size_le := fun k => by
          have hk : k.val + pS m ≤ pZ m + pS m := Nat.add_le_add_right (Nat.le_of_lt k.isLt) _
          have hpow : (k.val + pS m) ^ d ≤ (pZ m + pS m) ^ d := Nat.pow_le_pow_left hk d
          calc (C k.val (pS m)).size
              ≤ p (k.val + pS m) := hCsize k.val (pS m)
            _ ≤ c * (k.val + pS m) ^ d + c := hcd (k.val + pS m)
            _ ≤ c * (pZ m + pS m) ^ d + c := by nlinarith }
    refine ⟨A, fun y => ?_⟩
    exact eval_reconstructWith_of_decidesSAT
      (fun k _ ψ hψ => hCdec k (pS m) ψ hψ)
      (red x y) (hsize x y) (hall y)
  · rintro ⟨A, hA⟩ y
    exact isSat_of_sigma2Verifier A (red x y) (hA y)

/-- **Karp–Lipton Collapse (`Σ₃ ⊆ Σ₂`)**:
    Under `SAT ∈ P/poly`, every `Σ₃` language
    `L x ↔ ∃ u, ∀ y, (red x u y).IsSat` collapses to a `Σ₂` language by absorbing the
    polynomial-size circuit advice into the outer existential quantifier. -/
theorem karp_lipton_sigma3_to_sigma2
    (hSAT : SATInPPoly)
    {X : Type*} (inputSize : X → ℕ)
    (pU pY pZ pS : ℕ → ℕ)
    (hpZ : IsPolyBound pZ) (hpS : IsPolyBound pS)
    (red : (x : X) → (Fin (pU (inputSize x)) → Bool) → (Fin (pY (inputSize x)) → Bool) →
      Formula (pZ (inputSize x)))
    (hsize : ∀ x u y, (red x u y).size ≤ pS (inputSize x))
    (L : X → Prop)
    (hL : ∀ x, L x ↔
      ∃ u : Fin (pU (inputSize x)) → Bool,
        ∀ y : Fin (pY (inputSize x)) → Bool, (red x u y).IsSat) :
    ∃ B : ℕ → ℕ, IsPolyBound B ∧ IsPolyBound (fun m => pZ m * B m) ∧
      ∀ x : X,
        L x ↔ ∃ w : (Fin (pU (inputSize x)) → Bool) ×
                      AdviceCircuits (pZ (inputSize x)) (pS (inputSize x)) (B (inputSize x)),
                ∀ y : Fin (pY (inputSize x)) → Bool,
                  sigma2Verifier w.2 (red x w.1 y) = true := by
  let X' := Σ x : X, (Fin (pU (inputSize x)) → Bool)
  let inputSize' : X' → ℕ := fun p => inputSize p.1
  let L' : X' → Prop := fun p => ∀ y : Fin (pY (inputSize p.1)) → Bool, (red p.1 p.2 y).IsSat
  obtain ⟨B, hB, hZB, hcollapse⟩ :=
    karp_lipton_pi2_to_sigma2 hSAT inputSize' pY pZ pS hpZ hpS
      (fun p y => red p.1 p.2 y) (fun p y => hsize p.1 p.2 y) L' (fun _ => Iff.rfl)
  refine ⟨B, hB, hZB, fun x => ?_⟩
  rw [hL x]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨A, hA⟩ := (hcollapse ⟨x, u⟩).mp hu
    exact ⟨⟨u, A⟩, hA⟩
  · rintro ⟨⟨u, A⟩, hA⟩
    exact ⟨u, (hcollapse ⟨x, u⟩).mpr ⟨A, hA⟩⟩

end

end KarpLipton
