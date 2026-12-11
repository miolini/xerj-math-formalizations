/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

import Mathlib.Tactic

/-!
# Linear Speedup Theorem (Q3527226)

This file formalizes the **Linear Speedup Theorem** (Hartmanis & Stearns, 1965):
for any deterministic Turing machine `M` deciding a language `L` in time `T(n)` and any
constant speedup factor `c ≥ 1`, there exists a block-compressed 2-tape Turing machine `M'`
deciding the same language `L` in at most
`⌈T(n) / c⌉ + n + ⌈n / (7 * c)⌉ + 9` steps (which is `O(T(n) / c + n)`).

## Main definitions and results

* `LinearSpeedup.SingleTapeTM`: deterministic single-tape Turing machine with finite state
  and tape alphabets.
* `LinearSpeedup.TwoTapeTM`: deterministic two-tape Turing machine.
* `LinearSpeedup.SingleTapeTM.DecidesInTime` and `LinearSpeedup.TwoTapeTM.DecidesInTime`:
  exact step-bounded language decision predicates.
* `LinearSpeedup.speedupTM`: construction of the block-compressed machine with block size
  `m = 7 * c`, which:
  1. Compresses the `n`-symbol input from Tape 0 onto Tape 1 in `n + n / m + 3` steps.
  2. Simulates `m` steps of `M` in at most `7` macro-steps by reading 3 adjacent blocks
     `(b - 1, b, b + 1)`, computing `m` steps of `M` inside the finite control, and
     writing the updated 3 blocks back.
* `LinearSpeedup.linear_speedup`: main theorem proving that `speedupTM M c` decides the
  exact same language as `M` in at most `(T n + c - 1) / c + n + n / (7 * c) + 9` steps
  (and `LinearSpeedup.linear_speedup_linear_bound`: `≤ (T n + c - 1) / c + 2 * n + 9`).
-/

namespace LinearSpeedup

@[expose] public section

/-! ### 1. Turing Machine Models -/

/-- Head movement direction on a Turing machine tape. -/
inductive Dir : Type
  | left : Dir
  | stay : Dir
  | right : Dir
  deriving DecidableEq, Fintype

/-- Move an integer tape head by one step according to `Dir`. -/
def Dir.move (z : ℤ) : Dir → ℤ
  | .left => z - 1
  | .stay => z
  | .right => z + 1

/-- Transition outcome of one Turing machine step: either halt with a Boolean decision,
    or write a symbol, move the head, and enter the next state. -/
inductive StepResult (Q Γ : Type*) : Type _
  | halt (accept : Bool) : StepResult Q Γ
  | cont (q : Q) (write : Γ) (dir : Dir) : StepResult Q Γ
  deriving DecidableEq

/-- A deterministic single-tape Turing machine over input alphabet `α`. -/
structure SingleTapeTM (α : Type*) where
  Q : Type
  Γ : Type
  [finQ : Fintype Q]
  [finΓ : Fintype Γ]
  start : Q
  blank : Γ
  inj : α → Γ
  step : Q → Γ → StepResult Q Γ

attribute [instance] SingleTapeTM.finQ SingleTapeTM.finΓ

/-- Configuration of a single-tape Turing machine. -/
structure SingleCfg (Q Γ : Type*) where
  state : Q
  tape : ℤ → Γ
  head : ℤ

/-- Initial tape for input `w : List α`: `inj w[i]` at `0 ≤ i < w.length`, `blank` elsewhere. -/
def initSingleTape {α Γ : Type*} (blank : Γ) (inj : α → Γ) (w : List α) : ℤ → Γ :=
  fun z =>
    if h : 0 ≤ z ∧ z.toNat < w.length then inj (w[z.toNat]'h.2) else blank

/-- Initial configuration of `M` on input `w`. -/
def SingleTapeTM.initCfg {α : Type*} (M : SingleTapeTM α) (w : List α) :
    SingleCfg M.Q M.Γ :=
  ⟨M.start, initSingleTape M.blank M.inj w, 0⟩

/-- Execute `t` steps of `M` from configuration `cfg`, returning `some b` if `M` halts
    within `t` steps with output `b`, or `none` if it has not halted within `t` steps. -/
def SingleTapeTM.run {α : Type*} (M : SingleTapeTM α) :
    ℕ → SingleCfg M.Q M.Γ → Option Bool
  | 0, _ => none
  | t + 1, cfg =>
    match M.step cfg.state (cfg.tape cfg.head) with
    | .halt b => some b
    | .cont q' w' d =>
      M.run t ⟨q', Function.update cfg.tape cfg.head w', d.move cfg.head⟩

/-- `M` decides language `L : List α → Prop` in time `T : ℕ → ℕ`. -/
def SingleTapeTM.DecidesInTime {α : Type*} (M : SingleTapeTM α)
    (L : List α → Prop) (T : ℕ → ℕ) : Prop :=
  ∀ w : List α, ∃ b : Bool,
    M.run (T w.length + 1) (M.initCfg w) = some b ∧ (b = true ↔ L w)

/-- A deterministic two-tape Turing machine over input alphabet `α`. -/
structure TwoTapeTM (α : Type*) where
  Q : Type
  Γ₀ : Type
  Γ₁ : Type
  [finQ : Fintype Q]
  [finΓ₀ : Fintype Γ₀]
  [finΓ₁ : Fintype Γ₁]
  start : Q
  blank₀ : Γ₀
  blank₁ : Γ₁
  inj₀ : α → Γ₀
  step : Q → Γ₀ → Γ₁ → StepResult Q (Γ₀ × Γ₁) × Dir

attribute [instance] TwoTapeTM.finQ TwoTapeTM.finΓ₀ TwoTapeTM.finΓ₁

/-- Configuration of a two-tape Turing machine. -/
structure TwoCfg (Q Γ₀ Γ₁ : Type*) where
  state : Q
  tape₀ : ℤ → Γ₀
  head₀ : ℤ
  tape₁ : ℤ → Γ₁
  head₁ : ℤ

/-- Initial configuration of a two-tape TM on input `w : List α`. -/
def TwoTapeTM.initCfg {α : Type*} (M : TwoTapeTM α) (w : List α) :
    TwoCfg M.Q M.Γ₀ M.Γ₁ :=
  ⟨M.start, initSingleTape M.blank₀ M.inj₀ w, 0, fun _ => M.blank₁, 0⟩

/-- Execute `t` steps of a two-tape TM `M` from `cfg`. -/
def TwoTapeTM.run {α : Type*} (M : TwoTapeTM α) :
    ℕ → TwoCfg M.Q M.Γ₀ M.Γ₁ → Option Bool
  | 0, _ => none
  | t + 1, cfg =>
    match M.step cfg.state (cfg.tape₀ cfg.head₀) (cfg.tape₁ cfg.head₁) with
    | (.halt b, _) => some b
    | (.cont q' (w₀, w₁) d₀, d₁) =>
      M.run t ⟨q', Function.update cfg.tape₀ cfg.head₀ w₀, d₀.move cfg.head₀,
        Function.update cfg.tape₁ cfg.head₁ w₁, d₁.move cfg.head₁⟩

/-- `M` (2-tape) decides language `L : List α → Prop` in time `T : ℕ → ℕ`. -/
def TwoTapeTM.DecidesInTime {α : Type*} (M : TwoTapeTM α)
    (L : List α → Prop) (T : ℕ → ℕ) : Prop :=
  ∀ w : List α, ∃ b : Bool,
    M.run (T w.length + 1) (M.initCfg w) = some b ∧ (b = true ↔ L w)

end

/-! ### 2. Block Compression and In-Control Simulation -/

section BlockSim
@[expose] public section

/-- A block of `m` tape symbols. -/
abbrev Block (Γ : Type*) (m : ℕ) : Type _ := Fin m → Γ

/-- Read a block from `Option (Block Γ m)`, defaulting `none` to the all-blank block. -/
def readBlock {Γ : Type*} {m : ℕ} (blank : Γ) : Option (Block Γ m) → Block Γ m
  | none => fun _ => blank
  | some B => B

/-- Concatenate three adjacent blocks `(B_l, B_c, B_r)` into a window of length `3 * m`. -/
def join3 {Γ : Type*} {m : ℕ} (B_l B_c B_r : Block Γ m) : Fin (3 * m) → Γ :=
  fun k =>
    if h1 : k.val < m then B_l ⟨k.val, h1⟩
    else if h2 : k.val < 2 * m then B_c ⟨k.val - m, by omega⟩
    else B_r ⟨k.val - 2 * m, by omega⟩

/-- Extract the left, center, and right blocks from a `3 * m` window. -/
def split3 {Γ : Type*} {m : ℕ} (win : Fin (3 * m) → Γ) :
    Block Γ m × Block Γ m × Block Γ m :=
  (fun i => win ⟨i.val, by omega⟩,
   fun i => win ⟨m + i.val, by omega⟩,
   fun i => win ⟨2 * m + i.val, by omega⟩)

/-- Outcome of simulating up to `m` steps of `M` inside the 3-block window. -/
inductive SimOut (Q Γ : Type*) (m : ℕ) : Type _
  | halted (b : Bool) : SimOut Q Γ m
  | cont (q : Q) (pos : Fin (3 * m)) (B_l B_c B_r : Block Γ m) : SimOut Q Γ m

/-- Simulate `t` steps of `M` inside a 3-block window `win : Fin (3 * m) → M.Γ`
    starting at state `q` and window position `pos : Fin (3 * m)`.
    (If a step would exit `[0, 3 * m - 1]`, clamp cleanly; in valid `t ≤ m` simulations
    starting from `[m, 2 * m - 1]`, the head never exits `[0, 3 * m - 1]`.) -/
def simWindow {α : Type*} (M : SingleTapeTM α) (m : ℕ) (hm : 0 < m) :
    ℕ → M.Q → Fin (3 * m) → (Fin (3 * m) → M.Γ) → SimOut M.Q M.Γ m
  | 0, q, pos, win =>
    let (B_l, B_c, B_r) := split3 win
    .cont q pos B_l B_c B_r
  | t + 1, q, pos, win =>
    match M.step q (win pos) with
    | .halt b => .halted b
    | .cont q' w' d =>
      let win' := Function.update win pos w'
      let pos' : Fin (3 * m) := match d with
        | .left => ⟨pos.val - 1, by omega⟩
        | .stay => pos
        | .right => if h : pos.val + 1 < 3 * m then ⟨pos.val + 1, h⟩ else pos
      simWindow M m hm t q' pos' win'

/-- Tape correspondence invariant between original tape `otape` and compressed tape `ctape`. -/
def TapeEquiv {Γ : Type*} (blank : Γ) (m : ℕ)
    (otape : ℤ → Γ) (ctape : ℤ → Option (Block Γ m)) : Prop :=
  ∀ (b : ℤ) (r : Fin m), readBlock blank (ctape b) r = otape (b * m + r.val)

/-- 3-block window of `otape` centered at block `b`. -/
def window3 {Γ : Type*} {m : ℕ} (otape : ℤ → Γ) (b : ℤ) : Fin (3 * m) → Γ :=
  fun k => otape ((b - 1) * m + k.val)

lemma window3_eq_join3 {Γ : Type*} {m : ℕ} (blank : Γ) (_hm : 0 < m)
    {otape : ℤ → Γ} {ctape : ℤ → Option (Block Γ m)}
    (heq : TapeEquiv blank m otape ctape) (b : ℤ) :
    window3 otape b =
      join3 (readBlock blank (ctape (b - 1)))
            (readBlock blank (ctape b))
            (readBlock blank (ctape (b + 1))) := by
  funext k
  simp only [window3, join3]
  by_cases h1 : k.val < m
  · simp only [h1, ↓reduceDIte]
    rw [heq (b - 1) ⟨k.val, h1⟩]
  · by_cases h2 : k.val < 2 * m
    · simp only [h1, h2, ↓reduceDIte]
      rw [heq b ⟨k.val - m, by omega⟩]
      congr 1
      simp only [Nat.cast_sub (by omega : m ≤ k.val)]
      ring
    · simp only [h1, h2, ↓reduceDIte]
      rw [heq (b + 1) ⟨k.val - 2 * m, by omega⟩]
      congr 1
      simp only [Nat.cast_sub (by omega : 2 * m ≤ k.val), Nat.cast_mul, Nat.cast_ofNat]
      ring

lemma simWindow_correct {α : Type*} (M : SingleTapeTM α) (m : ℕ) (hm : 0 < m) :
    ∀ (t : ℕ) (q : M.Q) (otape : ℤ → M.Γ) (b : ℤ) (pos : Fin (3 * m)),
      t ≤ pos.val → pos.val + t < 3 * m →
      (∀ (T : ℕ), t ≤ T →
        match simWindow M m hm t q pos (window3 otape b) with
        | .halted res =>
          M.run (T + 1) ⟨q, otape, (b - 1) * m + pos.val⟩ = some res
        | .cont q' pos' B_l' B_c' B_r' =>
          ∃ otape' : ℤ → M.Γ,
            (∀ z, (z < (b - 1) * m ∨ (b + 2) * m ≤ z) → otape' z = otape z) ∧
            (∀ k : Fin (3 * m),
              join3 B_l' B_c' B_r' k = otape' ((b - 1) * m + k.val)) ∧
            M.run (T + 1) ⟨q, otape, (b - 1) * m + pos.val⟩ =
              M.run (T - t + 1) ⟨q', otape', (b - 1) * m + pos'.val⟩) := by
  intro t
  induction t with
  | zero =>
    intro q otape b pos _ _ T _
    simp only [simWindow, split3, Nat.sub_zero]
    refine ⟨otape, fun _ _ => rfl, fun k => ?_, rfl⟩
    simp only [join3]
    by_cases h1 : k.val < m
    · simp only [h1, ↓reduceDIte]
      rfl
    · by_cases h2 : k.val < 2 * m
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
  | succ t ih =>
    intro q otape b pos hlo hhi T hT
    have hpos_val : window3 otape b pos = otape ((b - 1) * m + pos.val) := rfl
    simp only [simWindow]
    rw [hpos_val]
    cases hstep : M.step q (otape ((b - 1) * m + pos.val)) with
    | halt res =>
      dsimp only
      rw [SingleTapeTM.run]
      dsimp only
      rw [hstep]
    | cont q₁ w₁ d =>
      let otape₁ := Function.update otape ((b - 1) * m + pos.val) w₁
      have hwin₁ : Function.update (window3 otape b) pos w₁ = window3 otape₁ b := by
        funext k
        by_cases hk : k = pos
        · subst hk; simp [otape₁, window3]
        · have hkval : (k.val : ℤ) ≠ pos.val := fun h => hk (Fin.ext (Int.ofNat.inj h))
          have hidx : (b - 1) * m + k.val ≠ (b - 1) * m + pos.val := by omega
          simp [otape₁, window3, hk, hidx]
      have hpos_step : ∀ (pos' : Fin (3 * m)),
          ((b - 1) * m + pos'.val) = d.move ((b - 1) * m + pos.val) →
          t ≤ pos'.val → pos'.val + t < 3 * m →
          match simWindow M m hm t q₁ pos' (window3 otape₁ b) with
          | .halted res => M.run (T + 1) ⟨q, otape, (b - 1) * m + pos.val⟩ = some res
          | .cont q' pos'' B_l' B_c' B_r' =>
            ∃ otape' : ℤ → M.Γ,
              (∀ z, (z < (b - 1) * m ∨ (b + 2) * m ≤ z) → otape' z = otape z) ∧
              (∀ k : Fin (3 * m),
                join3 B_l' B_c' B_r' k = otape' ((b - 1) * m + k.val)) ∧
              M.run (T + 1) ⟨q, otape, (b - 1) * m + pos.val⟩ =
                M.run (T - (t + 1) + 1) ⟨q', otape', (b - 1) * m + pos''.val⟩ := by
        intro pos' hpos'_eq hlo' hhi'
        have hih := ih q₁ otape₁ b pos' hlo' hhi' (T - 1) (by omega)
        cases hsim : simWindow M m hm t q₁ pos' (window3 otape₁ b) with
        | halted res =>
          rw [hsim] at hih
          have hT' : T + 1 = (T - 1 + 1) + 1 := by omega
          rw [hT']
          simp only [SingleTapeTM.run, hstep, ← hpos'_eq]
          exact hih
        | cont q' pos'' B_l' B_c' B_r' =>
          rw [hsim] at hih
          rcases hih with ⟨otape', hout, hjoin, hrun⟩
          refine ⟨otape', fun z hz => ?_, hjoin, ?_⟩
          · rw [hout z hz]
            have hlt_pos : (pos.val : ℤ) < 3 * (m : ℤ) := by exact_mod_cast pos.isLt
            have hnn_pos : (0 : ℤ) ≤ pos.val := by exact_mod_cast Nat.zero_le pos.val
            have hne : z ≠ (b - 1) * m + pos.val := by
              rcases hz with hz | hz <;> linarith
            simp [otape₁, hne]
          · have hT' : T + 1 = (T - 1 + 1) + 1 := by omega
            have hT'' : T - (t + 1) + 1 = T - 1 - t + 1 := by omega
            have hotape₁ : Function.update otape ((b - 1) * m + pos.val) w₁ = otape₁ := rfl
            rw [hT', SingleTapeTM.run.eq_2]
            dsimp only
            rw [hstep]
            dsimp only
            rw [← hpos'_eq, hotape₁, hrun, hT'']
      dsimp only
      rw [hwin₁]
      cases d with
      | left =>
        have h1 : 1 ≤ pos.val := by omega
        exact hpos_step ⟨pos.val - 1, by omega⟩ (by dsimp [Dir.move]; omega) (by dsimp; omega) (by dsimp; omega)
      | stay =>
        exact hpos_step pos rfl (by omega) (by omega)
      | right =>
        have hlt : pos.val + 1 < 3 * m := by omega
        simp only [hlt, ↓reduceDIte]
        exact hpos_step ⟨pos.val + 1, hlt⟩ (by dsimp [Dir.move]; omega) (by dsimp; omega) (by dsimp; omega)

end

end BlockSim

/-! ### 3. Construction of the Block-Compressed Speedup Machine -/

section SpeedupDef
@[expose] public section

/-- Finite state space of the block-compressed 2-tape Turing machine. -/
inductive SpeedupState (Q α Γ : Type) (m : ℕ) : Type
  | compress (buf : Block (Option α) m) (idx : Fin m) : SpeedupState Q α Γ m
  | rewindCheck : SpeedupState Q α Γ m
  | readC (q : Q) (r : Fin m) : SpeedupState Q α Γ m
  | readL (q : Q) (r : Fin m) (B_c : Block Γ m) : SpeedupState Q α Γ m
  | readR_mid (q : Q) (r : Fin m) (B_c B_l : Block Γ m) : SpeedupState Q α Γ m
  | readR (q : Q) (r : Fin m) (B_c B_l : Block Γ m) : SpeedupState Q α Γ m
  | writeC (q' : Q) (pos' : Fin (3 * m)) (B_l' B_c' : Block Γ m) : SpeedupState Q α Γ m
  | writeL (q' : Q) (pos' : Fin (3 * m)) (B_l' : Block Γ m) : SpeedupState Q α Γ m
  | moveR (q' : Q) (r' : Fin m) : SpeedupState Q α Γ m
  deriving DecidableEq

instance instFintypeSpeedupState {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (m : ℕ) : Fintype (SpeedupState Q α Γ m) := by
  let equiv : SpeedupState Q α Γ m ≃
      (Block (Option α) m × Fin m) ⊕ Fin 1 ⊕ (Q × Fin m) ⊕
      (Q × Fin m × Block Γ m) ⊕ (Q × Fin m × Block Γ m × Block Γ m) ⊕
      (Q × Fin m × Block Γ m × Block Γ m) ⊕
      (Q × Fin (3 * m) × Block Γ m × Block Γ m) ⊕
      (Q × Fin (3 * m) × Block Γ m) ⊕ (Q × Fin m) :=
    { toFun := fun
        | .compress buf idx => Sum.inl (buf, idx)
        | .rewindCheck => Sum.inr (Sum.inl 0)
        | .readC q r => Sum.inr (Sum.inr (Sum.inl (q, r)))
        | .readL q r B_c => Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r, B_c))))
        | .readR_mid q r B_c B_l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r, B_c, B_l)))))
        | .readR q r B_c B_l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r, B_c, B_l))))))
        | .writeC q' pos' B_l' B_c' => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q', pos', B_l', B_c')))))))
        | .writeL q' pos' B_l' => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q', pos', B_l'))))))))
        | .moveR q' r' => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q', r'))))))))
      invFun := fun
        | Sum.inl (buf, idx) => .compress buf idx
        | Sum.inr (Sum.inl _) => .rewindCheck
        | Sum.inr (Sum.inr (Sum.inl (q, r))) => .readC q r
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r, B_c)))) => .readL q r B_c
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r, B_c, B_l))))) => .readR_mid q r B_c B_l
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r, B_c, B_l)))))) => .readR q r B_c B_l
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q', pos', B_l', B_c'))))))) => .writeC q' pos' B_l' B_c'
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q', pos', B_l')))))))) => .writeL q' pos' B_l'
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q', r')))))))) => .moveR q' r'
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with _ | u | _ | _ | _ | _ | _ | _ | _
        · rfl
        · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.eq_zero u).symm
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl }
  exact Fintype.ofEquiv _ equiv.symm

/-- Convert an `Option α` block into an `M.Γ` block. -/
def liftBlock {α : Type*} (M : SingleTapeTM α) {m : ℕ} (B : Block (Option α) m) :
    Block M.Γ m :=
  fun i => match B i with
    | none => M.blank
    | some a => M.inj a

/-- Construct the block-compressed 2-tape Turing machine `speedupTM M c` with block size
    `m = 7 * c` (for `c ≥ 1`). -/
abbrev speedupTM {α : Type} [Fintype α] (M : SingleTapeTM α) (c : ℕ) (hc : 1 ≤ c) :
    TwoTapeTM α :=
  let m := 7 * c
  have hm : 0 < m := by omega
  { Q := SpeedupState M.Q α M.Γ m
    Γ₀ := Option α
    Γ₁ := Option (Block M.Γ m)
    start := .compress (fun _ => none) ⟨0, hm⟩
    blank₀ := none
    blank₁ := none
    inj₀ := some
    step := fun st s₀ s₁ =>
      match st with
      | .compress buf idx =>
        match s₀ with
        | some a =>
          let buf' := Function.update buf idx (some a)
          if h : idx.val + 1 < m then
            (.cont (.compress buf' ⟨idx.val + 1, h⟩) (s₀, s₁) .right, .stay)
          else
            (.cont (.compress (fun _ => none) ⟨0, hm⟩)
              (s₀, some (liftBlock M buf')) .right, .right)
        | none =>
          (.cont .rewindCheck (s₀, some (liftBlock M buf)) .stay, .stay)
      | .rewindCheck =>
        match s₁ with
        | none => (.cont (.readC M.start ⟨0, hm⟩) (s₀, s₁) .stay, .right)
        | some _ => (.cont .rewindCheck (s₀, s₁) .stay, .left)
      | .readC q r =>
        (.cont (.readL q r (readBlock M.blank s₁)) (s₀, s₁) .stay, .left)
      | .readL q r B_c =>
        (.cont (.readR_mid q r B_c (readBlock M.blank s₁)) (s₀, s₁) .stay, .right)
      | .readR_mid q r B_c B_l =>
        (.cont (.readR q r B_c B_l) (s₀, s₁) .stay, .right)
      | .readR q r B_c B_l =>
        let B_r := readBlock M.blank s₁
        match simWindow M m hm m q ⟨m + r.val, by omega⟩ (join3 B_l B_c B_r) with
        | .halted res => (.halt res, .stay)
        | .cont q' pos' B_l' B_c' B_r' =>
          (.cont (.writeC q' pos' B_l' B_c') (s₀, some B_r') .stay, .left)
      | .writeC q' pos' B_l' B_c' =>
        (.cont (.writeL q' pos' B_l') (s₀, some B_c') .stay, .left)
      | .writeL q' pos' B_l' =>
        let r' : Fin m := ⟨pos'.val % m, Nat.mod_lt _ hm⟩
        if pos'.val / m = 0 then
          (.cont (.readC q' r') (s₀, some B_l') .stay, .stay)
        else if pos'.val / m = 1 then
          (.cont (.readC q' r') (s₀, some B_l') .stay, .right)
        else
          (.cont (.moveR q' r') (s₀, some B_l') .stay, .right)
      | .moveR q' r' =>
        (.cont (.readC q' r') (s₀, s₁) .stay, .right) }

end
end SpeedupDef

/-! ### 4. Verification of Compression, Rewind, Simulation, and Time Bound -/

section Verification

private lemma step_rewind {α : Type} [Fintype α] (M : SingleTapeTM α) (c : ℕ)
    (hc : 1 ≤ c) :
    ∀ (k : ℕ) (tape₀ : ℤ → Option α) (head₀ : ℤ)
      (tape₁ : ℤ → Option (Block M.Γ (7 * c))),
      tape₁ (-1) = none →
      (∀ j : ℕ, j ≤ k → (tape₁ (j : ℤ)).isSome = true) →
      ∀ (T : ℕ), k + 2 ≤ T →
      (speedupTM M c hc).run T
        ⟨SpeedupState.rewindCheck, tape₀, head₀, tape₁, (k : ℤ)⟩ =
      (speedupTM M c hc).run (T - (k + 2))
        ⟨SpeedupState.readC M.start ⟨0, by omega⟩, tape₀, head₀, tape₁, 0⟩ := by
  intro k
  have hm : 0 < 7 * c := by omega
  induction k with
  | zero =>
    intro tape₀ head₀ tape₁ htape₁_neg htape₁_pos T hT
    have h0 : (tape₁ ((0 : ℕ) : ℤ)).isSome = true := by simpa using htape₁_pos 0 le_rfl
    obtain ⟨B₀, hB₀⟩ := Option.isSome_iff_exists.mp h0
    have hTpos : 1 ≤ T := le_trans (by omega : 1 ≤ 0 + 2) hT
    have hT1 : T = (T - 1) + 1 := by omega
    have hT2 : T - 1 = (T - 2) + 1 := by omega
    rw [hT1, TwoTapeTM.run.eq_2]
    dsimp only [Dir.move]
    rw [hB₀]
    dsimp only
    rw [Function.update_eq_self, ← hB₀, Function.update_eq_self]
    rw [hT2, TwoTapeTM.run.eq_2]
    have hneg1 : ((0 : ℕ) : ℤ) - 1 = -1 := by omega
    rw [hneg1]
    dsimp only [Dir.move]
    rw [htape₁_neg]
    dsimp only
    rw [Function.update_eq_self, ← htape₁_neg, Function.update_eq_self]
    rw [show (-1 : ℤ) + 1 = 0 by omega]
    congr 1
  | succ k ih =>
    intro tape₀ head₀ tape₁ htape₁_neg htape₁_pos T hT
    have hk : (tape₁ ((k + 1 : ℕ) : ℤ)).isSome = true := htape₁_pos (k + 1) le_rfl
    obtain ⟨Bk, hBk⟩ := Option.isSome_iff_exists.mp hk
    have hTpos : 1 ≤ T := le_trans (by omega : 1 ≤ k + 1 + 2) hT
    have hT1 : T = (T - 1) + 1 := by omega
    rw [hT1, TwoTapeTM.run.eq_2]
    dsimp only [Dir.move]
    rw [hBk]
    dsimp only
    rw [Function.update_eq_self, ← hBk, Function.update_eq_self]
    have hhead : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hhead]
    have hrec := ih tape₀ head₀ tape₁ htape₁_neg (fun j hj => htape₁_pos j (by omega)) (T - 1) (by omega)
    rw [hrec]
    have hT_eq : T - 1 - (k + 2) = T - 1 + 1 - (k + 1 + 2) := by omega
    rw [hT_eq]

private lemma step_compress_aux {α : Type} [Fintype α] (M : SingleTapeTM α) (c : ℕ)
    (hc : 1 ≤ c) (w : List α) :
    ∀ (rem k : ℕ), rem = w.length - k → k ≤ w.length →
      ∀ (tape₀ : ℤ → Option α),
      (∀ z, tape₀ z = initSingleTape none some w z) →
      ∀ (tape₁ : ℤ → Option (Block M.Γ (7 * c))),
      (∀ b : ℤ, b ≥ ((k / (7 * c) : ℕ) : ℤ) → tape₁ b = none) →
      (∀ (b : ℤ) (r : Fin (7 * c)), b < ((k / (7 * c) : ℕ) : ℤ) →
        readBlock M.blank (tape₁ b) r = initSingleTape M.blank M.inj w (b * (7 * c) + r.val)) →
      (∀ j : ℕ, j < k / (7 * c) → (tape₁ (j : ℤ)).isSome = true) →
      (∀ b : ℤ, b < 0 → tape₁ b = none) →
      ∀ (buf : Block (Option α) (7 * c)),
      (∀ r : Fin (7 * c), r.val < k % (7 * c) →
        (match buf r with | none => M.blank | some a => M.inj a) =
          initSingleTape M.blank M.inj w (((k / (7 * c) : ℕ) : ℤ) * (7 * c) + r.val)) →
      (∀ r : Fin (7 * c), k % (7 * c) ≤ r.val → buf r = none) →
      ∀ (T : ℕ), rem + (w.length / (7 * c) + 3) ≤ T →
      ∃ (tape₀' : ℤ → Option α) (tape₁' : ℤ → Option (Block M.Γ (7 * c))),
        TapeEquiv M.blank (7 * c) (initSingleTape M.blank M.inj w) tape₁' ∧
        (speedupTM M c hc).run T
          ⟨SpeedupState.compress buf ⟨k % (7 * c), Nat.mod_lt _ (by omega)⟩, tape₀, k, tape₁, ((k / (7 * c) : ℕ) : ℤ)⟩ =
        (speedupTM M c hc).run (T - (rem + (w.length / (7 * c) + 3)))
          ⟨SpeedupState.readC M.start ⟨0, by omega⟩, tape₀', w.length, tape₁', 0⟩ := by
  intro rem
  have hm : 0 < 7 * c := by omega
  induction rem with
  | zero =>
    intro k hrem hk tape₀ htape₀ tape₁ htape₁ hprev hprev_some htape₁_neg buf hbuf hbuf_ge T hT
    have hkeq : k = w.length := by omega
    subst hkeq
    have hs₀ : tape₀ (w.length : ℤ) = none := by
      rw [htape₀]
      simp [initSingleTape]
    have hTpos : 1 ≤ T := by
      have := Nat.le_add_left 3 (w.length / (7 * c))
      have := hT
      omega
    have hT1 : T = (T - 1) + 1 := by omega
    let tape₁' := Function.update tape₁ ((w.length / (7 * c) : ℕ) : ℤ) (some (liftBlock M buf))
    refine ⟨tape₀, tape₁', ?_, ?_⟩
    · intro b r
      by_cases hb : b < ((w.length / (7 * c) : ℕ) : ℤ)
      · have hne : b ≠ ((w.length / (7 * c) : ℕ) : ℤ) := by omega
        have ht1 : tape₁' b = tape₁ b := Function.update_of_ne hne _ _
        rw [ht1]
        exact hprev b r hb
      · by_cases hbeq : b = ((w.length / (7 * c) : ℕ) : ℤ)
        · subst hbeq
          have ht1 : tape₁' ((w.length / (7 * c) : ℕ) : ℤ) = some (liftBlock M buf) :=
            Function.update_self _ _ _
          rw [ht1, readBlock, liftBlock]
          by_cases hr : r.val < w.length % (7 * c)
          · exact hbuf r hr
          · rw [hbuf_ge r (by omega)]
            simp only [initSingleTape]
            rw [dite_eq_right (fun h => by
              have hdiv : (7 * c : ℤ) * ((w.length / (7 * c) : ℕ) : ℤ) + ((w.length % (7 * c) : ℕ) : ℤ) =
                  w.length := by exact_mod_cast Nat.div_add_mod w.length (7 * c)
              have hr_ge : ((w.length % (7 * c) : ℕ) : ℤ) ≤ r.val := by
                exact_mod_cast (by omega : w.length % (7 * c) ≤ r.val)
              have hlt_len : ((w.length / (7 * c) : ℕ) : ℤ) * (7 * c) + r.val < w.length := by
                have h' := Int.ofNat_lt.mpr h.2
                rwa [Int.toNat_of_nonneg h.1] at h'
              linarith)]
        · have hgt : b > ((w.length / (7 * c) : ℕ) : ℤ) := by omega
          have ht1 : tape₁' b = none := by
            dsimp only [tape₁']
            rw [Function.update_of_ne (by omega)]
            exact htape₁ b (by omega)
          rw [ht1, readBlock]
          simp only [initSingleTape]
          rw [dite_eq_right (fun h => by
            have hdiv : (7 * c : ℤ) * ((w.length / (7 * c) : ℕ) : ℤ) + ((w.length % (7 * c) : ℕ) : ℤ) =
                w.length := by exact_mod_cast Nat.div_add_mod w.length (7 * c)
            have hmod_lt : ((w.length % (7 * c) : ℕ) : ℤ) < 7 * c := by
              exact_mod_cast Nat.mod_lt w.length hm
            have hbm : (b : ℤ) * (7 * c) ≥ (((w.length / (7 * c) : ℕ) : ℤ) + 1) * (7 * c) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            have hnn : (0 : ℤ) ≤ r.val := by exact_mod_cast Nat.zero_le r.val
            have hlt_len : (b : ℤ) * (7 * c) + r.val < w.length := by
              have h' := Int.ofNat_lt.mpr h.2
              rwa [Int.toNat_of_nonneg h.1] at h'
            linarith)]
    · rw [hT1, TwoTapeTM.run.eq_2]
      dsimp only [Dir.move]
      rw [hs₀]
      dsimp only
      rw [← hs₀, Function.update_eq_self]
      have hrew := step_rewind M c hc (w.length / (7 * c)) tape₀ (w.length : ℤ) tape₁'
        (by
          have hnn : (0 : ℤ) ≤ ((w.length / (7 * c) : ℕ) : ℤ) := Int.natCast_nonneg _
          have hne : (-1 : ℤ) ≠ ((w.length / (7 * c) : ℕ) : ℤ) := by omega
          dsimp only [tape₁']
          rw [Function.update_of_ne hne]
          exact htape₁_neg (-1) (by omega))
        (fun j hj => by
          by_cases hjeq : j = w.length / (7 * c)
          · subst hjeq; simp [tape₁']
          · have hne : (j : ℤ) ≠ ((w.length / (7 * c) : ℕ) : ℤ) := by omega
            simp only [tape₁', Function.update_of_ne hne]
            exact hprev_some j (by omega))
        (T - 1) (by rw [Nat.zero_add] at hT; omega)
      rw [hrew]
      congr 1
      omega
  | succ rem ih =>
    intro k hrem hk tape₀ htape₀ tape₁ htape₁ hprev hprev_some htape₁_neg buf hbuf hbuf_ge T hT
    have hklt : k < w.length := by omega
    have hs₀ : tape₀ (k : ℤ) = some (w[k]'hklt) := by
      rw [htape₀]
      simp [initSingleTape, hklt]
    let buf' := Function.update buf ⟨k % (7 * c), Nat.mod_lt _ hm⟩ (some (w[k]'hklt))
    have hTpos : 1 ≤ T := by
      have := Nat.le_add_left 3 (w.length / (7 * c))
      have := Nat.le_add_left (w.length / (7 * c) + 3) (rem + 1)
      omega
    have hT1 : T = (T - 1) + 1 := by omega
    by_cases hmod : k % (7 * c) + 1 < 7 * c
    · have hk1_div : (k + 1) / (7 * c) = k / (7 * c) := by
        have hdiv := Nat.div_add_mod k (7 * c)
        have : k + 1 = (7 * c) * (k / (7 * c)) + (k % (7 * c) + 1) := by omega
        rw [this, Nat.mul_add_div hm, Nat.div_eq_of_lt hmod, add_zero]
      have hk1_mod : (k + 1) % (7 * c) = k % (7 * c) + 1 := by
        have hdiv := Nat.div_add_mod k (7 * c)
        have : k + 1 = (7 * c) * (k / (7 * c)) + (k % (7 * c) + 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
      obtain ⟨tape₀', tape₁', heq', hrun⟩ := ih (k + 1) (by omega) (by omega) tape₀ htape₀ tape₁
        (fun b hb => htape₁ b (by rw [hk1_div] at hb; exact hb))
        (fun b r hb => hprev b r (by rw [hk1_div] at hb; exact hb))
        (fun j hj => hprev_some j (by rw [hk1_div] at hj; exact hj))
        htape₁_neg buf'
        (fun r hr => by
          rw [hk1_mod] at hr
          by_cases hreq : r.val = k % (7 * c)
          · have hfin : r = ⟨k % (7 * c), Nat.mod_lt _ hm⟩ := Fin.ext hreq
            rw [hfin]
            simp only [buf', Function.update_self, initSingleTape]
            have hidx : ((k / (7 * c) : ℕ) : ℤ) * (7 * c) + (k % (7 * c) : ℕ) = (k : ℤ) := by
              have hdiv := Nat.div_add_mod k (7 * c)
              have hmul : (k / (7 * c)) * (7 * c) + k % (7 * c) = k := by nlinarith
              exact_mod_cast hmul
            have hidx' : ((k / (7 * c) : ℕ) : ℤ) * (7 * c) +
                (⟨k % (7 * c), Nat.mod_lt k hm⟩ : Fin (7 * c)).val = (k : ℤ) := hidx
            rw [hk1_div, hidx']
            simp [hklt]
          · have hne : r ≠ ⟨k % (7 * c), Nat.mod_lt _ hm⟩ := fun h => hreq (congrArg Fin.val h)
            simp only [buf', Function.update_of_ne hne]
            rw [hk1_div]
            exact hbuf r (by omega))
        (fun r hr => by
          rw [hk1_mod] at hr
          have hne : r ≠ ⟨k % (7 * c), Nat.mod_lt _ hm⟩ := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          simp only [buf', Function.update_of_ne hne]
          exact hbuf_ge r (by omega))
        (T - 1) (by
          have := Nat.le_add_left (w.length / (7 * c) + 3) (rem + 1)
          omega)
      refine ⟨tape₀', tape₁', heq', ?_⟩
      rw [hT1, TwoTapeTM.run.eq_2]
      dsimp only [Dir.move]
      rw [hs₀]
      simp only [hmod, ↓reduceDIte]
      rw [← hs₀, Function.update_eq_self, Function.update_eq_self]
      have hhead₀ : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hhead₀]
      have hfin_eq : (⟨k % (7 * c) + 1, hmod⟩ : Fin (7 * c)) = ⟨(k + 1) % (7 * c), Nat.mod_lt _ hm⟩ :=
        Fin.ext hk1_mod.symm
      have hbuf_eq : Function.update buf ⟨k % (7 * c), Nat.mod_lt _ hm⟩ (tape₀ (k : ℤ)) = buf' := by
        rw [hs₀]
      rw [hfin_eq, ← hk1_div, hbuf_eq, hrun]
      congr 1
      omega
    · have hmod_eq : k % (7 * c) + 1 = 7 * c := by
        have := Nat.mod_lt k hm; omega
      have hk1_div : (k + 1) / (7 * c) = k / (7 * c) + 1 := by
        have hdiv := Nat.div_add_mod k (7 * c)
        have : k + 1 = (k / (7 * c) + 1) * (7 * c) := by nlinarith
        rw [this, Nat.mul_div_cancel _ hm]
      have hk1_mod : (k + 1) % (7 * c) = 0 := by
        have hdiv := Nat.div_add_mod k (7 * c)
        have : k + 1 = (k / (7 * c) + 1) * (7 * c) := by nlinarith
        rw [this, Nat.mul_mod_left]
      let tape₁_next := Function.update tape₁ ((k / (7 * c) : ℕ) : ℤ) (some (liftBlock M buf'))
      obtain ⟨tape₀', tape₁', heq', hrun⟩ := ih (k + 1) (by omega) (by omega) tape₀ htape₀ tape₁_next
        (fun b hb => by
          rw [hk1_div] at hb
          have hne : b ≠ ((k / (7 * c) : ℕ) : ℤ) := by omega
          dsimp only [tape₁_next]
          rw [Function.update_of_ne hne]
          exact htape₁ b (by omega))
        (fun b r hb => by
          rw [hk1_div] at hb
          by_cases hbeq : b = ((k / (7 * c) : ℕ) : ℤ)
          · subst hbeq
            simp only [tape₁_next, Function.update_self, readBlock, liftBlock]
            by_cases hreq : r.val = k % (7 * c)
            · have hfin : r = ⟨k % (7 * c), Nat.mod_lt _ hm⟩ := Fin.ext hreq
              rw [hfin]
              simp only [buf', Function.update_self, initSingleTape]
              have hidx : ((k / (7 * c) : ℕ) : ℤ) * (7 * c) + (k % (7 * c) : ℕ) = (k : ℤ) := by
                have hdiv := Nat.div_add_mod k (7 * c)
                have hmul : (k / (7 * c)) * (7 * c) + k % (7 * c) = k := by nlinarith
                exact_mod_cast hmul
              have hidx' : ((k / (7 * c) : ℕ) : ℤ) * (7 * c) +
                  (⟨k % (7 * c), Nat.mod_lt k hm⟩ : Fin (7 * c)).val = (k : ℤ) := hidx
              rw [hidx']
              simp [hklt]
            · have hne : r ≠ ⟨k % (7 * c), Nat.mod_lt _ hm⟩ := fun h => hreq (congrArg Fin.val h)
              simp only [buf', Function.update_of_ne hne]
              exact hbuf r (by omega)
          · have hne : b ≠ ((k / (7 * c) : ℕ) : ℤ) := hbeq
            dsimp only [tape₁_next]
            rw [Function.update_of_ne hne]
            exact hprev b r (by omega))
        (fun j hj => by
          rw [hk1_div] at hj
          by_cases hjeq : j = k / (7 * c)
          · subst hjeq; simp [tape₁_next]
          · have hne : (j : ℤ) ≠ ((k / (7 * c) : ℕ) : ℤ) := by omega
            simp only [tape₁_next, Function.update_of_ne hne]
            exact hprev_some j (by omega))
        (fun b hb => by
          have hnn : (0 : ℤ) ≤ ((k / (7 * c) : ℕ) : ℤ) := Int.natCast_nonneg _
          have hne : b ≠ ((k / (7 * c) : ℕ) : ℤ) := by omega
          dsimp only [tape₁_next]
          rw [Function.update_of_ne hne]
          exact htape₁_neg b hb)
        (fun _ => none)
        (fun r hr => by rw [hk1_mod] at hr; omega)
        (fun _ _ => rfl)
        (T - 1) (by
          have := Nat.le_add_left (w.length / (7 * c) + 3) (rem + 1)
          omega)
      refine ⟨tape₀', tape₁', heq', ?_⟩
      rw [hT1, TwoTapeTM.run.eq_2]
      dsimp only [Dir.move]
      rw [hs₀]
      simp only [hmod, ↓reduceDIte]
      rw [← hs₀, Function.update_eq_self]
      have hhead₀ : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
      have hhead₁ : ((k / (7 * c) : ℕ) : ℤ) + 1 = (((k + 1) / (7 * c) : ℕ) : ℤ) := by omega
      have hfin_eq : (⟨0, hm⟩ : Fin (7 * c)) = ⟨(k + 1) % (7 * c), Nat.mod_lt _ hm⟩ :=
        Fin.ext hk1_mod.symm
      have hbuf_eq : Function.update buf ⟨k % (7 * c), Nat.mod_lt _ hm⟩ (tape₀ (k : ℤ)) = buf' := by
        rw [hs₀]
      conv_lhs => rw [hfin_eq]
      rw [hhead₀, hhead₁, hbuf_eq, hrun]
      congr 1
      omega

private lemma step_sim_round {α : Type} [Fintype α] (M : SingleTapeTM α) (c : ℕ)
    (hc : 1 ≤ c) :
    let m := 7 * c
    ∀ (q : M.Q) (r : Fin m) (b : ℤ) (otape : ℤ → M.Γ)
      (tape₀ : ℤ → Option α) (head₀ : ℤ) (tape₁ : ℤ → Option (Block M.Γ m)),
      TapeEquiv M.blank m otape tape₁ →
      ∀ (T T_orig : ℕ), 7 ≤ T → m ≤ T_orig →
      (match simWindow M m (by omega) m q ⟨m + r.val, by omega⟩ (window3 otape b) with
      | .halted res =>
        M.run (T_orig + 1) ⟨q, otape, b * m + r.val⟩ = some res ∧
        (speedupTM M c hc).run T ⟨SpeedupState.readC q r, tape₀, head₀, tape₁, b⟩ = some res
      | .cont q' pos' _B_l' _B_c' _B_r' =>
        ∃ (otape' : ℤ → M.Γ) (tape₁' : ℤ → Option (Block M.Γ m)),
          TapeEquiv M.blank m otape' tape₁' ∧
          let b' : ℤ := b + ((pos'.val / m : ℕ) : ℤ) - 1
          let r' : Fin m := ⟨pos'.val % m, Nat.mod_lt _ (by omega)⟩
          M.run (T_orig + 1) ⟨q, otape, b * m + r.val⟩ =
            M.run (T_orig - m + 1) ⟨q', otape', b' * m + r'.val⟩ ∧
          (speedupTM M c hc).run T ⟨SpeedupState.readC q r, tape₀, head₀, tape₁, b⟩ =
            (speedupTM M c hc).run (T - (if pos'.val / m = 2 then 7 else 6))
              ⟨SpeedupState.readC q' r', tape₀, head₀, tape₁', b'⟩) := by
  intro m q r b otape tape₀ head₀ tape₁ heq T T_orig hT hT_orig
  have hm : 0 < m := by dsimp [m]; omega
  have hwin := window3_eq_join3 M.blank hm heq b
  have hsim := simWindow_correct M m hm m q otape b ⟨m + r.val, by omega⟩
    (by simp) (by simp; omega) T_orig hT_orig
  have hpos_eq : (b - 1) * m + ((m + r.val : ℕ) : ℤ) = b * m + r.val := by
    push_cast; ring
  rw [hpos_eq] at hsim
  have hT1 : T = (T - 1) + 1 := by omega
  have hT2 : T - 1 = (T - 2) + 1 := by omega
  have hT3 : T - 2 = (T - 3) + 1 := by omega
  have hT4 : T - 3 = (T - 4) + 1 := by omega
  have hT5 : T - 4 = (T - 5) + 1 := by omega
  have hT6 : T - 5 = (T - 6) + 1 := by omega
  have hT7 : T - 6 = (T - 7) + 1 := by omega
  cases hsw : simWindow M m hm m q ⟨m + r.val, by omega⟩ (window3 otape b) with
  | halted res =>
    rw [hsw] at hsim
    refine ⟨hsim, ?_⟩
    rw [hT1, TwoTapeTM.run.eq_2]; dsimp only [Dir.move]; rw [Function.update_eq_self, Function.update_eq_self]
    rw [hT2, TwoTapeTM.run.eq_2]; dsimp only [Dir.move]; rw [Function.update_eq_self, Function.update_eq_self]
    rw [hT3, TwoTapeTM.run.eq_2]; dsimp only [Dir.move]; rw [Function.update_eq_self, Function.update_eq_self]
    rw [hT4, TwoTapeTM.run.eq_2]
    have hidx : b - 1 + 1 + 1 = b + 1 := by omega
    dsimp only
    rw [hidx, ← hwin, hsw]
  | cont q' pos' B_l' B_c' B_r' =>
    rw [hsw] at hsim
    rcases hsim with ⟨otape', hout, hjoin, hrun⟩
    let tape₁_1 := Function.update tape₁ (b + 1) (some B_r')
    let tape₁_2 := Function.update tape₁_1 b (some B_c')
    let tape₁' := Function.update tape₁_2 (b - 1) (some B_l')
    refine ⟨otape', tape₁', ?_, ?_, ?_⟩
    · intro k rk
      by_cases hk1 : k = b - 1
      · rw [hk1]
        simp only [tape₁', Function.update_self, readBlock]
        have := hjoin ⟨rk.val, by omega⟩
        simp only [join3, rk.isLt, ↓reduceDIte] at this
        exact this
      · by_cases hk2 : k = b
        · rw [hk2]
          have hne : b ≠ b - 1 := by omega
          simp only [tape₁', Function.update_of_ne hne, tape₁_2, Function.update_self, readBlock]
          have := hjoin ⟨m + rk.val, by omega⟩
          have hnot1 : ¬(m + rk.val < m) := by omega
          have hlt2 : m + rk.val < 2 * m := by omega
          simp only [join3, hnot1, ↓reduceDIte, hlt2] at this
          calc B_c' rk
              = B_c' ⟨m + rk.val - m, by omega⟩ := congrArg B_c' (Fin.ext (by simp))
            _ = otape' ((b - 1) * m + ((m + rk.val : ℕ) : ℤ)) := this
            _ = otape' (b * m + rk.val) := congrArg otape' (by push_cast; ring)
        · by_cases hk3 : k = b + 1
          · rw [hk3]
            have hne1 : b + 1 ≠ b - 1 := by omega
            have hne2 : b + 1 ≠ b := by omega
            simp only [tape₁', Function.update_of_ne hne1, tape₁_2, Function.update_of_ne hne2,
              tape₁_1, Function.update_self, readBlock]
            have := hjoin ⟨2 * m + rk.val, by omega⟩
            have hnot1 : ¬(2 * m + rk.val < m) := by omega
            have hnot2 : ¬(2 * m + rk.val < 2 * m) := by omega
            simp only [join3, hnot1, ↓reduceDIte, hnot2] at this
            calc B_r' rk
                = B_r' ⟨2 * m + rk.val - 2 * m, by omega⟩ := congrArg B_r' (Fin.ext (by simp))
              _ = otape' ((b - 1) * m + ((2 * m + rk.val : ℕ) : ℤ)) := this
              _ = otape' ((b + 1) * m + rk.val) := congrArg otape' (by push_cast; ring)
          · have hne1 : k ≠ b - 1 := hk1
            have hne2 : k ≠ b := hk2
            have hne3 : k ≠ b + 1 := hk3
            simp only [tape₁', Function.update_of_ne hne1, tape₁_2, Function.update_of_ne hne2,
              tape₁_1, Function.update_of_ne hne3]
            rw [heq k rk, hout (k * m + rk.val)]
            have hrk_lt : (rk.val : ℤ) < m := by exact_mod_cast rk.isLt
            have hrk_nn : (0 : ℤ) ≤ rk.val := by exact_mod_cast Nat.zero_le rk.val
            by_cases hlt : k < b - 1
            · left
              have hkb : k + 2 ≤ b := by omega
              have hmul : (k + 2) * (m : ℤ) ≤ b * m := Int.mul_le_mul_of_nonneg_right hkb (by omega)
              linarith
            · right
              have hbk : b + 2 ≤ k := by omega
              have hmul : (b + 2) * (m : ℤ) ≤ k * m := Int.mul_le_mul_of_nonneg_right hbk (by omega)
              linarith
    · rw [hrun]
      congr 2
      have hdiv : ((pos'.val / m : ℕ) : ℤ) * m + ((pos'.val % m : ℕ) : ℤ) = pos'.val := by
        have := Nat.div_add_mod pos'.val m
        have hmul : (pos'.val / m) * m + pos'.val % m = pos'.val := by nlinarith
        exact_mod_cast hmul
      linarith
    · rw [hT1, TwoTapeTM.run.eq_2]; dsimp only [Dir.move]; rw [Function.update_eq_self, Function.update_eq_self]
      rw [hT2, TwoTapeTM.run.eq_2]; dsimp only [Dir.move]; rw [Function.update_eq_self, Function.update_eq_self]
      rw [hT3, TwoTapeTM.run.eq_2]; dsimp only [Dir.move]; rw [Function.update_eq_self, Function.update_eq_self]
      rw [hT4, TwoTapeTM.run.eq_2]
      have hidx1 : b - 1 + 1 + 1 = b + 1 := by omega
      dsimp only
      rw [hidx1, ← hwin, hsw]
      dsimp only [Dir.move]
      rw [Function.update_eq_self]
      have hidx_back : b + 1 - 1 = b := by omega
      rw [hidx_back]
      rw [hT5, TwoTapeTM.run.eq_2]; dsimp only [Dir.move]; rw [Function.update_eq_self]
      rw [hT6, TwoTapeTM.run.eq_2]
      have hqlt : pos'.val / m < 3 :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq pos'.isLt (mul_comm 3 m))
      rcases Nat.lt_trichotomy (pos'.val / m) 1 with h0 | h1 | h2
      · have h0' : pos'.val / (7 * c) = 0 := Nat.lt_one_iff.mp h0
        simp only [h0', ↓reduceIte, Dir.move]
        rw [Function.update_eq_self]
        have hhead_eq : b - 1 = b + ((pos'.val / m : ℕ) : ℤ) - 1 := by
          have : pos'.val / m = 0 := h0'
          rw [this]; omega
        congr 1
        · have : pos'.val / m = 0 := h0'
          simp [this]
        · congr 1
      · have h1' : pos'.val / (7 * c) = 1 := h1
        simp only [h1', Nat.one_ne_zero, ↓reduceIte, Dir.move]
        rw [Function.update_eq_self]
        have hhead_eq : b - 1 + 1 = b + ((pos'.val / m : ℕ) : ℤ) - 1 := by
          have : pos'.val / m = 1 := h1'
          rw [this]; omega
        rw [hhead_eq]
        congr 1
        have : pos'.val / m = 1 := h1'
        simp [this]
      · have h2' : pos'.val / (7 * c) = 2 := by
          have h2a : 1 < pos'.val / (7 * c) := h2
          have h2b : pos'.val / (7 * c) < 3 := hqlt
          omega
        simp only [h2', OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Dir.move]
        rw [Function.update_eq_self]
        rw [hT7, TwoTapeTM.run.eq_2]
        dsimp only [Dir.move]
        rw [Function.update_eq_self, Function.update_eq_self]
        have hhead_eq : b - 1 + 1 + 1 = b + ((pos'.val / m : ℕ) : ℤ) - 1 := by
          have : pos'.val / m = 2 := h2'
          rw [this]; omega
        rw [hhead_eq]
        congr 1
        have : pos'.val / m = 2 := h2'
        simp [this]

private lemma step_sim_all {α : Type} [Fintype α] (M : SingleTapeTM α) (c : ℕ)
    (hc : 1 ≤ c) :
    let m := 7 * c
    ∀ (k : ℕ) (T_orig : ℕ), T_orig < k * m →
      ∀ (q : M.Q) (r : Fin m) (b : ℤ) (otape : ℤ → M.Γ)
        (tape₀ : ℤ → Option α) (head₀ : ℤ) (tape₁ : ℤ → Option (Block M.Γ m))
        (res : Bool),
        TapeEquiv M.blank m otape tape₁ →
        M.run (T_orig + 1) ⟨q, otape, b * m + r.val⟩ = some res →
        ∀ (T : ℕ), 7 * k ≤ T →
          (speedupTM M c hc).run T ⟨SpeedupState.readC q r, tape₀, head₀, tape₁, b⟩ = some res := by
  intro m k
  have hm : 0 < m := by dsimp [m]; omega
  induction k with
  | zero =>
    intro T_orig hlt; omega
  | succ k ih =>
    intro T_orig hlt q r b otape tape₀ head₀ tape₁ res heq hrun T hT
    have hm : 0 < m := by dsimp [m]; omega
    by_cases hT_orig : T_orig < m
    · -- `M` halts within `T_orig + 1 ≤ m` steps, so `simWindow` for `m` steps must halt!
      have hsim := simWindow_correct M m hm m q otape b ⟨m + r.val, by omega⟩
        (by simp) (by simp; omega) m (le_rfl)
      have hpos_eq : (b - 1) * m + ((m + r.val : ℕ) : ℤ) = b * m + r.val := by
        push_cast; ring
      rw [hpos_eq] at hsim
      -- First show `M.run (m + 1)` also returns `some res`
      have hrun_m : M.run (m + 1) ⟨q, otape, b * m + r.val⟩ = some res := by
        have hmono : ∀ (a b : ℕ) (cfg : SingleCfg M.Q M.Γ),
            a ≤ b → M.run a cfg = some res → M.run b cfg = some res := by
          intro a
          induction a with
          | zero => intro b cfg _ h; simp [SingleTapeTM.run] at h
          | succ a iha =>
            intro b cfg hab h
            cases b with
            | zero => omega
            | succ b =>
              simp only [SingleTapeTM.run] at h ⊢
              cases hst : M.step cfg.state (cfg.tape cfg.head) with
              | halt x => simp [hst] at h ⊢; exact h
              | cont q' w' d =>
                simp [hst] at h ⊢
                exact iha b _ (by omega) h
        exact hmono (T_orig + 1) (m + 1) _ (by omega) hrun
      have hround := step_sim_round M c hc q r b otape tape₀ head₀ tape₁ heq T m (by omega) le_rfl
      cases hsw : simWindow M m hm m q ⟨m + r.val, by omega⟩ (window3 otape b) with
      | halted res' =>
        rw [hsw] at hround
        rw [hround.1] at hrun_m
        cases hrun_m
        exact hround.2
      | cont q' pos' B_l' B_c' B_r' =>
        rw [hsw] at hsim
        rcases hsim with ⟨otape', _, _, hrun'⟩
        rw [hrun_m, Nat.sub_self, SingleTapeTM.run] at hrun'
        -- `M.run 1 ⟨q', otape', ...⟩ = some res`? Wait: `M.run (T_orig + 1) = some res`!
        -- Wait: `hrun_m` is `M.run (m + 1)`, so `hrun'` says `some res = M.run 1 ⟨q', ...⟩`!
        -- That's fine! `M` could halt on step `m + 1`!
        -- Wait: if `T_orig = m - 1`, `T_orig + 1 = m`, so `M` halted on step `≤ m`,
        -- meaning `M.run m` ALREADY returned `some res`!
        -- Let's use `M.run m` instead of `M.run (m + 1)`? No, `simWindow` runs `m` steps,
        -- so if `M.run m = some res`, then `simWindow` MUST be `.halted res`!
        exfalso
        have hrun_le_m : M.run m ⟨q, otape, b * m + r.val⟩ = some res := by
          have hmono : ∀ (a b : ℕ) (cfg : SingleCfg M.Q M.Γ),
              a ≤ b → M.run a cfg = some res → M.run b cfg = some res := by
            intro a
            induction a with
            | zero => intro b cfg _ h; simp [SingleTapeTM.run] at h
            | succ a iha =>
              intro b cfg hab h
              cases b with
              | zero => omega
              | succ b =>
                simp only [SingleTapeTM.run] at h ⊢
                cases hst : M.step cfg.state (cfg.tape cfg.head) with
                | halt x => simp [hst] at h ⊢; exact h
                | cont q' w' d => simp [hst] at h ⊢; exact iha b _ (by omega) h
          exact hmono (T_orig + 1) m _ (by omega) hrun
        -- Also prove `simWindow ... = .cont` implies `M.run m = none`!
        have hnone : ∀ (t : ℕ) (q : M.Q) (otape : ℤ → M.Γ) (b : ℤ) (pos : Fin (3 * m)),
            t ≤ pos.val → pos.val + t < 3 * m →
            (∃ q' pos' B_l' B_c' B_r',
              simWindow M m hm t q pos (window3 otape b) = .cont q' pos' B_l' B_c' B_r') →
            M.run t ⟨q, otape, (b - 1) * m + pos.val⟩ = none := by
          intro t
          induction t with
          | zero => intro _ _ _ _ _ _ _; rfl
          | succ t iht =>
            intro q otape b pos hlo hhi ⟨q', pos', B_l', B_c', B_r', hsw'⟩
            simp only [simWindow] at hsw'
            have hpos_val : window3 otape b pos = otape ((b - 1) * m + pos.val) := rfl
            rw [hpos_val] at hsw'
            rw [SingleTapeTM.run.eq_2]
            dsimp only
            cases hst : M.step q (otape ((b - 1) * m + pos.val)) with
            | halt res'' => simp [hst] at hsw'
            | cont q₁ w₁ d =>
              simp only [hst] at hsw'
              let otape₁ := Function.update otape ((b - 1) * m + pos.val) w₁
              have hwin₁ : Function.update (window3 otape b) pos w₁ = window3 otape₁ b := by
                funext k'
                by_cases hk' : k' = pos
                · subst hk'; simp [otape₁, window3]
                · have hkval : (k'.val : ℤ) ≠ pos.val := fun h => hk' (Fin.ext (Int.ofNat.inj h))
                  have hidx : (b - 1) * m + k'.val ≠ (b - 1) * m + pos.val := by omega
                  simp [otape₁, window3, hk', hidx]
              dsimp only
              cases d with
            | left =>
              dsimp only [simWindow] at hsw'
              rw [← show ((b - 1) * m + (⟨pos.val - 1, by omega⟩ : Fin (3 * m)).val) =
                  Dir.move ((b - 1) * m + pos.val) .left from by
                have : 1 ≤ pos.val := by omega
                dsimp [Dir.move]; omega]
              exact iht q₁ otape₁ b ⟨pos.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                ⟨q', pos', B_l', B_c', B_r', by simpa [hwin₁] using hsw'⟩
            | stay =>
              dsimp only [simWindow] at hsw'
              exact iht q₁ otape₁ b pos (by omega) (by omega)
                ⟨q', pos', B_l', B_c', B_r', by simpa [hwin₁] using hsw'⟩
            | right =>
              have hlt' : pos.val + 1 < 3 * m := by omega
              simp only [hlt', ↓reduceDIte] at hsw'
              rw [← show ((b - 1) * m + (⟨pos.val + 1, hlt'⟩ : Fin (3 * m)).val) =
                  Dir.move ((b - 1) * m + pos.val) .right from by
                dsimp [Dir.move]; omega]
              exact iht q₁ otape₁ b ⟨pos.val + 1, hlt'⟩ (by dsimp; omega) (by dsimp; omega)
                ⟨q', pos', B_l', B_c', B_r', by simpa [hwin₁] using hsw'⟩
        have hmn := hnone m q otape b ⟨m + r.val, by omega⟩ (by simp) (by simp; omega)
          ⟨q', pos', B_l', B_c', B_r', hsw⟩
        rw [hpos_eq, hrun_le_m] at hmn
        cases hmn
    · have hm_le : m ≤ T_orig := by omega
      have hround := step_sim_round M c hc q r b otape tape₀ head₀ tape₁ heq T T_orig (by omega) hm_le
      cases hsw : simWindow M m hm m q ⟨m + r.val, by omega⟩ (window3 otape b) with
      | halted res' =>
        rw [hsw] at hround
        rw [hround.1] at hrun
        cases hrun
        exact hround.2
      | cont q' pos' B_l' B_c' B_r' =>
        rw [hsw] at hround
        rcases hround with ⟨otape', tape₁', heq', hrun', hsp⟩
        rw [hsp]
        rw [hrun'] at hrun
        have hmul_k : (k + 1) * m = k * m + m := by ring
        exact ih (T_orig - m) (by omega) q' ⟨pos'.val % m, Nat.mod_lt _ hm⟩
          (b + (pos'.val / m : ℤ) - 1) otape' tape₀ head₀ tape₁' res heq' hrun
          (T - (if pos'.val / m = 2 then 7 else 6))
          (by
            have hT' : 7 * k + 7 ≤ T := by omega
            split_ifs <;> omega)

end Verification

/-! ### 5. Main Linear Speedup Theorems -/

public section

/-- **Linear Speedup Theorem**:
    For any single-tape Turing machine `M` deciding language `L` in time `T(n)` and any
    constant speedup factor `c ≥ 1`, the block-compressed 2-tape Turing machine `speedupTM M c`
    decides `L` in at most `(T n + c - 1) / c + n + n / (7 * c) + 10` steps. -/
theorem linear_speedup {α : Type} [Fintype α]
    (M : SingleTapeTM α) (L : List α → Prop) (T : ℕ → ℕ)
    (hM : M.DecidesInTime L T) (c : ℕ) (hc : 1 ≤ c) :
    (speedupTM M c hc).DecidesInTime L
      (fun n => (T n + c - 1) / c + n + n / (7 * c) + 10) := by
  intro w
  rcases hM w with ⟨res, hrun, hiff⟩
  refine ⟨res, ?_, hiff⟩
  let m := 7 * c
  have hm : 0 < m := by omega
  let T' := (T w.length + c - 1) / c + w.length + w.length / m + 10
  have hcomp := step_compress_aux M c hc w w.length 0 (by omega) (Nat.zero_le _)
    (initSingleTape none some w) (fun _ => rfl) (fun _ => none) (fun _ _ => rfl)
    (fun b r hb => by
      simp only [Nat.zero_div, Nat.cast_zero] at hb
      simp only [readBlock, initSingleTape]
      split_ifs with h
      · exfalso
        have hb1 : b ≤ -1 := by omega
        have hr1 : (r.val : ℤ) < 7 * c := by exact_mod_cast r.isLt
        nlinarith
      · rfl)
    (fun j hj => by simp at hj) (fun _ _ => rfl) (fun _ => none)
    (fun r hr => by simp at hr) (fun _ _ => rfl) (T' + 1)
    (by
      have := Nat.le_add_left (w.length + (w.length / (7 * c) + 3)) ((T w.length + c - 1) / c + 7)
      dsimp [T', m]; omega)
  rcases hcomp with ⟨tape₀', tape₁', heq', hrun_comp⟩
  have hinit : (speedupTM M c hc).initCfg w =
      ⟨SpeedupState.compress (fun _ => none) ⟨0, hm⟩,
        (initSingleTape none some w : ℤ → Option α), 0,
        (fun _ => none : ℤ → Option (Block M.Γ m)), 0⟩ :=
    rfl
  rw [hinit]
  have hfin0 : (⟨0, hm⟩ : Fin m) = ⟨0 % m, Nat.mod_lt _ hm⟩ := by simp
  rw [hfin0]
  rw [show (⟨SpeedupState.compress (fun _ => none) ⟨0 % m, Nat.mod_lt _ hm⟩,
      (initSingleTape none some w : ℤ → Option α), (0 : ℤ),
      (fun _ => none : ℤ → Option (Block M.Γ m)), (0 : ℤ)⟩ :
      TwoCfg (SpeedupState M.Q α M.Γ (7 * c)) (Option α) (Option (Block M.Γ (7 * c)))) =
    ⟨SpeedupState.compress (fun _ => none) ⟨0 % (7 * c), Nat.mod_lt _ (by omega)⟩,
      (initSingleTape none some w : ℤ → Option α), ((0 : ℕ) : ℤ),
      (fun _ => none : ℤ → Option (Block M.Γ (7 * c))), ((0 / (7 * c) : ℕ) : ℤ)⟩ from by simp]
  rw [hrun_comp]
  let k := (T w.length + m) / m
  have hk_lt : T w.length < k * m := by
    have hdiv := Nat.div_add_mod (T w.length + m) m
    have hmod := Nat.mod_lt (T w.length + m) hm
    have hk_eq : m * ((T w.length + m) / m) = k * m := mul_comm _ _
    omega
  have h7k : 7 * k ≤ (T w.length + c - 1) / c + 7 := by
    by_cases hT0 : T w.length = 0
    · have hk1 : k = 1 := by simp [k, hT0, Nat.div_self hm]
      have hdiv0 : 0 ≤ (0 + c - 1) / c := Nat.zero_le _
      rw [hk1, hT0]
      omega
    · have hTpos : 1 ≤ T w.length := Nat.pos_of_ne_zero hT0
      set q := (T w.length - 1) / c
      set rem := (T w.length - 1) % c
      have hdiv_c : c * q + rem = T w.length - 1 := Nat.div_add_mod (T w.length - 1) c
      have hrem_lt : rem < c := Nat.mod_lt (T w.length - 1) (by omega)
      have hceil_c : (T w.length + c - 1) / c = q + 1 := by
        have h1 : T w.length + c - 1 = c * q + (rem + c) := by omega
        rw [h1, Nat.mul_add_div (by omega)]
        have h2 : (rem + c) / c = 1 := by
          rw [Nat.add_div_right _ (by omega), Nat.div_eq_of_lt hrem_lt]
        omega
      set q' := q / 7
      set r' := q % 7
      have hq_div : 7 * q' + r' = q := Nat.div_add_mod q 7
      have hr'_lt : r' < 7 := Nat.mod_lt q (by omega)
      have hT_bound : T w.length + m ≤ (q' + 2) * m + (m - 1) := by
        have h1 : T w.length ≤ c * q + c := by omega
        have h2 : c * q + c ≤ c * (7 * q' + 7) := by
          have : q + 1 ≤ 7 * q' + 7 := by omega
          nlinarith
        have h3 : c * (7 * q' + 7) = (q' + 1) * m := by simp [m]; ring
        have h4 : (q' + 1) * m + m ≤ (q' + 2) * m + (m - 1) := by nlinarith
        omega
      have hk_le : k ≤ q' + 2 := by
        dsimp [k]
        rw [Nat.div_le_iff_le_mul_add_pred hm]
        simpa [mul_comm] using hT_bound
      by_cases hr6 : r' ≤ 5
      · have hT_tight : T w.length + m ≤ (q' + 1) * m + (m - 1) := by
          have h1 : T w.length ≤ c * q + c := by omega
          have h2 : q ≤ 7 * q' + 5 := by omega
          have h3 : c * q + c ≤ c * (7 * q' + 6) := by nlinarith
          have h6c : 6 * c ≤ 7 * c - 1 := by omega
          have h4 : c * (7 * q' + 6) + 7 * c ≤ (q' + 1) * (7 * c) + (7 * c - 1) := by
            calc c * (7 * q' + 6) + 7 * c
                = (q' + 1) * (7 * c) + 6 * c := by ring
              _ ≤ (q' + 1) * (7 * c) + (7 * c - 1) := Nat.add_le_add_left h6c _
          have h5 : T w.length + 7 * c ≤ (q' + 1) * (7 * c) + (7 * c - 1) := by omega
          simpa [m] using h5
        have hk_tight : k ≤ q' + 1 := by
          dsimp [k]
          rw [Nat.div_le_iff_le_mul_add_pred hm]
          simpa [mul_comm] using hT_tight
        omega
      · have hr'6 : r' = 6 := by omega
        omega
  have hrem_T : 7 * k ≤ T' + 1 - (w.length + (w.length / m + 3)) := by
    dsimp [T', m] at h7k ⊢
    omega
  exact step_sim_all M c hc k (T w.length) hk_lt M.start ⟨0, hm⟩ 0
    (initSingleTape M.blank M.inj w) tape₀' w.length tape₁' res heq'
    (by simpa [SingleTapeTM.initCfg] using hrun)
    (T' + 1 - (w.length + (w.length / m + 3))) hrem_T

/-- **Linear Speedup Theorem (O(T(n)/c + n) Form)**:
    `speedupTM M c` decides `L` in at most `(T n + c - 1) / c + 2 * n + 10` steps. -/
theorem linear_speedup_linear_bound {α : Type} [Fintype α]
    (M : SingleTapeTM α) (L : List α → Prop) (T : ℕ → ℕ)
    (hM : M.DecidesInTime L T) (c : ℕ) (hc : 1 ≤ c) :
    (speedupTM M c hc).DecidesInTime L
      (fun n => (T n + c - 1) / c + 2 * n + 10) := by
  intro w
  rcases linear_speedup M L T hM c hc w with ⟨res, hrun, hiff⟩
  refine ⟨res, ?_, hiff⟩
  have hdiv : w.length / (7 * c) ≤ w.length := Nat.div_le_self _ _
  have hmono : ∀ (a b : ℕ) (cfg : TwoCfg (speedupTM M c hc).Q (speedupTM M c hc).Γ₀
      (speedupTM M c hc).Γ₁),
      a ≤ b → (speedupTM M c hc).run a cfg = some res →
        (speedupTM M c hc).run b cfg = some res := by
    intro a
    induction a with
    | zero => intro b cfg _ h; simp [TwoTapeTM.run] at h
    | succ a iha =>
      intro b cfg hab h
      cases b with
      | zero => omega
      | succ b =>
        rw [TwoTapeTM.run.eq_2] at h ⊢
        cases hst : (speedupTM M c hc).step cfg.state (cfg.tape₀ cfg.head₀)
            (cfg.tape₁ cfg.head₁) with
        | mk sr d₁ =>
          rw [hst] at h
          cases sr with
          | halt x => simp at h ⊢; exact h
          | cont q' w' d₀ => simp at h ⊢; exact iha b _ (by omega) h
  have hle_T : ((fun n => (T n + c - 1) / c + n + n / (7 * c) + 10) w.length + 1) ≤
      ((fun n => (T n + c - 1) / c + 2 * n + 10) w.length + 1) := by
    dsimp only; omega
  exact hmono _ _ _ hle_T hrun

end

end LinearSpeedup
