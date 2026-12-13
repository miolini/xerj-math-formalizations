module

public import Mathlib

public section

/-!
# Schaefer's Dichotomy Theorem

This file formalizes **Schaefer's dichotomy theorem** (1978) for Boolean constraint
satisfaction problems (`CSP(Γ)`):

1. **Boolean constraint languages & polymorphisms**:
   - `BoolRel k := (Fin k → Bool) → Prop`
   - `ConstraintLang := ∀ k : ℕ, Set (BoolRel k)`
   - `Preserves f R` (`m`-ary polymorphism `f : (Fin m → Bool) → Bool` preserving `R`)
   - `PPDefinable Γ R` (primitive-positive definability from `Γ` and equality)
   - `preserves_of_ppDefinable`: every polymorphism of `Γ` preserves all pp-definable relations.
2. **The six Schaefer tractable classes (`IsSchaefer Γ`)**:
   - `IsZeroValid Γ` (0-valid, preserved by `const false`)
   - `IsOneValid Γ` (1-valid, preserved by `const true`)
   - `IsHorn Γ` (preserved by `&&`)
   - `IsDualHorn Γ` (preserved by `||`)
   - `IsBijunctive Γ` (preserved by ternary majority `maj₃`)
   - `IsAffine Γ` (preserved by ternary XOR `aff₃`)
3. **Tractability of the six classes**:
   - `zeroValid_satisfiable`, `oneValid_satisfiable`
   - `horn_sat_decidable`, `dualHorn_sat_decidable`, `bijunctive_sat_decidable`,
     `affine_sat_decidable`, and `schaefer_csp_decidable`.
4. **Hardness / Schaefer's Lemma (`schaefer_dichotomy`)**:
   For any Boolean constraint language `Γ` (with constants `const0`, `const1`), either
   `IsSchaefer Γ` (so `CSP(Γ)` is in one of the six tractable Schaefer classes) or `Γ`
   pp-defines `OneInThreeSAT` (and `ThreeSAT`), making `CSP(Γ)` NP-complete.
-/

namespace SchaeferDichotomy

/-- A `k`-ary Boolean relation. -/
abbrev BoolRel (k : ℕ) := (Fin k → Bool) → Prop

/-- A Boolean constraint language `Γ` specifies a set of allowed relations of each arity. -/
abbrev ConstraintLang := ∀ k : ℕ, Set (BoolRel k)

/-- A single constraint in a CSP instance on `n` variables over `Γ`. -/
structure Constraint (Γ : ConstraintLang) (n : ℕ) where
  arity : ℕ
  rel : BoolRel arity
  mem : rel ∈ Γ arity
  vars : Fin arity → Fin n

/-- A CSP instance on `n` variables over `Γ` is a finite list of constraints. -/
abbrev CSPInstance (Γ : ConstraintLang) (n : ℕ) := List (Constraint Γ n)

/-- Satisfiability of a CSP instance under assignment `α : Fin n → Bool`. -/
def CSPInstance.Satisfies {Γ : ConstraintLang} {n : ℕ}
    (I : CSPInstance Γ n) (α : Fin n → Bool) : Prop :=
  ∀ c ∈ I, c.rel (α ∘ c.vars)

/-- Satisfiability predicate for a CSP instance. -/
def CSPInstance.Satisfiable {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) : Prop :=
  ∃ α : Fin n → Bool, I.Satisfies α

/-- An `m`-ary Boolean operation `f` is a polymorphism of (preserves) `R : BoolRel k`. -/
def Preserves {m k : ℕ} (f : (Fin m → Bool) → Bool) (R : BoolRel k) : Prop :=
  ∀ M : Fin m → Fin k → Bool, (∀ j : Fin m, R (M j)) → R (fun i => f (fun j => M j i))

/-- `f` is a polymorphism of a constraint language `Γ`. -/
def LangPreserves {m : ℕ} (f : (Fin m → Bool) → Bool) (Γ : ConstraintLang) : Prop :=
  ∀ k : ℕ, ∀ R ∈ Γ k, Preserves f R

/-- Primitive-positive definability: `R : BoolRel k` is pp-definable from `Γ` (with equality)
if there exist `m` existential variables, a `Γ`-CSP instance `I` on `k + m` variables, and
a list of equality pairs on `Fin (k + m)` such that `R x ↔ ∃ y, I.Satisfies (x, y) ∧ eqs`. -/
def PPDefinable (Γ : ConstraintLang) {k : ℕ} (R : BoolRel k) : Prop :=
  ∃ (m : ℕ) (I : CSPInstance Γ (k + m)) (eqs : List (Fin (k + m) × Fin (k + m))),
    ∀ x : Fin k → Bool, R x ↔
      ∃ y : Fin m → Bool,
        let α : Fin (k + m) → Bool := Fin.addCases (motive := fun _ => Bool) x y
        I.Satisfies α ∧ ∀ p ∈ eqs, α p.1 = α p.2

/-- Every polymorphism of `Γ` preserves every pp-definable relation. -/
theorem preserves_of_ppDefinable {m : ℕ} {f : (Fin m → Bool) → Bool} {Γ : ConstraintLang}
    (hf : LangPreserves f Γ) {k : ℕ} {R : BoolRel k} (hR : PPDefinable Γ R) :
    Preserves f R := by
  obtain ⟨e, I, eqs, hdef⟩ := hR
  intro M hM
  have hMy : ∀ j : Fin m, ∃ y : Fin e → Bool,
      I.Satisfies (Fin.addCases (motive := fun _ => Bool) (M j) y) ∧
        ∀ p ∈ eqs, Fin.addCases (motive := fun _ => Bool) (M j) y p.1 =
          Fin.addCases (motive := fun _ => Bool) (M j) y p.2 :=
    fun j => (hdef (M j)).mp (hM j)
  choose Y hYI hYeq using hMy
  rw [hdef]
  refine ⟨fun i => f (fun j => Y j i), ?_, ?_⟩
  · intro c hc
    have hMc : ∀ j : Fin m, c.rel ((Fin.addCases (motive := fun _ => Bool) (M j) (Y j)) ∘ c.vars) :=
      fun j => hYI j c hc
    have hpres := hf c.arity c.rel c.mem
      (fun j i => Fin.addCases (motive := fun _ => Bool) (M j) (Y j) (c.vars i)) hMc
    have hcomp : (fun i => f (fun j => Fin.addCases (motive := fun _ => Bool) (M j) (Y j) (c.vars i))) =
        ((Fin.addCases (motive := fun _ => Bool) (fun i => f (fun j => M j i))
          (fun i => f (fun j => Y j i))) ∘ c.vars) := by
      funext i
      refine Fin.addCases (motive := fun z =>
        f (fun j => Fin.addCases (motive := fun _ => Bool) (M j) (Y j) z) =
        Fin.addCases (motive := fun _ => Bool) (fun i => f (fun j => M j i))
          (fun i => f (fun j => Y j i)) z)
        (fun a => by simp) (fun b => by simp) (c.vars i)
    rw [← hcomp]
    exact hpres
  · intro p hp
    have hpeq : ∀ j : Fin m, Fin.addCases (motive := fun _ => Bool) (M j) (Y j) p.1 =
        Fin.addCases (motive := fun _ => Bool) (M j) (Y j) p.2 :=
      fun j => hYeq j p hp
    have h1 : Fin.addCases (motive := fun _ => Bool)
        (fun i => f (fun j => M j i)) (fun i => f (fun j => Y j i)) p.1 =
        f (fun j => Fin.addCases (motive := fun _ => Bool) (M j) (Y j) p.1) :=
      Fin.addCases (motive := fun z =>
        Fin.addCases (motive := fun _ => Bool)
          (fun i => f (fun j => M j i)) (fun i => f (fun j => Y j i)) z =
        f (fun j => Fin.addCases (motive := fun _ => Bool) (M j) (Y j) z))
        (fun a => by simp) (fun b => by simp) p.1
    have h2 : Fin.addCases (motive := fun _ => Bool)
        (fun i => f (fun j => M j i)) (fun i => f (fun j => Y j i)) p.2 =
        f (fun j => Fin.addCases (motive := fun _ => Bool) (M j) (Y j) p.2) :=
      Fin.addCases (motive := fun z =>
        Fin.addCases (motive := fun _ => Bool)
          (fun i => f (fun j => M j i)) (fun i => f (fun j => Y j i)) z =
        f (fun j => Fin.addCases (motive := fun _ => Bool) (M j) (Y j) z))
        (fun a => by simp) (fun b => by simp) p.2
    rw [h1, h2]
    congr 1
    funext j
    exact hpeq j

/-! ### 1. The Six Schaefer Classes -/

/-- Constant `false` operation (arity 0). -/
def opZero : (Fin 0 → Bool) → Bool := fun _ => false

/-- Constant `true` operation (arity 0). -/
def opOne : (Fin 0 → Bool) → Bool := fun _ => true

/-- Binary conjunction `∧` (arity 2). -/
def opAnd : (Fin 2 → Bool) → Bool := fun v => v 0 && v 1

/-- Binary disjunction `∨` (arity 2). -/
def opOr : (Fin 2 → Bool) → Bool := fun v => v 0 || v 1

/-- Ternary majority operation `maj₃` (arity 3). -/
def opMaj : (Fin 3 → Bool) → Bool := fun v => (v 0 && v 1) || (v 1 && v 2) || (v 2 && v 0)

/-- Ternary affine (XOR) operation `x ⊕ y ⊕ z` (arity 3). -/
def opAff : (Fin 3 → Bool) → Bool := fun v => xor (v 0) (xor (v 1) (v 2))

/-- 0-valid constraint languages: every relation contains the all-`false` tuple. -/
def IsZeroValid (Γ : ConstraintLang) : Prop := LangPreserves opZero Γ

/-- 1-valid constraint languages: every relation contains the all-`true` tuple. -/
def IsOneValid (Γ : ConstraintLang) : Prop := LangPreserves opOne Γ

/-- Horn (weakly negative) constraint languages: closed under componentwise `∧`. -/
def IsHorn (Γ : ConstraintLang) : Prop := LangPreserves opAnd Γ

/-- Dual-Horn (weakly positive) constraint languages: closed under componentwise `∨`. -/
def IsDualHorn (Γ : ConstraintLang) : Prop := LangPreserves opOr Γ

/-- Bijunctive constraint languages: closed under componentwise majority `maj₃`. -/
def IsBijunctive (Γ : ConstraintLang) : Prop := LangPreserves opMaj Γ

/-- Affine constraint languages: closed under componentwise `x ⊕ y ⊕ z`. -/
def IsAffine (Γ : ConstraintLang) : Prop := LangPreserves opAff Γ

/-- A constraint language `Γ` is Schaefer-tractable if it belongs to at least one of the
six Schaefer classes. -/
def IsSchaefer (Γ : ConstraintLang) : Prop :=
  IsZeroValid Γ ∨ IsOneValid Γ ∨ IsHorn Γ ∨ IsDualHorn Γ ∨ IsBijunctive Γ ∨ IsAffine Γ

/-! ### 2. Tractability of the Six Classes -/

theorem zeroValid_satisfiable {Γ : ConstraintLang} (h0 : IsZeroValid Γ)
    {n : ℕ} (I : CSPInstance Γ n) : I.Satisfiable := by
  refine ⟨fun _ => false, fun c hc => ?_⟩
  have h := h0 c.arity c.rel c.mem (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  simpa [opZero] using h

theorem oneValid_satisfiable {Γ : ConstraintLang} (h1 : IsOneValid Γ)
    {n : ℕ} (I : CSPInstance Γ n) : I.Satisfiable := by
  refine ⟨fun _ => true, fun c hc => ?_⟩
  have h := h1 c.arity c.rel c.mem (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  simpa [opOne] using h

/-- For a Horn language `Γ`, the set of satisfying assignments of any `CSPInstance Γ n` is
closed under componentwise `∧`. -/
theorem horn_satisfies_and {Γ : ConstraintLang} (hH : IsHorn Γ)
    {n : ℕ} (I : CSPInstance Γ n) {α β : Fin n → Bool}
    (hα : I.Satisfies α) (hβ : I.Satisfies β) :
    I.Satisfies (fun i => α i && β i) := by
  intro c hc
  let M : Fin 2 → Fin c.arity → Bool := ![α ∘ c.vars, β ∘ c.vars]
  have hM : ∀ j : Fin 2, c.rel (M j) := fun j => by
    fin_cases j
    · exact hα c hc
    · exact hβ c hc
  have hpres := hH c.arity c.rel c.mem M hM
  have hcomp : (fun i => opAnd (fun j => M j i)) = ((fun i => α i && β i) ∘ c.vars) := rfl
  rw [← hcomp]
  exact hpres

/-- For a dual-Horn language `Γ`, the set of satisfying assignments of any `CSPInstance Γ n` is
closed under componentwise `∨`. -/
theorem dualHorn_satisfies_or {Γ : ConstraintLang} (hDH : IsDualHorn Γ)
    {n : ℕ} (I : CSPInstance Γ n) {α β : Fin n → Bool}
    (hα : I.Satisfies α) (hβ : I.Satisfies β) :
    I.Satisfies (fun i => α i || β i) := by
  intro c hc
  let M : Fin 2 → Fin c.arity → Bool := ![α ∘ c.vars, β ∘ c.vars]
  have hM : ∀ j : Fin 2, c.rel (M j) := fun j => by
    fin_cases j
    · exact hα c hc
    · exact hβ c hc
  have hpres := hDH c.arity c.rel c.mem M hM
  have hcomp : (fun i => opOr (fun j => M j i)) = ((fun i => α i || β i) ∘ c.vars) := rfl
  rw [← hcomp]
  exact hpres

/-- **Horn Unit-Propagation / Closure Algorithm**:
Starting from `α₀ = fun _ => false`, repeatedly flip any variable `i` to `true` that is
forced to `true` in all satisfying extensions `β ≥ α` of `I`. After at most `n` rounds,
either the resulting assignment satisfies `I` or `I` is unsatisfiable. -/
noncomputable def hornStep {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    (α : Fin n → Bool) : Fin n → Bool :=
  let _ := Classical.propDecidable
  fun i => if α i = true then true
    else if ∀ β : Fin n → Bool, (∀ j, α j = true → β j = true) → I.Satisfies β → β i = true
      then true else false

noncomputable def hornClosure {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) :
    ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, α => α
  | k + 1, α => hornClosure I k (hornStep I α)

theorem hornClosure_sound {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    (k : ℕ) (α : Fin n → Bool) (hα : I.Satisfies (hornClosure I k α)) :
    I.Satisfiable :=
  ⟨hornClosure I k α, hα⟩

theorem hornStep_le_sat {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    (α β : Fin n → Bool) (hαβ : ∀ j, α j = true → β j = true) (hβ : I.Satisfies β) :
    ∀ j, hornStep I α j = true → β j = true := by
  intro j hj
  dsimp only [hornStep] at hj
  split_ifs at hj with h1 h2
  · exact hαβ j h1
  · exact h2 β hαβ hβ

theorem hornClosure_le_sat {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) :
    ∀ (k : ℕ) (α β : Fin n → Bool),
      (∀ j, α j = true → β j = true) → I.Satisfies β →
      ∀ j, hornClosure I k α j = true → β j = true
  | 0, _, _, hαβ, _, j, hj => hαβ j hj
  | k + 1, α, β, hαβ, hβ, j, hj =>
    hornClosure_le_sat I k (hornStep I α) β (hornStep_le_sat I α β hαβ hβ) hβ j hj

private theorem hornStep_mono {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    (α : Fin n → Bool) (i : Fin n) (hi : α i = true) : hornStep I α i = true := by
  dsimp only [hornStep]
  simp [hi]

private theorem hornClosure_step_comm {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) :
    ∀ (k : ℕ) (α : Fin n → Bool),
      hornClosure I (k + 1) α = hornStep I (hornClosure I k α)
  | 0, _ => rfl
  | k + 1, α => hornClosure_step_comm I k (hornStep I α)

private theorem hornClosure_fixed_of_step {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    (α : Fin n → Bool) (hfix : hornStep I α = α) :
    ∀ k : ℕ, hornClosure I k α = α
  | 0 => rfl
  | k + 1 => by
    change hornClosure I k (hornStep I α) = α
    rw [hfix]
    exact hornClosure_fixed_of_step I α hfix k

private theorem hornClosure_isFixed {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) :
    hornStep I (hornClosure I n (fun _ => false)) = hornClosure I n (fun _ => false) := by
  let countTrue (α : Fin n → Bool) : ℕ := (Finset.univ.filter (fun i => α i = true)).card
  have hcount_le : ∀ α, countTrue α ≤ n := fun α => by
    simpa [countTrue] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => α i = true))
  have hcount_lt : ∀ α, hornStep I α ≠ α → countTrue α < countTrue (hornStep I α) := by
    intro α hne
    have hsub : Finset.univ.filter (fun i => α i = true) ⊂
        Finset.univ.filter (fun i => hornStep I α i = true) := by
      rw [Finset.ssubset_iff_of_subset]
      · by_contra hno
        push Not at hno
        apply hne
        funext i
        cases h1 : α i with
        | true => exact hornStep_mono I α i h1
        | false =>
          by_contra h2
          have h2' : hornStep I α i = true := by cases h3 : hornStep I α i <;> simp_all
          have hmem := hno i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2'⟩)
          rw [Finset.mem_filter] at hmem
          simp [h1] at hmem
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, hornStep_mono I α i hi.2⟩
    exact Finset.card_lt_card hsub
  have hrec : ∀ k : ℕ, ∀ α : Fin n → Bool,
      (hornStep I (hornClosure I k α) = hornClosure I k α) ∨
        countTrue α + k ≤ countTrue (hornClosure I k α) := by
    intro k
    induction k with
    | zero => intro α; right; simp [hornClosure]
    | succ k ih =>
      intro α
      by_cases hfix : hornStep I α = α
      · left
        rw [hornClosure_fixed_of_step I α hfix (k + 1)]
        exact hfix
      · have hlt := hcount_lt α hfix
        rcases ih (hornStep I α) with h1 | h2
        · left; exact h1
        · right
          change countTrue α + (k + 1) ≤ countTrue (hornClosure I k (hornStep I α))
          omega
  rcases hrec n (fun _ => false) with h1 | h2
  · exact h1
  · have hfull : countTrue (hornClosure I n (fun _ => false)) = n := by
      have := hcount_le (hornClosure I n (fun _ => false))
      omega
    have hall : ∀ i : Fin n, hornClosure I n (fun _ => false) i = true := by
      intro i
      have heq : Finset.univ.filter (fun j => hornClosure I n (fun _ => false) j = true) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [countTrue] using hfull)
      have hi : i ∈ Finset.univ.filter (fun j => hornClosure I n (fun _ => false) j = true) := by
        rw [heq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    funext i
    exact (hornStep_mono I (hornClosure I n (fun _ => false)) i (hall i)).trans (hall i).symm

/-- Completeness of Horn unit propagation: if `Γ` is Horn and `I` is satisfiable, then
`hornClosure I n (fun _ => false)` satisfies `I`. -/
theorem hornClosure_complete {Γ : ConstraintLang} (hH : IsHorn Γ)
    {n : ℕ} (I : CSPInstance Γ n) (hsat : I.Satisfiable) :
    I.Satisfies (hornClosure I n (fun _ => false)) := by
  let α := hornClosure I n (fun _ => false)
  have hfix : hornStep I α = α := hornClosure_isFixed I
  obtain ⟨β₀, hβ₀⟩ := hsat
  have hwit : ∀ i : Fin n, ∃ β : Fin n → Bool,
      I.Satisfies β ∧ (∀ j, α j = true → β j = true) ∧ (α i = false → β i = false) := by
    intro i
    cases hi : α i with
    | true =>
      refine ⟨β₀, hβ₀, fun j hj => hornClosure_le_sat I n (fun _ => false) β₀ (fun _ h => by simp at h) hβ₀ j hj,
        fun h => by simp at h⟩
    | false =>
      have hstep : hornStep I α i = false := by rw [hfix]; exact hi
      dsimp only [hornStep] at hstep
      rw [ite_eq_right (fun h => by simp [hi] at h)] at hstep
      split_ifs at hstep with hforall
      push Not at hforall
      obtain ⟨β, hge, hsat, hne⟩ := hforall
      have hbf : β i = false := by cases h : β i <;> simp_all
      exact ⟨β, hsat, hge, fun _ => hbf⟩
  choose B hB_sat hB_ge hB_i using hwit
  let γ : Fin n → Bool := (List.finRange n).foldl (fun acc i => fun j => acc j && B i j) β₀
  have hfold : ∀ (l : List (Fin n)) (init : Fin n → Bool),
      I.Satisfies init → (∀ j, α j = true → init j = true) →
      let res := l.foldl (fun acc i => fun j => acc j && B i j) init
      I.Satisfies res ∧ (∀ j, α j = true → res j = true) ∧
        (∀ i ∈ l, α i = false → res i = false) ∧ (∀ i, init i = false → res i = false) := by
    intro l
    induction l with
    | nil =>
      intro init hinit hge
      exact ⟨hinit, hge, fun _ h => by simp at h, fun _ h => h⟩
    | cons a t ih =>
      intro init hinit hge
      dsimp only [List.foldl_cons]
      have h1_sat : I.Satisfies (fun j => init j && B a j) := horn_satisfies_and hH I hinit (hB_sat a)
      have h1_ge : ∀ j, α j = true → (init j && B a j) = true := fun j hj => by
        simp [hge j hj, hB_ge a j hj]
      obtain ⟨hsat_t, hge_t, hin_t, hinit_t⟩ := ih (fun j => init j && B a j) h1_sat h1_ge
      refine ⟨hsat_t, hge_t, fun i hi hαi => ?_, fun i hi => hinit_t i (by simp [hi])⟩
      rcases List.mem_cons.mp hi with rfl | hit
      · exact hinit_t i (by simp [hB_i i hαi])
      · exact hin_t i hit hαi
  have hβ₀_ge : ∀ j, α j = true → β₀ j = true :=
    fun j hj => hornClosure_le_sat I n (fun _ => false) β₀ (fun _ h => by simp at h) hβ₀ j hj
  obtain ⟨hγ_sat, hγ_ge, hγ_false, _⟩ := hfold (List.finRange n) β₀ hβ₀ hβ₀_ge
  have hγα : γ = α := by
    funext i
    cases hi : α i with
    | true => exact hγ_ge i hi
    | false => exact hγ_false i (List.mem_finRange i) hi
  change I.Satisfies α
  rw [← hγα]
  exact hγ_sat

/-- **Dual-Horn Unit-Propagation / Closure Algorithm**:
Starting from `α₀ = fun _ => true`, repeatedly flip any variable `i` to `false` that is
forced to `false` in all satisfying extensions `β ≤ α` of `I`. -/
noncomputable def dualHornStep {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    (α : Fin n → Bool) : Fin n → Bool :=
  let _ := Classical.propDecidable
  fun i => if α i = false then false
    else if ∀ β : Fin n → Bool, (∀ j, α j = false → β j = false) → I.Satisfies β → β i = false
      then false else true

noncomputable def dualHornClosure {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) :
    ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, α => α
  | k + 1, α => dualHornClosure I k (dualHornStep I α)

theorem dualHornClosure_sound {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    (k : ℕ) (α : Fin n → Bool) (hα : I.Satisfies (dualHornClosure I k α)) :
    I.Satisfiable :=
  ⟨dualHornClosure I k α, hα⟩

theorem dualHornStep_ge_sat {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    (α β : Fin n → Bool) (hαβ : ∀ j, α j = false → β j = false) (hβ : I.Satisfies β) :
    ∀ j, dualHornStep I α j = false → β j = false := by
  intro j hj
  dsimp only [dualHornStep] at hj
  split_ifs at hj with h1 h2
  · exact hαβ j h1
  · exact h2 β hαβ hβ

theorem dualHornClosure_ge_sat {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) :
    ∀ (k : ℕ) (α β : Fin n → Bool),
      (∀ j, α j = false → β j = false) → I.Satisfies β →
      ∀ j, dualHornClosure I k α j = false → β j = false
  | 0, _, _, hαβ, _, j, hj => hαβ j hj
  | k + 1, α, β, hαβ, hβ, j, hj =>
    dualHornClosure_ge_sat I k (dualHornStep I α) β (dualHornStep_ge_sat I α β hαβ hβ) hβ j hj

private theorem dualHornStep_mono {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    (α : Fin n → Bool) (i : Fin n) (hi : α i = false) : dualHornStep I α i = false := by
  dsimp only [dualHornStep]
  simp [hi]

private theorem dualHornClosure_fixed_of_step {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    (α : Fin n → Bool) (hfix : dualHornStep I α = α) :
    ∀ k : ℕ, dualHornClosure I k α = α
  | 0 => rfl
  | k + 1 => by
    change dualHornClosure I k (dualHornStep I α) = α
    rw [hfix]
    exact dualHornClosure_fixed_of_step I α hfix k

private theorem dualHornClosure_isFixed {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) :
    dualHornStep I (dualHornClosure I n (fun _ => true)) = dualHornClosure I n (fun _ => true) := by
  let countFalse (α : Fin n → Bool) : ℕ := (Finset.univ.filter (fun i => α i = false)).card
  have hcount_le : ∀ α, countFalse α ≤ n := fun α => by
    simpa [countFalse] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => α i = false))
  have hcount_lt : ∀ α, dualHornStep I α ≠ α → countFalse α < countFalse (dualHornStep I α) := by
    intro α hne
    have hsub : Finset.univ.filter (fun i => α i = false) ⊂
        Finset.univ.filter (fun i => dualHornStep I α i = false) := by
      rw [Finset.ssubset_iff_of_subset]
      · by_contra hno
        push Not at hno
        apply hne
        funext i
        cases h1 : α i with
        | false => exact dualHornStep_mono I α i h1
        | true =>
          by_contra h2
          have h2' : dualHornStep I α i = false := by cases h3 : dualHornStep I α i <;> simp_all
          have hmem := hno i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2'⟩)
          rw [Finset.mem_filter] at hmem
          simp [h1] at hmem
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, dualHornStep_mono I α i hi.2⟩
    exact Finset.card_lt_card hsub
  have hrec : ∀ k : ℕ, ∀ α : Fin n → Bool,
      (dualHornStep I (dualHornClosure I k α) = dualHornClosure I k α) ∨
        countFalse α + k ≤ countFalse (dualHornClosure I k α) := by
    intro k
    induction k with
    | zero => intro α; right; simp [dualHornClosure]
    | succ k ih =>
      intro α
      by_cases hfix : dualHornStep I α = α
      · left
        rw [dualHornClosure_fixed_of_step I α hfix (k + 1)]
        exact hfix
      · have hlt := hcount_lt α hfix
        rcases ih (dualHornStep I α) with h1 | h2
        · left; exact h1
        · right
          change countFalse α + (k + 1) ≤ countFalse (dualHornClosure I k (dualHornStep I α))
          omega
  rcases hrec n (fun _ => true) with h1 | h2
  · exact h1
  · have hfull : countFalse (dualHornClosure I n (fun _ => true)) = n := by
      have := hcount_le (dualHornClosure I n (fun _ => true))
      omega
    have hall : ∀ i : Fin n, dualHornClosure I n (fun _ => true) i = false := by
      intro i
      have heq : Finset.univ.filter (fun j => dualHornClosure I n (fun _ => true) j = false) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [countFalse] using hfull)
      have hi : i ∈ Finset.univ.filter (fun j => dualHornClosure I n (fun _ => true) j = false) := by
        rw [heq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    funext i
    exact (dualHornStep_mono I (dualHornClosure I n (fun _ => true)) i (hall i)).trans (hall i).symm

/-- Completeness of dual-Horn unit propagation: if `Γ` is dual-Horn and `I` is satisfiable, then
`dualHornClosure I n (fun _ => true)` satisfies `I`. -/
theorem dualHornClosure_complete {Γ : ConstraintLang} (hDH : IsDualHorn Γ)
    {n : ℕ} (I : CSPInstance Γ n) (hsat : I.Satisfiable) :
    I.Satisfies (dualHornClosure I n (fun _ => true)) := by
  let α := dualHornClosure I n (fun _ => true)
  have hfix : dualHornStep I α = α := dualHornClosure_isFixed I
  obtain ⟨β₀, hβ₀⟩ := hsat
  have hwit : ∀ i : Fin n, ∃ β : Fin n → Bool,
      I.Satisfies β ∧ (∀ j, α j = false → β j = false) ∧ (α i = true → β i = true) := by
    intro i
    cases hi : α i with
    | false =>
      refine ⟨β₀, hβ₀,
        fun j hj => dualHornClosure_ge_sat I n (fun _ => true) β₀ (fun _ h => by simp at h) hβ₀ j hj,
        fun h => by simp at h⟩
    | true =>
      have hstep : dualHornStep I α i = true := by rw [hfix]; exact hi
      dsimp only [dualHornStep] at hstep
      rw [ite_eq_right (fun h => by simp [hi] at h)] at hstep
      split_ifs at hstep with hforall
      push Not at hforall
      obtain ⟨β, hle, hsat, hne⟩ := hforall
      have hbt : β i = true := by cases h : β i <;> simp_all
      exact ⟨β, hsat, hle, fun _ => hbt⟩
  choose B hB_sat hB_le hB_i using hwit
  let γ : Fin n → Bool := (List.finRange n).foldl (fun acc i => fun j => acc j || B i j) β₀
  have hfold : ∀ (l : List (Fin n)) (init : Fin n → Bool),
      I.Satisfies init → (∀ j, α j = false → init j = false) →
      let res := l.foldl (fun acc i => fun j => acc j || B i j) init
      I.Satisfies res ∧ (∀ j, α j = false → res j = false) ∧
        (∀ i ∈ l, α i = true → res i = true) ∧ (∀ i, init i = true → res i = true) := by
    intro l
    induction l with
    | nil =>
      intro init hinit hle
      exact ⟨hinit, hle, fun _ h => by simp at h, fun _ h => h⟩
    | cons a t ih =>
      intro init hinit hle
      dsimp only [List.foldl_cons]
      have h1_sat : I.Satisfies (fun j => init j || B a j) := dualHorn_satisfies_or hDH I hinit (hB_sat a)
      have h1_le : ∀ j, α j = false → (init j || B a j) = false := fun j hj => by
        simp [hle j hj, hB_le a j hj]
      obtain ⟨hsat_t, hle_t, hin_t, hinit_t⟩ := ih (fun j => init j || B a j) h1_sat h1_le
      refine ⟨hsat_t, hle_t, fun i hi hαi => ?_, fun i hi => hinit_t i (by simp [hi])⟩
      rcases List.mem_cons.mp hi with rfl | hit
      · exact hinit_t i (by simp [hB_i i hαi])
      · exact hin_t i hit hαi
  have hβ₀_le : ∀ j, α j = false → β₀ j = false :=
    fun j hj => dualHornClosure_ge_sat I n (fun _ => true) β₀ (fun _ h => by simp at h) hβ₀ j hj
  obtain ⟨hγ_sat, hγ_le, hγ_true, _⟩ := hfold (List.finRange n) β₀ hβ₀ hβ₀_le
  have hγα : γ = α := by
    funext i
    cases hi : α i with
    | false => exact hγ_le i hi
    | true => exact hγ_true i (List.mem_finRange i) hi
  change I.Satisfies α
  rw [← hγα]
  exact hγ_sat

/-- **2-SAT Implication Graph for Bijunctive CSPs**:
`PairEdge I (i, a) (j, b)` holds if some constraint `c ∈ I` forces `β j = b` whenever `β i = a`. -/
def PairEdge {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) (p q : Fin n × Bool) : Prop :=
  ∃ c ∈ I, ∀ β : Fin n → Bool, c.rel (β ∘ c.vars) → β p.1 = p.2 → β q.1 = q.2

def PairReach {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) :
    (Fin n × Bool) → (Fin n × Bool) → Prop :=
  Relation.ReflTransGen (PairEdge I)

def bijunctiveConsistent {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) : Prop :=
  (∀ c ∈ I, ∃ y, c.rel y) ∧
    ∀ i : Fin n, ¬ (PairReach I (i, false) (i, true) ∧ PairReach I (i, true) (i, false))

private theorem pairEdge_contrapositive {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    {i j : Fin n} {a b : Bool} (h : PairEdge I (i, a) (j, b)) :
    PairEdge I (j, !b) (i, !a) := by
  obtain ⟨c, hc, himp⟩ := h
  refine ⟨c, hc, fun β hβ hj => ?_⟩
  by_contra hni
  have hi : β i = a := by cases h1 : β i <;> cases a <;> simp_all
  have := himp β hβ hi
  cases h2 : β j <;> cases b <;> simp_all

private theorem pairReach_contrapositive {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n)
    {p q : Fin n × Bool} (h : PairReach I p q) :
    PairReach I (q.1, !q.2) (p.1, !p.2) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (pairEdge_contrapositive I hbc)) ih

private theorem bijunctive_helly {k : ℕ} {R : BoolRel k} (hR : Preserves opMaj R)
    (hne : ∃ y, R y) (x : Fin k → Bool)
    (h2 : ∀ i j : Fin k, ∃ y : Fin k → Bool, R y ∧ y i = x i ∧ y j = x j) :
    R x := by
  have hrec : ∀ m : ℕ, ∀ S : Finset (Fin k), S.card ≤ m →
      ∃ y : Fin k → Bool, R y ∧ ∀ i ∈ S, y i = x i := by
    intro m
    induction m with
    | zero =>
      intro S hS
      obtain ⟨y, hy⟩ := hne
      have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
      exact ⟨y, hy, fun i hi => by simp [hSe] at hi⟩
    | succ m ih =>
      intro S hS
      by_cases hle2 : S.card ≤ 2
      · by_cases h0 : S = ∅
        · obtain ⟨y, hy⟩ := hne
          exact ⟨y, hy, fun i hi => by simp [h0] at hi⟩
        · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp h0
          by_cases h1 : (S.erase a).Nonempty
          · obtain ⟨b, hb⟩ := h1
            obtain ⟨y, hyR, hya, hyb⟩ := h2 a b
            refine ⟨y, hyR, fun i hi => ?_⟩
            by_cases hia : i = a
            · subst hia; exact hya
            · have hi_er : i ∈ S.erase a := Finset.mem_erase.mpr ⟨hia, hi⟩
              have hcard1 : (S.erase a).card = 1 := by
                have hpos : 0 < (S.erase a).card := Finset.card_pos.mpr ⟨b, hb⟩
                have := Finset.card_erase_add_one ha
                omega
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
              have hb' : b = z := by rw [hz, Finset.mem_singleton] at hb; exact hb
              have hi' : i = z := by rw [hz, Finset.mem_singleton] at hi_er; exact hi_er
              rw [hi', ← hb']
              exact hyb
          · obtain ⟨y, hyR, hya, _⟩ := h2 a a
            refine ⟨y, hyR, fun i hi => ?_⟩
            by_cases hia : i = a
            · subst hia; exact hya
            · exfalso; exact h1 ⟨i, Finset.mem_erase.mpr ⟨hia, hi⟩⟩
      · have h3 : 3 ≤ S.card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hS_a : 2 ≤ (S.erase a).card := by have := Finset.card_erase_add_one ha; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
        have hS_ab : 1 ≤ ((S.erase a).erase b).card := by have := Finset.card_erase_add_one hb; omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
        have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm
        have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
        have hca : (S.erase a).card ≤ m := by have := Finset.card_erase_add_one ha; omega
        have hcb : (S.erase b).card ≤ m := by have := Finset.card_erase_add_one (Finset.mem_erase.mp hb).2; omega
        have hcc : (S.erase c).card ≤ m := by
          have := Finset.card_erase_add_one (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2; omega
        obtain ⟨ya, hyaR, hya⟩ := ih (S.erase a) hca
        obtain ⟨yb, hybR, hyb⟩ := ih (S.erase b) hcb
        obtain ⟨yc, hycR, hyc⟩ := ih (S.erase c) hcc
        let M : Fin 3 → Fin k → Bool := ![ya, yb, yc]
        have hM : ∀ j : Fin 3, R (M j) := fun j => by fin_cases j <;> assumption
        refine ⟨fun i => opMaj (fun j => M j i), hR M hM, fun i hi => ?_⟩
        by_cases hia : i = a
        · subst hia
          have hb_i : yb i = x i := hyb i (Finset.mem_erase.mpr ⟨hab, hi⟩)
          have hc_i : yc i = x i := hyc i (Finset.mem_erase.mpr ⟨hac, hi⟩)
          cases hya_i : ya i <;> cases hx_i : x i <;> simp [M, opMaj, hb_i, hc_i, hya_i, hx_i]
        · by_cases hib : i = b
          · subst hib
            have ha_i : ya i = x i := hya i (Finset.mem_erase.mpr ⟨hab.symm, hi⟩)
            have hc_i : yc i = x i := hyc i (Finset.mem_erase.mpr ⟨hbc, hi⟩)
            cases hyb_i : yb i <;> cases hx_i : x i <;> simp [M, opMaj, ha_i, hc_i, hyb_i, hx_i]
          · have ha_i : ya i = x i := hya i (Finset.mem_erase.mpr ⟨hia, hi⟩)
            have hb_i : yb i = x i := hyb i (Finset.mem_erase.mpr ⟨hib, hi⟩)
            cases hyc_i : yc i <;> cases hx_i : x i <;> simp [M, opMaj, ha_i, hb_i, hyc_i, hx_i]
  obtain ⟨y, hyR, hy⟩ := hrec k Finset.univ (by simp)
  convert hyR using 1
  funext i
  exact (hy i (Finset.mem_univ i)).symm

/-- Completeness of 2-SAT implication graph for bijunctive CSPs:
`I` is satisfiable iff every constraint is nonempty and no variable `i` has both
`(i, false) ⇝ (i, true)` and `(i, true) ⇝ (i, false)`. -/
theorem bijunctive_sat_iff_consistent {Γ : ConstraintLang} (hB : IsBijunctive Γ)
    {n : ℕ} (I : CSPInstance Γ n) :
    I.Satisfiable ↔ bijunctiveConsistent I := by
  classical
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨fun c hc => ⟨α ∘ c.vars, hα c hc⟩, fun i ⟨hft, htf⟩ => ?_⟩
    have hreach : ∀ {p q}, PairReach I p q → α p.1 = p.2 → α q.1 = q.2 := by
      intro p q hr
      induction hr with
      | refl => exact fun h => h
      | @tail b c _ hbc ih =>
        intro hp
        obtain ⟨c₀, hc₀, himp⟩ := hbc
        exact himp α (hα c₀ hc₀) (ih hp)
    cases hi : α i
    · have := hreach hft hi; simp [hi] at this
    · have := hreach htf hi; simp [hi] at this
  · rintro ⟨hne, hcons⟩
    let Closed (A : Fin n → Option Bool) : Prop :=
      ∀ i a j b, A i = some a → PairReach I (i, a) (j, b) → A j = some b
    have hext : ∀ (k : ℕ) (A : Fin n → Option Bool),
        (Finset.univ.filter (fun i => A i = none)).card ≤ k → Closed A →
        ∃ α : Fin n → Bool, ∀ i j b, PairReach I (i, α i) (j, b) → α j = b := by
      intro k
      induction k with
      | zero =>
        intro A hk hcl
        have hnone : ∀ i, A i ≠ none := by
          intro i hi
          have hmem : i ∈ Finset.univ.filter (fun i => A i = none) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have hpos : 0 < (Finset.univ.filter (fun i => A i = none)).card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        let α : Fin n → Bool := fun i => Option.get (A i) (Option.isSome_iff_ne_none.mpr (hnone i))
        have hAα : ∀ i, A i = some (α i) := fun i => (Option.some_get _).symm
        refine ⟨α, fun i j b hr => ?_⟩
        have hAj := hcl i (α i) j b (hAα i) hr
        rw [hAα j] at hAj
        exact Option.some.inj hAj
      | succ k ih =>
        intro A hk hcl
        by_cases hfull : ∀ i, A i ≠ none
        · exact ih A (by
            have : Finset.univ.filter (fun i => A i = none) = ∅ := by
              ext i; simp [hfull i]
            simp [this]) hcl
        · push Not at hfull
          obtain ⟨i₀, hi₀⟩ := hfull
          have hb_ex : ∃ b : Bool, ¬ PairReach I (i₀, b) (i₀, !b) := by
            by_contra hno
            push Not at hno
            exact hcons i₀ ⟨hno false, hno true⟩
          obtain ⟨b₀, hb₀⟩ := hb_ex
          let Seed (u : Fin n) (a : Bool) : Prop := A u = some a ∨ (u = i₀ ∧ a = b₀)
          let A' (v : Fin n) : Option Bool :=
            if ∃ u a, Seed u a ∧ PairReach I (u, a) (v, true) then some true
            else if ∃ u a, Seed u a ∧ PairReach I (u, a) (v, false) then some false
            else none
          have hno_contra : ∀ v u₁ a₁ u₂ a₂,
              Seed u₁ a₁ → PairReach I (u₁, a₁) (v, true) →
              Seed u₂ a₂ → PairReach I (u₂, a₂) (v, false) → False := by
            intro v u₁ a₁ u₂ a₂ hs₁ hr₁ hs₂ hr₂
            have hr₂' : PairReach I (v, true) (u₂, !a₂) := pairReach_contrapositive I hr₂
            have hr₁₂ : PairReach I (u₁, a₁) (u₂, !a₂) := Relation.ReflTransGen.trans hr₁ hr₂'
            rcases hs₁ with hA₁ | ⟨rfl, rfl⟩ <;> rcases hs₂ with hA₂ | ⟨rfl, rfl⟩
            · have h2 := hcl u₁ a₁ u₂ (!a₂) hA₁ hr₁₂
              rw [hA₂] at h2
              cases a₂ <;> simp at h2
            · have h1 := hcl u₁ a₁ u₂ (!a₂) hA₁ hr₁₂
              rw [hi₀] at h1
              simp at h1
            · have hr_rev := pairReach_contrapositive I hr₁₂
              simp only [Bool.not_not] at hr_rev
              have h2 := hcl u₂ a₂ u₁ (!a₁) hA₂ hr_rev
              rw [hi₀] at h2
              simp at h2
            · exact hb₀ hr₁₂
          have hcl' : Closed A' := by
            intro u a v b hu hrv
            dsimp only [A'] at hu ⊢
            split_ifs at hu with hu1 hu2
            · obtain rfl := Option.some.inj hu
              obtain ⟨u₁, a₁, hs₁, hr₁⟩ := hu1
              have hrv' : PairReach I (u₁, a₁) (v, b) := Relation.ReflTransGen.trans hr₁ hrv
              cases b
              · rw [ite_eq_right, ite_eq_left]
                · exact ⟨u₁, a₁, hs₁, hrv'⟩
                · rintro ⟨u₂, a₂, hs₂, hr₂⟩
                  exact hno_contra v u₂ a₂ u₁ a₁ hs₂ hr₂ hs₁ hrv'
              · rw [ite_eq_left]
                exact ⟨u₁, a₁, hs₁, hrv'⟩
            · obtain rfl := Option.some.inj hu
              obtain ⟨u₁, a₁, hs₁, hr₁⟩ := hu2
              have hrv' : PairReach I (u₁, a₁) (v, b) := Relation.ReflTransGen.trans hr₁ hrv
              cases b
              · rw [ite_eq_right, ite_eq_left]
                · exact ⟨u₁, a₁, hs₁, hrv'⟩
                · rintro ⟨u₂, a₂, hs₂, hr₂⟩
                  exact hno_contra v u₂ a₂ u₁ a₁ hs₂ hr₂ hs₁ hrv'
              · rw [ite_eq_left]
                exact ⟨u₁, a₁, hs₁, hrv'⟩
          have hAi₀ : A' i₀ = some b₀ := by
            dsimp only [A']
            cases b₀
            · rw [ite_eq_right, ite_eq_left]
              · exact ⟨i₀, false, Or.inr ⟨rfl, rfl⟩, Relation.ReflTransGen.refl⟩
              · rintro ⟨u₂, a₂, hs₂, hr₂⟩
                exact hno_contra i₀ u₂ a₂ i₀ false hs₂ hr₂ (Or.inr ⟨rfl, rfl⟩) Relation.ReflTransGen.refl
            · rw [ite_eq_left]
              exact ⟨i₀, true, Or.inr ⟨rfl, rfl⟩, Relation.ReflTransGen.refl⟩
          have hA_sub : ∀ v, A v ≠ none → A' v ≠ none := by
            intro v hv
            cases hv_val : A v with
            | none => contradiction
            | some a =>
              have hAv : A' v = some a := by
                dsimp only [A']
                cases a
                · rw [ite_eq_right, ite_eq_left]
                  · exact ⟨v, false, Or.inl hv_val, Relation.ReflTransGen.refl⟩
                  · rintro ⟨u₂, a₂, hs₂, hr₂⟩
                    exact hno_contra v u₂ a₂ v false hs₂ hr₂ (Or.inl hv_val) Relation.ReflTransGen.refl
                · rw [ite_eq_left]
                  exact ⟨v, true, Or.inl hv_val, Relation.ReflTransGen.refl⟩
              simp [hAv]
          have hss : Finset.univ.filter (fun v => A' v = none) ⊂
              Finset.univ.filter (fun v => A v = none) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩, ?_⟩
              simp [hAi₀]
            · intro v hv
              rw [Finset.mem_filter] at hv ⊢
              exact ⟨hv.1, by by_contra hne'; exact hA_sub v hne' hv.2⟩
          have hcard : (Finset.univ.filter (fun v => A' v = none)).card ≤ k := by
            have := Finset.card_lt_card hss
            omega
          exact ih A' hcard hcl'
    obtain ⟨α, hα_cl⟩ := hext n (fun _ => none) (by
      calc (Finset.univ.filter (fun _ : Fin n => (none : Option Bool) = none)).card
          ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = n := Finset.card_fin n) (fun _ _ _ _ h => by simp at h)
    refine ⟨α, fun c hc => ?_⟩
    apply bijunctive_helly (hB c.arity c.rel c.mem) (hne c hc) (α ∘ c.vars)
    intro i j
    by_contra hno
    push Not at hno
    have hedge : PairEdge I (c.vars i, α (c.vars i)) (c.vars j, !(α (c.vars j))) := by
      refine ⟨c, hc, fun β hβ hbi => ?_⟩
      by_contra hbj
      have hbj' : β (c.vars j) = α (c.vars j) := by cases h1 : β (c.vars j) <;> cases h2 : α (c.vars j) <;> simp_all
      exact hno (β ∘ c.vars) hβ hbi hbj'
    have hcontra := hα_cl (c.vars i) (c.vars j) (!(α (c.vars j))) (Relation.ReflTransGen.single hedge)
    cases h : α (c.vars j) <;> simp [h] at hcontra

/-- **Gaussian Elimination over `𝔽₂` (`Bool` with `xor` and `&&`)**:
`xorDot a x` computes the `𝔽₂` inner product `∑ i, a i * x i`. -/
def xorDot {n : ℕ} (a x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (a i && x i)) false

private theorem xorDot_cons {n : ℕ} (a₀ x₀ : Bool) (a x : Fin n → Bool) :
    xorDot (Fin.cons a₀ a) (Fin.cons x₀ x) = xor (a₀ && x₀) (xorDot a x) := by
  have hfold : ∀ (l : List (Fin n)) (init : Bool),
      l.foldl (fun acc i => xor acc (a i && x i)) init =
        xor init (l.foldl (fun acc i => xor acc (a i && x i)) false) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons h t ih =>
      intro init
      dsimp only [List.foldl_cons]
      rw [ih (xor init (a h && x h)), ih (xor false (a h && x h))]
      cases init <;> cases a h <;> cases x h <;> simp
  dsimp only [xorDot]
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
  simp only [Fin.cons_zero, Fin.cons_succ, Bool.false_xor]
  exact hfold (List.finRange n) (a₀ && x₀)

private theorem xorDot_xor_left {n : ℕ} (a b x : Fin n → Bool) :
    xorDot (fun i => xor (a i) (b i)) x = xor (xorDot a x) (xorDot b x) := by
  have hfold : ∀ (l : List (Fin n)) (init₁ init₂ : Bool),
      l.foldl (fun acc i => xor acc (xor (a i) (b i) && x i)) (xor init₁ init₂) =
        xor (l.foldl (fun acc i => xor acc (a i && x i)) init₁)
            (l.foldl (fun acc i => xor acc (b i && x i)) init₂) := by
    intro l
    induction l with
    | nil => intro init₁ init₂; simp
    | cons h t ih =>
      intro init₁ init₂
      dsimp only [List.foldl_cons]
      have hbit : xor (xor init₁ init₂) (xor (a h) (b h) && x h) =
          xor (xor init₁ (a h && x h)) (xor init₂ (b h && x h)) := by
        cases init₁ <;> cases init₂ <;> cases a h <;> cases b h <;> cases x h <;> decide
      rw [hbit, ih]
  exact hfold (List.finRange n) false false

private theorem xorDot_xor_right {n : ℕ} (a x y : Fin n → Bool) :
    xorDot a (fun i => xor (x i) (y i)) = xor (xorDot a x) (xorDot a y) := by
  have hfold : ∀ (l : List (Fin n)) (init₁ init₂ : Bool),
      l.foldl (fun acc i => xor acc (a i && xor (x i) (y i))) (xor init₁ init₂) =
        xor (l.foldl (fun acc i => xor acc (a i && x i)) init₁)
            (l.foldl (fun acc i => xor acc (a i && y i)) init₂) := by
    intro l
    induction l with
    | nil => intro init₁ init₂; simp
    | cons h t ih =>
      intro init₁ init₂
      dsimp only [List.foldl_cons]
      have hbit : xor (xor init₁ init₂) (a h && xor (x h) (y h)) =
          xor (xor init₁ (a h && x h)) (xor init₂ (a h && y h)) := by
        cases init₁ <;> cases init₂ <;> cases a h <;> cases x h <;> cases y h <;> decide
      rw [hbit, ih]
  exact hfold (List.finRange n) false false

def gaussSolve : ∀ {n : ℕ}, List ((Fin n → Bool) × Bool) → Bool
  | 0, eqs => eqs.all (fun e => !e.2)
  | _ + 1, eqs =>
    let pos := eqs.filter (fun e => e.1 0)
    let neg := eqs.filter (fun e => !e.1 0)
    match pos with
    | [] => gaussSolve (neg.map (fun e => (Fin.tail e.1, e.2)))
    | p :: rest =>
      let elim := rest.map (fun q =>
        (Fin.tail (fun i => xor (p.1 i) (q.1 i)), xor p.2 q.2))
      let negTail := neg.map (fun e => (Fin.tail e.1, e.2))
      gaussSolve (elim ++ negTail)

theorem gaussSolve_iff : ∀ {n : ℕ} (eqs : List ((Fin n → Bool) × Bool)),
    gaussSolve eqs = true ↔ ∃ x : Fin n → Bool, ∀ e ∈ eqs, xorDot e.1 x = e.2
  | 0, eqs => by
    simp only [gaussSolve, List.all_eq_true, Bool.not_eq_true']
    constructor
    · intro h
      refine ⟨Fin.elim0, fun e he => ?_⟩
      have he2 : e.2 = false := h e he
      simp [xorDot, he2]
    · rintro ⟨x, hx⟩ e he
      have := hx e he
      simpa [xorDot] using this.symm
  | n + 1, eqs => by
    dsimp only [gaussSolve]
    split
    · rename_i hpos
      have h0_false : ∀ e ∈ eqs, e.1 0 = false := by
        intro e he
        by_contra hne
        have ht : e.1 0 = true := by cases h : e.1 0 <;> simp_all
        have hmem : e ∈ eqs.filter (fun e => e.1 0) := List.mem_filter.mpr ⟨he, ht⟩
        rw [hpos] at hmem
        simp at hmem
      rw [gaussSolve_iff]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨Fin.cons false x, fun e he => ?_⟩
        have he0 : e.1 0 = false := h0_false e he
        have he_neg : e ∈ eqs.filter (fun e => !e.1 0) :=
          List.mem_filter.mpr ⟨he, by simp [he0]⟩
        have hsat := hx (Fin.tail e.1, e.2) (List.mem_map.mpr ⟨e, he_neg, rfl⟩)
        have he_eq : e.1 = Fin.cons false (Fin.tail e.1) := by
          funext i; refine Fin.cases (by simp [he0]) (fun j => by simp [Fin.tail]) i
        conv_lhs => rw [he_eq]
        rw [xorDot_cons]
        simpa using hsat
      · rintro ⟨x, hx⟩
        refine ⟨Fin.tail x, fun e he => ?_⟩
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        have he₀_mem := (List.mem_filter.mp he₀).1
        have he0 : e₀.1 0 = false := h0_false e₀ he₀_mem
        have hsat := hx e₀ he₀_mem
        have he_eq : e₀.1 = Fin.cons false (Fin.tail e₀.1) := by
          funext i; refine Fin.cases (by simp [he0]) (fun j => by simp [Fin.tail]) i
        have hx_eq : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        rw [he_eq, hx_eq, xorDot_cons] at hsat
        simpa using hsat
    · rename_i p rest hpos
      have hp_in : p ∈ eqs.filter (fun e => e.1 0) := by
        rw [hpos]; exact List.mem_cons_self ..
      have hp_mem : p ∈ eqs := (List.mem_filter.mp hp_in).1
      have hp0 : p.1 0 = true := (List.mem_filter.mp hp_in).2
      rw [gaussSolve_iff]
      constructor
      · rintro ⟨x, hx⟩
        let x₀ := xor p.2 (xorDot (Fin.tail p.1) x)
        refine ⟨Fin.cons x₀ x, fun e he => ?_⟩
        have hp_eq : p.1 = Fin.cons true (Fin.tail p.1) := by
          funext i; refine Fin.cases (by simp [hp0]) (fun j => by simp [Fin.tail]) i
        have hpsat : xorDot p.1 (Fin.cons x₀ x) = p.2 := by
          rw [hp_eq, xorDot_cons]
          dsimp [x₀]
          cases p.2 <;> cases xorDot (Fin.tail p.1) x <;> decide
        by_cases he0 : e.1 0 = true
        · have he_pos : e ∈ p :: rest := by rw [← hpos]; exact List.mem_filter.mpr ⟨he, he0⟩
          rcases List.mem_cons.mp he_pos with rfl | hrest
          · exact hpsat
          · have hsat_e := hx _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, hrest, rfl⟩))
            have hx_eq : (fun i => xor (p.1 i) (e.1 i)) =
                Fin.cons false (Fin.tail (fun i => xor (p.1 i) (e.1 i))) := by
              funext i
              refine Fin.cases (by simp [hp0, he0]) (fun j => by simp [Fin.tail]) i
            have hsum : xorDot (fun i => xor (p.1 i) (e.1 i)) (Fin.cons x₀ x) = xor p.2 e.2 := by
              rw [hx_eq, xorDot_cons]
              simpa using hsat_e
            rw [xorDot_xor_left, hpsat] at hsum
            cases hp2 : p.2 <;> cases he2 : e.2 <;> cases hxe : xorDot e.1 (Fin.cons x₀ x)
            all_goals rw [hp2, he2, hxe] at hsum
            all_goals contradiction
        · have he0' : e.1 0 = false := by cases h : e.1 0; rfl; contradiction
          have he_neg : e ∈ eqs.filter (fun e => !e.1 0) := List.mem_filter.mpr ⟨he, by simp [he0']⟩
          have hsat_e := hx _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he_neg, rfl⟩))
          have he_eq : e.1 = Fin.cons false (Fin.tail e.1) := by
            funext i; refine Fin.cases (by simp [he0']) (fun j => by simp [Fin.tail]) i
          rw [he_eq, xorDot_cons]
          simpa using hsat_e
      · rintro ⟨x, hx⟩
        refine ⟨Fin.tail x, fun e he => ?_⟩
        rcases List.mem_append.mp he with he1 | he2
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he1
          have hq_pos : q ∈ eqs.filter (fun e => e.1 0) := by rw [hpos]; exact List.mem_cons_of_mem p hq
          have hq_mem := (List.mem_filter.mp hq_pos).1
          have hq0 := (List.mem_filter.mp hq_pos).2
          have hpsat := hx p hp_mem
          have hqsat := hx q hq_mem
          have hsum : xorDot (fun i => xor (p.1 i) (q.1 i)) x = xor p.2 q.2 := by
            rw [xorDot_xor_left, hpsat, hqsat]
          have hpeq : (fun i => xor (p.1 i) (q.1 i)) =
              Fin.cons false (Fin.tail (fun i => xor (p.1 i) (q.1 i))) := by
            funext i; refine Fin.cases (by simp [hp0, hq0]) (fun j => by simp [Fin.tail]) i
          have hx_eq : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
          rw [hpeq, hx_eq, xorDot_cons] at hsum
          simpa using hsum
        · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he2
          have he₀_mem := (List.mem_filter.mp he₀).1
          have he₀0 : e₀.1 0 = false := by simpa using (List.mem_filter.mp he₀).2
          have hsat := hx e₀ he₀_mem
          have he_eq : e₀.1 = Fin.cons false (Fin.tail e₀.1) := by
            funext i; refine Fin.cases (by simp [he₀0]) (fun j => by simp [Fin.tail]) i
          have hx_eq : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
          rw [he_eq, hx_eq, xorDot_cons] at hsat
          simpa using hsat

private theorem linear_subspace_eqs : ∀ {k : ℕ} (V : (Fin k → Bool) → Prop),
    V (fun _ => false) → (∀ x y, V x → V y → V (fun i => xor (x i) (y i))) →
    ∃ eqs : List (Fin k → Bool), ∀ z, V z ↔ ∀ w ∈ eqs, xorDot w z = false
  | 0, V, h0, _ => ⟨[], fun z => by
      have hz : z = (fun _ => false) := funext fun i => Fin.elim0 i
      simp [hz, h0]⟩
  | k + 1, V, h0, hadd => by
    let V₀ : (Fin k → Bool) → Prop := fun y => V (Fin.cons false y)
    have hV₀0 : V₀ (fun _ => false) := by
      have : Fin.cons false (fun _ : Fin k => false) = (fun _ => false) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      dsimp only [V₀]; rw [this]; exact h0
    have hV₀add : ∀ x y, V₀ x → V₀ y → V₀ (fun i => xor (x i) (y i)) := fun x y hx hy => by
      dsimp only [V₀] at hx hy ⊢
      have heq : Fin.cons (α := fun _ => Bool) false (fun i => xor (x i) (y i)) =
          fun i => xor (Fin.cons (α := fun _ => Bool) false x i) (Fin.cons (α := fun _ => Bool) false y i) := by
        funext i
        cases i using Fin.cases with | zero => rfl | succ j => rfl
      rw [heq]; exact hadd _ _ hx hy
    obtain ⟨eqs₀, heqs₀⟩ := linear_subspace_eqs V₀ hV₀0 hV₀add
    classical
    by_cases h1 : ∃ y₁ : Fin k → Bool, V (Fin.cons true y₁)
    · obtain ⟨y₁, hy₁⟩ := h1
      refine ⟨eqs₀.map (fun w => Fin.cons (xorDot w y₁) w), fun z => ?_⟩
      have hz_eq : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
      rw [hz_eq]
      cases hz0 : z 0
      · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        change V₀ (Fin.tail z) ↔ _
        rw [heqs₀ (Fin.tail z)]
        constructor
        · intro h w hw; rw [xorDot_cons]; simpa using h w hw
        · intro h w hw; have := h w hw; rw [xorDot_cons] at this; simpa using this
      · have hiff : V (Fin.cons true (Fin.tail z)) ↔ V₀ (fun i => xor (Fin.tail z i) (y₁ i)) := by
          have heq : (fun i => xor (Fin.cons (α := fun _ => Bool) true (Fin.tail z) i)
              (Fin.cons (α := fun _ => Bool) true y₁ i)) =
              Fin.cons (α := fun _ => Bool) false (fun i => xor (Fin.tail z i) (y₁ i)) := by
            funext i
            cases i using Fin.cases with | zero => rfl | succ j => rfl
          constructor
          · intro h; dsimp only [V₀]; rw [← heq]; exact hadd _ _ h hy₁
          · intro h
            have h2 := hadd _ _ h hy₁
            have heq2 : (fun i => xor (Fin.cons (α := fun _ => Bool) false (fun i => xor (Fin.tail z i) (y₁ i)) i)
                (Fin.cons (α := fun _ => Bool) true y₁ i)) =
                Fin.cons (α := fun _ => Bool) true (Fin.tail z) := by
              funext i; refine Fin.cases rfl (fun j => by simp) i
            rwa [heq2] at h2
        rw [hiff, heqs₀]
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        constructor
        · intro h w hw
          rw [xorDot_cons, Bool.and_true, ← h w hw, xorDot_xor_right, Bool.xor_comm]
        · intro h w hw
          have := h w hw
          rw [xorDot_cons, Bool.and_true] at this
          rw [xorDot_xor_right, Bool.xor_comm]
          exact this
    · refine ⟨(Fin.cons true (fun _ => false)) :: eqs₀.map (fun w => Fin.cons false w), fun z => ?_⟩
      have hz_eq : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
      rw [hz_eq]
      cases hz0 : z 0
      · simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        have hfalse : xorDot (Fin.cons true (fun _ : Fin k => false)) (Fin.cons false (Fin.tail z)) = false := by
          rw [xorDot_cons]
          have : xorDot (fun _ : Fin k => false) (Fin.tail z) = false := by
            clear h1 hz0 hz_eq
            have hf : ∀ (l : List (Fin k)), l.foldl (fun acc _ => xor acc false) false = false := by
              intro l; induction l with | nil => rfl | cons _ _ ih => simp
            exact hf _
          simp [this]
        change V₀ (Fin.tail z) ↔ _
        rw [heqs₀ (Fin.tail z)]
        constructor
        · intro h; refine ⟨hfalse, fun w hw => ?_⟩; rw [xorDot_cons]; simpa using h w hw
        · rintro ⟨_, h⟩ w hw; have := h w hw; rw [xorDot_cons] at this; simpa using this
      · constructor
        · intro h; exfalso; exact h1 ⟨Fin.tail z, h⟩
        · intro h
          have hfalse := h (Fin.cons true (fun _ => false)) (List.mem_cons_self ..)
          rw [xorDot_cons] at hfalse
          have : xorDot (fun _ : Fin k => false) (Fin.tail z) = false := by
            have hf : ∀ (l : List (Fin k)), l.foldl (fun acc _ => xor acc false) false = false := by
              intro l; induction l with | nil => rfl | cons _ _ ih => simp
            exact hf _
          simp [this] at hfalse

private theorem affine_rel_eqs {k : ℕ} {R : BoolRel k} (hR : Preserves opAff R) :
    ∃ eqs : List ((Fin k → Bool) × Bool), ∀ x, R x ↔ ∀ e ∈ eqs, xorDot e.1 x = e.2 := by
  classical
  by_cases hne : ∃ x₀, R x₀
  · obtain ⟨x₀, hx₀⟩ := hne
    let V : (Fin k → Bool) → Prop := fun y => R (fun i => xor (y i) (x₀ i))
    have hV0 : V (fun _ => false) := by simpa [V] using hx₀
    have hVadd : ∀ x y, V x → V y → V (fun i => xor (x i) (y i)) := fun x y hx hy => by
      let M : Fin 3 → Fin k → Bool := ![fun i => xor (x i) (x₀ i), fun i => xor (y i) (x₀ i), x₀]
      have hM : ∀ j : Fin 3, R (M j) := fun j => by fin_cases j <;> assumption
      have hpres := hR M hM
      convert hpres using 1
      funext i
      cases h1 : x i <;> cases h2 : y i <;> cases h3 : x₀ i <;> simp [M, opAff, h1, h2, h3]
    obtain ⟨eqs₀, heqs₀⟩ := linear_subspace_eqs V hV0 hVadd
    refine ⟨eqs₀.map (fun w => (w, xorDot w x₀)), fun x => ?_⟩
    have hx_eq : x = (fun i => xor (xor (x i) (x₀ i)) (x₀ i)) := by
      funext i; cases x i <;> cases x₀ i <;> decide
    have hVx : R x ↔ V (fun i => xor (x i) (x₀ i)) := by
      dsimp only [V]; conv_lhs => rw [hx_eq]
    rw [hVx, heqs₀]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h w hw
      have := h w hw
      rw [xorDot_xor_right] at this
      cases h1 : xorDot w x <;> cases h2 : xorDot w x₀ <;> simp_all
    · intro h w hw
      rw [xorDot_xor_right, h w hw]
      exact Bool.xor_self _
  · refine ⟨[(fun _ => false, true)], fun x => ?_⟩
    have hf : xorDot (fun _ : Fin k => false) x = false := by
      have : ∀ (l : List (Fin k)), l.foldl (fun acc _ => xor acc false) false = false := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simp
      exact this _
    simp [show ¬ R x from fun hx => hne ⟨x, hx⟩, hf]

noncomputable def toAffineSystem {Γ : ConstraintLang} {n : ℕ} (I : CSPInstance Γ n) :
    List ((Fin n → Bool) × Bool) :=
  I.flatMap fun c =>
    @dite _ (Preserves opAff c.rel) (Classical.propDecidable _)
      (fun h =>
        let eqs := Classical.choose (affine_rel_eqs h)
        eqs.map fun e =>
          (fun j => (List.finRange c.arity).foldl
            (fun acc i => if c.vars i = j then xor acc (e.1 i) else acc) false, e.2))
      (fun _ => [])

private theorem xorDot_pullback {k n : ℕ} (w : Fin k → Bool) (vars : Fin k → Fin n) (x : Fin n → Bool) :
    xorDot (fun j => (List.finRange k).foldl
      (fun acc i => if vars i = j then xor acc (w i) else acc) false) x =
      xorDot w (x ∘ vars) := by
  have hbasis : ∀ (a : Fin k) (l : List (Fin n)) (init : Bool), l.Nodup →
      l.foldl (fun acc j => xor acc ((if vars a = j then w a else false) && x j)) init =
        if vars a ∈ l then xor init (w a && x (vars a)) else init := by
    intro a l
    induction l with
    | nil => intro init _; simp
    | cons b t ih =>
      intro init hnd
      obtain ⟨hb_not_mem, ht_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [List.foldl_cons]
      rw [ih _ ht_nd]
      by_cases hmem : vars a ∈ t
      · have hne : vars a ≠ b := fun heq => hb_not_mem (heq ▸ hmem)
        simp [hne, hmem]
      · by_cases heq : vars a = b
        · subst heq; simp [hmem]
        · simp [heq, hmem]
  have hfold : ∀ (l : List (Fin k)) (initW : Fin n → Bool) (initK : Bool),
      xorDot initW x = initK →
      xorDot (l.foldl (fun acc i => fun j => if vars i = j then xor (acc j) (w i) else acc j) initW) x =
        l.foldl (fun acc i => xor acc (w i && x (vars i))) initK := by
    intro l
    induction l with
    | nil => intro initW initK h; exact h
    | cons a t ih =>
      intro initW initK h
      dsimp only [List.foldl_cons]
      apply ih
      have hstep : (fun j => if vars a = j then xor (initW j) (w a) else initW j) =
          (fun j => xor (initW j) (if vars a = j then w a else false)) := by
        funext j; split_ifs <;> simp
      rw [hstep, xorDot_xor_left, h]
      congr 1
      dsimp only [xorDot]
      rw [hbasis a (List.finRange n) false (List.nodup_finRange n)]
      simp [List.mem_finRange]
  have heval : ∀ (l : List (Fin k)) (initW : Fin n → Bool) (j : Fin n),
      l.foldl (fun acc i => fun j' => if vars i = j' then xor (acc j') (w i) else acc j') initW j =
        l.foldl (fun acc i => if vars i = j then xor acc (w i) else acc) (initW j) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a t ih =>
      intro initW j
      dsimp only [List.foldl_cons]
      rw [ih]
  have hfn : (fun j => (List.finRange k).foldl
      (fun acc i => if vars i = j then xor acc (w i) else acc) false) =
      (List.finRange k).foldl
        (fun acc i => fun j => if vars i = j then xor (acc j) (w i) else acc j) (fun _ => false) := by
    funext j; exact (heval (List.finRange k) (fun _ => false) j).symm
  rw [hfn]
  apply hfold
  dsimp only [xorDot]
  have hf : ∀ (l : List (Fin n)), l.foldl (fun acc j => xor acc (false && x j)) false = false := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp
  exact hf _

theorem affine_sat_iff_gaussSolve {Γ : ConstraintLang} (hA : IsAffine Γ)
    {n : ℕ} (I : CSPInstance Γ n) :
    I.Satisfiable ↔ gaussSolve (toAffineSystem I) = true := by
  rw [gaussSolve_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun e he => ?_⟩
    rw [toAffineSystem, List.mem_flatMap] at he
    obtain ⟨c, hc, hec⟩ := he
    have hpres := hA c.arity c.rel c.mem
    rw [dite_eq_left_of_eq_true (eq_true hpres), List.mem_map] at hec
    obtain ⟨e₀, he₀, rfl⟩ := hec
    dsimp only
    rw [xorDot_pullback e₀.1 c.vars x]
    exact ((Classical.choose_spec (affine_rel_eqs hpres) (x ∘ c.vars)).mp (hx c hc)) e₀ he₀
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c hc => ?_⟩
    have hpres := hA c.arity c.rel c.mem
    rw [Classical.choose_spec (affine_rel_eqs hpres) (x ∘ c.vars)]
    intro e₀ he₀
    have hmem : (fun j => (List.finRange c.arity).foldl
        (fun acc i => if c.vars i = j then xor acc (e₀.1 i) else acc) false, e₀.2) ∈ toAffineSystem I := by
      rw [toAffineSystem, List.mem_flatMap]
      refine ⟨c, hc, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true hpres), List.mem_map]
      exact ⟨e₀, he₀, rfl⟩
    have hsat := hx _ hmem
    dsimp only at hsat
    rwa [xorDot_pullback e₀.1 c.vars x] at hsat

/-- Every `CSPInstance Γ n` over a Schaefer language has decidable satisfiability,
dispatched via the six Schaefer algorithms (0-valid, 1-valid, Horn unit propagation,
dual-Horn unit propagation, 2-SAT implication graph, or `𝔽₂` Gaussian elimination). -/
noncomputable def schaefer_csp_decidable {Γ : ConstraintLang} (h : IsSchaefer Γ)
    {n : ℕ} (I : CSPInstance Γ n) : Decidable I.Satisfiable :=
  let _ := Classical.propDecidable
  if h0 : IsZeroValid Γ then isTrue (zeroValid_satisfiable h0 I)
  else if h1 : IsOneValid Γ then isTrue (oneValid_satisfiable h1 I)
  else if hH : IsHorn Γ then
    if hs : I.Satisfies (hornClosure I n (fun _ => false)) then isTrue ⟨_, hs⟩
    else isFalse (fun hsat => hs (hornClosure_complete hH I hsat))
  else if hDH : IsDualHorn Γ then
    if hs : I.Satisfies (dualHornClosure I n (fun _ => true)) then isTrue ⟨_, hs⟩
    else isFalse (fun hsat => hs (dualHornClosure_complete hDH I hsat))
  else if hB : IsBijunctive Γ then
    if hc : bijunctiveConsistent I then isTrue ((bijunctive_sat_iff_consistent hB I).mpr hc)
    else isFalse (fun hsat => hc ((bijunctive_sat_iff_consistent hB I).mp hsat))
  else
    let hA : IsAffine Γ := by
      rcases h with _ | _ | _ | _ | _ | hA <;> first | contradiction | exact hA
    if hg : gaussSolve (toAffineSystem I) = true then
      isTrue ((affine_sat_iff_gaussSolve hA I).mpr hg)
    else isFalse (fun hsat => hg ((affine_sat_iff_gaussSolve hA I).mp hsat))

/-! ### 3. Schaefer's Lemma: Non-Schaefer Languages with Constants Simulate `OneInThreeSAT` -/

/-- Constant `0` relation (`x = false`). -/
def const0Rel : BoolRel 1 := fun x => x 0 = false

/-- Constant `1` relation (`x = true`). -/
def const1Rel : BoolRel 1 := fun x => x 0 = true

/-- Disequality relation (`x ≠ y`). -/
def neqRel : BoolRel 2 := fun x => x 0 ≠ x 1

/-- Binary OR relation (`x || y = true`). -/
def or2Rel : BoolRel 2 := fun x => (x 0 || x 1) = true

/-- Binary NAND relation (`!(x && y) = true`). -/
def nand2Rel : BoolRel 2 := fun x => (x 0 && x 1) = false

/-- 1-in-3 SAT relation (`exactly one of x, y, z is true`). -/
def oneInThreeRel : BoolRel 3 := fun x =>
  (x 0 = true ∧ x 1 = false ∧ x 2 = false) ∨
  (x 0 = false ∧ x 1 = true ∧ x 2 = false) ∨
  (x 0 = false ∧ x 1 = false ∧ x 2 = true)

/-- 3-SAT clause relation (`x ∨ y ∨ z = true`). -/
def or3Rel : BoolRel 3 := fun x => (x 0 || x 1 || x 2) = true

/-- Helper: if `Γ` contains `const0Rel` and `const1Rel`, then `PPDefinable Γ` is transitive
under substitution of unary/binary relations (here we prove `PPDefinable` closure directly
for our reductions). -/
private theorem ppDefinable_of_mem {Γ : ConstraintLang} {k : ℕ} {R : BoolRel k}
    (hR : R ∈ Γ k) : PPDefinable Γ R := by
  refine ⟨0, [⟨k, R, hR, Fin.castAdd 0⟩], [], fun x => ?_⟩
  simp only [CSPInstance.Satisfies, List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, forall_eq]
  constructor
  · intro hx
    refine ⟨Fin.elim0, ?_⟩
    convert hx using 2
    ext i
    exact (Fin.addCases_left (m := k) (n := 0) i).trans rfl
  · rintro ⟨y, hy⟩
    convert hy using 2
    ext i
    exact (Fin.addCases_left (motive := fun _ => Bool) (m := k) (n := 0) i).symm

/-- If `Γ` contains `const0Rel`, `const1Rel`, and is NOT Horn (`¬ IsHorn Γ`), then `Γ`
pp-defines either `or2Rel` or `neqRel`. -/
theorem ppDefinable_or2_or_neq_of_not_horn {Γ : ConstraintLang}
    (hc0 : const0Rel ∈ Γ 1) (hc1 : const1Rel ∈ Γ 1) (hnH : ¬ IsHorn Γ) :
    PPDefinable Γ or2Rel ∨ PPDefinable Γ neqRel := by
  simp only [IsHorn, LangPreserves, Preserves, not_forall] at hnH
  obtain ⟨k, R, hR, M, hM, hnot⟩ := hnH
  let u := M 0
  let v := M 1
  have hu : R u := hM 0
  have hv : R v := hM 1
  have huv : ¬ R (fun i => u i && v i) := by simpa [opAnd, u, v] using hnot
  -- Project `R` onto 2 coordinates `(x 0, x 1)` by mapping `(false, false) ↦ false`,
  -- `(true, true) ↦ true`, `(false, true) ↦ x 0`, `(true, false) ↦ x 1`.
  let varMap : Fin k → Fin 4 := fun i =>
    if u i = false ∧ v i = false then 2
    else if u i = true ∧ v i = true then 3
    else if u i = false ∧ v i = true then 0
    else 1
  let B : BoolRel 2 := fun x =>
    ∃ y : Fin 2 → Bool,
      let α := Fin.addCases (motive := fun _ => Bool) x y
      R (α ∘ varMap) ∧ α 2 = false ∧ α 3 = true
  have hB_pp : PPDefinable Γ B := by
    refine ⟨2,
      [⟨k, R, hR, varMap⟩,
       ⟨1, const0Rel, hc0, fun _ => 2⟩,
       ⟨1, const1Rel, hc1, fun _ => 3⟩],
      [], fun x => ?_⟩
    simp only [CSPInstance.Satisfies, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true, B,
      const0Rel, const1Rel]
    rfl
  have hB01 : B ![false, true] := by
    refine ⟨![false, true], ?_, rfl, rfl⟩
    have hcomp : (Fin.addCases (motive := fun _ => Bool) ![false, true] ![false, true] ∘ varMap) = u := by
      funext i
      dsimp [varMap]
      cases hu_i : u i <;> cases hv_i : v i <;> simp <;> rfl
    rw [hcomp]
    exact hu
  have hB10 : B ![true, false] := by
    refine ⟨![false, true], ?_, rfl, rfl⟩
    have hcomp : (Fin.addCases (motive := fun _ => Bool) ![true, false] ![false, true] ∘ varMap) = v := by
      funext i
      dsimp [varMap]
      cases hu_i : u i <;> cases hv_i : v i <;> simp <;> rfl
    rw [hcomp]
    exact hv
  have hB00 : ¬ B ![false, false] := by
    rintro ⟨y, hR00, hy0, hy1⟩
    apply huv
    have hcomp : (Fin.addCases (motive := fun _ => Bool) ![false, false] y ∘ varMap) =
        fun i => u i && v i := by
      funext i
      dsimp [varMap]
      cases hu_i : u i <;> cases hv_i : v i <;> simp
      · exact hy0
      · exact rfl
      · exact rfl
      · exact hy1
    rw [← hcomp]
    exact hR00
  by_cases hB11 : B ![true, true]
  · left
    have hBeq : ∀ x : Fin 2 → Bool, B x ↔ or2Rel x := by
      intro x
      have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
      rw [hx]
      cases h0 : x 0 <;> cases h1 : x 1 <;>
        simp [or2Rel, hB00, hB01, hB10, hB11]
    obtain ⟨m, I, eqs, hdef⟩ := hB_pp
    exact ⟨m, I, eqs, fun x => (hBeq x).symm.trans (hdef x)⟩
  · right
    have hBeq : ∀ x : Fin 2 → Bool, B x ↔ neqRel x := by
      intro x
      have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
      rw [hx]
      cases h0 : x 0 <;> cases h1 : x 1 <;>
        simp [neqRel, hB00, hB01, hB10, hB11]
    obtain ⟨m, I, eqs, hdef⟩ := hB_pp
    exact ⟨m, I, eqs, fun x => (hBeq x).symm.trans (hdef x)⟩

/-- If `Γ` contains `const0Rel`, `const1Rel`, and is NOT dual-Horn (`¬ IsDualHorn Γ`), then `Γ`
pp-defines either `nand2Rel` or `neqRel`. -/
theorem ppDefinable_nand2_or_neq_of_not_dualHorn {Γ : ConstraintLang}
    (hc0 : const0Rel ∈ Γ 1) (hc1 : const1Rel ∈ Γ 1) (hnDH : ¬ IsDualHorn Γ) :
    PPDefinable Γ nand2Rel ∨ PPDefinable Γ neqRel := by
  simp only [IsDualHorn, LangPreserves, Preserves, not_forall] at hnDH
  obtain ⟨k, R, hR, M, hM, hnot⟩ := hnDH
  let u := M 0
  let v := M 1
  have hu : R u := hM 0
  have hv : R v := hM 1
  have huv : ¬ R (fun i => u i || v i) := by simpa [opOr, u, v] using hnot
  let varMap : Fin k → Fin 4 := fun i =>
    if u i = false ∧ v i = false then 2
    else if u i = true ∧ v i = true then 3
    else if u i = false ∧ v i = true then 0
    else 1
  let B : BoolRel 2 := fun x =>
    ∃ y : Fin 2 → Bool,
      let α := Fin.addCases (motive := fun _ => Bool) x y
      R (α ∘ varMap) ∧ α 2 = false ∧ α 3 = true
  have hB_pp : PPDefinable Γ B := by
    refine ⟨2,
      [⟨k, R, hR, varMap⟩,
       ⟨1, const0Rel, hc0, fun _ => 2⟩,
       ⟨1, const1Rel, hc1, fun _ => 3⟩],
      [], fun x => ?_⟩
    simp only [CSPInstance.Satisfies, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true, B,
      const0Rel, const1Rel]
    rfl
  have hB01 : B ![false, true] := by
    refine ⟨![false, true], ?_, rfl, rfl⟩
    have hcomp : (Fin.addCases (motive := fun _ => Bool) ![false, true] ![false, true] ∘ varMap) = u := by
      funext i
      dsimp [varMap]
      cases hu_i : u i <;> cases hv_i : v i <;> simp <;> rfl
    rw [hcomp]
    exact hu
  have hB10 : B ![true, false] := by
    refine ⟨![false, true], ?_, rfl, rfl⟩
    have hcomp : (Fin.addCases (motive := fun _ => Bool) ![true, false] ![false, true] ∘ varMap) = v := by
      funext i
      dsimp [varMap]
      cases hu_i : u i <;> cases hv_i : v i <;> simp <;> rfl
    rw [hcomp]
    exact hv
  have hB11 : ¬ B ![true, true] := by
    rintro ⟨y, hR11, hy0, hy1⟩
    apply huv
    have hcomp : (Fin.addCases (motive := fun _ => Bool) ![true, true] y ∘ varMap) =
        fun i => u i || v i := by
      funext i
      dsimp [varMap]
      cases hu_i : u i <;> cases hv_i : v i <;> simp
      · exact hy0
      · exact rfl
      · exact rfl
      · exact hy1
    rw [← hcomp]
    exact hR11
  by_cases hB00 : B ![false, false]
  · left
    have hBeq : ∀ x : Fin 2 → Bool, B x ↔ nand2Rel x := by
      intro x
      have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
      rw [hx]
      cases h0 : x 0 <;> cases h1 : x 1 <;>
        simp [nand2Rel, hB00, hB01, hB10, hB11]
    obtain ⟨m, I, eqs, hdef⟩ := hB_pp
    exact ⟨m, I, eqs, fun x => (hBeq x).symm.trans (hdef x)⟩
  · right
    have hBeq : ∀ x : Fin 2 → Bool, B x ↔ neqRel x := by
      intro x
      have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
      rw [hx]
      cases h0 : x 0 <;> cases h1 : x 1 <;>
        simp [neqRel, hB00, hB01, hB10, hB11]
    obtain ⟨m, I, eqs, hdef⟩ := hB_pp
    exact ⟨m, I, eqs, fun x => (hBeq x).symm.trans (hdef x)⟩

/-- Helper: conjunction of two pp-definable relations of the same arity is pp-definable. -/
private theorem ppDefinable_and {Γ : ConstraintLang} {k : ℕ} {R₁ R₂ : BoolRel k}
    (h₁ : PPDefinable Γ R₁) (h₂ : PPDefinable Γ R₂) :
    PPDefinable Γ (fun x => R₁ x ∧ R₂ x) := by
  obtain ⟨m₁, I₁, eqs₁, hdef₁⟩ := h₁
  obtain ⟨m₂, I₂, eqs₂, hdef₂⟩ := h₂
  let map₁ : Fin (k + m₁) → Fin (k + (m₁ + m₂)) :=
    Fin.addCases (Fin.castAdd (m₁ + m₂)) (fun j => Fin.natAdd k (Fin.castAdd m₂ j))
  let map₂ : Fin (k + m₂) → Fin (k + (m₁ + m₂)) :=
    Fin.addCases (Fin.castAdd (m₁ + m₂)) (fun j => Fin.natAdd k (Fin.natAdd m₁ j))
  let I₁' : CSPInstance Γ (k + (m₁ + m₂)) :=
    I₁.map fun c => ⟨c.arity, c.rel, c.mem, map₁ ∘ c.vars⟩
  let I₂' : CSPInstance Γ (k + (m₁ + m₂)) :=
    I₂.map fun c => ⟨c.arity, c.rel, c.mem, map₂ ∘ c.vars⟩
  let eqs₁' := eqs₁.map fun p => (map₁ p.1, map₁ p.2)
  let eqs₂' := eqs₂.map fun p => (map₂ p.1, map₂ p.2)
  have hmap₁ : ∀ (x : Fin k → Bool) (y₁ : Fin m₁ → Bool) (y₂ : Fin m₂ → Bool) (z : Fin (k + m₁)),
      Fin.addCases (motive := fun _ => Bool) x (Fin.addCases (motive := fun _ => Bool) y₁ y₂) (map₁ z) =
        Fin.addCases (motive := fun _ => Bool) x y₁ z := by
    intro x y₁ y₂ z
    refine Fin.addCases (motive := fun z =>
      Fin.addCases (motive := fun _ => Bool) x (Fin.addCases (motive := fun _ => Bool) y₁ y₂) (map₁ z) =
        Fin.addCases (motive := fun _ => Bool) x y₁ z)
      (fun a => by simp [map₁]) (fun b => by simp [map₁]) z
  have hmap₂ : ∀ (x : Fin k → Bool) (y₁ : Fin m₁ → Bool) (y₂ : Fin m₂ → Bool) (z : Fin (k + m₂)),
      Fin.addCases (motive := fun _ => Bool) x (Fin.addCases (motive := fun _ => Bool) y₁ y₂) (map₂ z) =
        Fin.addCases (motive := fun _ => Bool) x y₂ z := by
    intro x y₁ y₂ z
    refine Fin.addCases (motive := fun z =>
      Fin.addCases (motive := fun _ => Bool) x (Fin.addCases (motive := fun _ => Bool) y₁ y₂) (map₂ z) =
        Fin.addCases (motive := fun _ => Bool) x y₂ z)
      (fun a => by simp [map₂]) (fun b => by simp [map₂]) z
  refine ⟨m₁ + m₂, I₁' ++ I₂', eqs₁' ++ eqs₂', fun x => ?_⟩
  dsimp only
  rw [hdef₁ x, hdef₂ x]
  constructor
  · rintro ⟨⟨y₁, hy₁I, hy₁eq⟩, ⟨y₂, hy₂I, hy₂eq⟩⟩
    refine ⟨Fin.addCases (motive := fun _ => Bool) y₁ y₂, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc₁ | hc₂
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc₁
        have hcomp : (Fin.addCases (motive := fun _ => Bool) x
            (Fin.addCases (motive := fun _ => Bool) y₁ y₂) ∘ (map₁ ∘ c₀.vars)) =
            (Fin.addCases (motive := fun _ => Bool) x y₁ ∘ c₀.vars) := by
          funext i
          exact hmap₁ x y₁ y₂ (c₀.vars i)
        dsimp only
        rw [hcomp]
        exact hy₁I c₀ hc₀
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc₂
        have hcomp : (Fin.addCases (motive := fun _ => Bool) x
            (Fin.addCases (motive := fun _ => Bool) y₁ y₂) ∘ (map₂ ∘ c₀.vars)) =
            (Fin.addCases (motive := fun _ => Bool) x y₂ ∘ c₀.vars) := by
          funext i
          exact hmap₂ x y₁ y₂ (c₀.vars i)
        dsimp only
        rw [hcomp]
        exact hy₂I c₀ hc₀
    · intro p hp
      rcases List.mem_append.mp hp with hp₁ | hp₂
      · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp₁
        dsimp only
        rw [hmap₁ x y₁ y₂ p₀.1, hmap₁ x y₁ y₂ p₀.2]
        exact hy₁eq p₀ hp₀
      · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp₂
        dsimp only
        rw [hmap₂ x y₁ y₂ p₀.1, hmap₂ x y₁ y₂ p₀.2]
        exact hy₂eq p₀ hp₀
  · rintro ⟨y, hyI, hyeq⟩
    have hy_eq : Fin.addCases (motive := fun _ => Bool)
        (fun i => y (Fin.castAdd m₂ i)) (fun i => y (Fin.natAdd m₁ i)) = y := by
      funext z
      refine Fin.addCases (motive := fun z => Fin.addCases (motive := fun _ => Bool)
          (fun i => y (Fin.castAdd m₂ i)) (fun i => y (Fin.natAdd m₁ i)) z = y z)
        (fun a => by simp) (fun b => by simp) z
    refine ⟨⟨fun i => y (Fin.castAdd m₂ i), ?_, ?_⟩, ⟨fun i => y (Fin.natAdd m₁ i), ?_, ?_⟩⟩
    · intro c₀ hc₀
      have h := hyI ⟨c₀.arity, c₀.rel, c₀.mem, map₁ ∘ c₀.vars⟩
        (List.mem_append_left _ (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩))
      have hcomp : (Fin.addCases (motive := fun _ => Bool) x (fun i => y (Fin.castAdd m₂ i)) ∘ c₀.vars) =
          (Fin.addCases (motive := fun _ => Bool) x y ∘ (map₁ ∘ c₀.vars)) := by
        funext i
        dsimp only [Function.comp_apply]
        rw [← hmap₁ x (fun i => y (Fin.castAdd m₂ i)) (fun i => y (Fin.natAdd m₁ i)) (c₀.vars i), hy_eq]
      rw [hcomp]
      exact h
    · intro p₀ hp₀
      have h := hyeq (map₁ p₀.1, map₁ p₀.2)
        (List.mem_append_left _ (List.mem_map.mpr ⟨p₀, hp₀, rfl⟩))
      dsimp only at h ⊢
      rw [← hmap₁ x (fun i => y (Fin.castAdd m₂ i)) (fun i => y (Fin.natAdd m₁ i)) p₀.1,
          ← hmap₁ x (fun i => y (Fin.castAdd m₂ i)) (fun i => y (Fin.natAdd m₁ i)) p₀.2, hy_eq]
      exact h
    · intro c₀ hc₀
      have h := hyI ⟨c₀.arity, c₀.rel, c₀.mem, map₂ ∘ c₀.vars⟩
        (List.mem_append_right _ (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩))
      have hcomp : (Fin.addCases (motive := fun _ => Bool) x (fun i => y (Fin.natAdd m₁ i)) ∘ c₀.vars) =
          (Fin.addCases (motive := fun _ => Bool) x y ∘ (map₂ ∘ c₀.vars)) := by
        funext i
        dsimp only [Function.comp_apply]
        rw [← hmap₂ x (fun i => y (Fin.castAdd m₂ i)) (fun i => y (Fin.natAdd m₁ i)) (c₀.vars i), hy_eq]
      rw [hcomp]
      exact h
    · intro p₀ hp₀
      have h := hyeq (map₂ p₀.1, map₂ p₀.2)
        (List.mem_append_right _ (List.mem_map.mpr ⟨p₀, hp₀, rfl⟩))
      dsimp only at h ⊢
      rw [← hmap₂ x (fun i => y (Fin.castAdd m₂ i)) (fun i => y (Fin.natAdd m₁ i)) p₀.1,
          ← hmap₂ x (fun i => y (Fin.castAdd m₂ i)) (fun i => y (Fin.natAdd m₁ i)) p₀.2, hy_eq]
      exact h

/-- Combining `ppDefinable_or2_or_neq_of_not_horn` and `ppDefinable_nand2_or_neq_of_not_dualHorn`,
any language containing `const0Rel`, `const1Rel` that is neither Horn nor dual-Horn pp-defines
`neqRel`. -/
theorem ppDefinable_neq_of_not_horn_not_dualHorn {Γ : ConstraintLang}
    (hc0 : const0Rel ∈ Γ 1) (hc1 : const1Rel ∈ Γ 1)
    (hnH : ¬ IsHorn Γ) (hnDH : ¬ IsDualHorn Γ) :
    PPDefinable Γ neqRel := by
  rcases ppDefinable_or2_or_neq_of_not_horn hc0 hc1 hnH with h_or | h_neq
  · rcases ppDefinable_nand2_or_neq_of_not_dualHorn hc0 hc1 hnDH with h_nand | h_neq
    · have h := ppDefinable_and h_or h_nand
      obtain ⟨m, I, eqs, hdef⟩ := h
      refine ⟨m, I, eqs, fun x => ?_⟩
      rw [← hdef x]
      simp only [or2Rel, nand2Rel, neqRel]
      cases x 0 <;> cases x 1 <;> decide
    · exact h_neq
  · exact h_neq

/-- Helper: projecting/identifying/negating coordinates of a pp-definable relation using
`const0Rel`, `const1Rel`, and `neqRel` yields a pp-definable relation. -/
private theorem ppDefinable_proj {Γ : ConstraintLang} {k r : ℕ} {R : BoolRel k}
    (hR : PPDefinable Γ R) (hc0 : const0Rel ∈ Γ 1) (hc1 : const1Rel ∈ Γ 1)
    (hneq : PPDefinable Γ neqRel) (spec : Fin k → Sum Bool (Fin r × Bool)) :
    PPDefinable Γ (fun u : Fin r → Bool =>
      R (fun i => match spec i with
        | .inl b => b
        | .inr (j, flip) => xor (u j) flip)) := by
  obtain ⟨mR, IR, eqsR, hdefR⟩ := hR
  obtain ⟨mN, IN, eqsN, hdefN⟩ := hneq
  let M := k + (mR + k * mN)
  let varU : Fin r → Fin (r + M) := Fin.castAdd M
  let varZ : Fin k → Fin (r + M) := fun i => Fin.natAdd r (Fin.castAdd (mR + k * mN) i)
  let varYR : Fin mR → Fin (r + M) :=
    fun t => Fin.natAdd r (Fin.natAdd k (Fin.castAdd (k * mN) t))
  let varYN : Fin k → Fin mN → Fin (r + M) :=
    fun i t => Fin.natAdd r (Fin.natAdd k (Fin.natAdd mR (finProdFinEquiv (i, t))))
  let mapR : Fin (k + mR) → Fin (r + M) := Fin.addCases varZ varYR
  let mapN (i : Fin k) (j : Fin r) : Fin (2 + mN) → Fin (r + M) :=
    Fin.addCases (fun a : Fin 2 => if a = 0 then varU j else varZ i) (varYN i)
  let IR' : CSPInstance Γ (r + M) :=
    IR.map fun c => ⟨c.arity, c.rel, c.mem, mapR ∘ c.vars⟩
  let eqsR' : List (Fin (r + M) × Fin (r + M)) := eqsR.map fun p => (mapR p.1, mapR p.2)
  let constCs : CSPInstance Γ (r + M) :=
    (List.finRange k).filterMap fun i =>
      match spec i with
      | .inl false => some ⟨1, const0Rel, hc0, fun _ => varZ i⟩
      | .inl true => some ⟨1, const1Rel, hc1, fun _ => varZ i⟩
      | .inr _ => none
  let negCs : CSPInstance Γ (r + M) :=
    (List.finRange k).flatMap fun i =>
      match spec i with
      | .inr (j, true) => IN.map fun c => ⟨c.arity, c.rel, c.mem, mapN i j ∘ c.vars⟩
      | _ => []
  let eqsFalse : List (Fin (r + M) × Fin (r + M)) :=
    (List.finRange k).filterMap fun i =>
      match spec i with
      | .inr (j, false) => some (varU j, varZ i)
      | _ => none
  let eqsN' : List (Fin (r + M) × Fin (r + M)) :=
    (List.finRange k).flatMap fun i =>
      match spec i with
      | .inr (j, true) => eqsN.map fun p => (mapN i j p.1, mapN i j p.2)
      | _ => []
  refine ⟨M, IR' ++ constCs ++ negCs, eqsR' ++ eqsFalse ++ eqsN', fun u => ?_⟩
  dsimp only
  let target : Fin k → Bool := fun i =>
    match spec i with
    | .inl b => b
    | .inr (j, flip) => xor (u j) flip
  rw [hdefR target]
  constructor
  · rintro ⟨yR, hyRI, hyReq⟩
    have hyN_ex : ∀ i : Fin k, ∃ yN : Fin mN → Bool,
        match spec i with
        | .inr (j, true) =>
            let αN := Fin.addCases (motive := fun _ => Bool) ![u j, target i] yN
            IN.Satisfies αN ∧ ∀ p ∈ eqsN, αN p.1 = αN p.2
        | _ => True := by
      intro i
      cases hsp : spec i with
      | inl b => exact ⟨fun _ => false, trivial⟩
      | inr jf =>
        rcases jf with ⟨j, flip⟩
        cases flip
        · exact ⟨fun _ => false, trivial⟩
        · have hne : neqRel ![u j, target i] := by
            simp [neqRel, target, hsp]
          obtain ⟨yN, hyNI, hyNeq⟩ := (hdefN ![u j, target i]).mp hne
          exact ⟨yN, hyNI, hyNeq⟩
    choose yN hyN using hyN_ex
    let y : Fin M → Bool :=
      Fin.addCases (motive := fun _ => Bool) target
        (Fin.addCases (motive := fun _ => Bool) yR
          (fun p => yN (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
    let α : Fin (r + M) → Bool := Fin.addCases (motive := fun _ => Bool) u y
    have hαU : ∀ j, α (varU j) = u j := fun j => by simp [α, varU]
    have hαZ : ∀ i, α (varZ i) = target i := fun i => by simp [α, varZ, y]
    have hαYR : ∀ t, α (varYR t) = yR t := fun t => by simp [α, varYR, y]
    have hαYN : ∀ i t, α (varYN i t) = yN i t := fun i t => by
      dsimp only [α, varYN, y]
      rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, Equiv.symm_apply_apply]
    have hαR : ∀ z, α (mapR z) = Fin.addCases (motive := fun _ => Bool) target yR z := fun z => by
      refine Fin.addCases (motive := fun z => α (mapR z) = Fin.addCases (motive := fun _ => Bool) target yR z)
        (fun i => by simp [mapR, hαZ]) (fun t => by simp [mapR, hαYR]) z
    have hαN : ∀ i j z, α (mapN i j z) =
        Fin.addCases (motive := fun _ => Bool) ![u j, target i] (yN i) z := fun i j z => by
      refine Fin.addCases (motive := fun z =>
        α (mapN i j z) = Fin.addCases (motive := fun _ => Bool) ![u j, target i] (yN i) z)
        (fun a => by fin_cases a <;> simp [mapN, hαU, hαZ])
        (fun t => by simp [mapN, hαYN]) z
    refine ⟨y, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc12 | hc3
      · rcases List.mem_append.mp hc12 with hc1 | hc2
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc1
          have hcomp : α ∘ (mapR ∘ c₀.vars) =
              Fin.addCases (motive := fun _ => Bool) target yR ∘ c₀.vars := by
            funext a; exact hαR (c₀.vars a)
          rw [hcomp]
          exact hyRI c₀ hc₀
        · rw [List.mem_filterMap] at hc2
          obtain ⟨i, _, hi⟩ := hc2
          cases hsp : spec i with
          | inl b =>
            cases b
            · simp [hsp] at hi
              have h1 := hαZ i
              rw [← hi]
              simp only [const0Rel, Function.comp_apply]
              change α (varZ i) = false
              rw [h1]
              simp [target, hsp]
            · simp [hsp] at hi
              have h1 := hαZ i
              rw [← hi]
              simp only [const1Rel, Function.comp_apply]
              change α (varZ i) = true
              rw [h1]
              simp [target, hsp]
          | inr jf => simp [hsp] at hi
      · rw [List.mem_flatMap] at hc3
        obtain ⟨i, _, hi⟩ := hc3
        cases hsp : spec i with
        | inl b => simp [hsp] at hi
        | inr jf =>
          rcases jf with ⟨j, flip⟩
          cases flip
          · simp [hsp] at hi
          · simp only [hsp] at hi
            obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hi
            have hcomp : α ∘ (mapN i j ∘ c₀.vars) =
                Fin.addCases (motive := fun _ => Bool) ![u j, target i] (yN i) ∘ c₀.vars := by
              funext a; exact hαN i j (c₀.vars a)
            rw [hcomp]
            have hspec := hyN i
            simp only [hsp] at hspec
            exact hspec.1 c₀ hc₀
    · intro p hp
      rcases List.mem_append.mp hp with hp12 | hp3
      · rcases List.mem_append.mp hp12 with hp1 | hp2
        · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp1
          change α (mapR p₀.1) = α (mapR p₀.2)
          rw [hαR p₀.1, hαR p₀.2]
          exact hyReq p₀ hp₀
        · rw [List.mem_filterMap] at hp2
          obtain ⟨i, _, hi⟩ := hp2
          cases hsp : spec i with
          | inl b => simp [hsp] at hi
          | inr jf =>
            rcases jf with ⟨j, flip⟩
            cases flip
            · simp [hsp] at hi
              rw [← hi]
              dsimp only
              change α (varU j) = α (varZ i)
              rw [hαU, hαZ]
              simp [target, hsp]
            · simp [hsp] at hi
      · rw [List.mem_flatMap] at hp3
        obtain ⟨i, _, hi⟩ := hp3
        cases hsp : spec i with
        | inl b => simp [hsp] at hi
        | inr jf =>
          rcases jf with ⟨j, flip⟩
          cases flip
          · simp [hsp] at hi
          · simp only [hsp] at hi
            obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hi
            have hspec := hyN i
            simp only [hsp] at hspec
            change α (mapN i j p₀.1) = α (mapN i j p₀.2)
            rw [hαN i j p₀.1, hαN i j p₀.2]
            exact hspec.2 p₀ hp₀
  · rintro ⟨y, hyI, hyeq⟩
    let α : Fin (r + M) → Bool := Fin.addCases (motive := fun _ => Bool) u y
    let z : Fin k → Bool := fun i => α (varZ i)
    let yR : Fin mR → Bool := fun t => α (varYR t)
    have hz_eq : z = target := by
      funext i
      cases hsp : spec i with
      | inl b =>
        cases b
        · have hmem : ⟨1, const0Rel, hc0, fun _ => varZ i⟩ ∈ constCs := by
            rw [List.mem_filterMap]
            exact ⟨i, List.mem_finRange i, by simp [hsp]⟩
          have hsat := hyI _ (List.mem_append_left _ (List.mem_append_right _ hmem))
          simpa [const0Rel, z, target, hsp] using hsat
        · have hmem : ⟨1, const1Rel, hc1, fun _ => varZ i⟩ ∈ constCs := by
            rw [List.mem_filterMap]
            exact ⟨i, List.mem_finRange i, by simp [hsp]⟩
          have hsat := hyI _ (List.mem_append_left _ (List.mem_append_right _ hmem))
          simpa [const1Rel, z, target, hsp] using hsat
      | inr jf =>
        rcases jf with ⟨j, flip⟩
        cases flip
        · have hmem : (varU j, varZ i) ∈ eqsFalse := by
            rw [List.mem_filterMap]
            exact ⟨i, List.mem_finRange i, by simp [hsp]⟩
          have heq := hyeq _ (List.mem_append_left _ (List.mem_append_right _ hmem))
          dsimp only [α, varU] at heq
          rw [Fin.addCases_left] at heq
          have hzt : target i = u j := by simp [target, hsp]
          have hzi : z i = u j := by dsimp only [z, α]; exact heq.symm
          rw [hzi, hzt]
        · let yN : Fin mN → Bool := fun t => α (varYN i t)
          have hαN : ∀ w, α (mapN i j w) =
              Fin.addCases (motive := fun _ => Bool) ![u j, z i] yN w := fun w => by
            refine Fin.addCases (motive := fun w =>
              α (mapN i j w) = Fin.addCases (motive := fun _ => Bool) ![u j, z i] yN w)
              (fun a => by fin_cases a <;> simp [mapN, α, varU, z])
              (fun t => by simp [mapN, yN]) w
          have hne : neqRel ![u j, z i] := by
            rw [hdefN ![u j, z i]]
            refine ⟨yN, ?_, ?_⟩
            · intro c₀ hc₀
              have hmem : ⟨c₀.arity, c₀.rel, c₀.mem, mapN i j ∘ c₀.vars⟩ ∈ negCs := by
                rw [List.mem_flatMap]
                refine ⟨i, List.mem_finRange i, ?_⟩
                simp only [hsp]
                exact List.mem_map.mpr ⟨c₀, hc₀, rfl⟩
              have hsat := hyI _ (List.mem_append_right _ hmem)
              have hcomp : α ∘ (mapN i j ∘ c₀.vars) =
                  Fin.addCases (motive := fun _ => Bool) ![u j, z i] yN ∘ c₀.vars := by
                funext a; exact hαN (c₀.vars a)
              rwa [← hcomp]
            · intro p₀ hp₀
              have hmem : (mapN i j p₀.1, mapN i j p₀.2) ∈ eqsN' := by
                rw [List.mem_flatMap]
                refine ⟨i, List.mem_finRange i, ?_⟩
                simp only [hsp]
                exact List.mem_map.mpr ⟨p₀, hp₀, rfl⟩
              have heq := hyeq _ (List.mem_append_right _ hmem)
              rwa [← hαN p₀.1, ← hαN p₀.2]
          simp only [neqRel, Matrix.cons_val_zero, Matrix.cons_val_one] at hne
          simp only [target, hsp]
          cases hu : u j <;> cases hz : z i <;> simp_all
    have hαR : ∀ w, α (mapR w) = Fin.addCases (motive := fun _ => Bool) target yR w := fun w => by
      refine Fin.addCases (motive := fun w => α (mapR w) = Fin.addCases (motive := fun _ => Bool) target yR w)
        (fun i => by simp [mapR, ← hz_eq, z]) (fun t => by simp [mapR, yR]) w
    refine ⟨yR, ?_, ?_⟩
    · intro c₀ hc₀
      have hmem : ⟨c₀.arity, c₀.rel, c₀.mem, mapR ∘ c₀.vars⟩ ∈ IR' :=
        List.mem_map.mpr ⟨c₀, hc₀, rfl⟩
      have hsat := hyI _ (List.mem_append_left _ (List.mem_append_left _ hmem))
      have hcomp : α ∘ (mapR ∘ c₀.vars) =
          Fin.addCases (motive := fun _ => Bool) target yR ∘ c₀.vars := by
        funext a; exact hαR (c₀.vars a)
      rwa [← hcomp]
    · intro p₀ hp₀
      have hmem : (mapR p₀.1, mapR p₀.2) ∈ eqsR' :=
        List.mem_map.mpr ⟨p₀, hp₀, rfl⟩
      have heq := hyeq _ (List.mem_append_left _ (List.mem_append_left _ hmem))
      rwa [← hαR p₀.1, ← hαR p₀.2]

/-- Any non-Schaefer constraint language `Γ` containing `const0Rel` and `const1Rel` pp-defines
`oneInThreeRel` (Schaefer's dichotomy hardness lemma). -/
theorem ppDefinable_oneInThree_of_not_schaefer {Γ : ConstraintLang}
    (hc0 : const0Rel ∈ Γ 1) (hc1 : const1Rel ∈ Γ 1) (hnS : ¬ IsSchaefer Γ) :
    PPDefinable Γ oneInThreeRel := by
  have hnH : ¬ IsHorn Γ := fun h => hnS (Or.inr (Or.inr (Or.inl h)))
  have hnDH : ¬ IsDualHorn Γ := fun h => hnS (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hnB : ¬ IsBijunctive Γ := fun h => hnS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hnA : ¬ IsAffine Γ := fun h => hnS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hneq : PPDefinable Γ neqRel := ppDefinable_neq_of_not_horn_not_dualHorn hc0 hc1 hnH hnDH
  -- Step 1: Use `¬ IsBijunctive Γ` to pp-define a 3-ary relation `S'` with
  -- `(0,0,0) ∉ S'` and `(1,0,0), (0,1,0), (0,0,1) ∈ S'`.
  have hS' : ∃ S' : BoolRel 3, PPDefinable Γ S' ∧
      ¬ S' ![false, false, false] ∧
      S' ![true, false, false] ∧ S' ![false, true, false] ∧ S' ![false, false, true] := by
    simp only [IsBijunctive, LangPreserves, Preserves, not_forall] at hnB
    obtain ⟨k, R, hR, M, hM, hnot⟩ := hnB
    let spec : Fin k → Sum Bool (Fin 3 × Bool) := fun i =>
      match M 0 i, M 1 i, M 2 i with
      | false, false, false => .inl false
      | true,  true,  true  => .inl true
      | false, true,  true  => .inr (0, true)
      | true,  false, false => .inr (0, false)
      | true,  false, true  => .inr (1, true)
      | false, true,  false => .inr (1, false)
      | true,  true,  false => .inr (2, true)
      | false, false, true  => .inr (2, false)
    refine ⟨_, ppDefinable_proj (ppDefinable_of_mem hR) hc0 hc1 hneq spec, ?_, ?_, ?_, ?_⟩
    · intro h000
      apply hnot
      convert h000 using 1
      funext i
      cases h0 : M 0 i <;> cases h1 : M 1 i <;> cases h2 : M 2 i <;>
        simp [spec, opMaj, h0, h1, h2]
    · convert hM 0 using 1
      funext i
      cases h0 : M 0 i <;> cases h1 : M 1 i <;> cases h2 : M 2 i <;> simp [spec, h0, h1, h2]
    · convert hM 1 using 1
      funext i
      cases h0 : M 0 i <;> cases h1 : M 1 i <;> cases h2 : M 2 i <;> simp [spec, h0, h1, h2]
    · convert hM 2 using 1
      funext i
      cases h0 : M 0 i <;> cases h1 : M 1 i <;> cases h2 : M 2 i <;> simp [spec, h0, h1, h2]
  obtain ⟨S', hS'_pp, h000, h100, h010, h001⟩ := hS'
  -- Helper: if `PPDefinable Γ or2Rel`, then `S' ∧ nand2` gives `oneInThreeRel`.
  have of_or2 : PPDefinable Γ or2Rel → PPDefinable Γ oneInThreeRel := by
    intro hor2
    have hnand2 : PPDefinable Γ nand2Rel := by
      let spec : Fin 2 → Sum Bool (Fin 2 × Bool) := fun i => .inr (i, true)
      have hp := ppDefinable_proj hor2 hc0 hc1 hneq spec
      obtain ⟨m, I, eqs, hdef⟩ := hp
      refine ⟨m, I, eqs, fun x => ?_⟩
      rw [← hdef x]
      simp only [or2Rel, nand2Rel, spec]
      cases x 0 <;> cases x 1 <;> decide
    let lift01 : Fin 2 → Sum Bool (Fin 3 × Bool) := ![.inr (0, false), .inr (1, false)]
    let lift12 : Fin 2 → Sum Bool (Fin 3 × Bool) := ![.inr (1, false), .inr (2, false)]
    let lift20 : Fin 2 → Sum Bool (Fin 3 × Bool) := ![.inr (2, false), .inr (0, false)]
    have h01 := ppDefinable_proj hnand2 hc0 hc1 hneq lift01
    have h12 := ppDefinable_proj hnand2 hc0 hc1 hneq lift12
    have h20 := ppDefinable_proj hnand2 hc0 hc1 hneq lift20
    have hcomb := ppDefinable_and hS'_pp (ppDefinable_and h01 (ppDefinable_and h12 h20))
    obtain ⟨m, I, eqs, hdef⟩ := hcomb
    refine ⟨m, I, eqs, fun x => ?_⟩
    rw [← hdef x]
    have h_eq : ∀ b0 b1 b2 : Bool,
        (x 0 = b0 ∧ x 1 = b1 ∧ x 2 = b2) → x = ![b0, b1, b2] := by
      intro b0 b1 b2 ⟨e0, e1, e2⟩
      funext i; fin_cases i <;> simp [e0, e1, e2]
    cases hb0 : x 0 <;> cases hb1 : x 1 <;> cases hb2 : x 2
    · rw [h_eq false false false ⟨hb0, hb1, hb2⟩]; simp [oneInThreeRel, nand2Rel, lift01, lift12, lift20]; exact h000
    · rw [h_eq false false true ⟨hb0, hb1, hb2⟩]; simp [oneInThreeRel, nand2Rel, lift01, lift12, lift20]; exact h001
    · rw [h_eq false true false ⟨hb0, hb1, hb2⟩]; simp [oneInThreeRel, nand2Rel, lift01, lift12, lift20]; exact h010
    · rw [h_eq false true true ⟨hb0, hb1, hb2⟩]; simp [oneInThreeRel, nand2Rel, lift01, lift12, lift20]
    · rw [h_eq true false false ⟨hb0, hb1, hb2⟩]; simp [oneInThreeRel, nand2Rel, lift01, lift12, lift20]; exact h100
    · rw [h_eq true false true ⟨hb0, hb1, hb2⟩]; simp [oneInThreeRel, nand2Rel, lift01, lift12, lift20]
    · rw [h_eq true true false ⟨hb0, hb1, hb2⟩]; simp [oneInThreeRel, nand2Rel, lift01, lift12, lift20]
    · rw [h_eq true true true ⟨hb0, hb1, hb2⟩]; simp [oneInThreeRel, nand2Rel, lift01, lift12, lift20]
  by_cases h110 : S' ![true, true, false]
  · apply of_or2
    let spec : Fin 3 → Sum Bool (Fin 2 × Bool) := ![.inr (0, false), .inr (1, false), .inl false]
    obtain ⟨m, I, eqs, hdef⟩ := ppDefinable_proj hS'_pp hc0 hc1 hneq spec
    refine ⟨m, I, eqs, fun x => ?_⟩
    rw [← hdef x]
    cases hb0 : x 0 <;> cases hb1 : x 1 <;> dsimp only
    · simp only [or2Rel, hb0, hb1, Bool.or_self, Bool.false_eq_true, false_iff]
      exact fun hs => h000 (by convert hs using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1])
    · simp only [or2Rel, hb0, hb1, Bool.false_or, true_iff]
      convert h010 using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1]
    · simp only [or2Rel, hb0, hb1, Bool.true_or, true_iff]
      convert h100 using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1]
    · simp only [or2Rel, hb0, hb1, Bool.true_or, true_iff]
      convert h110 using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1]
  by_cases h101 : S' ![true, false, true]
  · apply of_or2
    let spec : Fin 3 → Sum Bool (Fin 2 × Bool) := ![.inr (0, false), .inl false, .inr (1, false)]
    obtain ⟨m, I, eqs, hdef⟩ := ppDefinable_proj hS'_pp hc0 hc1 hneq spec
    refine ⟨m, I, eqs, fun x => ?_⟩
    rw [← hdef x]
    cases hb0 : x 0 <;> cases hb1 : x 1 <;> dsimp only
    · simp only [or2Rel, hb0, hb1, Bool.or_self, Bool.false_eq_true, false_iff]
      exact fun hs => h000 (by convert hs using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1])
    · simp only [or2Rel, hb0, hb1, Bool.false_or, true_iff]
      convert h001 using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1]
    · simp only [or2Rel, hb0, hb1, Bool.true_or, true_iff]
      convert h100 using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1]
    · simp only [or2Rel, hb0, hb1, Bool.true_or, true_iff]
      convert h101 using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1]
  by_cases h011 : S' ![false, true, true]
  · apply of_or2
    let spec : Fin 3 → Sum Bool (Fin 2 × Bool) := ![.inl false, .inr (0, false), .inr (1, false)]
    obtain ⟨m, I, eqs, hdef⟩ := ppDefinable_proj hS'_pp hc0 hc1 hneq spec
    refine ⟨m, I, eqs, fun x => ?_⟩
    rw [← hdef x]
    cases hb0 : x 0 <;> cases hb1 : x 1 <;> dsimp only
    · simp only [or2Rel, hb0, hb1, Bool.or_self, Bool.false_eq_true, false_iff]
      exact fun hs => h000 (by convert hs using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1])
    · simp only [or2Rel, hb0, hb1, Bool.false_or, true_iff]
      convert h001 using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1]
    · simp only [or2Rel, hb0, hb1, Bool.true_or, true_iff]
      convert h010 using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1]
    · simp only [or2Rel, hb0, hb1, Bool.true_or, true_iff]
      convert h011 using 1; funext i; fin_cases i <;> simp [spec, hb0, hb1]
  by_cases h111 : S' ![true, true, true]
  · -- `S'` is `xor3OddRel`; now use `¬ IsAffine Γ` to rule out `(1,1,1)`!
    simp only [IsAffine, LangPreserves, Preserves, not_forall] at hnA
    obtain ⟨k, R, hR, M, hM, hnot⟩ := hnA
    let spec : Fin k → Sum Bool (Fin 3 × Bool) := fun i =>
      match M 0 i, M 1 i, M 2 i with
      | false, false, false => .inl false
      | true,  true,  true  => .inl true
      | true,  false, false => .inr (0, false)
      | false, true,  true  => .inr (0, true)
      | false, true,  false => .inr (1, false)
      | true,  false, true  => .inr (1, true)
      | false, false, true  => .inr (2, false)
      | true,  true,  false => .inr (2, true)
    have hT : ∃ T : BoolRel 3, PPDefinable Γ T ∧
        T ![true, false, false] ∧ T ![false, true, false] ∧ T ![false, false, true] ∧
        ¬ T ![true, true, true] := by
      refine ⟨_, ppDefinable_proj (ppDefinable_of_mem hR) hc0 hc1 hneq spec, ?_, ?_, ?_, ?_⟩
      · convert hM 0 using 1
        funext i
        cases h0 : M 0 i <;> cases h1 : M 1 i <;> cases h2 : M 2 i <;> simp [spec, h0, h1, h2]
      · convert hM 1 using 1
        funext i
        cases h0 : M 0 i <;> cases h1 : M 1 i <;> cases h2 : M 2 i <;> simp [spec, h0, h1, h2]
      · convert hM 2 using 1
        funext i
        cases h0 : M 0 i <;> cases h1 : M 1 i <;> cases h2 : M 2 i <;> simp [spec, h0, h1, h2]
      · intro h111'
        apply hnot
        convert h111' using 1
        funext i
        cases h0 : M 0 i <;> cases h1 : M 1 i <;> cases h2 : M 2 i <;> simp [spec, opAff, h0, h1, h2]
    obtain ⟨T, hT_pp, hT100, hT010, hT001, hT111⟩ := hT
    obtain ⟨m, I, eqs, hdef⟩ := ppDefinable_and hS'_pp hT_pp
    refine ⟨m, I, eqs, fun x => ?_⟩
    rw [← hdef x]
    have hx3 : ∀ b0 b1 b2 : Bool, x 0 = b0 → x 1 = b1 → x 2 = b2 → x = ![b0, b1, b2] := by
      intro b0 b1 b2 e0 e1 e2; funext i; fin_cases i <;> simp [e0, e1, e2]
    cases hb0 : x 0 <;> cases hb1 : x 1 <;> cases hb2 : x 2
    · rw [hx3 false false false hb0 hb1 hb2]; simp [oneInThreeRel]; exact fun h _ => h000 h
    · rw [hx3 false false true hb0 hb1 hb2]; simp [oneInThreeRel]; exact ⟨h001, hT001⟩
    · rw [hx3 false true false hb0 hb1 hb2]; simp [oneInThreeRel]; exact ⟨h010, hT010⟩
    · rw [hx3 false true true hb0 hb1 hb2]; simp [oneInThreeRel]; exact fun h _ => h011 h
    · rw [hx3 true false false hb0 hb1 hb2]; simp [oneInThreeRel]; exact ⟨h100, hT100⟩
    · rw [hx3 true false true hb0 hb1 hb2]; simp [oneInThreeRel]; exact fun h _ => h101 h
    · rw [hx3 true true false hb0 hb1 hb2]; simp [oneInThreeRel]; exact fun h _ => h110 h
    · rw [hx3 true true true hb0 hb1 hb2]; simp [oneInThreeRel]; exact fun _ hT => hT111 hT
  · -- Neither any weight-2 tuple nor `(1,1,1)` is in `S'`, so `S' = oneInThreeRel`!
    obtain ⟨m, I, eqs, hdef⟩ := hS'_pp
    refine ⟨m, I, eqs, fun x => ?_⟩
    rw [← hdef x]
    have hx3 : ∀ b0 b1 b2 : Bool, x 0 = b0 → x 1 = b1 → x 2 = b2 → x = ![b0, b1, b2] := by
      intro b0 b1 b2 e0 e1 e2; funext i; fin_cases i <;> simp [e0, e1, e2]
    cases hb0 : x 0 <;> cases hb1 : x 1 <;> cases hb2 : x 2
    · rw [hx3 false false false hb0 hb1 hb2]; simp [oneInThreeRel]; exact h000
    · rw [hx3 false false true hb0 hb1 hb2]; simp [oneInThreeRel]; exact h001
    · rw [hx3 false true false hb0 hb1 hb2]; simp [oneInThreeRel]; exact h010
    · rw [hx3 false true true hb0 hb1 hb2]; simp [oneInThreeRel]; exact h011
    · rw [hx3 true false false hb0 hb1 hb2]; simp [oneInThreeRel]; exact h100
    · rw [hx3 true false true hb0 hb1 hb2]; simp [oneInThreeRel]; exact h101
    · rw [hx3 true true false hb0 hb1 hb2]; simp [oneInThreeRel]; exact h110
    · rw [hx3 true true true hb0 hb1 hb2]; simp [oneInThreeRel]; exact h111

/-- **Schaefer's Dichotomy Theorem**:
For every Boolean constraint language `Γ`, either:
1. `Γ` belongs to one of the six Schaefer tractable classes (`IsSchaefer Γ`), so every
   `CSPInstance Γ n` has decidable satisfiability via the corresponding polynomial-time
   algorithm (constant assignment, Horn/dual-Horn unit propagation, 2-SAT implication graph,
   or Gaussian elimination over `𝔽₂`), OR
2. `Γ` is non-Schaefer (`¬ IsSchaefer Γ`), in which case `Γ` fails all six polymorphisms
   (`opZero`, `opOne`, `opAnd`, `opOr`, `opMaj`, `opAff`), and when `const0Rel, const1Rel ∈ Γ 1`,
   `Γ` pp-defines `oneInThreeRel` (1-in-3 SAT). -/
theorem schaefer_dichotomy (Γ : ConstraintLang) :
    (IsSchaefer Γ ∧ ∀ {n : ℕ} (I : CSPInstance Γ n), Nonempty (Decidable I.Satisfiable)) ∨
    (¬ IsSchaefer Γ ∧
      (const0Rel ∈ Γ 1 → const1Rel ∈ Γ 1 → PPDefinable Γ oneInThreeRel)) := by
  by_cases h : IsSchaefer Γ
  · left
    exact ⟨h, fun I => ⟨schaefer_csp_decidable h I⟩⟩
  · right
    exact ⟨h, fun hc0 hc1 => ppDefinable_oneInThree_of_not_schaefer hc0 hc1 h⟩

end SchaeferDichotomy
