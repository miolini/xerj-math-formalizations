module

public import Mathlib

/-!
# Tennenbaum's Theorem

This file formalizes Tennenbaum's theorem: no countable nonstandard model of Peano
arithmetic has a computable addition, and no countable nonstandard model of Peano
arithmetic has a computable successor and computable multiplication.

The proof proceeds via:
1. First-order language and axioms of Peano arithmetic (`PA_lang`, `PA_theory`),
   basic arithmetic in arbitrary models of PA, standard numerals `ι : ℕ → M`,
   and the overspill lemma.
2. Gödel's `β`-function and representability of all primitive recursive functions
   (`Nat.Primrec'`) in `PA_theory`.
3. Construction of a recursively inseparable pair `(A, B)` of r.e. sets via
   `Nat.Partrec.Code.evaln`.
4. Bounded divisibility coding using primes `ithPrime i`, overspill to a
   nonstandard bound `k*`, and decoding via Euclidean division to contradict
   recursive inseparability.
-/

@[expose] public section

open FirstOrder Language

namespace TennenbaumTheorem

section PA

/-- Function symbols of the language of Peano arithmetic: `0`, `succ`, `+`, `*`. -/
inductive PAFunc : ℕ → Type
  | zero : PAFunc 0
  | succ : PAFunc 1
  | add : PAFunc 2
  | mul : PAFunc 2
  deriving DecidableEq

/-- The first-order language of Peano arithmetic. -/
abbrev PA_lang : FirstOrder.Language :=
  ⟨PAFunc, fun _ => Empty⟩

abbrev zTerm {α : Type} {n : ℕ} : PA_lang.Term (α ⊕ Fin n) :=
  Term.func PAFunc.zero Fin.elim0

abbrev sTerm {α : Type} {n : ℕ} (t : PA_lang.Term (α ⊕ Fin n)) :
    PA_lang.Term (α ⊕ Fin n) :=
  Term.func PAFunc.succ ![t]

abbrev addTerm {α : Type} {n : ℕ} (t₁ t₂ : PA_lang.Term (α ⊕ Fin n)) :
    PA_lang.Term (α ⊕ Fin n) :=
  Term.func PAFunc.add ![t₁, t₂]

abbrev mulTerm {α : Type} {n : ℕ} (t₁ t₂ : PA_lang.Term (α ⊕ Fin n)) :
    PA_lang.Term (α ⊕ Fin n) :=
  Term.func PAFunc.mul ![t₁, t₂]

abbrev v0 {n : ℕ} : PA_lang.Term (Empty ⊕ Fin (n + 1)) :=
  Term.var (Sum.inr ⟨0, Nat.zero_lt_succ n⟩)

abbrev v1 {n : ℕ} : PA_lang.Term (Empty ⊕ Fin (n + 2)) :=
  Term.var (Sum.inr ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)

/-- Substitute a tuple of terms for the `k` bounded variables of a `PA_lang.BoundedFormula Empty k`. -/
def substFin {k m : ℕ} (φ : PA_lang.BoundedFormula Empty k)
    (ts : Fin k → PA_lang.Term (Empty ⊕ Fin m)) : PA_lang.BoundedFormula Empty m :=
  (φ.toFormula.subst (Sum.elim Empty.elim ts)).relabel (Sum.elim Sum.inl Sum.inr)

lemma realize_substFin {M : Type*} [PA_lang.Structure M] {k m : ℕ}
    (φ : PA_lang.BoundedFormula Empty k) (ts : Fin k → PA_lang.Term (Empty ⊕ Fin m))
    (v : Fin m → M) :
    (substFin φ ts).Realize Empty.elim v ↔
      φ.Realize Empty.elim (fun i => (ts i).realize (Sum.elim Empty.elim v)) := by
  simp only [substFin, BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
  have h1 : (Sum.elim Empty.elim (v ∘ Fin.castAdd 0) ∘ Sum.elim Sum.inl Sum.inr : Empty ⊕ Fin m → M) =
      Sum.elim Empty.elim v := by
    ext x; rcases x with e | i <;> rfl
  have h2 : (fun x : Empty ⊕ Fin k =>
      Term.realize (Sum.elim Empty.elim (v ∘ Fin.castAdd 0) ∘ Sum.elim Sum.inl Sum.inr) (Sum.elim Empty.elim ts x)) =
      Sum.elim Empty.elim (fun i => (ts i).realize (Sum.elim Empty.elim v)) := by
    ext x
    rcases x with e | i
    · exact Empty.elim e
    · simp only [Sum.elim_inr, h1]
  have h_nat : (v ∘ Fin.natAdd m : Fin 0 → M) = ![] := Subsingleton.elim _ _
  rw [h2, h_nat]
  change Formula.Realize φ.toFormula (Sum.elim Empty.elim fun i => (ts i).realize (Sum.elim Empty.elim v)) ↔ _
  rw [BoundedFormula.realize_toFormula]
  rfl

/-- Induction sentence for a `PA_lang.BoundedFormula Empty (n + 1)`. -/
def indSentence (n : ℕ) (φ : PA_lang.BoundedFormula Empty (n + 1)) : PA_lang.Sentence :=
  BoundedFormula.alls (n := n)
    ((substFin φ (Fin.snoc (fun i : Fin n => Term.var (Sum.inr i)) zTerm)) ⟹
      ((BoundedFormula.all
        (substFin φ (Fin.snoc (fun i : Fin n => Term.var (Sum.inr i.castSucc))
          (Term.var (Sum.inr (Fin.last n)))) ⟹
        substFin φ (Fin.snoc (fun i : Fin n => Term.var (Sum.inr i.castSucc))
          (sTerm (Term.var (Sum.inr (Fin.last n))))))) ⟹
      BoundedFormula.all
        (substFin φ (Fin.snoc (fun i : Fin n => Term.var (Sum.inr i.castSucc))
          (Term.var (Sum.inr (Fin.last n)))))))

abbrev paAxSuccNeZero : PA_lang.Sentence :=
  BoundedFormula.all (∼ (sTerm (Term.var (Sum.inr 0)) =' zTerm))

abbrev paAxSuccInj : PA_lang.Sentence :=
  BoundedFormula.alls (sTerm (Term.var (Sum.inr (0 : Fin 2))) =' sTerm (Term.var (Sum.inr (1 : Fin 2))) ⟹
    Term.var (Sum.inr (0 : Fin 2)) =' Term.var (Sum.inr (1 : Fin 2)))

abbrev paAxAddZero : PA_lang.Sentence :=
  BoundedFormula.all (addTerm (Term.var (Sum.inr 0)) zTerm =' Term.var (Sum.inr 0))

abbrev paAxAddSucc : PA_lang.Sentence :=
  BoundedFormula.alls (addTerm (Term.var (Sum.inr (0 : Fin 2))) (sTerm (Term.var (Sum.inr (1 : Fin 2)))) ='
    sTerm (addTerm (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2)))))

abbrev paAxMulZero : PA_lang.Sentence :=
  BoundedFormula.all (mulTerm (Term.var (Sum.inr 0)) zTerm =' zTerm)

abbrev paAxMulSucc : PA_lang.Sentence :=
  BoundedFormula.alls (mulTerm (Term.var (Sum.inr (0 : Fin 2))) (sTerm (Term.var (Sum.inr (1 : Fin 2)))) ='
    addTerm (mulTerm (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2))))
      (Term.var (Sum.inr (0 : Fin 2))))

/-- The theory of Peano Arithmetic (`PA`). -/
def PA_theory : PA_lang.Theory :=
  { paAxSuccNeZero, paAxSuccInj, paAxAddZero, paAxAddSucc, paAxMulZero, paAxMulSucc } ∪
  { χ | ∃ (n : ℕ) (φ : PA_lang.BoundedFormula Empty (n + 1)), χ = indSentence n φ }

section ModelOps

variable {M : Type*} [PA_lang.Structure M]

/-- Zero in a `PA_lang`-structure. -/
def paZero : M := Structure.funMap (L := PA_lang) PAFunc.zero Fin.elim0

/-- Successor in a `PA_lang`-structure. -/
def paSucc (x : M) : M := Structure.funMap (L := PA_lang) PAFunc.succ ![x]

/-- Addition in a `PA_lang`-structure. -/
def paAdd (x y : M) : M := Structure.funMap (L := PA_lang) PAFunc.add ![x, y]

/-- Multiplication in a `PA_lang`-structure. -/
def paMul (x y : M) : M := Structure.funMap (L := PA_lang) PAFunc.mul ![x, y]

/-- Standard numeral embedding `ℕ → M`. -/
def paNum (M : Type*) [PA_lang.Structure M] : ℕ → M
  | 0 => paZero
  | n + 1 => paSucc (paNum M n)

/-- Ordering `x ≤ y` defined by `∃ z, x + z = y`. -/
def paLe (x y : M) : Prop := ∃ z : M, paAdd x z = y

/-- Strict ordering `x < y` defined by `∃ z, x + succ z = y`. -/
def paLt (x y : M) : Prop := ∃ z : M, paAdd x (paSucc z) = y

/-- A `PA_lang`-structure `M` is nonstandard if some element is not a standard numeral. -/
def IsNonstandard (M : Type*) [PA_lang.Structure M] : Prop :=
  ∃ c : M, ∀ n : ℕ, paNum M n ≠ c

@[simp] private lemma realize_zTerm {n : ℕ} (e : Empty → M) (v : Fin n → M) :
    Term.realize (Sum.elim e v) zTerm = paZero := by
  simp only [Term.realize_func, paZero]; congr 1; ext i; exact Fin.elim0 i

@[simp] private lemma realize_sTerm {n : ℕ} (e : Empty → M) (v : Fin n → M) (t : PA_lang.Term (Empty ⊕ Fin n)) :
    Term.realize (Sum.elim e v) (sTerm t) =
      paSucc (Term.realize (Sum.elim e v) t) := by
  simp only [Term.realize_func, paSucc]; congr 1; ext i; fin_cases i; rfl

@[simp] private lemma realize_addTerm {n : ℕ} (e : Empty → M) (v : Fin n → M) (t₁ t₂ : PA_lang.Term (Empty ⊕ Fin n)) :
    Term.realize (Sum.elim e v) (addTerm t₁ t₂) =
      paAdd (Term.realize (Sum.elim e v) t₁) (Term.realize (Sum.elim e v) t₂) := by
  simp only [Term.realize_func, paAdd]; congr 1; ext i; fin_cases i <;> rfl

@[simp] private lemma realize_mulTerm {n : ℕ} (e : Empty → M) (v : Fin n → M) (t₁ t₂ : PA_lang.Term (Empty ⊕ Fin n)) :
    Term.realize (Sum.elim e v) (mulTerm t₁ t₂) =
      paMul (Term.realize (Sum.elim e v) t₁) (Term.realize (Sum.elim e v) t₂) := by
  simp only [Term.realize_func, paMul]; congr 1; ext i; fin_cases i <;> rfl

section Axioms

variable (hM : M ⊨ PA_theory)
include hM

lemma pa_succ_ne_zero (x : M) : paSucc x ≠ paZero := by
  have h := hM.realize_of_mem paAxSuccNeZero (Set.mem_union_left _ (by simp))
  simp only [paAxSuccNeZero, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_sTerm, realize_zTerm,
    Term.realize_var, Sum.elim_inr, Fin.snoc] at h
  exact h x

lemma pa_succ_inj {x y : M} (hxy : paSucc x = paSucc y) : x = y := by
  have h := hM.realize_of_mem paAxSuccInj (Set.mem_union_left _ (by simp))
  simp only [paAxSuccInj, Sentence.Realize, Formula.Realize, BoundedFormula.alls,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    realize_sTerm, Term.realize_var, Sum.elim_inr] at h
  have h' := h x y
  have h0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (default : Fin 0 → M) x) y 0 = x := by simp [Fin.snoc]
  have h1 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (default : Fin 0 → M) x) y 1 = y := by simp [Fin.snoc]
  rw [h0, h1] at h'
  exact h' hxy

lemma pa_add_zero (x : M) : paAdd x paZero = x := by
  have h := hM.realize_of_mem paAxAddZero (Set.mem_union_left _ (by simp))
  simp only [paAxAddZero, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, realize_addTerm, realize_zTerm,
    Term.realize_var, Sum.elim_inr] at h
  exact h x

lemma pa_add_succ (x y : M) : paAdd x (paSucc y) = paSucc (paAdd x y) := by
  have h := hM.realize_of_mem paAxAddSucc (Set.mem_union_left _ (by simp))
  simp only [paAxAddSucc, Sentence.Realize, Formula.Realize, BoundedFormula.alls,
    BoundedFormula.realize_all, BoundedFormula.realize_bdEqual, realize_addTerm, realize_sTerm,
    Term.realize_var, Sum.elim_inr] at h
  have h' := h x y
  have h0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (default : Fin 0 → M) x) y 0 = x := by simp [Fin.snoc]
  have h1 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (default : Fin 0 → M) x) y 1 = y := by simp [Fin.snoc]
  rw [h0, h1] at h'
  exact h'

lemma pa_mul_zero (x : M) : paMul x paZero = paZero := by
  have h := hM.realize_of_mem paAxMulZero (Set.mem_union_left _ (by simp))
  simp only [paAxMulZero, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, realize_mulTerm, realize_zTerm,
    Term.realize_var, Sum.elim_inr] at h
  exact h x

lemma pa_mul_succ (x y : M) : paMul x (paSucc y) = paAdd (paMul x y) x := by
  have h := hM.realize_of_mem paAxMulSucc (Set.mem_union_left _ (by simp))
  simp only [paAxMulSucc, Sentence.Realize, Formula.Realize, BoundedFormula.alls,
    BoundedFormula.realize_all, BoundedFormula.realize_bdEqual, realize_mulTerm,
    realize_addTerm, realize_sTerm, Term.realize_var, Sum.elim_inr] at h
  have h' := h x y
  have h0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (default : Fin 0 → M) x) y 0 = x := by simp [Fin.snoc]
  have h1 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (default : Fin 0 → M) x) y 1 = y := by simp [Fin.snoc]
  rw [h0, h1] at h'
  exact h'

lemma pa_ind {n : ℕ} (φ : PA_lang.BoundedFormula Empty (n + 1)) (params : Fin n → M)
    (h0 : φ.Realize Empty.elim (Fin.snoc params paZero))
    (hs : ∀ x : M, φ.Realize Empty.elim (Fin.snoc params x) → φ.Realize Empty.elim (Fin.snoc params (paSucc x))) :
    ∀ x : M, φ.Realize Empty.elim (Fin.snoc params x) := by
  have h := hM.realize_of_mem (indSentence n φ) (Set.mem_union_right _ ⟨n, φ, rfl⟩)
  dsimp only [indSentence] at h
  rw [Sentence.Realize, BoundedFormula.realize_alls] at h
  have hp := h params
  have h_def : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [h_def] at hp
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all,
    realize_substFin] at hp
  have h_z : (fun i : Fin (n + 1) => Term.realize (Sum.elim Empty.elim params)
      (Fin.snoc (α := fun _ => PA_lang.Term (Empty ⊕ Fin n))
        (fun i : Fin n => Term.var (Sum.inr i)) zTerm i)) =
      Fin.snoc params paZero := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Term.realize_var, realize_zTerm, Sum.elim_inr]
  have h_x : ∀ x : M, (fun i : Fin (n + 1) => Term.realize (Sum.elim Empty.elim (Fin.snoc params x))
      (Fin.snoc (α := fun _ => PA_lang.Term (Empty ⊕ Fin (n + 1)))
        (fun i : Fin n => Term.var (Sum.inr i.castSucc))
        (Term.var (Sum.inr (Fin.last n))) i)) =
      Fin.snoc params x := by
    intro x; ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Term.realize_var, Sum.elim_inr]
  have h_sx : ∀ x : M, (fun i : Fin (n + 1) => Term.realize (Sum.elim Empty.elim (Fin.snoc params x))
      (Fin.snoc (α := fun _ => PA_lang.Term (Empty ⊕ Fin (n + 1)))
        (fun i : Fin n => Term.var (Sum.inr i.castSucc))
        (sTerm (Term.var (Sum.inr (Fin.last n)))) i)) =
      Fin.snoc params (paSucc x) := by
    intro x; ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Term.realize_var, realize_sTerm, Sum.elim_inr]
  simp only [h_z, h_x, h_sx] at hp
  exact hp h0 hs

/-- Overspill lemma: any `PA_lang` formula satisfied by all standard numerals in a
nonstandard model of PA is also satisfied by some nonstandard element. -/
theorem overspill {n : ℕ} (φ : PA_lang.BoundedFormula Empty (n + 1)) (params : Fin n → M)
    (h_ns : IsNonstandard M)
    (h_std : ∀ k : ℕ, φ.Realize Empty.elim (Fin.snoc params (paNum M k))) :
    ∃ c : M, (∀ k : ℕ, paNum M k ≠ c) ∧ φ.Realize Empty.elim (Fin.snoc params c) := by
  by_contra h_none
  push Not at h_none
  have h_all : ∀ x : M, φ.Realize Empty.elim (Fin.snoc params x) := by
    apply pa_ind hM φ params (h_std 0)
    intro x hx
    by_contra h_bad
    have h_std_x : ¬ ∀ k : ℕ, paNum M k ≠ x := fun hns => h_none x hns hx |> False.elim
    push Not at h_std_x
    obtain ⟨k, rfl⟩ := h_std_x
    exact h_bad (h_std (k + 1))
  obtain ⟨c, hc⟩ := h_ns
  exact h_none c hc (h_all c)

/-- Induction on the single variable of a `BoundedFormula Empty 1`. -/
private lemma pa_ind1 (φ : PA_lang.BoundedFormula Empty 1)
    (h0 : φ.Realize Empty.elim ![paZero (M := M)])
    (hs : ∀ x : M, φ.Realize Empty.elim ![x] → φ.Realize Empty.elim ![paSucc x]) :
    ∀ x : M, φ.Realize Empty.elim ![x] := by
  have h := pa_ind hM φ (![] : Fin 0 → M) (by simpa [Matrix.empty_eq] using h0)
    (fun x hx => by
      have hx' : φ.Realize Empty.elim ![x] := by simpa [Matrix.empty_eq] using hx
      have hsx := hs x hx'
      simpa [Matrix.empty_eq] using hsx)
  intro x
  simpa [Matrix.empty_eq] using h x

/-- Induction with 1 parameter (`BoundedFormula Empty 2`). -/
private lemma pa_ind2 (φ : PA_lang.BoundedFormula Empty 2) (a : M)
    (h0 : φ.Realize Empty.elim ![a, paZero])
    (hs : ∀ x : M, φ.Realize Empty.elim ![a, x] → φ.Realize Empty.elim ![a, paSucc x]) :
    ∀ x : M, φ.Realize Empty.elim ![a, x] := by
  have h := pa_ind hM φ ![a]
    (by simpa [Fin.snoc] using h0)
    (fun x hx => by simpa [Fin.snoc] using hs x (by simpa [Fin.snoc] using hx))
  intro x
  simpa [Fin.snoc] using h x

/-- Induction with 2 parameters (`BoundedFormula Empty 3`). -/
private lemma pa_ind3 (φ : PA_lang.BoundedFormula Empty 3) (a b : M)
    (h0 : φ.Realize Empty.elim ![a, b, paZero])
    (hs : ∀ x : M, φ.Realize Empty.elim ![a, b, x] → φ.Realize Empty.elim ![a, b, paSucc x]) :
    ∀ x : M, φ.Realize Empty.elim ![a, b, x] := by
  have h := pa_ind hM φ ![a, b]
    (by simpa [Fin.snoc] using h0)
    (fun x hx => by simpa [Fin.snoc] using hs x (by simpa [Fin.snoc] using hx))
  intro x
  simpa [Fin.snoc] using h x

lemma pa_add_assoc (a b c : M) : paAdd (paAdd a b) c = paAdd a (paAdd b c) := by
  let φ : PA_lang.BoundedFormula Empty 3 :=
    addTerm (addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) (Term.var (Sum.inr 2)) ='
    addTerm (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2)))
  have h := pa_ind3 hM φ a b
    (by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, Term.realize_var, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply,
        Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail]
      rw [pa_add_zero hM, pa_add_zero hM])
    (fun x hx => by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] at hx ⊢
      rw [pa_add_succ hM, pa_add_succ hM, pa_add_succ hM, hx])
    c
  simpa only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply,
    Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] using h

lemma pa_zero_add (a : M) : paAdd paZero a = a := by
  let φ : PA_lang.BoundedFormula Empty 1 :=
    addTerm zTerm (Term.var (Sum.inr 0)) =' Term.var (Sum.inr 0)
  have h := pa_ind1 hM φ
    (by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, realize_zTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero]
      exact pa_add_zero hM paZero)
    (fun x hx => by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, realize_zTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero] at hx ⊢
      rw [pa_add_succ hM, hx])
    a
  simpa only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, realize_zTerm, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero] using h

lemma pa_succ_add (a b : M) : paAdd (paSucc a) b = paSucc (paAdd a b) := by
  let φ : PA_lang.BoundedFormula Empty 2 :=
    addTerm (sTerm (Term.var (Sum.inr 0))) (Term.var (Sum.inr 1)) ='
    sTerm (addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))
  have h := pa_ind2 hM φ a
    (by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, realize_sTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pa_add_zero hM, pa_add_zero hM])
    (fun x hx => by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, realize_sTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢
      rw [pa_add_succ hM, pa_add_succ hM, hx])
    b
  simpa only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, realize_sTerm, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail] using h

lemma pa_add_comm (a b : M) : paAdd a b = paAdd b a := by
  let φ : PA_lang.BoundedFormula Empty 2 :=
    addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ='
    addTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))
  have h := pa_ind2 hM φ a
    (by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pa_add_zero hM, pa_zero_add hM])
    (fun x hx => by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢
      rw [pa_add_succ hM, pa_succ_add hM, hx])
    b
  simpa only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail] using h

lemma pa_add_right_cancel {a b c : M} (h : paAdd a c = paAdd b c) : a = b := by
  let φ : PA_lang.BoundedFormula Empty 3 :=
    addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2)) ='
      addTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2)) ⟹
    Term.var (Sum.inr 0) =' Term.var (Sum.inr 1)
  have hind := pa_ind3 hM φ a b
    (fun h0 => by
      simp only [BoundedFormula.realize_bdEqual,
        realize_addTerm, Term.realize_var, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] at h0 ⊢
      rwa [pa_add_zero hM, pa_add_zero hM] at h0)
    (fun x hx hsx => by
      simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
        realize_addTerm, Term.realize_var, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] at hx hsx ⊢
      rw [pa_add_succ hM, pa_add_succ hM] at hsx
      exact hx (pa_succ_inj hM hsx))
    c
  simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    realize_addTerm, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] at hind
  exact hind h

lemma pa_add_left_cancel {a b c : M} (h : paAdd c a = paAdd c b) : a = b := by
  rw [pa_add_comm hM c a, pa_add_comm hM c b] at h
  exact pa_add_right_cancel hM h

lemma pa_left_distrib (a b c : M) : paMul a (paAdd b c) = paAdd (paMul a b) (paMul a c) := by
  let φ : PA_lang.BoundedFormula Empty 3 :=
    mulTerm (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))) ='
    addTerm (mulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))
      (mulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2)))
  have h := pa_ind3 hM φ a b
    (by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, realize_mulTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail]
      rw [pa_add_zero hM, pa_mul_zero hM, pa_add_zero hM])
    (fun x hx => by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, realize_mulTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] at hx ⊢
      rw [pa_add_succ hM, pa_mul_succ hM, pa_mul_succ hM, hx, pa_add_assoc hM])
    c
  simpa only [φ, BoundedFormula.realize_bdEqual, realize_addTerm, realize_mulTerm, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] using h

lemma pa_zero_mul (a : M) : paMul paZero a = paZero := by
  let φ : PA_lang.BoundedFormula Empty 1 :=
    mulTerm zTerm (Term.var (Sum.inr 0)) =' zTerm
  have h := pa_ind1 hM φ
    (by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_mulTerm, realize_zTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero]
      exact pa_mul_zero hM paZero)
    (fun x hx => by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_zTerm, realize_mulTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero] at hx ⊢
      rw [pa_mul_succ hM, hx, pa_add_zero hM])
    a
  simpa only [φ, BoundedFormula.realize_bdEqual, realize_mulTerm, realize_zTerm, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero] using h

lemma pa_succ_mul (a b : M) : paMul (paSucc a) b = paAdd (paMul a b) b := by
  let φ : PA_lang.BoundedFormula Empty 2 :=
    mulTerm (sTerm (Term.var (Sum.inr 0))) (Term.var (Sum.inr 1)) ='
    addTerm (mulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) (Term.var (Sum.inr 1))
  have h := pa_ind2 hM φ a
    (by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_sTerm, realize_addTerm, realize_mulTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pa_mul_zero hM, pa_mul_zero hM, pa_add_zero hM])
    (fun x hx => by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_sTerm, realize_addTerm, realize_mulTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢
      rw [pa_mul_succ hM, pa_mul_succ hM, hx, pa_add_assoc hM, pa_add_assoc hM,
        pa_add_succ hM x a, pa_add_comm hM x a, ← pa_add_succ hM a x])
    b
  simpa only [φ, BoundedFormula.realize_bdEqual, realize_sTerm, realize_addTerm, realize_mulTerm, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail] using h

lemma pa_mul_comm (a b : M) : paMul a b = paMul b a := by
  let φ : PA_lang.BoundedFormula Empty 2 :=
    mulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ='
    mulTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))
  have h := pa_ind2 hM φ a
    (by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_mulTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pa_mul_zero hM, pa_zero_mul hM])
    (fun x hx => by
      simp only [φ, BoundedFormula.realize_bdEqual, realize_mulTerm, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢
      rw [pa_mul_succ hM, pa_succ_mul hM, hx])
    b
  simpa only [φ, BoundedFormula.realize_bdEqual, realize_mulTerm, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail] using h

lemma pa_le_refl (a : M) : paLe a a :=
  ⟨paZero, pa_add_zero hM a⟩

lemma pa_le_trans {a b c : M} (hab : paLe a b) (hbc : paLe b c) : paLe a c := by
  obtain ⟨z₁, rfl⟩ := hab
  obtain ⟨z₂, rfl⟩ := hbc
  exact ⟨paAdd z₁ z₂, (pa_add_assoc hM a z₁ z₂).symm⟩

lemma pa_le_zero_iff {a : M} : paLe a paZero ↔ a = paZero := by
  constructor
  · rintro ⟨z, hz⟩
    let φ : PA_lang.BoundedFormula Empty 2 :=
      addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) =' zTerm ⟹
      Term.var (Sum.inr 0) =' zTerm
    have hind := pa_ind2 hM φ a
      (fun h0 => by
        simp only [BoundedFormula.realize_bdEqual,
          realize_zTerm, realize_addTerm, Term.realize_var, Sum.elim_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h0 ⊢
        rwa [pa_add_zero hM] at h0)
      (fun x _ hsx => by
        simp only [BoundedFormula.realize_bdEqual,
          realize_zTerm, realize_addTerm, Term.realize_var, Sum.elim_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hsx
        rw [pa_add_succ hM] at hsx
        exact False.elim (pa_succ_ne_zero hM _ hsx))
      z
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
      realize_zTerm, realize_addTerm, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hind
    exact hind hz
  · rintro rfl
    exact pa_le_refl hM paZero

lemma pa_le_antisymm {a b : M} (hab : paLe a b) (hba : paLe b a) : a = b := by
  obtain ⟨z₁, hz₁⟩ := hab
  obtain ⟨z₂, hz₂⟩ := hba
  have h : paAdd a (paAdd z₁ z₂) = paAdd a paZero := by
    rw [← pa_add_assoc hM, hz₁, hz₂, pa_add_zero hM]
  have hz : paAdd z₁ z₂ = paZero := pa_add_left_cancel hM h
  have hz₁0 : z₁ = paZero := (pa_le_zero_iff hM).mp ⟨z₂, hz⟩
  rw [← hz₁, hz₁0, pa_add_zero hM]

lemma pa_le_succ_iff {a b : M} : paLe a (paSucc b) ↔ paLe a b ∨ a = paSucc b := by
  constructor
  · rintro ⟨z, hz⟩
    let φ : PA_lang.BoundedFormula Empty 1 :=
      (Term.var (Sum.inr 0) =' zTerm) ⊔
      BoundedFormula.ex (Term.var (Sum.inr 0) =' sTerm (Term.var (Sum.inr 1)))
    have hcase := pa_ind1 hM φ
      (by
        simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
          realize_zTerm, Term.realize_var, Sum.elim_inr]
        exact Or.inl (by simp))
      (fun x _ => by
        simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
          realize_sTerm, Term.realize_var, Sum.elim_inr]
        refine Or.inr ⟨x, ?_⟩
        simp [Fin.snoc])
      z
    simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_ex, Term.realize_var, realize_zTerm, realize_sTerm, Sum.elim_inr,
      Matrix.cons_val_zero] at hcase
    rcases hcase with rfl | ⟨w, hw⟩
    · rw [pa_add_zero hM] at hz
      exact Or.inr hz
    · have h1 : Fin.snoc (α := fun _ => M) ![z] w 1 = w := by simp [Fin.snoc]
      have h0 : Fin.snoc (α := fun _ => M) ![z] w 0 = z := by simp [Fin.snoc]
      rw [h1, h0] at hw
      have hw' : z = paSucc w := hw
      rw [hw', pa_add_succ hM] at hz
      exact Or.inl ⟨w, pa_succ_inj hM hz⟩
  · rintro (⟨z, rfl⟩ | rfl)
    · exact ⟨paSucc z, pa_add_succ hM a z⟩
    · exact pa_le_refl hM (paSucc b)

lemma pa_lt_iff_le_and_ne {a b : M} : paLt a b ↔ paLe a b ∧ a ≠ b := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨paSucc z, rfl⟩, fun heq => ?_⟩
    have h : paAdd a (paSucc z) = paAdd a paZero := by
      rw [pa_add_zero hM]; exact heq.symm
    exact pa_succ_ne_zero hM z (pa_add_left_cancel hM h)
  · rintro ⟨⟨z, rfl⟩, hne⟩
    let φ : PA_lang.BoundedFormula Empty 1 :=
      (Term.var (Sum.inr 0) =' zTerm) ⊔
      BoundedFormula.ex (Term.var (Sum.inr 0) =' sTerm (Term.var (Sum.inr 1)))
    have hcase := pa_ind1 hM φ
      (by
        simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
          realize_zTerm, Term.realize_var, Sum.elim_inr]
        exact Or.inl (by simp))
      (fun x _ => by
        simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
          realize_sTerm, Term.realize_var, Sum.elim_inr]
        refine Or.inr ⟨x, ?_⟩
        simp [Fin.snoc])
      z
    simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_ex, Term.realize_var, realize_zTerm, realize_sTerm, Sum.elim_inr,
      Matrix.cons_val_zero] at hcase
    rcases hcase with rfl | ⟨w, hw⟩
    · exact False.elim (hne (pa_add_zero hM a).symm)
    · have h1 : Fin.snoc (α := fun _ => M) ![z] w 1 = w := by simp [Fin.snoc]
      have h0 : Fin.snoc (α := fun _ => M) ![z] w 0 = z := by simp [Fin.snoc]
      rw [h1, h0] at hw
      exact ⟨w, by have hw' : z = paSucc w := hw; rw [hw']⟩

lemma pa_le_total (a b : M) : paLe a b ∨ paLe b a := by
  let φ : PA_lang.BoundedFormula Empty 2 :=
    BoundedFormula.ex (addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2)) =' Term.var (Sum.inr 1)) ⊔
    BoundedFormula.ex (addTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2)) =' Term.var (Sum.inr 0))
  have hind := pa_ind2 hM φ a
    (by
      simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
        realize_addTerm, Term.realize_var, Sum.elim_inr]
      have h2 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, paZero] z 2 = z := fun z => by simp [Fin.snoc]
      have h1 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, paZero] z 1 = paZero := fun z => by simp [Fin.snoc]
      have h0 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, paZero] z 0 = a := fun z => by simp [Fin.snoc]
      simp only [h2, h1, h0]
      exact Or.inr ⟨a, pa_zero_add hM a⟩)
    (fun x hx => by
      simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_ex,
        BoundedFormula.realize_bdEqual, realize_addTerm, Term.realize_var, Sum.elim_inr] at hx ⊢
      have hx2 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, x] z 2 = z := fun z => by simp [Fin.snoc]
      have hx1 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, x] z 1 = x := fun z => by simp [Fin.snoc]
      have hx0 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, x] z 0 = a := fun z => by simp [Fin.snoc]
      have hs2 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, paSucc x] z 2 = z := fun z => by simp [Fin.snoc]
      have hs1 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, paSucc x] z 1 = paSucc x := fun z => by simp [Fin.snoc]
      have hs0 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, paSucc x] z 0 = a := fun z => by simp [Fin.snoc]
      simp only [hx2, hx1, hx0] at hx
      simp only [hs2, hs1, hs0]
      rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact Or.inl ⟨paSucc z, by
          have hz' : paAdd a z = x := hz
          change paAdd a (paSucc z) = paSucc x
          rw [pa_add_succ hM, hz']⟩
      · have hz' : paAdd x z = a := hz
        let ψ : PA_lang.BoundedFormula Empty 1 :=
          (Term.var (Sum.inr 0) =' zTerm) ⊔
          BoundedFormula.ex (Term.var (Sum.inr 0) =' sTerm (Term.var (Sum.inr 1)))
        have hcase := pa_ind1 hM ψ
          (by
            simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
              realize_zTerm, Term.realize_var, Sum.elim_inr]
            exact Or.inl (by simp))
          (fun u _ => by
            simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
              realize_sTerm, Term.realize_var, Sum.elim_inr]
            refine Or.inr ⟨u, ?_⟩
            simp [Fin.snoc])
          z
        simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
          BoundedFormula.realize_ex, Term.realize_var, realize_zTerm, realize_sTerm, Sum.elim_inr,
          Matrix.cons_val_zero] at hcase
        rcases hcase with rfl | ⟨w, hw⟩
        · rw [pa_add_zero hM] at hz'
          exact Or.inl ⟨paSucc paZero, by
            rw [pa_add_succ hM, pa_add_zero hM, hz']⟩
        · have h1 : Fin.snoc (α := fun _ => M) ![z] w 1 = w := by simp [Fin.snoc]
          have h0 : Fin.snoc (α := fun _ => M) ![z] w 0 = z := by simp [Fin.snoc]
          rw [h1, h0] at hw
          have hw' : z = paSucc w := hw
          rw [hw', pa_add_succ hM, ← pa_succ_add hM] at hz'
          exact Or.inr ⟨w, hz'⟩)
    b
  simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_addTerm, Term.realize_var, Sum.elim_inr] at hind
  have hb2 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, b] z 2 = z := fun z => by simp [Fin.snoc]
  have hb1 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, b] z 1 = b := fun z => by simp [Fin.snoc]
  have hb0 : ∀ z : M, Fin.snoc (α := fun _ => M) ![a, b] z 0 = a := fun z => by simp [Fin.snoc]
  simpa only [paLe, hb2, hb1, hb0] using hind

lemma pa_not_lt_self (a : M) : ¬ paLt a a :=
  fun h => (pa_lt_iff_le_and_ne hM).mp h |>.2 rfl

lemma pa_lt_of_lt_of_le {a b c : M} (hab : paLt a b) (hbc : paLe b c) : paLt a c := by
  obtain ⟨z₁, rfl⟩ := hab
  obtain ⟨z₂, rfl⟩ := hbc
  exact ⟨paAdd z₁ z₂, by rw [pa_add_assoc hM, pa_succ_add hM, ← pa_add_succ hM]⟩

lemma pa_lt_of_le_of_lt {a b c : M} (hab : paLe a b) (hbc : paLt b c) : paLt a c := by
  obtain ⟨z₁, rfl⟩ := hab
  obtain ⟨z₂, rfl⟩ := hbc
  exact ⟨paAdd z₁ z₂, by simp only [pa_add_succ hM, pa_add_assoc hM]⟩

lemma pa_lt_add_left {a b c : M} (h : paLt a b) : paLt (paAdd c a) (paAdd c b) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨z, pa_add_assoc hM c a (paSucc z)⟩

lemma pa_le_mul_left (a : M) {b : M} (hb : paLt paZero b) : paLe a (paMul a b) := by
  obtain ⟨z, hz⟩ := hb
  rw [pa_zero_add hM] at hz
  rw [← hz, pa_mul_succ hM, pa_add_comm hM]
  exact ⟨paMul a z, rfl⟩

lemma pa_mul_lt_mul_left {a b c : M} (hc : paLt paZero c) (hab : paLt a b) :
    paLt (paMul c a) (paMul c b) := by
  obtain ⟨z, rfl⟩ := hab
  obtain ⟨w, hw⟩ := hc
  rw [pa_zero_add hM] at hw
  rw [pa_left_distrib hM]
  exact ⟨paAdd (paMul c z) w, by rw [pa_mul_succ hM, ← hw]; simp only [pa_add_succ hM]⟩

lemma pa_div_rem_unique {d q₁ q₂ r₁ r₂ : M}
    (hr₁ : paLt r₁ d) (hr₂ : paLt r₂ d)
    (heq : paAdd (paMul d q₁) r₁ = paAdd (paMul d q₂) r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  rcases pa_le_total hM q₁ q₂ with hq | hq
  · rcases eq_or_ne q₁ q₂ with rfl | hne
    · exact ⟨rfl, pa_add_left_cancel hM heq⟩
    · have hlt : paLt q₁ q₂ := (pa_lt_iff_le_and_ne hM).mpr ⟨hq, hne⟩
      obtain ⟨z, rfl⟩ := hlt
      rw [pa_left_distrib hM, pa_mul_succ hM, pa_add_assoc hM] at heq
      have h1 : r₁ = paAdd (paAdd (paMul d z) d) r₂ := pa_add_left_cancel hM heq
      have h2 : paLe d r₁ := by
        rw [h1, pa_add_comm hM (paMul d z) d, pa_add_assoc hM]
        exact ⟨paAdd (paMul d z) r₂, rfl⟩
      exact False.elim (pa_not_lt_self hM d (pa_lt_of_le_of_lt hM h2 hr₁))
  · rcases eq_or_ne q₂ q₁ with rfl | hne
    · exact ⟨rfl, pa_add_left_cancel hM heq⟩
    · have hlt : paLt q₂ q₁ := (pa_lt_iff_le_and_ne hM).mpr ⟨hq, hne⟩
      obtain ⟨z, rfl⟩ := hlt
      rw [pa_left_distrib hM, pa_mul_succ hM, pa_add_assoc hM] at heq
      have h1 : paAdd (paAdd (paMul d z) d) r₁ = r₂ := pa_add_left_cancel hM heq
      have h2 : paLe d r₂ := by
        rw [← h1, pa_add_comm hM (paMul d z) d, pa_add_assoc hM]
        exact ⟨paAdd (paMul d z) r₁, rfl⟩
      exact False.elim (pa_not_lt_self hM d (pa_lt_of_le_of_lt hM h2 hr₂))

lemma pa_div_rem_exists (a d : M) (hd : paLt paZero d) :
    ∃ q r : M, paLt r d ∧ paAdd (paMul d q) r = a := by
  let φ : PA_lang.BoundedFormula Empty 2 :=
    BoundedFormula.ex (BoundedFormula.ex
      ((BoundedFormula.ex (addTerm (Term.var (Sum.inr 3)) (sTerm (Term.var (Sum.inr 4))) ='
        Term.var (Sum.inr 0))) ⊓
      (addTerm (mulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2))) (Term.var (Sum.inr 3)) ='
        Term.var (Sum.inr 1))))
  have hind := pa_ind2 hM φ d
    (by
      simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEqual, realize_sTerm, realize_addTerm, realize_mulTerm,
        Term.realize_var, Sum.elim_inr]
      have hs : ∀ q r w : M,
          (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paZero] q) r) w 3 = r ∧
           Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paZero] q) r) w 4 = w ∧
           Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paZero] q) r) w 0 = d) ∧
          (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paZero] q) r 0 = d ∧
           Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paZero] q) r 2 = q ∧
           Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paZero] q) r 3 = r ∧
           Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paZero] q) r 1 = paZero) :=
        fun q r w => by
          refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp [Fin.snoc]
      refine ⟨paZero, paZero, ?_, ?_⟩
      · obtain ⟨w, hw⟩ := hd
        refine ⟨w, ?_⟩
        obtain ⟨⟨h3, h4, h0⟩, _⟩ := hs paZero paZero w
        rw [h3, h4, h0]; exact hw
      · obtain ⟨_, ⟨h0, h2, h3, h1⟩⟩ := hs paZero paZero paZero
        rw [h0, h2, h3, h1, pa_mul_zero hM, pa_add_zero hM])
    (fun x hx => by
      simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEqual, realize_sTerm, realize_addTerm, realize_mulTerm,
        Term.realize_var, Sum.elim_inr] at hx ⊢
      obtain ⟨q, r, ⟨w, hw⟩, hqr⟩ := hx
      have h_x3 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, x] q) r) w 3 = r := by simp [Fin.snoc]
      have h_x4 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, x] q) r) w 4 = w := by simp [Fin.snoc]
      have h_x0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, x] q) r) w 0 = d := by simp [Fin.snoc]
      have h_y0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, x] q) r 0 = d := by simp [Fin.snoc]
      have h_y2 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, x] q) r 2 = q := by simp [Fin.snoc]
      have h_y3 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, x] q) r 3 = r := by simp [Fin.snoc]
      have h_y1 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, x] q) r 1 = x := by simp [Fin.snoc]
      rw [h_x3, h_x4, h_x0] at hw
      rw [h_y0, h_y2, h_y3, h_y1] at hqr
      have hw' : paAdd r (paSucc w) = d := hw
      let ψ : PA_lang.BoundedFormula Empty 1 :=
        (Term.var (Sum.inr 0) =' zTerm) ⊔
        BoundedFormula.ex (Term.var (Sum.inr 0) =' sTerm (Term.var (Sum.inr 1)))
      have hcase := pa_ind1 hM ψ
        (by
          simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
            realize_zTerm, Term.realize_var, Sum.elim_inr]
          exact Or.inl (by simp))
        (fun u _ => by
          simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
            realize_sTerm, Term.realize_var, Sum.elim_inr]
          refine Or.inr ⟨u, ?_⟩
          simp [Fin.snoc])
        w
      simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
        BoundedFormula.realize_ex, Term.realize_var, realize_zTerm, realize_sTerm,
        Sum.elim_inr, Matrix.cons_val_zero] at hcase
      rcases hcase with rfl | ⟨u, hu⟩
      · refine ⟨paSucc q, paZero, ?_, ?_⟩
        · obtain ⟨z, hz⟩ := hd
          refine ⟨z, ?_⟩
          have ha3 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] (paSucc q)) paZero) z 3 = paZero := by simp [Fin.snoc]
          have ha4 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] (paSucc q)) paZero) z 4 = z := by simp [Fin.snoc]
          have ha0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] (paSucc q)) paZero) z 0 = d := by simp [Fin.snoc]
          rw [ha3, ha4, ha0]; exact hz
        · have hb0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] (paSucc q)) paZero 0 = d := by simp [Fin.snoc]
          have hb2 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] (paSucc q)) paZero 2 = paSucc q := by simp [Fin.snoc]
          have hb3 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] (paSucc q)) paZero 3 = paZero := by simp [Fin.snoc]
          have hb1 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] (paSucc q)) paZero 1 = paSucc x := by simp [Fin.snoc]
          rw [hb0, hb2, hb3, hb1, pa_add_zero hM, pa_mul_succ hM]
          nth_rw 2 [← hw']
          rw [← pa_add_assoc hM, hqr, pa_add_succ hM, pa_add_zero hM]
      · have h1 : Fin.snoc (α := fun _ => M) ![w] u 1 = u := by simp [Fin.snoc]
        have h0 : Fin.snoc (α := fun _ => M) ![w] u 0 = w := by simp [Fin.snoc]
        rw [h1, h0] at hu
        change w = paSucc u at hu
        refine ⟨q, paSucc r, ⟨u, ?_⟩, ?_⟩
        · have ha3 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] q) (paSucc r)) u 3 = paSucc r := by simp [Fin.snoc]
          have ha4 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] q) (paSucc r)) u 4 = u := by simp [Fin.snoc]
          have ha0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] q) (paSucc r)) u 0 = d := by simp [Fin.snoc]
          rw [ha3, ha4, ha0]
          change paAdd (paSucc r) (paSucc u) = d
          rw [pa_succ_add hM, ← pa_add_succ hM, ← hu, hw']
        · have hb0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] q) (paSucc r) 0 = d := by simp [Fin.snoc]
          have hb2 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] q) (paSucc r) 2 = q := by simp [Fin.snoc]
          have hb3 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] q) (paSucc r) 3 = paSucc r := by simp [Fin.snoc]
          have hb1 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, paSucc x] q) (paSucc r) 1 = paSucc x := by simp [Fin.snoc]
          rw [hb0, hb2, hb3, hb1]
          change paAdd (paMul d q) (paSucc r) = paSucc x
          rw [pa_add_succ hM, hqr])
    a
  simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_sTerm, realize_addTerm, realize_mulTerm,
    Term.realize_var, Sum.elim_inr] at hind
  obtain ⟨q, r, ⟨w, hw⟩, hqr⟩ := hind
  have ha3 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, a] q) r) w 3 = r := by simp [Fin.snoc]
  have ha4 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, a] q) r) w 4 = w := by simp [Fin.snoc]
  have ha0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, a] q) r) w 0 = d := by simp [Fin.snoc]
  have hb0 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, a] q) r 0 = d := by simp [Fin.snoc]
  have hb2 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, a] q) r 2 = q := by simp [Fin.snoc]
  have hb3 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, a] q) r 3 = r := by simp [Fin.snoc]
  have hb1 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![d, a] q) r 1 = a := by simp [Fin.snoc]
  rw [ha3, ha4, ha0] at hw
  rw [hb0, hb2, hb3, hb1] at hqr
  exact ⟨q, r, ⟨w, hw⟩, hqr⟩

lemma paNum_add (m n : ℕ) : paNum M (m + n) = paAdd (paNum M m) (paNum M n) := by
  induction n with
  | zero => exact (pa_add_zero hM (paNum M m)).symm
  | succ n ih =>
    change paSucc (paNum M (m + n)) = paAdd (paNum M m) (paSucc (paNum M n))
    rw [pa_add_succ hM, ih]

lemma paNum_mul (m n : ℕ) : paNum M (m * n) = paMul (paNum M m) (paNum M n) := by
  induction n with
  | zero => exact (pa_mul_zero hM (paNum M m)).symm
  | succ n ih =>
    change paNum M (m * n + m) = paMul (paNum M m) (paSucc (paNum M n))
    rw [paNum_add hM, pa_mul_succ hM, ih]

lemma paNum_inj : Function.Injective (paNum M) := by
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim (pa_succ_ne_zero hM (paNum M n) h.symm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (pa_succ_ne_zero hM (paNum M m) h)
    | succ n => exact congrArg Nat.succ (ih (pa_succ_inj hM h))

lemma paNum_lt {m n : ℕ} (h : m < n) : paLt (paNum M m) (paNum M n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  exact ⟨paNum M k, (paNum_add hM m (k + 1)).symm⟩

lemma paLe_paNum_iff {x : M} {n : ℕ} : paLe x (paNum M n) ↔ ∃ k ≤ n, x = paNum M k := by
  constructor
  · induction n generalizing x with
    | zero =>
      intro hx
      exact ⟨0, le_rfl, (pa_le_zero_iff hM).mp hx⟩
    | succ n ih =>
      intro hx
      rcases (pa_le_succ_iff hM).mp hx with hle | rfl
      · obtain ⟨k, hk, rfl⟩ := ih hle
        exact ⟨k, Nat.le_succ_of_le hk, rfl⟩
      · exact ⟨n + 1, le_rfl, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨paNum M d, (paNum_add hM k d).symm⟩

lemma paLt_paNum_iff {x : M} {n : ℕ} : paLt x (paNum M n) ↔ ∃ k < n, x = paNum M k := by
  constructor
  · intro hlt
    obtain ⟨hle, hne⟩ := (pa_lt_iff_le_and_ne hM).mp hlt
    obtain ⟨k, hk, rfl⟩ := (paLe_paNum_iff hM).mp hle
    refine ⟨k, lt_of_le_of_ne hk ?_, rfl⟩
    intro heq
    exact hne (congrArg (paNum M) heq)
  · rintro ⟨k, hk, rfl⟩
    exact paNum_lt hM hk

lemma paNum_lt_of_nonstandard {c : M} (hc : ∀ n : ℕ, paNum M n ≠ c) (n : ℕ) :
    paLt (paNum M n) c := by
  rcases pa_le_total hM (paNum M n) c with hle | hle
  · exact (pa_lt_iff_le_and_ne hM).mpr ⟨hle, hc n⟩
  · obtain ⟨k, _, heq⟩ := (paLe_paNum_iff hM).mp hle
    exact False.elim (hc k heq.symm)

end Axioms

end ModelOps

end PA

section GodelBeta

/-- Gödel's `β`-function in `ℕ`: `β(a, b, i) = a % (1 + (i + 1) * b)`. -/
def godelBeta (a b i : ℕ) : ℕ :=
  a % (1 + (i + 1) * b)

/-- Gödel's `β`-function lemma: every finite sequence `s : Fin k → ℕ` is coded by
some pair `(a, b)`. -/
theorem godelBeta_spec (k : ℕ) (s : Fin k → ℕ) :
    ∃ a b : ℕ, ∀ i : Fin k, godelBeta a b i = s i := by
  let M₀ : ℕ := Nat.factorial (max k (Finset.univ.sup s) + 1)
  have hM₀_pos : 0 < M₀ := Nat.factorial_pos _
  let modFn : Fin k → ℕ := fun i => 1 + (i.1 + 1) * M₀
  have h_coprime : (List.finRange k).Pairwise (Function.onFun Nat.Coprime modFn) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    apply Nat.coprime_of_dvd
    intro p hp hpi hpj
    dsimp only [modFn] at hpi hpj
    change p ∣ 1 + (i + 1) * M₀ at hpi
    change p ∣ 1 + (j + 1) * M₀ at hpj
    have h_diff : (j - i) * M₀ + (1 + (i + 1) * M₀) = 1 + (j + 1) * M₀ := by
      have : j + 1 = (j - i) + (i + 1) := by omega
      rw [this]; ring
    have hp_diff : p ∣ (j - i) * M₀ := by
      have := Nat.dvd_sub hpj hpi
      rwa [show 1 + (j + 1) * M₀ - (1 + (i + 1) * M₀) = (j - i) * M₀ by
        rw [← h_diff]; omega] at this
    rcases hp.dvd_mul.mp hp_diff with hpd | hpM
    · have h_ji_le : j - i ≤ max k (Finset.univ.sup s) + 1 := by
        simp only [List.length_finRange] at hj
        omega
      have hdvd : j - i ∣ M₀ := Nat.dvd_factorial (by omega) h_ji_le
      have hpM' := hpd.trans hdvd
      have hp1 : p ∣ 1 := by
        have := Nat.dvd_sub hpi (hpM'.mul_left (i + 1))
        simpa [modFn, Nat.add_sub_cancel] using this
      exact hp.not_dvd_one hp1
    · have hp1 : p ∣ 1 := by
        have := Nat.dvd_sub hpi (hpM.mul_left (i + 1))
        simpa [modFn, Nat.add_sub_cancel] using this
      exact hp.not_dvd_one hp1
  let a := (Nat.chineseRemainderOfList s modFn (List.finRange k) h_coprime).1
  refine ⟨a, M₀, fun i => ?_⟩
  have hmod := (Nat.chineseRemainderOfList s modFn (List.finRange k) h_coprime).2 i
    (List.mem_finRange i)
  have h_lt : s i < modFn i := by
    have h1 : s i ≤ Finset.univ.sup s := Finset.le_sup (Finset.mem_univ i)
    have h2 : Finset.univ.sup s < M₀ := by
      have := Nat.self_le_factorial (max k (Finset.univ.sup s) + 1)
      omega
    have h3 : M₀ ≤ (i.1 + 1) * M₀ := Nat.le_mul_of_pos_left M₀ (Nat.succ_pos _)
    dsimp only [modFn]
    omega
  dsimp only [godelBeta]
  change a % modFn i = s i
  rw [hmod, Nat.mod_eq_of_lt h_lt]

end GodelBeta

section Representability

/-- Formula `x < y` in `PA_lang` with free variables `x, y` at indices `0, 1`
(total context `n + 2`). -/
private def ltFormula {n : ℕ} (t₁ t₂ : PA_lang.Term (Empty ⊕ Fin n)) :
    PA_lang.BoundedFormula Empty n :=
  BoundedFormula.ex
    (addTerm (t₁.liftAt 1 n) (sTerm (Term.var (Sum.inr (Fin.last n)))) =' t₂.liftAt 1 n)

private lemma realize_ltFormula {M : Type*} [PA_lang.Structure M] {n : ℕ}
    (v : Fin n → M) (t₁ t₂ : PA_lang.Term (Empty ⊕ Fin n)) :
    (ltFormula t₁ t₂).Realize Empty.elim v ↔
      paLt (t₁.realize (Sum.elim Empty.elim v)) (t₂.realize (Sum.elim Empty.elim v)) := by
  simp only [ltFormula, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_addTerm, realize_sTerm, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  have h_lift : ∀ (z : M) (t : PA_lang.Term (Empty ⊕ Fin n)),
      (t.liftAt 1 n).realize (Sum.elim Empty.elim (Fin.snoc v z)) =
      t.realize (Sum.elim Empty.elim v) := by
    intro z t
    rw [Term.realize_liftAt]
    congr 1; ext x; rcases x with e | i
    · rfl
    · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, i.isLt, ↓reduceIte]
      rw [show Fin.castAdd 1 i = i.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
  constructor
  · rintro ⟨z, hz⟩
    rw [h_lift, h_lift] at hz
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [h_lift, h_lift]
    exact hz

/-- Formula `a % b = r` (with `b > 0` and `r < b`): `∃ q, q * b + r = a ∧ r < b`. -/
private def modFormula {n : ℕ} (a b r : PA_lang.Term (Empty ⊕ Fin n)) :
    PA_lang.BoundedFormula Empty n :=
  BoundedFormula.ex
    ((addTerm (mulTerm (b.liftAt 1 n) (Term.var (Sum.inr (Fin.last n)))) (r.liftAt 1 n) ='
      a.liftAt 1 n) ⊓
     ltFormula (r.liftAt 1 n) (b.liftAt 1 n))

private lemma realize_liftAt_snoc {M : Type*} [PA_lang.Structure M] {n : ℕ}
    (v : Fin n → M) (z : M) (t : PA_lang.Term (Empty ⊕ Fin n)) :
    (t.liftAt 1 n).realize (Sum.elim Empty.elim (Fin.snoc v z)) =
      t.realize (Sum.elim Empty.elim v) := by
  rw [Term.realize_liftAt]
  congr 1; ext x; rcases x with e | i
  · rfl
  · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, i.isLt, ↓reduceIte]
    rw [show Fin.castAdd 1 i = i.castSucc from Fin.ext rfl, Fin.snoc_castSucc]

private lemma realize_modFormula {M : Type*} [PA_lang.Structure M] {n : ℕ}
    (v : Fin n → M) (a b r : PA_lang.Term (Empty ⊕ Fin n)) :
    (modFormula a b r).Realize Empty.elim v ↔
      ∃ q : M, paAdd (paMul (b.realize (Sum.elim Empty.elim v)) q)
        (r.realize (Sum.elim Empty.elim v)) = a.realize (Sum.elim Empty.elim v) ∧
        paLt (r.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) := by
  simp only [modFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_addTerm, realize_mulTerm, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, realize_ltFormula, realize_liftAt_snoc]

/-- Formula `godelBeta a b i = r`. -/
private def betaFormula {n : ℕ} (a b i r : PA_lang.Term (Empty ⊕ Fin n)) :
    PA_lang.BoundedFormula Empty n :=
  modFormula a (addTerm (sTerm zTerm) (mulTerm (sTerm i) b)) r

private lemma realize_betaFormula {M : Type*} [PA_lang.Structure M]
    (_hM : M ⊨ PA_theory) {n : ℕ} (v : Fin n → M) (a b i r : PA_lang.Term (Empty ⊕ Fin n)) :
    (betaFormula a b i r).Realize Empty.elim v ↔
      ∃ q : M, paAdd (paMul (paAdd (paSucc paZero) (paMul (paSucc (i.realize (Sum.elim Empty.elim v)))
        (b.realize (Sum.elim Empty.elim v)))) q) (r.realize (Sum.elim Empty.elim v)) =
          a.realize (Sum.elim Empty.elim v) ∧
        paLt (r.realize (Sum.elim Empty.elim v))
          (paAdd (paSucc paZero) (paMul (paSucc (i.realize (Sum.elim Empty.elim v)))
            (b.realize (Sum.elim Empty.elim v)))) := by
  simp only [betaFormula, realize_modFormula, realize_zTerm, realize_sTerm, realize_addTerm, realize_mulTerm]

private lemma betaFormula_std {M : Type*} [PA_lang.Structure M] (hM : M ⊨ PA_theory)
    (a b i r : ℕ) :
    (∃ q : M, paAdd (paMul (paAdd (paSucc paZero) (paMul (paSucc (paNum M i)) (paNum M b))) q)
      (paNum M r) = paNum M a ∧
      paLt (paNum M r) (paAdd (paSucc paZero) (paMul (paSucc (paNum M i)) (paNum M b)))) ↔
      godelBeta a b i = r := by
  have hd_eq : paAdd (paSucc paZero) (paMul (paSucc (paNum M i)) (paNum M b)) =
      paNum M (1 + (i + 1) * b) := by
    change paAdd (paNum M 1) (paMul (paNum M (i + 1)) (paNum M b)) = paNum M (1 + (i + 1) * b)
    rw [← paNum_mul hM, ← paNum_add hM]
  rw [hd_eq]
  constructor
  · rintro ⟨q, h1, h2⟩
    have h_nat : paAdd (paMul (paNum M (1 + (i + 1) * b)) (paNum M (a / (1 + (i + 1) * b))))
        (paNum M (a % (1 + (i + 1) * b))) = paNum M a := by
      rw [← paNum_mul hM, ← paNum_add hM, Nat.div_add_mod]
    have hr_nat : paLt (paNum M (a % (1 + (i + 1) * b))) (paNum M (1 + (i + 1) * b)) :=
      paNum_lt hM (Nat.mod_lt a (by omega))
    have h_uniq := (pa_div_rem_unique hM h2 hr_nat (h1.trans h_nat.symm)).2
    exact (paNum_inj hM h_uniq).symm
  · rintro rfl
    refine ⟨paNum M (a / (1 + (i + 1) * b)), ?_, paNum_lt hM (Nat.mod_lt a (by omega))⟩
    dsimp only [godelBeta]
    rw [← paNum_mul hM, ← paNum_add hM, Nat.div_add_mod]

private lemma betaFormula_unique {M : Type*} [PA_lang.Structure M] (hM : M ⊨ PA_theory)
    (a b i r₁ r₂ : M)
    (h₁ : ∃ q : M, paAdd (paMul (paAdd (paSucc paZero) (paMul (paSucc i) b)) q) r₁ = a ∧
      paLt r₁ (paAdd (paSucc paZero) (paMul (paSucc i) b)))
    (h₂ : ∃ q : M, paAdd (paMul (paAdd (paSucc paZero) (paMul (paSucc i) b)) q) r₂ = a ∧
      paLt r₂ (paAdd (paSucc paZero) (paMul (paSucc i) b))) :
    r₁ = r₂ := by
  obtain ⟨q₁, hq₁, hr₁⟩ := h₁
  obtain ⟨q₂, hq₂, hr₂⟩ := h₂
  exact (pa_div_rem_unique hM hr₁ hr₂ (hq₁.trans hq₂.symm)).2

/-- Representation of a function `f : List.Vector ℕ n → ℕ` in `PA_lang`:
`φ : PA_lang.BoundedFormula Empty (n + 1)` such that in every model `M ⊨ PA_theory`,
`φ` defines the graph of `f` on standard numerals. -/
def Represents {n : ℕ} (f : List.Vector ℕ n → ℕ)
    (φ : PA_lang.BoundedFormula Empty (n + 1)) : Prop :=
  ∀ (M : Type) [PA_lang.Structure M], M ⊨ PA_theory →
    ∀ (v : Fin n → ℕ) (y : M),
      φ.Realize Empty.elim (Fin.snoc (paNum M ∘ v) y) ↔ y = paNum M (f (List.Vector.ofFn v))

private def exs {m : ℕ} : (k : ℕ) → PA_lang.BoundedFormula Empty (m + k) → PA_lang.BoundedFormula Empty m
  | 0, φ => φ
  | k + 1, φ => exs k (BoundedFormula.ex φ)

private lemma realize_exs {M : Type*} [PA_lang.Structure M] {m k : ℕ}
    (φ : PA_lang.BoundedFormula Empty (m + k)) (v : Fin m → M) :
    (exs k φ).Realize Empty.elim v ↔ ∃ w : Fin k → M, φ.Realize Empty.elim (Fin.append v w) := by
  induction k with
  | zero =>
    simp only [exs]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 2
      ext i
      rw [show i = Fin.castAdd 0 i from Fin.ext rfl, Fin.append_left]
      exact congrArg v (Fin.ext rfl)
    · rintro ⟨w, hw⟩
      convert hw using 2
      ext i
      rw [show i = Fin.castAdd 0 i from Fin.ext rfl, Fin.append_left]
      exact congrArg v (Fin.ext rfl)
  | succ k ih =>
    simp only [exs, ih, BoundedFormula.realize_ex]
    constructor
    · rintro ⟨w, a, ha⟩
      refine ⟨Fin.snoc w a, ?_⟩
      convert ha using 2
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [show Fin.last (m.add k) = Fin.natAdd m (Fin.last k) from Fin.ext rfl, Fin.append_right]
        rw [← show Fin.last (m + k) = Fin.natAdd m (Fin.last k) from Fin.ext rfl, Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
        · rw [show (Fin.castAdd k i₁).castSucc = Fin.castAdd (k + 1) i₁ from Fin.ext rfl,
            Fin.append_left, Fin.append_left]
        · rw [show (Fin.natAdd m i₂).castSucc = Fin.natAdd m i₂.castSucc from Fin.ext rfl,
            Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
    · rintro ⟨w, hw⟩
      refine ⟨fun i => w i.castSucc, w (Fin.last k), ?_⟩
      convert hw using 2
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, show Fin.last (m + k) = Fin.natAdd m (Fin.last k) from Fin.ext rfl,
          Fin.append_right]
      · rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
        · rw [show (Fin.castAdd k i₁).castSucc = Fin.castAdd (k + 1) i₁ from Fin.ext rfl,
            Fin.append_left, Fin.append_left]
        · rw [show (Fin.natAdd m i₂).castSucc = Fin.natAdd m i₂.castSucc from Fin.ext rfl,
            Fin.append_right, Fin.append_right]

private def bigAnd {m : ℕ} : (n : ℕ) → (Fin n → PA_lang.BoundedFormula Empty m) → PA_lang.BoundedFormula Empty m
  | 0, _ => ⊤
  | n + 1, fs => bigAnd n (fun i => fs i.castSucc) ⊓ fs (Fin.last n)

private lemma realize_bigAnd {M : Type*} [PA_lang.Structure M] {m n : ℕ}
    (fs : Fin n → PA_lang.BoundedFormula Empty m) (v : Fin m → M) :
    (bigAnd n fs).Realize Empty.elim v ↔ ∀ i : Fin n, (fs i).Realize Empty.elim v := by
  induction n with
  | zero => simp [bigAnd]
  | succ n ih =>
    simp only [bigAnd, BoundedFormula.realize_inf, ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact Fin.lastCases h2 h1 i
    · intro h
      exact ⟨fun i => h i.castSucc, h (Fin.last n)⟩

/-- Every primitive recursive function (`Nat.Primrec'`) is representable in `PA_theory`. -/
theorem primrec'_representable :
    ∀ {n : ℕ} {f : List.Vector ℕ n → ℕ}, Nat.Primrec' f →
      ∃ φ : PA_lang.BoundedFormula Empty (n + 1), Represents f φ := by
  intro n f hf
  induction hf with
  | zero =>
    refine ⟨Term.var (Sum.inr 0) =' zTerm, fun M _ _ v y => ?_⟩
    simp only [BoundedFormula.realize_bdEqual, realize_zTerm, Term.realize_var, Sum.elim_inr, paNum]
    rfl
  | succ =>
    refine ⟨Term.var (Sum.inr 1) =' sTerm (Term.var (Sum.inr 0)), fun M _ _ v y => ?_⟩
    simp only [BoundedFormula.realize_bdEqual, realize_sTerm, Term.realize_var, Sum.elim_inr,
      paNum, List.Vector.head_ofFn]
    have h1 : Fin.snoc (α := fun _ => M) (paNum M ∘ v) y 1 = y := by simp [Fin.snoc]
    have h0 : Fin.snoc (α := fun _ => M) (paNum M ∘ v) y 0 = paNum M (v 0) := by simp [Fin.snoc]
    rw [h1, h0]
  | @get n i =>
    refine ⟨Term.var (Sum.inr (Fin.last n)) =' Term.var (Sum.inr i.castSucc), fun M _ _ v y => ?_⟩
    simp [List.Vector.get_ofFn]
  | @comp m n f g hf hg ihf ihg =>
    choose φf hφf using ihf
    choose φg hφg using ihg
    let φf' : PA_lang.BoundedFormula Empty (m + 1 + n) :=
      substFin φf (Fin.snoc (fun i : Fin n => Term.var (Sum.inr ⟨m + 1 + i.1, by omega⟩))
        (Term.var (Sum.inr ⟨m, by omega⟩)))
    let φg' : Fin n → PA_lang.BoundedFormula Empty (m + 1 + n) := fun i =>
      substFin (φg i) (Fin.snoc (fun j : Fin m => Term.var (Sum.inr ⟨j.1, by omega⟩))
        (Term.var (Sum.inr ⟨m + 1 + i.1, by omega⟩)))
    refine ⟨exs n (bigAnd n φg' ⊓ φf'), fun M _ hM v y => ?_⟩
    simp only [realize_exs, BoundedFormula.realize_inf, realize_bigAnd]
    have h_f_realize : ∀ ys : Fin n → M,
        φf'.Realize Empty.elim (Fin.append (Fin.snoc (paNum M ∘ v) y) ys) ↔
          φf.Realize Empty.elim (Fin.snoc ys y) := by
      intro ys
      simp only [φf', realize_substFin]
      apply Iff.of_eq; congr 1
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, Term.realize_var, Sum.elim_inr]
        rw [show (⟨m, by omega⟩ : Fin (m + 1 + n)) = Fin.castAdd n (Fin.last m) from rfl,
          Fin.append_left, Fin.snoc_last]
      · simp only [Fin.snoc_castSucc, Term.realize_var, Sum.elim_inr]
        rw [show (⟨m + 1 + j.1, by omega⟩ : Fin (m + 1 + n)) = Fin.natAdd (m + 1) j from rfl,
          Fin.append_right]
    have h_g_realize : ∀ (i : Fin n) (ys : Fin n → M),
        (φg' i).Realize Empty.elim (Fin.append (Fin.snoc (paNum M ∘ v) y) ys) ↔
          (φg i).Realize Empty.elim (Fin.snoc (paNum M ∘ v) (ys i)) := by
      intro i ys
      simp only [φg', realize_substFin]
      apply Iff.of_eq; congr 1
      ext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.snoc_last, Term.realize_var, Sum.elim_inr]
        rw [show (⟨m + 1 + i.1, by omega⟩ : Fin (m + 1 + n)) = Fin.natAdd (m + 1) i from rfl,
          Fin.append_right]
      · simp only [Fin.snoc_castSucc, Term.realize_var, Sum.elim_inr]
        rw [show (⟨j'.1, by omega⟩ : Fin (m + 1 + n)) = Fin.castAdd n j'.castSucc from rfl,
          Fin.append_left, Fin.snoc_castSucc]
    constructor
    · rintro ⟨ys, hgs, hf_sat⟩
      have hys : ∀ i : Fin n, ys i = paNum M (g i (List.Vector.ofFn v)) := fun i =>
        (hφg i M hM v (ys i)).mp ((h_g_realize i ys).mp (hgs i))
      have hys_fun : ys = paNum M ∘ (fun i => g i (List.Vector.ofFn v)) := funext hys
      rw [h_f_realize, hys_fun] at hf_sat
      have h_res := (hφf M hM (fun i => g i (List.Vector.ofFn v)) y).mp hf_sat
      simpa [List.Vector.ofFn] using h_res
    · rintro rfl
      refine ⟨paNum M ∘ (fun i => g i (List.Vector.ofFn v)), ?_, ?_⟩
      · intro i
        rw [h_g_realize]
        exact (hφg i M hM v _).mpr rfl
      · rw [h_f_realize]
        exact (hφf M hM _ _).mpr (by simp)
  | @prec n f g hf hg ihf ihg =>
    obtain ⟨φf, hφf⟩ := ihf
    obtain ⟨φg, hφg⟩ := ihg
    -- Context: `k` (0), `v_0..v_{n-1}` (1..n), `y` (n+1), `a` (n+2), `b` (n+3).
    let φ_base : PA_lang.BoundedFormula Empty (n + 4) :=
      BoundedFormula.ex
        ((substFin φf (Fin.snoc (fun i : Fin n => Term.var (Sum.inr ⟨i.1 + 1, by omega⟩))
          (Term.var (Sum.inr (Fin.last (n + 4)))))) ⊓
         betaFormula (Term.var (Sum.inr ⟨n + 2, by omega⟩))
           (Term.var (Sum.inr ⟨n + 3, by omega⟩)) zTerm
           (Term.var (Sum.inr (Fin.last (n + 4)))))
    -- Step: ∀ i < k, ∃ z z', beta(a, b, i, z) ∧ φg(i, z, v, z') ∧ beta(a, b, i + 1, z')
    -- Context inside ∀ i, ∃ z, ∃ z': n + 4 + 3 = n + 7 (i at n+4, z at n+5, z' at n+6).
    let φ_step : PA_lang.BoundedFormula Empty (n + 4) :=
      BoundedFormula.all
        (ltFormula (Term.var (Sum.inr (Fin.last (n + 4)))) (Term.var (Sum.inr ⟨0, by omega⟩)) ⟹
         BoundedFormula.ex (BoundedFormula.ex
          (betaFormula (Term.var (Sum.inr ⟨n + 2, by omega⟩))
            (Term.var (Sum.inr ⟨n + 3, by omega⟩))
            (Term.var (Sum.inr ⟨n + 4, by omega⟩))
            (Term.var (Sum.inr ⟨n + 5, by omega⟩)) ⊓
           (substFin φg (Fin.snoc
            (Fin.cons (Term.var (Sum.inr ⟨n + 4, by omega⟩))
              (Fin.cons (Term.var (Sum.inr ⟨n + 5, by omega⟩))
                (fun j : Fin n => Term.var (Sum.inr ⟨j.1 + 1, by omega⟩))))
            (Term.var (Sum.inr ⟨n + 6, by omega⟩))) ⊓
           betaFormula (Term.var (Sum.inr ⟨n + 2, by omega⟩))
            (Term.var (Sum.inr ⟨n + 3, by omega⟩))
            (sTerm (Term.var (Sum.inr ⟨n + 4, by omega⟩)))
            (Term.var (Sum.inr ⟨n + 6, by omega⟩))))))
    let φ_end : PA_lang.BoundedFormula Empty (n + 4) :=
      betaFormula (Term.var (Sum.inr ⟨n + 2, by omega⟩))
        (Term.var (Sum.inr ⟨n + 3, by omega⟩))
        (Term.var (Sum.inr ⟨0, by omega⟩))
        (Term.var (Sum.inr ⟨n + 1, by omega⟩))
    refine ⟨BoundedFormula.ex (BoundedFormula.ex (φ_base ⊓ φ_step ⊓ φ_end)), fun M _ hM v y => ?_⟩
    let k₀ := v 0
    let v_tail : Fin n → ℕ := fun i => v i.succ
    let recFn : ℕ → ℕ := fun i =>
      Nat.rec (f (List.Vector.ofFn v_tail)) (fun m ih => g (m ::ᵥ ih ::ᵥ List.Vector.ofFn v_tail)) i
    have h_rec_eq : (List.Vector.ofFn v).head.rec (f (List.Vector.ofFn v).tail)
        (fun m ih => g (m ::ᵥ ih ::ᵥ (List.Vector.ofFn v).tail)) = recFn k₀ := by
      have h1 : (List.Vector.ofFn v).head = k₀ := List.Vector.head_ofFn v
      have h2 : (List.Vector.ofFn v).tail = List.Vector.ofFn v_tail := by
        ext i; simp [v_tail]
      dsimp only [recFn]
      rw [h1, h2]
    dsimp only
    rw [h_rec_eq]
    simp only [φ_base, φ_step, φ_end, BoundedFormula.realize_ex, BoundedFormula.realize_inf]
    -- Helper to evaluate Fin.snoc (Fin.snoc (Fin.snoc (paNum M ∘ v) y) a) b at indices
    let ctx (a b : M) : Fin (n + 4) → M := Fin.snoc (Fin.snoc (Fin.snoc (paNum M ∘ v) y) a) b
    have h_ctx0 : ∀ a b, ctx a b ⟨0, by omega⟩ = paNum M k₀ := fun a b => by
      dsimp only [ctx]
      rw [show (⟨0, by omega⟩ : Fin (n + 4)) = (((0 : Fin (n + 1)).castSucc).castSucc).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rfl
    have h_ctx_v : ∀ a b (j : Fin n), ctx a b ⟨j.1 + 1, by omega⟩ = paNum M (v_tail j) := fun a b j => by
      dsimp only [ctx]
      rw [show (⟨j.1 + 1, by omega⟩ : Fin (n + 4)) = ((j.succ.castSucc).castSucc).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rfl
    have h_ctx_y : ∀ a b, ctx a b ⟨n + 1, by omega⟩ = y := fun a b => by
      dsimp only [ctx]
      rw [show (⟨n + 1, by omega⟩ : Fin (n + 4)) = ((Fin.last (n + 1)).castSucc).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have h_ctx_a : ∀ a b, ctx a b ⟨n + 2, by omega⟩ = a := fun a b => by
      dsimp only [ctx]
      rw [show (⟨n + 2, by omega⟩ : Fin (n + 4)) = (Fin.last (n + 2)).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_last]
    have h_ctx_b : ∀ a b, ctx a b ⟨n + 3, by omega⟩ = b := fun a b => by
      dsimp only [ctx]
      rw [show (⟨n + 3, by omega⟩ : Fin (n + 4)) = Fin.last (n + 3) from rfl,
        Fin.snoc_last]
    constructor
    · rintro ⟨a, b, ⟨⟨⟨z₀, hz₀_f, hz₀_b⟩, h_step⟩, h_end⟩⟩
      have hz₀_eq : z₀ = paNum M (recFn 0) := by
        simp only [realize_substFin] at hz₀_f
        have h_v : (fun i : Fin (n + 1) =>
            Term.realize (Sum.elim Empty.elim (Fin.snoc (ctx a b) z₀))
              (Fin.snoc (α := fun _ => PA_lang.Term (Empty ⊕ Fin (n + 5)))
                (fun i : Fin n => Term.var (Sum.inr ⟨i.1 + 1, by omega⟩))
                (Term.var (Sum.inr (Fin.last (n + 4)))) i)) =
            Fin.snoc (paNum M ∘ v_tail) z₀ := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_last, Term.realize_var]
          · simp only [Fin.snoc_castSucc, Term.realize_var, Sum.elim_inr]
            rw [show (⟨j.1 + 1, by omega⟩ : Fin (n + 5)) = (⟨j.1 + 1, by omega⟩ : Fin (n + 4)).castSucc from rfl,
              Fin.snoc_castSucc, h_ctx_v]
            rfl
        rw [h_v] at hz₀_f
        exact (hφf M hM v_tail z₀).mp hz₀_f
      rw [hz₀_eq] at hz₀_b
      have ha0 : Fin.snoc (α := fun _ => M) (ctx a b) (paNum M (recFn 0)) ⟨n + 2, by omega⟩ = a := by
        rw [show (⟨n + 2, by omega⟩ : Fin (n + 5)) = (⟨n + 2, by omega⟩ : Fin (n + 4)).castSucc from rfl,
          Fin.snoc_castSucc, h_ctx_a]
      have hb0 : Fin.snoc (α := fun _ => M) (ctx a b) (paNum M (recFn 0)) ⟨n + 3, by omega⟩ = b := by
        rw [show (⟨n + 3, by omega⟩ : Fin (n + 5)) = (⟨n + 3, by omega⟩ : Fin (n + 4)).castSucc from rfl,
          Fin.snoc_castSucc, h_ctx_b]
      dsimp only [ctx] at ha0 hb0
      rw [realize_betaFormula hM] at hz₀_b
      simp only [Term.realize_var, realize_zTerm, Sum.elim_inr,
        Fin.snoc_last, ha0, hb0, paZero] at hz₀_b
      have h_beta_all : ∀ i ≤ k₀,
          ∃ q : M, paAdd (paMul (paAdd (paSucc paZero) (paMul (paSucc (paNum M i)) b)) q)
            (paNum M (recFn i)) = a ∧
            paLt (paNum M (recFn i)) (paAdd (paSucc paZero) (paMul (paSucc (paNum M i)) b)) := by
        intro i hi
        induction i with
        | zero => simpa [paZero, paNum] using hz₀_b
        | succ i ih =>
          have hi_lt : i < k₀ := hi
          have h_ih := ih (Nat.le_of_lt hi_lt)
          simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_ltFormula,
            BoundedFormula.realize_ex, BoundedFormula.realize_inf, Term.realize_var, Sum.elim_inr,
            Fin.snoc_last] at h_step
          have h_lt_M : paLt (paNum M i) (Fin.snoc (α := fun _ => M) (ctx a b) (paNum M i) ⟨0, by omega⟩) := by
            rw [show (⟨0, by omega⟩ : Fin (n + 5)) = (⟨0, by omega⟩ : Fin (n + 4)).castSucc from rfl,
              Fin.snoc_castSucc, h_ctx0]
            exact paNum_lt hM hi_lt
          obtain ⟨z, z', hz_b, hz_g, hz'_b⟩ := h_step (paNum M i) h_lt_M
          rw [realize_betaFormula hM] at hz_b hz'_b
          simp only [Term.realize_var, realize_sTerm, Sum.elim_inr] at hz_b hz'_b
          have ha_snoc : ∀ u v w : M, Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx a b) u) v) w ⟨n + 2, by omega⟩ = a := fun u v w => by
            rw [show (⟨n + 2, by omega⟩ : Fin (n + 7)) = (((⟨n + 2, by omega⟩ : Fin (n + 4)).castSucc).castSucc).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, h_ctx_a]
          have hb_snoc : ∀ u v w : M, Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx a b) u) v) w ⟨n + 3, by omega⟩ = b := fun u v w => by
            rw [show (⟨n + 3, by omega⟩ : Fin (n + 7)) = (((⟨n + 3, by omega⟩ : Fin (n + 4)).castSucc).castSucc).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, h_ctx_b]
          have h4_snoc : ∀ u v w : M, Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx a b) u) v) w ⟨n + 4, by omega⟩ = u := fun u v w => by
            rw [show (⟨n + 4, by omega⟩ : Fin (n + 7)) = ((Fin.last (n + 4)).castSucc).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          have h5_snoc : ∀ u v w : M, Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx a b) u) v) w ⟨n + 5, by omega⟩ = v := fun u v w => by
            rw [show (⟨n + 5, by omega⟩ : Fin (n + 7)) = (Fin.last (n + 5)).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_last]
          have h6_snoc : ∀ u v w : M, Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx a b) u) v) w ⟨n + 6, by omega⟩ = w := fun u v w => by
            rw [show (⟨n + 6, by omega⟩ : Fin (n + 7)) = Fin.last (n + 6) from rfl, Fin.snoc_last]
          dsimp only [ctx] at ha_snoc hb_snoc h4_snoc h5_snoc h6_snoc
          simp only [ha_snoc, hb_snoc, h4_snoc, h5_snoc, h6_snoc] at hz_b hz'_b
          have hz_eq : z = paNum M (recFn i) := betaFormula_unique hM a b (paNum M i) z (paNum M (recFn i)) hz_b h_ih
          rw [hz_eq] at hz_g
          simp only [realize_substFin] at hz_g
          have h_v : (fun j : Fin (n + 3) =>
              Term.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (ctx a b) (paNum M i)) (paNum M (recFn i))) z'))
                (Fin.snoc (α := fun _ => PA_lang.Term (Empty ⊕ Fin (n + 7)))
                  (Fin.cons (Term.var (Sum.inr ⟨n + 4, by omega⟩))
                    (Fin.cons (Term.var (Sum.inr ⟨n + 5, by omega⟩))
                      (fun j : Fin n => Term.var (Sum.inr ⟨j.1 + 1, by omega⟩))))
                  (Term.var (Sum.inr ⟨n + 6, by omega⟩)) j)) =
              Fin.snoc (paNum M ∘ (fun j : Fin (n + 2) =>
                Fin.cons (α := fun _ => ℕ) i (Fin.cons (α := fun _ => ℕ) (recFn i) v_tail) j)) z' := by
            ext j
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [Fin.snoc_last, Term.realize_var, Sum.elim_inr]
              rw [show (⟨n + 6, by omega⟩ : Fin (n + 7)) = Fin.last (n + 6) from rfl, Fin.snoc_last]
            · rw [Fin.snoc_castSucc]
              refine Fin.cases ?_ (fun j'' => ?_) j'
              · simp only [Fin.cons_zero, Term.realize_var, Sum.elim_inr]
                rw [show (⟨n + 4, by omega⟩ : Fin (n + 7)) = ((Fin.last (n + 4)).castSucc).castSucc from rfl,
                  Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
                rfl
              · refine Fin.cases ?_ (fun j''' => ?_) j''
                · simp only [Fin.cons_succ, Fin.cons_zero, Term.realize_var, Sum.elim_inr]
                  rw [show (⟨n + 5, by omega⟩ : Fin (n + 7)) = (Fin.last (n + 5)).castSucc from rfl,
                    Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
                  rfl
                · simp only [Fin.cons_succ, Term.realize_var, Sum.elim_inr]
                  rw [show (⟨j'''.1 + 1, by omega⟩ : Fin (n + 7)) = (((⟨j'''.1 + 1, by omega⟩ : Fin (n + 4)).castSucc).castSucc).castSucc from rfl,
                    Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, h_ctx_v, Fin.snoc_castSucc]
                  rfl
          rw [h_v] at hz_g
          have hz'_eq := (hφg M hM _ z').mp hz_g
          have h_vec_eq : List.Vector.ofFn (fun j : Fin (n + 2) => Fin.cons i (Fin.cons (recFn i) v_tail) j) =
              i ::ᵥ recFn i ::ᵥ List.Vector.ofFn v_tail := by
            ext j
            refine Fin.cases rfl (fun j' => ?_) j
            refine Fin.cases rfl (fun j'' => ?_) j'
            simp
          rw [h_vec_eq] at hz'_eq
          rw [hz'_eq] at hz'_b
          exact hz'_b
      rw [realize_betaFormula hM] at h_end
      have h_ca := h_ctx_a a b; have h_cb := h_ctx_b a b; have h_c0 := h_ctx0 a b; have h_cy := h_ctx_y a b
      dsimp only [ctx] at h_ca h_cb h_c0 h_cy
      simp only [Term.realize_var, Sum.elim_inr, h_ca, h_cb, h_c0, h_cy] at h_end
      exact betaFormula_unique hM a b (paNum M k₀) y (paNum M (recFn k₀)) h_end (h_beta_all k₀ le_rfl)
    · rintro rfl
      obtain ⟨a₀, b₀, hab₀⟩ := godelBeta_spec (k₀ + 1) (fun i => recFn i.1)
      refine ⟨paNum M a₀, paNum M b₀, ⟨⟨⟨paNum M (recFn 0), ?_, ?_⟩, ?_⟩, ?_⟩⟩
      · simp only [realize_substFin]
        have h_v : (fun i : Fin (n + 1) =>
            Term.realize (Sum.elim Empty.elim (Fin.snoc (ctx (paNum M a₀) (paNum M b₀)) (paNum M (recFn 0))))
              (Fin.snoc (α := fun _ => PA_lang.Term (Empty ⊕ Fin (n + 5)))
                (fun i : Fin n => Term.var (Sum.inr ⟨i.1 + 1, by omega⟩))
                (Term.var (Sum.inr (Fin.last (n + 4)))) i)) =
            Fin.snoc (paNum M ∘ v_tail) (paNum M (recFn 0)) := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_last, Term.realize_var]
          · simp only [Fin.snoc_castSucc, Term.realize_var, Sum.elim_inr]
            rw [show (⟨j.1 + 1, by omega⟩ : Fin (n + 5)) = (⟨j.1 + 1, by omega⟩ : Fin (n + 4)).castSucc from rfl,
              Fin.snoc_castSucc, h_ctx_v]
            rfl
        rw [h_v]
        exact (hφf M hM v_tail _).mpr rfl
      · have ha0 : Fin.snoc (α := fun _ => M) (ctx (paNum M a₀) (paNum M b₀)) (paNum M (recFn 0)) ⟨n + 2, by omega⟩ = paNum M a₀ := by
          rw [show (⟨n + 2, by omega⟩ : Fin (n + 5)) = (⟨n + 2, by omega⟩ : Fin (n + 4)).castSucc from rfl,
            Fin.snoc_castSucc, h_ctx_a]
        have hb0 : Fin.snoc (α := fun _ => M) (ctx (paNum M a₀) (paNum M b₀)) (paNum M (recFn 0)) ⟨n + 3, by omega⟩ = paNum M b₀ := by
          rw [show (⟨n + 3, by omega⟩ : Fin (n + 5)) = (⟨n + 3, by omega⟩ : Fin (n + 4)).castSucc from rfl,
            Fin.snoc_castSucc, h_ctx_b]
        dsimp only [ctx] at ha0 hb0
        have h_beta0 := (betaFormula_std hM a₀ b₀ 0 (recFn 0)).mpr (hab₀ ⟨0, Nat.zero_lt_succ k₀⟩)
        rw [realize_betaFormula hM]
        simp only [Term.realize_var, realize_zTerm, Sum.elim_inr,
          Fin.snoc_last, ha0, hb0]
        simpa only [paZero, paNum] using h_beta0
      · simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_ltFormula,
          BoundedFormula.realize_ex, BoundedFormula.realize_inf, Term.realize_var, Sum.elim_inr,
          Fin.snoc_last]
        intro i hi
        rw [show (⟨0, by omega⟩ : Fin (n + 5)) = (⟨0, by omega⟩ : Fin (n + 4)).castSucc from rfl,
          Fin.snoc_castSucc] at hi
        have h_ctx0' := h_ctx0 (paNum M a₀) (paNum M b₀)
        dsimp only [ctx] at h_ctx0'
        rw [h_ctx0'] at hi
        obtain ⟨i₀, hi₀, rfl⟩ := (paLt_paNum_iff hM).mp hi
        refine ⟨paNum M (recFn i₀), paNum M (recFn (i₀ + 1)), ?_, ?_, ?_⟩
        · have ha_snoc : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx (paNum M a₀) (paNum M b₀)) (paNum M i₀)) (paNum M (recFn i₀))) (paNum M (recFn (i₀ + 1))) ⟨n + 2, by omega⟩ = paNum M a₀ := by
            rw [show (⟨n + 2, by omega⟩ : Fin (n + 7)) = (((⟨n + 2, by omega⟩ : Fin (n + 4)).castSucc).castSucc).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, h_ctx_a]
          have hb_snoc : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx (paNum M a₀) (paNum M b₀)) (paNum M i₀)) (paNum M (recFn i₀))) (paNum M (recFn (i₀ + 1))) ⟨n + 3, by omega⟩ = paNum M b₀ := by
            rw [show (⟨n + 3, by omega⟩ : Fin (n + 7)) = (((⟨n + 3, by omega⟩ : Fin (n + 4)).castSucc).castSucc).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, h_ctx_b]
          have h4_snoc : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx (paNum M a₀) (paNum M b₀)) (paNum M i₀)) (paNum M (recFn i₀))) (paNum M (recFn (i₀ + 1))) ⟨n + 4, by omega⟩ = paNum M i₀ := by
            rw [show (⟨n + 4, by omega⟩ : Fin (n + 7)) = ((Fin.last (n + 4)).castSucc).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          have h5_snoc : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx (paNum M a₀) (paNum M b₀)) (paNum M i₀)) (paNum M (recFn i₀))) (paNum M (recFn (i₀ + 1))) ⟨n + 5, by omega⟩ = paNum M (recFn i₀) := by
            rw [show (⟨n + 5, by omega⟩ : Fin (n + 7)) = (Fin.last (n + 5)).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_last]
          dsimp only [ctx] at ha_snoc hb_snoc h4_snoc h5_snoc
          have h_beta_i := (betaFormula_std hM a₀ b₀ i₀ (recFn i₀)).mpr (hab₀ ⟨i₀, Nat.lt_succ_of_lt hi₀⟩)
          rw [realize_betaFormula hM]
          simp only [Term.realize_var, Sum.elim_inr, ha_snoc, hb_snoc, h4_snoc, h5_snoc]
          exact h_beta_i
        · simp only [realize_substFin]
          have h_v : (fun j : Fin (n + 3) =>
              Term.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (ctx (paNum M a₀) (paNum M b₀)) (paNum M i₀)) (paNum M (recFn i₀))) (paNum M (recFn (i₀ + 1)))))
                (Fin.snoc (α := fun _ => PA_lang.Term (Empty ⊕ Fin (n + 7)))
                  (Fin.cons (Term.var (Sum.inr ⟨n + 4, by omega⟩))
                    (Fin.cons (Term.var (Sum.inr ⟨n + 5, by omega⟩))
                      (fun j : Fin n => Term.var (Sum.inr ⟨j.1 + 1, by omega⟩))))
                  (Term.var (Sum.inr ⟨n + 6, by omega⟩)) j)) =
              Fin.snoc (paNum M ∘ (fun j : Fin (n + 2) =>
                Fin.cons (α := fun _ => ℕ) i₀ (Fin.cons (α := fun _ => ℕ) (recFn i₀) v_tail) j)) (paNum M (recFn (i₀ + 1))) := by
            ext j
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [Fin.snoc_last, Term.realize_var, Sum.elim_inr]
              rw [show (⟨n + 6, by omega⟩ : Fin (n + 7)) = Fin.last (n + 6) from rfl, Fin.snoc_last]
            · rw [Fin.snoc_castSucc]
              refine Fin.cases ?_ (fun j'' => ?_) j'
              · simp only [Fin.cons_zero, Term.realize_var, Sum.elim_inr]
                rw [show (⟨n + 4, by omega⟩ : Fin (n + 7)) = ((Fin.last (n + 4)).castSucc).castSucc from rfl,
                  Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
                rfl
              · refine Fin.cases ?_ (fun j''' => ?_) j''
                · simp only [Fin.cons_succ, Fin.cons_zero, Term.realize_var, Sum.elim_inr]
                  rw [show (⟨n + 5, by omega⟩ : Fin (n + 7)) = (Fin.last (n + 5)).castSucc from rfl,
                    Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
                  rfl
                · simp only [Fin.cons_succ, Term.realize_var, Sum.elim_inr]
                  rw [show (⟨j'''.1 + 1, by omega⟩ : Fin (n + 7)) = (((⟨j'''.1 + 1, by omega⟩ : Fin (n + 4)).castSucc).castSucc).castSucc from rfl,
                    Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, h_ctx_v, Fin.snoc_castSucc]
                  rfl
          rw [h_v]
          exact (hφg M hM _ _).mpr rfl
        · have ha_snoc : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx (paNum M a₀) (paNum M b₀)) (paNum M i₀)) (paNum M (recFn i₀))) (paNum M (recFn (i₀ + 1))) ⟨n + 2, by omega⟩ = paNum M a₀ := by
            rw [show (⟨n + 2, by omega⟩ : Fin (n + 7)) = (((⟨n + 2, by omega⟩ : Fin (n + 4)).castSucc).castSucc).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, h_ctx_a]
          have hb_snoc : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx (paNum M a₀) (paNum M b₀)) (paNum M i₀)) (paNum M (recFn i₀))) (paNum M (recFn (i₀ + 1))) ⟨n + 3, by omega⟩ = paNum M b₀ := by
            rw [show (⟨n + 3, by omega⟩ : Fin (n + 7)) = (((⟨n + 3, by omega⟩ : Fin (n + 4)).castSucc).castSucc).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, h_ctx_b]
          have h4_snoc : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx (paNum M a₀) (paNum M b₀)) (paNum M i₀)) (paNum M (recFn i₀))) (paNum M (recFn (i₀ + 1))) ⟨n + 4, by omega⟩ = paNum M i₀ := by
            rw [show (⟨n + 4, by omega⟩ : Fin (n + 7)) = ((Fin.last (n + 4)).castSucc).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          have h6_snoc : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (ctx (paNum M a₀) (paNum M b₀)) (paNum M i₀)) (paNum M (recFn i₀))) (paNum M (recFn (i₀ + 1))) ⟨n + 6, by omega⟩ = paNum M (recFn (i₀ + 1)) := by
            rw [show (⟨n + 6, by omega⟩ : Fin (n + 7)) = Fin.last (n + 6) from rfl, Fin.snoc_last]
          dsimp only [ctx] at ha_snoc hb_snoc h4_snoc h6_snoc
          have h_beta_i1 := (betaFormula_std hM a₀ b₀ (i₀ + 1) (recFn (i₀ + 1))).mpr (hab₀ ⟨i₀ + 1, Nat.succ_lt_succ hi₀⟩)
          rw [realize_betaFormula hM]
          simp only [Term.realize_var, realize_sTerm, Sum.elim_inr, ha_snoc, hb_snoc, h4_snoc, h6_snoc]
          simpa only [paSucc, paNum] using h_beta_i1
      · have h_beta_k := (betaFormula_std hM a₀ b₀ k₀ (recFn k₀)).mpr (hab₀ ⟨k₀, Nat.lt_succ_self k₀⟩)
        have h_ca := h_ctx_a (paNum M a₀) (paNum M b₀)
        have h_cb := h_ctx_b (paNum M a₀) (paNum M b₀)
        have h_c0 := h_ctx0 (paNum M a₀) (paNum M b₀)
        have h_cy := h_ctx_y (paNum M a₀) (paNum M b₀)
        dsimp only [ctx] at h_ca h_cb h_c0 h_cy
        rw [realize_betaFormula hM]
        simp only [Term.realize_var, Sum.elim_inr, h_ca, h_cb, h_c0, h_cy]
        exact h_beta_k

lemma primrec₁_representable {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ φ : PA_lang.BoundedFormula Empty 2,
      ∀ (M : Type) [PA_lang.Structure M], M ⊨ PA_theory →
        ∀ (x : ℕ) (y : M), φ.Realize Empty.elim ![paNum M x, y] ↔ y = paNum M (f x) := by
  have hf' : Nat.Primrec' (fun v : List.Vector ℕ 1 => f v.head) :=
    Nat.Primrec'.of_prim (hf.comp Primrec.vector_head)
  obtain ⟨φ, hφ⟩ := primrec'_representable hf'
  refine ⟨φ, fun M _ hM x y => ?_⟩
  have h := hφ M hM (fun _ => x) y
  have h_snoc : Fin.snoc (paNum M ∘ fun _ : Fin 1 => x) y = ![paNum M x, y] := by
    ext i; fin_cases i <;> rfl
  rw [h_snoc] at h
  have h_head : (List.Vector.ofFn fun _ : Fin 1 => x).head = x := rfl
  dsimp only at h
  rw [h_head] at h
  exact h

lemma primrec₂_representable {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ φ : PA_lang.BoundedFormula Empty 3,
      ∀ (M : Type) [PA_lang.Structure M], M ⊨ PA_theory →
        ∀ (x₁ x₂ : ℕ) (y : M), φ.Realize Empty.elim ![paNum M x₁, paNum M x₂, y] ↔ y = paNum M (f x₁ x₂) := by
  have hf' : Nat.Primrec' (fun v : List.Vector ℕ 2 => f (v.get 0) (v.get 1)) :=
    Nat.Primrec'.of_prim (hf.comp (Primrec.vector_get.comp Primrec.id (Primrec.const 0))
      (Primrec.vector_get.comp Primrec.id (Primrec.const 1)))
  obtain ⟨φ, hφ⟩ := primrec'_representable hf'
  refine ⟨φ, fun M _ hM x₁ x₂ y => ?_⟩
  have h := hφ M hM ![x₁, x₂] y
  have h_snoc : Fin.snoc (paNum M ∘ ![x₁, x₂]) y = ![paNum M x₁, paNum M x₂, y] := by
    ext i; fin_cases i <;> rfl
  rw [h_snoc] at h
  simpa [List.Vector.get_ofFn] using h

end Representability

section PrimesAndInseparable

def hasDivisorBelow (q k : ℕ) : ℕ :=
  k.rec 0 fun d ih => if 2 ≤ d ∧ d < q ∧ q % d = 0 then 1 else ih

lemma primrec₂_hasDivisorBelow : Primrec₂ hasDivisorBelow := by
  refine (Primrec.nat_rec (Primrec.const (α := ℕ) 0)
    (Primrec.cond
      (Primrec₂.comp Primrec.and (Primrec.nat_le.decide.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
        (Primrec₂.comp Primrec.and (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
          (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))))
      (Primrec.const 1) (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun p => ?_
  dsimp only [hasDivisorBelow]
  intro b; congr 2; funext d ih; simp

lemma hasDivisorBelow_iff {q k : ℕ} :
    hasDivisorBelow q k = 1 ↔ ∃ d, 2 ≤ d ∧ d < q ∧ d < k ∧ q % d = 0 := by
  induction k with
  | zero => simp [hasDivisorBelow]
  | succ k ih =>
    dsimp only [hasDivisorBelow]
    split_ifs with h
    · exact ⟨fun _ => ⟨k, h.1, h.2.1, Nat.lt_succ_self k, h.2.2⟩, fun _ => rfl⟩
    · change hasDivisorBelow q k = 1 ↔ _
      rw [ih]
      constructor
      · rintro ⟨d, hd2, hdq, hdk, hmod⟩
        exact ⟨d, hd2, hdq, Nat.lt_succ_of_lt hdk, hmod⟩
      · rintro ⟨d, hd2, hdq, hdk, hmod⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hdk) with hlt | rfl
        · exact ⟨d, hd2, hdq, hlt, hmod⟩
        · exact False.elim (h ⟨hd2, hdq, hmod⟩)

def isPrimeBool (q : ℕ) : ℕ :=
  if 2 ≤ q ∧ hasDivisorBelow q q = 0 then 1 else 0

lemma primrec_isPrimeBool : Primrec isPrimeBool := by
  unfold isPrimeBool
  refine (Primrec.cond
    (Primrec₂.comp Primrec.and (Primrec.nat_le.decide.comp (Primrec.const 2) Primrec.id)
      (Primrec.eq.decide.comp (primrec₂_hasDivisorBelow.comp Primrec.id Primrec.id) (Primrec.const 0)))
    (Primrec.const 1) (Primrec.const 0)).of_eq fun q => ?_
  simp

lemma isPrimeBool_eq_one_iff {q : ℕ} : isPrimeBool q = 1 ↔ Nat.Prime q := by
  unfold isPrimeBool
  have h01 : ∀ k, hasDivisorBelow q k = 0 ∨ hasDivisorBelow q k = 1 := by
    intro k; induction k with
    | zero => left; rfl
    | succ k ih =>
      change (if 2 ≤ k ∧ k < q ∧ q % k = 0 then 1 else hasDivisorBelow q k) = 0 ∨
        (if 2 ≤ k ∧ k < q ∧ q % k = 0 then 1 else hasDivisorBelow q k) = 1
      split_ifs <;> simp [ih]
  split_ifs with h
  · simp only [true_iff]
    rw [Nat.prime_def_lt']
    refine ⟨h.1, fun d hd2 hdq hdvd => ?_⟩
    have h1 : hasDivisorBelow q q = 1 := hasDivisorBelow_iff.mpr ⟨d, hd2, hdq, hdq, Nat.mod_eq_zero_of_dvd hdvd⟩
    omega
  · simp only [false_iff]
    intro hp
    apply h
    refine ⟨hp.two_le, ?_⟩
    rcases h01 q with h0 | h1
    · exact h0
    · obtain ⟨d, hd2, hdq, _, hmod⟩ := hasDivisorBelow_iff.mp h1
      exact False.elim (hp.not_dvd_one (by
        have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod)
        omega))

def factFun (n : ℕ) : ℕ :=
  n.rec 1 fun k ih => (k + 1) * ih

lemma factFun_eq (n : ℕ) : factFun n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n + 1) * factFun n = Nat.factorial (n + 1)
    rw [Nat.factorial_succ, ih]

lemma primrec_factFun : Primrec factFun := by
  unfold factFun
  refine Primrec.nat_rec₁ 1 ?_
  exact (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂

/-- `nextPrime p` returns a prime strictly greater than `p`. -/
def nextPrime (p : ℕ) : ℕ :=
  (factFun p + 2).rec 0 fun q ih => if p < q ∧ isPrimeBool q = 1 then q else ih

lemma primrec_nextPrime : Primrec nextPrime := by
  refine (Primrec.nat_rec' (Primrec₂.comp Primrec.nat_add primrec_factFun (Primrec.const 2))
    (Primrec.const (α := ℕ) 0)
    (Primrec.cond
      (Primrec₂.comp Primrec.and (Primrec.nat_lt.decide.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.eq.decide.comp (primrec_isPrimeBool.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 1)))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun p => ?_
  simp only [nextPrime, Bool.cond_eq_ite, decide_eq_true_eq, Bool.and_eq_true]

lemma nextPrime_spec (p : ℕ) : p < nextPrime p ∧ Nat.Prime (nextPrime p) := by
  let q₀ := (Nat.factorial p + 1).minFac
  have hq₀_prime : Nat.Prime q₀ := Nat.minFac_prime (by have := Nat.factorial_pos p; omega)
  have hq₀_dvd : q₀ ∣ Nat.factorial p + 1 := Nat.minFac_dvd _
  have hq₀_gt : p < q₀ := by
    by_contra hle
    have h1 : q₀ ∣ Nat.factorial p := Nat.dvd_factorial hq₀_prime.pos (Nat.le_of_not_lt hle)
    have h2 : q₀ ∣ 1 := (Nat.dvd_add_right h1).mp hq₀_dvd
    exact hq₀_prime.not_dvd_one h2
  have hq₀_le : q₀ ≤ Nat.factorial p + 1 := Nat.minFac_le (by omega)
  have h_gen : ∀ k, (∃ q < k, p < q ∧ Nat.Prime q) →
      p < (k.rec 0 fun q ih => if p < q ∧ isPrimeBool q = 1 then q else ih) ∧
      Nat.Prime (k.rec 0 fun q ih => if p < q ∧ isPrimeBool q = 1 then q else ih) := by
    intro k hk
    induction k with
    | zero => obtain ⟨q, hq, _⟩ := hk; omega
    | succ k ih =>
      dsimp only
      split_ifs with h
      · exact ⟨h.1, isPrimeBool_eq_one_iff.mp h.2⟩
      · apply ih
        obtain ⟨q, hqk, hqp, hqp_prime⟩ := hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hqk) with hlt | rfl
        · exact ⟨q, hlt, hqp, hqp_prime⟩
        · exact False.elim (h ⟨hqp, isPrimeBool_eq_one_iff.mpr hqp_prime⟩)
  exact h_gen (factFun p + 2) ⟨q₀, by rw [factFun_eq]; omega, hq₀_gt, hq₀_prime⟩

/-- Primitive recursive enumeration of strictly increasing primes `ithPrime 0 = 2 < ithPrime 1 < ...`. -/
def ithPrime (n : ℕ) : ℕ :=
  n.rec 2 fun _ p => nextPrime p

lemma primrec_ithPrime : Primrec ithPrime := by
  unfold ithPrime
  exact Primrec.nat_rec₁ 2 (primrec_nextPrime.comp Primrec.snd).to₂

lemma ithPrime_prime (n : ℕ) : Nat.Prime (ithPrime n) := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n => exact (nextPrime_spec (ithPrime n)).2

lemma ithPrime_strictMono : StrictMono ithPrime := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  exact (nextPrime_spec (ithPrime n)).1

/-- R.e. set `A = { c | ∃ t, (ofNat Code c).evaln t c = some 0 }`. -/
def insepA : Set ℕ :=
  { c : ℕ | ∃ t : ℕ, (Denumerable.ofNat Nat.Partrec.Code c).evaln t c = some 0 }

/-- R.e. set `B = { c | ∃ t y, y ≠ 0 ∧ (ofNat Code c).evaln t c = some y }`. -/
def insepB : Set ℕ :=
  { c : ℕ | ∃ t y : ℕ, y ≠ 0 ∧ (Denumerable.ofNat Nat.Partrec.Code c).evaln t c = some y }

private def evalnA (c t : ℕ) : ℕ :=
  if (Denumerable.ofNat Nat.Partrec.Code c).evaln t c = some 0 then 1 else 0

private def evalnB (c t : ℕ) : ℕ :=
  if (Denumerable.ofNat Nat.Partrec.Code c).evaln t c = none then 0
  else if (Denumerable.ofNat Nat.Partrec.Code c).evaln t c = some 0 then 0 else 1

private lemma primrec₂_evalnA : Primrec₂ evalnA := by
  unfold evalnA
  refine Primrec.ite ?_ (Primrec.const 1) (Primrec.const 0)
  have hev : Primrec fun p : ℕ × ℕ => (Denumerable.ofNat Nat.Partrec.Code p.1).evaln p.2 p.1 :=
    Nat.Partrec.Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair Primrec.snd (Primrec.ofNat Nat.Partrec.Code |>.comp Primrec.fst)) Primrec.fst)
  exact Primrec.eq.comp hev (Primrec.const (some 0))

private lemma primrec₂_evalnB : Primrec₂ evalnB := by
  unfold evalnB
  have hev : Primrec fun p : ℕ × ℕ => (Denumerable.ofNat Nat.Partrec.Code p.1).evaln p.2 p.1 :=
    Nat.Partrec.Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair Primrec.snd (Primrec.ofNat Nat.Partrec.Code |>.comp Primrec.fst)) Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp hev (Primrec.const none)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp hev (Primrec.const (some 0))) (Primrec.const 0) (Primrec.const 1))

lemma insepA_disjoint_insepB : Disjoint insepA insepB := by
  rw [Set.disjoint_left]
  rintro c ⟨t₁, ht₁⟩ ⟨t₂, _y, hy, ht₂⟩
  have h1 : 0 ∈ (Denumerable.ofNat Nat.Partrec.Code c).eval c := Nat.Partrec.Code.evaln_sound ht₁
  have h2 : _y ∈ (Denumerable.ofNat Nat.Partrec.Code c).eval c := Nat.Partrec.Code.evaln_sound ht₂
  exact hy (Part.mem_unique h1 h2).symm

/-- `insepA` and `insepB` are recursively inseparable: no computable set separates them. -/
theorem insepA_insepB_inseparable :
    ¬ ∃ S : Set ℕ, ComputablePred (fun n => n ∈ S) ∧ insepA ⊆ S ∧ Disjoint insepB S := by
  rintro ⟨S, ⟨instS, hS_comp⟩, hAS, hBS⟩
  have hf_comp : Computable (fun c : ℕ => cond (@decide (c ∈ S) (instS c)) 1 0) :=
    Computable.cond hS_comp (Computable.const 1) (Computable.const 0)
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf_comp.partrec)
  let c₀ := Encodable.encode code
  have h_eval : ∀ x, code.eval x = Part.some (cond (@decide (x ∈ S) (instS x)) 1 0) :=
    fun x => congrFun hcode x
  by_cases hc₀ : c₀ ∈ S
  · have hmem : 1 ∈ code.eval c₀ := by
      rw [h_eval, decide_eq_true hc₀]
      exact Part.mem_some 1
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.1 hmem
    have hc₀B : c₀ ∈ insepB := ⟨t, 1, one_ne_zero, by simpa [c₀] using ht⟩
    exact (Set.disjoint_left.mp hBS hc₀B) hc₀
  · have hmem : 0 ∈ code.eval c₀ := by
      rw [h_eval, decide_eq_false hc₀]
      exact Part.mem_some 0
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.1 hmem
    have hc₀A : c₀ ∈ insepA := ⟨t, by simpa [c₀] using ht⟩
    exact hc₀ (hAS hc₀A)

end PrimesAndInseparable

section Tennenbaum

/-- Divisibility coding in any nonstandard model `M ⊨ PA_theory`: there exists `c* : M`
such that `paNum M (ithPrime i)` divides `c*` in `M` for all `i ∈ insepA`, and does not
divide `c*` in `M` for all `i ∈ insepB`. -/
theorem exists_nonstandard_divisibility_code (M : Type) [PA_lang.Structure M]
    (hM : M ⊨ PA_theory) (h_ns : IsNonstandard M) :
    ∃ c_star : M,
      (∀ i ∈ insepA, ∃ q : M, paMul (paNum M (ithPrime i)) q = c_star) ∧
      (∀ i ∈ insepB, ¬ ∃ q : M, paMul (paNum M (ithPrime i)) q = c_star) := by
  obtain ⟨φA, hφA⟩ := primrec₂_representable primrec₂_evalnA
  obtain ⟨φB, hφB⟩ := primrec₂_representable primrec₂_evalnB
  obtain ⟨φP, hφP⟩ := primrec₁_representable primrec_ithPrime
  -- Formula `φ_code(k)` (free var `0` = `k`):
  -- `∃ c, ∀ i < k, (∃ t < k, φA(i, t, 1)) → (∃ p q, φP(i, p) ∧ p * q = c) ∧ ...`
  -- Context inside `∃ c, ∀ i`: `k` at 0, `c` at 1, `i` at 2.
  let dvdPrime : PA_lang.BoundedFormula Empty 3 :=
    BoundedFormula.ex (BoundedFormula.ex
      ((substFin φP ![Term.var (Sum.inr 2), Term.var (Sum.inr 3)]) ⊓
       (mulTerm (Term.var (Sum.inr 3)) (Term.var (Sum.inr 4)) =' Term.var (Sum.inr 1))))
  let inA_lt : PA_lang.BoundedFormula Empty 3 :=
    BoundedFormula.ex
      (ltFormula (Term.var (Sum.inr 3)) (Term.var (Sum.inr 0)) ⊓
       substFin φA ![Term.var (Sum.inr 2), Term.var (Sum.inr 3), sTerm (n := 4) zTerm])
  let inB_lt : PA_lang.BoundedFormula Empty 3 :=
    BoundedFormula.ex
      (ltFormula (Term.var (Sum.inr 3)) (Term.var (Sum.inr 0)) ⊓
       substFin φB ![Term.var (Sum.inr 2), Term.var (Sum.inr 3), sTerm (n := 4) zTerm])
  let φ_code : PA_lang.BoundedFormula Empty 1 :=
    BoundedFormula.ex (BoundedFormula.all
      (ltFormula (Term.var (Sum.inr 2)) (Term.var (Sum.inr 0)) ⟹
        ((inA_lt ⟹ dvdPrime) ⊓ (inB_lt ⟹ ∼ dvdPrime))))
  have h_std : ∀ k : ℕ, φ_code.Realize Empty.elim ![paNum M k] := by
    intro k
    let S_A : Finset ℕ := (Finset.range k).filter (fun i => ∃ t ∈ Finset.range k, evalnA i t = 1)
    let c₀ : ℕ := ∏ i ∈ S_A, ithPrime i
    simp only [φ_code, BoundedFormula.realize_ex, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      realize_ltFormula, Term.realize_var, Sum.elim_inr]
    refine ⟨paNum M c₀, ?_⟩
    intro i hi
    obtain ⟨i₀, hi₀, rfl⟩ := (paLt_paNum_iff hM).mp (by simpa [Fin.snoc] using hi)
    have h_dvd_iff : dvdPrime.Realize Empty.elim
        ![paNum M k, paNum M c₀, paNum M i₀] ↔
        ∃ q : M, paMul (paNum M (ithPrime i₀)) q = paNum M c₀ := by
      simp only [dvdPrime, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_substFin, BoundedFormula.realize_bdEqual, realize_mulTerm, Term.realize_var, Sum.elim_inr]
      constructor
      · rintro ⟨p, q, hp, hpq⟩
        have h_v : (fun j : Fin 2 => Term.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![paNum M k, paNum M c₀, paNum M i₀] p) q))
            (![(Term.var (Sum.inr 2) : PA_lang.Term (Empty ⊕ Fin 5)), Term.var (Sum.inr 3)] j)) = ![paNum M i₀, p] := by
          ext j; fin_cases j <;> simp
        rw [h_v] at hp
        have hp_eq := (hφP M hM i₀ p).mp hp
        rw [hp_eq] at hpq
        exact ⟨q, by simpa [Fin.snoc] using hpq⟩
      · rintro ⟨q, hq⟩
        refine ⟨paNum M (ithPrime i₀), q, ?_, ?_⟩
        · have h_v : (fun j : Fin 2 => Term.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![paNum M k, paNum M c₀, paNum M i₀] (paNum M (ithPrime i₀))) q))
              (![(Term.var (Sum.inr 2) : PA_lang.Term (Empty ⊕ Fin 5)), Term.var (Sum.inr 3)] j)) = ![paNum M i₀, paNum M (ithPrime i₀)] := by
            ext j; fin_cases j <;> simp
          rw [h_v]
          exact (hφP M hM i₀ _).mpr rfl
        · simpa [Fin.snoc] using hq
    have h_inA_iff : inA_lt.Realize Empty.elim
        ![paNum M k, paNum M c₀, paNum M i₀] ↔ i₀ ∈ S_A := by
      simp only [inA_lt, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_ltFormula, realize_substFin, Term.realize_var, Sum.elim_inr]
      constructor
      · rintro ⟨t, ht, hA⟩
        have ht' : paLt t (paNum M k) := by simpa [Fin.snoc] using ht
        obtain ⟨t₀, ht₀, rfl⟩ := (paLt_paNum_iff hM).mp ht'
        have h_v : (fun j : Fin 3 => Term.realize (Sum.elim Empty.elim (Fin.snoc ![paNum M k, paNum M c₀, paNum M i₀] (paNum M t₀)))
            (![Term.var (Sum.inr 2), Term.var (Sum.inr 3), sTerm (n := 4) zTerm] j)) =
            ![paNum M i₀, paNum M t₀, paNum M 1] := by
          ext j; fin_cases j <;> simp [paSucc, paZero, paNum]; congr 1; ext i; fin_cases i; exact congrArg (Structure.funMap (L := PA_lang) PAFunc.zero) (Subsingleton.elim _ _)
        rw [h_v] at hA
        have heq := (hφA M hM i₀ t₀ (paNum M 1)).mp hA
        have heq_nat := paNum_inj hM heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀, ⟨t₀, Finset.mem_range.mpr ht₀, heq_nat.symm⟩⟩
      · intro hiS
        obtain ⟨_, t₀, ht₀, hA⟩ := Finset.mem_filter.mp hiS
        refine ⟨paNum M t₀, ?_, ?_⟩
        · simpa [Fin.snoc] using paNum_lt hM (Finset.mem_range.mp ht₀)
        · have h_v : (fun j : Fin 3 => Term.realize (Sum.elim Empty.elim (Fin.snoc ![paNum M k, paNum M c₀, paNum M i₀] (paNum M t₀)))
              (![Term.var (Sum.inr 2), Term.var (Sum.inr 3), sTerm (n := 4) zTerm] j)) =
              ![paNum M i₀, paNum M t₀, paNum M 1] := by
            ext j; fin_cases j <;> simp [paSucc, paZero, paNum]; congr 1; ext i; fin_cases i; exact congrArg (Structure.funMap (L := PA_lang) PAFunc.zero) (Subsingleton.elim _ _)
          rw [h_v]
          exact (hφA M hM i₀ t₀ (paNum M 1)).mpr (congrArg (paNum M) hA.symm)
    have h_inB_iff : inB_lt.Realize Empty.elim
        ![paNum M k, paNum M c₀, paNum M i₀] ↔ ∃ t₀ < k, evalnB i₀ t₀ = 1 := by
      simp only [inB_lt, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_ltFormula, realize_substFin, Term.realize_var, Sum.elim_inr]
      constructor
      · rintro ⟨t, ht, hB⟩
        have ht' : paLt t (paNum M k) := by simpa [Fin.snoc] using ht
        obtain ⟨t₀, ht₀, rfl⟩ := (paLt_paNum_iff hM).mp ht'
        have h_v : (fun j : Fin 3 => Term.realize (Sum.elim Empty.elim (Fin.snoc ![paNum M k, paNum M c₀, paNum M i₀] (paNum M t₀)))
            (![Term.var (Sum.inr 2), Term.var (Sum.inr 3), sTerm (n := 4) zTerm] j)) =
            ![paNum M i₀, paNum M t₀, paNum M 1] := by
          ext j; fin_cases j <;> simp [paSucc, paZero, paNum]; congr 1; ext i; fin_cases i; exact congrArg (Structure.funMap (L := PA_lang) PAFunc.zero) (Subsingleton.elim _ _)
        rw [h_v] at hB
        have heq := (hφB M hM i₀ t₀ (paNum M 1)).mp hB
        exact ⟨t₀, ht₀, (paNum_inj hM heq).symm⟩
      · rintro ⟨t₀, ht₀, hB⟩
        refine ⟨paNum M t₀, ?_, ?_⟩
        · simpa [Fin.snoc] using paNum_lt hM ht₀
        · have h_v : (fun j : Fin 3 => Term.realize (Sum.elim Empty.elim (Fin.snoc ![paNum M k, paNum M c₀, paNum M i₀] (paNum M t₀)))
              (![Term.var (Sum.inr 2), Term.var (Sum.inr 3), sTerm (n := 4) zTerm] j)) =
              ![paNum M i₀, paNum M t₀, paNum M 1] := by
            ext j; fin_cases j <;> simp [paSucc, paZero, paNum]; congr 1; ext i; fin_cases i; exact congrArg (Structure.funMap (L := PA_lang) PAFunc.zero) (Subsingleton.elim _ _)
          rw [h_v]
          exact (hφB M hM i₀ t₀ (paNum M 1)).mpr (congrArg (paNum M) hB.symm)
    rw [show Fin.snoc (Fin.snoc ![paNum M k] (paNum M c₀)) (paNum M i₀) = ![paNum M k, paNum M c₀, paNum M i₀] by ext x; fin_cases x <;> rfl]
    constructor
    · intro hA
      rw [h_dvd_iff]
      have hiS := h_inA_iff.mp hA
      obtain ⟨q₀, hq₀⟩ := Finset.dvd_prod_of_mem ithPrime hiS
      exact ⟨paNum M q₀, by rw [← paNum_mul hM, ← hq₀]⟩
    · intro hB
      rw [h_dvd_iff]
      rintro ⟨q, hq⟩
      obtain ⟨t₀, _, htB⟩ := h_inB_iff.mp hB
      have hp_pos : paLt paZero (paNum M (ithPrime i₀)) :=
        paNum_lt hM (ithPrime_prime i₀).pos
      have hq_le : paLe q (paNum M c₀) := by
        rw [← hq, pa_mul_comm hM]
        exact pa_le_mul_left hM q hp_pos
      obtain ⟨q₀, _, rfl⟩ := (paLe_paNum_iff hM).mp hq_le
      rw [← paNum_mul hM] at hq
      have h_dvd_nat : ithPrime i₀ ∣ c₀ := ⟨q₀, (paNum_inj hM hq).symm⟩
      have h_mem_SA : i₀ ∈ S_A := by
        have hp_prime := ithPrime_prime i₀
        obtain ⟨j, hjS, hjdvd⟩ := hp_prime.prime.exists_mem_finset_dvd h_dvd_nat
        have hj_prime := (ithPrime_prime j).eq_one_or_self_of_dvd (ithPrime i₀) hjdvd
        rcases hj_prime with h1 | heq
        · exact False.elim (hp_prime.ne_one h1)
        · rwa [← ithPrime_strictMono.injective heq] at hjS
      obtain ⟨_, t₁, _, htA⟩ := Finset.mem_filter.mp h_mem_SA
      have hA_in : i₀ ∈ insepA := by
        refine ⟨t₁, ?_⟩
        dsimp only [evalnA] at htA
        split_ifs at htA with h
        exact h
      have hB_in : i₀ ∈ insepB := by
        refine ⟨t₀, ?_⟩
        dsimp only [evalnB] at htB
        cases h : (Denumerable.ofNat Nat.Partrec.Code i₀).evaln t₀ i₀ with
        | none => simp [h] at htB
        | some y =>
          cases y with
          | zero => simp [h] at htB
          | succ y' => exact ⟨y' + 1, by omega, rfl⟩
      exact (Set.disjoint_left.mp insepA_disjoint_insepB hA_in) hB_in
  obtain ⟨k_star, hk_ns, hk_sat⟩ := overspill hM φ_code ![] h_ns (fun k => by simpa [Fin.snoc] using h_std k)
  simp only [φ_code, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_ltFormula, Term.realize_var, Sum.elim_inr] at hk_sat
  obtain ⟨c_star, hc_star⟩ := hk_sat
  have h_snoc3 : ∀ a : M, Fin.snoc (Fin.snoc (Fin.snoc (![] : Fin 0 → M) k_star) c_star) a =
      ![k_star, c_star, a] := fun a => by ext j; fin_cases j <;> rfl
  simp only [h_snoc3] at hc_star
  refine ⟨c_star, ?_, ?_⟩
  · intro i hiA
    obtain ⟨t, ht⟩ := hiA
    have hi_lt : paLt (paNum M i) k_star := paNum_lt_of_nonstandard hM hk_ns i
    have h_imp := (hc_star (paNum M i) hi_lt).1
    have hA_sat : inA_lt.Realize Empty.elim
        ![k_star, c_star, paNum M i] := by
      simp only [inA_lt, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_ltFormula, realize_substFin, Term.realize_var, Sum.elim_inr]
      refine ⟨paNum M t, ?_, ?_⟩
      · simpa [Fin.snoc] using paNum_lt_of_nonstandard hM hk_ns t
      · have h_v : (fun j : Fin 3 => Term.realize (Sum.elim Empty.elim (Fin.snoc ![k_star, c_star, paNum M i] (paNum M t)))
            (![Term.var (Sum.inr 2), Term.var (Sum.inr 3), sTerm (n := 4) zTerm] j)) =
            ![paNum M i, paNum M t, paNum M 1] := by
          ext j; fin_cases j <;> simp [paSucc, paZero, paNum]; congr 1; ext i; fin_cases i; exact congrArg (Structure.funMap (L := PA_lang) PAFunc.zero) (Subsingleton.elim _ _)
        rw [h_v]
        exact (hφA M hM i t (paNum M 1)).mpr (by simp [evalnA, ht])
    have h_dvd := h_imp hA_sat
    simp only [dvdPrime, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_substFin, BoundedFormula.realize_bdEqual, realize_mulTerm,
      Term.realize_var, Sum.elim_inr] at h_dvd
    obtain ⟨p, q, hp, hpq⟩ := h_dvd
    have h_v : (fun j : Fin 2 => Term.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![k_star, c_star, paNum M i] p) q))
        (![(Term.var (Sum.inr 2) : PA_lang.Term (Empty ⊕ Fin 5)), Term.var (Sum.inr 3)] j)) = ![paNum M i, p] := by
      ext j; fin_cases j <;> simp
    rw [h_v] at hp
    rw [(hφP M hM i p).mp hp] at hpq
    exact ⟨q, by simpa [Fin.snoc] using hpq⟩
  · intro i hiB
    obtain ⟨t, y, hy, ht⟩ := hiB
    have hi_lt : paLt (paNum M i) k_star := paNum_lt_of_nonstandard hM hk_ns i
    have h_imp := (hc_star (paNum M i) hi_lt).2
    have hB_sat : inB_lt.Realize Empty.elim
        ![k_star, c_star, paNum M i] := by
      simp only [inB_lt, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_ltFormula, realize_substFin, Term.realize_var, Sum.elim_inr]
      refine ⟨paNum M t, ?_, ?_⟩
      · simpa [Fin.snoc] using paNum_lt_of_nonstandard hM hk_ns t
      · have h_v : (fun j : Fin 3 => Term.realize (Sum.elim Empty.elim (Fin.snoc ![k_star, c_star, paNum M i] (paNum M t)))
            (![Term.var (Sum.inr 2), Term.var (Sum.inr 3), sTerm (n := 4) zTerm] j)) =
            ![paNum M i, paNum M t, paNum M 1] := by
          ext j; fin_cases j <;> simp [paSucc, paZero, paNum]; congr 1; ext i; fin_cases i; exact congrArg (Structure.funMap (L := PA_lang) PAFunc.zero) (Subsingleton.elim _ _)
        rw [h_v]
        obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy
        exact (hφB M hM i t (paNum M 1)).mpr (by simp [evalnB, ht])
    have h_ndvd := h_imp hB_sat
    rintro ⟨q, hq⟩
    apply h_ndvd
    simp only [dvdPrime, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_substFin, BoundedFormula.realize_bdEqual, realize_mulTerm,
      Term.realize_var, Sum.elim_inr]
    refine ⟨paNum M (ithPrime i), q, ?_, ?_⟩
    · have h_v : (fun j : Fin 2 => Term.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![k_star, c_star, paNum M i] (paNum M (ithPrime i))) q))
          (![(Term.var (Sum.inr 2) : PA_lang.Term (Empty ⊕ Fin 5)), Term.var (Sum.inr 3)] j)) = ![paNum M i, paNum M (ithPrime i)] := by
        ext j; fin_cases j <;> simp
      rw [h_v]
      exact (hφP M hM i _).mpr rfl
    · simpa [paMul, Fin.snoc] using hq

private lemma computability_contradiction (M : Type) [PA_lang.Structure M]
    (hM : M ⊨ PA_theory) (h_ns : IsNonstandard M) (e : ℕ ≃ M)
    (h_euclid : ∀ _c_star : M, Computable (fun p : ℕ × ℕ =>
      e.symm (paAdd (paMul (paNum M (ithPrime p.1)) (e (p.2 / ithPrime p.1)))
        (paNum M (p.2 % ithPrime p.1))))) :
    False := by
  obtain ⟨c_star, hcA, hcB⟩ := exists_nonstandard_divisibility_code M hM h_ns
  let c_code : ℕ := e.symm c_star
  let testEq : ℕ × ℕ → Bool := fun p =>
    decide (e.symm (paAdd (paMul (paNum M (ithPrime p.1)) (e (p.2 / ithPrime p.1)))
      (paNum M (p.2 % ithPrime p.1))) = c_code)
  have h_testEq : Computable testEq :=
    Primrec.eq.decide.to_comp.comp (h_euclid c_star) (Computable.const c_code)
  have h_re_of_pred : ∀ (P : ℕ × ℕ → Bool), Computable P →
      REPred (fun i : ℕ => ∃ z : ℕ, P (i, z) = true) := by
    intro P hP
    have h_part : Partrec (fun i : ℕ => Nat.rfind (fun z : ℕ => Part.some (P (i, z)))) :=
      Partrec.rfind (hP.comp (Computable.pair Computable.fst Computable.snd)).partrec
    refine h_part.dom_re.of_eq fun i => ?_
    let p : ℕ →. Bool := fun z => Part.some (P (i, z))
    rw [Nat.rfind_dom (p := p)]
    simp only [p, Part.mem_some_iff, Part.some_dom, implies_true, eq_comm, and_true]
  have h_iff_pos : ∀ i : ℕ, (∃ q : M, paMul (paNum M (ithPrime i)) q = c_star) ↔
      ∃ z : ℕ, testEq (i, z) = true ∧ z % ithPrime i = 0 := by
    intro i
    have hp_pos : 0 < ithPrime i := (ithPrime_prime i).pos
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨e.symm q * ithPrime i, ?_, Nat.mul_mod_left _ _⟩
      simp only [testEq, decide_eq_true_eq, c_code]
      rw [Nat.mul_div_cancel _ hp_pos, Nat.mul_mod_left, Equiv.apply_symm_apply]
      change e.symm (paAdd (paMul (paNum M (ithPrime i)) q) paZero) = e.symm c_star
      rw [pa_add_zero hM, hq]
    · rintro ⟨z, hz, hmod⟩
      simp only [testEq, decide_eq_true_eq, c_code] at hz
      have h_eq := e.symm.injective hz
      change paAdd (paMul (paNum M (ithPrime i)) (e (z / ithPrime i))) (paNum M (z % ithPrime i)) = c_star at h_eq
      rw [hmod, show paNum M 0 = paZero from rfl, pa_add_zero hM] at h_eq
      exact ⟨e (z / ithPrime i), h_eq⟩
  have h_iff_neg : ∀ i : ℕ, (¬ ∃ q : M, paMul (paNum M (ithPrime i)) q = c_star) ↔
      ∃ z : ℕ, testEq (i, z) = true ∧ z % ithPrime i ≠ 0 := by
    intro i
    have hp_pos : 0 < ithPrime i := (ithPrime_prime i).pos
    constructor
    · intro h_not
      obtain ⟨q, r, hr_lt, hqr⟩ := pa_div_rem_exists hM c_star (paNum M (ithPrime i)) (paNum_lt hM hp_pos)
      obtain ⟨r₀, hr₀_lt, rfl⟩ := (paLt_paNum_iff hM).mp hr_lt
      have hr₀_ne : r₀ ≠ 0 := by
        rintro rfl
        apply h_not
        refine ⟨q, ?_⟩
        simpa [paNum, pa_add_zero hM] using hqr
      refine ⟨e.symm q * ithPrime i + r₀, ?_, ?_⟩
      · simp only [testEq, decide_eq_true_eq, c_code]
        have hdiv : (e.symm q * ithPrime i + r₀) / ithPrime i = e.symm q := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hr₀_lt, Nat.zero_add]
        have hmod : (e.symm q * ithPrime i + r₀) % ithPrime i = r₀ := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀_lt]
        rw [hdiv, hmod, Equiv.apply_symm_apply, hqr]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀_lt]
        exact hr₀_ne
    · rintro ⟨z, hz, hmod⟩ ⟨q, hq⟩
      simp only [testEq, decide_eq_true_eq, c_code] at hz
      have h_eq := e.symm.injective hz
      change paAdd (paMul (paNum M (ithPrime i)) (e (z / ithPrime i))) (paNum M (z % ithPrime i)) = c_star at h_eq
      have h_zero : paAdd (paMul (paNum M (ithPrime i)) q) paZero = c_star := by
        rw [pa_add_zero hM, hq]
      have hr_lt : paLt (paNum M (z % ithPrime i)) (paNum M (ithPrime i)) :=
        paNum_lt hM (Nat.mod_lt z hp_pos)
      have h0_lt : paLt paZero (paNum M (ithPrime i)) := paNum_lt hM hp_pos
      have h_uniq := (pa_div_rem_unique hM hr_lt h0_lt (h_eq.trans h_zero.symm)).2
      exact hmod (paNum_inj hM h_uniq)
  have h_re : REPred (fun i : ℕ => ∃ q : M, paMul (paNum M (ithPrime i)) q = c_star) := by
    refine (h_re_of_pred (fun p => cond (testEq p) (decide (p.2 % ithPrime p.1 = 0)) false) ?_).of_eq fun i => ?_
    · exact Computable.cond h_testEq
        (Primrec.eq.decide.to_comp.comp
          (Primrec.nat_mod.comp Primrec.snd (primrec_ithPrime.comp Primrec.fst)).to_comp
          (Computable.const 0))
        (Computable.const false)
    · have h_cond : ∀ (a b : Bool), cond a b false = true ↔ a = true ∧ b = true := by
        intro a b; cases a <;> cases b <;> simp
      simp only [h_cond, decide_eq_true_eq]
      exact (h_iff_pos i).symm
  have h_co_re : REPred (fun i : ℕ => ¬ ∃ q : M, paMul (paNum M (ithPrime i)) q = c_star) := by
    refine (h_re_of_pred (fun p => cond (testEq p) (!decide (p.2 % ithPrime p.1 = 0)) false) ?_).of_eq fun i => ?_
    · exact Computable.cond h_testEq
        (Primrec.not.comp (Primrec.eq.decide.comp
          (Primrec.nat_mod.comp Primrec.snd (primrec_ithPrime.comp Primrec.fst)) (Primrec.const 0))).to_comp
        (Computable.const false)
    · have h_cond : ∀ (a b : Bool), cond a (!b) false = true ↔ a = true ∧ b = false := by
        intro a b; cases a <;> cases b <;> simp
      simp only [h_cond, decide_eq_false_iff_not]
      exact (h_iff_neg i).symm
  have h_dec : ComputablePred (fun i : ℕ => ∃ q : M, paMul (paNum M (ithPrime i)) q = c_star) :=
    ComputablePred.computable_iff_re_compl_re'.2 ⟨h_re, h_co_re⟩
  let S : Set ℕ := { i : ℕ | ∃ q : M, paMul (paNum M (ithPrime i)) q = c_star }
  refine insepA_insepB_inseparable ⟨S, h_dec, hcA, ?_⟩
  rw [Set.disjoint_left]
  exact hcB

/-- **Tennenbaum's theorem (addition)**: no countable nonstandard model of Peano
arithmetic has a computable addition operation (relative to any enumeration `e : ℕ ≃ M`). -/
theorem tennenbaum_add (M : Type) [PA_lang.Structure M] (hM : M ⊨ PA_theory)
    (h_ns : IsNonstandard M) (e : ℕ ≃ M) :
    ¬ Computable₂ (fun x y : ℕ => e.symm (paAdd (e x) (e y))) := by
  intro h_add
  let addC : ℕ → ℕ → ℕ := fun x y => e.symm (paAdd (e x) (e y))
  let zeroC : ℕ := e.symm paZero
  let oneC : ℕ := e.symm (paNum M 1)
  have h_succC : Computable (fun x : ℕ => e.symm (paSucc (e x))) := by
    have h1 : Computable (fun x : ℕ => addC x oneC) := h_add.comp Computable.id (Computable.const oneC)
    refine h1.of_eq fun x => ?_
    simp [addC, oneC, paNum, pa_add_succ hM, pa_add_zero hM]
  have h_std : Computable (fun n : ℕ => e.symm (paNum M n)) := by
    refine (Computable.nat_rec Computable.id (Computable.const zeroC)
      (h_succC.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [id] at ih ⊢
      rw [ih, Equiv.apply_symm_apply]
      rfl
  have h_mulNat : Computable₂ (fun k q : ℕ => e.symm (paMul (paNum M k) (e q))) := by
    refine (Computable.nat_rec Computable.fst (Computable.const zeroC)
      (h_add.comp (Computable.snd.comp Computable.snd) (Computable.snd.comp Computable.fst)).to₂).of_eq fun ⟨k, q⟩ => ?_
    induction k with
    | zero =>
      simp only [zeroC, paNum]
      exact congrArg e.symm (pa_zero_mul hM (e q)).symm
    | succ k ih =>
      dsimp only at ih ⊢
      rw [ih, Equiv.apply_symm_apply]
      exact congrArg e.symm (pa_succ_mul hM (paNum M k) (e q)).symm
  refine computability_contradiction M hM h_ns e fun c_star => ?_
  have h_euclid : Computable (fun p : ℕ × ℕ =>
      addC (e.symm (paMul (paNum M (ithPrime p.1)) (e (p.2 / ithPrime p.1))))
        (e.symm (paNum M (p.2 % ithPrime p.1)))) := by
    refine h_add.comp
      (h_mulNat.comp (primrec_ithPrime.to_comp.comp Computable.fst)
        (Primrec.nat_div.comp Primrec.snd (primrec_ithPrime.comp Primrec.fst)).to_comp)
      (h_std.comp (Primrec.nat_mod.comp Primrec.snd (primrec_ithPrime.comp Primrec.fst)).to_comp)
  refine h_euclid.of_eq fun p => ?_
  simp [addC, Equiv.apply_symm_apply]

/-- **Tennenbaum's theorem (multiplication)**: no countable nonstandard model of Peano
arithmetic has both a computable successor and a computable multiplication operation
(relative to any enumeration `e : ℕ ≃ M`). -/
theorem tennenbaum_mul (M : Type) [PA_lang.Structure M] (hM : M ⊨ PA_theory)
    (h_ns : IsNonstandard M) (e : ℕ ≃ M)
    (h_succ : Computable (fun x : ℕ => e.symm (paSucc (e x)))) :
    ¬ Computable₂ (fun x y : ℕ => e.symm (paMul (e x) (e y))) := by
  intro h_mul
  let zeroC : ℕ := e.symm paZero
  have h_std : Computable (fun n : ℕ => e.symm (paNum M n)) := by
    refine (Computable.nat_rec Computable.id (Computable.const zeroC)
      (h_succ.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [id] at ih ⊢
      rw [ih, Equiv.apply_symm_apply]
      rfl
  have h_addNat : Computable₂ (fun r x : ℕ => e.symm (paAdd (e x) (paNum M r))) := by
    refine (Computable.nat_rec Computable.fst Computable.snd
      (h_succ.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun ⟨r, x⟩ => ?_
    induction r with
    | zero =>
      dsimp only
      simp only [paNum, pa_add_zero hM, Equiv.symm_apply_apply]
      rfl
    | succ r ih =>
      dsimp only at ih ⊢
      rw [ih, Equiv.apply_symm_apply]
      exact congrArg e.symm (pa_add_succ hM (e x) (paNum M r)).symm
  refine computability_contradiction M hM h_ns e fun c_star => ?_
  have h_euclid : Computable (fun p : ℕ × ℕ =>
      e.symm (paAdd (e (e.symm (paMul (e (e.symm (paNum M (ithPrime p.1)))) (e (p.2 / ithPrime p.1)))))
        (paNum M (p.2 % ithPrime p.1)))) := by
    refine h_addNat.comp
      (Primrec.nat_mod.comp Primrec.snd (primrec_ithPrime.comp Primrec.fst)).to_comp
      (h_mul.comp (h_std.comp (primrec_ithPrime.to_comp.comp Computable.fst))
        (Primrec.nat_div.comp Primrec.snd (primrec_ithPrime.comp Primrec.fst)).to_comp)
  refine h_euclid.of_eq fun p => ?_
  simp [Equiv.apply_symm_apply]

end Tennenbaum

end TennenbaumTheorem

