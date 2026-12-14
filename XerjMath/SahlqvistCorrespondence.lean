module

import Mathlib.Tactic

public section

namespace SahlqvistCorrespondence

/-- Basic modal logic formulas over propositional atoms `α`. -/
inductive ModalFormula (α : Type*) : Type _ where
  | atom : α → ModalFormula α
  | bot : ModalFormula α
  | imp : ModalFormula α → ModalFormula α → ModalFormula α
  | box : ModalFormula α → ModalFormula α
  deriving DecidableEq

namespace ModalFormula

/-- Negation `¬φ`. -/
def neg {α : Type*} (φ : ModalFormula α) : ModalFormula α := imp φ bot

/-- Truth `⊤`. -/
def top {α : Type*} : ModalFormula α := neg bot

/-- Conjunction `φ ∧ ψ`. -/
def and {α : Type*} (φ ψ : ModalFormula α) : ModalFormula α := neg (imp φ (neg ψ))

/-- Disjunction `φ ∨ ψ`. -/
def or {α : Type*} (φ ψ : ModalFormula α) : ModalFormula α := imp (neg φ) ψ

/-- Diamond `◇φ`. -/
def dia {α : Type*} (φ : ModalFormula α) : ModalFormula α := neg (box (neg φ))

/-- Iterated box `□^n φ`. -/
def boxN {α : Type*} : ℕ → ModalFormula α → ModalFormula α
  | 0, φ => φ
  | n + 1, φ => box (boxN n φ)

/-- Iterated diamond `◇^n φ`. -/
def diaN {α : Type*} : ℕ → ModalFormula α → ModalFormula α
  | 0, φ => φ
  | n + 1, φ => dia (diaN n φ)

end ModalFormula

/-- Kripke semantics: evaluation of `φ` at world `w` in frame `(W, R)` under valuation `V`. -/
def eval {W α : Type*} (R : W → W → Prop) (V : α → W → Prop) : ModalFormula α → W → Prop
  | .atom a, w => V a w
  | .bot, _ => False
  | .imp φ ψ, w => eval R V φ w → eval R V ψ w
  | .box φ, w => ∀ v, R w v → eval R V φ v

@[simp]
lemma eval_atom {W α : Type*} (R : W → W → Prop) (V : α → W → Prop) (a : α) (w : W) :
    eval R V (.atom a) w ↔ V a w := Iff.rfl

@[simp]
lemma eval_bot {W α : Type*} (R : W → W → Prop) (V : α → W → Prop) (w : W) :
    eval R V .bot w ↔ False := Iff.rfl

@[simp]
lemma eval_imp {W α : Type*} (R : W → W → Prop) (V : α → W → Prop)
    (φ ψ : ModalFormula α) (w : W) :
    eval R V (.imp φ ψ) w ↔ (eval R V φ w → eval R V ψ w) := Iff.rfl

@[simp]
lemma eval_box {W α : Type*} (R : W → W → Prop) (V : α → W → Prop)
    (φ : ModalFormula α) (w : W) :
    eval R V (.box φ) w ↔ ∀ v, R w v → eval R V φ v := Iff.rfl

@[simp]
lemma eval_neg {W α : Type*} (R : W → W → Prop) (V : α → W → Prop)
    (φ : ModalFormula α) (w : W) :
    eval R V φ.neg w ↔ ¬ eval R V φ w := Iff.rfl

@[simp]
lemma eval_top {W α : Type*} (R : W → W → Prop) (V : α → W → Prop) (w : W) :
    eval R V ModalFormula.top w ↔ True := by
  simp [ModalFormula.top]

@[simp]
lemma eval_and {W α : Type*} (R : W → W → Prop) (V : α → W → Prop)
    (φ ψ : ModalFormula α) (w : W) :
    eval R V (φ.and ψ) w ↔ eval R V φ w ∧ eval R V ψ w := by
  simp [ModalFormula.and]

@[simp]
lemma eval_or {W α : Type*} (R : W → W → Prop) (V : α → W → Prop)
    (φ ψ : ModalFormula α) (w : W) :
    eval R V (φ.or ψ) w ↔ eval R V φ w ∨ eval R V ψ w := by
  simp [ModalFormula.or]
  tauto

@[simp]
lemma eval_dia {W α : Type*} (R : W → W → Prop) (V : α → W → Prop)
    (φ : ModalFormula α) (w : W) :
    eval R V φ.dia w ↔ ∃ v, R w v ∧ eval R V φ v := by
  simp [ModalFormula.dia]

/-- `n`-step reachability in a Kripke frame `(W, R)`. -/
inductive RelPow {W : Type*} (R : W → W → Prop) : ℕ → W → W → Prop where
  | zero (w : W) : RelPow R 0 w w
  | succ {n : ℕ} {w u v : W} : R w u → RelPow R n u v → RelPow R (n + 1) w v

lemma eval_boxN {W α : Type*} (R : W → W → Prop) (V : α → W → Prop)
    (n : ℕ) (φ : ModalFormula α) (w : W) :
    eval R V (φ.boxN n) w ↔ ∀ v, RelPow R n w v → eval R V φ v := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro h v hv
      cases hv
      exact h
    · intro h
      exact h w (RelPow.zero w)
  | succ n ih =>
    simp only [ModalFormula.boxN, eval_box]
    constructor
    · intro h v hv
      cases hv with
      | succ hwu huv => exact (ih _).mp (h _ hwu) v huv
    · intro h u hwu
      rw [ih]
      intro v huv
      exact h v (RelPow.succ hwu huv)

lemma eval_diaN {W α : Type*} (R : W → W → Prop) (V : α → W → Prop)
    (n : ℕ) (φ : ModalFormula α) (w : W) :
    eval R V (φ.diaN n) w ↔ ∃ v, RelPow R n w v ∧ eval R V φ v := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro h
      exact ⟨w, RelPow.zero w, h⟩
    · rintro ⟨v, hv, hφ⟩
      cases hv
      exact hφ
  | succ n ih =>
    simp only [ModalFormula.diaN, eval_dia]
    constructor
    · rintro ⟨u, hwu, hu⟩
      rcases (ih u).mp hu with ⟨v, huv, hv⟩
      exact ⟨v, RelPow.succ hwu huv, hv⟩
    · rintro ⟨v, hv, hφ⟩
      cases hv with
      | succ hwu huv =>
        exact ⟨_, hwu, (ih _).mpr ⟨v, huv, hφ⟩⟩

/-- Frame validity: `φ` holds at all worlds under all valuations on `(W, R)`. -/
def ValidOnFrame {W α : Type*} (R : W → W → Prop) (φ : ModalFormula α) : Prop :=
  ∀ (V : α → W → Prop) (w : W), eval R V φ w

/-- **Axiom D** (`□p → ◇p`) corresponds to seriality (`∀ w, ∃ v, R w v`). -/
theorem correspondence_D {W : Type*} (R : W → W → Prop) :
    ValidOnFrame R (ModalFormula.imp (.box (.atom ())) (ModalFormula.dia (.atom ()))) ↔
      ∀ w : W, ∃ v : W, R w v := by
  constructor
  · intro h w
    have hw := h (fun _ _ => True) w
    simp only [eval_imp, eval_box, eval_atom, eval_dia, forall_const] at hw
    obtain ⟨v, hwv, _⟩ := hw
    exact ⟨v, hwv⟩
  · intro hser V w
    rw [eval_imp, eval_dia]
    intro hbox
    obtain ⟨v, hwv⟩ := hser w
    exact ⟨v, hwv, hbox v hwv⟩

/-- **Axiom T** (`□p → p`) corresponds to reflexivity (`∀ w, R w w`). -/
theorem correspondence_T {W : Type*} (R : W → W → Prop) :
    ValidOnFrame R (ModalFormula.imp (.box (.atom ())) (.atom ())) ↔
      ∀ w : W, R w w := by
  constructor
  · intro h w
    have hw := h (fun _ z => R w z) w
    simp only [eval_imp, eval_box, eval_atom] at hw
    exact hw (fun _ hwu => hwu)
  · intro hrefl V w hbox
    exact hbox w (hrefl w)

/-- **Axiom 4** (`□p → □□p`) corresponds to transitivity (`∀ w u v, R w u → R u v → R w v`). -/
theorem correspondence_4 {W : Type*} (R : W → W → Prop) :
    ValidOnFrame R (ModalFormula.imp (.box (.atom ())) (.box (.box (.atom ())))) ↔
      ∀ w u v : W, R w u → R u v → R w v := by
  constructor
  · intro h w u v hwu huv
    have hw := h (fun _ z => R w z) w
    simp only [eval_imp, eval_box, eval_atom] at hw
    exact hw (fun _ hwx => hwx) u hwu v huv
  · intro htrans V w hbox u hwu v huv
    exact hbox v (htrans w u v hwu huv)

/-- **Axiom B** (`p → □◇p`) corresponds to symmetry (`∀ w v, R w v → R v w`). -/
theorem correspondence_B {W : Type*} (R : W → W → Prop) :
    ValidOnFrame R (ModalFormula.imp (.atom ()) (.box (ModalFormula.dia (.atom ())))) ↔
      ∀ w v : W, R w v → R v w := by
  constructor
  · intro h w v hwv
    have hw := h (fun _ z => z = w) w
    simp only [eval_imp, eval_atom, eval_box, eval_dia] at hw
    obtain ⟨z, hvz, rfl⟩ := hw trivial v hwv
    exact hvz
  · intro hsym V w
    rw [eval_imp, eval_box]
    intro hp v hwv
    rw [eval_dia]
    exact ⟨w, hsym w v hwv, hp⟩

/-- **Axiom 5** (`◇p → □◇p`) corresponds to the Euclidean property
(`∀ w u v, R w u → R w v → R u v`). -/
theorem correspondence_5 {W : Type*} (R : W → W → Prop) :
    ValidOnFrame R
      (ModalFormula.imp (ModalFormula.dia (.atom ())) (.box (ModalFormula.dia (.atom ())))) ↔
      ∀ w u v : W, R w u → R w v → R u v := by
  constructor
  · intro h w u v hwu hwv
    have hw := h (fun _ z => z = v) w
    simp only [eval_imp, eval_dia, eval_atom, eval_box] at hw
    obtain ⟨z, huz, rfl⟩ := hw ⟨v, hwv, rfl⟩ u hwu
    exact huz
  · intro heuc V w
    rw [eval_imp, eval_dia, eval_box]
    rintro ⟨v, hwv, hpv⟩ u hwu
    rw [eval_dia]
    exact ⟨v, heuc w u v hwu hwv, hpv⟩

/-- **General Geach / Lemmon-Scott correspondence**: `◇^k □^l p → □^m ◇^n p`
corresponds to `(k, l, m, n)`-confluence. -/
theorem correspondence_geach {W : Type*} (R : W → W → Prop) (k l m n : ℕ) :
    ValidOnFrame R
      (ModalFormula.imp ((ModalFormula.boxN l (.atom ())).diaN k)
        ((ModalFormula.diaN n (.atom ())).boxN m)) ↔
      ∀ w u v : W, RelPow R k w u → RelPow R m w v → ∃ z : W, RelPow R l u z ∧ RelPow R n v z := by
  constructor
  · intro h w u v hwu hwv
    have hw := h (fun _ z => RelPow R l u z) w
    rw [eval_imp, eval_diaN, eval_boxN] at hw
    have hant : ∃ u', RelPow R k w u' ∧ eval R (fun _ z => RelPow R l u z)
        (ModalFormula.boxN l (.atom ())) u' := by
      refine ⟨u, hwu, ?_⟩
      rw [eval_boxN]
      intro z huz
      exact huz
    have hcons := hw hant v hwv
    rw [eval_diaN] at hcons
    obtain ⟨z, hvz, huz⟩ := hcons
    exact ⟨z, huz, hvz⟩
  · intro hconf V w hant
    rw [eval_diaN] at hant
    obtain ⟨u, hwu, hbox⟩ := hant
    rw [eval_boxN] at hbox ⊢
    intro v hwv
    rw [eval_diaN]
    obtain ⟨z, huz, hvz⟩ := hconf w u v hwu hwv
    exact ⟨z, hvz, hbox z huz⟩

/-- **Church-Rosser axiom** (`◇□p → □◇p`) corresponds to confluence. -/
theorem correspondence_church_rosser {W : Type*} (R : W → W → Prop) :
    ValidOnFrame R
      (ModalFormula.imp (ModalFormula.dia (.box (.atom ())))
        (.box (ModalFormula.dia (.atom ())))) ↔
      ∀ w u v : W, R w u → R w v → ∃ z : W, R u z ∧ R v z := by
  have h := correspondence_geach R 1 1 1 1
  simp only [ModalFormula.boxN, ModalFormula.diaN] at h
  rw [h]
  constructor
  · intro hconf w u v hwu hwv
    obtain ⟨z, huz, hvz⟩ := hconf w u v
      (RelPow.succ hwu (RelPow.zero u)) (RelPow.succ hwv (RelPow.zero v))
    cases huz with | succ huz' hz1 =>
    cases hz1
    cases hvz with | succ hvz' hz2 =>
    cases hz2
    exact ⟨z, huz', hvz'⟩
  · intro hconf w u v hwu hwv
    cases hwu with | succ hwu' hu =>
    cases hu
    cases hwv with | succ hwv' hv =>
    cases hv
    obtain ⟨z, huz, hvz⟩ := hconf w u v hwu' hwv'
    exact ⟨z, RelPow.succ huz (RelPow.zero z), RelPow.succ hvz (RelPow.zero z)⟩

/-- Polarity of propositional variables in a modal formula: `b = true` means positive
(all atom occurrences are under an even number of negations/antecedents), and
`b = false` means negative. -/
inductive HasPolarity {α : Type*} : Bool → ModalFormula α → Prop where
  | atom (a : α) : HasPolarity true (.atom a)
  | bot (b : Bool) : HasPolarity b .bot
  | imp {b : Bool} {φ ψ : ModalFormula α} :
      HasPolarity (!b) φ → HasPolarity b ψ → HasPolarity b (.imp φ ψ)
  | box {b : Bool} {φ : ModalFormula α} :
      HasPolarity b φ → HasPolarity b (.box φ)

/-- A modal formula is positive if every propositional variable occurs positively. -/
abbrev IsPositive {α : Type*} (φ : ModalFormula α) : Prop := HasPolarity true φ

/-- A modal formula is negative if every propositional variable occurs negatively. -/
abbrev IsNegative {α : Type*} (φ : ModalFormula α) : Prop := HasPolarity false φ

/-- Monotonicity of evaluation for positive and negative modal formulas. -/
lemma eval_mono_of_isPositive_isNegative {W α : Type*} (R : W → W → Prop)
    {V₁ V₂ : α → W → Prop} (hV : ∀ a w, V₁ a w → V₂ a w) (φ : ModalFormula α) :
    (IsPositive φ → ∀ w, eval R V₁ φ w → eval R V₂ φ w) ∧
    (IsNegative φ → ∀ w, eval R V₂ φ w → eval R V₁ φ w) := by
  induction φ with
  | atom a =>
    constructor
    · intro _ w h
      exact hV a w h
    · intro hneg
      cases hneg
  | bot =>
    simp
  | imp φ ψ ihφ ihψ =>
    constructor
    · intro hpos w h hφ
      cases hpos with
      | imp hφneg hψpos =>
        exact ihψ.1 hψpos w (h (ihφ.2 hφneg w hφ))
    · intro hneg w h hφ
      cases hneg with
      | imp hφpos hψneg =>
        exact ihψ.2 hψneg w (h (ihφ.1 hφpos w hφ))
  | box φ ihφ =>
    constructor
    · intro hpos w h v hwv
      cases hpos with
      | box hφpos =>
        exact ihφ.1 hφpos v (h v hwv)
    · intro hneg w h v hwv
      cases hneg with
      | box hφneg =>
        exact ihφ.2 hφneg v (h v hwv)

/-- Sahlqvist antecedents: built from boxed atoms `□^k p` and negative formulas
using `∧`, `∨`, and `◇`. -/
inductive SahlqvistAnt (α : Type*) : Type _ where
  | boxedAtom : ℕ → α → SahlqvistAnt α
  | negFormula : (φ : ModalFormula α) → IsNegative φ → SahlqvistAnt α
  | and : SahlqvistAnt α → SahlqvistAnt α → SahlqvistAnt α
  | or : SahlqvistAnt α → SahlqvistAnt α → SahlqvistAnt α
  | dia : SahlqvistAnt α → SahlqvistAnt α

namespace SahlqvistAnt

/-- Convert a Sahlqvist antecedent into a `ModalFormula`. -/
def toFormula {α : Type*} : SahlqvistAnt α → ModalFormula α
  | boxedAtom k a => ModalFormula.boxN k (.atom a)
  | negFormula φ _ => φ
  | and A₁ A₂ => (toFormula A₁).and (toFormula A₂)
  | or A₁ A₂ => (toFormula A₁).or (toFormula A₂)
  | dia A => (toFormula A).dia

end SahlqvistAnt

/-- First-order minimal-valuation instantiation relation for a Sahlqvist antecedent `A`
at world `w` in frame `(W, R)`: `Instantiates R A w Vfull V` holds iff `V` is a minimal
valuation witnessing the positive/boxed-atom parts of `A` at `w` while `Vfull` satisfies
all negative guards in `A`. Setting `Vfull = V` yields the first-order Sahlqvist
correspondent. -/
inductive Instantiates {W α : Type*} (R : W → W → Prop) :
    SahlqvistAnt α → W → (α → W → Prop) → (α → W → Prop) → Prop where
  | boxedAtom (k : ℕ) (a : α) (w : W) (Vfull : α → W → Prop) :
      Instantiates R (.boxedAtom k a) w Vfull (fun b z => b = a ∧ RelPow R k w z)
  | negFormula (φ : ModalFormula α) (hneg : IsNegative φ) (w : W) (Vfull : α → W → Prop)
      (h : eval R Vfull φ w) :
      Instantiates R (.negFormula φ hneg) w Vfull (fun _ _ => False)
  | and {A₁ A₂ : SahlqvistAnt α} {w : W} {Vfull V₁ V₂ : α → W → Prop} :
      Instantiates R A₁ w Vfull V₁ → Instantiates R A₂ w Vfull V₂ →
      Instantiates R (.and A₁ A₂) w Vfull (fun a z => V₁ a z ∨ V₂ a z)
  | orLeft {A₁ A₂ : SahlqvistAnt α} {w : W} {Vfull V : α → W → Prop} :
      Instantiates R A₁ w Vfull V → Instantiates R (.or A₁ A₂) w Vfull V
  | orRight {A₁ A₂ : SahlqvistAnt α} {w : W} {Vfull V : α → W → Prop} :
      Instantiates R A₂ w Vfull V → Instantiates R (.or A₁ A₂) w Vfull V
  | dia {A : SahlqvistAnt α} {w u : W} {Vfull V : α → W → Prop} :
      R w u → Instantiates R A u Vfull V → Instantiates R (.dia A) w Vfull V

lemma instantiates_anti {W α : Type*} (R : W → W → Prop)
    {A : SahlqvistAnt α} {w : W} {V₁ V₂ V : α → W → Prop}
    (hV : ∀ a z, V₁ a z → V₂ a z) (h : Instantiates R A w V₂ V) :
    Instantiates R A w V₁ V := by
  induction h with
  | boxedAtom k a w _ => exact Instantiates.boxedAtom k a w V₁
  | negFormula φ hneg w _ hφ =>
    exact Instantiates.negFormula φ hneg w V₁
      ((eval_mono_of_isPositive_isNegative R hV φ).2 hneg w hφ)
  | and _ _ ih₁ ih₂ => exact Instantiates.and (ih₁ hV) (ih₂ hV)
  | orLeft _ ih => exact Instantiates.orLeft (ih hV)
  | orRight _ ih => exact Instantiates.orRight (ih hV)
  | dia hwu _ ih => exact Instantiates.dia hwu (ih hV)

lemma instantiates_sound {W α : Type*} (R : W → W → Prop)
    {A : SahlqvistAnt α} {w : W} {Vfull V : α → W → Prop}
    (h : Instantiates R A w Vfull V) (hle : ∀ a z, V a z → Vfull a z) :
    eval R Vfull A.toFormula w := by
  induction h with
  | boxedAtom k a w _ =>
    rw [SahlqvistAnt.toFormula, eval_boxN]
    intro v hv
    exact hle a v ⟨rfl, hv⟩
  | negFormula φ hneg w _ hφ =>
    exact hφ
  | and _ _ ih₁ ih₂ =>
    rw [SahlqvistAnt.toFormula, eval_and]
    exact ⟨ih₁ (fun a z h1 => hle a z (Or.inl h1)), ih₂ (fun a z h2 => hle a z (Or.inr h2))⟩
  | orLeft _ ih =>
    rw [SahlqvistAnt.toFormula, eval_or]
    exact Or.inl (ih hle)
  | orRight _ ih =>
    rw [SahlqvistAnt.toFormula, eval_or]
    exact Or.inr (ih hle)
  | dia hwu _ ih =>
    rw [SahlqvistAnt.toFormula, eval_dia]
    exact ⟨_, hwu, ih hle⟩

lemma instantiates_minimal {W α : Type*} (R : W → W → Prop)
    (A : SahlqvistAnt α) (w : W) (V' : α → W → Prop)
    (heval : eval R V' A.toFormula w) :
    ∃ V : α → W → Prop, Instantiates R A w V' V ∧ ∀ a z, V a z → V' a z := by
  induction A generalizing w with
  | boxedAtom k a =>
    rw [SahlqvistAnt.toFormula, eval_boxN] at heval
    refine ⟨fun b z => b = a ∧ RelPow R k w z, Instantiates.boxedAtom k a w V', ?_⟩
    rintro b z ⟨rfl, hrel⟩
    exact heval z hrel
  | negFormula φ hneg =>
    exact ⟨fun _ _ => False, Instantiates.negFormula φ hneg w V' heval,
      fun _ _ h => False.elim h⟩
  | and A₁ A₂ ih₁ ih₂ =>
    rw [SahlqvistAnt.toFormula, eval_and] at heval
    obtain ⟨V₁, hinst₁, hle₁⟩ := ih₁ w heval.1
    obtain ⟨V₂, hinst₂, hle₂⟩ := ih₂ w heval.2
    refine ⟨fun a z => V₁ a z ∨ V₂ a z, Instantiates.and hinst₁ hinst₂, ?_⟩
    rintro a z (h1 | h2)
    · exact hle₁ a z h1
    · exact hle₂ a z h2
  | or A₁ A₂ ih₁ ih₂ =>
    rw [SahlqvistAnt.toFormula, eval_or] at heval
    rcases heval with h1 | h2
    · obtain ⟨V₁, hinst₁, hle₁⟩ := ih₁ w h1
      exact ⟨V₁, Instantiates.orLeft hinst₁, hle₁⟩
    · obtain ⟨V₂, hinst₂, hle₂⟩ := ih₂ w h2
      exact ⟨V₂, Instantiates.orRight hinst₂, hle₂⟩
  | dia A ih =>
    rw [SahlqvistAnt.toFormula, eval_dia] at heval
    obtain ⟨u, hwu, hu⟩ := heval
    obtain ⟨V, hinst, hle⟩ := ih u hu
    exact ⟨V, Instantiates.dia hwu hinst, hle⟩

/-- **Sahlqvist correspondence theorem**: for any Sahlqvist antecedent `A` and any
positive consequent `B`, the Sahlqvist implication `A → B` is valid on frame `(W, R)`
if and only if `B` holds under every minimal-valuation instantiation of `A`. -/
theorem sahlqvist_correspondence {W α : Type*} (R : W → W → Prop)
    (A : SahlqvistAnt α) (B : ModalFormula α) (hB : IsPositive B) :
    ValidOnFrame R (ModalFormula.imp A.toFormula B) ↔
      ∀ (w : W) (V : α → W → Prop), Instantiates R A w V V → eval R V B w := by
  constructor
  · intro hvalid w V hinst
    exact hvalid V w (instantiates_sound R hinst (fun _ _ h => h))
  · intro hfo V' w hant
    obtain ⟨V, hinst, hle⟩ := instantiates_minimal R A w V' hant
    have hinst' : Instantiates R A w V V := instantiates_anti R hle hinst
    exact (eval_mono_of_isPositive_isNegative R hle B).1 hB w (hfo w V hinst')

end SahlqvistCorrespondence

end
