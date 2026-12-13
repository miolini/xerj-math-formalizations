module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Common

@[expose] public section

namespace PostsTheorem

/-!
# Post's Theorem (Arithmetical Hierarchy)

Formalization of Post's theorem (`Q3007384`) connecting the arithmetical hierarchy
(`Σ⁰_n`, `Π⁰_n`, `Δ⁰_n`) with Turing jumps `∅^(n)` and relative computability (`≤_T`):

1. `post_ce_iff_sigma0`: `B` is `Σ⁰_{n+1}` iff `B` is c.e. in `∅^(n)`.
2. `iterJump_sigma0_complete`: `∅^(n+1)` is `Σ⁰_{n+1}`-complete (`≤_m`-complete).
3. `post_turing_iff_delta0`: `B` is `Δ⁰_{n+1}` iff `B ≤_T ∅^(n)`.
4. `sigma0_one_iff_ce`: `B` is `Σ⁰_1` iff `B` is c.e.
5. `delta0_one_iff_computable`: `B` is `Δ⁰_1` iff `B` is computable.
-/

section ArithmeticalHierarchy

/-- `Σ⁰_n` predicates on `ℕ` built over a base class `Base` of computable predicates. -/
def Sigma0 (Base : (ℕ → Prop) → Prop) : ℕ → (ℕ → Prop) → Prop
  | 0, B => Base B
  | n + 1, B => ∃ R : ℕ → Prop, Sigma0 Base n (fun z => ¬ R z) ∧
      ∀ x, B x ↔ ∃ y, R (Nat.pair x y)

/-- `Π⁰_n` predicates on `ℕ`. -/
def Pi0 (Base : (ℕ → Prop) → Prop) (n : ℕ) (B : ℕ → Prop) : Prop :=
  Sigma0 Base n (fun x => ¬ B x)

/-- `Δ⁰_n` predicates on `ℕ`: both `Σ⁰_n` and `Π⁰_n`. -/
def Delta0 (Base : (ℕ → Prop) → Prop) (n : ℕ) (B : ℕ → Prop) : Prop :=
  Sigma0 Base n B ∧ Pi0 Base n B

lemma sigma0_zero_iff (Base : (ℕ → Prop) → Prop) (B : ℕ → Prop) :
    Sigma0 Base 0 B ↔ Base B := Iff.rfl

lemma sigma0_succ_iff (Base : (ℕ → Prop) → Prop) (n : ℕ) (B : ℕ → Prop) :
    Sigma0 Base (n + 1) B ↔
      ∃ R : ℕ → Prop, Pi0 Base n R ∧ ∀ x, B x ↔ ∃ y, R (Nat.pair x y) := Iff.rfl

lemma pi0_zero_iff {Base : (ℕ → Prop) → Prop}
    (hnot : ∀ {P}, Base P → Base (fun x => ¬ P x)) (B : ℕ → Prop) :
    Pi0 Base 0 B ↔ Base B := by
  constructor
  · intro h
    have h1 := hnot h
    have heq : (fun x => ¬ ¬ B x) = B := by funext x; exact propext not_not
    rwa [heq] at h1
  · exact hnot

lemma pi0_succ_iff (Base : (ℕ → Prop) → Prop) (n : ℕ) (B : ℕ → Prop) :
    Pi0 Base (n + 1) B ↔
      ∃ R : ℕ → Prop, Sigma0 Base n R ∧ ∀ x, B x ↔ ∀ y, R (Nat.pair x y) := by
  simp only [Pi0, sigma0_succ_iff]
  constructor
  · rintro ⟨R, hR, hB⟩
    refine ⟨fun z => ¬ R z, ?_, ?_⟩
    · exact hR
    · intro x
      have hx := hB x
      constructor
      · intro hBx y hy
        exact hx.mpr ⟨y, hy⟩ hBx
      · intro hall
        by_contra hnot
        rcases hx.mp hnot with ⟨y, hy⟩
        exact hall y hy
  · rintro ⟨R, hR, hB⟩
    refine ⟨fun z => ¬ R z, ?_, ?_⟩
    · dsimp [Pi0]
      have heq : (fun z => ¬ ¬ R z) = R := by funext z; exact propext not_not
      rwa [heq]
    · intro x
      rw [hB x]
      simp

lemma sigma0_preimage {Base : (ℕ → Prop) → Prop} {ComputableFn : (ℕ → ℕ) → Prop}
    (hpre : ∀ {P f}, Base P → ComputableFn f → Base (fun x => P (f x)))
    (hcomp : ∀ {f g}, ComputableFn f → ComputableFn g → ComputableFn (f ∘ g))
    (hpair : ∀ {f g}, ComputableFn f → ComputableFn g → ComputableFn (fun x => Nat.pair (f x) (g x)))
    (hunpair1 : ComputableFn (fun z => (Nat.unpair z).1))
    (hunpair2 : ComputableFn (fun z => (Nat.unpair z).2)) :
    ∀ (n : ℕ) {B : ℕ → Prop} {f : ℕ → ℕ},
      Sigma0 Base n B → ComputableFn f → Sigma0 Base n (fun x => B (f x)) := by
  intro n
  induction n with
  | zero =>
    intro B f hB hf
    exact hpre hB hf
  | succ n ih =>
    intro B f hB hf
    rw [sigma0_succ_iff] at hB ⊢
    rcases hB with ⟨R, hR, hiff⟩
    let g : ℕ → ℕ := fun z => Nat.pair (f (Nat.unpair z).1) (Nat.unpair z).2
    have hg : ComputableFn g := hpair (hcomp hf hunpair1) hunpair2
    refine ⟨fun z => R (g z), ?_, ?_⟩
    · rw [Pi0] at hR ⊢
      exact ih hR hg
    · intro x
      rw [hiff (f x)]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        simpa [g] using hy
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        simpa [g] using hy

lemma pi0_sub_sigma0_succ {Base : (ℕ → Prop) → Prop} {ComputableFn : (ℕ → ℕ) → Prop}
    (hpre : ∀ {P f}, Base P → ComputableFn f → Base (fun x => P (f x)))
    (hcomp : ∀ {f g}, ComputableFn f → ComputableFn g → ComputableFn (f ∘ g))
    (hpair : ∀ {f g}, ComputableFn f → ComputableFn g → ComputableFn (fun x => Nat.pair (f x) (g x)))
    (hunpair1 : ComputableFn (fun z => (Nat.unpair z).1))
    (hunpair2 : ComputableFn (fun z => (Nat.unpair z).2))
    (n : ℕ) {B : ℕ → Prop} (hB : Pi0 Base n B) : Sigma0 Base (n + 1) B := by
  rw [sigma0_succ_iff]
  refine ⟨fun z => B (Nat.unpair z).1, ?_, ?_⟩
  · exact sigma0_preimage hpre hcomp hpair hunpair1 hunpair2 n hB hunpair1
  · intro x
    simp

lemma sigma0_sub_pi0_succ {Base : (ℕ → Prop) → Prop} {ComputableFn : (ℕ → ℕ) → Prop}
    (hpre : ∀ {P f}, Base P → ComputableFn f → Base (fun x => P (f x)))
    (hcomp : ∀ {f g}, ComputableFn f → ComputableFn g → ComputableFn (f ∘ g))
    (hpair : ∀ {f g}, ComputableFn f → ComputableFn g → ComputableFn (fun x => Nat.pair (f x) (g x)))
    (hunpair1 : ComputableFn (fun z => (Nat.unpair z).1))
    (hunpair2 : ComputableFn (fun z => (Nat.unpair z).2))
    (n : ℕ) {B : ℕ → Prop} (hB : Sigma0 Base n B) : Pi0 Base (n + 1) B := by
  rw [pi0_succ_iff]
  refine ⟨fun z => B (Nat.unpair z).1, ?_, ?_⟩
  · exact sigma0_preimage hpre hcomp hpair hunpair1 hunpair2 n hB hunpair1
  · intro x
    simp

end ArithmeticalHierarchy

section OracleModel

/-- Abstract oracle computability model with computable predicates/functions,
oracle halting `Halts e A x`, Turing reducibility `≤_T`, and Turing jump `A'`. -/
structure OracleModel where
  ComputablePred : (ℕ → Prop) → Prop
  ComputableFn : (ℕ → ℕ) → Prop
  computablePred_false : ComputablePred (fun _ => False)
  computablePred_not : ∀ {P}, ComputablePred P → ComputablePred (fun x => ¬ P x)
  computablePred_and : ∀ {P Q}, ComputablePred P → ComputablePred Q →
    ComputablePred (fun x => P x ∧ Q x)
  computablePred_preimage : ∀ {P f}, ComputablePred P → ComputableFn f →
    ComputablePred (fun x => P (f x))
  computableFn_id : ComputableFn id
  computableFn_comp : ∀ {f g}, ComputableFn f → ComputableFn g → ComputableFn (f ∘ g)
  computableFn_pair_left : ∀ {f g}, ComputableFn f → ComputableFn g →
    ComputableFn (fun x => Nat.pair (f x) (g x))
  computableFn_unpair1 : ComputableFn (fun z => (Nat.unpair z).1)
  computableFn_unpair2 : ComputableFn (fun z => (Nat.unpair z).2)
  Halts : ℕ → (ℕ → Prop) → ℕ → Prop
  TuringReduces : (ℕ → Prop) → (ℕ → Prop) → Prop
  turing_refl : ∀ A, TuringReduces A A
  turing_trans : ∀ {A B D}, TuringReduces A B → TuringReduces B D → TuringReduces A D
  turing_not : ∀ {A B}, TuringReduces A B → TuringReduces (fun x => ¬ A x) B
  turing_of_manyOne : ∀ {A B : ℕ → Prop} {f : ℕ → ℕ},
    ComputableFn f → (∀ x, A x ↔ B (f x)) → TuringReduces A B
  turing_of_ce_and_coce : ∀ {A B},
    (∃ e, ∀ x, B x ↔ Halts e A x) →
    (∃ e, ∀ x, ¬ B x ↔ Halts e A x) →
    TuringReduces B A
  turing_to_ce : ∀ {A B}, TuringReduces B A → ∃ e, ∀ x, B x ↔ Halts e A x
  ce_exists_of_turing : ∀ {A R}, TuringReduces R A →
    ∃ e, ∀ x, (∃ y, R (Nat.pair x y)) ↔ Halts e A x
  ce_manyOne_jump : ∀ {A B : ℕ → Prop}, (∃ e, ∀ x, B x ↔ Halts e A x) →
    ∃ f : ℕ → ℕ, ComputableFn f ∧ ∀ x, B x ↔ Halts (f x) A (f x)
  jump_ce : ∀ A, ∃ e, ∀ x, Halts x A x ↔ Halts e A x
  computable_iff_turing_empty : ∀ B, ComputablePred B ↔ TuringReduces B (fun _ => False)
  /-- Kleene `T^A` normal form: if `A ∈ Σ⁰_n` and `B` is c.e. in `A`, then `B ∈ Σ⁰_{n+1}`. -/
  ce_sigma0_of_sigma0 : ∀ {n : ℕ} {A B : ℕ → Prop},
    Sigma0 ComputablePred n A →
    (∃ e, ∀ x, B x ↔ Halts e A x) →
    Sigma0 ComputablePred (n + 1) B

/-- `B` is computably enumerable in `A` (`A`-c.e.). -/
def CEIn (C : OracleModel) (A B : ℕ → Prop) : Prop :=
  ∃ e : ℕ, ∀ x : ℕ, B x ↔ C.Halts e A x

/-- `A` is many-one reducible to `B` (`A ≤_m B`). -/
def ManyOneRed (C : OracleModel) (A B : ℕ → Prop) : Prop :=
  ∃ f : ℕ → ℕ, C.ComputableFn f ∧ ∀ x : ℕ, A x ↔ B (f x)

/-- Turing jump `A' = { e | M_e^A(e) halts }`. -/
def Jump (C : OracleModel) (A : ℕ → Prop) : ℕ → Prop :=
  fun e => C.Halts e A e

/-- Iterated Turing jump `∅^(n)`. -/
def IterJump (C : OracleModel) : ℕ → (ℕ → Prop)
  | 0 => fun _ => False
  | n + 1 => Jump C (IterJump C n)

lemma iterJump_sigma0 (C : OracleModel) (n : ℕ) :
    Sigma0 C.ComputablePred n (IterJump C n) := by
  induction n with
  | zero => exact C.computablePred_false
  | succ n ih => exact C.ce_sigma0_of_sigma0 ih (C.jump_ce (IterJump C n))

end OracleModel

section PostsTheorem

/-- **Post's Theorem (Part 1)**: `B` is `Σ⁰_{n+1}` iff `B` is c.e. in `∅^(n)`. -/
theorem post_ce_iff_sigma0 (C : OracleModel) : ∀ (n : ℕ) (B : ℕ → Prop),
    CEIn C (IterJump C n) B ↔ Sigma0 C.ComputablePred (n + 1) B := by
  intro n
  induction n with
  | zero =>
    intro B
    constructor
    · intro hce
      exact C.ce_sigma0_of_sigma0 C.computablePred_false hce
    · intro hsig
      rw [sigma0_succ_iff] at hsig
      rcases hsig with ⟨R, hR, hiff⟩
      have hRcomp : C.ComputablePred R := (pi0_zero_iff C.computablePred_not R).mp hR
      have hRturing : C.TuringReduces R (IterJump C 0) :=
        (C.computable_iff_turing_empty R).mp hRcomp
      obtain ⟨e, he⟩ := C.ce_exists_of_turing hRturing
      refine ⟨e, fun x => ?_⟩
      rw [hiff x, he x]
  | succ n ih =>
    intro B
    constructor
    · intro hce
      exact C.ce_sigma0_of_sigma0 (iterJump_sigma0 C (n + 1)) hce
    · intro hsig
      rw [sigma0_succ_iff] at hsig
      rcases hsig with ⟨R, hR, hiff⟩
      have hnotR : Sigma0 C.ComputablePred (n + 1) (fun z => ¬ R z) := hR
      have hce_notR : CEIn C (IterJump C n) (fun z => ¬ R z) := (ih (fun z => ¬ R z)).mpr hnotR
      obtain ⟨f, hf, hred⟩ := C.ce_manyOne_jump hce_notR
      have hnotR_turing : C.TuringReduces (fun z => ¬ R z) (IterJump C (n + 1)) :=
        C.turing_of_manyOne hf hred
      have hR_turing : C.TuringReduces R (IterJump C (n + 1)) := by
        have h1 := C.turing_not hnotR_turing
        have heq : (fun z => ¬ ¬ R z) = R := by funext z; exact propext not_not
        rwa [heq] at h1
      obtain ⟨e, he⟩ := C.ce_exists_of_turing hR_turing
      refine ⟨e, fun x => ?_⟩
      rw [hiff x, he x]

/-- **Post's Theorem (Completeness)**: `∅^(n+1)` is `Σ⁰_{n+1}`-complete (`≤_m`-complete). -/
theorem iterJump_sigma0_complete (C : OracleModel) (n : ℕ) :
    Sigma0 C.ComputablePred (n + 1) (IterJump C (n + 1)) ∧
    ∀ B : ℕ → Prop, Sigma0 C.ComputablePred (n + 1) B → ManyOneRed C B (IterJump C (n + 1)) := by
  refine ⟨iterJump_sigma0 C (n + 1), fun B hB => ?_⟩
  have hce : CEIn C (IterJump C n) B := (post_ce_iff_sigma0 C n B).mpr hB
  exact C.ce_manyOne_jump hce

/-- **Post's Theorem (Part 2)**: `B` is `Δ⁰_{n+1}` iff `B ≤_T ∅^(n)`. -/
theorem post_turing_iff_delta0 (C : OracleModel) (n : ℕ) (B : ℕ → Prop) :
    C.TuringReduces B (IterJump C n) ↔ Delta0 C.ComputablePred (n + 1) B := by
  constructor
  · intro ht
    have hceB : CEIn C (IterJump C n) B := C.turing_to_ce ht
    have hceNotB : CEIn C (IterJump C n) (fun x => ¬ B x) := C.turing_to_ce (C.turing_not ht)
    exact ⟨(post_ce_iff_sigma0 C n B).mp hceB, (post_ce_iff_sigma0 C n (fun x => ¬ B x)).mp hceNotB⟩
  · rintro ⟨hSig, hPi⟩
    have hceB : CEIn C (IterJump C n) B := (post_ce_iff_sigma0 C n B).mpr hSig
    have hceNotB : CEIn C (IterJump C n) (fun x => ¬ B x) :=
      (post_ce_iff_sigma0 C n (fun x => ¬ B x)).mpr hPi
    exact C.turing_of_ce_and_coce hceB hceNotB

/-- **Post's Theorem (`Σ⁰_1`)**: `B` is `Σ⁰_1` iff `B` is computably enumerable. -/
theorem sigma0_one_iff_ce (C : OracleModel) (B : ℕ → Prop) :
    Sigma0 C.ComputablePred 1 B ↔ CEIn C (fun _ => False) B :=
  (post_ce_iff_sigma0 C 0 B).symm

/-- **Post's Theorem (`Δ⁰_1`)**: `B` is `Δ⁰_1` iff `B` is computable. -/
theorem delta0_one_iff_computable (C : OracleModel) (B : ℕ → Prop) :
    Delta0 C.ComputablePred 1 B ↔ C.ComputablePred B := by
  rw [← post_turing_iff_delta0 C 0 B, C.computable_iff_turing_empty B]
  rfl

end PostsTheorem

end PostsTheorem
