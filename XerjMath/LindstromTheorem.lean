/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Lindström's Theorem

This file formalizes **Lindström's theorem** (1969): any regular abstract logic extending
first-order logic that satisfies both the Compactness theorem and the Downward Löwenheim-Skolem
theorem has the same expressive power as first-order logic.

## Main Results

- `LindstromTheorem.AbstractLogic`: Regular abstract logic over `FirstOrder.Language.{u, u}`.
- `LindstromTheorem.HasCompactness`, `LindstromTheorem.HasDownwardLS`: The compactness and
  downward Löwenheim-Skolem properties for an abstract logic.
- `LindstromTheorem.karp_iso_of_backAndForth`: Karp's partial-isomorphism theorem for countable
  structures with a back-and-forth system.
- `LindstromTheorem.lindstrom_finite`: Every sentence of a compact, downward Löwenheim-Skolem
  regular abstract logic over a finite language is equivalent to a first-order sentence.
-/

open FirstOrder Language

public section

namespace LindstromTheorem

universe u

/-- A regular abstract logic over `FirstOrder.Language.{u, u}`: it assigns sentences and a
satisfaction relation to each language, is invariant under isomorphism, extends first-order logic,
is closed under negation and conjunction, and supports relativization and reducts. -/
structure AbstractLogic : Type (u + 1) where
  Sentence : Language.{u} → Type u
  models : ∀ {L : Language.{u}} (M : Type u) [L.Structure M], Sentence L → Prop
  iso_invariant : ∀ {L : Language.{u}} {M N : Type u} [L.Structure M] [L.Structure N],
    (M ≃[L] N) → ∀ φ : Sentence L, models M φ ↔ models N φ
  embedFO : ∀ {L : Language.{u}}, L.Sentence → Sentence L
  models_embedFO : ∀ {L : Language.{u}} (M : Type u) [L.Structure M] (φ : L.Sentence),
    models M (embedFO φ) ↔ M ⊨ φ
  not : ∀ {L : Language.{u}}, Sentence L → Sentence L
  models_not : ∀ {L : Language.{u}} (M : Type u) [L.Structure M] (φ : Sentence L),
    models M (not φ) ↔ ¬ models M φ
  and : ∀ {L : Language.{u}}, Sentence L → Sentence L → Sentence L
  models_and : ∀ {L : Language.{u}} (M : Type u) [L.Structure M] (φ ψ : Sentence L),
    models M (and φ ψ) ↔ models M φ ∧ models M ψ
  relativize : ∀ {L L' : Language.{u}}, (L →ᴸ L') → L'.Relations 1 → Sentence L → Sentence L'
  models_relativize : ∀ {L L' : Language.{u}} (f : L →ᴸ L') (P : L'.Relations 1)
    (M : Type u) [L'.Structure M]
    (S : @Language.Substructure L M (f.reduct M)),
    (∀ x : M, x ∈ S ↔ Structure.RelMap P ![x]) →
    ∀ φ : Sentence L, @models L' M _ (relativize f P φ) ↔ @models L (↥S) _ φ
  reduct : ∀ {L L' : Language.{u}}, (L →ᴸ L') → Sentence L → Sentence L'
  models_reduct : ∀ {L L' : Language.{u}} (f : L →ᴸ L') (M : Type u) [L'.Structure M]
    (φ : Sentence L), @models L' M _ (reduct f φ) ↔ @models L M (f.reduct M) φ

/-- Compactness for an abstract logic: every finitely satisfiable theory is satisfiable. -/
def HasCompactness (ℒ : AbstractLogic.{u}) : Prop :=
  ∀ {L : Language.{u}} (T : Set (ℒ.Sentence L)),
    (∀ T₀ : Finset (ℒ.Sentence L), (T₀ : Set (ℒ.Sentence L)) ⊆ T →
      ∃ (M : Type u) (_ : Nonempty M) (_ : L.Structure M), ∀ φ ∈ T₀, ℒ.models M φ) →
    ∃ (M : Type u) (_ : Nonempty M) (_ : L.Structure M), ∀ φ ∈ T, ℒ.models M φ

/-- Downward Löwenheim-Skolem for an abstract logic: every satisfiable countable theory in a
countable language has a countable model. -/
def HasDownwardLS (ℒ : AbstractLogic.{u}) : Prop :=
  ∀ {L : Language.{u}},
    Countable (Σ n, L.Functions n) → Countable (Σ n, L.Relations n) →
    ∀ (T : Set (ℒ.Sentence L)), Countable T →
    (∃ (M : Type u) (_ : Nonempty M) (_ : L.Structure M), ∀ φ ∈ T, ℒ.models M φ) →
    ∃ (M : Type u) (_ : Nonempty M) (_ : Countable M) (_ : L.Structure M),
      ∀ φ ∈ T, ℒ.models M φ

section Karp

/-- **Karp's Partial-Isomorphism Theorem**: If two countable nonempty `L`-structures `A` and `B`
admit a back-and-forth family of `2n`-ary tuple relations `P n` preserving equality, relations,
and function graphs, then `A ≃[L] B`. -/
theorem karp_iso_of_backAndForth {L : Language.{u}}
    (A B : Type u) [Nonempty A] [Nonempty B] [Countable A] [Countable B]
    [L.Structure A] [L.Structure B]
    (P : ∀ n : ℕ, (Fin n → A) → (Fin n → B) → Prop)
    (hP0 : P 0 ![] ![])
    (hP_forth : ∀ n x y, P n x y → ∀ a : A, ∃ b : B, P (n + 1) (Fin.snoc x a) (Fin.snoc y b))
    (hP_back : ∀ n x y, P n x y → ∀ b : B, ∃ a : A, P (n + 1) (Fin.snoc x a) (Fin.snoc y b))
    (hP_eq : ∀ n x y, P n x y → ∀ i j : Fin n, x i = x j ↔ y i = y j)
    (hP_rel : ∀ n x y, P n x y →
      ∀ {m : ℕ} (R : L.Relations m) (ts : Fin m → Fin n),
        Structure.RelMap R (x ∘ ts) ↔ Structure.RelMap R (y ∘ ts))
    (hP_fun : ∀ n x y, P n x y →
      ∀ {m : ℕ} (f : L.Functions m) (ts : Fin m → Fin n) (j : Fin n),
        Structure.funMap f (x ∘ ts) = x j ↔ Structure.funMap f (y ∘ ts) = y j) :
    Nonempty (A ≃[L] B) := by
  classical
  obtain ⟨enumA, h_enumA⟩ := exists_surjective_nat A
  obtain ⟨enumB, h_enumB⟩ := exists_surjective_nat B
  -- Build a chain `(x n : Fin (2 * n) → A, y n : Fin (2 * n) → B)` extending at each step by
  -- `enumA n` on the left and `enumB n` on the right.
  let Step (n : ℕ) := Σ' (x : Fin (2 * n) → A) (y : Fin (2 * n) → B), P (2 * n) x y
  let next : ∀ n, Step n → Step (n + 1) := fun n ⟨x, y, hxy⟩ =>
    let hb_ex := hP_forth (2 * n) x y hxy (enumA n)
    let b₁ := Classical.choose hb_ex
    let hb₁ : P (2 * n + 1) (Fin.snoc x (enumA n)) (Fin.snoc y b₁) := Classical.choose_spec hb_ex
    let ha_ex := hP_back (2 * n + 1) (Fin.snoc x (enumA n)) (Fin.snoc y b₁) hb₁ (enumB n)
    let a₂ := Classical.choose ha_ex
    let ha₂ : P (2 * n + 1 + 1) (Fin.snoc (Fin.snoc x (enumA n)) a₂) (Fin.snoc (Fin.snoc y b₁) (enumB n)) :=
      Classical.choose_spec ha_ex
    ⟨Fin.snoc (Fin.snoc x (enumA n)) a₂, Fin.snoc (Fin.snoc y b₁) (enumB n), ha₂⟩
  let seq : ∀ n, Step n := Nat.rec ⟨![], ![], hP0⟩ next
  let x (n : ℕ) : Fin (2 * n) → A := (seq n).1
  let y (n : ℕ) : Fin (2 * n) → B := (seq n).2.1
  have hP_seq : ∀ n, P (2 * n) (x n) (y n) := fun n => (seq n).2.2
  have hx_step : ∀ n (i : Fin (2 * n)),
      x (n + 1) (Fin.castLE (by omega : 2 * n ≤ 2 * (n + 1)) i) = x n i := by
    intro n i
    have h_step : seq (n + 1) = next n (seq n) := rfl
    dsimp only [x]
    rw [h_step]
    rcases seq n with ⟨xn, yn, hxy⟩
    dsimp only [next]
    have h1 : (Fin.castLE (by omega : 2 * n ≤ 2 * (n + 1)) i : Fin (2 * (n + 1))) =
        (Fin.castLE (by omega : 2 * n ≤ 2 * n + 1) i).castSucc := rfl
    have h2 : (Fin.castLE (by omega : 2 * n ≤ 2 * n + 1) i : Fin (2 * n + 1)) = i.castSucc := rfl
    rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
  have hy_step : ∀ n (i : Fin (2 * n)),
      y (n + 1) (Fin.castLE (by omega : 2 * n ≤ 2 * (n + 1)) i) = y n i := by
    intro n i
    have h_step : seq (n + 1) = next n (seq n) := rfl
    dsimp only [y]
    rw [h_step]
    rcases seq n with ⟨xn, yn, hxy⟩
    dsimp only [next]
    have h1 : (Fin.castLE (by omega : 2 * n ≤ 2 * (n + 1)) i : Fin (2 * (n + 1))) =
        (Fin.castLE (by omega : 2 * n ≤ 2 * n + 1) i).castSucc := rfl
    have h2 : (Fin.castLE (by omega : 2 * n ≤ 2 * n + 1) i : Fin (2 * n + 1)) = i.castSucc := rfl
    rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
  have hx_mono : ∀ {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (i : Fin (2 * n₁)),
      x n₂ (Fin.castLE (Nat.mul_le_mul_left 2 hle) i) = x n₁ i := by
    intro n₁ n₂ hle
    induction hle with
    | refl => intro i; rfl
    | @step m hle' ih =>
      intro i
      rw [← ih i]
      exact hx_step m (Fin.castLE (Nat.mul_le_mul_left 2 hle') i)
  have hy_mono : ∀ {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (i : Fin (2 * n₁)),
      y n₂ (Fin.castLE (Nat.mul_le_mul_left 2 hle) i) = y n₁ i := by
    intro n₁ n₂ hle
    induction hle with
    | refl => intro i; rfl
    | @step m hle' ih =>
      intro i
      rw [← ih i]
      exact hy_step m (Fin.castLE (Nat.mul_le_mul_left 2 hle') i)
  have hx_hit : ∀ n, ∃ i : Fin (2 * (n + 1)), x (n + 1) i = enumA n := by
    intro n
    refine ⟨⟨2 * n, by omega⟩, ?_⟩
    have h_step : seq (n + 1) = next n (seq n) := rfl
    dsimp only [x]
    rw [h_step]
    rcases seq n with ⟨xn, yn, hxy⟩
    dsimp only [next]
    have h1 : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) =
        (⟨2 * n, Nat.lt_succ_self (2 * n)⟩ : Fin (2 * n + 1)).castSucc := rfl
    have h2 : (⟨2 * n, Nat.lt_succ_self (2 * n)⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) := rfl
    rw [h1, Fin.snoc_castSucc, h2]
    exact Fin.snoc_last _ _
  have hy_hit : ∀ n, ∃ i : Fin (2 * (n + 1)), y (n + 1) i = enumB n := by
    intro n
    refine ⟨⟨2 * n + 1, by omega⟩, ?_⟩
    have h_step : seq (n + 1) = next n (seq n) := rfl
    dsimp only [y]
    rw [h_step]
    rcases seq n with ⟨xn, yn, hxy⟩
    dsimp only [next]
    have h1 : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) = Fin.last (2 * n + 1) := rfl
    rw [h1]
    exact Fin.snoc_last _ _
  have hx_surj : ∀ a : A, ∃ (n : ℕ) (i : Fin (2 * n)), x n i = a := by
    intro a
    obtain ⟨n, rfl⟩ := h_enumA a
    obtain ⟨i, hi⟩ := hx_hit n
    exact ⟨n + 1, i, hi⟩
  have hy_surj : ∀ b : B, ∃ (n : ℕ) (i : Fin (2 * n)), y n i = b := by
    intro b
    obtain ⟨n, rfl⟩ := h_enumB b
    obtain ⟨i, hi⟩ := hy_hit n
    exact ⟨n + 1, i, hi⟩
  -- Define `f : A → B` and `g : B → A` via `hx_surj` / `hy_surj`.
  let f (a : A) : B :=
    let n := Classical.choose (hx_surj a)
    let i := Classical.choose (Classical.choose_spec (hx_surj a))
    y n i
  let g (b : B) : A :=
    let n := Classical.choose (hy_surj b)
    let i := Classical.choose (Classical.choose_spec (hy_surj b))
    x n i
  have hf_at : ∀ n (i : Fin (2 * n)), f (x n i) = y n i := by
    intro n i
    dsimp only [f]
    let n' := Classical.choose (hx_surj (x n i))
    let i' := Classical.choose (Classical.choose_spec (hx_surj (x n i)))
    have hi' : x n' i' = x n i := Classical.choose_spec (Classical.choose_spec (hx_surj (x n i)))
    let M := max n n'
    have hM1 : n ≤ M := le_max_left n n'
    have hM2 : n' ≤ M := le_max_right n n'
    have hxeq : x M (Fin.castLE (by omega) i') = x M (Fin.castLE (by omega) i) := by
      rw [hx_mono hM2 i', hx_mono hM1 i, hi']
    have hyeq : y M (Fin.castLE (by omega) i') = y M (Fin.castLE (by omega) i) :=
      (hP_eq (2 * M) (x M) (y M) (hP_seq M) _ _).mp hxeq
    rw [hy_mono hM2 i', hy_mono hM1 i] at hyeq
    exact hyeq
  have hg_at : ∀ n (i : Fin (2 * n)), g (y n i) = x n i := by
    intro n i
    dsimp only [g]
    let n' := Classical.choose (hy_surj (y n i))
    let i' := Classical.choose (Classical.choose_spec (hy_surj (y n i)))
    have hi' : y n' i' = y n i := Classical.choose_spec (Classical.choose_spec (hy_surj (y n i)))
    let M := max n n'
    have hM1 : n ≤ M := le_max_left n n'
    have hM2 : n' ≤ M := le_max_right n n'
    have hyeq : y M (Fin.castLE (by omega) i') = y M (Fin.castLE (by omega) i) := by
      rw [hy_mono hM2 i', hy_mono hM1 i, hi']
    have hxeq : x M (Fin.castLE (by omega) i') = x M (Fin.castLE (by omega) i) :=
      (hP_eq (2 * M) (x M) (y M) (hP_seq M) _ _).mpr hyeq
    rw [hx_mono hM2 i', hx_mono hM1 i] at hxeq
    exact hxeq
  have hfg_left : Function.LeftInverse g f := by
    intro a
    obtain ⟨n, i, rfl⟩ := hx_surj a
    rw [hf_at, hg_at]
  have hfg_right : Function.RightInverse g f := by
    intro b
    obtain ⟨n, i, rfl⟩ := hy_surj b
    rw [hg_at, hf_at]
  refine ⟨⟨⟨f, g, hfg_left, hfg_right⟩, ?_, ?_⟩⟩
  · intro m fn a
    -- Pick a single stage `N` containing `a 0, ..., a (m - 1)` and `Structure.funMap fn a`.
    have h_ex : ∃ N : ℕ, (∀ k : Fin m, ∃ i : Fin (2 * N), x N i = a k) ∧
        (∃ j : Fin (2 * N), x N j = Structure.funMap fn a) := by
      have h_ak : ∀ k : Fin m, ∃ (n : ℕ) (i : Fin (2 * n)), x n i = a k := fun k => hx_surj (a k)
      choose na ia hia using h_ak
      obtain ⟨nf, jf, hjf⟩ := hx_surj (Structure.funMap fn a)
      let N := max nf (Finset.univ.sup na)
      refine ⟨N, fun k => ?_, ⟨Fin.castLE (by omega) jf, ?_⟩⟩
      · have hle : na k ≤ N := (Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _)
        exact ⟨Fin.castLE (by omega) (ia k), by rw [hx_mono hle]; exact hia k⟩
      · have hle : nf ≤ N := le_max_left _ _
        rw [hx_mono hle]; exact hjf
    obtain ⟨N, ha_in, j, hj⟩ := h_ex
    choose ts hts using ha_in
    have h_lhs : Structure.funMap fn (x N ∘ ts) = x N j := by
      have : x N ∘ ts = a := funext hts
      rw [this, hj]
    have h_rhs : Structure.funMap fn (y N ∘ ts) = y N j :=
      (hP_fun (2 * N) (x N) (y N) (hP_seq N) fn ts j).mp h_lhs
    have hfa : f ∘ a = y N ∘ ts := by
      ext k
      simp only [Function.comp_apply, ← hts k, hf_at]
    change f (Structure.funMap fn a) = Structure.funMap fn (f ∘ a)
    rw [← hj, hf_at, hfa, h_rhs]
  · intro m R a
    have h_ex : ∃ N : ℕ, ∀ k : Fin m, ∃ i : Fin (2 * N), x N i = a k := by
      have h_ak : ∀ k : Fin m, ∃ (n : ℕ) (i : Fin (2 * n)), x n i = a k := fun k => hx_surj (a k)
      choose na ia hia using h_ak
      let N := Finset.univ.sup na
      refine ⟨N, fun k => ?_⟩
      have hle : na k ≤ N := Finset.le_sup (Finset.mem_univ k)
      exact ⟨Fin.castLE (Nat.mul_le_mul_left 2 hle) (ia k), by rw [hx_mono hle]; exact hia k⟩
    obtain ⟨N, ha_in⟩ := h_ex
    choose ts hts using ha_in
    have hfa : f ∘ a = y N ∘ ts := by
      ext k
      simp only [Function.comp_apply, ← hts k, hf_at]
    change Structure.RelMap R (f ∘ a) ↔ Structure.RelMap R a
    rw [hfa, show a = x N ∘ ts from (funext hts).symm]
    exact (hP_rel (2 * N) (x N) (y N) (hP_seq N) R ts).symm

end Karp

section EFType

/-- Atomic formula codes with `n` free variables and depth `≤ 1` over a language `L`. -/
@[expose] def AtomCode (L : Language.{u}) (n : ℕ) : Type u :=
  ULift.{u} (Fin n × Fin n) ⊕
    (Σ f : (Σ m, L.Functions m), (Fin f.1 → Fin n) × Fin n) ⊕
    (Σ R : (Σ m, L.Relations m), Fin R.1 → Fin n)

instance instFiniteAtomCode (L : Language.{u}) (n : ℕ)
    [Finite (Σ m, L.Functions m)] [Finite (Σ m, L.Relations m)] :
    Finite (AtomCode L n) := by
  dsimp only [AtomCode]
  infer_instance

noncomputable instance instFintypeAtomCode (L : Language.{u}) (n : ℕ)
    [Finite (Σ m, L.Functions m)] [Finite (Σ m, L.Relations m)] :
    Fintype (AtomCode L n) := Fintype.ofFinite (AtomCode L n)

/-- Convert an `AtomCode` to a `BoundedFormula Empty n`. -/
def atomToFormula {L : Language.{u}} {n : ℕ} : AtomCode L n → L.BoundedFormula Empty n
  | Sum.inl ⟨(i, j)⟩ => Term.var (Sum.inr i) =' Term.var (Sum.inr j)
  | Sum.inr (Sum.inl ⟨⟨_, f⟩, ts, j⟩) =>
      Term.func f (fun k => Term.var (Sum.inr (ts k))) =' Term.var (Sum.inr j)
  | Sum.inr (Sum.inr ⟨⟨_, R⟩, ts⟩) =>
      Relations.boundedFormula R (fun k => Term.var (Sum.inr (ts k)))

/-- Depth-`k` Ehrenfeucht-Fraïssé type with `n` free variables. -/
@[expose] def EFType (L : Language.{u}) : ℕ → ℕ → Type u
  | 0, n => AtomCode L n → Bool
  | k + 1, n => EFType L k (n + 1) → Bool

instance instFiniteEFType (L : Language.{u})
    [Finite (Σ m, L.Functions m)] [Finite (Σ m, L.Relations m)] :
    ∀ k n, Finite (EFType L k n)
  | 0, n => by dsimp only [EFType]; infer_instance
  | k + 1, n => by
    have := instFiniteEFType L k (n + 1)
    dsimp only [EFType]
    infer_instance

noncomputable instance instFintypeEFType (L : Language.{u})
    [Finite (Σ m, L.Functions m)] [Finite (Σ m, L.Relations m)] (k n : ℕ) :
    Fintype (EFType L k n) := Fintype.ofFinite (EFType L k n)

/-- Compute the depth-`k` Ehrenfeucht-Fraïssé type of a tuple `v : Fin n → M`. -/
noncomputable def efType {L : Language.{u}} :
    ∀ (k : ℕ) {n : ℕ} (M : Type u) [L.Structure M], (Fin n → M) → EFType L k n
  | 0, _, M, _, v => by
    classical
    exact fun α => decide ((atomToFormula α).Realize Empty.elim v)
  | k + 1, _, M, _, v => by
    classical
    exact fun τ => decide (∃ a : M, efType k M (Fin.snoc v a) = τ)

/-- Canonical first-order formula characterizing an `EFType L k n`. -/
noncomputable def efToFormula {L : Language.{u}}
    [Finite (Σ m, L.Functions m)] [Finite (Σ m, L.Relations m)] :
    ∀ {k n : ℕ}, EFType L k n → L.BoundedFormula Empty n
  | 0, n, τ =>
    (Finset.univ.toList.map fun α : AtomCode L n =>
      if τ α then atomToFormula α else (atomToFormula α).not).foldr (· ⊓ ·) ⊤
  | k + 1, n, τ =>
    let conj := (Finset.univ.toList.map fun τ' : EFType L k (n + 1) =>
      if τ τ' then (efToFormula τ').ex else ⊤).foldr (· ⊓ ·) ⊤
    let disj := (Finset.univ.toList.map fun τ' : EFType L k (n + 1) =>
      if τ τ' then efToFormula τ' else ⊥).foldr (· ⊔ ·) ⊥
    conj ⊓ disj.all

lemma realize_foldr_inf_iff {L : Language.{u}} {M : Type u} [L.Structure M]
    {α : Type*} {n : ℕ} (l : List α) (f : α → L.BoundedFormula Empty n) (v : Fin n → M) :
    ((l.map f).foldr (· ⊓ ·) ⊤).Realize Empty.elim v ↔
      ∀ x ∈ l, (f x).Realize Empty.elim v := by
  induction l with
  | nil => simp [BoundedFormula.realize_top]
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons, BoundedFormula.realize_inf, ih, List.mem_cons]
    exact ⟨fun ⟨ha, ht⟩ x hx => hx.elim (fun h => h ▸ ha) (ht x),
      fun h => ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩⟩

lemma realize_foldr_sup_iff {L : Language.{u}} {M : Type u} [L.Structure M]
    {α : Type*} {n : ℕ} (l : List α) (f : α → L.BoundedFormula Empty n) (v : Fin n → M) :
    ((l.map f).foldr (· ⊔ ·) ⊥).Realize Empty.elim v ↔
      ∃ x ∈ l, (f x).Realize Empty.elim v := by
  induction l with
  | nil => simp [BoundedFormula.realize_bot]
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons, BoundedFormula.realize_sup, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨x, hx, hfx⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨x, Or.inr hx, hfx⟩
    · rintro ⟨x, rfl | hx, hfx⟩
      · exact Or.inl hfx
      · exact Or.inr ⟨x, hx, hfx⟩

theorem realize_efToFormula {L : Language.{u}}
    [Finite (Σ m, L.Functions m)] [Finite (Σ m, L.Relations m)] :
    ∀ {k n : ℕ} (τ : EFType L k n) (M : Type u) [L.Structure M] (v : Fin n → M),
      (efToFormula τ).Realize Empty.elim v ↔ efType k M v = τ
  | 0, n, τ, M, _, v => by
    classical
    dsimp only [efToFormula]
    rw [realize_foldr_inf_iff]
    constructor
    · intro h
      funext α
      have hα := h α (Finset.mem_toList.mpr (Finset.mem_univ α))
      dsimp only [efType]
      cases hτα : τ α <;> simp only [hτα, Bool.false_eq_true, ↓reduceIte,
        BoundedFormula.realize_not] at hα
      · exact decide_eq_false hα
      · exact decide_eq_true hα
    · intro h α _
      rw [← h]
      dsimp only [efType]
      by_cases hp : (atomToFormula α).Realize Empty.elim v
      · simp [hp]
      · simp [hp, BoundedFormula.realize_not]
  | k + 1, n, τ, M, _, v => by
    classical
    dsimp only [efToFormula]
    rw [BoundedFormula.realize_inf, realize_foldr_inf_iff, BoundedFormula.realize_all]
    simp_rw [realize_foldr_sup_iff]
    constructor
    · rintro ⟨h1, h2⟩
      funext τ'
      dsimp only [efType]
      cases hτ' : τ τ'
      · rw [decide_eq_false_iff_not]
        rintro ⟨a, ha⟩
        obtain ⟨τ'', _, hτ''⟩ := h2 a
        cases hτ''_eq : τ τ''
        · simp only [hτ''_eq, Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_bot] at hτ''
        · simp only [hτ''_eq, ↓reduceIte] at hτ''
          rw [realize_efToFormula] at hτ''
          rw [ha] at hτ''
          rw [← hτ''] at hτ''_eq
          exact Bool.false_ne_true (hτ'.symm.trans hτ''_eq)
      · rw [decide_eq_true_eq]
        have h1' := h1 τ' (Finset.mem_toList.mpr (Finset.mem_univ τ'))
        simp only [hτ', ↓reduceIte, BoundedFormula.realize_ex] at h1'
        obtain ⟨a, ha⟩ := h1'
        exact ⟨a, (realize_efToFormula τ' M (Fin.snoc v a)).mp ha⟩
    · intro h
      rw [← h]
      constructor
      · intro τ' _
        dsimp only [efType]
        by_cases hex : ∃ a : M, efType k M (Fin.snoc v a) = τ'
        · simp only [decide_eq_true hex, ↓reduceIte, BoundedFormula.realize_ex]
          obtain ⟨a, ha⟩ := hex
          exact ⟨a, (realize_efToFormula τ' M (Fin.snoc v a)).mpr ha⟩
        · simp [hex, BoundedFormula.realize_top]
      · intro a
        refine ⟨@efType L k (n + 1) M _ (Fin.snoc v a), Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
        have hex : ∃ a' : M, @efType L k (n + 1) M _ (Fin.snoc v a') =
            @efType L k (n + 1) M _ (Fin.snoc v a) := ⟨a, rfl⟩
        dsimp only [efType]
        simp only [decide_eq_true hex, ↓reduceIte]
        have h_self : (@efToFormula L _ _ k (n + 1) (@efType L k (n + 1) M _ (Fin.snoc v a))).Realize
            Empty.elim (Fin.snoc v a) :=
          (@realize_efToFormula L _ _ k (n + 1) (@efType L k (n + 1) M _ (Fin.snoc v a)) M _
            (Fin.snoc v a)).mpr rfl
        exact h_self

/-- Embed an `AtomCode L n` into `AtomCode L (n + 1)` via `Fin.castSucc`. -/
def liftAtomCode {L : Language.{u}} {n : ℕ} : AtomCode L n → AtomCode L (n + 1)
  | Sum.inl ⟨(i, j)⟩ => Sum.inl ⟨(i.castSucc, j.castSucc)⟩
  | Sum.inr (Sum.inl ⟨f, ts, j⟩) => Sum.inr (Sum.inl ⟨f, fun k => (ts k).castSucc, j.castSucc⟩)
  | Sum.inr (Sum.inr ⟨R, ts⟩) => Sum.inr (Sum.inr ⟨R, fun k => (ts k).castSucc⟩)

lemma realize_liftAtomCode {L : Language.{u}} {n : ℕ} (α : AtomCode L n)
    (M : Type u) [L.Structure M] (v : Fin n → M) (a : M) :
    (atomToFormula (liftAtomCode α)).Realize Empty.elim (Fin.snoc v a) ↔
      (atomToFormula α).Realize Empty.elim v := by
  rcases α with ⟨⟨i, j⟩⟩ | ⟨f, ts, j⟩ | ⟨R, ts⟩ <;>
    simp [liftAtomCode, atomToFormula, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_rel, Term.realize_var, Term.realize_func, Fin.snoc_castSucc]

/-- Restrict an `EFType` from `k + 1` to `k`. -/
lemma efType_succ_eq_imp {L : Language.{u}} :
    ∀ (k : ℕ) {n : ℕ} (M N : Type u) [Nonempty M] [Nonempty N] [L.Structure M] [L.Structure N]
      (v : Fin n → M) (w : Fin n → N),
      @efType L (k + 1) n M _ v = @efType L (k + 1) n N _ w →
        @efType L k n M _ v = @efType L k n N _ w
  | 0, n, M, N, hM, hN, _, _, v, w, h => by
    classical
    obtain ⟨a⟩ := hM
    have ha : @efType L 1 n M _ v (@efType L 0 (n + 1) M _ (Fin.snoc v a)) = true := by
      dsimp only [efType]
      exact decide_eq_true ⟨a, rfl⟩
    rw [h] at ha
    dsimp only [efType] at ha
    obtain ⟨b, hb⟩ := of_decide_eq_true ha
    funext α
    have hα := congrFun hb (liftAtomCode α)
    dsimp only [efType] at hα ⊢
    simp only [realize_liftAtomCode] at hα
    exact hα.symm
  | k + 1, n, M, N, hM, hN, _, _, v, w, h => by
    classical
    funext τ
    have h_iff : (∃ a : M, @efType L k (n + 1) M _ (Fin.snoc v a) = τ) ↔
        (∃ b : N, @efType L k (n + 1) N _ (Fin.snoc w b) = τ) := by
      constructor
      · rintro ⟨a, ha⟩
        have ha1 : @efType L (k + 2) n M _ v (@efType L (k + 1) (n + 1) M _ (Fin.snoc v a)) = true := by
          dsimp only [efType]
          exact decide_eq_true ⟨a, rfl⟩
        rw [h] at ha1
        dsimp only [efType] at ha1
        obtain ⟨b, hb⟩ := of_decide_eq_true ha1
        refine ⟨b, ?_⟩
        rw [← ha]
        exact (@efType_succ_eq_imp L k (n + 1) M N hM hN _ _ (Fin.snoc v a) (Fin.snoc w b) hb.symm).symm
      · rintro ⟨b, hb⟩
        have hb1 : @efType L (k + 2) n N _ w (@efType L (k + 1) (n + 1) N _ (Fin.snoc w b)) = true := by
          dsimp only [efType]
          exact decide_eq_true ⟨b, rfl⟩
        rw [← h] at hb1
        dsimp only [efType] at hb1
        obtain ⟨a, ha⟩ := of_decide_eq_true hb1
        refine ⟨a, ?_⟩
        rw [← hb]
        exact @efType_succ_eq_imp L k (n + 1) M N hM hN _ _ (Fin.snoc v a) (Fin.snoc w b) ha
    dsimp only [efType]
    exact decide_eq_decide.mpr h_iff

lemma efType_le_eq_imp {L : Language.{u}} {k₁ k₂ n : ℕ} (hle : k₁ ≤ k₂)
    (M N : Type u) [Nonempty M] [Nonempty N] [L.Structure M] [L.Structure N]
    (v : Fin n → M) (w : Fin n → N)
    (h : @efType L k₂ n M _ v = @efType L k₂ n N _ w) :
    @efType L k₁ n M _ v = @efType L k₁ n N _ w := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih (@efType_succ_eq_imp L _ n M N _ _ _ _ v w h)

end EFType

section LindstromProof

/-- Combined language for two copies of `L`, unary domain predicates `U₁, U₂`, and a countable
family of `2k`-ary back-and-forth relations `P_k`. -/
@[expose] def CombLang (L : Language.{u}) : Language.{u} where
  Functions n := L.Functions n ⊕ L.Functions n
  Relations n :=
    ULift.{u} (PLift (n = 1) × (Unit ⊕ Unit)) ⊕
      (L.Relations n ⊕ L.Relations n) ⊕
      ULift.{u} (Σ k : ℕ, PLift (n = 2 * k))

/-- Inclusion of `L` into the first copy of `CombLang L`. -/
def copy₁ (L : Language.{u}) : L →ᴸ CombLang L where
  onFunction {_} f := Sum.inl f
  onRelation {_} R := Sum.inr (Sum.inl (Sum.inl R))

/-- Inclusion of `L` into the second copy of `CombLang L`. -/
def copy₂ (L : Language.{u}) : L →ᴸ CombLang L where
  onFunction {_} f := Sum.inr f
  onRelation {_} R := Sum.inr (Sum.inl (Sum.inr R))

/-- Unary predicate for the first structure in `CombLang L`. -/
def relU₁ (L : Language.{u}) : (CombLang L).Relations 1 :=
  Sum.inl ⟨⟨⟨rfl⟩, Sum.inl ()⟩⟩

/-- Unary predicate for the second structure in `CombLang L`. -/
def relU₂ (L : Language.{u}) : (CombLang L).Relations 1 :=
  Sum.inl ⟨⟨⟨rfl⟩, Sum.inr ()⟩⟩

/-- The `2k`-ary back-and-forth relation in `CombLang L`. -/
def relP (L : Language.{u}) (k : ℕ) : (CombLang L).Relations (2 * k) :=
  Sum.inr (Sum.inr ⟨⟨k, ⟨rfl⟩⟩⟩)

lemma combLang_countable_functions (L : Language.{u}) [Finite (Σ n, L.Functions n)] :
    Countable (Σ n, (CombLang L).Functions n) := by
  let f : (Σ n, (CombLang L).Functions n) → (Σ n, L.Functions n) ⊕ (Σ n, L.Functions n)
    | ⟨n, Sum.inl fn⟩ => Sum.inl ⟨n, fn⟩
    | ⟨n, Sum.inr fn⟩ => Sum.inr ⟨n, fn⟩
  refine Function.Injective.countable (f := f) ?_
  rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ h
  rcases x₁ with x₁ | x₁ <;> rcases x₂ with x₂ | x₂ <;> simp [f] at h
  · obtain ⟨rfl, heq⟩ := h; cases heq; rfl
  · obtain ⟨rfl, heq⟩ := h; cases heq; rfl

lemma combLang_countable_relations (L : Language.{u}) [Finite (Σ n, L.Relations n)] :
    Countable (Σ n, (CombLang L).Relations n) := by
  let f : (Σ n, (CombLang L).Relations n) →
      (Unit ⊕ Unit) ⊕ (Σ n, L.Relations n) ⊕ (Σ n, L.Relations n) ⊕ ℕ
    | ⟨_, Sum.inl ⟨⟨_, u⟩⟩⟩ => Sum.inl u
    | ⟨n, Sum.inr (Sum.inl (Sum.inl R))⟩ => Sum.inr (Sum.inl ⟨n, R⟩)
    | ⟨n, Sum.inr (Sum.inl (Sum.inr R))⟩ => Sum.inr (Sum.inr (Sum.inl ⟨n, R⟩))
    | ⟨_, Sum.inr (Sum.inr ⟨⟨k, _⟩⟩)⟩ => Sum.inr (Sum.inr (Sum.inr k))
  refine Function.Injective.countable (f := f) ?_
  rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ h
  rcases x₁ with ⟨⟨hn₁, u₁⟩⟩ | (R₁ | R₁) | ⟨⟨k₁, hk₁⟩⟩ <;>
    rcases x₂ with ⟨⟨hn₂, u₂⟩⟩ | (R₂ | R₂) | ⟨⟨k₂, hk₂⟩⟩ <;> simp [f] at h
  · rcases hn₁ with ⟨rfl⟩; rcases hn₂ with ⟨rfl⟩; cases h; rfl
  · obtain ⟨rfl, heq⟩ := h; cases heq; rfl
  · obtain ⟨rfl, heq⟩ := h; cases heq; rfl
  · rcases h with rfl; rcases hk₁ with ⟨rfl⟩; rcases hk₂ with ⟨rfl⟩; rfl

/-- Auxiliary `(CombLang L)`-structure on `M ⊕ N` witnessing a `K`-round partial isomorphism. -/
@[instance_reducible] noncomputable def combStruct {L : Language.{u}} (K : ℕ)
    (M N : Type u) [Nonempty M] [Nonempty N] [L.Structure M] [L.Structure N] :
    (CombLang L).Structure (M ⊕ N) where
  funMap {n} fn a := by
    classical
    exact match fn with
    | Sum.inl f =>
      if h : ∀ i, ∃ x, a i = Sum.inl x then
        Sum.inl (Structure.funMap f (fun i => Classical.choose (h i)))
      else Sum.inl (Classical.arbitrary M)
    | Sum.inr f =>
      if h : ∀ i, ∃ y, a i = Sum.inr y then
        Sum.inr (Structure.funMap f (fun i => Classical.choose (h i)))
      else Sum.inr (Classical.arbitrary N)
  RelMap {n} R a := match R with
    | Sum.inl ⟨⟨hn, Sum.inl ()⟩⟩ => by
      rcases hn with ⟨rfl⟩
      exact ∃ x, a 0 = Sum.inl x
    | Sum.inl ⟨⟨hn, Sum.inr ()⟩⟩ => by
      rcases hn with ⟨rfl⟩
      exact ∃ y, a 0 = Sum.inr y
    | Sum.inr (Sum.inl (Sum.inl R)) =>
      ∃ h : ∀ i, ∃ x, a i = Sum.inl x, Structure.RelMap R (fun i => Classical.choose (h i))
    | Sum.inr (Sum.inl (Sum.inr R)) =>
      ∃ h : ∀ i, ∃ y, a i = Sum.inr y, Structure.RelMap R (fun i => Classical.choose (h i))
    | Sum.inr (Sum.inr ⟨⟨k, hk⟩⟩) => by
      have hn_eq : n = 2 * k := hk.down
      exact ∃ (hx : ∀ i : Fin k, ∃ x : M, a (Fin.cast (by omega) (Fin.castAdd k i)) = Sum.inl x)
        (hy : ∀ i : Fin k, ∃ y : N, a (Fin.cast (by omega) (Fin.natAdd k i)) = Sum.inr y),
        @efType L (K - min k K) k M _ (fun i => Classical.choose (hx i)) =
          @efType L (K - min k K) k N _ (fun i => Classical.choose (hy i))

/-- **Lindström's Theorem** (finite-vocabulary case): Any regular abstract logic extending
first-order logic that satisfies Compactness and Downward Löwenheim-Skolem is equivalent in
expressive power to first-order logic over every finite language `L`. -/
theorem lindstrom_finite (ℒ : AbstractLogic.{u})
    (hComp : HasCompactness ℒ) (hDLS : HasDownwardLS ℒ)
    {L : Language.{u}} [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (φ : ℒ.Sentence L) :
    ∃ ψ : L.Sentence, ∀ (M : Type u) [Nonempty M] [L.Structure M],
      ℒ.models M φ ↔ M ⊨ ψ := by
  classical
  by_contra h_not_fo
  -- For every `k`, `φ` is not equivalent to the finite disjunction of `k`-types of its models,
  -- so there exist `M_k ⊨ φ` and `N_k ⊨ ¬φ` with identical `efType k`.
  have h_pairs : ∀ k : ℕ, ∃ (M N : Type u) (_ : Nonempty M) (_ : Nonempty N)
      (_ : L.Structure M) (_ : L.Structure N),
      ℒ.models M φ ∧ ℒ.models N (ℒ.not φ) ∧
      @efType L k 0 M _ ![] = @efType L k 0 N _ ![] := by
    intro k
    let S_k : Finset (EFType L k 0) :=
      Finset.univ.filter fun τ =>
        ∃ (M : Type u) (_ : Nonempty M) (_ : L.Structure M),
          ℒ.models M φ ∧ @efType L k 0 M _ ![] = τ
    let ψ_k : L.Sentence := (S_k.toList.map efToFormula).foldr (· ⊔ ·) ⊥
    have h_imp : ∀ (M : Type u) [Nonempty M] [L.Structure M], ℒ.models M φ → M ⊨ ψ_k := by
      intro M hM _ hφ
      rw [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim]
      rw [realize_foldr_sup_iff]
      refine ⟨@efType L k 0 M _ ![], ?_, ?_⟩
      · rw [Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, M, hM, inferInstance, hφ, rfl⟩
      · exact (@realize_efToFormula L _ _ k 0 _ M _ ![]).mpr rfl
    have h_not_eq : ¬ ∀ (M : Type u) [Nonempty M] [L.Structure M], ℒ.models M φ ↔ M ⊨ ψ_k :=
      fun h => h_not_fo ⟨ψ_k, h⟩
    push Not at h_not_eq
    obtain ⟨N, hN, hSN, h_diff⟩ := h_not_eq
    have hN_models : N ⊨ ψ_k ∧ ¬ ℒ.models N φ := by
      rcases h_diff with ⟨hφN, hnψN⟩ | ⟨hnφN, hψN⟩
      · exact absurd (h_imp N hφN) hnψN
      · exact ⟨hψN, hnφN⟩
    obtain ⟨hN_ψ, hN_nφ⟩ := hN_models
    have hψN' : BoundedFormula.Realize
        ((S_k.toList.map efToFormula).foldr (· ⊔ ·) ⊥) (Empty.elim : Empty → N) ![] := by
      rw [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → N) Empty.elim] at hN_ψ
      exact hN_ψ
    rw [realize_foldr_sup_iff] at hψN'
    obtain ⟨τ, hτ_mem, hτ_real⟩ := hψN'
    rw [Finset.mem_toList, Finset.mem_filter] at hτ_mem
    obtain ⟨_, M, hM, hSM, hφM, hτ_eq⟩ := hτ_mem
    have hτN : @efType L k 0 N _ ![] = τ := (@realize_efToFormula L _ _ k 0 τ N _ ![]).mp hτ_real
    exact ⟨M, N, hM, hN, hSM, hSN, hφM, (ℒ.models_not N φ).mpr hN_nφ, hτ_eq.trans hτN.symm⟩
  -- Define the countable theory `T` in `CombLang L`.
  -- Helper: `U₁` nonempty, `U₂` nonempty, closure under `copy₁`/`copy₂` functions.
  let axU₁_ne : (CombLang L).Sentence :=
    (Relations.boundedFormula (relU₁ L) ![Term.var (Sum.inr 0)]).ex
  let axU₂_ne : (CombLang L).Sentence :=
    (Relations.boundedFormula (relU₂ L) ![Term.var (Sum.inr 0)]).ex
  let axClosed₁ : (Σ m, L.Functions m) → (CombLang L).Sentence
    | ⟨m, f⟩ =>
      let hyps := (List.finRange m).map fun i =>
        Relations.boundedFormula (relU₁ L) ![Term.var (Sum.inr i)]
      let concl := Relations.boundedFormula (relU₁ L)
        ![Term.func (Sum.inl f) (fun i => Term.var (Sum.inr i))]
      let body := hyps.foldr (· ⊓ ·) ⊤ ⟹ concl
      body.alls
  let axClosed₂ : (Σ m, L.Functions m) → (CombLang L).Sentence
    | ⟨m, f⟩ =>
      let hyps := (List.finRange m).map fun i =>
        Relations.boundedFormula (relU₂ L) ![Term.var (Sum.inr i)]
      let concl := Relations.boundedFormula (relU₂ L)
        ![Term.func (Sum.inr f) (fun i => Term.var (Sum.inr i))]
      let body := hyps.foldr (· ⊓ ·) ⊤ ⟹ concl
      body.alls
  -- `P 0 ![]`
  let axP0 : (CombLang L).Sentence := Relations.boundedFormula (relP L 0) finZeroElim
  -- Back-and-forth axioms for `k : ℕ`.
  -- `∀ x₁..x_k y₁..y_k, P_k(x, y) → (∀ a, U₁ a → ∃ b, U₂ b ∧ P_{k+1}(x, a, y, b))`
  -- Wait: `Fin.snoc x a` followed by `Fin.snoc y b` puts `a` at index `k` and `b` at index `2k + 1`!
  -- Let's define `P_snoc (k : ℕ) : (CombLang L).BoundedFormula Empty (2 * k + 2)`:
  let P_snoc_idx (k : ℕ) : Fin (2 * (k + 1)) → Fin (2 * k + 2) := fun i =>
    if h : i.1 < k then ⟨i.1, by omega⟩
    else if h1 : i.1 = k then ⟨2 * k, by omega⟩
    else if h2 : i.1 < 2 * k + 1 then ⟨i.1 - 1, by omega⟩
    else ⟨2 * k + 1, by omega⟩
  let axForth (k : ℕ) : (CombLang L).Sentence :=
    let prem : (CombLang L).BoundedFormula Empty (2 * k) :=
      Relations.boundedFormula (relP L k) fun i => Term.var (Sum.inr i)
    let u1a : (CombLang L).BoundedFormula Empty (2 * k + 1) :=
      Relations.boundedFormula (relU₁ L) ![Term.var (Sum.inr ⟨2 * k, by omega⟩)]
    let u2b : (CombLang L).BoundedFormula Empty (2 * k + 2) :=
      Relations.boundedFormula (relU₂ L) ![Term.var (Sum.inr ⟨2 * k + 1, by omega⟩)]
    let pnext : (CombLang L).BoundedFormula Empty (2 * k + 2) :=
      Relations.boundedFormula (relP L (k + 1)) fun i => Term.var (Sum.inr (P_snoc_idx k i))
    let step : (CombLang L).BoundedFormula Empty (2 * k) :=
      (u1a ⟹ (u2b ⊓ pnext).ex).all
    (prem ⟹ step).alls
  let axBack (k : ℕ) : (CombLang L).Sentence :=
    let prem : (CombLang L).BoundedFormula Empty (2 * k) :=
      Relations.boundedFormula (relP L k) fun i => Term.var (Sum.inr i)
    let u2b : (CombLang L).BoundedFormula Empty (2 * k + 1) :=
      Relations.boundedFormula (relU₂ L) ![Term.var (Sum.inr ⟨2 * k, by omega⟩)]
    let u1a : (CombLang L).BoundedFormula Empty (2 * k + 2) :=
      Relations.boundedFormula (relU₁ L) ![Term.var (Sum.inr ⟨2 * k + 1, by omega⟩)]
    let pnext : (CombLang L).BoundedFormula Empty (2 * k + 2) :=
      Relations.boundedFormula (relP L (k + 1)) fun i =>
        Term.var (Sum.inr (
          if h : i.1 < k then ⟨i.1, by omega⟩
          else if h1 : i.1 = k then ⟨2 * k + 1, by omega⟩
          else if h2 : i.1 < 2 * k + 1 then ⟨i.1 - 1, by omega⟩
          else ⟨2 * k, by omega⟩))
    let step : (CombLang L).BoundedFormula Empty (2 * k) :=
      (u2b ⟹ (u1a ⊓ pnext).ex).all
    (prem ⟹ step).alls
  let axPres (k : ℕ) (α : AtomCode L k) : (CombLang L).Sentence :=
    let prem : (CombLang L).BoundedFormula Empty (2 * k) :=
      Relations.boundedFormula (relP L k) fun i => Term.var (Sum.inr i)
    let f1 : (CombLang L).BoundedFormula Empty (2 * k) := match α with
      | Sum.inl ⟨(i, j)⟩ =>
        Term.var (Sum.inr (Fin.cast (by omega : k + k = 2 * k) (Fin.castAdd k i))) ='
          Term.var (Sum.inr (Fin.cast (by omega : k + k = 2 * k) (Fin.castAdd k j)))
      | Sum.inr (Sum.inl ⟨⟨_, f⟩, ts, j⟩) =>
        Term.func (Sum.inl f) (fun r =>
          Term.var (Sum.inr (Fin.cast (by omega : k + k = 2 * k) (Fin.castAdd k (ts r))))) ='
          Term.var (Sum.inr (Fin.cast (by omega : k + k = 2 * k) (Fin.castAdd k j)))
      | Sum.inr (Sum.inr ⟨⟨_, R⟩, ts⟩) =>
        Relations.boundedFormula (Sum.inr (Sum.inl (Sum.inl R)))
          (fun r => Term.var (Sum.inr (Fin.cast (by omega : k + k = 2 * k) (Fin.castAdd k (ts r)))))
    let f2 : (CombLang L).BoundedFormula Empty (2 * k) := match α with
      | Sum.inl ⟨(i, j)⟩ =>
        Term.var (Sum.inr (Fin.cast (by omega : k + k = 2 * k) (Fin.natAdd k i))) ='
          Term.var (Sum.inr (Fin.cast (by omega : k + k = 2 * k) (Fin.natAdd k j)))
      | Sum.inr (Sum.inl ⟨⟨_, f⟩, ts, j⟩) =>
        Term.func (Sum.inr f) (fun r =>
          Term.var (Sum.inr (Fin.cast (by omega : k + k = 2 * k) (Fin.natAdd k (ts r))))) ='
          Term.var (Sum.inr (Fin.cast (by omega : k + k = 2 * k) (Fin.natAdd k j)))
      | Sum.inr (Sum.inr ⟨⟨_, R⟩, ts⟩) =>
        Relations.boundedFormula (Sum.inr (Sum.inl (Sum.inr R)))
          (fun r => Term.var (Sum.inr (Fin.cast (by omega : k + k = 2 * k) (Fin.natAdd k (ts r)))))
    (prem ⟹ f1.iff f2).alls
  let axPhi₁ : ℒ.Sentence (CombLang L) := ℒ.relativize (copy₁ L) (relU₁ L) φ
  let axPhi₂ : ℒ.Sentence (CombLang L) := ℒ.relativize (copy₂ L) (relU₂ L) (ℒ.not φ)
  -- Indexed family of all sentences in `T` (so `T` is manifestly countable).
  let T_idx :
      (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) ⊕
      (Σ m, L.Functions m) ⊕ (Σ m, L.Functions m) ⊕
      ℕ ⊕ ℕ ⊕ (Σ k : ℕ, AtomCode L k) → ℒ.Sentence (CombLang L)
    | Sum.inl (Sum.inl ()) => axPhi₁
    | Sum.inl (Sum.inr (Sum.inl ())) => axPhi₂
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))) => ℒ.embedFO axU₁_ne
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => ℒ.embedFO axU₂_ne
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => ℒ.embedFO axP0
    | Sum.inr (Sum.inl f) => ℒ.embedFO (axClosed₁ f)
    | Sum.inr (Sum.inr (Sum.inl f)) => ℒ.embedFO (axClosed₂ f)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => ℒ.embedFO (axForth k)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => ℒ.embedFO (axBack k)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, α⟩)))) => ℒ.embedFO (axPres k α)
  let T : Set (ℒ.Sentence (CombLang L)) := Set.range T_idx
  have hT_countable : Countable T := by
    have : Countable (Σ k : ℕ, AtomCode L k) := inferInstance
    exact Set.countable_range T_idx |>.to_subtype
  -- Show `T` is finitely satisfiable using `combStruct K M_K N_K`.
  have hT_fin : ∀ T₀ : Finset (ℒ.Sentence (CombLang L)), (T₀ : Set (ℒ.Sentence (CombLang L))) ⊆ T →
      ∃ (M : Type u) (_ : Nonempty M) (_ : (CombLang L).Structure M),
        ∀ χ ∈ T₀, ℒ.models M χ := by
    intro T₀ hT₀
    have h_idx : ∀ χ : T₀, ∃ i, T_idx i = χ.1 := fun χ => hT₀ χ.2
    choose idx hidx using h_idx
    let boundOf :
        (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) ⊕
        (Σ m, L.Functions m) ⊕ (Σ m, L.Functions m) ⊕
        ℕ ⊕ ℕ ⊕ (Σ k : ℕ, AtomCode L k) → ℕ
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => k + 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => k + 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, _⟩)))) => k
      | _ => 0
    let K : ℕ := Finset.univ.sup (fun χ : T₀ => boundOf (idx χ))
    obtain ⟨M_K, N_K, hM_K, hN_K, _, _, hφM, hφN, hEF⟩ := h_pairs K
    refine (letI : (CombLang L).Structure (M_K ⊕ N_K) := combStruct K M_K N_K
      ⟨M_K ⊕ N_K, ⟨Sum.inl (Classical.arbitrary M_K)⟩, combStruct K M_K N_K, ?_⟩)
    intro χ hχ
    have h_eq : χ = T_idx (idx ⟨χ, hχ⟩) := (hidx ⟨χ, hχ⟩).symm
    rw [h_eq]
    have hle_K : boundOf (idx ⟨χ, hχ⟩) ≤ K :=
      Finset.le_sup (f := fun χ : T₀ => boundOf (idx χ)) (Finset.mem_univ (⟨χ, hχ⟩ : T₀))
    generalize h_i₀ : idx ⟨χ, hχ⟩ = i₀ at hle_K ⊢
    rcases i₀ with (u | u | u | u | u) | f | f | k | k | p
    · -- axPhi₁
      let S₁ : @Language.Substructure L (M_K ⊕ N_K) ((copy₁ L).reduct (M_K ⊕ N_K)) := by
        letI : L.Structure (M_K ⊕ N_K) := (copy₁ L).reduct (M_K ⊕ N_K)
        exact
          { carrier := Set.range Sum.inl
            fun_mem := fun {m} fn {a} _ => by
              by_cases h : ∀ i : Fin m, ∃ x, a i = Sum.inl x
              · refine ⟨Structure.funMap fn fun i => Classical.choose (h i), ?_⟩
                change Sum.inl _ = dite _ _ _
                rw [dite_eq_left h]
              · refine ⟨Classical.arbitrary M_K, ?_⟩
                change Sum.inl _ = dite _ _ _
                rw [dite_eq_right h] }
      have hS₁_mem : ∀ x : M_K ⊕ N_K, x ∈ S₁ ↔ Structure.RelMap (relU₁ L) ![x] := by
        intro x
        change (∃ a, Sum.inl a = x) ↔ (∃ a, ![x] 0 = Sum.inl a)
        simp only [Matrix.cons_val_zero]
        exact exists_congr fun _ => eq_comm
      rw [ℒ.models_relativize (copy₁ L) (relU₁ L) (M_K ⊕ N_K) S₁ hS₁_mem φ]
      let e₁ : (↥S₁) ≃[L] M_K :=
        { toFun := fun x => Classical.choose x.2
          invFun := fun m => ⟨Sum.inl m, m, rfl⟩
          left_inv := fun ⟨x, hx⟩ => Subtype.ext (Classical.choose_spec hx)
          right_inv := fun m => Sum.inl.inj (Classical.choose_spec (⟨m, rfl⟩ : ∃ x, Sum.inl x = Sum.inl m))
          map_fun' := fun {m} fn a => by
            apply Sum.inl.inj
            have h_spec : ∀ i, Sum.inl (Classical.choose (a i).2) = (a i).1 :=
              fun i => Classical.choose_spec (a i).2
            have h_all : ∀ i, ∃ x, (a i).1 = Sum.inl x := fun i => ⟨_, (h_spec i).symm⟩
            have h_lhs : (Structure.funMap (L := CombLang L) (Sum.inl fn) (fun i => (a i).1)) =
                Sum.inl (Structure.funMap fn (fun i => Classical.choose (a i).2)) := by
              change (if h : ∀ i, ∃ x, (a i).1 = Sum.inl x then _ else _) = _
              rw [dite_eq_left h_all]
              congr 2; ext i
              exact Sum.inl.inj ((Classical.choose_spec (h_all i)).symm.trans (h_spec i).symm)
            let h_mem := @Substructure.fun_mem L (M_K ⊕ N_K) ((copy₁ L).reduct (M_K ⊕ N_K)) S₁ _ fn
              (fun i => (a i).1) (fun i => (a i).2)
            have h_eq : Sum.inl (Classical.choose h_mem) =
                Structure.funMap (L := CombLang L) (Sum.inl fn) (fun i => (a i).1) :=
              Classical.choose_spec h_mem
            rw [h_eq, h_lhs]
            rfl
          map_rel' := fun {m} R a => by
            have h_spec : ∀ i, Sum.inl (Classical.choose (a i).2) = (a i).1 :=
              fun i => Classical.choose_spec (a i).2
            have h_all : ∀ i, ∃ x, (a i).1 = Sum.inl x := fun i => ⟨_, (h_spec i).symm⟩
            change Structure.RelMap R (fun i => Classical.choose (a i).2) ↔
              ∃ h : ∀ i, ∃ x, (a i).1 = Sum.inl x, Structure.RelMap R (fun i => Classical.choose (h i))
            constructor
            · intro hR
              refine ⟨h_all, ?_⟩
              exact Eq.mp (congrArg (Structure.RelMap R) (funext fun i =>
                Sum.inl.inj ((h_spec i).trans (Classical.choose_spec (h_all i))))) hR
            · rintro ⟨h, hR⟩
              exact Eq.mp (congrArg (Structure.RelMap R) (funext fun i =>
                (Sum.inl.inj ((h_spec i).trans (Classical.choose_spec (h i)))).symm)) hR }
      exact (ℒ.iso_invariant e₁ φ).mpr hφM
    · -- axPhi₂
      let S₂ : @Language.Substructure L (M_K ⊕ N_K) ((copy₂ L).reduct (M_K ⊕ N_K)) := by
        letI : L.Structure (M_K ⊕ N_K) := (copy₂ L).reduct (M_K ⊕ N_K)
        exact
          { carrier := Set.range Sum.inr
            fun_mem := fun {m} fn {a} _ => by
              by_cases h : ∀ i : Fin m, ∃ y, a i = Sum.inr y
              · refine ⟨Structure.funMap fn fun i => Classical.choose (h i), ?_⟩
                change Sum.inr _ = dite _ _ _
                rw [dite_eq_left h]
              · refine ⟨Classical.arbitrary N_K, ?_⟩
                change Sum.inr _ = dite _ _ _
                rw [dite_eq_right h] }
      have hS₂_mem : ∀ x : M_K ⊕ N_K, x ∈ S₂ ↔ Structure.RelMap (relU₂ L) ![x] := by
        intro x
        change (∃ a, Sum.inr a = x) ↔ (∃ a, ![x] 0 = Sum.inr a)
        simp only [Matrix.cons_val_zero]
        exact exists_congr fun _ => eq_comm
      rw [ℒ.models_relativize (copy₂ L) (relU₂ L) (M_K ⊕ N_K) S₂ hS₂_mem (ℒ.not φ)]
      let e₂ : (↥S₂) ≃[L] N_K :=
        { toFun := fun y => Classical.choose y.2
          invFun := fun n => ⟨Sum.inr n, n, rfl⟩
          left_inv := fun ⟨y, hy⟩ => Subtype.ext (Classical.choose_spec hy)
          right_inv := fun n => Sum.inr.inj (Classical.choose_spec (⟨n, rfl⟩ : ∃ y, Sum.inr y = Sum.inr n))
          map_fun' := fun {m} fn a => by
            apply Sum.inr.inj
            have h_spec : ∀ i, Sum.inr (Classical.choose (a i).2) = (a i).1 :=
              fun i => Classical.choose_spec (a i).2
            have h_all : ∀ i, ∃ y, (a i).1 = Sum.inr y := fun i => ⟨_, (h_spec i).symm⟩
            have h_lhs : (Structure.funMap (L := CombLang L) (Sum.inr fn) (fun i => (a i).1)) =
                Sum.inr (Structure.funMap fn (fun i => Classical.choose (a i).2)) := by
              change (if h : ∀ i, ∃ y, (a i).1 = Sum.inr y then _ else _) = _
              rw [dite_eq_left h_all]
              congr 2; ext i
              exact Sum.inr.inj ((Classical.choose_spec (h_all i)).symm.trans (h_spec i).symm)
            let h_mem := @Substructure.fun_mem L (M_K ⊕ N_K) ((copy₂ L).reduct (M_K ⊕ N_K)) S₂ _ fn
              (fun i => (a i).1) (fun i => (a i).2)
            have h_eq : Sum.inr (Classical.choose h_mem) =
                Structure.funMap (L := CombLang L) (Sum.inr fn) (fun i => (a i).1) :=
              Classical.choose_spec h_mem
            rw [h_eq, h_lhs]
            rfl
          map_rel' := fun {m} R a => by
            have h_spec : ∀ i, Sum.inr (Classical.choose (a i).2) = (a i).1 :=
              fun i => Classical.choose_spec (a i).2
            have h_all : ∀ i, ∃ y, (a i).1 = Sum.inr y := fun i => ⟨_, (h_spec i).symm⟩
            change Structure.RelMap R (fun i => Classical.choose (a i).2) ↔
              ∃ h : ∀ i, ∃ y, (a i).1 = Sum.inr y, Structure.RelMap R (fun i => Classical.choose (h i))
            constructor
            · intro hR
              refine ⟨h_all, ?_⟩
              exact Eq.mp (congrArg (Structure.RelMap R) (funext fun i =>
                Sum.inr.inj ((h_spec i).trans (Classical.choose_spec (h_all i))))) hR
            · rintro ⟨h, hR⟩
              exact Eq.mp (congrArg (Structure.RelMap R) (funext fun i =>
                (Sum.inr.inj ((h_spec i).trans (Classical.choose_spec (h i)))).symm)) hR }
      exact (ℒ.iso_invariant e₂ (ℒ.not φ)).mpr hφN
    · -- axU₁_ne
      rw [ℒ.models_embedFO]
      simp only [axU₁_ne, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_rel]
      exact ⟨Sum.inl (Classical.arbitrary M_K), Classical.arbitrary M_K, rfl⟩
    · -- axU₂_ne
      rw [ℒ.models_embedFO]
      simp only [axU₂_ne, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_rel]
      exact ⟨Sum.inr (Classical.arbitrary N_K), Classical.arbitrary N_K, rfl⟩
    · -- axP0
      rw [ℒ.models_embedFO]
      simp only [axP0, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel]
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      rw [show K - min 0 K = K from by omega]
      simpa [Subsingleton.elim (fun i => Classical.choose (Fin.elim0 i)) ![] ] using hEF
    · -- axClosed₁
      rw [ℒ.models_embedFO]
      rcases f with ⟨m, fn⟩
      dsimp only [axClosed₁]
      rw [Sentence.Realize, BoundedFormula.realize_alls]
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel]
      intro v _
      dsimp only [relU₁, Structure.RelMap]
      simp only [Matrix.cons_val_zero, Term.realize, Sum.elim_inr, Structure.funMap]
      by_cases h : ∀ i : Fin m, ∃ x, v i = Sum.inl x
      · exact ⟨_, dite_eq_left h⟩
      · exact ⟨_, dite_eq_right h⟩
    · -- axClosed₂
      rw [ℒ.models_embedFO]
      rcases f with ⟨m, fn⟩
      dsimp only [axClosed₂]
      rw [Sentence.Realize, BoundedFormula.realize_alls]
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel]
      intro v _
      dsimp only [relU₂, Structure.RelMap]
      simp only [Matrix.cons_val_zero, Term.realize, Sum.elim_inr, Structure.funMap]
      by_cases h : ∀ i : Fin m, ∃ y, v i = Sum.inr y
      · exact ⟨_, dite_eq_left h⟩
      · exact ⟨_, dite_eq_right h⟩
    · -- axForth k
      rw [ℒ.models_embedFO]
      dsimp only [boundOf] at hle_K
      dsimp only [axForth]
      rw [Sentence.Realize, BoundedFormula.realize_alls]
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr]
      rintro v ⟨hx, hy, h_ef⟩ a ⟨a₀, ha₀⟩
      have h_sub : K - min k K = (K - min (k + 1) K) + 1 := by omega
      rw [h_sub] at h_ef
      have hex_a : @efType L (K - min (k + 1) K + 1) k M_K _ (fun i => Classical.choose (hx i))
          (@efType L (K - min (k + 1) K) (k + 1) M_K _ (Fin.snoc (fun i => Classical.choose (hx i)) a₀)) = true := by
        dsimp only [efType]
        exact decide_eq_true ⟨a₀, rfl⟩
      rw [h_ef] at hex_a
      dsimp only [efType] at hex_a
      obtain ⟨b₀, hb₀⟩ := of_decide_eq_true hex_a
      refine ⟨Sum.inr b₀, ⟨b₀, by simp [Term.realize_var, Sum.elim_inr, Fin.snoc]⟩, ?_⟩
      have hx' : ∀ i : Fin (k + 1), ∃ x : M_K,
          Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v a) (Sum.inr b₀)
            (P_snoc_idx k (Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.castAdd (k + 1) i))) = Sum.inl x := by
        intro i
        refine Fin.lastCases ⟨a₀, ?_⟩ (fun j => ⟨Classical.choose (hx j), ?_⟩) i
        · have hidx_eq : P_snoc_idx k (Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.castAdd (k + 1) (Fin.last k))) = ⟨2 * k, by omega⟩ := by
            simp only [P_snoc_idx, Fin.val_cast, Fin.val_castAdd, Fin.val_last]
            rw [dite_eq_right (by omega : ¬ k < k), dite_eq_left trivial]
          rw [hidx_eq, show (⟨2 * k, by omega⟩ : Fin (2 * k + 2)) = (Fin.last (2 * k)).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_last]
          simpa [Term.realize_var, Sum.elim_inr, Fin.snoc] using ha₀
        · have hidx_eq : P_snoc_idx k (Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.castAdd (k + 1) j.castSucc)) = ⟨j.1, by omega⟩ := by
            simp only [P_snoc_idx, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc]
            rw [dite_eq_left j.isLt]
          have h_eq : (⟨j.1, by omega⟩ : Fin (2 * k + 2)) = (Fin.cast (by omega : k + k = 2 * k) (Fin.castAdd k j)).castSucc.castSucc := rfl
          simp only [hidx_eq, h_eq, Fin.snoc_castSucc]
          exact Classical.choose_spec (hx j)
      have hy' : ∀ i : Fin (k + 1), ∃ y : N_K,
          Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v a) (Sum.inr b₀)
            (P_snoc_idx k (Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.natAdd (k + 1) i))) = Sum.inr y := by
        intro i
        refine Fin.lastCases ⟨b₀, ?_⟩ (fun j => ⟨Classical.choose (hy j), ?_⟩) i
        · have hidx_eq : P_snoc_idx k (Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.natAdd (k + 1) (Fin.last k))) = ⟨2 * k + 1, by omega⟩ := by
            simp only [P_snoc_idx, Fin.val_cast, Fin.val_natAdd, Fin.val_last]
            rw [dite_eq_right (by omega : ¬ (k + 1 + k) < k), dite_eq_right (by omega : ¬ (k + 1 + k) = k),
                dite_eq_right (by omega : ¬ (k + 1 + k) < 2 * k + 1)]
          rw [hidx_eq]
          exact Fin.snoc_last _ _
        · have hidx_eq : P_snoc_idx k (Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.natAdd (k + 1) j.castSucc)) = ⟨k + j.1, by omega⟩ := by
            simp only [P_snoc_idx, Fin.val_cast, Fin.val_natAdd, Fin.val_castSucc]
            rw [dite_eq_right (by omega : ¬ (k + 1 + j.1) < k), dite_eq_right (by omega : ¬ (k + 1 + j.1) = k),
                dite_eq_left (by omega : (k + 1 + j.1) < 2 * k + 1)]
            exact Fin.ext (by dsimp; omega)
          have h_eq : (⟨k + j.1, by omega⟩ : Fin (2 * k + 2)) = (Fin.cast (by omega : k + k = 2 * k) (Fin.natAdd k j)).castSucc.castSucc :=
            rfl
          rw [hidx_eq, h_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact Classical.choose_spec (hy j)
      refine ⟨hx', hy', ?_⟩
      refine Eq.mp (congrArg₂ (fun x y => efType (K - min (k + 1) K) M_K x = efType (K - min (k + 1) K) N_K y)
        (funext fun i => Fin.lastCases ?_ (fun j => ?_) i)
        (funext fun i => Fin.lastCases ?_ (fun j => ?_) i)) hb₀.symm
      · simp only [Fin.snoc_last]
        have h := Classical.choose_spec (hx' (Fin.last k))
        have hidx_eq : P_snoc_idx k (Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.castAdd (k + 1) (Fin.last k))) = ⟨2 * k, by omega⟩ := by
          simp only [P_snoc_idx, Fin.val_cast, Fin.val_castAdd, Fin.val_last]
          rw [dite_eq_right (by omega : ¬ k < k), dite_eq_left trivial]
        have h_eq : (⟨2 * k, by omega⟩ : Fin (2 * k + 2)) = (Fin.last (2 * k)).castSucc := rfl
        replace h := (congrArg (Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v a) (Sum.inr b₀)) (hidx_eq.trans h_eq)).symm.trans h
        rw [Fin.snoc_castSucc, Fin.snoc_last] at h
        have ha₀' : a = Sum.inl a₀ := by simpa [Term.realize_var, Sum.elim_inr, Fin.snoc] using ha₀
        exact Sum.inl.inj (ha₀'.symm.trans h)
      · simp only [Fin.snoc_castSucc]
        have h := Classical.choose_spec (hx' j.castSucc)
        have hidx_eq : P_snoc_idx k (Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.castAdd (k + 1) j.castSucc)) = ⟨j.1, by omega⟩ := by
          simp only [P_snoc_idx, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc]
          rw [dite_eq_left j.isLt]
        have h_eq : (⟨j.1, by omega⟩ : Fin (2 * k + 2)) = (Fin.cast (by omega : k + k = 2 * k) (Fin.castAdd k j)).castSucc.castSucc := rfl
        replace h := (congrArg (Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v a) (Sum.inr b₀)) (hidx_eq.trans h_eq)).symm.trans h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
        have hxj := Classical.choose_spec (hx j)
        dsimp only at hxj
        rw [hxj] at h
        exact Sum.inl.inj h
      · simp only [Fin.snoc_last]
        have h := Classical.choose_spec (hy' (Fin.last k))
        have hidx_eq : P_snoc_idx k (Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.natAdd (k + 1) (Fin.last k))) = ⟨2 * k + 1, by omega⟩ := by
          simp only [P_snoc_idx, Fin.val_cast, Fin.val_natAdd, Fin.val_last]
          rw [dite_eq_right (by omega : ¬ (k + 1 + k) < k), dite_eq_right (by omega : ¬ (k + 1 + k) = k),
              dite_eq_right (by omega : ¬ (k + 1 + k) < 2 * k + 1)]
        have h_eq : (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2)) = Fin.last (2 * k + 1) := rfl
        replace h := (congrArg (Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v a) (Sum.inr b₀)) (hidx_eq.trans h_eq)).symm.trans h
        rw [Fin.snoc_last] at h
        exact Sum.inr.inj h
      · simp only [Fin.snoc_castSucc]
        have h := Classical.choose_spec (hy' j.castSucc)
        have hidx_eq : P_snoc_idx k (Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.natAdd (k + 1) j.castSucc)) = ⟨k + j.1, by omega⟩ := by
          simp only [P_snoc_idx, Fin.val_cast, Fin.val_natAdd, Fin.val_castSucc]
          rw [dite_eq_right (by omega : ¬ (k + 1 + j.1) < k), dite_eq_right (by omega : ¬ (k + 1 + j.1) = k),
              dite_eq_left (by omega : (k + 1 + j.1) < 2 * k + 1)]
          exact Fin.ext (by dsimp; omega)
        have h_eq : (⟨k + j.1, by omega⟩ : Fin (2 * k + 2)) = (Fin.cast (by omega : k + k = 2 * k) (Fin.natAdd k j)).castSucc.castSucc :=
          rfl
        replace h := (congrArg (Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v a) (Sum.inr b₀)) (hidx_eq.trans h_eq)).symm.trans h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
        have hyj := Classical.choose_spec (hy j)
        dsimp only at hyj
        rw [hyj] at h
        exact Sum.inr.inj h
    · -- axBack k
      rw [ℒ.models_embedFO]
      dsimp only [boundOf] at hle_K
      dsimp only [axBack]
      rw [Sentence.Realize, BoundedFormula.realize_alls]
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr]
      rintro v ⟨hx, hy, h_ef⟩ b ⟨b₀, hb₀⟩
      have h_sub : K - min k K = (K - min (k + 1) K) + 1 := by omega
      rw [h_sub] at h_ef
      have hex_b : @efType L (K - min (k + 1) K + 1) k N_K _ (fun i => Classical.choose (hy i))
          (@efType L (K - min (k + 1) K) (k + 1) N_K _ (Fin.snoc (fun i => Classical.choose (hy i)) b₀)) = true := by
        dsimp only [efType]
        exact decide_eq_true ⟨b₀, rfl⟩
      rw [← h_ef] at hex_b
      dsimp only [efType] at hex_b
      obtain ⟨a₀, ha₀⟩ := of_decide_eq_true hex_b
      refine ⟨Sum.inl a₀, ⟨a₀, by simp [Term.realize_var, Sum.elim_inr, Fin.snoc]⟩, ?_⟩
      have hx' : ∀ i : Fin (k + 1), ∃ x : M_K,
          Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v b) (Sum.inl a₀)
            (let j := Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.castAdd (k + 1) i)
             if h : ↑j < k then ⟨↑j, by omega⟩
             else if h1 : ↑j = k then ⟨2 * k + 1, by omega⟩
             else if h2 : ↑j < 2 * k + 1 then ⟨↑j - 1, by omega⟩ else ⟨2 * k, by omega⟩) = Sum.inl x := fun i =>
        Fin.lastCases ⟨a₀, by
          simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_last]
          rw [dite_eq_right (by omega : ¬ k < k), dite_eq_left trivial]
          exact Fin.snoc_last _ _⟩ (fun j => ⟨Classical.choose (hx j), by
          simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc]
          rw [dite_eq_left (by omega : j.1 < k),
              show (⟨j.1, by omega⟩ : Fin (2 * k + 2)) = (Fin.cast (by omega : k + k = 2 * k) (Fin.castAdd k j)).castSucc.castSucc from rfl]
          simp only [Fin.snoc_castSucc]
          exact Classical.choose_spec (hx j)⟩) i
      have hy' : ∀ i : Fin (k + 1), ∃ y : N_K,
          Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v b) (Sum.inl a₀)
            (let j := Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.natAdd (k + 1) i)
             if h : ↑j < k then ⟨↑j, by omega⟩
             else if h1 : ↑j = k then ⟨2 * k + 1, by omega⟩
             else if h2 : ↑j < 2 * k + 1 then ⟨↑j - 1, by omega⟩ else ⟨2 * k, by omega⟩) = Sum.inr y := fun i =>
        Fin.lastCases ⟨b₀, by
          simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_last]
          rw [dite_eq_right (by omega : ¬ k + 1 + k < k), dite_eq_right (by omega : ¬ k + 1 + k = k),
              dite_eq_right (by omega : ¬ k + 1 + k < 2 * k + 1),
              show (⟨2 * k, by omega⟩ : Fin (2 * k + 2)) = (Fin.last (2 * k)).castSucc from rfl]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          simpa [Term.realize_var, Sum.elim_inr, Fin.snoc] using hb₀⟩ (fun j => ⟨Classical.choose (hy j), by
          simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castSucc]
          rw [dite_eq_right (by omega : ¬ k + 1 + j.1 < k), dite_eq_right (by omega : ¬ k + 1 + j.1 = k),
              dite_eq_left (by omega : k + 1 + j.1 < 2 * k + 1),
              show (⟨k + 1 + j.1 - 1, by omega⟩ : Fin (2 * k + 2)) = (Fin.cast (by omega : k + k = 2 * k) (Fin.natAdd k j)).castSucc.castSucc from Fin.ext (by dsimp; omega)]
          simp only [Fin.snoc_castSucc]
          exact Classical.choose_spec (hy j)⟩) i
      refine ⟨hx', hy', ?_⟩
      refine Eq.mp (congrArg₂ (fun x y => efType (K - min (k + 1) K) M_K x = efType (K - min (k + 1) K) N_K y)
        (funext fun i => Fin.lastCases ?_ (fun j => ?_) i)
        (funext fun i => Fin.lastCases ?_ (fun j => ?_) i)) ha₀
      · simp only [Fin.snoc_last]
        have h := Classical.choose_spec (hx' (Fin.last k))
        have hidx_eq : (let j := Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.castAdd (k + 1) (Fin.last k))
            if h : ↑j < k then ⟨↑j, by omega⟩
            else if h1 : ↑j = k then ⟨2 * k + 1, by omega⟩
            else if h2 : ↑j < 2 * k + 1 then ⟨↑j - 1, by omega⟩ else ⟨2 * k, by omega⟩) = Fin.last (2 * k + 1) := by
          dsimp only [Fin.val_cast, Fin.val_castAdd, Fin.val_last]
          rw [dite_eq_right (by omega : ¬ k < k), dite_eq_left (rfl : k = k)]; rfl
        replace h := (congrArg (Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v b) (Sum.inl a₀)) hidx_eq).symm.trans h
        rw [Fin.snoc_last] at h
        exact Sum.inl.inj h
      · simp only [Fin.snoc_castSucc]
        have h := Classical.choose_spec (hx' j.castSucc)
        have hidx_eq : (let j_1 := Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.castAdd (k + 1) j.castSucc)
            if h : ↑j_1 < k then ⟨↑j_1, by omega⟩
            else if h1 : ↑j_1 = k then ⟨2 * k + 1, by omega⟩
            else if h2 : ↑j_1 < 2 * k + 1 then ⟨↑j_1 - 1, by omega⟩ else ⟨2 * k, by omega⟩) =
              (Fin.cast (by omega : k + k = 2 * k) (Fin.castAdd k j)).castSucc.castSucc := by
          dsimp only [Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc]
          rw [dite_eq_left (by omega : j.1 < k)]; rfl
        replace h := (congrArg (Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v b) (Sum.inl a₀)) hidx_eq).symm.trans h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
        have hxj := Classical.choose_spec (hx j)
        dsimp only at hxj
        rw [hxj] at h
        exact Sum.inl.inj h
      · simp only [Fin.snoc_last]
        have h := Classical.choose_spec (hy' (Fin.last k))
        have hidx_eq : (let j := Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.natAdd (k + 1) (Fin.last k))
            if h : ↑j < k then ⟨↑j, by omega⟩
            else if h1 : ↑j = k then ⟨2 * k + 1, by omega⟩
            else if h2 : ↑j < 2 * k + 1 then ⟨↑j - 1, by omega⟩ else ⟨2 * k, by omega⟩) =
              (Fin.last (2 * k)).castSucc := by
          dsimp only [Fin.val_cast, Fin.val_natAdd, Fin.val_last]
          rw [dite_eq_right (by omega : ¬ k + 1 + k < k), dite_eq_right (by omega : ¬ k + 1 + k = k),
              dite_eq_right (by omega : ¬ k + 1 + k < 2 * k + 1)]; rfl
        have hb₀' : b = Sum.inr b₀ := by simpa [Term.realize_var, Sum.elim_inr, Fin.snoc] using hb₀
        replace h := (congrArg (Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v b) (Sum.inl a₀)) hidx_eq).symm.trans h
        rw [Fin.snoc_castSucc, Fin.snoc_last] at h
        exact Sum.inr.inj (hb₀'.symm.trans h)
      · simp only [Fin.snoc_castSucc]
        have h := Classical.choose_spec (hy' j.castSucc)
        have hidx_eq : (let j_1 := Fin.cast (by omega : (k + 1) + (k + 1) = 2 * (k + 1)) (Fin.natAdd (k + 1) j.castSucc)
            if h : ↑j_1 < k then ⟨↑j_1, by omega⟩
            else if h1 : ↑j_1 = k then ⟨2 * k + 1, by omega⟩
            else if h2 : ↑j_1 < 2 * k + 1 then ⟨↑j_1 - 1, by omega⟩ else ⟨2 * k, by omega⟩) =
              (Fin.cast (by omega : k + k = 2 * k) (Fin.natAdd k j)).castSucc.castSucc := by
          dsimp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castSucc]
          rw [dite_eq_right (by omega : ¬ k + 1 + j.1 < k), dite_eq_right (by omega : ¬ k + 1 + j.1 = k),
              dite_eq_left (by omega : k + 1 + j.1 < 2 * k + 1)]
          exact Fin.ext (by dsimp; omega)
        replace h := (congrArg (Fin.snoc (α := fun _ => M_K ⊕ N_K) (Fin.snoc v b) (Sum.inl a₀)) hidx_eq).symm.trans h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
        have hyj := Classical.choose_spec (hy j)
        dsimp only at hyj
        rw [hyj] at h
        exact Sum.inr.inj h
    · -- axPres k α
      rcases p with ⟨k, α⟩
      rw [ℒ.models_embedFO]
      dsimp only [axPres]
      rw [Sentence.Realize, BoundedFormula.realize_alls]
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_rel,
        Term.realize_var, Sum.elim_inr]
      rintro v ⟨hx, hy, h_ef⟩
      have h0 : @efType L 0 k M_K _ (fun i => Classical.choose (hx i)) =
          @efType L 0 k N_K _ (fun i => Classical.choose (hy i)) :=
        efType_le_eq_imp (Nat.zero_le _) M_K N_K _ _ h_ef
      have hα := congrFun h0 α
      dsimp only [efType] at hα
      have hiff : (atomToFormula α).Realize Empty.elim (fun i => Classical.choose (hx i)) ↔
          (atomToFormula α).Realize Empty.elim (fun i => Classical.choose (hy i)) :=
        decide_eq_decide.mp hα
      rcases α with ⟨⟨i, j⟩⟩ | ⟨⟨m, fn⟩, ts, j⟩ | ⟨⟨m, R⟩, ts⟩
      · simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
        simp only [atomToFormula, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at hiff
        rw [show v (Fin.cast (by omega) (Fin.castAdd k i)) = Sum.inl (Classical.choose (hx i)) from Classical.choose_spec (hx i),
            show v (Fin.cast (by omega) (Fin.castAdd k j)) = Sum.inl (Classical.choose (hx j)) from Classical.choose_spec (hx j),
            show v (Fin.cast (by omega) (Fin.natAdd k i)) = Sum.inr (Classical.choose (hy i)) from Classical.choose_spec (hy i),
            show v (Fin.cast (by omega) (Fin.natAdd k j)) = Sum.inr (Classical.choose (hy j)) from Classical.choose_spec (hy j)]
        simpa [Sum.inl.inj_iff, Sum.inr.inj_iff] using hiff
      · dsimp only [BoundedFormula.Realize, Term.realize]
        simp only [atomToFormula, BoundedFormula.realize_bdEqual, Term.realize_func, Term.realize_var,
          Sum.elim_inr] at hiff
        have hx_all : ∀ r, ∃ x, v (Fin.cast (by omega) (Fin.castAdd k (ts r))) = Sum.inl x := fun r => hx (ts r)
        have hy_all : ∀ r, ∃ y, v (Fin.cast (by omega) (Fin.natAdd k (ts r))) = Sum.inr y := fun r => hy (ts r)
        change (if h : ∀ r, ∃ x, v (Fin.cast (by omega) (Fin.castAdd k (ts r))) = Sum.inl x then _ else _) =
            v (Fin.cast (by omega) (Fin.castAdd k j)) ↔
          (if h : ∀ r, ∃ y, v (Fin.cast (by omega) (Fin.natAdd k (ts r))) = Sum.inr y then _ else _) =
            v (Fin.cast (by omega) (Fin.natAdd k j))
        rw [dite_eq_left hx_all, dite_eq_left hy_all,
            show v (Fin.cast (by omega) (Fin.castAdd k j)) = Sum.inl (Classical.choose (hx j)) from Classical.choose_spec (hx j),
            show v (Fin.cast (by omega) (Fin.natAdd k j)) = Sum.inr (Classical.choose (hy j)) from Classical.choose_spec (hy j)]
        simpa [Sum.inl.inj_iff, Sum.inr.inj_iff] using hiff
      · dsimp only [BoundedFormula.Realize, Term.realize]
        simp only [atomToFormula, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr] at hiff
        have hx_all : ∀ r, ∃ x, v (Fin.cast (by omega) (Fin.castAdd k (ts r))) = Sum.inl x := fun r => hx (ts r)
        have hy_all : ∀ r, ∃ y, v (Fin.cast (by omega) (Fin.natAdd k (ts r))) = Sum.inr y := fun r => hy (ts r)
        change (∃ h : ∀ r, ∃ x, v (Fin.cast (by omega) (Fin.castAdd k (ts r))) = Sum.inl x, _) ↔
          (∃ h : ∀ r, ∃ y, v (Fin.cast (by omega) (Fin.natAdd k (ts r))) = Sum.inr y, _)
        constructor
        · rintro ⟨h, hR⟩
          refine ⟨hy_all, ?_⟩
          have h1 : Structure.RelMap R (fun r => Classical.choose (hx (ts r))) :=
            Eq.mp (congrArg (Structure.RelMap R) (funext fun r =>
              Sum.inl.inj ((Classical.choose_spec (h r)).symm.trans (Classical.choose_spec (hx (ts r)))))) hR
          exact hiff.mp h1
        · rintro ⟨h, hR⟩
          refine ⟨hx_all, ?_⟩
          have h2 : Structure.RelMap R (fun r => Classical.choose (hy (ts r))) :=
            Eq.mp (congrArg (Structure.RelMap R) (funext fun r =>
              Sum.inr.inj ((Classical.choose_spec (h r)).symm.trans (Classical.choose_spec (hy (ts r)))))) hR
          exact hiff.mpr h2
  -- Apply Compactness and Downward Löwenheim-Skolem.
  obtain ⟨M_sat, hM_sat_ne, hM_sat_st, hM_sat⟩ := hComp T hT_fin
  obtain ⟨M_cnt, hM_cnt_ne, hM_cnt_ct, hM_cnt_st, hM_cnt⟩ :=
    hDLS (combLang_countable_functions L) (combLang_countable_relations L) T hT_countable
      ⟨M_sat, hM_sat_ne, hM_sat_st, hM_sat⟩
  -- Extract the two countable substructures `S₁, S₂` of `M_cnt`.
  let _inst_comb : (CombLang L).Structure M_cnt := hM_cnt_st
  have : Countable M_cnt := hM_cnt_ct
  have hM_mem : ∀ i, ℒ.models M_cnt (T_idx i) := fun i => hM_cnt (T_idx i) ⟨i, rfl⟩
  let S₁ : @Language.Substructure L M_cnt ((copy₁ L).reduct M_cnt) := by
    letI : L.Structure M_cnt := (copy₁ L).reduct M_cnt
    exact
      { carrier := { x | Structure.RelMap (relU₁ L) ![x] }
        fun_mem := fun {m} fn {a} ha => by
          have hcl := (ℒ.models_embedFO M_cnt (axClosed₁ ⟨m, fn⟩)).mp (hM_mem (Sum.inr (Sum.inl ⟨m, fn⟩)))
          dsimp only [axClosed₁, Relations.boundedFormula] at hcl
          rw [Sentence.Realize, BoundedFormula.realize_alls] at hcl
          have hcl' := hcl a
          rw [Subsingleton.elim (default : Empty → M_cnt) Empty.elim] at hcl'
          simp only [BoundedFormula.realize_imp, realize_foldr_inf_iff] at hcl'
          have h_res := hcl' fun k _ => by
            dsimp only [BoundedFormula.Realize, Term.realize]
            exact Eq.mpr (congrArg (Structure.RelMap (relU₁ L))
              (funext fun i => by fin_cases i; simp [Sum.elim_inr])) (ha k)
          dsimp only [BoundedFormula.Realize, Term.realize] at h_res
          exact Eq.mp (congrArg (Structure.RelMap (relU₁ L))
            (funext fun i => by fin_cases i; simp [Term.realize, Sum.elim_inr]; rfl)) h_res }
  let S₂ : @Language.Substructure L M_cnt ((copy₂ L).reduct M_cnt) := by
    letI : L.Structure M_cnt := (copy₂ L).reduct M_cnt
    exact
      { carrier := { x | Structure.RelMap (relU₂ L) ![x] }
        fun_mem := fun {m} fn {a} ha => by
          have hcl := (ℒ.models_embedFO M_cnt (axClosed₂ ⟨m, fn⟩)).mp (hM_mem (Sum.inr (Sum.inr (Sum.inl ⟨m, fn⟩))))
          dsimp only [axClosed₂, Relations.boundedFormula] at hcl
          rw [Sentence.Realize, BoundedFormula.realize_alls] at hcl
          have hcl' := hcl a
          rw [Subsingleton.elim (default : Empty → M_cnt) Empty.elim] at hcl'
          simp only [BoundedFormula.realize_imp, realize_foldr_inf_iff] at hcl'
          have h_res := hcl' fun k _ => by
            dsimp only [BoundedFormula.Realize, Term.realize]
            exact Eq.mpr (congrArg (Structure.RelMap (relU₂ L))
              (funext fun i => by fin_cases i; simp [Sum.elim_inr])) (ha k)
          dsimp only [BoundedFormula.Realize, Term.realize] at h_res
          exact Eq.mp (congrArg (Structure.RelMap (relU₂ L))
            (funext fun i => by fin_cases i; simp [Term.realize, Sum.elim_inr]; rfl)) h_res }
  have hS₁_ne : Nonempty (↥S₁) := by
    have hne := (ℒ.models_embedFO M_cnt axU₁_ne).mp (hM_mem (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))
    dsimp only [axU₁_ne] at hne
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_rel] at hne
    refine ⟨⟨hne.choose, ?_⟩⟩
    exact Eq.mp (congrArg (Structure.RelMap (relU₁ L))
      (funext fun i => by fin_cases i; simp [Term.realize_var, Sum.elim_inr, Fin.snoc])) hne.choose_spec
  have hS₂_ne : Nonempty (↥S₂) := by
    have hne := (ℒ.models_embedFO M_cnt axU₂_ne).mp (hM_mem (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
    dsimp only [axU₂_ne] at hne
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_rel] at hne
    refine ⟨⟨hne.choose, ?_⟩⟩
    exact Eq.mp (congrArg (Structure.RelMap (relU₂ L))
      (funext fun i => by fin_cases i; simp [Term.realize_var, Sum.elim_inr, Fin.snoc])) hne.choose_spec
  have hS₁_ct : Countable (↥S₁) := inferInstance
  have hS₂_ct : Countable (↥S₂) := inferInstance
  -- Apply Karp's theorem to `S₁` and `S₂`.
  let P (n : ℕ) (x : Fin n → ↥S₁) (y : Fin n → ↥S₂) : Prop :=
    Structure.RelMap (relP L n)
      ((Fin.append (Subtype.val ∘ x) (Subtype.val ∘ y)) ∘ Fin.cast (by omega : 2 * n = n + n))
  have hP0 : P 0 ![] ![] := by
    have hp0 := (ℒ.models_embedFO M_cnt axP0).mp (hM_mem (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
    dsimp only [axP0] at hp0
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel] at hp0
    simpa [P, Subsingleton.elim _ finZeroElim] using hp0
  have hP_forth : ∀ n x y, P n x y → ∀ a : ↥S₁, ∃ b : ↥S₂, P (n + 1) (Fin.snoc x a) (Fin.snoc y b) := by
    intro n x y hxy a
    have hf := (ℒ.models_embedFO M_cnt (axForth n)).mp (hM_mem (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))))
    dsimp only [axForth] at hf
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hf
    have hf' := hf ((Fin.append (Subtype.val ∘ x) (Subtype.val ∘ y)) ∘ Fin.cast (by omega : 2 * n = n + n))
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr] at hf'
    obtain ⟨b, hb_mem, hb_rel⟩ := hf' hxy a.1
      (Eq.mpr (congrArg (Structure.RelMap (relU₁ L))
        (funext fun i => by fin_cases i; simp [Term.realize_var, Sum.elim_inr, Fin.snoc])) a.2)
    refine ⟨⟨b, Eq.mp (congrArg (Structure.RelMap (relU₂ L))
        (funext fun i => by fin_cases i; simp [Term.realize_var, Sum.elim_inr, Fin.snoc])) hb_mem⟩, ?_⟩
    have h_ss_lt : ∀ {k} (p : Fin k → M_cnt) (u v : M_cnt) (j : Fin k),
        Fin.snoc (α := fun _ => M_cnt) (Fin.snoc (α := fun _ => M_cnt) p u) v j.castSucc.castSucc = p j := by
      intro k p u v j
      simp only [Fin.snoc_castSucc]
    have h_ss_mid : ∀ {k} (p : Fin k → M_cnt) (u v : M_cnt),
        Fin.snoc (α := fun _ => M_cnt) (Fin.snoc (α := fun _ => M_cnt) p u) v (Fin.last k).castSucc = u := by
      intro k p u v
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h_ss_last : ∀ {k} (p : Fin k → M_cnt) (u v : M_cnt),
        Fin.snoc (α := fun _ => M_cnt) (Fin.snoc (α := fun _ => M_cnt) p u) v (Fin.last (k + 1)) = v := by
      intro k p u v
      simp only [Fin.snoc_last]
    have h_app_lt : ∀ {k} (p q : Fin k → M_cnt) (j : Fin (k + k)) (hj : (j : ℕ) < k),
        Fin.append p q j = p ⟨j, hj⟩ := fun {k} p q j hj =>
      Fin.append_left p q ⟨j.1, hj⟩
    have h_app_ge : ∀ {k} (p q : Fin k → M_cnt) (j : Fin (k + k)) (hj : k ≤ (j : ℕ)),
        Fin.append p q j = q ⟨j - k, by omega⟩ := fun {k} p q j hj =>
      (congrArg (Fin.append p q) (Fin.ext (by dsimp; omega))).trans (Fin.append_right p q ⟨j.1 - k, by omega⟩)
    exact Eq.mp (congrArg (Structure.RelMap (relP L (n + 1))) (funext fun i => by
      rcases i with ⟨i, hi⟩
      dsimp only [Function.comp_apply]
      by_cases h1 : i < n
      · have h_idx : P_snoc_idx n ⟨i, hi⟩ = (⟨i, by omega⟩ : Fin (2 * n)).castSucc.castSucc :=
          Fin.ext (by dsimp only [P_snoc_idx]; rw [dite_eq_left h1]; rfl)
        rw [h_idx, h_ss_lt]
        dsimp only [Function.comp_apply]
        rw [h_app_lt _ _ _ (by simp only [Fin.val_cast]; omega),
            h_app_lt _ _ _ (by simp only [Fin.val_cast]; omega)]
        dsimp [Fin.snoc]; rw [dite_eq_left h1]
      · by_cases h2 : i = n
        · have h_idx : P_snoc_idx n ⟨i, hi⟩ = (Fin.last (2 * n)).castSucc :=
            Fin.ext (by dsimp only [P_snoc_idx]; rw [dite_eq_right h1, dite_eq_left h2]; rfl)
          rw [h_idx, h_ss_mid]
          rw [h_app_lt _ _ _ (by simp only [Fin.val_cast]; omega)]
          dsimp [Fin.snoc]
          rw [dite_eq_right (by omega : ¬ i < n)]
        · by_cases h3 : i < 2 * n + 1
          · have h_idx : P_snoc_idx n ⟨i, hi⟩ = (⟨i - 1, by omega⟩ : Fin (2 * n)).castSucc.castSucc :=
              Fin.ext (by dsimp only [P_snoc_idx]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]; rfl)
            rw [h_idx, h_ss_lt]
            dsimp only [Function.comp_apply]
            rw [h_app_ge _ _ _ (by simp only [Fin.val_cast]; omega),
                h_app_ge _ _ _ (by simp only [Fin.val_cast]; omega)]
            dsimp [Fin.snoc]
            rw [dite_eq_left (by omega : i - (n + 1) < n)]
            exact congrArg (fun k => (y k).1) (Fin.ext (by dsimp; omega))
          · have h_idx : P_snoc_idx n ⟨i, hi⟩ = Fin.last (2 * n + 1) :=
              Fin.ext (by dsimp only [P_snoc_idx]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]; rfl)
            rw [h_idx, h_ss_last]
            rw [h_app_ge _ _ _ (by simp only [Fin.val_cast]; omega)]
            dsimp [Fin.snoc]
            rw [dite_eq_right (by omega : ¬ i - (n + 1) < n)])) hb_rel
  have hP_back : ∀ n x y, P n x y → ∀ b : ↥S₂, ∃ a : ↥S₁, P (n + 1) (Fin.snoc x a) (Fin.snoc y b) := by
    intro n x y hxy b
    have hb := (ℒ.models_embedFO M_cnt (axBack n)).mp (hM_mem (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))))
    dsimp only [axBack] at hb
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hb
    have hb' := hb ((Fin.append (Subtype.val ∘ x) (Subtype.val ∘ y)) ∘ Fin.cast (by omega : 2 * n = n + n))
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr] at hb'
    obtain ⟨a, ha_mem, ha_rel⟩ := hb' hxy b.1
      (Eq.mpr (congrArg (Structure.RelMap (relU₂ L))
        (funext fun i => by fin_cases i; simp [Term.realize_var, Sum.elim_inr, Fin.snoc])) b.2)
    refine ⟨⟨a, Eq.mp (congrArg (Structure.RelMap (relU₁ L))
        (funext fun i => by fin_cases i; simp [Term.realize_var, Sum.elim_inr, Fin.snoc])) ha_mem⟩, ?_⟩
    have h_ss_lt : ∀ {k} (p : Fin k → M_cnt) (u v : M_cnt) (j : Fin k),
        Fin.snoc (α := fun _ => M_cnt) (Fin.snoc (α := fun _ => M_cnt) p u) v j.castSucc.castSucc = p j := by
      intro k p u v j
      simp only [Fin.snoc_castSucc]
    have h_ss_mid : ∀ {k} (p : Fin k → M_cnt) (u v : M_cnt),
        Fin.snoc (α := fun _ => M_cnt) (Fin.snoc (α := fun _ => M_cnt) p u) v (Fin.last k).castSucc = u := by
      intro k p u v
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h_ss_last : ∀ {k} (p : Fin k → M_cnt) (u v : M_cnt),
        Fin.snoc (α := fun _ => M_cnt) (Fin.snoc (α := fun _ => M_cnt) p u) v (Fin.last (k + 1)) = v := by
      intro k p u v
      simp only [Fin.snoc_last]
    have h_app_lt : ∀ {k} (p q : Fin k → M_cnt) (j : Fin (k + k)) (hj : (j : ℕ) < k),
        Fin.append p q j = p ⟨j, hj⟩ := fun {k} p q j hj =>
      Fin.append_left p q ⟨j.1, hj⟩
    have h_app_ge : ∀ {k} (p q : Fin k → M_cnt) (j : Fin (k + k)) (hj : k ≤ (j : ℕ)),
        Fin.append p q j = q ⟨j - k, by omega⟩ := fun {k} p q j hj =>
      (congrArg (Fin.append p q) (Fin.ext (by dsimp; omega))).trans (Fin.append_right p q ⟨j.1 - k, by omega⟩)
    exact Eq.mp (congrArg (Structure.RelMap (relP L (n + 1))) (funext fun i => by
      rcases i with ⟨i, hi⟩
      dsimp only [Function.comp_apply]
      by_cases h1 : i < n
      · have h_idx : (if h : i < n then ⟨i, by omega⟩ else if h1 : i = n then ⟨2 * n + 1, by omega⟩ else if h2 : i < 2 * n + 1 then ⟨i - 1, by omega⟩ else ⟨2 * n, by omega⟩) =
            (⟨i, by omega⟩ : Fin (2 * n)).castSucc.castSucc := by
          rw [dite_eq_left h1]; rfl
        rw [h_idx, h_ss_lt]
        dsimp only [Function.comp_apply]
        rw [h_app_lt _ _ _ (by simp only [Fin.val_cast]; omega),
            h_app_lt _ _ _ (by simp only [Fin.val_cast]; omega)]
        dsimp [Fin.snoc]; rw [dite_eq_left h1]
      · by_cases h2 : i = n
        · have h_idx : (if h : i < n then ⟨i, by omega⟩ else if h1 : i = n then ⟨2 * n + 1, by omega⟩ else if h2 : i < 2 * n + 1 then ⟨i - 1, by omega⟩ else ⟨2 * n, by omega⟩) =
              Fin.last (2 * n + 1) := by
            rw [dite_eq_right h1, dite_eq_left h2]; rfl
          rw [h_idx, h_ss_last]
          rw [h_app_lt _ _ _ (by simp only [Fin.val_cast]; omega)]
          dsimp [Fin.snoc]
          rw [dite_eq_right (by omega : ¬ i < n)]
        · by_cases h3 : i < 2 * n + 1
          · have h_idx : (if h : i < n then ⟨i, by omega⟩ else if h1 : i = n then ⟨2 * n + 1, by omega⟩ else if h2 : i < 2 * n + 1 then ⟨i - 1, by omega⟩ else ⟨2 * n, by omega⟩) =
                (⟨i - 1, by omega⟩ : Fin (2 * n)).castSucc.castSucc := by
              rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]; rfl
            rw [h_idx, h_ss_lt]
            dsimp only [Function.comp_apply]
            rw [h_app_ge _ _ _ (by simp only [Fin.val_cast]; omega),
                h_app_ge _ _ _ (by simp only [Fin.val_cast]; omega)]
            dsimp [Fin.snoc]
            rw [dite_eq_left (by omega : i - (n + 1) < n)]
            exact congrArg (fun k => (y k).1) (Fin.ext (by dsimp; omega))
          · have h_idx : (if h : i < n then ⟨i, by omega⟩ else if h1 : i = n then ⟨2 * n + 1, by omega⟩ else if h2 : i < 2 * n + 1 then ⟨i - 1, by omega⟩ else ⟨2 * n, by omega⟩) =
                (Fin.last (2 * n)).castSucc := by
              rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]; rfl
            rw [h_idx, h_ss_mid]
            rw [h_app_ge _ _ _ (by simp only [Fin.val_cast]; omega)]
            dsimp [Fin.snoc]
            rw [dite_eq_right (by omega : ¬ i - (n + 1) < n)])) ha_rel
  have hP_eq : ∀ n x y, P n x y → ∀ i j : Fin n, x i = x j ↔ y i = y j := by
    intro n x y hxy i j
    have hp := (ℒ.models_embedFO M_cnt (axPres n (Sum.inl ⟨(i, j)⟩))).mp
      (hM_mem (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨n, Sum.inl ⟨(i, j)⟩⟩))))))
    dsimp only [axPres] at hp
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hp
    have hp' := hp ((Fin.append (Subtype.val ∘ x) (Subtype.val ∘ y)) ∘ Fin.cast (by omega : 2 * n = n + n))
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr] at hp'
    have h_val := hp' hxy
    have hL : ∀ k : Fin n, ((Fin.append (Subtype.val ∘ x) (Subtype.val ∘ y)) ∘ Fin.cast (by omega : 2 * n = n + n))
        (Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n k)) = (x k).1 := fun k => Fin.append_left _ _ k
    have hR : ∀ k : Fin n, ((Fin.append (Subtype.val ∘ x) (Subtype.val ∘ y)) ∘ Fin.cast (by omega : 2 * n = n + n))
        (Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n k)) = (y k).1 := fun k => Fin.append_right _ _ k
    simp only [hL, hR] at h_val
    simpa only [Subtype.ext_iff] using h_val
  have hP_rel : ∀ n x y, P n x y → ∀ {m : ℕ} (R : L.Relations m) (ts : Fin m → Fin n),
      Structure.RelMap R (x ∘ ts) ↔ Structure.RelMap R (y ∘ ts) := by
    intro n x y hxy m R ts
    have hp := (ℒ.models_embedFO M_cnt (axPres n (Sum.inr (Sum.inr ⟨⟨m, R⟩, ts⟩)))).mp
      (hM_mem (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨n, Sum.inr (Sum.inr ⟨⟨m, R⟩, ts⟩)⟩))))))
    dsimp only [axPres, Relations.boundedFormula] at hp
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hp
    have hp' := hp ((Fin.append (Subtype.val ∘ x) (Subtype.val ∘ y)) ∘ Fin.cast (by omega : 2 * n = n + n))
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iff] at hp'
    have h_val := hp' hxy
    dsimp only [BoundedFormula.Realize, Term.realize] at h_val
    simp only [Sum.elim_inr, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Fin.append_left, Fin.append_right] at h_val
    change Structure.RelMap R (x ∘ ts) ↔ Structure.RelMap R (y ∘ ts) at h_val
    exact h_val
  have hP_fun : ∀ n x y, P n x y → ∀ {m : ℕ} (f : L.Functions m) (ts : Fin m → Fin n) (j : Fin n),
      Structure.funMap f (x ∘ ts) = x j ↔ Structure.funMap f (y ∘ ts) = y j := by
    intro n x y hxy m f ts j
    have hp := (ℒ.models_embedFO M_cnt (axPres n (Sum.inr (Sum.inl ⟨⟨m, f⟩, ts, j⟩)))).mp
      (hM_mem (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨n, Sum.inr (Sum.inl ⟨⟨m, f⟩, ts, j⟩)⟩))))))
    dsimp only [axPres] at hp
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hp
    have hp' := hp ((Fin.append (Subtype.val ∘ x) (Subtype.val ∘ y)) ∘ Fin.cast (by omega : 2 * n = n + n))
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr] at hp'
    have h_val := hp' hxy
    dsimp only [Term.realize] at h_val
    simp only [Sum.elim_inr, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Fin.append_left, Fin.append_right] at h_val
    change (↑(Structure.funMap f (x ∘ ts)) : M_cnt) = ↑(x j) ↔
      (↑(Structure.funMap f (y ∘ ts)) : M_cnt) = ↑(y j) at h_val
    simpa only [Subtype.ext_iff] using h_val
  obtain ⟨e⟩ := karp_iso_of_backAndForth (↥S₁) (↥S₂) P hP0 hP_forth hP_back hP_eq hP_rel hP_fun
  have h_phi1 : @AbstractLogic.models ℒ L (↥S₁) _ φ :=
    (ℒ.models_relativize (copy₁ L) (relU₁ L) M_cnt S₁ (fun _ => Iff.rfl) φ).mp
      (hM_mem (Sum.inl (Sum.inl ())))
  have h_phi2 : @AbstractLogic.models ℒ L (↥S₂) _ (ℒ.not φ) :=
    (ℒ.models_relativize (copy₂ L) (relU₂ L) M_cnt S₂ (fun _ => Iff.rfl) (ℒ.not φ)).mp
      (hM_mem (Sum.inl (Sum.inr (Sum.inl ()))))
  have h_iso := (ℒ.iso_invariant e φ).mp h_phi1
  exact ((ℒ.models_not (↥S₂) φ).mp h_phi2) h_iso

end LindstromProof

end LindstromTheorem
