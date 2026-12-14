/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

/-!
# Regev's Theorem on Tensor Products of PI-Algebras

This module formalizes:
1. Multilinear polynomial identities and the codimension sequence `c_n(A)` of a `k`-algebra `A`.
2. Regev's / Latyshev's exponential codimension bound: if `A` satisfies a nontrivial multilinear
   identity of degree `d ≥ 1`, then `c_n(A) ≤ (d - 1) ^ (2 * n)` for all `n`.
3. Regev's theorem: the tensor product `A ⊗[k] B` of two PI-algebras over a field `k` is a
   PI-algebra.
-/

public section

open scoped TensorProduct

namespace RegevTheorem

section Multilinear

/-- Ordered product of a function `f : Fin n → A` in a potentially noncommutative ring `A`. -/
def finProd {A : Type*} [Ring A] : ∀ {n : ℕ}, (Fin n → A) → A
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i => f i.succ)

@[simp]
theorem finProd_zero {A : Type*} [Ring A] (f : Fin 0 → A) : finProd f = 1 :=
  finProd.eq_1 f

@[simp]
theorem finProd_succ {A : Type*} [Ring A] {n : ℕ} (f : Fin (n + 1) → A) :
    finProd f = f 0 * finProd (fun i => f i.succ) :=
  finProd.eq_2 n f

theorem finProd_tmul {k A B : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] :
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      finProd (fun i => a i ⊗ₜ[k] b i) = finProd a ⊗ₜ[k] finProd b
  | 0, _, _ => by simp [Algebra.TensorProduct.one_def]
  | _ + 1, a, b => by
    simp only [finProd_succ, finProd_tmul, Algebra.TensorProduct.tmul_mul_tmul]

theorem finProd_update_add {A : Type*} [Ring A] :
    ∀ {n : ℕ} (f : Fin n → A) (j : Fin n) (x y : A),
      finProd (Function.update f j (x + y)) =
        finProd (Function.update f j x) + finProd (Function.update f j y)
  | _ + 1, f, ⟨0, h0⟩, x, y => by
    have h0' : (⟨0, h0⟩ : Fin (_ + 1)) = 0 := rfl
    rw [h0']
    simp only [finProd_succ, Function.update_self]
    have hsucc : ∀ z : A, (fun i : Fin _ => Function.update f 0 z i.succ) =
        (fun i => f i.succ) := by
      intro z; ext i; exact Function.update_of_ne (Fin.succ_ne_zero i) z f
    rw [hsucc (x + y), hsucc x, hsucc y, add_mul]
  | _ + 1, f, ⟨j + 1, hj⟩, x, y => by
    simp only [finProd_succ]
    have h0 : ∀ z : A, Function.update f ⟨j + 1, hj⟩ z 0 = f 0 :=
      fun z => Function.update_of_ne (Fin.succ_ne_zero ⟨j, Nat.lt_of_succ_lt_succ hj⟩).symm z f
    have hsucc : ∀ z : A, (fun i : Fin _ => Function.update f ⟨j + 1, hj⟩ z i.succ) =
        Function.update (fun i => f i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ z := by
      intro z; ext i
      by_cases hi : i = ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      · subst hi; simp [Function.update_self]
      · have hne : i.succ ≠ ⟨j + 1, hj⟩ := fun h => hi (Fin.succ_injective _ (by simpa using h))
        simp [Function.update_of_ne hi, Function.update_of_ne hne]
    rw [h0 (x + y), h0 x, h0 y, hsucc (x + y), hsucc x, hsucc y,
      finProd_update_add (fun i => f i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x y, mul_add]

theorem finProd_update_smul {k A : Type*} [CommRing k] [Ring A] [Algebra k A] :
    ∀ {n : ℕ} (f : Fin n → A) (j : Fin n) (c : k) (x : A),
      finProd (Function.update f j (c • x)) = c • finProd (Function.update f j x)
  | _ + 1, f, ⟨0, h0⟩, c, x => by
    have h0' : (⟨0, h0⟩ : Fin (_ + 1)) = 0 := rfl
    rw [h0']
    simp only [finProd_succ, Function.update_self]
    have hsucc : ∀ z : A, (fun i : Fin _ => Function.update f 0 z i.succ) =
        (fun i => f i.succ) := by
      intro z; ext i; exact Function.update_of_ne (Fin.succ_ne_zero i) z f
    rw [hsucc (c • x), hsucc x, smul_mul_assoc]
  | _ + 1, f, ⟨j + 1, hj⟩, c, x => by
    simp only [finProd_succ]
    have h0 : ∀ z : A, Function.update f ⟨j + 1, hj⟩ z 0 = f 0 :=
      fun z => Function.update_of_ne (Fin.succ_ne_zero ⟨j, Nat.lt_of_succ_lt_succ hj⟩).symm z f
    have hsucc : ∀ z : A, (fun i : Fin _ => Function.update f ⟨j + 1, hj⟩ z i.succ) =
        Function.update (fun i => f i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ z := by
      intro z; ext i
      by_cases hi : i = ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      · subst hi; simp [Function.update_self]
      · have hne : i.succ ≠ ⟨j + 1, hj⟩ := fun h => hi (Fin.succ_injective _ (by simpa using h))
        simp [Function.update_of_ne hi, Function.update_of_ne hne]
    rw [h0 (c • x), h0 x, hsucc (c • x), hsucc x,
      finProd_update_smul (fun i => f i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ c x, mul_smul_comm]

/-- Evaluation of a multilinear polynomial `p : Equiv.Perm (Fin n) → k` on `a : Fin n → A`. -/
def evalMultilinear {k : Type*} (A : Type*) [CommRing k] [Ring A] [Algebra k A]
    {n : ℕ} (p : Equiv.Perm (Fin n) → k) (a : Fin n → A) : A :=
  ∑ σ : Equiv.Perm (Fin n), p σ • finProd (fun i => a (σ i))

/-- `evalMultilinear` as a `k`-linear map in `p` for a fixed tuple `a : Fin n → A`. -/
def evalMultilinearLin {k : Type*} (A : Type*) [CommRing k] [Ring A] [Algebra k A]
    {n : ℕ} (a : Fin n → A) : (Equiv.Perm (Fin n) → k) →ₗ[k] A where
  toFun p := evalMultilinear A p a
  map_add' p q := by
    simp only [evalMultilinear, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [evalMultilinear, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    congr 1; ext σ; rw [mul_smul]

/-- A multilinear polynomial `p` is a polynomial identity of `A` if it vanishes on all tuples. -/
def IsMultilinearIdentity {k : Type*} (A : Type*) [CommRing k] [Ring A] [Algebra k A]
    {n : ℕ} (p : Equiv.Perm (Fin n) → k) : Prop :=
  ∀ a : Fin n → A, evalMultilinear A p a = 0

/-- An algebra `A` over `k` is a multilinear PI-algebra of degree `d` if it satisfies a nonzero
multilinear identity of degree `d`. -/
def IsPIAlgebraOfDeg (k A : Type*) [CommRing k] [Ring A] [Algebra k A] (d : ℕ) : Prop :=
  ∃ p : Equiv.Perm (Fin d) → k, p ≠ 0 ∧ IsMultilinearIdentity A p

/-- The `k`-submodule of multilinear identities of degree `n` of `A`. -/
def multilinearIdeal (k A : Type*) [CommRing k] [Ring A] [Algebra k A] (n : ℕ) :
    Submodule k (Equiv.Perm (Fin n) → k) where
  carrier := { p | IsMultilinearIdentity A p }
  zero_mem' a := by simp [evalMultilinear]
  add_mem' {p q} hp hq a := by
    change evalMultilinear A (p + q) a = 0
    have hadd : evalMultilinear A (p + q) a =
        evalMultilinear A p a + evalMultilinear A q a :=
      (evalMultilinearLin A a).map_add p q
    rw [hadd, hp a, hq a, add_zero]
  smul_mem' c {p} hp a := by
    change evalMultilinear A (c • p) a = 0
    have hsmul : evalMultilinear A (c • p) a = c • evalMultilinear A p a :=
      (evalMultilinearLin A a).map_smul c p
    rw [hsmul, hp a, smul_zero]

/-- The `n`-th codimension `c_n(A)` of a `k`-algebra `A`. -/
noncomputable def codim (k A : Type*) [Field k] [Ring A] [Algebra k A] (n : ℕ) : ℕ :=
  Module.finrank k ((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k A n)

end Multilinear

section GoodPermutations

/-- A permutation `σ : Equiv.Perm (Fin n)` is `d`-bad if it has a strictly decreasing
subsequence of length `d`. -/
def IsBadPerm {n : ℕ} (d : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin d → Fin n, StrictMono f ∧ StrictAnti (σ ∘ f)

/-- A permutation `σ : Equiv.Perm (Fin n)` is `d`-good if it is not `d`-bad. -/
def IsGoodPerm {n : ℕ} (d : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ¬ IsBadPerm d σ

/-- The length of the longest decreasing subsequence of `σ` ending at `i : Fin n` (minus 1). -/
noncomputable def longestDecEnd {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  sSup { m : ℕ | ∃ f : Fin (m + 1) → Fin n, StrictMono f ∧ StrictAnti (σ ∘ f) ∧
    f ⟨m, Nat.lt_succ_self m⟩ = i }

theorem longestDecEnd_lt {n d : ℕ} {σ : Equiv.Perm (Fin n)} (hgood : IsGoodPerm d σ)
    (hd : 1 ≤ d) (i : Fin n) : longestDecEnd σ i < d - 1 := by
  let S : Set ℕ := { m : ℕ | ∃ f : Fin (m + 1) → Fin n, StrictMono f ∧ StrictAnti (σ ∘ f) ∧
    f ⟨m, Nat.lt_succ_self m⟩ = i }
  have h0 : 0 ∈ S := ⟨fun _ => i, fun _ _ h => absurd h (by omega),
    fun _ _ h => absurd h (by omega), rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨f, hf, _⟩ := hm
    have hle : m + 1 ≤ n := by
      have := Fintype.card_le_of_injective f hf.injective
      simpa using this
    omega
  by_contra hge
  push Not at hge
  have hmem : longestDecEnd σ i ∈ S := Nat.sSup_mem ⟨0, h0⟩ hbdd
  obtain ⟨f, hf_mono, hf_anti, _⟩ := hmem
  have hd_le : d ≤ longestDecEnd σ i + 1 := by omega
  let g : Fin d → Fin n := fun j => f ⟨j.1, Nat.lt_of_lt_of_le j.2 hd_le⟩
  apply hgood
  refine ⟨g, fun a b hab => hf_mono hab, fun a b hab => hf_anti hab⟩

theorem strictMono_of_longestDecEnd_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {i j : Fin n} (hij : i < j) (heq : longestDecEnd σ i = longestDecEnd σ j) :
    σ i < σ j := by
  by_contra hnot
  have hlt : σ j < σ i := lt_of_le_of_ne (not_lt.mp hnot) (fun h => ne_of_lt hij (σ.injective h.symm))
  let Si : Set ℕ := { m : ℕ | ∃ f : Fin (m + 1) → Fin n, StrictMono f ∧ StrictAnti (σ ∘ f) ∧
    f ⟨m, Nat.lt_succ_self m⟩ = i }
  let Sj : Set ℕ := { m : ℕ | ∃ f : Fin (m + 1) → Fin n, StrictMono f ∧ StrictAnti (σ ∘ f) ∧
    f ⟨m, Nat.lt_succ_self m⟩ = j }
  have h0 : 0 ∈ Si := ⟨fun _ => i, fun _ _ h => absurd h (by omega),
    fun _ _ h => absurd h (by omega), rfl⟩
  have hbdd : BddAbove Si := by
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨f, hf, _⟩ := hm
    have hle : m + 1 ≤ n := by
      have := Fintype.card_le_of_injective f hf.injective
      simpa using this
    omega
  obtain ⟨f, hf_mono, hf_anti, hf_last⟩ := Nat.sSup_mem ⟨0, h0⟩ hbdd
  set m := longestDecEnd σ i
  let f' : Fin (m + 2) → Fin n := fun k =>
    if hk : k.1 ≤ m then f ⟨k.1, Nat.lt_succ_of_le hk⟩ else j
  have hf'_mono : StrictMono f' := by
    intro a b hab
    by_cases ha : a.1 ≤ m <;> by_cases hb : b.1 ≤ m
    · simp only [f', ha, hb, ↓reduceDIte]
      exact hf_mono hab
    · simp only [f', ha, hb, ↓reduceDIte]
      have hle_i : f ⟨a.1, Nat.lt_succ_of_le ha⟩ ≤ i := by
        rw [← hf_last]
        exact hf_mono.monotone (Fin.mk_le_mk.mpr ha)
      exact lt_of_le_of_lt hle_i hij
    · omega
    · have : a.1 = m + 1 := by omega
      have : b.1 = m + 1 := by omega
      exact absurd (Fin.ext (by omega)) (ne_of_lt hab)
  have hf'_anti : StrictAnti (σ ∘ f') := by
    intro a b hab
    by_cases ha : a.1 ≤ m <;> by_cases hb : b.1 ≤ m
    · simp only [Function.comp_apply, f', ha, hb, ↓reduceDIte]
      exact hf_anti hab
    · simp only [Function.comp_apply, f', ha, hb, ↓reduceDIte]
      have hle_i : σ i ≤ σ (f ⟨a.1, Nat.lt_succ_of_le ha⟩) := by
        rw [← hf_last]
        exact hf_anti.antitone (Fin.mk_le_mk.mpr ha)
      exact lt_of_lt_of_le hlt hle_i
    · omega
    · have : a.1 = m + 1 := by omega
      have : b.1 = m + 1 := by omega
      exact absurd (Fin.ext (by omega)) (ne_of_lt hab)
  have hf'_last : f' ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = j := by
    simp [f']
  have hmem_j : m + 1 ∈ Sj := ⟨f', hf'_mono, hf'_anti, hf'_last⟩
  have hbdd_j : BddAbove Sj := by
    refine ⟨n, fun m' hm' => ?_⟩
    obtain ⟨g, hg, _⟩ := hm'
    have hle : m' + 1 ≤ n := by
      have := Fintype.card_le_of_injective g hg.injective
      simpa using this
    omega
  have hle_j : m + 1 ≤ longestDecEnd σ j := le_csSup hbdd_j hmem_j
  omega

/-- The number of `d`-good permutations in `Equiv.Perm (Fin n)` is at most `(d - 1) ^ (2 * n)`. -/
theorem card_goodPerm_le {n d : ℕ} (hd : 1 ≤ d)
    [DecidablePred (fun σ : Equiv.Perm (Fin n) => IsGoodPerm d σ)] :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsGoodPerm d σ)).card ≤
      (d - 1) ^ (2 * n) := by
  classical
  let Good := { σ : Equiv.Perm (Fin n) // IsGoodPerm d σ }
  let Pair := (Fin n → Fin (d - 1)) × (Fin n → Fin (d - 1))
  let enc : Good → Pair := fun ⟨σ, hgood⟩ =>
    (fun i => ⟨longestDecEnd σ i, longestDecEnd_lt hgood hd i⟩,
     fun v => ⟨longestDecEnd σ (σ.symm v), longestDecEnd_lt hgood hd (σ.symm v)⟩)
  have henc_inj : Function.Injective enc := by
    rintro ⟨σ₁, h1⟩ ⟨σ₂, h2⟩ heq
    have hdom : ∀ i : Fin n, longestDecEnd σ₁ i = longestDecEnd σ₂ i := fun i =>
      congrArg Fin.val (congrFun (congrArg Prod.fst heq) i)
    have hcod : ∀ v : Fin n, longestDecEnd σ₁ (σ₁.symm v) = longestDecEnd σ₂ (σ₂.symm v) :=
      fun v => congrArg Fin.val (congrFun (congrArg Prod.snd heq) v)
    suffices σ₁ = σ₂ from Subtype.ext this
    ext i
    have hsame : ∀ c : ℕ,
        Finset.univ.filter (fun j : Fin n => longestDecEnd σ₁ j = c) =
        Finset.univ.filter (fun j : Fin n => longestDecEnd σ₂ j = c) := by
      intro c; ext j; simp [hdom j]
    have himg : ∀ c : ℕ,
        (Finset.univ.filter (fun j : Fin n => longestDecEnd σ₁ j = c)).image σ₁ =
        (Finset.univ.filter (fun j : Fin n => longestDecEnd σ₂ j = c)).image σ₂ := by
      intro c; ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨σ₂.symm (σ₁ j), ?_, Equiv.apply_symm_apply σ₂ _⟩
        rw [← hcod (σ₁ j), Equiv.symm_apply_apply]
        exact hj
      · rintro ⟨j, hj, rfl⟩
        refine ⟨σ₁.symm (σ₂ j), ?_, Equiv.apply_symm_apply σ₁ _⟩
        rw [hcod (σ₂ j), Equiv.symm_apply_apply]
        exact hj
    -- Both σ₁ and σ₂ are order-isomorphisms from `A_c` to `B_c`, hence agree on `A_c`!
    set c := longestDecEnd σ₁ i
    have hi1 : i ∈ Finset.univ.filter (fun j : Fin n => longestDecEnd σ₁ j = c) := by
      simp [c]
    have hi2 : i ∈ Finset.univ.filter (fun j : Fin n => longestDecEnd σ₂ j = c) := by
      rw [← hsame c]; exact hi1
    have hstrict1 : ∀ j₁ ∈ Finset.univ.filter (fun j : Fin n => longestDecEnd σ₁ j = c),
        ∀ j₂ ∈ Finset.univ.filter (fun j : Fin n => longestDecEnd σ₁ j = c),
        j₁ < j₂ → σ₁ j₁ < σ₁ j₂ := by
      intro j₁ hj₁ j₂ hj₂ hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact strictMono_of_longestDecEnd_eq hlt (hj₁.trans hj₂.symm)
    have hstrict2 : ∀ j₁ ∈ Finset.univ.filter (fun j : Fin n => longestDecEnd σ₂ j = c),
        ∀ j₂ ∈ Finset.univ.filter (fun j : Fin n => longestDecEnd σ₂ j = c),
        j₁ < j₂ → σ₂ j₁ < σ₂ j₂ := by
      intro j₁ hj₁ j₂ hj₂ hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact strictMono_of_longestDecEnd_eq hlt (hj₁.trans hj₂.symm)
    -- Two strictly monotone maps from the same finite set onto the same image are equal!
    let A := Finset.univ.filter (fun j : Fin n => longestDecEnd σ₁ j = c)
    have hlt_count : ∀ j ∈ A,
        (A.filter (fun x => x < j)).card =
        ((A.image σ₁).filter (fun v => v < σ₁ j)).card := by
      intro j hj
      refine Finset.card_bij (fun x _ => σ₁ x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_image_of_mem σ₁ hx.1, hstrict1 x hx.1 j hj hx.2⟩
      · intro x₁ _ x₂ _ h; exact σ₁.injective h
      · intro v hv
        rw [Finset.mem_filter, Finset.mem_image] at hv
        obtain ⟨⟨x, hxA, rfl⟩, hvlt⟩ := hv
        refine ⟨x, Finset.mem_filter.mpr ⟨hxA, ?_⟩, rfl⟩
        rcases lt_trichotomy x j with hlt | rfl | hgt
        · exact hlt
        · exact absurd hvlt (lt_irrefl _)
        · exact absurd (lt_trans hvlt (hstrict1 j hj x hxA hgt)) (lt_irrefl _)
    have hlt_count2 : ∀ j ∈ A,
        (A.filter (fun x => x < j)).card =
        ((A.image σ₁).filter (fun v => v < σ₂ j)).card := by
      intro j hj
      have hj2 : j ∈ Finset.univ.filter (fun j : Fin n => longestDecEnd σ₂ j = c) := by
        rw [← hsame c]; exact hj
      rw [himg c]
      refine Finset.card_bij (fun x _ => σ₂ x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        have hx2 : x ∈ Finset.univ.filter (fun j : Fin n => longestDecEnd σ₂ j = c) := by
          rw [← hsame c]; exact hx.1
        exact ⟨Finset.mem_image_of_mem σ₂ hx2, hstrict2 x hx2 j hj2 hx.2⟩
      · intro x₁ _ x₂ _ h; exact σ₂.injective h
      · intro v hv
        rw [Finset.mem_filter, Finset.mem_image] at hv
        obtain ⟨⟨x, hxA2, rfl⟩, hvlt⟩ := hv
        have hxA : x ∈ A := by dsimp [A]; rw [hsame c]; exact hxA2
        refine ⟨x, Finset.mem_filter.mpr ⟨hxA, ?_⟩, rfl⟩
        rcases lt_trichotomy x j with hlt | rfl | hgt
        · exact hlt
        · exact absurd hvlt (lt_irrefl _)
        · exact absurd (lt_trans hvlt (hstrict2 j hj2 x hxA2 hgt)) (lt_irrefl _)
    have hcnt_eq : ((A.image σ₁).filter (fun v => v < σ₁ i)).card =
        ((A.image σ₁).filter (fun v => v < σ₂ i)).card :=
      (hlt_count i hi1).symm.trans (hlt_count2 i hi1)
    have hmem1 : σ₁ i ∈ A.image σ₁ := Finset.mem_image_of_mem σ₁ hi1
    have hmem2 : σ₂ i ∈ A.image σ₁ := by rw [himg c]; exact Finset.mem_image_of_mem σ₂ hi2
    rcases lt_trichotomy (σ₁ i) (σ₂ i) with hlt | heq | hgt
    · have hsub : (A.image σ₁).filter (fun v => v < σ₁ i) ⊂
          (A.image σ₁).filter (fun v => v < σ₂ i) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun v hv => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, lt_trans hv.2 hlt⟩
        · have hmem_lt : σ₁ i ∈ (A.image σ₁).filter (fun v => v < σ₂ i) :=
            Finset.mem_filter.mpr ⟨hmem1, hlt⟩
          rw [← heq, Finset.mem_filter] at hmem_lt
          exact lt_irrefl _ hmem_lt.2
      exact absurd (Finset.card_lt_card hsub) (by omega)
    · exact congrArg Fin.val heq
    · have hsub : (A.image σ₁).filter (fun v => v < σ₂ i) ⊂
          (A.image σ₁).filter (fun v => v < σ₁ i) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun v hv => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, lt_trans hv.2 hgt⟩
        · have hmem_lt : σ₂ i ∈ (A.image σ₁).filter (fun v => v < σ₁ i) :=
            Finset.mem_filter.mpr ⟨hmem2, hgt⟩
          rw [← heq, Finset.mem_filter] at hmem_lt
          exact lt_irrefl _ hmem_lt.2
      exact absurd (Finset.card_lt_card hsub) (by omega)
  have hle : Fintype.card Good ≤ Fintype.card Pair := Fintype.card_le_of_injective enc henc_inj
  have hcard_good : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsGoodPerm d σ)).card =
      Fintype.card Good := (Fintype.card_subtype _).symm
  have hcard_pair : Fintype.card Pair = (d - 1) ^ (2 * n) := by
    simp only [Pair, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_add, two_mul]
  rw [hcard_good, ← hcard_pair]
  exact hle

end GoodPermutations

section LexReduction

/-- Lexicographic order on `Equiv.Perm (Fin n)`. -/
def lexLt {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → σ₁ j = σ₂ j) ∧ σ₁ i < σ₂ i

theorem lexLt_wf {n : ℕ} : WellFounded (lexLt (n := n)) := by
  have : IsTrans (Equiv.Perm (Fin n)) lexLt :=
    ⟨fun σ₁ σ₂ σ₃ ⟨i, hi1, hi2⟩ ⟨j, hj1, hj2⟩ => by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact ⟨i, fun k hk => (hi1 k hk).trans (hj1 k (hk.trans hij)),
          by rw [← hj1 i hij]; exact hi2⟩
      · exact ⟨i, fun k hk => (hi1 k hk).trans (hj1 k hk), hi2.trans hj2⟩
      · exact ⟨j, fun k hk => (hi1 k (hk.trans hji)).trans (hj1 k hk),
          by rw [hi1 j hji]; exact hj2⟩⟩
  have : Std.Irrefl (lexLt (n := n)) :=
    ⟨fun σ ⟨i, _, hi⟩ => lt_irrefl _ hi⟩
  exact Finite.wellFounded_of_trans_of_irrefl lexLt

theorem finProd_eq_list_prod {A : Type*} [Ring A] :
    ∀ {n : ℕ} (g : Fin n → A), finProd g = (List.ofFn g).prod
  | 0, g => by simp
  | _ + 1, g => by simp [List.ofFn_succ, finProd_eq_list_prod]

theorem list_perm_flatten_of_perm {α : Type*} {l₁ l₂ : List (List α)} (h : l₁.Perm l₂) :
    l₁.flatten.Perm l₂.flatten := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact ih.append_left x
  | swap x y l =>
    simp only [List.flatten_cons]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ (List.perm_append_comm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Given `d ≥ 1` and a strictly increasing sequence `f : Fin d → Fin n`, `blockList f r`
is the `r`-th contiguous block of indices in `Fin n` starting at `f r`. -/
def blockList {n d : ℕ} (f : Fin d → Fin n) (r : Fin d) : List (Fin n) :=
  let bStart := (f r).1
  let bEnd := if hr : r.1 + 1 < d then (f ⟨r.1 + 1, hr⟩).1 else n
  ((List.finRange n).take bEnd).drop bStart

theorem blockList_prefix_flatten {n d : ℕ} (hd : 1 ≤ d) (f : Fin d → Fin n) (hf : StrictMono f) :
    ∀ (m : ℕ) (hm : m ≤ d),
      (List.finRange n).take (f ⟨0, hd⟩).1 ++
        (List.ofFn (fun r : Fin m => blockList f ⟨r.1, Nat.lt_of_lt_of_le r.2 hm⟩)).flatten =
      (List.finRange n).take (if hm' : m < d then (f ⟨m, hm'⟩).1 else n) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [List.ofFn_zero, List.flatten_nil, List.append_nil]
    split_ifs
    · rfl
    · omega
  | succ m ih =>
    intro hm
    have hm_lt : m < d := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
    have ih' := ih (Nat.le_of_lt hm_lt)
    rw [List.ofFn_succ_last, List.flatten_concat, ← List.append_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih']
    simp only [hm_lt, ↓reduceDIte]
    dsimp [blockList]
    have hle1 : (f ⟨m, hm_lt⟩).1 ≤
        (if hr : m + 1 < d then (f ⟨m + 1, hr⟩).1 else n) := by
      split_ifs with hr
      · exact Nat.le_of_lt (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))
      · exact Nat.le_of_lt (f ⟨m, hm_lt⟩).2
    have htake_eq : (List.finRange n).take (f ⟨m, hm_lt⟩).1 =
        ((List.finRange n).take (if hr : m + 1 < d then (f ⟨m + 1, hr⟩).1 else n)).take
          (f ⟨m, hm_lt⟩).1 := by
      rw [List.take_take, Nat.min_eq_left hle1]
    rw [htake_eq, List.take_append_drop]

theorem blockList_nonempty {n d : ℕ} (f : Fin d → Fin n) (hf : StrictMono f) (r : Fin d) :
    blockList f r ≠ [] := by
  dsimp [blockList]
  intro h
  have hlen : (((List.finRange n).take (if hr : r.1 + 1 < d then (f ⟨r.1 + 1, hr⟩).1 else n)).drop
      (f r).1).length = 0 := by rw [h]; rfl
  rw [List.length_drop, List.length_take, List.length_finRange] at hlen
  have hlt : (f r).1 < (if hr : r.1 + 1 < d then (f ⟨r.1 + 1, hr⟩).1 else n) := by
    split_ifs with hr
    · exact hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
    · exact (f r).2
  have hle_n : (if hr : r.1 + 1 < d then (f ⟨r.1 + 1, hr⟩).1 else n) ≤ n := by
    split_ifs with hr
    · exact Nat.le_of_lt (f ⟨r.1 + 1, hr⟩).2
    · exact le_refl n
  omega

theorem blockList_head {n d : ℕ} (f : Fin d → Fin n) (hf : StrictMono f) (r : Fin d) :
    (blockList f r).head (blockList_nonempty f hf r) = f r := by
  rw [List.head_eq_getElem_zero (blockList_nonempty f hf r)]
  simp only [blockList, List.getElem_drop, List.getElem_take, List.getElem_finRange]
  ext; simp

theorem list_ofFn_perm_perm {d : ℕ} {α : Type*} (g : Fin d → α) (τ : Equiv.Perm (Fin d)) :
    (List.ofFn (fun r : Fin d => g (τ r))).Perm (List.ofFn g) := by
  have h1 : ∀ h : Fin d → α, List.ofFn h = (List.finRange d).map h := by
    intro h
    apply List.ext_getElem <;> simp
  rw [h1, h1]
  have hτ : ((List.finRange d).map τ).Perm (List.finRange d) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange d).map τ.injective) (List.nodup_finRange d)]
    intro r
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨τ⁻¹ r, by simp⟩⟩
  simpa [List.map_map, Function.comp_def] using hτ.map g

theorem permuteBlocks_list_perm {n d : ℕ} (hd : 1 ≤ d) (f : Fin d → Fin n) (hf : StrictMono f)
    (τ : Equiv.Perm (Fin d)) :
    ((List.finRange n).take (f ⟨0, hd⟩).1 ++
      (List.ofFn (fun r : Fin d => blockList f (τ r))).flatten).Perm (List.finRange n) := by
  have hflat := list_perm_flatten_of_perm (list_ofFn_perm_perm (blockList f) τ)
  have hL1 := blockList_prefix_flatten hd f hf d (le_refl d)
  simp only [lt_irrefl, ↓reduceDIte] at hL1
  have htake : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le (by simp)]
  rw [htake] at hL1
  exact (hflat.append_left _).trans (by rw [hL1])

/-- Auxiliary permutation of `Fin n` that permutes the `d` blocks of `Fin n` according to `τ`. -/
noncomputable def permuteBlocksPi {n d : ℕ} (hd : 1 ≤ d) (f : Fin d → Fin n) (hf : StrictMono f)
    (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin n) :=
  let u0 := (List.finRange n).take (f ⟨0, hd⟩).1
  let L_τ := u0 ++ (List.ofFn (fun r : Fin d => blockList f (τ r))).flatten
  have hperm_L : L_τ.Perm (List.finRange n) := permuteBlocks_list_perm hd f hf τ
  have hlen : L_τ.length = n := by
    rw [hperm_L.length_eq, List.length_finRange]
  have hnodup : L_τ.Nodup := hperm_L.nodup_iff.mpr (List.nodup_finRange n)
  have hinj : Function.Injective (fun i : Fin n => L_τ[i.1]'(by omega)) := by
    intro i j hij
    exact Fin.ext (hnodup.getElem_inj_iff.mp hij)
  Equiv.ofBijective (fun i : Fin n => L_τ[i.1]'(by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

/-- Given `σ : Perm (Fin n)`, `f : Fin d → Fin n` (`StrictMono`), and `τ : Perm (Fin d)`,
`permuteBlocks hd f hf σ τ` permutes the `d` blocks of `σ` according to `τ`. -/
noncomputable def permuteBlocks {n d : ℕ} (hd : 1 ≤ d) (f : Fin d → Fin n) (hf : StrictMono f)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin n) :=
  σ * permuteBlocksPi hd f hf τ

theorem permuteBlocks_one {n d : ℕ} (hd : 1 ≤ d) (f : Fin d → Fin n) (hf : StrictMono f)
    (σ : Equiv.Perm (Fin n)) : permuteBlocks hd f hf σ 1 = σ := by
  suffices h : permuteBlocksPi hd f hf 1 = 1 by rw [permuteBlocks, h, mul_one]
  ext i
  simp only [permuteBlocksPi, Equiv.ofBijective_apply, Equiv.Perm.coe_one, id_eq]
  have hL1 : (List.finRange n).take (f ⟨0, hd⟩).1 ++
      (List.ofFn (fun r : Fin d => blockList f r)).flatten = List.finRange n := by
    have h := blockList_prefix_flatten hd f hf d (le_refl d)
    simp only [lt_irrefl, ↓reduceDIte] at h
    have htake : (List.finRange n).take n = List.finRange n := by
      rw [List.take_of_length_le (by simp)]
    rwa [htake] at h
  simp_rw [hL1]
  simp

theorem finProd_permuteBlocks {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {n d : ℕ} (hd : 1 ≤ d) (f : Fin d → Fin n) (hf : StrictMono f)
    (σ : Equiv.Perm (Fin n)) (a : Fin n → A) :
    ∃ (u0_val : A) (v : Fin d → A), ∀ τ : Equiv.Perm (Fin d),
      finProd (fun i => a (permuteBlocks hd f hf σ τ i)) =
        u0_val * finProd (fun r => v (τ r)) := by
  let u0 := (List.finRange n).take (f ⟨0, hd⟩).1
  refine ⟨(u0.map (fun j => a (σ j))).prod,
    fun r => ((blockList f r).map (fun j => a (σ j))).prod, fun τ => ?_⟩
  rw [finProd_eq_list_prod]
  let L_τ := u0 ++ (List.ofFn (fun r : Fin d => blockList f (τ r))).flatten
  have hL_eq : List.ofFn (fun i : Fin n => a (permuteBlocks hd f hf σ τ i)) =
      L_τ.map (fun j => a (σ j)) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map]
      rw [(permuteBlocks_list_perm hd f hf τ).length_eq, List.length_finRange]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_map]
      rfl
  rw [hL_eq, List.map_append, List.prod_append, List.map_flatten, List.prod_flatten,
    List.map_ofFn, finProd_eq_list_prod, List.map_ofFn]
  rfl

theorem permuteBlocks_lexLt {n d : ℕ} (hd : 1 ≤ d) (f : Fin d → Fin n) (hf : StrictMono f)
    (σ : Equiv.Perm (Fin n)) (hanti : StrictAnti (fun r => σ (f r)))
    {τ : Equiv.Perm (Fin d)} (hτ : τ ≠ 1) :
    lexLt (permuteBlocks hd f hf σ τ) σ := by
  let S : Finset (Fin d) := Finset.univ.filter (fun r => τ r ≠ r)
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hτ
    apply Equiv.ext
    intro r
    by_contra hr
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
    rw [h] at hrS
    exact Finset.notMem_empty r hrS
  let r0 := S.min' hS
  have hr0_mem : r0 ∈ S := Finset.min'_mem S hS
  have hr0_ne : τ r0 ≠ r0 := (Finset.mem_filter.mp hr0_mem).2
  have hfix : ∀ r : Fin d, r < r0 → τ r = r := by
    intro r hr
    by_contra hne
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
    exact not_lt_of_ge (Finset.min'_le S r hrS) hr
  have hr0_lt : r0 < τ r0 := by
    rcases lt_trichotomy r0 (τ r0) with h | h | h
    · exact h
    · exact absurd h.symm hr0_ne
    · have hmem : τ r0 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun heq => hr0_ne (τ.injective heq)⟩
      exact absurd h (not_lt_of_ge (Finset.min'_le S (τ r0) hmem))
  let u0 := (List.finRange n).take (f ⟨0, hd⟩).1
  let B := List.ofFn (fun r : Fin d => blockList f (τ r))
  let L_τ := u0 ++ B.flatten
  have hB_split : B = B.take r0.1 ++ (blockList f (τ r0) :: B.drop (r0.1 + 1)) := by
    have hlenB : r0.1 < B.length := by simp [B]
    conv_lhs => rw [← List.take_append_drop r0.1 B]
    congr 1
    rw [List.drop_eq_getElem_cons hlenB]
    simp [B]
  let P := u0 ++ (B.take r0.1).flatten
  have hP_eq : P = (List.finRange n).take (f r0).1 := by
    have htake : B.take r0.1 =
        List.ofFn (fun r : Fin r0.1 => blockList f ⟨r.1, Nat.lt_trans r.2 r0.2⟩) := by
      apply List.ext_getElem
      · simp [B, Nat.le_of_lt r0.2]
      · intro i hi1 hi2
        simp only [List.getElem_take, List.getElem_ofFn, B]
        have hi_lt : (⟨i, Nat.lt_trans (by simpa [B] using hi1) r0.2⟩ : Fin d) < r0 := by
          simp only [Fin.lt_def]
          simpa [B] using hi1
        rw [hfix _ hi_lt]
    have hpref := blockList_prefix_flatten hd f hf r0.1 (Nat.le_of_lt r0.2)
    simp only [r0.2, ↓reduceDIte] at hpref
    dsimp [P]
    rw [htake]
    simpa [u0] using hpref
  have hL_split : L_τ = P ++ (blockList f (τ r0) ++ (B.drop (r0.1 + 1)).flatten) := by
    dsimp [L_τ, P]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [hB_split, List.flatten_append, List.flatten_cons]
  have hP_len : P.length = (f r0).1 := by
    rw [hP_eq, List.length_take, List.length_finRange]
    exact Nat.min_eq_left (Nat.le_of_lt (f r0).2)
  have hperm_apply : ∀ i : Fin n, permuteBlocks hd f hf σ τ i =
      σ (L_τ[i.1]'(by
        rw [(permuteBlocks_list_perm hd f hf τ).length_eq, List.length_finRange]
        exact i.2)) := fun i => rfl
  refine ⟨f r0, ?_, ?_⟩
  · intro i hi
    rw [hperm_apply]
    have hiP : i.1 < P.length := by rw [hP_len]; exact hi
    have hget : L_τ[i.1]'(by
        rw [(permuteBlocks_list_perm hd f hf τ).length_eq, List.length_finRange]
        exact i.2) = i := by
      simp only [hL_split]
      rw [List.getElem_append_left hiP]
      simp only [hP_eq, List.getElem_take, List.getElem_finRange]
      exact Fin.eta i i.2
    rw [hget]
  · rw [hperm_apply]
    have hget_r0 : L_τ[(f r0).1]'(by
        rw [(permuteBlocks_list_perm hd f hf τ).length_eq, List.length_finRange]
        exact (f r0).2) = f (τ r0) := by
      simp only [hL_split]
      have hge : P.length ≤ (f r0).1 := hP_len.le
      rw [List.getElem_append_right hge]
      simp only [hP_len, Nat.sub_self]
      have hne := blockList_nonempty f hf (τ r0)
      have hpos : 0 < (blockList f (τ r0)).length := List.length_pos_of_ne_nil hne
      rw [List.getElem_append_left hpos, ← List.head_eq_getElem_zero hne, blockList_head f hf (τ r0)]
    rw [hget_r0]
    exact hanti hr0_lt

theorem span_goodPerm_sup_ideal {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {n d : ℕ} (hd : 1 ≤ d) (hpi : IsPIAlgebraOfDeg k A d) (σ : Equiv.Perm (Fin n)) :
    Pi.single σ (1 : k) ∈
      Submodule.span k (Set.image (fun γ : Equiv.Perm (Fin n) => Pi.single γ (1 : k))
        {γ | IsGoodPerm d γ}) ⊔ multilinearIdeal k A n := by
  induction σ using (lexLt_wf (n := n)).induction with
  | h σ ih =>
    by_cases hgood : IsGoodPerm d σ
    · apply Submodule.mem_sup_left
      exact Submodule.subset_span ⟨σ, hgood, rfl⟩
    · have hbad : IsBadPerm d σ := by simpa [IsGoodPerm] using hgood
      rcases hbad with ⟨f, hf, hanti⟩
      rcases hpi with ⟨p, hp_ne, hp_id⟩
      have hex_tau : ∃ τ₀ : Equiv.Perm (Fin d), p τ₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hp_ne (funext h)
      rcases hex_tau with ⟨τ₀, hτ₀⟩
      let p' : Equiv.Perm (Fin d) → k := fun τ => (p τ₀)⁻¹ * p (τ₀ * τ)
      have hp'_one : p' 1 = 1 := by simp [p', inv_mul_cancel₀ hτ₀]
      have hp'_id : IsMultilinearIdentity A p' := by
        intro b
        have hb := hp_id (fun j => b (τ₀⁻¹ j))
        have hperm_sum : ∑ τ : Equiv.Perm (Fin d), p' τ • finProd (fun r => b (τ r)) =
            (p τ₀)⁻¹ • ∑ τ : Equiv.Perm (Fin d), p (τ₀ * τ) • finProd (fun r => b (τ r)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp [p', smul_smul]
        rw [evalMultilinear, hperm_sum]
        have hreindex : ∑ τ : Equiv.Perm (Fin d), p (τ₀ * τ) • finProd (fun r => b (τ r)) =
            evalMultilinear A p (fun j => b (τ₀⁻¹ j)) := by
          rw [evalMultilinear]
          refine Fintype.sum_equiv (Equiv.mulLeft τ₀) _ _ fun τ => ?_
          change p (τ₀ * τ) • finProd (fun r => b (τ r)) =
            p (τ₀ * τ) • finProd (fun r => b (τ₀⁻¹ ((τ₀ * τ) r)))
          simp [Equiv.Perm.coe_mul]
        rw [hreindex, hb, smul_zero]
      -- Construct `q : Perm (Fin n) → k` supported on `{permuteBlocks σ τ | τ}`
      let q : Equiv.Perm (Fin n) → k := fun γ =>
        ∑ τ : Equiv.Perm (Fin d), if permuteBlocks hd f hf σ τ = γ then p' τ else 0
      have hq_mem : q ∈ multilinearIdeal k A n := by
        intro a
        rw [evalMultilinear]
        have hsum_q : ∑ γ : Equiv.Perm (Fin n), q γ • finProd (fun i => a (γ i)) =
            ∑ τ : Equiv.Perm (Fin d), p' τ • finProd (fun i => a (permuteBlocks hd f hf σ τ i)) := by
          simp only [q, Finset.sum_smul, ite_smul, zero_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.sum_ite_eq]
          simp
        rw [hsum_q]
        rcases finProd_permuteBlocks (k := k) hd f hf σ a with ⟨u0_val, v, hv⟩
        simp_rw [hv, ← mul_smul_comm]
        rw [← Finset.mul_sum]
        have h_eval : ∑ τ : Equiv.Perm (Fin d), p' τ • finProd (fun r => v (τ r)) =
            evalMultilinear A p' v := rfl
        rw [h_eval, hp'_id v, mul_zero]
      have hq_eq : q = Pi.single σ (1 : k) +
          ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
            p' τ • Pi.single (permuteBlocks hd f hf σ τ) (1 : k) := by
        ext γ
        simp only [q, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin d)))]
        rw [permuteBlocks_one, hp'_one]
        congr 1
        · by_cases h : σ = γ
          · simp [h]
          · simp [h, Ne.symm h]
        · refine Finset.sum_congr rfl fun τ _ => ?_
          by_cases h : permuteBlocks hd f hf σ τ = γ
          · simp [h]
          · simp [h, Ne.symm h]
      have hsum_mem : (∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
          p' τ • Pi.single (permuteBlocks hd f hf σ τ) (1 : k)) ∈
          Submodule.span k (Set.image (fun γ : Equiv.Perm (Fin n) => Pi.single γ (1 : k))
            {γ | IsGoodPerm d γ}) ⊔ multilinearIdeal k A n := by
        apply Submodule.sum_mem
        intro τ hτ
        apply Submodule.smul_mem
        apply ih
        exact permuteBlocks_lexLt hd f hf σ hanti (Finset.mem_erase.mp hτ).1
      have hq_sup : q ∈ Submodule.span k (Set.image (fun γ : Equiv.Perm (Fin n) => Pi.single γ (1 : k))
          {γ | IsGoodPerm d γ}) ⊔ multilinearIdeal k A n :=
        Submodule.mem_sup_right hq_mem
      have hdiff : Pi.single σ (1 : k) = q -
          ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
            p' τ • Pi.single (permuteBlocks hd f hf σ τ) (1 : k) := by
        rw [hq_eq, add_sub_cancel_right]
      rw [hdiff]
      exact Submodule.sub_mem _ hq_sup hsum_mem

/-- **Exponential codimension bound**: if `A` satisfies a nonzero multilinear identity of degree
`d ≥ 1`, then `codim k A n ≤ (d - 1) ^ (2 * n)` for all `n`. -/
theorem codim_le_pow {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {d : ℕ} (hd : 1 ≤ d) (hpi : IsPIAlgebraOfDeg k A d) (n : ℕ) :
    codim k A n ≤ (d - 1) ^ (2 * n) := by
  classical
  let S := Finset.univ.filter (IsGoodPerm d (n := n))
  let W := Submodule.span k (Set.image (fun γ : Equiv.Perm (Fin n) => Pi.single γ (1 : k))
    {γ | IsGoodPerm d γ})
  have htop : W ⊔ multilinearIdeal k A n = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hp : p = ∑ σ : Equiv.Perm (Fin n), p σ • Pi.single σ (1 : k) := by
      ext γ
      simp [Pi.single_apply]
    rw [hp]
    exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (span_goodPerm_sup_ideal hd hpi σ)
  let Q := (Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k A n
  let mkQ := Submodule.mkQ (multilinearIdeal k A n)
  have hW_mem : ∀ w ∈ W, mkQ w ∈ Submodule.span k (Set.range (fun γ : S => mkQ (Pi.single γ.1 (1 : k)))) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨γ, hγ, rfl⟩
      apply Submodule.subset_span
      exact ⟨⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hγ⟩⟩, rfl⟩
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx
  have hspanQ : Submodule.span k (Set.range (fun γ : S => mkQ (Pi.single γ.1 (1 : k)))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rcases Submodule.mkQ_surjective (multilinearIdeal k A n) x with ⟨p, rfl⟩
    have hp : p ∈ W ⊔ multilinearIdeal k A n := by rw [htop]; trivial
    rcases Submodule.mem_sup.mp hp with ⟨w, hw, m, hm, rfl⟩
    have hm_zero : mkQ m = 0 := (Submodule.Quotient.mk_eq_zero (multilinearIdeal k A n)).mpr hm
    rw [map_add, hm_zero, add_zero]
    exact hW_mem w hw
  have hfin : Module.finrank k Q ≤ Fintype.card S := by
    calc Module.finrank k Q
        = Module.finrank k (Submodule.span k (Set.range (fun γ : S => mkQ (Pi.single γ.1 (1 : k))))) := by
          rw [hspanQ, finrank_top]
      _ ≤ (Set.range (fun γ : S => mkQ (Pi.single γ.1 (1 : k)))).toFinset.card :=
          finrank_span_le_card _
      _ ≤ Fintype.card S := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans (by simp)
  calc codim k A n
      = Module.finrank k Q := rfl
    _ ≤ Fintype.card S := hfin
    _ = S.card := Fintype.card_coe S
    _ ≤ (d - 1) ^ (2 * n) := card_goodPerm_le (n := n) (d := d) hd

end LexReduction

section Regev

open scoped TensorProduct

theorem exists_pow_lt_factorial (M : ℕ) : ∃ n : ℕ, M ^ n < Nat.factorial n := by
  by_cases hM : M = 0
  · exact ⟨1, by simp [hM]⟩
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
  have hstep : ∀ t : ℕ, 2 ^ t * M ^ t * Nat.factorial (2 * M) ≤ Nat.factorial (2 * M + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_succ, ← Nat.add_assoc, Nat.factorial_succ]
      calc 2 ^ t * 2 * (M ^ t * M) * Nat.factorial (2 * M)
          = (2 * M) * (2 ^ t * M ^ t * Nat.factorial (2 * M)) := by ring
        _ ≤ (2 * M + t + 1) * Nat.factorial (2 * M + t) :=
          Nat.mul_le_mul (by omega) ih
  let t := M ^ (2 * M) + 1
  refine ⟨2 * M + t, ?_⟩
  have hlt : M ^ (2 * M) < 2 ^ t := by
    calc M ^ (2 * M) < M ^ (2 * M) + 1 := Nat.lt_succ_self _
      _ < 2 ^ (M ^ (2 * M) + 1) := Nat.lt_two_pow_self
  calc M ^ (2 * M + t)
      = M ^ (2 * M) * M ^ t := pow_add M (2 * M) t
    _ < 2 ^ t * M ^ t := Nat.mul_lt_mul_of_pos_right hlt (pow_pos hM_pos t)
    _ ≤ 2 ^ t * M ^ t * Nat.factorial (2 * M) :=
      Nat.le_mul_of_pos_right _ (Nat.factorial_pos (2 * M))
    _ ≤ Nat.factorial (2 * M + t) := hstep t

/-- Linear map embedding the `n`-th multilinear space into the tensor product of the
multilinear quotients of `A` and `B`. -/
noncomputable def tensorEmbedding (k A B : Type*) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (n : ℕ) :
    (Equiv.Perm (Fin n) → k) →ₗ[k]
      ((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k A n) ⊗[k]
      ((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k B n) where
  toFun p := ∑ σ : Equiv.Perm (Fin n),
    p σ • (Submodule.mkQ (multilinearIdeal k A n) (Pi.single σ 1) ⊗ₜ[k]
           Submodule.mkQ (multilinearIdeal k B n) (Pi.single σ 1))
  map_add' p q := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem evalMultilinear_tensor_pure {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] {n : ℕ} (p : Equiv.Perm (Fin n) → k)
    (a : Fin n → A) (b : Fin n → B) :
    evalMultilinear (A ⊗[k] B) p (fun i => a i ⊗ₜ[k] b i) =
      TensorProduct.map
        (Submodule.liftQ (multilinearIdeal k A n) (evalMultilinearLin (k := k) (A := A) a)
          (fun q h => LinearMap.mem_ker.mpr (by
            change IsMultilinearIdentity A q at h
            change evalMultilinear A q a = 0
            exact h a)))
        (Submodule.liftQ (multilinearIdeal k B n) (evalMultilinearLin (k := k) (A := B) b)
          (fun q h => LinearMap.mem_ker.mpr (by
            change IsMultilinearIdentity B q at h
            change evalMultilinear B q b = 0
            exact h b)))
        (tensorEmbedding k A B n p) := by
  have hsum : tensorEmbedding k A B n p = ∑ σ : Equiv.Perm (Fin n),
      p σ • (Submodule.mkQ (multilinearIdeal k A n) (Pi.single σ 1) ⊗ₜ[k]
             Submodule.mkQ (multilinearIdeal k B n) (Pi.single σ 1)) := rfl
  rw [hsum, map_sum]
  rw [evalMultilinear]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, TensorProduct.map_tmul]
  have hA : evalMultilinear A (Pi.single σ (1 : k)) a = finProd (fun i => a (σ i)) := by
    rw [evalMultilinear]
    rw [Finset.sum_eq_single σ]
    · simp
    · intro γ _ hγ
      simp [Pi.single_eq_of_ne hγ]
    · intro h
      exact absurd (Finset.mem_univ σ) h
  have hB : evalMultilinear B (Pi.single σ (1 : k)) b = finProd (fun i => b (σ i)) := by
    rw [evalMultilinear]
    rw [Finset.sum_eq_single σ]
    · simp
    · intro γ _ hγ
      simp [Pi.single_eq_of_ne hγ]
    · intro h
      exact absurd (Finset.mem_univ σ) h
  change p σ • finProd (fun i => a (σ i) ⊗ₜ[k] b (σ i)) =
    p σ • (evalMultilinear A (Pi.single σ (1 : k)) a ⊗ₜ[k] evalMultilinear B (Pi.single σ (1 : k)) b)
  rw [hA, hB, finProd_tmul]

theorem evalMultilinear_tensor_eq_zero_of_pure {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] {n : ℕ} (p : Equiv.Perm (Fin n) → k)
    (hp : ∀ (a : Fin n → A) (b : Fin n → B),
      evalMultilinear (A ⊗[k] B) p (fun i => a i ⊗ₜ[k] b i) = 0) :
    IsMultilinearIdentity (A ⊗[k] B) p := by
  have hstep : ∀ (m : ℕ) (x : Fin n → A ⊗[k] B),
      (∀ i : Fin n, m ≤ i.1 → ∃ a b, x i = a ⊗ₜ[k] b) →
      evalMultilinear (A ⊗[k] B) p x = 0 := by
    intro m
    induction m with
    | zero =>
      intro x hx
      choose a b hab using fun i => hx i (Nat.zero_le i.1)
      have hx_eq : x = fun i => a i ⊗ₜ[k] b i := funext hab
      rw [hx_eq]
      exact hp a b
    | succ m ih =>
      intro x hx
      by_cases hm : m < n
      · let j : Fin n := ⟨m, hm⟩
        have hrec : ∀ z : A ⊗[k] B,
            evalMultilinear (A ⊗[k] B) p (Function.update x j z) = 0 := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a b =>
            apply ih
            intro i hi
            by_cases hij : i = j
            · subst hij
              exact ⟨a, b, by simp⟩
            · rw [Function.update_of_ne hij]
              have hi_ne : i.1 ≠ m := fun h => hij (Fin.ext h)
              exact hx i (by omega)
          | add u v ihu ihv =>
            have hadd : evalMultilinear (A ⊗[k] B) p (Function.update x j (u + v)) =
                evalMultilinear (A ⊗[k] B) p (Function.update x j u) +
                evalMultilinear (A ⊗[k] B) p (Function.update x j v) := by
              simp only [evalMultilinear]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun σ _ => ?_
              have hfun : ∀ w : A ⊗[k] B,
                  (fun i => Function.update x j w (σ i)) =
                  Function.update (fun i => x (σ i)) (σ⁻¹ j) w := by
                intro w
                funext i
                by_cases h : i = σ⁻¹ j
                · subst h; simp
                · have hσ : σ i ≠ j := fun heq => h (by simp [← heq])
                  change Function.update x j w (σ i) =
                    Function.update (fun i => x (σ i)) (σ⁻¹ j) w i
                  rw [Function.update_of_ne hσ, Function.update_of_ne h]
              rw [hfun (u + v), hfun u, hfun v, finProd_update_add, smul_add]
            rw [hadd, ihu, ihv, add_zero]
        have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
        rw [← hupd]
        exact hrec (x j)
      · exact ih x fun i hi => hx i (by omega)
  intro x
  exact hstep n x fun i hi => absurd hi (not_le_of_gt i.2)

/-- **Regev's theorem**: if `A` and `B` are PI-algebras over a field `k`, then their tensor
product `A ⊗[k] B` is also a PI-algebra. -/
theorem regev_tensor_pi (k A B : Type*) [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {dA dB : ℕ} (hA : IsPIAlgebraOfDeg k A dA) (hB : IsPIAlgebraOfDeg k B dB) :
    ∃ n : ℕ, IsPIAlgebraOfDeg k (A ⊗[k] B) n := by
  by_cases hdA : dA = 0
  · subst hdA
    rcases hA with ⟨p, hp_ne, hp_id⟩
    have hp1 : p 1 ≠ 0 := by
      intro h
      apply hp_ne
      ext σ
      rw [Subsingleton.elim σ 1, h, Pi.zero_apply]
    have h1A : (1 : A) = 0 := by
      have h0 := hp_id Fin.elim0
      rw [evalMultilinear, Fintype.sum_subsingleton _ 1] at h0
      simp only [finProd.eq_1, Algebra.smul_def, mul_one] at h0
      have hmul := congr_arg (algebraMap k A (p 1)⁻¹ * ·) h0
      rw [← map_mul, inv_mul_cancel₀ hp1, map_one, mul_zero] at hmul
      exact hmul
    refine ⟨0, fun _ => 1, ?_, fun x => ?_⟩
    · intro h
      have := congr_fun h 1
      simp at this
    · have h1T : (1 : A ⊗[k] B) = 0 := by
        rw [Algebra.TensorProduct.one_def, h1A, TensorProduct.zero_tmul]
      rw [evalMultilinear, Fintype.sum_subsingleton _ 1]
      simp [h1T]
  by_cases hdB : dB = 0
  · subst hdB
    rcases hB with ⟨p, hp_ne, hp_id⟩
    have hp1 : p 1 ≠ 0 := by
      intro h
      apply hp_ne
      ext σ
      rw [Subsingleton.elim σ 1, h, Pi.zero_apply]
    have h1B : (1 : B) = 0 := by
      have h0 := hp_id Fin.elim0
      rw [evalMultilinear, Fintype.sum_subsingleton _ 1] at h0
      simp only [finProd.eq_1, Algebra.smul_def, mul_one] at h0
      have hmul := congr_arg (algebraMap k B (p 1)⁻¹ * ·) h0
      rw [← map_mul, inv_mul_cancel₀ hp1, map_one, mul_zero] at hmul
      exact hmul
    refine ⟨0, fun _ => 1, ?_, fun x => ?_⟩
    · intro h
      have := congr_fun h 1
      simp at this
    · have h1T : (1 : A ⊗[k] B) = 0 := by
        rw [Algebra.TensorProduct.one_def, h1B, TensorProduct.tmul_zero]
      rw [evalMultilinear, Fintype.sum_subsingleton _ 1]
      simp [h1T]
  have hdA1 : 1 ≤ dA := Nat.pos_of_ne_zero hdA
  have hdB1 : 1 ≤ dB := Nat.pos_of_ne_zero hdB
  let M := (dA - 1) ^ 2 * (dB - 1) ^ 2
  rcases exists_pow_lt_factorial M with ⟨n, hn⟩
  let Φ := tensorEmbedding k A B n
  have hfin_cod : Module.finrank k (((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k A n) ⊗[k]
      ((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k B n)) <
      Module.finrank k (Equiv.Perm (Fin n) → k) := by
    rw [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card, Fintype.card_perm,
      Fintype.card_fin]
    have hcA : codim k A n ≤ ((dA - 1) ^ 2) ^ n := by
      calc codim k A n ≤ (dA - 1) ^ (2 * n) := codim_le_pow hdA1 hA n
        _ = ((dA - 1) ^ 2) ^ n := by rw [pow_mul]
    have hcB : codim k B n ≤ ((dB - 1) ^ 2) ^ n := by
      calc codim k B n ≤ (dB - 1) ^ (2 * n) := codim_le_pow hdB1 hB n
        _ = ((dB - 1) ^ 2) ^ n := by rw [pow_mul]
    calc codim k A n * codim k B n
        ≤ ((dA - 1) ^ 2) ^ n * ((dB - 1) ^ 2) ^ n := Nat.mul_le_mul hcA hcB
      _ = M ^ n := (Nat.mul_pow ((dA - 1) ^ 2) ((dB - 1) ^ 2) n).symm
      _ < Nat.factorial n := hn
  have _hfin_QA : Module.Finite k ((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k A n) :=
    Module.Finite.quotient k (multilinearIdeal k A n)
  have _hfin_QB : Module.Finite k ((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k B n) :=
    Module.Finite.quotient k (multilinearIdeal k B n)
  let bA := Module.finBasis k ((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k A n)
  let bB := Module.finBasis k ((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k B n)
  have _hfin_T : Module.Finite k (((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k A n) ⊗[k]
      ((Equiv.Perm (Fin n) → k) ⧸ multilinearIdeal k B n)) :=
    Module.Finite.of_basis (bA.tensorProduct bB)
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  have hker : LinearMap.ker Φ ≠ ⊥ := mt LinearMap.ker_eq_bot.mp hnot_inj
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨p, hp_ker, hp_ne⟩
  refine ⟨n, p, hp_ne, evalMultilinear_tensor_eq_zero_of_pure p fun a b => ?_⟩
  rw [evalMultilinear_tensor_pure, LinearMap.mem_ker.mp hp_ker, map_zero]

end Regev

end RegevTheorem
