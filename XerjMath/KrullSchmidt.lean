/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Fitting's Lemma and the Krull-Schmidt Theorem

This file formalizes **Fitting's lemma** and the **Krull-Schmidt theorem** (`Q2226709`)
for modules of finite length (`IsArtinian R M` and `IsNoetherian R M`) over an arbitrary
ring `R`:

1. **Fitting's Lemma (`fitting_lemma`, `fitting_dichotomy`)**:
   for any endomorphism `f : Module.End R M` of a finite-length module `M`, there exists
   `n : ℕ` such that `IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n))`.
   If `M` is indecomposable, then every endomorphism `f` is either nilpotent or a unit.
2. **Local Endomorphism Ring (`end_local_of_indecomposable`)**:
   if `M` is finite-length and indecomposable, then `Module.End R M` is a local ring
   (`IsLocalRing (Module.End R M)`).
3. **Existence (`exists_indecomposable_decomp`)**:
   every finite-length module `M` is linearly isomorphic to a finite direct sum of
   indecomposable finite-length modules.
4. **Krull-Schmidt Uniqueness (`krull_schmidt_uniqueness`)**:
   if `⨁ i : Fin m, A i ≃ₗ[R] ⨁ j : Fin n, B j` where all `A i` and `B j` are
   finite-length and indecomposable, then `m = n` and there exists a bijection
   `σ : Fin m ≃ Fin n` such that `A i ≃ₗ[R] B (σ i)` for all `i`.
-/

public section

namespace KrullSchmidt

open DirectSum

/-- A module `M` is **indecomposable** if it is nontrivial and admits no nontrivial
direct-sum decomposition `IsCompl A B`. -/
structure IsIndecomposable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop where
  nontrivial : Nontrivial M
  eq_bot_or_eq_bot : ∀ A B : Submodule R M, IsCompl A B → A = ⊥ ∨ B = ⊥

/-! ### 1. Fitting's Lemma and Local Endomorphism Ring -/

/-- **Fitting's Lemma**: for any endomorphism `f : Module.End R M` of a finite-length
module (`[IsArtinian R M] [IsNoetherian R M]`), there exists `n : ℕ` such that
`M = ker (f ^ n) ⊕ range (f ^ n)`. -/
theorem fitting_lemma {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] [IsNoetherian R M] (f : Module.End R M) :
    ∃ n : ℕ, IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) :=
  let ⟨n, hn⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow f)
  ⟨n, hn n le_rfl⟩

/-- **Fitting Dichotomy**: every endomorphism `f` of a finite-length indecomposable module
`M` is either nilpotent (`∃ n, f ^ n = 0`) or a unit (`IsUnit f`). -/
theorem fitting_dichotomy {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] [IsNoetherian R M] (hind : IsIndecomposable R M)
    (f : Module.End R M) : (∃ n : ℕ, f ^ n = 0) ∨ IsUnit f := by
  let ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow f)
  have hcompl := hn₀ (n₀ + 1) (Nat.le_succ n₀)
  rcases hind.eq_bot_or_eq_bot _ _ hcompl with hker | hrange
  · right
    have hrange_top : LinearMap.range (f ^ (n₀ + 1)) = ⊤ := by
      have hsup : LinearMap.ker (f ^ (n₀ + 1)) ⊔ LinearMap.range (f ^ (n₀ + 1)) = ⊤ :=
        hcompl.codisjoint.eq_top
      rwa [hker, bot_sup_eq] at hsup
    have hinj : Function.Injective (f ^ (n₀ + 1)) := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective (f ^ (n₀ + 1)) := LinearMap.range_eq_top.mp hrange_top
    have hsurj_f : Function.Surjective f := by
      intro y
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨(f ^ n₀) x, ?_⟩
      have hpow : (f ^ (n₀ + 1)) x = f ((f ^ n₀) x) := by
        rw [pow_succ']
        rfl
      rwa [← hpow]
    have hinj_f : Function.Injective f := by
      intro x y hxy
      apply hinj
      have hpowx : (f ^ (n₀ + 1)) x = (f ^ n₀) (f x) := by rw [pow_succ]; rfl
      have hpowy : (f ^ (n₀ + 1)) y = (f ^ n₀) (f y) := by rw [pow_succ]; rfl
      rw [hpowx, hpowy, hxy]
    let e : M ≃ₗ[R] M := LinearEquiv.ofBijective f ⟨hinj_f, hsurj_f⟩
    exact ⟨⟨e.toLinearMap, e.symm.toLinearMap,
      LinearMap.ext e.apply_symm_apply, LinearMap.ext e.symm_apply_apply⟩, rfl⟩
  · left
    refine ⟨n₀ + 1, LinearMap.range_eq_bot.mp hrange⟩

/-- Helper: if `u` is nilpotent (`u ^ n = 0`), then `1 - u` is a unit in any ring. -/
private theorem isUnit_one_sub_of_nilpotent {A : Type*} [Ring A] {u : A}
    (hu : ∃ n : ℕ, u ^ n = 0) : IsUnit (1 - u) := by
  obtain ⟨n, hn⟩ := hu
  refine ⟨⟨1 - u, ∑ k ∈ Finset.range n, u ^ k, ?_, ?_⟩, rfl⟩
  · have hmul : u * ∑ k ∈ Finset.range n, u ^ k = ∑ k ∈ Finset.range n, u ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
    calc (1 - u) * ∑ k ∈ Finset.range n, u ^ k
        = ∑ k ∈ Finset.range n, u ^ k - u * ∑ k ∈ Finset.range n, u ^ k := by
            rw [sub_mul, one_mul]
      _ = ∑ k ∈ Finset.range n, u ^ k - ∑ k ∈ Finset.range n, u ^ (k + 1) := by rw [hmul]
      _ = 1 - u ^ n := by
          induction n with
          | zero => simp
          | succ m _ =>
            rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero]
            abel
      _ = 1 := by rw [hn, sub_zero]
  · have hmul : (∑ k ∈ Finset.range n, u ^ k) * u = ∑ k ∈ Finset.range n, u ^ (k + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]
    calc (∑ k ∈ Finset.range n, u ^ k) * (1 - u)
        = ∑ k ∈ Finset.range n, u ^ k - (∑ k ∈ Finset.range n, u ^ k) * u := by
            rw [mul_sub, mul_one]
      _ = ∑ k ∈ Finset.range n, u ^ k - ∑ k ∈ Finset.range n, u ^ (k + 1) := by rw [hmul]
      _ = 1 - u ^ n := by
          induction n with
          | zero => simp
          | succ m _ =>
            rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero]
            abel
      _ = 1 := by rw [hn, sub_zero]

/-- **Local Endomorphism Ring**: the endomorphism ring `Module.End R M` of a finite-length
indecomposable module `M` is a local ring. -/
theorem end_local_of_indecomposable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] [IsNoetherian R M] (hind : IsIndecomposable R M) :
    IsLocalRing (Module.End R M) := by
  have : Nontrivial M := hind.nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
  intro a b hab
  rcases hab with ⟨u, hu⟩
  by_cases ha : IsUnit a
  · exact Or.inl ha
  · right
    let a' : Module.End R M := (u⁻¹ : (Module.End R M)ˣ) * a
    have ha'_not : ¬ IsUnit a' := by
      intro h
      apply ha
      have : a = (u : Module.End R M) * a' := by simp [a']
      rw [this]
      exact u.isUnit.mul h
    have ha'_nilp : ∃ n : ℕ, a' ^ n = 0 :=
      (fitting_dichotomy hind a').elim id (fun h => absurd h ha'_not)
    have h1sub : IsUnit (1 - a') := isUnit_one_sub_of_nilpotent ha'_nilp
    have hb_eq : b = (u : Module.End R M) * (1 - a') := by
      have hsum : a + b = (u : Module.End R M) := hu.symm
      calc b = (u : Module.End R M) - a := eq_sub_of_add_eq' hsum
        _ = (u : Module.End R M) * (1 - a') := by simp [a', mul_sub]
    rw [hb_eq]
    exact u.isUnit.mul h1sub

/-! ### 2. Existence of Indecomposable Decomposition -/

/-- Any finite-length module `M` decomposes as a finite direct sum of indecomposable
finite-length submodules. -/
theorem exists_indecomposable_decomp {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] [IsNoetherian R M] :
    ∃ (k : ℕ) (S : Fin k → Submodule R M),
      (∀ i, IsIndecomposable R (S i)) ∧
      Nonempty (M ≃ₗ[R] ⨁ i : Fin k, S i) := by
  have hsub : ∀ N : Submodule R M,
      ∃ (k : ℕ) (S : Fin k → Submodule R M),
        (∀ i, IsIndecomposable R (S i)) ∧
        Nonempty (N ≃ₗ[R] ⨁ i : Fin k, S i) := by
    intro N
    induction N using WellFoundedLT.induction with
    | ind N ih =>
      by_cases hbot : N = ⊥
      · refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ⟨?_⟩⟩
        subst hbot
        exact
          { toFun := fun _ => 0
            map_add' := fun _ _ => by simp
            map_smul' := fun _ _ => by simp
            invFun := fun _ => 0
            left_inv := fun x => Subtype.ext (by rcases x with ⟨x, hx⟩; rw [Submodule.mem_bot] at hx; exact hx.symm)
            right_inv := fun y => by
              induction y using DirectSum.induction_on with
              | zero => rfl
              | of i _ => exact Fin.elim0 i
              | add _ _ h1 h2 => rw [← h1, ← h2, add_zero] }
      · have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hbot
        by_cases hind : IsIndecomposable R N
        · refine ⟨1, fun _ => N, fun _ => hind, ⟨?_⟩⟩
          exact
            { toFun := fun x => DirectSum.lof R (Fin 1) (fun _ => N) 0 x
              map_add' := fun x y => by simp
              map_smul' := fun r x => by simp
              invFun := fun z => DirectSum.toModule R (Fin 1) N (fun _ => LinearMap.id) z
              left_inv := fun x => by simp [DirectSum.toModule_lof]
              right_inv := fun z => by
                induction z using DirectSum.induction_on with
                | zero => simp
                | of i x =>
                  have hi : i = 0 := Subsingleton.elim i 0
                  subst hi
                  rw [show DirectSum.of (fun _ => ↥N) 0 x =
                    DirectSum.lof R (Fin 1) (fun _ => ↥N) 0 x from rfl]
                  simp [DirectSum.toModule_lof]
                | add z₁ z₂ ih1 ih2 => simp [map_add, ih1, ih2] }
        · have hex : ∃ A B : Submodule R N, IsCompl A B ∧ A ≠ ⊥ ∧ B ≠ ⊥ := by
            by_contra hno
            push Not at hno
            apply hind
            refine ⟨inferInstance, fun A B hAB => ?_⟩
            by_cases hA : A = ⊥
            · exact Or.inl hA
            · exact Or.inr (hno A B hAB hA)
          obtain ⟨A, B, hAB, hAne, hBne⟩ := hex
          let A' : Submodule R M := A.map N.subtype
          let B' : Submodule R M := B.map N.subtype
          have hA_lt : A' < N := by
            refine lt_of_le_of_ne (Submodule.map_subtype_le N A) ?_
            intro heq
            have hA_top : A = ⊤ := by
              rw [← Submodule.map_subtype_top N] at heq
              exact Submodule.map_injective_of_injective N.injective_subtype heq
            have hdisj : A ⊓ B = ⊥ := hAB.disjoint.eq_bot
            rw [hA_top, top_inf_eq] at hdisj
            exact hBne hdisj
          have hB_lt : B' < N := by
            refine lt_of_le_of_ne (Submodule.map_subtype_le N B) ?_
            intro heq
            have hB_top : B = ⊤ := by
              rw [← Submodule.map_subtype_top N] at heq
              exact Submodule.map_injective_of_injective N.injective_subtype heq
            have hdisj : A ⊓ B = ⊥ := hAB.disjoint.eq_bot
            rw [hB_top, inf_top_eq] at hdisj
            exact hAne hdisj
          obtain ⟨k₁, S₁, hS₁_ind, ⟨e₁⟩⟩ := ih A' hA_lt
          obtain ⟨k₂, S₂, hS₂_ind, ⟨e₂⟩⟩ := ih B' hB_lt
          have eA : A ≃ₗ[R] A' := Submodule.equivMapOfInjective N.subtype N.injective_subtype A
          have eB : B ≃ₗ[R] B' := Submodule.equivMapOfInjective N.subtype N.injective_subtype B
          have eN : N ≃ₗ[R] A × B := (Submodule.prodEquivOfIsCompl A B hAB).symm
          let S : Fin (k₁ + k₂) → Submodule R M := Fin.addCases S₁ S₂
          have hS_ind : ∀ i, IsIndecomposable R (S i) := by
            intro i
            refine Fin.addCases (motive := fun i => IsIndecomposable R (S i))
              (fun i₁ => ?_) (fun i₂ => ?_) i
            · rw [show S (Fin.castAdd k₂ i₁) = S₁ i₁ by simp [S]]
              exact hS₁_ind i₁
            · rw [show S (Fin.natAdd k₁ i₂) = S₂ i₂ by simp [S]]
              exact hS₂_ind i₂
          let e₁' : (⨁ i : Fin k₁, S₁ i) →ₗ[R] (⨁ i : Fin (k₁ + k₂), S i) :=
            DirectSum.toModule R (Fin k₁) (⨁ i, S i) fun i₁ =>
              (DirectSum.lof R (Fin (k₁ + k₂)) (fun i => S i) (Fin.castAdd k₂ i₁)).comp
                (LinearEquiv.ofEq (S₁ i₁) (S (Fin.castAdd k₂ i₁)) (by simp [S])).toLinearMap
          let e₂' : (⨁ j : Fin k₂, S₂ j) →ₗ[R] (⨁ i : Fin (k₁ + k₂), S i) :=
            DirectSum.toModule R (Fin k₂) (⨁ i, S i) fun i₂ =>
              (DirectSum.lof R (Fin (k₁ + k₂)) (fun i => S i) (Fin.natAdd k₁ i₂)).comp
                (LinearEquiv.ofEq (S₂ i₂) (S (Fin.natAdd k₁ i₂)) (by simp [S])).toLinearMap
          let p₁' : (⨁ i : Fin (k₁ + k₂), S i) →ₗ[R] (⨁ i : Fin k₁, S₁ i) :=
            DirectSum.toModule R (Fin (k₁ + k₂)) (⨁ i, S₁ i)
              (Fin.addCases (motive := fun i => S i →ₗ[R] ⨁ j, S₁ j)
                (fun i₁ => (DirectSum.lof R (Fin k₁) (fun j => S₁ j) i₁).comp
                  (LinearEquiv.ofEq (S (Fin.castAdd k₂ i₁)) (S₁ i₁) (by simp [S])).toLinearMap)
                (fun _ => 0))
          let p₂' : (⨁ i : Fin (k₁ + k₂), S i) →ₗ[R] (⨁ j : Fin k₂, S₂ j) :=
            DirectSum.toModule R (Fin (k₁ + k₂)) (⨁ j, S₂ j)
              (Fin.addCases (motive := fun i => S i →ₗ[R] ⨁ j, S₂ j)
                (fun _ => 0)
                (fun i₂ => (DirectSum.lof R (Fin k₂) (fun j => S₂ j) i₂).comp
                  (LinearEquiv.ofEq (S (Fin.natAdd k₁ i₂)) (S₂ i₂) (by simp [S])).toLinearMap))
          let eProd : ((⨁ i : Fin k₁, S₁ i) × (⨁ j : Fin k₂, S₂ j)) ≃ₗ[R]
              (⨁ i : Fin (k₁ + k₂), S i) :=
            { toFun := fun p => e₁' p.1 + e₂' p.2
              map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
              map_smul' := fun r p => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]; rfl
              invFun := fun z => (p₁' z, p₂' z)
              left_inv := fun ⟨q₁, q₂⟩ => by
                have hp1e1 : p₁' (e₁' q₁) = q₁ := by
                  induction q₁ using DirectSum.induction_on with
                  | zero => simp
                  | of i₁ x =>
                    rw [show DirectSum.of (fun i => ↥(S₁ i)) i₁ x =
                      DirectSum.lof R (Fin k₁) (fun j => ↥(S₁ j)) i₁ x from rfl]
                    simp [e₁', p₁']
                    rfl
                  | add _ _ ih1 ih2 => simp [map_add, ih1, ih2]
                have hp1e2 : p₁' (e₂' q₂) = 0 := by
                  induction q₂ using DirectSum.induction_on with
                  | zero => simp
                  | of i₂ x =>
                    rw [show DirectSum.of (fun j => ↥(S₂ j)) i₂ x =
                      DirectSum.lof R (Fin k₂) (fun j => ↥(S₂ j)) i₂ x from rfl]
                    simp [e₂', p₁']
                  | add _ _ ih1 ih2 => simp only [map_add]; rw [ih1, ih2, add_zero]
                have hp2e1 : ∀ q₁, p₂' (e₁' q₁) = 0 := by
                  intro q₁
                  induction q₁ using DirectSum.induction_on with
                  | zero => simp
                  | of i₁ x =>
                    rw [show DirectSum.of (fun i => ↥(S₁ i)) i₁ x =
                      DirectSum.lof R (Fin k₁) (fun j => ↥(S₁ j)) i₁ x from rfl]
                    simp [e₁', p₂']
                  | add _ _ ih1 ih2 => simp only [map_add]; rw [ih1, ih2, add_zero]
                have hp2e2 : ∀ q₂, p₂' (e₂' q₂) = q₂ := by
                  intro q₂
                  induction q₂ using DirectSum.induction_on with
                  | zero => simp
                  | of i₂ x =>
                    rw [show DirectSum.of (fun j => ↥(S₂ j)) i₂ x =
                      DirectSum.lof R (Fin k₂) (fun j => ↥(S₂ j)) i₂ x from rfl]
                    simp [e₂', p₂']
                    rfl
                  | add _ _ ih1 ih2 => simp [map_add, ih1, ih2]
                ext1 <;> simp [map_add, hp1e1, hp1e2, hp2e1 q₁, hp2e2 q₂]
              right_inv := fun z => by
                induction z using DirectSum.induction_on with
                | zero => simp
                | of i x =>
                  rw [show DirectSum.of (fun i => ↥(S i)) i x =
                    DirectSum.lof R (Fin (k₁ + k₂)) (fun j => ↥(S j)) i x from rfl]
                  induction i using Fin.addCases with
                  | left i₁ =>
                    simp [e₁', e₂', p₁', p₂']
                    rfl
                  | right i₂ =>
                    simp [e₁', e₂', p₁', p₂']
                    rfl
                | add _ _ ih1 ih2 =>
                  simp only [map_add]
                  dsimp only at ih1 ih2
                  rw [add_add_add_comm, ih1, ih2] }
          refine ⟨k₁ + k₂, S, hS_ind, ⟨eN.trans ((eA.trans e₁).prodCongr (eB.trans e₂) |>.trans eProd)⟩⟩
  obtain ⟨k, S, hS_ind, ⟨e_top⟩⟩ := hsub ⊤
  exact ⟨k, S, hS_ind, ⟨Submodule.topEquiv.symm.trans e_top⟩⟩

/-! ### 3. Krull-Schmidt Uniqueness -/

/-- Schur-complement cancellation: if `E : X₁ × X₂ ≃ₗ[R] Y₁ × Y₂` has invertible `(1,1)`-block
`E₁₁ : X₁ ≃ₗ[R] Y₁` (where `E₁₁ x₁ = (E (x₁, 0)).1`), then `X₂ ≃ₗ[R] Y₂`. -/
private noncomputable def blockEquivCancel {R X₁ X₂ Y₁ Y₂ : Type*} [Ring R]
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup Y₁] [Module R Y₁] [AddCommGroup Y₂] [Module R Y₂]
    (E : (X₁ × X₂) ≃ₗ[R] (Y₁ × Y₂))
    (E₁₁ : X₁ ≃ₗ[R] Y₁)
    (hE₁₁ : ∀ x₁ : X₁, E₁₁ x₁ = (E (x₁, 0)).1) : X₂ ≃ₗ[R] Y₂ :=
  let S : X₂ →ₗ[R] Y₂ :=
    { toFun := fun x₂ => (E (0, x₂)).2 - (E (E₁₁.symm (E (0, x₂)).1, 0)).2
      map_add' := fun a b => by
        have hadd : ((0 : X₁), a + b) = (0, a) + (0, b) := by ext <;> simp
        have h1 : (E₁₁.symm (E (0, a) + E (0, b)).1, (0 : X₂)) =
            (E₁₁.symm (E (0, a)).1, 0) + (E₁₁.symm (E (0, b)).1, 0) := by
          ext <;> simp [map_add]
        rw [hadd, map_add, Prod.fst_add, Prod.snd_add, ← Prod.fst_add, h1, map_add, Prod.snd_add]
        abel
      map_smul' := fun r a => by
        have hsmul : ((0 : X₁), r • a) = r • (0, a) := by ext <;> simp
        have h1 : (E₁₁.symm (r • E (0, a)).1, (0 : X₂)) =
            r • (E₁₁.symm (E (0, a)).1, 0) := by
          ext <;> simp [map_smul]
        rw [hsmul, map_smul, h1, map_smul]
        dsimp
        rw [← smul_sub] }
  have hS_inj : Function.Injective S := by
    intro a b hab
    rw [← sub_eq_zero, ← map_sub] at hab
    let x₂ := a - b
    let x₁ := -E₁₁.symm (E (0, x₂)).1
    have hE0 : E (x₁, x₂) = (0, 0) := by
      have hsum : (x₁, x₂) = (x₁, 0) + (0, x₂) := by ext <;> simp
      rw [hsum, map_add]
      ext
      · simp only [Prod.fst_add, ← hE₁₁, x₁, map_neg, LinearEquiv.apply_symm_apply,
          neg_add_cancel]
      · simp only [Prod.snd_add, x₁]
        have hneg : (-E₁₁.symm (E (0, x₂)).1, (0 : X₂)) = -((E₁₁.symm (E (0, x₂)).1, (0 : X₂))) := by
          ext <;> simp
        rw [hneg, map_neg, Prod.snd_neg, neg_add_eq_zero]
        exact (sub_eq_zero.mp hab).symm
    have hx : (x₁, x₂) = (0, 0) := E.injective (hE0.trans (map_zero E).symm)
    exact sub_eq_zero.mp (congrArg Prod.snd hx)
  have hS_surj : Function.Surjective S := by
    intro y₂
    obtain ⟨⟨x₁, x₂⟩, hxy⟩ := E.surjective (0, y₂)
    refine ⟨x₂, ?_⟩
    have hsum : (x₁, x₂) = (x₁, 0) + (0, x₂) := by ext <;> simp
    rw [hsum, map_add] at hxy
    have h1 : E₁₁ x₁ + (E (0, x₂)).1 = 0 := by
      rw [hE₁₁]
      exact congrArg Prod.fst hxy
    have hx₁ : x₁ = -E₁₁.symm (E (0, x₂)).1 := by
      have := congrArg E₁₁.symm (eq_neg_of_add_eq_zero_left h1)
      simpa using this
    have h2 : (E (x₁, 0)).2 + (E (0, x₂)).2 = y₂ := congrArg Prod.snd hxy
    have hneg : (-E₁₁.symm (E (0, x₂)).1, (0 : X₂)) = -((E₁₁.symm (E (0, x₂)).1, (0 : X₂))) := by
      ext <;> simp
    rw [hx₁, hneg, map_neg, Prod.snd_neg] at h2
    dsimp [S]
    rw [← h2]
    abel
  LinearEquiv.ofBijective S ⟨hS_inj, hS_surj⟩

/-- Splitting off index `0` from `⨁ i : Fin (k + 1), A i`. -/
private def splitFirst {R : Type*} [Ring R] {k : ℕ}
    (A : Fin (k + 1) → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] :
    (⨁ i : Fin (k + 1), A i) ≃ₗ[R] (A 0 × (⨁ i : Fin k, A i.succ)) where
  toFun z :=
    (DirectSum.toModule R (Fin (k + 1)) (A 0)
      (Fin.cases LinearMap.id (fun _ => 0)) z,
     DirectSum.toModule R (Fin (k + 1)) (⨁ i : Fin k, A i.succ)
      (Fin.cases 0 (fun i => DirectSum.lof R (Fin k) (fun j => A j.succ) i)) z)
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]
  invFun p :=
    DirectSum.lof R (Fin (k + 1)) A 0 p.1 +
      DirectSum.toModule R (Fin k) (⨁ i : Fin (k + 1), A i)
        (fun i => DirectSum.lof R (Fin (k + 1)) A i.succ) p.2
  left_inv z := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [show DirectSum.of (fun i => A i) i x = DirectSum.lof R (Fin (k + 1)) A i x from rfl]
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp
    | add z₁ z₂ ih1 ih2 =>
      simp only [map_add]
      dsimp only at ih1 ih2
      rw [add_add_add_comm, ih1, ih2]
  right_inv p := by
    rcases p with ⟨x₀, xr⟩
    apply Prod.ext
    · simp only [map_add]
      have h0 : (DirectSum.toModule R (Fin (k + 1)) (A 0)
          (Fin.cases LinearMap.id (fun _ => 0)))
          (DirectSum.lof R (Fin (k + 1)) A 0 x₀) = x₀ := by
        simp
      have hr0 : (DirectSum.toModule R (Fin (k + 1)) (A 0)
          (Fin.cases LinearMap.id (fun _ => 0)))
          ((DirectSum.toModule R (Fin k) (⨁ i : Fin (k + 1), A i)
            (fun i => DirectSum.lof R (Fin (k + 1)) A i.succ)) xr) = 0 := by
        induction xr using DirectSum.induction_on with
        | zero => simp
        | of i x =>
          rw [show DirectSum.of (fun i => A i.succ) i x =
            DirectSum.lof R (Fin k) (fun j => A j.succ) i x from rfl]
          simp
        | add z₁ z₂ ih1 ih2 => simp [map_add, ih1, ih2]
      rw [h0, hr0, add_zero]
    · simp only [map_add]
      have h0 : (DirectSum.toModule R (Fin (k + 1)) (⨁ i : Fin k, A i.succ)
          (Fin.cases 0 (fun i => DirectSum.lof R (Fin k) (fun j => A j.succ) i)))
          (DirectSum.lof R (Fin (k + 1)) A 0 x₀) = 0 := by
        simp
      rw [h0, zero_add]
      have hid : (DirectSum.toModule R (Fin (k + 1)) (⨁ i : Fin k, A i.succ)
            (Fin.cases 0 (fun i => DirectSum.lof R (Fin k) (fun j => A j.succ) i)))
            ((DirectSum.toModule R (Fin k) (⨁ i : Fin (k + 1), A i)
              (fun i => DirectSum.lof R (Fin (k + 1)) A i.succ)) xr) = xr := by
        induction xr using DirectSum.induction_on with
        | zero => simp
        | of i x =>
          rw [show DirectSum.of (fun i => A i.succ) i x =
            DirectSum.lof R (Fin k) (fun j => A j.succ) i x from rfl]
          simp
        | add z₁ z₂ ih1 ih2 => simp [map_add, ih1, ih2]
      exact hid

/-- Idempotent endomorphism of an indecomposable module is either `0` or `1`. -/
private theorem eq_zero_or_one_of_idempotent {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (hind : IsIndecomposable R M) (γ : Module.End R M) (hidem : γ * γ = γ) :
    γ = 0 ∨ γ = 1 := by
  have hcompl : IsCompl (LinearMap.ker γ) (LinearMap.range γ) := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hx_ker, hx_range⟩
      obtain ⟨y, rfl⟩ := hx_range
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx_ker
      have h1 : (γ * γ) y = 0 := hx_ker
      rw [hidem] at h1
      simpa using h1
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨x - γ x, ?_, γ x, LinearMap.mem_range_self γ x, sub_add_cancel x (γ x)⟩
      rw [LinearMap.mem_ker, map_sub]
      have h1 : γ (γ x) = (γ * γ) x := rfl
      rw [h1, hidem, sub_self]
  rcases hind.eq_bot_or_eq_bot _ _ hcompl with hker | hrange
  · right
    ext x
    have hrange_top : LinearMap.range γ = ⊤ := by
      have hsup : LinearMap.ker γ ⊔ LinearMap.range γ = ⊤ := hcompl.codisjoint.eq_top
      rwa [hker, bot_sup_eq] at hsup
    obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp hrange_top x
    have h1 : γ (γ y) = (γ * γ) y := rfl
    rw [← hy, h1, hidem, hy]
    rfl
  · left
    exact LinearMap.range_eq_bot.mp hrange

/-- In a local ring, if a finite sum of elements is a unit, then at least one summand is a unit. -/
private theorem exists_isUnit_of_isUnit_sum {A ι : Type*} [Ring A] [IsLocalRing A]
    (s : Finset ι) (f : ι → A) (h : IsUnit (∑ i ∈ s, f i)) : ∃ i ∈ s, IsUnit (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty] at h
    exact absurd (isUnit_zero_iff.mp h) zero_ne_one
  | @insert a s has ih =>
    rw [Finset.sum_insert has] at h
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨i, his, hi⟩ := ih hs
      exact ⟨i, Finset.mem_insert_of_mem his, hi⟩

/-- **Krull-Schmidt Uniqueness Theorem**:
if `⨁ i : Fin m, A i ≃ₗ[R] ⨁ j : Fin n, B j` where every `A i` and `B j` is a
finite-length indecomposable `R`-module, then `m = n` and there exists a bijection
`σ : Fin m ≃ Fin n` such that `Nonempty (A i ≃ₗ[R] B (σ i))` for all `i : Fin m`. -/
theorem krull_schmidt_uniqueness {R : Type*} [Ring R] :
    ∀ {m n : ℕ} (A : Fin m → Type _) (B : Fin n → Type _)
      [∀ i : Fin m, AddCommGroup (A i)] [∀ i : Fin m, Module R (A i)]
      [∀ i : Fin m, IsArtinian R (A i)] [∀ i : Fin m, IsNoetherian R (A i)]
      [∀ j : Fin n, AddCommGroup (B j)] [∀ j : Fin n, Module R (B j)]
      [∀ j : Fin n, IsArtinian R (B j)] [∀ j : Fin n, IsNoetherian R (B j)],
      (∀ i, IsIndecomposable R (A i)) →
      (∀ j, IsIndecomposable R (B j)) →
      Nonempty ((⨁ i : Fin m, A i) ≃ₗ[R] (⨁ j : Fin n, B j)) →
      ∃ σ : Fin m ≃ Fin n, ∀ i : Fin m, Nonempty (A i ≃ₗ[R] B (σ i)) := by
  intro m
  induction m with
  | zero =>
    intro n A B _ _ _ _ _ _ _ _ hA hB ⟨e⟩
    cases n with
    | zero => exact ⟨Equiv.equivOfIsEmpty _ _, fun i => Fin.elim0 i⟩
    | succ k =>
      exfalso
      have hzero : ∀ z : ⨁ i : Fin 0, A i, z = 0 := fun z => by
        induction z using DirectSum.induction_on with
        | zero => rfl
        | of i _ => exact Fin.elim0 i
        | add _ _ ih1 ih2 => rw [ih1, ih2, add_zero]
      have hsub : Subsingleton (⨁ i : Fin 0, A i) :=
        ⟨fun x y => (hzero x).trans (hzero y).symm⟩
      have hsubB : Subsingleton (⨁ j : Fin (k + 1), B j) :=
        ⟨fun x y => e.symm.injective (Subsingleton.elim _ _)⟩
      obtain ⟨x, y, hxy⟩ := (hB 0).nontrivial.exists_pair_ne
      apply hxy
      have heq : DirectSum.lof R (Fin (k + 1)) B 0 x = DirectSum.lof R (Fin (k + 1)) B 0 y :=
        Subsingleton.elim _ _
      have := congrArg (fun z : ⨁ j : Fin (k + 1), B j => z 0) heq
      simpa using this
  | succ k ih =>
    intro n A B _ _ _ _ _ _ _ _ hA hB ⟨e⟩
    let _inst_local : IsLocalRing (Module.End R (A 0)) := end_local_of_indecomposable (hA 0)
    let e' : (A 0 × (⨁ i : Fin k, A i.succ)) ≃ₗ[R] (⨁ j : Fin n, B j) :=
      (splitFirst A).symm.trans e
    let p : ∀ j : Fin n, (⨁ i : Fin n, B i) →ₗ[R] B j :=
      fun j => DirectSum.toModule R (Fin n) (B j) (fun i =>
        if h : i = j then (by subst h; exact LinearMap.id) else 0)
    let q : ∀ j : Fin n, B j →ₗ[R] (⨁ i : Fin n, B i) :=
      fun j => DirectSum.lof R (Fin n) B j
    let ι₀ : A 0 →ₗ[R] (A 0 × (⨁ i : Fin k, A i.succ)) := LinearMap.inl R _ _
    let π₀ : (A 0 × (⨁ i : Fin k, A i.succ)) →ₗ[R] A 0 := LinearMap.fst R _ _
    let f : Fin n → Module.End R (A 0) :=
      fun j => π₀ ∘ₗ e'.symm.toLinearMap ∘ₗ q j ∘ₗ p j ∘ₗ e'.toLinearMap ∘ₗ ι₀
    have hsum_id : ∑ j : Fin n, f j = 1 := by
      ext x
      simp only [LinearMap.sum_apply, f, LinearMap.coe_comp, Function.comp_apply]
      have hdecomp : ∑ j : Fin n, q j (p j (e' (ι₀ x))) = e' (ι₀ x) := by
        have h : ∀ z : ⨁ i : Fin n, B i, ∑ j : Fin n, q j (p j z) = z := by
          intro z
          induction z using DirectSum.induction_on with
          | zero => simp
          | of j y =>
            rw [show DirectSum.of B j y = DirectSum.lof R (Fin n) B j y from rfl]
            rw [Finset.sum_eq_single j]
            · simp [q, p]
            · intro j' _ hj'
              simp only [q, p, DirectSum.toModule_lof]
              split_ifs with h
              · exact absurd h hj'.symm
              · simp
            · intro hj; exact absurd (Finset.mem_univ j) hj
          | add z₁ z₂ ih1 ih2 => simp only [map_add, Finset.sum_add_distrib, ih1, ih2]
        exact h (e' (ι₀ x))
      calc ∑ j : Fin n, π₀ (e'.symm (q j (p j (e' (ι₀ x)))))
          = π₀ (e'.symm (∑ j : Fin n, q j (p j (e' (ι₀ x))))) := by
              rw [← map_sum, ← map_sum]
        _ = π₀ (e'.symm (e' (ι₀ x))) := by rw [hdecomp]
        _ = (1 : Module.End R (A 0)) x := by simp [π₀]; rfl
    obtain ⟨j₀, _, hj₀⟩ := exists_isUnit_of_isUnit_sum Finset.univ f (by rw [hsum_id]; exact isUnit_one)
    cases n with
    | zero => exact Fin.elim0 j₀
    | succ n' =>
      let τ : Fin (n' + 1) ≃ Fin (n' + 1) := Equiv.swap 0 j₀
      have hτ0 : τ 0 = j₀ := Equiv.swap_apply_left 0 j₀
      have hτ_symm : τ.symm = τ := Equiv.symm_swap 0 j₀
      let eB_swap : (⨁ j : Fin (n' + 1), B j) ≃ₗ[R] (⨁ j : Fin (n' + 1), B (τ j)) :=
        DirectSum.lequivCongrLeft R τ.symm
      let e'' : (A 0 × (⨁ i : Fin k, A i.succ)) ≃ₗ[R] (B (τ 0) × (⨁ j : Fin n', B (τ j.succ))) :=
        e'.trans (eB_swap.trans (splitFirst (R := R) (fun j => B (τ j))))
      let α₀ : A 0 →ₗ[R] B (τ 0) :=
        LinearMap.fst R _ _ ∘ₗ e''.toLinearMap ∘ₗ ι₀
      let β₀ : B (τ 0) →ₗ[R] A 0 :=
        π₀ ∘ₗ e''.symm.toLinearMap ∘ₗ LinearMap.inl R _ _
      have hβα : β₀ ∘ₗ α₀ = f j₀ := by
        ext x
        simp only [β₀, α₀, f, e'', LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
          LinearMap.inl_apply, LinearMap.fst_apply]
        congr 1
        have hmid : eB_swap.symm ((splitFirst (R := R) (fun j => B (τ j))).symm
            ((splitFirst (R := R) (fun j => B (τ j)) (eB_swap (e' (ι₀ x)))).1, 0)) =
            q j₀ (p j₀ (e' (ι₀ x))) := by
          generalize e' (ι₀ x) = z
          induction z using DirectSum.induction_on with
          | zero => simp
          | of j y =>
            rw [show DirectSum.of B j y = DirectSum.lof R (Fin (n' + 1)) B j y from rfl]
            by_cases hj : j = j₀
            · subst hj
              have h1 : eB_swap (DirectSum.lof R (Fin (n' + 1)) B j y) =
                  DirectSum.lof R (Fin (n' + 1)) (fun k => B (τ k)) 0
                    (cast congr(B $(hτ0.symm)) y) :=
                DirectSum.lequivCongrLeft_lof R hτ0.symm y _ rfl
              rw [h1]
              have hsp : (splitFirst (R := R) (fun k => B (τ k))
                  (DirectSum.lof R (Fin (n' + 1)) (fun k => B (τ k)) 0
                    (cast congr(B $(hτ0.symm)) y))).1 = cast congr(B $(hτ0.symm)) y := by
                simp [splitFirst]
              rw [hsp]
              have hsp2 : (splitFirst (R := R) (fun k => B (τ k))).symm
                  (cast congr(B $(hτ0.symm)) y, 0) =
                  DirectSum.lof R (Fin (n' + 1)) (fun k => B (τ k)) 0
                    (cast congr(B $(hτ0.symm)) y) := by
                simp [splitFirst]
              rw [hsp2, ← h1, LinearEquiv.symm_apply_apply]
              simp [q, p]
            · have hne0 : τ.symm j ≠ 0 := by
                intro h
                apply hj
                calc j = τ (τ.symm j) := (τ.apply_symm_apply j).symm
                  _ = τ 0 := by rw [h]
                  _ = j₀ := hτ0
              obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr hne0
              have hτj' : j = τ j'.succ := by rw [hj', τ.apply_symm_apply]
              have h1 : eB_swap (DirectSum.lof R (Fin (n' + 1)) B j y) =
                  DirectSum.lof R (Fin (n' + 1)) (fun k => B (τ k)) j'.succ
                    (cast congr(B $hτj') y) :=
                DirectSum.lequivCongrLeft_lof R hτj' y _ rfl
              rw [h1]
              have hsp : (splitFirst (R := R) (fun k => B (τ k))
                  (DirectSum.lof R (Fin (n' + 1)) (fun k => B (τ k)) j'.succ
                    (cast congr(B $hτj') y))).1 = 0 := by
                simp [splitFirst]
              rw [hsp]
              simp only [Prod.mk_zero_zero, map_zero]
              symm
              simp only [q, p, DirectSum.toModule_lof]
              rw [dite_eq_right_iff.mpr (fun h => absurd h hj)]
              simp
          | add z₁ z₂ ih1 ih2 =>
            have hmk : ((splitFirst (R := R) (fun j => B (τ j)) (eB_swap (z₁ + z₂))).1,
                (0 : ⨁ j : Fin n', B (τ j.succ))) =
                ((splitFirst (R := R) (fun j => B (τ j)) (eB_swap z₁)).1, 0) +
                ((splitFirst (R := R) (fun j => B (τ j)) (eB_swap z₂)).1, 0) := by
              apply Prod.ext <;> simp [map_add]
            rw [hmk, map_add, map_add, ih1, ih2, map_add, map_add]
        rw [hmid]
      obtain ⟨u, hu⟩ := hj₀
      let γ : Module.End R (B (τ 0)) := α₀ ∘ₗ (u⁻¹ : (Module.End R (A 0))ˣ).val ∘ₗ β₀
      have hγ_idem : γ * γ = γ := by
        ext y
        change γ (γ y) = γ y
        simp only [γ, LinearMap.coe_comp, Function.comp_apply]
        have h1 : β₀ (α₀ ((u⁻¹ : (Module.End R (A 0))ˣ).val (β₀ y))) =
            u.val ((u⁻¹ : (Module.End R (A 0))ˣ).val (β₀ y)) := by
          have := congrArg (fun g : Module.End R (A 0) => g ((u⁻¹ : (Module.End R (A 0))ˣ).val (β₀ y)))
            (hβα.trans hu.symm)
          simpa using this
        rw [h1]
        have h2 : u.val ((u⁻¹ : (Module.End R (A 0))ˣ).val (β₀ y)) = β₀ y := by
          change (u.val * (u⁻¹ : (Module.End R (A 0))ˣ).val) (β₀ y) = β₀ y
          rw [u.mul_inv]
          rfl
        rw [h2]
      have hγ_ne : γ ≠ 0 := by
        intro hγ0
        have h10 : (1 : Module.End R (A 0)) = 0 := by
          have hcomp : ((u⁻¹ : (Module.End R (A 0))ˣ).val ∘ₗ β₀) ∘ₗ γ ∘ₗ α₀ = 1 := by
            ext x
            have hba : β₀ (α₀ x) = u.val x := by
              have := congrArg (fun g : Module.End R (A 0) => g x) (hβα.trans hu.symm)
              simpa using this
            simp only [γ, LinearMap.coe_comp, Function.comp_apply]
            rw [hba]
            have hinv : (u⁻¹ : (Module.End R (A 0))ˣ).val (u.val x) = x := by
              change ((u⁻¹ : (Module.End R (A 0))ˣ).val * u.val) x = x
              rw [u.inv_mul]
              rfl
            rw [hinv, hba, hinv]
            rfl
          rw [hγ0, LinearMap.zero_comp, LinearMap.comp_zero] at hcomp
          exact hcomp.symm
        obtain ⟨x, y, hxy⟩ := (hA 0).nontrivial.exists_pair_ne
        have hx0 : x = 0 := by
          have := congrArg (fun g : Module.End R (A 0) => g x) h10
          simpa using this
        have hy0 : y = 0 := by
          have := congrArg (fun g : Module.End R (A 0) => g y) h10
          simpa using this
        exact hxy (hx0.trans hy0.symm)
      have hγ_one : γ = 1 :=
        (eq_zero_or_one_of_idempotent (hB (τ 0)) γ hγ_idem).elim
          (fun h => absurd h hγ_ne) id
      have h_left : ((u⁻¹ : (Module.End R (A 0))ˣ).val ∘ₗ β₀) ∘ₗ α₀ = 1 := by
        ext x
        have hba : β₀ (α₀ x) = u.val x := by
          have := congrArg (fun g : Module.End R (A 0) => g x) (hβα.trans hu.symm)
          simpa using this
        simp only [LinearMap.coe_comp, Function.comp_apply]
        rw [hba]
        change ((u⁻¹ : (Module.End R (A 0))ˣ).val * u.val) x = x
        rw [u.inv_mul]
        rfl
      let E₁₁ : A 0 ≃ₗ[R] B (τ 0) :=
        LinearEquiv.ofLinearMap α₀ ((u⁻¹ : (Module.End R (A 0))ˣ).val ∘ₗ β₀) hγ_one h_left
      let e_rest : (⨁ i : Fin k, A i.succ) ≃ₗ[R] (⨁ j : Fin n', B (τ j.succ)) :=
        blockEquivCancel e'' E₁₁ (fun x₁ => rfl)
      obtain ⟨σ', hσ'⟩ := ih (fun i => A i.succ) (fun j => B (τ j.succ))
        (fun i => hA i.succ) (fun j => hB (τ j.succ)) ⟨e_rest⟩
      let σ₀ : Fin (k + 1) ≃ Fin (n' + 1) :=
        { toFun := Fin.cases 0 (fun i => (σ' i).succ)
          invFun := Fin.cases 0 (fun j => (σ'.symm j).succ)
          left_inv := fun i => Fin.cases (by simp) (fun i' => by simp) i
          right_inv := fun j => Fin.cases (by simp) (fun j' => by simp) j }
      refine ⟨σ₀.trans τ, fun i => ?_⟩
      refine Fin.cases (motive := fun i => Nonempty (A i ≃ₗ[R] B ((σ₀.trans τ) i)))
        ⟨E₁₁⟩ (fun i' => ?_) i
      exact hσ' i'

end KrullSchmidt

end

