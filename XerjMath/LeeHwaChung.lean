/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib

@[expose] public section

/-!
# Lee Hwa Chung's Theorem (Symplectic Invariant Alternating Forms)

This file formalizes Lee Hwa Chung's theorem on `Sp(2n, ℝ)`-invariant alternating multilinear
forms on the standard symplectic vector space `V = (Fin n ⊕ Fin n) → ℝ`:

* `stdSymplecticForm`: The standard symplectic bilinear form `ω(x, y) = x ⬝ᵥ (J *ᵥ y)` on `V`,
  preserved by `Matrix.symplecticGroup (Fin n) ℝ`.
* `symplecticPower`: The `m`-th exterior power `ω^{∧ m}` as a `2m`-alternating form on `V`,
  which is `Sp(2n, ℝ)`-invariant and strictly positive on the canonical Darboux tuple
  `[e₀, f₀, ..., e_{m-1}, f_{m-1}]` whenever `m ≤ n`.
* `lee_hwa_chung_odd`: Every `Sp(2n, ℝ)`-invariant alternating `k`-form vanishes when `k` is odd.
* `lee_hwa_chung_even`, `lee_hwa_chung`: Every `Sp(2n, ℝ)`-invariant alternating `2m`-form is
  a scalar multiple `c • symplecticPower n m` of `ω^{∧ m}`, uniquely determined when `m ≤ n`,
  and identically zero when `n < m`.
-/

namespace LeeHwaChung

open Matrix

/-- The standard symplectic space `ℝ^{2n}` indexed by `Fin n ⊕ Fin n`. -/
abbrev SymplecticSpace (n : ℕ) : Type := (Fin n ⊕ Fin n) → ℝ

/-- A multilinear alternating `k`-form on `SymplecticSpace n` is `Sp(2n, ℝ)`-invariant if
`α (fun i => A *ᵥ v i) = α v` for all `A ∈ symplecticGroup (Fin n) ℝ` and `v`. -/
def IsSymplecticInvariant {n k : ℕ}
    (α : AlternatingMap ℝ (SymplecticSpace n) ℝ (Fin k)) : Prop :=
  ∀ (A : symplecticGroup (Fin n) ℝ) (v : Fin k → SymplecticSpace n),
    α (fun i => (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).mulVec (v i)) = α v

/-- The standard symplectic form `ω(x, y) = x ⬝ᵥ (J *ᵥ y)` on `SymplecticSpace n`. -/
def stdSymplecticForm (n : ℕ) (x y : SymplecticSpace n) : ℝ :=
  dotProduct x ((Matrix.J (Fin n) ℝ).mulVec y)

lemma stdSymplecticForm_apply (n : ℕ) (x y : SymplecticSpace n) :
    stdSymplecticForm n x y =
      ∑ i : Fin n, (x (Sum.inr i) * y (Sum.inl i) - x (Sum.inl i) * y (Sum.inr i)) := by
  rw [stdSymplecticForm, dotProduct, Fintype.sum_sum_type]
  have h1 : ∀ i : Fin n, (Matrix.J (Fin n) ℝ).mulVec y (Sum.inl i) = - y (Sum.inr i) := by
    intro i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.J, Matrix.one_apply]
  have h2 : ∀ i : Fin n, (Matrix.J (Fin n) ℝ).mulVec y (Sum.inr i) = y (Sum.inl i) := by
    intro i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.J, Matrix.one_apply]
  simp_rw [h1, h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma stdSymplecticForm_invariant (n : ℕ) (A : symplecticGroup (Fin n) ℝ)
    (x y : SymplecticSpace n) :
    stdSymplecticForm n ((A : Matrix _ _ _).mulVec x) ((A : Matrix _ _ _).mulVec y) =
      stdSymplecticForm n x y := by
  have hA : (A : Matrix _ _ _)ᵀ * Matrix.J (Fin n) ℝ * (A : Matrix _ _ _) =
      Matrix.J (Fin n) ℝ :=
    SymplecticGroup.mem_iff'.mp A.2
  simp only [stdSymplecticForm]
  calc dotProduct ((A : Matrix _ _ _).mulVec x) ((Matrix.J (Fin n) ℝ).mulVec ((A : Matrix _ _ _).mulVec y))
      = dotProduct (vecMul x (A : Matrix _ _ _)ᵀ) ((Matrix.J (Fin n) ℝ).mulVec ((A : Matrix _ _ _).mulVec y)) := by
        rw [Matrix.vecMul_transpose]
    _ = dotProduct x (((A : Matrix _ _ _)ᵀ).mulVec ((Matrix.J (Fin n) ℝ).mulVec ((A : Matrix _ _ _).mulVec y))) := by
        rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct x (((A : Matrix _ _ _)ᵀ * Matrix.J (Fin n) ℝ * (A : Matrix _ _ _)).mulVec y) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct x ((Matrix.J (Fin n) ℝ).mulVec y) := by rw [hA]

lemma stdSymplecticForm_add_left (n : ℕ) (x₁ x₂ y : SymplecticSpace n) :
    stdSymplecticForm n (x₁ + x₂) y = stdSymplecticForm n x₁ y + stdSymplecticForm n x₂ y := by
  simp [stdSymplecticForm, add_dotProduct]

lemma stdSymplecticForm_smul_left (n : ℕ) (r : ℝ) (x y : SymplecticSpace n) :
    stdSymplecticForm n (r • x) y = r * stdSymplecticForm n x y := by
  simp [stdSymplecticForm, smul_dotProduct]

lemma stdSymplecticForm_add_right (n : ℕ) (x y₁ y₂ : SymplecticSpace n) :
    stdSymplecticForm n x (y₁ + y₂) = stdSymplecticForm n x y₁ + stdSymplecticForm n x y₂ := by
  simp [stdSymplecticForm, Matrix.mulVec_add, dotProduct_add]

lemma stdSymplecticForm_smul_right (n : ℕ) (r : ℝ) (x y : SymplecticSpace n) :
    stdSymplecticForm n x (r • y) = r * stdSymplecticForm n x y := by
  simp [stdSymplecticForm, Matrix.mulVec_smul, dotProduct_smul]

/-- The `m`-th exterior power `ω^{∧ m}` of the standard symplectic form on `SymplecticSpace n`,
defined via alternation of the `m`-fold product `∏ r : Fin m, ω(v (2r), v (2r+1))`. -/
noncomputable def symplecticPower (n m : ℕ) :
    AlternatingMap ℝ (SymplecticSpace n) ℝ (Fin (2 * m)) where
  toFun v := ∑ σ : Equiv.Perm (Fin (2 * m)),
    (Equiv.Perm.sign σ : ℝ) *
      ∏ r : Fin m, stdSymplecticForm n (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩))
  map_update_add' := by
    classical
    intro _ v i x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_add]
    congr 1
    let j : Fin (2 * m) := σ⁻¹ i
    have hj_lt := j.isLt
    have hj_ne : ∀ r : Fin m, (⟨2 * r.1, by have := r.isLt; omega⟩ : Fin (2 * m)) ≠
        ⟨2 * r.1 + 1, by have := r.isLt; omega⟩ :=
      fun r h => by have := r.isLt; have hval : 2 * r.1 = 2 * r.1 + 1 := congrArg Fin.val h; omega
    by_cases hj_even : j.1 % 2 = 0
    · let r₀ : Fin m := ⟨j.1 / 2, by omega⟩
      have hr₀ : (⟨2 * r₀.1, by omega⟩ : Fin (2 * m)) = j := by
        ext; dsimp [r₀]; omega
      have h_split : ∀ (z : SymplecticSpace n),
          (∏ r : Fin m, stdSymplecticForm n (Function.update v i z (σ ⟨2 * r.1, by omega⟩))
            (Function.update v i z (σ ⟨2 * r.1 + 1, by omega⟩))) =
          stdSymplecticForm n z (v (σ ⟨2 * r₀.1 + 1, by omega⟩)) *
            ∏ r ∈ Finset.univ.erase r₀,
              stdSymplecticForm n (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩)) := by
        intro z
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        congr 1
        · have h1 : σ ⟨2 * r₀.1, by omega⟩ = i := by
            rw [hr₀]; exact Equiv.apply_symm_apply σ i
          have h2 : σ ⟨2 * r₀.1 + 1, by omega⟩ ≠ i := by
            intro heq
            have : (⟨2 * r₀.1 + 1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            exact hj_ne r₀ (hr₀.trans this.symm)
          simp [h1, h2]
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hr_lt := r.isLt
          have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          have h1 : σ ⟨2 * r.1, by omega⟩ ≠ i := by
            intro heq
            have h_eq : (⟨2 * r.1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            have h_val : 2 * r.1 = j.1 := congrArg Fin.val h_eq
            have : r = r₀ := by ext; dsimp [r₀]; omega
            exact hne this
          have h2 : σ ⟨2 * r.1 + 1, by omega⟩ ≠ i := by
            intro heq
            have h_eq : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            have h_val : 2 * r.1 + 1 = j.1 := congrArg Fin.val h_eq
            omega
          simp [h1, h2]
      rw [h_split (x + y), h_split x, h_split y, stdSymplecticForm_add_left]
      ring
    · let r₀ : Fin m := ⟨j.1 / 2, by omega⟩
      have hr₀ : (⟨2 * r₀.1 + 1, by omega⟩ : Fin (2 * m)) = j := by
        ext; dsimp [r₀]; omega
      have h_split : ∀ (z : SymplecticSpace n),
          (∏ r : Fin m, stdSymplecticForm n (Function.update v i z (σ ⟨2 * r.1, by omega⟩))
            (Function.update v i z (σ ⟨2 * r.1 + 1, by omega⟩))) =
          stdSymplecticForm n (v (σ ⟨2 * r₀.1, by omega⟩)) z *
            ∏ r ∈ Finset.univ.erase r₀,
              stdSymplecticForm n (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩)) := by
        intro z
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        congr 1
        · have h2 : σ ⟨2 * r₀.1 + 1, by omega⟩ = i := by
            rw [hr₀]; exact Equiv.apply_symm_apply σ i
          have h1 : σ ⟨2 * r₀.1, by omega⟩ ≠ i := by
            intro heq
            have : (⟨2 * r₀.1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            exact hj_ne r₀ (this.trans hr₀.symm)
          simp [h1, h2]
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hr_lt := r.isLt
          have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          have h1 : σ ⟨2 * r.1, by omega⟩ ≠ i := by
            intro heq
            have h_eq : (⟨2 * r.1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            have h_val : 2 * r.1 = j.1 := congrArg Fin.val h_eq
            omega
          have h2 : σ ⟨2 * r.1 + 1, by omega⟩ ≠ i := by
            intro heq
            have h_eq : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            have h_val : 2 * r.1 + 1 = j.1 := congrArg Fin.val h_eq
            have : r = r₀ := by ext; dsimp [r₀]; omega
            exact hne this
          simp [h1, h2]
      rw [h_split (x + y), h_split x, h_split y, stdSymplecticForm_add_right]
      ring
  map_update_smul' := by
    classical
    intro _ v i c x
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    let j : Fin (2 * m) := σ⁻¹ i
    have hj_lt := j.isLt
    have hj_ne : ∀ r : Fin m, (⟨2 * r.1, by have := r.isLt; omega⟩ : Fin (2 * m)) ≠
        ⟨2 * r.1 + 1, by have := r.isLt; omega⟩ :=
      fun r h => by have := r.isLt; have hval : 2 * r.1 = 2 * r.1 + 1 := congrArg Fin.val h; omega
    by_cases hj_even : j.1 % 2 = 0
    · let r₀ : Fin m := ⟨j.1 / 2, by omega⟩
      have hr₀ : (⟨2 * r₀.1, by omega⟩ : Fin (2 * m)) = j := by
        ext; dsimp [r₀]; omega
      have h_split : ∀ (z : SymplecticSpace n),
          (∏ r : Fin m, stdSymplecticForm n (Function.update v i z (σ ⟨2 * r.1, by omega⟩))
            (Function.update v i z (σ ⟨2 * r.1 + 1, by omega⟩))) =
          stdSymplecticForm n z (v (σ ⟨2 * r₀.1 + 1, by omega⟩)) *
            ∏ r ∈ Finset.univ.erase r₀,
              stdSymplecticForm n (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩)) := by
        intro z
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        congr 1
        · have h1 : σ ⟨2 * r₀.1, by omega⟩ = i := by
            rw [hr₀]; exact Equiv.apply_symm_apply σ i
          have h2 : σ ⟨2 * r₀.1 + 1, by omega⟩ ≠ i := by
            intro heq
            have : (⟨2 * r₀.1 + 1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            exact hj_ne r₀ (hr₀.trans this.symm)
          simp [h1, h2]
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hr_lt := r.isLt
          have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          have h1 : σ ⟨2 * r.1, by omega⟩ ≠ i := by
            intro heq
            have h_eq : (⟨2 * r.1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            have h_val : 2 * r.1 = j.1 := congrArg Fin.val h_eq
            have : r = r₀ := by ext; dsimp [r₀]; omega
            exact hne this
          have h2 : σ ⟨2 * r.1 + 1, by omega⟩ ≠ i := by
            intro heq
            have h_eq : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            have h_val : 2 * r.1 + 1 = j.1 := congrArg Fin.val h_eq
            omega
          simp [h1, h2]
      rw [h_split (c • x), h_split x, stdSymplecticForm_smul_left]
      simp
      ring
    · let r₀ : Fin m := ⟨j.1 / 2, by omega⟩
      have hr₀ : (⟨2 * r₀.1 + 1, by omega⟩ : Fin (2 * m)) = j := by
        ext; dsimp [r₀]; omega
      have h_split : ∀ (z : SymplecticSpace n),
          (∏ r : Fin m, stdSymplecticForm n (Function.update v i z (σ ⟨2 * r.1, by omega⟩))
            (Function.update v i z (σ ⟨2 * r.1 + 1, by omega⟩))) =
          stdSymplecticForm n (v (σ ⟨2 * r₀.1, by omega⟩)) z *
            ∏ r ∈ Finset.univ.erase r₀,
              stdSymplecticForm n (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩)) := by
        intro z
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        congr 1
        · have h2 : σ ⟨2 * r₀.1 + 1, by omega⟩ = i := by
            rw [hr₀]; exact Equiv.apply_symm_apply σ i
          have h1 : σ ⟨2 * r₀.1, by omega⟩ ≠ i := by
            intro heq
            have : (⟨2 * r₀.1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            exact hj_ne r₀ (this.trans hr₀.symm)
          simp [h1, h2]
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hr_lt := r.isLt
          have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          have h1 : σ ⟨2 * r.1, by omega⟩ ≠ i := by
            intro heq
            have h_eq : (⟨2 * r.1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            have h_val : 2 * r.1 = j.1 := congrArg Fin.val h_eq
            omega
          have h2 : σ ⟨2 * r.1 + 1, by omega⟩ ≠ i := by
            intro heq
            have h_eq : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)) = j := by simp [j, ← heq]
            have h_val : 2 * r.1 + 1 = j.1 := congrArg Fin.val h_eq
            have : r = r₀ := by ext; dsimp [r₀]; omega
            exact hne this
          simp [h1, h2]
      rw [h_split (c • x), h_split x, stdSymplecticForm_smul_right]
      simp
      ring
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    let τ : Equiv.Perm (Fin (2 * m)) := Equiv.swap i j
    have h_v_tau : ∀ x : Fin (2 * m), v (τ x) = v x := fun x => by
      by_cases hxi : x = i
      · subst hxi; simp [τ, Equiv.swap_apply_left, hv]
      · by_cases hxj : x = j
        · subst hxj; simp [τ, Equiv.swap_apply_right, hv]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hxi hxj]
    let f : Equiv.Perm (Fin (2 * m)) → ℝ := fun σ =>
      (Equiv.Perm.sign σ : ℝ) *
        ∏ r : Fin m, stdSymplecticForm n (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩))
    have h_neg : ∀ σ : Equiv.Perm (Fin (2 * m)), f (τ * σ) = -f σ := by
      intro σ
      have h_sign : (Equiv.Perm.sign (τ * σ) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
        simp
      have h_prod : (∏ r : Fin m, stdSymplecticForm n (v ((τ * σ) ⟨2 * r.1, by omega⟩))
          (v ((τ * σ) ⟨2 * r.1 + 1, by omega⟩))) =
          ∏ r : Fin m, stdSymplecticForm n (v (σ ⟨2 * r.1, by omega⟩))
            (v (σ ⟨2 * r.1 + 1, by omega⟩)) := by
        refine Finset.prod_congr rfl fun r _ => ?_
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, h_v_tau]
      simp only [f, h_sign, h_prod, neg_mul]
    have h_sum_eq : ∑ σ : Equiv.Perm (Fin (2 * m)), f (τ * σ) =
        ∑ σ : Equiv.Perm (Fin (2 * m)), f σ :=
      Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl
    have h_sum_neg : ∑ σ : Equiv.Perm (Fin (2 * m)), f (τ * σ) =
        - ∑ σ : Equiv.Perm (Fin (2 * m)), f σ := by
      simp_rw [h_neg, Finset.sum_neg_distrib]
    linarith

theorem symplecticPower_invariant (n m : ℕ) :
    IsSymplecticInvariant (symplecticPower n m) := by
  intro A v
  simp only [symplecticPower, AlternatingMap.coe_mk]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  exact stdSymplecticForm_invariant n A _ _

/-- The canonical Darboux tuple `[e₀, f₀, ..., e_{m-1}, f_{m-1}]` for `m ≤ n`. -/
def darbouxTuple (n m : ℕ) (hm : m ≤ n) : Fin (2 * m) → SymplecticSpace n :=
  fun i =>
    if i.1 % 2 = 0 then Pi.single (Sum.inr ⟨i.1 / 2, by omega⟩) 1
    else Pi.single (Sum.inl ⟨i.1 / 2, by omega⟩) 1

lemma symplecticPower_darboux_pos (n m : ℕ) (hm : m ≤ n) :
    0 < symplecticPower n m (darbouxTuple n m hm) := by
  classical
  let f : Equiv.Perm (Fin (2 * m)) → ℝ := fun σ =>
    (Equiv.Perm.sign σ : ℝ) *
      ∏ r : Fin m, stdSymplecticForm n
        (darbouxTuple n m hm (σ ⟨2 * r.1, by omega⟩))
        (darbouxTuple n m hm (σ ⟨2 * r.1 + 1, by omega⟩))
  have h_one : f 1 = 1 := by
    simp only [f, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
      Equiv.Perm.coe_one, id_eq]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [stdSymplecticForm_apply]
    simp only [darbouxTuple, Nat.mul_mod_right, ↓reduceIte, Nat.add_mod,
      zero_add, Nat.add_div (by norm_num : 0 < 2), Nat.mul_div_right _ (by norm_num : 0 < 2),
      Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      mul_ite, mul_one, mul_zero, sub_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have h_nonneg : ∀ σ : Equiv.Perm (Fin (2 * m)), 0 ≤ f σ := by
    intro σ
    by_cases h_pair : ∀ r : Fin m,
        (σ ⟨2 * r.1, by omega⟩).1 / 2 = (σ ⟨2 * r.1 + 1, by omega⟩).1 / 2 ∧
        (σ ⟨2 * r.1, by omega⟩).1 % 2 ≠ (σ ⟨2 * r.1 + 1, by omega⟩).1 % 2
    · -- Every pair `r` matches `(e_{π r}, f_{π r})` or `(f_{π r}, e_{π r})`
      let π_fun : Fin m → Fin m := fun r => ⟨(σ ⟨2 * r.1, by omega⟩).1 / 2, by omega⟩
      have hπ_inj : Function.Injective π_fun := by
        intro r₁ r₂ h_eq
        have h_val : (σ ⟨2 * r₁.1, by omega⟩).1 / 2 = (σ ⟨2 * r₂.1, by omega⟩).1 / 2 :=
          congrArg Fin.val h_eq
        by_contra hne
        have hr₁ := r₁.isLt
        have hr₂ := r₂.isLt
        have hlt1 := (σ ⟨2 * r₁.1, by omega⟩).isLt
        have hlt2 := (σ ⟨2 * r₁.1 + 1, by omega⟩).isLt
        have hlt3 := (σ ⟨2 * r₂.1, by omega⟩).isLt
        have hlt4 := (σ ⟨2 * r₂.1 + 1, by omega⟩).isLt
        have h_ne1 : (σ ⟨2 * r₁.1, by omega⟩).1 ≠ (σ ⟨2 * r₂.1, by omega⟩).1 :=
          Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by intro h; dsimp at h; apply hne; ext; omega)))
        have h_ne2 : (σ ⟨2 * r₁.1, by omega⟩).1 ≠ (σ ⟨2 * r₂.1 + 1, by omega⟩).1 :=
          Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by intro h; dsimp at h; omega)))
        have h_ne3 : (σ ⟨2 * r₁.1 + 1, by omega⟩).1 ≠ (σ ⟨2 * r₂.1, by omega⟩).1 :=
          Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by intro h; dsimp at h; omega)))
        have h_ne4 : (σ ⟨2 * r₁.1 + 1, by omega⟩).1 ≠ (σ ⟨2 * r₂.1 + 1, by omega⟩).1 :=
          Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by intro h; dsimp at h; apply hne; ext; omega)))
        have hp1_div := (h_pair r₁).1
        have hp2_div := (h_pair r₂).1
        have hp1 := (h_pair r₁).2
        have hp2 := (h_pair r₂).2
        have hmod1 : (σ ⟨2 * r₁.1, by omega⟩).1 % 2 = 0 ∨ (σ ⟨2 * r₁.1, by omega⟩).1 % 2 = 1 :=
          Nat.mod_two_eq_zero_or_one _
        have hmod2 : (σ ⟨2 * r₂.1, by omega⟩).1 % 2 = 0 ∨ (σ ⟨2 * r₂.1, by omega⟩).1 % 2 = 1 :=
          Nat.mod_two_eq_zero_or_one _
        omega
      let π : Equiv.Perm (Fin m) := Equiv.ofBijective π_fun
        ((Fintype.bijective_iff_injective_and_card π_fun).mpr ⟨hπ_inj, rfl⟩)
      -- `liftπ` is an even permutation (proven by `Equiv.Perm.swap_induction_on` on `π`)
      let liftFun : Equiv.Perm (Fin m) → Equiv.Perm (Fin (2 * m)) := fun ρ =>
        { toFun := fun i =>
            if i.1 % 2 = 0 then ⟨2 * (ρ ⟨i.1 / 2, by omega⟩).1, by omega⟩
            else ⟨2 * (ρ ⟨i.1 / 2, by omega⟩).1 + 1, by omega⟩
          invFun := fun i =>
            if i.1 % 2 = 0 then ⟨2 * (ρ⁻¹ ⟨i.1 / 2, by omega⟩).1, by omega⟩
            else ⟨2 * (ρ⁻¹ ⟨i.1 / 2, by omega⟩).1 + 1, by omega⟩
          left_inv := fun i => by
            ext
            by_cases hi : i.1 % 2 = 0
            · simp [hi, Nat.mul_div_right _ (by norm_num : 0 < 2)]; omega
            · have hi1 : i.1 % 2 = 1 := by omega
              simp [hi1, Nat.add_div (by norm_num : 0 < 2),
                Nat.mul_div_right _ (by norm_num : 0 < 2)]; omega
          right_inv := fun i => by
            ext
            by_cases hi : i.1 % 2 = 0
            · simp [hi, Nat.mul_div_right _ (by norm_num : 0 < 2)]; omega
            · have hi1 : i.1 % 2 = 1 := by omega
              simp [hi1, Nat.add_div (by norm_num : 0 < 2),
                Nat.mul_div_right _ (by norm_num : 0 < 2)]; omega }
      have h_lift_mul : ∀ ρ₁ ρ₂ : Equiv.Perm (Fin m),
          liftFun (ρ₁ * ρ₂) = liftFun ρ₁ * liftFun ρ₂ := by
        intro ρ₁ ρ₂; ext i
        by_cases hi : i.1 % 2 = 0
        · simp [liftFun, hi, Nat.mul_div_right _ (by norm_num : 0 < 2)]
        · have hi1 : i.1 % 2 = 1 := by omega
          simp [liftFun, hi1, Nat.add_div (by norm_num : 0 < 2),
            Nat.mul_div_right _ (by norm_num : 0 < 2)]
      have h_lift_sign : ∀ ρ : Equiv.Perm (Fin m), Equiv.Perm.sign (liftFun ρ) = 1 := by
        intro ρ
        induction ρ using Equiv.Perm.swap_induction_on with
        | one =>
          have h_one_eq : liftFun 1 = 1 := by
            ext i
            by_cases hi : i.1 % 2 = 0 <;> simp [liftFun, hi] <;> omega
          rw [h_one_eq, Equiv.Perm.sign_one]
        | swap_mul ρ a b hab ih =>
          have ha_lt := a.isLt
          have hb_lt := b.isLt
          rw [h_lift_mul, Equiv.Perm.sign_mul, ih, mul_one]
          have h_swap : liftFun (Equiv.swap a b) =
              Equiv.swap ⟨2 * a.1, by omega⟩ ⟨2 * b.1, by omega⟩ *
              Equiv.swap ⟨2 * a.1 + 1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩ := by
            ext i
            have hi_lt := i.isLt
            by_cases hi : i.1 % 2 = 0
            · by_cases hia : i.1 / 2 = a.1
              · have hi_eq : i = ⟨2 * a.1, by omega⟩ := Fin.ext (by dsimp; omega)
                have hne1 : (⟨2 * a.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * a.1 + 1, by omega⟩ :=
                  Fin.ne_of_val_ne (by dsimp; omega)
                have hne2 : (⟨2 * a.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * b.1 + 1, by omega⟩ :=
                  Fin.ne_of_val_ne (by dsimp; omega)
                rw [hi_eq]
                simp [liftFun, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                  Nat.mul_div_right _ (by norm_num : 0 < 2)]
              · by_cases hib : i.1 / 2 = b.1
                · have hi_eq : i = ⟨2 * b.1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have hne1 : (⟨2 * b.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * a.1 + 1, by omega⟩ :=
                    Fin.ne_of_val_ne (by dsimp; omega)
                  have hne2 : (⟨2 * b.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * b.1 + 1, by omega⟩ :=
                    Fin.ne_of_val_ne (by dsimp; omega)
                  rw [hi_eq]
                  simp [liftFun, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                    Nat.mul_div_right _ (by norm_num : 0 < 2)]
                · have hne1 : i ≠ ⟨2 * a.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  have hne2 : i ≠ ⟨2 * b.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  have hne3 : i ≠ ⟨2 * a.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  have hne4 : i ≠ ⟨2 * b.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  simp [liftFun, hi,
                    Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne3 hne4,
                    Equiv.swap_apply_of_ne_of_ne
                      ((by intro h; apply hia; exact congrArg Fin.val h) : (⟨i.1 / 2, by omega⟩ : Fin m) ≠ a)
                      ((by intro h; apply hib; exact congrArg Fin.val h) : (⟨i.1 / 2, by omega⟩ : Fin m) ≠ b)]
                  omega
            · have hi1 : i.1 % 2 = 1 := by omega
              by_cases hia : i.1 / 2 = a.1
              · have hi_eq : i = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have hne1 : (⟨2 * b.1 + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * a.1, by omega⟩ :=
                  Fin.ne_of_val_ne (by dsimp; omega)
                have hne2 : (⟨2 * b.1 + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * b.1, by omega⟩ :=
                  Fin.ne_of_val_ne (by dsimp; omega)
                rw [hi_eq]
                simp [liftFun, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                  Nat.add_div (by norm_num : 0 < 2), Nat.mul_div_right _ (by norm_num : 0 < 2)]
              · by_cases hib : i.1 / 2 = b.1
                · have hi_eq : i = ⟨2 * b.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have hne1 : (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * a.1, by omega⟩ :=
                    Fin.ne_of_val_ne (by dsimp; omega)
                  have hne2 : (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * b.1, by omega⟩ :=
                    Fin.ne_of_val_ne (by dsimp; omega)
                  rw [hi_eq]
                  simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                    Nat.add_div (by norm_num : 0 < 2), Nat.mul_div_right _ (by norm_num : 0 < 2),
                    liftFun]
                · have hne1 : i ≠ ⟨2 * a.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  have hne2 : i ≠ ⟨2 * b.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  have hne3 : i ≠ ⟨2 * a.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  have hne4 : i ≠ ⟨2 * b.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  simp [liftFun, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                    Equiv.swap_apply_of_ne_of_ne hne3 hne4,
                    Equiv.swap_apply_of_ne_of_ne
                      ((by intro h; apply hia; exact congrArg Fin.val h) : (⟨i.1 / 2, by omega⟩ : Fin m) ≠ a)
                      ((by intro h; apply hib; exact congrArg Fin.val h) : (⟨i.1 / 2, by omega⟩ : Fin m) ≠ b)]
                  simp [hi]; omega
          have hne_even : (⟨2 * a.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * b.1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; intro h; apply hab; ext; omega)
          have hne_odd : (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * b.1 + 1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; intro h; apply hab; ext; omega)
          rw [h_swap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne_even,
            Equiv.Perm.sign_swap hne_odd]
          simp
      -- Express `σ` as `(liftFun π) * τ` where `τ` flips pairs with `(σ (2r)).1 % 2 = 1`
      let τ : Equiv.Perm (Fin (2 * m)) :=
        { toFun := fun i =>
            if (σ ⟨2 * (i.1 / 2), by omega⟩).1 % 2 = 0 then i
            else if i.1 % 2 = 0 then ⟨2 * (i.1 / 2) + 1, by omega⟩
            else ⟨2 * (i.1 / 2), by omega⟩
          invFun := fun i =>
            if (σ ⟨2 * (i.1 / 2), by omega⟩).1 % 2 = 0 then i
            else if i.1 % 2 = 0 then ⟨2 * (i.1 / 2) + 1, by omega⟩
            else ⟨2 * (i.1 / 2), by omega⟩
          left_inv := fun i => by
            ext
            by_cases hs : (σ ⟨2 * (i.1 / 2), by omega⟩).1 % 2 = 0 <;>
              by_cases hi : i.1 % 2 = 0 <;>
              simp [hs, hi, Nat.add_div (by norm_num : 0 < 2),
                Nat.mul_div_right _ (by norm_num : 0 < 2)] <;> omega
          right_inv := fun i => by
            ext
            by_cases hs : (σ ⟨2 * (i.1 / 2), by omega⟩).1 % 2 = 0 <;>
              by_cases hi : i.1 % 2 = 0 <;>
              simp [hs, hi, Nat.add_div (by norm_num : 0 < 2),
                Nat.mul_div_right _ (by norm_num : 0 < 2)] <;> omega }
      have h_σ_eq : σ = liftFun π * τ := by
        ext i
        have hi_lt := i.isLt
        have h_r_lt : i.1 / 2 < m := by omega
        have hlt1 := (σ ⟨2 * (i.1 / 2), by omega⟩).isLt
        have hlt2 := (σ ⟨2 * (i.1 / 2) + 1, by omega⟩).isLt
        by_cases hs : (σ ⟨2 * (i.1 / 2), by omega⟩).1 % 2 = 0 <;>
          by_cases hi : i.1 % 2 = 0
        · have hi_eq : i = ⟨2 * (i.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq]
          simp [liftFun, τ, hs, π, π_fun, Nat.mul_div_right _ (by norm_num : 0 < 2)]
          omega
        · have hi_eq : i = ⟨2 * (i.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hp := h_pair ⟨i.1 / 2, h_r_lt⟩
          dsimp only at hp
          rw [hi_eq]
          simp [liftFun, τ, hs, π, π_fun, Nat.add_div (by norm_num : 0 < 2),
            Nat.mul_div_right _ (by norm_num : 0 < 2)]
          omega
        · have hi_eq : i = ⟨2 * (i.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
          have hp := h_pair ⟨i.1 / 2, h_r_lt⟩
          dsimp only at hp
          rw [hi_eq]
          simp [liftFun, τ, hs, π, π_fun, Nat.add_div (by norm_num : 0 < 2),
            Nat.mul_div_right _ (by norm_num : 0 < 2)]
          omega
        · have hi_eq : i = ⟨2 * (i.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hp := h_pair ⟨i.1 / 2, h_r_lt⟩
          dsimp only at hp
          rw [hi_eq]
          simp [liftFun, τ, hs, π, π_fun, Nat.add_div (by norm_num : 0 < 2),
            Nat.mul_div_right _ (by norm_num : 0 < 2)]
          omega
      -- Compute `f σ` directly: `sign τ` equals `(-1) ^ flipSet.card`
      let flipSet := Finset.univ.filter fun r : Fin m => (σ ⟨2 * r.1, by omega⟩).1 % 2 ≠ 0
      let flipPerm (S : Finset (Fin m)) : Equiv.Perm (Fin (2 * m)) :=
        { toFun := fun i =>
            if (⟨i.1 / 2, by omega⟩ : Fin m) ∈ S then
              if i.1 % 2 = 0 then ⟨2 * (i.1 / 2) + 1, by omega⟩
              else ⟨2 * (i.1 / 2), by omega⟩
            else i
          invFun := fun i =>
            if (⟨i.1 / 2, by omega⟩ : Fin m) ∈ S then
              if i.1 % 2 = 0 then ⟨2 * (i.1 / 2) + 1, by omega⟩
              else ⟨2 * (i.1 / 2), by omega⟩
            else i
          left_inv := fun i => by
            ext
            by_cases hS : (⟨i.1 / 2, by omega⟩ : Fin m) ∈ S <;>
              by_cases hi : i.1 % 2 = 0 <;>
              simp [hS, hi, Nat.add_div (by norm_num : 0 < 2),
                Nat.mul_div_right _ (by norm_num : 0 < 2)] <;> omega
          right_inv := fun i => by
            ext
            by_cases hS : (⟨i.1 / 2, by omega⟩ : Fin m) ∈ S <;>
              by_cases hi : i.1 % 2 = 0 <;>
              simp [hS, hi, Nat.add_div (by norm_num : 0 < 2),
                Nat.mul_div_right _ (by norm_num : 0 < 2)] <;> omega }
      have h_flip_sign : ∀ S : Finset (Fin m),
          Equiv.Perm.sign (flipPerm S) = (-1 : ℤˣ) ^ S.card := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          have h1 : flipPerm ∅ = 1 := by ext i; simp [flipPerm]
          simp [h1]
        | @insert a S ha ih =>
          have h_eq : flipPerm (insert a S) =
              Equiv.swap (⟨2 * a.1, by omega⟩ : Fin (2 * m)) ⟨2 * a.1 + 1, by omega⟩ *
              flipPerm S := by
            ext i
            have ha_lt := a.isLt
            have hi_lt := i.isLt
            by_cases hia : (⟨i.1 / 2, by omega⟩ : Fin m) = a
            · have hia_val : i.1 / 2 = a.1 := congrArg Fin.val hia
              have ha_not : (⟨i.1 / 2, by omega⟩ : Fin m) ∉ S := by rwa [hia]
              by_cases hi : i.1 % 2 = 0
              · have hi_eq : i = ⟨2 * a.1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hi_eq]
                simp [flipPerm, ha, Fin.eta, Nat.mul_div_right _ (by norm_num : 0 < 2)]
              · have hi_eq : i = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hi_eq]
                simp [flipPerm, ha, Fin.eta, Nat.add_div (by norm_num : 0 < 2),
                  Nat.mul_div_right _ (by norm_num : 0 < 2)]
            · have hia_val : i.1 / 2 ≠ a.1 := fun h => hia (Fin.ext h)
              have hne1 : i ≠ ⟨2 * a.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
              have hne2 : i ≠ ⟨2 * a.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
              by_cases hS : (⟨i.1 / 2, by omega⟩ : Fin m) ∈ S
              · by_cases hi : i.1 % 2 = 0
                · have hne3 : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * m)) ≠
                      ⟨2 * a.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  have hne4 : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * m)) ≠
                      ⟨2 * a.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  simp [flipPerm, hia, hS, hi, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
                · have hne3 : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * m)) ≠
                      ⟨2 * a.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  have hne4 : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * m)) ≠
                      ⟨2 * a.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                  simp [flipPerm, hia, hS, hi, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
              · simp [flipPerm, hia, hS, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          have ha_lt := a.isLt
          have hne : (⟨2 * a.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * a.1 + 1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; omega)
          rw [h_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne, ih,
            Finset.card_insert_of_notMem ha, pow_add, pow_one, mul_comm]
      have h_τ_eq : τ = flipPerm flipSet := by
        ext i
        have hi_lt := i.isLt
        by_cases h : (σ ⟨2 * (i.1 / 2), by omega⟩).1 % 2 = 0
        · simp [τ, flipPerm, flipSet, h]
        · have h1 : (σ ⟨2 * (i.1 / 2), by omega⟩).1 % 2 = 1 := by omega
          simp [τ, flipPerm, flipSet, h1]
      have h_sign_σ : (Equiv.Perm.sign σ : ℝ) = (-1 : ℝ) ^ flipSet.card := by
        rw [h_σ_eq, Equiv.Perm.sign_mul, h_lift_sign, one_mul, h_τ_eq, h_flip_sign]
        simp
      have h_prod_ω : (∏ r : Fin m, stdSymplecticForm n
          (darbouxTuple n m hm (σ ⟨2 * r.1, by omega⟩))
          (darbouxTuple n m hm (σ ⟨2 * r.1 + 1, by omega⟩))) =
          (-1 : ℝ) ^ flipSet.card := by
        have h_term : ∀ r : Fin m, stdSymplecticForm n
            (darbouxTuple n m hm (σ ⟨2 * r.1, by omega⟩))
            (darbouxTuple n m hm (σ ⟨2 * r.1 + 1, by omega⟩)) =
            if r ∈ flipSet then (-1 : ℝ) else 1 := by
          intro r
          have hp := h_pair r
          have hlt_r := (σ ⟨2 * r.1, by have := r.isLt; omega⟩).isLt
          rw [stdSymplecticForm_apply]
          by_cases hr : r ∈ flipSet
          · have hr1 : (σ ⟨2 * r.1, by omega⟩).1 % 2 ≠ 0 := (Finset.mem_filter.mp hr).2
            have hr2 : (σ ⟨2 * r.1 + 1, by omega⟩).1 % 2 = 0 := by omega
            simp only [hr, ↓reduceIte]
            have h_sum_eq : ∑ i : Fin n,
                (darbouxTuple n m hm (σ ⟨2 * r.1, by omega⟩) (Sum.inr i) *
                  darbouxTuple n m hm (σ ⟨2 * r.1 + 1, by omega⟩) (Sum.inl i) -
                 darbouxTuple n m hm (σ ⟨2 * r.1, by omega⟩) (Sum.inl i) *
                  darbouxTuple n m hm (σ ⟨2 * r.1 + 1, by omega⟩) (Sum.inr i)) =
                ∑ i : Fin n, if i = ⟨(σ ⟨2 * r.1, by omega⟩).1 / 2, by omega⟩ then (-1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [darbouxTuple, hr1, ↓reduceIte, hr2, Pi.single_apply, Fin.ext_iff]
              by_cases hi : i.1 = (σ ⟨2 * r.1, by omega⟩).1 / 2
              · rw [hp.1] at hi; simp [hi, hp.1, Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
              · rw [hp.1] at hi; simp [hi, hp.1, Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
            rw [h_sum_eq, Finset.sum_ite_eq' Finset.univ]
            simp
          · have hr1 : (σ ⟨2 * r.1, by omega⟩).1 % 2 = 0 := by
              by_contra hne
              exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
            have hr2 : (σ ⟨2 * r.1 + 1, by omega⟩).1 % 2 ≠ 0 := by omega
            simp only [hr, ↓reduceIte]
            have h_sum_eq : ∑ i : Fin n,
                (darbouxTuple n m hm (σ ⟨2 * r.1, by omega⟩) (Sum.inr i) *
                  darbouxTuple n m hm (σ ⟨2 * r.1 + 1, by omega⟩) (Sum.inl i) -
                 darbouxTuple n m hm (σ ⟨2 * r.1, by omega⟩) (Sum.inl i) *
                  darbouxTuple n m hm (σ ⟨2 * r.1 + 1, by omega⟩) (Sum.inr i)) =
                ∑ i : Fin n, if i = ⟨(σ ⟨2 * r.1, by omega⟩).1 / 2, by omega⟩ then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [darbouxTuple, hr1, ↓reduceIte, hr2, Pi.single_apply, Fin.ext_iff]
              by_cases hi : i.1 = (σ ⟨2 * r.1, by omega⟩).1 / 2
              · rw [hp.1] at hi; simp [hp.1, Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
              · rw [hp.1] at hi; simp [hp.1, Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
            rw [h_sum_eq, Finset.sum_ite_eq' Finset.univ]
            simp
        simp_rw [h_term, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hf_eq : f σ = 1 := by
        simp only [f, h_sign_σ, h_prod_ω]
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [hf_eq]
      norm_num
    · push Not at h_pair
      obtain ⟨r₀, hr₀⟩ := h_pair
      have hlt1 := (σ ⟨2 * r₀.1, by have := r₀.isLt; omega⟩).isLt
      have hlt2 := (σ ⟨2 * r₀.1 + 1, by have := r₀.isLt; omega⟩).isLt
      have h_zero : stdSymplecticForm n
          (darbouxTuple n m hm (σ ⟨2 * r₀.1, by omega⟩))
          (darbouxTuple n m hm (σ ⟨2 * r₀.1 + 1, by omega⟩)) = 0 := by
        rw [stdSymplecticForm_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h1 : (σ ⟨2 * r₀.1, by omega⟩).1 % 2 = 0 <;>
          by_cases h2 : (σ ⟨2 * r₀.1 + 1, by omega⟩).1 % 2 = 0 <;>
          simp [darbouxTuple, h1, h2, Pi.single_apply]
        · intro h_eq1 h_eq2
          have h_div : (σ ⟨2 * r₀.1, by omega⟩).1 / 2 = (σ ⟨2 * r₀.1 + 1, by omega⟩).1 / 2 := by
            have := congrArg Fin.val h_eq1
            have := congrArg Fin.val h_eq2
            dsimp at *
            omega
          have h_mod := hr₀ h_div
          omega
        · intro h_eq1 h_eq2
          have h_div : (σ ⟨2 * r₀.1, by omega⟩).1 / 2 = (σ ⟨2 * r₀.1 + 1, by omega⟩).1 / 2 := by
            have := congrArg Fin.val h_eq1
            have := congrArg Fin.val h_eq2
            dsimp at *
            omega
          have h_mod := hr₀ h_div
          omega
      have h_prod_zero : ∏ r : Fin m, stdSymplecticForm n
          (darbouxTuple n m hm (σ ⟨2 * r.1, by omega⟩))
          (darbouxTuple n m hm (σ ⟨2 * r.1 + 1, by omega⟩)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) h_zero
      simp [f, h_prod_zero]
  change 0 < ∑ σ : Equiv.Perm (Fin (2 * m)), f σ
  calc (0 : ℝ) < 1 := one_pos
    _ = f 1 := h_one.symm
    _ ≤ ∑ σ : Equiv.Perm (Fin (2 * m)), f σ :=
        Finset.single_le_sum (fun σ _ => h_nonneg σ) (Finset.mem_univ 1)

lemma IsSymplecticInvariant.sub {n k : ℕ}
    {α β : AlternatingMap ℝ (SymplecticSpace n) ℝ (Fin k)}
    (hα : IsSymplecticInvariant α) (hβ : IsSymplecticInvariant β) :
    IsSymplecticInvariant (α - β) := by
  intro A v
  simp only [sub_apply, hα A v, hβ A v]

lemma IsSymplecticInvariant.smul {n k : ℕ} (c : ℝ)
    {α : AlternatingMap ℝ (SymplecticSpace n) ℝ (Fin k)}
    (hα : IsSymplecticInvariant α) :
    IsSymplecticInvariant (c • α) := by
  intro A v
  simp only [smul_apply, hα A v]

/-- **Lee Hwa Chung's Theorem (odd degree)**: every `Sp(2n, ℝ)`-invariant alternating `k`-form
on `ℝ^{2n}` vanishes when `k` is odd. -/
theorem lee_hwa_chung_odd {n k : ℕ} (hk : Odd k)
    (α : AlternatingMap ℝ (SymplecticSpace n) ℝ (Fin k))
    (hα : IsSymplecticInvariant α) :
    α = 0 := by
  let A : symplecticGroup (Fin n) ℝ := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  ext v
  have h1 : α (fun i => (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).mulVec (v i)) = α v :=
    hα A v
  have h2 : (fun i => (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).mulVec (v i)) =
      fun i => (-1 : ℝ) • v i := by
    ext i a
    simp [A, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [h2] at h1
  have h3 : α (fun i => (-1 : ℝ) • v i) = (∏ _ : Fin k, (-1 : ℝ)) • α v := by
    change α.toMultilinearMap (fun i => (-1 : ℝ) • v i) = _
    exact α.toMultilinearMap.map_smul_univ (fun _ => (-1 : ℝ)) v
  rw [h3, Finset.prod_const, Finset.card_fin, hk.neg_one_pow, smul_eq_mul, neg_one_mul] at h1
  simp only [zero_apply]
  linarith

/-- Symplectic diagonal matrix scaling `e_i` by `2` and `f_i` by `1/2`, leaving other basis
vectors fixed. -/
noncomputable def symplecticDiagMatrix (n : ℕ) (i : Fin n) : symplecticGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal fun a => match a with
      | Sum.inl j => if j = i then 2 else 1
      | Sum.inr j => if j = i then (1 / 2 : ℝ) else 1, by
    rw [SymplecticGroup.mem_iff']
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [Matrix.mul_apply, Matrix.J, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.diagonal_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] <;>
      split_ifs <;> simp_all⟩

lemma symplecticDiagMatrix_mulVec_basis (n : ℕ) (i : Fin n) (a : Fin n ⊕ Fin n) :
    (symplecticDiagMatrix n i : Matrix _ _ _).mulVec (Pi.basisFun ℝ (Fin n ⊕ Fin n) a) =
      match a with
      | Sum.inl j => if j = i then (2 : ℝ) • Pi.basisFun ℝ (Fin n ⊕ Fin n) a else Pi.basisFun ℝ (Fin n ⊕ Fin n) a
      | Sum.inr j => if j = i then (1 / 2 : ℝ) • Pi.basisFun ℝ (Fin n ⊕ Fin n) a else Pi.basisFun ℝ (Fin n ⊕ Fin n) a := by
  ext b
  rcases a with j | j <;> rcases b with k | k <;>
    simp [symplecticDiagMatrix, Matrix.mulVec_diagonal, Pi.basisFun_apply, Pi.single_apply] <;>
    by_cases hji : j = i <;> by_cases hjk : j = k <;> simp [hji, hjk] <;>
    by_cases hki : k = i <;> simp [hki] <;>
      (try exact Ne.symm hji) <;> exact Ne.symm hjk

/-- Symplectic permutation matrix induced by `π : Equiv.Perm (Fin n)` acting simultaneously on
both Lagrangian subspaces `Fin n ⊕ Fin n`. -/
def symplecticPermMatrix (n : ℕ) (π : Equiv.Perm (Fin n)) : symplecticGroup (Fin n) ℝ :=
  ⟨Matrix.of fun a b => if b = Equiv.sumCongr π π a then 1 else 0, by
    rw [SymplecticGroup.mem_iff']
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, eq_comm, ← Equiv.symm_apply_eq (e := π),
        Finset.mem_univ, ↓reduceIte]⟩

lemma symplecticPermMatrix_mulVec_basis (n : ℕ) (π : Equiv.Perm (Fin n)) (a : Fin n ⊕ Fin n) :
    (symplecticPermMatrix n π : Matrix _ _ _).mulVec (Pi.basisFun ℝ (Fin n ⊕ Fin n) a) =
      Pi.basisFun ℝ (Fin n ⊕ Fin n) (Equiv.sumCongr π.symm π.symm a) := by
  ext b
  simp only [symplecticPermMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.basisFun_apply, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · rcases a with j | j <;> rcases b with k | k <;>
      simp [Equiv.sumCongr_apply, Equiv.eq_symm_apply, eq_comm]
  · intro x _ hx
    simp [hx]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private def darbouxIdx (n m : ℕ) (hm : m ≤ n) : Fin (2 * m) → Fin n ⊕ Fin n :=
  fun i =>
    if i.1 % 2 = 0 then Sum.inr ⟨i.1 / 2, by omega⟩
    else Sum.inl ⟨i.1 / 2, by omega⟩

private lemma darbouxIdx_injective (n m : ℕ) (hm : m ≤ n) :
    Function.Injective (darbouxIdx n m hm) := by
  intro i j hij
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  dsimp [darbouxIdx] at hij
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;>
    simp only [hi, hj, ↓reduceIte] at hij
  · ext; have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val (Sum.inr.inj hij); omega
  · cases hij
  · cases hij
  · ext
    have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val (Sum.inl.inj hij)
    have h1 : i.1 = 2 * (i.1 / 2) + 1 := by omega
    have h2 : j.1 = 2 * (j.1 / 2) + 1 := by omega
    omega

private lemma darbouxTuple_eq_basis (n m : ℕ) (hm : m ≤ n) :
    darbouxTuple n m hm = fun i => Pi.basisFun ℝ (Fin n ⊕ Fin n) (darbouxIdx n m hm i) := by
  ext i a
  by_cases hi : i.1 % 2 = 0 <;> simp [darbouxTuple, darbouxIdx, Pi.basisFun_apply, hi]

/-- **Lee Hwa Chung's Theorem (even degree)**: every `Sp(2n, ℝ)`-invariant alternating `2m`-form
on `ℝ^{2n}` is a scalar multiple `c • symplecticPower n m` of `ω^{∧ m}`, uniquely determined
when `m ≤ n`, and identically zero when `n < m`. -/
theorem lee_hwa_chung_even {n m : ℕ}
    (α : AlternatingMap ℝ (SymplecticSpace n) ℝ (Fin (2 * m)))
    (hα : IsSymplecticInvariant α) :
    (∃ c : ℝ, α = c • symplecticPower n m) ∧
      (m ≤ n → ∃! c : ℝ, α = c • symplecticPower n m) ∧
      (n < m → α = 0) := by
  classical
  have h_gt : n < m → α = 0 := by
    intro hnm
    have h_zero : ∀ g : Fin (2 * m) → Fin n ⊕ Fin n,
        α (fun r => Pi.basisFun ℝ (Fin n ⊕ Fin n) (g r)) = 0 := by
      intro g
      have h_not_inj : ¬ Function.Injective g := by
        intro hinj
        have hle := Fintype.card_le_of_injective g hinj
        simp only [Fintype.card_fin, Fintype.card_sum] at hle
        omega
      rw [Function.Injective] at h_not_inj
      push Not at h_not_inj
      obtain ⟨i, j, hij, hne⟩ := h_not_inj
      exact α.map_eq_zero_of_eq _ (by simp [hij]) hne
    ext v
    have h_eq := congrFun (congrArg DFunLike.coe
      (Module.Basis.ext_multilinear (fun _ : Fin (2 * m) => Pi.basisFun ℝ (Fin n ⊕ Fin n))
        (f := α.toMultilinearMap) (g := (0 : AlternatingMap ℝ (SymplecticSpace n) ℝ (Fin (2 * m))).toMultilinearMap)
        fun g => by simpa using h_zero g)) v
    exact h_eq
  have h_exists : ∃ c : ℝ, α = c • symplecticPower n m := by
    by_cases hm : m ≤ n
    · let c : ℝ := α (darbouxTuple n m hm) / symplecticPower n m (darbouxTuple n m hm)
      refine ⟨c, ?_⟩
      let γ : AlternatingMap ℝ (SymplecticSpace n) ℝ (Fin (2 * m)) := α - c • symplecticPower n m
      have hγ_inv : IsSymplecticInvariant γ :=
        IsSymplecticInvariant.sub hα (IsSymplecticInvariant.smul c (symplecticPower_invariant n m))
      have hγ_darboux : γ (darbouxTuple n m hm) = 0 := by
        have hpos : symplecticPower n m (darbouxTuple n m hm) ≠ 0 :=
          (symplecticPower_darboux_pos n m hm).ne'
        simp [γ, c, div_mul_cancel₀ _ hpos]
      have hγ_basis : ∀ g : Fin (2 * m) → Fin n ⊕ Fin n,
          γ (fun r => Pi.basisFun ℝ (Fin n ⊕ Fin n) (g r)) = 0 := by
        intro g
        by_cases hinj : Function.Injective g
        · by_cases h_unpaired : ∃ i : Fin n,
              (Sum.inl i ∈ Set.range g ∧ Sum.inr i ∉ Set.range g) ∨
              (Sum.inl i ∉ Set.range g ∧ Sum.inr i ∈ Set.range g)
          · obtain ⟨i, hi_unp⟩ := h_unpaired
            let v : Fin (2 * m) → SymplecticSpace n :=
              fun r => Pi.basisFun ℝ (Fin n ⊕ Fin n) (g r)
            have h_diag := hγ_inv (symplecticDiagMatrix n i) v
            rcases hi_unp with ⟨⟨r₀, hr₀⟩, h_not⟩ | ⟨h_not, ⟨r₀, hr₀⟩⟩
            · have h_mul : (fun r => (symplecticDiagMatrix n i : Matrix _ _ _).mulVec (v r)) =
                  Function.update v r₀ ((2 : ℝ) • v r₀) := by
                ext r a
                by_cases hr : r = r₀
                · subst hr
                  dsimp only [v]
                  rw [symplecticDiagMatrix_mulVec_basis, hr₀]
                  simp
                · have hne_g : g r ≠ Sum.inl i := fun h => hr (hinj (h.trans hr₀.symm))
                  have hne_g' : g r ≠ Sum.inr i := fun h => h_not ⟨r, h⟩
                  dsimp only [v]
                  rw [symplecticDiagMatrix_mulVec_basis]
                  rcases hgr : g r with j | j <;> simp [hr] <;> split_ifs with hji <;>
                    simp_all
              rw [h_mul, γ.map_update_smul, Function.update_eq_self, smul_eq_mul] at h_diag
              change γ v = 0
              linarith
            · have h_mul : (fun r => (symplecticDiagMatrix n i : Matrix _ _ _).mulVec (v r)) =
                  Function.update v r₀ ((1 / 2 : ℝ) • v r₀) := by
                ext r a
                by_cases hr : r = r₀
                · subst hr
                  dsimp only [v]
                  rw [symplecticDiagMatrix_mulVec_basis, hr₀]
                  simp
                · have hne_g : g r ≠ Sum.inr i := fun h => hr (hinj (h.trans hr₀.symm))
                  have hne_g' : g r ≠ Sum.inl i := fun h => h_not ⟨r, h⟩
                  dsimp only [v]
                  rw [symplecticDiagMatrix_mulVec_basis]
                  rcases hgr : g r with j | j <;> simp [hr] <;> split_ifs with hji <;>
                    simp_all
              rw [h_mul, γ.map_update_smul, Function.update_eq_self, smul_eq_mul] at h_diag
              change γ v = 0
              linarith
          · push Not at h_unpaired
            have h_pair_iff : ∀ i : Fin n, Sum.inl i ∈ Set.range g ↔ Sum.inr i ∈ Set.range g := by
              intro i
              have h1 := (h_unpaired i).1
              have h2 := (h_unpaired i).2
              tauto
            let S : Finset (Fin n) := Finset.univ.filter fun i => Sum.inl i ∈ Set.range g
            let T : Finset (Fin n) := Finset.univ.filter fun i => i.1 < m
            have h_range_eq : Finset.univ.image g = S.image Sum.inl ∪ S.image Sum.inr := by
              ext a
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_filter, S]
              rcases a with i | i
              · constructor
                · rintro ⟨r, hr⟩; exact Or.inl ⟨i, ⟨r, hr⟩, rfl⟩
                · rintro (⟨j, hj, h⟩ | ⟨j, _, h⟩)
                  · obtain rfl := Sum.inl.inj h; exact hj
                  · cases h
              · constructor
                · rintro ⟨r, hr⟩; exact Or.inr ⟨i, (h_pair_iff i).mpr ⟨r, hr⟩, rfl⟩
                · rintro (⟨j, _, h⟩ | ⟨j, hj, h⟩)
                  · cases h
                  · rw [← Sum.inr.inj h]; exact (h_pair_iff j).mp hj
            have h_disj : Disjoint (S.image Sum.inl) (S.image Sum.inr) := by
              rw [Finset.disjoint_left]
              rintro a ha hb
              rw [Finset.mem_image] at ha hb
              obtain ⟨i, _, rfl⟩ := ha
              obtain ⟨j, _, h⟩ := hb
              cases h
            have h_card_S : S.card = m := by
              have h1 : (Finset.univ.image g).card = 2 * m := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
              have h2 : (S.image Sum.inl ∪ S.image Sum.inr).card = 2 * S.card := by
                rw [Finset.card_union_of_disjoint h_disj,
                  Finset.card_image_of_injective _ Sum.inl_injective,
                  Finset.card_image_of_injective _ Sum.inr_injective, two_mul]
              rw [h_range_eq] at h1
              omega
            have h_card_T : T.card = m := by
              let emb : Fin m ↪ Fin n :=
                { toFun := fun k => ⟨k.1, by have := k.isLt; omega⟩
                  inj' := fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h) }
              have h_eq : T = Finset.univ.map emb := by
                ext i
                simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
                constructor
                · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
                · rintro ⟨k, rfl⟩; exact k.2
              rw [h_eq, Finset.card_map, Finset.card_fin]
            have h_card_compl : Sᶜ.card = Tᶜ.card := by
              have hs := Finset.card_compl_add_card S
              have ht := Finset.card_compl_add_card T
              omega
            obtain ⟨eST⟩ := Fintype.card_eq.mp (by simp [h_card_S, h_card_T] :
              Fintype.card S = Fintype.card T)
            obtain ⟨eCompl⟩ := Fintype.card_eq.mp (by simp only [Fintype.card_coe, h_card_compl] :
              Fintype.card (Sᶜ : Finset (Fin n)) = Fintype.card (Tᶜ : Finset (Fin n)))
            let π_fun : Fin n → Fin n := fun i =>
              if hi : i ∈ S then (eST ⟨i, hi⟩).1
              else (eCompl ⟨i, Finset.mem_compl.mpr hi⟩).1
            let π_inv : Fin n → Fin n := fun j =>
              if hj : j ∈ T then (eST.symm ⟨j, hj⟩).1
              else (eCompl.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
            let π : Equiv.Perm (Fin n) :=
              { toFun := π_fun
                invFun := π_inv
                left_inv := fun i => by
                  by_cases hi : i ∈ S
                  · have hT : (eST ⟨i, hi⟩).1 ∈ T := (eST ⟨i, hi⟩).2
                    simp [π_fun, π_inv, hi, hT, Subtype.coe_eta]
                  · have hTc : (eCompl ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ T :=
                      Finset.mem_compl.mp (eCompl ⟨i, Finset.mem_compl.mpr hi⟩).2
                    simp [π_fun, π_inv, hi, hTc, Subtype.coe_eta]
                right_inv := fun j => by
                  by_cases hj : j ∈ T
                  · have hS : (eST.symm ⟨j, hj⟩).1 ∈ S := (eST.symm ⟨j, hj⟩).2
                    simp [π_fun, π_inv, hj, hS, Subtype.coe_eta]
                  · have hSc : (eCompl.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ S :=
                      Finset.mem_compl.mp (eCompl.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
                    simp [π_fun, π_inv, hj, hSc, Subtype.coe_eta] }
            have hπ_mem : ∀ i : Fin n, π i ∈ T ↔ i ∈ S := fun i => by
              by_cases hi : i ∈ S
              · simp [π, π_fun, hi, (eST ⟨i, hi⟩).2]
              · have hTc : (eCompl ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ T :=
                  Finset.mem_compl.mp (eCompl ⟨i, Finset.mem_compl.mpr hi⟩).2
                simp [π, π_fun, hi, hTc]
            let e_sum : Equiv.Perm (Fin n ⊕ Fin n) := Equiv.sumCongr π π
            let g' : Fin (2 * m) → Fin n ⊕ Fin n := fun r => e_sum (g r)
            have hg'_range : ∀ r : Fin (2 * m), g' r ∈ Set.range (darbouxIdx n m hm) := by
              intro r
              have hgr_mem : g r ∈ S.image Sum.inl ∪ S.image Sum.inr := by
                rw [← h_range_eq]; exact Finset.mem_image_of_mem g (Finset.mem_univ r)
              rcases Finset.mem_union.mp hgr_mem with h_inl | h_inr
              · obtain ⟨i, hiS, hgi⟩ := Finset.mem_image.mp h_inl
                have hπi : (π i).1 < m := (Finset.mem_filter.mp ((hπ_mem i).mpr hiS)).2
                refine ⟨⟨2 * (π i).1 + 1, by omega⟩, ?_⟩
                simp [darbouxIdx, g', e_sum, ← hgi, Nat.add_div (by norm_num : 0 < 2),
                  Nat.mul_div_right _ (by norm_num : 0 < 2)]
              · obtain ⟨i, hiS, hgi⟩ := Finset.mem_image.mp h_inr
                have hπi : (π i).1 < m := (Finset.mem_filter.mp ((hπ_mem i).mpr hiS)).2
                refine ⟨⟨2 * (π i).1, by omega⟩, ?_⟩
                simp [darbouxIdx, g', e_sum, ← hgi, Nat.mul_div_right _ (by norm_num : 0 < 2)]
            let σ_fun : Fin (2 * m) → Fin (2 * m) := fun r => Classical.choose (hg'_range r)
            have hσ_spec : ∀ r : Fin (2 * m), darbouxIdx n m hm (σ_fun r) = g' r :=
              fun r => Classical.choose_spec (hg'_range r)
            have hσ_inj : Function.Injective σ_fun := by
              intro r₁ r₂ h_eq
              have h1 : g' r₁ = g' r₂ := by rw [← hσ_spec r₁, ← hσ_spec r₂, h_eq]
              exact hinj (e_sum.injective h1)
            let σ : Equiv.Perm (Fin (2 * m)) := Equiv.ofBijective σ_fun
              ((Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, rfl⟩)
            have h_inv_perm := hγ_inv (symplecticPermMatrix n π.symm)
              (fun r => Pi.basisFun ℝ (Fin n ⊕ Fin n) (g r))
            have h_mul_perm : (fun r => (symplecticPermMatrix n π.symm : Matrix _ _ _).mulVec
                (Pi.basisFun ℝ (Fin n ⊕ Fin n) (g r))) =
                fun r => darbouxTuple n m hm (σ r) := by
              ext r a
              rw [symplecticPermMatrix_mulVec_basis]
              simp only [Equiv.symm_symm]
              change Pi.basisFun ℝ (Fin n ⊕ Fin n) (g' r) a = _
              rw [← hσ_spec r, darbouxTuple_eq_basis]
              rfl
            rw [h_mul_perm] at h_inv_perm
            change γ (darbouxTuple n m hm ∘ σ) = _ at h_inv_perm
            rw [γ.map_perm, hγ_darboux, smul_zero] at h_inv_perm
            exact h_inv_perm.symm
        · rw [Function.Injective] at hinj
          push Not at hinj
          obtain ⟨i, j, hij, hne⟩ := hinj
          exact γ.map_eq_zero_of_eq _ (by simp [hij]) hne
      have hγ_zero : γ = 0 := by
        ext v
        exact congrFun (congrArg DFunLike.coe
          (Module.Basis.ext_multilinear (fun _ : Fin (2 * m) => Pi.basisFun ℝ (Fin n ⊕ Fin n))
            (f := γ.toMultilinearMap)
            (g := (0 : AlternatingMap ℝ (SymplecticSpace n) ℝ (Fin (2 * m))).toMultilinearMap)
            fun g => by simpa using hγ_basis g)) v
      exact sub_eq_zero.mp hγ_zero
    · push Not at hm
      exact ⟨0, by rw [h_gt hm, zero_smul]⟩
  refine ⟨h_exists, ?_, h_gt⟩
  intro hm
  obtain ⟨c, hc⟩ := h_exists
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have h_eq : (c • symplecticPower n m) (darbouxTuple n m hm) =
      (c' • symplecticPower n m) (darbouxTuple n m hm) := by
    rw [← hc, hc']
  simp only [smul_apply, smul_eq_mul] at h_eq
  exact (mul_right_cancel₀ (symplecticPower_darboux_pos n m hm).ne' h_eq).symm

/-- **Lee Hwa Chung's Theorem**: on `ℝ^{2n}`, every `Sp(2n, ℝ)`-invariant alternating `k`-form
vanishes if `k` is odd, and equals a scalar multiple of `ω^{∧ m}` if `k = 2 * m` is even. -/
theorem lee_hwa_chung {n k : ℕ}
    (α : AlternatingMap ℝ (SymplecticSpace n) ℝ (Fin k))
    (hα : IsSymplecticInvariant α) :
    (Odd k → α = 0) ∧
    (∀ m : ℕ, ∀ hm : k = 2 * m, ∃ c : ℝ,
      ∀ v : Fin k → SymplecticSpace n,
        α v = c * symplecticPower n m (fun i => v ⟨i.1, by rw [hm]; exact i.isLt⟩)) := by
  refine ⟨fun hk => lee_hwa_chung_odd hk α hα, fun m hm => ?_⟩
  subst hm
  obtain ⟨c, hc⟩ := (lee_hwa_chung_even α hα).1
  refine ⟨c, fun v => ?_⟩
  have hv := congrArg (fun f => f v) hc
  simpa using hv

end LeeHwaChung
