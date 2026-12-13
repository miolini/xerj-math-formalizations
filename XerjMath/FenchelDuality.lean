/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Convex.Function

/-!
# Fenchel's Duality Theorem

This file formalizes Fenchel's duality theorem in convex analysis:

1. `fenchelConj`: the Fenchel-Legendre conjugate `f*(y) = sup_x (y x - f x)`.
2. `fenchel_young`: the Fenchel-Young inequality `y x ≤ f x + f*(y)`.
3. `fenchel_weak_duality`: `-(f*(y) + g*(-y)) ≤ f x + g x`.
4. `fenchel_duality`: for convex functions `f, g : E → ℝ` on a locally convex real
   topological vector space `E` with `f` continuous and `inf_x (f x + g x)` finite,
   there exists `y* : StrongDual ℝ E` attaining strong duality:
   `sInf (range (f + g)) = -(f*(y*) + g*(-y*))`.
5. `fenchel_duality_hilbert`: specialization to a real Hilbert space `H` where
   `y*` is represented as a vector in `H` via the Riesz representation theorem.
-/

public section

namespace FenchelDuality

/-- The Fenchel-Legendre conjugate `f*(y) = sup_{x : E} (y x - f x)`. -/
noncomputable def fenchelConj {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (f : E → ℝ) (y : StrongDual ℝ E) : ℝ :=
  sSup (Set.range (fun x : E => y x - f x))

/-- **Fenchel-Young inequality**: when `x ↦ y x - f x` is bounded above,
`y x ≤ f x + f*(y)` for all `x : E`. -/
theorem fenchel_young {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {f : E → ℝ} {y : StrongDual ℝ E} (h_bdd : BddAbove (Set.range (fun x : E => y x - f x)))
    (x : E) :
    y x ≤ f x + fenchelConj f y := by
  have h_le : y x - f x ≤ fenchelConj f y := le_csSup h_bdd ⟨x, rfl⟩
  linarith

/-- **Fenchel weak duality**: for any `x : E` and `y : StrongDual ℝ E` for which both conjugates
are finite (`BddAbove`), `-(f*(y) + g*(-y)) ≤ f x + g x`. -/
theorem fenchel_weak_duality {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f g : E → ℝ} {y : StrongDual ℝ E}
    (hf : BddAbove (Set.range (fun x : E => y x - f x)))
    (hg : BddAbove (Set.range (fun x : E => (-y) x - g x)))
    (x : E) :
    -(fenchelConj f y + fenchelConj g (-y)) ≤ f x + g x := by
  have h1 := fenchel_young hf x
  have h2 := fenchel_young hg x
  have h2' : -y x ≤ g x + fenchelConj g (-y) := h2
  linarith

/-- **Fenchel's duality theorem**: for convex functions `f, g : E → ℝ` on a locally convex real
topological vector space `E` with `f` continuous and `p* = inf_x (f x + g x)` finite (`BddBelow`),
there exists `y* : StrongDual ℝ E` such that both conjugates are finite (`BddAbove`) and
strong duality holds: `sInf (Set.range (fun x => f x + g x)) = -(f*(y*) + g*(-y*))`. -/
theorem fenchel_duality {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {f g : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_cont : Continuous f) (h_bdd : BddBelow (Set.range (fun x : E => f x + g x))) :
    ∃ y : StrongDual ℝ E,
      BddAbove (Set.range (fun x : E => y x - f x)) ∧
      BddAbove (Set.range (fun x : E => (-y) x - g x)) ∧
      sInf (Set.range (fun x : E => f x + g x)) = -(fenchelConj f y + fenchelConj g (-y)) := by
  let p_star : ℝ := sInf (Set.range (fun x : E => f x + g x))
  let S₁ : Set (E × ℝ) := { p | f p.1 < p.2 }
  let S₂ : Set (E × ℝ) := { p | p.2 ≤ p_star - g p.1 }
  have hS₁_conv : Convex ℝ S₁ := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    dsimp only [S₁, S₂] at hp₁ hp₂ ⊢
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    have hf_ineq : f (a • p₁.1 + b • p₂.1) ≤ a * f p₁.1 + b * f p₂.1 :=
      hf_conv.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
    have h_lt : a * f p₁.1 + b * f p₂.1 < a * p₁.2 + b * p₂.2 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hp₂
      · have h1 : a * f p₁.1 < a * p₁.2 := mul_lt_mul_of_pos_left hp₁ ha_pos
        have h2 : b * f p₂.1 ≤ b * p₂.2 := mul_le_mul_of_nonneg_left hp₂.le hb
        linarith
    exact hf_ineq.trans_lt h_lt
  have hS₁_open : IsOpen S₁ := by
    have h_eq : S₁ = (fun p : E × ℝ => p.2 - f p.1) ⁻¹' Set.Ioi 0 := by
      ext p
      simp [S₁, sub_pos]
    rw [h_eq]
    exact isOpen_Ioi.preimage (continuous_snd.sub (hf_cont.comp continuous_fst))
  have hS₂_conv : Convex ℝ S₂ := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    dsimp only [S₁, S₂] at hp₁ hp₂ ⊢
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    have hg_ineq : g (a • p₁.1 + b • p₂.1) ≤ a * g p₁.1 + b * g p₂.1 :=
      hg_conv.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
    have h1 : a * p₁.2 ≤ a * (p_star - g p₁.1) := mul_le_mul_of_nonneg_left hp₁ ha
    have h2 : b * p₂.2 ≤ b * (p_star - g p₂.1) := mul_le_mul_of_nonneg_left hp₂ hb
    have h_sum : a * p₁.2 + b * p₂.2 ≤ (a + b) * p_star - (a * g p₁.1 + b * g p₂.1) := by
      linarith
    rw [hab, one_mul] at h_sum
    linarith
  have h_disj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    simp only [S₁, S₂, Set.mem_ofPred_eq] at hp₁ hp₂
    have h_le : p_star ≤ f p.1 + g p.1 := csInf_le h_bdd ⟨p.1, rfl⟩
    linarith
  obtain ⟨L, u, hL₁, hL₂⟩ := geometric_hahn_banach_open hS₁_conv hS₁_open hS₂_conv h_disj
  let ℓ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let α : ℝ := L (0, 1)
  have hL_decomp : ∀ (x : E) (t : ℝ), L (x, t) = ℓ x + α * t := by
    intro x t
    have h_eq : (x, t) = (x, 0) + t • (0, 1) := by
      ext <;> simp
    conv_lhs => rw [h_eq]
    rw [map_add, map_smul, smul_eq_mul]
    simp [ℓ, α, mul_comm]
  have hα_neg : α < 0 := by
    have hα_le : α ≤ 0 := by
      by_contra h_pos
      push Not at h_pos
      let t : ℝ := max (f 0 + 1) ((u - ℓ 0 + 1) / α)
      have ht_mem : (0, t) ∈ S₁ := by
        simp only [S₁, Set.mem_ofPred_eq]
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hLt := hL₁ (0, t) ht_mem
      rw [hL_decomp] at hLt
      have ht_ge : (u - ℓ 0 + 1) / α ≤ t := le_max_right _ _
      have h_mul : u - ℓ 0 + 1 ≤ α * t := (div_le_iff₀' h_pos).mp ht_ge
      linarith
    rcases eq_or_lt_of_le hα_le with hα0 | hα_lt
    · exfalso
      have h1 : (0, f 0 + 1) ∈ S₁ := by simp [S₁]
      have h2 : (0, p_star - g 0) ∈ S₂ := by simp [S₂]
      have hLt1 := hL₁ (0, f 0 + 1) h1
      have hLt2 := hL₂ (0, p_star - g 0) h2
      rw [hL_decomp, hα0, zero_mul, add_zero] at hLt1 hLt2
      linarith
    · exact hα_lt
  let β : ℝ := -α
  have hβ_pos : 0 < β := neg_pos.mpr hα_neg
  let y : StrongDual ℝ E := β⁻¹ • ℓ
  let c : ℝ := u / β
  have hy_bound : ∀ x : E, y x - f x ≤ c := by
    intro x
    by_contra h_gt
    push Not at h_gt
    let ε : ℝ := (y x - f x - c) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have h_mem : (x, f x + ε) ∈ S₁ := by show f x < f x + ε; linarith
    have hLt := hL₁ (x, f x + ε) h_mem
    rw [hL_decomp] at hLt
    have h_div : y x - (f x + ε) < c := by
      have h_eq1 : y x = β⁻¹ * ℓ x := rfl
      have h_eq2 : α = -β := by simp [β]
      rw [h_eq2] at hLt
      have : β * (y x - (f x + ε)) < β * c := by
        have h_by : β * y x = ℓ x := by
          rw [h_eq1, mul_inv_cancel_left₀ hβ_pos.ne']
        have h_bc : β * c = u := mul_div_cancel₀ u hβ_pos.ne'
        linarith
      exact (mul_lt_mul_iff_right₀ hβ_pos).mp this
    dsimp [ε] at h_div
    linarith
  have hy_neg_bound : ∀ x : E, (-y) x - g x ≤ -c - p_star := by
    intro x
    have h_mem : (x, p_star - g x) ∈ S₂ := by simp [S₂]
    have hLt := hL₂ (x, p_star - g x) h_mem
    rw [hL_decomp] at hLt
    have h_eq1 : y x = β⁻¹ * ℓ x := rfl
    have h_eq2 : α = -β := by simp [β]
    rw [h_eq2] at hLt
    have h_mul : β * c ≤ β * (y x - (p_star - g x)) := by
      have h_by : β * y x = ℓ x := by
        rw [h_eq1, mul_inv_cancel_left₀ hβ_pos.ne']
      have h_bc : β * c = u := mul_div_cancel₀ u hβ_pos.ne'
      linarith
    have h_le := (mul_le_mul_iff_right₀ hβ_pos).mp h_mul
    change -y x - g x ≤ -c - p_star
    linarith
  have h_bdd_f : BddAbove (Set.range (fun x : E => y x - f x)) :=
    ⟨c, by rintro _ ⟨x, rfl⟩; exact hy_bound x⟩
  have h_bdd_g : BddAbove (Set.range (fun x : E => (-y) x - g x)) :=
    ⟨-c - p_star, by rintro _ ⟨x, rfl⟩; exact hy_neg_bound x⟩
  refine ⟨y, h_bdd_f, h_bdd_g, ?_⟩
  have h_weak : -(fenchelConj f y + fenchelConj g (-y)) ≤ p_star := by
    refine le_csInf ⟨f 0 + g 0, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact fenchel_weak_duality h_bdd_f h_bdd_g x
  have h_strong_f : fenchelConj f y ≤ c :=
    csSup_le ⟨y 0 - f 0, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hy_bound x)
  have h_strong_g : fenchelConj g (-y) ≤ -c - p_star :=
    csSup_le ⟨(-y) 0 - g 0, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hy_neg_bound x)
  linarith

/-- **Fenchel's duality theorem (Hilbert space form)**:
on a real Hilbert space `H`, using the Riesz representation theorem, the dual maximizer
is an element `y* : H` with `f*(y*) = sup_x (⟪y*, x⟫ - f x)`. -/
theorem fenchel_duality_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_cont : Continuous f) (h_bdd : BddBelow (Set.range (fun x : H => f x + g x))) :
    ∃ y : H,
      BddAbove (Set.range (fun x : H => inner ℝ y x - f x)) ∧
      BddAbove (Set.range (fun x : H => inner ℝ (-y) x - g x)) ∧
      sInf (Set.range (fun x : H => f x + g x)) =
        -(sSup (Set.range (fun x : H => inner ℝ y x - f x)) +
          sSup (Set.range (fun x : H => inner ℝ (-y) x - g x))) := by
  obtain ⟨y_dual, h_bdd_f, h_bdd_g, h_eq⟩ := fenchel_duality hf_conv hg_conv hf_cont h_bdd
  let y : H := (InnerProductSpace.toDual ℝ H).symm y_dual
  have hy_eq : ∀ x : H, inner ℝ y x = y_dual x := fun x => by
    simp [y, InnerProductSpace.toDual_symm_apply]
  have hy_neg_eq : ∀ x : H, inner ℝ (-y) x = (-y_dual) x := fun x => by
    simp [inner_neg_left, hy_eq x]
  refine ⟨y, ?_, ?_, ?_⟩
  · simpa only [hy_eq] using h_bdd_f
  · simpa only [hy_neg_eq] using h_bdd_g
  · simpa only [fenchelConj, hy_eq, hy_neg_eq] using h_eq

end FenchelDuality
