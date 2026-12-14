module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Riemann-Roch Theorem for Surfaces

We formalize the Riemann-Roch theorem for algebraic surfaces in terms of an
intersection pairing `I : Div →+ (Div →+ ℤ)` on a divisor group `Div`, a
canonical divisor `K : Div`, and an Euler characteristic `χ : Div → ℤ`.

Given a generating set `S : Set Div` (`AddSubgroup.closure S = ⊤`) of effective
curves satisfying the curve adjunction step
`2 * (χ D - χ (D - C)) = 2 * I D C - I C (C + K)` for all `D : Div` and `C ∈ S`,
we prove:
1. `riemann_roch_surface`: `2 * (χ D - χ 0) = I D (D - K)` for every `D : Div`.
2. `serre_duality_chi`: `χ (K - D) = χ D` for every `D : Div`.
3. `intersection_parity`: `2 ∣ I D (D - K)` for every `D : Div`.
4. `chi_add_sub`: `χ (D₁ + D₂) - χ D₁ - χ D₂ + χ 0 = I D₁ D₂`.
-/

@[expose] public section

namespace RiemannRochSurface

private theorem bilinearity_step {Div : Type*} [AddCommGroup Div]
    (I : Div →+ (Div →+ ℤ)) (hI_symm : ∀ D₁ D₂, I D₁ D₂ = I D₂ D₁)
    (K D C : Div) :
    I D (D - K) - I (D - C) (D - C - K) = 2 * I D C - I C (C + K) := by
  have h1 : I (D - C) (D - C - K) =
      I D (D - K) - I D C - I C (D - K) + I C C := by
    simp only [map_sub, AddMonoidHom.sub_apply]
    ring
  have h2 : I C (D - K) = I D C - I C K := by
    simp only [map_sub, hI_symm C D]
  have h3 : I C (C + K) = I C C + I C K := map_add (I C) C K
  rw [h1, h2, h3]
  ring

/-- **Riemann-Roch theorem for surfaces**:
Given a symmetric biadditive intersection pairing `I : Div →+ (Div →+ ℤ)`,
canonical divisor `K : Div`, and Euler characteristic `χ : Div → ℤ` satisfying
the adjunction step `2 * (χ D - χ (D - C)) = 2 * I D C - I C (C + K)` on a
generating set `S` (`AddSubgroup.closure S = ⊤`), every divisor `D` satisfies
`2 * (χ D - χ 0) = I D (D - K)`. -/
theorem riemann_roch_surface {Div : Type*} [AddCommGroup Div]
    (I : Div →+ (Div →+ ℤ)) (hI_symm : ∀ D₁ D₂, I D₁ D₂ = I D₂ D₁)
    (K : Div) (χ : Div → ℤ) (S : Set Div) (hS_gen : AddSubgroup.closure S = ⊤)
    (h_adj : ∀ D : Div, ∀ C ∈ S, 2 * (χ D - χ (D - C)) = 2 * I D C - I C (C + K))
    (D : Div) :
    2 * (χ D - χ 0) = I D (D - K) := by
  let Q : Div → ℤ := fun X => 2 * (χ X - χ 0) - I X (X - K)
  have hQ_sub : ∀ X : Div, ∀ C ∈ S, Q X = Q (X - C) := by
    intro X C hC
    dsimp only [Q]
    have hstep := h_adj X C hC
    have hbilin := bilinearity_step I hI_symm K X C
    linarith
  have hQ_add : ∀ X : Div, ∀ C ∈ S, Q (X + C) = Q X := by
    intro X C hC
    have h := hQ_sub (X + C) C hC
    rw [add_sub_cancel_right] at h
    exact h
  have hQ_inv : ∀ Y : Div, ∀ X : Div, Q (X + Y) = Q X := by
    intro Y
    have hY : Y ∈ AddSubgroup.closure S := by rw [hS_gen]; exact AddSubgroup.mem_top Y
    induction hY using AddSubgroup.closure_induction with
    | mem C hC =>
      intro X
      exact hQ_add X C hC
    | zero =>
      intro X
      rw [add_zero]
    | add Y₁ Y₂ _ _ ih₁ ih₂ =>
      intro X
      rw [← add_assoc, ih₂, ih₁]
    | neg Y _ ih =>
      intro X
      have h := ih (X + -Y)
      rw [neg_add_cancel_right] at h
      exact h.symm
  have hQ_zero : Q D = 0 := by
    have h := hQ_inv D 0
    rw [zero_add] at h
    rw [h]
    dsimp only [Q]
    simp
  exact sub_eq_zero.mp hQ_zero

/-- **Serre duality symmetry** for the Euler characteristic of a surface:
`χ (K - D) = χ D` for every divisor `D`. -/
theorem serre_duality_chi {Div : Type*} [AddCommGroup Div]
    (I : Div →+ (Div →+ ℤ)) (hI_symm : ∀ D₁ D₂, I D₁ D₂ = I D₂ D₁)
    (K : Div) (χ : Div → ℤ) (S : Set Div) (hS_gen : AddSubgroup.closure S = ⊤)
    (h_adj : ∀ D : Div, ∀ C ∈ S, 2 * (χ D - χ (D - C)) = 2 * I D C - I C (C + K))
    (D : Div) :
    χ (K - D) = χ D := by
  have h1 := riemann_roch_surface I hI_symm K χ S hS_gen h_adj (K - D)
  have h2 := riemann_roch_surface I hI_symm K χ S hS_gen h_adj D
  have hI_eq : I (K - D) (K - D - K) = I D (D - K) := by
    have hKDK : K - D - K = -D := sub_sub_cancel_left K D
    rw [hKDK]
    simp only [map_sub, map_neg, AddMonoidHom.sub_apply, hI_symm K D]
    ring
  rw [hI_eq] at h1
  linarith

/-- **Noether / Hodge intersection parity**:
for every divisor `D`, `I D (D - K)` is even (`2 ∣ I D (D - K)`). -/
theorem intersection_parity {Div : Type*} [AddCommGroup Div]
    (I : Div →+ (Div →+ ℤ)) (hI_symm : ∀ D₁ D₂, I D₁ D₂ = I D₂ D₁)
    (K : Div) (χ : Div → ℤ) (S : Set Div) (hS_gen : AddSubgroup.closure S = ⊤)
    (h_adj : ∀ D : Div, ∀ C ∈ S, 2 * (χ D - χ (D - C)) = 2 * I D C - I C (C + K))
    (D : Div) :
    (2 : ℤ) ∣ I D (D - K) :=
  ⟨χ D - χ 0, (riemann_roch_surface I hI_symm K χ S hS_gen h_adj D).symm⟩

/-- **Quadraticity of the Euler characteristic** (intersection pairing recovery):
`χ (D₁ + D₂) - χ D₁ - χ D₂ + χ 0 = I D₁ D₂`. -/
theorem chi_add_sub {Div : Type*} [AddCommGroup Div]
    (I : Div →+ (Div →+ ℤ)) (hI_symm : ∀ D₁ D₂, I D₁ D₂ = I D₂ D₁)
    (K : Div) (χ : Div → ℤ) (S : Set Div) (hS_gen : AddSubgroup.closure S = ⊤)
    (h_adj : ∀ D : Div, ∀ C ∈ S, 2 * (χ D - χ (D - C)) = 2 * I D C - I C (C + K))
    (D₁ D₂ : Div) :
    χ (D₁ + D₂) - χ D₁ - χ D₂ + χ 0 = I D₁ D₂ := by
  have h12 := riemann_roch_surface I hI_symm K χ S hS_gen h_adj (D₁ + D₂)
  have h1 := riemann_roch_surface I hI_symm K χ S hS_gen h_adj D₁
  have h2 := riemann_roch_surface I hI_symm K χ S hS_gen h_adj D₂
  have hI : I (D₁ + D₂) (D₁ + D₂ - K) - I D₁ (D₁ - K) - I D₂ (D₂ - K) = 2 * I D₁ D₂ := by
    simp only [map_add, map_sub, AddMonoidHom.add_apply, hI_symm D₂ D₁]
    ring
  linarith

end RiemannRochSurface
