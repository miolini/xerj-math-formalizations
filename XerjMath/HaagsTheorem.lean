module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Haag's Theorem

Let `(ℋ₁, U₁, Ω₁, φ₁)` and `(ℋ₂, U₂, Ω₂, φ₂)` be two representations of a symmetry group `G`
(for example the spatial Euclidean group) on complex inner product spaces, each with a
unit vacuum vector `Ωᵢ` that is invariant and unique up to scalars among invariant vectors.
If a unitary `V : ℋ₁ → ℋ₂` intertwines both the symmetry representations
(`V U₁(g) = U₂(g) V`) and the equal-time fields (`V φ₁(x) = φ₂(x) V`), then:

1. `V Ω₁ = c • Ω₂` with `‖c‖ = 1`;
2. `V (φ₁ x Ω₁) = c • φ₂ x Ω₂` for every smeared field label `x`;
3. every equal-time `n`-point vacuum expectation value of `φ₁` in `Ω₁` equals the
   corresponding one of `φ₂` in `Ω₂`.

In particular, if `φ₂` is a free field, the interacting field `φ₁` has the free
Wightman functions at equal times (Haag's no-go statement).
-/

@[expose] public section

namespace HaagsTheorem

open scoped InnerProductSpace

section Setup

variable {G X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `Ω` is a unit vector, invariant under the representation `U`, and every `U`-invariant
vector is a scalar multiple of `Ω`. -/
def IsUniqueInvariantVacuum (U : G → H →ₗ[ℂ] H) (Ω : H) : Prop :=
  ‖Ω‖ = 1 ∧ (∀ g, U g Ω = Ω) ∧ ∀ ξ : H, (∀ g, U g ξ = ξ) → ∃ c : ℂ, ξ = c • Ω

/-- Apply the fields `φ x₁ (φ x₂ ( ... (φ xₙ ξ)))` for the list `[x₁, ..., xₙ]`. -/
def fieldProd (φ : X → H →ₗ[ℂ] H) : List X → H → H
  | [], ξ => ξ
  | x :: xs, ξ => φ x (fieldProd φ xs ξ)

/-- The `n`-point vacuum expectation value `⟪Ω, φ x₁ ⋯ φ xₙ Ω⟫`. -/
def vev (φ : X → H →ₗ[ℂ] H) (Ω : H) (xs : List X) : ℂ :=
  ⟪Ω, fieldProd φ xs Ω⟫_ℂ

lemma fieldProd_smul (φ : X → H →ₗ[ℂ] H) (xs : List X) (c : ℂ) (ξ : H) :
    fieldProd φ xs (c • ξ) = c • fieldProd φ xs ξ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [fieldProd, ih, map_smul]

end Setup

section Haag

variable {G X H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- **Vacuum rigidity**: a unitary intertwiner of two symmetry representations with unique
invariant vacua maps one vacuum to a phase times the other. -/
theorem vacuum_intertwined
    {U₁ : G → H₁ →ₗ[ℂ] H₁} {U₂ : G → H₂ →ₗ[ℂ] H₂} {Ω₁ : H₁} {Ω₂ : H₂}
    (V : H₁ ≃ₗᵢ[ℂ] H₂) (hV : ∀ g ξ, V (U₁ g ξ) = U₂ g (V ξ))
    (h₁ : IsUniqueInvariantVacuum U₁ Ω₁) (h₂ : IsUniqueInvariantVacuum U₂ Ω₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ V Ω₁ = c • Ω₂ := by
  have hinv : ∀ g, U₂ g (V Ω₁) = V Ω₁ := fun g => by rw [← hV, h₁.2.1]
  obtain ⟨c, hc⟩ := h₂.2.2 _ hinv
  refine ⟨c, ?_, hc⟩
  calc ‖c‖ = ‖c‖ * ‖Ω₂‖ := by rw [h₂.1, mul_one]
    _ = ‖c • Ω₂‖ := (norm_smul _ _).symm
    _ = ‖V Ω₁‖ := by rw [hc]
    _ = 1 := by rw [V.norm_map, h₁.1]

lemma fieldProd_intertwined
    {φ₁ : X → H₁ →ₗ[ℂ] H₁} {φ₂ : X → H₂ →ₗ[ℂ] H₂}
    (V : H₁ ≃ₗᵢ[ℂ] H₂) (hφ : ∀ x ξ, V (φ₁ x ξ) = φ₂ x (V ξ)) (xs : List X) (ξ : H₁) :
    V (fieldProd φ₁ xs ξ) = fieldProd φ₂ xs (V ξ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [fieldProd, hφ, ih]

/-- The one-field state is carried to a phase times the other one-field state. -/
theorem field_state_intertwined
    {U₁ : G → H₁ →ₗ[ℂ] H₁} {U₂ : G → H₂ →ₗ[ℂ] H₂} {Ω₁ : H₁} {Ω₂ : H₂}
    {φ₁ : X → H₁ →ₗ[ℂ] H₁} {φ₂ : X → H₂ →ₗ[ℂ] H₂}
    (V : H₁ ≃ₗᵢ[ℂ] H₂) (hV : ∀ g ξ, V (U₁ g ξ) = U₂ g (V ξ))
    (hφ : ∀ x ξ, V (φ₁ x ξ) = φ₂ x (V ξ))
    (h₁ : IsUniqueInvariantVacuum U₁ Ω₁) (h₂ : IsUniqueInvariantVacuum U₂ Ω₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ V Ω₁ = c • Ω₂ ∧ ∀ x, V (φ₁ x Ω₁) = c • φ₂ x Ω₂ := by
  obtain ⟨c, hc, hVΩ⟩ := vacuum_intertwined V hV h₁ h₂
  refine ⟨c, hc, hVΩ, fun x => ?_⟩
  rw [hφ, hVΩ, map_smul]

/-- **Haag's theorem**: under the hypotheses above, all equal-time vacuum expectation values
of the two field theories coincide. -/
theorem haag_vev_eq
    {U₁ : G → H₁ →ₗ[ℂ] H₁} {U₂ : G → H₂ →ₗ[ℂ] H₂} {Ω₁ : H₁} {Ω₂ : H₂}
    {φ₁ : X → H₁ →ₗ[ℂ] H₁} {φ₂ : X → H₂ →ₗ[ℂ] H₂}
    (V : H₁ ≃ₗᵢ[ℂ] H₂) (hV : ∀ g ξ, V (U₁ g ξ) = U₂ g (V ξ))
    (hφ : ∀ x ξ, V (φ₁ x ξ) = φ₂ x (V ξ))
    (h₁ : IsUniqueInvariantVacuum U₁ Ω₁) (h₂ : IsUniqueInvariantVacuum U₂ Ω₂)
    (xs : List X) :
    vev φ₁ Ω₁ xs = vev φ₂ Ω₂ xs := by
  obtain ⟨c, hc, hVΩ⟩ := vacuum_intertwined V hV h₁ h₂
  unfold vev
  rw [← V.inner_map_map, fieldProd_intertwined V hφ, hVΩ, fieldProd_smul, inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_mul', hc]
  simp

/-- Equal-time two-point functions agree. -/
theorem haag_two_point_eq
    {U₁ : G → H₁ →ₗ[ℂ] H₁} {U₂ : G → H₂ →ₗ[ℂ] H₂} {Ω₁ : H₁} {Ω₂ : H₂}
    {φ₁ : X → H₁ →ₗ[ℂ] H₁} {φ₂ : X → H₂ →ₗ[ℂ] H₂}
    (V : H₁ ≃ₗᵢ[ℂ] H₂) (hV : ∀ g ξ, V (U₁ g ξ) = U₂ g (V ξ))
    (hφ : ∀ x ξ, V (φ₁ x ξ) = φ₂ x (V ξ))
    (h₁ : IsUniqueInvariantVacuum U₁ Ω₁) (h₂ : IsUniqueInvariantVacuum U₂ Ω₂) (x y : X) :
    ⟪φ₁ x Ω₁, φ₁ y Ω₁⟫_ℂ = ⟪φ₂ x Ω₂, φ₂ y Ω₂⟫_ℂ := by
  obtain ⟨c, hc, hVΩ, hst⟩ := field_state_intertwined V hV hφ h₁ h₂
  rw [← V.inner_map_map, hst, hst, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', hc]
  simp

end Haag

end HaagsTheorem

end
