/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.FiniteAbelian.Duality

import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Stone-von Neumann Theorem for Finite Abelian Groups

This file formalizes the Stone-von Neumann theorem for the Weyl canonical commutation
relations over a finite abelian group `G`:
1. `schrodU` and `schrodV`: The Schrödinger representation on `L²(G) = PiLp 2 (fun _ : G => ℂ)`,
   acting by translation `(schrodU G g f) x = f (g * x)` and character multiplication
   `(schrodV G χ f) x = (χ x : ℂ) * f x`.
2. `schrod_weyl`: The Weyl commutation relation `schrodU G g (schrodV G χ f) = (χ g : ℂ) • schrodV G χ (schrodU G g f)`.
3. `schrod_irreducible` and `schrod_irreducible_submodule`: Schur's lemma and irreducibility
   of the Schrödinger representation.
4. `stone_von_neumann_unique`: Any irreducible unitary representation `(H, U, V)` of the
   Weyl relations on a Hilbert space `H` is unitarily equivalent to the Schrödinger
   representation on `L²(G)`.
5. `stone_von_neumann_direct_sum`: Any finite-dimensional unitary representation `(H, U, V)`
   of the Weyl relations is unitarily equivalent to a finite orthogonal direct sum of copies
   of the Schrödinger representation.
-/

public section

noncomputable section

namespace StoneVonNeumann

open scoped InnerProductSpace

section CharacterLemmas

variable {G : Type*} [CommGroup G] [Fintype G]

/-- Every character `χ : G →* ℂˣ` on a finite group takes values in roots of unity, hence
has unit norm. -/
lemma norm_char_eq_one (χ : G →* ℂˣ) (g : G) : ‖(χ g : ℂ)‖ = 1 := by
  have hpow : (χ g : ℂ) ^ Fintype.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hnorm : ‖(χ g : ℂ)‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hpow, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (pow_lt_one₀ (norm_nonneg _) h Fintype.card_pos.ne').ne hnorm
  · exact (one_lt_pow₀ h Fintype.card_pos.ne').ne' hnorm

/-- For `χ : G →* ℂˣ` on a finite group, `star (χ g : ℂ) = (χ g⁻¹ : ℂ)`. -/
lemma star_char_eq (χ : G →* ℂˣ) (g : G) : star (χ g : ℂ) = (χ g⁻¹ : ℂ) := by
  have hmul : (χ g : ℂ) * star (χ g : ℂ) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_char_eq_one]
    norm_num
  have hinv : (χ g : ℂ) * (χ g⁻¹ : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  exact mul_left_cancel₀ (χ g).ne_zero (hmul.trans hinv.symm)

/-- Orthogonality of characters: `∑ g : G, (χ g : ℂ) = if χ = 1 then |G| else 0`. -/
lemma sum_char_eq [DecidableEq (G →* ℂˣ)] (χ : G →* ℂˣ) :
    ∑ g : G, (χ g : ℂ) = if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  split_ifs with h1
  · subst h1; simp
  · have hex : ∃ g₀ : G, χ g₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      exact h1 (MonoidHom.ext hall)
    obtain ⟨g₀, hg₀⟩ := hex
    have hshift : (χ g₀ : ℂ) * ∑ g : G, (χ g : ℂ) = ∑ g : G, (χ g : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun g => ?_
      simp [map_mul, Units.val_mul]
    have hsub : ((χ g₀ : ℂ) - 1) * ∑ g : G, (χ g : ℂ) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    have hne : (χ g₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hg₀ (Units.ext h))
    exact (mul_eq_zero.mp hsub).resolve_left hne

private lemma exists_char_ne_one {G : Type*} [CommGroup G] [Fintype G] {a : G} (ha : a ≠ 1) :
    ∃ χ : G →* ℂˣ, χ a ≠ 1 := by
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G Circle ha
  let toCx : Circleˣ →* ℂˣ :=
    { toFun := fun z => Units.mk0 (z.1 : ℂ) (Circle.coe_ne_zero _)
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp }
  refine ⟨toCx.comp φ, fun h => hφ ?_⟩
  apply Units.ext
  exact Subtype.ext (congrArg Units.val h)

private lemma finite_chars (G : Type*) [CommGroup G] [Fintype G] : Finite (G →* ℂˣ) := by
  let d : ℕ := Fintype.card G
  have : NeZero d := ⟨Fintype.card_pos.ne'⟩
  let emb : (G →* ℂˣ) → (G → rootsOfUnity d ℂ) := fun χ g =>
    ⟨χ g, by
      rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]⟩
  have hemb : Function.Injective emb := by
    intro χ₁ χ₂ h
    ext g
    exact congrArg Units.val (congrArg Subtype.val (congrFun h g))
  exact Finite.of_injective emb hemb

/-- Dual orthogonality: `∑ χ : (G →* ℂˣ), (χ g : ℂ) = if g = 1 then |G →* ℂˣ| else 0`. -/
lemma sum_dual_eq [DecidableEq G] [Fintype (G →* ℂˣ)] (g : G) :
    ∑ χ : (G →* ℂˣ), (χ g : ℂ) = if g = 1 then (Fintype.card (G →* ℂˣ) : ℂ) else 0 := by
  split_ifs with h1
  · subst h1; simp
  · obtain ⟨χ₀, hχ₀⟩ := exists_char_ne_one h1
    have hshift : (χ₀ g : ℂ) * ∑ χ : (G →* ℂˣ), (χ g : ℂ) = ∑ χ : (G →* ℂˣ), (χ g : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun χ => ?_
      simp [MonoidHom.mul_apply, Units.val_mul]
    have hsub : ((χ₀ g : ℂ) - 1) * ∑ χ : (G →* ℂˣ), (χ g : ℂ) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    have hne : (χ₀ g : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hχ₀ (Units.ext h))
    exact (mul_eq_zero.mp hsub).resolve_left hne

end CharacterLemmas

section Schrodinger

variable (G : Type*) [CommGroup G] [Fintype G]

/-- Translation unitary operator `U_g` in the Schrödinger representation on `L²(G)`. -/
def schrodU : G →* (PiLp 2 (fun _ : G => ℂ) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G => ℂ)) where
  toFun g :=
    { toFun := fun f => WithLp.toLp 2 fun x => f (g * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => WithLp.toLp 2 fun x => f (g⁻¹ * x)
      left_inv := fun f => by ext x; simp [← mul_assoc]
      right_inv := fun f => by ext x; simp [← mul_assoc]
      norm_map' := fun f => by
        have hsq : ‖WithLp.toLp 2 (fun x : G => f (g * x))‖ ^ 2 = ‖f‖ ^ 2 := by
          simp only [PiLp.norm_sq_eq_of_L2]
          exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
        exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by
    ext f x
    change f (g₁ * g₂ * x) = f (g₂ * (g₁ * x))
    rw [← mul_assoc, mul_comm g₂ g₁]

/-- Character multiplication unitary operator `V_χ` in the Schrödinger representation on `L²(G)`. -/
def schrodV : (G →* ℂˣ) →* (PiLp 2 (fun _ : G => ℂ) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G => ℂ)) where
  toFun χ :=
    { toFun := fun f => WithLp.toLp 2 fun x => (χ x : ℂ) * f x
      map_add' := fun _ _ => by ext x; simp [mul_add]
      map_smul' := fun c f => by ext x; simp [mul_left_comm]
      invFun := fun f => WithLp.toLp 2 fun x => (χ x⁻¹ : ℂ) * f x
      left_inv := fun f => by
        ext x
        simp
      right_inv := fun f => by
        ext x
        simp
      norm_map' := fun f => by
        have hsq : ‖WithLp.toLp 2 (fun x : G => (χ x : ℂ) * f x)‖ ^ 2 = ‖f‖ ^ 2 := by
          simp only [PiLp.norm_sq_eq_of_L2, norm_mul, norm_char_eq_one, one_mul]
        exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq }
  map_one' := by ext f x; simp
  map_mul' χ₁ χ₂ := by
    ext f x
    simp [MonoidHom.mul_apply, Units.val_mul, mul_assoc]

/-- **Weyl Canonical Commutation Relation** for the Schrödinger representation:
`U(g) V(χ) = χ(g) V(χ) U(g)`. -/
theorem schrod_weyl (g : G) (χ : G →* ℂˣ) (f : PiLp 2 (fun _ : G => ℂ)) :
    schrodU G g (schrodV G χ f) = (χ g : ℂ) • schrodV G χ (schrodU G g f) := by
  ext x
  change (χ (g * x) : ℂ) * f (g * x) = (χ g : ℂ) * ((χ x : ℂ) * f (g * x))
  rw [map_mul, Units.val_mul, mul_assoc]

/-- **Schur's Lemma for the Schrödinger Representation**: Any bounded linear operator on
`L²(G)` commuting with all `schrodU G g` and `schrodV G χ` is a scalar multiple of the
identity. -/
theorem schrod_irreducible
    (T : PiLp 2 (fun _ : G => ℂ) →L[ℂ] PiLp 2 (fun _ : G => ℂ))
    (hU : ∀ g : G, T.comp (schrodU G g).toContinuousLinearMap =
      (schrodU G g).toContinuousLinearMap.comp T)
    (hV : ∀ χ : G →* ℂˣ, T.comp (schrodV G χ).toContinuousLinearMap =
      (schrodV G χ).toContinuousLinearMap.comp T) :
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ _ := by
  classical
  let : Fintype (G →* ℂˣ) := @Fintype.ofFinite _ (finite_chars G)
  let δ : G → PiLp 2 (fun _ : G => ℂ) := fun x => WithLp.toLp 2 (Pi.single x 1)
  let P : G → (PiLp 2 (fun _ : G => ℂ) →L[ℂ] PiLp 2 (fun _ : G => ℂ)) := fun x =>
    (Fintype.card (G →* ℂˣ) : ℂ)⁻¹ • ∑ χ : (G →* ℂˣ),
      (χ x⁻¹ : ℂ) • (schrodV G χ).toContinuousLinearMap
  have hclm_sum : ∀ (s : Finset (G →* ℂˣ))
      (g : (G →* ℂˣ) → (PiLp 2 (fun _ : G => ℂ) →L[ℂ] PiLp 2 (fun _ : G => ℂ)))
      (f : PiLp 2 (fun _ : G => ℂ)),
      (∑ χ ∈ s, g χ) f = ∑ χ ∈ s, g χ f := by
    intro s g f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hpilp_sum : ∀ (s : Finset (G →* ℂˣ))
      (g : (G →* ℂˣ) → PiLp 2 (fun _ : G => ℂ)) (y : G),
      (∑ χ ∈ s, g χ) y = ∑ χ ∈ s, g χ y := by
    intro s g y
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hP_apply : ∀ x f y, (P x f) y = if y = x then f x else 0 := by
    intro x f y
    dsimp [P]
    change ((Fintype.card (G →* ℂˣ) : ℂ)⁻¹ •
      ((∑ χ : (G →* ℂˣ), (χ x⁻¹ : ℂ) • (schrodV G χ).toContinuousLinearMap) f)) y = _
    rw [hclm_sum]
    change (Fintype.card (G →* ℂˣ) : ℂ)⁻¹ *
      (∑ χ : (G →* ℂˣ), ((χ x⁻¹ : ℂ) • (schrodV G χ).toContinuousLinearMap) f) y = _
    rw [hpilp_sum]
    have hterm : ∀ χ : (G →* ℂˣ),
        ((χ x⁻¹ : ℂ) • (schrodV G χ).toContinuousLinearMap) f y =
          (χ (x⁻¹ * y) : ℂ) * f y := by
      intro χ
      change (χ x⁻¹ : ℂ) * ((χ y : ℂ) * f y) = _
      rw [map_mul, Units.val_mul, mul_assoc]
    simp_rw [hterm]
    rw [← Finset.sum_mul, sum_dual_eq]
    have hne : (Fintype.card (G →* ℂˣ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    by_cases hyx : y = x
    · subst hyx
      simp [hne]
    · have hne1 : x⁻¹ * y ≠ 1 := by
        intro h; apply hyx
        have := congrArg (x * ·) h
        simpa using this
      simp [hne1, hyx]
  have hTP : ∀ x : G, T.comp (P x) = (P x).comp T := by
    intro x
    refine ContinuousLinearMap.ext fun f => ?_
    dsimp [P]
    change T ((Fintype.card (G →* ℂˣ) : ℂ)⁻¹ •
      ((∑ χ : (G →* ℂˣ), (χ x⁻¹ : ℂ) • (schrodV G χ).toContinuousLinearMap) f)) =
      (Fintype.card (G →* ℂˣ) : ℂ)⁻¹ •
        ((∑ χ : (G →* ℂˣ), (χ x⁻¹ : ℂ) • (schrodV G χ).toContinuousLinearMap) (T f))
    rw [hclm_sum, hclm_sum, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    change T ((χ x⁻¹ : ℂ) • (schrodV G χ).toContinuousLinearMap f) =
      (χ x⁻¹ : ℂ) • (schrodV G χ).toContinuousLinearMap (T f)
    rw [map_smul]
    congr 1
    exact congrArg (fun φ => φ f) (hV χ)
  have hTδ : ∀ x : G, ∃ c : ℂ, T (δ x) = c • δ x := by
    intro x
    refine ⟨(T (δ x)) x, ?_⟩
    have hPx : P x (δ x) = δ x := by
      ext y
      rw [hP_apply]
      by_cases hyx : y = x <;> simp [δ, hyx]
    have h1 : T (δ x) = P x (T (δ x)) := by
      calc T (δ x) = T (P x (δ x)) := by rw [hPx]
        _ = (T.comp (P x)) (δ x) := rfl
        _ = ((P x).comp T) (δ x) := by rw [hTP x]
        _ = P x (T (δ x)) := rfl
    ext y
    nth_rw 1 [h1]
    rw [hP_apply]
    by_cases hyx : y = x
    · subst hyx; simp [δ]
    · simp [δ, hyx]
  choose c hc using hTδ
  have hc_const : ∀ x : G, c x = c 1 := by
    intro x
    have hUδ : schrodU G x⁻¹ (δ 1) = δ x := by
      ext y
      have heq : x⁻¹ * y = 1 ↔ y = x := by
        constructor
        · intro h; calc y = x * (x⁻¹ * y) := by simp [← mul_assoc]
            _ = x := by rw [h, mul_one]
        · rintro rfl; simp
      change (WithLp.toLp 2 (Pi.single (1 : G) (1 : ℂ)) : PiLp 2 (fun _ : G => ℂ)) (x⁻¹ * y) =
        (WithLp.toLp 2 (Pi.single x (1 : ℂ)) : PiLp 2 (fun _ : G => ℂ)) y
      by_cases hyx : y = x
      · subst hyx; simp [Pi.single_eq_same]
      · have h1' : x⁻¹ * y ≠ 1 := fun h => hyx (heq.mp h)
        simp [Pi.single_eq_of_ne hyx, Pi.single_eq_of_ne h1']
    have h1 : T (δ x) = c 1 • δ x := by
      calc T (δ x) = T (schrodU G x⁻¹ (δ 1)) := by rw [hUδ]
        _ = (T.comp (schrodU G x⁻¹).toContinuousLinearMap) (δ 1) := rfl
        _ = ((schrodU G x⁻¹).toContinuousLinearMap.comp T) (δ 1) := by rw [hU x⁻¹]
        _ = schrodU G x⁻¹ (T (δ 1)) := rfl
        _ = schrodU G x⁻¹ (c 1 • δ 1) := by rw [hc 1]
        _ = c 1 • schrodU G x⁻¹ (δ 1) := map_smul _ _ _
        _ = c 1 • δ x := by rw [hUδ]
    have h2 : c x • δ x = c 1 • δ x := (hc x).symm.trans h1
    have hδx : (δ x) x = 1 := by simp [δ]
    have h3 := congrArg (fun f : PiLp 2 (fun _ : G => ℂ) => f x) h2
    simpa [hδx] using h3
  refine ⟨c 1, ?_⟩
  ext f y
  have hf : f = ∑ x : G, f x • δ x := by
    ext z
    simp [δ, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf, map_sum]
  simp only [map_smul, hc, hc_const]
  have hswap : ∑ x : G, f x • (c 1 • δ x) = ∑ x : G, c 1 • (f x • δ x) := by
    refine Finset.sum_congr rfl fun x _ => smul_comm _ _ _
  rw [hswap, ← Finset.smul_sum, ← hf]
  rfl

/-- Any closed subspace of `L²(G)` invariant under `schrodU` and `schrodV` is `⊥` or `⊤`. -/
theorem schrod_irreducible_submodule
    (W : Submodule ℂ (PiLp 2 (fun _ : G => ℂ)))
    (hU : ∀ g : G, W.map (schrodU G g : _ →ₗ[ℂ] _) ≤ W)
    (hV : ∀ χ : G →* ℂˣ, W.map (schrodV G χ : _ →ₗ[ℂ] _) ≤ W) :
    W = ⊥ ∨ W = ⊤ := by
  let P := W.starProjection
  have hP_comm : ∀ (T : PiLp 2 (fun _ : G => ℂ) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G => ℂ)),
      (∀ z ∈ W, T z ∈ W) → (∀ z ∈ W, T⁻¹ z ∈ W) →
      P.comp T.toContinuousLinearMap = T.toContinuousLinearMap.comp P := by
    intro T hTW hTinvW
    apply ContinuousLinearMap.ext
    intro x
    have hTW_orth : ∀ y ∈ Wᗮ, T y ∈ Wᗮ := by
      intro y hy z hz
      have hz' : T⁻¹ z ∈ W := hTinvW z hz
      calc ⟪z, T y⟫_ℂ = ⟪T (T⁻¹ z), T y⟫_ℂ := by simp
        _ = ⟪T⁻¹ z, y⟫_ℂ := T.inner_map_map _ _
        _ = 0 := (hy (T⁻¹ z) hz').symm ▸ by simp
    have hx_decomp : x = (P x : PiLp 2 (fun _ : G => ℂ)) + (x - P x) := by abel
    have h1 : T (P x) ∈ W := hTW _ (W.starProjection_apply (v := x) ▸ (W.orthogonalProjectionOnto x).2)
    have h2 : T (x - P x) ∈ Wᗮ := hTW_orth _ (W.sub_starProjection_mem_orthogonal x)
    have hP1 : P (T (P x)) = T (P x) := W.starProjection_eq_self_iff.mpr h1
    have hP2 : P (T (x - P x)) = 0 := W.starProjection_apply_eq_zero_iff.mpr h2
    have hTx : T x = T (P x) + T (x - P x) := by rw [← map_add, ← hx_decomp]
    change P (T x) = T (P x)
    rw [hTx, map_add, hP1, hP2, add_zero]
  have hPU : ∀ g : G, P.comp (schrodU G g).toContinuousLinearMap =
      (schrodU G g).toContinuousLinearMap.comp P := by
    intro g
    refine hP_comm (schrodU G g) (fun z hz => hU g (Submodule.mem_map_of_mem hz))
      (fun z hz => ?_)
    have hinv : (schrodU G g)⁻¹ = schrodU G g⁻¹ := (map_inv (schrodU G) g).symm
    rw [hinv]
    exact hU g⁻¹ (Submodule.mem_map_of_mem hz)
  have hPV : ∀ χ : G →* ℂˣ, P.comp (schrodV G χ).toContinuousLinearMap =
      (schrodV G χ).toContinuousLinearMap.comp P := by
    intro χ
    refine hP_comm (schrodV G χ) (fun z hz => hV χ (Submodule.mem_map_of_mem hz))
      (fun z hz => ?_)
    have hinv : (schrodV G χ)⁻¹ = schrodV G χ⁻¹ := (map_inv (schrodV G) χ).symm
    rw [hinv]
    exact hV χ⁻¹ (Submodule.mem_map_of_mem hz)
  obtain ⟨c, hc⟩ := schrod_irreducible G P hPU hPV
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hPw : P w = w := W.starProjection_eq_self_iff.mpr hwW
    have hcw : c • w = w := by
      have := congrArg (fun f : PiLp 2 (fun _ : G => ℂ) →L[ℂ] PiLp 2 (fun _ : G => ℂ) => f w) hc
      simpa [hPw] using this.symm
    have hc1 : c = 1 := by
      have h1 : (c - 1) • w = 0 := by rw [sub_smul, one_smul, hcw, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hw0)
    have hPx : P x = x := by
      have := congrArg (fun f : PiLp 2 (fun _ : G => ℂ) →L[ℂ] PiLp 2 (fun _ : G => ℂ) => f x) hc
      simpa [hc1] using this
    exact hPx ▸ (W.starProjection_apply (v := x) ▸ (W.orthogonalProjectionOnto x).2)

end Schrodinger

section StoneVonNeumann

variable (G : Type*) [CommGroup G] [Fintype G]

/-- Orthogonality of `U g⁻¹ w` and `U h⁻¹ w'` for `w, w'` in the `1`-eigenspace of `V`. -/
private lemma inner_weyl_eig_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : (G →* ℂˣ) →* (H ≃ₗᵢ[ℂ] H))
    (hweyl : ∀ g χ v, U g (V χ v) = (χ g : ℂ) • V χ (U g v))
    {w w' : H} (hw : ∀ χ, V χ w = w) (hw' : ∀ χ, V χ w' = w')
    {g h : G} (hgh : g ≠ h) :
    ⟪U g⁻¹ w, U h⁻¹ w'⟫_ℂ = 0 := by
  have hne : g⁻¹ * h ≠ 1 := by
    intro heq
    apply hgh
    calc g = g * (g⁻¹ * h) := by rw [heq, mul_one]
      _ = h := by simp [← mul_assoc]
  obtain ⟨χ, hχ⟩ := exists_char_ne_one hne
  have hVU : ∀ x : G, ∀ v : H, V χ (U x⁻¹ v) = (χ x : ℂ) • U x⁻¹ (V χ v) := by
    intro x v
    have h1 := hweyl x⁻¹ χ v
    have h2 : (χ x⁻¹ : ℂ) • V χ (U x⁻¹ v) = U x⁻¹ (V χ v) := h1.symm
    have h3 := congrArg ((χ x : ℂ) • ·) h2
    rw [smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      one_smul] at h3
    exact h3
  have hinner : ⟪U g⁻¹ w, U h⁻¹ w'⟫_ℂ =
      (χ (g⁻¹ * h) : ℂ) * ⟪U g⁻¹ w, U h⁻¹ w'⟫_ℂ := by
    calc ⟪U g⁻¹ w, U h⁻¹ w'⟫_ℂ
        = ⟪V χ (U g⁻¹ w), V χ (U h⁻¹ w')⟫_ℂ := ((V χ).inner_map_map _ _).symm
      _ = ⟪(χ g : ℂ) • U g⁻¹ (V χ w), (χ h : ℂ) • U h⁻¹ (V χ w')⟫_ℂ := by
            rw [hVU g w, hVU h w']
      _ = ⟪(χ g : ℂ) • U g⁻¹ w, (χ h : ℂ) • U h⁻¹ w'⟫_ℂ := by rw [hw χ, hw' χ]
      _ = star (χ g : ℂ) * (χ h : ℂ) * ⟪U g⁻¹ w, U h⁻¹ w'⟫_ℂ := by
            rw [inner_smul_left, inner_smul_right, starRingEnd_apply]
            ring
      _ = (χ g⁻¹ : ℂ) * (χ h : ℂ) * ⟪U g⁻¹ w, U h⁻¹ w'⟫_ℂ := by
            rw [star_char_eq]
      _ = (χ (g⁻¹ * h) : ℂ) * ⟪U g⁻¹ w, U h⁻¹ w'⟫_ℂ := by
            rw [map_mul, Units.val_mul]
  have hsub : ((χ (g⁻¹ * h) : ℂ) - 1) * ⟪U g⁻¹ w, U h⁻¹ w'⟫_ℂ = 0 := by
    rw [sub_mul, one_mul, ← hinner, sub_self]
  have hne0 : (χ (g⁻¹ * h) : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hχ (Units.ext h))
  exact (mul_eq_zero.mp hsub).resolve_left hne0

/-- Isometric intertwiner `L²(G) →ₗᵢ[ℂ] H` generated by a unit vector `w` in the
`1`-eigenspace of `V`. -/
private def weylIntertwiner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : (G →* ℂˣ) →* (H ≃ₗᵢ[ℂ] H))
    (hweyl : ∀ g χ v, U g (V χ v) = (χ g : ℂ) • V χ (U g v))
    (w : H) (hw_norm : ‖w‖ = 1) (hw : ∀ χ, V χ w = w) :
    PiLp 2 (fun _ : G => ℂ) →ₗᵢ[ℂ] H where
  toFun f := ∑ g : G, (f g) • U g⁻¹ w
  map_add' f₁ f₂ := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]
  norm_map' f := by
    classical
    have hsq : ‖∑ g : G, (f g) • U g⁻¹ w‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← Complex.ofReal_inj]
      have hL : ((‖∑ g : G, (f g) • U g⁻¹ w‖ ^ 2 : ℝ) : ℂ) =
          ⟪∑ g : G, (f g) • U g⁻¹ w, ∑ h : G, (f h) • U h⁻¹ w⟫_ℂ := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      have hR : ((‖f‖ ^ 2 : ℝ) : ℂ) = ∑ g : G, star (f g) * f g := by
        rw [PiLp.norm_sq_eq_of_L2]
        push_cast
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [hL, hR, sum_inner]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [inner_sum]
      have hterm : ∀ h : G, ⟪(f g) • U g⁻¹ w, (f h) • U h⁻¹ w⟫_ℂ =
          if h = g then star (f g) * f g else 0 := by
        intro h
        rw [inner_smul_left, inner_smul_right, starRingEnd_apply]
        by_cases hhg : h = g
        · subst hhg
          rw [(U h⁻¹).inner_map_map]
          have hww : ⟪w, w⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hw_norm]; norm_num
          rw [hww, mul_one]; simp
        · rw [inner_weyl_eig_eq_zero G U V hweyl hw hw (Ne.symm hhg)]
          simp [hhg]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private lemma weylIntertwiner_U
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : (G →* ℂˣ) →* (H ≃ₗᵢ[ℂ] H))
    (hweyl : ∀ g χ v, U g (V χ v) = (χ g : ℂ) • V χ (U g v))
    (w : H) (hw_norm : ‖w‖ = 1) (hw : ∀ χ, V χ w = w)
    (g : G) (f : PiLp 2 (fun _ : G => ℂ)) :
    weylIntertwiner G U V hweyl w hw_norm hw (schrodU G g f) =
      U g (weylIntertwiner G U V hweyl w hw_norm hw f) := by
  dsimp [weylIntertwiner, schrodU]
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => ?_
  rw [map_smul]
  change f (g * x) • U x⁻¹ w = f (g * x) • U g (U (g * x)⁻¹ w)
  congr 1
  have h1 : g * (g * x)⁻¹ = x⁻¹ := by simp
  have h2 := congrArg (fun φ => φ w) (map_mul U g (g * x)⁻¹)
  rw [h1] at h2
  exact h2

private lemma weylIntertwiner_V
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : (G →* ℂˣ) →* (H ≃ₗᵢ[ℂ] H))
    (hweyl : ∀ g χ v, U g (V χ v) = (χ g : ℂ) • V χ (U g v))
    (w : H) (hw_norm : ‖w‖ = 1) (hw : ∀ χ, V χ w = w)
    (χ : G →* ℂˣ) (f : PiLp 2 (fun _ : G => ℂ)) :
    weylIntertwiner G U V hweyl w hw_norm hw (schrodV G χ f) =
      V χ (weylIntertwiner G U V hweyl w hw_norm hw f) := by
  dsimp [weylIntertwiner, schrodV]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul]
  have hVU : V χ (U x⁻¹ w) = (χ x : ℂ) • U x⁻¹ w := by
    have h1 := hweyl x⁻¹ χ w
    have h2 : (χ x⁻¹ : ℂ) • V χ (U x⁻¹ w) = U x⁻¹ (V χ w) := h1.symm
    rw [hw χ] at h2
    have h3 := congrArg ((χ x : ℂ) • ·) h2
    rw [smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      one_smul] at h3
    exact h3
  rw [hVU, smul_smul, mul_comm]

/-- **Stone-von Neumann Uniqueness Theorem**:
Any irreducible unitary representation `(H, U, V)` of the Weyl commutation relations
over a finite abelian group `G` on a nonzero Hilbert space `H` is unitarily equivalent to
the Schrödinger representation on `L²(G)`. -/
theorem stone_von_neumann_unique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : (G →* ℂˣ) →* (H ≃ₗᵢ[ℂ] H))
    (hweyl : ∀ g χ v, U g (V χ v) = (χ g : ℂ) • V χ (U g v))
    (hirr : ∀ W : Submodule ℂ H, IsClosed (W : Set H) →
      (∀ g : G, W.map (U g : H →ₗ[ℂ] H) ≤ W) →
      (∀ χ : G →* ℂˣ, W.map (V χ : H →ₗ[ℂ] H) ≤ W) →
      W = ⊥ ∨ W = ⊤) :
    ∃ Φ : PiLp 2 (fun _ : G => ℂ) ≃ₗᵢ[ℂ] H,
      (∀ g f, Φ (schrodU G g f) = U g (Φ f)) ∧
      (∀ χ f, Φ (schrodV G χ f) = V χ (Φ f)) := by
  classical
  let : Fintype (G →* ℂˣ) := @Fintype.ofFinite _ (finite_chars G)
  let P : G → H → H := fun x v =>
    (Fintype.card G : ℂ)⁻¹ • ∑ χ : (G →* ℂˣ), (χ x⁻¹ : ℂ) • V χ v
  have hP_sum : ∀ v : H, ∑ x : G, P x v = v := by
    intro v
    dsimp [P]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hsum : ∑ χ : (G →* ℂˣ), ∑ x : G, (χ x⁻¹ : ℂ) • V χ v =
        (Fintype.card G : ℂ) • v := by
      have hterm : ∀ χ : (G →* ℂˣ), ∑ x : G, (χ x⁻¹ : ℂ) • V χ v =
          if χ = 1 then (Fintype.card G : ℂ) • v else 0 := by
        intro χ
        rw [← Finset.sum_smul]
        have h1 : ∀ x : G, (χ x⁻¹ : ℂ) = (χ⁻¹ x : ℂ) := fun x => by simp
        simp_rw [h1]
        rw [sum_char_eq]
        have hiff : χ⁻¹ = (1 : G →* ℂˣ) ↔ χ = 1 :=
          ⟨fun h => by ext g; have := congrArg (fun f : G →* ℂˣ => f g) h; simpa using this,
            fun h => by subst h; ext g; simp⟩
        simp only [hiff]
        split_ifs with h1'
        · subst h1'; simp
        · simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]
  have hPV : ∀ x : G, ∀ χ : G →* ℂˣ, ∀ v : H, V χ (P x v) = (χ x : ℂ) • P x v := by
    intro x χ v
    dsimp [P]
    rw [map_smul, map_sum, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun ψ => ?_
    simp only [Equiv.coe_mulLeft, map_smul]
    have hVmul : V (χ * ψ) v = V χ (V ψ v) := by
      rw [map_mul]; rfl
    rw [hVmul, smul_smul]
    refine congrArg (fun c : ℂ => c • V χ (V ψ v)) ?_
    simp [MonoidHom.mul_apply, Units.val_mul]
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hex_x : ∃ x : G, P x v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    rw [← hP_sum v]
    exact Finset.sum_eq_zero fun x _ => hall x
  obtain ⟨x₀, hx₀⟩ := hex_x
  let w₀ := U x₀ (P x₀ v)
  have hw₀ : w₀ ≠ 0 := fun h0 => hx₀ ((U x₀).injective (by simpa [w₀] using h0))
  let w : H := ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀
  have hw_norm : ‖w‖ = 1 := by
    simp [w, norm_smul, hw₀]
  have hw_eig : ∀ χ : G →* ℂˣ, V χ w = w := by
    intro χ
    change V χ (((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀) = ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀
    rw [LinearIsometryEquiv.map_smul]
    congr 1
    dsimp [w₀]
    have h1 := hweyl x₀ χ (P x₀ v)
    have h2 : (χ x₀⁻¹ : ℂ) • U x₀ (V χ (P x₀ v)) = V χ (U x₀ (P x₀ v)) := by
      have h3 := congrArg ((χ x₀⁻¹ : ℂ) • ·) h1
      rw [smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        one_smul] at h3
      exact h3
    rw [← h2, hPV x₀ χ v, map_smul, smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel,
      map_one, Units.val_one, one_smul]
  let Φ₀ := weylIntertwiner G U V hweyl w hw_norm hw_eig
  let W : Submodule ℂ H := LinearMap.range Φ₀.toLinearMap
  have hW_closed : IsClosed (W : Set H) := by
    change IsClosed (Set.range Φ₀)
    exact Φ₀.isometry.isClosedEmbedding.isClosed_range
  have hWU : ∀ g : G, W.map (U g : H →ₗ[ℂ] H) ≤ W := by
    rintro g _ ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨schrodU G g f, by
      change Φ₀ (schrodU G g f) = U g (Φ₀ f)
      exact weylIntertwiner_U G U V hweyl w hw_norm hw_eig g f⟩
  have hWV : ∀ χ : G →* ℂˣ, W.map (V χ : H →ₗ[ℂ] H) ≤ W := by
    rintro χ _ ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨schrodV G χ f, by
      change Φ₀ (schrodV G χ f) = V χ (Φ₀ f)
      exact weylIntertwiner_V G U V hweyl w hw_norm hw_eig χ f⟩
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    let δ1 : PiLp 2 (fun _ : G => ℂ) := WithLp.toLp 2 (fun x : G => if x = 1 then (1 : ℂ) else 0)
    have hΦδ : Φ₀ δ1 = w := by
      dsimp [Φ₀, weylIntertwiner, δ1]
      have hterm : ∀ g : G, (if g = 1 then (1 : ℂ) else 0) • U g⁻¹ w =
          if g = 1 then w else 0 := by
        intro g
        by_cases hg : g = 1
        · subst hg; rw [inv_one, map_one]; simp
        · simp [hg]
      simp_rw [hterm]
      simp
    have hwW : w ∈ W := ⟨δ1, hΦδ⟩
    rw [hbot, Submodule.mem_bot] at hwW
    have hnorm0 : ‖w‖ = 0 := by rw [hwW, norm_zero]
    linarith [hw_norm]
  have hW_top : W = ⊤ := (hirr W hW_closed hWU hWV).resolve_left hW_ne_bot
  have hΦ_surj : Function.Surjective Φ₀ := by
    intro y
    have hy : y ∈ W := hW_top ▸ Submodule.mem_top
    exact hy
  let Φ : PiLp 2 (fun _ : G => ℂ) ≃ₗᵢ[ℂ] H :=
    LinearIsometryEquiv.ofSurjective Φ₀ hΦ_surj
  exact ⟨Φ, weylIntertwiner_U G U V hweyl w hw_norm hw_eig,
    weylIntertwiner_V G U V hweyl w hw_norm hw_eig⟩

/-- **Stone-von Neumann Direct Sum Decomposition Theorem**:
Any finite-dimensional unitary representation `(H, U, V)` of the Weyl commutation relations
over a finite abelian group `G` is unitarily equivalent to a finite orthogonal direct sum
of copies of the Schrödinger representation on `L²(G)`. -/
theorem stone_von_neumann_direct_sum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : (G →* ℂˣ) →* (H ≃ₗᵢ[ℂ] H))
    (hweyl : ∀ g χ v, U g (V χ v) = (χ g : ℂ) • V χ (U g v)) :
    ∃ (m : ℕ) (Φ : PiLp 2 (fun _ : Fin m => PiLp 2 (fun _ : G => ℂ)) ≃ₗᵢ[ℂ] H),
      (∀ g f, Φ (WithLp.toLp 2 fun i => schrodU G g (f i)) = U g (Φ f)) ∧
      (∀ χ f, Φ (WithLp.toLp 2 fun i => schrodV G χ (f i)) = V χ (Φ f)) := by
  classical
  have : Finite (G →* ℂˣ) := by
    obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ
    exact Finite.of_equiv G e.symm.toEquiv
  let : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  let H₀ : Submodule ℂ H :=
    { carrier := {w : H | ∀ χ : G →* ℂˣ, V χ w = w}
      add_mem' := fun hx hy χ => by simp [hx χ, hy χ]
      zero_mem' := fun χ => by simp
      smul_mem' := fun c x hx χ => by simp [hx χ] }
  let m := Module.finrank ℂ H₀
  let e₀ : OrthonormalBasis (Fin m) ℂ H₀ := stdOrthonormalBasis ℂ H₀
  let Φ₀ : PiLp 2 (fun _ : Fin m => PiLp 2 (fun _ : G => ℂ)) →ₗᵢ[ℂ] H :=
    { toFun := fun f => ∑ i : Fin m, ∑ g : G, (f i g) • U g⁻¹ (e₀ i : H)
      map_add' := fun f₁ f₂ => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]
      norm_map' := fun f => by
        have hsq : ‖∑ i : Fin m, ∑ g : G, (f i g) • U g⁻¹ (e₀ i : H)‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [← Complex.ofReal_inj]
          have hL : ((‖∑ i : Fin m, ∑ g : G, (f i g) • U g⁻¹ (e₀ i : H)‖ ^ 2 : ℝ) : ℂ) =
              ⟪∑ i : Fin m, ∑ g : G, (f i g) • U g⁻¹ (e₀ i : H),
                ∑ j : Fin m, ∑ h : G, (f j h) • U h⁻¹ (e₀ j : H)⟫_ℂ := by
            rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
          have hR : ((‖f‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin m, ∑ g : G, star (f i g) * f i g := by
            rw [PiLp.norm_sq_eq_of_L2]
            push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]
            push_cast
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; rfl
          rw [hL, hR, sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_inner]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [inner_sum]
          have hterm_j : ∀ j : Fin m,
              ⟪(f i g) • U g⁻¹ (e₀ i : H), ∑ h : G, (f j h) • U h⁻¹ (e₀ j : H)⟫_ℂ =
                if j = i then star (f i g) * f i g else 0 := by
            intro j
            rw [inner_sum]
            have hterm_h : ∀ h : G,
                ⟪(f i g) • U g⁻¹ (e₀ i : H), (f j h) • U h⁻¹ (e₀ j : H)⟫_ℂ =
                  if h = g then (if j = i then star (f i g) * f i g else 0) else 0 := by
              intro h
              rw [inner_smul_left, inner_smul_right, starRingEnd_apply]
              by_cases hhg : h = g
              · subst hhg
                rw [(U h⁻¹).inner_map_map]
                have hee : ⟪(e₀ i : H), (e₀ j : H)⟫_ℂ = if i = j then 1 else 0 := by
                  change ⟪e₀ i, e₀ j⟫_ℂ = _
                  exact orthonormal_iff_ite.mp e₀.orthonormal i j
                rw [hee]
                by_cases hji : j = i
                · subst hji; simp
                · have hij : i ≠ j := Ne.symm hji
                  simp [hij, hji]
              · rw [inner_weyl_eig_eq_zero G U V hweyl (e₀ i).2 (e₀ j).2 (Ne.symm hhg)]
                simp [hhg]
            simp only [hterm_h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp only [hterm_j, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq }
  let P : G → H → H := fun x v =>
    (Fintype.card G : ℂ)⁻¹ • ∑ χ : (G →* ℂˣ), (χ x⁻¹ : ℂ) • V χ v
  have hP_sum : ∀ v : H, ∑ x : G, P x v = v := by
    intro v
    dsimp [P]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hsum : ∑ χ : (G →* ℂˣ), ∑ x : G, (χ x⁻¹ : ℂ) • V χ v =
        (Fintype.card G : ℂ) • v := by
      have hterm : ∀ χ : (G →* ℂˣ), ∑ x : G, (χ x⁻¹ : ℂ) • V χ v =
          if χ = 1 then (Fintype.card G : ℂ) • v else 0 := by
        intro χ
        rw [← Finset.sum_smul]
        have h1 : ∀ x : G, (χ x⁻¹ : ℂ) = (χ⁻¹ x : ℂ) := fun x => by simp
        simp_rw [h1]
        rw [sum_char_eq]
        have hiff : χ⁻¹ = (1 : G →* ℂˣ) ↔ χ = 1 :=
          ⟨fun h => by ext g; have := congrArg (fun f : G →* ℂˣ => f g) h; simpa using this,
            fun h => by subst h; ext g; simp⟩
        simp only [hiff]
        split_ifs with h1'
        · subst h1'; simp
        · simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]
  have hPV : ∀ x : G, ∀ χ : G →* ℂˣ, ∀ v : H, V χ (P x v) = (χ x : ℂ) • P x v := by
    intro x χ v
    dsimp [P]
    rw [map_smul, map_sum, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun ψ => ?_
    simp only [Equiv.coe_mulLeft, map_smul]
    have hVmul : V (χ * ψ) v = V χ (V ψ v) := by
      rw [map_mul]; rfl
    rw [hVmul, smul_smul]
    refine congrArg (fun c : ℂ => c • V χ (V ψ v)) ?_
    simp [MonoidHom.mul_apply, Units.val_mul]
  have hΦ_surj : Function.Surjective Φ₀ := by
    intro v
    have hUx_mem : ∀ x : G, U x (P x v) ∈ H₀ := by
      intro x χ
      have h1 := hweyl x χ (P x v)
      have h2 : (χ x⁻¹ : ℂ) • U x (V χ (P x v)) = V χ (U x (P x v)) := by
        have h3 := congrArg ((χ x⁻¹ : ℂ) • ·) h1
        rw [smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
          one_smul] at h3
        exact h3
      rw [← h2, hPV x χ v, map_smul, smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel,
        map_one, Units.val_one, one_smul]
    let f : PiLp 2 (fun _ : Fin m => PiLp 2 (fun _ : G => ℂ)) :=
      WithLp.toLp 2 fun i => WithLp.toLp 2 fun x => ⟪e₀ i, ⟨U x (P x v), hUx_mem x⟩⟫_ℂ
    refine ⟨f, ?_⟩
    change ∑ i : Fin m, ∑ x : G, ⟪e₀ i, ⟨U x (P x v), hUx_mem x⟩⟫_ℂ • U x⁻¹ (e₀ i : H) = v
    rw [Finset.sum_comm]
    calc ∑ x : G, ∑ i : Fin m, ⟪e₀ i, ⟨U x (P x v), hUx_mem x⟩⟫_ℂ • U x⁻¹ (e₀ i : H)
        = ∑ x : G, U x⁻¹ (∑ i : Fin m, ⟪e₀ i, ⟨U x (P x v), hUx_mem x⟩⟫_ℂ • (e₀ i : H)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (map_smul (U x⁻¹) _ _).symm
      _ = ∑ x : G, U x⁻¹ (U x (P x v)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1
            have hrepr := congrArg Subtype.val
              (e₀.sum_repr' ⟨U x (P x v), hUx_mem x⟩)
            simpa [Submodule.coe_sum, Submodule.coe_smul] using hrepr
      _ = ∑ x : G, P x v := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hinv : (U x⁻¹) (U x (P x v)) = P x v := by
              have := congrArg (fun φ => φ (P x v)) (map_mul U x⁻¹ x)
              simp
            exact hinv
      _ = v := hP_sum v
  let Φ := LinearIsometryEquiv.ofSurjective Φ₀ hΦ_surj
  refine ⟨m, Φ, ?_, ?_⟩
  · intro g f
    change Φ₀ (WithLp.toLp 2 fun i => schrodU G g (f i)) = U g (Φ₀ f)
    dsimp [Φ₀]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => ?_
    rw [map_smul]
    change f i (g * x) • U x⁻¹ (e₀ i : H) = f i (g * x) • U g (U (g * x)⁻¹ (e₀ i : H))
    congr 1
    have h1 : g * (g * x)⁻¹ = x⁻¹ := by simp
    have h2 := congrArg (fun φ => φ (e₀ i : H)) (map_mul U g (g * x)⁻¹)
    rw [h1] at h2
    exact h2
  · intro χ f
    change Φ₀ (WithLp.toLp 2 fun i => schrodV G χ (f i)) = V χ (Φ₀ f)
    dsimp [Φ₀]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul]
    have hVU : V χ (U x⁻¹ (e₀ i : H)) = (χ x : ℂ) • U x⁻¹ (e₀ i : H) := by
      have h1 := hweyl x⁻¹ χ (e₀ i : H)
      have h2 : (χ x⁻¹ : ℂ) • V χ (U x⁻¹ (e₀ i : H)) = U x⁻¹ (V χ (e₀ i : H)) := h1.symm
      rw [(e₀ i).2 χ] at h2
      have h3 := congrArg ((χ x : ℂ) • ·) h2
      rw [smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
        one_smul] at h3
      exact h3
    change ((χ x : ℂ) * f i x) • U x⁻¹ (e₀ i : H) = f i x • V χ (U x⁻¹ (e₀ i : H))
    rw [hVU, smul_smul, mul_comm]

end StoneVonNeumann
