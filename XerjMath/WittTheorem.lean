/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Witt's Extension and Cancellation Theorems

This file formalizes Witt's theorem (`Q8028529`) for finite-dimensional non-degenerate
symmetric bilinear (and quadratic) spaces over a field `K` of characteristic `≠ 2`:
1. `witt_extension`: any isometry `f : U ≃ₗ[K] W` between subspaces `U, W ≤ V` extends to a
   global isometry `F : V ≃ₗ[K] V` of `(V, B)`.
2. `witt_cancellation`: if `(V₁ ⊕ U, B₁ ⊕ B_U)` is isometric to `(V₂ ⊕ U, B₂ ⊕ B_U)`,
   then `(V₁, B₁)` is isometric to `(V₂, B₂)`.
3. `witt_extension_quadratic` and `witt_cancellation_quadratic`: versions stated directly
   for `QuadraticForm K V` with `Invertible (2 : K)` (or `(2 : K) ≠ 0`).
-/

@[expose] public section

namespace WittTheorem

/-! ### 1. Householder Reflections and Duality Helper -/

/-- Householder reflection across `zᗮ` for an anisotropic vector `z` (`B z z ≠ 0`). -/
private def reflect {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (z : V) : V →ₗ[K] V where
  toFun x := x - ((2 : K) * B x z / B z z) • z
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply]
    have h : (2 : K) * (B x z + B y z) / B z z =
        (2 : K) * B x z / B z z + (2 : K) * B y z / B z z := by ring
    rw [h, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : (2 : K) * (c * B x z) / B z z = c * ((2 : K) * B x z / B z z) := by ring
    rw [h, smul_sub, smul_smul]

private lemma reflect_involutive {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (_hsymm : B.IsSymm) {z : V} (hz : B z z ≠ 0) (x : V) :
    reflect B z (reflect B z x) = x := by
  dsimp [reflect]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have h1 : (2 : K) * (B x z - (2 * B x z / B z z) * B z z) / B z z =
      -(2 * B x z / B z z) := by
    field_simp
    ring
  rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]

private def reflectEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hsymm : B.IsSymm) {z : V} (hz : B z z ≠ 0) : V ≃ₗ[K] V :=
  LinearEquiv.ofInvolutive (reflect B z) (reflect_involutive B hsymm hz)

private lemma reflect_isometry {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hsymm : B.IsSymm) {z : V} (hz : B z z ≠ 0) (x y : V) :
    B (reflect B z x) (reflect B z y) = B x y := by
  dsimp [reflect]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hzy : B z y = B y z := hsymm.eq z y
  rw [hzy]
  field_simp
  ring

private lemma reflect_self_of_orthogonal {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) {z x : V} (hxz : B x z = 0) :
    reflect B z x = x := by
  dsimp [reflect]
  rw [hxz, mul_zero, zero_div, zero_smul, sub_zero]

private lemma reflect_map_of_iso {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hsymm : B.IsSymm) {u u' : V}
    (hu : B u u = B u' u') (hz : B (u - u') (u - u') ≠ 0) :
    reflect B (u - u') u = u' := by
  dsimp [reflect]
  have hBzz : B (u - u') (u - u') = 2 * B u (u - u') := by
    simp only [map_sub, LinearMap.sub_apply]
    have h1 : B u' u = B u u' := hsymm.eq u' u
    rw [h1, hu]
    ring
  rw [hBzz]
  have hfrac : 2 * B u (u - u') / (2 * B u (u - u')) = 1 :=
    div_self (hBzz ▸ hz)
  rw [hfrac, one_smul, sub_sub_cancel]

private lemma reflect_neg_self {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) {z : V} (hz : B z z ≠ 0) :
    reflect B z (-z) = z := by
  dsimp [reflect]
  simp only [map_neg, LinearMap.neg_apply]
  have hfrac : (2 : K) * -B z z / B z z = -2 := by field_simp
  rw [hfrac, neg_smul, sub_neg_eq_add]
  module

/-- Over a field `K`, any nonzero vector `u` in a `K`-module `W` has a dual functional `φ` with `φ u ≠ 0`. -/
private lemma exists_dual_apply_ne_zero {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {u : W} (hu : u ≠ 0) : ∃ φ : Module.Dual K W, φ u ≠ 0 := by
  let b := Module.Free.chooseBasis K W
  have hex : ∃ i, b.repr u i ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    apply b.repr.injective
    ext i
    simp [h i]
  obtain ⟨i, hi⟩ := hex
  exact ⟨(Finsupp.lapply i).comp b.repr.toLinearMap, hi⟩

/-- For any subspace `U₀ ≤ V` and `u ∉ U₀`, if `B` is symmetric, non-degenerate, and `V` is
finite-dimensional, there exists `v ∈ V` orthogonal to `U₀` with `B u v = 1`. -/
private lemma exists_orthogonal_apply_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hsymm : B.IsSymm)
    (hnd : B.Nondegenerate) (U₀ : Submodule K V) {u : V} (hu : u ∉ U₀) :
    ∃ v : V, (∀ x ∈ U₀, B x v = 0) ∧ B u v = 1 := by
  let toDual : V →ₗ[K] Module.Dual K V :=
    { toFun := fun v => B v
      map_add' := fun v w => by ext x; simp
      map_smul' := fun c v => by ext x; simp }
  have hinj : Function.Injective toDual := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact hnd.1 v fun x => by
      have := LinearMap.congr_fun hv x
      simpa [toDual] using this
  have hsurj : Function.Surjective toDual := by
    have hfin : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
      Subspace.dual_finrank_eq
    exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm |>.mp hinj
  let uq : V ⧸ U₀ := Submodule.Quotient.mk u
  have huq_ne : uq ≠ 0 := by
    intro h0
    exact hu ((Submodule.Quotient.mk_eq_zero U₀).mp h0)
  obtain ⟨ψ, hψ⟩ := exists_dual_apply_ne_zero (K := K) (W := V ⧸ U₀) huq_ne
  let φ : Module.Dual K V := ((ψ uq)⁻¹ • ψ).comp U₀.mkQ
  have hφ_U₀ : ∀ x ∈ U₀, φ x = 0 := fun x hx => by
    simp [φ, (Submodule.Quotient.mk_eq_zero U₀).mpr hx]
  have hφ_u : φ u = 1 := by
    simp [φ, uq, inv_mul_cancel₀ hψ]
  obtain ⟨v, hv⟩ := hsurj φ
  refine ⟨v, fun x hx => ?_, ?_⟩
  · have := LinearMap.congr_fun hv x
    rw [hsymm.eq x v]
    simpa [toDual, hφ_U₀ x hx] using this
  · have := LinearMap.congr_fun hv u
    rw [hsymm.eq u v]
    simpa [toDual, hφ_u] using this

/-! ### 2. Witt's Extension Theorem -/

/-- **Witt's Extension Theorem** (bilinear form version):
for a finite-dimensional non-degenerate symmetric bilinear space `(V, B)` over a field `K`
with `(2 : K) ≠ 0`, any isometry `f : U ≃ₗ[K] W` between two subspaces `U, W ≤ V` extends
to a global isometry `F : V ≃ₗ[K] V`. -/
theorem witt_extension {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    (B : LinearMap.BilinForm K V) (hsymm : B.IsSymm) (hnd : B.Nondegenerate)
    {U W : Submodule K V} (f : U ≃ₗ[K] W)
    (hf : ∀ x y : U, B (f x) (f y) = B x y) :
    ∃ F : V ≃ₗ[K] V, (∀ x y : V, B (F x) (F y) = B x y) ∧ ∀ x : U, (F x.1 : V) = f x := by
  -- Induct on `n = Module.finrank K U`
  suffices h : ∀ n : ℕ, ∀ {U W : Submodule K V} (f : U ≃ₗ[K] W),
      Module.finrank K U = n → (∀ x y : U, B (f x) (f y) = B x y) →
      ∃ F : V ≃ₗ[K] V, (∀ x y : V, B (F x) (F y) = B x y) ∧ ∀ x : U, (F x.1 : V) = f x from
    h (Module.finrank K U) f rfl hf
  intro n
  induction n with
  | zero =>
    intro U W f hfin _
    have hU0 : U = ⊥ := Submodule.finrank_eq_zero.mp hfin
    refine ⟨LinearEquiv.refl K V, fun _ _ => rfl, fun x => ?_⟩
    have hx : x = 0 := Subtype.ext (by
      have hx2 : x.1 ∈ (⊥ : Submodule K V) := hU0 ▸ x.2
      exact hx2)
    simp [hx]
  | succ m ih =>
    intro U W f hfin hf
    -- Helper: given a hyperplane `U₀ ≤ U` of finrank `m` and `u ∈ U \ U₀` such that `U = U₀ ⊔ K ∙ u`,
    -- reduce via `ih` to `f` fixing `U₀` pointwise, then extend!
    have hreduce : ∀ (U₀ : Submodule K V) (hU₀_le : U₀ ≤ U) (hU₀_fin : Module.finrank K U₀ = m)
        (u : U) (hU₀_orth : ∀ x ∈ U₀, B x u.1 = 0)
        (hu_not : u.1 ∉ U₀) (hspan : ∀ x : U, ∃ x₀ ∈ U₀, ∃ c : K, x.1 = x₀ + c • u.1),
        ∃ F : V ≃ₗ[K] V, (∀ x y : V, B (F x) (F y) = B x y) ∧ ∀ x : U, (F x.1 : V) = f x := by
      intro U₀ hU₀_le hU₀_fin u hU₀_orth hu_not hspan
      -- Restrict `f` to `U₀`
      let inc : U₀ →ₗ[K] U := Submodule.inclusion hU₀_le
      let W₀ : Submodule K V := Submodule.map (W.subtype.comp (f.toLinearMap.comp inc)) ⊤
      let f₀ : U₀ ≃ₗ[K] W₀ :=
        { toFun := fun x => ⟨f (inc x), Submodule.mem_map.mpr ⟨x, Submodule.mem_top, rfl⟩⟩
          invFun := fun y => by
            have hy : ∃ x : U₀, (f (inc x) : V) = y.1 := by
              obtain ⟨x, _, hx⟩ := Submodule.mem_map.mp y.2
              exact ⟨x, hx⟩
            exact Classical.choose hy
          left_inv := fun x => by
            have hx : ∃ x' : U₀, (f (inc x') : V) = (f (inc x) : V) := ⟨x, rfl⟩
            have hspec := Classical.choose_spec hx
            exact Subtype.ext (congr_arg Subtype.val
              (Submodule.inclusion_injective hU₀_le (f.injective (Subtype.ext hspec))))
          right_inv := fun y => by
            have hy : ∃ x : U₀, (f (inc x) : V) = y.1 := by
              obtain ⟨x, _, hx⟩ := Submodule.mem_map.mp y.2
              exact ⟨x, hx⟩
            exact Subtype.ext (Classical.choose_spec hy)
          map_add' := fun x y => by ext; simp
          map_smul' := fun c x => by ext; simp }
      have hf₀ : ∀ x y : U₀, B (f₀ x) (f₀ y) = B x y := fun x y => hf (inc x) (inc y)
      obtain ⟨F₀, hF₀_iso, hF₀_ext⟩ := ih f₀ hU₀_fin hf₀
      let u' : V := F₀.symm (f u)
      have hF₀_symm_iso : ∀ x y : V, B (F₀.symm x) (F₀.symm y) = B x y := fun x y => by
        have := hF₀_iso (F₀.symm x) (F₀.symm y)
        simpa using this.symm
      have hF₀_symm_U₀ : ∀ (x : V) (hx : x ∈ U₀), F₀.symm (f ⟨x, hU₀_le hx⟩) = x := by
        intro x hx
        have h1 : (F₀ x : V) = (f ⟨x, hU₀_le hx⟩ : V) := hF₀_ext ⟨x, hx⟩
        rw [← h1, LinearEquiv.symm_apply_apply]
      have hu'_norm : B u' u' = B u.1 u.1 := by
        dsimp [u']
        rw [hF₀_symm_iso, hf u u]
      have hu'_orth : ∀ x ∈ U₀, B x u' = 0 := by
        intro x hx
        dsimp [u']
        rw [← hF₀_symm_U₀ x hx, hF₀_symm_iso, hf ⟨x, hU₀_le hx⟩ u]
        exact hU₀_orth x hx
      have hu'_not : u' ∉ U₀ := by
        intro hu'mem
        have h1 := hF₀_symm_U₀ u' hu'mem
        have h2 : F₀ u' = (f u : V) := F₀.apply_symm_apply (f u)
        have h3 : (f ⟨u', hU₀_le hu'mem⟩ : V) = (f u : V) := by
          have := hF₀_ext ⟨u', hu'mem⟩
          change F₀ u' = (f ⟨u', hU₀_le hu'mem⟩ : V) at this
          rw [← this, h2]
        have h4 := f.injective (Subtype.ext h3)
        have h5 : u' = u.1 := congr_arg Subtype.val h4
        exact hu_not (h5 ▸ hu'mem)
      -- Find an isometry `G : V ≃ₗ[K] V` fixing `U₀` pointwise and mapping `u.1 ↦ u'`
      have hG : ∃ G : V ≃ₗ[K] V, (∀ x y : V, B (G x) (G y) = B x y) ∧
          (∀ x ∈ U₀, G x = x) ∧ G u.1 = u' := by
        by_cases hani : B u.1 u.1 ≠ 0
        · -- Case A: `B u.1 u.1 ≠ 0`
          have hsum_ne : B (u.1 - u') (u.1 - u') + B (u.1 + u') (u.1 + u') ≠ 0 := by
            have hadd : B (u.1 - u') (u.1 - u') + B (u.1 + u') (u.1 + u') = 4 * B u.1 u.1 := by
              simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
              rw [hu'_norm]
              ring
            rw [hadd]
            have h4 : (4 : K) ≠ 0 := by
              have : (4 : K) = 2 * 2 := by ring
              rw [this]; exact mul_ne_zero h2 h2
            exact mul_ne_zero h4 hani
          by_cases hsub : B (u.1 - u') (u.1 - u') ≠ 0
          · refine ⟨reflectEquiv B hsymm hsub, reflect_isometry B hsymm hsub,
              fun x hx => reflect_self_of_orthogonal B (by
                simp only [map_sub, hU₀_orth x hx, hu'_orth x hx, sub_self]),
              reflect_map_of_iso B hsymm hu'_norm.symm hsub⟩
          · push Not at hsub
            have hadd : B (u.1 + u') (u.1 + u') ≠ 0 := by
              intro h0; apply hsum_ne; rw [hsub, h0, add_zero]
            have hu'_ne : B u' u' ≠ 0 := hu'_norm ▸ hani
            let R₁ := reflectEquiv B hsymm hadd
            let R₂ := reflectEquiv B hsymm hu'_ne
            refine ⟨R₁.trans R₂, fun x y => by
                change B (reflect B u' (reflect B (u.1 + u') x)) (reflect B u' (reflect B (u.1 + u') y)) = B x y
                rw [reflect_isometry B hsymm hu'_ne, reflect_isometry B hsymm hadd],
              fun x hx => by
                dsimp [R₁, R₂, reflectEquiv]
                have hx1 : reflect B (u.1 + u') x = x :=
                  reflect_self_of_orthogonal B (by
                    simp only [map_add, hU₀_orth x hx, hu'_orth x hx, add_zero])
                have hx2 : reflect B u' x = x := reflect_self_of_orthogonal B (hu'_orth x hx)
                change reflect B u' (reflect B (u.1 + u') x) = x
                rw [hx1, hx2],
              by
                have hneg_norm : B u.1 u.1 = B (-u') (-u') := by
                  simp [hu'_norm]
                have h1 : reflect B (u.1 + u') u.1 = -u' := by
                  have := reflect_map_of_iso B hsymm hneg_norm (by simpa [sub_neg_eq_add] using hadd)
                  simpa [sub_neg_eq_add] using this
                change reflect B u' (reflect B (u.1 + u') u.1) = u'
                rw [h1, reflect_neg_self B hu'_ne]⟩
        · -- Case B: `B u.1 u.1 = 0` (so `B u' u' = 0` as well)
          push Not at hani
          have hu'_0 : B u' u' = 0 := hu'_norm.trans hani
          by_cases huu' : B u.1 u' ≠ 0
          · have hsub : B (u.1 - u') (u.1 - u') ≠ 0 := by
              have heq : B (u.1 - u') (u.1 - u') = -(2 * B u.1 u') := by
                simp only [map_sub, LinearMap.sub_apply, hani, hu'_0, hsymm.eq u' u.1]
                ring
              rw [heq]
              exact neg_ne_zero.mpr (mul_ne_zero h2 huu')
            refine ⟨reflectEquiv B hsymm hsub, reflect_isometry B hsymm hsub,
              fun x hx => reflect_self_of_orthogonal B (by
                simp only [map_sub, hU₀_orth x hx, hu'_orth x hx, sub_self]),
              reflect_map_of_iso B hsymm hu'_norm.symm hsub⟩
          · push Not at huu'
            obtain ⟨a, ha_U₀, ha_u⟩ := exists_orthogonal_apply_one B hsymm hnd U₀ hu_not
            obtain ⟨b, hb_U₀, hb_u'⟩ := exists_orthogonal_apply_one B hsymm hnd U₀ hu'_not
            have hw_ex : ∃ w : V, (∀ x ∈ U₀, B x w = 0) ∧ B u.1 w ≠ 0 ∧ B u' w ≠ 0 := by
              by_cases h1 : B u' a ≠ 0
              · exact ⟨a, ha_U₀, by rw [ha_u]; exact one_ne_zero, h1⟩
              · by_cases h2' : B u.1 b ≠ 0
                · exact ⟨b, hb_U₀, h2', by rw [hb_u']; exact one_ne_zero⟩
                · refine ⟨a + b, fun x hx => by simp [ha_U₀ x hx, hb_U₀ x hx], ?_, ?_⟩
                  · simp only [map_add, ha_u, not_not.mp h2', add_zero]
                    exact one_ne_zero
                  · simp only [map_add, not_not.mp h1, hb_u', zero_add]
                    exact one_ne_zero
            obtain ⟨w, hw_U₀, hw_u, hw_u'⟩ := hw_ex
            let w' : V := w - (B w w / (2 * B u.1 w)) • u.1
            have hw'_U₀ : ∀ x ∈ U₀, B x w' = 0 := fun x hx => by
              dsimp [w']; simp [hw_U₀ x hx, hU₀_orth x hx]
            have hw'_u : B u.1 w' ≠ 0 := by
              dsimp [w']
              simp only [map_sub, map_smul, smul_eq_mul, hani, mul_zero, sub_zero]
              exact hw_u
            have hw'_u' : B u' w' ≠ 0 := by
              dsimp [w']
              have h1 : B u' u.1 = 0 := by rw [hsymm.eq u' u.1, huu']
              simp only [map_sub, map_smul, smul_eq_mul, h1, mul_zero, sub_zero]
              exact hw_u'
            have hw'_0 : B w' w' = 0 := by
              dsimp [w']
              simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
                hani, mul_zero, sub_zero, hsymm.eq w u.1]
              field_simp [h2, hw_u]
              ring
            have hz1 : B (u.1 - w') (u.1 - w') ≠ 0 := by
              have heq : B (u.1 - w') (u.1 - w') = -(2 * B u.1 w') := by
                simp only [map_sub, LinearMap.sub_apply, hani, hw'_0, hsymm.eq w' u.1]
                ring
              rw [heq]; exact neg_ne_zero.mpr (mul_ne_zero h2 hw'_u)
            have hz2 : B (w' - u') (w' - u') ≠ 0 := by
              have heq : B (w' - u') (w' - u') = -(2 * B u' w') := by
                simp only [map_sub, LinearMap.sub_apply, hw'_0, hu'_0, hsymm.eq w' u']
                ring
              rw [heq]; exact neg_ne_zero.mpr (mul_ne_zero h2 hw'_u')
            let R₁ := reflectEquiv B hsymm hz1
            let R₂ := reflectEquiv B hsymm hz2
            refine ⟨R₁.trans R₂, fun x y => by
                change B (reflect B (w' - u') (reflect B (u.1 - w') x))
                    (reflect B (w' - u') (reflect B (u.1 - w') y)) = B x y
                rw [reflect_isometry B hsymm hz2, reflect_isometry B hsymm hz1],
              fun x hx => by
                dsimp [R₁, R₂, reflectEquiv]
                have hx1 : reflect B (u.1 - w') x = x := reflect_self_of_orthogonal B (by
                  simp only [map_sub, hU₀_orth x hx, hw'_U₀ x hx, sub_self])
                have hx2 : reflect B (w' - u') x = x := reflect_self_of_orthogonal B (by
                  simp only [map_sub, hw'_U₀ x hx, hu'_orth x hx, sub_self])
                change reflect B (w' - u') (reflect B (u.1 - w') x) = x
                rw [hx1, hx2],
              by
                have h1 : reflect B (u.1 - w') u.1 = w' :=
                  reflect_map_of_iso B hsymm (by rw [hani, hw'_0]) hz1
                have h2 : reflect B (w' - u') w' = u' :=
                  reflect_map_of_iso B hsymm (by rw [hw'_0, hu'_0]) hz2
                change reflect B (w' - u') (reflect B (u.1 - w') u.1) = u'
                rw [h1, h2]⟩
      obtain ⟨G, hG_iso, hG_U₀, hG_u⟩ := hG
      refine ⟨G.trans F₀, fun x y => by
          simp only [LinearEquiv.trans_apply]
          rw [hF₀_iso, hG_iso],
        fun x => ?_⟩
      obtain ⟨x₀, hx₀, c, hx_eq⟩ := hspan x
      have hx_sub : x = ⟨x₀, hU₀_le hx₀⟩ + c • u := Subtype.ext hx_eq
      change F₀ (G x.1) = (f x : V)
      rw [hx_sub]
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul]
      rw [hG_U₀ x₀ hx₀, hG_u, hF₀_ext ⟨x₀, hx₀⟩]
      dsimp [u']
      rw [F₀.apply_symm_apply (f u)]
      rfl
    -- Split into Case 1 (`∃ u : U, B u.1 u.1 ≠ 0`) vs Case 2 (`∀ u : U, B u.1 u.1 = 0`)
    by_cases hex : ∃ u : U, B u.1 u.1 ≠ 0
    · obtain ⟨u, hu⟩ := hex
      let φ : U →ₗ[K] K :=
        { toFun := fun x => B x.1 u.1
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }
      have hsurj : Function.Surjective φ := fun c =>
        ⟨(c / B u.1 u.1) • u, by
          dsimp [φ]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          exact div_mul_cancel₀ c hu⟩
      have hker_fin : Module.finrank K (LinearMap.ker φ) = m := by
        have hadd := LinearMap.finrank_range_add_finrank_ker φ
        have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
        rw [hrange, finrank_top, Module.finrank_self, hfin] at hadd
        omega
      let U₀ : Submodule K V := Submodule.map U.subtype (LinearMap.ker φ)
      have hU₀_le : U₀ ≤ U := Submodule.map_subtype_le U (LinearMap.ker φ)
      have hU₀_fin : Module.finrank K U₀ = m := by
        rw [← hker_fin]
        exact (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U)
          (LinearMap.ker φ)).symm.finrank_eq
      have hU₀_orth : ∀ x ∈ U₀, B x u.1 = 0 := by
        rintro x ⟨y, hy, rfl⟩
        exact LinearMap.mem_ker.mp hy
      have hu_not : u.1 ∉ U₀ := by
        intro hmem
        exact hu (hU₀_orth u.1 hmem)
      have hspan : ∀ x : U, ∃ x₀ ∈ U₀, ∃ c : K, x.1 = x₀ + c • u.1 := by
        intro x
        let c := φ x / φ u
        refine ⟨x.1 - c • u.1, ?_, c, by abel⟩
        refine ⟨x - c • u, LinearMap.mem_ker.mpr ?_, rfl⟩
        simp only [map_sub, map_smul, smul_eq_mul]
        have hφu : φ u = B u.1 u.1 := rfl
        rw [div_mul_cancel₀ _ (hφu ▸ hu), sub_self]
      exact hreduce U₀ hU₀_le hU₀_fin u hU₀_orth hu_not hspan
    · push Not at hex
      have hU_orth : ∀ x y : U, B x.1 y.1 = 0 := by
        intro x y
        have h1 : B (x.1 + y.1) (x.1 + y.1) = 0 := hex (x + y)
        have hx0 : B x.1 x.1 = 0 := hex x
        have hy0 : B y.1 y.1 = 0 := hex y
        simp only [map_add, LinearMap.add_apply, hx0, hy0, hsymm.eq y.1 x.1] at h1
        have h2xy : 2 * B x.1 y.1 = 0 := by linear_combination h1
        exact (mul_eq_zero.mp h2xy).resolve_left h2
      have hU_ne : U ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hfin
        omega
      obtain ⟨u_val, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
      let u : U := ⟨u_val, hu_mem⟩
      have hu_ne' : u ≠ 0 := fun h0 => hu_ne (congr_arg Subtype.val h0)
      obtain ⟨φ, hφ_ne⟩ := exists_dual_apply_ne_zero (K := K) hu_ne'
      have hsurj : Function.Surjective φ := fun c =>
        ⟨(c / φ u) • u, by rw [LinearMap.map_smul, smul_eq_mul, div_mul_cancel₀ c hφ_ne]⟩
      have hker_fin : Module.finrank K (LinearMap.ker φ) = m := by
        have hadd := LinearMap.finrank_range_add_finrank_ker φ
        have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
        rw [hrange, finrank_top, Module.finrank_self, hfin] at hadd
        omega
      let U₀ : Submodule K V := Submodule.map U.subtype (LinearMap.ker φ)
      have hU₀_le : U₀ ≤ U := Submodule.map_subtype_le U (LinearMap.ker φ)
      have hU₀_fin : Module.finrank K U₀ = m := by
        rw [← hker_fin]
        exact (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U)
          (LinearMap.ker φ)).symm.finrank_eq
      have hU₀_orth : ∀ x ∈ U₀, B x u.1 = 0 := fun x hx =>
        hU_orth ⟨x, hU₀_le hx⟩ u
      have hu_not : u.1 ∉ U₀ := by
        rintro ⟨y, hy, hy_eq⟩
        have hyu : y = u := Subtype.ext hy_eq
        rw [hyu] at hy
        exact hφ_ne (LinearMap.mem_ker.mp hy)
      have hspan : ∀ x : U, ∃ x₀ ∈ U₀, ∃ c : K, x.1 = x₀ + c • u.1 := by
        intro x
        let c := φ x / φ u
        refine ⟨x.1 - c • u.1, ?_, c, by abel⟩
        refine ⟨x - c • u, LinearMap.mem_ker.mpr ?_, rfl⟩
        simp only [map_sub, map_smul, smul_eq_mul]
        dsimp [c]
        rw [div_mul_cancel₀ _ hφ_ne, sub_self]
      exact hreduce U₀ hU₀_le hU₀_fin u hU₀_orth hu_not hspan

/-! ### 3. Witt's Cancellation Theorem -/

/-- **Witt's Cancellation Theorem** (bilinear form version):
if `(V₁ ⊕ U, B₁ ⊕ B_U)` is isometric to `(V₂ ⊕ U, B₂ ⊕ B_U)` over a field `K` with `(2 : K) ≠ 0`,
and all spaces are finite-dimensional and non-degenerate, then `(V₁, B₁)` is isometric to `(V₂, B₂)`. -/
theorem witt_cancellation {K V₁ V₂ U : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (h2 : (2 : K) ≠ 0)
    (B₁ : LinearMap.BilinForm K V₁) (_hsymm₁ : B₁.IsSymm) (_hnd₁ : B₁.Nondegenerate)
    (B₂ : LinearMap.BilinForm K V₂) (hsymm₂ : B₂.IsSymm) (hnd₂ : B₂.Nondegenerate)
    (B_U : LinearMap.BilinForm K U) (hsymm_U : B_U.IsSymm) (hnd_U : B_U.Nondegenerate)
    (Φ : (V₁ × U) ≃ₗ[K] (V₂ × U))
    (hΦ : ∀ p q : V₁ × U, B₂ (Φ p).1 (Φ q).1 + B_U (Φ p).2 (Φ q).2 = B₁ p.1 q.1 + B_U p.2 q.2) :
    ∃ Ψ : V₁ ≃ₗ[K] V₂, ∀ x y : V₁, B₂ (Ψ x) (Ψ y) = B₁ x y := by
  let B : LinearMap.BilinForm K (V₂ × U) :=
    { toFun := fun p =>
        { toFun := fun q => B₂ p.1 q.1 + B_U p.2 q.2
          map_add' := fun q₁ q₂ => by
            simp only [Prod.fst_add, Prod.snd_add, map_add]
            abel
          map_smul' := fun c q => by
            simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun p₁ p₂ => by
        apply LinearMap.ext; intro q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
          map_add]
        abel
      map_smul' := fun c p => by
        apply LinearMap.ext; intro q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  have hB_symm : B.IsSymm := ⟨fun p q => by
    change B₂ p.1 q.1 + B_U p.2 q.2 = B₂ q.1 p.1 + B_U q.2 p.2
    rw [hsymm₂.eq, hsymm_U.eq]⟩
  have hB_nd : B.Nondegenerate :=
    ⟨fun p hp => Prod.ext
      (hnd₂.1 p.1 fun x => by
        have := hp (x, 0)
        simpa [B] using this)
      (hnd_U.1 p.2 fun u => by
        have := hp (0, u)
        simpa [B] using this),
     fun p hp => Prod.ext
      (hnd₂.2 p.1 fun x => by
        have := hp (x, 0)
        simpa [B] using this)
      (hnd_U.2 p.2 fun u => by
        have := hp (0, u)
        simpa [B] using this)⟩
  let W₁ : Submodule K (V₂ × U) := Submodule.map Φ.toLinearMap (LinearMap.inr K V₁ U).range
  let W₂ : Submodule K (V₂ × U) := (LinearMap.inr K V₂ U).range
  let f : W₁ ≃ₗ[K] W₂ :=
    { toFun := fun p =>
        let u := (Φ.symm p.1).2
        ⟨(0, u), ⟨u, rfl⟩⟩
      invFun := fun q =>
        let u := q.1.2
        ⟨Φ (0, u), ⟨(0, u), ⟨u, rfl⟩, rfl⟩⟩
      left_inv := fun p => by
        obtain ⟨_, ⟨u, rfl⟩, hp⟩ := p.2
        apply Subtype.ext
        simp only [LinearEquiv.coe_toLinearMap] at hp
        change Φ (0, (Φ.symm p.1).2) = p.1
        rw [← hp, LinearEquiv.symm_apply_apply]
        simp
      right_inv := fun q => by
        obtain ⟨u, hq⟩ := q.2
        apply Subtype.ext
        change (0, (Φ.symm (Φ (0, q.1.2))).2) = q.1
        simp [← hq]
      map_add' := fun p₁ p₂ => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }
  have hf : ∀ p q : W₁, B (f p) (f q) = B p q := by
    intro p q
    obtain ⟨_, ⟨u₁, rfl⟩, hp⟩ := p.2
    obtain ⟨_, ⟨u₂, rfl⟩, hq⟩ := q.2
    simp only [LinearEquiv.coe_toLinearMap] at hp hq
    have hp' : p.1 = Φ (0, u₁) := hp.symm
    have hq' : q.1 = Φ (0, u₂) := hq.symm
    dsimp [f, B]
    rw [hp', hq', LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    have h1 := hΦ (0, u₁) (0, u₂)
    simpa using h1.symm
  obtain ⟨F, hF_iso, hF_ext⟩ := witt_extension h2 B hB_symm hB_nd f hf
  let Ξ : (V₁ × U) ≃ₗ[K] (V₂ × U) := Φ.trans F
  have hΞ_iso : ∀ p q : V₁ × U, B (Ξ p) (Ξ q) = B₁ p.1 q.1 + B_U p.2 q.2 := by
    intro p q
    dsimp [Ξ]
    rw [hF_iso]
    exact hΦ p q
  have hΞ_U : ∀ u : U, Ξ (0, u) = (0, u) := by
    intro u
    dsimp [Ξ]
    have hmem : Φ (0, u) ∈ W₁ := ⟨(0, u), ⟨u, rfl⟩, rfl⟩
    have h1 := hF_ext ⟨Φ (0, u), hmem⟩
    dsimp [f] at h1
    simpa using h1
  have hΞ_V₁ : ∀ v : V₁, (Ξ (v, 0)).2 = 0 := fun v =>
    hnd_U.1 (Ξ (v, 0)).2 fun u => by
      have h1 := hΞ_iso (v, 0) (0, u)
      rw [hΞ_U u] at h1
      simpa [B] using h1
  have hΞ_symm_V₂ : ∀ w : V₂, (Ξ.symm (w, 0)).2 = 0 := fun w =>
    hnd_U.1 (Ξ.symm (w, 0)).2 fun u => by
      have h1 := hΞ_iso (Ξ.symm (w, 0)) (0, u)
      rw [Ξ.apply_symm_apply, hΞ_U u] at h1
      have h2 : B₁ (Ξ.symm (w, 0)).1 0 + B_U (Ξ.symm (w, 0)).2 u = B₂ w 0 + B_U 0 u := by
        simpa [B] using h1.symm
      simpa using h2
  refine ⟨{ toFun := fun v => (Ξ (v, 0)).1
            invFun := fun w => (Ξ.symm (w, 0)).1
            left_inv := fun v => by
              have h1 : Ξ (v, 0) = ((Ξ (v, 0)).1, 0) := Prod.ext rfl (hΞ_V₁ v)
              have h2 := congr_arg Prod.fst (congr_arg Ξ.symm h1)
              simpa using h2.symm
            right_inv := fun w => by
              have h1 : Ξ.symm (w, 0) = ((Ξ.symm (w, 0)).1, 0) := Prod.ext rfl (hΞ_symm_V₂ w)
              have h2 := congr_arg Prod.fst (congr_arg Ξ h1)
              simpa using h2.symm
            map_add' := fun x y => by
              rw [show (x + y, (0 : U)) = (x, 0) + (y, 0) by simp, map_add]
              rfl
            map_smul' := fun c x => by
              change (Ξ (c • x, 0)).1 = c • (Ξ (x, 0)).1
              rw [show (c • x, (0 : U)) = c • (x, 0) by simp, map_smul]
              rfl }, fun x y => ?_⟩
  have h1 := hΞ_iso (x, 0) (y, 0)
  dsimp [B] at h1
  rw [hΞ_V₁ x, hΞ_V₁ y] at h1
  simpa using h1

/-! ### 4. Quadratic Form Corollaries -/

/-- **Witt's Extension Theorem** for quadratic forms over a field `K` with `Invertible (2 : K)`:
any isometry `f : U ≃ₗ[K] W` between subspaces `U, W ≤ V` extends to a global isometry of `(V, Q)`. -/
theorem witt_extension_quadratic {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hnd : (QuadraticMap.associated (R := K) Q).Nondegenerate)
    {U W : Submodule K V} (f : U ≃ₗ[K] W)
    (hf : ∀ x : U, Q (f x) = Q x) :
    ∃ F : V ≃ₗ[K] V, (∀ x : V, Q (F x) = Q x) ∧ ∀ x : U, (F x.1 : V) = f x := by
  let B : LinearMap.BilinForm K V := QuadraticMap.associated (R := K) Q
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have hsymm : B.IsSymm := ⟨fun x y => by
    dsimp [B]
    rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply, add_comm x y]
    congr 1; abel⟩
  have hfB : ∀ x y : U, B (f x) (f y) = B x y := by
    intro x y
    dsimp [B]
    rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply]
    have hxy : Q ((f x : V) + (f y : V)) = Q (x.1 + y.1) := by
      have := hf (x + y)
      simpa only [map_add, Submodule.coe_add] using this
    rw [hxy, hf x, hf y]
  obtain ⟨F, hF_iso, hF_ext⟩ := witt_extension h2 B hsymm hnd f hfB
  refine ⟨F, fun x => ?_, hF_ext⟩
  have := hF_iso x x
  simpa [B, QuadraticMap.associated_eq_self_apply] using this

/-- **Witt's Cancellation Theorem** for quadratic forms over a field `K` with `Invertible (2 : K)`:
if `Q₁ ⊕ Q_U` is isometric to `Q₂ ⊕ Q_U`, then `Q₁` is isometric to `Q₂`. -/
theorem witt_cancellation_quadratic {K V₁ V₂ U : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (Q₁ : QuadraticForm K V₁) (hnd₁ : (QuadraticMap.associated (R := K) Q₁).Nondegenerate)
    (Q₂ : QuadraticForm K V₂) (hnd₂ : (QuadraticMap.associated (R := K) Q₂).Nondegenerate)
    (Q_U : QuadraticForm K U) (hnd_U : (QuadraticMap.associated (R := K) Q_U).Nondegenerate)
    (Φ : (V₁ × U) ≃ₗ[K] (V₂ × U))
    (hΦ : ∀ p : V₁ × U, Q₂ (Φ p).1 + Q_U (Φ p).2 = Q₁ p.1 + Q_U p.2) :
    ∃ Ψ : V₁ ≃ₗ[K] V₂, ∀ x : V₁, Q₂ (Ψ x) = Q₁ x := by
  let B₁ : LinearMap.BilinForm K V₁ := QuadraticMap.associated (R := K) Q₁
  let B₂ : LinearMap.BilinForm K V₂ := QuadraticMap.associated (R := K) Q₂
  let B_U : LinearMap.BilinForm K U := QuadraticMap.associated (R := K) Q_U
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have hsymm₁ : B₁.IsSymm := ⟨fun x y => by
    dsimp [B₁]
    rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply, add_comm x y]; congr 1; abel⟩
  have hsymm₂ : B₂.IsSymm := ⟨fun x y => by
    dsimp [B₂]
    rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply, add_comm x y]; congr 1; abel⟩
  have hsymm_U : B_U.IsSymm := ⟨fun x y => by
    dsimp [B_U]
    rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply, add_comm x y]; congr 1; abel⟩
  have hΦB : ∀ p q : V₁ × U, B₂ (Φ p).1 (Φ q).1 + B_U (Φ p).2 (Φ q).2 = B₁ p.1 q.1 + B_U p.2 q.2 := by
    intro p q
    dsimp [B₁, B₂, B_U]
    rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply,
      QuadraticMap.associated_apply, QuadraticMap.associated_apply]
    have hpq := hΦ (p + q)
    have hp := hΦ p
    have hq := hΦ q
    simp only [map_add, Prod.fst_add, Prod.snd_add] at hpq
    change (⅟2 : K) * (Q₂ ((Φ p).1 + (Φ q).1) - Q₂ (Φ p).1 - Q₂ (Φ q).1) +
        (⅟2 : K) * (Q_U ((Φ p).2 + (Φ q).2) - Q_U (Φ p).2 - Q_U (Φ q).2) =
      (⅟2 : K) * (Q₁ (p.1 + q.1) - Q₁ p.1 - Q₁ q.1) +
        (⅟2 : K) * (Q_U (p.2 + q.2) - Q_U p.2 - Q_U q.2)
    linear_combination (⅟2 : K) * (hpq - hp - hq)
  obtain ⟨Ψ, hΨ⟩ := witt_cancellation h2 B₁ hsymm₁ hnd₁ B₂ hsymm₂ hnd₂ B_U hsymm_U hnd_U Φ hΦB
  refine ⟨Ψ, fun x => ?_⟩
  have := hΨ x x
  simpa [B₁, B₂, QuadraticMap.associated_eq_self_apply] using this

end WittTheorem

end
