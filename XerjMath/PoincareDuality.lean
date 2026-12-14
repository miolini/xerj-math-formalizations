/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Sets.Opens

/-!
# Poincaré Duality Theorem (Bott-Tu Mayer-Vietoris Proof)

This file formalizes the Bott-Tu Mayer-Vietoris proof of Poincaré duality:

* `PoincareDuality.five_lemma_injective`, `PoincareDuality.five_lemma_surjective`,
  `PoincareDuality.five_lemma_bijective`: the five lemma for vector spaces over a field.
* `PoincareDuality.dualMap_exact`: dualizing an exact sequence of vector spaces preserves
  exactness.
* `PoincareDuality.BottTuSystem`: a cohomology theory `H*` and compactly-supported cohomology
  theory `Hc*` on open subsets of a topological space `M`, connected by a functorial Poincaré
  pairing `PD : H^k(U) →ₗ (Hc^{n-k}(U))^*` and Mayer-Vietoris exact sequences.
* `PoincareDuality.poincareDuality_union`: if Poincaré duality holds on `U`, `V`, and `U ⊓ V`,
  then it holds on `U ⊔ V`.
* `PoincareDuality.poincareDuality_of_good_cover`: Bott-Tu induction over a finite good cover
  yields `H^k(M) ≃ₗ[F] Module.Dual F (Hc^{n-k}(M))`.
* `PoincareDuality.betti_symmetry` and `PoincareDuality.eulerCharacteristic_eq_zero_of_odd`:
  for compact orientable `M` (where `Hc* ≃ H*` and cohomology is finite-dimensional), Betti
  numbers satisfy `b_k = b_{n-k}` and the Euler characteristic vanishes when `n` is odd.
-/

@[expose] public section

namespace PoincareDuality

section LinearAlgebraHelpers

variable {F : Type*} [Field F]

/-- Exactness of a pair of linear maps `f : A →ₗ[F] B` and `g : B →ₗ[F] C`: `range f = ker g`. -/
def Exact {A B C : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] (f : A →ₗ[F] B) (g : B →ₗ[F] C) : Prop :=
  LinearMap.range f = LinearMap.ker g

/-- Precomposing the first map with a linear equivalence preserves exactness. -/
theorem exact_comp_equiv {A A' B C : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup A'] [Module F A'] [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    {f : A →ₗ[F] B} {g : B →ₗ[F] C} (e : A' ≃ₗ[F] A) (hex : Exact f g) :
    Exact (f ∘ₗ e.toLinearMap) g := by
  ext b
  simp only [Exact] at hex
  rw [← hex, LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨a', rfl⟩
    exact ⟨e a', rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨e.symm a, by simp⟩

/-- Postcomposing the second map with a linear equivalence preserves exactness. -/
theorem exact_equiv_comp {A B C C' : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C] [AddCommGroup C'] [Module F C']
    {f : A →ₗ[F] B} {g : B →ₗ[F] C} (e : C ≃ₗ[F] C') (hex : Exact f g) :
    Exact f (e.toLinearMap ∘ₗ g) := by
  ext b
  simp only [Exact] at hex
  rw [hex]
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    EmbeddingLike.map_eq_zero_iff]

/-- Transporting the middle space across a linear equivalence preserves exactness. -/
theorem exact_mid_equiv {A B B' C : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup B'] [Module F B'] [AddCommGroup C] [Module F C]
    {f : A →ₗ[F] B} {g : B →ₗ[F] C} (e : B ≃ₗ[F] B') (hex : Exact f g) :
    Exact (e.toLinearMap ∘ₗ f) (g ∘ₗ e.symm.toLinearMap) := by
  ext b'
  simp only [Exact] at hex
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨a, rfl⟩
    simp only [LinearEquiv.symm_apply_apply]
    have hmem : f a ∈ LinearMap.range f := ⟨a, rfl⟩
    rw [hex] at hmem
    exact hmem
  · intro hb'
    have hmem : e.symm b' ∈ LinearMap.ker g := hb'
    rw [← hex] at hmem
    rcases hmem with ⟨a, ha⟩
    exact ⟨a, by rw [ha, LinearEquiv.apply_symm_apply]⟩

/-- Injectivity half of the five lemma for `F`-linear maps:
in a commutative ladder with exact rows, if `f₁` is surjective and `f₂, f₄` are injective, then
`f₃` is injective. -/
theorem five_lemma_injective
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*}
    [AddCommGroup A₁] [Module F A₁] [AddCommGroup A₂] [Module F A₂]
    [AddCommGroup A₃] [Module F A₃] [AddCommGroup A₄] [Module F A₄]
    [AddCommGroup B₁] [Module F B₁] [AddCommGroup B₂] [Module F B₂]
    [AddCommGroup B₃] [Module F B₃] [AddCommGroup B₄] [Module F B₄]
    {u₁ : A₁ →ₗ[F] A₂} {u₂ : A₂ →ₗ[F] A₃} {u₃ : A₃ →ₗ[F] A₄}
    {v₁ : B₁ →ₗ[F] B₂} {v₂ : B₂ →ₗ[F] B₃} {v₃ : B₃ →ₗ[F] B₄}
    {f₁ : A₁ →ₗ[F] B₁} {f₂ : A₂ →ₗ[F] B₂} {f₃ : A₃ →ₗ[F] B₃}
    {f₄ : A₄ →ₗ[F] B₄}
    (hu₂ : Exact u₁ u₂) (hu₃ : Exact u₂ u₃)
    (hv₂ : Exact v₁ v₂)
    (h12 : f₂ ∘ₗ u₁ = v₁ ∘ₗ f₁) (h23 : f₃ ∘ₗ u₂ = v₂ ∘ₗ f₂) (h34 : f₄ ∘ₗ u₃ = v₃ ∘ₗ f₃)
    (hf₁ : Function.Surjective f₁)
    (hf₂ : Function.Injective f₂)
    (hf₄ : Function.Injective f₄) :
    Function.Injective f₃ := by
  rw [injective_iff_map_eq_zero]
  intro a₃ ha₃
  have h4 : f₄ (u₃ a₃) = 0 := by
    have := LinearMap.congr_fun h34 a₃
    simpa [ha₃] using this
  have hu3_zero : u₃ a₃ = 0 := hf₄ (by simpa using h4)
  have ha3_ker : a₃ ∈ LinearMap.ker u₃ := hu3_zero
  rw [← hu₃] at ha3_ker
  rcases ha3_ker with ⟨a₂, rfl⟩
  have hv2_zero : v₂ (f₂ a₂) = 0 := by
    have := LinearMap.congr_fun h23 a₂
    simpa [ha₃] using this.symm
  have hf2_ker : f₂ a₂ ∈ LinearMap.ker v₂ := hv2_zero
  rw [← hv₂] at hf2_ker
  rcases hf2_ker with ⟨b₁, hb₁⟩
  rcases hf₁ b₁ with ⟨a₁, rfl⟩
  have h2_eq : f₂ (u₁ a₁) = f₂ a₂ := by
    have := LinearMap.congr_fun h12 a₁
    simpa [hb₁] using this
  have ha2_eq : u₁ a₁ = a₂ := hf₂ h2_eq
  rw [← ha2_eq]
  have hmem : u₁ a₁ ∈ LinearMap.range u₁ := ⟨a₁, rfl⟩
  rw [hu₂] at hmem
  exact hmem

/-- Surjectivity half of the five lemma for `F`-linear maps:
in a commutative ladder with exact rows, if `f₅` is injective and `f₂, f₄` are surjective, then
`f₃` is surjective. -/
theorem five_lemma_surjective
    {A₂ A₃ A₄ A₅ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₂] [Module F A₂]
    [AddCommGroup A₃] [Module F A₃] [AddCommGroup A₄] [Module F A₄]
    [AddCommGroup A₅] [Module F A₅]
    [AddCommGroup B₂] [Module F B₂]
    [AddCommGroup B₃] [Module F B₃] [AddCommGroup B₄] [Module F B₄]
    [AddCommGroup B₅] [Module F B₅]
    {u₂ : A₂ →ₗ[F] A₃} {u₃ : A₃ →ₗ[F] A₄} {u₄ : A₄ →ₗ[F] A₅}
    {v₂ : B₂ →ₗ[F] B₃} {v₃ : B₃ →ₗ[F] B₄} {v₄ : B₄ →ₗ[F] B₅}
    {f₂ : A₂ →ₗ[F] B₂} {f₃ : A₃ →ₗ[F] B₃}
    {f₄ : A₄ →ₗ[F] B₄} {f₅ : A₅ →ₗ[F] B₅}
    (hu₄ : Exact u₃ u₄)
    (hv₃ : Exact v₂ v₃) (hv₄ : Exact v₃ v₄)
    (h23 : f₃ ∘ₗ u₂ = v₂ ∘ₗ f₂) (h34 : f₄ ∘ₗ u₃ = v₃ ∘ₗ f₃) (h45 : f₅ ∘ₗ u₄ = v₄ ∘ₗ f₄)
    (hf₂ : Function.Surjective f₂)
    (hf₄ : Function.Surjective f₄)
    (hf₅ : Function.Injective f₅) :
    Function.Surjective f₃ := by
  intro b₃
  rcases hf₄ (v₃ b₃) with ⟨a₄, ha₄⟩
  have h5 : f₅ (u₄ a₄) = 0 := by
    have h45a := LinearMap.congr_fun h45 a₄
    have hv43 : v₄ (v₃ b₃) = 0 := by
      have hmem : v₃ b₃ ∈ LinearMap.range v₃ := ⟨b₃, rfl⟩
      rw [hv₄] at hmem
      exact hmem
    simpa [ha₄, hv43] using h45a
  have hu4_zero : u₄ a₄ = 0 := hf₅ (by simpa using h5)
  have ha4_ker : a₄ ∈ LinearMap.ker u₄ := hu4_zero
  rw [← hu₄] at ha4_ker
  rcases ha4_ker with ⟨a₃, ha₃⟩
  have hv3_diff : v₃ (b₃ - f₃ a₃) = 0 := by
    have h34a := LinearMap.congr_fun h34 a₃
    simp only [LinearMap.comp_apply] at h34a
    rw [map_sub, ← h34a, ha₃, ha₄, sub_self]
  have hdiff_ker : b₃ - f₃ a₃ ∈ LinearMap.ker v₃ := hv3_diff
  rw [← hv₃] at hdiff_ker
  rcases hdiff_ker with ⟨b₂, hb₂⟩
  rcases hf₂ b₂ with ⟨a₂, ha₂⟩
  refine ⟨a₃ + u₂ a₂, ?_⟩
  have h23a := LinearMap.congr_fun h23 a₂
  simp only [LinearMap.comp_apply] at h23a
  rw [map_add, h23a, ha₂, hb₂]
  abel

/-- Full five lemma for `F`-linear maps: if `f₁, f₂, f₄, f₅` are bijective, then `f₃` is
bijective. -/
theorem five_lemma_bijective
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₁] [Module F A₁] [AddCommGroup A₂] [Module F A₂]
    [AddCommGroup A₃] [Module F A₃] [AddCommGroup A₄] [Module F A₄]
    [AddCommGroup A₅] [Module F A₅]
    [AddCommGroup B₁] [Module F B₁] [AddCommGroup B₂] [Module F B₂]
    [AddCommGroup B₃] [Module F B₃] [AddCommGroup B₄] [Module F B₄]
    [AddCommGroup B₅] [Module F B₅]
    {u₁ : A₁ →ₗ[F] A₂} {u₂ : A₂ →ₗ[F] A₃} {u₃ : A₃ →ₗ[F] A₄} {u₄ : A₄ →ₗ[F] A₅}
    {v₁ : B₁ →ₗ[F] B₂} {v₂ : B₂ →ₗ[F] B₃} {v₃ : B₃ →ₗ[F] B₄} {v₄ : B₄ →ₗ[F] B₅}
    {f₁ : A₁ →ₗ[F] B₁} {f₂ : A₂ →ₗ[F] B₂} {f₃ : A₃ →ₗ[F] B₃}
    {f₄ : A₄ →ₗ[F] B₄} {f₅ : A₅ →ₗ[F] B₅}
    (hu₂ : Exact u₁ u₂) (hu₃ : Exact u₂ u₃) (hu₄ : Exact u₃ u₄)
    (hv₂ : Exact v₁ v₂) (hv₃ : Exact v₂ v₃) (hv₄ : Exact v₃ v₄)
    (h12 : f₂ ∘ₗ u₁ = v₁ ∘ₗ f₁) (h23 : f₃ ∘ₗ u₂ = v₂ ∘ₗ f₂)
    (h34 : f₄ ∘ₗ u₃ = v₃ ∘ₗ f₃) (h45 : f₅ ∘ₗ u₄ = v₄ ∘ₗ f₄)
    (hf₁ : Function.Bijective f₁) (hf₂ : Function.Bijective f₂)
    (hf₄ : Function.Bijective f₄) (hf₅ : Function.Bijective f₅) :
    Function.Bijective f₃ :=
  ⟨five_lemma_injective hu₂ hu₃ hv₂ h12 h23 h34 hf₁.2 hf₂.1 hf₄.1,
   five_lemma_surjective hu₄ hv₃ hv₄ h23 h34 h45 hf₂.2 hf₄.2 hf₅.1⟩

/-- Dualizing an exact sequence `A --f--> B --g--> C` of `F`-vector spaces yields an exact
sequence `C^* --g^*--> B^* --f^*--> A^*`. -/
theorem dualMap_exact
    {A B C : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C]
    {f : A →ₗ[F] B} {g : B →ₗ[F] C} (hex : Exact f g) :
    Exact g.dualMap f.dualMap := by
  ext ψ
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨φ, rfl⟩
    ext a
    simp only [LinearMap.dualMap_apply, LinearMap.zero_apply]
    have hmem : f a ∈ LinearMap.range f := ⟨a, rfl⟩
    rw [hex] at hmem
    change g (f a) = 0 at hmem
    rw [hmem, map_zero]
  · intro hψ
    have hker : LinearMap.ker g ≤ LinearMap.ker ψ := by
      intro b hb
      change g b = 0 at hb
      have hmem : b ∈ LinearMap.ker g := hb
      rw [← hex] at hmem
      rcases hmem with ⟨a, rfl⟩
      have ha := LinearMap.congr_fun hψ a
      simpa using ha
    let ψ_bar : LinearMap.range g →ₗ[F] F :=
      { toFun := fun y => ψ y.2.choose
        map_add' := fun y₁ y₂ => by
          have hy12 : y₁.2.choose + y₂.2.choose - (y₁ + y₂).2.choose ∈ LinearMap.ker g := by
            change g (y₁.2.choose + y₂.2.choose - (y₁ + y₂).2.choose) = 0
            rw [map_sub, map_add, y₁.2.choose_spec, y₂.2.choose_spec, (y₁ + y₂).2.choose_spec]
            simp
          have h0 := hker hy12
          change ψ (y₁.2.choose + y₂.2.choose - (y₁ + y₂).2.choose) = 0 at h0
          rw [map_sub, map_add] at h0
          exact (sub_eq_zero.mp h0).symm
        map_smul' := fun c y => by
          have hcy : c • y.2.choose - (c • y).2.choose ∈ LinearMap.ker g := by
            change g (c • y.2.choose - (c • y).2.choose) = 0
            simp [y.2.choose_spec, (c • y).2.choose_spec]
          have h0 := hker hcy
          change ψ (c • y.2.choose - (c • y).2.choose) = 0 at h0
          rw [map_sub, map_smul] at h0
          exact (sub_eq_zero.mp h0).symm }
    obtain ⟨φ, hφ⟩ := ψ_bar.exists_extend
    refine ⟨φ, ?_⟩
    ext b
    simp only [LinearMap.dualMap_apply]
    have hgb : g b ∈ LinearMap.range g := ⟨b, rfl⟩
    have hdiff : b - hgb.choose ∈ LinearMap.ker g := by
      change g (b - hgb.choose) = 0
      rw [map_sub, hgb.choose_spec, sub_self]
    have hψ_diff := hker hdiff
    change ψ (b - hgb.choose) = 0 at hψ_diff
    rw [map_sub, sub_eq_zero] at hψ_diff
    have hφ_eq := LinearMap.congr_fun hφ ⟨g b, hgb⟩
    simpa [ψ_bar] using hφ_eq.trans hψ_diff.symm

/-- Product of two linear maps `f : A →ₗ[F] C` and `g : B →ₗ[F] D` is bijective iff both are. -/
theorem prodMap_bijective {A B C D : Type*}
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup D] [Module F D]
    {f : A →ₗ[F] C} {g : B →ₗ[F] D}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (LinearMap.prodMap f g) := by
  constructor
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [LinearMap.prodMap_apply, Prod.mk.injEq] at h
    exact Prod.ext (hf.1 h.1) (hg.1 h.2)
  · intro ⟨c, d⟩
    rcases hf.2 c with ⟨a, rfl⟩
    rcases hg.2 d with ⟨b, rfl⟩
    exact ⟨⟨a, b⟩, rfl⟩

/-- Scaling a bijective linear map by a unit `c : Fˣ` preserves bijectivity. -/
theorem smul_unit_bijective {A B : Type*}
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (c : Fˣ) {f : A →ₗ[F] B} (hf : Function.Bijective f) :
    Function.Bijective ((c : F) • f) := by
  constructor
  · intro a₁ a₂ h
    simp only [LinearMap.smul_apply] at h
    have hinv : (c⁻¹ : F) • ((c : F) • f a₁) = (c⁻¹ : F) • ((c : F) • f a₂) := congrArg _ h
    rw [smul_smul, smul_smul] at hinv
    change ((c : F)⁻¹ * (c : F)) • f a₁ = ((c : F)⁻¹ * (c : F)) • f a₂ at hinv
    rw [inv_mul_cancel₀ c.ne_zero, one_smul, one_smul] at hinv
    exact hf.1 hinv
  · intro b
    rcases hf.2 ((c⁻¹ : F) • b) with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    simp only [LinearMap.smul_apply, ha, smul_smul]
    change ((c : F) * (c : F)⁻¹) • b = b
    rw [mul_inv_cancel₀ c.ne_zero, one_smul]

/-- Dual of a product `(A × B)^* ≃ₗ[F] A^* × B^*`. -/
def dualProdEquiv (A B : Type*) [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B] :
    Module.Dual F (A × B) ≃ₗ[F] Module.Dual F A × Module.Dual F B where
  toFun φ := (φ.comp (LinearMap.inl F A B), φ.comp (LinearMap.inr F A B))
  invFun p := p.1.coprod p.2
  left_inv φ := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    simp
  right_inv p := by
    apply Prod.ext <;> ext x <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp]
theorem dualProdEquiv_apply {A B : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] (φ : Module.Dual F (A × B)) :
    dualProdEquiv A B φ = (φ.comp (LinearMap.inl F A B), φ.comp (LinearMap.inr F A B)) :=
  rfl

@[simp]
theorem dualProdEquiv_symm_apply {A B : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] (p : Module.Dual F A × Module.Dual F B) :
    (dualProdEquiv A B).symm p = p.1.coprod p.2 :=
  rfl

end LinearAlgebraHelpers

section BottTuDuality

/-- A Bott-Tu Mayer-Vietoris system for Poincaré duality on a topological space `M` of formal
dimension `n` over a field `F`:
* `H k U` is cohomology in degree `k : ℤ` on open `U : TopologicalSpace.Opens M` (contravariant).
* `Hc k U` is compactly-supported cohomology in degree `k : ℤ` on `U` (covariant).
* `PD k U : H k U →ₗ[F] Module.Dual F (Hc (n - k) U)` is the Poincaré duality pairing.
* `mvH` and `mvHc` are the Mayer-Vietoris exact sequences for `H` and `Hc`, compatible with `PD`
  up to unit scalars in `Fˣ`. -/
structure BottTuSystem (F : Type*) [Field F] (M : Type*) [TopologicalSpace M] (n : ℕ) where
  H : ℤ → TopologicalSpace.Opens M → Type*
  Hc : ℤ → TopologicalSpace.Opens M → Type*
  [instAddH : ∀ k U, AddCommGroup (H k U)]
  [instModH : ∀ k U, Module F (H k U)]
  [instAddHc : ∀ k U, AddCommGroup (Hc k U)]
  [instModHc : ∀ k U, Module F (Hc k U)]
  res : ∀ {k : ℤ} {U V : TopologicalSpace.Opens M}, U ≤ V → H k V →ₗ[F] H k U
  ext : ∀ {k : ℤ} {U V : TopologicalSpace.Opens M}, U ≤ V → Hc k U →ₗ[F] Hc k V
  PD : ∀ (k : ℤ) (U : TopologicalSpace.Opens M),
    H k U →ₗ[F] Module.Dual F (Hc ((n : ℤ) - k) U)
  deltaH : ∀ (k : ℤ) (U V : TopologicalSpace.Opens M),
    H k (U ⊓ V) →ₗ[F] H (k + 1) (U ⊔ V)
  deltaHc : ∀ (k : ℤ) (U V : TopologicalSpace.Opens M),
    Hc k (U ⊔ V) →ₗ[F] Hc (k + 1) (U ⊓ V)
  mvH_exact₁ : ∀ (k : ℤ) (U V : TopologicalSpace.Opens M),
    Exact (deltaH (k - 1) U V)
      ((res (le_sup_left : U ≤ U ⊔ V)).prod (res (le_sup_right : V ≤ U ⊔ V)))
  mvH_exact₂ : ∀ (k : ℤ) (U V : TopologicalSpace.Opens M),
    Exact ((res (k := k) (le_sup_left : U ≤ U ⊔ V)).prod
        (res (k := k) (le_sup_right : V ≤ U ⊔ V)))
      ((res (k := k) (inf_le_left : U ⊓ V ≤ U)).coprod
        (-res (k := k) (inf_le_right : U ⊓ V ≤ V)))
  mvH_exact₃ : ∀ (k : ℤ) (U V : TopologicalSpace.Opens M),
    Exact ((res (inf_le_left : U ⊓ V ≤ U)).coprod (-res (inf_le_right : U ⊓ V ≤ V)))
      (deltaH k U V)
  mvHc_exact₁ : ∀ (k : ℤ) (U V : TopologicalSpace.Opens M),
    Exact (deltaHc (k - 1) U V)
      ((ext (inf_le_left : U ⊓ V ≤ U)).prod (-ext (inf_le_right : U ⊓ V ≤ V)))
  mvHc_exact₂ : ∀ (k : ℤ) (U V : TopologicalSpace.Opens M),
    Exact ((ext (k := k) (inf_le_left : U ⊓ V ≤ U)).prod
        (-ext (k := k) (inf_le_right : U ⊓ V ≤ V)))
      ((ext (k := k) (le_sup_left : U ≤ U ⊔ V)).coprod
        (ext (k := k) (le_sup_right : V ≤ U ⊔ V)))
  mvHc_exact₃ : ∀ (k : ℤ) (U V : TopologicalSpace.Opens M),
    Exact ((ext (le_sup_left : U ≤ U ⊔ V)).coprod (ext (le_sup_right : V ≤ U ⊔ V)))
      (deltaHc k U V)
  pd_res : ∀ (k : ℤ) {U V : TopologicalSpace.Opens M} (h : U ≤ V),
    PD k U ∘ₗ res h = (ext h).dualMap ∘ₗ PD k V
  pd_delta : ∀ (k : ℤ) (U V : TopologicalSpace.Opens M),
    ∃ c : Fˣ, ∀ (x : H k (U ⊓ V)) (y : Hc ((n : ℤ) - (k + 1)) (U ⊔ V)),
      (c : F) * PD (k + 1) (U ⊔ V) (deltaH k U V x) y =
        PD k (U ⊓ V) x (Eq.mp (by congr 1; omega) (deltaHc ((n : ℤ) - (k + 1)) U V y))

attribute [instance] BottTuSystem.instAddH BottTuSystem.instModH
  BottTuSystem.instAddHc BottTuSystem.instModHc

variable {F : Type*} [Field F] {M : Type*} [TopologicalSpace M] {n : ℕ}

private def hCast (S : BottTuSystem F M n) {j₁ j₂ : ℤ} (h : j₁ = j₂)
    (U : TopologicalSpace.Opens M) : S.H j₁ U ≃ₗ[F] S.H j₂ U := by
  subst h
  exact LinearEquiv.refl F _

private def hcCast (S : BottTuSystem F M n) {j₁ j₂ : ℤ} (h : j₁ = j₂)
    (U : TopologicalSpace.Opens M) : S.Hc j₁ U ≃ₗ[F] S.Hc j₂ U := by
  subst h
  exact LinearEquiv.refl F _

private lemma hcCast_eq_mp (S : BottTuSystem F M n) {j₁ j₂ : ℤ} (h : j₁ = j₂)
    (U : TopologicalSpace.Opens M) (z : S.Hc j₁ U) :
    hcCast S h U z = Eq.mp (congrArg (fun j => S.Hc j U) h) z := by
  subst h
  rfl

/-- Poincaré duality holds on an open set `U` if `PD k U` is bijective for every `k : ℤ`. -/
def BottTuSystem.PoincareDualityAt (S : BottTuSystem F M n) (U : TopologicalSpace.Opens M) : Prop :=
  ∀ k : ℤ, Function.Bijective (S.PD k U)

/-- **Mayer-Vietoris inductive step** (Bott-Tu Lemma 5.6):
if Poincaré duality holds on `U`, `V`, and `U ⊓ V`, then it holds on `U ⊔ V`. -/
theorem poincareDuality_union (S : BottTuSystem F M n) {U V : TopologicalSpace.Opens M}
    (hU : S.PoincareDualityAt U) (hV : S.PoincareDualityAt V)
    (hUV : S.PoincareDualityAt (U ⊓ V)) :
    S.PoincareDualityAt (U ⊔ V) := by
  intro k
  let m : ℤ := (n : ℤ)
  have hm_km1 : m - k + 1 = m - (k - 1) := by omega
  have hk_eq : k - 1 + 1 = k := by omega
  let eH : S.H (k - 1 + 1) (U ⊔ V) ≃ₗ[F] S.H k (U ⊔ V) := hCast S hk_eq (U ⊔ V)
  let eHc : S.Hc (m - k + 1) (U ⊓ V) ≃ₗ[F] S.Hc (m - (k - 1)) (U ⊓ V) :=
    hcCast S hm_km1 (U ⊓ V)
  let resU (j : ℤ) := S.res (k := j) (le_sup_left : U ≤ U ⊔ V)
  let resV (j : ℤ) := S.res (k := j) (le_sup_right : V ≤ U ⊔ V)
  let resUV_L (j : ℤ) := S.res (k := j) (inf_le_left : U ⊓ V ≤ U)
  let resUV_R (j : ℤ) := S.res (k := j) (inf_le_right : U ⊓ V ≤ V)
  let extU (j : ℤ) := S.ext (k := j) (le_sup_left : U ≤ U ⊔ V)
  let extV (j : ℤ) := S.ext (k := j) (le_sup_right : V ≤ U ⊔ V)
  let extUV_L (j : ℤ) := S.ext (k := j) (inf_le_left : U ⊓ V ≤ U)
  let extUV_R (j : ℤ) := S.ext (k := j) (inf_le_right : U ⊓ V ≤ V)
  -- Top row: A₁ --u₁--> A₂ --u₂--> A₃ --u₃--> A₄ --u₄--> A₅
  let u₁ : S.H (k - 1) U × S.H (k - 1) V →ₗ[F] S.H (k - 1) (U ⊓ V) :=
    (resUV_L (k - 1)).coprod (-resUV_R (k - 1))
  let u₂ : S.H (k - 1) (U ⊓ V) →ₗ[F] S.H k (U ⊔ V) :=
    eH.toLinearMap ∘ₗ S.deltaH (k - 1) U V
  let u₃ : S.H k (U ⊔ V) →ₗ[F] S.H k U × S.H k V := (resU k).prod (resV k)
  let u₄ : S.H k U × S.H k V →ₗ[F] S.H k (U ⊓ V) := (resUV_L k).coprod (-resUV_R k)
  have hu₂ : Exact u₁ u₂ := exact_equiv_comp eH (S.mvH_exact₃ (k - 1) U V)
  have hu₃ : Exact u₂ u₃ := by
    have hmid := exact_mid_equiv eH (S.mvH_exact₁ k U V)
    have haux : ∀ (j : ℤ) (hj : j = k),
        Exact u₂ (((S.res (k := j) (le_sup_left : U ≤ U ⊔ V)).prod
            (S.res (k := j) (le_sup_right : V ≤ U ⊔ V))) ∘ₗ
          (hCast S hj (U ⊔ V)).symm.toLinearMap) →
        Exact u₂ u₃ := by
      intro j hj h
      subst hj
      simpa [u₃, resU, resV, hCast] using h
    exact haux (k - 1 + 1) hk_eq hmid
  have hu₄ : Exact u₃ u₄ := S.mvH_exact₂ k U V
  -- Bottom row: B₁ --v₁--> B₂ --v₂--> B₃ --v₃--> B₄ --v₄--> B₅
  let eProd (j : ℤ) := dualProdEquiv (F := F) (S.Hc j U) (S.Hc j V)
  let v₁ : Module.Dual F (S.Hc (m - (k - 1)) U) × Module.Dual F (S.Hc (m - (k - 1)) V) →ₗ[F]
      Module.Dual F (S.Hc (m - (k - 1)) (U ⊓ V)) :=
    ((extUV_L (m - (k - 1))).prod (-extUV_R (m - (k - 1)))).dualMap ∘ₗ
      (eProd (m - (k - 1))).symm.toLinearMap
  let v₂ : Module.Dual F (S.Hc (m - (k - 1)) (U ⊓ V)) →ₗ[F]
      Module.Dual F (S.Hc (m - k) (U ⊔ V)) :=
    (eHc.toLinearMap ∘ₗ S.deltaHc (m - k) U V).dualMap
  let v₃ : Module.Dual F (S.Hc (m - k) (U ⊔ V)) →ₗ[F]
      Module.Dual F (S.Hc (m - k) U) × Module.Dual F (S.Hc (m - k) V) :=
    (eProd (m - k)).toLinearMap ∘ₗ ((extU (m - k)).coprod (extV (m - k))).dualMap
  let v₄ : Module.Dual F (S.Hc (m - k) U) × Module.Dual F (S.Hc (m - k) V) →ₗ[F]
      Module.Dual F (S.Hc (m - k) (U ⊓ V)) :=
    ((extUV_L (m - k)).prod (-extUV_R (m - k))).dualMap ∘ₗ (eProd (m - k)).symm.toLinearMap
  have hv₂ : Exact v₁ v₂ := by
    have hmid := exact_mid_equiv
      (hcCast S (by omega : m - (k - 1) - 1 + 1 = m - (k - 1)) (U ⊓ V))
      (S.mvHc_exact₁ (m - (k - 1)) U V)
    have h1 : Exact (eHc.toLinearMap ∘ₗ S.deltaHc (m - k) U V)
        ((extUV_L (m - (k - 1))).prod (-extUV_R (m - (k - 1)))) := by
      have haux : ∀ (j₁ j₂ : ℤ) (hj12 : j₁ + 1 = j₂)
          (hj₁ : j₁ = m - k) (hj₂ : j₂ = m - (k - 1)),
          Exact ((hcCast S (hj12.trans hj₂) (U ⊓ V)).toLinearMap ∘ₗ S.deltaHc j₁ U V)
            (((S.ext (k := j₂) (inf_le_left : U ⊓ V ≤ U)).prod
              (-S.ext (k := j₂) (inf_le_right : U ⊓ V ≤ V))) ∘ₗ
              (hcCast S hj₂ (U ⊓ V)).symm.toLinearMap) →
          Exact (eHc.toLinearMap ∘ₗ S.deltaHc (m - k) U V)
            ((extUV_L (m - (k - 1))).prod (-extUV_R (m - (k - 1)))) := by
        intro j₁ j₂ hj12 hj₁ hj₂ h
        subst hj₁ hj₂
        simpa [eHc, hcCast, extUV_L, extUV_R] using h
      exact haux (m - (k - 1) - 1) (m - (k - 1) - 1 + 1) rfl (by omega) (by omega) hmid
    exact exact_comp_equiv (eProd (m - (k - 1))).symm (dualMap_exact h1)
  have hv₃ : Exact v₂ v₃ := by
    have h1 := exact_equiv_comp eHc (S.mvHc_exact₃ (m - k) U V)
    exact exact_equiv_comp (eProd (m - k)) (dualMap_exact h1)
  have hv₄ : Exact v₃ v₄ :=
    exact_mid_equiv (eProd (m - k)) (dualMap_exact (S.mvHc_exact₂ (m - k) U V))
  -- Vertical maps f₁, f₂, f₃, f₄, f₅:
  obtain ⟨c₁, hc₁⟩ := S.pd_delta (k - 1) U V
  let f₁ : S.H (k - 1) U × S.H (k - 1) V →ₗ[F]
      Module.Dual F (S.Hc (m - (k - 1)) U) × Module.Dual F (S.Hc (m - (k - 1)) V) :=
    ((c₁⁻¹ : Fˣ) : F) • LinearMap.prodMap (S.PD (k - 1) U) (S.PD (k - 1) V)
  let f₂ : S.H (k - 1) (U ⊓ V) →ₗ[F] Module.Dual F (S.Hc (m - (k - 1)) (U ⊓ V)) :=
    ((c₁⁻¹ : Fˣ) : F) • S.PD (k - 1) (U ⊓ V)
  let f₃ : S.H k (U ⊔ V) →ₗ[F] Module.Dual F (S.Hc (m - k) (U ⊔ V)) :=
    S.PD k (U ⊔ V)
  let f₄ : S.H k U × S.H k V →ₗ[F]
      Module.Dual F (S.Hc (m - k) U) × Module.Dual F (S.Hc (m - k) V) :=
    LinearMap.prodMap (S.PD k U) (S.PD k V)
  let f₅ : S.H k (U ⊓ V) →ₗ[F] Module.Dual F (S.Hc (m - k) (U ⊓ V)) :=
    S.PD k (U ⊓ V)
  have h12 : f₂ ∘ₗ u₁ = v₁ ∘ₗ f₁ := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply LinearMap.ext
    intro z
    dsimp only [f₂, f₁, u₁, v₁, eProd, resUV_L, resUV_R, extUV_L, extUV_R]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.coprod_apply,
      LinearMap.prodMap_apply, LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap,
      dualProdEquiv_symm_apply, LinearMap.prod_apply, LinearMap.neg_apply, LinearMap.add_apply,
      Prod.smul_fst, Prod.smul_snd, map_add, map_neg, smul_eq_mul, Units.val_inv_eq_inv_val]
    dsimp only [Function.prod]
    have hL := LinearMap.congr_fun (LinearMap.congr_fun (S.pd_res (k - 1) inf_le_left) x) z
    have hR := LinearMap.congr_fun (LinearMap.congr_fun (S.pd_res (k - 1) inf_le_right) y) z
    simp only [LinearMap.comp_apply, LinearMap.dualMap_apply] at hL hR
    rw [hL, hR]
    simp only [LinearMap.neg_apply, map_neg]
    ring
  have h23 : f₃ ∘ₗ u₂ = v₂ ∘ₗ f₂ := by
    ext x y
    simp only [f₃, f₂, u₂, v₂, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap, smul_eq_mul]
    have hxy' : (c₁ : F) * S.PD k (U ⊔ V) (eH (S.deltaH (k - 1) U V x)) y =
        S.PD (k - 1) (U ⊓ V) x (eHc (S.deltaHc (m - k) U V y)) := by
      have hsubst : ∀ (k' : ℤ) (hk' : k - 1 + 1 = k') (y' : S.Hc (m - k') (U ⊔ V)),
          (c₁ : F) * S.PD k' (U ⊔ V) (hCast S hk' (U ⊔ V) (S.deltaH (k - 1) U V x)) y' =
            S.PD (k - 1) (U ⊓ V) x (hcCast S (by omega : m - k' + 1 = m - (k - 1)) (U ⊓ V)
              (S.deltaHc (m - k') U V y')) := by
        intro k' hk' y'
        subst hk'
        rw [hcCast_eq_mp]
        simpa [hCast] using hc₁ x y'
      exact hsubst k hk_eq y
    conv_lhs =>
      rw [← one_mul (S.PD k (U ⊔ V) (eH (S.deltaH (k - 1) U V x)) y),
        ← inv_mul_cancel₀ c₁.ne_zero, mul_assoc, hxy']
    rw [Units.val_inv_eq_inv_val]
  have h34 : f₄ ∘ₗ u₃ = v₃ ∘ₗ f₃ := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · apply LinearMap.ext
      intro z
      dsimp only [f₄, u₃, v₃, f₃, eProd, resU, resV, extU, extV]
      simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.prod_apply,
        LinearEquiv.coe_toLinearMap, dualProdEquiv_apply, LinearMap.dualMap_apply,
        LinearMap.inl_apply, LinearMap.coprod_apply, map_zero, add_zero]
      exact LinearMap.congr_fun (LinearMap.congr_fun (S.pd_res k le_sup_left) x) z
    · apply LinearMap.ext
      intro z
      dsimp only [f₄, u₃, v₃, f₃, eProd, resU, resV, extU, extV]
      simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.prod_apply,
        LinearEquiv.coe_toLinearMap, dualProdEquiv_apply, LinearMap.dualMap_apply,
        LinearMap.inr_apply, LinearMap.coprod_apply, map_zero, zero_add]
      exact LinearMap.congr_fun (LinearMap.congr_fun (S.pd_res k le_sup_right) x) z
  have h45 : f₅ ∘ₗ u₄ = v₄ ∘ₗ f₄ := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply LinearMap.ext
    intro z
    dsimp only [f₅, u₄, v₄, f₄, eProd, resUV_L, resUV_R, extUV_L, extUV_R]
    simp only [LinearMap.comp_apply, LinearMap.coprod_apply,
      LinearMap.neg_apply, LinearMap.add_apply, map_add, map_neg, LinearMap.dualMap_apply,
      LinearEquiv.coe_toLinearMap, dualProdEquiv_symm_apply, LinearMap.prodMap_apply,
      LinearMap.prod_apply]
    dsimp only [Function.prod]
    simp only [LinearMap.neg_apply, map_neg]
    have hL := LinearMap.congr_fun (LinearMap.congr_fun (S.pd_res k inf_le_left) x) z
    have hR := LinearMap.congr_fun (LinearMap.congr_fun (S.pd_res k inf_le_right) y) z
    simp only [LinearMap.comp_apply, LinearMap.dualMap_apply] at hL hR
    rw [hL, hR]
  have hf₁ : Function.Bijective f₁ :=
    smul_unit_bijective c₁⁻¹ (prodMap_bijective (hU (k - 1)) (hV (k - 1)))
  have hf₂ : Function.Bijective f₂ := smul_unit_bijective c₁⁻¹ (hUV (k - 1))
  have hf₄ : Function.Bijective f₄ := prodMap_bijective (hU k) (hV k)
  have hf₅ : Function.Bijective f₅ := hUV k
  exact five_lemma_bijective hu₂ hu₃ hu₄ hv₂ hv₃ hv₄ h12 h23 h34 h45 hf₁ hf₂ hf₄ hf₅

/-- **Bott-Tu Good Cover Induction**:
if `𝒰 : Fin m → TopologicalSpace.Opens M` is a finite good cover (every nonempty finite
intersection `⨅ i ∈ s, 𝒰 i` satisfies Poincaré duality) and `⨆ i, 𝒰 i = ⊤`, then Poincaré
duality holds on `⊤`, giving `H k ⊤ ≃ₗ[F] Module.Dual F (Hc (n - k) ⊤)` for every `k : ℤ`. -/
theorem poincareDuality_of_good_cover_aux (S : BottTuSystem F M n) :
    ∀ (m : ℕ), 0 < m → ∀ (𝒰 : Fin m → TopologicalSpace.Opens M),
      (∀ (s : Finset (Fin m)), s.Nonempty → S.PoincareDualityAt (s.inf 𝒰)) →
      S.PoincareDualityAt (⨆ i, 𝒰 i) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ 𝒰 hgood
    cases m with
    | zero =>
      have hsup : (⨆ i : Fin 1, 𝒰 i) = ({0} : Finset (Fin 1)).inf 𝒰 := by
        simp [Finset.inf_singleton]
      rw [hsup]
      exact hgood {0} ⟨0, Finset.mem_singleton_self 0⟩
    | succ m' =>
      let 𝒰' : Fin (m' + 1) → TopologicalSpace.Opens M := fun i => 𝒰 i.castSucc
      let V : TopologicalSpace.Opens M := 𝒰 (Fin.last (m' + 1))
      have hU : S.PoincareDualityAt (⨆ i, 𝒰' i) := by
        apply ih (Nat.succ_pos m') 𝒰'
        intro s hs
        have hmap : s.inf 𝒰' = (s.map Fin.castSuccEmb).inf 𝒰 := by
          rw [Finset.inf_map]
          rfl
        rw [hmap]
        exact hgood (s.map Fin.castSuccEmb) (hs.map (f := Fin.castSuccEmb))
      have hV : S.PoincareDualityAt V := by
        have hsing : V = ({Fin.last (m' + 1)} : Finset (Fin (m' + 2))).inf 𝒰 := by
          simp [V]
        rw [hsing]
        exact hgood {Fin.last (m' + 1)} ⟨Fin.last (m' + 1), Finset.mem_singleton_self _⟩
      have hUV : S.PoincareDualityAt ((⨆ i, 𝒰' i) ⊓ V) := by
        let 𝒲 : Fin (m' + 1) → TopologicalSpace.Opens M := fun i => 𝒰' i ⊓ V
        have hdist : (⨆ i, 𝒰' i) ⊓ V = ⨆ i, 𝒲 i := by
          ext x
          simp [𝒲]
        rw [hdist]
        apply ih (Nat.succ_pos m') 𝒲
        intro s hs
        have hinf : s.inf 𝒲 = (insert (Fin.last (m' + 1)) (s.map Fin.castSuccEmb)).inf 𝒰 := by
          rw [Finset.inf_insert]
          rcases hs with ⟨i₀, hi₀⟩
          apply le_antisymm
          · apply le_inf
            · exact (Finset.inf_le hi₀).trans inf_le_right
            · rw [Finset.inf_map]
              exact Finset.le_inf fun i hi => (Finset.inf_le hi).trans inf_le_left
          · apply Finset.le_inf
            intro i hi
            apply le_inf
            · exact inf_le_right.trans (by rw [Finset.inf_map]; exact Finset.inf_le hi)
            · exact inf_le_left
        rw [hinf]
        exact hgood _ (Finset.insert_nonempty _ _)
      have hsup : (⨆ i : Fin (m' + 2), 𝒰 i) = (⨆ i, 𝒰' i) ⊔ V := by
        ext x
        simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion,
          TopologicalSpace.Opens.coe_sup, Set.mem_union, SetLike.mem_coe, 𝒰', V]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hlast : i = Fin.last (m' + 1)
          · exact Or.inr (hlast ▸ hi)
          · exact Or.inl ⟨i.castPred hlast, by simpa using hi⟩
        · rintro (⟨j, hj⟩ | hV)
          · exact ⟨j.castSucc, hj⟩
          · exact ⟨Fin.last (m' + 1), hV⟩
      rw [hsup]
      exact poincareDuality_union S hU hV hUV

/-- **Poincaré Duality Theorem** (Bott-Tu):
given a finite good cover `𝒰 : Fin m → TopologicalSpace.Opens M` of `M` (`0 < m`, `⨆ i, 𝒰 i = ⊤`),
`PD k ⊤` induces a linear isomorphism `H^k(M) ≃ₗ[F] (Hc^{n-k}(M))^*` for every `k : ℤ`. -/
noncomputable def poincareDuality_of_good_cover (S : BottTuSystem F M n)
    {m : ℕ} (hm : 0 < m) (𝒰 : Fin m → TopologicalSpace.Opens M)
    (hcov : (⨆ i, 𝒰 i) = ⊤)
    (hgood : ∀ (s : Finset (Fin m)), s.Nonempty → S.PoincareDualityAt (s.inf 𝒰))
    (k : ℤ) :
    S.H k ⊤ ≃ₗ[F] Module.Dual F (S.Hc ((n : ℤ) - k) ⊤) :=
  LinearEquiv.ofBijective (S.PD k ⊤)
    (by
      have htop : S.PoincareDualityAt ⊤ := by
        rw [← hcov]
        exact poincareDuality_of_good_cover_aux S m hm 𝒰 hgood
      exact htop k)

/-- **Betti number symmetry**:
for a compact orientable manifold `M` (where `Hc^j(M) ≃ₗ[F] H^j(M)` and cohomology is
finite-dimensional), Poincaré duality implies `b_k(M) = b_{n-k}(M)` for all `k : ℤ`. -/
theorem betti_symmetry (S : BottTuSystem F M n)
    {m : ℕ} (hm : 0 < m) (𝒰 : Fin m → TopologicalSpace.Opens M)
    (hcov : (⨆ i, 𝒰 i) = ⊤)
    (hgood : ∀ (s : Finset (Fin m)), s.Nonempty → S.PoincareDualityAt (s.inf 𝒰))
    (hcompact : ∀ j : ℤ, S.Hc j ⊤ ≃ₗ[F] S.H j ⊤)
    (hfin : ∀ j : ℤ, FiniteDimensional F (S.H j ⊤))
    (k : ℤ) :
    Module.finrank F (S.H k ⊤) = Module.finrank F (S.H ((n : ℤ) - k) ⊤) := by
  have : FiniteDimensional F (S.H ((n : ℤ) - k) ⊤) := hfin ((n : ℤ) - k)
  have : FiniteDimensional F (S.Hc ((n : ℤ) - k) ⊤) :=
    (hcompact ((n : ℤ) - k)).symm.finiteDimensional
  have e1 : S.H k ⊤ ≃ₗ[F] Module.Dual F (S.Hc ((n : ℤ) - k) ⊤) :=
    poincareDuality_of_good_cover S hm 𝒰 hcov hgood k
  rw [e1.finrank_eq, Subspace.dual_finrank_eq, (hcompact ((n : ℤ) - k)).finrank_eq]

/-- **Vanishing of Euler characteristic in odd dimension**:
if `n` is odd and `M` is compact orientable with finite-dimensional cohomology, then
`χ(M) = ∑_{k=0}^n (-1)^k b_k(M) = 0`. -/
theorem eulerCharacteristic_eq_zero_of_odd (S : BottTuSystem F M n)
    (hn : Odd n)
    {m : ℕ} (hm : 0 < m) (𝒰 : Fin m → TopologicalSpace.Opens M)
    (hcov : (⨆ i, 𝒰 i) = ⊤)
    (hgood : ∀ (s : Finset (Fin m)), s.Nonempty → S.PoincareDualityAt (s.inf 𝒰))
    (hcompact : ∀ j : ℤ, S.Hc j ⊤ ≃ₗ[F] S.H j ⊤)
    (hfin : ∀ j : ℤ, FiniteDimensional F (S.H j ⊤)) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Module.finrank F (S.H k ⊤) : ℤ) = 0 := by
  let χ : ℤ := ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Module.finrank F (S.H k ⊤) : ℤ)
  have hbetti : ∀ k ∈ Finset.range (n + 1),
      Module.finrank F (S.H (k : ℤ) ⊤) = Module.finrank F (S.H ((n - k : ℕ) : ℤ) ⊤) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp hk
    have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hle
    rw [hsub]
    exact betti_symmetry S hm 𝒰 hcov hgood hcompact hfin (k : ℤ)
  have hrev : χ = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * (Module.finrank F (S.H ((n - k : ℕ) : ℤ) ⊤) : ℤ) := by
    dsimp [χ]
    rw [← Finset.sum_range_reflect (fun k => (-1 : ℤ) ^ k * (Module.finrank F (S.H k ⊤) : ℤ))
      (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp hk
    have hk' : n + 1 - 1 - k = n - k := by omega
    rw [hk']
  have hneg : χ = -χ := by
    calc
      χ = ∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n - k) * (Module.finrank F (S.H ((n - k : ℕ) : ℤ) ⊤) : ℤ) := hrev
      _ = ∑ k ∈ Finset.range (n + 1),
            -((-1 : ℤ) ^ k * (Module.finrank F (S.H (k : ℤ) ⊤) : ℤ)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hle : k ≤ n := Nat.lt_succ_iff.mp hk
          rw [← hbetti k (Finset.mem_range.mpr hk)]
          have hsign : (-1 : ℤ) ^ (n - k) = -((-1 : ℤ) ^ k) := by
            have hpow : (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k = -1 := by
              rw [← pow_add, Nat.sub_add_cancel hle, hn.neg_one_pow]
            have hmul := congrArg (· * (-1 : ℤ) ^ k) hpow
            have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
            calc
              (-1 : ℤ) ^ (n - k)
                  = (-1 : ℤ) ^ (n - k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by rw [hsq, mul_one]
              _ = ((-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by ring
              _ = -((-1 : ℤ) ^ k) := by rw [hpow]; ring
          rw [hsign, neg_mul]
      _ = -χ := by rw [Finset.sum_neg_distrib]
  omega

end BottTuDuality

end PoincareDuality
