module

public import Mathlib

/-!
# Leray-Hirsch Theorem

This file formalizes the cohomological **Leray-Hirsch theorem**:
given a bundle/fibration setup over a topological space `B` with base cohomology `H*(U; R)`,
total-space cohomology `H*(p⁻¹(U); R)`, and fiber cohomology `H*(F; R)` (free as an `R`-module
in each degree, in particular arbitrary over a field `k`), if the fiber cohomology classes extend
globally to `H*(E; R)`, then the cup-product pairing induces an isomorphism of graded
`H*(B; R)`-modules
`⨁_{p + q = n} H^p(B; R) ⊗_R H^q(F; R) ≃ₗ[R] H^n(E; R)`.

The proof follows Hatcher's finite Mayer-Vietoris / five-lemma induction:
1. **Five Lemma** (`five_lemma_bijective`, `five_lemma_equiv`) for `R`-linear maps.
2. **Mayer-Vietoris comparison** (`lerayHirsch_union_pair`): if the Leray-Hirsch map is an
   isomorphism over `U`, `V`, and `U ⊓ V`, then it is an isomorphism over `U ⊔ V`.
3. **Finite-cover induction** (`lerayHirsch_iSup`, `leray_hirsch`, `leray_hirsch_field`):
   induction on the number of trivializing open sets in a finite good cover of `B`.
-/

public section

namespace LerayHirsch

section FiveLemma

variable {R : Type*} [CommRing R]
variable {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
  [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
  [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
  [Module R A₁] [Module R A₂] [Module R A₃] [Module R A₄] [Module R A₅]
  [Module R B₁] [Module R B₂] [Module R B₃] [Module R B₄] [Module R B₅]

/-- **Five Lemma** (bijectivity): in a commutative ladder of `R`-modules with exact rows,
if `φ₁` is surjective, `φ₂` and `φ₄` are bijective, and `φ₅` is injective, then `φ₃` is
bijective. -/
theorem five_lemma_bijective
    {f₁ : A₁ →ₗ[R] A₂} {f₂ : A₂ →ₗ[R] A₃} {f₃ : A₃ →ₗ[R] A₄} {f₄ : A₄ →ₗ[R] A₅}
    {g₁ : B₁ →ₗ[R] B₂} {g₂ : B₂ →ₗ[R] B₃} {g₃ : B₃ →ₗ[R] B₄} {g₄ : B₄ →ₗ[R] B₅}
    {φ₁ : A₁ →ₗ[R] B₁} {φ₂ : A₂ →ₗ[R] B₂} {φ₃ : A₃ →ₗ[R] B₃}
    {φ₄ : A₄ →ₗ[R] B₄} {φ₅ : A₅ →ₗ[R] B₅}
    (hf₁₂ : Function.Exact f₁ f₂) (hf₂₃ : Function.Exact f₂ f₃) (hf₃₄ : Function.Exact f₃ f₄)
    (hg₁₂ : Function.Exact g₁ g₂) (hg₂₃ : Function.Exact g₂ g₃) (hg₃₄ : Function.Exact g₃ g₄)
    (hsq₁ : φ₂.comp f₁ = g₁.comp φ₁) (hsq₂ : φ₃.comp f₂ = g₂.comp φ₂)
    (hsq₃ : φ₄.comp f₃ = g₃.comp φ₃) (hsq₄ : φ₅.comp f₄ = g₄.comp φ₄)
    (h₁ : Function.Surjective φ₁) (h₂ : Function.Bijective φ₂)
    (h₄ : Function.Bijective φ₄) (h₅ : Function.Injective φ₅) :
    Function.Bijective φ₃ := by
  have c₁ : ∀ x, φ₂ (f₁ x) = g₁ (φ₁ x) := fun x => LinearMap.congr_fun hsq₁ x
  have c₂ : ∀ x, φ₃ (f₂ x) = g₂ (φ₂ x) := fun x => LinearMap.congr_fun hsq₂ x
  have c₃ : ∀ x, φ₄ (f₃ x) = g₃ (φ₃ x) := fun x => LinearMap.congr_fun hsq₃ x
  have c₄ : ∀ x, φ₅ (f₄ x) = g₄ (φ₄ x) := fun x => LinearMap.congr_fun hsq₄ x
  constructor
  · -- Injectivity of `φ₃`
    rw [injective_iff_map_eq_zero]
    intro a₃ ha₃
    have hg₃_zero : g₃ (φ₃ a₃) = 0 := by rw [ha₃, map_zero]
    have hφ₄_zero : φ₄ (f₃ a₃) = 0 := by rw [c₃, hg₃_zero]
    have hf₃_zero : f₃ a₃ = 0 := h₄.1 (by rw [hφ₄_zero, map_zero])
    obtain ⟨a₂, ha₂⟩ := (hf₂₃ a₃).mp hf₃_zero
    have hg₂_zero : g₂ (φ₂ a₂) = 0 := by rw [← c₂, ha₂, ha₃]
    obtain ⟨b₁, hb₁⟩ := (hg₁₂ (φ₂ a₂)).mp hg₂_zero
    obtain ⟨a₁, ha₁⟩ := h₁ b₁
    have hφ₂_eq : φ₂ a₂ = φ₂ (f₁ a₁) := by rw [c₁, ha₁, hb₁]
    have ha₂_eq : a₂ = f₁ a₁ := h₂.1 hφ₂_eq
    have hf₂_zero : f₂ (f₁ a₁) = 0 := by
      have : f₁ a₁ ∈ Set.range f₁ := ⟨a₁, rfl⟩
      exact (hf₁₂ (f₁ a₁)).mpr this
    rw [← ha₂, ha₂_eq, hf₂_zero]
  · -- Surjectivity of `φ₃`
    intro b₃
    obtain ⟨a₄, ha₄⟩ := h₄.2 (g₃ b₃)
    have hg₄_zero : g₄ (g₃ b₃) = 0 := (hg₃₄ (g₃ b₃)).mpr ⟨b₃, rfl⟩
    have hφ₅_zero : φ₅ (f₄ a₄) = 0 := by rw [c₄, ha₄, hg₄_zero]
    have hf₄_zero : f₄ a₄ = 0 := h₅ (by rw [hφ₅_zero, map_zero])
    obtain ⟨a₃, ha₃⟩ := (hf₃₄ a₄).mp hf₄_zero
    have hg₃_diff : g₃ (b₃ - φ₃ a₃) = 0 := by
      rw [map_sub, ← c₃, ha₃, ha₄, sub_self]
    obtain ⟨b₂, hb₂⟩ := (hg₂₃ (b₃ - φ₃ a₃)).mp hg₃_diff
    obtain ⟨a₂, ha₂⟩ := h₂.2 b₂
    refine ⟨a₃ + f₂ a₂, ?_⟩
    rw [map_add, c₂, ha₂, hb₂, add_sub_cancel]

/-- **Five Lemma** as an `R`-linear equivalence `A₃ ≃ₗ[R] B₃`. -/
noncomputable def five_lemma_equiv
    {f₁ : A₁ →ₗ[R] A₂} {f₂ : A₂ →ₗ[R] A₃} {f₃ : A₃ →ₗ[R] A₄} {f₄ : A₄ →ₗ[R] A₅}
    {g₁ : B₁ →ₗ[R] B₂} {g₂ : B₂ →ₗ[R] B₃} {g₃ : B₃ →ₗ[R] B₄} {g₄ : B₄ →ₗ[R] B₅}
    {φ₁ : A₁ →ₗ[R] B₁} {φ₂ : A₂ →ₗ[R] B₂} {φ₃ : A₃ →ₗ[R] B₃}
    {φ₄ : A₄ →ₗ[R] B₄} {φ₅ : A₅ →ₗ[R] B₅}
    (hf₁₂ : Function.Exact f₁ f₂) (hf₂₃ : Function.Exact f₂ f₃) (hf₃₄ : Function.Exact f₃ f₄)
    (hg₁₂ : Function.Exact g₁ g₂) (hg₂₃ : Function.Exact g₂ g₃) (hg₃₄ : Function.Exact g₃ g₄)
    (hsq₁ : φ₂.comp f₁ = g₁.comp φ₁) (hsq₂ : φ₃.comp f₂ = g₂.comp φ₂)
    (hsq₃ : φ₄.comp f₃ = g₃.comp φ₃) (hsq₄ : φ₅.comp f₄ = g₄.comp φ₄)
    (h₁ : Function.Surjective φ₁) (h₂ : Function.Bijective φ₂)
    (h₄ : Function.Bijective φ₄) (h₅ : Function.Injective φ₅) :
    A₃ ≃ₗ[R] B₃ :=
  LinearEquiv.ofBijective φ₃
    (five_lemma_bijective hf₁₂ hf₂₃ hf₃₄ hg₁₂ hg₂₃ hg₃₄ hsq₁ hsq₂ hsq₃ hsq₄ h₁ h₂ h₄ h₅)

end FiveLemma

section DirectSumExact

open scoped DirectSum

variable {R : Type*} [CommRing R]

private lemma directSum_lmap_exact {ι : Type*} [DecidableEq ι]
    {A B C : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
    [∀ i, Module R (A i)] [∀ i, Module R (B i)] [∀ i, Module R (C i)]
    {f : ∀ i, A i →ₗ[R] B i} {g : ∀ i, B i →ₗ[R] C i}
    (hfg : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap (fun i => f i) : (⨁ i, A i) →ₗ[R] (⨁ i, B i))
      (DirectSum.lmap (fun i => g i) : (⨁ i, B i) →ₗ[R] (⨁ i, C i)) := by
  classical
  intro y
  constructor
  · intro hy
    have hy_comp : ∀ i, g i (y i) = 0 := by
      intro i
      have := congrArg (fun z : ⨁ i, C i => z i) hy
      simpa using this
    choose a ha using fun i => (hfg i (y i)).mp (hy_comp i)
    refine ⟨∑ i ∈ DFinsupp.support y, DirectSum.lof R ι A i (a i), ?_⟩
    rw [map_sum]
    have h_eval : ∀ (s : Finset ι) (h : ι → ⨁ i, B i) (j : ι),
        (∑ i ∈ s, h i) j = ∑ i ∈ s, (h i) j := by
      intro s h j
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    ext j
    rw [h_eval]
    simp only [DirectSum.lmap_lof]
    rw [Finset.sum_eq_single j]
    · simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same, ha]
    · intro i _ hij
      simp [DirectSum.lof_eq_of, DirectSum.of_apply, hij]
    · intro hj
      have hj0 : y j = 0 := DFinsupp.notMem_support_iff.mp hj
      simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same, ha, hj0]
  · rintro ⟨x, rfl⟩
    ext i
    simp only [DirectSum.lmap_apply, DirectSum.zero_apply]
    exact (hfg i (f i (x i))).mpr ⟨x i, rfl⟩

private noncomputable def directSumProdEquiv {ι : Type*} [DecidableEq ι]
    (A B : ι → Type*)
    [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
    [∀ i, Module R (A i)] [∀ i, Module R (B i)] :
    (⨁ i, A i × B i) ≃ₗ[R] (⨁ i, A i) × (⨁ i, B i) where
  toFun z :=
    (DirectSum.lmap (fun i => LinearMap.fst R (A i) (B i)) z,
     DirectSum.lmap (fun i => LinearMap.snd R (A i) (B i)) z)
  invFun p :=
    DirectSum.lmap (fun i => LinearMap.inl R (A i) (B i)) p.1 +
      DirectSum.lmap (fun i => LinearMap.inr R (A i) (B i)) p.2
  left_inv z := by
    ext i <;> simp
  right_inv p := by
    ext i <;> simp
  map_add' z₁ z₂ := by
    ext i <;> simp
  map_smul' r z := by
    ext i <;> simp

end DirectSumExact

section LerayHirschSetup

open scoped TensorProduct DirectSum

/-- Cohomological data for the Leray-Hirsch theorem on a topological space `B` over a
commutative ring `R`:
- `HB U n`: base cohomology `H^n(U; R)` for open `U ⊆ B` and `n : ℤ`
- `HE U n`: total-space cohomology `H^n(p⁻¹(U); R)` for open `U ⊆ B` and `n : ℤ`
- `HF q`: fiber cohomology `H^q(F; R)` for `q : ℕ`
- restriction maps `resB`, `resE`, cup-product pairing `cup : HB U p →ₗ[R] HE U q →ₗ[R] HE U (p + q)`,
- global extension `extClass q : HF q →ₗ[R] HE ⊤ q` of fiber classes,
- Mayer-Vietoris connecting maps `δB`, `δE` and exactness for every pair `U, V : Opens B`. -/
structure CohomologyData (R : Type*) [CommRing R] (B : Type*) [TopologicalSpace B] where
  HB : TopologicalSpace.Opens B → ℤ → Type*
  HE : TopologicalSpace.Opens B → ℤ → Type*
  HF : ℕ → Type*
  [addHB : ∀ U n, AddCommGroup (HB U n)]
  [modHB : ∀ U n, Module R (HB U n)]
  [addHE : ∀ U n, AddCommGroup (HE U n)]
  [modHE : ∀ U n, Module R (HE U n)]
  [addHF : ∀ q, AddCommGroup (HF q)]
  [modHF : ∀ q, Module R (HF q)]
  resB : ∀ {U V : TopologicalSpace.Opens B}, U ≤ V → (n : ℤ) → HB V n →ₗ[R] HB U n
  resE : ∀ {U V : TopologicalSpace.Opens B}, U ≤ V → (n : ℤ) → HE V n →ₗ[R] HE U n
  resB_refl : ∀ (U : TopologicalSpace.Opens B) (n : ℤ) (x : HB U n), resB le_rfl n x = x
  resB_trans : ∀ {U V W : TopologicalSpace.Opens B} (h₁ : U ≤ V) (h₂ : V ≤ W) (n : ℤ)
    (x : HB W n), resB (h₁.trans h₂) n x = resB h₁ n (resB h₂ n x)
  resE_refl : ∀ (U : TopologicalSpace.Opens B) (n : ℤ) (y : HE U n), resE le_rfl n y = y
  resE_trans : ∀ {U V W : TopologicalSpace.Opens B} (h₁ : U ≤ V) (h₂ : V ≤ W) (n : ℤ)
    (y : HE W n), resE (h₁.trans h₂) n y = resE h₁ n (resE h₂ n y)
  cup : ∀ (U : TopologicalSpace.Opens B) (p q : ℤ),
    HB U p →ₗ[R] HE U q →ₗ[R] HE U (p + q)
  cup_res : ∀ {U V : TopologicalSpace.Opens B} (h : U ≤ V) (p q : ℤ)
    (x : HB V p) (y : HE V q),
    resE h (p + q) (cup V p q x y) = cup U p q (resB h p x) (resE h q y)
  extClass : ∀ (q : ℕ), HF q →ₗ[R] HE ⊤ q
  δB : ∀ (U V : TopologicalSpace.Opens B) (n : ℤ), HB (U ⊓ V) n →ₗ[R] HB (U ⊔ V) (n + 1)
  δE : ∀ (U V : TopologicalSpace.Opens B) (n : ℤ), HE (U ⊓ V) n →ₗ[R] HE (U ⊔ V) (n + 1)
  δ_cup : ∀ (U V : TopologicalSpace.Opens B) (p : ℤ) (q : ℕ)
    (x : HB (U ⊓ V) p) (y : HF q),
    δE U V (p + q) (cup (U ⊓ V) p q x (resE le_top q (extClass q y))) =
      Eq.mp (congrArg (HE (U ⊔ V)) (by ring : (p + 1) + (q : ℤ) = (p + q) + 1))
        (cup (U ⊔ V) (p + 1) q (δB U V p x) (resE le_top q (extClass q y)))
  exact_B_ij : ∀ (U V : TopologicalSpace.Opens B) (n : ℤ),
    Function.Exact
      (LinearMap.prod (resB le_sup_left n) (resB le_sup_right n) :
        HB (U ⊔ V) n →ₗ[R] HB U n × HB V n)
      (LinearMap.coprod (resB inf_le_left n) (-resB inf_le_right n) :
        HB U n × HB V n →ₗ[R] HB (U ⊓ V) n)
  exact_B_jδ : ∀ (U V : TopologicalSpace.Opens B) (n : ℤ),
    Function.Exact
      (LinearMap.coprod (resB inf_le_left n) (-resB inf_le_right n) :
        HB U n × HB V n →ₗ[R] HB (U ⊓ V) n)
      (δB U V n)
  exact_B_δi : ∀ (U V : TopologicalSpace.Opens B) (n : ℤ),
    Function.Exact (δB U V n)
      (LinearMap.prod (resB le_sup_left (n + 1)) (resB le_sup_right (n + 1)) :
        HB (U ⊔ V) (n + 1) →ₗ[R] HB U (n + 1) × HB V (n + 1))
  exact_E_ij : ∀ (U V : TopologicalSpace.Opens B) (n : ℤ),
    Function.Exact
      (LinearMap.prod (resE le_sup_left n) (resE le_sup_right n) :
        HE (U ⊔ V) n →ₗ[R] HE U n × HE V n)
      (LinearMap.coprod (resE inf_le_left n) (-resE inf_le_right n) :
        HE U n × HE V n →ₗ[R] HE (U ⊓ V) n)
  exact_E_jδ : ∀ (U V : TopologicalSpace.Opens B) (n : ℤ),
    Function.Exact
      (LinearMap.coprod (resE inf_le_left n) (-resE inf_le_right n) :
        HE U n × HE V n →ₗ[R] HE (U ⊓ V) n)
      (δE U V n)
  exact_E_δi : ∀ (U V : TopologicalSpace.Opens B) (n : ℤ),
    Function.Exact (δE U V n)
      (LinearMap.prod (resE le_sup_left (n + 1)) (resE le_sup_right (n + 1)) :
        HE (U ⊔ V) (n + 1) →ₗ[R] HE U (n + 1) × HE V (n + 1))

attribute [instance] CohomologyData.addHB CohomologyData.modHB
  CohomologyData.addHE CohomologyData.modHE
  CohomologyData.addHF CohomologyData.modHF

variable {R : Type*} [CommRing R] {B : Type*} [TopologicalSpace B]

/-- The graded tensor module `⨁ q : ℕ, HB U (n - q) ⊗[R] HF q` in degree `n : ℤ`. -/
abbrev TensorCohomology (D : CohomologyData R B) (U : TopologicalSpace.Opens B) (n : ℤ) :
    Type _ :=
  ⨁ q : ℕ, D.HB U (n - q) ⊗[R] D.HF q

private noncomputable def heCast (D : CohomologyData R B) (U : TopologicalSpace.Opens B)
    {k₁ k₂ : ℤ} (hk : k₁ = k₂) : D.HE U k₁ ≃ₗ[R] D.HE U k₂ :=
  hk ▸ LinearEquiv.refl R (D.HE U k₁)

private noncomputable def hbCast (D : CohomologyData R B) (U : TopologicalSpace.Opens B)
    {k₁ k₂ : ℤ} (hk : k₁ = k₂) : D.HB U k₁ ≃ₗ[R] D.HB U k₂ :=
  hk ▸ LinearEquiv.refl R (D.HB U k₁)

private noncomputable def lerayHirschPair (D : CohomologyData R B)
    (U : TopologicalSpace.Opens B) (n : ℤ) (q : ℕ) :
    D.HB U (n - q) ⊗[R] D.HF q →ₗ[R] D.HE U n :=
  let f : D.HB U (n - q) →ₗ[R] D.HF q →ₗ[R] D.HE U n :=
    { toFun := fun x =>
        { toFun := fun y =>
            heCast D U (by ring : (n - q) + (q : ℤ) = n)
              (D.cup U (n - q) q x (D.resE le_top q (D.extClass q y)))
          map_add' := fun y₁ y₂ => by
            simp only [map_add]
          map_smul' := fun r y => by
            simp only [map_smul, RingHom.id_apply] }
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext
        intro y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun r x => by
        apply LinearMap.ext
        intro y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, map_smul] }
  TensorProduct.lift f

/-- The canonical **Leray-Hirsch map**
`Φ_U^n : ⨁ q, H^{n-q}(U; R) ⊗_R H^q(F; R) →ₗ[R] H^n(p⁻¹(U); R)`
defined by `x ⊗ₜ y ↦ x ∪ res_U(extClass(y))`. -/
noncomputable def lerayHirschMap (D : CohomologyData R B)
    (U : TopologicalSpace.Opens B) (n : ℤ) :
    TensorCohomology D U n →ₗ[R] D.HE U n :=
  DirectSum.toModule R ℕ (D.HE U n) (fun q => lerayHirschPair D U n q)

private lemma lerayHirschPair_res (D : CohomologyData R B)
    {U V : TopologicalSpace.Opens B} (h : U ≤ V) (n : ℤ) (q : ℕ)
    (z : D.HB V (n - q) ⊗[R] D.HF q) :
    D.resE h n (lerayHirschPair D V n q z) =
      lerayHirschPair D U n q (LinearMap.rTensor (D.HF q) (D.resB h (n - q)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [lerayHirschPair, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
      LinearMap.rTensor_tmul]
    have hcast : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (w : D.HE V k₁),
        D.resE h k₂ (heCast D V hk w) = heCast D U hk (D.resE h k₁ w) := by
      rintro k₁ k₂ rfl w; rfl
    rw [hcast, D.cup_res, ← D.resE_trans h le_top]
  | add z₁ z₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, ← map_add, ← map_add]

private lemma lerayHirschPair_delta (D : CohomologyData R B)
    (U V : TopologicalSpace.Opens B) (n : ℤ) (q : ℕ)
    (z : D.HB (U ⊓ V) (n - q) ⊗[R] D.HF q) :
    D.δE U V n (lerayHirschPair D (U ⊓ V) n q z) =
      lerayHirschPair D (U ⊔ V) (n + 1) q
        (LinearMap.rTensor (D.HF q)
          ((hbCast D (U ⊔ V) (by ring : (n - q) + 1 = (n + 1) - q)).toLinearMap.comp
            (D.δB U V (n - q))) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [lerayHirschPair, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
      LinearMap.rTensor_tmul, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply]
    have hcast_δ : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (w : D.HE (U ⊓ V) k₁),
        D.δE U V k₂ (heCast D (U ⊓ V) hk w) =
          heCast D (U ⊔ V) (congrArg (· + 1) hk) (D.δE U V k₁ w) := by
      rintro k₁ k₂ rfl w; rfl
    have h_cup := D.δ_cup U V (n - q) q x y
    rw [hcast_δ, h_cup]
    have hcast_cup : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (x' : D.HB (U ⊔ V) k₁),
        D.cup (U ⊔ V) k₂ q (hbCast D (U ⊔ V) hk x') (D.resE le_top q (D.extClass q y)) =
          heCast D (U ⊔ V) (congrArg (· + (q : ℤ)) hk)
            (D.cup (U ⊔ V) k₁ q x' (D.resE le_top q (D.extClass q y))) := by
      rintro k₁ k₂ rfl x'; rfl
    rw [hcast_cup]
    have hcast_comp : ∀ {k₁ k₂ k₃ : ℤ} (hk₁ : k₁ = k₂) (hk₂ : k₂ = k₃) (w : D.HE (U ⊔ V) k₁),
        heCast D (U ⊔ V) hk₂ (Eq.mp (congrArg (D.HE (U ⊔ V)) hk₁) w) =
          heCast D (U ⊔ V) (hk₁.trans hk₂) w := by
      rintro k₁ k₂ k₃ rfl rfl w; rfl
    have hcast_comp' : ∀ {k₁ k₂ k₃ : ℤ} (hk₁ : k₁ = k₂) (hk₂ : k₂ = k₃) (w : D.HE (U ⊔ V) k₁),
        heCast D (U ⊔ V) hk₂ (heCast D (U ⊔ V) hk₁ w) =
          heCast D (U ⊔ V) (hk₁.trans hk₂) w := by
      rintro k₁ k₂ k₃ rfl rfl w; rfl
    rw [hcast_comp (by ring : (n - (q : ℤ) + 1) + (q : ℤ) = (n - (q : ℤ)) + (q : ℤ) + 1) _, hcast_comp']
  | add z₁ z₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, ← map_add, ← map_add]

/-- **Mayer-Vietoris Five-Lemma Step**: if `D.HF q` is a free `R`-module for every `q : ℕ`,
and `lerayHirschMap D` is bijective over `U`, `V`, and `U ⊓ V` in all degrees, then
`lerayHirschMap D` is bijective over `U ⊔ V` in all degrees. -/
theorem lerayHirsch_union_pair (D : CohomologyData R B)
    [∀ q, Module.Free R (D.HF q)]
    {U V : TopologicalSpace.Opens B}
    (hU : ∀ n : ℤ, Function.Bijective (lerayHirschMap D U n))
    (hV : ∀ n : ℤ, Function.Bijective (lerayHirschMap D V n))
    (hUV : ∀ n : ℤ, Function.Bijective (lerayHirschMap D (U ⊓ V) n)) :
    ∀ n : ℤ, Function.Bijective (lerayHirschMap D (U ⊔ V) n) := by
  intro n
  -- Define the tensor-level Mayer-Vietoris maps in degrees `n - 1` and `n`
  let iT (m : ℤ) : TensorCohomology D (U ⊔ V) m →ₗ[R]
      TensorCohomology D U m × TensorCohomology D V m :=
    (directSumProdEquiv (R := R) (fun q : ℕ => D.HB U (m - q) ⊗[R] D.HF q)
      (fun q : ℕ => D.HB V (m - q) ⊗[R] D.HF q)).toLinearMap.comp
      (DirectSum.lmap fun q =>
        LinearMap.prod
          (LinearMap.rTensor (D.HF q) (D.resB le_sup_left (m - q)))
          (LinearMap.rTensor (D.HF q) (D.resB le_sup_right (m - q))))
  let jT (m : ℤ) : TensorCohomology D U m × TensorCohomology D V m →ₗ[R]
      TensorCohomology D (U ⊓ V) m :=
    (DirectSum.lmap fun q =>
      LinearMap.coprod
        (LinearMap.rTensor (D.HF q) (D.resB inf_le_left (m - q)))
        (-LinearMap.rTensor (D.HF q) (D.resB inf_le_right (m - q)))).comp
      (directSumProdEquiv (R := R) (fun q : ℕ => D.HB U (m - q) ⊗[R] D.HF q)
        (fun q : ℕ => D.HB V (m - q) ⊗[R] D.HF q)).symm.toLinearMap
  let δT (m : ℤ) : TensorCohomology D (U ⊓ V) m →ₗ[R] TensorCohomology D (U ⊔ V) (m + 1) :=
    DirectSum.lmap fun q =>
      LinearMap.rTensor (D.HF q)
        ((hbCast D (U ⊔ V) (by ring : (m - q) + 1 = (m + 1) - q)).toLinearMap.comp
          (D.δB U V (m - q)))
  -- Exactness of the tensor-level Mayer-Vietoris sequence using `Module.Flat.rTensor_exact`
  have h_flat : ∀ q : ℕ, Module.Flat R (D.HF q) := fun q => inferInstance
  have h_prodLeft_i : ∀ (m : ℤ) (q : ℕ),
      (TensorProduct.prodLeft R R (D.HB U (m - q)) (D.HB V (m - q)) (D.HF q)).toLinearMap.comp
        (LinearMap.rTensor (D.HF q)
          (LinearMap.prod (D.resB le_sup_left (m - q)) (D.resB le_sup_right (m - q)))) =
        LinearMap.prod
          (LinearMap.rTensor (D.HF q) (D.resB le_sup_left (m - q)))
          (LinearMap.rTensor (D.HF q) (D.resB le_sup_right (m - q))) := by
    intro m q
    apply TensorProduct.ext'
    intro x y
    simp
  have h_prodLeft_j : ∀ (m : ℤ) (q : ℕ),
      (LinearMap.coprod
        (LinearMap.rTensor (D.HF q) (D.resB inf_le_left (m - q)))
        (-LinearMap.rTensor (D.HF q) (D.resB inf_le_right (m - q)))).comp
        (TensorProduct.prodLeft R R (D.HB U (m - q)) (D.HB V (m - q)) (D.HF q)).toLinearMap =
        LinearMap.rTensor (D.HF q)
          (LinearMap.coprod (D.resB inf_le_left (m - q)) (-D.resB inf_le_right (m - q))) := by
    intro m q
    apply TensorProduct.ext'
    rintro ⟨x₁, x₂⟩ y
    simp [TensorProduct.add_tmul, TensorProduct.neg_tmul]
  have hT_ij : ∀ m : ℤ, Function.Exact (iT m) (jT m) := by
    intro m
    have hcomp : ∀ q : ℕ, Function.Exact
        (LinearMap.prod
          (LinearMap.rTensor (D.HF q) (D.resB (le_sup_left : U ≤ U ⊔ V) (m - q)))
          (LinearMap.rTensor (D.HF q) (D.resB (le_sup_right : V ≤ U ⊔ V) (m - q))))
        (LinearMap.coprod
          (LinearMap.rTensor (D.HF q) (D.resB (inf_le_left : U ⊓ V ≤ U) (m - q)))
          (-LinearMap.rTensor (D.HF q) (D.resB (inf_le_right : U ⊓ V ≤ V) (m - q)))) := by
      intro q
      have hex := Module.Flat.rTensor_exact (D.HF q) (D.exact_B_ij U V (m - q))
      let e := TensorProduct.prodLeft R R (D.HB U (m - q)) (D.HB V (m - q)) (D.HF q)
      intro p
      constructor
      · intro hp
        have hp' : (LinearMap.rTensor (D.HF q)
            (LinearMap.coprod (D.resB inf_le_left (m - q)) (-D.resB inf_le_right (m - q))))
            (e.symm p) = 0 := by
          rw [← h_prodLeft_j m q]
          simpa [e] using hp
        obtain ⟨z, hz⟩ := (hex (e.symm p)).mp hp'
        refine ⟨z, ?_⟩
        rw [← h_prodLeft_i m q, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
          Function.comp_apply, hz]
        simp [e]
      · rintro ⟨z, rfl⟩
        rw [← h_prodLeft_i m q, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
          Function.comp_apply]
        have h0 := (hex _).mpr ⟨z, rfl⟩
        rw [← h_prodLeft_j m q] at h0
        simpa [e] using h0
    have hds := directSum_lmap_exact hcomp
    intro p
    constructor
    · intro hp
      obtain ⟨z, hz⟩ := (hds ((directSumProdEquiv _ _).symm p)).mp (by simpa [jT] using hp)
      refine ⟨z, ?_⟩
      dsimp only [iT, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply]
      simp [hz]
    · rintro ⟨z, rfl⟩
      have := (hds (DirectSum.lmap _ z)).mpr ⟨z, rfl⟩
      simpa [iT, jT] using this
  have hT_jδ : ∀ m : ℤ, Function.Exact (jT m) (δT m) := by
    intro m
    have hcomp : ∀ q : ℕ, Function.Exact
        (LinearMap.coprod
          (LinearMap.rTensor (D.HF q) (D.resB inf_le_left (m - q)))
          (-LinearMap.rTensor (D.HF q) (D.resB inf_le_right (m - q))))
        (LinearMap.rTensor (D.HF q)
          ((hbCast D (U ⊔ V) (by ring : (m - q) + 1 = (m + 1) - q)).toLinearMap.comp
            (D.δB U V (m - q)))) := by
      intro q
      have h_ex : Function.Exact
          (LinearMap.coprod (D.resB inf_le_left (m - q)) (-D.resB inf_le_right (m - q)))
          ((hbCast D (U ⊔ V) (by ring : (m - q) + 1 = (m + 1) - q)).toLinearMap.comp
            (D.δB U V (m - q))) := by
        intro w
        have hw := D.exact_B_jδ U V (m - q) w
        have hcast_eq : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (z : D.HB (U ⊔ V) k₁),
            hbCast D (U ⊔ V) hk z = 0 ↔ z = 0 := by
          rintro k₁ k₂ rfl z; rfl
        simpa [hcast_eq] using hw
      have hex := Module.Flat.rTensor_exact (D.HF q) h_ex
      let e := TensorProduct.prodLeft R R (D.HB U (m - q)) (D.HB V (m - q)) (D.HF q)
      intro z
      constructor
      · intro hz
        obtain ⟨p, hp⟩ := (hex z).mp hz
        refine ⟨e p, ?_⟩
        rw [← h_prodLeft_j m q] at hp
        exact hp
      · rintro ⟨p, rfl⟩
        have := (hex _).mpr ⟨e.symm p, rfl⟩
        rw [← h_prodLeft_j m q] at this
        simpa [e] using this
    have hds := directSum_lmap_exact hcomp
    intro z
    constructor
    · intro hz
      obtain ⟨p, hp⟩ := (hds z).mp hz
      refine ⟨(directSumProdEquiv (R := R) _ _) p, ?_⟩
      simpa [jT] using hp
    · rintro ⟨p, rfl⟩
      exact (hds _).mpr ⟨(directSumProdEquiv (R := R) _ _).symm p, rfl⟩
  have hT_δi : ∀ m : ℤ, Function.Exact (δT m) (iT (m + 1)) := by
    intro m
    have hcomp : ∀ q : ℕ, Function.Exact
        (LinearMap.rTensor (D.HF q)
          ((hbCast D (U ⊔ V) (by ring : (m - q) + 1 = (m + 1) - q)).toLinearMap.comp
            (D.δB U V (m - q))))
        (LinearMap.prod
          (LinearMap.rTensor (D.HF q) (D.resB le_sup_left ((m + 1) - q)))
          (LinearMap.rTensor (D.HF q) (D.resB le_sup_right ((m + 1) - q)))) := by
      intro q
      have h_ex : Function.Exact
          ((hbCast D (U ⊔ V) (by ring : (m - q) + 1 = (m + 1) - q)).toLinearMap.comp
            (D.δB U V (m - q)))
          (LinearMap.prod (D.resB le_sup_left ((m + 1) - q)) (D.resB le_sup_right ((m + 1) - q))) := by
        intro w
        have hw := D.exact_B_δi U V (m - q)
        constructor
        · intro h0
          have h0' : (LinearMap.prod (D.resB le_sup_left (m - q + 1))
              (D.resB le_sup_right (m - q + 1)))
              (hbCast D (U ⊔ V) (by ring : (m + 1) - q = (m - q) + 1) w) = 0 := by
            have hcast : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (z : D.HB (U ⊔ V) k₁),
                (LinearMap.prod (D.resB le_sup_left k₂) (D.resB le_sup_right k₂))
                  (hbCast D (U ⊔ V) hk z) =
                  (hbCast D U hk (D.resB le_sup_left k₁ z),
                   hbCast D V hk (D.resB le_sup_right k₁ z)) := by
              rintro k₁ k₂ rfl z; rfl
            rw [hcast]
            have h0₁ := congrArg Prod.fst h0
            have h0₂ := congrArg Prod.snd h0
            simp only [LinearMap.prod_apply, Function.prod, Prod.fst_zero, Prod.snd_zero] at h0₁ h0₂
            ext <;> simp [h0₁, h0₂]
          obtain ⟨a, ha⟩ := (hw _).mp h0'
          refine ⟨a, ?_⟩
          simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, ha]
          have hcast2 : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (z : D.HB (U ⊔ V) k₁),
              hbCast D (U ⊔ V) hk.symm (hbCast D (U ⊔ V) hk z) = z := by
            rintro k₁ k₂ rfl z; rfl
          exact hcast2 _ _
        · rintro ⟨a, rfl⟩
          have ha := (hw (D.δB U V (m - q) a)).mpr ⟨a, rfl⟩
          have h1 := congrArg Prod.fst ha
          have h2 := congrArg Prod.snd ha
          simp only [LinearMap.prod_apply, Prod.fst_zero, Prod.snd_zero] at h1 h2
          simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
            LinearMap.prod_apply]
          have hcast : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (z : D.HB (U ⊔ V) k₁),
              (D.resB le_sup_left k₂ (hbCast D (U ⊔ V) hk z),
               D.resB le_sup_right k₂ (hbCast D (U ⊔ V) hk z)) =
                (hbCast D U hk (D.resB le_sup_left k₁ z),
                 hbCast D V hk (D.resB le_sup_right k₁ z)) := by
            rintro k₁ k₂ rfl z; rfl
          dsimp only [Function.prod] at h1 h2 ⊢
          rw [hcast, h1, h2]
          ext <;> simp
      have hex := Module.Flat.rTensor_exact (D.HF q) h_ex
      intro z
      constructor
      · intro hz
        rw [← h_prodLeft_i (m + 1) q] at hz
        have hz' : (LinearMap.rTensor (D.HF q)
            (LinearMap.prod (D.resB le_sup_left (m + 1 - q)) (D.resB le_sup_right (m + 1 - q)))) z = 0 :=
          (TensorProduct.prodLeft R R _ _ _).injective (by simpa using hz)
        exact (hex z).mp hz'
      · rintro ⟨a, rfl⟩
        have ha := (hex _).mpr ⟨a, rfl⟩
        rw [← h_prodLeft_i (m + 1) q]
        simp [ha]
    have hds := directSum_lmap_exact hcomp
    intro z
    constructor
    · intro hz
      have hz' : DirectSum.lmap (fun q => LinearMap.prod
          (LinearMap.rTensor (D.HF q) (D.resB le_sup_left (m + 1 - q)))
          (LinearMap.rTensor (D.HF q) (D.resB le_sup_right (m + 1 - q)))) z = 0 := by
        apply (directSumProdEquiv (R := R) _ _).injective
        simpa [iT] using hz
      exact (hds z).mp hz'
    · rintro ⟨a, rfl⟩
      have ha := (hds (δT m a)).mpr ⟨a, rfl⟩
      simp [iT, ha]
  -- Commutativity of the Leray-Hirsch map with the Mayer-Vietoris squares
  let Φprod (m : ℤ) : TensorCohomology D U m × TensorCohomology D V m →ₗ[R] D.HE U m × D.HE V m :=
    LinearMap.prodMap (lerayHirschMap D U m) (lerayHirschMap D V m)
  have hsq_i : ∀ m : ℤ,
      (Φprod m).comp (iT m) =
        (LinearMap.prod (D.resE le_sup_left m) (D.resE le_sup_right m)).comp
          (lerayHirschMap D (U ⊔ V) m) := by
    intro m
    apply DirectSum.linearMap_ext
    intro q
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.coe_comp, Function.comp_apply,
      iT, Φprod, LinearMap.prodMap_apply, DirectSum.lmap_lof, lerayHirschMap,
      DirectSum.toModule_lof, directSumProdEquiv, LinearMap.prod_apply]
    ext <;> simp [lerayHirschPair_res]
  have hsq_j : ∀ m : ℤ,
      (lerayHirschMap D (U ⊓ V) m).comp (jT m) =
        (LinearMap.coprod (D.resE inf_le_left m) (-D.resE inf_le_right m)).comp (Φprod m) := by
    intro m
    apply LinearMap.ext
    rintro ⟨z₁, z₂⟩
    dsimp only [LinearMap.coe_comp, Function.comp_apply, Φprod, LinearMap.prodMap_apply,
      LinearMap.coprod_apply, LinearMap.neg_apply, jT, LinearEquiv.coe_toLinearMap]
    have h_split : (directSumProdEquiv (R := R)
          (fun q : ℕ => D.HB U (m - q) ⊗[R] D.HF q)
          (fun q : ℕ => D.HB V (m - q) ⊗[R] D.HF q)).symm (z₁, z₂) =
        DirectSum.lmap (fun q => LinearMap.inl R _ _) z₁ +
          DirectSum.lmap (fun q => LinearMap.inr R _ _) z₂ := rfl
    rw [h_split, map_add, map_add]
    have h1_lin :
        (lerayHirschMap D (U ⊓ V) m).comp
          ((DirectSum.lmap fun q => LinearMap.coprod
            (LinearMap.rTensor (D.HF q) (D.resB inf_le_left (m - q)))
            (-LinearMap.rTensor (D.HF q) (D.resB inf_le_right (m - q)))).comp
            (DirectSum.lmap fun q => LinearMap.inl R
              (D.HB U (m - q) ⊗[R] D.HF q) (D.HB V (m - q) ⊗[R] D.HF q))) =
        (D.resE inf_le_left m).comp (lerayHirschMap D U m) := by
      apply DirectSum.linearMap_ext
      intro q
      apply TensorProduct.ext'
      intro x y
      simp [DirectSum.lmap_lof, lerayHirschMap, DirectSum.toModule_lof, lerayHirschPair_res]
    have h2_lin :
        (lerayHirschMap D (U ⊓ V) m).comp
          ((DirectSum.lmap fun q => LinearMap.coprod
            (LinearMap.rTensor (D.HF q) (D.resB inf_le_left (m - q)))
            (-LinearMap.rTensor (D.HF q) (D.resB inf_le_right (m - q)))).comp
            (DirectSum.lmap fun q => LinearMap.inr R
              (D.HB U (m - q) ⊗[R] D.HF q) (D.HB V (m - q) ⊗[R] D.HF q))) =
        (-D.resE inf_le_right m).comp (lerayHirschMap D V m) := by
      apply DirectSum.linearMap_ext
      intro q
      apply TensorProduct.ext'
      intro x y
      simp [DirectSum.lmap_lof, lerayHirschMap, DirectSum.toModule_lof, lerayHirschPair_res]
    have h1 := LinearMap.congr_fun h1_lin z₁
    have h2 := LinearMap.congr_fun h2_lin z₂
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply] at h1 h2
    rw [h1, h2]
  have hsq_δ : ∀ m : ℤ,
      (lerayHirschMap D (U ⊔ V) (m + 1)).comp (δT m) =
        (D.δE U V m).comp (lerayHirschMap D (U ⊓ V) m) := by
    intro m
    apply DirectSum.linearMap_ext
    intro q
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.coe_comp, Function.comp_apply, δT, DirectSum.lmap_lof,
      lerayHirschMap, DirectSum.toModule_lof]
    exact (lerayHirschPair_delta D U V m q (x ⊗ₜ[R] y)).symm
  -- Apply the Five Lemma to the 5-term exact ladder centered at `lerayHirschMap D (U ⊔ V) (m + 1)`
  have h_prod_bij : ∀ m : ℤ, Function.Bijective (Φprod m) := fun m => by
    constructor
    · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext ((hU m).1 h1) ((hV m).1 h2)
    · rintro ⟨b₁, b₂⟩
      obtain ⟨a₁, rfl⟩ := (hU m).2 b₁
      obtain ⟨a₂, rfl⟩ := (hV m).2 b₂
      exact ⟨(a₁, a₂), rfl⟩
  have h_succ : ∀ m : ℤ, Function.Bijective (lerayHirschMap D (U ⊔ V) (m + 1)) := fun m =>
    five_lemma_bijective
      (hT_jδ m) (hT_δi m) (hT_ij (m + 1))
      (D.exact_E_jδ U V m) (D.exact_E_δi U V m) (D.exact_E_ij U V (m + 1))
      (hsq_j m) (hsq_δ m) (hsq_i (m + 1)) (hsq_j (m + 1))
      (h_prod_bij m).2 (hUV m) (h_prod_bij (m + 1)) (hUV (m + 1)).1
  rw [← sub_add_cancel n 1]
  exact h_succ (n - 1)

/-- **Finite-cover induction**: if `Triv : Opens B → Prop` is closed under finite intersections
(`U ⊓ V`) and `lerayHirschMap D` is bijective on every `U` satisfying `Triv U`, then
`lerayHirschMap D` is bijective on any finite union `⨆ i : Fin m, U i` (`m ≥ 1`) of sets in `Triv`. -/
theorem lerayHirsch_iSup (D : CohomologyData R B) [∀ q, Module.Free R (D.HF q)]
    (Triv : TopologicalSpace.Opens B → Prop)
    (hTriv_inf : ∀ {U V}, Triv U → Triv V → Triv (U ⊓ V))
    (hTriv_iso : ∀ {U}, Triv U → ∀ n : ℤ, Function.Bijective (lerayHirschMap D U n)) :
    ∀ (m : ℕ), 0 < m → ∀ (U : Fin m → TopologicalSpace.Opens B),
      (∀ i, Triv (U i)) →
      ∀ n : ℤ, Function.Bijective (lerayHirschMap D (⨆ i, U i) n) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ U hU
    cases m with
    | zero =>
      have h_eq : (⨆ i : Fin 1, U i) = U 0 := by
        apply le_antisymm
        · exact iSup_le fun i => by rw [Fin.eq_zero i]
        · exact le_iSup U 0
      rw [h_eq]
      exact hTriv_iso (hU 0)
    | succ k =>
      let W : TopologicalSpace.Opens B := ⨆ i : Fin (k + 1), U (Fin.castSucc i)
      let V : TopologicalSpace.Opens B := U (Fin.last (k + 1))
      have h_sup : (⨆ i : Fin (k + 2), U i) = W ⊔ V := by
        apply le_antisymm
        · refine iSup_le fun i => ?_
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact le_sup_right
          · exact le_trans (le_iSup (fun j : Fin (k + 1) => U (Fin.castSucc j)) j) le_sup_left
        · refine sup_le (iSup_le fun j => le_iSup U (Fin.castSucc j))
            (le_iSup U (Fin.last (k + 1)))
      have hW : ∀ n : ℤ, Function.Bijective (lerayHirschMap D W n) :=
        ih (Nat.succ_pos k) (fun j => U j.castSucc) (fun j => hU j.castSucc)
      have hV : ∀ n : ℤ, Function.Bijective (lerayHirschMap D V n) :=
        hTriv_iso (hU (Fin.last (k + 1)))
      have hWV_eq : W ⊓ V = ⨆ j : Fin (k + 1), (U (Fin.castSucc j) ⊓ V) := by
        apply le_antisymm
        · intro x ⟨hxW, hxV⟩
          dsimp only [W] at hxW
          change x ∈ (⨆ i : Fin (k + 1), U (Fin.castSucc i)) at hxW
          change x ∈ ⨆ j : Fin (k + 1), U (Fin.castSucc j) ⊓ V
          rw [TopologicalSpace.Opens.mem_iSup] at hxW ⊢
          rcases hxW with ⟨j, hj⟩
          exact ⟨j, hj, hxV⟩
        · refine iSup_le fun j => le_inf ?_ inf_le_right
          exact le_trans inf_le_left (le_iSup (fun j : Fin (k + 1) => U (Fin.castSucc j)) j)
      have hWV : ∀ n : ℤ, Function.Bijective (lerayHirschMap D (W ⊓ V) n) := by
        rw [hWV_eq]
        exact ih (Nat.succ_pos k) (fun j => U j.castSucc ⊓ V)
          (fun j => hTriv_inf (hU j.castSucc) (hU (Fin.last (k + 1))))
      rw [h_sup]
      exact lerayHirsch_union_pair D hW hV hWV

/-- **Leray-Hirsch Theorem**: over a commutative ring `R` with `H^q(F; R)` free for every `q`,
if `B` is covered by finitely many open sets `U_1, ..., U_m` (`m ≥ 1`) in a `⊓`-closed trivializing
family `Triv` on which `lerayHirschMap D` is an isomorphism, then `lerayHirschMap D ⊤ n` is an
`R`-linear isomorphism
`⨁ q : ℕ, H^{n-q}(B; R) ⊗_R H^q(F; R) ≃ₗ[R] H^n(E; R)`
for every degree `n : ℤ`. -/
noncomputable def leray_hirsch (D : CohomologyData R B) [∀ q, Module.Free R (D.HF q)]
    (Triv : TopologicalSpace.Opens B → Prop)
    (hTriv_inf : ∀ {U V}, Triv U → Triv V → Triv (U ⊓ V))
    (hTriv_iso : ∀ {U}, Triv U → ∀ n : ℤ, Function.Bijective (lerayHirschMap D U n))
    {m : ℕ} (hm : 0 < m) (U : Fin m → TopologicalSpace.Opens B)
    (hU : ∀ i, Triv (U i)) (hcover : (⨆ i, U i) = ⊤) (n : ℤ) :
    TensorCohomology D ⊤ n ≃ₗ[R] D.HE ⊤ n :=
  LinearEquiv.ofBijective (lerayHirschMap D ⊤ n) <| by
    rw [← hcover]
    exact lerayHirsch_iSup D Triv hTriv_inf hTriv_iso m hm U hU n

/-- **Leray-Hirsch Theorem over a field `k`**: every `k`-vector space `H^q(F; k)` is
automatically free, yielding the graded isomorphism `H*(B; k) ⊗_k H*(F; k) ≃ₗ[k] H*(E; k)`
with no freeness hypothesis on `H*(F; k)`. -/
noncomputable def leray_hirsch_field {k : Type*} [Field k]
    (D : CohomologyData k B)
    (Triv : TopologicalSpace.Opens B → Prop)
    (hTriv_inf : ∀ {U V}, Triv U → Triv V → Triv (U ⊓ V))
    (hTriv_iso : ∀ {U}, Triv U → ∀ n : ℤ, Function.Bijective (lerayHirschMap D U n))
    {m : ℕ} (hm : 0 < m) (U : Fin m → TopologicalSpace.Opens B)
    (hU : ∀ i, Triv (U i)) (hcover : (⨆ i, U i) = ⊤) (n : ℤ) :
    TensorCohomology D ⊤ n ≃ₗ[k] D.HE ⊤ n :=
  leray_hirsch D Triv hTriv_inf hTriv_iso hm U hU hcover n

end LerayHirschSetup

end LerayHirsch
