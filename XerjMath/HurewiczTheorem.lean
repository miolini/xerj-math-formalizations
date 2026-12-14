/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Connected.PathConnected

/-!
# Hurewicz Theorem (Degree 1)

This file formalizes the degree-1 Hurewicz theorem: for any path-connected topological space
`X` with basepoint `x₀ : X`, the Hurewicz homomorphism induces an isomorphism of abelian
groups
`Additive (Group.Abelianization (FundamentalGroup X x₀)) ≃+ H1 X`,
where `H1 X` is the first singular homology group `H₁(X; ℤ)` defined from singular 0-simplices
(points), singular 1-simplices (continuous paths `I → X`), and singular 2-simplices
(continuous maps `Δ² → X`).
-/

public section

namespace HurewiczTheorem

/-- The standard 2-simplex `Δ² ⊆ ℝ³`. -/
@[expose] def Simplex2 : Type :=
  {t : Fin 3 → ℝ // (∀ i, 0 ≤ t i) ∧ t 0 + t 1 + t 2 = 1}

instance : TopologicalSpace Simplex2 :=
  inferInstanceAs (TopologicalSpace {t : Fin 3 → ℝ // (∀ i, 0 ≤ t i) ∧ t 0 + t 1 + t 2 = 1})

@[expose] def simplexV0 : Simplex2 :=
  ⟨![1, 0, 0], by refine ⟨fun i => ?_, by norm_num⟩; fin_cases i <;> norm_num⟩

@[expose] def simplexV1 : Simplex2 :=
  ⟨![0, 1, 0], by refine ⟨fun i => ?_, by norm_num⟩; fin_cases i <;> norm_num⟩

@[expose] def simplexV2 : Simplex2 :=
  ⟨![0, 0, 1], by refine ⟨fun i => ?_, by norm_num⟩; fin_cases i <;> norm_num⟩

/-- Homomorphism `ℤ →+ M` sending `1` to `a`. -/
@[expose] def intMulHom {M : Type*} [AddCommGroup M] (a : M) : ℤ →+ M where
  toFun n := n • a
  map_zero' := zero_zsmul a
  map_add' m n := add_zsmul a m n

@[simp]
theorem intMulHom_one {M : Type*} [AddCommGroup M] (a : M) : intMulHom a 1 = a :=
  one_zsmul a

section Homology

variable (X : Type*) [TopologicalSpace X]

/-- Singular 1-simplices: continuous paths `Path x y` together with their endpoints. -/
abbrev SingularSimplex1 : Type _ :=
  Σ (x : X) (y : X), Path x y

/-- Singular 2-simplices: continuous maps `Δ² → X`. -/
abbrev SingularSimplex2 : Type _ :=
  C(Simplex2, X)

/-- Singular 0-chains `C₀(X; ℤ)`. -/
abbrev Chain0 : Type _ := X →₀ ℤ

/-- Singular 1-chains `C₁(X; ℤ)`. -/
abbrev Chain1 : Type _ := SingularSimplex1 X →₀ ℤ

/-- Singular 2-chains `C₂(X; ℤ)`. -/
abbrev Chain2 : Type _ := SingularSimplex2 X →₀ ℤ

/-- Helper: construct a `Chain1` basis element from a path `γ : Path x y`. -/
@[expose] noncomputable def chain1Single {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) : Chain1 X :=
  Finsupp.single ⟨x, y, γ⟩ 1

theorem chain1Single_congr {X : Type*} [TopologicalSpace X] {x x' y y' : X}
    {γ : Path x y} {γ' : Path x' y'} (hx : x = x') (hy : y = y')
    (h : ∀ t : unitInterval, γ t = γ' t) : chain1Single γ = chain1Single γ' := by
  subst hx; subst hy
  congr 1
  ext t
  exact h t

/-- Boundary map `∂₁ : C₁(X; ℤ) →+ C₀(X; ℤ)` sending `[γ : x ⟶ y]` to `[y] - [x]`. -/
@[expose] noncomputable def boundary1 : Chain1 X →+ Chain0 X :=
  Finsupp.liftAddHom fun ⟨x, y, _⟩ => intMulHom (Finsupp.single y (1 : ℤ) - Finsupp.single x (1 : ℤ))

@[simp]
theorem boundary1_single {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    boundary1 X (chain1Single γ) = Finsupp.single y 1 - Finsupp.single x 1 := by
  simp [boundary1, chain1Single]

/-- The 0-th face `d₀(σ)` of a singular 2-simplex `σ : Δ² → X` (edge `v₁ → v₂`). -/
@[expose] def face0 {X : Type*} [TopologicalSpace X] (σ : SingularSimplex2 X) :
    Path (σ simplexV1) (σ simplexV2) where
  toFun t := σ ⟨![0, 1 - (t : ℝ), (t : ℝ)], by
    refine ⟨fun i => ?_, by simp⟩
    fin_cases i
    · norm_num
    · exact sub_nonneg.mpr t.2.2
    · exact t.2.1⟩
  continuous_toFun := by
    refine σ.continuous.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const.sub continuous_subtypeVal
    · exact continuous_subtypeVal
  source' := by congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [simplexV1]
  target' := by congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [simplexV2]

/-- The 1-st face `d₁(σ)` of a singular 2-simplex `σ : Δ² → X` (edge `v₀ → v₂`). -/
@[expose] def face1 {X : Type*} [TopologicalSpace X] (σ : SingularSimplex2 X) :
    Path (σ simplexV0) (σ simplexV2) where
  toFun t := σ ⟨![1 - (t : ℝ), 0, (t : ℝ)], by
    refine ⟨fun i => ?_, by simp⟩
    fin_cases i
    · exact sub_nonneg.mpr t.2.2
    · norm_num
    · exact t.2.1⟩
  continuous_toFun := by
    refine σ.continuous.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.sub continuous_subtypeVal
    · exact continuous_const
    · exact continuous_subtypeVal
  source' := by congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [simplexV0]
  target' := by congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [simplexV2]

/-- The 2-nd face `d₂(σ)` of a singular 2-simplex `σ : Δ² → X` (edge `v₀ → v₁`). -/
@[expose] def face2 {X : Type*} [TopologicalSpace X] (σ : SingularSimplex2 X) :
    Path (σ simplexV0) (σ simplexV1) where
  toFun t := σ ⟨![1 - (t : ℝ), (t : ℝ), 0], by
    refine ⟨fun i => ?_, by simp⟩
    fin_cases i
    · exact sub_nonneg.mpr t.2.2
    · exact t.2.1
    · norm_num⟩
  continuous_toFun := by
    refine σ.continuous.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.sub continuous_subtypeVal
    · exact continuous_subtypeVal
    · exact continuous_const
  source' := by congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [simplexV0]
  target' := by congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [simplexV1]

/-- Boundary map `∂₂ : C₂(X; ℤ) →+ C₁(X; ℤ)` sending `σ` to `d₀(σ) - d₁(σ) + d₂(σ)`. -/
@[expose] noncomputable def boundary2 : Chain2 X →+ Chain1 X :=
  Finsupp.liftAddHom fun σ =>
    intMulHom (chain1Single (face0 σ) - chain1Single (face1 σ) + chain1Single (face2 σ))

@[simp]
theorem boundary2_single {X : Type*} [TopologicalSpace X] (σ : SingularSimplex2 X) :
    boundary2 X (Finsupp.single σ 1) =
      chain1Single (face0 σ) - chain1Single (face1 σ) + chain1Single (face2 σ) := by
  simp [boundary2]

/-- Fundamental chain complex identity `∂₁ ∘ ∂₂ = 0`. -/
theorem boundary1_comp_boundary2 : (boundary1 X).comp (boundary2 X) = 0 := by
  refine Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, Finsupp.singleAddHom_apply]
  rw [boundary2_single, map_add, map_sub, boundary1_single, boundary1_single, boundary1_single]
  abel

/-- Group of singular 1-cycles `Z₁(X; ℤ) = ker ∂₁`. -/
noncomputable abbrev Cycles1 : AddSubgroup (Chain1 X) :=
  (boundary1 X).ker

/-- Group of singular 1-boundaries `B₁(X; ℤ) = im ∂₂ ⊆ Z₁(X; ℤ)`. -/
@[expose] noncomputable def Boundaries1 : AddSubgroup (Cycles1 X) :=
  (boundary2 X).range.comap (Cycles1 X).subtype

/-- First singular homology group `H₁(X; ℤ) = Z₁(X; ℤ) / B₁(X; ℤ)`. -/
noncomputable abbrev H1 : Type _ :=
  Cycles1 X ⧸ Boundaries1 X

theorem mem_boundaries1_iff {X : Type*} [TopologicalSpace X] (z : Cycles1 X) :
    z ∈ Boundaries1 X ↔ (z : Chain1 X) ∈ (boundary2 X).range :=
  Iff.rfl

/-- Construct the homology class of a loop `γ : Path x x`. -/
@[expose] noncomputable def loopClass {X : Type*} [TopologicalSpace X] {x : X}
    (γ : Path x x) : H1 X :=
  QuotientAddGroup.mk ⟨chain1Single γ, by
    simp [Cycles1, AddMonoidHom.mem_ker, boundary1_single]⟩

end Homology

section KeyIdentities

variable {X : Type*} [TopologicalSpace X]

/-- Any constant path `Path.refl x` is a 1-boundary. -/
theorem refl_mem_boundaries (x : X) :
    chain1Single (Path.refl x) ∈ (boundary2 X).range := by
  let σ : SingularSimplex2 X := ContinuousMap.const Simplex2 x
  refine ⟨Finsupp.single σ 1, ?_⟩
  rw [boundary2_single]
  have h0 : chain1Single (face0 σ) = chain1Single (Path.refl x) :=
    chain1Single_congr rfl rfl (fun _ => rfl)
  have h1 : chain1Single (face1 σ) = chain1Single (Path.refl x) :=
    chain1Single_congr rfl rfl (fun _ => rfl)
  have h2 : chain1Single (face2 σ) = chain1Single (Path.refl x) :=
    chain1Single_congr rfl rfl (fun _ => rfl)
  rw [h0, h1, h2]
  abel

/-- For any two paths `γ₁ : Path x y` and `γ₂ : Path y z`,
`[γ₁.trans γ₂] - ([γ₁] + [γ₂]) ∈ B₁(X)`. -/
theorem trans_sub_add_mem_boundaries {x y z : X} (γ₁ : Path x y) (γ₂ : Path y z) :
    chain1Single (γ₁.trans γ₂) - (chain1Single γ₁ + chain1Single γ₂) ∈ (boundary2 X).range := by
  let σ : SingularSimplex2 X :=
    { toFun := fun t => (γ₁.trans γ₂) ⟨(t.1 1 + 2 * t.1 2) / 2, by
        have h0 := t.2.1 0
        have h1 := t.2.1 1
        have h2 := t.2.1 2
        have hsum := t.2.2
        constructor <;> linarith⟩
      continuous_toFun := by
        refine (γ₁.trans γ₂).continuous.comp (Continuous.subtype_mk ?_ _)
        exact ((continuous_apply 1).comp continuous_subtypeVal |>.add
          (continuous_const.mul ((continuous_apply 2).comp continuous_subtypeVal))).div_const 2 }
  have hv0 : σ simplexV0 = x := by
    change (γ₁.trans γ₂) ⟨(![1, 0, 0] 1 + 2 * ![1, 0, 0] 2) / 2, _⟩ = x
    have h0 : (⟨(![1, 0, 0] 1 + 2 * ![1, 0, 0] 2) / 2, by norm_num⟩ : unitInterval) = 0 :=
      Subtype.ext (by norm_num)
    rw [h0]
    exact (γ₁.trans γ₂).source
  have hv1 : σ simplexV1 = y := by
    change (γ₁.trans γ₂) ⟨(![0, 1, 0] 1 + 2 * ![0, 1, 0] 2) / 2, _⟩ = y
    have h_half : (⟨(![0, 1, 0] 1 + 2 * ![0, 1, 0] 2) / 2, by norm_num⟩ : unitInterval) =
        ⟨1 / 2, by norm_num⟩ := Subtype.ext (by norm_num)
    rw [h_half, Path.trans_apply]
    simp
  have hv2 : σ simplexV2 = z := by
    change (γ₁.trans γ₂) ⟨(![0, 0, 1] 1 + 2 * ![0, 0, 1] 2) / 2, _⟩ = z
    have h_one : (⟨(![0, 0, 1] 1 + 2 * ![0, 0, 1] 2) / 2, by norm_num⟩ : unitInterval) = 1 :=
      Subtype.ext (by norm_num)
    rw [h_one]
    exact (γ₁.trans γ₂).target
  have h0 : chain1Single (face0 σ) = chain1Single γ₂ := by
    refine chain1Single_congr hv1 hv2 fun t => ?_
    simp only [face0, σ, ContinuousMap.coe_mk, Path.coe_mk_mk]
    have h_val_eq : (![0, 1 - (t : ℝ), (t : ℝ)] 1 + 2 * ![0, 1 - (t : ℝ), (t : ℝ)] 2) / 2 =
        (1 + (t : ℝ)) / 2 := by simp; ring
    have h_val : (⟨(![0, 1 - (t : ℝ), (t : ℝ)] 1 + 2 * ![0, 1 - (t : ℝ), (t : ℝ)] 2) / 2, by
        have h0 : 0 ≤ (t : ℝ) := t.2.1
        have h1 : (t : ℝ) ≤ 1 := t.2.2
        simp; constructor <;> linarith⟩ : unitInterval) =
        ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩ :=
      Subtype.ext h_val_eq
    rw [h_val, Path.trans_apply]
    by_cases hle : (1 + (t : ℝ)) / 2 ≤ 1 / 2
    · have ht0 : (t : ℝ) = 0 := by linarith [t.2.1]
      have ht_eq : t = 0 := Subtype.ext (by simp [ht0])
      subst ht_eq
      simp
    · have h_eq : (⟨2 * ((1 + (t : ℝ)) / 2) - 1, by
          constructor <;> linarith [t.2.1, t.2.2]⟩ : unitInterval) = t := Subtype.ext (by linarith)
      simp only [hle, ↓reduceDIte, h_eq]
  have h1 : chain1Single (face1 σ) = chain1Single (γ₁.trans γ₂) := by
    refine chain1Single_congr hv0 hv2 fun t => ?_
    simp only [face1, σ, ContinuousMap.coe_mk, Path.coe_mk_mk]
    congr 1; apply Subtype.ext; simp
  have h2 : chain1Single (face2 σ) = chain1Single γ₁ := by
    refine chain1Single_congr hv0 hv1 fun t => ?_
    simp only [face2, σ, ContinuousMap.coe_mk, Path.coe_mk_mk]
    have h_val_eq : (![1 - (t : ℝ), (t : ℝ), 0] 1 + 2 * ![1 - (t : ℝ), (t : ℝ), 0] 2) / 2 =
        (t : ℝ) / 2 := by simp
    have h_val : (⟨(![1 - (t : ℝ), (t : ℝ), 0] 1 + 2 * ![1 - (t : ℝ), (t : ℝ), 0] 2) / 2, by
        have h0 : 0 ≤ (t : ℝ) := t.2.1
        have h1 : (t : ℝ) ≤ 1 := t.2.2
        simp; constructor <;> linarith⟩ : unitInterval) =
        ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩ :=
      Subtype.ext h_val_eq
    rw [h_val, Path.trans_apply]
    have hle : (t : ℝ) / 2 ≤ 1 / 2 := by linarith [t.2.2]
    have h_eq : (⟨2 * ((t : ℝ) / 2), by constructor <;> linarith [t.2.1, t.2.2]⟩ : unitInterval) = t :=
      Subtype.ext (by ring)
    simp only [hle, ↓reduceDIte, h_eq]
  refine ⟨-(Finsupp.single σ 1), ?_⟩
  rw [map_neg, boundary2_single, h0, h1, h2]
  abel

/-- Homotopic paths rel endpoints are homologous modulo 1-boundaries. -/
theorem homotopic_sub_mem_boundaries {x y : X} {γ₁ γ₂ : Path x y}
    (h : γ₁.Homotopic γ₂) :
    chain1Single γ₁ - chain1Single γ₂ ∈ (boundary2 X).range := by
  obtain ⟨F⟩ := h
  let σ₁ : SingularSimplex2 X :=
    { toFun := fun t => F (⟨t.1 2, t.2.1 2, by linarith [t.2.1 0, t.2.1 1, t.2.2]⟩,
        ⟨t.1 1 + t.1 2, by linarith [t.2.1 1, t.2.1 2], by linarith [t.2.1 0, t.2.2]⟩)
      continuous_toFun := by
        refine F.continuous.comp (Continuous.prodMk ?_ ?_)
        · exact Continuous.subtype_mk ((continuous_apply 2).comp continuous_subtypeVal) _
        · exact Continuous.subtype_mk (((continuous_apply 1).comp continuous_subtypeVal).add
            ((continuous_apply 2).comp continuous_subtypeVal)) _ }
  let σ₂ : SingularSimplex2 X :=
    { toFun := fun t => F (⟨t.1 1 + t.1 2, by linarith [t.2.1 1, t.2.1 2],
          by linarith [t.2.1 0, t.2.2]⟩,
        ⟨t.1 2, t.2.1 2, by linarith [t.2.1 0, t.2.1 1, t.2.2]⟩)
      continuous_toFun := by
        refine F.continuous.comp (Continuous.prodMk ?_ ?_)
        · exact Continuous.subtype_mk (((continuous_apply 1).comp continuous_subtypeVal).add
            ((continuous_apply 2).comp continuous_subtypeVal)) _
        · exact Continuous.subtype_mk ((continuous_apply 2).comp continuous_subtypeVal) _ }
  let δ : Path x y :=
    { toFun := fun t => F (t, t)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_id)
      source' := F.prop' 0 (0 : unitInterval) (by simp) |>.trans (by simp)
      target' := F.prop' 1 (1 : unitInterval) (by simp) |>.trans (by simp) }
  have h1_v0 : σ₁ simplexV0 = x := by
    have := F.prop' 0 (0 : unitInterval) (by simp)
    simp [σ₁, simplexV0]
  have h1_v1 : σ₁ simplexV1 = y := by
    have := F.prop' 0 (1 : unitInterval) (by simp)
    simp [σ₁, simplexV1]
  have h1_v2 : σ₁ simplexV2 = y := by
    have := F.prop' 1 (1 : unitInterval) (by simp)
    simp [σ₁, simplexV2]
  have h2_v0 : σ₂ simplexV0 = x := by
    have := F.prop' 0 (0 : unitInterval) (by simp)
    simp [σ₂, simplexV0]
  have h2_v1 : σ₂ simplexV1 = x := by
    have := F.prop' 1 (0 : unitInterval) (by simp)
    simp [σ₂, simplexV1]
  have h2_v2 : σ₂ simplexV2 = y := by
    have := F.prop' 1 (1 : unitInterval) (by simp)
    simp [σ₂, simplexV2]
  have h_10 : chain1Single (face0 σ₁) = chain1Single (Path.refl y) := by
    refine chain1Single_congr h1_v1 h1_v2 fun t => ?_
    simp only [face0, σ₁, ContinuousMap.coe_mk, Path.coe_mk_mk, Path.refl_apply]
    have h_eq1 : (⟨![0, 1 - (t : ℝ), (t : ℝ)] 2, by simp⟩ : unitInterval) = t :=
      Subtype.ext (by simp)
    have h_eq2 : (⟨![0, 1 - (t : ℝ), (t : ℝ)] 1 + ![0, 1 - (t : ℝ), (t : ℝ)] 2, by simp⟩ : unitInterval) = 1 :=
      Subtype.ext (by simp)
    rw [h_eq1, h_eq2]
    exact (F.prop' t (1 : unitInterval) (by simp)).trans γ₁.target
  have h_11 : chain1Single (face1 σ₁) = chain1Single δ := by
    refine chain1Single_congr h1_v0 h1_v2 fun t => ?_
    simp only [face1, σ₁, δ, ContinuousMap.coe_mk, Path.coe_mk_mk]
    congr 1; apply Prod.ext <;> apply Subtype.ext <;> simp
  have h_12 : chain1Single (face2 σ₁) = chain1Single γ₁ := by
    refine chain1Single_congr h1_v0 h1_v1 fun t => ?_
    simp only [face2, σ₁, ContinuousMap.coe_mk, Path.coe_mk_mk]
    have h_eq1 : (⟨![1 - (t : ℝ), (t : ℝ), 0] 2, by simp⟩ : unitInterval) = 0 :=
      Subtype.ext (by simp)
    have h_eq2 : (⟨![1 - (t : ℝ), (t : ℝ), 0] 1 + ![1 - (t : ℝ), (t : ℝ), 0] 2,
        by simp⟩ : unitInterval) = t := Subtype.ext (by simp)
    rw [h_eq1, h_eq2]
    exact F.apply_zero t
  have h_20 : chain1Single (face0 σ₂) = chain1Single γ₂ := by
    refine chain1Single_congr h2_v1 h2_v2 fun t => ?_
    simp only [face0, σ₂, ContinuousMap.coe_mk, Path.coe_mk_mk]
    have h_eq1 : (⟨![0, 1 - (t : ℝ), (t : ℝ)] 1 + ![0, 1 - (t : ℝ), (t : ℝ)] 2, by simp⟩ : unitInterval) = 1 :=
      Subtype.ext (by simp)
    have h_eq2 : (⟨![0, 1 - (t : ℝ), (t : ℝ)] 2, by simp⟩ : unitInterval) = t :=
      Subtype.ext (by simp)
    rw [h_eq1, h_eq2]
    exact F.apply_one t
  have h_21 : chain1Single (face1 σ₂) = chain1Single δ := by
    refine chain1Single_congr h2_v0 h2_v2 fun t => ?_
    simp only [face1, σ₂, δ, ContinuousMap.coe_mk, Path.coe_mk_mk]
    congr 1; apply Prod.ext <;> apply Subtype.ext <;> simp
  have h_22 : chain1Single (face2 σ₂) = chain1Single (Path.refl x) := by
    refine chain1Single_congr h2_v0 h2_v1 fun t => ?_
    simp only [face2, σ₂, ContinuousMap.coe_mk, Path.coe_mk_mk, Path.refl_apply]
    have h_eq1 : (⟨![1 - (t : ℝ), (t : ℝ), 0] 1 + ![1 - (t : ℝ), (t : ℝ), 0] 2,
        by simp⟩ : unitInterval) = t := Subtype.ext (by simp)
    have h_eq2 : (⟨![1 - (t : ℝ), (t : ℝ), 0] 2, by simp⟩ : unitInterval) = 0 :=
      Subtype.ext (by simp)
    rw [h_eq1, h_eq2]
    exact (F.prop' t (0 : unitInterval) (by simp)).trans γ₁.source
  obtain ⟨cy, hcy⟩ := refl_mem_boundaries y
  obtain ⟨cx, hcx⟩ := refl_mem_boundaries x
  refine ⟨Finsupp.single σ₁ 1 - Finsupp.single σ₂ 1 - cy + cx, ?_⟩
  simp only [map_add, map_sub, boundary2_single, h_10, h_11, h_12, h_20, h_21, h_22, hcy, hcx]
  abel

/-- Every `2`-simplex boundary `d₂(σ).trans d₀(σ)` is homotopic rel endpoints to `d₁(σ)`
via straight-line homotopy in the convex simplex `Δ²`. -/
theorem face2_trans_face0_homotopic_face1 (σ : SingularSimplex2 X) :
    ((face2 σ).trans (face0 σ)).Homotopic (face1 σ) := by
  let e20 : Path simplexV0 simplexV2 :=
    (face2 (ContinuousMap.id Simplex2)).trans (face0 (ContinuousMap.id Simplex2))
  let e1 : Path simplexV0 simplexV2 := face1 (ContinuousMap.id Simplex2)
  refine ⟨{
    toFun := fun p => σ ⟨fun i => (1 - (p.1 : ℝ)) * (e20 p.2).1 i + (p.1 : ℝ) * (e1 p.2).1 i, by
      refine ⟨fun i => ?_, ?_⟩
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) ((e20 p.2).2.1 i))
          (mul_nonneg p.1.2.1 ((e1 p.2).2.1 i))
      · have hsum1 := (e20 p.2).2.2
        have hsum2 := (e1 p.2).2.2
        calc ((1 - (p.1 : ℝ)) * (e20 p.2).1 0 + (p.1 : ℝ) * (e1 p.2).1 0) +
              ((1 - (p.1 : ℝ)) * (e20 p.2).1 1 + (p.1 : ℝ) * (e1 p.2).1 1) +
              ((1 - (p.1 : ℝ)) * (e20 p.2).1 2 + (p.1 : ℝ) * (e1 p.2).1 2)
            = (1 - (p.1 : ℝ)) * ((e20 p.2).1 0 + (e20 p.2).1 1 + (e20 p.2).1 2) +
              (p.1 : ℝ) * ((e1 p.2).1 0 + (e1 p.2).1 1 + (e1 p.2).1 2) := by ring
          _ = 1 := by rw [hsum1, hsum2]; ring⟩
    continuous_toFun := by
      refine σ.continuous.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
      exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
        ((continuous_apply i).comp (continuous_subtypeVal.comp (e20.continuous.comp continuous_snd)))).add
        ((continuous_subtypeVal.comp continuous_fst).mul
        ((continuous_apply i).comp (continuous_subtypeVal.comp (e1.continuous.comp continuous_snd))))
    map_zero_left := fun t => by
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      change σ ⟨fun i => (e20 t).1 i, _⟩ = ((face2 σ).trans (face0 σ)) t
      rw [Path.trans_apply]
      split_ifs with ht
      · exact congrArg σ (Subtype.ext (funext fun i => by
          dsimp only [e20]; erw [Path.trans_apply]; rw [dite_eq_left ht]; fin_cases i <;> rfl))
      · exact congrArg σ (Subtype.ext (funext fun i => by
          dsimp only [e20]; erw [Path.trans_apply]; simp only [dite_eq_right (fun h => absurd h ht)]; fin_cases i <;> rfl))
    map_one_left := fun t => by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      change σ ⟨fun i => (e1 t).1 i, _⟩ = (face1 σ) t
      exact congrArg σ (Subtype.ext (funext fun i => by dsimp only [e1]; fin_cases i <;> rfl))
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · change σ ⟨fun i => (1 - (s : ℝ)) * (e20 0).1 i + (s : ℝ) * (e1 0).1 i, _⟩ =
          ((face2 σ).trans (face0 σ)) 0
        rw [((face2 σ).trans (face0 σ)).source]
        exact congrArg σ (Subtype.ext (funext fun i => by
          have h0a : (e20 0).1 i = simplexV0.1 i := congrArg (fun x => x.1 i) e20.source
          have h0b : (e1 0).1 i = simplexV0.1 i := congrArg (fun x => x.1 i) e1.source
          dsimp only; rw [h0a, h0b]; ring))
      · change σ ⟨fun i => (1 - (s : ℝ)) * (e20 1).1 i + (s : ℝ) * (e1 1).1 i, _⟩ =
          ((face2 σ).trans (face0 σ)) 1
        rw [((face2 σ).trans (face0 σ)).target]
        exact congrArg σ (Subtype.ext (funext fun i => by
          have h1a : (e20 1).1 i = simplexV2.1 i := congrArg (fun x => x.1 i) e20.target
          have h1b : (e1 1).1 i = simplexV2.1 i := congrArg (fun x => x.1 i) e1.target
          dsimp only; rw [h1a, h1b]; ring)) }⟩

end KeyIdentities

section Hurewicz

variable {X : Type*} [TopologicalSpace X]

/-- The Hurewicz homomorphism `π₁(X, x₀) →* Multiplicative (H₁(X; ℤ))`. -/
@[expose] noncomputable def hurewiczHom (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative (H1 X) where
  toFun g := Multiplicative.ofAdd <|
    Quotient.liftOn (FundamentalGroup.toPath g) (fun γ => loopClass γ) (fun γ₁ γ₂ h => by
      rw [loopClass, loopClass, QuotientAddGroup.eq, mem_boundaries1_iff]
      have hh := (boundary2 X).range.neg_mem (homotopic_sub_mem_boundaries h)
      change -(chain1Single γ₁) + chain1Single γ₂ ∈ (boundary2 X).range
      convert hh using 1
      abel)
  map_one' := by
    change Multiplicative.ofAdd (loopClass (Path.refl x₀)) = 1
    rw [← ofAdd_zero]
    congr 1
    rw [loopClass, QuotientAddGroup.eq_zero_iff, mem_boundaries1_iff]
    exact refl_mem_boundaries x₀
  map_mul' g₁ g₂ := by
    rcases Quotient.exists_rep (FundamentalGroup.toPath g₁) with ⟨γ₁, hγ₁⟩
    rcases Quotient.exists_rep (FundamentalGroup.toPath g₂) with ⟨γ₂, hγ₂⟩
    have hmul : FundamentalGroup.toPath (g₁ * g₂) = Path.Homotopic.Quotient.mk (γ₂.trans γ₁) := by
      change CategoryTheory.CategoryStruct.comp g₂.toArrow g₁.toArrow =
        Path.Homotopic.Quotient.mk (γ₂.trans γ₁)
      have h1 : g₁.toArrow = Path.Homotopic.Quotient.mk γ₁ := hγ₁.symm
      have h2 : g₂.toArrow = Path.Homotopic.Quotient.mk γ₂ := hγ₂.symm
      rw [h1, h2]
      rfl
    rw [hmul, ← hγ₁, ← hγ₂]
    change Multiplicative.ofAdd (loopClass (γ₂.trans γ₁)) =
      Multiplicative.ofAdd (loopClass γ₁) * Multiplicative.ofAdd (loopClass γ₂)
    rw [← ofAdd_add]
    congr 1
    rw [loopClass, loopClass, loopClass, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq,
      mem_boundaries1_iff]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    have h_diff := trans_sub_add_mem_boundaries γ₂ γ₁
    have h_neg := (boundary2 X).range.neg_mem h_diff
    convert h_neg using 1
    abel

/-- The Hurewicz homomorphism factored through the abelianization of `π₁(X, x₀)`. -/
@[expose] noncomputable def hurewiczAbelianization (x₀ : X) :
    Additive (Group.Abelianization (FundamentalGroup X x₀)) →+ H1 X :=
  AddMonoidHom.mk'
    (fun a => Multiplicative.toAdd (Group.Abelianization.lift (hurewiczHom x₀) a.toMul))
    (fun a b => by
      change Multiplicative.toAdd (Group.Abelianization.lift (hurewiczHom x₀) (a.toMul * b.toMul)) =
        Multiplicative.toAdd (Group.Abelianization.lift (hurewiczHom x₀) a.toMul) +
        Multiplicative.toAdd (Group.Abelianization.lift (hurewiczHom x₀) b.toMul)
      rw [map_mul, toAdd_mul])

@[simp]
theorem hurewiczAbelianization_of (x₀ : X) (γ : Path x₀ x₀) :
    hurewiczAbelianization x₀ (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = loopClass γ := by
  simp [hurewiczAbelianization, hurewiczHom]
  rfl

section Inverse

open scoped Classical

variable [PathConnectedSpace X]

@[expose] noncomputable def basePath (x₀ x : X) : Path x₀ x :=
  if h : x = x₀ then h ▸ Path.refl x₀ else PathConnectedSpace.somePath x₀ x

@[simp]
theorem basePath_self (x₀ : X) : basePath x₀ x₀ = Path.refl x₀ := by
  simp [basePath]

/-- Close a path `γ : Path x y` into a loop at `x₀` using `basePath x₀`. -/
@[expose] noncomputable def closeLoop (x₀ : X) {x y : X} (γ : Path x y) : Path x₀ x₀ :=
  ((basePath x₀ x).trans γ).trans (basePath x₀ y).symm

theorem closeLoop_homotopic_of_homotopic (x₀ : X) {x y : X} {γ₁ γ₂ : Path x y}
    (h : γ₁.Homotopic γ₂) :
    (closeLoop x₀ γ₁).Homotopic (closeLoop x₀ γ₂) :=
  ((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _)

theorem closeLoop_trans_homotopic (x₀ : X) {x y z : X} (γ₁ : Path x y) (γ₂ : Path y z) :
    (closeLoop x₀ (γ₁.trans γ₂)).Homotopic ((closeLoop x₀ γ₁).trans (closeLoop x₀ γ₂)) := by
  have h1 : (((basePath x₀ x).trans (γ₁.trans γ₂)).trans (basePath x₀ z).symm).Homotopic
      (((((basePath x₀ x).trans γ₁).trans (basePath x₀ y).symm).trans
        ((basePath x₀ y).trans γ₂)).trans (basePath x₀ z).symm) := by
    refine Path.Homotopic.hcomp ?_ (Path.Homotopic.refl _)
    have ha := (Path.Homotopic.trans_assoc (basePath x₀ x) γ₁
      ((basePath x₀ y).symm.trans ((basePath x₀ y).trans γ₂))).symm
    have hb : ((basePath x₀ y).symm.trans ((basePath x₀ y).trans γ₂)).Homotopic γ₂ := by
      have hc := (Path.Homotopic.trans_assoc (basePath x₀ y).symm (basePath x₀ y) γ₂).symm
      have hd := (Path.Homotopic.symm_trans (basePath x₀ y)).hcomp (Path.Homotopic.refl γ₂)
      exact hc.trans (hd.trans (Path.Homotopic.refl_trans γ₂))
    have he := ((Path.Homotopic.refl (basePath x₀ x)).hcomp
      ((Path.Homotopic.refl γ₁).hcomp hb)).symm
    have hf := (Path.Homotopic.trans_assoc ((basePath x₀ x).trans γ₁) (basePath x₀ y).symm
      ((basePath x₀ y).trans γ₂))
    exact (((Path.Homotopic.refl (basePath x₀ x)).hcomp
      ((Path.Homotopic.refl γ₁).hcomp hb.symm)).trans
      (ha.trans hf.symm))
  exact h1.trans (Path.Homotopic.trans_assoc _ _ _)

/-- Map on `Chain1 X` sending `[γ : x ⟶ y]` to `[closeLoop x₀ γ]` in `Abelianization (π₁(X, x₀))`. -/
@[expose] noncomputable def invChain1 (x₀ : X) :
    Chain1 X →+ Additive (Group.Abelianization (FundamentalGroup X x₀)) :=
  Finsupp.liftAddHom fun ⟨_, _, γ⟩ =>
    intMulHom (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (closeLoop x₀ γ)))))

@[simp]
theorem invChain1_single (x₀ : X) {x y : X} (γ : Path x y) :
    invChain1 x₀ (chain1Single γ) =
      Additive.ofMul (Group.Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (closeLoop x₀ γ)))) := by
  simp [invChain1, chain1Single]

theorem invChain1_comp_boundary2 (x₀ : X) :
    (invChain1 x₀).comp (boundary2 X) = 0 := by
  refine Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, Finsupp.singleAddHom_apply]
  rw [boundary2_single, map_add, map_sub, invChain1_single, invChain1_single, invChain1_single]
  have h_hom : (closeLoop x₀ ((face2 σ).trans (face0 σ))).Homotopic (closeLoop x₀ (face1 σ)) :=
    closeLoop_homotopic_of_homotopic x₀ (face2_trans_face0_homotopic_face1 σ)
  have h_trans := closeLoop_trans_homotopic x₀ (face2 σ) (face0 σ)
  have h_eq : Path.Homotopic.Quotient.mk (closeLoop x₀ (face1 σ)) =
      Path.Homotopic.Quotient.mk ((closeLoop x₀ (face2 σ)).trans (closeLoop x₀ (face0 σ))) :=
    Quotient.sound (h_hom.symm.trans h_trans)
  have h_mul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (closeLoop x₀ (face1 σ))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (closeLoop x₀ (face0 σ))) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (closeLoop x₀ (face2 σ))) := by
    rw [h_eq]
    rfl
  rw [h_mul, map_mul, ofMul_mul]
  abel

/-- The inverse homomorphism `H₁(X; ℤ) →+ Additive (Abelianization (π₁(X, x₀)))`. -/
@[expose] noncomputable def hurewiczInv (x₀ : X) :
    H1 X →+ Additive (Group.Abelianization (FundamentalGroup X x₀)) :=
  QuotientAddGroup.lift (Boundaries1 X) ((invChain1 x₀).comp (Cycles1 X).subtype) (by
    intro z hz
    rw [mem_boundaries1_iff] at hz
    obtain ⟨c, hc⟩ := hz
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
    rw [← hc]
    exact DFunLike.congr_fun (invChain1_comp_boundary2 x₀) c)

/-- **Hurewicz Theorem (Degree 1)**:
For any path-connected topological space `X` with basepoint `x₀ : X`, the Hurewicz
homomorphism induces an isomorphism of abelian groups
`Additive (Group.Abelianization (FundamentalGroup X x₀)) ≃+ H1 X`. -/
@[expose] noncomputable def hurewicz_theorem (x₀ : X) :
    Additive (Group.Abelianization (FundamentalGroup X x₀)) ≃+ H1 X where
  toFun := hurewiczAbelianization x₀
  invFun := hurewiczInv x₀
  map_add' := map_add _
  left_inv a := by
    induction a using Additive.rec with
    | ofMul g =>
      obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
      rcases Quotient.exists_rep (FundamentalGroup.toPath f) with ⟨γ, hγ⟩
      have hq : FundamentalGroup.toPath f = Path.Homotopic.Quotient.mk γ := hγ.symm
      have hf : f = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
        rw [← hq]
      have h_of : (QuotientGroup.mk f : Group.Abelianization (FundamentalGroup X x₀)) =
          Group.Abelianization.of f := rfl
      rw [h_of, hf, hurewiczAbelianization_of]
      change QuotientAddGroup.lift (Boundaries1 X) ((invChain1 x₀).comp (Cycles1 X).subtype) _
        (QuotientAddGroup.mk ⟨chain1Single γ, _⟩) = _
      rw [QuotientAddGroup.lift_mk]
      simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, invChain1_single]
      have h_hom : (closeLoop x₀ γ).Homotopic γ := by
        rw [closeLoop, basePath_self]
        exact ((Path.Homotopic.refl_trans γ).hcomp (Path.Homotopic.refl _)).trans
          (by simpa using Path.Homotopic.trans_refl γ)
      have hq' : Path.Homotopic.Quotient.mk (closeLoop x₀ γ) = Path.Homotopic.Quotient.mk γ :=
        Quotient.sound h_hom
      rw [hq']
  right_inv z := by
    induction z using QuotientAddGroup.induction_on with
    | H z =>
      change hurewiczAbelianization x₀ (invChain1 x₀ z.1) = QuotientAddGroup.mk z
      let φ : Chain1 X →+ Cycles1 X :=
        Finsupp.liftAddHom fun ⟨_, _, γ⟩ =>
          intMulHom ⟨chain1Single (closeLoop x₀ γ), by simp [Cycles1, boundary1_single]⟩
      have h_left : ∀ c : Chain1 X,
          hurewiczAbelianization x₀ (invChain1 x₀ c) = QuotientAddGroup.mk (φ c) := by
        intro c
        refine Finsupp.induction c (by simp) (fun s a c' _ _ ih => ?_)
        rcases s with ⟨x, y, γ⟩
        have h_single : ∀ b : ℤ, hurewiczAbelianization x₀ (invChain1 x₀ (Finsupp.single ⟨x, y, γ⟩ b)) =
            QuotientAddGroup.mk (φ (Finsupp.single ⟨x, y, γ⟩ b)) := by
          intro b
          have h_smul : (Finsupp.single (⟨x, y, γ⟩ : SingularSimplex1 X) b : Chain1 X) =
              b • Finsupp.single ⟨x, y, γ⟩ (1 : ℤ) := by
            ext s'; simp
          rw [h_smul, map_zsmul, map_zsmul, map_zsmul, QuotientAddGroup.mk_zsmul]
          congr 1
          change hurewiczAbelianization x₀ (invChain1 x₀ (chain1Single γ)) =
            QuotientAddGroup.mk (φ (Finsupp.single ⟨x, y, γ⟩ 1))
          rw [invChain1_single, hurewiczAbelianization_of, Finsupp.liftAddHom_apply_single,
            intMulHom_one]
          rfl
        rw [map_add, map_add, h_single a, ih, ← QuotientAddGroup.mk_add, ← map_add]
      rw [h_left z.1, QuotientAddGroup.eq, mem_boundaries1_iff]
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
      let ψ : Chain1 X →+ Chain1 X :=
        Finsupp.liftAddHom fun ⟨x, y, γ⟩ =>
          intMulHom (chain1Single (closeLoop x₀ γ) - chain1Single γ +
            chain1Single (basePath x₀ y) - chain1Single (basePath x₀ x))
      have h_ψ_mem : ∀ c : Chain1 X, ψ c ∈ (boundary2 X).range := by
        intro c
        refine Finsupp.induction c (by simp) (fun s a c' _ _ ih => ?_)
        rcases s with ⟨x, y, γ⟩
        have h_single : ψ (Finsupp.single ⟨x, y, γ⟩ a) ∈ (boundary2 X).range := by
          have h_smul : (Finsupp.single (⟨x, y, γ⟩ : SingularSimplex1 X) a : Chain1 X) =
              a • Finsupp.single ⟨x, y, γ⟩ (1 : ℤ) := by
            ext s'; simp
          rw [h_smul, map_zsmul]
          refine (boundary2 X).range.zsmul_mem ?_ a
          simp only [ψ, Finsupp.liftAddHom_apply_single, intMulHom_one]
          have h1 := trans_sub_add_mem_boundaries ((basePath x₀ x).trans γ) (basePath x₀ y).symm
          have h2 := trans_sub_add_mem_boundaries (basePath x₀ x) γ
          have h3 := trans_sub_add_mem_boundaries (basePath x₀ y) (basePath x₀ y).symm
          have h4 := homotopic_sub_mem_boundaries (Path.Homotopic.trans_symm (basePath x₀ y))
          have h5 := refl_mem_boundaries x₀
          have h_sum := (boundary2 X).range.add_mem h1
            ((boundary2 X).range.add_mem h2 ((boundary2 X).range.sub_mem
              ((boundary2 X).range.add_mem h4 h5) h3))
          convert h_sum using 1
          dsimp only [closeLoop]
          abel
        rw [map_add]
        exact (boundary2 X).range.add_mem h_single ih
      have h_diff_eq : (-(φ z.1 : Chain1 X) + z.1) = -(ψ z.1) := by
        have h_b1 : (Finsupp.liftAddHom (fun v : X => intMulHom (chain1Single (basePath x₀ v))))
            (boundary1 X z.1) = 0 := by
          have hz0 : boundary1 X z.1 = 0 := z.2
          rw [hz0, map_zero]
        have h_comp : (Finsupp.liftAddHom (fun v : X => intMulHom (chain1Single (basePath x₀ v)))).comp
            (boundary1 X) =
            Finsupp.liftAddHom fun ⟨x, y, _⟩ =>
              intMulHom (chain1Single (basePath x₀ y) - chain1Single (basePath x₀ x)) := by
          refine Finsupp.addHom_ext' fun ⟨x, y, γ⟩ => AddMonoidHom.ext_int ?_
          simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply,
            Finsupp.liftAddHom_apply_single, intMulHom_one, boundary1, map_sub]
        have h_zero : (Finsupp.liftAddHom fun ⟨x, y, _⟩ =>
            intMulHom (chain1Single (basePath x₀ y) - chain1Single (basePath x₀ x))) z.1 = 0 := by
          rw [← h_comp, AddMonoidHom.comp_apply, h_b1]
        have h_phi : (φ z.1 : Chain1 X) =
            (Finsupp.liftAddHom fun ⟨_, _, γ⟩ => intMulHom (chain1Single (closeLoop x₀ γ))) z.1 := by
          have h_hom : ((Cycles1 X).subtype.comp φ) =
              Finsupp.liftAddHom fun ⟨_, _, γ⟩ => intMulHom (chain1Single (closeLoop x₀ γ)) := by
            refine Finsupp.addHom_ext' fun ⟨x, y, γ⟩ => AddMonoidHom.ext_int ?_
            simp [φ]
          exact DFunLike.congr_fun h_hom z.1
        rw [h_phi]
        have h_id : (Finsupp.liftAddHom fun ⟨x, y, γ⟩ => intMulHom (chain1Single γ)) z.1 = z.1 := by
          have h_hom : (Finsupp.liftAddHom fun ⟨x, y, γ⟩ => intMulHom (chain1Single γ)) =
              AddMonoidHom.id (Chain1 X) := by
            refine Finsupp.addHom_ext' fun ⟨x, y, γ⟩ => AddMonoidHom.ext_int ?_
            simp [chain1Single]
          exact DFunLike.congr_fun h_hom z.1
        have h_psi_eq : ψ z.1 =
            (Finsupp.liftAddHom fun ⟨_, _, γ⟩ => intMulHom (chain1Single (closeLoop x₀ γ))) z.1 -
            (Finsupp.liftAddHom fun ⟨x, y, γ⟩ => intMulHom (chain1Single γ)) z.1 +
            (Finsupp.liftAddHom fun ⟨x, y, _⟩ =>
              intMulHom (chain1Single (basePath x₀ y) - chain1Single (basePath x₀ x))) z.1 := by
          have h_hom : ψ =
              (Finsupp.liftAddHom fun ⟨_, _, γ⟩ => intMulHom (chain1Single (closeLoop x₀ γ))) -
              (Finsupp.liftAddHom fun ⟨x, y, γ⟩ => intMulHom (chain1Single γ)) +
              (Finsupp.liftAddHom fun ⟨x, y, _⟩ =>
                intMulHom (chain1Single (basePath x₀ y) - chain1Single (basePath x₀ x))) := by
            refine Finsupp.addHom_ext' fun ⟨x, y, γ⟩ => AddMonoidHom.ext_int ?_
            simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply,
              AddMonoidHom.add_apply, AddMonoidHom.sub_apply, ψ,
              Finsupp.liftAddHom_apply_single, intMulHom_one]
            abel
          exact DFunLike.congr_fun h_hom z.1
        rw [h_psi_eq, h_id, h_zero, add_zero]
        abel
      rw [h_diff_eq]
      exact (boundary2 X).range.neg_mem (h_ψ_mem z.1)

end Inverse

end Hurewicz

end HurewiczTheorem
