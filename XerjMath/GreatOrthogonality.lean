module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Great Orthogonality Theorem (Schur Orthogonality Relations)

This file formalizes the **Great Orthogonality Theorem** (Schur's orthogonality relations) for
irreducible complex matrix representations of a finite group `G`.

Given a finite group `G` (`[Fintype G]`) and irreducible matrix representations
`ρ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ` and `σ : G →* (Matrix (Fin d₂) (Fin d₂) ℂ)ˣ`:
1. `great_orthogonality_distinct`: if `ρ` and `σ` are non-isomorphic, then for all indices
   `i j : Fin d₁` and `k l : Fin d₂`,
   `∑ g : G, (ρ g : Matrix _ _ ℂ) i j * (σ g⁻¹ : Matrix _ _ ℂ) k l = 0`.
2. `great_orthogonality_same`: for a single irreducible `ρ` of dimension `d`,
   `∑ g : G, (ρ g : Matrix _ _ ℂ) i j * (ρ g⁻¹ : Matrix _ _ ℂ) k l = ((Fintype.card G : ℂ) / d) * (if i = l ∧ j = k then 1 else 0)`.
3. `great_orthogonality_unitary`: if `ρ g` is unitary (`(ρ g⁻¹ : Matrix _ _ ℂ) = (ρ g : Matrix _ _ ℂ)ᴴ`), then
   `∑ g : G, (ρ g : Matrix _ _ ℂ) i j * star ((ρ g : Matrix _ _ ℂ) l k) = ((Fintype.card G : ℂ) / d) * (if i = l ∧ j = k then 1 else 0)`.
4. `character_orthogonality_distinct` and `character_orthogonality_same`: character orthogonality
   corollaries for `Matrix.trace`.
-/

@[expose] public section

namespace GreatOrthogonality

open Matrix

/-- A matrix representation `ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ` is irreducible if `0 < d`
and the only `ρ`-invariant subspaces of `Fin d → ℂ` are `⊥` and `⊤`. -/
def IsIrreducible {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) : Prop :=
  0 < d ∧ ∀ W : Submodule ℂ (Fin d → ℂ),
    (∀ g : G, ∀ v ∈ W, (ρ g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Two matrix representations `ρ` and `σ` are isomorphic if there is an invertible matrix
intertwiner between them. -/
def AreIsomorphic {G : Type*} [Group G] {d₁ d₂ : ℕ}
    (ρ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ)
    (σ : G →* (Matrix (Fin d₂) (Fin d₂) ℂ)ˣ) : Prop :=
  ∃ (P : Matrix (Fin d₁) (Fin d₂) ℂ) (Q : Matrix (Fin d₂) (Fin d₁) ℂ),
    P * Q = 1 ∧ Q * P = 1 ∧
      ∀ g : G, (ρ g : Matrix (Fin d₁) (Fin d₁) ℂ) * P = P * (σ g : Matrix (Fin d₂) (Fin d₂) ℂ)

/-- **Schur's lemma (part 1)**: any nonzero intertwiner between two irreducible representations
is invertible (so the representations are isomorphic). -/
theorem schur_lemma_intertwiner {G : Type*} [Group G] {d₁ d₂ : ℕ}
    {ρ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ}
    {σ : G →* (Matrix (Fin d₂) (Fin d₂) ℂ)ˣ}
    (hρ : IsIrreducible ρ) (hσ : IsIrreducible σ)
    {T : Matrix (Fin d₁) (Fin d₂) ℂ}
    (hT : ∀ g : G, (ρ g : Matrix (Fin d₁) (Fin d₁) ℂ) * T =
      T * (σ g : Matrix (Fin d₂) (Fin d₂) ℂ))
    (hT_ne : T ≠ 0) :
    AreIsomorphic ρ σ := by
  let L : (Fin d₂ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ) := Matrix.mulVecLin T
  have hL_ne : L ≠ 0 := by
    intro h0
    apply hT_ne
    ext i j
    have h_app := congrFun (congrArg (fun f : (Fin d₂ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ) =>
      f (Pi.single j 1)) h0) i
    simpa [L, Matrix.one_apply, Pi.single_apply] using h_app
  have hker_inv : ∀ g : G, ∀ v ∈ LinearMap.ker L,
      (σ g : Matrix (Fin d₂) (Fin d₂) ℂ) *ᵥ v ∈ LinearMap.ker L := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change T *ᵥ ((σ g : Matrix (Fin d₂) (Fin d₂) ℂ) *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, ← hT g, ← Matrix.mulVec_mulVec]
    change (ρ g : Matrix (Fin d₁) (Fin d₁) ℂ) *ᵥ (L v) = 0
    rw [hv, Matrix.mulVec_zero]
  have hker : LinearMap.ker L = ⊥ := by
    rcases hσ.2 (LinearMap.ker L) hker_inv with hbot | htop
    · exact hbot
    · exfalso
      apply hL_ne
      exact LinearMap.ext fun v => LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  have hrange_inv : ∀ g : G, ∀ w ∈ LinearMap.range L,
      (ρ g : Matrix (Fin d₁) (Fin d₁) ℂ) *ᵥ w ∈ LinearMap.range L := by
    rintro g _ ⟨v, rfl⟩
    refine ⟨(σ g : Matrix (Fin d₂) (Fin d₂) ℂ) *ᵥ v, ?_⟩
    change T *ᵥ ((σ g : Matrix (Fin d₂) (Fin d₂) ℂ) *ᵥ v) =
      (ρ g : Matrix (Fin d₁) (Fin d₁) ℂ) *ᵥ (T *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← hT g, ← Matrix.mulVec_mulVec]
  have hrange : LinearMap.range L = ⊤ := by
    rcases hρ.2 (LinearMap.range L) hrange_inv with hbot | htop
    · exfalso
      apply hL_ne
      refine LinearMap.ext fun v => ?_
      have hv : L v ∈ LinearMap.range L := LinearMap.mem_range_self L v
      rw [hbot] at hv
      exact (Submodule.mem_bot ℂ).mp hv
    · exact htop
  let e : (Fin d₂ → ℂ) ≃ₗ[ℂ] (Fin d₁ → ℂ) :=
    LinearEquiv.ofBijective L ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
  let Q : Matrix (Fin d₂) (Fin d₁) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  refine ⟨T, Q, ?_, ?_, hT⟩
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have hTQ : Q *ᵥ v = e.symm v := by
      change (Matrix.toLin' Q) v = e.symm v
      simp [Q]
    change (T * Q) *ᵥ v = (1 : Matrix (Fin d₁) (Fin d₁) ℂ) *ᵥ v
    rw [← Matrix.mulVec_mulVec, hTQ, Matrix.one_mulVec]
    exact e.apply_symm_apply v
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have hQT : Q *ᵥ (T *ᵥ v) = e.symm (L v) := by
      change (Matrix.toLin' Q) (L v) = e.symm (L v)
      simp [Q]
    change (Q * T) *ᵥ v = (1 : Matrix (Fin d₂) (Fin d₂) ℂ) *ᵥ v
    rw [← Matrix.mulVec_mulVec, hQT, Matrix.one_mulVec]
    exact e.symm_apply_apply v

/-- **Schur's lemma (part 2)**: any endomorphism of an irreducible complex representation is a
scalar multiple of the identity matrix. -/
theorem schur_lemma_endo {G : Type*} [Group G] {d : ℕ}
    {ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ} (hρ : IsIrreducible ρ)
    {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : ∀ g : G, (ρ g : Matrix (Fin d) (Fin d) ℂ) * T =
      T * (ρ g : Matrix (Fin d) (Fin d) ℂ)) :
    ∃ c : ℂ, T = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hdeg : 0 < T.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact hρ.1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root T.charpoly
    (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg).ne'
  have hdet0 : (c • (1 : Matrix (Fin d) (Fin d) ℂ) - T).det = 0 := by
    have hev : (Polynomial.evalRingHom c) T.charpoly = 0 := hc
    rw [Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply] at hev
    convert hev using 2
    ext i j
    simp only [Matrix.charmatrix, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom]
    split_ifs with h <;> simp [h]
  have h_not_unit : ¬ IsUnit (c • (1 : Matrix (Fin d) (Fin d) ℂ) - T) := by
    intro hu
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hdet0
  have hT_sub : ∀ g : G,
      (ρ g : Matrix (Fin d) (Fin d) ℂ) * (c • 1 - T) =
      (c • 1 - T) * (ρ g : Matrix (Fin d) (Fin d) ℂ) := by
    intro g
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hT g]
  by_contra h_ne_all
  have h_ne : c • (1 : Matrix (Fin d) (Fin d) ℂ) - T ≠ 0 := by
    intro h0
    apply h_ne_all
    exact ⟨c, (sub_eq_zero.mp h0).symm⟩
  -- If `c • 1 - T ≠ 0`, then `ker (c • 1 - T) = ⊥` by irreducibility, contradicting `det = 0`!
  let L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := Matrix.mulVecLin (c • 1 - T)
  have hL_ne : L ≠ 0 := by
    intro h0
    apply h_ne
    ext i j
    have h_app := congrFun (congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) =>
      f (Pi.single j 1)) h0) i
    simpa [L, Matrix.one_apply, Pi.single_apply] using h_app
  have hker_inv : ∀ g : G, ∀ v ∈ LinearMap.ker L,
      (ρ g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ LinearMap.ker L := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change (c • 1 - T) *ᵥ ((ρ g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, ← hT_sub g, ← Matrix.mulVec_mulVec]
    change (ρ g : Matrix (Fin d) (Fin d) ℂ) *ᵥ (L v) = 0
    rw [hv, Matrix.mulVec_zero]
  have hker : LinearMap.ker L = ⊥ := by
    rcases hρ.2 (LinearMap.ker L) hker_inv with hbot | htop
    · exact hbot
    · exfalso
      apply hL_ne
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp hv
  have h_inj : Function.Injective L := LinearMap.ker_eq_bot.mp hker
  have h_bij : Function.Bijective L := ⟨h_inj, LinearMap.injective_iff_surjective.mp h_inj⟩
  have h_unit : IsUnit (c • (1 : Matrix (Fin d) (Fin d) ℂ) - T) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    let e := LinearEquiv.ofBijective L h_bij
    let Q := LinearMap.toMatrix' e.symm.toLinearMap
    have hPQ : (c • (1 : Matrix (Fin d) (Fin d) ℂ) - T) * Q = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      have hTQ : Q *ᵥ v = e.symm v := by
        change (Matrix.toLin' Q) v = e.symm v
        simp [Q]
      change ((c • (1 : Matrix (Fin d) (Fin d) ℂ) - T) * Q) *ᵥ v =
        (1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ v
      rw [← Matrix.mulVec_mulVec, hTQ, Matrix.one_mulVec]
      exact e.apply_symm_apply v
    have h_det_mul : (c • (1 : Matrix (Fin d) (Fin d) ℂ) - T).det * Q.det = 1 := by
      rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Q.det, h_det_mul⟩
  exact h_not_unit h_unit

/-- Group-averaged intertwiner `∑ g, ρ(g) * T * σ(g⁻¹)`. -/
noncomputable def groupAverage {G : Type*} [Group G] [Fintype G] {d₁ d₂ : ℕ}
    (ρ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ)
    (σ : G →* (Matrix (Fin d₂) (Fin d₂) ℂ)ˣ)
    (T : Matrix (Fin d₁) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₂) ℂ :=
  ∑ g : G, (ρ g : Matrix (Fin d₁) (Fin d₁) ℂ) * T * (σ g⁻¹ : Matrix (Fin d₂) (Fin d₂) ℂ)

/-- The group average `groupAverage ρ σ T` intertwines `ρ` and `σ`. -/
theorem groupAverage_intertwines {G : Type*} [Group G] [Fintype G] {d₁ d₂ : ℕ}
    (ρ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ)
    (σ : G →* (Matrix (Fin d₂) (Fin d₂) ℂ)ˣ)
    (T : Matrix (Fin d₁) (Fin d₂) ℂ) (h : G) :
    (ρ h : Matrix (Fin d₁) (Fin d₁) ℂ) * groupAverage ρ σ T =
      groupAverage ρ σ T * (σ h : Matrix (Fin d₂) (Fin d₂) ℂ) := by
  have h_eq : (ρ h : Matrix (Fin d₁) (Fin d₁) ℂ) * groupAverage ρ σ T *
      (σ h⁻¹ : Matrix (Fin d₂) (Fin d₂) ℂ) = groupAverage ρ σ T := by
    simp only [groupAverage, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
    simp only [Equiv.coe_mulLeft, map_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  have h_inv : (σ h⁻¹ : Matrix (Fin d₂) (Fin d₂) ℂ) * (σ h : Matrix (Fin d₂) (Fin d₂) ℂ) = 1 := by
    rw [← Units.val_mul (σ h⁻¹) (σ h), ← map_mul σ h⁻¹ h, inv_mul_cancel, map_one, Units.val_one]
  calc
    (ρ h : Matrix (Fin d₁) (Fin d₁) ℂ) * groupAverage ρ σ T
      = ((ρ h : Matrix (Fin d₁) (Fin d₁) ℂ) * groupAverage ρ σ T) * 1 := (Matrix.mul_one _).symm
    _ = ((ρ h : Matrix (Fin d₁) (Fin d₁) ℂ) * groupAverage ρ σ T) *
          ((σ h⁻¹ : Matrix (Fin d₂) (Fin d₂) ℂ) * (σ h : Matrix (Fin d₂) (Fin d₂) ℂ)) := by
          rw [h_inv]
    _ = ((ρ h : Matrix (Fin d₁) (Fin d₁) ℂ) * groupAverage ρ σ T *
          (σ h⁻¹ : Matrix (Fin d₂) (Fin d₂) ℂ)) * (σ h : Matrix (Fin d₂) (Fin d₂) ℂ) := by
          simp only [Matrix.mul_assoc]
    _ = groupAverage ρ σ T * (σ h : Matrix (Fin d₂) (Fin d₂) ℂ) := by rw [h_eq]

private lemma mul_single_mul_entry {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (i j : Fin d₁) (k l : Fin d₂) :
    (A * Matrix.single j k (1 : ℂ) * B) i l = A i j * B k l := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- **Great Orthogonality Theorem (distinct irreducible representations)**:
if `ρ` and `σ` are non-isomorphic irreducible complex matrix representations of a finite group
`G`, then for all indices `i j : Fin d₁` and `k l : Fin d₂`,
`∑ g : G, (ρ g : Matrix _ _ ℂ) i j * (σ g⁻¹ : Matrix _ _ ℂ) k l = 0`. -/
theorem great_orthogonality_distinct {G : Type*} [Group G] [Fintype G] {d₁ d₂ : ℕ}
    {ρ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ}
    {σ : G →* (Matrix (Fin d₂) (Fin d₂) ℂ)ˣ}
    (hρ : IsIrreducible ρ) (hσ : IsIrreducible σ) (h_noniso : ¬ AreIsomorphic ρ σ)
    (i j : Fin d₁) (k l : Fin d₂) :
    ∑ g : G, (ρ g : Matrix (Fin d₁) (Fin d₁) ℂ) i j *
      (σ g⁻¹ : Matrix (Fin d₂) (Fin d₂) ℂ) k l = 0 := by
  let E : Matrix (Fin d₁) (Fin d₂) ℂ := Matrix.single j k (1 : ℂ)
  have h_zero : groupAverage ρ σ E = 0 := by
    by_contra hne
    exact h_noniso (schur_lemma_intertwiner hρ hσ (groupAverage_intertwines ρ σ E) hne)
  have h_entry := congrFun (congrFun h_zero i) l
  simp only [groupAverage, Matrix.sum_apply, E, mul_single_mul_entry, Matrix.zero_apply] at h_entry
  exact h_entry

/-- **Great Orthogonality Theorem (same irreducible representation)**:
for an irreducible complex matrix representation `ρ` of dimension `d` of a finite group `G`,
`∑ g : G, (ρ g : Matrix _ _ ℂ) i j * (ρ g⁻¹ : Matrix _ _ ℂ) k l = ((Fintype.card G : ℂ) / d) * (if i = l ∧ j = k then 1 else 0)`. -/
theorem great_orthogonality_same {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ} (hρ : IsIrreducible ρ)
    (i j k l : Fin d) :
    ∑ g : G, (ρ g : Matrix (Fin d) (Fin d) ℂ) i j *
      (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ) k l =
      ((Fintype.card G : ℂ) / d) * (if i = l ∧ j = k then 1 else 0) := by
  let E : Matrix (Fin d) (Fin d) ℂ := Matrix.single j k (1 : ℂ)
  obtain ⟨c, hc⟩ := schur_lemma_endo hρ (groupAverage_intertwines ρ ρ E)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hρ.1)
  have h_tr : (groupAverage ρ ρ E).trace =
      (Fintype.card G : ℂ) * (if j = k then 1 else 0) := by
    have h_each : ∀ g : G,
        ((ρ g : Matrix (Fin d) (Fin d) ℂ) * E * (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ)).trace =
          E.trace := by
      intro g
      rw [Matrix.trace_mul_cycle, ← Units.val_mul (ρ g⁻¹) (ρ g), ← map_mul ρ g⁻¹ g,
        inv_mul_cancel, map_one, Units.val_one, Matrix.one_mul]
    simp only [groupAverage, Matrix.trace_sum, h_each, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    congr 1
    have h_tr_E : E.trace = if j = k then 1 else 0 := by
      rw [Matrix.trace]
      by_cases hjk : j = k
      · subst hjk; simp [E]
      · simp [E, hjk]
    rw [h_tr_E]
  have hc_val : c = ((Fintype.card G : ℂ) / d) * (if j = k then 1 else 0) := by
    have htr1 : (groupAverage ρ ρ E).trace = c * d := by
      rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [htr1] at h_tr
    field_simp [hd_ne]
    exact h_tr
  have h_entry := congrFun (congrFun hc i) l
  rw [hc_val] at h_entry
  have h_lhs : (groupAverage ρ ρ E) i l =
      ∑ g : G, (ρ g : Matrix (Fin d) (Fin d) ℂ) i j *
        (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ) k l := by
    simp only [groupAverage, Matrix.sum_apply, E, mul_single_mul_entry]
  rw [h_lhs] at h_entry
  rw [h_entry]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp_all

/-- **Great Orthogonality Theorem (unitary form)**:
if `ρ` is a unitary irreducible representation (`(ρ g⁻¹ : Matrix _ _ ℂ) = (ρ g : Matrix _ _ ℂ)ᴴ`),
then `∑ g : G, (ρ g : Matrix _ _ ℂ) i j * star ((ρ g : Matrix _ _ ℂ) l k) = ((Fintype.card G : ℂ) / d) * (if i = l ∧ j = k then 1 else 0)`. -/
theorem great_orthogonality_unitary {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ} (hρ : IsIrreducible ρ)
    (h_unit : ∀ g : G, (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ) = (ρ g : Matrix (Fin d) (Fin d) ℂ)ᴴ)
    (i j k l : Fin d) :
    ∑ g : G, (ρ g : Matrix (Fin d) (Fin d) ℂ) i j *
      star ((ρ g : Matrix (Fin d) (Fin d) ℂ) l k) =
      ((Fintype.card G : ℂ) / d) * (if i = l ∧ j = k then 1 else 0) := by
  have h := great_orthogonality_same hρ i j k l
  rw [← h]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [h_unit g, Matrix.conjTranspose_apply]

/-- **Character orthogonality (distinct irreducible representations)**:
for non-isomorphic irreducible representations `ρ` and `σ`,
`∑ g : G, (ρ g : Matrix _ _ ℂ).trace * (σ g⁻¹ : Matrix _ _ ℂ).trace = 0`. -/
theorem character_orthogonality_distinct {G : Type*} [Group G] [Fintype G] {d₁ d₂ : ℕ}
    {ρ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ}
    {σ : G →* (Matrix (Fin d₂) (Fin d₂) ℂ)ˣ}
    (hρ : IsIrreducible ρ) (hσ : IsIrreducible σ) (h_noniso : ¬ AreIsomorphic ρ σ) :
    ∑ g : G, (ρ g : Matrix (Fin d₁) (Fin d₁) ℂ).trace *
      (σ g⁻¹ : Matrix (Fin d₂) (Fin d₂) ℂ).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact great_orthogonality_distinct hρ hσ h_noniso i i k k

/-- **Character orthogonality (same irreducible representation)**:
for an irreducible representation `ρ` of a finite group `G`,
`(Fintype.card G : ℂ)⁻¹ * ∑ g : G, (ρ g : Matrix _ _ ℂ).trace * (ρ g⁻¹ : Matrix _ _ ℂ).trace = 1`. -/
theorem character_orthogonality_same {G : Type*} [Group G] [Fintype G] [Nonempty G] {d : ℕ}
    {ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ} (hρ : IsIrreducible ρ) :
    (Fintype.card G : ℂ)⁻¹ *
      ∑ g : G, (ρ g : Matrix (Fin d) (Fin d) ℂ).trace *
        (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ).trace = 1 := by
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hρ.1)
  have h_sum : ∑ g : G, (ρ g : Matrix (Fin d) (Fin d) ℂ).trace *
      (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ).trace = (Fintype.card G : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_inner : ∀ k : Fin d,
        ∑ x : G, ∑ i : Fin d, (ρ x : Matrix (Fin d) (Fin d) ℂ) i i *
          (ρ x⁻¹ : Matrix (Fin d) (Fin d) ℂ) k k = (Fintype.card G : ℂ) / d := by
      intro k
      rw [Finset.sum_comm]
      have h_term : ∀ i : Fin d,
          ∑ x : G, (ρ x : Matrix (Fin d) (Fin d) ℂ) i i *
            (ρ x⁻¹ : Matrix (Fin d) (Fin d) ℂ) k k =
            ((Fintype.card G : ℂ) / d) * (if i = k then 1 else 0) := by
        intro i
        simpa [and_self] using great_orthogonality_same hρ i i k k
      simp_rw [h_term]
      simp
    simp_rw [h_inner]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hd_ne
  rw [h_sum, inv_mul_cancel₀ hG_ne]

end GreatOrthogonality
