/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Double Commutant Theorem and Tensor Product Commutation Theorem

This file formalizes two fundamental commutation theorems in operator algebras and
finite-dimensional representation theory:
1. **Von Neumann's Double Commutant Theorem** (`double_commutant`): For any
   `StarSubalgebra ℂ (V →L[ℂ] V)` on a finite-dimensional complex inner product space `V`,
   `A'' = A`, i.e.,
   `Subalgebra.centralizer ℂ (Subalgebra.centralizer ℂ (A : Set (V →L[ℂ] V)) : Set _) = A.toSubalgebra`.
2. **Tensor Product Commutation Theorem** (`tensor_commutant_eq`): For any subalgebras
   `A : Subalgebra k (Module.End k V)` and `B : Subalgebra k (Module.End k W)` on
   finite-dimensional vector spaces `V, W` over a field `k`,
   `(A ⊗ B)' = A' ⊗ B'` inside `Module.End k (V ⊗[k] W)`.
-/

public section

noncomputable section

namespace CommutationTheorem

open scoped TensorProduct

section DoubleCommutant

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [FiniteDimensional ℂ V]

/-- If `M : Submodule ℂ V` is invariant under a `*-subalgebra` `A ⊆ V →L[ℂ] V`, then its
orthogonal projection `M.starProjection` lies in the commutant `A'`. -/
theorem starProjection_mem_centralizer_of_invariant
    (A : StarSubalgebra ℂ (V →L[ℂ] V)) (M : Submodule ℂ V)
    (hM : ∀ a ∈ A, M.map (a : V →L[ℂ] V).toLinearMap ≤ M) :
    M.starProjection ∈ Subalgebra.centralizer ℂ (A : Set (V →L[ℂ] V)) := by
  rw [Subalgebra.mem_centralizer_iff]
  intro a ha
  ext x
  have hM_orth : ∀ y ∈ Mᗮ, a y ∈ Mᗮ := by
    intro y hy z hz
    have ha_star : star a ∈ A := star_mem ha
    have haz : (star a) z ∈ M := hM (star a) ha_star (Submodule.mem_map_of_mem hz)
    calc ⟪z, a y⟫_ℂ = ⟪(star a) z, y⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = 0 := hy ((star a) z) haz
  have hx_decomp : x = (M.starProjection x : V) + (x - M.starProjection x) := by abel
  have h1 : a (M.starProjection x) ∈ M :=
    hM a ha (Submodule.mem_map_of_mem (M.starProjection_apply (v := x) ▸
      (M.orthogonalProjectionOnto x).2))
  have h2 : a (x - M.starProjection x) ∈ Mᗮ :=
    hM_orth _ (M.sub_starProjection_mem_orthogonal x)
  have hP1 : M.starProjection (a (M.starProjection x)) = a (M.starProjection x) :=
    M.starProjection_eq_self_iff.mpr h1
  have hP2 : M.starProjection (a (x - M.starProjection x)) = 0 :=
    M.starProjection_apply_eq_zero_iff.mpr h2
  have hax : a x = a (M.starProjection x) + a (x - M.starProjection x) := by
    rw [← map_add, ← hx_decomp]
  calc (a * M.starProjection) x = a (M.starProjection x) := rfl
    _ = M.starProjection (a (M.starProjection x)) +
          M.starProjection (a (x - M.starProjection x)) := by rw [hP1, hP2, add_zero]
    _ = M.starProjection (a x) := by rw [← map_add, ← hax]
    _ = (M.starProjection * a) x := rfl

/-- For any `T ∈ A''` and any `v : V`, there exists `a ∈ A` such that `a v = T v`. -/
theorem apply_mem_range_of_mem_bicommutant
    (A : StarSubalgebra ℂ (V →L[ℂ] V))
    {T : V →L[ℂ] V}
    (hT : T ∈ Subalgebra.centralizer ℂ
      (Subalgebra.centralizer ℂ (A : Set (V →L[ℂ] V)) : Set (V →L[ℂ] V)))
    (v : V) :
    ∃ a ∈ A, a v = T v := by
  let M : Submodule ℂ V :=
    { carrier := {w : V | ∃ a ∈ A, a v = w}
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, A.add_mem ha hb, rfl⟩
      zero_mem' := ⟨0, A.zero_mem, rfl⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        exact ⟨c • a, A.smul_mem ha c, rfl⟩ }
  have hM_inv : ∀ a ∈ A, M.map (a : V →L[ℂ] V).toLinearMap ≤ M := by
    rintro a ha _ ⟨w, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, A.mul_mem ha hb, rfl⟩
  have hP_mem : M.starProjection ∈ Subalgebra.centralizer ℂ (A : Set (V →L[ℂ] V)) :=
    starProjection_mem_centralizer_of_invariant A M hM_inv
  rw [Subalgebra.mem_centralizer_iff] at hT
  have hTP := hT M.starProjection hP_mem
  have hv_mem : v ∈ M := ⟨1, A.one_mem, rfl⟩
  have hPv : M.starProjection v = v := M.starProjection_eq_self_iff.mpr hv_mem
  have hPTv : M.starProjection (T v) = T v := by
    calc M.starProjection (T v) = (M.starProjection * T) v := rfl
      _ = (T * M.starProjection) v := by rw [hTP]
      _ = T (M.starProjection v) := rfl
      _ = T v := by rw [hPv]
  have hTv_mem : T v ∈ M := hPTv ▸ (M.starProjection_apply (v := T v) ▸
    (M.orthogonalProjectionOnto (T v)).2)
  exact hTv_mem

private def diagCLMFun (n : ℕ) (A : V →L[ℂ] V) :
    PiLp 2 (fun _ : Fin n => V) →L[ℂ] PiLp 2 (fun _ : Fin n => V) where
  toFun x := WithLp.toLp 2 fun i => A (x i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  cont := Continuous.comp (PiLp.continuous_toLp 2 _)
    (continuous_pi fun i => A.continuous.comp (PiLp.continuous_apply 2 _ i))

/-- Diagonal embedding of `V →L[ℂ] V` into `PiLp 2 (fun _ : Fin n => V) →L[ℂ] ...`. -/
private def diagCLM (n : ℕ) :
    (V →L[ℂ] V) →⋆ₐ[ℂ] (PiLp 2 (fun _ : Fin n => V) →L[ℂ] PiLp 2 (fun _ : Fin n => V)) where
  toFun := diagCLMFun n
  map_one' := by ext x i; simp [diagCLMFun]
  map_mul' A B := by ext x i; simp [diagCLMFun]
  map_zero' := by ext x i; simp [diagCLMFun]
  map_add' A B := by ext x i; simp [diagCLMFun]
  commutes' c := by ext x i; simp [diagCLMFun]
  map_star' A := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    change ⟪y, diagCLMFun n (star A) x⟫_ℂ = ⟪y, (star (diagCLMFun n A)) x⟫_ℂ
    conv_rhs => rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    change ∑ i : Fin n, ⟪y i, (star A) (x i)⟫_ℂ = ∑ i : Fin n, ⟪A (y i), x i⟫_ℂ
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- **Von Neumann's Double Commutant Theorem** (finite-dimensional):
For any `StarSubalgebra ℂ (V →L[ℂ] V)` on a finite-dimensional complex inner product space `V`,
`A'' = A`. -/
theorem double_commutant (A : StarSubalgebra ℂ (V →L[ℂ] V)) :
    Subalgebra.centralizer ℂ
      (Subalgebra.centralizer ℂ (A : Set (V →L[ℂ] V)) : Set (V →L[ℂ] V)) = A.toSubalgebra := by
  apply le_antisymm
  · intro T hT
    let n := Module.finrank ℂ V
    let b : Module.Basis (Fin n) ℂ V := Module.finBasis ℂ V
    let E := PiLp 2 (fun _ : Fin n => V)
    let D := diagCLM (V := V) n
    let A_diag : StarSubalgebra ℂ (E →L[ℂ] E) := A.map D
    have hDT : D T ∈ Subalgebra.centralizer ℂ
        (Subalgebra.centralizer ℂ (A_diag : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E)) := by
      rw [Subalgebra.mem_centralizer_iff]
      intro S hS
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] at hS
      let singleCLM : Fin n → (V →L[ℂ] E) := fun j =>
        { toFun := fun v => WithLp.toLp 2 (Pi.single j v)
          map_add' := fun u v => by
            apply PiLp.ext; intro i
            change (Pi.single j (u + v) : Fin n → V) i =
              (Pi.single j u : Fin n → V) i + (Pi.single j v : Fin n → V) i
            rw [Pi.single_add, Pi.add_apply]
          map_smul' := fun c v => by
            apply PiLp.ext; intro i
            change (Pi.single j (c • v) : Fin n → V) i = c • (Pi.single j v : Fin n → V) i
            rw [Pi.single_smul, Pi.smul_apply]
          cont := by
            refine Continuous.comp (PiLp.continuous_toLp 2 _) (continuous_pi fun i => ?_)
            by_cases hij : i = j
            · subst hij
              simp only [Pi.single_eq_same]
              exact continuous_id
            · simp only [Pi.single_eq_of_ne hij]
              exact continuous_const }
      let projCLM : Fin n → (E →L[ℂ] V) := fun i =>
        { toFun := fun x => x i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          cont := PiLp.continuous_apply 2 _ i }
      have hSij_mem : ∀ i j : Fin n,
          (projCLM i).comp (S.comp (singleCLM j)) ∈
            Subalgebra.centralizer ℂ (A : Set (V →L[ℂ] V)) := by
        intro i j
        rw [Subalgebra.mem_centralizer_iff]
        intro a ha
        have hSa := hS (D a) ⟨a, ha, rfl⟩
        ext v
        have hv1 : ((projCLM i).comp (S.comp (singleCLM j))) (a v) =
            (S ((D a) (singleCLM j v))) i := by
          change (S (singleCLM j (a v))).ofLp i = (S (D a (singleCLM j v))).ofLp i
          refine congrArg (fun z : E => (S z).ofLp i) ?_
          apply PiLp.ext; intro k
          by_cases hkj : k = j <;> simp [singleCLM, D, diagCLM, diagCLMFun, hkj]
        have hv2 : a (((projCLM i).comp (S.comp (singleCLM j))) v) =
            ((D a) (S (singleCLM j v))) i := rfl
        change a (((projCLM i).comp (S.comp (singleCLM j))) v) =
          ((projCLM i).comp (S.comp (singleCLM j))) (a v)
        rw [hv2, hv1]
        exact congrArg (fun f : E →L[ℂ] E => (f (singleCLM j v)).ofLp i) hSa
      rw [Subalgebra.mem_centralizer_iff] at hT
      ext x i
      have hx_decomp : x = ∑ j : Fin n, singleCLM j (x j) := by
        apply PiLp.ext; intro k
        change x.ofLp k = (WithLp.ofLp (∑ j : Fin n, singleCLM j (x j))) k
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [singleCLM]
      have hLHS : (S * D T) x i = ∑ j : Fin n,
          ((projCLM i).comp (S.comp (singleCLM j))) (T (x j)) := by
        change (S (D T x)).ofLp i = _
        have hDTx : D T x = ∑ j : Fin n, singleCLM j (T (x j)) := by
          apply PiLp.ext; intro k
          change (D T x).ofLp k = (WithLp.ofLp (∑ j : Fin n, singleCLM j (T (x j)))) k
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          simp [singleCLM, D, diagCLM, diagCLMFun]
        rw [hDTx, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        rfl
      have hRHS : (D T * S) x i = ∑ j : Fin n,
          T (((projCLM i).comp (S.comp (singleCLM j))) (x j)) := by
        change T ((S x).ofLp i) = _
        conv_lhs => rw [hx_decomp, map_sum, WithLp.ofLp_sum, Finset.sum_apply, map_sum]
        rfl
      rw [hLHS, hRHS]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcomm := hT ((projCLM i).comp (S.comp (singleCLM j))) (hSij_mem i j)
      exact congrArg (fun f : V →L[ℂ] V => f (x j)) hcomm
    let v₀ : E := WithLp.toLp 2 b
    obtain ⟨a_diag, ha_diag, heq⟩ := apply_mem_range_of_mem_bicommutant A_diag hDT v₀
    obtain ⟨a, ha, rfl⟩ := ha_diag
    have ha_eq : a = T := by
      have hb : ∀ i : Fin n, a (b i) = T (b i) := fun i => by
        have hi := congrArg (fun x : E => x i) heq
        simpa [D, diagCLM, diagCLMFun, v₀] using hi
      have ha_lin : a.toLinearMap = T.toLinearMap := b.ext hb
      ext v
      exact LinearMap.ext_iff.mp ha_lin v
    rwa [← ha_eq]
  · exact Subalgebra.le_centralizer_centralizer ℂ

end DoubleCommutant

section TensorCommutation

private lemma sum_tmul_eq_zero_of_linearIndependent_right
    {k E₁ E₂ : Type*} [Field k] [AddCommGroup E₁] [Module k E₁]
    [AddCommGroup E₂] [Module k E₂] [FiniteDimensional k E₂]
    {ι : Type*} [Fintype ι] (v : ι → E₂) (hv : LinearIndependent k v)
    (f : ι → E₁) (hsum : ∑ i, f i ⊗ₜ[k] v i = 0) :
    ∀ i, f i = 0 := by
  classical
  let S := Submodule.span k (Set.range v)
  obtain ⟨T, hST⟩ := S.exists_isCompl
  let p : E₂ →ₗ[k] S := Submodule.projectionOnto S T hST
  let bS : Module.Basis ι k S := Module.Basis.span hv
  intro i₀
  let φ : E₁ ⊗[k] E₂ →ₗ[k] E₁ :=
    (TensorProduct.rid k E₁).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id ((bS.coord i₀).comp p)
  have h0 := congrArg φ hsum
  rw [map_zero, map_sum] at h0
  have hterm : ∀ i, φ (f i ⊗ₜ[k] v i) = if i = i₀ then f i else 0 := by
    intro i
    dsimp [φ]
    have hp : p (v i) = bS i := by
      have hvS : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      have h1 : (Submodule.prodEquivOfIsCompl S T hST) (⟨v i, hvS⟩, 0) = v i := by simp
      have h2 := congrArg (Submodule.prodEquivOfIsCompl S T hST).symm h1
      rw [LinearEquiv.symm_apply_apply] at h2
      dsimp [p, Submodule.projectionOnto]
      rw [← h2]
      apply Subtype.ext
      change v i = ↑(bS i)
      exact (congrArg Subtype.val (Module.Basis.span_apply hv i)).symm
    rw [hp, Module.Basis.coord_apply, Module.Basis.repr_self]
    split_ifs with hii₀
    · subst hii₀; simp [Finsupp.single_eq_same]
    · simp [Finsupp.single_eq_of_ne (Ne.symm hii₀)]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  exact h0

private lemma sum_tmul_eq_zero_of_linearIndependent_left
    {k E₁ E₂ : Type*} [Field k] [AddCommGroup E₁] [Module k E₁]
    [AddCommGroup E₂] [Module k E₂] [FiniteDimensional k E₁] [FiniteDimensional k E₂]
    {ι : Type*} [Fintype ι] (u : ι → E₁) (hu : LinearIndependent k u)
    (g : ι → E₂) (hsum : ∑ i, u i ⊗ₜ[k] g i = 0) :
    ∀ i, g i = 0 := by
  let b₂ := Module.finBasis k E₂
  have h1 : ∀ j, ∑ i, (b₂.repr (g i) j • u i) = 0 := by
    intro j
    have hexp : ∀ i, g i = ∑ j', b₂.repr (g i) j' • b₂ j' :=
      fun i => (b₂.sum_repr (g i)).symm
    have hsum' : ∑ j', (∑ i, b₂.repr (g i) j' • u i) ⊗ₜ[k] b₂ j' = 0 := by
      calc ∑ j', (∑ i, b₂.repr (g i) j' • u i) ⊗ₜ[k] b₂ j'
          = ∑ j', ∑ i, (b₂.repr (g i) j' • u i) ⊗ₜ[k] b₂ j' := by
            refine Finset.sum_congr rfl fun j' _ => TensorProduct.sum_tmul _ _ _
        _ = ∑ i, ∑ j', u i ⊗ₜ[k] (b₂.repr (g i) j' • b₂ j') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => ?_
            rw [TensorProduct.smul_tmul]
        _ = ∑ i, u i ⊗ₜ[k] g i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← TensorProduct.tmul_sum, ← hexp i]
        _ = 0 := hsum
    exact sum_tmul_eq_zero_of_linearIndependent_right b₂ b₂.linearIndependent
      (fun j' => ∑ i, b₂.repr (g i) j' • u i) hsum' j
  intro i
  apply b₂.ext_elem
  intro j
  have hj := (Fintype.linearIndependent_iff.mp hu) _ (h1 j) i
  rw [hj, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- **Tensor Product Commutation Theorem** (`(A ⊗ B)' = A' ⊗ B'`):
For any subalgebras `A ⊆ End(V)` and `B ⊆ End(W)` on finite-dimensional vector spaces
`V, W` over a field `k`, the commutant of `A ⊗ B` in `End(V ⊗ W)` equals `A' ⊗ B'`. -/
theorem tensor_commutant_eq
    {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (A : Subalgebra k (Module.End k V)) (B : Subalgebra k (Module.End k W)) :
    let Φ : Module.End k V ⊗[k] Module.End k W →ₐ[k] Module.End k (V ⊗[k] W) :=
      Module.endTensorEndAlgHom;
    Subalgebra.centralizer k
        ((Φ.comp (Algebra.TensorProduct.map A.val B.val)).range :
          Set (Module.End k (V ⊗[k] W))) =
      (Φ.comp (Algebra.TensorProduct.map
        (Subalgebra.centralizer k (A : Set (Module.End k V))).val
        (Subalgebra.centralizer k (B : Set (Module.End k W))).val)).range := by
  intro Φ
  let A' := Subalgebra.centralizer k (A : Set (Module.End k V))
  let B' := Subalgebra.centralizer k (B : Set (Module.End k W))
  have hΦ_lin : Φ.toLinearMap =
      (homTensorHomEquiv k V W V W).toLinearMap := by
    apply TensorProduct.ext'
    intro f g
    rfl
  have hΦ_bij : Function.Bijective Φ := by
    rw [show (Φ : Module.End k V ⊗[k] Module.End k W → Module.End k (V ⊗[k] W)) =
        homTensorHomEquiv k V W V W from
      congrArg DFunLike.coe hΦ_lin]
    exact (homTensorHomEquiv k V W V W).bijective
  let Φₑ : (Module.End k V ⊗[k] Module.End k W) ≃ₐ[k] Module.End k (V ⊗[k] W) :=
    AlgEquiv.ofBijective Φ hΦ_bij
  apply le_antisymm
  · intro T hT
    rw [Subalgebra.mem_centralizer_iff] at hT
    let z := Φₑ.symm T
    have hTz : Φ z = T := Φₑ.apply_symm_apply T
    let bV := Module.finBasis k (Module.End k V)
    let bW := Module.finBasis k (Module.End k W)
    let bVW := bV.tensorProduct bW
    let f : Fin (Module.finrank k (Module.End k W)) → Module.End k V := fun j =>
      ∑ i, bVW.repr z (i, j) • bV i
    have hz_eq1 : z = ∑ j, f j ⊗ₜ[k] bW j := by
      have h1 := (bVW.sum_repr z).symm
      rw [Fintype.sum_prod_type_right] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [bVW, Module.Basis.tensorProduct_apply]
      exact (TensorProduct.smul_tmul' (R := k) ((bVW.repr z) (i, j)) (bV i) (bW j)).symm
    have hf_mem : ∀ j, f j ∈ A' := by
      intro j
      rw [Subalgebra.mem_centralizer_iff]
      intro a ha
      have ha_mem : Φ (a ⊗ₜ[k] 1) ∈ (Φ.comp (Algebra.TensorProduct.map A.val B.val)).range :=
        ⟨⟨a, ha⟩ ⊗ₜ[k] 1, by simp⟩
      have hcomm := hT _ ha_mem
      have h0 : Φ (∑ j, (a * f j - f j * a) ⊗ₜ[k] bW j) = 0 := by
        rw [map_sum]
        have hsum : (∑ j, Φ ((a * f j - f j * a) ⊗ₜ[k] bW j)) =
            Φ (a ⊗ₜ[k] 1) * Φ z - Φ z * Φ (a ⊗ₜ[k] 1) := by
          rw [hz_eq1, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← map_mul, ← map_mul, ← map_sub]
          congr 1
          simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.sub_tmul]
        rw [hsum, hTz, hcomm, sub_self]
      have hz0 : ∑ j, (a * f j - f j * a) ⊗ₜ[k] bW j = 0 :=
        hΦ_bij.1 (by simpa using h0)
      have hcoeff : ∀ j, a * f j - f j * a = 0 :=
        sum_tmul_eq_zero_of_linearIndependent_right bW bW.linearIndependent
          (fun j => a * f j - f j * a) hz0
      exact sub_eq_zero.mp (hcoeff j)
    let bA' := Module.finBasis k A'
    let g : Fin (Module.finrank k A') → Module.End k W := fun r =>
      ∑ j, bA'.repr ⟨f j, hf_mem j⟩ r • bW j
    have hz_eq2 : z = ∑ r, (bA' r : Module.End k V) ⊗ₜ[k] g r := by
      have hexpand : ∀ j, f j = ∑ r, bA'.repr ⟨f j, hf_mem j⟩ r • (bA' r : Module.End k V) :=
        fun j => by
          have h := congrArg Subtype.val (bA'.sum_repr ⟨f j, hf_mem j⟩).symm
          push_cast at h
          exact h
      calc z = ∑ j, f j ⊗ₜ[k] bW j := hz_eq1
        _ = ∑ j, (∑ r, bA'.repr ⟨f j, hf_mem j⟩ r • (bA' r : Module.End k V)) ⊗ₜ[k] bW j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact congrArg (· ⊗ₜ[k] bW j) (hexpand j)
        _ = ∑ j, ∑ r, (bA' r : Module.End k V) ⊗ₜ[k] (bA'.repr ⟨f j, hf_mem j⟩ r • bW j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [TensorProduct.smul_tmul]
        _ = ∑ r, ∑ j, (bA' r : Module.End k V) ⊗ₜ[k] (bA'.repr ⟨f j, hf_mem j⟩ r • bW j) :=
            Finset.sum_comm
        _ = ∑ r, (bA' r : Module.End k V) ⊗ₜ[k] g r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← TensorProduct.tmul_sum]
    have hg_mem : ∀ r, g r ∈ B' := by
      intro r
      rw [Subalgebra.mem_centralizer_iff]
      intro b hb
      have hb_mem : Φ (1 ⊗ₜ[k] b) ∈ (Φ.comp (Algebra.TensorProduct.map A.val B.val)).range :=
        ⟨1 ⊗ₜ[k] ⟨b, hb⟩, by simp⟩
      have hcomm := hT _ hb_mem
      have h0 : Φ (∑ r, (bA' r : Module.End k V) ⊗ₜ[k] (b * g r - g r * b)) = 0 := by
        rw [map_sum]
        have hsum : (∑ r, Φ ((bA' r : Module.End k V) ⊗ₜ[k] (b * g r - g r * b))) =
            Φ (1 ⊗ₜ[k] b) * Φ z - Φ z * Φ (1 ⊗ₜ[k] b) := by
          rw [hz_eq2, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← map_mul, ← map_mul, ← map_sub]
          congr 1
          simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub]
        rw [hsum, hTz, hcomm, sub_self]
      have hz0 : ∑ r, (bA' r : Module.End k V) ⊗ₜ[k] (b * g r - g r * b) = 0 :=
        hΦ_bij.1 (by simpa using h0)
      have hcoeff : ∀ r, b * g r - g r * b = 0 :=
        sum_tmul_eq_zero_of_linearIndependent_left
          (fun r => (bA' r : Module.End k V))
          (bA'.linearIndependent.map' A'.val.toLinearMap
            (LinearMap.ker_eq_bot.mpr Subtype.coe_injective))
          (fun r => b * g r - g r * b) hz0
      exact sub_eq_zero.mp (hcoeff r)
    rw [← hTz, hz_eq2, map_sum]
    refine Subalgebra.sum_mem _ fun r _ => ?_
    exact ⟨bA' r ⊗ₜ[k] ⟨g r, hg_mem r⟩, by simp⟩
  · rintro _ ⟨y, rfl⟩
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | tmul f g =>
        change Φ (Algebra.TensorProduct.map A.val B.val (a ⊗ₜ[k] b)) *
            Φ (Algebra.TensorProduct.map A'.val B'.val (f ⊗ₜ[k] g)) =
          Φ (Algebra.TensorProduct.map A'.val B'.val (f ⊗ₜ[k] g)) *
            Φ (Algebra.TensorProduct.map A.val B.val (a ⊗ₜ[k] b))
        rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          ← map_mul Φ, ← map_mul Φ, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul]
        have ha : a.1 * f.1 = f.1 * a.1 := f.2 a.1 a.2
        have hb : b.1 * g.1 = g.1 * b.1 := g.2 b.1 b.2
        change Φ ((a.1 * f.1) ⊗ₜ[k] (b.1 * g.1)) = Φ ((f.1 * a.1) ⊗ₜ[k] (g.1 * b.1))
        rw [ha, hb]
      | add y₁ y₂ hy₁ hy₂ =>
        let Ψ := Φ.comp (Algebra.TensorProduct.map A'.val B'.val)
        change Φ (Algebra.TensorProduct.map A.val B.val (a ⊗ₜ[k] b)) * Ψ (y₁ + y₂) =
          Ψ (y₁ + y₂) * Φ (Algebra.TensorProduct.map A.val B.val (a ⊗ₜ[k] b))
        rw [map_add Ψ, mul_add, add_mul]
        exact congrArg₂ (· + ·) hy₁ hy₂
    | add x₁ x₂ hx₁ hx₂ =>
      let Ψ₀ := Φ.comp (Algebra.TensorProduct.map A.val B.val)
      let Ψ := Φ.comp (Algebra.TensorProduct.map A'.val B'.val)
      change Ψ₀ (x₁ + x₂) * Ψ y = Ψ y * Ψ₀ (x₁ + x₂)
      rw [map_add Ψ₀, mul_add, add_mul]
      exact congrArg₂ (· + ·) hx₁ hx₂

end TensorCommutation

end CommutationTheorem

end
