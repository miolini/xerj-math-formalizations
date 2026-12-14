/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Peter-Weyl Theorem

This file formalizes the Peter-Weyl theorem for compact Hausdorff topological groups `G`:

1. Finite-dimensional continuous unitary representations `UnitaryRep G V`, complete reducibility
   (`UnitaryRep.orthogonalComplement_invariant`), and matrix coefficients `UnitaryRep.matrixCoeff`.
2. The unital `*-subalgebra` `matrixCoeffSubalgebra G ⊆ C(G, ℂ)` spanned by matrix coefficients of
   finite-dimensional continuous unitary representations (closed under multiplication via tensor
   products and under `star` via conjugate representations).
3. Normalized Haar probability measure `haarProbMeasure G`, unimodularity (`IsMulRightInvariant`)
   and inversion invariance (`IsInvInvariant`) for compact groups.
4. Separation of points by matrix coefficients via compact self-adjoint convolution operators on
   `L²(G, μ)` and the spectral theorem.
5. Density of matrix coefficients in `C(G, ℂ)` (uniform norm) via Stone-Weierstrass and in
   `L²(G, μ)`.
-/

public section

namespace PeterWeyl

open scoped InnerProductSpace ENNReal Topology
open MeasureTheory ContinuousMap

/-! ## Finite-dimensional continuous unitary representations -/

/-- A continuous unitary representation of a topological group `G` on a complex inner product
space `V`. -/
structure UnitaryRep (G : Type*) [Group G] [TopologicalSpace G]
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- The underlying group action by bounded linear operators. -/
  toFun : G → (V →L[ℂ] V)
  /-- The identity element acts as the identity operator. -/
  map_one' : toFun 1 = ContinuousLinearMap.id ℂ V
  /-- Group multiplication corresponds to operator composition. -/
  map_mul' : ∀ g h : G, toFun (g * h) = (toFun g).comp (toFun h)
  /-- Each operator preserves the inner product. -/
  unitary' : ∀ (g : G) (x y : V), ⟪toFun g x, toFun g y⟫_ℂ = ⟪x, y⟫_ℂ
  /-- The orbit maps `g ↦ ρ(g) v` are continuous. -/
  continuous_apply' : ∀ v : V, Continuous (fun g => toFun g v)

namespace UnitaryRep

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

instance : CoeFun (UnitaryRep G V) (fun _ => G → (V →L[ℂ] V)) :=
  ⟨UnitaryRep.toFun⟩

@[simp]
theorem map_one (ρ : UnitaryRep G V) : ρ 1 = ContinuousLinearMap.id ℂ V :=
  ρ.map_one'

@[simp]
theorem map_mul (ρ : UnitaryRep G V) (g h : G) : ρ (g * h) = (ρ g).comp (ρ h) :=
  ρ.map_mul' g h

@[simp]
theorem inner_apply (ρ : UnitaryRep G V) (g : G) (x y : V) :
    ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ρ.unitary' g x y

theorem continuous_apply (ρ : UnitaryRep G V) (v : V) :
    Continuous (fun g => ρ g v) :=
  ρ.continuous_apply' v

@[simp]
theorem inv_apply_apply (ρ : UnitaryRep G V) (g : G) (x : V) :
    ρ g⁻¹ (ρ g x) = x := by
  have h := DFunLike.congr_fun (ρ.map_mul g⁻¹ g) x
  rw [inv_mul_cancel, ρ.map_one] at h
  exact h.symm

@[simp]
theorem apply_inv_apply (ρ : UnitaryRep G V) (g : G) (x : V) :
    ρ g (ρ g⁻¹ x) = x := by
  have h := DFunLike.congr_fun (ρ.map_mul g g⁻¹) x
  rw [mul_inv_cancel, ρ.map_one] at h
  exact h.symm

theorem norm_apply (ρ : UnitaryRep G V) (g : G) (x : V) :
    ‖ρ g x‖ = ‖x‖ := by
  have h : (‖ρ g x‖ : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := by
    simpa [inner_self_eq_norm_sq] using ρ.inner_apply g x x
  have h0 : ‖ρ g x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (ρ g x), norm_nonneg x]

/-- Complete reducibility for unitary representations: the orthogonal complement of any
`ρ`-invariant submodule is also `ρ`-invariant. -/
theorem orthogonalComplement_invariant (ρ : UnitaryRep G V) (W : Submodule ℂ V)
    (hW : ∀ (g : G) {w : V}, w ∈ W → ρ g w ∈ W) :
    ∀ (g : G) {x : V}, x ∈ Wᗮ → ρ g x ∈ Wᗮ := by
  intro g x hx w hw
  rw [Submodule.mem_orthogonal] at hx
  have h1 : ⟪w, ρ g x⟫_ℂ = ⟪ρ g (ρ g⁻¹ w), ρ g x⟫_ℂ := by rw [ρ.apply_inv_apply]
  rw [h1, ρ.inner_apply]
  exact hx (ρ g⁻¹ w) (hW g⁻¹ hw)

/-- A matrix coefficient `g ↦ ⟪u, ρ(g) v⟫_ℂ` of a continuous unitary representation. -/
noncomputable def matrixCoeff (ρ : UnitaryRep G V) (u v : V) : C(G, ℂ) where
  toFun g := ⟪u, ρ g v⟫_ℂ
  continuous_toFun := continuous_const.inner (ρ.continuous_apply v)

@[simp]
theorem matrixCoeff_apply (ρ : UnitaryRep G V) (u v : V) (g : G) :
    ρ.matrixCoeff u v g = ⟪u, ρ g v⟫_ℂ := by
  simp [matrixCoeff]

end Basic

end UnitaryRep

/-! ## Star-subalgebra of matrix coefficients -/

section MatrixCoeffAlgebra

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- Predicate that `f : C(G, ℂ)` is a matrix coefficient of a finite-dimensional continuous
unitary representation of `G` on `EuclideanSpace ℂ (Fin d)`. -/
def IsMatrixCoeff (f : C(G, ℂ)) : Prop :=
  ∃ (d : ℕ) (ρ : UnitaryRep G (EuclideanSpace ℂ (Fin d)))
    (u v : EuclideanSpace ℂ (Fin d)), f = ρ.matrixCoeff u v

private theorem isMatrixCoeff_one : IsMatrixCoeff G (1 : C(G, ℂ)) := by
  refine ⟨1, ?_, WithLp.toLp 2 (fun _ => (1 : ℂ)),
    WithLp.toLp 2 (fun _ => (1 : ℂ)), ?_⟩
  · exact
      { toFun := fun _ => ContinuousLinearMap.id ℂ _
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        unitary' := fun _ _ _ => rfl
        continuous_apply' := fun _ => continuous_const }
  · ext g
    rw [UnitaryRep.matrixCoeff_apply]
    simp only [one_apply, ContinuousLinearMap.id_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
    simp

private noncomputable def conjVec {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i => star (v i))

private lemma conjVec_apply {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    conjVec v i = star (v i) := rfl

private lemma conjVec_conjVec {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    conjVec (conjVec v) = v := by
  ext i
  simp [conjVec_apply]

private lemma inner_conjVec {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪conjVec u, conjVec v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, conjVec, star_sum, star_mul']
  rfl

private noncomputable def conjLinearMap {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => conjVec (T (conjVec v))
      map_add' := fun x y => by
        have hadd : conjVec (x + y) = conjVec x + conjVec y := by
          ext j; simp [conjVec]
        ext i
        simp only [conjVec, WithLp.ofLp_toLp]
        rw [← conjVec, hadd, map_add]
        simp [conjVec]
      map_smul' := fun c x => by
        ext i
        have hsmul : conjVec (c • x) = star c • conjVec x := by
          ext j
          simp [conjVec, star_mul']
        change (conjVec (T (conjVec (c • x)))).ofLp i =
          c * (conjVec (T (conjVec x))).ofLp i
        rw [hsmul, map_smul]
        simp [conjVec, star_mul', mul_comm] }

private theorem isMatrixCoeff_star {f : C(G, ℂ)} (hf : IsMatrixCoeff G f) :
    IsMatrixCoeff G (star f) := by
  rcases hf with ⟨d, ρ, u, v, rfl⟩
  refine ⟨d, ?_, conjVec u, conjVec v, ?_⟩
  · refine
      { toFun := fun g => conjLinearMap (ρ g)
        map_one' := by
          ext x i
          simp [conjLinearMap, conjVec, UnitaryRep.map_one]
        map_mul' := fun g h => by
          ext x i
          simp [conjLinearMap, UnitaryRep.map_mul, conjVec]
        unitary' := fun g x y => by
          simp only [conjLinearMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, inner_conjVec, ρ.inner_apply, star_star]
        continuous_apply' := fun x => by
          have hcont : Continuous (fun g => ρ g (conjVec x)) := ρ.continuous_apply (conjVec x)
          have hconj : Continuous (fun v : EuclideanSpace ℂ (Fin d) => conjVec v) :=
            (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
              (continuous_pi fun i => continuous_star.comp (PiLp.continuous_apply 2 _ i))
          exact hconj.comp hcont }
  · ext g
    simp [UnitaryRep.matrixCoeff, conjLinearMap, inner_conjVec, conjVec_conjVec]

private noncomputable def kronVec {d₁ d₂ : ℕ}
    (v₁ : EuclideanSpace ℂ (Fin d₁)) (v₂ : EuclideanSpace ℂ (Fin d₂)) :
    EuclideanSpace ℂ (Fin (d₁ * d₂)) :=
  WithLp.toLp 2
    (fun k => v₁ (finProdFinEquiv.symm k).1 * v₂ (finProdFinEquiv.symm k).2)

private lemma inner_kronVec {d₁ d₂ : ℕ}
    (u₁ v₁ : EuclideanSpace ℂ (Fin d₁)) (u₂ v₂ : EuclideanSpace ℂ (Fin d₂)) :
    ⟪kronVec u₁ u₂, kronVec v₁ v₂⟫_ℂ = ⟪u₁, v₁⟫_ℂ * ⟪u₂, v₂⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, kronVec]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (finProdFinEquiv (i, j)).divNat = i :=
    congr_arg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))
  have h2 : (finProdFinEquiv (i, j)).modNat = j :=
    congr_arg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))
  rw [h1, h2]
  ring

private noncomputable def kronBasis {d₁ d₂ : ℕ}
    (T₁ : EuclideanSpace ℂ (Fin d₁) →L[ℂ] EuclideanSpace ℂ (Fin d₁))
    (T₂ : EuclideanSpace ℂ (Fin d₂) →L[ℂ] EuclideanSpace ℂ (Fin d₂)) :
    EuclideanSpace ℂ (Fin (d₁ * d₂)) →L[ℂ] EuclideanSpace ℂ (Fin (d₁ * d₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun k =>
        let (i, j) := finProdFinEquiv.symm k
        ∑ i' : Fin d₁, ∑ j' : Fin d₂,
          T₁ (EuclideanSpace.single i' 1) i * T₂ (EuclideanSpace.single j' 1) j *
            w (finProdFinEquiv (i', j'))
      map_add' := fun x y => by
        ext k
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext k
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring }

private lemma kronBasis_kronVec {d₁ d₂ : ℕ}
    (T₁ : EuclideanSpace ℂ (Fin d₁) →L[ℂ] EuclideanSpace ℂ (Fin d₁))
    (T₂ : EuclideanSpace ℂ (Fin d₂) →L[ℂ] EuclideanSpace ℂ (Fin d₂))
    (v₁ : EuclideanSpace ℂ (Fin d₁)) (v₂ : EuclideanSpace ℂ (Fin d₂)) :
    kronBasis T₁ T₂ (kronVec v₁ v₂) = kronVec (T₁ v₁) (T₂ v₂) := by
  ext k
  have hv₁ : v₁ = ∑ i' : Fin d₁, v₁ i' • EuclideanSpace.single i' (1 : ℂ) := by
    ext a
    simp [EuclideanSpace.single, Pi.single_apply]
  have hv₂ : v₂ = ∑ j' : Fin d₂, v₂ j' • EuclideanSpace.single j' (1 : ℂ) := by
    ext b
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hv₁, hv₂, map_sum, map_sum]
  simp [kronBasis, kronVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  have h1 : (finProdFinEquiv (j', i')).divNat = j' :=
    congr_arg Prod.fst (finProdFinEquiv.symm_apply_apply (j', i'))
  have h2 : (finProdFinEquiv (j', i')).modNat = i' :=
    congr_arg Prod.snd (finProdFinEquiv.symm_apply_apply (j', i'))
  rw [h1, h2]
  ring

private lemma kronBasis_id {d₁ d₂ : ℕ} :
    kronBasis (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d₁)))
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d₂))) =
    ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (d₁ * d₂))) := by
  ext w k
  simp [kronBasis, EuclideanSpace.single, Finset.sum_ite_eq]
  exact congr_arg w.ofLp (finProdFinEquiv.apply_symm_apply k)

private lemma kronBasis_comp {d₁ d₂ : ℕ}
    (T₁ S₁ : EuclideanSpace ℂ (Fin d₁) →L[ℂ] EuclideanSpace ℂ (Fin d₁))
    (T₂ S₂ : EuclideanSpace ℂ (Fin d₂) →L[ℂ] EuclideanSpace ℂ (Fin d₂)) :
    kronBasis (T₁.comp S₁) (T₂.comp S₂) = (kronBasis T₁ T₂).comp (kronBasis S₁ S₂) := by
  refine ContinuousLinearMap.ext fun w => ?_
  have hw : w = ∑ i : Fin d₁, ∑ j : Fin d₂,
      w (finProdFinEquiv (i, j)) •
        kronVec (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ)) := by
    ext k
    simp [kronVec, EuclideanSpace.single]
    exact congr_arg w.ofLp (finProdFinEquiv.apply_symm_apply k).symm
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, kronBasis_kronVec]

private lemma inner_kronBasis {d₁ d₂ : ℕ}
    (T₁ : EuclideanSpace ℂ (Fin d₁) →L[ℂ] EuclideanSpace ℂ (Fin d₁))
    (T₂ : EuclideanSpace ℂ (Fin d₂) →L[ℂ] EuclideanSpace ℂ (Fin d₂))
    (hT₁ : ∀ x y, ⟪T₁ x, T₁ y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hT₂ : ∀ x y, ⟪T₂ x, T₂ y⟫_ℂ = ⟪x, y⟫_ℂ)
    (x y : EuclideanSpace ℂ (Fin (d₁ * d₂))) :
    ⟪kronBasis T₁ T₂ x, kronBasis T₁ T₂ y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hx : x = ∑ i : Fin d₁, ∑ j : Fin d₂,
      x (finProdFinEquiv (i, j)) •
        kronVec (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ)) := by
    ext k
    simp [kronVec, EuclideanSpace.single]
    exact congr_arg x.ofLp (finProdFinEquiv.apply_symm_apply k).symm
  have hy : y = ∑ i' : Fin d₁, ∑ j' : Fin d₂,
      y (finProdFinEquiv (i', j')) •
        kronVec (EuclideanSpace.single i' (1 : ℂ)) (EuclideanSpace.single j' (1 : ℂ)) := by
    ext k
    simp [kronVec, EuclideanSpace.single]
    exact congr_arg y.ofLp (finProdFinEquiv.apply_symm_apply k).symm
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, map_smul, kronBasis_kronVec, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, inner_kronVec, hT₁, hT₂]

private theorem isMatrixCoeff_mul {f₁ f₂ : C(G, ℂ)}
    (hf₁ : IsMatrixCoeff G f₁) (hf₂ : IsMatrixCoeff G f₂) :
    IsMatrixCoeff G (f₁ * f₂) := by
  rcases hf₁ with ⟨d₁, ρ₁, u₁, v₁, rfl⟩
  rcases hf₂ with ⟨d₂, ρ₂, u₂, v₂, rfl⟩
  refine ⟨d₁ * d₂, ?_, kronVec u₁ u₂, kronVec v₁ v₂, ?_⟩
  · refine
      { toFun := fun g => kronBasis (ρ₁ g) (ρ₂ g)
        map_one' := by simp [kronBasis_id]
        map_mul' := fun g h => by simp [kronBasis_comp]
        unitary' := fun g x y => inner_kronBasis (ρ₁ g) (ρ₂ g) (ρ₁.inner_apply g) (ρ₂.inner_apply g) x y
        continuous_apply' := fun w => by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin (d₁ * d₂) => ℂ)).comp (continuous_pi fun k => ?_)
          dsimp only [kronBasis, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, WithLp.ofLp_toLp]
          have hsum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (F : ι → G → ℂ),
              (∀ a ∈ s, Continuous (F a)) → Continuous (fun g => ∑ a ∈ s, F a g) := by
            intro ι _ s F hF
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | @insert a s ha ih =>
              have h_ins : (fun g => ∑ b ∈ insert a s, F b g) =
                  (fun g => F a g + ∑ b ∈ s, F b g) := by
                ext g; exact Finset.sum_insert ha
              rw [h_ins]
              exact (hF a (Finset.mem_insert_self a s)).add
                (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))
          refine hsum Finset.univ _ fun i' _ => hsum Finset.univ _ fun j' _ => ?_
          have h1 : Continuous (fun g => ρ₁ g (EuclideanSpace.single i' 1) (finProdFinEquiv.symm k).1) :=
            (PiLp.continuous_apply 2 _ _).comp (ρ₁.continuous_apply _)
          have h2 : Continuous (fun g => ρ₂ g (EuclideanSpace.single j' 1) (finProdFinEquiv.symm k).2) :=
            (PiLp.continuous_apply 2 _ _).comp (ρ₂.continuous_apply _)
          exact (h1.mul h2).mul continuous_const }
  · ext g
    simp [UnitaryRep.matrixCoeff, kronBasis_kronVec, inner_kronVec]

/-- The unital `*-subalgebra` of `C(G, ℂ)` spanned by matrix coefficients of finite-dimensional
continuous unitary representations of `G`. -/
noncomputable def matrixCoeffSubalgebra : StarSubalgebra ℂ C(G, ℂ) where
  toSubalgebra :=
    { toSubsemiring :=
        { carrier := (Submodule.span ℂ { f : C(G, ℂ) | IsMatrixCoeff G f } : Set C(G, ℂ))
          mul_mem' := fun {a b} ha hb => by
            induction ha using Submodule.span_induction with
            | mem _ h =>
              induction hb using Submodule.span_induction with
              | mem _ h' => exact Submodule.subset_span (isMatrixCoeff_mul G h h')
              | zero => simp
              | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
              | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
            | zero => simp
            | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
            | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
          one_mem' := Submodule.subset_span (isMatrixCoeff_one G)
          add_mem' := fun ha hb => Submodule.add_mem _ ha hb
          zero_mem' := Submodule.zero_mem _ }
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span (isMatrixCoeff_one G)) }
  star_mem' := fun {a} ha => by
    induction ha using Submodule.span_induction with
    | mem _ h => exact Submodule.subset_span (isMatrixCoeff_star G h)
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [star_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star c) ih

/-- Every matrix coefficient of any finite-dimensional continuous unitary representation lies in
`matrixCoeffSubalgebra G`. -/
theorem matrixCoeff_mem_subalgebra {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : UnitaryRep G V) (u v : V) :
    ρ.matrixCoeff u v ∈ matrixCoeffSubalgebra G := by
  let b := stdOrthonormalBasis ℂ V
  let e : EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) ≃ₗᵢ[ℂ] V := b.repr.symm
  let ρ' : UnitaryRep G (EuclideanSpace ℂ (Fin (Module.finrank ℂ V))) :=
    { toFun := fun g => e.symm.toContinuousLinearMap.comp
        ((ρ g).comp e.toContinuousLinearMap)
      map_one' := by
        ext x
        simp [UnitaryRep.map_one]
      map_mul' := fun g h => by
        ext x
        simp [UnitaryRep.map_mul]
      unitary' := fun g x y => by
        simp [e.symm.inner_map_map, ρ.inner_apply, e.inner_map_map]
      continuous_apply' := fun x =>
        e.symm.continuous.comp (ρ.continuous_apply (e x)) }
  have hmem : IsMatrixCoeff G (ρ'.matrixCoeff (e.symm u) (e.symm v)) :=
    ⟨Module.finrank ℂ V, ρ', e.symm u, e.symm v, rfl⟩
  have heq : ρ.matrixCoeff u v = ρ'.matrixCoeff (e.symm u) (e.symm v) := by
    ext g
    simp [ρ', UnitaryRep.matrixCoeff, e.symm.inner_map_map]
  rw [heq]
  exact Submodule.subset_span hmem

end MatrixCoeffAlgebra

/-! ## Haar probability measure on compact groups -/

section HaarCompact

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The normalized Haar probability measure on a compact Hausdorff topological group `G`. -/
noncomputable def haarProbMeasure : Measure G :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, ⟨1, by simp⟩⟩

instance : IsProbabilityMeasure (haarProbMeasure G) where
  measure_univ := Measure.haarMeasure_self

instance : Measure.IsHaarMeasure (haarProbMeasure G) :=
  Measure.isHaarMeasure_haarMeasure _

instance : Measure.IsMulLeftInvariant (haarProbMeasure G) :=
  Measure.isMulLeftInvariant_haarMeasure _

instance : (haarProbMeasure G).Regular :=
  Measure.regular_haarMeasure

instance : Measure.IsMulRightInvariant (haarProbMeasure G) := by
  constructor
  intro g
  let μ := haarProbMeasure G
  let ν : Measure G := μ.map (· * g)
  have hcont : Continuous (fun x : G => x * g) := continuous_mul_const g
  have hmeas : Measurable (fun x : G => x * g) := hcont.measurable
  have hleft : Measure.IsMulLeftInvariant ν := by
    constructor
    intro a
    rw [Measure.map_map (continuous_const_mul a).measurable hmeas]
    have hcomp : (fun x : G => a * x) ∘ (fun x : G => x * g) =
        (fun x : G => x * g) ∘ (fun x : G => a * x) := by
      ext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_mul a).measurable,
      map_mul_left_eq_self μ a]
  have hfin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
        exact ENNReal.one_lt_top⟩
  have hreg : ν.Regular :=
    Measure.Regular.map (Homeomorph.mulRight g)
  have hc : ν = Measure.haarScalarFactor ν μ • μ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular ν μ
  have huniv : ν Set.univ = 1 := by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc1 : Measure.haarScalarFactor ν μ = 1 := by
    have h := congr_arg (fun m : Measure G => m Set.univ) hc
    simp only [smul_apply, measure_univ, huniv, ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  have hν : ν = μ := by rw [hc, hc1, one_smul]
  exact hν

instance : Measure.IsInvInvariant (haarProbMeasure G) := by
  constructor
  let μ := haarProbMeasure G
  let ν : Measure G := μ.inv
  have hleft : Measure.IsMulLeftInvariant ν := by
    constructor
    intro a
    dsimp only [ν]
    rw [Measure.inv_def, Measure.map_map (continuous_const_mul a).measurable continuous_inv.measurable]
    have hcomp : (fun x : G => a * x) ∘ (fun x : G => x⁻¹) =
        (fun x : G => x⁻¹) ∘ (fun x : G => x * a⁻¹) := by
      ext x; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_mul_const a⁻¹).measurable,
      map_mul_right_eq_self μ a⁻¹]
  have hfin : IsFiniteMeasure ν :=
    ⟨by dsimp only [ν]
        rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]
        exact ENNReal.one_lt_top⟩
  have hreg : ν.Regular := by
    dsimp only [ν]
    rw [Measure.inv_def]
    exact Measure.Regular.map (Homeomorph.inv G)
  have hc : ν = Measure.haarScalarFactor ν μ • μ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular ν μ
  have huniv : ν Set.univ = 1 := by
    dsimp only [ν]
    rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hc1 : Measure.haarScalarFactor ν μ = 1 := by
    have h := congr_arg (fun m : Measure G => m Set.univ) hc
    simp only [smul_apply, measure_univ, huniv, ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  have hν : ν = μ := by rw [hc, hc1, one_smul]
  exact hν

end HaarCompact

/-! ## Right regular representation and compact convolution operators -/

section Convolution

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
private theorem measurePreserving_mulRight (g : G) :
    MeasurePreserving (· * g) (haarProbMeasure G) (haarProbMeasure G) where
  measurable := (continuous_mul_const g).measurable
  map_eq := map_mul_right_eq_self (haarProbMeasure G) g

omit [T2Space G] in
private theorem measurePreserving_inv :
    MeasurePreserving Inv.inv (haarProbMeasure G) (haarProbMeasure G) where
  measurable := continuous_inv.measurable
  map_eq := by
    rw [← Measure.inv_def]
    exact Measure.inv_eq_self (μ := haarProbMeasure G)

/-- The right regular unitary representation of `G` on `L²(G, haarProbMeasure G)`. -/
noncomputable def rightRegularRep :
    UnitaryRep G (Lp ℂ 2 (haarProbMeasure G)) where
  toFun g := (Lp.compMeasurePreservingₗᵢ ℂ (· * g) (measurePreserving_mulRight G g)).toContinuousLinearMap
  map_one' := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    have hcoe := Lp.coeFn_compMeasurePreserving f (measurePreserving_mulRight G 1)
    filter_upwards [hcoe] with x hx
    change (Lp.compMeasurePreserving (· * 1) (measurePreserving_mulRight G 1) f) x = f x
    simpa using hx
  map_mul' g h := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving f (measurePreserving_mulRight G (g * h))
    have h2 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (· * h) (measurePreserving_mulRight G h) f)
      (measurePreserving_mulRight G g)
    have h3 := Lp.coeFn_compMeasurePreserving f (measurePreserving_mulRight G h)
    filter_upwards [h1, (measurePreserving_mulRight G g).quasiMeasurePreserving.ae h3, h2] with x hx1 hx3 hx2
    change (Lp.compMeasurePreserving (· * (g * h)) (measurePreserving_mulRight G (g * h)) f) x =
      (Lp.compMeasurePreserving (· * g) (measurePreserving_mulRight G g)
        (Lp.compMeasurePreserving (· * h) (measurePreserving_mulRight G h) f)) x
    dsimp only [Function.comp_apply] at hx1 hx2 hx3
    rw [hx1, hx2, hx3, mul_assoc]
  unitary' g x y := by
    simp only [LinearIsometry.coe_toContinuousLinearMap]
    exact (Lp.compMeasurePreservingₗᵢ ℂ (· * g) (measurePreserving_mulRight G g)).inner_map_map x y
  continuous_apply' f := by
    let φ : G → C(G, G) := fun g => ⟨(· * g), continuous_mul_const g⟩
    have hφ : Continuous φ :=
      ContinuousMap.continuous_of_continuous_uncurry φ (continuous_snd.mul continuous_fst)
    exact (continuous_const : Continuous (fun _ : G => f)).compMeasurePreservingLp
      hφ (fun g => measurePreserving_mulRight G g) (by norm_num)

variable {G}

omit [T2Space G] in
private lemma l2_integral_norm_le (f : Lp ℂ 2 (haarProbMeasure G)) :
    ∫ y, ‖f y‖ ∂(haarProbMeasure G) ≤ ‖f‖ := by
  let μ := haarProbMeasure G
  have hf_mem : MemLp (fun y => ‖f y‖) (ENNReal.ofReal 2) μ := by
    norm_num; exact (Lp.memLp f).norm
  have h1_mem : MemLp (fun _ : G => (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    norm_num; exact memLp_const 1
  have hle := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => norm_nonneg _) h1_mem hf_mem
  have h1 : (∫ _ : G, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = 1 := by simp
  have h2_sq : ∫ y : G, ‖f y‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
    have h := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def f f)
    have hint : Integrable (fun y => ⟪f y, f y⟫_ℂ) μ := L2.integrable_inner f f
    rw [← integral_re hint] at h
    simp only [inner_self_eq_norm_sq] at h
    exact h.symm
  have h2 : (∫ y : G, ‖f y‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖f‖ := by
    simp only [Real.rpow_two, one_div]
    rw [h2_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  calc ∫ y, ‖f y‖ ∂μ
      = ∫ y, (1 : ℝ) * ‖f y‖ ∂μ := by simp
    _ ≤ (∫ y, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ y, ‖f y‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hle
    _ = ‖f‖ := by rw [h1, h2, one_mul]

omit [T2Space G] in
private lemma l2_integrable_norm (f : Lp ℂ 2 (haarProbMeasure G)) :
    Integrable (fun y => ‖f y‖) (haarProbMeasure G) := by
  have hf_mem : MemLp (fun y => ‖f y‖) 2 (haarProbMeasure G) := (Lp.memLp f).norm
  exact hf_mem.integrable one_le_two

omit [T2Space G] in
private lemma conv_integrand_integrable (κ : C(G, ℂ)) (f : Lp ℂ 2 (haarProbMeasure G)) (x : G) :
    Integrable (fun y => κ (x * y⁻¹) * f y) (haarProbMeasure G) := by
  let μ := haarProbMeasure G
  have hκ_mem : MemLp (fun y => κ (x * y⁻¹)) 2 μ :=
    MemLp.of_bound (κ.continuous.comp (continuous_const.mul continuous_inv)).aestronglyMeasurable
      ‖κ‖ (ae_of_all _ fun y => κ.norm_coe_le_norm (x * y⁻¹))
  have hf_mem : MemLp f 2 μ := Lp.memLp f
  exact hκ_mem.integrable_mul hf_mem

/-- The continuous function `(κ * f)(x) = ∫ y, κ(x * y⁻¹) * f(y) ∂μ` for `κ ∈ C(G, ℂ)` and
`f ∈ L²(G, μ)`. -/
noncomputable def convFun (κ : C(G, ℂ)) (f : Lp ℂ 2 (haarProbMeasure G)) : C(G, ℂ) where
  toFun x := ∫ y, κ (x * y⁻¹) * f y ∂(haarProbMeasure G)
  continuous_toFun := by
    rw [Metric.continuous_iff']
    intro x₀ ε hε
    let δ : ℝ := ε / (‖f‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hcont : Continuous (fun p : G × G => κ (p.1 * p.2⁻¹)) :=
      κ.continuous.comp (continuous_fst.mul continuous_snd.inv)
    have hcover : ∀ y : G, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y, IsOpen V ∧
        ∀ x ∈ U, ∀ z ∈ V, ‖κ (x * z⁻¹) - κ (x₀ * z⁻¹)‖ < δ := by
      intro y
      have hmem : {p : G × G | ‖κ (p.1 * p.2⁻¹) - κ (x₀ * y⁻¹)‖ < δ / 2} ∈ 𝓝 (x₀, y) :=
        (hcont.sub continuous_const).norm.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by simpa using half_pos hδ))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      rcases hmem with ⟨U, hU, V', hV', hUV⟩
      rcases mem_nhds_iff.mp hV' with ⟨V, hVV', hVopen, hyV⟩
      refine ⟨U, hU, V, hVopen.mem_nhds hyV, hVopen, fun x hx z hz => ?_⟩
      have h1 : ‖κ (x * z⁻¹) - κ (x₀ * y⁻¹)‖ < δ / 2 :=
        hUV (Set.mk_mem_prod hx (hVV' hz))
      have h2 : ‖κ (x₀ * z⁻¹) - κ (x₀ * y⁻¹)‖ < δ / 2 :=
        hUV (Set.mk_mem_prod (mem_of_mem_nhds hU) (hVV' hz))
      calc ‖κ (x * z⁻¹) - κ (x₀ * z⁻¹)‖
          = ‖(κ (x * z⁻¹) - κ (x₀ * y⁻¹)) - (κ (x₀ * z⁻¹) - κ (x₀ * y⁻¹))‖ := by ring_nf
        _ ≤ ‖κ (x * z⁻¹) - κ (x₀ * y⁻¹)‖ + ‖κ (x₀ * z⁻¹) - κ (x₀ * y⁻¹)‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    choose U hU V hV hVopen hUV using hcover
    rcases isCompact_univ.elim_finite_subcover V hVopen (fun y _ => Set.mem_iUnion.mpr ⟨y, mem_of_mem_nhds (hV y)⟩) with ⟨t, ht⟩
    have hU_mem : (⋂ y ∈ t, U y) ∈ 𝓝 x₀ :=
      (Filter.biInter_mem (Finset.finite_toSet t)).mpr fun y _ => hU y
    filter_upwards [hU_mem] with x hx
    have hpt : ∀ z : G, ‖(κ (x * z⁻¹) - κ (x₀ * z⁻¹)) * f z‖ ≤ δ * ‖f z‖ := by
      intro z
      have hz : z ∈ ⋃ y ∈ t, V y := ht (Set.mem_univ z)
      simp only [Set.mem_iUnion, exists_prop] at hz
      rcases hz with ⟨y, hy, hzV⟩
      have hxU : x ∈ U y := (Set.mem_iInter₂.mp hx) y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt (hUV y x hxU z hzV)) (norm_nonneg _)
    calc dist (∫ y, κ (x * y⁻¹) * f y ∂(haarProbMeasure G))
          (∫ y, κ (x₀ * y⁻¹) * f y ∂(haarProbMeasure G))
        = ‖(∫ y, κ (x * y⁻¹) * f y ∂(haarProbMeasure G)) -
            (∫ y, κ (x₀ * y⁻¹) * f y ∂(haarProbMeasure G))‖ := dist_eq_norm _ _
      _ = ‖∫ y, (κ (x * y⁻¹) - κ (x₀ * y⁻¹)) * f y ∂(haarProbMeasure G)‖ := by
          rw [← integral_sub (conv_integrand_integrable κ f x) (conv_integrand_integrable κ f x₀)]
          simp_rw [sub_mul]
      _ ≤ ∫ y, ‖(κ (x * y⁻¹) - κ (x₀ * y⁻¹)) * f y‖ ∂(haarProbMeasure G) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, δ * ‖f y‖ ∂(haarProbMeasure G) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((l2_integrable_norm f).const_mul δ) (ae_of_all _ hpt)
      _ = δ * ∫ y, ‖f y‖ ∂(haarProbMeasure G) := integral_const_mul δ _
      _ ≤ δ * ‖f‖ := mul_le_mul_of_nonneg_left (l2_integral_norm_le f) hδ.le
      _ < δ * (‖f‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε := div_mul_cancel₀ ε (by positivity)

omit [T2Space G] in
private lemma convFun_add (κ : C(G, ℂ)) (f g : Lp ℂ 2 (haarProbMeasure G)) :
    convFun κ (f + g) = convFun κ f + convFun κ g := by
  ext x
  simp only [convFun, coe_mk, add_apply]
  have hadd : (fun y => κ (x * y⁻¹) * (f + g) y) =ᵐ[haarProbMeasure G]
      (fun y => κ (x * y⁻¹) * f y + κ (x * y⁻¹) * g y) := by
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy]
    simp [mul_add]
  rw [integral_congr_ae hadd, integral_add (conv_integrand_integrable κ f x)
    (conv_integrand_integrable κ g x)]

omit [T2Space G] in
private lemma convFun_smul (κ : C(G, ℂ)) (c : ℂ) (f : Lp ℂ 2 (haarProbMeasure G)) :
    convFun κ (c • f) = c • convFun κ f := by
  ext x
  simp only [convFun, coe_mk, smul_apply, smul_eq_mul]
  have hsmul : (fun y => κ (x * y⁻¹) * (c • f) y) =ᵐ[haarProbMeasure G]
      (fun y => c * (κ (x * y⁻¹) * f y)) := by
    filter_upwards [Lp.coeFn_smul c f] with y hy
    simp [hy]
    ring
  rw [integral_congr_ae hsmul, integral_const_mul]

omit [T2Space G] in
private lemma norm_convFun_apply_le (κ : C(G, ℂ)) (f : Lp ℂ 2 (haarProbMeasure G)) (x : G) :
    ‖convFun κ f x‖ ≤ ‖κ‖ * ‖f‖ := by
  calc ‖∫ y, κ (x * y⁻¹) * f y ∂(haarProbMeasure G)‖
      ≤ ∫ y, ‖κ (x * y⁻¹) * f y‖ ∂(haarProbMeasure G) := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖κ‖ * ‖f y‖ ∂(haarProbMeasure G) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((l2_integrable_norm f).const_mul ‖κ‖) (ae_of_all _ fun y => ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (κ.norm_coe_le_norm _) (norm_nonneg _)
    _ = ‖κ‖ * ∫ y, ‖f y‖ ∂(haarProbMeasure G) := integral_const_mul _ _
    _ ≤ ‖κ‖ * ‖f‖ := mul_le_mul_of_nonneg_left (l2_integral_norm_le f) (norm_nonneg _)

omit [T2Space G] in
private lemma norm_continuousMap_toLp_le (g : C(G, ℂ)) :
    ‖ContinuousMap.toLp 2 (haarProbMeasure G) ℂ g‖ ≤ ‖g‖ := by
  let μ := haarProbMeasure G
  have hsq : ‖ContinuousMap.toLp 2 μ ℂ g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    have h := congr_arg (RCLike.re (K := ℂ))
      (L2.inner_def (ContinuousMap.toLp 2 μ ℂ g) (ContinuousMap.toLp 2 μ ℂ g))
    have hint : Integrable (fun y => ⟪(ContinuousMap.toLp 2 μ ℂ g) y,
        (ContinuousMap.toLp 2 μ ℂ g) y⟫_ℂ) μ := L2.integrable_inner _ _
    rw [← integral_re hint] at h
    simp only [inner_self_eq_norm_sq] at h
    have hcoe : (fun y => ‖(ContinuousMap.toLp 2 μ ℂ g) y‖ ^ 2) =ᵐ[μ] (fun y => ‖g y‖ ^ 2) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g] with y hy
      rw [hy]
    rw [h, integral_congr_ae hcoe]
    calc ∫ y, ‖g y‖ ^ 2 ∂μ
        ≤ ∫ _ : G, ‖g‖ ^ 2 ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            (integrable_const _) (ae_of_all _ fun y => ?_)
          exact pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm y) 2
      _ = ‖g‖ ^ 2 := by simp
  nlinarith [norm_nonneg (ContinuousMap.toLp 2 μ ℂ g), norm_nonneg g]

/-- The convolution operator `f ↦ κ * f` on `L²(G, haarProbMeasure G)` for a continuous kernel
`κ : C(G, ℂ)`. -/
noncomputable def convOp (κ : C(G, ℂ)) :
    Lp ℂ 2 (haarProbMeasure G) →L[ℂ] Lp ℂ 2 (haarProbMeasure G) :=
  LinearMap.mkContinuous
    { toFun := fun f => ContinuousMap.toLp 2 (haarProbMeasure G) ℂ (convFun κ f)
      map_add' := fun f g => by rw [convFun_add, map_add]
      map_smul' := fun c f => by rw [convFun_smul, map_smul]; rfl }
    ‖κ‖
    (fun f => by
      refine (norm_continuousMap_toLp_le _).trans ?_
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg κ) (norm_nonneg f))]
      exact norm_convFun_apply_le κ f)

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_nhds_forall_kernel_sub_lt (κ : C(G, ℂ)) (x₀ : G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ z : G, ‖κ (x * z⁻¹) - κ (x₀ * z⁻¹)‖ < δ := by
  have hcont : Continuous (fun p : G × G => κ (p.1 * p.2⁻¹)) :=
    κ.continuous.comp (continuous_fst.mul continuous_snd.inv)
  have hcover : ∀ y : G, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y, IsOpen V ∧
      ∀ x ∈ U, ∀ z ∈ V, ‖κ (x * z⁻¹) - κ (x₀ * z⁻¹)‖ < δ := by
    intro y
    have hmem : {p : G × G | ‖κ (p.1 * p.2⁻¹) - κ (x₀ * y⁻¹)‖ < δ / 2} ∈ 𝓝 (x₀, y) :=
      (hcont.sub continuous_const).norm.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using half_pos hδ))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨U, hU, V', hV', hUV⟩
    rcases mem_nhds_iff.mp hV' with ⟨V, hVV', hVopen, hyV⟩
    refine ⟨U, hU, V, hVopen.mem_nhds hyV, hVopen, fun x hx z hz => ?_⟩
    have h1 : ‖κ (x * z⁻¹) - κ (x₀ * y⁻¹)‖ < δ / 2 :=
      hUV (Set.mk_mem_prod hx (hVV' hz))
    have h2 : ‖κ (x₀ * z⁻¹) - κ (x₀ * y⁻¹)‖ < δ / 2 :=
      hUV (Set.mk_mem_prod (mem_of_mem_nhds hU) (hVV' hz))
    calc ‖κ (x * z⁻¹) - κ (x₀ * z⁻¹)‖
        = ‖(κ (x * z⁻¹) - κ (x₀ * y⁻¹)) - (κ (x₀ * z⁻¹) - κ (x₀ * y⁻¹))‖ := by ring_nf
      _ ≤ ‖κ (x * z⁻¹) - κ (x₀ * y⁻¹)‖ + ‖κ (x₀ * z⁻¹) - κ (x₀ * y⁻¹)‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  choose U hU V hV hVopen hUV using hcover
  rcases isCompact_univ.elim_finite_subcover V hVopen
    (fun y _ => Set.mem_iUnion.mpr ⟨y, mem_of_mem_nhds (hV y)⟩) with ⟨t, ht⟩
  refine ⟨⋂ y ∈ t, U y, (Filter.biInter_mem (Finset.finite_toSet t)).mpr fun y _ => hU y,
    fun x hx z => ?_⟩
  have hz : z ∈ ⋃ y ∈ t, V y := ht (Set.mem_univ z)
  simp only [Set.mem_iUnion, exists_prop] at hz
  rcases hz with ⟨y, hy, hzV⟩
  exact hUV y x ((Set.mem_iInter₂.mp hx) y hy) z hzV

omit [T2Space G] in
private theorem isCompactOperator_convOp (κ : C(G, ℂ)) :
    IsCompactOperator (convOp κ) := by
  refine (isCompactOperator_iff_isCompact_closure_image_ball
    (f := (convOp κ).toLinearMap) (r := 1) zero_lt_one).mpr ?_
  let A : Set (BoundedContinuousFunction G ℂ) :=
    (fun f : Lp ℂ 2 (haarProbMeasure G) => BoundedContinuousFunction.mkOfCompact (convFun κ f)) ''
      Metric.ball 0 1
  have hA_compact : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) ‖κ‖)
      (isCompact_closedBall 0 ‖κ‖) A ?_ ?_
    · rintro _ x ⟨f, hf, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hf1 : ‖f‖ < 1 := by simpa using hf
      exact (norm_convFun_apply_le κ f x).trans
        (mul_le_of_le_one_right (norm_nonneg κ) hf1.le)
    · intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      rcases exists_nhds_forall_kernel_sub_lt κ x₀ hε with ⟨U, hU, hU_bound⟩
      filter_upwards [hU] with x hx ⟨_, f, hf, rfl⟩
      have hf1 : ‖f‖ < 1 := by simpa using hf
      rw [dist_eq_norm]
      change ‖convFun κ f x₀ - convFun κ f x‖ < ε
      rw [norm_sub_rev]
      have hsub : ‖convFun κ f x - convFun κ f x₀‖ ≤
          ∫ y, ‖κ (x * y⁻¹) - κ (x₀ * y⁻¹)‖ * ‖f y‖ ∂(haarProbMeasure G) := by
        dsimp only [convFun, coe_mk]
        rw [← integral_sub (conv_integrand_integrable κ f x) (conv_integrand_integrable κ f x₀)]
        have heq : (fun y => κ (x * y⁻¹) * f y - κ (x₀ * y⁻¹) * f y) =
            (fun y => (κ (x * y⁻¹) - κ (x₀ * y⁻¹)) * f y) := by
          funext y; ring
        rw [heq]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        congr 1; funext y; exact norm_mul _ _
      by_cases hf0 : ‖f‖ = 0
      · have h0 : ∫ y, ‖κ (x * y⁻¹) - κ (x₀ * y⁻¹)‖ * ‖f y‖ ∂(haarProbMeasure G) ≤
            (2 * ‖κ‖) * ‖f‖ := by
          calc ∫ y, ‖κ (x * y⁻¹) - κ (x₀ * y⁻¹)‖ * ‖f y‖ ∂(haarProbMeasure G)
              ≤ ∫ y, (2 * ‖κ‖) * ‖f y‖ ∂(haarProbMeasure G) := by
                refine integral_mono_of_nonneg
                  (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  ((l2_integrable_norm f).const_mul (2 * ‖κ‖))
                  (ae_of_all _ fun y => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
                calc ‖κ (x * y⁻¹) - κ (x₀ * y⁻¹)‖
                    ≤ ‖κ (x * y⁻¹)‖ + ‖κ (x₀ * y⁻¹)‖ := norm_sub_le _ _
                  _ ≤ ‖κ‖ + ‖κ‖ := add_le_add (κ.norm_coe_le_norm _) (κ.norm_coe_le_norm _)
                  _ = 2 * ‖κ‖ := by ring
            _ = (2 * ‖κ‖) * ∫ y, ‖f y‖ ∂(haarProbMeasure G) := integral_const_mul _ _
            _ ≤ (2 * ‖κ‖) * ‖f‖ := mul_le_mul_of_nonneg_left (l2_integral_norm_le f) (by positivity)
        have : ‖convFun κ f x - convFun κ f x₀‖ ≤ 0 := by
          calc ‖convFun κ f x - convFun κ f x₀‖ ≤ (2 * ‖κ‖) * ‖f‖ := hsub.trans h0
            _ = 0 := by simp [hf0]
        linarith
      · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
        rcases exists_nhds_forall_kernel_sub_lt κ x₀ hε with ⟨_, _, _⟩
        have hpt : ∀ y : G, ‖κ (x * y⁻¹) - κ (x₀ * y⁻¹)‖ * ‖f y‖ ≤ ε * ‖f y‖ := fun y =>
          mul_le_mul_of_nonneg_right (le_of_lt (hU_bound x hx y)) (norm_nonneg _)
        have hle : ∫ y, ‖κ (x * y⁻¹) - κ (x₀ * y⁻¹)‖ * ‖f y‖ ∂(haarProbMeasure G) ≤
            ε * ‖f‖ := by
          calc ∫ y, ‖κ (x * y⁻¹) - κ (x₀ * y⁻¹)‖ * ‖f y‖ ∂(haarProbMeasure G)
              ≤ ∫ y, ε * ‖f y‖ ∂(haarProbMeasure G) :=
                integral_mono_of_nonneg
                  (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  ((l2_integrable_norm f).const_mul ε) (ae_of_all _ hpt)
            _ = ε * ∫ y, ‖f y‖ ∂(haarProbMeasure G) := integral_const_mul _ _
            _ ≤ ε * ‖f‖ := mul_le_mul_of_nonneg_left (l2_integral_norm_le f) hε.le
        calc ‖convFun κ f x - convFun κ f x₀‖ ≤ ε * ‖f‖ := hsub.trans hle
          _ < ε * 1 := mul_lt_mul_of_pos_left hf1 hε
          _ = ε := mul_one ε
  let T : BoundedContinuousFunction G ℂ →L[ℂ] Lp ℂ 2 (haarProbMeasure G) :=
    BoundedContinuousFunction.toLp 2 (haarProbMeasure G) ℂ
  have hT_compact : IsCompact (T '' closure A) := hA_compact.image T.continuous
  have himg : convOp κ '' Metric.ball 0 1 ⊆ T '' closure A := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨BoundedContinuousFunction.mkOfCompact (convFun κ f), subset_closure ⟨f, hf, rfl⟩, rfl⟩
  exact hT_compact.of_isClosed_subset isClosed_closure
    (closure_minimal himg hT_compact.isClosed)

private lemma stronglyMeasurable_prod_of_continuous (F : C(G × G, ℂ)) :
    StronglyMeasurable F := by
  let S : StarSubalgebra ℂ C(G × G, ℂ) :=
    { toSubalgebra :=
        { toSubsemiring :=
            { carrier := (Submodule.span ℂ { h : C(G × G, ℂ) |
                ∃ f g : C(G, ℂ), h = f.comp ContinuousMap.fst * g.comp ContinuousMap.snd } :
                Set C(G × G, ℂ))
              mul_mem' := fun {a b} ha hb => by
                induction ha using Submodule.span_induction with
                | mem _ h =>
                  rcases h with ⟨f₁, g₁, rfl⟩
                  induction hb using Submodule.span_induction with
                  | mem _ h' =>
                    rcases h' with ⟨f₂, g₂, rfl⟩
                    refine Submodule.subset_span ⟨f₁ * f₂, g₁ * g₂, ?_⟩
                    ext p; simp; ring
                  | zero => simp
                  | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
                  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
                | zero => simp
                | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
                | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
              one_mem' := Submodule.subset_span ⟨1, 1, by ext p; simp⟩
              add_mem' := fun ha hb => Submodule.add_mem _ ha hb
              zero_mem' := Submodule.zero_mem _ }
          algebraMap_mem' := fun c => by
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, 1, by ext p; simp⟩) }
      star_mem' := fun {a} ha => by
        induction ha using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨f, g, rfl⟩
          refine Submodule.subset_span ⟨star f, star g, ?_⟩
          ext p; simp [star_mul']
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [star_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c _ _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star c) ih }
  have hsep : S.SeparatesPoints := by
    intro p q hpq
    by_cases h1 : p.1 ≠ q.1
    · rcases exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := p.1))
        (isClosed_singleton (x := q.1)) (by simp [h1]) with ⟨f₀, hf₀⟩
      let f : C(G, ℂ) := ⟨fun x => (f₀ x : ℂ), Complex.continuous_ofReal.comp f₀.continuous⟩
      refine ⟨f.comp ContinuousMap.fst, ⟨f.comp ContinuousMap.fst,
        Submodule.subset_span ⟨f, 1, by ext r; simp⟩, rfl⟩, ?_⟩
      simp [f, hf₀.1 (Set.mem_singleton _), hf₀.2.1 (Set.mem_singleton _)]
    · have h2 : p.2 ≠ q.2 := by
        intro h2eq
        exact hpq (Prod.ext (not_not.mp h1) h2eq)
      rcases exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := p.2))
        (isClosed_singleton (x := q.2)) (by simp [h2]) with ⟨g₀, hg₀⟩
      let g : C(G, ℂ) := ⟨fun y => (g₀ y : ℂ), Complex.continuous_ofReal.comp g₀.continuous⟩
      refine ⟨g.comp ContinuousMap.snd, ⟨g.comp ContinuousMap.snd,
        Submodule.subset_span ⟨1, g, by ext r; simp⟩, rfl⟩, ?_⟩
      simp [g, hg₀.1 (Set.mem_singleton _), hg₀.2.1 (Set.mem_singleton _)]
  have htop : S.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
  have hmem : F ∈ (S.topologicalClosure : Set C(G × G, ℂ)) := by
    rw [htop]; trivial
  have hseq : ∃ u : ℕ → C(G × G, ℂ), (∀ n, u n ∈ S) ∧
      Filter.Tendsto (fun n => u n) Filter.atTop (𝓝 F) := by
    change F ∈ closure (S : Set C(G × G, ℂ)) at hmem
    exact mem_closure_iff_seq_limit.mp hmem
  rcases hseq with ⟨u, huS, hu⟩
  have hu_sm : ∀ n, StronglyMeasurable (u n) := by
    intro n
    have hn : u n ∈ S := huS n
    change u n ∈ Submodule.span ℂ _ at hn
    generalize hfn : u n = fn at hn
    clear hfn
    induction hn using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨f, g, rfl⟩
      exact ((f.continuous.measurable.comp measurable_fst).mul
        (g.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    | zero => exact stronglyMeasurable_zero
    | add _ _ _ _ ih₁ ih₂ => exact ih₁.add ih₂
    | smul c _ _ ih => exact ih.const_smul c
  refine stronglyMeasurable_of_tendsto Filter.atTop hu_sm ?_
  rw [tendsto_pi_nhds]
  intro p
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (u n - F).norm_coe_le_norm p) ?_
  have hdist := tendsto_iff_dist_tendsto_zero.mp hu
  simp_rw [dist_eq_norm] at hdist
  exact hdist

private theorem isSymmetric_convOp (κ : C(G, ℂ)) (hκ : ∀ x : G, κ x⁻¹ = star (κ x)) :
    (convOp κ).IsSymmetric := by
  intro f h
  let μ := haarProbMeasure G
  have hLHS : ⟪convOp κ f, h⟫_ℂ =
      ∫ x, (∫ y, star (κ (x * y⁻¹)) * star (f y) ∂μ) * h x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (convFun κ f)] with x hx
    simp only [RCLike.inner_apply, starRingEnd_apply]
    have hval : (convOp κ f) x = convFun κ f x := hx
    rw [hval, mul_comm]
    simp only [convFun, coe_mk]
    rw [← starRingEnd_apply, ← integral_conj]
    congr 1; congr 1; funext y
    simp
  have hRHS : ⟪f, convOp κ h⟫_ℂ =
      ∫ y, star (f y) * (∫ x, κ (y * x⁻¹) * h x ∂μ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (convFun κ h)] with y hy
    simp only [RCLike.inner_apply, starRingEnd_apply]
    have hval : (convOp κ h) y = convFun κ h y := hy
    rw [hval, mul_comm]
    rfl
  have hint : Integrable (fun p : G × G => star (κ (p.1 * p.2⁻¹)) * star (f p.2) * h p.1)
      (μ.prod μ) := by
    have hf_mem : MemLp (fun p : G × G => star (f p.2)) 2 (μ.prod μ) :=
      ((Lp.memLp f).star).comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
    have hh_mem : MemLp (fun p : G × G => h p.1) 2 (μ.prod μ) :=
      (Lp.memLp h).comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
    have hprod_int : Integrable (fun p : G × G => star (f p.2) * h p.1) (μ.prod μ) :=
      hf_mem.integrable_mul hh_mem
    let hκ_cont : C(G × G, ℂ) :=
      ⟨fun p => star (κ (p.1 * p.2⁻¹)),
        continuous_star.comp (κ.continuous.comp (continuous_fst.mul continuous_snd.inv))⟩
    have hκ_meas : AEStronglyMeasurable hκ_cont (μ.prod μ) :=
      (stronglyMeasurable_prod_of_continuous hκ_cont).aestronglyMeasurable
    have hmul : Integrable (fun p => hκ_cont p * (star (f p.2) * h p.1)) (μ.prod μ) :=
      hprod_int.bdd_mul hκ_meas (ae_of_all _ fun p => by
        show ‖hκ_cont p‖ ≤ ‖κ‖
        simpa [hκ_cont] using κ.norm_coe_le_norm (p.1 * p.2⁻¹))
    convert hmul using 1
    funext p; simp [hκ_cont]; ring
  change ⟪convOp κ f, h⟫_ℂ = ⟪f, convOp κ h⟫_ℂ
  rw [hLHS, hRHS]
  have h1 : (∫ x, (∫ y, star (κ (x * y⁻¹)) * star (f y) ∂μ) * h x ∂μ) =
      ∫ x, ∫ y, star (κ (x * y⁻¹)) * star (f y) * h x ∂μ ∂μ := by
    congr 1; funext x; rw [← integral_mul_const]
  have h2 : (∫ y, star (f y) * (∫ x, κ (y * x⁻¹) * h x ∂μ) ∂μ) =
      ∫ y, ∫ x, star (κ (x * y⁻¹)) * star (f y) * h x ∂μ ∂μ := by
    congr 1; funext y
    rw [← integral_const_mul]
    congr 1; funext x
    have hsym : star (κ (x * y⁻¹)) = κ (y * x⁻¹) := by
      rw [← hκ (x * y⁻¹), mul_inv_rev, inv_inv]
    rw [hsym]; ring
  rw [h1, h2]
  exact integral_integral_swap hint

omit [T2Space G] in
private theorem convOp_rightRegular (κ : C(G, ℂ)) (g : G) (f : Lp ℂ 2 (haarProbMeasure G)) :
    convOp κ (rightRegularRep G g f) = rightRegularRep G g (convOp κ f) := by
  let μ := haarProbMeasure G
  refine Lp.ext ?_
  have h1 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (convFun κ (rightRegularRep G g f))
  have h2 := Lp.coeFn_compMeasurePreserving (convOp κ f) (measurePreserving_mulRight G g)
  have h3 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (convFun κ f)
  filter_upwards [h1, h2, (measurePreserving_mulRight G g).quasiMeasurePreserving.ae h3] with x hx1 hx2 hx3
  change (ContinuousMap.toLp 2 μ ℂ (convFun κ (rightRegularRep G g f))) x =
    (Lp.compMeasurePreserving (· * g) (measurePreserving_mulRight G g) (convOp κ f)) x
  rw [hx1, hx2, Function.comp_apply]
  change convFun κ (rightRegularRep G g f) x =
    (ContinuousMap.toLp 2 μ ℂ (convFun κ f)) (x * g)
  rw [hx3]
  simp only [convFun, coe_mk]
  have hf_ae : (fun y => κ (x * y⁻¹) * (rightRegularRep G g f) y) =ᵐ[μ]
      (fun y => κ (x * y⁻¹) * f (y * g)) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_mulRight G g)] with y hy
    change κ (x * y⁻¹) * (Lp.compMeasurePreserving (· * g) (measurePreserving_mulRight G g) f) y = _
    rw [hy]
    rfl
  rw [integral_congr_ae hf_ae]
  have hsub : (fun y => κ (x * y⁻¹) * f (y * g)) =
      (fun y => κ ((x * g) * (y * g)⁻¹) * f (y * g)) := by
    funext y
    congr 2
    group
  rw [hsub]
  exact integral_mul_right_eq_self (fun z => κ ((x * g) * z⁻¹) * f z) g

end Convolution

/-! ## Peter-Weyl Theorem: Point separation, uniform density, and L² density -/

section MainTheorems

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

private noncomputable def restrictUnitaryRep
    (W : Submodule ℂ (Lp ℂ 2 (haarProbMeasure G)))
    (hW : ∀ (g : G) {w : Lp ℂ 2 (haarProbMeasure G)},
      w ∈ W → rightRegularRep G g w ∈ W) :
    UnitaryRep G W where
  toFun g :=
    { toFun := fun w => ⟨rightRegularRep G g w.1, hW g w.2⟩
      map_add' := fun u v => Subtype.ext (map_add (rightRegularRep G g) u.1 v.1)
      map_smul' := fun c u => Subtype.ext (map_smul (rightRegularRep G g) c u.1)
      cont := ((rightRegularRep G g).continuous.comp continuous_subtypeVal).subtype_mk _ }
  map_one' := by
    ext w
    simp [UnitaryRep.map_one]
  map_mul' g h := by
    ext w
    simp [UnitaryRep.map_mul]
  unitary' g u v := by
    change ⟪rightRegularRep G g u.1, rightRegularRep G g v.1⟫_ℂ = ⟪u.1, v.1⟫_ℂ
    exact (rightRegularRep G).inner_apply g u.1 v.1
  continuous_apply' w :=
    ((rightRegularRep G).continuous_apply w.1).subtype_mk _

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_nhds_one_inv_mul_sub_lt (f : C(G, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ (∀ z : G, z ∈ V ↔ z⁻¹ ∈ V) ∧
      ∀ a b : G, a * b⁻¹ ∈ V → ‖f b - f a‖ < δ := by
  have hcont : Continuous (fun p : G × G => f (p.1⁻¹ * p.2) - f p.2) :=
    (f.continuous.comp (continuous_fst.inv.mul continuous_snd)).sub
      (f.continuous.comp continuous_snd)
  have hcover : ∀ z : G, ∃ U ∈ 𝓝 (1 : G), ∃ W ∈ 𝓝 z, IsOpen W ∧
      ∀ u ∈ U, ∀ w ∈ W, ‖f (u⁻¹ * w) - f w‖ < δ := by
    intro z
    have hmem : {p : G × G | ‖f (p.1⁻¹ * p.2) - f p.2‖ < δ} ∈ 𝓝 ((1 : G), z) :=
      hcont.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hδ))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨U, hU, W', hW', hUW⟩
    rcases mem_nhds_iff.mp hW' with ⟨W, hWW', hWopen, hzW⟩
    exact ⟨U, hU, W, hWopen.mem_nhds hzW, hWopen, fun u hu w hw => hUW (Set.mk_mem_prod hu (hWW' hw))⟩
  choose U hU W hW hWopen hUW using hcover
  rcases isCompact_univ.elim_finite_subcover W hWopen
    (fun z _ => Set.mem_iUnion.mpr ⟨z, mem_of_mem_nhds (hW z)⟩) with ⟨t, ht⟩
  have hU_mem : (⋂ z ∈ t, U z) ∈ 𝓝 (1 : G) :=
    (Filter.biInter_mem (Finset.finite_toSet t)).mpr fun z _ => hU z
  rcases mem_nhds_iff.mp hU_mem with ⟨U₀, hU₀_sub, hU₀_open, h1U₀⟩
  refine ⟨U₀ ∩ Inv.inv ⁻¹' U₀, hU₀_open.inter (hU₀_open.preimage continuous_inv),
    ⟨h1U₀, by simpa using h1U₀⟩, ?_, ?_⟩
  · intro z
    simp only [Set.mem_inter_iff, Set.mem_preimage, inv_inv, and_comm]
  · intro a b hab
    have ha : a ∈ ⋃ z ∈ t, W z := ht (Set.mem_univ a)
    simp only [Set.mem_iUnion, exists_prop] at ha
    rcases ha with ⟨z, hz, haW⟩
    have habU : a * b⁻¹ ∈ U z := (Set.mem_iInter₂.mp (hU₀_sub hab.1)) z hz
    have hlt := hUW z (a * b⁻¹) habU a haW
    have harg : (a * b⁻¹)⁻¹ * a = b := by group
    rwa [harg] at hlt

omit [T2Space G] in
private lemma continuous_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : C(G, E)) : Integrable g (haarProbMeasure G) :=
  g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_univ (Set.subset_univ _))

/-- Matrix coefficients of finite-dimensional continuous unitary representations separate points
of any compact Hausdorff topological group `G`. -/
theorem peter_weyl_separatesPoints :
    (matrixCoeffSubalgebra G).SeparatesPoints := by
  intro x y hxy
  let g₀ : G := x⁻¹ * y
  have hg₀ : g₀ ≠ 1 := by
    intro h
    apply hxy
    have h' : x⁻¹ * y = 1 := h
    exact inv_mul_eq_one.mp h'
  rcases exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := (1 : G)))
    (isClosed_singleton (x := g₀)) (by simp [hg₀.symm]) with ⟨f₀, hf₀_one, hf₀_g₀, _⟩
  let f : C(G, ℂ) := ⟨fun g => (f₀ g : ℂ), Complex.continuous_ofReal.comp f₀.continuous⟩
  let f_diff : C(G, ℂ) := f.comp ⟨(· * g₀), continuous_mul_const g₀⟩ - f
  have hf_diff_one : f_diff 1 = 1 := by
    have h1 : f₀ 1 = 0 := hf₀_one (Set.mem_singleton 1)
    have h2 : f₀ g₀ = 1 := hf₀_g₀ (Set.mem_singleton g₀)
    simp [f_diff, f, h1, h2]
  let μ := haarProbMeasure G
  let φ : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ f_diff
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hcoe := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f_diff
    have hae : (fun z => f_diff z) =ᵐ[μ] 0 := by
      filter_upwards [hcoe, Lp.coeFn_zero ℂ 2 μ] with z hz1 hz2
      change f_diff z = 0
      rw [← hz1]
      change φ z = 0
      rw [h0]
      exact hz2
    have hopen : IsOpen {z : G | f_diff z ≠ 0} :=
      isOpen_ne.preimage f_diff.continuous
    have hpos : 0 < μ {z : G | f_diff z ≠ 0} :=
      hopen.measure_pos μ ⟨1, by simp [hf_diff_one]⟩
    have hzero : μ {z : G | f_diff z ≠ 0} = 0 :=
      ae_iff.mp hae
    exact hpos.ne' hzero
  let δ : ℝ := ‖φ‖
  have hδ : 0 < δ := norm_pos_iff.mpr hφ_ne
  rcases exists_nhds_one_inv_mul_sub_lt G f_diff (half_pos hδ) with
    ⟨V, hVopen, h1V, hVinv, hVbound⟩
  rcases exists_continuous_zero_one_of_isClosed hVopen.isClosed_compl
    (isClosed_singleton (x := (1 : G))) (by simp [h1V]) with ⟨ψ, hψ_compl, hψ_one, hψ_range⟩
  let ψ_sym : C(G, ℝ) := ψ + ψ.comp ⟨Inv.inv, continuous_inv⟩
  have hψ_sym_nonneg : ∀ z : G, 0 ≤ ψ_sym z := fun z =>
    add_nonneg (hψ_range z).1 (hψ_range z⁻¹).1
  have hψ_sym_one : ψ_sym 1 = 2 := by
    have h1 : ψ 1 = 1 := hψ_one (Set.mem_singleton 1)
    simp [ψ_sym, h1]; norm_num
  have hψ_sym_inv : ∀ z : G, ψ_sym z⁻¹ = ψ_sym z := fun z => by
    simp [ψ_sym, add_comm]
  have hψ_sym_supp : ∀ z : G, z ∉ V → ψ_sym z = 0 := fun z hz => by
    have hz1 : ψ z = 0 := hψ_compl hz
    have hz2 : ψ z⁻¹ = 0 := hψ_compl (fun h => hz ((hVinv z).mpr h))
    simp [ψ_sym, hz1, hz2]
  let c : ℝ := ∫ z, ψ_sym z ∂μ
  have hc_pos : 0 < c := by
    have hopen : IsOpen {z : G | 1 < ψ_sym z} :=
      isOpen_Ioi.preimage ψ_sym.continuous
    have hne : ({z : G | 1 < ψ_sym z} : Set G).Nonempty := ⟨1, by simp [hψ_sym_one]⟩
    have hpos_m : 0 < μ {z : G | 1 < ψ_sym z} := hopen.measure_pos μ hne
    have h_int_pos : 0 < ∫ z, ψ_sym z ∂μ := by
      have hle : ∫ z, ({z : G | 1 < ψ_sym z}.indicator (fun _ => (1 : ℝ)) z) ∂μ ≤
          ∫ z, ψ_sym z ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) z) (continuous_integrable G ψ_sym)
          (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ {z : G | 1 < ψ_sym z}
        · rw [Set.indicator_of_mem hz]
          exact le_of_lt hz
        · rw [Set.indicator_of_notMem hz]
          exact hψ_sym_nonneg z
      have hind : ∫ z, ({z : G | 1 < ψ_sym z}.indicator (fun _ => (1 : ℝ)) z) ∂μ =
          (μ {z : G | 1 < ψ_sym z}).toReal := by
        rw [integral_indicator hopen.measurableSet]
        simp [Measure.real]
      have htoReal : 0 < (μ {z : G | 1 < ψ_sym z}).toReal :=
        ENNReal.toReal_pos hpos_m.ne' (measure_ne_top μ _)
      linarith
    exact h_int_pos
  let κ : C(G, ℂ) :=
    ⟨fun z => ((ψ_sym z / c : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (ψ_sym.continuous.div_const c)⟩
  have hκ_sym : ∀ z : G, κ z⁻¹ = star (κ z) := fun z => by
    simp [κ, hψ_sym_inv z]
  have hκ_int : ∀ a : G, ∫ y, κ (a * y⁻¹) ∂μ = 1 := by
    intro a
    have h1 : ∫ y, ψ_sym (a * y⁻¹) / c ∂μ = 1 := by
      have h_inv : ∫ y, ψ_sym (a * y⁻¹) / c ∂μ = ∫ y, ψ_sym (a * y) / c ∂μ :=
        integral_inv_eq_self (fun y => ψ_sym (a * y) / c) μ
      have h_left : ∫ y, ψ_sym (a * y) / c ∂μ = ∫ y, ψ_sym y / c ∂μ :=
        integral_mul_left_eq_self (fun y => ψ_sym y / c) a
      rw [h_inv, h_left]
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, mul_inv_cancel₀ hc_pos.ne']
    have h2 : ∫ y, κ (a * y⁻¹) ∂μ = ((∫ y, ψ_sym (a * y⁻¹) / c ∂μ : ℝ) : ℂ) := by
      simpa [κ] using (integral_complex_ofReal (f := fun y => ψ_sym (a * y⁻¹) / c) (μ := μ))
    rw [h2, h1]
    simp
  have hconv_ne : convOp κ φ ≠ 0 := by
    have hpt : ∀ a : G, ‖convFun κ φ a - f_diff a‖ ≤ δ / 2 := by
      intro a
      have h_eq : convFun κ φ a - f_diff a =
          ∫ y, κ (a * y⁻¹) * (f_diff y - f_diff a) ∂μ := by
        have h_ae : (fun y => κ (a * y⁻¹) * φ y) =ᵐ[μ] (fun y => κ (a * y⁻¹) * f_diff y) := by
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f_diff] with y hy
          rw [hy]
        have hint1 : Integrable (fun y => κ (a * y⁻¹) * f_diff y) μ :=
          continuous_integrable G
            (κ.comp ⟨(a * ·⁻¹), continuous_const.mul continuous_inv⟩ * f_diff)
        have hint2 : Integrable (fun y => κ (a * y⁻¹) * f_diff a) μ :=
          continuous_integrable G
            (κ.comp ⟨(a * ·⁻¹), continuous_const.mul continuous_inv⟩ *
              ContinuousMap.const G (f_diff a))
        calc convFun κ φ a - f_diff a
            = (∫ y, κ (a * y⁻¹) * f_diff y ∂μ) - (∫ y, κ (a * y⁻¹) ∂μ) * f_diff a := by
                simp only [convFun, coe_mk, hκ_int a, one_mul]
                rw [integral_congr_ae h_ae]
          _ = (∫ y, κ (a * y⁻¹) * f_diff y ∂μ) - ∫ y, κ (a * y⁻¹) * f_diff a ∂μ := by
                rw [integral_mul_const]
          _ = ∫ y, κ (a * y⁻¹) * (f_diff y - f_diff a) ∂μ := by
                rw [← integral_sub hint1 hint2]
                congr 1; funext y; ring
      rw [h_eq]
      have h_le : ‖∫ y, κ (a * y⁻¹) * (f_diff y - f_diff a) ∂μ‖ ≤
          ∫ y, (ψ_sym (a * y⁻¹) / c) * (δ / 2) ∂μ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (continuous_integrable G
            (ψ_sym.comp ⟨(a * ·⁻¹), continuous_const.mul continuous_inv⟩ *
              ContinuousMap.const G c⁻¹ * ContinuousMap.const G (δ / 2)))
          (ae_of_all _ fun y => ?_)
        dsimp only
        rw [norm_mul]
        have hnonneg : 0 ≤ ψ_sym (a * y⁻¹) / c := div_nonneg (hψ_sym_nonneg _) hc_pos.le
        have hnormκ : ‖κ (a * y⁻¹)‖ = ψ_sym (a * y⁻¹) / c := by
          change ‖((ψ_sym (a * y⁻¹) / c : ℝ) : ℂ)‖ = ψ_sym (a * y⁻¹) / c
          rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
        rw [hnormκ]
        by_cases hmem : a * y⁻¹ ∈ V
        · exact mul_le_mul_of_nonneg_left (le_of_lt (hVbound a y hmem)) hnonneg
        · simp [hψ_sym_supp (a * y⁻¹) hmem]
      have h_int_eq : ∫ y, (ψ_sym (a * y⁻¹) / c) * (δ / 2) ∂μ = δ / 2 := by
        rw [integral_mul_const]
        have h1 : ∫ y, ψ_sym (a * y⁻¹) / c ∂μ = 1 := by
          have h_inv : ∫ y, ψ_sym (a * y⁻¹) / c ∂μ = ∫ y, ψ_sym (a * y) / c ∂μ :=
            integral_inv_eq_self (fun y => ψ_sym (a * y) / c) μ
          rw [h_inv, integral_mul_left_eq_self (fun y => ψ_sym y / c) a]
          simp_rw [div_eq_mul_inv]
          rw [integral_mul_const, mul_inv_cancel₀ hc_pos.ne']
        rw [h1, one_mul]
      exact h_le.trans_eq h_int_eq
    have hnorm : ‖convOp κ φ - φ‖ ≤ δ / 2 := by
      have hsub : convOp κ φ - φ = ContinuousMap.toLp 2 μ ℂ (convFun κ φ - f_diff) := by
        rw [map_sub]
        rfl
      rw [hsub]
      refine (norm_continuousMap_toLp_le _).trans ?_
      rw [ContinuousMap.norm_le _ (half_pos hδ).le]
      intro a
      exact hpt a
    intro hzero
    rw [hzero, zero_sub, norm_neg] at hnorm
    change δ ≤ δ / 2 at hnorm
    linarith
  have hex : ∃ (μ_ev : ℂ) (hμ_ne : μ_ev ≠ 0)
      (w : Module.End.eigenspace (convOp κ).toLinearMap μ_ev),
      rightRegularRep G g₀ w.1 ≠ w.1 := by
    by_contra! hall
    let T := convOp κ
    have hcomp_eig : ∀ (μ_ev : ℂ) (w : Lp ℂ 2 μ),
        w ∈ Module.End.eigenspace T.toLinearMap μ_ev →
        T (rightRegularRep G g₀ w - w) = 0 := by
      intro μ_ev w hw
      by_cases hμ_ne : μ_ev = 0
      · subst hμ_ne
        have hTw : T w = 0 := by
          have := Module.End.mem_eigenspace_iff.mp hw
          simpa using this
        rw [map_sub, convOp_rightRegular, hTw, map_zero, sub_self]
      · have hfix := hall μ_ev hμ_ne ⟨w, hw⟩
        rw [hfix, sub_self, map_zero]
    let S : Submodule ℂ (Lp ℂ 2 μ) := ⨆ μ_ev : ℂ, Module.End.eigenspace T.toLinearMap μ_ev
    have hS_bot : Sᗮ = ⊥ :=
      T.orthogonalComplement_iSup_eigenspaces_eq_bot
        (isCompactOperator_convOp κ) (isSymmetric_convOp κ hκ_sym)
    let L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
      T.comp (rightRegularRep G g₀ - ContinuousLinearMap.id ℂ _)
    have hL_ker : S ≤ LinearMap.ker L.toLinearMap := by
      intro w hw
      induction hw using Submodule.iSup_induction' with
      | mem μ_ev x hx => exact hcomp_eig μ_ev x hx
      | zero => simp
      | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
    have hL_closed : IsClosed (LinearMap.ker L.toLinearMap : Set (Lp ℂ 2 μ)) :=
      isClosed_eq L.continuous continuous_const
    have : CompleteSpace (LinearMap.ker L.toLinearMap) := hL_closed.completeSpace_coe
    have h_ortho_bot : (LinearMap.ker L.toLinearMap)ᗮ = ⊥ := by
      rw [eq_bot_iff, ← hS_bot]
      exact Submodule.orthogonal_le hL_ker
    have hL_top : ⊤ ≤ LinearMap.ker L.toLinearMap := by
      intro v _
      have hv_eq : v = (LinearMap.ker L.toLinearMap).starProjection v +
          (v - (LinearMap.ker L.toLinearMap).starProjection v) := by
        abel
      have hv_perp : v - (LinearMap.ker L.toLinearMap).starProjection v ∈
          (LinearMap.ker L.toLinearMap)ᗮ :=
        (LinearMap.ker L.toLinearMap).sub_starProjection_mem_orthogonal v
      rw [h_ortho_bot, Submodule.mem_bot, sub_eq_zero] at hv_perp
      rw [hv_perp]
      exact (LinearMap.ker L.toLinearMap).starProjection_apply_mem v
    have hL_zero : L (ContinuousMap.toLp 2 μ ℂ f) = 0 := hL_top trivial
    have hφ_eq : rightRegularRep G g₀ (ContinuousMap.toLp 2 μ ℂ f) -
        ContinuousMap.toLp 2 μ ℂ f = φ := by
      rw [sub_eq_iff_eq_add]
      refine Lp.ext ?_
      have h1 := Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 μ ℂ f)
        (measurePreserving_mulRight G g₀)
      have h2 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f
      have h3 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f_diff
      filter_upwards [h1, (measurePreserving_mulRight G g₀).quasiMeasurePreserving.ae h2,
        h2, h3, Lp.coeFn_add φ (ContinuousMap.toLp 2 μ ℂ f)] with z hz1 hz2' hz2 hz3 hz4
      change (Lp.compMeasurePreserving (· * g₀) (measurePreserving_mulRight G g₀)
        (ContinuousMap.toLp 2 μ ℂ f)) z = (φ + ContinuousMap.toLp 2 μ ℂ f) z
      rw [hz1, Function.comp_apply, hz2', hz4]
      change f (z * g₀) = (ContinuousMap.toLp 2 μ ℂ f_diff) z + (ContinuousMap.toLp 2 μ ℂ f) z
      rw [hz3, hz2]
      simp [f_diff]
    have hconv0 : convOp κ φ = 0 := by
      rw [← hφ_eq]
      exact hL_zero
    exact hconv_ne hconv0
  rcases hex with ⟨μ_ev, hμ_ne, ⟨w, hw⟩, hw_ne⟩
  let E : Submodule ℂ (Lp ℂ 2 μ) := Module.End.eigenspace (convOp κ).toLinearMap μ_ev
  have hE_fin : FiniteDimensional ℂ E :=
    ContinuousLinearMap.finite_dimensional_eigenspace
      (isCompactOperator_convOp κ) μ_ev hμ_ne
  have hE_inv : ∀ (g : G) {v : Lp ℂ 2 μ}, v ∈ E → rightRegularRep G g v ∈ E := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change convOp κ (rightRegularRep G g v) = μ_ev • rightRegularRep G g v
    change convOp κ v = μ_ev • v at hv
    rw [convOp_rightRegular, hv, map_smul]
  let ρ : UnitaryRep G E := restrictUnitaryRep G E hE_inv
  let v₀ : E := ⟨w, hw⟩
  let u₀ : E := ρ g₀ v₀ - v₀
  have hu₀_ne : u₀ ≠ 0 := fun h => hw_ne (congr_arg Subtype.val (sub_eq_zero.mp h))
  have h_diff_ne : ρ.matrixCoeff (ρ x u₀) v₀ x ≠ ρ.matrixCoeff (ρ x u₀) v₀ y := by
    have hpx : ρ.matrixCoeff (ρ x u₀) v₀ x = ⟪u₀, v₀⟫_ℂ := by
      simp [UnitaryRep.matrixCoeff_apply, ρ.inner_apply]
    have hpy : ρ.matrixCoeff (ρ x u₀) v₀ y = ⟪u₀, ρ g₀ v₀⟫_ℂ := by
      have hy_eq : y = x * g₀ := by simp [g₀]
      rw [UnitaryRep.matrixCoeff_apply, hy_eq, ρ.map_mul, ContinuousLinearMap.comp_apply,
        ρ.inner_apply]
    rw [hpx, hpy]
    intro heq
    have h0 : ⟪u₀, ρ g₀ v₀ - v₀⟫_ℂ = 0 := by
      rw [inner_sub_right, ← heq, sub_self]
    have h0' : ⟪u₀, u₀⟫_ℂ = 0 := h0
    exact hu₀_ne (inner_self_eq_zero.mp h0')
  exact ⟨ρ.matrixCoeff (ρ x u₀) v₀,
    ⟨ρ.matrixCoeff (ρ x u₀) v₀, matrixCoeff_mem_subalgebra G ρ (ρ x u₀) v₀, rfl⟩,
    h_diff_ne⟩

/-- **Peter-Weyl Theorem (Uniform Density)**: The `*-subalgebra` of matrix coefficients of
finite-dimensional continuous unitary representations is dense in `C(G, ℂ)` with respect to the
uniform norm. -/
theorem peter_weyl_uniform_closure :
    (matrixCoeffSubalgebra G).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (matrixCoeffSubalgebra G) (peter_weyl_separatesPoints G)

/-- **Peter-Weyl Theorem (Uniform Approximation)**: Every continuous complex-valued function on
a compact Hausdorff topological group `G` can be uniformly approximated arbitrarily closely by finite
linear combinations of matrix coefficients. -/
theorem peter_weyl_uniform_dense (f : C(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ matrixCoeffSubalgebra G, ∀ g : G, ‖f g - p g‖ < ε := by
  have hmem : f ∈ (matrixCoeffSubalgebra G).topologicalClosure := by
    rw [peter_weyl_uniform_closure G]
    trivial
  change f ∈ closure (matrixCoeffSubalgebra G : Set C(G, ℂ)) at hmem
  rcases Metric.mem_closure_iff.mp hmem ε hε with ⟨p, hp, hdist⟩
  refine ⟨p, hp, fun g => ?_⟩
  rw [dist_eq_norm] at hdist
  exact (ContinuousMap.norm_coe_le_norm (f - p) g).trans_lt hdist

/-- **Peter-Weyl Theorem (L² Density)**: The span of matrix coefficients is dense in
`L²(G, haarProbMeasure G)`. -/
theorem peter_weyl_L2_dense :
    DenseRange (fun p : matrixCoeffSubalgebra G =>
      ContinuousMap.toLp 2 (haarProbMeasure G) ℂ (p : C(G, ℂ))) := by
  let μ := haarProbMeasure G
  let ι : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  have h_dense_C : Dense (matrixCoeffSubalgebra G : Set C(G, ℂ)) := by
    rw [dense_iff_closure_eq]
    have h := congr_arg (fun S : StarSubalgebra ℂ C(G, ℂ) => (S : Set C(G, ℂ)))
      (peter_weyl_uniform_closure G)
    exact h
  have h_range : DenseRange ι := ContinuousMap.toLp_denseRange (E := ℂ) (μ := μ) (𝕜 := ℂ) (by norm_num)
  rw [denseRange_iff_closure_range]
  have himg : ι '' (matrixCoeffSubalgebra G : Set C(G, ℂ)) =
      Set.range (fun p : matrixCoeffSubalgebra G => ι (p : C(G, ℂ))) := by
    ext y; simp
  rw [← himg]
  have hsub : ι '' closure (matrixCoeffSubalgebra G : Set C(G, ℂ)) ⊆
      closure (ι '' (matrixCoeffSubalgebra G : Set C(G, ℂ))) :=
    image_closure_subset_closure_image ι.continuous
  rw [h_dense_C.closure_eq, Set.image_univ] at hsub
  have htop : closure (Set.range ι) = Set.univ := h_range.closure_range
  rw [Set.eq_univ_iff_forall]
  intro y
  have hy : y ∈ closure (Set.range ι) := by rw [htop]; trivial
  exact closure_minimal hsub isClosed_closure hy

end MainTheorems

end PeterWeyl
