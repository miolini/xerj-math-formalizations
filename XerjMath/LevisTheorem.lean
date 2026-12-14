module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Solvable

import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Levi's theorem and Whitehead's lemmas

This file proves Whitehead's first and second lemmas and Levi's decomposition theorem for
finite-dimensional Lie algebras over a field `k` of characteristic zero:

* `LevisTheorem.whitehead_first_lemma`: `H¹(S, M) = 0` for any finite-dimensional Lie algebra `S`
  with trivial radical (or nondegenerate Killing form) and any finite-dimensional `S`-module `M`.
* `LevisTheorem.whitehead_second_lemma`: `H²(S, M) = 0` for `S` and `M` as above.
* `LevisTheorem.levi_theorem`: every finite-dimensional Lie algebra `L` over `k` admits a
  semisimple Lie subalgebra `S` complementary to its solvable radical `radical k L`.
-/

public section

namespace LevisTheorem

open LieAlgebra LieModule LieSubmodule Module

section Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k S M : Type*} [Field k] [LieRing S] [LieAlgebra k S]
  [AddCommGroup M] [Module k M] [LieRingModule S M] [LieModule k S M]

/-- A 1-cocycle of `S` with coefficients in `M` is a `k`-linear map `f : S →ₗ[k] M` satisfying
`f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆`. -/
def IsOneCocycle (f : LieModule.Cohomology.oneCochain k S M) : Prop :=
  ∀ x y : S, f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆

/-- A 1-coboundary of `S` with coefficients in `M` is `x ↦ ⁅x, m⁆` for some `m : M`. -/
def IsOneCoboundary (f : LieModule.Cohomology.oneCochain k S M) : Prop :=
  ∃ m : M, ∀ x : S, f x = ⁅x, m⁆

/-- Given a nondegenerate symmetric `S`-invariant bilinear form `B` on a finite-dimensional Lie
algebra `S` and a basis `b` of `S`, construct the dual basis `f` with respect to `B` and the
associated Casimir endomorphism on any `S`-module `M`. -/
private noncomputable def dualEquivOfBilin
    [Module.Finite k S] (B : LinearMap.BilinForm k S) (hB : B.Nondegenerate) :
    S ≃ₗ[k] Module.Dual k S := by
  refine LinearEquiv.ofBijective B ?_
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact hB.1 x fun y => by
      have h0 : B x y = 0 := congrArg (fun f : Module.Dual k S => f y) hx
      exact h0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).mp hinj⟩

private lemma sum_lie_dual {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [Module.Finite k S] [AddCommGroup W] [Module k W]
    (B : LinearMap.BilinForm k S) (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (hB_inv : ∀ x y z : S, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0)
    (b : Basis ι k S) (Φ : S →ₗ[k] S →ₗ[k] W) (x : S) :
    let e := b
    let f : ι → S := fun i => (dualEquivOfBilin B hB_nd).symm (b.dualBasis i)
    ∑ i, Φ ⁅x, e i⁆ (f i) + ∑ j, Φ (e j) ⁅x, f j⁆ = 0 := by
  intro e f
  have hfe : ∀ i j : ι, B (f i) (e j) = if i = j then 1 else 0 := by
    intro i j
    have h1 : (dualEquivOfBilin B hB_nd) (f i) = b.dualBasis i :=
      (dualEquivOfBilin B hB_nd).apply_symm_apply (b.dualBasis i)
    have h2 : B (f i) (e j) = (b.dualBasis i) (b j) :=
      congrArg (fun g : Module.Dual k S => g (b j)) h1
    rw [h2, b.dualBasis_apply_self]; simp only [eq_comm]
  have he_repr : ∀ v : S, v = ∑ j, B v (f j) • e j := by
    intro v
    conv_lhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 : B v (f j) = B (f j) v := hB_symm.eq v (f j)
    rw [h1]
    have h2 : B (f j) v = (b.dualBasis j) v :=
      congrArg (fun g : Module.Dual k S => g v)
        ((dualEquivOfBilin B hB_nd).apply_symm_apply (b.dualBasis j))
    rw [h2, b.dualBasis_apply]
  have hf_repr : ∀ v : S, v = ∑ i, B v (e i) • f i := by
    intro v
    rw [← sub_eq_zero]
    apply hB_nd.1
    intro y
    suffices ∀ j, B (v - ∑ i, B v (e i) • f i) (e j) = 0 by
      conv_lhs => rw [← b.sum_repr y]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [show b j = e j from rfl, this j, mul_zero]
    intro j
    rw [map_sub, map_sum]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    have hsum : ∑ i, B v (e i) * B (f i) (e j) = B v (e j) := by
      simp [hfe]
    rw [hsum, sub_self]
  have h1 : ∑ i, Φ ⁅x, e i⁆ (f i) = ∑ i, ∑ j, B ⁅x, e i⁆ (f j) • Φ (e j) (f i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [he_repr ⁅x, e i⁆]
    simp [map_sum, map_smul]
  have h2 : ∑ j, Φ (e j) ⁅x, f j⁆ = ∑ j, ∑ i, B ⁅x, f j⁆ (e i) • Φ (e j) (f i) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [hf_repr ⁅x, f j⁆]
    simp [map_sum, map_smul]
  rw [h1, h2, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => B ⁅x, f j⁆ (e i) • Φ (e j) (f i)), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← add_smul]
  have hinv := hB_inv x (f j) (e i)
  rw [hB_symm.eq (f j) ⁅x, e i⁆] at hinv
  rw [add_comm] at hinv
  rw [hinv, zero_smul]

private noncomputable def casimirOfBilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module.Finite k S] (B : LinearMap.BilinForm k S) (hB_nd : B.Nondegenerate)
    (b : Basis ι k S) : M →ₗ[k] M :=
  ∑ i, (toEnd k S M (b i)) ∘ₗ (toEnd k S M ((dualEquivOfBilin B hB_nd).symm (b.dualBasis i)))

private lemma casimirOfBilin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module.Finite k S] (B : LinearMap.BilinForm k S) (hB_nd : B.Nondegenerate)
    (b : Basis ι k S) (m : M) :
    casimirOfBilin B hB_nd b m =
      ∑ i, ⁅b i, ⁅(dualEquivOfBilin B hB_nd).symm (b.dualBasis i), m⁆⁆ := by
  simp [casimirOfBilin]

private lemma casimirOfBilin_lie {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module.Finite k S] (B : LinearMap.BilinForm k S) (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) (hB_inv : ∀ x y z : S, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0)
    (b : Basis ι k S) (x : S) (m : M) :
    ⁅x, casimirOfBilin B hB_nd b m⁆ = casimirOfBilin B hB_nd b ⁅x, m⁆ := by
  rw [← sub_eq_zero]
  simp only [casimirOfBilin_apply, lie_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ a c : S,
      ⁅x, ⁅a, ⁅c, m⁆⁆⁆ - ⁅a, ⁅c, ⁅x, m⁆⁆⁆ = ⁅⁅x, a⁆, ⁅c, m⁆⁆ + ⁅a, ⁅⁅x, c⁆, m⁆⁆ := by
    intro a c
    rw [leibniz_lie x a, leibniz_lie x c, lie_add]; abel
  simp_rw [hterm]; rw [Finset.sum_add_distrib]
  let Φ : S →ₗ[k] S →ₗ[k] M :=
    { toFun := fun a =>
        { toFun := fun c => ⁅a, ⁅c, m⁆⁆
          map_add' := fun c₁ c₂ => by simp [add_lie, lie_add]
          map_smul' := fun r c => by simp [smul_lie, lie_smul] }
      map_add' := fun a₁ a₂ => by ext; simp [add_lie]
      map_smul' := fun r a => by ext; simp [smul_lie] }
  exact sum_lie_dual B hB_symm hB_nd hB_inv b Φ x

private lemma trace_casimirOfTraceForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module.Finite k S] [Module.Finite k M]
    (hB_symm : (LieModule.traceForm k S M).IsSymm)
    (hB_nd : (LieModule.traceForm k S M).Nondegenerate)
    (b : Basis ι k S) :
    LinearMap.trace k M (casimirOfBilin (LieModule.traceForm k S M) hB_nd b) =
      (Module.finrank k S : k) := by
  simp only [casimirOfBilin, map_sum]
  have h1 : ∀ i : ι,
      LinearMap.trace k M
        ((toEnd k S M (b i)) ∘ₗ
          (toEnd k S M ((dualEquivOfBilin (LieModule.traceForm k S M) hB_nd).symm (b.coord i)))) =
        1 := by
    intro i
    change LieModule.traceForm k S M (b i)
      ((dualEquivOfBilin (LieModule.traceForm k S M) hB_nd).symm (b.coord i)) = 1
    rw [hB_symm.eq]
    have h2 := congrArg (fun g : Module.Dual k S => g (b i))
      ((dualEquivOfBilin (LieModule.traceForm k S M) hB_nd).apply_symm_apply (b.coord i))
    simp only [b.coord_apply, b.repr_self, Finsupp.single_eq_same] at h2
    exact h2
  simp [h1, Module.finrank_eq_card_basis b]

private lemma whitehead_first_of_invertible_casimir {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module.Finite k S] (B : LinearMap.BilinForm k S) (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) (hB_inv : ∀ x y z : S, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0)
    (b : Basis ι k S) (hC : Function.Bijective (casimirOfBilin (M := M) B hB_nd b))
    (f : LieModule.Cohomology.oneCochain k S M) (hf : IsOneCocycle f) :
    IsOneCoboundary f := by
  let Cinv := (LinearEquiv.ofBijective (casimirOfBilin (M := M) B hB_nd b) hC).symm
  let e := b
  let d : ι → S := fun i => (dualEquivOfBilin B hB_nd).symm (b.dualBasis i)
  let m : M := ∑ i, ⁅e i, f (d i)⁆
  refine ⟨Cinv m, fun x => ?_⟩
  apply hC.1
  have heq : casimirOfBilin (M := M) B hB_nd b (Cinv m) = m :=
    (LinearEquiv.ofBijective (casimirOfBilin (M := M) B hB_nd b) hC).apply_symm_apply m
  rw [← casimirOfBilin_lie B hB_symm hB_nd hB_inv b x (Cinv m), heq]
  have hxm : ⁅x, m⁆ = ∑ i, ⁅⁅x, e i⁆, f (d i)⁆ + ∑ i, ⁅e i, f ⁅x, d i⁆⁆ +
      ∑ i, ⁅e i, ⁅d i, f x⁆⁆ := by
    simp only [m, lie_sum]
    have hterm : ∀ i : ι, ⁅x, ⁅e i, f (d i)⁆⁆ =
        ⁅⁅x, e i⁆, f (d i)⁆ + ⁅e i, f ⁅x, d i⁆⁆ + ⁅e i, ⁅d i, f x⁆⁆ := by
      intro i
      rw [leibniz_lie x (e i) (f (d i)), hf x (d i), lie_sub]; abel
    simp_rw [hterm, Finset.sum_add_distrib]
  let Φ : S →ₗ[k] S →ₗ[k] M :=
    { toFun := fun a =>
        { toFun := fun c => ⁅a, f c⁆
          map_add' := fun c₁ c₂ => by simp [lie_add]
          map_smul' := fun r c => by simp [lie_smul] }
      map_add' := fun a₁ a₂ => by ext; simp [add_lie]
      map_smul' := fun r a => by ext; simp [smul_lie] }
  have hcancel := sum_lie_dual B hB_symm hB_nd hB_inv b Φ x
  change ∑ i, ⁅⁅x, e i⁆, f (d i)⁆ + ∑ j, ⁅e j, f ⁅x, d j⁆⁆ = 0 at hcancel
  rw [hxm, hcancel, zero_add]
  exact casimirOfBilin_apply B hB_nd b (f x)

private lemma whitehead_second_of_invertible_casimir {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module.Finite k S] (B : LinearMap.BilinForm k S) (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) (hB_inv : ∀ x y z : S, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0)
    (b : Basis ι k S) (hC : Function.Bijective (casimirOfBilin (M := M) B hB_nd b))
    (c : LieModule.Cohomology.twoCochain k S M) (hc : c ∈ LieModule.Cohomology.twoCocycle k S M) :
    ∃ f : LieModule.Cohomology.oneCochain k S M, LieModule.Cohomology.d₁₂ k S M f = c := by
  let C_eq := LinearEquiv.ofBijective (casimirOfBilin (M := M) B hB_nd b) hC
  let e := b
  let d : ι → S := fun i => (dualEquivOfBilin B hB_nd).symm (b.dualBasis i)
  let g : LieModule.Cohomology.oneCochain k S M :=
    { toFun := fun x => ∑ i, ⁅e i, c (d i) x⁆
      map_add' := fun x₁ x₂ => by simp [lie_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [lie_smul, Finset.smul_sum] }
  refine ⟨C_eq.symm.toLinearMap ∘ₗ g, ?_⟩
  ext x y
  rw [LieModule.Cohomology.twoCochain_val_apply, LieModule.Cohomology.d₁₂_apply_apply]
  apply hC.1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hCinv : ∀ m : M, casimirOfBilin (M := M) B hB_nd b (C_eq.symm m) = m :=
    C_eq.apply_symm_apply
  rw [map_sub, map_sub, ← casimirOfBilin_lie B hB_symm hB_nd hB_inv b x (C_eq.symm (g y)),
    ← casimirOfBilin_lie B hB_symm hB_nd hB_inv b y (C_eq.symm (g x)),
    hCinv (g y), hCinv (g x), hCinv (g ⁅x, y⁆)]
  have hc_cocycle : ∀ u v w : S,
      ⁅u, c v w⁆ - ⁅v, c u w⁆ + ⁅w, c u v⁆ - c ⁅u, v⁆ w + c ⁅u, w⁆ v - c ⁅v, w⁆ u = 0 := by
    intro u v w
    have h0 := congrArg (fun f : S →ₗ[k] S →ₗ[k] S →ₗ[k] M => f u v w) hc
    simpa [LieModule.Cohomology.d₂₃_apply] using h0
  have h_gx_y : ⁅x, g y⁆ - ⁅y, g x⁆ - g ⁅x, y⁆ =
      (∑ i, ⁅⁅x, e i⁆, c (d i) y⁆ + ∑ i, ⁅e i, c ⁅x, d i⁆ y⁆) -
      (∑ i, ⁅⁅y, e i⁆, c (d i) x⁆ + ∑ i, ⁅e i, c ⁅y, d i⁆ x⁆) +
      ∑ i, ⁅e i, ⁅d i, c x y⁆⁆ := by
    have hterm : ∀ i : ι,
        ⁅x, ⁅e i, c (d i) y⁆⁆ - ⁅y, ⁅e i, c (d i) x⁆⁆ - ⁅e i, c (d i) ⁅x, y⁆⁆ =
        (⁅⁅x, e i⁆, c (d i) y⁆ + ⁅e i, c ⁅x, d i⁆ y⁆) -
        (⁅⁅y, e i⁆, c (d i) x⁆ + ⁅e i, c ⁅y, d i⁆ x⁆) +
        ⁅e i, ⁅d i, c x y⁆⁆ := by
      intro i
      have hd := hc_cocycle x y (d i)
      have hskew1 : c y (d i) = - c (d i) y :=
        (LieModule.Cohomology.twoCochain_skew c (d i) y).symm
      have hskew2 : c x (d i) = - c (d i) x :=
        (LieModule.Cohomology.twoCochain_skew c (d i) x).symm
      have hskew3 : c ⁅x, y⁆ (d i) = - c (d i) ⁅x, y⁆ :=
        (LieModule.Cohomology.twoCochain_skew c (d i) ⁅x, y⁆).symm
      rw [hskew1, hskew2, hskew3, lie_neg, lie_neg, sub_neg_eq_add] at hd
      have hmid : ⁅x, c (d i) y⁆ - ⁅y, c (d i) x⁆ - c (d i) ⁅x, y⁆ =
          ⁅d i, c x y⁆ + c ⁅x, d i⁆ y - c ⁅y, d i⁆ x := by
        rw [← sub_eq_zero]
        have hd' : -⁅x, c (d i) y⁆ + ⁅y, c (d i) x⁆ + ⁅d i, c x y⁆ +
            c (d i) ⁅x, y⁆ + c ⁅x, d i⁆ y - c ⁅y, d i⁆ x = 0 := by
          simpa only [sub_eq_add_neg, neg_add, neg_neg] using hd
        -- linear combination of hd'
        calc ⁅x, c (d i) y⁆ - ⁅y, c (d i) x⁆ - c (d i) ⁅x, y⁆ -
              (⁅d i, c x y⁆ + c ⁅x, d i⁆ y - c ⁅y, d i⁆ x)
            = -(-⁅x, c (d i) y⁆ + ⁅y, c (d i) x⁆ + ⁅d i, c x y⁆ +
                c (d i) ⁅x, y⁆ + c ⁅x, d i⁆ y - c ⁅y, d i⁆ x) := by abel
          _ = 0 := by rw [hd', neg_zero]
      rw [leibniz_lie x (e i) (c (d i) y), leibniz_lie y (e i) (c (d i) x)]
      have hlin : ⁅e i, ⁅x, c (d i) y⁆⁆ - ⁅e i, ⁅y, c (d i) x⁆⁆ - ⁅e i, c (d i) ⁅x, y⁆⁆ =
          ⁅e i, ⁅x, c (d i) y⁆ - ⁅y, c (d i) x⁆ - c (d i) ⁅x, y⁆⁆ := by
        simp [lie_sub]
      calc (⁅⁅x, e i⁆, c (d i) y⁆ + ⁅e i, ⁅x, c (d i) y⁆⁆) -
            (⁅⁅y, e i⁆, c (d i) x⁆ + ⁅e i, ⁅y, c (d i) x⁆⁆) - ⁅e i, c (d i) ⁅x, y⁆⁆
          = ⁅⁅x, e i⁆, c (d i) y⁆ - ⁅⁅y, e i⁆, c (d i) x⁆ +
              (⁅e i, ⁅x, c (d i) y⁆⁆ - ⁅e i, ⁅y, c (d i) x⁆⁆ - ⁅e i, c (d i) ⁅x, y⁆⁆) := by abel
        _ = ⁅⁅x, e i⁆, c (d i) y⁆ - ⁅⁅y, e i⁆, c (d i) x⁆ +
              ⁅e i, ⁅d i, c x y⁆ + c ⁅x, d i⁆ y - c ⁅y, d i⁆ x⁆ := by rw [hlin, hmid]
        _ = (⁅⁅x, e i⁆, c (d i) y⁆ + ⁅e i, c ⁅x, d i⁆ y⁆) -
              (⁅⁅y, e i⁆, c (d i) x⁆ + ⁅e i, c ⁅y, d i⁆ x⁆) +
              ⁅e i, ⁅d i, c x y⁆⁆ := by simp [lie_add, lie_sub]; abel
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, lie_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  let Φy : S →ₗ[k] S →ₗ[k] M :=
    { toFun := fun a =>
        { toFun := fun b_arg => ⁅a, c b_arg y⁆
          map_add' := fun u v => by simp [lie_add]
          map_smul' := fun r u => by simp [lie_smul] }
      map_add' := fun u v => by ext; simp [add_lie]
      map_smul' := fun r u => by ext; simp [smul_lie] }
  let Φx : S →ₗ[k] S →ₗ[k] M :=
    { toFun := fun a =>
        { toFun := fun b_arg => ⁅a, c b_arg x⁆
          map_add' := fun u v => by simp [lie_add]
          map_smul' := fun r u => by simp [lie_smul] }
      map_add' := fun u v => by ext; simp [add_lie]
      map_smul' := fun r u => by ext; simp [smul_lie] }
  have hc1 := sum_lie_dual B hB_symm hB_nd hB_inv b Φy x
  have hc2 := sum_lie_dual B hB_symm hB_nd hB_inv b Φx y
  change ∑ i, ⁅⁅x, e i⁆, c (d i) y⁆ + ∑ j, ⁅e j, c ⁅x, d j⁆ y⁆ = 0 at hc1
  change ∑ i, ⁅⁅y, e i⁆, c (d i) x⁆ + ∑ j, ⁅e j, c ⁅y, d j⁆ x⁆ = 0 at hc2
  rw [h_gx_y, hc1, hc2, sub_zero, zero_add]
  exact (casimirOfBilin_apply B hB_nd b (c x y)).symm

private lemma casimirOfBilin_eq_of_basis {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Module.Finite k S]
    (B : LinearMap.BilinForm k S) (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (b₁ : Basis ι₁ k S) (b₂ : Basis ι₂ k S) :
    casimirOfBilin (M := M) B hB_nd b₁ = casimirOfBilin (M := M) B hB_nd b₂ := by
  ext m
  simp only [casimirOfBilin_apply]
  let f₁ : ι₁ → S := fun j => (dualEquivOfBilin B hB_nd).symm (b₁.dualBasis j)
  let f₂ : ι₂ → S := fun i => (dualEquivOfBilin B hB_nd).symm (b₂.dualBasis i)
  have hfe₁ : ∀ i j : ι₁, B (f₁ i) (b₁ j) = if i = j then 1 else 0 := by
    intro i j
    change B ((dualEquivOfBilin B hB_nd).symm (b₁.dualBasis i)) (b₁ j) = if i = j then 1 else 0
    have h1 : (dualEquivOfBilin B hB_nd) (f₁ i) = b₁.dualBasis i :=
      (dualEquivOfBilin B hB_nd).apply_symm_apply (b₁.dualBasis i)
    have h2 : B (f₁ i) (b₁ j) = (b₁.dualBasis i) (b₁ j) :=
      congrArg (fun g : Module.Dual k S => g (b₁ j)) h1
    rw [h2, b₁.dualBasis_apply_self]; simp only [eq_comm]
  have hfe₂ : ∀ i j : ι₂, B (f₂ i) (b₂ j) = if i = j then 1 else 0 := by
    intro i j
    change B ((dualEquivOfBilin B hB_nd).symm (b₂.dualBasis i)) (b₂ j) = if i = j then 1 else 0
    have h1 : (dualEquivOfBilin B hB_nd) (f₂ i) = b₂.dualBasis i :=
      (dualEquivOfBilin B hB_nd).apply_symm_apply (b₂.dualBasis i)
    have h2 : B (f₂ i) (b₂ j) = (b₂.dualBasis i) (b₂ j) :=
      congrArg (fun g : Module.Dual k S => g (b₂ j)) h1
    rw [h2, b₂.dualBasis_apply_self]; simp only [eq_comm]
  have he₁_repr : ∀ v : S, v = ∑ j, B v (f₁ j) • b₁ j := by
    intro v
    conv_lhs => rw [← b₁.sum_repr v]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [hB_symm.eq v (f₁ j)]
    have h2 : B (f₁ j) v = (b₁.dualBasis j) v :=
      congrArg (fun g : Module.Dual k S => g v)
        ((dualEquivOfBilin B hB_nd).apply_symm_apply (b₁.dualBasis j))
    rw [h2, b₁.dualBasis_apply]
  have hf₂_repr : ∀ v : S, v = ∑ i, B v (b₂ i) • f₂ i := by
    intro v
    rw [← sub_eq_zero]
    apply hB_nd.1
    intro y
    suffices ∀ j, B (v - ∑ i, B v (b₂ i) • f₂ i) (b₂ j) = 0 by
      conv_lhs => rw [← b₂.sum_repr y]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [this j, mul_zero]
    intro j
    rw [map_sub, map_sum]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    have hsum : ∑ i, B v (b₂ i) * B (f₂ i) (b₂ j) = B v (b₂ j) := by
      simp [hfe₂]
    rw [hsum, sub_self]
  calc ∑ i, ⁅b₁ i, ⁅f₁ i, m⁆⁆
      = ∑ i, ⁅b₁ i, ⁅∑ j, B (f₁ i) (b₂ j) • f₂ j, m⁆⁆ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [hf₂_repr (f₁ i)]
    _ = ∑ i, ∑ j, B (f₁ i) (b₂ j) • ⁅b₁ i, ⁅f₂ j, m⁆⁆ := by
          simp [sum_lie, lie_sum, smul_lie, lie_smul]
    _ = ∑ j, ∑ i, B (b₂ j) (f₁ i) • ⁅b₁ i, ⁅f₂ j, m⁆⁆ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hB_symm.eq]
    _ = ∑ j, ⁅∑ i, B (b₂ j) (f₁ i) • b₁ i, ⁅f₂ j, m⁆⁆ := by
          simp [sum_lie, smul_lie]
    _ = ∑ j, ⁅b₂ j, ⁅f₂ j, m⁆⁆ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← he₁_repr (b₂ j)]

private lemma isKilling_casimir_bijective_on_self [CharZero k] [Module.Finite k S]
    [IsKilling k S] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k S) :
    Function.Bijective
      (casimirOfBilin (M := S) (killingForm k S) (IsKilling.killingForm_nondegenerate k S) b) := by
  have hκ_symm : (killingForm k S).IsSymm := ⟨LieModule.traceForm_comm k S S⟩
  have hκ_nd : (killingForm k S).Nondegenerate := IsKilling.killingForm_nondegenerate k S
  have hκ_inv : ∀ x y z : S, (killingForm k S) ⁅x, y⁆ z + (killingForm k S) y ⁅x, z⁆ = 0 := by
    intro x y z
    change LieModule.traceForm k S S ⁅x, y⁆ z + LieModule.traceForm k S S y ⁅x, z⁆ = 0
    rw [LieModule.traceForm_apply_lie_apply, LieModule.traceForm_comm k S S y,
      LieModule.traceForm_apply_lie_apply, ← lie_skew z y, map_neg, add_neg_cancel]
  let κ := killingForm k S
  let C := casimirOfBilin (M := S) κ hκ_nd b
  have hinj : Function.Injective C := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    let K : LieIdeal k S :=
      { toSubmodule := LinearMap.ker C
        lie_mem := fun {x y} hy => by
          change y ∈ LinearMap.ker C at hy
          change ⁅x, y⁆ ∈ LinearMap.ker C
          rw [LinearMap.mem_ker] at hy ⊢
          change C ⁅x, y⁆ = 0
          rw [← casimirOfBilin_lie κ hκ_symm hκ_nd hκ_inv b x y, hy, lie_zero] }
    have hK_ne : K ≠ ⊥ := fun h => hne (congrArg LieSubmodule.toSubmodule h)
    have hK_nontriv : Nontrivial K := (LieSubmodule.nontrivial_iff_ne_bot k S S).mpr hK_ne
    have hcompl : IsCompl K K.killingCompl := LieIdeal.isCompl_killingCompl K
    have hcompl_sub : IsCompl (K : Submodule k S) (K.killingCompl : Submodule k S) :=
      LieSubmodule.isCompl_toSubmodule.mpr hcompl
    have hsup : (K : Submodule k S) ⊔ (K.killingCompl : Submodule k S) = ⊤ := hcompl_sub.sup_eq_top
    let bK := Module.finBasis k K
    let bKc := Module.finBasis k K.killingCompl
    let e_sum : (K × K.killingCompl) ≃ₗ[k] S :=
      Submodule.prodEquivOfIsCompl (K : Submodule k S) (K.killingCompl : Submodule k S) hcompl_sub
    let b_adapt : Basis (Fin (Module.finrank k K) ⊕ Fin (Module.finrank k K.killingCompl)) k S :=
      (bK.prod bKc).map e_sum
    have h_inl : ∀ i, b_adapt (Sum.inl i) = (bK i : S) := fun i => by
      dsimp only [b_adapt]
      rw [Basis.map_apply, Basis.prod_apply]
      dsimp only [e_sum]
      change (bK i : S) + (0 : K.killingCompl).1 = (bK i : S)
      simp
    have h_inr : ∀ j, b_adapt (Sum.inr j) = (bKc j : S) := fun j => by
      dsimp only [b_adapt]
      rw [Basis.map_apply, Basis.prod_apply]
      dsimp only [e_sum]
      change (0 : K).1 + (bKc j : S) = (bKc j : S)
      simp
    have hC_eq : C = casimirOfBilin (M := S) κ hκ_nd b_adapt :=
      casimirOfBilin_eq_of_basis κ hκ_symm hκ_nd b b_adapt
    -- Restrict C to K: elements of K.killingCompl act as 0 on K, and duals of bK lie in K
    have hκK_symm : (killingForm k K).IsSymm := ⟨LieModule.traceForm_comm k K K⟩
    have hκK_nd : (killingForm k K).Nondegenerate := by
      refine hκK_symm.isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx => ?_
      apply Subtype.ext
      apply hκ_nd.1 x.1
      intro y
      have hy_decomp : y ∈ (K : Submodule k S) ⊔ (K.killingCompl : Submodule k S) :=
        hsup ▸ Submodule.mem_top
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy_decomp
      rw [map_add]
      have h1 : κ x.1 y₁ = 0 := by
        have hx' := hx ⟨y₁, hy₁⟩
        change killingForm k K x ⟨y₁, hy₁⟩ = 0 at hx'
        rw [LieIdeal.killingForm_eq] at hx'
        exact hx'
      have h2 : κ x.1 y₂ = 0 :=
        (LieIdeal.mem_killingCompl k S K).mp hy₂ x.1 x.2
      rw [h1, h2, add_zero]

    let κK := killingForm k K
    -- For each i, dual of b_adapt (Sum.inl i) is in K and equals dual of bK i
    let f_adapt := fun idx => (dualEquivOfBilin κ hκ_nd).symm (b_adapt.dualBasis idx)
    let fK := fun i => (dualEquivOfBilin κK hκK_nd).symm (bK.dualBasis i)
    have hf_inl : ∀ i, f_adapt (Sum.inl i) = (fK i : S) := by
      intro i
      rw [← sub_eq_zero]
      apply hκ_nd.1
      intro y
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      have hy_decomp : y ∈ (K : Submodule k S) ⊔ (K.killingCompl : Submodule k S) :=
        hsup ▸ Submodule.mem_top
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy_decomp
      rw [map_add, map_add]
      have h_lhs1 : κ (f_adapt (Sum.inl i)) y₁ = (bK.dualBasis i) ⟨y₁, hy₁⟩ := by
        have ha : κ (f_adapt (Sum.inl i)) y₁ =
            (b_adapt.dualBasis (Sum.inl i)) y₁ :=
          congrArg (fun g : Module.Dual k S => g y₁)
            ((dualEquivOfBilin κ hκ_nd).apply_symm_apply (b_adapt.dualBasis (Sum.inl i)))
        rw [ha]
        have hy₁_repr := bK.sum_repr ⟨y₁, hy₁⟩
        have hy₁_S : y₁ = ∑ j, (bK.repr ⟨y₁, hy₁⟩ j) • b_adapt (Sum.inl j) := by
          have hval := congrArg Subtype.val hy₁_repr.symm
          change y₁ = ((∑ j, (bK.repr ⟨y₁, hy₁⟩ j) • bK j : K) : S) at hval
          conv_lhs => rw [hval]
          push_cast; simp only [h_inl]
        conv_lhs => rw [hy₁_S]
        simp [map_sum, map_smul, Finsupp.single_apply]
      have h_lhs2 : κ (f_adapt (Sum.inl i)) y₂ = 0 := by
        have ha : κ (f_adapt (Sum.inl i)) y₂ =
            (b_adapt.dualBasis (Sum.inl i)) y₂ :=
          congrArg (fun g : Module.Dual k S => g y₂)
            ((dualEquivOfBilin κ hκ_nd).apply_symm_apply (b_adapt.dualBasis (Sum.inl i)))
        rw [ha]
        have hy₂_repr := bKc.sum_repr ⟨y₂, hy₂⟩
        have hy₂_S : y₂ = ∑ j, (bKc.repr ⟨y₂, hy₂⟩ j) • b_adapt (Sum.inr j) := by
          have hval := congrArg Subtype.val hy₂_repr.symm
          change y₂ = ((∑ j, (bKc.repr ⟨y₂, hy₂⟩ j) • bKc j : K.killingCompl) : S) at hval
          conv_lhs => rw [hval]
          push_cast; simp only [h_inr]
        conv_lhs => rw [hy₂_S]
        simp [map_sum, map_smul]
      have h_rhs1 : κ (fK i : S) y₁ = (bK.dualBasis i) ⟨y₁, hy₁⟩ := by
        have ha : κK (fK i) ⟨y₁, hy₁⟩ = (bK.dualBasis i) ⟨y₁, hy₁⟩ :=
          congrArg (fun g : Module.Dual k K => g ⟨y₁, hy₁⟩)
            ((dualEquivOfBilin κK hκK_nd).apply_symm_apply (bK.dualBasis i))
        change killingForm k K (fK i) ⟨y₁, hy₁⟩ = (bK.dualBasis i) ⟨y₁, hy₁⟩ at ha
        rw [LieIdeal.killingForm_eq] at ha
        exact ha
      have h_rhs2 : κ (fK i : S) y₂ = 0 :=
        (LieIdeal.mem_killingCompl k S K).mp hy₂ (fK i).1 (fK i).2
      rw [h_lhs1, h_lhs2, h_rhs1, h_rhs2]
    have h_inr_mem : ∀ j, f_adapt (Sum.inr j) ∈ K.killingCompl := by
      intro j
      rw [LieIdeal.mem_killingCompl]
      intro z hz
      rw [hκ_symm.eq]
      have ha : κ (f_adapt (Sum.inr j)) z = (b_adapt.dualBasis (Sum.inr j)) z :=
        congrArg (fun g : Module.Dual k S => g z)
          ((dualEquivOfBilin κ hκ_nd).apply_symm_apply (b_adapt.dualBasis (Sum.inr j)))
      rw [ha]
      have hz_repr := bK.sum_repr ⟨z, hz⟩
      have hz_S : z = ∑ i, (bK.repr ⟨z, hz⟩ i) • b_adapt (Sum.inl i) := by
        have hval := congrArg Subtype.val hz_repr.symm
        change z = ((∑ i, (bK.repr ⟨z, hz⟩ i) • bK i : K) : S) at hval
        conv_lhs => rw [hval]
        push_cast; simp only [h_inl]
      conv_lhs => rw [hz_S]
      simp [map_sum, map_smul]
    have hCK_zero : casimirOfBilin (M := K) κK hκK_nd bK = 0 := by
      ext m
      have hm_ker : C m.1 = 0 := m.2
      rw [hC_eq, casimirOfBilin_apply] at hm_ker
      rw [LinearMap.zero_apply, ZeroMemClass.coe_zero]
      change (casimirOfBilin (M := K) κK hκK_nd bK m : S) = 0
      rw [casimirOfBilin_apply]
      have h_inr_zero : ∀ j, ⁅b_adapt (Sum.inr j), ⁅f_adapt (Sum.inr j), m.1⁆⁆ = 0 := by
        intro j
        have h1 : ⁅f_adapt (Sum.inr j), m.1⁆ = 0 := by
          rw [← Submodule.mem_bot k]
          have hmem : ⁅f_adapt (Sum.inr j), m.1⁆ ∈ (K ⊓ K.killingCompl : LieIdeal k S) :=
            ⟨K.lie_mem m.2, by
              rw [← lie_skew]
              exact K.killingCompl.neg_mem (K.killingCompl.lie_mem (h_inr_mem j))⟩
          rw [hcompl.inf_eq_bot] at hmem
          exact hmem
        rw [h1, lie_zero]
      rw [Fintype.sum_sum_type] at hm_ker
      have hsum_inr : ∑ j, ⁅b_adapt (Sum.inr j), ⁅f_adapt (Sum.inr j), m.1⁆⁆ = 0 :=
        Finset.sum_eq_zero fun j _ => h_inr_zero j
      rw [hsum_inr, add_zero] at hm_ker
      rw [← hm_ker]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      change ⁅(bK i : S), ⁅(fK i : S), m.1⁆⁆ = ⁅b_adapt (Sum.inl i), ⁅f_adapt (Sum.inl i), m.1⁆⁆
      rw [hf_inl i, h_inl i]
    have htr := trace_casimirOfTraceForm (k := k) (S := K) (M := K) hκK_symm hκK_nd bK
    change LinearMap.trace k K (casimirOfBilin (M := K) κK hκK_nd bK) = (Module.finrank k K : k) at htr
    rw [hCK_zero, map_zero] at htr
    have hne_zero : (Module.finrank k K : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr hK_nontriv).ne'
    exact hne_zero htr.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

omit [LieModule k S M] in
private lemma whitehead_first_of_trivial [CharZero k] [Module.Finite k S] [IsKilling k S]
    (h_triv : ∀ (x : S) (m : M), ⁅x, m⁆ = 0)
    (f : LieModule.Cohomology.oneCochain k S M) (hf : IsOneCocycle f) :
    IsOneCoboundary f := by
  refine ⟨0, fun z => ?_⟩
  rw [lie_zero]
  let b := Module.finBasis k S
  have hC := isKilling_casimir_bijective_on_self (k := k) (S := S) b
  let C_eq := LinearEquiv.ofBijective
    (casimirOfBilin (M := S) (killingForm k S) (IsKilling.killingForm_nondegenerate k S) b) hC
  have hz : z = casimirOfBilin (M := S) (killingForm k S) (IsKilling.killingForm_nondegenerate k S) b
      (C_eq.symm z) := (C_eq.apply_symm_apply z).symm
  rw [hz, casimirOfBilin_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hf, h_triv, h_triv, sub_zero]

private lemma whitehead_second_of_trivial [CharZero k] [Module.Finite k S] [IsKilling k S]
    (h_triv : ∀ (x : S) (m : M), ⁅x, m⁆ = 0)
    (c : LieModule.Cohomology.twoCochain k S M) (hc : c ∈ LieModule.Cohomology.twoCocycle k S M) :
    ∃ f : LieModule.Cohomology.oneCochain k S M, LieModule.Cohomology.d₁₂ k S M f = c := by
  let b := Module.finBasis k S
  let κ := killingForm k S
  have hκ_symm : κ.IsSymm := ⟨LieModule.traceForm_comm k S S⟩
  have hκ_nd : κ.Nondegenerate := IsKilling.killingForm_nondegenerate k S
  have hκ_inv : ∀ x y z : S, κ ⁅x, y⁆ z + κ y ⁅x, z⁆ = 0 := by
    intro x y z
    change LieModule.traceForm k S S ⁅x, y⁆ z + LieModule.traceForm k S S y ⁅x, z⁆ = 0
    rw [LieModule.traceForm_apply_lie_apply, LieModule.traceForm_comm k S S y,
      LieModule.traceForm_apply_lie_apply, ← lie_skew z y, map_neg, add_neg_cancel]
  let f_bas : Fin (Module.finrank k S) → S :=
    fun i => (dualEquivOfBilin κ hκ_nd).symm (b.dualBasis i)
  have hC_S : Function.Bijective (casimirOfBilin (M := S) κ hκ_nd b) :=
    isKilling_casimir_bijective_on_self b
  let C_S_eq := LinearEquiv.ofBijective (casimirOfBilin (M := S) κ hκ_nd b) hC_S
  have hCW_bij : Function.Bijective (casimirOfBilin (M := S →ₗ[k] M) κ hκ_nd b) := by
    -- Compute (C_W φ) z = φ (∑ i, ⁅f_bas i, ⁅b i, z⁆⁆)
    -- And ∑ i, ⁅f_bas i, ⁅b i, z⁆⁆ = ∑ i, ⁅b i, ⁅f_bas i, z⁆⁆?
    -- Wait: let's check if ∑ i, ⁅f_bas i, ⁅b i, z⁆⁆ = C_S z!
    -- Build Basis b_f from f_bas = (b.dualBasis).map (dualEquivOfBilin κ hκ_nd).symm!
    let b_f : Basis (Fin (Module.finrank k S)) k S :=
      (Basis.dualBasis b).map (dualEquivOfBilin κ hκ_nd).symm
    have hf_dual : ∀ i, (dualEquivOfBilin κ hκ_nd).symm (b_f.dualBasis i) = b i := by
      intro i
      rw [← sub_eq_zero]
      apply hκ_nd.1
      intro y
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      have h1 : κ ((dualEquivOfBilin κ hκ_nd).symm (b_f.dualBasis i)) y = (b_f.dualBasis i) y :=
        congrArg (fun g : Module.Dual k S => g y)
          ((dualEquivOfBilin κ hκ_nd).apply_symm_apply (b_f.dualBasis i))
      rw [h1]
      conv_lhs => rw [← b_f.sum_repr y]
      conv_rhs => rw [← b_f.sum_repr y]
      simp only [map_sum, map_smul, smul_eq_mul, b_f.dualBasis_apply_self, mul_ite, mul_one,
        mul_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hκ_symm.eq (b i) (b_f j)]
      have h2 : κ (b_f j) (b i) = (b.dualBasis j) (b i) :=
        congrArg (fun g : Module.Dual k S => g (b i))
          ((dualEquivOfBilin κ hκ_nd).apply_symm_apply (b.dualBasis j))
      rw [h2, b.dualBasis_apply_self]
      simp [eq_comm]
    have hCS_eq' : casimirOfBilin (M := S) κ hκ_nd b_f =
        casimirOfBilin (M := S) κ hκ_nd b :=
      casimirOfBilin_eq_of_basis κ hκ_symm hκ_nd b_f b
    have hCW_eq : ∀ (φ : S →ₗ[k] M) (z : S),
        casimirOfBilin (M := S →ₗ[k] M) κ hκ_nd b φ z =
          φ (casimirOfBilin (M := S) κ hκ_nd b z) := by
      intro φ z
      rw [casimirOfBilin_apply]
      simp only [LinearMap.coe_sum, Finset.sum_apply]
      rw [← hCS_eq', casimirOfBilin_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlin : ∀ (x : S) (ψ : S →ₗ[k] M) (w : S), ⁅x, ψ⁆ w = ⁅x, ψ w⁆ - ψ ⁅x, w⁆ :=
        fun _ _ _ => rfl
      rw [hlin, h_triv, zero_sub, hlin, h_triv, zero_sub, neg_neg, hf_dual i]
      rfl
    constructor
    · intro φ₁ φ₂ h
      ext z
      have hz := congrArg (fun ψ : S →ₗ[k] M => ψ (C_S_eq.symm z)) h
      rw [hCW_eq, hCW_eq] at hz
      change φ₁ (C_S_eq (C_S_eq.symm z)) = φ₂ (C_S_eq (C_S_eq.symm z)) at hz
      rw [C_S_eq.apply_symm_apply] at hz
      exact hz
    · intro ψ
      refine ⟨ψ ∘ₗ C_S_eq.symm.toLinearMap, ?_⟩
      ext z
      rw [hCW_eq]
      simp [C_S_eq]
  -- Now c : S →ₗ[k] (S →ₗ[k] M) is a 1-cocycle!
  let φ_c : LieModule.Cohomology.oneCochain k S (S →ₗ[k] M) := c.1
  have hφ_c : IsOneCocycle (M := S →ₗ[k] M) φ_c := by
    intro x y
    ext z
    have hc_cocycle := congrArg (fun f : S →ₗ[k] S →ₗ[k] S →ₗ[k] M => f x y z) hc
    simp only [LieModule.Cohomology.d₂₃_apply, h_triv, LinearMap.zero_apply, sub_self,
      zero_add] at hc_cocycle
    have hskew1 : c ⁅x, z⁆ y = - c y ⁅x, z⁆ :=
      (LieModule.Cohomology.twoCochain_skew c y ⁅x, z⁆).symm
    have hskew2 : c ⁅y, z⁆ x = - c x ⁅y, z⁆ :=
      (LieModule.Cohomology.twoCochain_skew c x ⁅y, z⁆).symm
    have hlin : ∀ (u : S) (ψ : S →ₗ[k] M) (w : S), ⁅u, ψ⁆ w = ⁅u, ψ w⁆ - ψ ⁅u, w⁆ :=
      fun _ _ _ => rfl
    rw [LinearMap.sub_apply, hlin, hlin, h_triv, h_triv, zero_sub, zero_sub]
    rw [zero_sub] at hc_cocycle
    rw [← sub_eq_zero]
    calc φ_c ⁅x, y⁆ z - (-φ_c y ⁅x, z⁆ - -φ_c x ⁅y, z⁆)
        = -(- c ⁅x, y⁆ z + c ⁅x, z⁆ y - c ⁅y, z⁆ x) := by
            change c.1 ⁅x, y⁆ z - (-c.1 y ⁅x, z⁆ - -c.1 x ⁅y, z⁆) = _
            rw [hskew1, hskew2]; abel
      _ = 0 := by rw [hc_cocycle, neg_zero]
  obtain ⟨g, hg⟩ := whitehead_first_of_invertible_casimir κ hκ_symm hκ_nd hκ_inv b hCW_bij φ_c hφ_c
  refine ⟨g, ?_⟩
  ext x y
  rw [LieModule.Cohomology.twoCochain_val_apply, LieModule.Cohomology.d₁₂_apply_apply,
    h_triv, h_triv, sub_self, zero_sub]
  have hgx := congrArg (fun ψ : S →ₗ[k] M => ψ y) (hg x)
  change φ_c x y = ⁅x, g⁆ y at hgx
  rw [show ⁅x, g⁆ y = ⁅x, g y⁆ - g ⁅x, y⁆ from rfl, h_triv, zero_sub] at hgx
  exact hgx.symm

private lemma killingCompl_isKilling [Module.Finite k S] [IsKilling k S] (I : LieIdeal k S) :
    IsKilling k I.killingCompl := by
  refine ⟨?_⟩
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  have hcompl : IsCompl I I.killingCompl := LieIdeal.isCompl_killingCompl I
  have hsup := (LieSubmodule.isCompl_toSubmodule.mpr hcompl).sup_eq_top
  apply Subtype.ext
  apply (IsKilling.killingForm_nondegenerate k S).1 x.1
  intro y
  have hy_decomp : y ∈ (I : Submodule k S) ⊔ (I.killingCompl : Submodule k S) :=
    hsup ▸ Submodule.mem_top
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy_decomp
  rw [map_add]
  have h1 : killingForm k S x.1 y₁ = 0 := by
    rw [LieModule.traceForm_comm]
    exact (LieIdeal.mem_killingCompl k S I).mp x.2 y₁ hy₁
  have h2 : killingForm k S x.1 y₂ = 0 := by
    have hx' := (LieIdeal.mem_killingCompl k I.killingCompl ⊤).mp hx ⟨y₂, hy₂⟩
      (LieSubmodule.mem_top _)
    rw [LieModule.traceForm_comm] at hx'
    change killingForm k I.killingCompl x ⟨y₂, hy₂⟩ = 0 at hx'
    rwa [LieIdeal.killingForm_eq] at hx'
  rw [h1, h2, add_zero]

private lemma whitehead_of_isIrreducible [CharZero k] [Module.Finite k S] [IsKilling k S]
    [Module.Finite k M] [LieModule.IsIrreducible k S M] :
    (∀ f : LieModule.Cohomology.oneCochain k S M, IsOneCocycle f → IsOneCoboundary f) ∧
    (∀ c : LieModule.Cohomology.twoCochain k S M,
      c ∈ LieModule.Cohomology.twoCocycle k S M →
      ∃ f : LieModule.Cohomology.oneCochain k S M, LieModule.Cohomology.d₁₂ k S M f = c) := by
  by_cases h_triv : ∀ (x : S) (m : M), ⁅x, m⁆ = 0
  · exact ⟨whitehead_first_of_trivial h_triv, whitehead_second_of_trivial h_triv⟩
  push Not at h_triv
  obtain ⟨x₀, m₀, hx₀m₀⟩ := h_triv
  let I : LieIdeal k S :=
    { toSubmodule := LinearMap.ker (toEnd k S M).toLinearMap
      lie_mem := fun {x y} hy => by
        change y ∈ LinearMap.ker (toEnd k S M).toLinearMap at hy
        change ⁅x, y⁆ ∈ LinearMap.ker (toEnd k S M).toLinearMap
        rw [LinearMap.mem_ker] at hy ⊢
        ext m
        change ⁅⁅x, y⁆, m⁆ = 0
        have hy' : ∀ v : M, ⁅y, v⁆ = 0 := fun v => congrArg (fun f : Module.End k M => f v) hy
        rw [lie_lie, hy' m, hy' ⁅x, m⁆, lie_zero, sub_zero] }
  let J : LieIdeal k S := I.killingCompl
  have hcompl : IsCompl I J := LieIdeal.isCompl_killingCompl I
  have hcompl_sub := LieSubmodule.isCompl_toSubmodule.mpr hcompl
  have hI_act : ∀ x ∈ I, ∀ m : M, ⁅x, m⁆ = 0 := fun x hx m =>
    congrArg (fun f : Module.End k M => f m) (LinearMap.mem_ker.mp hx)
  have hJ_ne : J ≠ ⊥ := by
    intro hJ
    rw [hJ] at hcompl
    have htop : I = ⊤ := by simpa using hcompl.sup_eq_top
    have hx₀ : x₀ ∈ I := htop.symm ▸ LieSubmodule.mem_top x₀
    exact hx₀m₀ (hI_act x₀ hx₀ m₀)
  have hJ_nontriv : Nontrivial J := (LieSubmodule.nontrivial_iff_ne_bot k S S).mpr hJ_ne
  have hJ_killing : IsKilling k J := killingCompl_isKilling I
  have hJ_faith : ∀ y : J, (∀ m : M, ⁅y, m⁆ = 0) → y = 0 := by
    intro y hy
    apply Subtype.ext
    have hyI : y.1 ∈ I := by
      change y.1 ∈ LinearMap.ker (toEnd k S M).toLinearMap
      rw [LinearMap.mem_ker]; ext m; exact hy m
    have hy_inf : y.1 ∈ (I ⊓ J : LieIdeal k S) := ⟨hyI, y.2⟩
    rw [hcompl.inf_eq_bot] at hy_inf
    exact hy_inf
  have hM_trivJ : ∀ m : M, (∀ y : J, ⁅y, m⁆ = 0) → m = 0 := by
    intro m hm
    let T : LieSubmodule k S M := maxTrivSubmodule k S M
    have hm_S : m ∈ T := by
      rw [mem_maxTrivSubmodule]
      intro x
      have hx_decomp : x ∈ (I : Submodule k S) ⊔ (J : Submodule k S) :=
        hcompl_sub.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx_decomp
      rw [add_lie]
      have h1 : ⁅x₁, m⁆ = 0 := hI_act x₁ hx₁ m
      have h2 : ⁅x₂, m⁆ = 0 := hm ⟨x₂, hx₂⟩
      rw [h1, h2, add_zero]
    have hT_ne : T ≠ ⊤ := by
      intro hT
      have hx₀m₀' := (mem_maxTrivSubmodule k S M m₀).mp
        (show m₀ ∈ T by rw [hT]; exact mem_top m₀) x₀
      exact hx₀m₀ hx₀m₀'
    have hT_bot : T = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top T).resolve_right hT_ne
    rw [hT_bot] at hm_S
    exact hm_S
  -- Trace form on J wrt M is nondegenerate
  let B : LinearMap.BilinForm k J := LieModule.traceForm k J M
  have hB_symm : B.IsSymm := ⟨LieModule.traceForm_comm k J M⟩
  have hB_inv : ∀ x y z : J, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0 := by
    intro x y z
    change LieModule.traceForm k J M ⁅x, y⁆ z + LieModule.traceForm k J M y ⁅x, z⁆ = 0
    rw [LieModule.traceForm_apply_lie_apply, LieModule.traceForm_comm k J M y,
      LieModule.traceForm_apply_lie_apply, ← lie_skew z y, map_neg, add_neg_cancel]
  have hB_nd : B.Nondegenerate := by
    refine hB_symm.isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx => ?_
    let K : LieIdeal k J :=
      { toSubmodule := LinearMap.ker B
        lie_mem := fun {a b} hb => by
          change b ∈ LinearMap.ker B at hb
          change ⁅a, b⁆ ∈ LinearMap.ker B
          rw [LinearMap.mem_ker] at hb ⊢
          ext z
          have hinv := hB_inv a b z
          have hbz : B b ⁅a, z⁆ = 0 := congrArg (fun f : Module.Dual k J => f ⁅a, z⁆) hb
          rw [hbz, add_zero] at hinv
          exact hinv }
    have hK_tf : LieModule.traceForm k K M = 0 := by
      ext u v
      have hu : u.1 ∈ LinearMap.ker B := u.2
      rw [LinearMap.mem_ker] at hu
      exact congrArg (fun f : Module.Dual k J => f v.1) hu
    have hK_nilp_mod : LieModule.IsNilpotent (derivedSeries k K 1) M :=
      LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero hK_tf
    have hK_nilp_ring : LieRing.IsNilpotent (derivedSeries k K 1) := by
      rw [LieAlgebra.isNilpotent_iff_forall (R := k)]
      rintro ⟨y, hy⟩
      have h_end_nilp : _root_.IsNilpotent (toEnd k (derivedSeries k K 1) M ⟨y, hy⟩) :=
        (LieModule.isNilpotent_iff_forall' (R := k)).mp hK_nilp_mod ⟨y, hy⟩
      have h_ad_nilp := LieAlgebra.ad_nilpotent_of_nilpotent (R := k) h_end_nilp
      -- Since K acts faithfully on M, toEnd on derivedSeries k K 1 is injective
      let φ : derivedSeries k K 1 →ₗ⁅k⁆ Module.End k M := toEnd k (derivedSeries k K 1) M
      have hφ_inj : Function.Injective φ := by
        intro a b hab
        apply Subtype.ext; apply Subtype.ext
        have h0 := sub_eq_zero.mpr hab
        rw [← map_sub] at h0
        have ha : (a.1.1 - b.1.1 : J) = 0 := hJ_faith (a.1.1 - b.1.1) fun m =>
          congrArg (fun f : Module.End k M => f m) h0
        exact sub_eq_zero.mp ha
      obtain ⟨n, hn⟩ := h_ad_nilp
      refine ⟨n, ?_⟩
      refine LinearMap.ext fun z => ?_
      have hz_eq : φ ((ad k (derivedSeries k K 1) ⟨y, hy⟩ ^ n) z) =
          (ad k (Module.End k M) (φ ⟨y, hy⟩) ^ n) (φ z) := by
        clear hn
        induction n with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', pow_succ']
          simp only [mul_apply_eq_comp]
          rw [← ih]
          change φ ⁅(⟨y, hy⟩ : derivedSeries k K 1), _⁆ = ⁅φ ⟨y, hy⟩, φ _⁆
          exact φ.map_lie _ _
      rw [hn, LinearMap.zero_apply] at hz_eq
      exact hφ_inj (hz_eq.trans (map_zero φ).symm)
    have hK_solv : IsSolvable K := by
      let L₁ : LieIdeal k K := derivedSeriesOfIdeal k K 1 ⊤
      have hL₁_eq : (L₁ : LieSubalgebra k K) = derivedSeries k K 1 := by
        ext x; simp [L₁]
      have : LieRing.IsNilpotent (derivedSeries k K 1) := hK_nilp_ring
      let eL₁ : L₁ ≃ₗ⁅k⁆ derivedSeries k K 1 :=
        { toFun := fun x => ⟨x.1, (SetLike.ext_iff.mp hL₁_eq x.1).mp x.2⟩
          invFun := fun x => ⟨x.1, (SetLike.ext_iff.mp hL₁_eq x.1).mpr x.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl
          map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => rfl
          map_smul' := fun _ ⟨_, _⟩ => rfl
          map_lie' := fun {_ _} => rfl }
      have hL₁_solv : IsSolvable L₁ :=
        (LieAlgebra.solvable_iff_equiv_solvable eL₁).mpr inferInstance
      have : IsLieAbelian (K ⧸ L₁) := ⟨fun a b => by
        obtain ⟨a', rfl⟩ := L₁.surjective_mkQ a
        obtain ⟨b', rfl⟩ := L₁.surjective_mkQ b
        rw [← LieHom.map_lie]
        change L₁.toSubmodule.mkQ ⁅a', b'⁆ = 0
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact LieSubmodule.lie_mem_lie (mem_top a') (mem_top b')⟩
      exact isSolvable_of_isSolvable_ideal_quotient (I := L₁) hL₁_solv inferInstance
    have hK_le : K ≤ radical k J :=
      (LieIdeal.solvable_iff_le_radical k J K).mp hK_solv
    rw [LieAlgebra.radical_eq_bot] at hK_le
    have hx_ker : x ∈ LinearMap.ker B := by
      rw [LinearMap.mem_ker]; ext y; exact hx y
    change x ∈ K at hx_ker
    simpa using hK_le hx_ker
  let bJ := Module.finBasis k J
  let C := casimirOfBilin (M := M) B hB_nd bJ
  have hC_lie_S : ∀ (x : S) (m : M), ⁅x, C m⁆ = C ⁅x, m⁆ := by
    intro x m
    have hx_decomp : x ∈ (I : Submodule k S) ⊔ (J : Submodule k S) :=
      hcompl_sub.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx_decomp
    rw [add_lie, add_lie]
    have h1 : ⁅x₁, C m⁆ = 0 := hI_act x₁ hx₁ (C m)
    have h2 : ⁅x₁, m⁆ = 0 := hI_act x₁ hx₁ m
    rw [h1, h2, zero_add, zero_add]
    exact casimirOfBilin_lie B hB_symm hB_nd hB_inv bJ ⟨x₂, hx₂⟩ m
  have hC_tr : LinearMap.trace k M C = (Module.finrank k J : k) :=
    trace_casimirOfTraceForm hB_symm hB_nd bJ
  have hC_ne : C ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC_tr
    exact (Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr hJ_nontriv).ne') hC_tr.symm
  have hC_bij : Function.Bijective C := by
    let kerC : LieSubmodule k S M :=
      { toSubmodule := LinearMap.ker C
        lie_mem := fun {x m} hm => by
          change m ∈ LinearMap.ker C at hm
          change ⁅x, m⁆ ∈ LinearMap.ker C
          rw [LinearMap.mem_ker] at hm ⊢
          rw [← hC_lie_S x m, hm, lie_zero] }
    have hker_ne : kerC ≠ ⊤ := by
      intro htop
      apply hC_ne
      ext m
      have hm : m ∈ LinearMap.ker C := by
        change m ∈ kerC
        rw [htop]
        trivial
      exact LinearMap.mem_ker.mp hm
    have hker_bot : kerC = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top kerC).resolve_right hker_ne
    have hinj : Function.Injective C := by
      rw [← LinearMap.ker_eq_bot]
      exact congrArg LieSubmodule.toSubmodule hker_bot
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Auxiliary: [I, J] = 0 in S
  have hIJ_zero : ∀ x ∈ I, ∀ y ∈ J, ⁅x, y⁆ = 0 := by
    intro x hx y hy
    rw [← Submodule.mem_bot k]
    have hmem : ⁅x, y⁆ ∈ (I ⊓ J : LieIdeal k S) :=
      ⟨by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx), J.lie_mem hy⟩
    rwa [hcompl.inf_eq_bot] at hmem
  -- Projection from S to I and J via e_sum : (I × J) ≃ₗ[k] S
  let e_sum : (I × J) ≃ₗ[k] S :=
    Submodule.prodEquivOfIsCompl (I : Submodule k S) (J : Submodule k S) hcompl_sub
  have he_sum_apply : ∀ (x : I) (y : J), e_sum (x, y) = x.1 + y.1 := fun _ _ => rfl
  have h1_J : ∀ (fJ : LieModule.Cohomology.oneCochain k J M),
      IsOneCocycle fJ → IsOneCoboundary fJ :=
    whitehead_first_of_invertible_casimir B hB_symm hB_nd hB_inv bJ hC_bij
  have h2_J : ∀ (cJ : LieModule.Cohomology.twoCochain k J M),
      cJ ∈ LieModule.Cohomology.twoCocycle k J M →
      ∃ fJ : LieModule.Cohomology.oneCochain k J M, LieModule.Cohomology.d₁₂ k J M fJ = cJ :=
    whitehead_second_of_invertible_casimir B hB_symm hB_nd hB_inv bJ hC_bij
  constructor
  · -- H¹(S, M) = 0
    intro f hf
    let fJ : LieModule.Cohomology.oneCochain k J M := f ∘ₗ J.incl.toLinearMap
    have hfJ : IsOneCocycle fJ := fun y₁ y₂ => hf y₁.1 y₂.1
    obtain ⟨m, hm⟩ := h1_J fJ hfJ
    refine ⟨m, fun z => ?_⟩
    have hz_decomp : z ∈ (I : Submodule k S) ⊔ (J : Submodule k S) :=
      hcompl_sub.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz_decomp
    have hfx : f x = 0 := by
      apply hM_trivJ
      intro w
      have h0 : f ⁅x, w.1⁆ = 0 := by rw [hIJ_zero x hx w.1 w.2, map_zero]
      rw [hf x w.1, hI_act x hx (f w.1), zero_sub, neg_eq_zero] at h0
      exact h0
    have hx_act : ⁅x, m⁆ = 0 := hI_act x hx m
    rw [map_add, add_lie, hfx, hx_act, zero_add, zero_add]
    exact hm ⟨y, hy⟩
  · -- H²(S, M) = 0
    intro c hc
    let cJ : LieModule.Cohomology.twoCochain k J M :=
      { val := (c.1.comp J.incl.toLinearMap).compl₂ J.incl.toLinearMap
        property := fun y => c.2 y.1 }
    have hcJ : cJ ∈ LieModule.Cohomology.twoCocycle k J M := by
      rw [LieModule.Cohomology.twoCocycle, LinearMap.mem_ker]
      ext y₁ y₂ y₃
      exact congrArg (fun f : S →ₗ[k] S →ₗ[k] S →ₗ[k] M => f y₁.1 y₂.1 y₃.1) hc
    obtain ⟨gJ, hgJ⟩ := h2_J cJ hcJ
    let g₁ : LieModule.Cohomology.oneCochain k S M :=
      gJ ∘ₗ (LinearMap.snd k I J) ∘ₗ e_sum.symm.toLinearMap
    have hg₁_I : ∀ x : I, g₁ x.1 = 0 := fun x => by
      have hsym : e_sum.symm x.1 = (x, 0) :=
        e_sum.symm_apply_eq.mpr (by rw [he_sum_apply, ZeroMemClass.coe_zero, add_zero])
      simp [g₁, hsym]
    have hg₁_J : ∀ y : J, g₁ y.1 = gJ y := fun y => by
      have hsym : e_sum.symm y.1 = (0, y) :=
        e_sum.symm_apply_eq.mpr (by rw [he_sum_apply, ZeroMemClass.coe_zero, zero_add])
      simp [g₁, hsym]
    let c' : LieModule.Cohomology.twoCochain k S M := c - LieModule.Cohomology.d₁₂ k S M g₁
    have hc' : c' ∈ LieModule.Cohomology.twoCocycle k S M := by
      rw [LieModule.Cohomology.twoCocycle, LinearMap.mem_ker] at hc ⊢
      dsimp only [c']
      rw [show c - LieModule.Cohomology.d₁₂ k S M g₁ =
          c + (-1 : k) • LieModule.Cohomology.d₁₂ k S M g₁ from
            Subtype.ext (by ext x y; simp [sub_eq_add_neg]),
        map_add, map_smul, hc,
        show LieModule.Cohomology.d₂₃ k S M (LieModule.Cohomology.d₁₂ k S M g₁) = 0 from
          LinearMap.congr_fun (LieModule.Cohomology.d₂₃_comp_d₁₂ k S M) g₁,
        smul_zero, add_zero]
    have hc'_JJ : ∀ y₁ y₂ : J, c' y₁.1 y₂.1 = 0 := fun y₁ y₂ => by
      change c y₁.1 y₂.1 - (⁅y₁.1, g₁ y₂.1⁆ - ⁅y₂.1, g₁ y₁.1⁆ - g₁ ⁅y₁.1, y₂.1⁆) = 0
      rw [hg₁_J y₂, hg₁_J y₁, show ⁅y₁.1, y₂.1⁆ = (⁅y₁, y₂⁆ : J).1 from rfl, hg₁_J ⁅y₁, y₂⁆]
      have h := congrArg (fun d : LieModule.Cohomology.twoCochain k J M => d y₁ y₂) hgJ
      rw [LieModule.Cohomology.d₁₂_apply_apply] at h
      exact sub_eq_zero.mpr h.symm
    -- For each x : I, y ↦ c' x.1 y.1 is a 1-cocycle on J
    have hc'_coc_I : ∀ x : I, IsOneCocycle
        ({ toFun := fun y : J => c' x.1 y.1
           map_add' := fun y₁ y₂ => by simp
           map_smul' := fun r y => by simp } : LieModule.Cohomology.oneCochain k J M) := by
      intro x y₁ y₂
      change c' x.1 ⁅y₁.1, y₂.1⁆ = ⁅y₁.1, c' x.1 y₂.1⁆ - ⁅y₂.1, c' x.1 y₁.1⁆
      have hd := congrArg (fun f : S →ₗ[k] S →ₗ[k] S →ₗ[k] M => f x.1 y₁.1 y₂.1) hc'
      simp only [LieModule.Cohomology.d₂₃_apply, LinearMap.zero_apply] at hd
      have hx_act1 : ⁅x.1, c' y₁.1 y₂.1⁆ = 0 := hI_act x.1 x.2 _
      have hx_lie1 : ⁅x.1, y₁.1⁆ = 0 := hIJ_zero x.1 x.2 y₁.1 y₁.2
      have hx_lie2 : ⁅x.1, y₂.1⁆ = 0 := hIJ_zero x.1 x.2 y₂.1 y₂.2
      simp only [hx_act1, hx_lie1, hx_lie2, zero_sub, map_zero, LinearMap.zero_apply,
        sub_zero, add_zero] at hd
      -- hd : -⁅y₁.1, c' x.1 y₂.1⁆ + ⁅y₂.1, c' x.1 y₁.1⁆ - c' ⁅y₁.1, y₂.1⁆ x.1 = 0
      have hskew : c' ⁅y₁.1, y₂.1⁆ x.1 = - c' x.1 ⁅y₁.1, y₂.1⁆ :=
        (LieModule.Cohomology.twoCochain_skew c' x.1 ⁅y₁.1, y₂.1⁆).symm
      rw [hskew, sub_neg_eq_add] at hd
      rw [← sub_eq_zero]
      have hd' : -⁅y₁.1, c' x.1 y₂.1⁆ + ⁅y₂.1, c' x.1 y₁.1⁆ + c' x.1 ⁅y₁.1, y₂.1⁆ = 0 := hd
      rw [← hd']
      abel
    -- Choose hI x ∈ M for each x : I such that c' x.1 y.1 = ⁅y.1, hI x⁆
    have hhI_ex : ∀ x : I, ∃ m : M, ∀ y : J, c' x.1 y.1 = ⁅y.1, m⁆ := fun x =>
      h1_J _ (hc'_coc_I x)
    let hI : I →ₗ[k] M :=
      { toFun := fun x => Classical.choose (hhI_ex x)
        map_add' := fun x₁ x₂ => by
          rw [← sub_eq_zero]
          apply hM_trivJ
          intro y
          rw [lie_sub, sub_eq_zero, lie_add]
          change ⁅(y : S), _⁆ = ⁅(y : S), _⁆ + ⁅(y : S), _⁆
          rw [← Classical.choose_spec (hhI_ex (x₁ + x₂)) y,
            ← Classical.choose_spec (hhI_ex x₁) y,
            ← Classical.choose_spec (hhI_ex x₂) y]
          simp
        map_smul' := fun r x => by
          simp only [RingHom.id_apply]
          rw [← sub_eq_zero]
          apply hM_trivJ
          intro y
          rw [lie_sub, sub_eq_zero, lie_smul]
          change ⁅(y : S), _⁆ = r • ⁅(y : S), _⁆
          rw [← Classical.choose_spec (hhI_ex (r • x)) y,
            ← Classical.choose_spec (hhI_ex x) y]
          simp }
    let g₂ : LieModule.Cohomology.oneCochain k S M :=
      (-hI) ∘ₗ (LinearMap.fst k I J) ∘ₗ e_sum.symm.toLinearMap
    have hg₂_I : ∀ x : I, g₂ x.1 = - hI x := fun x => by
      have hsym : e_sum.symm x.1 = (x, 0) :=
        e_sum.symm_apply_eq.mpr (by rw [he_sum_apply, ZeroMemClass.coe_zero, add_zero])
      simp [g₂, hsym]
    have hg₂_J : ∀ y : J, g₂ y.1 = 0 := fun y => by
      have hsym : e_sum.symm y.1 = (0, y) :=
        e_sum.symm_apply_eq.mpr (by rw [he_sum_apply, ZeroMemClass.coe_zero, zero_add])
      simp [g₂, hsym]
    let c'' : LieModule.Cohomology.twoCochain k S M := c' - LieModule.Cohomology.d₁₂ k S M g₂
    have hc'' : c'' ∈ LieModule.Cohomology.twoCocycle k S M := by
      rw [LieModule.Cohomology.twoCocycle, LinearMap.mem_ker] at hc' ⊢
      dsimp only [c'']
      rw [show c' - LieModule.Cohomology.d₁₂ k S M g₂ =
          c' + (-1 : k) • LieModule.Cohomology.d₁₂ k S M g₂ from
            Subtype.ext (by ext x y; simp [sub_eq_add_neg]),
        map_add, map_smul, hc',
        show LieModule.Cohomology.d₂₃ k S M (LieModule.Cohomology.d₁₂ k S M g₂) = 0 from
          LinearMap.congr_fun (LieModule.Cohomology.d₂₃_comp_d₁₂ k S M) g₂,
        smul_zero, add_zero]
    have hc''_JJ : ∀ y₁ y₂ : J, c'' y₁.1 y₂.1 = 0 := fun y₁ y₂ => by
      change c' y₁.1 y₂.1 - (⁅y₁.1, g₂ y₂.1⁆ - ⁅y₂.1, g₂ y₁.1⁆ - g₂ ⁅y₁.1, y₂.1⁆) = 0
      rw [hc'_JJ y₁ y₂, hg₂_J y₂, hg₂_J y₁, show ⁅y₁.1, y₂.1⁆ = (⁅y₁, y₂⁆ : J).1 from rfl,
        hg₂_J ⁅y₁, y₂⁆, lie_zero, lie_zero, sub_self, sub_zero, sub_zero]
    have hc''_IJ : ∀ (x : I) (y : J), c'' x.1 y.1 = 0 := fun x y => by
      change c' x.1 y.1 - (⁅x.1, g₂ y.1⁆ - ⁅y.1, g₂ x.1⁆ - g₂ ⁅x.1, y.1⁆) = 0
      simp only [hg₂_J, lie_zero, hg₂_I, lie_neg, hIJ_zero x.1 x.2 y.1 y.2, map_zero,
        sub_zero, zero_sub, neg_neg]
      rw [Classical.choose_spec (hhI_ex x) y]
      change ⁅y.1, hI x⁆ - ⁅y.1, hI x⁆ = 0
      exact sub_self _
    have hc''_II : ∀ x₁ x₂ : I, c'' x₁.1 x₂.1 = 0 := fun x₁ x₂ => by
      apply hM_trivJ
      intro y
      have hd := congrArg (fun f : S →ₗ[k] S →ₗ[k] S →ₗ[k] M => f x₁.1 x₂.1 y.1) hc''
      simp only [LieModule.Cohomology.d₂₃_apply, LinearMap.zero_apply] at hd
      have hx₁_act : ⁅x₁.1, c'' x₂.1 y.1⁆ = 0 := hI_act x₁.1 x₁.2 _
      have hx₂_act : ⁅x₂.1, c'' x₁.1 y.1⁆ = 0 := hI_act x₂.1 x₂.2 _
      have h1 : c'' ⁅x₁.1, y.1⁆ x₂.1 = 0 := by rw [hIJ_zero x₁.1 x₁.2 y.1 y.2, map_zero, LinearMap.zero_apply]
      have h2 : c'' ⁅x₂.1, y.1⁆ x₁.1 = 0 := by rw [hIJ_zero x₂.1 x₂.2 y.1 y.2, map_zero, LinearMap.zero_apply]
      have h3 : c'' ⁅x₁.1, x₂.1⁆ y.1 = 0 := hc''_IJ ⁅x₁, x₂⁆ y
      simp only [hx₁_act, hx₂_act, h1, h2, h3, sub_zero, zero_add] at hd
      simpa using hd
    have hc''_zero : c'' = 0 := by
      ext z₁ z₂
      have hz₁ : z₁ ∈ (I : Submodule k S) ⊔ (J : Submodule k S) :=
        hcompl_sub.sup_eq_top ▸ Submodule.mem_top
      have hz₂ : z₂ ∈ (I : Submodule k S) ⊔ (J : Submodule k S) :=
        hcompl_sub.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hz₁
      obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hz₂
      change c'' (x₁ + y₁) (x₂ + y₂) = 0
      simp only [map_add, LinearMap.add_apply]
      have hji : c'' y₁ x₂ = 0 := by
        rw [← neg_eq_zero, LieModule.Cohomology.twoCochain_skew c'' y₁ x₂]
        exact hc''_IJ ⟨x₂, hx₂⟩ ⟨y₁, hy₁⟩
      rw [hc''_II ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩, hc''_IJ ⟨x₁, hx₁⟩ ⟨y₂, hy₂⟩, hji,
        hc''_JJ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩]
      simp
    have h_eq : LieModule.Cohomology.d₁₂ k S M (g₁ + g₂) = c := by
      rw [map_add, ← sub_eq_zero]
      have hc''_eq : LieModule.Cohomology.d₁₂ k S M g₁ + LieModule.Cohomology.d₁₂ k S M g₂ - c = -c'' := by
        dsimp only [c'', c']; abel
      rw [hc''_eq, hc''_zero]
      ext; simp
    exact ⟨g₁ + g₂, h_eq⟩

end Casimir

section Whitehead

universe u_1 u_2 u_3

open LieModule

private lemma whitehead_first_and_second_aux
    {k : Type u_1} {S : Type u_2}
    [Field k] [LieRing S] [LieAlgebra k S] [CharZero k] [Module.Finite k S] [IsKilling k S] :
    ∀ (n : ℕ) {M : Type u_3} [AddCommGroup M] [Module k M] [LieRingModule S M]
      [LieModule k S M] [Module.Finite k M], Module.finrank k M ≤ n →
      (∀ f : Cohomology.oneCochain k S M, IsOneCocycle f → IsOneCoboundary f) ∧
      (∀ c ∈ Cohomology.twoCocycle k S M, ∃ f, Cohomology.d₁₂ k S M f = c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ _ hfin
    by_cases hM_sub : Subsingleton M
    · refine ⟨fun f _ => ⟨0, fun x => Subsingleton.elim _ _⟩,
        fun c _ => ⟨0, by ext x y; exact Subsingleton.elim _ _⟩⟩
    have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM_sub
    let P : Set ℕ := {d : ℕ | ∃ N : LieSubmodule k S M, N ≠ ⊥ ∧ Module.finrank k N = d}
    have hP : P.Nonempty := ⟨Module.finrank k (⊤ : LieSubmodule k S M), ⊤, top_ne_bot, rfl⟩
    obtain ⟨N, hN_ne, hN_dim⟩ := Nat.sInf_mem hP
    have hN_min : ∀ K : LieSubmodule k S M, K ≠ ⊥ → K ≤ N → K = N := by
      intro K hK_ne hK_le
      have hK_mem : Module.finrank k K ∈ P := ⟨K, hK_ne, rfl⟩
      have h_le : Module.finrank k N ≤ Module.finrank k K := by
        rw [hN_dim]
        exact Nat.sInf_le hK_mem
      exact SetLike.ext (Submodule.ext_iff.mp
        (Submodule.eq_of_le_of_finrank_le hK_le h_le))
    by_cases hN_top : N = ⊤
    · have hM_irred : IsIrreducible k S M := by
        refine IsIrreducible.mk fun K hK_bot => ?_
        rw [← hN_top]
        exact hN_min K hK_bot (hN_top ▸ le_top)
      exact whitehead_of_isIrreducible
    · have hN_sub_ne_bot : N.toSubmodule ≠ ⊥ := fun h =>
        hN_ne (SetLike.ext (Submodule.ext_iff.mp h))
      have hN_nontriv : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN_sub_ne_bot
      have hN_pos : 0 < Module.finrank k N := Module.finrank_pos
      have hN_sub_ne_top : N.toSubmodule ≠ ⊤ := fun h =>
        hN_top (SetLike.ext (Submodule.ext_iff.mp h))
      have hN_lt_M : Module.finrank k N < Module.finrank k M :=
        Submodule.finrank_lt hN_sub_ne_top
      have hQ_lt_M : Module.finrank k (M ⧸ N) < Module.finrank k M := by
        have hsum : Module.finrank k (M ⧸ N) + Module.finrank k N = Module.finrank k M :=
          Submodule.finrank_quotient_add_finrank N.toSubmodule
        omega
      obtain ⟨h1_N, h2_N⟩ := ih (Module.finrank k N) (lt_of_lt_of_le hN_lt_M hfin) (M := N) le_rfl
      obtain ⟨h1_Q, h2_Q⟩ :=
        ih (Module.finrank k (M ⧸ N)) (lt_of_lt_of_le hQ_lt_M hfin) (M := M ⧸ N) le_rfl
      let π : M →ₗ⁅k,S⁆ M ⧸ N :=
        { toLinearMap := N.toSubmodule.mkQ
          map_lie' := fun {_ _} => rfl }
      let ι : N →ₗ⁅k,S⁆ M := N.incl
      constructor
      · intro f hf
        let fQ : Cohomology.oneCochain k S (M ⧸ N) := π.toLinearMap ∘ₗ f
        have hfQ : IsOneCocycle fQ := by
          intro x y
          simp only [fQ, LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, hf x y,
            map_sub, LieModuleHom.map_lie]
        obtain ⟨mQ, hmQ⟩ := h1_Q fQ hfQ
        obtain ⟨m₁, rfl⟩ := Submodule.mkQ_surjective N.toSubmodule mQ
        let f' : Cohomology.oneCochain k S M := f -
          { toFun := fun x => ⁅x, m₁⁆
            map_add' := fun x₁ x₂ => add_lie x₁ x₂ m₁
            map_smul' := fun r x => by simp [smul_lie] }
        have hf'_mem : ∀ x : S, f' x ∈ N := by
          intro x
          change f x - ⁅x, m₁⁆ ∈ N.toSubmodule
          rw [← Submodule.Quotient.mk_eq_zero]
          change π (f x - ⁅x, m₁⁆) = 0
          rw [map_sub, LieModuleHom.map_lie]
          exact sub_eq_zero.mpr (hmQ x)
        let fN : Cohomology.oneCochain k S N :=
          { toFun := fun x => ⟨f' x, hf'_mem x⟩
            map_add' := fun x₁ x₂ => Subtype.ext (f'.map_add x₁ x₂)
            map_smul' := fun r x => Subtype.ext (f'.map_smul r x) }
        have hfN : IsOneCocycle fN := by
          intro x y
          apply Subtype.ext
          change f' ⁅x, y⁆ = ⁅x, f' y⁆ - ⁅y, f' x⁆
          change f ⁅x, y⁆ - ⁅⁅x, y⁆, m₁⁆ = (⁅x, f y - ⁅y, m₁⁆⁆ - ⁅y, f x - ⁅x, m₁⁆⁆)
          rw [hf x y, lie_sub, lie_sub, lie_lie]
          abel
        obtain ⟨n₀, hn₀⟩ := h1_N fN hfN
        refine ⟨m₁ + n₀.1, fun x => ?_⟩
        have hxN : f x - ⁅x, m₁⁆ = ⁅x, n₀.1⁆ := congrArg Subtype.val (hn₀ x)
        rw [lie_add, ← hxN]
        abel
      · intro c hc
        let cQ : Cohomology.twoCochain k S (M ⧸ N) :=
          ⟨{ toFun := fun x => π.toLinearMap ∘ₗ c x
             map_add' := fun x₁ x₂ => by ext y; simp [map_add]
             map_smul' := fun r x => by ext y; simp [map_smul] },
            fun x => by simp⟩
        have hcQ : cQ ∈ Cohomology.twoCocycle k S (M ⧸ N) := by
          rw [Cohomology.twoCocycle, LinearMap.mem_ker] at hc ⊢
          ext x y z
          have h := congrArg (fun d => d x y z) hc
          simp only [Cohomology.d₂₃_apply, LinearMap.zero_apply] at h ⊢
          have hπ := congrArg π h
          simp only [map_zero, map_add, map_sub, LieModuleHom.map_lie] at hπ
          exact hπ
        obtain ⟨gQ, hgQ⟩ := h2_Q cQ hcQ
        have hπ_surj : Function.Surjective π.toLinearMap := Submodule.mkQ_surjective N.toSubmodule
        obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π.toLinearMap
          (LinearMap.range_eq_top.mpr hπ_surj)
        have hs_apply : ∀ q : M ⧸ N, π (s q) = q := fun q => LinearMap.congr_fun hs q
        let g₁ : Cohomology.oneCochain k S M := s ∘ₗ gQ
        let c' : Cohomology.twoCochain k S M := c - Cohomology.d₁₂ k S M g₁
        have hc' : c' ∈ Cohomology.twoCocycle k S M := by
          rw [Cohomology.twoCocycle, LinearMap.mem_ker] at hc ⊢
          dsimp only [c']
          rw [show c - Cohomology.d₁₂ k S M g₁ =
              c + (-1 : k) • Cohomology.d₁₂ k S M g₁ from
                Subtype.ext (by ext x y; simp [sub_eq_add_neg]),
            map_add, map_smul, hc,
            show Cohomology.d₂₃ k S M (Cohomology.d₁₂ k S M g₁) = 0 from
              LinearMap.congr_fun (Cohomology.d₂₃_comp_d₁₂ k S M) g₁,
            smul_zero, add_zero]
        have hc'_mem : ∀ x y : S, c' x y ∈ N := by
          intro x y
          change c' x y ∈ N.toSubmodule
          rw [← Submodule.Quotient.mk_eq_zero]
          change π (c' x y) = 0
          dsimp only [c']
          change π (c x y - (⁅x, s (gQ y)⁆ - ⁅y, s (gQ x)⁆ - s (gQ ⁅x, y⁆))) = 0
          rw [map_sub, map_sub, map_sub, LieModuleHom.map_lie, LieModuleHom.map_lie,
            hs_apply, hs_apply, hs_apply]
          have h := congrArg (fun d : Cohomology.twoCochain k S (M ⧸ N) => d x y) hgQ
          rw [Cohomology.d₁₂_apply_apply] at h
          exact sub_eq_zero.mpr h.symm
        let cN : Cohomology.twoCochain k S N :=
          ⟨{ toFun := fun x =>
               { toFun := fun y => ⟨c' x y, hc'_mem x y⟩
                 map_add' := fun y₁ y₂ => Subtype.ext ((c' x).map_add y₁ y₂)
                 map_smul' := fun r y => Subtype.ext ((c' x).map_smul r y) }
             map_add' := fun x₁ x₂ => by ext y; exact LinearMap.congr_fun (c'.1.map_add x₁ x₂) y
             map_smul' := fun r x => by ext y; exact LinearMap.congr_fun (c'.1.map_smul r x) y },
            fun x => Subtype.ext (c'.2 x)⟩
        have hcN : cN ∈ Cohomology.twoCocycle k S N := by
          rw [Cohomology.twoCocycle, LinearMap.mem_ker] at hc' ⊢
          ext x y z
          have h := congrArg (fun d => d x y z) hc'
          simp only [Cohomology.d₂₃_apply, LinearMap.zero_apply] at h ⊢
          exact h
        obtain ⟨gN, hgN⟩ := h2_N cN hcN
        let g₂ : Cohomology.oneCochain k S M := ι.toLinearMap ∘ₗ gN
        refine ⟨g₁ + g₂, ?_⟩
        rw [map_add]
        ext x y
        have h_c' : Cohomology.d₁₂ k S M g₂ x y = c' x y := by
          rw [Cohomology.d₁₂_apply_apply]
          have h := congrArg (fun d : Cohomology.twoCochain k S N => (d x y).1) hgN
          rw [Cohomology.d₁₂_apply_apply] at h
          exact h
        change (Cohomology.d₁₂ k S M g₁ x y) + (Cohomology.d₁₂ k S M g₂ x y) = c x y
        rw [h_c']
        change (Cohomology.d₁₂ k S M g₁ x y) + (c x y - Cohomology.d₁₂ k S M g₁ x y) = c x y
        abel

/-- **Whitehead's First Lemma**: For a finite-dimensional semisimple Lie algebra `S` over a
field `k` of characteristic zero and any finite-dimensional `S`-module `M`, every 1-cocycle
`S →ₗ[k] M` is a 1-coboundary (`H¹(S, M) = 0`). -/
theorem whitehead_first_lemma
    {k : Type*} {S : Type*} {M : Type*}
    [Field k] [LieRing S] [LieAlgebra k S] [AddCommGroup M] [Module k M]
    [LieRingModule S M] [LieModule k S M]
    [CharZero k] [Module.Finite k S] [LieAlgebra.HasTrivialRadical k S] [Module.Finite k M]
    (f : S →ₗ[k] M) (hf : ∀ x y : S, f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆) :
    ∃ m : M, ∀ x : S, f x = ⁅x, m⁆ :=
  (whitehead_first_and_second_aux (Module.finrank k M) le_rfl).1 f hf

/-- **Whitehead's Second Lemma**: For a finite-dimensional semisimple Lie algebra `S` over a
field `k` of characteristic zero and any finite-dimensional `S`-module `M`, every 2-cocycle
is a 2-coboundary (`H²(S, M) = 0`). -/
theorem whitehead_second_lemma
    {k : Type*} {S : Type*} {M : Type*}
    [Field k] [LieRing S] [LieAlgebra k S] [AddCommGroup M] [Module k M]
    [LieRingModule S M] [LieModule k S M]
    [CharZero k] [Module.Finite k S] [LieAlgebra.HasTrivialRadical k S] [Module.Finite k M]
    (c : LieModule.Cohomology.twoCocycle k S M) :
    ∃ f : LieModule.Cohomology.oneCochain k S M,
      LieModule.Cohomology.d₁₂ k S M f = c.1 :=
  (whitehead_first_and_second_aux (Module.finrank k M) le_rfl).2 c.1 c.2

end Whitehead

section Levi

universe u_1 u_2

open LieAlgebra

private lemma hasTrivialRadical_of_equiv
    {k : Type u_1} {L₁ : Type*} {L₂ : Type*}
    [Field k] [LieRing L₁] [LieAlgebra k L₁] [LieRing L₂] [LieAlgebra k L₂]
    [IsNoetherian k L₁] [IsNoetherian k L₂]
    (e : L₁ ≃ₗ⁅k⁆ L₂) [HasTrivialRadical k L₁] :
    HasTrivialRadical k L₂ := by
  refine ⟨eq_bot_iff.mpr fun x hx => ?_⟩
  let I : LieIdeal k L₁ := (radical k L₂).comap e.toLieHom
  have hI_solv : IsSolvable I := by
    let eI : I ≃ₗ⁅k⁆ radical k L₂ :=
      { toFun := fun y => ⟨e y.1, y.2⟩
        invFun := fun y => ⟨e.symm y.1, by simp [I]⟩
        left_inv := fun ⟨_, _⟩ => by ext; simp
        right_inv := fun ⟨_, _⟩ => by ext; simp
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by ext; simp
        map_smul' := fun _ ⟨_, _⟩ => by ext; simp
        map_lie' := fun {_ _} => by ext; simp [e.map_lie] }
    exact (solvable_iff_equiv_solvable eI).mpr inferInstance
  have hI_le : I ≤ radical k L₁ := (LieIdeal.solvable_iff_le_radical k L₁ I).mp hI_solv
  rw [radical_eq_bot] at hI_le
  have hmem : e.symm x ∈ I := by
    change e (e.symm x) ∈ radical k L₂
    simpa using hx
  have h0 : e.symm x = 0 := hI_le hmem
  simpa using congrArg e h0

private lemma hasTrivialRadical_quotient_radical
    {k : Type u_1} {L : Type u_2}
    [Field k] [LieRing L] [LieAlgebra k L] [Module.Finite k L] :
    HasTrivialRadical k (L ⧸ radical k L) := by
  let R := radical k L
  refine ⟨eq_bot_iff.mpr fun q hq => ?_⟩
  let J := radical k (L ⧸ R)
  let J' : LieIdeal k L := J.comap R.mkQ
  let I₀ : LieIdeal k J' := R.comap J'.incl
  have hI₀_solv : IsSolvable I₀ := by
    let f : I₀ →ₗ⁅k⁆ R :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun {_ _} => rfl }
    have hf : Function.Injective f := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : R => z.1) h))
    exact hf.lieAlgebra_isSolvable
  let φ : J' →ₗ⁅k⁆ J :=
    { toFun := fun x => ⟨R.mkQ x.1, x.2⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp
      map_lie' := fun {_ _} => by ext; simp }
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx⟩ := R.surjective_mkQ y.1
    exact ⟨⟨x, by change R.mkQ x ∈ J; rw [hx]; exact y.2⟩, Subtype.ext hx⟩
  have hφ_ker : φ.ker = I₀ := by
    ext x
    simp [φ, I₀, LieHom.mem_ker, LieIdeal.mem_comap]
  have hQ_solv : IsSolvable (J' ⧸ I₀) := by
    let e_range : φ.range ≃ₗ⁅k⁆ J :=
      { toFun := fun x => x.1
        invFun := fun y => ⟨y, by obtain ⟨x, rfl⟩ := hφ_surj y; exact ⟨x, rfl⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun {_ _} => rfl }
    have hker_solv : IsSolvable (J' ⧸ φ.ker) :=
      (solvable_iff_equiv_solvable (φ.quotKerEquivRange.trans e_range)).mpr inferInstance
    rwa [← hφ_ker]
  have hJ'_solv : IsSolvable J' :=
    isSolvable_of_isSolvable_ideal_quotient (I := I₀) hI₀_solv hQ_solv
  have hJ'_le : J' ≤ R := (LieIdeal.solvable_iff_le_radical k L J').mp hJ'_solv
  obtain ⟨x, rfl⟩ := R.surjective_mkQ q
  have hxJ' : x ∈ J' := hq
  have hxR : x ∈ R := hJ'_le hxJ'
  change R.toSubmodule.mkQ x = 0
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact hxR

private lemma levi_abelian_radical
    {k : Type u_1} {L : Type u_2}
    [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    (hR_ab : IsLieAbelian (radical k L)) :
    ∃ S : LieSubalgebra k L,
      IsCompl (S : Submodule k L) (radical k L : Submodule k L) ∧
      HasTrivialRadical k S := by
  let R := radical k L
  let Q := L ⧸ R
  have : HasTrivialRadical k Q := hasTrivialRadical_quotient_radical
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective R.mkQ.toLinearMap
    (LinearMap.range_eq_top.mpr R.surjective_mkQ)
  have hs_apply : ∀ q : Q, R.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  let act : Q → R → R := fun q r => ⟨⁅s q, r.1⁆, R.lie_mem r.2⟩
  have hact_indep : ∀ (x : L) (r : R), act (R.mkQ x) r = ⟨⁅x, r.1⁆, R.lie_mem r.2⟩ := by
    intro x r
    ext
    have hdiff : s (R.mkQ x) - x ∈ R := by
      change s (R.mkQ x) - x ∈ R.toSubmodule
      rw [← Submodule.ker_mkQ R.toSubmodule, LinearMap.mem_ker]
      change R.toSubmodule.mkQ (s (R.mkQ x) - x) = 0
      rw [map_sub, sub_eq_zero]
      exact hs_apply (R.mkQ x)
    have h0 : ⁅(⟨s (R.mkQ x) - x, hdiff⟩ : R), r⁆ = 0 := hR_ab.trivial _ _
    have h0' : ⁅s (R.mkQ x) - x, r.1⁆ = 0 := congrArg Subtype.val h0
    rw [sub_lie, sub_eq_zero] at h0'
    exact h0'
  let : Bracket Q R := ⟨act⟩
  let : LieRingModule Q R :=
    { add_lie := fun q₁ q₂ r => by
        ext
        change ⁅s (q₁ + q₂), r.1⁆ = ⁅s q₁, r.1⁆ + ⁅s q₂, r.1⁆
        rw [map_add, add_lie]
      lie_add := fun q r₁ r₂ => by
        ext
        change ⁅s q, r₁.1 + r₂.1⁆ = ⁅s q, r₁.1⁆ + ⁅s q, r₂.1⁆
        rw [lie_add]
      leibniz_lie := fun q₁ q₂ r => by
        ext
        have hq : ⁅q₁, q₂⁆ = R.mkQ ⁅s q₁, s q₂⁆ := by
          rw [LieHom.map_lie, hs_apply q₁, hs_apply q₂]
        have hact : act ⁅q₁, q₂⁆ r = ⟨⁅⁅s q₁, s q₂⁆, r.1⁆, R.lie_mem r.2⟩ := by
          rw [hq, hact_indep]
        change ⁅s q₁, ⁅s q₂, r.1⁆⁆ = (act ⁅q₁, q₂⁆ r).1 + ⁅s q₂, ⁅s q₁, r.1⁆⁆
        rw [hact]
        exact leibniz_lie (s q₁) (s q₂) r.1 }
  let : LieModule k Q R :=
    { smul_lie := fun a q r => by
        ext
        change ⁅s (a • q), r.1⁆ = a • ⁅s q, r.1⁆
        rw [map_smul, smul_lie]
      lie_smul := fun a q r => by
        ext
        change ⁅s q, a • r.1⁆ = a • ⁅s q, r.1⁆
        rw [lie_smul] }
  have hc_mem : ∀ q₁ q₂ : Q, ⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆ ∈ R := by
    intro q₁ q₂
    change ⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆ ∈ R.toSubmodule
    rw [← Submodule.ker_mkQ R.toSubmodule, LinearMap.mem_ker]
    change R.toSubmodule.mkQ (⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆) = 0
    rw [map_sub]
    change R.mkQ ⁅s q₁, s q₂⁆ - R.mkQ (s ⁅q₁, q₂⁆) = 0
    rw [LieHom.map_lie, hs_apply, hs_apply, hs_apply, sub_self]
  let c : LieModule.Cohomology.twoCochain k Q R :=
    ⟨{ toFun := fun q₁ =>
         { toFun := fun q₂ => ⟨⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆, hc_mem q₁ q₂⟩
           map_add' := fun a b => by
             ext
             change ⁅s q₁, s (a + b)⁆ - s ⁅q₁, a + b⁆ =
               (⁅s q₁, s a⁆ - s ⁅q₁, a⁆) + (⁅s q₁, s b⁆ - s ⁅q₁, b⁆)
             simp only [lie_add, map_add]; abel
           map_smul' := fun a b => by
             ext
             change ⁅s q₁, s (a • b)⁆ - s ⁅q₁, a • b⁆ = a • (⁅s q₁, s b⁆ - s ⁅q₁, b⁆)
             simp only [lie_smul, map_smul, smul_sub] }
       map_add' := fun a b => by
         ext q₂
         change ⁅s (a + b), s q₂⁆ - s ⁅a + b, q₂⁆ =
           (⁅s a, s q₂⁆ - s ⁅a, q₂⁆) + (⁅s b, s q₂⁆ - s ⁅b, q₂⁆)
         simp only [map_add, add_lie]; abel
       map_smul' := fun a b => by
         ext q₂
         change ⁅s (a • b), s q₂⁆ - s ⁅a • b, q₂⁆ =
           a • (⁅s b, s q₂⁆ - s ⁅b, q₂⁆)
         simp only [map_smul, smul_lie, smul_sub] },
      fun q => by ext; simp⟩
  have hc : c ∈ LieModule.Cohomology.twoCocycle k Q R := by
    rw [LieModule.Cohomology.twoCocycle, LinearMap.mem_ker]
    ext q₁ q₂ q₃
    simp only [LieModule.Cohomology.d₂₃_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    have hact12 : ∀ (q : Q) (r : R), (⁅q, r⁆ : R).1 = ⁅s q, r.1⁆ := fun _ _ => rfl
    change (⁅s q₁, ⁅s q₂, s q₃⁆ - s ⁅q₂, q₃⁆⁆ - ⁅s q₂, ⁅s q₁, s q₃⁆ - s ⁅q₁, q₃⁆⁆ +
      ⁅s q₃, ⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆⁆ -
      (⁅s ⁅q₁, q₂⁆, s q₃⁆ - s ⁅⁅q₁, q₂⁆, q₃⁆) +
      (⁅s ⁅q₁, q₃⁆, s q₂⁆ - s ⁅⁅q₁, q₃⁆, q₂⁆) -
      (⁅s ⁅q₂, q₃⁆, s q₁⁆ - s ⁅⁅q₂, q₃⁆, q₁⁆)) = 0
    have hjac_Q : ⁅⁅q₁, q₂⁆, q₃⁆ - ⁅⁅q₁, q₃⁆, q₂⁆ + ⁅⁅q₂, q₃⁆, q₁⁆ = 0 := by
      have hj1 := lie_jacobi q₁ q₂ q₃
      have hj2 := lie_jacobi q₂ q₁ q₃
      simp only [lie_lie]
      have hsub : (⁅q₁, ⁅q₂, q₃⁆⁆ + ⁅q₂, ⁅q₃, q₁⁆⁆ + ⁅q₃, ⁅q₁, q₂⁆⁆) -
          (⁅q₂, ⁅q₁, q₃⁆⁆ + ⁅q₁, ⁅q₃, q₂⁆⁆ + ⁅q₃, ⁅q₂, q₁⁆⁆) = 0 := by
        rw [hj1, hj2, sub_self]
      rw [← hsub]
      abel
    have hs_jac : s ⁅⁅q₁, q₂⁆, q₃⁆ - s ⁅⁅q₁, q₃⁆, q₂⁆ + s ⁅⁅q₂, q₃⁆, q₁⁆ = 0 := by
      rw [← map_sub, ← map_add, hjac_Q, map_zero]
    have hjac_L : ⁅s q₁, ⁅s q₂, s q₃⁆⁆ - ⁅s q₂, ⁅s q₁, s q₃⁆⁆ + ⁅s q₃, ⁅s q₁, s q₂⁆⁆ = 0 := by
      have h := lie_jacobi (s q₁) (s q₂) (s q₃)
      rw [← lie_skew (s q₃) (s q₁), lie_neg] at h
      rw [← h]
      abel
    have h1 : ⁅s q₁, s ⁅q₂, q₃⁆⁆ + ⁅s ⁅q₂, q₃⁆, s q₁⁆ = 0 := by
      rw [← lie_skew, neg_add_cancel]
    have h2 : ⁅s q₂, s ⁅q₁, q₃⁆⁆ + ⁅s ⁅q₁, q₃⁆, s q₂⁆ = 0 := by
      rw [← lie_skew, neg_add_cancel]
    have h3 : ⁅s q₃, s ⁅q₁, q₂⁆⁆ + ⁅s ⁅q₁, q₂⁆, s q₃⁆ = 0 := by
      rw [← lie_skew, neg_add_cancel]
    simp only [lie_sub]
    have hsum : (⁅s q₁, ⁅s q₂, s q₃⁆⁆ - ⁅s q₂, ⁅s q₁, s q₃⁆⁆ + ⁅s q₃, ⁅s q₁, s q₂⁆⁆) +
        (s ⁅⁅q₁, q₂⁆, q₃⁆ - s ⁅⁅q₁, q₃⁆, q₂⁆ + s ⁅⁅q₂, q₃⁆, q₁⁆) -
        (⁅s q₁, s ⁅q₂, q₃⁆⁆ + ⁅s ⁅q₂, q₃⁆, s q₁⁆) +
        (⁅s q₂, s ⁅q₁, q₃⁆⁆ + ⁅s ⁅q₁, q₃⁆, s q₂⁆) -
        (⁅s q₃, s ⁅q₁, q₂⁆⁆ + ⁅s ⁅q₁, q₂⁆, s q₃⁆) = 0 := by
      rw [hjac_L, hs_jac, h1, h2, h3]
      abel
    rw [← hsum]
    abel
  obtain ⟨f, hf⟩ := whitehead_second_lemma ⟨c, hc⟩
  let s' : Q →ₗ⁅k⁆ L :=
    { toLinearMap := s - R.incl.toLinearMap ∘ₗ f
      map_lie' := fun {q₁ q₂} => by
        change s ⁅q₁, q₂⁆ - (f ⁅q₁, q₂⁆).1 = ⁅s q₁ - (f q₁).1, s q₂ - (f q₂).1⁆
        have h := congrArg (fun d : LieModule.Cohomology.twoCochain k Q R => (d q₁ q₂).1) hf
        rw [LieModule.Cohomology.d₁₂_apply_apply] at h
        have hc_val : (c q₁ q₂).1 = ⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆ := rfl
        have hd_val : ((⁅q₁, f q₂⁆ - ⁅q₂, f q₁⁆ - f ⁅q₁, q₂⁆ : R).1) =
            ⁅s q₁, (f q₂).1⁆ - ⁅s q₂, (f q₁).1⁆ - (f ⁅q₁, q₂⁆).1 := rfl
        rw [hd_val, hc_val] at h
        have hff : ⁅(f q₁).1, (f q₂).1⁆ = 0 := congrArg Subtype.val (hR_ab.trivial (f q₁) (f q₂))
        have hsk : ⁅(f q₁).1, s q₂⁆ = -⁅s q₂, (f q₁).1⁆ := (lie_skew _ _).symm
        rw [sub_lie, lie_sub, lie_sub, hff, sub_zero, hsk]
        rw [← sub_eq_zero] at h ⊢
        rw [← h]
        abel }
  have hs'_apply : ∀ q : Q, R.mkQ (s' q) = q := by
    intro q
    change R.mkQ (s q - (f q).1) = q
    rw [map_sub, hs_apply]
    have hf0 : R.mkQ (f q).1 = 0 := by
      change R.toSubmodule.mkQ (f q).1 = 0
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact (f q).2
    rw [hf0, sub_zero]
  let S : LieSubalgebra k L := s'.range
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, LieSubalgebra.mem_toSubmodule, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨q, rfl⟩, hxR⟩
      have hq0 : q = 0 := by
        rw [← hs'_apply q]
        change R.toSubmodule.mkQ (s' q) = 0
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hxR
      rw [hq0, map_zero]
    · rintro rfl
      exact ⟨zero_mem S, zero_mem R⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨s' (R.mkQ x), ⟨R.mkQ x, rfl⟩, x - s' (R.mkQ x), ?_, add_sub_cancel _ _⟩
    change x - s' (R.mkQ x) ∈ R.toSubmodule
    rw [← Submodule.ker_mkQ R.toSubmodule, LinearMap.mem_ker]
    change R.toSubmodule.mkQ (x - s' (R.mkQ x)) = 0
    rw [map_sub]
    change R.mkQ x - R.mkQ (s' (R.mkQ x)) = 0
    rw [hs'_apply, sub_self]
  · let eS : Q ≃ₗ⁅k⁆ S :=
      { toFun := fun q => ⟨s' q, q, rfl⟩
        invFun := fun x => R.mkQ x.1
        left_inv := fun q => hs'_apply q
        right_inv := fun ⟨_, q, hq⟩ => by
          subst hq
          ext
          simp [hs'_apply]
        map_add' := fun q₁ q₂ => by ext; simp
        map_smul' := fun a q => by ext; simp
        map_lie' := fun {q₁ q₂} => by ext; simp }
    exact hasTrivialRadical_of_equiv eS

private lemma levi_theorem_aux
    {k : Type u_1} [Field k] [CharZero k] :
    ∀ (n : ℕ) {L : Type u_2} [LieRing L] [LieAlgebra k L] [Module.Finite k L],
      Module.finrank k (radical k L) ≤ n →
      ∃ S : LieSubalgebra k L,
        IsCompl (S : Submodule k L) (radical k L : Submodule k L) ∧
        HasTrivialRadical k S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L _ _ _ hfin
    let R := radical k L
    by_cases hR_ab : IsLieAbelian R
    · exact levi_abelian_radical hR_ab
    · have hR_ne : R ≠ ⊥ := by
        intro hbot
        apply hR_ab
        refine ⟨fun a b => ?_⟩
        ext
        have ha : a.1 = 0 := by
          have : a.1 ∈ (⊥ : LieIdeal k L) := hbot ▸ a.2
          simpa using this
        have hb : b.1 = 0 := by
          have : b.1 ∈ (⊥ : LieIdeal k L) := hbot ▸ b.2
          simpa using this
        change ⁅a.1, b.1⁆ = 0
        rw [ha, zero_lie]
      let A : LieIdeal k L := derivedAbelianOfIdeal R
      have hA_ab : IsLieAbelian A := abelian_derivedAbelianOfIdeal R
      have hA_solv : IsSolvable A := inferInstance
      have hA_le : A ≤ R := (LieIdeal.solvable_iff_le_radical k L A).mp hA_solv
      have hA_ne : A ≠ ⊥ := by
        rw [ne_eq, abelian_of_solvable_ideal_eq_bot_iff]
        exact hR_ne
      let πA : L →ₗ⁅k⁆ L ⧸ A := A.mkQ
      have hπA_surj : Function.Surjective πA := A.surjective_mkQ
      let Rbar := radical k (L ⧸ A)
      have hRbar_eq : Rbar = R.map πA := by
        apply le_antisymm
        · let J : LieIdeal k L := Rbar.comap πA
          let I₀ : LieIdeal k J := A.comap J.incl
          have hI₀_ab : IsLieAbelian I₀ := ⟨fun a b => by
            ext
            have h := congrArg Subtype.val (hA_ab.trivial ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)
            exact h⟩
          have hI₀_solv : IsSolvable I₀ := inferInstance
          let φ : J →ₗ⁅k⁆ Rbar :=
            { toFun := fun x => ⟨πA x.1, x.2⟩
              map_add' := fun _ _ => by ext; simp
              map_smul' := fun _ _ => by ext; simp
              map_lie' := fun {_ _} => by ext; simp }
          have hφ_surj : Function.Surjective φ := fun y => by
            obtain ⟨x, hx⟩ := hπA_surj y.1
            exact ⟨⟨x, by change πA x ∈ Rbar; rw [hx]; exact y.2⟩, Subtype.ext hx⟩
          have hφ_ker : φ.ker = I₀ := by
            ext x
            simp only [φ, I₀, LieHom.mem_ker, LieIdeal.mem_comap, Subtype.ext_iff,
              ZeroMemClass.coe_zero]
            change A.toSubmodule.mkQ x.1 = 0 ↔ x.1 ∈ A.toSubmodule
            rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
          have hQ_solv : IsSolvable (J ⧸ I₀) := by
            let e_range : φ.range ≃ₗ⁅k⁆ Rbar :=
              { toFun := fun x => x.1
                invFun := fun y => ⟨y, by obtain ⟨x, hx⟩ := hφ_surj y; exact ⟨x, hx⟩⟩
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
                map_lie' := fun {_ _} => rfl }
            have hker_solv : IsSolvable (J ⧸ φ.ker) :=
              (solvable_iff_equiv_solvable (φ.quotKerEquivRange.trans e_range)).mpr inferInstance
            rwa [← hφ_ker]
          have hJ_solv : IsSolvable J := isSolvable_of_isSolvable_ideal_quotient (I := I₀) hI₀_solv hQ_solv
          have hJ_le : J ≤ R := (LieIdeal.solvable_iff_le_radical k L J).mp hJ_solv
          intro q hq
          obtain ⟨x, rfl⟩ := hπA_surj q
          exact LieIdeal.mem_map (hJ_le hq)
        · have hRmap_solv : IsSolvable (R.map πA) := by
            let f : R →ₗ⁅k⁆ R.map πA :=
              { toFun := fun x => ⟨πA x.1, LieIdeal.mem_map x.2⟩
                map_add' := fun _ _ => by ext; simp
                map_smul' := fun _ _ => by ext; simp
                map_lie' := fun {_ _} => by ext; simp }
            have hf_surj : Function.Surjective f := fun y => by
              obtain ⟨x, hxy⟩ := LieIdeal.mem_map_of_surjective hπA_surj y.2
              exact ⟨x, Subtype.ext hxy⟩
            let fℤ : R →ₗ⁅ℤ⁆ R.map πA :=
              { toFun := f
                map_add' := f.map_add
                map_smul' := fun (n : ℤ) x => by simp
                map_lie' := fun {x y} => f.map_lie x y }
            obtain ⟨m, hm⟩ := (inferInstance : IsSolvable R)
            refine ⟨m, ?_⟩
            rw [← LieIdeal.derivedSeries_map_eq m (fun y => hf_surj y) (f := fℤ), hm]
            simp
          exact (LieIdeal.solvable_iff_le_radical k (L ⧸ A) (R.map πA)).mp hRmap_solv
      have hA_sub_ne_bot : A.toSubmodule ≠ ⊥ := fun h =>
        hA_ne (SetLike.ext (Submodule.ext_iff.mp h))
      have hA_nontriv : Nontrivial A := Submodule.nontrivial_iff_ne_bot.mpr hA_sub_ne_bot
      have hA_pos : 0 < Module.finrank k A := Module.finrank_pos
      have hRbar_lt : Module.finrank k Rbar < Module.finrank k R := by
        let f : R.toSubmodule →ₗ[k] Rbar.toSubmodule :=
          { toFun := fun x => ⟨πA x.1, hRbar_eq ▸ LieIdeal.mem_map x.2⟩
            map_add' := fun _ _ => by ext; simp
            map_smul' := fun _ _ => by ext; simp }
        have hf_surj : Function.Surjective f := fun y => by
          have hy : y.1 ∈ R.map πA := hRbar_eq ▸ y.2
          obtain ⟨x, hxy⟩ := LieIdeal.mem_map_of_surjective hπA_surj hy
          exact ⟨x, Subtype.ext hxy⟩
        have hker : LinearMap.ker f = A.toSubmodule.comap R.incl.toLinearMap := by
          ext x
          simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
            Submodule.mem_comap]
          change πA x.1 = 0 ↔ x.1 ∈ A
          change A.toSubmodule.mkQ x.1 = 0 ↔ x.1 ∈ A.toSubmodule
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        have hker_dim : Module.finrank k (LinearMap.ker f) = Module.finrank k A := by
          rw [hker]
          let eKer : A ≃ₗ[k] (A.toSubmodule.comap R.incl.toLinearMap : Submodule k R) :=
            { toFun := fun x => ⟨⟨x.1, hA_le x.2⟩, x.2⟩
              invFun := fun x => ⟨x.1.1, x.2⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          exact eKer.symm.finrank_eq
        have hsum := LinearMap.finrank_range_add_finrank_ker f
        rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, hker_dim] at hsum
        change Module.finrank k Rbar + Module.finrank k A = Module.finrank k R at hsum
        omega
      obtain ⟨Sbar, hSbar_compl, hSbar_triv⟩ :=
        ih (Module.finrank k Rbar) (lt_of_lt_of_le hRbar_lt hfin) (L := L ⧸ A) le_rfl
      let L' : LieSubalgebra k L := Sbar.comap πA
      let A' : LieIdeal k L' := A.comap L'.incl
      have hA'_ab : IsLieAbelian A' := ⟨fun a b => by
        ext
        exact congrArg (fun z : A => (z : L)) (hA_ab.trivial ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)⟩
      let ψ : L' →ₗ⁅k⁆ Sbar :=
        { toFun := fun x => ⟨πA x.1, x.2⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp
          map_lie' := fun {_ _} => by ext; simp }
      have hψ_surj : Function.Surjective ψ := fun y => by
        obtain ⟨x, hx⟩ := hπA_surj y.1
        exact ⟨⟨x, by change πA x ∈ Sbar; rw [hx]; exact y.2⟩, Subtype.ext hx⟩
      have hψ_ker : ψ.ker = A' := by
        ext x
        simp only [ψ, A', LieHom.mem_ker, LieIdeal.mem_comap, Subtype.ext_iff,
          ZeroMemClass.coe_zero, LieSubalgebra.coe_incl]
        change A.toSubmodule.mkQ x.1 = 0 ↔ x.1 ∈ A.toSubmodule
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      have hQ'_triv : HasTrivialRadical k (L' ⧸ A') := by
        let e_range : ψ.range ≃ₗ⁅k⁆ Sbar :=
          { toFun := fun x => x.1
            invFun := fun y => ⟨y, by obtain ⟨x, hx⟩ := hψ_surj y; exact ⟨x, hx⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            map_lie' := fun {_ _} => rfl }
        have hker_triv : HasTrivialRadical k (L' ⧸ ψ.ker) :=
          hasTrivialRadical_of_equiv (ψ.quotKerEquivRange.trans e_range).symm
        rwa [← hψ_ker]
      have hR'_eq : radical k L' = A' := by
        apply le_antisymm
        · have hmap_solv : IsSolvable ((radical k L').map A'.mkQ) := by
            let f : radical k L' →ₗ⁅k⁆ (radical k L').map A'.mkQ :=
              { toFun := fun x => ⟨A'.mkQ x.1, LieIdeal.mem_map x.2⟩
                map_add' := fun _ _ => by ext; simp
                map_smul' := fun _ _ => by ext; simp
                map_lie' := fun {_ _} => by ext; simp }
            have hf_surj : Function.Surjective f := fun y => by
              obtain ⟨x, hxy⟩ := LieIdeal.mem_map_of_surjective A'.surjective_mkQ y.2
              exact ⟨x, Subtype.ext hxy⟩
            let fℤ : radical k L' →ₗ⁅ℤ⁆ (radical k L').map A'.mkQ :=
              { toFun := f
                map_add' := f.map_add
                map_smul' := fun (n : ℤ) x => by simp
                map_lie' := fun {x y} => f.map_lie x y }
            obtain ⟨m, hm⟩ := (inferInstance : IsSolvable (radical k L'))
            refine ⟨m, ?_⟩
            rw [← LieIdeal.derivedSeries_map_eq m (fun y => hf_surj y) (f := fℤ), hm]
            simp
          have hmap_le : (radical k L').map A'.mkQ ≤ radical k (L' ⧸ A') :=
            (LieIdeal.solvable_iff_le_radical k (L' ⧸ A') _).mp hmap_solv
          rw [@radical_eq_bot _ _ _ _ _ hQ'_triv] at hmap_le
          intro x hx
          have h0 : A'.mkQ x ∈ (⊥ : LieIdeal k (L' ⧸ A')) := hmap_le (LieIdeal.mem_map hx)
          have h0' : A'.mkQ x = 0 := by simpa using h0
          change A'.toSubmodule.mkQ x = 0 at h0'
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at h0'
          exact h0'
        · exact (LieIdeal.solvable_iff_le_radical k L' A').mp inferInstance
      have hR'_ab : IsLieAbelian (radical k L') := by
        rw [hR'_eq]
        exact hA'_ab
      obtain ⟨S', hS'_compl, hS'_triv⟩ := levi_abelian_radical hR'_ab
      let S : LieSubalgebra k L := S'.map L'.incl
      refine ⟨S, ⟨?_, ?_⟩, ?_⟩
      · rw [disjoint_iff]
        ext x
        simp only [Submodule.mem_inf, LieSubalgebra.mem_toSubmodule, Submodule.mem_bot]
        constructor
        · rintro ⟨hxS, hxR⟩
          obtain ⟨y, hyS', rfl⟩ := (LieSubalgebra.mem_map L'.incl S' x).mp hxS
          have hπ_in_Sbar : πA y.1 ∈ Sbar := y.2
          have hπ_in_Rbar : πA y.1 ∈ Rbar := hRbar_eq ▸ LieIdeal.mem_map hxR
          have hπ_bot : πA y.1 ∈ (⊥ : Submodule k (L ⧸ A)) :=
            hSbar_compl.disjoint.le_bot ⟨hπ_in_Sbar, hπ_in_Rbar⟩
          have hπ0 : πA y.1 = 0 := by simpa using hπ_bot
          have hyA' : y ∈ A' := by
            change y.1 ∈ A
            change A.toSubmodule.mkQ y.1 = 0 at hπ0
            rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hπ0
            exact hπ0
          have hyR' : y ∈ radical k L' := hR'_eq ▸ hyA'
          have hy_bot : y ∈ (⊥ : Submodule k L') := hS'_compl.disjoint.le_bot ⟨hyS', hyR'⟩
          have hy0 : y = 0 := by simpa using hy_bot
          simp [hy0]
        · rintro rfl
          exact ⟨zero_mem S, zero_mem R⟩
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        rw [Submodule.mem_sup]
        have hx_split : πA x ∈ (Sbar : Submodule k (L ⧸ A)) ⊔ (Rbar : Submodule k (L ⧸ A)) :=
          hSbar_compl.sup_eq_top ▸ Submodule.mem_top
        obtain ⟨s₁, hs₁, r₁, hr₁, hsr⟩ := Submodule.mem_sup.mp hx_split
        have hr₁' : r₁ ∈ R.map πA := hRbar_eq ▸ hr₁
        obtain ⟨r, hr_eq⟩ := LieIdeal.mem_map_of_surjective hπA_surj hr₁'
        have hx_sub : x - r.1 ∈ L' := by
          change πA (x - r.1) ∈ Sbar
          rw [map_sub, hr_eq, ← hsr, add_sub_cancel_right]
          exact hs₁
        let z : L' := ⟨x - r.1, hx_sub⟩
        have hz_split : z ∈ (S' : Submodule k L') ⊔ (radical k L' : Submodule k L') :=
          hS'_compl.sup_eq_top ▸ Submodule.mem_top
        obtain ⟨s', hs', a', ha', hza⟩ := Submodule.mem_sup.mp hz_split
        have haA' : a' ∈ A' := hR'_eq ▸ ha'
        refine ⟨s'.1, (LieSubalgebra.mem_map L'.incl S' s'.1).mpr ⟨s', hs', rfl⟩, a'.1 + r.1,
          R.add_mem (hA_le haA') r.2, ?_⟩
        have hza_val : s'.1 + a'.1 = x - r.1 := congrArg Subtype.val hza
        rw [← eq_sub_iff_add_eq.mp hza_val]
        abel
      · let eS : S' ≃ₗ⁅k⁆ S :=
          { toFun := fun x => ⟨x.1.1, (LieSubalgebra.mem_map L'.incl S' x.1.1).mpr ⟨x.1, x.2, rfl⟩⟩
            invFun := fun x => ⟨⟨x.1, by
              obtain ⟨y, _, hyx⟩ := (LieSubalgebra.mem_map L'.incl S' x.1).mp x.2
              exact hyx ▸ y.2⟩, by
              obtain ⟨y, hy, hyx⟩ := (LieSubalgebra.mem_map L'.incl S' x.1).mp x.2
              have : (⟨x.1, hyx ▸ y.2⟩ : L') = y := Subtype.ext hyx.symm
              rwa [this]⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            map_lie' := fun {_ _} => rfl }
        exact hasTrivialRadical_of_equiv eS

/-- **Levi's Theorem**: Any finite-dimensional Lie algebra `L` over a field `k` of
characteristic zero admits a Levi decomposition: there exists a semisimple Lie subalgebra
`S : LieSubalgebra k L` (`LieAlgebra.HasTrivialRadical k S`) complementary to the solvable
radical `LieAlgebra.radical k L` as a `k`-submodule. -/
theorem levi_theorem
    {k : Type*} {L : Type*}
    [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [Module.Finite k L] :
    ∃ S : LieSubalgebra k L,
      IsCompl (S : Submodule k L) (LieAlgebra.radical k L : Submodule k L) ∧
      LieAlgebra.HasTrivialRadical k S :=
  levi_theorem_aux (Module.finrank k (LieAlgebra.radical k L)) le_rfl

end Levi

end LevisTheorem
