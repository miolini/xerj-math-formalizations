module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

namespace GoldstoneTheorem

/-!
# Goldstone's Theorem

Formalization of Goldstone's theorem (`Q1153441`) for a `C²` potential `V : E → ℝ`
on a finite-dimensional real inner product space `E` invariant under a Lie-algebra
symmetry `t ↦ exp(t • T) v`:

1. `goldstone_mode`: if `V` is invariant under `t ↦ exp(t • T)` and `v₀` is a
   local minimum of `V`, then `T v₀` lies in the kernel of the Hessian `hessianOp V v₀`
   (a massless Goldstone mode whenever `T v₀ ≠ 0`).
2. `goldstone_counting`: for any subspace `g ≤ Module.End ℝ E` of symmetry generators,
   `Module.finrank ℝ (LinearMap.ker (hessianOp V v₀)) ≥ Module.finrank ℝ g - Module.finrank ℝ (stabilizer g v₀)`.
-/

section Definitions

open NormedSpace

/-- The Hessian linear operator `H : E →ₗ[ℝ] E` of `V : E → ℝ` at `v₀`, characterized by
`⟪hessianOp V v₀ u, w⟫_ℝ = fderiv ℝ (fderiv ℝ V) v₀ u w`. -/
noncomputable def hessianOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : E → ℝ) (v₀ : E) : E →ₗ[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toLinearMap ∘ₗ
    (fderiv ℝ (fderiv ℝ V) v₀).toLinearMap

lemma inner_hessianOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : E → ℝ) (v₀ u w : E) :
    @inner ℝ E _ (hessianOp V v₀ u) w = fderiv ℝ (fderiv ℝ V) v₀ u w := by
  simp [hessianOp, InnerProductSpace.toDual_symm_apply]

lemma hessianOp_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {V : E → ℝ} {v₀ u : E} :
    hessianOp V v₀ u = 0 ↔ fderiv ℝ (fderiv ℝ V) v₀ u = 0 := by
  constructor
  · intro h
    ext w
    rw [← inner_hessianOp V v₀ u w, h, inner_zero_left]
    rfl
  · intro h
    simp [hessianOp, h]

/-- Stabilizer subalgebra `{ T ∈ g | T v₀ = 0 }` of unbroken symmetry generators at `v₀`. -/
noncomputable def stabilizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : Submodule ℝ (Module.End ℝ E)) (v₀ : E) : Submodule ℝ g :=
  LinearMap.ker
    ({ toFun := fun T => T.1 v₀
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : g →ₗ[ℝ] E)

end Definitions

section Goldstone

open NormedSpace

/-- **Goldstone Mode Theorem**: If `V : E → ℝ` is `C²`, `v₀` is a local minimum of `V`,
and `V` is invariant under the 1-parameter subgroup `t ↦ exp(t • T)` (`T : E →L[ℝ] E`),
then `T v₀` is a null vector of the Hessian (`hessianOp V v₀ (T v₀) = 0`). -/
theorem goldstone_mode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {V : E → ℝ} (hV : ContDiff ℝ 2 V) {v₀ : E} (hmin : IsLocalMin V v₀)
    (T : E →L[ℝ] E) (hinv : ∀ (t : ℝ) (v : E), V (NormedSpace.exp (t • T) v) = V v) :
    hessianOp V v₀ (T v₀) = 0 := by
  -- Step 1: Differentiate `t ↦ V (exp (t • T) v) = V v` at `t = 0` to get `fderiv ℝ V v (T v) = 0`
  have hfirst : ∀ v : E, fderiv ℝ V v (T v) = 0 := by
    intro v
    have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • T)) T 0 := by
      simpa using hasDerivAt_exp_smul_const T (0 : ℝ)
    have hcurve : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • T) v) (T v) 0 :=
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt 0 hexp
    have hV_diff : HasFDerivAt V (fderiv ℝ V v) v :=
      (hV.differentiable (by decide)).differentiableAt.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => V (NormedSpace.exp (t • T) v)) (fderiv ℝ V v (T v)) 0 := by
      have h0 : NormedSpace.exp ((0 : ℝ) • T) v = v := by simp
      have hV_diff' : HasFDerivAt V (fderiv ℝ V v) (NormedSpace.exp ((0 : ℝ) • T) v) := by
        simpa [h0] using hV_diff
      exact hV_diff'.comp_hasDerivAt 0 hcurve
    have hconst : HasDerivAt (fun t : ℝ => V (NormedSpace.exp (t • T) v)) 0 0 := by
      simp_rw [hinv]
      exact hasDerivAt_const 0 (V v)
    exact hcomp.unique hconst
  -- Step 2: Differentiate `v ↦ (fderiv ℝ V v) (T v) = 0` at `v₀`
  have hderiv_V : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) v₀) v₀ := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ V) v₀ :=
      ((contDiff_iff_contDiffAt.mp hV) v₀).fderiv_right (by norm_num)
    exact (h1.differentiableAt (by decide)).hasFDerivAt
  have hbilin := HasFDerivAt.clm_apply hderiv_V T.hasFDerivAt
  have hzero : HasFDerivAt (fun _ : E => (0 : ℝ)) (0 : E →L[ℝ] ℝ) v₀ := hasFDerivAt_const (0 : ℝ) v₀
  have hfun_eq : (fun v : E => fderiv ℝ V v (T v)) = fun _ : E => (0 : ℝ) := funext hfirst
  rw [hfun_eq] at hbilin
  have heq_fderiv := hbilin.unique hzero
  -- Step 3: Since `v₀` is a local minimum, `fderiv ℝ V v₀ = 0`, so `D²V(v₀) w (T v₀) = 0` for all `w`
  have hfderiv0 : fderiv ℝ V v₀ = 0 := hmin.fderiv_eq_zero
  have hsymm := (hV.contDiffAt (x := v₀)).isSymmSndFDerivAt (by norm_num)
  rw [hessianOp_eq_zero_iff]
  ext w
  have hw := DFunLike.congr_fun heq_fderiv w
  simp [hfderiv0] at hw
  rw [hsymm.eq (T v₀) w]
  simpa using hw

/-- **Goldstone's Counting Theorem**: The dimension of the kernel of the Hessian
`hessianOp V v₀` (number of independent massless Goldstone modes) is at least
`dim(g) - dim(stabilizer g v₀) = dim(g · v₀)`. -/
theorem goldstone_counting {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → ℝ} (hV : ContDiff ℝ 2 V) {v₀ : E} (hmin : IsLocalMin V v₀)
    (g : Submodule ℝ (Module.End ℝ E))
    (hinv : ∀ T ∈ g, ∀ (t : ℝ) (v : E),
      V (NormedSpace.exp (t • LinearMap.toContinuousLinearMap T) v) = V v) :
    Module.finrank ℝ g - Module.finrank ℝ (stabilizer g v₀) ≤
      Module.finrank ℝ (LinearMap.ker (hessianOp V v₀)) := by
  let evalAt : g →ₗ[ℝ] E :=
    { toFun := fun T => T.1 v₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange_le : LinearMap.range evalAt ≤ LinearMap.ker (hessianOp V v₀) := by
    rintro _ ⟨T, rfl⟩
    rw [LinearMap.mem_ker]
    exact goldstone_mode hV hmin (LinearMap.toContinuousLinearMap T.1) (hinv T.1 T.2)
  have hrank_le : Module.finrank ℝ (LinearMap.range evalAt) ≤
      Module.finrank ℝ (LinearMap.ker (hessianOp V v₀)) :=
    Submodule.finrank_mono hrange_le
  have hrn := LinearMap.finrank_range_add_finrank_ker evalAt
  have hker_eq : LinearMap.ker evalAt = stabilizer g v₀ := by ext T; rfl
  rw [hker_eq] at hrn
  omega

end Goldstone

end GoldstoneTheorem
