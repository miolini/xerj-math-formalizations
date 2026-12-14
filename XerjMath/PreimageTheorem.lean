/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Implicit

/-!
# Preimage Theorem (Regular Value Theorem)

This file formalizes the Preimage / Regular Value Theorem in Banach spaces and finite-dimensional
spaces over `ℝ`:
1. Given a `C¹` map `f : E → G` and a regular point `a ∈ E` (`f a = c`, `fderiv ℝ f a` surjective
   with closed-complemented kernel — automatic when `G` is finite-dimensional), there is a local
   `OpenPartialHomeomorph` `Φ` near `a` flattening `f` to the first coordinate (`Φ x = (f x, ...)`),
   together with a local slice parametrization `φ : ker(Df(a)) → E` with `φ 0 = a`,
   `f (φ y) = c` near `0`, `HasStrictFDerivAt φ (ker(Df(a))).subtypeL 0`, and every point
   in `f⁻¹(c)` near `a` uniquely parametrized by `φ`.
2. **Tangent space to the level set**: any differentiable curve `γ : ℝ → E` with `γ 0 = a`
   and `γ(t) ∈ f⁻¹(c)` near `0` satisfies `γ'(0) ∈ ker(Df(a))`.

## Main results

* `PreimageTheorem.preimage_theorem_complemented`: the slice chart and local parametrization
  for a `C¹` submersion `f : E → G` with closed-complemented kernel.
* `PreimageTheorem.preimage_theorem`: the finite-dimensional Regular Value Theorem (`G` finite-dimensional),
  without needing an explicit `ClosedComplemented` hypothesis.
* `PreimageTheorem.tangent_mem_ker_of_levelSet`: `γ(0) = a` and `f(γ(t)) = c` near `0` implies
  `γ'(0) ∈ ker(fderiv ℝ f a)`.
-/

@[expose] public section

namespace PreimageTheorem

noncomputable section

open Topology Filter

section Complemented

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **Preimage Theorem (Banach space with complemented kernel)**:
if `f : E → G` is `C¹` at `a` with `f a = c`, `fderiv ℝ f a` is surjective, and
`(fderiv ℝ f a).ker.ClosedComplemented`, then there exist an open partial homeomorphism
`Φ : OpenPartialHomeomorph E (G × (fderiv ℝ f a).ker)` and a local slice parametrization
`φ : (fderiv ℝ f a).ker → E` such that:
1. `a ∈ Φ.source`, `Φ a = (c, 0)`, and `(Φ x).1 = f x` for all `x`.
2. `φ 0 = a`, `HasStrictFDerivAt φ (fderiv ℝ f a).ker.subtypeL 0`, and `∀ᶠ y in 𝓝 0, f (φ y) = c`.
3. `∀ᶠ x in 𝓝 a, f x = c → φ (Φ x).2 = x`. -/
theorem preimage_theorem_complemented {f : E → G} {a : E} {c : G}
    (hf : ContDiffAt ℝ 1 f a) (hfa : f a = c)
    (hsurj : (fderiv ℝ f a).range = ⊤)
    (hker : (fderiv ℝ f a).ker.ClosedComplemented) :
    ∃ (Φ : OpenPartialHomeomorph E (G × (fderiv ℝ f a).ker))
      (φ : (fderiv ℝ f a).ker → E),
      a ∈ Φ.source ∧ Φ a = (c, 0) ∧ (∀ x, (Φ x).1 = f x) ∧
      φ 0 = a ∧
      HasStrictFDerivAt φ (fderiv ℝ f a).ker.subtypeL 0 ∧
      (∀ᶠ y in 𝓝 (0 : (fderiv ℝ f a).ker), f (φ y) = c) ∧
      (∀ᶠ x in 𝓝 a, f x = c → φ (Φ x).2 = x) := by
  have hsf : HasStrictFDerivAt f (fderiv ℝ f a) a :=
    hf.hasStrictFDerivAt_fderiv (by norm_num)
  let Φ := hsf.implicitToOpenPartialHomeomorphOfComplemented f (fderiv ℝ f a) hsurj hker
  let φ := hsf.implicitFunctionOfComplemented f (fderiv ℝ f a) hsurj hker c
  refine ⟨Φ, φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hsf.mem_implicitToOpenPartialHomeomorphOfComplemented_source hsurj hker
  · simp [Φ, hfa]
  · intro x
    exact hsf.implicitToOpenPartialHomeomorphOfComplemented_fst hsurj hker x
  · dsimp [φ]
    rw [← hfa]
    exact hsf.implicitFunctionOfComplemented_apply_image hsurj hker
  · dsimp [φ]
    rw [← hfa]
    exact hsf.to_implicitFunctionOfComplemented hsurj hker
  · have hmap := hsf.map_implicitFunctionOfComplemented_eq hsurj hker
    rw [hfa] at hmap
    have hcont : ContinuousAt (fun y : (fderiv ℝ f a).ker => (c, y)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    have htend : Tendsto (fun y : (fderiv ℝ f a).ker => (c, y)) (𝓝 0) (𝓝 (c, (0 : (fderiv ℝ f a).ker))) :=
      hcont.tendsto
    exact htend.eventually hmap
  · filter_upwards [hsf.eq_implicitFunctionOfComplemented hsurj hker] with x hx hfx
    dsimp [φ, Φ]
    rw [← hfx]
    exact hx

omit [CompleteSpace E] [CompleteSpace G] in
/-- **Tangent space to a regular level set**: if `f : E → G` is differentiable at `a` with
`f a = c`, and `γ : ℝ → E` is differentiable at `0` with `γ 0 = a`, `HasDerivAt γ v 0`,
and `f (γ t) = c` for `t` near `0`, then `v ∈ LinearMap.ker (fderiv ℝ f a)`. -/
theorem tangent_mem_ker_of_levelSet {f : E → G} {a : E} {c : G}
    (hf : DifferentiableAt ℝ f a) (hfa : f a = c)
    {γ : ℝ → E} {v : E} (hγ0 : γ 0 = a) (hγ : HasDerivAt γ v 0)
    (h_level : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = c) :
    v ∈ (fderiv ℝ f a).ker := by
  have h_comp : HasDerivAt (f ∘ γ) (fderiv ℝ f a v) 0 := by
    have hfa' : HasFDerivAt f (fderiv ℝ f a) (γ 0) := by
      rw [hγ0]
      exact hf.hasFDerivAt
    exact hfa'.comp_hasDerivAt 0 hγ
  have h_const : HasDerivAt (f ∘ γ) 0 0 := by
    have h0 : (f ∘ γ) 0 = c := by simp [hγ0, hfa]
    have h_ev : (f ∘ γ) =ᶠ[𝓝 0] fun _ => c := h_level
    exact (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq h_ev
  rw [LinearMap.mem_ker]
  exact h_comp.unique h_const

end Complemented

section FiniteDimensional

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Preimage Theorem (Regular Value Theorem, finite-dimensional target)**:
if `f : E → G` is `C¹` at `a` with `G` finite-dimensional, `f a = c`, and `fderiv ℝ f a` is
surjective, then `f⁻¹(c)` is locally parametrized near `a` by `ker(Df(a))`, with a flattening
chart `Φ : OpenPartialHomeomorph E (G × ker(Df(a)))` and slice map `φ : ker(Df(a)) → E`
whose derivative at `0` is the inclusion `ker(Df(a)) ↪ E`. -/
theorem preimage_theorem {f : E → G} {a : E} {c : G}
    (hf : ContDiffAt ℝ 1 f a) (hfa : f a = c)
    (hsurj : (fderiv ℝ f a).range = ⊤) :
    ∃ (Φ : OpenPartialHomeomorph E (G × (fderiv ℝ f a).ker))
      (φ : (fderiv ℝ f a).ker → E),
      a ∈ Φ.source ∧ Φ a = (c, 0) ∧ (∀ x, (Φ x).1 = f x) ∧
      φ 0 = a ∧
      HasStrictFDerivAt φ (fderiv ℝ f a).ker.subtypeL 0 ∧
      (∀ᶠ y in 𝓝 (0 : (fderiv ℝ f a).ker), f (φ y) = c) ∧
      (∀ᶠ x in 𝓝 a, f x = c → φ (Φ x).2 = x) := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  exact preimage_theorem_complemented hf hfa hsurj
    (fderiv ℝ f a).ker_closedComplemented_of_finiteDimensional_range

end FiniteDimensional

end

end PreimageTheorem
