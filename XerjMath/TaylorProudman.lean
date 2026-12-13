/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Taylor-Proudman Theorem

This file formalizes the **Taylor-Proudman theorem** in geophysical fluid dynamics.
For a steady incompressible 3D velocity field `u : ℝ³ → ℝ³` (`div u = 0`) and `C^2` pressure
`p : ℝ³ → ℝ` in a uniformly rotating frame with constant angular velocity `Ω ∈ ℝ³` obeying
geostrophic balance `2 • (Ω × u) = (-1 / ρ) • ∇p` (`ρ ≠ 0`), we prove:
1. `curl_grad_eq_zero`: `curl (grad p) = 0` for `C^2` scalar fields `p`.
2. `curl_cross_const`: `curl (Ω × u) = (div u) • Ω - (Ω · ∇) u`.
3. `taylor_proudman`: `(Ω · ∇) u = 0` everywhere (`fderiv ℝ u x Ω = 0`).
4. `taylor_columns`: `u (x + t • Ω) = u x` for all `x ∈ ℝ³` and `t ∈ ℝ`.
-/

namespace TaylorProudman

public section

/-- Standard basis vector `e_i` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] public noncomputable def basisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i 1

/-- Partial derivative of a function `f : ℝ³ → E` in coordinate direction `i : Fin 3`. -/
@[expose] public noncomputable def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → E) (x : EuclideanSpace ℝ (Fin 3)) : E :=
  fderiv ℝ f x (basisVec i)

/-- Cross product in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] public noncomputable def cross (a b : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Gradient `∇p` of a scalar field `p : ℝ³ → ℝ`. -/
@[expose] public noncomputable def grad (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![partialDeriv 0 p x, partialDeriv 1 p x, partialDeriv 2 p x]

/-- Divergence `∇ · u` of a vector field `u : ℝ³ → ℝ³`. -/
@[expose] public noncomputable def div (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  partialDeriv 0 (fun y => u y 0) x + partialDeriv 1 (fun y => u y 1) x +
    partialDeriv 2 (fun y => u y 2) x

/-- Curl `∇ × F` of a vector field `F : ℝ³ → ℝ³`. -/
@[expose] public noncomputable def curl (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    partialDeriv 1 (fun y => F y 2) x - partialDeriv 2 (fun y => F y 1) x,
    partialDeriv 2 (fun y => F y 0) x - partialDeriv 0 (fun y => F y 2) x,
    partialDeriv 0 (fun y => F y 1) x - partialDeriv 1 (fun y => F y 0) x
  ]

private lemma coord_proj_clm (i : Fin 3) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ∀ v, L v = v i :=
  ⟨EuclideanSpace.proj i, fun _ => rfl⟩

private lemma partialDeriv_coord {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    partialDeriv i (fun y => u y j) x = (fderiv ℝ u x (basisVec i)) j := by
  dsimp [partialDeriv]
  have hL := (EuclideanSpace.proj j).hasFDerivAt.comp x hu.hasFDerivAt
  rw [show (fun y => u y j) = ⇑(EuclideanSpace.proj j) ∘ u from rfl, hL.fderiv]
  rfl

private lemma partialDeriv_const_mul {c : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  dsimp [partialDeriv]
  have h := (hf.hasFDerivAt.const_mul c).fderiv
  rw [h]
  simp

private lemma partialDeriv_sub {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  dsimp [partialDeriv]
  have h := (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [show (fun y => f y - g y) = f - g from rfl, h]
  simp

private lemma partialDeriv_smul_field {c : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : Differentiable ℝ F) (x : EuclideanSpace ℝ (Fin 3)) :
    curl (fun y => c • F y) x = c • curl F x := by
  ext k
  have hdiff : ∀ j, DifferentiableAt ℝ (fun y => F y j) x := fun j => by
    simpa [Function.comp_def] using (EuclideanSpace.proj j).differentiableAt.comp x (hF x)
  fin_cases k <;> dsimp [curl]
  · rw [partialDeriv_const_mul (hdiff 2), partialDeriv_const_mul (hdiff 1)]; ring
  · rw [partialDeriv_const_mul (hdiff 0), partialDeriv_const_mul (hdiff 2)]; ring
  · rw [partialDeriv_const_mul (hdiff 1), partialDeriv_const_mul (hdiff 0)]; ring

private lemma partialDeriv_comm {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hp : ContDiff ℝ 2 p)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    partialDeriv i (partialDeriv j p) x = partialDeriv j (partialDeriv i p) x := by
  have hp1 : Differentiable ℝ p := hp.differentiable (by norm_num)
  have hp' : Differentiable ℝ (fderiv ℝ p) := by
    have h := hp.fderiv_right (m := 1) (by norm_num)
    exact h.differentiable (by norm_num)
  have hsymm := second_derivative_symmetric (fun y => (hp1 y).hasFDerivAt) (hp' x).hasFDerivAt
    (basisVec i) (basisVec j)
  have h_apply : ∀ (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      partialDeriv k (fun y => fderiv ℝ p y v) x = fderiv ℝ (fderiv ℝ p) x (basisVec k) v := by
    intro k v
    dsimp [partialDeriv]
    have hclm : (fun y => fderiv ℝ p y v) =
        (ContinuousLinearMap.apply ℝ ℝ v) ∘ (fderiv ℝ p) := rfl
    rw [hclm, fderiv_comp x (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt (hp' x)]
    simp
  change partialDeriv i (fun y => fderiv ℝ p y (basisVec j)) x =
    partialDeriv j (fun y => fderiv ℝ p y (basisVec i)) x
  rw [h_apply i (basisVec j), h_apply j (basisVec i), hsymm]

/-- **Curl of a gradient vanishes**: for any `C^2` scalar field `p : ℝ³ → ℝ`,
`curl (grad p) x = 0`. -/
public theorem curl_grad_eq_zero {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hp : ContDiff ℝ 2 p)
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl (grad p) x = 0 := by
  ext k
  fin_cases k
  · simp only [curl, grad, PiLp.zero_apply]
    change partialDeriv 1 (partialDeriv 2 p) x - partialDeriv 2 (partialDeriv 1 p) x = 0
    rw [partialDeriv_comm hp x 1 2, sub_self]
  · simp only [curl, grad, PiLp.zero_apply]
    change partialDeriv 2 (partialDeriv 0 p) x - partialDeriv 0 (partialDeriv 2 p) x = 0
    rw [partialDeriv_comm hp x 2 0, sub_self]
  · simp only [curl, grad, PiLp.zero_apply]
    change partialDeriv 0 (partialDeriv 1 p) x - partialDeriv 1 (partialDeriv 0 p) x = 0
    rw [partialDeriv_comm hp x 0 1, sub_self]

private lemma fderiv_basis_decomp {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (_hu : DifferentiableAt ℝ u x)
    (Ω : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ u x Ω =
      Ω 0 • fderiv ℝ u x (basisVec 0) + Ω 1 • fderiv ℝ u x (basisVec 1) +
        Ω 2 • fderiv ℝ u x (basisVec 2) := by
  have hΩ : Ω = Ω 0 • basisVec 0 + Ω 1 • basisVec 1 + Ω 2 • basisVec 2 := by
    ext k
    fin_cases k <;> simp [basisVec, EuclideanSpace.single]
  conv_lhs => rw [hΩ]
  simp only [map_add, map_smul]

/-- **Vector-calculus identity for constant `Ω`**:
`curl (fun y => cross Ω (u y)) x = div u x • Ω - fderiv ℝ u x Ω`. -/
public theorem curl_cross_const (Ω : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : Differentiable ℝ u)
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl (fun y => cross Ω (u y)) x = div u x • Ω - fderiv ℝ u x Ω := by
  have hdiff : ∀ j, DifferentiableAt ℝ (fun y => u y j) x := fun j => by
    simpa [Function.comp_def] using (EuclideanSpace.proj j).differentiableAt.comp x (hu x)
  have hdec := fderiv_basis_decomp (hu x) Ω
  ext k
  fin_cases k <;> dsimp [curl, cross, div]
  · rw [partialDeriv_sub ((hdiff 1).const_mul _) ((hdiff 0).const_mul _),
      partialDeriv_sub ((hdiff 0).const_mul _) ((hdiff 2).const_mul _),
      partialDeriv_const_mul (hdiff 1), partialDeriv_const_mul (hdiff 0),
      partialDeriv_const_mul (hdiff 0), partialDeriv_const_mul (hdiff 2),
      hdec]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ← partialDeriv_coord (hu x) _ 0]
    ring
  · rw [partialDeriv_sub ((hdiff 2).const_mul _) ((hdiff 1).const_mul _),
      partialDeriv_sub ((hdiff 1).const_mul _) ((hdiff 0).const_mul _),
      partialDeriv_const_mul (hdiff 2), partialDeriv_const_mul (hdiff 1),
      partialDeriv_const_mul (hdiff 1), partialDeriv_const_mul (hdiff 0),
      hdec]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ← partialDeriv_coord (hu x) _ 1]
    ring
  · rw [partialDeriv_sub ((hdiff 0).const_mul _) ((hdiff 2).const_mul _),
      partialDeriv_sub ((hdiff 2).const_mul _) ((hdiff 1).const_mul _),
      partialDeriv_const_mul (hdiff 0), partialDeriv_const_mul (hdiff 2),
      partialDeriv_const_mul (hdiff 2), partialDeriv_const_mul (hdiff 1),
      hdec]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ← partialDeriv_coord (hu x) _ 2]
    ring

/-- **Taylor-Proudman Theorem**: if `u : ℝ³ → ℝ³` is differentiable and divergence-free
(`div u = 0`), `p : ℝ³ → ℝ` is `C^2`, and `(u, p)` satisfies geostrophic balance
`2 • cross Ω (u x) = (-1 / ρ) • grad p x`, then `(Ω · ∇) u = 0` everywhere. -/
public theorem taylor_proudman (Ω : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} {ρ : ℝ}
    (hu : Differentiable ℝ u) (hp : ContDiff ℝ 2 p)
    (hdiv : ∀ x, div u x = 0)
    (hgeo : ∀ x, (2 : ℝ) • cross Ω (u x) = (-1 / ρ) • grad p x)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ u x Ω = 0 := by
  have hdiff_cross : Differentiable ℝ (fun y => cross Ω (u y)) := by
    intro y
    have hc : ∀ j, DifferentiableAt ℝ (fun z => u z j) y := fun j => by
      simpa [Function.comp_def] using (EuclideanSpace.proj j).differentiableAt.comp y (hu y)
    have h0 : DifferentiableAt ℝ (fun z => Ω 1 * u z 2 - Ω 2 * u z 1) y :=
      ((hc 2).const_mul _).sub ((hc 1).const_mul _)
    have h1 : DifferentiableAt ℝ (fun z => Ω 2 * u z 0 - Ω 0 * u z 2) y :=
      ((hc 0).const_mul _).sub ((hc 2).const_mul _)
    have h2 : DifferentiableAt ℝ (fun z => Ω 0 * u z 1 - Ω 1 * u z 0) y :=
      ((hc 1).const_mul _).sub ((hc 0).const_mul _)
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiableAt.comp y
      (differentiableAt_pi.mpr fun k => by fin_cases k <;> assumption))
  have hdiff_grad : Differentiable ℝ (grad p) := by
    intro y
    have hp' : Differentiable ℝ (fderiv ℝ p) :=
      (hp.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have hpj : ∀ i : Fin 3, DifferentiableAt ℝ (partialDeriv i p) y := fun i =>
      (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).differentiableAt.comp y (hp' y)
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiableAt.comp y
      (differentiableAt_pi.mpr fun k => by fin_cases k <;> exact hpj _))
  have hcurl_eq : curl (fun y => (2 : ℝ) • cross Ω (u y)) x =
      curl (fun y => (-1 / ρ) • grad p y) x := by
    congr 1; funext y; exact hgeo y
  rw [partialDeriv_smul_field hdiff_cross, partialDeriv_smul_field hdiff_grad,
    curl_grad_eq_zero hp, smul_zero] at hcurl_eq
  have hcurl_zero : curl (fun y => cross Ω (u y)) x = 0 :=
    (smul_eq_zero.mp hcurl_eq).resolve_left two_ne_zero
  rw [curl_cross_const Ω hu, hdiv x, zero_smul, zero_sub, neg_eq_zero] at hcurl_zero
  exact hcurl_zero

/-- **Taylor Columns**: under the hypotheses of `taylor_proudman`, the velocity field `u` is
invariant along lines parallel to the rotation axis `Ω`: `u (x + t • Ω) = u x`. -/
public theorem taylor_columns (Ω : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} {ρ : ℝ}
    (hu : Differentiable ℝ u) (hp : ContDiff ℝ 2 p)
    (hdiv : ∀ x, div u x = 0)
    (hgeo : ∀ x, (2 : ℝ) • cross Ω (u x) = (-1 / ρ) • grad p x)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    u (x + t • Ω) = u x := by
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => u (x + s • Ω)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hline : HasDerivAt (fun r : ℝ => x + r • Ω) Ω s := by
      simpa using ((hasDerivAt_id s).smul_const Ω).const_add x
    have hcomp := (hu (x + s • Ω)).hasFDerivAt.comp_hasDerivAt s hline
    have hzero : fderiv ℝ u (x + s • Ω) Ω = 0 := taylor_proudman Ω hu hp hdiv hgeo (x + s • Ω)
    simpa [g, hzero, Function.comp_def] using hcomp
  simpa [g] using is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0

end

end TaylorProudman
