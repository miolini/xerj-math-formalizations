/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Kempf-Ness Theorem

This file formalizes the Kempf-Ness theorem in geometric invariant theory for a complex
inner product space `V`:
1. For a self-adjoint (Hermitian) operator `X : V →L[ℂ] V` and `v : V`, the Kempf-Ness
   functional `φ(t) = ‖NormedSpace.exp (t • X) v‖ ^ 2` satisfies
   `φ'(t) = 2 * Complex.re ⟪exp (t • X) v, X (exp (t • X) v)⟫_ℂ` and
   `φ''(t) = 4 * ‖X (exp (t • X) v)‖ ^ 2 ≥ 0`, hence `φ` is convex on `ℝ`.
2. `v` is a critical point (`⟪X v, v⟫_ℂ = 0`) if and only if `0` is a global minimum of `φ`.
3. Any vector on the one-parameter orbit achieving the minimum norm equals `v`.
4. The one-parameter orbit `{NormedSpace.exp (t • X) v | t : ℝ}` is closed when `⟪X v, v⟫_ℂ = 0`.
5. For a subgroup `G ≤ GL(V)` admitting a polar decomposition `G = K · exp(𝔭)` with `K`
   unitary and `𝔭` a real subspace of self-adjoint operators with `exp(𝔭) ⊆ G`:
   - `v` is a zero of the moment map (`∀ X ∈ 𝔭, ⟪X v, v⟫_ℂ = 0`) iff `v` minimizes the norm
     on its `G`-orbit (`∀ g ∈ G, ‖v‖ ≤ ‖g v‖`).
   - Any two minimal-norm vectors in the same `G`-orbit lie in the same `K`-orbit.
-/

public section

noncomputable section

namespace KempfNess

open scoped InnerProductSpace

section OneParameter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Derivative of the one-parameter flow `t ↦ NormedSpace.exp (t • X) v` for `t : ℝ`. -/
theorem hasDerivAt_exp_apply (X : V →L[ℂ] V) (v : V) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X) v)
      (X (NormedSpace.exp (t • X) v)) t := by
  have hexp := hasDerivAt_exp_smul_const' X t
  let ev : (V →L[ℂ] V) →L[ℝ] V :=
    (ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ
  have hcomp := ev.hasFDerivAt.comp_hasDerivAt t hexp
  change HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X) v) (ev (X * NormedSpace.exp (t • X))) t
    at hcomp
  simpa [ev] using hcomp

/-- First derivative of the Kempf-Ness functional `t ↦ ‖NormedSpace.exp (t • X) v‖ ^ 2`. -/
theorem hasDerivAt_norm_sq_exp (X : V →L[ℂ] V) (v : V) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ‖NormedSpace.exp (u • X) v‖ ^ 2)
      (2 * Complex.re ⟪NormedSpace.exp (t • X) v, X (NormedSpace.exp (t • X) v)⟫_ℂ) t := by
  have h1 := hasDerivAt_exp_apply X v t
  have hinner := h1.inner (𝕜 := ℂ) h1
  have hre : HasDerivAt (fun u : ℝ => Complex.re ⟪NormedSpace.exp (u • X) v,
      NormedSpace.exp (u • X) v⟫_ℂ)
      (Complex.re (⟪NormedSpace.exp (t • X) v, X (NormedSpace.exp (t • X) v)⟫_ℂ +
        ⟪X (NormedSpace.exp (t • X) v), NormedSpace.exp (t • X) v⟫_ℂ)) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have hfun : (fun u : ℝ => ‖NormedSpace.exp (u • X) v‖ ^ 2) =
      fun u : ℝ => Complex.re ⟪NormedSpace.exp (u • X) v, NormedSpace.exp (u • X) v⟫_ℂ := by
    ext u
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hfun]
  convert hre using 1
  have hconj : Complex.re ⟪X (NormedSpace.exp (t • X) v), NormedSpace.exp (t • X) v⟫_ℂ =
      Complex.re ⟪NormedSpace.exp (t • X) v, X (NormedSpace.exp (t • X) v)⟫_ℂ := by
    rw [← inner_conj_symm (NormedSpace.exp (t • X) v) (X (NormedSpace.exp (t • X) v)),
      Complex.conj_re]
  simp only [Complex.add_re, hconj]
  ring

/-- Second derivative of the Kempf-Ness functional for a self-adjoint operator `X`. -/
theorem hasDerivAt_deriv_norm_sq_exp {X : V →L[ℂ] V} (hX : IsSelfAdjoint X) (v : V) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => 2 * Complex.re ⟪NormedSpace.exp (u • X) v, X (NormedSpace.exp (u • X) v)⟫_ℂ)
      (4 * ‖X (NormedSpace.exp (t • X) v)‖ ^ 2) t := by
  have h1 := hasDerivAt_exp_apply X v t
  have h2 : HasDerivAt (fun u : ℝ => X (NormedSpace.exp (u • X) v))
      (X (X (NormedSpace.exp (t • X) v))) t :=
    (X.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
  have hinner := h1.inner (𝕜 := ℂ) h2
  have hre : HasDerivAt
      (fun u : ℝ => Complex.re ⟪NormedSpace.exp (u • X) v, X (NormedSpace.exp (u • X) v)⟫_ℂ)
      (Complex.re (⟪NormedSpace.exp (t • X) v, X (X (NormedSpace.exp (t • X) v))⟫_ℂ +
        ⟪X (NormedSpace.exp (t • X) v), X (NormedSpace.exp (t • X) v)⟫_ℂ)) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have hsym : ⟪NormedSpace.exp (t • X) v, X (X (NormedSpace.exp (t • X) v))⟫_ℂ =
      ⟪X (NormedSpace.exp (t • X) v), X (NormedSpace.exp (t • X) v)⟫_ℂ :=
    (hX.isSymmetric (NormedSpace.exp (t • X) v) (X (NormedSpace.exp (t • X) v))).symm
  have hmul := hre.const_mul (2 : ℝ)
  convert hmul using 1
  rw [hsym, Complex.add_re, inner_self_eq_norm_sq_to_K]
  simp [sq]
  ring

/-- Convexity of the Kempf-Ness functional `t ↦ ‖NormedSpace.exp (t • X) v‖ ^ 2`. -/
theorem convexOn_norm_sq_exp {X : V →L[ℂ] V} (hX : IsSelfAdjoint X) (v : V) :
    ConvexOn ℝ Set.univ (fun t : ℝ => ‖NormedSpace.exp (t • X) v‖ ^ 2) := by
  let φ : ℝ → ℝ := fun t => ‖NormedSpace.exp (t • X) v‖ ^ 2
  let φ' : ℝ → ℝ := fun t =>
    2 * Complex.re ⟪NormedSpace.exp (t • X) v, X (NormedSpace.exp (t • X) v)⟫_ℂ
  let φ'' : ℝ → ℝ := fun t => 4 * ‖X (NormedSpace.exp (t • X) v)‖ ^ 2
  have h1 : ∀ t, HasDerivAt φ (φ' t) t := fun t => hasDerivAt_norm_sq_exp X v t
  have h2 : ∀ t, HasDerivAt φ' (φ'' t) t := fun t => hasDerivAt_deriv_norm_sq_exp hX v t
  exact convexOn_of_deriv2_nonneg convex_univ
    (fun t _ => (h1 t).continuousAt.continuousWithinAt)
    (fun t _ => (h1 t).differentiableAt.differentiableWithinAt)
    (fun t _ => by
      have hderiv : deriv φ = φ' := funext fun s => (h1 s).deriv
      rw [show deriv (fun t => ‖NormedSpace.exp (t • X) v‖ ^ 2) = φ' from hderiv]
      exact (h2 t).differentiableAt.differentiableWithinAt)
    (fun t _ => by
      change 0 ≤ deriv (deriv φ) t
      have hderiv : deriv φ = φ' := funext fun s => (h1 s).deriv
      rw [hderiv, (h2 t).deriv]
      positivity)

/-- For a self-adjoint operator `X`, `⟪X v, v⟫_ℂ` is real, so its real part vanishes iff
`⟪X v, v⟫_ℂ = 0`. -/
private lemma re_inner_eq_zero_iff_inner_eq_zero {X : V →L[ℂ] V} (hX : IsSelfAdjoint X)
    (v : V) : Complex.re ⟪v, X v⟫_ℂ = 0 ↔ ⟪X v, v⟫_ℂ = 0 := by
  have hsym : ⟪X v, v⟫_ℂ = ⟪v, X v⟫_ℂ := hX.isSymmetric v v
  have hconj : starRingEnd ℂ ⟪X v, v⟫_ℂ = ⟪X v, v⟫_ℂ := by
    calc starRingEnd ℂ ⟪X v, v⟫_ℂ = ⟪v, X v⟫_ℂ := inner_conj_symm v (X v)
      _ = ⟪X v, v⟫_ℂ := hsym.symm
  have him : (⟪X v, v⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  constructor
  · intro h
    apply Complex.ext
    · simpa [hsym] using h
    · simp [him]
  · intro h
    rw [← hsym, h, Complex.zero_re]

/-- **Kempf-Ness 1-parameter theorem**: For a self-adjoint operator `X`, `v` is a critical
point (`⟪X v, v⟫_ℂ = 0`) iff `t = 0` minimizes `t ↦ ‖NormedSpace.exp (t • X) v‖`. -/
theorem critical_iff_isMin_exp {X : V →L[ℂ] V} (hX : IsSelfAdjoint X) (v : V) :
    ⟪X v, v⟫_ℂ = 0 ↔ ∀ t : ℝ, ‖v‖ ≤ ‖NormedSpace.exp (t • X) v‖ := by
  let φ : ℝ → ℝ := fun t => ‖NormedSpace.exp (t • X) v‖ ^ 2
  let φ' : ℝ → ℝ := fun t =>
    2 * Complex.re ⟪NormedSpace.exp (t • X) v, X (NormedSpace.exp (t • X) v)⟫_ℂ
  have h1 : ∀ t, HasDerivAt φ (φ' t) t := fun t => hasDerivAt_norm_sq_exp X v t
  have h2 : ∀ t, HasDerivAt φ' (4 * ‖X (NormedSpace.exp (t • X) v)‖ ^ 2) t :=
    fun t => hasDerivAt_deriv_norm_sq_exp hX v t
  have hmono : Monotone φ' := monotone_of_deriv_nonneg
    (fun t => (h2 t).differentiableAt)
    (fun t => by rw [(h2 t).deriv]; positivity)
  constructor
  · intro hcrit t
    have hφ'0 : φ' 0 = 0 := by
      have hre : Complex.re ⟪v, X v⟫_ℂ = 0 :=
        (re_inner_eq_zero_iff_inner_eq_zero hX v).mpr hcrit
      simp [φ', NormedSpace.exp_zero, hre]
    have hsq : φ 0 ≤ φ t := by
      rcases le_total 0 t with ht | ht
      · have hnonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ deriv φ s := fun s hs => by
          rw [(h1 s).deriv, ← hφ'0]
          exact hmono hs.1
        exact monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun s _ => (h1 s).continuousAt.continuousWithinAt)
          (fun s _ => (h1 s).differentiableAt.differentiableWithinAt)
          (fun s hs => hnonneg s (interior_subset hs))
          (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
      · have hnonpos : ∀ s ∈ Set.Icc t 0, deriv φ s ≤ 0 := fun s hs => by
          rw [(h1 s).deriv, ← hφ'0]
          exact hmono hs.2
        exact antitoneOn_of_deriv_nonpos (convex_Icc t 0)
          (fun s _ => (h1 s).continuousAt.continuousWithinAt)
          (fun s _ => (h1 s).differentiableAt.differentiableWithinAt)
          (fun s hs => hnonpos s (interior_subset hs))
          (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    have hv0 : φ 0 = ‖v‖ ^ 2 := by simp [φ, NormedSpace.exp_zero]
    rw [hv0] at hsq
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · intro hmin
    have hlocal : IsLocalMin φ 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have h := hmin t
      have h0 : φ 0 = ‖v‖ ^ 2 := by simp [φ, NormedSpace.exp_zero]
      rw [h0]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hd0 : deriv φ 0 = 0 := hlocal.deriv_eq_zero
    rw [(h1 0).deriv] at hd0
    have hre : Complex.re ⟪v, X v⟫_ℂ = 0 := by
      have h0' : φ' 0 = 2 * Complex.re ⟪v, X v⟫_ℂ := by simp [φ', NormedSpace.exp_zero]
      linarith
    exact (re_inner_eq_zero_iff_inner_eq_zero hX v).mp hre

/-- If `X v = 0`, then `NormedSpace.exp (t • X) v = v` for all `t : ℝ`. -/
lemma exp_smul_apply_of_apply_eq_zero {X : V →L[ℂ] V} {v : V} (hv : X v = 0) (t : ℝ) :
    NormedSpace.exp (t • X) v = v := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) v) 0 u := by
    intro u
    have h := hasDerivAt_exp_apply X v u
    have hcomm : Commute (NormedSpace.exp (u • X)) X :=
      ((Commute.refl X).smul_left u).exp_left
    have hX0 : X (NormedSpace.exp (u • X) v) = 0 := by
      calc X (NormedSpace.exp (u • X) v) = (X * NormedSpace.exp (u • X)) v := rfl
        _ = (NormedSpace.exp (u • X) * X) v := by rw [← hcomm.eq]
        _ = NormedSpace.exp (u • X) (X v) := rfl
        _ = 0 := by rw [hv, map_zero]
    rwa [hX0] at h
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  simpa [NormedSpace.exp_zero] using hconst

/-- If `v` is a critical point for self-adjoint `X` and `NormedSpace.exp (t • X) v` has
the same norm as `v`, then `NormedSpace.exp (t • X) v = v`. -/
theorem eq_of_isMin_exp_eq {X : V →L[ℂ] V} (hX : IsSelfAdjoint X) (v : V)
    (hcrit : ⟪X v, v⟫_ℂ = 0) {t : ℝ} (heq : ‖NormedSpace.exp (t • X) v‖ = ‖v‖) :
    NormedSpace.exp (t • X) v = v := by
  by_cases ht0 : t = 0
  · subst ht0; simp [NormedSpace.exp_zero]
  let φ : ℝ → ℝ := fun u => ‖NormedSpace.exp (u • X) v‖ ^ 2
  let φ' : ℝ → ℝ := fun u =>
    2 * Complex.re ⟪NormedSpace.exp (u • X) v, X (NormedSpace.exp (u • X) v)⟫_ℂ
  have h1 : ∀ u, HasDerivAt φ (φ' u) u := fun u => hasDerivAt_norm_sq_exp X v u
  have h2 : ∀ u, HasDerivAt φ' (4 * ‖X (NormedSpace.exp (u • X) v)‖ ^ 2) u :=
    fun u => hasDerivAt_deriv_norm_sq_exp hX v u
  have hφ'0 : φ' 0 = 0 := by
    have hre : Complex.re ⟪v, X v⟫_ℂ = 0 :=
      (re_inner_eq_zero_iff_inner_eq_zero hX v).mpr hcrit
    simp [φ', NormedSpace.exp_zero, hre]
  have hmono : Monotone φ' := monotone_of_deriv_nonneg
    (fun u => (h2 u).differentiableAt)
    (fun u => by rw [(h2 u).deriv]; positivity)
  have hφt : φ t = φ 0 := by simp [φ, NormedSpace.exp_zero, heq]
  have hconst_on : ∀ u ∈ Set.uIcc 0 t, φ u = φ 0 := by
    intro u hu
    rcases le_total 0 t with ht | ht
    · rw [Set.uIcc_of_le ht] at hu
      have hle1 : φ 0 ≤ φ u := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun s _ => (h1 s).continuousAt.continuousWithinAt)
        (fun s _ => (h1 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(h1 s).deriv, ← hφ'0]; exact hmono (interior_subset hs).1)
        (Set.left_mem_Icc.mpr hu.1) (Set.right_mem_Icc.mpr hu.1) hu.1
      have hle2 : φ u ≤ φ t := monotoneOn_of_deriv_nonneg (convex_Icc u t)
        (fun s _ => (h1 s).continuousAt.continuousWithinAt)
        (fun s _ => (h1 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(h1 s).deriv, ← hφ'0]
          exact hmono (hu.1.trans (interior_subset hs).1))
        (Set.left_mem_Icc.mpr hu.2) (Set.right_mem_Icc.mpr hu.2) hu.2
      linarith
    · rw [Set.uIcc_of_ge ht] at hu
      have hle1 : φ 0 ≤ φ u := antitoneOn_of_deriv_nonpos (convex_Icc u 0)
        (fun s _ => (h1 s).continuousAt.continuousWithinAt)
        (fun s _ => (h1 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(h1 s).deriv, ← hφ'0]; exact hmono (interior_subset hs).2)
        (Set.left_mem_Icc.mpr hu.2) (Set.right_mem_Icc.mpr hu.2) hu.2
      have hle2 : φ u ≤ φ t := antitoneOn_of_deriv_nonpos (convex_Icc t u)
        (fun s _ => (h1 s).continuousAt.continuousWithinAt)
        (fun s _ => (h1 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(h1 s).deriv, ← hφ'0]
          exact hmono ((interior_subset hs).2.trans hu.2))
        (Set.left_mem_Icc.mpr hu.1) (Set.right_mem_Icc.mpr hu.1) hu.1
      linarith
  have hφ'_zero_on : ∀ u ∈ Set.Ioo (min 0 t) (max 0 t), φ' u = 0 := by
    intro u hu
    have hnhds : Set.uIcc 0 t ∈ nhds u :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) Set.Ioo_subset_Icc_self
    have hev : φ =ᶠ[nhds u] fun _ => φ 0 := Filter.eventually_of_mem hnhds hconst_on
    have hd : deriv φ u = deriv (fun _ : ℝ => φ 0) u := hev.deriv_eq
    rw [(h1 u).deriv, deriv_const'] at hd
    exact hd
  have hhalf_mem : t / 2 ∈ Set.Ioo (min 0 t) (max 0 t) := by
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · exact ⟨by rw [min_eq_right ht.le]; linarith, by rw [max_eq_left ht.le]; linarith⟩
    · exact ⟨by rw [min_eq_left ht.le]; linarith, by rw [max_eq_right ht.le]; linarith⟩
  have hnhds2 : Set.Ioo (min 0 t) (max 0 t) ∈ nhds (t / 2) :=
    isOpen_Ioo.mem_nhds hhalf_mem
  have hev2 : φ' =ᶠ[nhds (t / 2)] fun _ => 0 := Filter.eventually_of_mem hnhds2 hφ'_zero_on
  have hd2 : deriv φ' (t / 2) = 0 := by
    simpa [deriv_const'] using hev2.deriv_eq
  rw [(h2 (t / 2)).deriv] at hd2
  have hXhalf : X (NormedSpace.exp ((t / 2) • X) v) = 0 := by
    have hsq : ‖X (NormedSpace.exp ((t / 2) • X) v)‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hcommX : Commute (NormedSpace.exp (-(t / 2) • X)) X :=
    ((Commute.refl X).smul_left (-(t / 2))).exp_left
  have hXv : X v = 0 := by
    have h1' : NormedSpace.exp (-(t / 2) • X) (X (NormedSpace.exp ((t / 2) • X) v)) = 0 := by
      rw [hXhalf, map_zero]
    have h2' : (NormedSpace.exp (-(t / 2) • X) * (X * NormedSpace.exp ((t / 2) • X))) v = 0 :=
      h1'
    rw [← mul_assoc, hcommX.eq, mul_assoc, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (((Commute.refl X).smul_left (-(t / 2))).smul_right (t / 2))
      ((NormedSpace.expSeries_radius_eq_top ℝ (V →L[ℂ] V)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (V →L[ℂ] V)).symm ▸ edist_lt_top _ _)] at h2'
    simpa [← add_smul, NormedSpace.exp_zero] using h2'
  exact exp_smul_apply_of_apply_eq_zero hXv t

/-- If `X` is self-adjoint and `⟪X v, v⟫_ℂ = 0`, then the one-parameter orbit
`{NormedSpace.exp (t • X) v | t : ℝ}` is closed in `V`. -/
theorem isClosed_exp_orbit_of_critical {X : V →L[ℂ] V} (hX : IsSelfAdjoint X) (v : V)
    (hcrit : ⟪X v, v⟫_ℂ = 0) :
    IsClosed (Set.range fun t : ℝ => NormedSpace.exp (t • X) v) := by
  by_cases hXv : X v = 0
  · have hrange : (Set.range fun t : ℝ => NormedSpace.exp (t • X) v) = {v} := by
      ext w
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl⟩
        exact exp_smul_apply_of_apply_eq_zero hXv t
      · rintro rfl
        exact ⟨0, by simp [NormedSpace.exp_zero]⟩
    rw [hrange]
    exact isClosed_singleton
  · let φ : ℝ → ℝ := fun u => ‖NormedSpace.exp (u • X) v‖ ^ 2
    let φ' : ℝ → ℝ := fun u =>
      2 * Complex.re ⟪NormedSpace.exp (u • X) v, X (NormedSpace.exp (u • X) v)⟫_ℂ
    have h1 : ∀ u, HasDerivAt φ (φ' u) u := fun u => hasDerivAt_norm_sq_exp X v u
    have h2 : ∀ u, HasDerivAt φ' (4 * ‖X (NormedSpace.exp (u • X) v)‖ ^ 2) u :=
      fun u => hasDerivAt_deriv_norm_sq_exp hX v u
    have hφ'0 : φ' 0 = 0 := by
      have hre : Complex.re ⟪v, X v⟫_ℂ = 0 :=
        (re_inner_eq_zero_iff_inner_eq_zero hX v).mpr hcrit
      simp [φ', NormedSpace.exp_zero, hre]
    have hmono : Monotone φ' := monotone_of_deriv_nonneg
      (fun u => (h2 u).differentiableAt)
      (fun u => by rw [(h2 u).deriv]; positivity)
    have hφ''0 : 0 < deriv φ' 0 := by
      rw [(h2 0).deriv, zero_smul, NormedSpace.exp_zero]
      simpa using (by positivity : 0 < 4 * ‖X v‖ ^ 2)
    have hpos1 : 0 < φ' 1 := by
      by_contra hle
      push Not at hle
      have hzero : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ' u = 0 := fun u hu => by
        have h1' : 0 ≤ φ' u := hφ'0 ▸ hmono hu.1
        have h2' : φ' u ≤ 0 := (hmono hu.2).trans hle
        linarith
      have hev : φ' =ᶠ[nhdsWithin 0 (Set.Ici 0)] fun _ => 0 := by
        refine Filter.eventually_of_mem (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)) hzero
      have hd : derivWithin φ' (Set.Ici 0) 0 = 0 := by
        rw [hev.derivWithin_eq hφ'0]
        exact (hasDerivWithinAt_const 0 (Set.Ici 0) 0).derivWithin (uniqueDiffWithinAt_Ici 0)
      rw [(h2 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)] at hd
      rw [← (h2 0).deriv] at hd
      linarith
    have hneg1 : φ' (-1) < 0 := by
      by_contra hge
      push Not at hge
      have hzero : ∀ u ∈ Set.Icc (-1 : ℝ) 0, φ' u = 0 := fun u hu => by
        have h1' : 0 ≤ φ' u := hge.trans (hmono hu.1)
        have h2' : φ' u ≤ 0 := (hmono hu.2).trans hφ'0.le
        linarith
      have hev : φ' =ᶠ[nhdsWithin 0 (Set.Iic 0)] fun _ => 0 := by
        refine Filter.eventually_of_mem (Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 0)) hzero
      have hd : derivWithin φ' (Set.Iic 0) 0 = 0 := by
        rw [hev.derivWithin_eq hφ'0]
        exact (hasDerivWithinAt_const 0 (Set.Iic 0) 0).derivWithin (uniqueDiffWithinAt_Iic 0)
      rw [(h2 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)] at hd
      rw [← (h2 0).deriv] at hd
      linarith
    have hgrowth_pos : ∀ t : ℝ, 1 ≤ t → φ 1 + φ' 1 * (t - 1) ≤ φ t := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
          (fun s _ => (h1 s).continuousAt.continuousWithinAt)
          (fun s _ => h1 s)
        have hc' : φ' 1 ≤ φ' c := hmono hc.1.le
        have hdiff : φ' 1 * (t - 1) ≤ φ t - φ 1 := by
          rw [hslope] at hc'
          exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hc'
        linarith
    have hgrowth_neg : ∀ t : ℝ, t ≤ -1 → φ (-1) + (-φ' (-1)) * (-1 - t) ≤ φ t := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
          (fun s _ => (h1 s).continuousAt.continuousWithinAt)
          (fun s _ => h1 s)
        have hc' : φ' c ≤ φ' (-1) := hmono hc.2.le
        have hdiff : (-φ' (-1)) * (-1 - t) ≤ φ t - φ (-1) := by
          have hsub : φ' c * (-1 - t) = φ (-1) - φ t := by
            have := hslope
            field_simp [sub_ne_zero.mpr hlt.ne'] at this ⊢
            linarith
          nlinarith
        linarith
    rw [← isSeqClosed_iff_isClosed]
    intro f w hf hlim
    choose t ht using hf
    have hbdd : Bornology.IsBounded (Set.range fun n => ‖f n‖ ^ 2) :=
      (hlim.norm.pow 2).cauchySeq.isBounded_range
    obtain ⟨B, hB⟩ := hbdd.exists_norm_le
    let M : ℝ := max 1 (max ((|B| + |φ 1|) / φ' 1 + 1) ((|B| + |φ (-1)|) / (-φ' (-1)) + 1))
    have ht_mem : ∀ n, t n ∈ Set.Icc (-M) M := by
      intro n
      have hfn : φ (t n) ≤ B := by
        have hle := hB (‖f n‖ ^ 2) ⟨n, rfl⟩
        have hfn_eq : ‖f n‖ ^ 2 = φ (t n) := by simp [φ, ht n]
        rw [← hfn_eq]
        exact le_trans (le_abs_self _) (by simpa using hle)
      constructor
      · by_contra hlt
        push Not at hlt
        have hM1 : 1 ≤ M := le_max_left _ _
        have ht1 : t n ≤ -1 := by linarith
        have hg := hgrowth_neg (t n) ht1
        have hM2 : (|B| + |φ (-1)|) / (-φ' (-1)) + 1 ≤ M :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have hneg_pos : 0 < -φ' (-1) := neg_pos.mpr hneg1
        have h1' : |B| + |φ (-1)| < (-φ' (-1)) * (-1 - t n) := by
          rw [mul_comm, ← div_lt_iff₀ hneg_pos]
          linarith
        have h2' : B - φ (-1) ≤ |B| + |φ (-1)| := by
          linarith [le_abs_self B, neg_le_abs (φ (-1))]
        linarith
      · by_contra hgt
        push Not at hgt
        have hM1 : 1 ≤ M := le_max_left _ _
        have ht1 : 1 ≤ t n := by linarith
        have hg := hgrowth_pos (t n) ht1
        have hM2 : (|B| + |φ 1|) / φ' 1 + 1 ≤ M :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have h1' : |B| + |φ 1| < φ' 1 * (t n - 1) := by
          rw [mul_comm, ← div_lt_iff₀ hpos1]
          linarith
        have h2' : B - φ 1 ≤ |B| + |φ 1| := by
          linarith [le_abs_self B, neg_le_abs (φ 1)]
        linarith
    obtain ⟨t₀, _, ψ, hψ_mono, hψ_lim⟩ :=
      isCompact_Icc.tendsto_subseq ht_mem
    have hcont : Continuous (fun u : ℝ => NormedSpace.exp (u • X) v) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_apply X v u).continuousAt
    have hlim_sub : Filter.Tendsto (fun n => NormedSpace.exp (t (ψ n) • X) v)
        Filter.atTop (nhds (NormedSpace.exp (t₀ • X) v)) :=
      (hcont.tendsto t₀).comp hψ_lim
    have hlim_f : Filter.Tendsto (fun n => f (ψ n)) Filter.atTop (nhds w) :=
      hlim.comp hψ_mono.tendsto_atTop
    have heq_lim : NormedSpace.exp (t₀ • X) v = w := by
      have hlim_sub' : Filter.Tendsto (fun n => f (ψ n)) Filter.atTop
          (nhds (NormedSpace.exp (t₀ • X) v)) := by
        simpa [ht] using hlim_sub
      exact tendsto_nhds_unique hlim_sub' hlim_f
    exact ⟨t₀, heq_lim⟩

end OneParameter

section GroupAction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Kempf-Ness Theorem (Moment Map vs. Norm Minimization)**:
Let `G ≤ GL(V)` be a subgroup of continuous linear automorphisms, `K ≤ G` a unitary
subgroup, and `𝔭` a real subspace of self-adjoint operators such that `exp(𝔭) ⊆ G` and
every `g ∈ G` admits a polar decomposition `g = k * exp(X)` with `k ∈ K` and `X ∈ 𝔭`.
Then `v : V` is a zero of the moment map (`∀ X ∈ 𝔭, ⟪X v, v⟫_ℂ = 0`) if and only if
`v` minimizes the norm on its `G`-orbit (`∀ g ∈ G, ‖v‖ ≤ ‖g v‖`). -/
theorem critical_iff_isMin_orbit
    (G K : Subgroup (V ≃L[ℂ] V))
    (𝔭 : Submodule ℝ (V →L[ℂ] V))
    (hK_unitary : ∀ k ∈ K, ∀ x : V, ‖k x‖ = ‖x‖)
    (h𝔭_sa : ∀ X ∈ 𝔭, IsSelfAdjoint X)
    (hexp_mem : ∀ X ∈ 𝔭, ∃ g ∈ G, (g : V →L[ℂ] V) = NormedSpace.exp X)
    (hpolar : ∀ g ∈ G, ∃ k ∈ K, ∃ X ∈ 𝔭,
      (g : V →L[ℂ] V) = (k : V →L[ℂ] V) * NormedSpace.exp X)
    (v : V) :
    (∀ X ∈ 𝔭, ⟪X v, v⟫_ℂ = 0) ↔ (∀ g ∈ G, ‖v‖ ≤ ‖g v‖) := by
  constructor
  · intro hcrit g hg
    obtain ⟨k, hk, X, hX, hdecomp⟩ := hpolar g hg
    have hminX := (critical_iff_isMin_exp (h𝔭_sa X hX) v).mp (hcrit X hX) 1
    rw [one_smul] at hminX
    have hnorm : ‖g v‖ = ‖NormedSpace.exp X v‖ := by
      have hgv : g v = k (NormedSpace.exp X v) :=
        congrFun (congrArg (fun f : V →L[ℂ] V => (f : V → V)) hdecomp) v
      rw [hgv, hK_unitary k hk]
    rw [hnorm]
    exact hminX
  · intro hmin X hX
    refine (critical_iff_isMin_exp (h𝔭_sa X hX) v).mpr fun t => ?_
    obtain ⟨g, hg, hge⟩ := hexp_mem (t • X) (𝔭.smul_mem t hX)
    have hgv : g v = NormedSpace.exp (t • X) v :=
      congrFun (congrArg (fun f : V →L[ℂ] V => (f : V → V)) hge) v
    rw [← hgv]
    exact hmin g hg

/-- **Kempf-Ness Uniqueness Theorem**:
Under the polar decomposition hypotheses of `critical_iff_isMin_orbit`, any two vectors
`u, w` in the same `G`-orbit that both achieve the minimum norm on the orbit lie in the
same `K`-orbit. -/
theorem unique_min_orbit_up_to_unitary
    (G K : Subgroup (V ≃L[ℂ] V))
    (𝔭 : Submodule ℝ (V →L[ℂ] V))
    (hK_unitary : ∀ k ∈ K, ∀ x : V, ‖k x‖ = ‖x‖)
    (h𝔭_sa : ∀ X ∈ 𝔭, IsSelfAdjoint X)
    (hexp_mem : ∀ X ∈ 𝔭, ∃ g ∈ G, (g : V →L[ℂ] V) = NormedSpace.exp X)
    (hpolar : ∀ g ∈ G, ∃ k ∈ K, ∃ X ∈ 𝔭,
      (g : V →L[ℂ] V) = (k : V →L[ℂ] V) * NormedSpace.exp X)
    {u w : V} (horbit : ∃ g ∈ G, g u = w)
    (hu_min : ∀ g ∈ G, ‖u‖ ≤ ‖g u‖) (hw_min : ∀ g ∈ G, ‖w‖ ≤ ‖g w‖) :
    ∃ k ∈ K, k u = w := by
  obtain ⟨g, hg, rfl⟩ := horbit
  have hnorm_eq : ‖g u‖ = ‖u‖ := by
    have h1 := hu_min g hg
    have h2 := hw_min g⁻¹ (G.inv_mem hg)
    have hinv : g⁻¹ (g u) = u := g.symm_apply_apply u
    rw [hinv] at h2
    exact le_antisymm h2 h1
  obtain ⟨k, hk, X, hX, hdecomp⟩ := hpolar g hg
  have hgu : g u = k (NormedSpace.exp X u) :=
    congrFun (congrArg (fun f : V →L[ℂ] V => (f : V → V)) hdecomp) u
  have hexp_norm : ‖NormedSpace.exp ((1 : ℝ) • X) u‖ = ‖u‖ := by
    rw [one_smul, ← hK_unitary k hk (NormedSpace.exp X u), ← hgu, hnorm_eq]
  have hcrit_u : ⟪X u, u⟫_ℂ = 0 :=
    (critical_iff_isMin_orbit G K 𝔭 hK_unitary h𝔭_sa hexp_mem hpolar u).mpr hu_min X hX
  have hexp_eq : NormedSpace.exp X u = u := by
    simpa [one_smul] using eq_of_isMin_exp_eq (h𝔭_sa X hX) u hcrit_u hexp_norm
  refine ⟨k, hk, ?_⟩
  rw [hgu, hexp_eq]

end GroupAction

end KempfNess

end
