module

public import Mathlib

/-!
# Hille-Yosida Theorem

This file formalizes the Hille-Yosida theorem for strongly continuous contraction
semigroups (`C₀`-semigroups) on a real Banach space:
1. From the Hille-Yosida resolvent condition (`‖λ • R(λ)‖ ≤ 1` for all `λ > 0`) on a
   densely defined operator `A : D →ₗ[ℝ] E`, we construct the Yosida approximations
   `A_λ = λ • (λ • R(λ) - I)`, prove `‖exp (t • A_λ)‖ ≤ 1`, `A_λ x → A x` on `D`,
   uniform Cauchy convergence of `exp (t • A_λ) x` on `[0, T]`, and show that the
   limit `T(t)` is a `C₀`-contraction semigroup with infinitesimal generator `A`.
2. Conversely, for any `C₀`-contraction semigroup `T(t)`, the Laplace transform
   `R(λ) x = ∫ t in Set.Ici 0, exp (-λ t) • T(t) x` defines the resolvent of its
   infinitesimal generator and satisfies `‖λ • R(λ)‖ ≤ 1`.
-/

public section

namespace HilleYosida

open MeasureTheory Filter Topology

/-- A `C₀`-contraction semigroup on a real Banach space `E`. -/
structure ContractionSemigroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The operator family `T(t)` for `t : ℝ`. -/
  op : ℝ → (E →L[ℝ] E)
  /-- `T(0) = id`. -/
  zero_eq : op 0 = ContinuousLinearMap.id ℝ E
  /-- Semigroup property `T(s + t) = T(s) ∘ T(t)` for `s, t ≥ 0`. -/
  add_eq : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → op (s + t) = op s ∘L op t
  /-- Contraction property `‖T(t)‖ ≤ 1` for `t ≥ 0`. -/
  contraction : ∀ t : ℝ, 0 ≤ t → ‖op t‖ ≤ 1
  /-- Strong continuity on `[0, ∞)`. -/
  strongly_continuous : ∀ x : E, ContinuousOn (fun t => op t x) (Set.Ici 0)

/-- Resolvent family for a linear operator `A : D →ₗ[ℝ] E` satisfying the
Hille-Yosida contraction bound `‖λ • R(λ)‖ ≤ 1` for all `λ > 0`. -/
structure HilleYosidaResolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Submodule ℝ E) (A : D →ₗ[ℝ] E) where
  /-- The resolvent operator `R(λ) = (λ I - A)⁻¹` for `λ > 0`. -/
  R : ℝ → (E →L[ℝ] E)
  /-- Range of `R(λ)` lies in the domain `D`. -/
  range_mem : ∀ lam : ℝ, 0 < lam → ∀ x : E, R lam x ∈ D
  /-- Left inverse: `R(λ) (λ x - A x) = x` for `x ∈ D`. -/
  left_inv : ∀ lam : ℝ, 0 < lam → ∀ x : D, R lam (lam • x.1 - A x) = x.1
  /-- Right inverse: `λ R(λ) x - A (R(λ) x) = x` for `x ∈ E`. -/
  right_inv : ∀ (lam : ℝ) (hlam : 0 < lam) (x : E), lam • R lam x - A ⟨R lam x, range_mem lam hlam x⟩ = x
  /-- Contraction bound `‖λ • R(λ)‖ ≤ 1` for `λ > 0`. -/
  bound : ∀ lam : ℝ, 0 < lam → ‖lam • R lam‖ ≤ 1

/-- Yosida approximation `A_λ = λ • (λ • R(λ) - I)`. -/
noncomputable def yosidaApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Submodule ℝ E} {A : D →ₗ[ℝ] E} (res : HilleYosidaResolvent D A) (lam : ℝ) :
    E →L[ℝ] E :=
  lam • (lam • res.R lam - ContinuousLinearMap.id ℝ E)

lemma resolvent_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Submodule ℝ E} {A : D →ₗ[ℝ] E} (res : HilleYosidaResolvent D A)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    res.R μ - res.R lam = (lam - μ) • (res.R lam ∘L res.R μ) := by
  ext x
  let y : D := ⟨res.R μ x, res.range_mem μ hμ x⟩
  have h1 : μ • y.1 - A y = x := res.right_inv μ hμ x
  have h2 : lam • y.1 - A y = x + (lam - μ) • y.1 := by
    calc lam • y.1 - A y = (μ • y.1 - A y) + (lam - μ) • y.1 := by
          rw [sub_smul]; abel
      _ = x + (lam - μ) • y.1 := by rw [h1]
  have h3 := res.left_inv lam hlam y
  rw [h2, map_add, map_smul] at h3
  change res.R lam x + (lam - μ) • res.R lam (res.R μ x) = res.R μ x at h3
  change res.R μ x - res.R lam x = (lam - μ) • res.R lam (res.R μ x)
  nth_rw 1 [← h3]
  abel

lemma resolvent_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Submodule ℝ E} {A : D →ₗ[ℝ] E} (res : HilleYosidaResolvent D A)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    Commute (res.R lam) (res.R μ) := by
  change res.R lam ∘L res.R μ = res.R μ ∘L res.R lam
  by_cases heq : lam = μ
  · subst heq; rfl
  · have h1 := resolvent_identity res hlam hμ
    have h2 := resolvent_identity res hμ hlam
    have hne : lam - μ ≠ 0 := sub_ne_zero.mpr heq
    have h3 : (lam - μ) • (res.R lam ∘L res.R μ) = (lam - μ) • (res.R μ ∘L res.R lam) := by
      nth_rw 1 [← h1]
      calc res.R μ - res.R lam = -(res.R lam - res.R μ) := by abel
        _ = -((μ - lam) • (res.R μ ∘L res.R lam)) := by rw [h2]
        _ = (lam - μ) • (res.R μ ∘L res.R lam) := by rw [← neg_smul]; congr 1; ring
    exact smul_right_injective (E →L[ℝ] E) hne h3

lemma yosidaApprox_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Submodule ℝ E} {A : D →ₗ[ℝ] E} (res : HilleYosidaResolvent D A)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    Commute (yosidaApprox res lam) (yosidaApprox res μ) := by
  have hc := resolvent_commute res hlam hμ
  change (lam • (lam • res.R lam - ContinuousLinearMap.id ℝ E)) ∘L
      (μ • (μ • res.R μ - ContinuousLinearMap.id ℝ E)) =
    (μ • (μ • res.R μ - ContinuousLinearMap.id ℝ E)) ∘L
      (lam • (lam • res.R lam - ContinuousLinearMap.id ℝ E))
  ext x
  change lam • (lam • res.R lam (μ • (μ • res.R μ x - x)) - (μ • (μ • res.R μ x - x))) =
    μ • (μ • res.R μ (lam • (lam • res.R lam x - x)) - (lam • (lam • res.R lam x - x)))
  have hc_x : res.R lam (res.R μ x) = res.R μ (res.R lam x) :=
    congrFun (congrArg DFunLike.coe hc) x
  simp only [map_smul, map_sub, smul_sub, smul_smul, hc_x]
  module

/-- Contraction bound for the exponential of the Yosida approximation:
`‖exp (t • A_λ)‖ ≤ 1` for `t ≥ 0` and `λ > 0`. -/
theorem norm_exp_yosidaApprox_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : Submodule ℝ E} {A : D →ₗ[ℝ] E} (res : HilleYosidaResolvent D A)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • yosidaApprox res lam)‖ ≤ 1 := by
  have h_decomp : t • yosidaApprox res lam =
      (-(t * lam)) • (ContinuousLinearMap.id ℝ E) + (t * lam ^ 2) • res.R lam := by
    dsimp only [yosidaApprox]
    ext x
    change t • (lam • (lam • res.R lam x - x)) = (-(t * lam)) • x + (t * lam ^ 2) • res.R lam x
    rw [show lam ^ 2 = lam * lam by ring]
    module
  have hcomm : Commute ((-(t * lam)) • (ContinuousLinearMap.id ℝ E)) ((t * lam ^ 2) • res.R lam) := by
    rw [Commute, SemiconjBy]
    ext x
    simp [ContinuousLinearMap.mul_def]
    rw [smul_smul, mul_comm, ← smul_smul]
  rw [h_decomp, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)]
  have h_id : NormedSpace.exp ((-(t * lam)) • (ContinuousLinearMap.id ℝ E)) =
      Real.exp (-(t * lam)) • (ContinuousLinearMap.id ℝ E) := by
    rw [show ContinuousLinearMap.id ℝ E = (1 : E →L[ℝ] E) from rfl]
    rw [← Algebra.algebraMap_eq_smul_one (R := ℝ) (A := E →L[ℝ] E)]
    have hmap := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (algebraMap ℝ (E →L[ℝ] E))
      (continuous_algebraMap ℝ (E →L[ℝ] E)) (-(t * lam))
      (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
    rw [← hmap, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
  rw [h_id, smul_mul_assoc, show ContinuousLinearMap.id ℝ E * NormedSpace.exp ((t * lam ^ 2) • res.R lam) =
      NormedSpace.exp ((t * lam ^ 2) • res.R lam) from one_mul _,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h_exp_R : ‖NormedSpace.exp ((t * lam ^ 2) • res.R lam)‖ ≤
      Real.exp ‖(t * lam ^ 2) • res.R lam‖ := by
    let B := (t * lam ^ 2) • res.R lam
    change ‖NormedSpace.exp B‖ ≤ Real.exp ‖B‖
    rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) B)).trans ?_
    refine Summable.tsum_le_tsum (fun n => ?_)
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) B)
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖B‖)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rcases n with _ | n
    · simp only [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' B (Nat.succ_pos n)
  have h_norm_R : ‖(t * lam ^ 2) • res.R lam‖ ≤ t * lam := by
    have heq : (t * lam ^ 2) • res.R lam = (t * lam) • (lam • res.R lam) := by
      rw [smul_smul]; congr 1; ring
    rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg ht hlam.le)]
    calc (t * lam) * ‖lam • res.R lam‖ ≤ (t * lam) * 1 :=
          mul_le_mul_of_nonneg_left (res.bound lam hlam) (mul_nonneg ht hlam.le)
      _ = t * lam := mul_one _
  calc Real.exp (-(t * lam)) * ‖NormedSpace.exp ((t * lam ^ 2) • res.R lam)‖
      ≤ Real.exp (-(t * lam)) * Real.exp ‖(t * lam ^ 2) • res.R lam‖ :=
        mul_le_mul_of_nonneg_left h_exp_R (Real.exp_pos _).le
    _ ≤ Real.exp (-(t * lam)) * Real.exp (t * lam) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_norm_R) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Strong convergence `λ • R(λ) x → x` as `λ → ∞` for all `x : E`. -/
theorem tendsto_smul_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Submodule ℝ E} (hD_dense : Dense (D : Set E)) {A : D →ₗ[ℝ] E}
    (res : HilleYosidaResolvent D A) (x : E) :
    Tendsto (fun lam : ℝ => lam • res.R lam x) atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, huD, hux⟩ := Metric.mem_closure_iff.mp (hD_dense x) (ε / 3) (by positivity)
  have h_ux_norm : ‖x - u‖ < ε / 3 := by simpa [dist_eq_norm] using hux
  let uD : D := ⟨u, huD⟩
  obtain ⟨L, hL⟩ := exists_nat_gt (3 * ‖A uD‖ / ε + 1)
  refine ⟨max (L : ℝ) 1, fun lam hlam => ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_right (L : ℝ) (1 : ℝ)).trans hlam)
  have h_u_eq : lam • res.R lam u - u = res.R lam (A uD) := by
    have h1 := res.left_inv lam hlam_pos uD
    rw [map_sub, map_smul] at h1
    change lam • res.R lam u - res.R lam (A uD) = u at h1
    conv_lhs => rhs; rw [← h1]
    abel
  have h_norm_R : ‖res.R lam‖ ≤ 1 / lam := by
    have h1 := res.bound lam hlam_pos
    rw [norm_smul, Real.norm_of_nonneg hlam_pos.le] at h1
    exact (le_div_iff₀' hlam_pos).mpr h1
  have h_u_bound : ‖lam • res.R lam u - u‖ ≤ ε / 3 := by
    rw [h_u_eq]
    calc ‖res.R lam (A uD)‖ ≤ ‖res.R lam‖ * ‖A uD‖ := (res.R lam).le_opNorm _
      _ ≤ (1 / lam) * ‖A uD‖ := mul_le_mul_of_nonneg_right h_norm_R (norm_nonneg _)
      _ ≤ ε / 3 := by
          have hL_le : (L : ℝ) ≤ lam := (le_max_left (L : ℝ) 1).trans hlam
          have h1 : 3 * ‖A uD‖ / ε < lam := by linarith
          rw [one_div, inv_mul_le_iff₀ hlam_pos]
          have h2 : 3 * ‖A uD‖ < lam * ε := (div_lt_iff₀ hε).mp h1
          linarith
  have h_diff_bound : ‖lam • res.R lam (x - u)‖ ≤ ε / 3 := by
    have heq : lam • res.R lam (x - u) = (lam • res.R lam) (x - u) := rfl
    rw [heq]
    calc ‖(lam • res.R lam) (x - u)‖ ≤ ‖lam • res.R lam‖ * ‖x - u‖ := (lam • res.R lam).le_opNorm _
      _ ≤ 1 * (ε / 3) := mul_le_mul (res.bound lam hlam_pos) h_ux_norm.le (norm_nonneg _) zero_le_one
      _ = ε / 3 := one_mul _
  rw [dist_eq_norm]
  have h_decomp : lam • res.R lam x - x =
      lam • res.R lam (x - u) + (lam • res.R lam u - u) - (x - u) := by
    rw [map_sub, smul_sub]
    abel
  rw [h_decomp]
  calc ‖lam • res.R lam (x - u) + (lam • res.R lam u - u) - (x - u)‖
      ≤ ‖lam • res.R lam (x - u) + (lam • res.R lam u - u)‖ + ‖x - u‖ := norm_sub_le _ _
    _ ≤ ‖lam • res.R lam (x - u)‖ + ‖lam • res.R lam u - u‖ + ‖x - u‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Pointwise convergence of the Yosida approximations `A_λ x → A x` on `D`. -/
theorem tendsto_yosidaApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Submodule ℝ E} (hD_dense : Dense (D : Set E)) {A : D →ₗ[ℝ] E}
    (res : HilleYosidaResolvent D A) (x : D) :
    Tendsto (fun lam : ℝ => yosidaApprox res lam x.1) atTop (nhds (A x)) := by
  have h_eq : ∀ lam > 0, yosidaApprox res lam x.1 = lam • res.R lam (A x) := by
    intro lam hlam
    dsimp only [yosidaApprox]
    change lam • (lam • res.R lam x.1 - x.1) = lam • res.R lam (A x)
    have h1 := res.left_inv lam hlam x
    rw [map_sub, map_smul] at h1
    change lam • res.R lam x.1 - res.R lam (A x) = x.1 at h1
    have h2 : lam • res.R lam x.1 - x.1 = res.R lam (A x) := by
      conv_lhs => rhs; rw [← h1]
      abel
    rw [h2]
  exact (tendsto_smul_resolvent hD_dense res (A x)).congr'
    (eventually_atTop.mpr ⟨1, fun lam hlam => (h_eq lam (lt_of_lt_of_le zero_lt_one hlam)).symm⟩)

theorem yosida_exp_sub_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : Submodule ℝ E} {A : D →ₗ[ℝ] E} (res : HilleYosidaResolvent D A)
    {lam μ t : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (ht : 0 ≤ t) (x : E) :
    ‖NormedSpace.exp (t • yosidaApprox res lam) x -
      NormedSpace.exp (t • yosidaApprox res μ) x‖ ≤
      t * ‖yosidaApprox res lam x - yosidaApprox res μ x‖ := by
  let Alam := yosidaApprox res lam
  let Aμ := yosidaApprox res μ
  let φ : ℝ → E →L[ℝ] E := fun s =>
    NormedSpace.exp (s • Alam) * NormedSpace.exp ((t - s) • Aμ)
  have h_deriv : ∀ s : ℝ, HasDerivAt φ
      (NormedSpace.exp (s • Alam) * NormedSpace.exp ((t - s) • Aμ) * (Alam - Aμ)) s := by
    intro s
    have h1 : HasDerivAt (fun u => NormedSpace.exp (u • Alam))
        (NormedSpace.exp (s • Alam) * Alam) s :=
      hasDerivAt_exp_smul_const Alam s
    have h2 : HasDerivAt (fun u => NormedSpace.exp ((t - u) • Aμ))
        (NormedSpace.exp ((t - s) • Aμ) * (-Aμ)) s := by
      have h_lin : HasDerivAt (fun u : ℝ => t - u) (-1) s :=
        (hasDerivAt_id s).const_sub t
      have h_exp := (hasDerivAt_exp_smul_const Aμ (t - s)).scomp s h_lin
      convert h_exp using 1
      · rfl
      · rw [neg_smul, one_smul, mul_neg]
    have h_prod := h1.mul h2
    have hcomm1 : Commute Alam (NormedSpace.exp ((t - s) • Aμ)) := by
      have hc : Commute Alam Aμ := yosidaApprox_commute res hlam hμ
      exact (Commute.smul_right hc (t - s)).exp_right
    convert h_prod using 1
    calc NormedSpace.exp (s • Alam) * NormedSpace.exp ((t - s) • Aμ) * (Alam - Aμ)
        = NormedSpace.exp (s • Alam) * (NormedSpace.exp ((t - s) • Aμ) * Alam) -
          NormedSpace.exp (s • Alam) * (NormedSpace.exp ((t - s) • Aμ) * Aμ) := by
            rw [mul_sub, mul_assoc, mul_assoc]
      _ = NormedSpace.exp (s • Alam) * (Alam * NormedSpace.exp ((t - s) • Aμ)) -
          NormedSpace.exp (s • Alam) * (NormedSpace.exp ((t - s) • Aμ) * Aμ) := by
            rw [hcomm1.eq]
      _ = NormedSpace.exp (s • Alam) * Alam * NormedSpace.exp ((t - s) • Aμ) +
          NormedSpace.exp (s • Alam) * (NormedSpace.exp ((t - s) • Aμ) * (-Aμ)) := by
            rw [mul_neg, mul_neg, sub_eq_add_neg, mul_assoc]
  have h_deriv_x : ∀ s : ℝ, HasDerivAt (fun u => φ u x)
      ((NormedSpace.exp (s • Alam) * NormedSpace.exp ((t - s) • Aμ)) ((Alam - Aμ) x)) s := fun s =>
    (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt s (h_deriv s)
  have h_cont : Continuous (fun s =>
      (NormedSpace.exp (s • Alam) * NormedSpace.exp ((t - s) • Aμ)) ((Alam - Aμ) x)) := by
    have hc1 : Continuous (fun s : ℝ => NormedSpace.exp (s • Alam)) :=
      (differentiable_exp_smul_const ℝ Alam).continuous
    have hc2 : Continuous (fun s : ℝ => NormedSpace.exp ((t - s) • Aμ)) :=
      (differentiable_exp_smul_const ℝ Aμ).continuous.comp (continuous_const.sub continuous_id)
    exact ((hc1.mul hc2).clm_apply continuous_const)
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => h_deriv_x s) (h_cont.intervalIntegrable 0 t)
  have h_end : φ t x - φ 0 x =
      NormedSpace.exp (t • Alam) x - NormedSpace.exp (t • Aμ) x := by
    simp [φ, NormedSpace.exp_zero]
  rw [← h_end, ← h_ftc]
  have h_bound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖(NormedSpace.exp (s • Alam) * NormedSpace.exp ((t - s) • Aμ)) ((Alam - Aμ) x)‖ ≤
        ‖(Alam - Aμ) x‖ := by
    intro s hs
    have h1 := norm_exp_yosidaApprox_le_one res hlam hs.1
    have h2 := norm_exp_yosidaApprox_le_one res hμ (sub_nonneg.mpr hs.2)
    calc ‖(NormedSpace.exp (s • Alam) * NormedSpace.exp ((t - s) • Aμ)) ((Alam - Aμ) x)‖
        ≤ ‖NormedSpace.exp (s • Alam) * NormedSpace.exp ((t - s) • Aμ)‖ * ‖(Alam - Aμ) x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖NormedSpace.exp (s • Alam)‖ * ‖NormedSpace.exp ((t - s) • Aμ)‖) * ‖(Alam - Aμ) x‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * ‖(Alam - Aμ) x‖ := by
          gcongr
      _ = ‖(Alam - Aμ) x‖ := by ring
  calc ‖∫ s in (0 : ℝ)..t, (NormedSpace.exp (s • Alam) * NormedSpace.exp ((t - s) • Aμ)) ((Alam - Aμ) x)‖
      ≤ ∫ s in (0 : ℝ)..t, ‖(NormedSpace.exp (s • Alam) * NormedSpace.exp ((t - s) • Aμ)) ((Alam - Aμ) x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ _s in (0 : ℝ)..t, ‖(Alam - Aμ) x‖ :=
        intervalIntegral.integral_mono_on ht (h_cont.norm.intervalIntegrable 0 t) intervalIntegrable_const
          h_bound
    _ = t * ‖(Alam - Aμ) x‖ := by simp [sub_zero]

/-- Uniform Cauchy property of `t ↦ exp (t • A_λ) x` on `[0, T]` as `λ → ∞`. -/
theorem yosida_exp_uniform_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : Submodule ℝ E} (hD_dense : Dense (D : Set E)) {A : D →ₗ[ℝ] E}
    (res : HilleYosidaResolvent D A) {T : ℝ} (hT : 0 ≤ T) (x : E) :
    ∀ ε > 0, ∃ L > 0, ∀ lam ≥ L, ∀ μ ≥ L, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖NormedSpace.exp (t • yosidaApprox res lam) x -
        NormedSpace.exp (t • yosidaApprox res μ) x‖ ≤ ε := by
  intro ε hε
  obtain ⟨u, huD, hux⟩ := Metric.mem_closure_iff.mp (hD_dense x) (ε / 4) (by positivity)
  have h_ux_norm : ‖x - u‖ < ε / 4 := by simpa [dist_eq_norm] using hux
  let uD : D := ⟨u, huD⟩
  have hcauchy : CauchySeq (fun lam : ℝ => yosidaApprox res lam u) :=
    (tendsto_yosidaApprox hD_dense res uD).cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨L₀, hL₀⟩ := hcauchy (ε / (2 * (T + 1))) (by positivity)
  refine ⟨max L₀ 1, by positivity, fun lam hlam μ hμ t ht => ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_right L₀ 1).trans hlam)
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one ((le_max_right L₀ 1).trans hμ)
  have h_u_diff : ‖yosidaApprox res lam u - yosidaApprox res μ u‖ < ε / (2 * (T + 1)) := by
    simpa [dist_eq_norm] using hL₀ lam ((le_max_left L₀ 1).trans hlam) μ ((le_max_left L₀ 1).trans hμ)
  have h_exp_u : ‖NormedSpace.exp (t • yosidaApprox res lam) u -
      NormedSpace.exp (t • yosidaApprox res μ) u‖ ≤ ε / 2 := by
    calc ‖NormedSpace.exp (t • yosidaApprox res lam) u -
          NormedSpace.exp (t • yosidaApprox res μ) u‖
        ≤ t * ‖yosidaApprox res lam u - yosidaApprox res μ u‖ :=
          yosida_exp_sub_bound res hlam_pos hμ_pos ht.1 u
      _ ≤ T * (ε / (2 * (T + 1))) :=
          mul_le_mul ht.2 h_u_diff.le (norm_nonneg _) hT
      _ ≤ (T + 1) * (ε / (2 * (T + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by
          have hT1 : T + 1 ≠ 0 := by linarith
          field_simp [hT1]
  have h_x_lam : ‖NormedSpace.exp (t • yosidaApprox res lam) (x - u)‖ ≤ ε / 4 :=
    calc ‖NormedSpace.exp (t • yosidaApprox res lam) (x - u)‖
        ≤ ‖NormedSpace.exp (t • yosidaApprox res lam)‖ * ‖x - u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (ε / 4) := mul_le_mul (norm_exp_yosidaApprox_le_one res hlam_pos ht.1)
          h_ux_norm.le (norm_nonneg _) zero_le_one
      _ = ε / 4 := one_mul _
  have h_x_μ : ‖NormedSpace.exp (t • yosidaApprox res μ) (x - u)‖ ≤ ε / 4 :=
    calc ‖NormedSpace.exp (t • yosidaApprox res μ) (x - u)‖
        ≤ ‖NormedSpace.exp (t • yosidaApprox res μ)‖ * ‖x - u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (ε / 4) := mul_le_mul (norm_exp_yosidaApprox_le_one res hμ_pos ht.1)
          h_ux_norm.le (norm_nonneg _) zero_le_one
      _ = ε / 4 := one_mul _
  have h_decomp : NormedSpace.exp (t • yosidaApprox res lam) x -
      NormedSpace.exp (t • yosidaApprox res μ) x =
      NormedSpace.exp (t • yosidaApprox res lam) (x - u) +
      (NormedSpace.exp (t • yosidaApprox res lam) u - NormedSpace.exp (t • yosidaApprox res μ) u) -
      NormedSpace.exp (t • yosidaApprox res μ) (x - u) := by
    rw [map_sub, map_sub]
    abel
  rw [h_decomp]
  calc ‖NormedSpace.exp (t • yosidaApprox res lam) (x - u) +
        (NormedSpace.exp (t • yosidaApprox res lam) u - NormedSpace.exp (t • yosidaApprox res μ) u) -
        NormedSpace.exp (t • yosidaApprox res μ) (x - u)‖
      ≤ ‖NormedSpace.exp (t • yosidaApprox res lam) (x - u) +
          (NormedSpace.exp (t • yosidaApprox res lam) u - NormedSpace.exp (t • yosidaApprox res μ) u)‖ +
          ‖NormedSpace.exp (t • yosidaApprox res μ) (x - u)‖ := norm_sub_le _ _
    _ ≤ (‖NormedSpace.exp (t • yosidaApprox res lam) (x - u)‖ +
          ‖NormedSpace.exp (t • yosidaApprox res lam) u - NormedSpace.exp (t • yosidaApprox res μ) u‖) +
          ‖NormedSpace.exp (t • yosidaApprox res μ) (x - u)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ε / 4 + ε / 2 + ε / 4 := by gcongr
    _ = ε := by ring

/-- **Hille-Yosida theorem (generation direction)**: if `A : D →ₗ[ℝ] E` is a densely defined
linear operator on a real Banach space `E` whose resolvent `R(λ) = (λ I - A)⁻¹` exists for all
`λ > 0` with `‖λ • R(λ)‖ ≤ 1`, then `A` is the infinitesimal generator of a `C₀`-contraction
semigroup `T : ContractionSemigroup E`:
1. For every `x : D`, `t⁻¹ • (T.op t x.1 - x.1) → A x` as `t → 0⁺`.
2. Conversely, if `t⁻¹ • (T.op t x - x) → y` as `t → 0⁺`, then `x ∈ D` and `A ⟨x, _⟩ = y`. -/
theorem hille_yosida_semigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : Submodule ℝ E} (hD_dense : Dense (D : Set E)) (A : D →ₗ[ℝ] E)
    (res : HilleYosidaResolvent D A) :
    ∃ T : ContractionSemigroup E,
      (∀ x : D, Tendsto (fun t : ℝ => t⁻¹ • (T.op t x.1 - x.1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x))) ∧
      (∀ x y : E, Tendsto (fun t : ℝ => t⁻¹ • (T.op t x - x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds y) →
        ∃ hx : x ∈ D, A ⟨x, hx⟩ = y) := by
  have h_cauchy : ∀ (t : ℝ), 0 ≤ t → ∀ (x : E),
      CauchySeq (fun n : ℕ => NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x) := by
    intro t ht x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨L, _, hL⟩ := yosida_exp_uniform_cauchy hD_dense res ht x (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt L
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm' : L ≤ (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    have hn' : L ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hbound := hL ((m : ℝ) + 1) hm' ((n : ℝ) + 1) hn' t ⟨le_refl 0 |>.trans ht, le_refl t⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hbound (by linarith)
  choose T₀ hT₀ using fun (t : ℝ) (ht : 0 ≤ t) (x : E) =>
    cauchySeq_tendsto_of_complete (h_cauchy t ht x)
  have h_norm_T₀ : ∀ (t : ℝ) (ht : 0 ≤ t) (x : E), ‖T₀ t ht x‖ ≤ ‖x‖ := by
    intro t ht x
    refine le_of_tendsto (hT₀ t ht x).norm ?_
    refine Filter.Eventually.of_forall fun n => ?_
    calc ‖NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x‖
        ≤ ‖NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1))‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right (norm_exp_yosidaApprox_le_one res (by positivity) ht)
            (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have h_add_T₀ : ∀ (t : ℝ) (ht : 0 ≤ t) (x y : E), T₀ t ht (x + y) = T₀ t ht x + T₀ t ht y := by
    intro t ht x y
    have h1 := hT₀ t ht (x + y)
    have h2 := ((hT₀ t ht x).add (hT₀ t ht y)).congr (fun n => by
      rw [← map_add])
    exact tendsto_nhds_unique h1 h2
  have h_smul_T₀ : ∀ (t : ℝ) (ht : 0 ≤ t) (c : ℝ) (x : E), T₀ t ht (c • x) = c • T₀ t ht x := by
    intro t ht c x
    have h1 := hT₀ t ht (c • x)
    have h2 := ((hT₀ t ht x).const_smul c).congr (fun n => by
      rw [← map_smul])
    exact tendsto_nhds_unique h1 h2
  let Top : ℝ → E →L[ℝ] E := fun t =>
    if ht : 0 ≤ t then
      LinearMap.mkContinuous
        { toFun := T₀ t ht
          map_add' := h_add_T₀ t ht
          map_smul' := h_smul_T₀ t ht }
        1
        (fun x => (one_mul ‖x‖).symm ▸ h_norm_T₀ t ht x)
    else ContinuousLinearMap.id ℝ E
  have hTop_tendsto : ∀ (t : ℝ), 0 ≤ t → ∀ (x : E),
      Tendsto (fun n : ℕ => NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x)
        atTop (nhds (Top t x)) := by
    intro t ht x
    simpa only [Top, ht, dite_true, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      using hT₀ t ht x
  have hTop_zero : Top 0 = ContinuousLinearMap.id ℝ E := by
    ext x
    have h1 := hTop_tendsto 0 (le_refl 0) x
    have h2 : Tendsto (fun _n : ℕ => x) atTop (nhds x) := tendsto_const_nhds
    have h2' : Tendsto (fun n : ℕ => NormedSpace.exp ((0 : ℝ) • yosidaApprox res ((n : ℝ) + 1)) x)
        atTop (nhds x) := by
      simp [zero_smul, NormedSpace.exp_zero]
    exact tendsto_nhds_unique h1 h2'
  have hTop_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Top (s + t) = Top s ∘L Top t := by
    intro s t hs ht
    ext x
    have h_st := hTop_tendsto (s + t) (add_nonneg hs ht) x
    have h_lim : Tendsto (fun n : ℕ =>
        NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1))
          (NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x))
        atTop (nhds (Top s (Top t x))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hTop_tendsto t ht x) (ε / 3) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hTop_tendsto s hs (Top t x)) (ε / 3)
        (by positivity)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hn1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
      have hn2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
      rw [dist_eq_norm] at hn1 hn2 ⊢
      have h_tri : NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1))
            (NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x) - Top s (Top t x) =
          NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1))
            (NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x - Top t x) +
          (NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1)) (Top t x) - Top s (Top t x)) := by
        rw [map_sub]; abel
      rw [h_tri]
      calc ‖NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1))
              (NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x - Top t x) +
            (NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1)) (Top t x) - Top s (Top t x))‖
          ≤ ‖NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1))
              (NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x - Top t x)‖ +
            ‖NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1)) (Top t x) - Top s (Top t x)‖ :=
            norm_add_le _ _
        _ ≤ ‖NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1))‖ *
              ‖NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x - Top t x‖ +
            ‖NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1)) (Top t x) - Top s (Top t x)‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (ε / 3) + ε / 3 := by
            gcongr
            exact norm_exp_yosidaApprox_le_one res (by positivity) hs
        _ < ε := by linarith
    have h_eq : ∀ n : ℕ,
        NormedSpace.exp ((s + t) • yosidaApprox res ((n : ℝ) + 1)) x =
        NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1))
          (NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x) := by
      intro n
      have hcomm : Commute (s • yosidaApprox res ((n : ℝ) + 1))
          (t • yosidaApprox res ((n : ℝ) + 1)) := by
        rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s t]
      rw [add_smul, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)]
      rfl
    exact tendsto_nhds_unique h_st (h_lim.congr (fun n => (h_eq n).symm))
  have hTop_norm : ∀ t : ℝ, 0 ≤ t → ‖Top t‖ ≤ 1 := by
    intro t ht
    simp only [Top, ht, dite_true]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hTop_cont : ∀ x : E, ContinuousOn (fun t : ℝ => Top t x) (Set.Ici 0) := by
    intro x
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨L, _, hL⟩ := yosida_exp_uniform_cauchy hD_dense res (by linarith [ht.out] : 0 ≤ t + 1)
      x (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt L
    have hN' : L ≤ (N : ℝ) + 1 := by linarith
    have h_exp_cont : ContinuousAt (fun s : ℝ =>
        NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1)) x) t := by
      have hc : Continuous (fun s : ℝ => NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1))) :=
        (differentiable_exp_smul_const ℝ (yosidaApprox res ((N : ℝ) + 1))).continuous
      exact (hc.clm_apply continuous_const).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h_exp_cont (ε / 3) (by positivity)
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun s hs hst => ?_⟩
    have hst_δ : dist s t < δ := lt_of_lt_of_le hst (min_le_left _ _)
    have hst_1 : dist s t < 1 := lt_of_lt_of_le hst (min_le_right _ _)
    have hs_le : s ≤ t + 1 := by
      rw [Real.dist_eq, abs_lt] at hst_1
      linarith
    have h_unif : ∀ u ∈ Set.Icc (0 : ℝ) (t + 1),
        ‖Top u x - NormedSpace.exp (u • yosidaApprox res ((N : ℝ) + 1)) x‖ ≤ ε / 3 := by
      intro u hu
      have hu_lim : Tendsto (fun m : ℕ =>
          NormedSpace.exp (u • yosidaApprox res ((m : ℝ) + 1)) x -
            NormedSpace.exp (u • yosidaApprox res ((N : ℝ) + 1)) x)
          atTop (nhds (Top u x - NormedSpace.exp (u • yosidaApprox res ((N : ℝ) + 1)) x)) :=
        (hTop_tendsto u hu.1 x).sub tendsto_const_nhds
      refine le_of_tendsto hu_lim.norm ?_
      rw [Filter.eventually_atTop]
      obtain ⟨M, hM⟩ := exists_nat_gt L
      refine ⟨M, fun m hm => ?_⟩
      have hm' : L ≤ (m : ℝ) + 1 := by
        have : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
        linarith
      exact hL ((m : ℝ) + 1) hm' ((N : ℝ) + 1) hN' u hu
    have h1 := h_unif s ⟨hs, hs_le⟩
    have h2 := h_unif t ⟨ht, by linarith⟩
    have h3 : ‖NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1)) x -
        NormedSpace.exp (t • yosidaApprox res ((N : ℝ) + 1)) x‖ < ε / 3 := by
      simpa [dist_eq_norm] using hδ hst_δ
    rw [dist_eq_norm]
    have h_tri : Top s x - Top t x =
        (Top s x - NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1)) x) +
        (NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1)) x -
          NormedSpace.exp (t • yosidaApprox res ((N : ℝ) + 1)) x) -
        (Top t x - NormedSpace.exp (t • yosidaApprox res ((N : ℝ) + 1)) x) := by abel
    rw [h_tri]
    calc ‖(Top s x - NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1)) x) +
          (NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1)) x -
            NormedSpace.exp (t • yosidaApprox res ((N : ℝ) + 1)) x) -
          (Top t x - NormedSpace.exp (t • yosidaApprox res ((N : ℝ) + 1)) x)‖
        ≤ ‖(Top s x - NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1)) x) +
            (NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1)) x -
              NormedSpace.exp (t • yosidaApprox res ((N : ℝ) + 1)) x)‖ +
          ‖Top t x - NormedSpace.exp (t • yosidaApprox res ((N : ℝ) + 1)) x‖ := norm_sub_le _ _
      _ ≤ (‖Top s x - NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1)) x‖ +
            ‖NormedSpace.exp (s • yosidaApprox res ((N : ℝ) + 1)) x -
              NormedSpace.exp (t • yosidaApprox res ((N : ℝ) + 1)) x‖) +
          ‖Top t x - NormedSpace.exp (t • yosidaApprox res ((N : ℝ) + 1)) x‖ := by
          gcongr; exact norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  let T : ContractionSemigroup E :=
    { op := Top
      zero_eq := hTop_zero
      add_eq := hTop_add
      contraction := hTop_norm
      strongly_continuous := hTop_cont }
  have h_gen_fwd : ∀ x : D, Tendsto (fun t : ℝ => t⁻¹ • (T.op t x.1 - x.1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x)) := by
    intro x
    have h_int : ∀ t : ℝ, 0 ≤ t → T.op t x.1 - x.1 = ∫ s in (0 : ℝ)..t, T.op s (A x) := by
      intro t ht
      have h_int_n : ∀ n : ℕ,
          NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x.1 - x.1 =
          ∫ s in (0 : ℝ)..t,
            NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1))
              (yosidaApprox res ((n : ℝ) + 1) x.1) := by
        intro n
        let An := yosidaApprox res ((n : ℝ) + 1)
        have h_deriv : ∀ s : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • An) x.1)
            (NormedSpace.exp (s • An) (An x.1)) s := fun s =>
          (ContinuousLinearMap.apply ℝ E x.1).hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_exp_smul_const An s)
        have h_cont_n : Continuous (fun s : ℝ => NormedSpace.exp (s • An) (An x.1)) :=
          ((differentiable_exp_smul_const ℝ An).continuous.clm_apply continuous_const)
        have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => h_deriv s) (h_cont_n.intervalIntegrable 0 t)
        simpa [zero_smul, NormedSpace.exp_zero] using h_ftc.symm
      have h_lhs : Tendsto (fun n : ℕ =>
          NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) x.1 - x.1)
          atTop (nhds (T.op t x.1 - x.1)) :=
        (hTop_tendsto t ht x.1).sub tendsto_const_nhds
      have h_rhs : Tendsto (fun n : ℕ =>
          ∫ s in (0 : ℝ)..t,
            NormedSpace.exp (s • yosidaApprox res ((n : ℝ) + 1))
              (yosidaApprox res ((n : ℝ) + 1) x.1))
          atTop (nhds (∫ s in (0 : ℝ)..t, T.op s (A x))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have h_unif_y := tendsto_yosidaApprox hD_dense res x
        have h_nat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (h_unif_y.comp h_nat)
          (ε / (2 * (t + 1))) (by positivity)
        have h_unif_exp := yosida_exp_uniform_cauchy hD_dense res ht (A x)
          (ε / (2 * (t + 1))) (by positivity)
        obtain ⟨L, _, hL⟩ := h_unif_exp
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt L
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        rw [dist_eq_norm]
        let An := yosidaApprox res ((n : ℝ) + 1)
        have h_c1 : Continuous (fun s : ℝ => NormedSpace.exp (s • An) (An x.1)) :=
          ((differentiable_exp_smul_const ℝ An).continuous.clm_apply continuous_const)
        have h_c2 : ContinuousOn (fun s : ℝ => T.op s (A x)) (Set.Icc 0 t) :=
          (T.strongly_continuous (A x)).mono (fun _ hs => hs.1)
        rw [← intervalIntegral.integral_sub (h_c1.intervalIntegrable 0 t)
          (h_c2.intervalIntegrable_of_Icc ht)]
        have h_pt : ∀ s ∈ Set.Icc (0 : ℝ) t,
            ‖NormedSpace.exp (s • An) (An x.1) - T.op s (A x)‖ ≤ ε / (t + 1) := by
          intro s hs
          have h1 : ‖NormedSpace.exp (s • An) (An x.1 - A x)‖ < ε / (2 * (t + 1)) := by
            have hn1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
            rw [dist_eq_norm] at hn1
            calc ‖NormedSpace.exp (s • An) (An x.1 - A x)‖
                ≤ ‖NormedSpace.exp (s • An)‖ * ‖An x.1 - A x‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * ‖An x.1 - A x‖ :=
                  mul_le_mul_of_nonneg_right (norm_exp_yosidaApprox_le_one res (by positivity) hs.1)
                    (norm_nonneg _)
              _ < 1 * (ε / (2 * (t + 1))) := mul_lt_mul_of_pos_left hn1 zero_lt_one
              _ = ε / (2 * (t + 1)) := one_mul _
          have h2 : ‖NormedSpace.exp (s • An) (A x) - T.op s (A x)‖ ≤ ε / (2 * (t + 1)) := by
            have h_lim : Tendsto (fun m : ℕ =>
                NormedSpace.exp (s • An) (A x) -
                  NormedSpace.exp (s • yosidaApprox res ((m : ℝ) + 1)) (A x))
                atTop (nhds (NormedSpace.exp (s • An) (A x) - T.op s (A x))) :=
              tendsto_const_nhds.sub (hTop_tendsto s hs.1 (A x))
            refine le_of_tendsto h_lim.norm ?_
            rw [Filter.eventually_atTop]
            refine ⟨N₂, fun m hm => ?_⟩
            have hn' : L ≤ (n : ℝ) + 1 := by
              have : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right N₁ N₂) hn)
              linarith
            have hm' : L ≤ (m : ℝ) + 1 := by
              have : (N₂ : ℝ) ≤ m := Nat.cast_le.mpr hm
              linarith
            exact hL ((n : ℝ) + 1) hn' ((m : ℝ) + 1) hm' s hs
          have h_eq : NormedSpace.exp (s • An) (An x.1) - T.op s (A x) =
              NormedSpace.exp (s • An) (An x.1 - A x) +
              (NormedSpace.exp (s • An) (A x) - T.op s (A x)) := by
            rw [map_sub]; abel
          rw [h_eq]
          calc ‖NormedSpace.exp (s • An) (An x.1 - A x) +
                (NormedSpace.exp (s • An) (A x) - T.op s (A x))‖
              ≤ ‖NormedSpace.exp (s • An) (An x.1 - A x)‖ +
                ‖NormedSpace.exp (s • An) (A x) - T.op s (A x)‖ := norm_add_le _ _
            _ ≤ ε / (2 * (t + 1)) + ε / (2 * (t + 1)) := add_le_add h1.le h2
            _ = ε / (t + 1) := by field_simp; ring
        calc ‖∫ s in (0 : ℝ)..t, (NormedSpace.exp (s • An) (An x.1) - T.op s (A x))‖
            ≤ ∫ s in (0 : ℝ)..t, ‖NormedSpace.exp (s • An) (An x.1) - T.op s (A x)‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht
          _ ≤ ∫ _s in (0 : ℝ)..t, ε / (t + 1) :=
              intervalIntegral.integral_mono_on ht
                ((h_c1.continuousOn.sub h_c2).norm.intervalIntegrable_of_Icc ht)
                intervalIntegrable_const h_pt
          _ = t * (ε / (t + 1)) := by simp [sub_zero, mul_div_assoc]
          _ < ε := by
              have ht1 : 0 < t + 1 := by linarith
              calc t * (ε / (t + 1)) < (t + 1) * (ε / (t + 1)) := by gcongr; linarith
                _ = ε := mul_div_cancel₀ ε ht1.ne'
      exact tendsto_nhds_unique h_lhs (h_rhs.congr (fun n => (h_int_n n).symm))
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have h_sc := Metric.continuousWithinAt_iff.mp
      (T.strongly_continuous (A x) 0 (Set.mem_Ici.mpr (le_refl 0))) (ε / 2) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := h_sc
    refine ⟨δ, hδ_pos, fun t ht_pos ht_dist => ?_⟩
    have ht_nn : 0 ≤ t := ht_pos.out.le
    rw [dist_eq_norm, h_int t ht_nn]
    have h_sub : t⁻¹ • (∫ s in (0 : ℝ)..t, T.op s (A x)) - A x =
        t⁻¹ • ∫ s in (0 : ℝ)..t, (T.op s (A x) - A x) := by
      have h_c : ContinuousOn (fun s : ℝ => T.op s (A x)) (Set.Icc 0 t) :=
        (T.strongly_continuous (A x)).mono Set.Icc_subset_Ici_self
      rw [intervalIntegral.integral_sub (h_c.intervalIntegrable_of_Icc ht_nn)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_sub,
        smul_smul, inv_mul_cancel₀ ht_pos.out.ne', one_smul]
    rw [h_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_nn)]
    have h_c_diff : ContinuousOn (fun s : ℝ => T.op s (A x) - A x) (Set.Icc 0 t) :=
      ((T.strongly_continuous (A x)).mono Set.Icc_subset_Ici_self).sub continuousOn_const
    have h_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖T.op s (A x) - A x‖ ≤ ε / 2 := by
      intro s hs
      have h_dist_s : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        have ht_d : t < δ := by
          simpa [Real.dist_eq, sub_zero, abs_of_nonneg ht_nn] using ht_dist
        exact lt_of_le_of_lt hs.2 ht_d
      have h_s := hδ hs.1 h_dist_s
      rw [T.zero_eq, ContinuousLinearMap.id_apply, dist_eq_norm] at h_s
      exact h_s.le
    calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, (T.op s (A x) - A x)‖
        ≤ t⁻¹ * ∫ s in (0 : ℝ)..t, ‖T.op s (A x) - A x‖ :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht_nn)
            (inv_nonneg.mpr ht_nn)
      _ ≤ t⁻¹ * ∫ _s in (0 : ℝ)..t, (ε / 2) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on ht_nn (h_c_diff.norm.intervalIntegrable_of_Icc ht_nn)
              intervalIntegrable_const h_bound)
            (inv_nonneg.mpr ht_nn)
      _ = t⁻¹ * (t * (ε / 2)) := by simp [sub_zero, mul_div_assoc]
      _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ ht_pos.out.ne', one_mul]
      _ < ε := by linarith
  refine ⟨T, h_gen_fwd, ?_⟩
  · intro x y hy
    have h_comm_R1 : ∀ t : ℝ, 0 ≤ t → res.R 1 ∘L T.op t = T.op t ∘L res.R 1 := by
      intro t ht
      ext z
      have h1 := (res.R 1).continuous.continuousAt.tendsto.comp (hTop_tendsto t ht z)
      have h2 := hTop_tendsto t ht (res.R 1 z)
      have h_eq : ∀ n : ℕ,
          res.R 1 (NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) z) =
          NormedSpace.exp (t • yosidaApprox res ((n : ℝ) + 1)) (res.R 1 z) := by
        intro n
        have hc : Commute (res.R 1) (t • yosidaApprox res ((n : ℝ) + 1)) := by
          have hc0 : Commute (res.R 1) (yosidaApprox res ((n : ℝ) + 1)) := by
            have hrr := resolvent_commute res zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)
            rw [Commute, SemiconjBy]
            ext w
            change res.R 1 (((n : ℝ) + 1) • (((n : ℝ) + 1) • res.R ((n : ℝ) + 1) w - w)) =
              ((n : ℝ) + 1) • (((n : ℝ) + 1) • res.R ((n : ℝ) + 1) (res.R 1 w) - res.R 1 w)
            have hw : res.R 1 (res.R ((n : ℝ) + 1) w) = res.R ((n : ℝ) + 1) (res.R 1 w) :=
              congrFun (congrArg DFunLike.coe hrr) w
            simp only [map_smul, map_sub, hw]
          exact hc0.smul_right t
        let B := t • yosidaApprox res ((n : ℝ) + 1)
        have h_sum : Summable (fun k : ℕ => (Nat.factorial k : ℝ)⁻¹ • B ^ k) :=
          NormedSpace.expSeries_summable' (𝕂 := ℝ) B
        have h_sum_z : Summable (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹ • B ^ k) z) :=
          (ContinuousLinearMap.apply ℝ E z).summable h_sum
        have h_app_z : (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • B ^ k) z =
            ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹ • B ^ k) z :=
          (ContinuousLinearMap.apply ℝ E z).map_tsum h_sum
        have h_app_Rz : (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • B ^ k) (res.R 1 z) =
            ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹ • B ^ k) (res.R 1 z) :=
          (ContinuousLinearMap.apply ℝ E (res.R 1 z)).map_tsum h_sum
        rw [NormedSpace.exp_eq_tsum ℝ, h_app_z, h_app_Rz, (res.R 1).map_tsum h_sum_z]
        congr 1
        ext k
        change res.R 1 ((Nat.factorial k : ℝ)⁻¹ • (B ^ k) z) =
          (Nat.factorial k : ℝ)⁻¹ • (B ^ k) (res.R 1 z)
        rw [map_smul]
        congr 1
        exact congrFun (congrArg DFunLike.coe (hc.pow_right k).eq) z
      exact tendsto_nhds_unique h1 (h2.congr (fun n => (h_eq n).symm))
    let uD : D := ⟨res.R 1 x, res.range_mem 1 zero_lt_one x⟩
    have h_uD_deriv : Tendsto (fun t : ℝ => t⁻¹ • (T.op t uD.1 - uD.1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A uD)) := h_gen_fwd uD
    have h_R1_deriv : Tendsto (fun t : ℝ => t⁻¹ • (T.op t uD.1 - uD.1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (res.R 1 y)) := by
      have h_lim := ((res.R 1).continuous.continuousAt.tendsto.comp hy)
      refine h_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_nn : 0 ≤ t := ht.out.le
      have hc' : res.R 1 (T.op t x) = T.op t (res.R 1 x) :=
        congrFun (congrArg DFunLike.coe (h_comm_R1 t ht_nn)) x
      change res.R 1 (t⁻¹ • (T.op t x - x)) = t⁻¹ • (T.op t (res.R 1 x) - res.R 1 x)
      rw [map_smul, map_sub, hc']
    have h_eq1 : A uD = res.R 1 y := tendsto_nhds_unique h_uD_deriv h_R1_deriv
    have h_right := res.right_inv 1 zero_lt_one x
    change (1 : ℝ) • res.R 1 x - A uD = x at h_right
    rw [one_smul, h_eq1] at h_right
    have hx_eq : x = res.R 1 (x - y) := by
      calc x = res.R 1 x - res.R 1 y := h_right.symm
        _ = res.R 1 (x - y) := (map_sub _ _ _).symm
    refine ⟨hx_eq ▸ res.range_mem 1 zero_lt_one (x - y), ?_⟩
    have h_right_xy := res.right_inv 1 zero_lt_one (x - y)
    change (1 : ℝ) • res.R 1 (x - y) - A ⟨res.R 1 (x - y), res.range_mem 1 zero_lt_one (x - y)⟩ = x - y
      at h_right_xy
    rw [one_smul] at h_right_xy
    have h_sub_x : x - A ⟨x, hx_eq ▸ res.range_mem 1 zero_lt_one (x - y)⟩ = x - y := by
      simpa only [← hx_eq] using h_right_xy
    exact sub_right_inj.mp h_sub_x

/-- Integrability of `t ↦ exp (-λ t) • T(t) x` on `[0, ∞)` for a `C₀`-contraction semigroup. -/
theorem resolventOfSemigroup_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ContractionSemigroup E) {lam : ℝ} (hlam : 0 < lam) (x : E) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • T.op t x) (Set.Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have h_meas : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => Real.exp (-lam * t) • T.op t x)
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi 0)) := by
    have h_cont : ContinuousOn (fun t : ℝ => Real.exp (-lam * t) • T.op t x) (Set.Ioi 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        ((T.strongly_continuous x).mono Set.Ioi_subset_Ici_self)
    exact h_cont.aestronglyMeasurable measurableSet_Ioi
  have h_dom : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * ‖x‖) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mul_const ‖x‖
  refine h_dom.mono' h_meas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_nn : 0 ≤ t := ht.out.le
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-lam * t) * ‖T.op t x‖
      ≤ Real.exp (-lam * t) * (‖T.op t‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_pos _).le
    _ ≤ Real.exp (-lam * t) * (1 * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (T.contraction t ht_nn) (norm_nonneg _))
          (Real.exp_pos _).le
    _ = Real.exp (-lam * t) * ‖x‖ := by rw [one_mul]

/-- The Laplace-transform resolvent `R(λ) x = ∫ t in [0, ∞), exp (-λ t) • T(t) x` of a
`C₀`-contraction semigroup `T` for `λ > 0`. -/
noncomputable def resolventOfSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ContractionSemigroup E) {lam : ℝ} (hlam : 0 < lam) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ t in Set.Ici (0 : ℝ), Real.exp (-lam * t) • T.op t x
      map_add' := fun x y => by
        have h_eq : (fun t : ℝ => Real.exp (-lam * t) • T.op t (x + y)) =
            (fun t : ℝ => Real.exp (-lam * t) • T.op t x + Real.exp (-lam * t) • T.op t y) := by
          ext t; rw [map_add, smul_add]
        rw [h_eq, MeasureTheory.integral_add (resolventOfSemigroup_integrable T hlam x)
          (resolventOfSemigroup_integrable T hlam y)]
      map_smul' := fun c x => by
        have h_eq : (fun t : ℝ => Real.exp (-lam * t) • T.op t (c • x)) =
            (fun t : ℝ => c • (Real.exp (-lam * t) • T.op t x)) := by
          ext t; rw [map_smul, smul_comm]
        rw [h_eq, MeasureTheory.integral_smul]
        rfl }
    lam⁻¹
    (fun x => by
      have h_int_exp : (∫ t in Set.Ici (0 : ℝ), Real.exp (-lam * t)) = lam⁻¹ := by
        rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
        refine tendsto_nhds_unique
          (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
            (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0) tendsto_id) ?_
        have h_eval : ∀ b : ℝ,
            (∫ t in (0 : ℝ)..b, Real.exp (-lam * t)) = (Real.exp (-lam * b) - 1) / (-lam) := by
          intro b
          have h_deriv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-lam * u) / (-lam))
              (Real.exp (-lam * t)) t := by
            intro t
            have h1 : HasDerivAt (fun u : ℝ => -lam * u) (-lam) t := by
              simpa using (hasDerivAt_id t).const_mul (-lam)
            have h2 := (Real.hasDerivAt_exp (-lam * t)).comp t h1
            convert h2.div_const (-lam) using 1
            · ext u; simp [neg_mul]
            · field_simp [hlam.ne']
          have h_cont : Continuous (fun t : ℝ => Real.exp (-lam * t)) :=
            Real.continuous_exp.comp (continuous_const.mul continuous_id)
          have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => h_deriv t) (h_cont.intervalIntegrable 0 b)
          rw [h_ftc, mul_zero, Real.exp_zero, sub_div]
        simp_rw [h_eval, id_eq]
        have h_lim_exp : Tendsto (fun b : ℝ => Real.exp (-lam * b)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -lam < 0))
        have h_lim := ((h_lim_exp.sub_const 1).div_const (-lam))
        convert h_lim using 2
        ring
      have h_bound : ∀ t ∈ Set.Ici (0 : ℝ),
          ‖Real.exp (-lam * t) • T.op t x‖ ≤ Real.exp (-lam * t) * ‖x‖ := by
        intro t ht
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-lam * t) * ‖T.op t x‖
            ≤ Real.exp (-lam * t) * (‖T.op t‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_pos _).le
          _ ≤ Real.exp (-lam * t) * (1 * ‖x‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (T.contraction t ht) (norm_nonneg _))
                (Real.exp_pos _).le
          _ = Real.exp (-lam * t) * ‖x‖ := by rw [one_mul]
      have h_int_dom : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * ‖x‖)
          (Set.Ici 0) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mul_const ‖x‖
      calc ‖∫ t in Set.Ici (0 : ℝ), Real.exp (-lam * t) • T.op t x‖
          ≤ ∫ t in Set.Ici (0 : ℝ), ‖Real.exp (-lam * t) • T.op t x‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ici (0 : ℝ), Real.exp (-lam * t) * ‖x‖ :=
            MeasureTheory.setIntegral_mono_on (resolventOfSemigroup_integrable T hlam x).norm
              h_int_dom measurableSet_Ici h_bound
        _ = (∫ t in Set.Ici (0 : ℝ), Real.exp (-lam * t)) * ‖x‖ :=
            MeasureTheory.integral_mul_const _ _
        _ = lam⁻¹ * ‖x‖ := by rw [h_int_exp])

/-- **Hille-Yosida theorem (converse / resolvent direction)**: for any `C₀`-contraction
semigroup `T` and any `λ > 0`, the Laplace-transform resolvent `R(λ) = resolventOfSemigroup T hlam`
satisfies:
1. The Hille-Yosida contraction bound `‖λ • R(λ)‖ ≤ 1`.
2. `R(λ) x` lies in the domain of the infinitesimal generator of `T` with
   `t⁻¹ • (T.op t (R(λ) x) - R(λ) x) → λ • R(λ) x - x` as `t → 0⁺`. -/
theorem contraction_semigroup_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ContractionSemigroup E) {lam : ℝ} (hlam : 0 < lam) :
    ‖lam • resolventOfSemigroup T hlam‖ ≤ 1 ∧
      ∀ x : E, Tendsto (fun t : ℝ =>
        t⁻¹ • (T.op t (resolventOfSemigroup T hlam x) - resolventOfSemigroup T hlam x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam • resolventOfSemigroup T hlam x - x)) := by
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hlam.le]
    have h_norm : ‖resolventOfSemigroup T hlam‖ ≤ lam⁻¹ := by
      dsimp only [resolventOfSemigroup]
      exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hlam.le) _
    calc lam * ‖resolventOfSemigroup T hlam‖ ≤ lam * lam⁻¹ :=
          mul_le_mul_of_nonneg_left h_norm hlam.le
      _ = 1 := mul_inv_cancel₀ hlam.ne'
  · intro x
    let Rlam := resolventOfSemigroup T hlam x
    let g : ℝ → E := fun u => Real.exp (-lam * u) • T.op u x
    have hg_int : MeasureTheory.IntegrableOn g (Set.Ici 0) :=
      resolventOfSemigroup_integrable T hlam x
    have h_shift : ∀ t : ℝ, 0 ≤ t →
        T.op t Rlam = Real.exp (lam * t) • (Rlam - ∫ u in (0 : ℝ)..t, g u) := by
      intro t ht
      have h_op_int : T.op t Rlam =
          ∫ s in Set.Ici (0 : ℝ), T.op t (g s) := by
        change T.op t (∫ s in Set.Ici (0 : ℝ), g s) = _
        exact (ContinuousLinearMap.integral_comp_comm (T.op t) hg_int).symm
      have h_congr : (∫ s in Set.Ici (0 : ℝ), T.op t (g s)) =
          ∫ s in Set.Ici (0 : ℝ), Real.exp (lam * t) • g (t + s) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun s hs => ?_
        have hs_nn : 0 ≤ s := hs
        have h_add : T.op (t + s) x = T.op t (T.op s x) := by
          rw [T.add_eq t s ht hs_nn]
          rfl
        dsimp only [g]
        rw [map_smul, smul_smul, ← h_add, ← Real.exp_add]
        congr 2
        ring
      have h_cov : (∫ s in Set.Ici (0 : ℝ), g (t + s)) = ∫ u in Set.Ici t, g u := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ici,
          ← MeasureTheory.integral_indicator measurableSet_Ici,
          ← MeasureTheory.integral_add_left_eq_self (Set.indicator (Set.Ici t) g) t]
        congr 1
        ext s
        simp [Set.indicator, Set.mem_Ici, le_add_iff_nonneg_right]
      have h_split : Rlam = (∫ u in (0 : ℝ)..t, g u) + ∫ u in Set.Ici t, g u := by
        change (∫ u in Set.Ici (0 : ℝ), g u) = _
        rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
          MeasureTheory.integral_Ici_eq_integral_Ioi (f := g) (x := t),
          intervalIntegral.integral_of_le ht,
          ← Set.Ioc_union_Ioi_eq_Ioi ht,
          MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi (le_refl t)) measurableSet_Ioi
            (hg_int.mono_set (fun _ hu => hu.1.le))
            (hg_int.mono_set (fun _ hu => ht.trans hu.le))]
      rw [h_op_int, h_congr, MeasureTheory.integral_smul, h_cov]
      have h_sub : (∫ u in Set.Ici t, g u) = Rlam - ∫ u in (0 : ℝ)..t, g u :=
        eq_sub_of_add_eq' h_split.symm
      rw [h_sub]
    have h_slope_exp : Tendsto (fun t : ℝ => t⁻¹ * (Real.exp (lam * t) - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds lam) := by
      have hd : HasDerivAt (fun t : ℝ => Real.exp (lam * t)) lam 0 := by
        have h1 : HasDerivAt (fun t : ℝ => lam * t) lam 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul lam
        have h2 := (Real.hasDerivAt_exp (lam * 0)).comp (0 : ℝ) h1
        convert h2 using 1
        · rfl
        · simp [mul_zero, Real.exp_zero]
      simpa [slope_def_field, div_eq_inv_mul, mul_zero, Real.exp_zero] using
        hd.tendsto_slope_zero_right
    have h_exp_1 : Tendsto (fun t : ℝ => Real.exp (lam * t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun t : ℝ => Real.exp (lam * t)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hc0 : ContinuousWithinAt (fun t : ℝ => Real.exp (lam * t)) (Set.Ioi 0) 0 :=
        hc.continuousWithinAt
      simpa [mul_zero, Real.exp_zero] using hc0.tendsto
    have h_avg_g : Tendsto (fun t : ℝ => t⁻¹ • ∫ u in (0 : ℝ)..t, g u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      have hg_cont : ContinuousOn g (Set.Ici 0) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
          (T.strongly_continuous x)
      have hg0 : g 0 = x := by
        simp [g, mul_zero, Real.exp_zero, T.zero_eq]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
        (hg_cont 0 (Set.mem_Ici.mpr (le_refl 0))) (ε / 2) (by positivity)
      refine ⟨δ, hδ_pos, fun t ht_pos ht_dist => ?_⟩
      have ht_nn : 0 ≤ t := ht_pos.out.le
      rw [dist_eq_norm]
      have h_sub : t⁻¹ • (∫ u in (0 : ℝ)..t, g u) - x =
          t⁻¹ • ∫ u in (0 : ℝ)..t, (g u - x) := by
        rw [intervalIntegral.integral_sub
          ((hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_nn)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_sub,
          smul_smul, inv_mul_cancel₀ ht_pos.out.ne', one_smul]
      rw [h_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_nn)]
      have h_c_diff : ContinuousOn (fun u : ℝ => g u - x) (Set.Icc 0 t) :=
        (hg_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const
      have h_bound : ∀ u ∈ Set.Icc (0 : ℝ) t, ‖g u - x‖ ≤ ε / 2 := by
        intro u hu
        have h_dist_u : dist u 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
          have ht_d : t < δ := by
            simpa [Real.dist_eq, sub_zero, abs_of_nonneg ht_nn] using ht_dist
          exact lt_of_le_of_lt hu.2 ht_d
        have h_u := hδ hu.1 h_dist_u
        rw [hg0, dist_eq_norm] at h_u
        exact h_u.le
      calc t⁻¹ * ‖∫ u in (0 : ℝ)..t, (g u - x)‖
          ≤ t⁻¹ * ∫ u in (0 : ℝ)..t, ‖g u - x‖ :=
            mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht_nn)
              (inv_nonneg.mpr ht_nn)
        _ ≤ t⁻¹ * ∫ _u in (0 : ℝ)..t, (ε / 2) :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on ht_nn (h_c_diff.norm.intervalIntegrable_of_Icc ht_nn)
                intervalIntegrable_const h_bound)
              (inv_nonneg.mpr ht_nn)
        _ = t⁻¹ * (t * (ε / 2)) := by simp [sub_zero, mul_div_assoc]
        _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ ht_pos.out.ne', one_mul]
        _ < ε := by linarith
    have h_comb : Tendsto (fun t : ℝ =>
        (t⁻¹ * (Real.exp (lam * t) - 1)) • Rlam -
          Real.exp (lam * t) • (t⁻¹ • ∫ u in (0 : ℝ)..t, g u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam • Rlam - x)) := by
      have h1 := h_slope_exp.smul (tendsto_const_nhds (x := Rlam))
      have h2 := h_exp_1.smul h_avg_g
      simpa [one_smul] using h1.sub h2
    refine h_comb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_nn : 0 ≤ t := ht.out.le
    rw [h_shift t ht_nn]
    module

end HilleYosida

end section
