module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Bonnet-Myers theorem

This file formalizes the Bonnet-Myers theorem (`Q929547` in the Xerj Math observatory):
for a minimizing unit-speed geodesic of length `L > 0` in an `(m + 1)`-dimensional Riemannian
manifold (`m ≥ 1`) with an orthonormal parallel frame `b : OrthonormalBasis (Fin (m + 1)) ℝ E`
(where `b 0` is the parallel-transported velocity vector `γ'` and `b i.succ` are the `m`
orthogonal parallel unit fields `E_i`), if the second-variation index form
`I(V, V) = ∫ t in 0..L, (‖V'(t)‖^2 - ⟪R_t(V(t)), V(t)⟫)` is nonnegative for the sinusoidal
test variations `V_i(t) = sin(π t / L) E_i(t)` and `Ric(γ', γ') ≥ m * k > 0` along `γ`,
then `L ≤ π / √k`. Consequently, any metric space whose point pairs are joined by such
minimizing geodesics has diameter `diam ≤ π / √k`.

## Main definitions and results

* `MyersTheorem.indexForm`: the second-variation index form `∫ t in 0..L, (‖V' t‖^2 - ⟪R t (V t), V t⟫)`.
* `MyersTheorem.ricciCurvature`: `∑ i : Fin m, ⟪R t (b i.succ), b i.succ⟫`.
* `MyersTheorem.geodesic_length_le`: `L ≤ Real.pi / Real.sqrt k`.
* `MyersTheorem.diam_le_pi_div_sqrt`: `Metric.diam (Set.univ : Set M) ≤ Real.pi / Real.sqrt k`.
-/

public section

open MeasureTheory Real

namespace MyersTheorem

/-- The second-variation index form along a geodesic of length `L`:
`I(V, V) = ∫ t in 0..L, (‖V'(t)‖^2 - inner ℝ (R(t)(V(t))) (V(t)))`. -/
noncomputable def indexForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ → E →ₗ[ℝ] E) (V V' : ℝ → E) (L : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..L, (‖V' t‖ ^ 2 - inner ℝ (R t (V t)) (V t))

/-- The Ricci curvature `Ric(γ'(t), γ'(t))` evaluated in an orthonormal parallel frame
`b : OrthonormalBasis (Fin (m + 1)) ℝ E` whose `0`-th vector is `γ'(t)` and whose
remaining `m` vectors `b i.succ` span `γ'(t)ᗮ`. -/
noncomputable def ricciCurvature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E) (R : ℝ → E →ₗ[ℝ] E) (t : ℝ) : ℝ :=
  ∑ i : Fin m, inner ℝ (R t (b i.succ)) (b i.succ)

private lemma integral_sin_pi_div_sq {L : ℝ} (hL : 0 < L) :
    ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 = L / 2 := by
  have hc : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have h_eq : (fun t => Real.sin (Real.pi * t / L) ^ 2) =
      fun t => Real.sin ((Real.pi / L) * t) ^ 2 := by
    ext t; ring_nf
  rw [h_eq, intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hc]
  simp only [mul_zero, div_mul_cancel₀ _ hL.ne', integral_sin_sq, Real.sin_zero,
    Real.sin_pi, zero_mul, sub_zero, zero_add]
  rw [smul_eq_mul, inv_div]
  field_simp

private lemma integral_cos_pi_div_sq {L : ℝ} (hL : 0 < L) :
    ∫ t in (0 : ℝ)..L, Real.cos (Real.pi * t / L) ^ 2 = L / 2 := by
  have hc : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have h_eq : (fun t => Real.cos (Real.pi * t / L) ^ 2) =
      fun t => Real.cos ((Real.pi / L) * t) ^ 2 := by
    ext t; ring_nf
  rw [h_eq, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hc]
  simp only [mul_zero, div_mul_cancel₀ _ hL.ne', integral_cos_sq, Real.sin_zero,
    Real.sin_pi, mul_zero, sub_zero, zero_add]
  rw [smul_eq_mul, inv_div]
  field_simp

private lemma indexForm_sin_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ → E →ₗ[ℝ] E) (v : E) (hv : ‖v‖ = 1) {L : ℝ} (hL : 0 < L)
    (hint : IntervalIntegrable (fun t => inner ℝ (R t v) v) volume 0 L) :
    indexForm R (fun t => Real.sin (Real.pi * t / L) • v)
      (fun t => ((Real.pi / L) * Real.cos (Real.pi * t / L)) • v) L =
      (Real.pi / L) ^ 2 * (L / 2) -
        ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * inner ℝ (R t v) v := by
  unfold indexForm
  have h_integrand : (fun t =>
      ‖((Real.pi / L) * Real.cos (Real.pi * t / L)) • v‖ ^ 2 -
        inner ℝ (R t (Real.sin (Real.pi * t / L) • v)) (Real.sin (Real.pi * t / L) • v)) =
      fun t => (Real.pi / L) ^ 2 * Real.cos (Real.pi * t / L) ^ 2 -
        Real.sin (Real.pi * t / L) ^ 2 * inner ℝ (R t v) v := by
    ext t
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs, mul_pow]
    rw [LinearMap.map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [h_integrand]
  have hc_cos : Continuous (fun t => (Real.pi / L) ^ 2 * Real.cos (Real.pi * t / L) ^ 2) :=
    continuous_const.mul ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)).pow 2)
  have hint1 : IntervalIntegrable (fun t => (Real.pi / L) ^ 2 * Real.cos (Real.pi * t / L) ^ 2) volume 0 L :=
    hc_cos.intervalIntegrable 0 L
  have hc_sin : ContinuousOn (fun t => Real.sin (Real.pi * t / L) ^ 2) (Set.uIcc 0 L) :=
    ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L)).pow 2).continuousOn
  have hint2 : IntervalIntegrable (fun t => Real.sin (Real.pi * t / L) ^ 2 * inner ℝ (R t v) v) volume 0 L :=
    hint.continuousOn_mul hc_sin
  rw [intervalIntegral.integral_sub hint1 hint2]
  rw [intervalIntegral.integral_const_mul, integral_cos_pi_div_sq hL]

/-- **Bonnet-Myers geodesic length bound**:
If `γ` is a minimizing unit-speed geodesic of length `L > 0` in an `(m + 1)`-dimensional
Riemannian manifold (`m ≥ 1`) with orthonormal parallel frame `b` and curvature operator `R`,
such that the second-variation index form is nonnegative on each sinusoidal variation
`V_i(t) = sin(π t / L) • b i.succ` and `Ric(γ'(t), γ'(t)) ≥ m * k > 0` for all `t ∈ [0, L]`,
then `L ≤ π / √k`. -/
theorem geodesic_length_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 0 < m) (b : OrthonormalBasis (Fin (m + 1)) ℝ E) (R : ℝ → E →ₗ[ℝ] E)
    {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hint : ∀ i : Fin m, IntervalIntegrable (fun t => inner ℝ (R t (b i.succ)) (b i.succ)) volume 0 L)
    (hmin : ∀ i : Fin m,
      0 ≤ indexForm R (fun t => Real.sin (Real.pi * t / L) • b i.succ)
        (fun t => ((Real.pi / L) * Real.cos (Real.pi * t / L)) • b i.succ) L)
    (hric : ∀ t ∈ Set.Icc (0 : ℝ) L, (m : ℝ) * k ≤ ricciCurvature b R t) :
    L ≤ Real.pi / Real.sqrt k := by
  have h_sum_nonneg : 0 ≤ ∑ i : Fin m,
      indexForm R (fun t => Real.sin (Real.pi * t / L) • b i.succ)
        (fun t => ((Real.pi / L) * Real.cos (Real.pi * t / L)) • b i.succ) L :=
    Finset.sum_nonneg fun i _ => hmin i
  have h_sum_eq : (∑ i : Fin m,
      indexForm R (fun t => Real.sin (Real.pi * t / L) • b i.succ)
        (fun t => ((Real.pi / L) * Real.cos (Real.pi * t / L)) • b i.succ) L) =
      (m : ℝ) * ((Real.pi / L) ^ 2 * (L / 2)) -
        ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * ricciCurvature b R t := by
    have h_each : ∀ i : Fin m,
        indexForm R (fun t => Real.sin (Real.pi * t / L) • b i.succ)
          (fun t => ((Real.pi / L) * Real.cos (Real.pi * t / L)) • b i.succ) L =
          (Real.pi / L) ^ 2 * (L / 2) -
            ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * inner ℝ (R t (b i.succ)) (b i.succ) :=
      fun i => indexForm_sin_eq R (b i.succ) (b.orthonormal.1 i.succ) hL (hint i)
    simp_rw [h_each, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    congr 1
    have h_int_sum : (∑ i : Fin m,
        ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * inner ℝ (R t (b i.succ)) (b i.succ)) =
        ∫ t in (0 : ℝ)..L, ∑ i : Fin m,
          Real.sin (Real.pi * t / L) ^ 2 * inner ℝ (R t (b i.succ)) (b i.succ) := by
      rw [← intervalIntegral.integral_finsetSum]
      intro i _
      have hc_sin : ContinuousOn (fun t => Real.sin (Real.pi * t / L) ^ 2) (Set.uIcc 0 L) :=
        ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L)).pow 2).continuousOn
      exact (hint i).continuousOn_mul hc_sin
    rw [h_int_sum]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← Finset.mul_sum]
    rfl
  have h_ric_int : (m : ℝ) * k * (L / 2) ≤
      ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * ricciCurvature b R t := by
    have h_lhs : (m : ℝ) * k * (L / 2) =
        ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * ((m : ℝ) * k) := by
      rw [intervalIntegral.integral_mul_const, integral_sin_pi_div_sq hL, mul_comm]
    rw [h_lhs]
    refine intervalIntegral.integral_mono_on hL.le ?_ ?_ fun t ht => ?_
    · exact (((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L)).pow 2).mul
        continuous_const).intervalIntegrable 0 L
    · have hc_sin : ContinuousOn (fun t => Real.sin (Real.pi * t / L) ^ 2) (Set.uIcc 0 L) :=
        ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L)).pow 2).continuousOn
      have h_eq : (fun t => Real.sin (Real.pi * t / L) ^ 2 * ricciCurvature b R t) =
          fun t => ∑ i : Fin m, Real.sin (Real.pi * t / L) ^ 2 * inner ℝ (R t (b i.succ)) (b i.succ) := by
        ext t; simp only [ricciCurvature, Finset.mul_sum]
      rw [h_eq]
      have h_eq2 : (fun t => ∑ i : Fin m, Real.sin (Real.pi * t / L) ^ 2 * inner ℝ (R t (b i.succ)) (b i.succ)) =
          ∑ i : Fin m, fun t => Real.sin (Real.pi * t / L) ^ 2 * inner ℝ (R t (b i.succ)) (b i.succ) := by
        ext t; simp
      rw [h_eq2]
      exact IntervalIntegrable.sum Finset.univ fun i _ => (hint i).continuousOn_mul hc_sin
    · exact mul_le_mul_of_nonneg_left (hric t ht) (sq_nonneg _)
  have h_ineq : (m : ℝ) * k * (L / 2) ≤ (m : ℝ) * ((Real.pi / L) ^ 2 * (L / 2)) := by
    linarith [h_sum_nonneg, h_sum_eq, h_ric_int]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h_sq_le : k * L ^ 2 ≤ Real.pi ^ 2 := by
    have h1 : k * (L / 2) ≤ (Real.pi / L) ^ 2 * (L / 2) := by
      nlinarith
    have hL2_pos : 0 < L / 2 := by linarith
    have h2 : k ≤ (Real.pi / L) ^ 2 := le_of_mul_le_mul_right h1 hL2_pos
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hL)] at h2
    exact h2
  have h_abs : Real.sqrt k * L ≤ Real.pi := by
    have h_nonneg : 0 ≤ Real.sqrt k * L := mul_nonneg (Real.sqrt_nonneg k) hL.le
    rw [← Real.sqrt_sq h_nonneg, ← Real.sqrt_sq Real.pi_pos.le]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hk.le]
    exact h_sq_le
  exact (le_div_iff₀' (Real.sqrt_pos.2 hk)).2 h_abs

/-- **Bonnet-Myers diameter bound**:
In a metric space `M` where every pair of distinct points `x, y : M` can be joined by a
minimizing unit-speed geodesic of length `L = dist x y` satisfying the curvature and
second-variation hypotheses of `geodesic_length_le` for uniform `m ≥ 1` and `k > 0`,
the diameter of `M` satisfies `Metric.diam (Set.univ : Set M) ≤ π / √k`. -/
theorem diam_le_pi_div_sqrt {M : Type*} [MetricSpace M]
    {m : ℕ} (hm : 0 < m) {k : ℝ} (hk : 0 < k)
    (hgeod : ∀ x y : M, x ≠ y →
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (b : OrthonormalBasis (Fin (m + 1)) ℝ E) (R : ℝ → E →ₗ[ℝ] E),
        (∀ i : Fin m, IntervalIntegrable (fun t => inner ℝ (R t (b i.succ)) (b i.succ)) volume 0 (dist x y)) ∧
        (∀ i : Fin m,
          0 ≤ indexForm R (fun t => Real.sin (Real.pi * t / dist x y) • b i.succ)
            (fun t => ((Real.pi / dist x y) * Real.cos (Real.pi * t / dist x y)) • b i.succ)
            (dist x y)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (dist x y), (m : ℝ) * k ≤ ricciCurvature b R t)) :
    Metric.diam (Set.univ : Set M) ≤ Real.pi / Real.sqrt k := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ => ?_
  by_cases hxy : x = y
  · subst hxy; rw [dist_self]; positivity
  · rcases hgeod x y hxy with ⟨E, _, _, b, R, hint, hmin, hric⟩
    exact geodesic_length_le hm b R (dist_pos.2 hxy) hk hint hmin hric

end MyersTheorem
