/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Structure Theorem for Finite-Dimensional Gaussian Measures

We formalize the structure theorem for Gaussian probability measures `μ` on
`EuclideanSpace ℝ (Fin n)`:
1. Uniqueness of the characteristic function:
   `charFun μ t = exp (I * ⟪m, t⟫ - (1 / 2) * ⟪t, S t⟫)` and `μ = multivariateGaussian m S`.
2. Spectral decomposition `S = Q D Qᵀ` with `Q` orthogonal and `D` diagonal (`lam i ≥ 0`):
   `μ` is the pushforward of `Measure.pi (fun _ => gaussianReal 0 1)` under the affine map
   `z ↦ m + Q (√D z)`.
3. Independence of the eigenbasis coordinates `Y_i(x) = (Qᵀ (x - m))_i` with law `N(0, λ_i)`.
4. Affine subspace support: `μ`-a.e. `x - m ∈ range S`.
5. Explicit Lebesgue density `(2π)^{-n/2} (det S)^{-1/2} exp (-½ ⟨x - m, S⁻¹ (x - m)⟩)`
   when `S` is positive definite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Complex
open scoped RealInnerProductSpace NNReal MatrixOrder

namespace GaussianMeasureStructure

/-- A probability measure `μ` on `EuclideanSpace ℝ (Fin n)` is Gaussian with mean `m` and
positive semidefinite covariance `S` if every 1D linear projection `x ↦ ⟪v, x⟫` has
distribution `N(⟪m, v⟫, ⟨v, S v⟩)`. -/
structure IsGaussianByProj {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  isPosSemidef : S.PosSemidef
  proj_eq : ∀ v : EuclideanSpace ℝ (Fin n),
    μ.map (fun x => ⟪v, x⟫) =
      gaussianReal ⟪m, v⟫ ⟨v.ofLp ⬝ᵥ S *ᵥ v.ofLp, isPosSemidef.dotProduct_mulVec_nonneg v.ofLp⟩

/-- **Characteristic function uniqueness**: for any Gaussian measure `μ` with mean `m` and
covariance `S`, `charFun μ t = exp (I * ⟪m, t⟫ - (1 / 2) * (t ⬝ᵥ S *ᵥ t))`. -/
theorem charFun_eq_of_isGaussianByProj {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {m : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hμ : IsGaussianByProj μ m S) (t : EuclideanSpace ℝ (Fin n)) :
    charFun μ t =
      Complex.exp (Complex.I * ⟪m, t⟫ - (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp)) := by
  have := hμ.isProb
  rw [charFun_apply]
  have h_map : ∫ x, Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I) ∂μ =
      ∫ y : ℝ, Complex.exp ((y : ℂ) * Complex.I) ∂(μ.map (fun x => ⟪t, x⟫)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [real_inner_comm t _]
  rw [h_map, hμ.proj_eq t]
  have h_cf := charFun_gaussianReal (μ := ⟪m, t⟫)
    (v := ⟨t.ofLp ⬝ᵥ S *ᵥ t.ofLp, hμ.isPosSemidef.dotProduct_mulVec_nonneg t.ofLp⟩) 1
  rw [charFun_apply_real] at h_cf
  simp only [ofReal_one, one_mul, one_pow, mul_one] at h_cf
  rw [h_cf]
  congr 1
  change (⟪m, t⟫ : ℂ) * Complex.I - (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) / 2 =
    Complex.I * ⟪m, t⟫ - (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ)
  ring

/-- Identification with Mathlib's `multivariateGaussian m S`. -/
theorem eq_multivariateGaussian_of_isGaussianByProj {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {m : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hμ : IsGaussianByProj μ m S) :
    μ = multivariateGaussian m S := by
  have := hμ.isProb
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_eq_of_isGaussianByProj hμ t, charFun_multivariateGaussian hμ.isPosSemidef t]
  congr 1
  rw [real_inner_comm]
  ring

/-- **Spectral decomposition** of a real positive semidefinite matrix `S = Q * diagonal lam * Qᵀ`
with `Q` orthogonal and `lam i ≥ 0`. -/
theorem spectral_decomposition_exists {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ (∀ i, 0 ≤ lam i) ∧ S = Q * diagonal lam * Qᵀ := by
  have hH : S.IsHermitian := hS.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), hH.eigenvalues, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.eigenvectorUnitary.prop.2
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.eigenvectorUnitary.prop.1
  · exact hS.eigenvalues_nonneg
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using hH.spectral_theorem

/-- **Spectral pushforward theorem**: diagonalizing `S = Q * diagonal lam * Qᵀ`, `μ` is the
pushforward of the product of `n` independent standard 1D Gaussian measures under the affine map
`z ↦ m + Q (√D z)`. -/
theorem gaussian_eq_map_pi_spectral {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {m : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hμ : IsGaussianByProj μ m S)
    {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (_hQ1 : Q * Qᵀ = 1) (hlam : ∀ i, 0 ≤ lam i) (hS_eq : S = Q * diagonal lam * Qᵀ) :
    μ = (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (fun z => m + toEuclideanCLM (𝕜 := ℝ) (Q * diagonal (fun i => √(lam i)))
        (WithLp.toLp 2 z)) := by
  have := hμ.isProb
  set D_sqrt : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => √(lam i))
  set A : Matrix (Fin n) (Fin n) ℝ := Q * D_sqrt
  set T : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun z => m + toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 z)
  have hAAT : A * Aᵀ = S := by
    have hD_sq : D_sqrt * D_sqrt = diagonal lam := by
      rw [diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (hlam i)
    calc A * Aᵀ = Q * D_sqrt * (D_sqrtᵀ * Qᵀ) := by simp [A, Matrix.transpose_mul]
      _ = Q * (D_sqrt * D_sqrt) * Qᵀ := by
          simp only [D_sqrt, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Q * diagonal lam * Qᵀ := by rw [hD_sq]
      _ = S := hS_eq.symm
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_eq_of_isGaussianByProj hμ t, charFun_apply]
  have hT_meas : Measurable T := by fun_prop
  rw [integral_map hT_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have h_inner : ∀ z : Fin n → ℝ,
      ⟪T z, t⟫ = ⟪m, t⟫ + ∑ i : Fin n, z i * (Aᵀ *ᵥ t.ofLp) i := by
    intro z
    simp only [T, inner_add_left]
    congr 1
    rw [real_inner_comm, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    change (A *ᵥ z) ⬝ᵥ t.ofLp = z ⬝ᵥ (Aᵀ *ᵥ t.ofLp)
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  simp_rw [h_inner, Complex.ofReal_add, Complex.ofReal_sum, add_mul, Complex.exp_add,
    Finset.sum_mul, Complex.exp_sum]
  rw [integral_const_mul]
  have h_prod := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun i (x : ℝ) => Complex.exp ((x : ℂ) * ((Aᵀ *ᵥ t.ofLp) i : ℂ) * Complex.I))
  have h_prod_eval : ∀ i : Fin n,
      ∫ (x : ℝ), Complex.exp ((x : ℂ) * ((Aᵀ *ᵥ t.ofLp) i : ℂ) * Complex.I) ∂gaussianReal 0 1 =
        Complex.exp (-(((Aᵀ *ᵥ t.ofLp) i : ℂ) ^ 2 / 2)) := by
    intro i
    have h_cf := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) ((Aᵀ *ᵥ t.ofLp) i)
    rw [charFun_apply_real] at h_cf
    simpa [mul_comm ((Aᵀ *ᵥ t.ofLp) i : ℂ), mul_assoc, Complex.ofReal_zero, Complex.ofReal_one,
      mul_zero, zero_mul] using h_cf
  simp_rw [h_prod_eval] at h_prod
  simp_rw [Complex.ofReal_mul]
  rw [h_prod]
  simp only [← Complex.exp_sum, ← Complex.exp_add, mul_comm (⟪m, t⟫ : ℂ) Complex.I]
  congr 1
  have h_quad : ∑ i : Fin n, -(((Aᵀ *ᵥ t.ofLp) i : ℂ) ^ 2 / 2) =
      -((1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ)) := by
    have h_dot : ∑ i : Fin n, ((Aᵀ *ᵥ t.ofLp) i) ^ 2 = t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by
      have h1 : (Aᵀ *ᵥ t.ofLp) ⬝ᵥ (Aᵀ *ᵥ t.ofLp) = t.ofLp ⬝ᵥ (A * Aᵀ) *ᵥ t.ofLp := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
      rw [hAAT] at h1
      simpa [dotProduct, sq] using h1
    simp_rw [← neg_div, ← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_pow,
      ← Complex.ofReal_sum, h_dot]
    ring
  rw [h_quad]
  ring

/-- **Independence of eigenbasis components**: the projections `Y_i(x) = (Qᵀ (x - m))_i`
are mutually independent under `μ`, and `Y_i` has distribution `N(0, λ_i)`. -/
theorem gaussian_eigenbasis_indep {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {m : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hμ : IsGaussianByProj μ m S)
    {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hlam : ∀ i, 0 ≤ lam i)
    (hS_eq : S = Q * diagonal lam * Qᵀ) :
    let Y : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun i x => (toEuclideanCLM (𝕜 := ℝ) Qᵀ (x - m)) i
    iIndepFun Y μ ∧ ∀ i, μ.map (Y i) = gaussianReal 0 (lam i).toNNReal := by
  intro Y
  set T : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun z => m + toEuclideanCLM (𝕜 := ℝ) (Q * diagonal (fun i => √(lam i))) (WithLp.toLp 2 z)
  have h_eq : μ = (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map T :=
    gaussian_eq_map_pi_spectral hμ hQ1 hlam hS_eq
  have h_comp : ∀ i (z : Fin n → ℝ), Y i (T z) = √(lam i) * z i := by
    intro i z
    simp only [Y, T, add_sub_cancel_left]
    change (Qᵀ *ᵥ ((Q * diagonal (fun j => √(lam j))) *ᵥ z)) i = √(lam i) * z i
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]
    simp [Matrix.mulVec_diagonal]
  constructor
  · rw [h_eq]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s t ht
    have h_pi_indep : iIndepFun (fun i (z : Fin n → ℝ) => √(lam i) * z i)
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      have h_id : iIndepFun (fun i (z : Fin n → ℝ) => z i)
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
        iIndepFun_pi (fun i => measurable_id.aemeasurable)
      exact h_id.comp (g := fun i r => √(lam i) * r) (fun i => by fun_prop)
    have h_pi_eq := iIndepFun_iff_measure_inter_preimage_eq_mul.mp h_pi_indep s ht
    have hT_meas : Measurable T := by fun_prop
    rw [Measure.map_apply hT_meas (Finset.measurableSet_biInter s fun i hi =>
      (ht i hi).preimage (by fun_prop))]
    have h_lhs : T ⁻¹' ⋂ i ∈ s, Y i ⁻¹' t i =
        ⋂ i ∈ s, (fun z : Fin n → ℝ => √(lam i) * z i) ⁻¹' t i := by
      ext z; simp [h_comp]
    rw [h_lhs, h_pi_eq]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Measure.map_apply hT_meas ((ht i hi).preimage (by fun_prop))]
    congr 1; ext z; simp [h_comp]
  · intro i
    rw [h_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    have h_fun : Y i ∘ T = (fun r : ℝ => √(lam i) * r) ∘ (fun z : Fin n → ℝ => z i) := by
      ext z; exact h_comp i z
    rw [h_fun, ← Measure.map_map (by fun_prop) (by fun_prop)]
    rw [(measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq]
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt (hlam i), hlam i]

/-- **Affine subspace support**: `μ` is supported on the affine subspace `m + range S`. -/
theorem gaussian_ae_mem_affine_range {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {m : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hμ : IsGaussianByProj μ m S) :
    ∀ᵐ x ∂μ, x - m ∈ LinearMap.range (toEuclideanCLM (𝕜 := ℝ) S).toLinearMap := by
  obtain ⟨Q, lam, hQ1, hQ2, hlam, hS_eq⟩ := spectral_decomposition_exists hμ.isPosSemidef
  set T : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun z => m + toEuclideanCLM (𝕜 := ℝ) (Q * diagonal (fun i => √(lam i))) (WithLp.toLp 2 z)
  have h_eq := gaussian_eq_map_pi_spectral hμ hQ1 hlam hS_eq
  rw [h_eq, ae_map_iff (by fun_prop)]
  · refine Filter.Eventually.of_forall fun z => ?_
    refine ⟨toEuclideanCLM (𝕜 := ℝ) (Q * diagonal (fun i => (√(lam i))⁻¹)) (WithLp.toLp 2 z), ?_⟩
    simp only [add_sub_cancel_left, ContinuousLinearMap.coe_coe]
    ext i
    change (S *ᵥ ((Q * diagonal (fun j => (√(lam j))⁻¹)) *ᵥ z)) i =
      ((Q * diagonal (fun j => √(lam j))) *ᵥ z) i
    rw [Matrix.mulVec_mulVec, hS_eq, Matrix.mul_assoc (Q * diagonal lam) Qᵀ,
      ← Matrix.mul_assoc Qᵀ Q, hQ2, Matrix.one_mul, Matrix.mul_assoc Q, diagonal_mul_diagonal]
    congr 3
    ext j
    by_cases hj : lam j = 0
    · simp [hj]
    · have hpos : 0 < lam j := lt_of_le_of_ne (hlam j) (Ne.symm hj)
      have hsq : √(lam j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      calc lam j * (√(lam j))⁻¹ = (√(lam j) * √(lam j)) * (√(lam j))⁻¹ := by
            rw [Real.mul_self_sqrt (hlam j)]
        _ = √(lam j) := by field_simp [hsq]
  · exact (Submodule.isClosed_of_finiteDimensional _).measurableSet.preimage (by fun_prop)

private lemma map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) {f : α → ENNReal} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, Measure.restrict_map e.measurable hs,
    lintegral_map (hf.comp e.symm.measurable) e.measurable]
  congr 1
  ext x
  simp

private lemma lintegral_fin_prod {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ r, f i r ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have mp := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove,
      Fin.cons_zero, Fin.cons_succ, cast_eq]
    have h_meas_tail : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j)) :=
      Finset.univ.measurable_prod fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    have h_meas : Measurable (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) :=
      ((hf 0).comp measurable_fst).mul (h_meas_tail.comp measurable_snd)
    rw [lintegral_prod _ h_meas.aemeasurable]
    simp_rw [lintegral_const_mul _ h_meas_tail]
    rw [lintegral_mul_const _ (hf 0), ih (fun i => f i.succ) (fun i => hf i.succ)]

/-- **Explicit Lebesgue density** when `S` is positive definite:
`dμ/dx = (2π)^{-n/2} (det S)^{-1/2} exp (-½ ⟨x - m, S⁻¹ (x - m)⟩)`. -/
theorem gaussian_withDensity_posDef {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {m : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hμ : IsGaussianByProj μ m S) (hS_pd : S.PosDef) :
    μ = (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (fun x =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (S.det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * ((x - m).ofLp ⬝ᵥ S⁻¹ *ᵥ (x - m).ofLp)))) := by
  obtain ⟨Q, lam, hQ1, hQ2, hlam, hS_eq⟩ := spectral_decomposition_exists hμ.isPosSemidef
  have hlam_pos : ∀ i, 0 < lam i := by
    intro i
    by_contra hi
    have h0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam i)
    have h_det : S.det = 0 := by
      rw [hS_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
        Finset.prod_eq_zero (Finset.mem_univ i) h0]
      ring
    exact hS_pd.det_pos.ne' h_det
  set D_sqrt : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => √(lam i))
  set A : Matrix (Fin n) (Fin n) ℝ := Q * D_sqrt
  set T : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun z => m + toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 z)
  have h_eq := gaussian_eq_map_pi_spectral hμ hQ1 hlam hS_eq
  have hQ_det : |Q.det| = 1 := by
    have h1 : Q.det * Q.det = 1 := by
      calc Q.det * Q.det = Q.det * Qᵀ.det := by rw [Matrix.det_transpose]
        _ = (Q * Qᵀ).det := (Matrix.det_mul Q Qᵀ).symm
        _ = 1 := by rw [hQ1, Matrix.det_one]
    have h2 : Q.det ^ 2 = 1 := by rw [sq, h1]
    rcases sq_eq_one_iff.mp h2 with h | h <;> simp [h]
  have hD_det : 0 < D_sqrt.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hlam_pos i)
  have hA_det : A.det ≠ 0 := by
    rw [Matrix.det_mul]
    have hQ_ne : Q.det ≠ 0 := abs_pos.mp (by rw [hQ_det]; exact zero_lt_one)
    exact mul_ne_zero hQ_ne hD_det.ne'
  have hA_det_abs : |A.det| = √(S.det) := by
    rw [Matrix.det_mul, abs_mul, hQ_det, one_mul, abs_of_pos hD_det, Matrix.det_diagonal]
    have hS_det : S.det = ∏ i : Fin n, lam i := by
      rw [hS_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm (Q.det * _),
        ← mul_assoc, show Q.det * Q.det = 1 from by
          calc Q.det * Q.det = (Q * Qᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose]
            _ = 1 := by rw [hQ1, Matrix.det_one], one_mul, Matrix.det_diagonal]
    rw [hS_det, Real.sqrt_prod _ (fun i _ => hlam i)]
  have hAAT : A * Aᵀ = S := by
    have hD_sq : D_sqrt * D_sqrt = diagonal lam := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hlam i)
    calc A * Aᵀ = Q * (D_sqrt * D_sqrt) * Qᵀ := by
          simp only [A, D_sqrt, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = S := by rw [hD_sq, ← hS_eq]
  have h_pi_dens : Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun z =>
        ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (z i))) := by
    have h_pi_dens' : (volume : Measure (Fin n → ℝ)).withDensity (fun z =>
        ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (z i))) =
        Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
      refine (Measure.pi_eq (μ := fun _ : Fin n => gaussianReal 0 1)
        (μ' := (volume : Measure (Fin n → ℝ)).withDensity fun z =>
          ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (z i))) fun s hs => ?_).symm
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
      have h_ind : ∀ z : Fin n → ℝ,
          (Set.univ.pi s).indicator (fun z => ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (z i))) z =
            ∏ i : Fin n, (s i).indicator (fun r => ENNReal.ofReal (gaussianPDFReal 0 1 r)) (z i) := by
        intro z
        by_cases hz : z ∈ Set.univ.pi s
        · simp only [Set.indicator_of_mem hz, Set.mem_univ_pi] at hz ⊢
          rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
          exact Finset.prod_congr rfl fun i _ => by simp [hz i]
        · simp only [Set.indicator_of_notMem hz]
          simp only [Set.mem_univ_pi, not_forall] at hz
          obtain ⟨i, hi⟩ := hz
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
      rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
      simp_rw [h_ind]
      change ∫⁻ z, ∏ i : Fin n, (s i).indicator (fun r => ENNReal.ofReal (gaussianPDFReal 0 1 r)) (z i)
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) =
        ∏ i : Fin n, gaussianReal 0 1 (s i)
      rw [lintegral_fin_prod _ (fun i => (measurable_gaussianPDFReal 0 1).ennreal_ofReal.indicator (hs i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [lintegral_indicator (hs i), gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (hs i)]
      rfl
    exact h_pi_dens'.symm
  -- Pushforward under A *ᵥ · and then m + toLp 2
  have h_map_A : (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fun z => A *ᵥ z) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun y =>
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (S.det) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ S⁻¹ *ᵥ y)))) := by
    rw [h_pi_dens]
    have h_inv_eq : ∀ y : Fin n → ℝ, A *ᵥ (A⁻¹ *ᵥ y) = y := fun y => by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (Ne.isUnit hA_det), Matrix.one_mulVec]
    have h_inv_eq' : ∀ z : Fin n → ℝ, A⁻¹ *ᵥ (A *ᵥ z) = z := fun z => by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (Ne.isUnit hA_det), Matrix.one_mulVec]
    have h_vol_A : (volume : Measure (Fin n → ℝ)).map (fun z => A *ᵥ z) =
        ENNReal.ofReal (|A.det|⁻¹) • (volume : Measure (Fin n → ℝ)) := by
      rw [← abs_inv]
      exact Real.map_matrix_volume_pi_eq_smul_volume_pi hA_det
    let eA : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
      { toFun := fun z => A *ᵥ z
        invFun := fun y => A⁻¹ *ᵥ y
        left_inv := h_inv_eq'
        right_inv := h_inv_eq
        measurable_toFun := Continuous.measurable (by continuity)
        measurable_invFun := Continuous.measurable (by continuity) }
    rw [show (fun z : Fin n → ℝ => A *ᵥ z) = eA from rfl]
    rw [map_withDensity_measurableEquiv _ eA (by fun_prop)]
    rw [show (volume : Measure (Fin n → ℝ)).map eA =
        ENNReal.ofReal (|A.det|⁻¹) • volume from h_vol_A]
    rw [withDensity_smul_measure, ← withDensity_smul]
    · congr 1
      ext y
      change ENNReal.ofReal |A.det|⁻¹ *
          ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 ((eA.symm y) i)) = _
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h_prod_pdf : ∏ i : Fin n, gaussianPDFReal 0 1 ((eA.symm y) i) =
          (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ S⁻¹ *ᵥ y)) := by
        simp_rw [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum]
        have h_pow_pi : (√(2 * Real.pi))⁻¹ ^ n = (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
          rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
          congr 1; ring
        have h_quad_inv : (∑ i : Fin n, -((eA.symm y) i ^ 2) / (2 : ℝ)) =
            -(1 / 2 : ℝ) * (y ⬝ᵥ S⁻¹ *ᵥ y) := by
          have h_dot : ∑ i : Fin n, ((eA.symm y) i) ^ 2 = y ⬝ᵥ S⁻¹ *ᵥ y := by
            have h_inv_prod : (A⁻¹)ᵀ * A⁻¹ = S⁻¹ := by
              conv_rhs => rw [← hAAT, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
            calc ∑ i : Fin n, ((A⁻¹ *ᵥ y) i) ^ 2
                = (A⁻¹ *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ y) := by simp [dotProduct, sq]
              _ = y ⬝ᵥ ((A⁻¹)ᵀ * A⁻¹) *ᵥ y := by
                  symm
                  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
                    dotProduct_comm]
              _ = y ⬝ᵥ S⁻¹ *ᵥ y := by rw [h_inv_prod]
          rw [← Finset.sum_div, Finset.sum_neg_distrib, h_dot]
          ring
        rw [h_pow_pi]
        simp_rw [← neg_div] at h_quad_inv ⊢
        rw [h_quad_inv]
      rw [h_prod_pdf, hA_det_abs, Real.sqrt_eq_rpow, ← Real.rpow_neg (hS_pd.det_pos.le)]
      ring
    · exact (ENNReal.measurable_ofReal.comp
        (Finset.measurable_prod Finset.univ fun i _ =>
          (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))).comp eA.symm.measurable
  -- Now compose with WithLp.toLp 2 and (m + ·)
  have hT_comp : (fun z : Fin n → ℝ =>
      m + toEuclideanCLM (𝕜 := ℝ) (Q * diagonal (fun i => √(lam i))) (WithLp.toLp 2 z)) =
      (fun x : EuclideanSpace ℝ (Fin n) => m + x) ∘
        (@WithLp.toLp 2 (Fin n → ℝ)) ∘ (fun z : Fin n → ℝ => A *ᵥ z) := by
    ext z i; rfl
  rw [h_eq, hT_comp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), h_map_A]
  -- Both (toLp 2) and (m + ·) are MeasurableEquivs preserving volume!
  have h_toLp : ((volume : Measure (Fin n → ℝ)).withDensity (fun y =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (S.det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ S⁻¹ *ᵥ y))))).map (@WithLp.toLp 2 (Fin n → ℝ)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (fun x =>
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (S.det) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(1 / 2 : ℝ) * (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp)))) := by
    let eLp : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
      { toFun := WithLp.toLp 2
        invFun := WithLp.ofLp
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := Continuous.measurable (by continuity)
        measurable_invFun := Continuous.measurable (by continuity) }
    have h_mp : MeasurePreserving eLp volume volume := PiLp.volume_preserving_toLp (Fin n)
    change Measure.map eLp _ = _
    rw [map_withDensity_measurableEquiv _ eLp (by fun_prop), h_mp.map_eq]
    rfl
  rw [h_toLp]
  let eAdd : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.addLeft m
  have h_mp_add : MeasurePreserving eAdd volume volume := measurePreserving_add_left volume m
  change Measure.map eAdd _ = _
  rw [map_withDensity_measurableEquiv _ eAdd (by fun_prop), h_mp_add.map_eq]
  congr 1
  ext x
  simp [eAdd, sub_eq_neg_add, add_comm]

end GaussianMeasureStructure
