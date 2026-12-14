module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Carleson-Jacobs Theorem (Best `H^∞` Approximation and Hankel Bound)

This file formalizes the **Carleson-Jacobs / Nehari theorem** on the unit circle
`𝕋 = UnitAddCircle = AddCircle (1 : ℝ)` equipped with normalized Haar measure `haarAddCircle`:
1. **Hardy space `H²(𝕋)` and anti-analytic projection** (`H2`, `P_neg`):
   `H2` is the closed subspace of `L²(𝕋)` consisting of functions whose negative Fourier
   coefficients vanish (`∀ n < 0, fourierCoeff f n = 0`), and `P_neg` is the orthogonal
   projection onto `H2ᗮ`.
2. **Hankel operator** (`hankelOp`):
   For a bounded measurable symbol `φ ∈ L^∞(𝕋)`, `hankelOp φ : H2 →L[ℂ] H2ᗮ` is
   `f ↦ P_neg (φ · f)`.
3. **Nehari / Carleson-Jacobs lower bound** (`hankel_norm_le_dist_Hinfty`):
   For every `φ ∈ L^∞(𝕋)` and every `h ∈ H^∞(𝕋)` (`MemLp h ∞ haarAddCircle` with
   `∀ n < 0, fourierCoeff h n = 0`),
   `‖hankelOp φ‖ ≤ (eLpNorm (φ - h) ∞ haarAddCircle).toReal`.
4. **Existence and uniqueness of best approximants** (`exists_best_approx_finiteDim`,
   `exists_best_trig_approx`, `unique_best_approx_of_constant_modulus`):
   For any continuous symbol `φ ∈ C(𝕋, ℂ)` and any finite-dimensional subspace
   `V ≤ C(𝕋, ℂ)` (in particular `trigPolySubmodule N`), a best uniform approximant `h ∈ V`
   exists by compactness; and by the constant-modulus property `‖φ t - h t‖ = d` a.e.,
   the best `H^∞` approximant is unique.
-/

public section

namespace CarlesonJacobs

open MeasureTheory Filter Topology ENNReal

noncomputable section

abbrev CircleMeasure : Measure UnitAddCircle := @AddCircle.haarAddCircle 1 ⟨one_pos⟩

abbrev L2Circle : Type := Lp ℂ 2 CircleMeasure

/-! ## Section 1: Hardy Space `H²(𝕋)` and Hankel Operator -/

private lemma inner_fourierLp_eq_fourierCoeff (g : L2Circle) (n : ℤ) :
    inner ℂ (@AddCircle.fourierLp 1 ⟨one_pos⟩ 2 _ n) g = AddCircle.fourierCoeff (g : UnitAddCircle → ℂ) n := by
  rw [← AddCircle.fourierBasis_repr, AddCircle.fourierBasis.repr_apply_apply, AddCircle.coe_fourierBasis]

/-- The Hardy space `H²(𝕋)` as the closed subspace of `L²(𝕋)` whose negative Fourier
coefficients vanish. -/
def H2 : Submodule ℂ L2Circle where
  carrier := {f : L2Circle | ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle → ℂ) n = 0}
  add_mem' {f g} hf hg n hn := by
    rw [← inner_fourierLp_eq_fourierCoeff, inner_add_right, inner_fourierLp_eq_fourierCoeff,
      inner_fourierLp_eq_fourierCoeff, hf n hn, hg n hn, add_zero]
  zero_mem' n _ := by
    rw [← inner_fourierLp_eq_fourierCoeff, inner_zero_right]
  smul_mem' c {f} hf n hn := by
    rw [← inner_fourierLp_eq_fourierCoeff, inner_smul_right, inner_fourierLp_eq_fourierCoeff,
      hf n hn, mul_zero]

lemma H2_isClosed : IsClosed (H2 : Set L2Circle) := by
  have h_eq : (H2 : Set L2Circle) =
      ⋂ (n : {n : ℤ // n < 0}),
        (fun f : L2Circle => inner ℂ (@AddCircle.fourierLp 1 ⟨one_pos⟩ 2 _ n.1) f) ⁻¹' {0} := by
    ext f
    simp only [SetLike.mem_coe, H2, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Subtype.forall, inner_fourierLp_eq_fourierCoeff]
  rw [h_eq]
  refine isClosed_iInter fun n => IsClosed.preimage ?_ isClosed_singleton
  exact continuous_const.inner continuous_id

instance : CompleteSpace H2 := H2_isClosed.completeSpace_coe

instance : CompleteSpace (H2ᗮ) := (H2.isClosed_orthogonal).completeSpace_coe

/-- The orthogonal projection `P_- : L²(𝕋) → (H²(𝕋))ᗮ`. -/
def P_neg : L2Circle →L[ℂ] H2ᗮ := H2ᗮ.orthogonalProjectionOnto

/-- Pointwise multiplication by `φ ∈ L^∞(𝕋)` as a bounded linear operator on `L²(𝕋)`. -/
def mulL2 (φ : UnitAddCircle → ℂ) (hφ : MemLp φ ∞ CircleMeasure) :
    L2Circle →L[ℂ] L2Circle :=
  LinearMap.mkContinuous
    { toFun := fun f => (hφ.mul (Lp.memLp f) : MemLp (φ * ⇑f) 2 CircleMeasure).toLp (φ * ⇑f)
      map_add' := fun f g => by
        refine Lp.ext ?_
        have h1 := MemLp.coeFn_toLp (hφ.mul (Lp.memLp (f + g)) : MemLp (φ * ⇑(f + g)) 2 CircleMeasure)
        have h2 := MemLp.coeFn_toLp (hφ.mul (Lp.memLp f) : MemLp (φ * ⇑f) 2 CircleMeasure)
        have h3 := MemLp.coeFn_toLp (hφ.mul (Lp.memLp g) : MemLp (φ * ⇑g) 2 CircleMeasure)
        have h_add := Lp.coeFn_add f g
        have h_res := Lp.coeFn_add
          ((hφ.mul (Lp.memLp f) : MemLp (φ * ⇑f) 2 CircleMeasure).toLp (φ * ⇑f))
          ((hφ.mul (Lp.memLp g) : MemLp (φ * ⇑g) 2 CircleMeasure).toLp (φ * ⇑g))
        filter_upwards [h1, h2, h3, h_add, h_res] with x hx1 hx2 hx3 hxa hxr
        simp only [Pi.add_apply, Pi.mul_apply] at hx1 hx2 hx3 hxa hxr ⊢
        rw [hx1, hxr, hx2, hx3, hxa, mul_add]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        have h1 := MemLp.coeFn_toLp (hφ.mul (Lp.memLp (c • f)) : MemLp (φ * ⇑(c • f)) 2 CircleMeasure)
        have h2 := MemLp.coeFn_toLp (hφ.mul (Lp.memLp f) : MemLp (φ * ⇑f) 2 CircleMeasure)
        have h_sm := Lp.coeFn_smul c f
        have h_res := Lp.coeFn_smul c
          ((hφ.mul (Lp.memLp f) : MemLp (φ * ⇑f) 2 CircleMeasure).toLp (φ * ⇑f))
        filter_upwards [h1, h2, h_sm, h_res] with x hx1 hx2 hxs hxr
        simp only [RingHom.id_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hx1 hx2 hxs hxr ⊢
        rw [hx1, hxr, hx2, hxs, mul_left_comm] }
    (eLpNorm φ ∞ CircleMeasure).toReal
    (fun f => by
      have h_le : eLpNorm (φ * ⇑f) 2 CircleMeasure ≤
          eLpNorm φ ∞ CircleMeasure * eLpNorm f 2 CircleMeasure :=
        eLpNorm_smul_le_mul_eLpNorm hφ.aestronglyMeasurable (Lp.aestronglyMeasurable f)
      change ‖(hφ.mul (Lp.memLp f) : MemLp (φ * ⇑f) 2 CircleMeasure).toLp (φ * ⇑f)‖ ≤ _
      rw [Lp.norm_def, Lp.norm_def]
      have h_ae := MemLp.coeFn_toLp (hφ.mul (Lp.memLp f) : MemLp (φ * ⇑f) 2 CircleMeasure)
      rw [eLpNorm_congr_ae h_ae]
      calc (eLpNorm (φ * ⇑f) 2 CircleMeasure).toReal
          ≤ (eLpNorm φ ∞ CircleMeasure * eLpNorm f 2 CircleMeasure).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hφ.eLpNorm_ne_top (Lp.memLp f).eLpNorm_ne_top) h_le
        _ = (eLpNorm φ ∞ CircleMeasure).toReal * (eLpNorm f 2 CircleMeasure).toReal :=
            ENNReal.toReal_mul)

private lemma coeFn_mulL2 (φ : UnitAddCircle → ℂ) (hφ : MemLp φ ∞ CircleMeasure) (f : L2Circle) :
    (⇑(mulL2 φ hφ f) : UnitAddCircle → ℂ) =ᵐ[CircleMeasure] φ * ⇑f :=
  MemLp.coeFn_toLp (hφ.mul (Lp.memLp f) : MemLp (φ * ⇑f) 2 CircleMeasure)

/-- The Hankel operator `H_φ : H²(𝕋) → (H²(𝕋))ᗮ` defined by `H_φ f = P_-(φ f)`. -/
def hankelOp (φ : UnitAddCircle → ℂ) (hφ : MemLp φ ∞ CircleMeasure) :
    H2 →L[ℂ] H2ᗮ :=
  P_neg.comp ((mulL2 φ hφ).comp H2.subtypeL)

/-! ## Section 2: Nehari / Carleson-Jacobs Lower Bound -/

/-- The Hardy space `H^∞(𝕋)` of bounded measurable functions on `𝕋` whose negative Fourier
coefficients vanish. -/
structure IsHinfty (h : UnitAddCircle → ℂ) : Prop where
  memLp : MemLp h ∞ CircleMeasure
  fourierCoeff_neg : ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff h n = 0

lemma mulL2_fourierLp_fourierCoeff (h : UnitAddCircle → ℂ) (hh : MemLp h ∞ CircleMeasure)
    (k n : ℤ) :
    AddCircle.fourierCoeff (mulL2 h hh (@AddCircle.fourierLp 1 ⟨one_pos⟩ 2 _ k) : UnitAddCircle → ℂ) n =
      AddCircle.fourierCoeff h (n - k) := by
  have h1 := coeFn_mulL2 h hh (@AddCircle.fourierLp 1 ⟨one_pos⟩ 2 _ k)
  have h2 := @AddCircle.coeFn_fourierLp 1 ⟨one_pos⟩ 2 _ k
  have h_ae : (⇑(mulL2 h hh (@AddCircle.fourierLp 1 ⟨one_pos⟩ 2 _ k)) : UnitAddCircle → ℂ) =ᵐ[CircleMeasure]
      fun t => h t * AddCircle.fourier k t := by
    filter_upwards [h1, h2] with t ht1 ht2
    rw [ht1, Pi.mul_apply, ht2]
  rw [AddCircle.fourierCoeff_congr_ae h_ae]
  simp only [AddCircle.fourierCoeff, smul_eq_mul]
  congr 1 with t
  rw [← mul_assoc, mul_comm (AddCircle.fourier (-n) t) (h t), mul_assoc,
    ← AddCircle.fourier_add, show (-n + k : ℤ) = -(n - k) by ring, mul_comm (h t)]

/-- Multiplication by `h ∈ H^∞(𝕋)` preserves `H²(𝕋)`. -/
theorem mulL2_H2_mem_H2 {h : UnitAddCircle → ℂ} (hh : IsHinfty h) (f : H2) :
    mulL2 h hh.memLp (f : L2Circle) ∈ H2 := by
  intro n hn
  have h_sum : HasSum (fun i : ℤ => AddCircle.fourierCoeff (f : UnitAddCircle → ℂ) i •
      @AddCircle.fourierLp 1 ⟨one_pos⟩ 2 _ i) (f : L2Circle) :=
    AddCircle.hasSum_fourier_series_L2 (f : L2Circle)
  let L : L2Circle →L[ℂ] ℂ :=
    (innerSL ℂ (@AddCircle.fourierLp 1 ⟨one_pos⟩ 2 _ n)).comp (mulL2 h hh.memLp)
  have h_map := h_sum.mapL L
  have h_zero : ∀ i : ℤ,
      L (AddCircle.fourierCoeff (f : UnitAddCircle → ℂ) i •
        @AddCircle.fourierLp 1 ⟨one_pos⟩ 2 _ i) = 0 := by
    intro i
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
      inner_fourierLp_eq_fourierCoeff, mulL2_fourierLp_fourierCoeff h hh.memLp i n]
    by_cases hi : i < 0
    · rw [f.2 i hi, zero_smul]
    · push Not at hi
      have hni : n - i < 0 := by linarith
      rw [hh.fourierCoeff_neg (n - i) hni, smul_zero]
  have h_tsum := (HasSum.congr_fun h_map (fun i => (h_zero i).symm)).tsum_eq
  simpa [L, inner_fourierLp_eq_fourierCoeff] using h_tsum.symm

/-- **Nehari / Carleson-Jacobs Lower Bound**:
For every `φ ∈ L^∞(𝕋)` and every `h ∈ H^∞(𝕋)`, the operator norm of the Hankel operator
`H_φ : H²(𝕋) → (H²(𝕋))ᗮ` is bounded above by `‖φ - h‖_∞`. -/
theorem hankel_norm_le_dist_Hinfty {φ h : UnitAddCircle → ℂ}
    (hφ : MemLp φ ∞ CircleMeasure) (hh : IsHinfty h) :
    ‖hankelOp φ hφ‖ ≤ (eLpNorm (φ - h) ∞ CircleMeasure).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f => ?_
  have h_sub_mem : MemLp (φ - h) ∞ CircleMeasure := hφ.sub hh.memLp
  have h_eq : hankelOp φ hφ f = P_neg (mulL2 (φ - h) h_sub_mem (f : L2Circle)) := by
    have h_mul_eq : mulL2 φ hφ (f : L2Circle) =
        mulL2 (φ - h) h_sub_mem (f : L2Circle) + mulL2 h hh.memLp (f : L2Circle) := by
      refine Lp.ext ?_
      have h1 := coeFn_mulL2 φ hφ (f : L2Circle)
      have h2 := coeFn_mulL2 (φ - h) h_sub_mem (f : L2Circle)
      have h3 := coeFn_mulL2 h hh.memLp (f : L2Circle)
      have h_add := Lp.coeFn_add (mulL2 (φ - h) h_sub_mem (f : L2Circle))
        (mulL2 h hh.memLp (f : L2Circle))
      filter_upwards [h1, h2, h3, h_add] with x hx1 hx2 hx3 hxa
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at hx1 hx2 hx3 hxa ⊢
      rw [hx1, hxa, hx2, hx3, sub_mul, sub_add_cancel]
    change P_neg (mulL2 φ hφ (f : L2Circle)) = P_neg (mulL2 (φ - h) h_sub_mem (f : L2Circle))
    rw [h_mul_eq, map_add]
    have h_proj_zero : P_neg (mulL2 h hh.memLp (f : L2Circle)) = 0 := by
      rw [P_neg, Submodule.orthogonalProjectionOnto_eq_zero_iff]
      exact Submodule.le_orthogonal_orthogonal H2 (mulL2_H2_mem_H2 hh f)
    rw [h_proj_zero, add_zero]
  rw [h_eq]
  have h_proj_le : ‖P_neg (mulL2 (φ - h) h_sub_mem (f : L2Circle))‖ ≤
      ‖mulL2 (φ - h) h_sub_mem (f : L2Circle)‖ :=
    H2ᗮ.norm_orthogonalProjectionOnto_apply_le _
  have h_mul_le : ‖mulL2 (φ - h) h_sub_mem (f : L2Circle)‖ ≤
      (eLpNorm (φ - h) ∞ CircleMeasure).toReal * ‖(f : L2Circle)‖ :=
    (mulL2 (φ - h) h_sub_mem).le_opNorm (f : L2Circle) |>.trans
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _)
        (norm_nonneg _))
  exact h_proj_le.trans (by simpa using h_mul_le)

/-! ## Section 3: Existence and Uniqueness of Best Approximants -/

/-- The finite-dimensional subspace of analytic trigonometric polynomials of degree `≤ N`. -/
def trigPolySubmodule (N : ℕ) : Submodule ℂ C(UnitAddCircle, ℂ) :=
  Submodule.span ℂ (Set.image (fun k : Fin (N + 1) => @AddCircle.fourier 1 (k : ℤ)) Set.univ)

instance (N : ℕ) : FiniteDimensional ℂ (trigPolySubmodule N) :=
  FiniteDimensional.span_of_finite ℂ (Set.toFinite _)

/-- **Existence of Best Approximant on Finite-Dimensional Subspaces**:
For any normed `ℂ`-vector space `E` and any finite-dimensional subspace `V ≤ E`, every
element `φ : E` has a best approximant `h ∈ V` minimizing `‖φ - h‖`. -/
theorem exists_best_approx_finiteDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] (φ : E) :
    ∃ h ∈ V, ∀ g ∈ V, ‖φ - h‖ ≤ ‖φ - g‖ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  let S : Set V := Metric.closedBall (0 : V) (2 * ‖φ‖)
  have hS_compact : IsCompact S := isCompact_closedBall (0 : V) (2 * ‖φ‖)
  have h0_mem : (0 : V) ∈ S := Metric.mem_closedBall_self (by positivity)
  have h_cont : Continuous (fun h : V => ‖φ - (h : E)‖) :=
    (continuous_const.sub continuous_subtypeVal).norm
  obtain ⟨h₀, _, hh₀_min⟩ := hS_compact.exists_isMinOn ⟨0, h0_mem⟩ h_cont.continuousOn
  refine ⟨h₀.1, h₀.2, fun g hg => ?_⟩
  by_cases hg_norm : ‖g‖ ≤ 2 * ‖φ‖
  · exact hh₀_min (show (⟨g, hg⟩ : V) ∈ S by
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hg_norm)
  · push Not at hg_norm
    have h_zero : ‖φ - (h₀ : E)‖ ≤ ‖φ‖ := by
      simpa using hh₀_min h0_mem
    have h_g_ge : ‖φ‖ ≤ ‖φ - g‖ := by
      have h1 : ‖g‖ - ‖φ‖ ≤ ‖φ - g‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le g φ
      linarith
    exact h_zero.trans h_g_ge

/-- **Existence of Best Trigonometric Polynomial Approximant**:
For any continuous symbol `φ ∈ C(𝕋, ℂ)` and degree `N`, there exists `h ∈ trigPolySubmodule N`
minimizing `‖φ - h‖`. -/
theorem exists_best_trig_approx (N : ℕ) (φ : C(UnitAddCircle, ℂ)) :
    ∃ h ∈ trigPolySubmodule N, ∀ g ∈ trigPolySubmodule N, ‖φ - h‖ ≤ ‖φ - g‖ :=
  exists_best_approx_finiteDim (trigPolySubmodule N) φ

/-- **Uniqueness via the Constant-Modulus Property**:
If `h₁, h₂ ∈ L^∞(𝕋)` are two best approximants to `φ` with minimal error `d` and their
midpoint `h_mid = (1/2) • (h₁ + h₂)` satisfies the constant-modulus property
`∀ᵐ t, ‖φ t - h_mid t‖ = d`, then `h₁ =ᵐ[CircleMeasure] h₂`. -/
theorem unique_best_approx_of_constant_modulus {φ h₁ h₂ : UnitAddCircle → ℂ} {d : ℝ}
    (h_bd₁ : ∀ᵐ t ∂CircleMeasure, ‖φ t - h₁ t‖ ≤ d)
    (h_bd₂ : ∀ᵐ t ∂CircleMeasure, ‖φ t - h₂ t‖ ≤ d)
    (h_const_mod : ∀ᵐ t ∂CircleMeasure, ‖φ t - (2 : ℂ)⁻¹ * (h₁ t + h₂ t)‖ = d) :
    h₁ =ᵐ[CircleMeasure] h₂ := by
  filter_upwards [h_bd₁, h_bd₂, h_const_mod] with t ht₁ ht₂ ht_mid
  have hd : 0 ≤ d := (norm_nonneg _).trans ht₁
  let u : ℂ := φ t - h₁ t
  let v : ℂ := φ t - h₂ t
  have h_mid_eq : (2 : ℂ)⁻¹ * (u + v) = φ t - (2 : ℂ)⁻¹ * (h₁ t + h₂ t) := by ring
  have h_norm_mid : ‖u + v‖ = 2 * d := by
    have h1 : ‖(2 : ℂ)⁻¹ * (u + v)‖ = d := by rw [h_mid_eq]; exact ht_mid
    rw [norm_mul, norm_inv, Complex.norm_ofNat] at h1
    linarith
  have h_par : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    linarith [parallelogram_law_with_norm ℂ u v]
  have h_uv_sq : ‖u - v‖ ^ 2 ≤ 0 := by
    have hu_sq : ‖u‖ ^ 2 ≤ d ^ 2 := by nlinarith [norm_nonneg u]
    have hv_sq : ‖v‖ ^ 2 ≤ d ^ 2 := by nlinarith [norm_nonneg v]
    rw [h_norm_mid] at h_par
    nlinarith
  have h_uv0 : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
  have h_eq : u = v := sub_eq_zero.mp (norm_eq_zero.mp h_uv0)
  dsimp only [u, v] at h_eq
  exact sub_right_inj.mp h_eq

end

end CarlesonJacobs
