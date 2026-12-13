module

public import Mathlib

/-!
# Kantorovich's Theorem (Newton's Method)

This file formalizes the Newton-Kantorovich theorem (`Q2226698`) on a real Banach space `E`:
for a `C¹` map `F : E → E` with invertible derivative `DF(x₀)`, `‖DF(x₀)⁻¹ F(x₀)‖ ≤ η`,
Lipschitz bound `‖DF(x₀)⁻¹ (DF(x) - DF(y))‖ ≤ K ‖x - y‖` on `Metric.closedBall x₀ r`,
and the Kantorovich condition `K * η ≤ 1 / 2` with `r ≥ t* = (1 - √(1 - 2 K η)) / K`,
the Newton iteration `x_{n+1} = x_n - DF(x_n)⁻¹ F(x_n)` is well-defined in `closedBall x₀ t*`,
converges to a root `x*` of `F`, satisfies the majorant error bound `‖x* - x_n‖ ≤ t* - t_n`,
and `x*` is unique in `closedBall x₀ t*` whenever `K * η < 1 / 2`.
-/

public section

namespace Kantorovich

open Filter Metric

section Majorant

/-- The Kantorovich scalar majorant quadratic `φ(t) = (K / 2) t² - t + η`. -/
noncomputable def majorantPoly (K η t : ℝ) : ℝ :=
  (K / 2) * t ^ 2 - t + η

/-- The smaller root `t* = (1 - √(1 - 2 K η)) / K` of the Kantorovich majorant quadratic. -/
noncomputable def tStar (K η : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 2 * K * η)) / K

/-- The Kantorovich majorant sequence `t_0 = 0`, `t_{n+1} = t_n - φ(t_n) / (K t_n - 1)`. -/
noncomputable def majorantSeq (K η : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let t := majorantSeq K η n
    t + majorantPoly K η t / (1 - K * t)

lemma majorantPoly_tStar {K η : ℝ} (hK : K ≠ 0) (hcond : 2 * K * η ≤ 1) :
    majorantPoly K η (tStar K η) = 0 := by
  have h1 : 0 ≤ 1 - 2 * K * η := sub_nonneg.mpr hcond
  have hsq : Real.sqrt (1 - 2 * K * η) ^ 2 = 1 - 2 * K * η := Real.sq_sqrt h1
  unfold majorantPoly tStar
  have hnum : K / 2 * ((1 - Real.sqrt (1 - 2 * K * η)) / K) ^ 2 -
      (1 - Real.sqrt (1 - 2 * K * η)) / K + η =
      ((1 - Real.sqrt (1 - 2 * K * η)) ^ 2 - 2 * (1 - Real.sqrt (1 - 2 * K * η)) + 2 * K * η) /
        (2 * K) := by
    field_simp
  rw [hnum]
  exact div_eq_zero_iff.mpr (Or.inl (by
    linarith [hsq, (by ring : (1 - Real.sqrt (1 - 2 * K * η)) ^ 2 =
      1 - 2 * Real.sqrt (1 - 2 * K * η) + Real.sqrt (1 - 2 * K * η) ^ 2)]))

lemma tStar_nonneg {K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η) (_hcond : K * η ≤ 1 / 2) :
    0 ≤ tStar K η := by
  unfold tStar
  apply div_nonneg _ hK.le
  rw [sub_nonneg]
  have hle : 1 - 2 * K * η ≤ 1 := by linarith [mul_nonneg hK.le hη]
  exact Real.sqrt_le_one.mpr hle

lemma tStar_le_inv {K η : ℝ} (hK : 0 < K) :
    tStar K η ≤ 1 / K := by
  unfold tStar
  apply div_le_div_of_nonneg_right _ hK.le
  linarith [Real.sqrt_nonneg (1 - 2 * K * η)]

lemma tStar_lt_inv_of_lt {K η : ℝ} (hK : 0 < K) (hcond : K * η < 1 / 2) :
    tStar K η < 1 / K := by
  unfold tStar
  apply div_lt_div_of_pos_right _ hK
  have hpos : 0 < Real.sqrt (1 - 2 * K * η) := Real.sqrt_pos.mpr (by linarith)
  linarith

lemma majorantPoly_pos_of_lt_tStar {K η t : ℝ} (hK : 0 < K) (_hη : 0 ≤ η)
    (hcond : K * η ≤ 1 / 2) (_ht0 : 0 ≤ t) (ht : t < tStar K η) :
    0 < majorantPoly K η t := by
  have hts : majorantPoly K η (tStar K η) = 0 :=
    majorantPoly_tStar hK.ne' (by linarith)
  have hts_le : tStar K η ≤ 1 / K := tStar_le_inv hK
  have hdiff : majorantPoly K η t - majorantPoly K η (tStar K η) =
      (tStar K η - t) * (1 - (K / 2) * (t + tStar K η)) := by
    unfold majorantPoly
    ring
  rw [hts, sub_zero] at hdiff
  rw [hdiff]
  refine mul_pos (sub_pos.mpr ht) ?_
  have hsum : t + tStar K η < 2 * (1 / K) := by linarith
  have hmul : (K / 2) * (t + tStar K η) < (K / 2) * (2 * (1 / K)) :=
    mul_lt_mul_of_pos_left hsum (by linarith)
  have hcalc : (K / 2) * (2 * (1 / K)) = 1 := by field_simp
  linarith

lemma tStar_sub_majorantSeq_step {K η t : ℝ} (hK : 0 < K) (hcond : K * η ≤ 1 / 2)
    (h1Kt : 1 - K * t ≠ 0) :
    tStar K η - (t + majorantPoly K η t / (1 - K * t)) =
      (K / (2 * (1 - K * t))) * (tStar K η - t) ^ 2 := by
  have hts : majorantPoly K η (tStar K η) = 0 :=
    majorantPoly_tStar hK.ne' (by linarith)
  have hpoly : majorantPoly K η t =
      (1 - K * t) * (tStar K η - t) - (K / 2) * (tStar K η - t) ^ 2 := by
    have h0 : (K / 2) * tStar K η ^ 2 - tStar K η + η = 0 := hts
    unfold majorantPoly
    linarith [h0, (by ring : (1 - K * t) * (tStar K η - t) - (K / 2) * (tStar K η - t) ^ 2 =
      (K / 2) * t ^ 2 - t - ((K / 2) * tStar K η ^ 2 - tStar K η))]
  rw [hpoly]
  have h1Kt' : 1 - t * K ≠ 0 := by rwa [mul_comm]
  field_simp [h1Kt, h1Kt']
  ring

lemma majorantSeq_props {K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η) (hcond : K * η ≤ 1 / 2) :
    ∀ n,
      0 ≤ majorantSeq K η n ∧
      majorantSeq K η n ≤ majorantSeq K η (n + 1) ∧
      majorantSeq K η n ≤ tStar K η ∧
      K * majorantSeq K η n < 1 ∧
      tStar K η - majorantSeq K η (n + 1) ≤ (1 / 2) * (tStar K η - majorantSeq K η n) := by
  by_cases hη0 : η = 0
  · subst hη0
    have hts0 : tStar K 0 = 0 := by
      unfold tStar
      simp
    have hseq0 : ∀ n, majorantSeq K 0 n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp [majorantSeq, ih, majorantPoly]
    intro n
    simp [hseq0, hts0]
  · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    have hts_pos : 0 < tStar K η := by
      unfold tStar
      apply div_pos _ hK
      have hlt : 1 - 2 * K * η < 1 := by linarith [mul_pos hK hη_pos]
      have hsq : Real.sqrt (1 - 2 * K * η) < 1 := by
        conv_rhs => rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by linarith) hlt
      linarith
    have hts_le : tStar K η ≤ 1 / K := tStar_le_inv hK
    have hstrict : ∀ n, 0 ≤ majorantSeq K η n ∧ majorantSeq K η n < tStar K η := by
      intro n
      induction n with
      | zero => exact ⟨le_rfl, hts_pos⟩
      | succ n ih =>
        rcases ih with ⟨h0, hlt⟩
        have hKt : K * majorantSeq K η n < 1 := by
          have : majorantSeq K η n < 1 / K := lt_of_lt_of_le hlt hts_le
          calc
            K * majorantSeq K η n < K * (1 / K) := mul_lt_mul_of_pos_left this hK
            _ = 1 := mul_one_div_cancel hK.ne'
        have h1Kt : 0 < 1 - K * majorantSeq K η n := sub_pos.mpr hKt
        have hpoly : 0 < majorantPoly K η (majorantSeq K η n) :=
          majorantPoly_pos_of_lt_tStar hK hη hcond h0 hlt
        constructor
        · change 0 ≤ majorantSeq K η n + majorantPoly K η (majorantSeq K η n) / (1 - K * majorantSeq K η n)
          exact add_nonneg h0 (div_nonneg hpoly.le h1Kt.le)
        · rw [← sub_pos]
          change 0 < tStar K η - (majorantSeq K η n + majorantPoly K η (majorantSeq K η n) / (1 - K * majorantSeq K η n))
          rw [tStar_sub_majorantSeq_step hK hcond h1Kt.ne']
          exact mul_pos (div_pos hK (by linarith)) (sq_pos_of_pos (sub_pos.mpr hlt))
    intro n
    rcases hstrict n with ⟨h0, hlt⟩
    have hKt : K * majorantSeq K η n < 1 := by
      have : majorantSeq K η n < 1 / K := lt_of_lt_of_le hlt hts_le
      calc
        K * majorantSeq K η n < K * (1 / K) := mul_lt_mul_of_pos_left this hK
        _ = 1 := mul_one_div_cancel hK.ne'
    have h1Kt : 0 < 1 - K * majorantSeq K η n := sub_pos.mpr hKt
    have hpoly : 0 < majorantPoly K η (majorantSeq K η n) :=
      majorantPoly_pos_of_lt_tStar hK hη hcond h0 hlt
    refine ⟨h0, ?_, hlt.le, hKt, ?_⟩
    · change majorantSeq K η n ≤ majorantSeq K η n + majorantPoly K η (majorantSeq K η n) / (1 - K * majorantSeq K η n)
      exact le_add_of_nonneg_right (div_nonneg hpoly.le h1Kt.le)
    · change tStar K η - (majorantSeq K η n + majorantPoly K η (majorantSeq K η n) / (1 - K * majorantSeq K η n)) ≤
        (1 / 2) * (tStar K η - majorantSeq K η n)
      rw [tStar_sub_majorantSeq_step hK hcond h1Kt.ne']
      have hKdiff : K * (tStar K η - majorantSeq K η n) ≤ 1 - K * majorantSeq K η n := by
        have hKts : K * tStar K η ≤ 1 := by
          calc
            K * tStar K η ≤ K * (1 / K) := mul_le_mul_of_nonneg_left hts_le hK.le
            _ = 1 := mul_one_div_cancel hK.ne'
        linarith
      have hratio : K * (tStar K η - majorantSeq K η n) / (2 * (1 - K * majorantSeq K η n)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      calc
        K / (2 * (1 - K * majorantSeq K η n)) * (tStar K η - majorantSeq K η n) ^ 2
            = (K * (tStar K η - majorantSeq K η n) / (2 * (1 - K * majorantSeq K η n))) *
              (tStar K η - majorantSeq K η n) := by ring
        _ ≤ (1 / 2) * (tStar K η - majorantSeq K η n) :=
          mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hlt.le)

lemma majorantSeq_error_bound {K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η) (hcond : K * η ≤ 1 / 2)
    (n : ℕ) :
    tStar K η - majorantSeq K η n ≤ (1 / 2) ^ n * tStar K η := by
  induction n with
  | zero =>
    simp [majorantSeq]
  | succ n ih =>
    have hstep := (majorantSeq_props hK hη hcond n).2.2.2.2
    calc
      tStar K η - majorantSeq K η (n + 1) ≤ (1 / 2) * (tStar K η - majorantSeq K η n) := hstep
      _ ≤ (1 / 2) * ((1 / 2) ^ n * tStar K η) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2) ^ (n + 1) * tStar K η := by ring

lemma majorantSeq_mono {K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η) (hcond : K * η ≤ 1 / 2) :
    Monotone (majorantSeq K η) :=
  monotone_nat_of_le_succ fun n => (majorantSeq_props hK hη hcond n).2.1

end Majorant

section BanachHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If `‖id - A‖ ≤ c < 1` in `E →L[ℝ] E`, then `A` is invertible with `‖A⁻¹‖ ≤ (1 - c)⁻¹`. -/
lemma invert_of_norm_id_sub_le {A : E →L[ℝ] E} {c : ℝ} (hc : c < 1)
    (hA : ‖ContinuousLinearMap.id ℝ E - A‖ ≤ c) :
    ∃ Ainv : E →L[ℝ] E,
      A.comp Ainv = ContinuousLinearMap.id ℝ E ∧
      Ainv.comp A = ContinuousLinearMap.id ℝ E ∧
      ‖Ainv‖ ≤ (1 - c)⁻¹ := by
  have hlt : ‖ContinuousLinearMap.id ℝ E - A‖ < 1 := lt_of_le_of_lt hA hc
  let u := Units.oneSub (ContinuousLinearMap.id ℝ E - A) hlt
  have hu_val : (u : E →L[ℝ] E) = A := by
    change (1 : E →L[ℝ] E) - (1 - A) = A
    exact sub_sub_cancel _ _
  let Ainv : E →L[ℝ] E := (u⁻¹ : (E →L[ℝ] E)ˣ)
  have hR : A.comp Ainv = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.mul_def, ← hu_val]
    exact u.mul_inv
  have hL : Ainv.comp A = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.mul_def, ← hu_val]
    exact u.inv_mul
  have hnorm : ‖Ainv‖ ≤ (1 - c)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr hc.le)) fun v => ?_
    have hv : Ainv v = v + (ContinuousLinearMap.id ℝ E - A) (Ainv v) := by
      have hcomp := congrArg (fun T : E →L[ℝ] E => T v) hR
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
      change Ainv v = v + (Ainv v - A (Ainv v))
      rw [hcomp]
      abel
    have h1 : ‖Ainv v‖ ≤ ‖v‖ + ‖ContinuousLinearMap.id ℝ E - A‖ * ‖Ainv v‖ := by
      calc
        ‖Ainv v‖ = ‖v + (ContinuousLinearMap.id ℝ E - A) (Ainv v)‖ := congrArg norm hv
        _ ≤ ‖v‖ + ‖(ContinuousLinearMap.id ℝ E - A) (Ainv v)‖ := norm_add_le _ _
        _ ≤ ‖v‖ + ‖ContinuousLinearMap.id ℝ E - A‖ * ‖Ainv v‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖Ainv v‖ ≤ ‖v‖ + c * ‖Ainv v‖ := by
      calc
        ‖Ainv v‖ ≤ ‖v‖ + ‖ContinuousLinearMap.id ℝ E - A‖ * ‖Ainv v‖ := h1
        _ ≤ ‖v‖ + c * ‖Ainv v‖ := by
          gcongr
    have h3 : (1 - c) * ‖Ainv v‖ ≤ ‖v‖ := by linarith
    have h1c : 0 < 1 - c := sub_pos.mpr hc
    calc
      ‖Ainv v‖ = (1 - c)⁻¹ * ((1 - c) * ‖Ainv v‖) := by field_simp [h1c.ne']
      _ ≤ (1 - c)⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr h1c.le)
  exact ⟨Ainv, hR, hL, hnorm⟩

/-- Integral remainder bound for a `C¹` map with `K`-Lipschitz `T₀⁻¹ ∘ DF` on `closedBall x₀ r`. -/
lemma integral_remainder_bound {F : E → E} {DF : E → (E →L[ℝ] E)} {T₀ : E ≃L[ℝ] E}
    {x₀ : E} {r K : ℝ}
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivAt F (DF z) z)
    (hlip : ∀ z₁ ∈ closedBall x₀ r, ∀ z₂ ∈ closedBall x₀ r,
      ‖(T₀.symm : E →L[ℝ] E).comp (DF z₁ - DF z₂)‖ ≤ K * ‖z₁ - z₂‖)
    {x y : E} (hx : x ∈ closedBall x₀ r) (hy : y ∈ closedBall x₀ r) :
    ‖T₀.symm (F y - F x - DF x (y - x))‖ ≤ (K / 2) * ‖y - x‖ ^ 2 := by
  let g : E → E := fun z => T₀.symm (F z) - (T₀.symm : E →L[ℝ] E) (DF x z)
  have hg_eq : T₀.symm (F y - F x - DF x (y - x)) = g y - g x := by
    simp only [g, map_sub]
    abel
  rw [hg_eq]
  let γ : ℝ → E := fun s => x + s • (y - x)
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ closedBall x₀ r := by
    intro s hs
    have hconv : Convex ℝ (closedBall x₀ r) := convex_closedBall x₀ r
    have hseg : (1 - s) • x + s • y ∈ closedBall x₀ r :=
      hconv hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have heq : γ s = (1 - s) • x + s • y := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    exact hseg
  have hderiv_comp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => g (γ t))
        (((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x)) (y - x)) s := by
    intro s hs
    have hFs := hderiv (γ s) (hγ_mem s hs)
    have hgs : HasFDerivAt g ((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x)) (γ s) := by
      have h1 : HasFDerivAt (fun z => T₀.symm (F z))
          ((T₀.symm : E →L[ℝ] E).comp (DF (γ s))) (γ s) :=
        T₀.symm.hasFDerivAt.comp (γ s) hFs
      have h2 : HasFDerivAt (fun z => (T₀.symm : E →L[ℝ] E) (DF x z))
          ((T₀.symm : E →L[ℝ] E).comp (DF x)) (γ s) :=
        ((T₀.symm : E →L[ℝ] E).comp (DF x)).hasFDerivAt
      convert h1.sub h2 using 1
      exact ContinuousLinearMap.comp_sub (T₀.symm : E →L[ℝ] E) (DF (γ s)) (DF x)
    have hγs : HasDerivAt γ (y - x) s := by
      simpa [γ] using ((hasDerivAt_id s).smul_const (y - x)).const_add x
    exact hgs.comp_hasDerivAt s hγs
  have hcont_deriv : ContinuousOn
      (fun s => ((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x)) (y - x)) (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hDF_cont : ContinuousOn (fun s => (T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x))
        (Set.Icc 0 1) := by
      rw [Metric.continuousOn_iff]
      intro s hs ε hε
      have hK_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨ε / (max K 1 * (‖y - x‖ + 1)), div_pos hε (mul_pos hK_pos (by positivity)),
        fun t ht hdist => ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      have hsub : (T₀.symm : E →L[ℝ] E).comp (DF (γ t) - DF x) -
          (T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x) =
          (T₀.symm : E →L[ℝ] E).comp (DF (γ t) - DF (γ s)) := by
        ext v; simp
      rw [hsub]
      have hlip_ts := hlip (γ t) (hγ_mem t ht) (γ s) (hγ_mem s hs)
      have hγ_dist : ‖γ t - γ s‖ = |t - s| * ‖y - x‖ := by
        have : γ t - γ s = (t - s) • (y - x) := by
          simp only [γ, sub_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs]
      calc
        ‖(T₀.symm : E →L[ℝ] E).comp (DF (γ t) - DF (γ s))‖ ≤ K * ‖γ t - γ s‖ := hlip_ts
        _ = K * (|t - s| * ‖y - x‖) := by rw [hγ_dist]
        _ ≤ max K 1 * (|t - s| * (‖y - x‖ + 1)) := by
          gcongr
          · exact le_max_left _ _
          · linarith
        _ < max K 1 * ((ε / (max K 1 * (‖y - x‖ + 1))) * (‖y - x‖ + 1)) := by
          gcongr
          exact hdist
        _ = ε := by field_simp [hK_pos.ne', (show ‖y - x‖ + 1 ≠ 0 by positivity)]
    exact (hDF_cont.clm_apply continuousOn_const).domRestrict
  have hint : ∫ s in (0 : ℝ)..1,
      ((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x)) (y - x) = g y - g x := by
    have h01 : g (γ 1) - g (γ 0) = g y - g x := by
      simp [γ]
    rw [← h01]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv_comp s (by simpa [Set.uIcc_of_le zero_le_one] using hs))
      (hcont_deriv.intervalIntegrable_of_Icc zero_le_one)
  rw [← hint]
  have hnorm_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x)) (y - x)‖ ≤ s * (K * ‖y - x‖ ^ 2) := by
    intro s hs
    have hγs_sub : ‖γ s - x‖ = s * ‖y - x‖ := by
      have : γ s - x = s • (y - x) := by simp [γ]
      rw [this, norm_smul, Real.norm_of_nonneg hs.1]
    calc
      ‖((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x)) (y - x)‖
          ≤ ‖(T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x)‖ * ‖y - x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * ‖γ s - x‖) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (hlip (γ s) (hγ_mem s hs) x hx) (norm_nonneg _)
      _ = s * (K * ‖y - x‖ ^ 2) := by rw [hγs_sub]; ring
  calc
    ‖∫ s in (0 : ℝ)..1, ((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x)) (y - x)‖
        ≤ ∫ s in (0 : ℝ)..1, ‖((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x)) (y - x)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, s * (K * ‖y - x‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ hnorm_le
      · exact (hcont_deriv.norm).intervalIntegrable_of_Icc zero_le_one
      · exact (continuous_id.mul continuous_const).intervalIntegrable 0 1
    _ = (K / 2) * ‖y - x‖ ^ 2 := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
      ring

/-- **Newton-Kantorovich Theorem**: Under the Kantorovich condition `K * η ≤ 1 / 2` with
`r ≥ t* = (1 - √(1 - 2 K η)) / K`, there exists a Newton sequence `x n` in `closedBall x₀ t*`
converging to a root `x*` of `F` with majorant error bound `‖x* - x n‖ ≤ t* - t_n`, and `x*` is
the unique root in `closedBall x₀ t*` whenever `K * η < 1 / 2`. -/
theorem newton_kantorovich {F : E → E} {DF : E → (E →L[ℝ] E)} {T₀ : E ≃L[ℝ] E}
    {x₀ : E} {r K η : ℝ}
    (hT₀ : (T₀ : E →L[ℝ] E) = DF x₀)
    (hK : 0 < K) (hη : 0 ≤ η) (hcond : K * η ≤ 1 / 2) (hr : tStar K η ≤ r)
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivAt F (DF z) z)
    (hF₀ : ‖T₀.symm (F x₀)‖ ≤ η)
    (hlip : ∀ z₁ ∈ closedBall x₀ r, ∀ z₂ ∈ closedBall x₀ r,
      ‖(T₀.symm : E →L[ℝ] E).comp (DF z₁ - DF z₂)‖ ≤ K * ‖z₁ - z₂‖) :
    ∃ (x : ℕ → E) (xStar : E),
      x 0 = x₀ ∧
      xStar ∈ closedBall x₀ (tStar K η) ∧
      (∀ n, x n ∈ closedBall x₀ (tStar K η) ∧ ‖x n - x₀‖ ≤ majorantSeq K η n) ∧
      (∀ n, IsUnit (DF (x n)) ∧ DF (x n) (x (n + 1) - x n) = -F (x n)) ∧
      (∀ n, ‖x (n + 1) - x n‖ ≤ majorantSeq K η (n + 1) - majorantSeq K η n) ∧
      Tendsto x atTop (nhds xStar) ∧
      F xStar = 0 ∧
      (∀ n, ‖xStar - x n‖ ≤ tStar K η - majorantSeq K η n) ∧
      (∀ n, ‖xStar - x n‖ ≤ (1 / 2) ^ n * tStar K η) ∧
      (K * η < 1 / 2 → ∀ y ∈ closedBall x₀ (tStar K η), F y = 0 → y = xStar) := by
  classical
  have inv_at : ∀ z ∈ closedBall x₀ (tStar K η), K * ‖z - x₀‖ < 1 →
      ∃ G : E →L[ℝ] E,
        DF z * G = ContinuousLinearMap.id ℝ E ∧
        G * DF z = ContinuousLinearMap.id ℝ E ∧
        ‖G.comp (T₀ : E →L[ℝ] E)‖ ≤ (1 - K * ‖z - x₀‖)⁻¹ := by
    intro z hz hKlt
    have hz_ball : z ∈ closedBall x₀ r := closedBall_subset_closedBall hr hz
    have hx₀_ball : x₀ ∈ closedBall x₀ r := mem_closedBall_self (le_trans (tStar_nonneg hK hη hcond) hr)
    let A : E →L[ℝ] E := (T₀.symm : E →L[ℝ] E).comp (DF z)
    have hT₀_inv : (T₀.symm : E →L[ℝ] E).comp (DF x₀) = ContinuousLinearMap.id ℝ E := by
      ext v
      simp [← hT₀]
    have hIdA : ContinuousLinearMap.id ℝ E - A = (T₀.symm : E →L[ℝ] E).comp (DF x₀ - DF z) := by
      rw [ContinuousLinearMap.comp_sub, hT₀_inv]
    have hnorm_le : ‖ContinuousLinearMap.id ℝ E - A‖ ≤ K * ‖z - x₀‖ := by
      rw [hIdA]
      calc
        ‖(T₀.symm : E →L[ℝ] E).comp (DF x₀ - DF z)‖ ≤ K * ‖x₀ - z‖ := hlip x₀ hx₀_ball z hz_ball
        _ = K * ‖z - x₀‖ := by rw [norm_sub_rev]
    obtain ⟨Ainv, hR, hL, hnorm⟩ := invert_of_norm_id_sub_le hKlt hnorm_le
    let G : E →L[ℝ] E := Ainv.comp (T₀.symm : E →L[ℝ] E)
    refine ⟨G, ?_, ?_, ?_⟩
    · rw [ContinuousLinearMap.mul_def]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      have h1 : (DF z) (G v) = T₀ (A (Ainv (T₀.symm v))) := by
        simp [A, G]
      rw [h1]
      have h2 : A (Ainv (T₀.symm v)) = T₀.symm v :=
        congrArg (fun T : E →L[ℝ] E => T (T₀.symm v)) hR
      rw [h2, T₀.apply_symm_apply]
    · rw [ContinuousLinearMap.mul_def]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      have h1 : G (DF z v) = Ainv (A v) := rfl
      rw [h1]
      exact congrArg (fun T : E →L[ℝ] E => T v) hL
    · have hGT : G.comp (T₀ : E →L[ℝ] E) = Ainv := by
        ext v
        simp [G]
      rw [hGT]
      exact hnorm
  let next : E → E := fun z =>
    if h : z ∈ closedBall x₀ (tStar K η) ∧ K * ‖z - x₀‖ < 1 then
      z - (Classical.choose (inv_at z h.1 h.2)) (F z)
    else z
  let x : ℕ → E := Nat.rec x₀ (fun _ prev => next prev)
  have hx0 : x 0 = x₀ := rfl
  have hts_nonneg : 0 ≤ tStar K η := tStar_nonneg hK hη hcond
  have hx₀_ts : x₀ ∈ closedBall x₀ (tStar K η) := mem_closedBall_self hts_nonneg
  have h_ind : ∀ n, ‖x n - x₀‖ ≤ majorantSeq K η n ∧
      ‖x (n + 1) - x n‖ ≤ majorantSeq K η (n + 1) - majorantSeq K η n := by
    intro n
    induction n with
    | zero =>
      have h0 : ‖x 0 - x₀‖ ≤ majorantSeq K η 0 := by simp [x, majorantSeq]
      have hK0 : K * ‖x 0 - x₀‖ < 1 := by simp [x]
      have hx0_mem : x 0 ∈ closedBall x₀ (tStar K η) := hx₀_ts
      have hnext0 : x 1 = x 0 - (Classical.choose (inv_at (x 0) hx0_mem hK0)) (F (x 0)) := by
        change next (x 0) = _
        dsimp only [next]
        split_ifs with h
        · rfl
        · exact absurd ⟨hx0_mem, hK0⟩ h
      have hG0 := Classical.choose_spec (inv_at (x 0) hx0_mem hK0)
      have hG0_eq : Classical.choose (inv_at (x 0) hx0_mem hK0) = (T₀.symm : E →L[ℝ] E) := by
        ext v
        have h1 : DF (x 0) ((Classical.choose (inv_at (x 0) hx0_mem hK0)) v) = v :=
          congrArg (fun T : E →L[ℝ] E => T v) hG0.1
        have h2 : (T₀ : E →L[ℝ] E) ((Classical.choose (inv_at (x 0) hx0_mem hK0)) v) = v := by
          simpa [x, hT₀] using h1
        exact (T₀.eq_symm_apply.mpr h2)
      have hstep0 : ‖x 1 - x 0‖ ≤ majorantSeq K η 1 - majorantSeq K η 0 := by
        rw [hnext0, sub_sub_cancel_left, norm_neg, hG0_eq]
        simpa [x, majorantSeq, majorantPoly] using hF₀
      exact ⟨h0, hstep0⟩
    | succ n ih =>
      have hprops_n := majorantSeq_props hK hη hcond n
      have hprops_n1 := majorantSeq_props hK hη hcond (n + 1)
      have hnorm_n1 : ‖x (n + 1) - x₀‖ ≤ majorantSeq K η (n + 1) := by
        calc
          ‖x (n + 1) - x₀‖ = ‖(x (n + 1) - x n) + (x n - x₀)‖ := by abel_nf
          _ ≤ ‖x (n + 1) - x n‖ + ‖x n - x₀‖ := norm_add_le _ _
          _ ≤ (majorantSeq K η (n + 1) - majorantSeq K η n) + majorantSeq K η n :=
            add_le_add ih.2 ih.1
          _ = majorantSeq K η (n + 1) := sub_add_cancel _ _
      have hmem_n : x n ∈ closedBall x₀ (tStar K η) := by
        rw [mem_closedBall, dist_eq_norm]
        exact ih.1.trans hprops_n.2.2.1
      have hmem_n1 : x (n + 1) ∈ closedBall x₀ (tStar K η) := by
        rw [mem_closedBall, dist_eq_norm]
        exact hnorm_n1.trans hprops_n1.2.2.1
      have hKn : K * ‖x n - x₀‖ < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left ih.1 hK.le) hprops_n.2.2.2.1
      have hKn1 : K * ‖x (n + 1) - x₀‖ < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm_n1 hK.le) hprops_n1.2.2.2.1
      have hnext_n : x (n + 1) = x n - (Classical.choose (inv_at (x n) hmem_n hKn)) (F (x n)) := by
        change next (x n) = _
        dsimp only [next]
        split_ifs with h
        · rfl
        · exact absurd ⟨hmem_n, hKn⟩ h
      have hGn := Classical.choose_spec (inv_at (x n) hmem_n hKn)
      have hDFn_step : DF (x n) (x (n + 1) - x n) = -F (x n) := by
        rw [hnext_n, sub_sub_cancel_left, map_neg]
        congr 1
        exact congrArg (fun T : E →L[ℝ] E => T (F (x n))) hGn.1
      have hrem := integral_remainder_bound hderiv hlip
        (closedBall_subset_closedBall hr hmem_n) (closedBall_subset_closedBall hr hmem_n1)
      have hTF_eq : T₀.symm (F (x (n + 1))) =
          T₀.symm (F (x (n + 1)) - F (x n) - DF (x n) (x (n + 1) - x n)) := by
        rw [hDFn_step, sub_neg_eq_add, sub_add_cancel]
      have hpoly_eq : (K / 2) * (majorantSeq K η (n + 1) - majorantSeq K η n) ^ 2 =
          majorantPoly K η (majorantSeq K η (n + 1)) := by
        have h1Kt : 1 - K * majorantSeq K η n ≠ 0 := by linarith [hprops_n.2.2.2.1]
        have hΔ : majorantSeq K η (n + 1) - majorantSeq K η n =
            majorantPoly K η (majorantSeq K η n) / (1 - K * majorantSeq K η n) := by
          change (majorantSeq K η n + majorantPoly K η (majorantSeq K η n) / (1 - K * majorantSeq K η n)) -
            majorantSeq K η n = _
          ring
        rw [hΔ]
        change (K / 2) * (majorantPoly K η (majorantSeq K η n) / (1 - K * majorantSeq K η n)) ^ 2 =
          majorantPoly K η (majorantSeq K η n +
            majorantPoly K η (majorantSeq K η n) / (1 - K * majorantSeq K η n))
        unfold majorantPoly
        field_simp
        ring
      have hTF_bound : ‖T₀.symm (F (x (n + 1)))‖ ≤ majorantPoly K η (majorantSeq K η (n + 1)) := by
        rw [hTF_eq]
        calc
          ‖T₀.symm (F (x (n + 1)) - F (x n) - DF (x n) (x (n + 1) - x n))‖
              ≤ (K / 2) * ‖x (n + 1) - x n‖ ^ 2 := hrem
          _ ≤ (K / 2) * (majorantSeq K η (n + 1) - majorantSeq K η n) ^ 2 := by
            gcongr
            exact ih.2
          _ = majorantPoly K η (majorantSeq K η (n + 1)) := hpoly_eq
      have hnext_n1 : x (n + 2) =
          x (n + 1) - (Classical.choose (inv_at (x (n + 1)) hmem_n1 hKn1)) (F (x (n + 1))) := by
        change next (x (n + 1)) = _
        dsimp only [next]
        split_ifs with h
        · rfl
        · exact absurd ⟨hmem_n1, hKn1⟩ h
      have hGn1 := Classical.choose_spec (inv_at (x (n + 1)) hmem_n1 hKn1)
      have hinv_le : (1 - K * ‖x (n + 1) - x₀‖)⁻¹ ≤ (1 - K * majorantSeq K η (n + 1))⁻¹ := by
        apply inv_anti₀ (sub_pos.mpr hprops_n1.2.2.2.1)
        linarith [mul_le_mul_of_nonneg_left hnorm_n1 hK.le]
      have hstep_n1 : ‖x (n + 2) - x (n + 1)‖ ≤
          majorantSeq K η (n + 2) - majorantSeq K η (n + 1) := by
        rw [hnext_n1, sub_sub_cancel_left, norm_neg]
        have heq : (Classical.choose (inv_at (x (n + 1)) hmem_n1 hKn1)) (F (x (n + 1))) =
            ((Classical.choose (inv_at (x (n + 1)) hmem_n1 hKn1)).comp (T₀ : E →L[ℝ] E))
              (T₀.symm (F (x (n + 1)))) := by
          simp
        rw [heq]
        have hstep_eq : majorantSeq K η (n + 2) - majorantSeq K η (n + 1) =
            (1 - K * majorantSeq K η (n + 1))⁻¹ * majorantPoly K η (majorantSeq K η (n + 1)) := by
          change (majorantSeq K η (n + 1) +
            majorantPoly K η (majorantSeq K η (n + 1)) / (1 - K * majorantSeq K η (n + 1))) -
            majorantSeq K η (n + 1) = _
          ring
        rw [hstep_eq]
        calc
          ‖((Classical.choose (inv_at (x (n + 1)) hmem_n1 hKn1)).comp (T₀ : E →L[ℝ] E))
              (T₀.symm (F (x (n + 1))))‖
              ≤ ‖(Classical.choose (inv_at (x (n + 1)) hmem_n1 hKn1)).comp (T₀ : E →L[ℝ] E)‖ *
                ‖T₀.symm (F (x (n + 1)))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 - K * ‖x (n + 1) - x₀‖)⁻¹ * ‖T₀.symm (F (x (n + 1)))‖ :=
            mul_le_mul_of_nonneg_right hGn1.2.2 (norm_nonneg _)
          _ ≤ (1 - K * majorantSeq K η (n + 1))⁻¹ * majorantPoly K η (majorantSeq K η (n + 1)) := by
            apply mul_le_mul hinv_le hTF_bound (norm_nonneg _)
              (inv_nonneg.mpr (sub_nonneg.mpr hprops_n1.2.2.2.1.le))
      exact ⟨hnorm_n1, hstep_n1⟩
  have hmem_all : ∀ n, x n ∈ closedBall x₀ (tStar K η) ∧ ‖x n - x₀‖ ≤ majorantSeq K η n := by
    intro n
    refine ⟨?_, (h_ind n).1⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (h_ind n).1.trans (majorantSeq_props hK hη hcond n).2.2.1
  have hK_all : ∀ n, K * ‖x n - x₀‖ < 1 := fun n =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h_ind n).1 hK.le)
      (majorantSeq_props hK hη hcond n).2.2.2.1
  have hnewton_all : ∀ n, IsUnit (DF (x n)) ∧ DF (x n) (x (n + 1) - x n) = -F (x n) := by
    intro n
    have hGn := Classical.choose_spec (inv_at (x n) (hmem_all n).1 (hK_all n))
    have hunit : IsUnit (DF (x n)) :=
      ⟨⟨DF (x n), Classical.choose (inv_at (x n) (hmem_all n).1 (hK_all n)), hGn.1, hGn.2.1⟩, rfl⟩
    have hnext_n : x (n + 1) =
        x n - (Classical.choose (inv_at (x n) (hmem_all n).1 (hK_all n))) (F (x n)) := by
      change next (x n) = _
      dsimp only [next]
      split_ifs with h
      · rfl
      · exact absurd ⟨(hmem_all n).1, hK_all n⟩ h
    refine ⟨hunit, ?_⟩
    rw [hnext_n, sub_sub_cancel_left, map_neg]
    congr 1
    exact congrArg (fun T : E →L[ℝ] E => T (F (x n))) hGn.1
  have hdiff_le : ∀ n k, ‖x (n + k) - x n‖ ≤ majorantSeq K η (n + k) - majorantSeq K η n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        ‖x (n + (k + 1)) - x n‖ = ‖(x (n + k + 1) - x (n + k)) + (x (n + k) - x n)‖ := by
          rw [Nat.add_assoc]; abel_nf
        _ ≤ ‖x (n + k + 1) - x (n + k)‖ + ‖x (n + k) - x n‖ := norm_add_le _ _
        _ ≤ (majorantSeq K η (n + k + 1) - majorantSeq K η (n + k)) +
            (majorantSeq K η (n + k) - majorantSeq K η n) := add_le_add (h_ind (n + k)).2 ih
        _ = majorantSeq K η (n + (k + 1)) - majorantSeq K η n := by
          rw [Nat.add_assoc]; ring
  have hdiff_pow : ∀ n k, ‖x (n + k) - x n‖ ≤ (1 / 2) ^ n * tStar K η := by
    intro n k
    calc
      ‖x (n + k) - x n‖ ≤ majorantSeq K η (n + k) - majorantSeq K η n := hdiff_le n k
      _ ≤ tStar K η - majorantSeq K η n :=
        sub_le_sub_right (majorantSeq_props hK hη hcond (n + k)).2.2.1 _
      _ ≤ (1 / 2) ^ n * tStar K η := majorantSeq_error_bound hK hη hcond n
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * tStar K η) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.mul_const (tStar K η)
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn => ?_⟩
    by_cases hmn : n ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hdiff_pow n k) (hN n hn)
    · rw [dist_comm]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hmn)
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hdiff_pow m k) (hN m hm)
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar_err : ∀ n, ‖xStar - x n‖ ≤ tStar K η - majorantSeq K η n := by
    intro n
    have hlim_diff : Tendsto (fun k => ‖x (n + k) - x n‖) atTop (nhds ‖xStar - x n‖) := by
      have h1 : Tendsto (fun k => ‖x (k + n) - x n‖) atTop (nhds ‖xStar - x n‖) :=
        ((hxStar_lim.comp (tendsto_add_atTop_nat n)).sub_const (x n)).norm
      simpa [Nat.add_comm] using h1
    refine le_of_tendsto hlim_diff (Eventually.of_forall fun k => ?_)
    calc
      ‖x (n + k) - x n‖ ≤ majorantSeq K η (n + k) - majorantSeq K η n := hdiff_le n k
      _ ≤ tStar K η - majorantSeq K η n :=
        sub_le_sub_right (majorantSeq_props hK hη hcond (n + k)).2.2.1 _
  have hxStar_pow : ∀ n, ‖xStar - x n‖ ≤ (1 / 2) ^ n * tStar K η := fun n =>
    (hxStar_err n).trans (majorantSeq_error_bound hK hη hcond n)
  have hxStar_mem : xStar ∈ closedBall x₀ (tStar K η) := by
    rw [mem_closedBall, dist_eq_norm]
    simpa [x, majorantSeq] using hxStar_err 0
  have hF_xStar : F xStar = 0 := by
    have hF_cont : ContinuousAt F xStar :=
      (hderiv xStar (closedBall_subset_closedBall hr hxStar_mem)).continuousAt
    have hF_lim : Tendsto (fun n => T₀.symm (F (x n))) atTop (nhds (T₀.symm (F xStar))) :=
      T₀.symm.continuous.continuousAt.tendsto.comp (hF_cont.tendsto.comp hxStar_lim)
    have hF_zero : Tendsto (fun n => T₀.symm (F (x n))) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ n, ‖T₀.symm (F (x n))‖ ≤
          (‖ContinuousLinearMap.id ℝ E‖ + K * tStar K η) * ((1 / 2 : ℝ) ^ n * tStar K η) := by
        intro n
        have hstep := (hnewton_all n).2
        have hTF : T₀.symm (F (x n)) = -((T₀.symm : E →L[ℝ] E).comp (DF (x n))) (x (n + 1) - x n) := by
          rw [ContinuousLinearMap.comp_apply, hstep, map_neg, neg_neg]
          rfl
        have hDF_norm : ‖(T₀.symm : E →L[ℝ] E).comp (DF (x n))‖ ≤
            ‖ContinuousLinearMap.id ℝ E‖ + K * tStar K η := by
          have hT₀_inv : (T₀.symm : E →L[ℝ] E).comp (DF x₀) = ContinuousLinearMap.id ℝ E := by
            ext v; simp [← hT₀]
          have hsub : (T₀.symm : E →L[ℝ] E).comp (DF (x n)) =
              ContinuousLinearMap.id ℝ E + (T₀.symm : E →L[ℝ] E).comp (DF (x n) - DF x₀) := by
            rw [ContinuousLinearMap.comp_sub, hT₀_inv]
            abel
          rw [hsub]
          calc
            ‖ContinuousLinearMap.id ℝ E + (T₀.symm : E →L[ℝ] E).comp (DF (x n) - DF x₀)‖
                ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖(T₀.symm : E →L[ℝ] E).comp (DF (x n) - DF x₀)‖ :=
              norm_add_le _ _
            _ ≤ ‖ContinuousLinearMap.id ℝ E‖ + K * ‖x n - x₀‖ := by
              gcongr
              exact hlip (x n) (closedBall_subset_closedBall hr (hmem_all n).1)
                x₀ (closedBall_subset_closedBall hr hx₀_ts)
            _ ≤ ‖ContinuousLinearMap.id ℝ E‖ + K * tStar K η := by
              gcongr
              have hm := (hmem_all n).1
              rwa [mem_closedBall, dist_eq_norm] at hm
        rw [hTF, norm_neg]
        calc
          ‖((T₀.symm : E →L[ℝ] E).comp (DF (x n))) (x (n + 1) - x n)‖
              ≤ ‖(T₀.symm : E →L[ℝ] E).comp (DF (x n))‖ * ‖x (n + 1) - x n‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖ContinuousLinearMap.id ℝ E‖ + K * tStar K η) *
              (majorantSeq K η (n + 1) - majorantSeq K η n) :=
            mul_le_mul hDF_norm (h_ind n).2 (norm_nonneg _) (by positivity)
          _ ≤ (‖ContinuousLinearMap.id ℝ E‖ + K * tStar K η) * ((1 / 2) ^ n * tStar K η) := by
            gcongr
            calc
              majorantSeq K η (n + 1) - majorantSeq K η n
                  ≤ tStar K η - majorantSeq K η n :=
                sub_le_sub_right (majorantSeq_props hK hη hcond (n + 1)).2.2.1 _
              _ ≤ (1 / 2) ^ n * tStar K η := majorantSeq_error_bound hK hη hcond n
      have h0 : Tendsto (fun n : ℕ =>
          (‖ContinuousLinearMap.id ℝ E‖ + K * tStar K η) * ((1 / 2 : ℝ) ^ n * tStar K η)) atTop (nhds 0) := by
        have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using (hpow.mul_const (tStar K η)).const_mul _
      exact squeeze_zero (fun n => norm_nonneg _) hbound h0
    have hT0_eq : T₀.symm (F xStar) = 0 := tendsto_nhds_unique hF_lim hF_zero
    exact T₀.symm.injective (by simpa using hT0_eq)
  have huniq : K * η < 1 / 2 → ∀ y ∈ closedBall x₀ (tStar K η), F y = 0 → y = xStar := by
    intro hlt y hy hFy
    have hts_lt : K * tStar K η < 1 := by
      calc
        K * tStar K η < K * (1 / K) := mul_lt_mul_of_pos_left (tStar_lt_inv_of_lt hK hlt) hK
        _ = 1 := mul_one_div_cancel hK.ne'
    let γ : ℝ → E := fun s => xStar + s • (y - xStar)
    have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ closedBall x₀ (tStar K η) := by
      intro s hs
      have hconv : Convex ℝ (closedBall x₀ (tStar K η)) := convex_closedBall x₀ (tStar K η)
      have hseg : (1 - s) • xStar + s • y ∈ closedBall x₀ (tStar K η) :=
        hconv hxStar_mem hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have heq : γ s = (1 - s) • xStar + s • y := by
        simp only [γ, sub_smul, one_smul, smul_sub]; abel
      rw [heq]; exact hseg
    have hγ_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ closedBall x₀ r := fun s hs =>
      closedBall_subset_closedBall hr (hγ_mem s hs)
    let g : E → E := fun z => T₀.symm (F z) - z
    have hT₀_inv : (T₀.symm : E →L[ℝ] E).comp (DF x₀) = ContinuousLinearMap.id ℝ E := by
      ext v; simp [← hT₀]
    have hg_diff : g y - g xStar = -(y - xStar) := by
      simp only [g, hFy, hF_xStar, map_zero, zero_sub]
      abel
    have hderiv_comp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t => g (γ t))
          (((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀)) (y - xStar)) s := by
      intro s hs
      have hFs := hderiv (γ s) (hγ_ball s hs)
      have hgs : HasFDerivAt g ((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀)) (γ s) := by
        have h1 : HasFDerivAt (fun z => T₀.symm (F z))
            ((T₀.symm : E →L[ℝ] E).comp (DF (γ s))) (γ s) :=
          T₀.symm.hasFDerivAt.comp (γ s) hFs
        have h2 : HasFDerivAt (fun z : E => z) (ContinuousLinearMap.id ℝ E) (γ s) :=
          hasFDerivAt_id (γ s)
        convert h1.sub h2 using 1
        rw [ContinuousLinearMap.comp_sub, hT₀_inv]
      have hγs : HasDerivAt γ (y - xStar) s := by
        simpa [γ] using ((hasDerivAt_id s).smul_const (y - xStar)).const_add xStar
      exact hgs.comp_hasDerivAt s hγs
    have hcont_deriv : ContinuousOn
        (fun s => ((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀)) (y - xStar)) (Set.Icc 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hDF_cont : ContinuousOn (fun s => (T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀))
          (Set.Icc 0 1) := by
        rw [Metric.continuousOn_iff]
        intro s hs ε hε
        have hK_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        refine ⟨ε / (max K 1 * (‖y - xStar‖ + 1)), div_pos hε (mul_pos hK_pos (by positivity)),
          fun t ht hdist => ?_⟩
        rw [dist_eq_norm] at hdist ⊢
        have hsub : (T₀.symm : E →L[ℝ] E).comp (DF (γ t) - DF x₀) -
            (T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀) =
            (T₀.symm : E →L[ℝ] E).comp (DF (γ t) - DF (γ s)) := by
          ext v; simp
        rw [hsub]
        have hlip_ts := hlip (γ t) (hγ_ball t ht) (γ s) (hγ_ball s hs)
        have hγ_dist : ‖γ t - γ s‖ = |t - s| * ‖y - xStar‖ := by
          have : γ t - γ s = (t - s) • (y - xStar) := by simp only [γ, sub_smul]; abel
          rw [this, norm_smul, Real.norm_eq_abs]
        calc
          ‖(T₀.symm : E →L[ℝ] E).comp (DF (γ t) - DF (γ s))‖ ≤ K * ‖γ t - γ s‖ := hlip_ts
          _ = K * (|t - s| * ‖y - xStar‖) := by rw [hγ_dist]
          _ ≤ max K 1 * (|t - s| * (‖y - xStar‖ + 1)) := by
            gcongr; exact le_max_left _ _; linarith
          _ < max K 1 * ((ε / (max K 1 * (‖y - xStar‖ + 1))) * (‖y - xStar‖ + 1)) := by
            gcongr; exact hdist
          _ = ε := by field_simp [hK_pos.ne', (show ‖y - xStar‖ + 1 ≠ 0 by positivity)]
      exact (hDF_cont.clm_apply continuousOn_const).domRestrict
    have hint : ∫ s in (0 : ℝ)..1,
        ((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀)) (y - xStar) = -(y - xStar) := by
      have h01 : g (γ 1) - g (γ 0) = -(y - xStar) := by
        simpa [γ] using hg_diff
      rw [← h01]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hderiv_comp s (by simpa [Set.uIcc_of_le zero_le_one] using hs))
        (hcont_deriv.intervalIntegrable_of_Icc zero_le_one)
    have hnorm_bound : ‖y - xStar‖ ≤ (K * tStar K η) * ‖y - xStar‖ := by
      have h1 : ‖-(y - xStar)‖ = ‖y - xStar‖ := norm_neg _
      conv_lhs => rw [← h1, ← hint]
      have hx₀_ball : x₀ ∈ closedBall x₀ r := mem_closedBall_self (le_trans hts_nonneg hr)
      have hle_on : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀)) (y - xStar)‖ ≤
            (K * tStar K η) * ‖y - xStar‖ := by
        intro s hs
        have hγs_norm : ‖γ s - x₀‖ ≤ tStar K η := by
          have hmem := hγ_mem s hs
          rwa [mem_closedBall, dist_eq_norm] at hmem
        calc
          ‖((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀)) (y - xStar)‖
              ≤ ‖(T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀)‖ * ‖y - xStar‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * ‖γ s - x₀‖) * ‖y - xStar‖ :=
            mul_le_mul_of_nonneg_right (hlip (γ s) (hγ_ball s hs) x₀ hx₀_ball) (norm_nonneg _)
          _ ≤ (K * tStar K η) * ‖y - xStar‖ := by
            gcongr
      calc
        ‖∫ s in (0 : ℝ)..1, ((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀)) (y - xStar)‖
            ≤ ∫ s in (0 : ℝ)..1, ‖((T₀.symm : E →L[ℝ] E).comp (DF (γ s) - DF x₀)) (y - xStar)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, (K * tStar K η) * ‖y - xStar‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_deriv.norm.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const hle_on
        _ = (K * tStar K η) * ‖y - xStar‖ := by simp
    have hzero : ‖y - xStar‖ = 0 := by nlinarith [norm_nonneg (y - xStar), hts_lt]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact ⟨x, xStar, hx0, hxStar_mem, hmem_all, hnewton_all, fun n => (h_ind n).2,
    hxStar_lim, hF_xStar, hxStar_err, hxStar_pow, huniq⟩

end BanachHelpers

end Kantorovich
