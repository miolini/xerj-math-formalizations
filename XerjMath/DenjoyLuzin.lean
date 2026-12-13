/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Denjoy-Luzin Theorem

We prove the Denjoy-Luzin theorem: if a trigonometric series
`∑ n, (a n * cos (n * x) + b n * sin (n * x))` converges absolutely on a measurable set `E ⊆ ℝ`
of positive Lebesgue measure, then `∑ n, √(a n ^ 2 + b n ^ 2) < ∞` (and in particular
`∑ n, |a n| < ∞` and `∑ n, |b n| < ∞`).

## Proof overview

1. Write `a n * cos (n * x) + b n * sin (n * x) = r n * cos (n * x - φ n)` where
   `r n = √(a n ^ 2 + b n ^ 2)`.
2. Restrict `E` to a bounded measurable subset `s = E ∩ [-k, k]` of positive finite measure.
3. Apply Egorov's theorem (`MeasureTheory.tendstoUniformlyOn_of_ae_tendsto`) on `s` to obtain a
   measurable subset `F ⊆ s` of positive finite measure on which the partial sums of
   `|a n * cos (n * x) + b n * sin (n * x)|` converge uniformly (and hence are uniformly bounded
   in `L¹(F)`).
4. Use `|cos θ| ≥ cos θ ^ 2 = (1 + cos (2 * θ)) / 2` together with the Riemann-Lebesgue lemma
   (`Real.tendsto_integral_exp_smul_cocompact`) to show that
   `∫ x in F, |cos (n * x - φ n)| ∂volume ≥ (volume F).toReal / 4` for all sufficiently large `n`.
5. Deduce that the partial sums of `r n` are uniformly bounded, so `Summable r`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace DenjoyLuzin

/-- Polar form for `u * cos θ + v * sin θ`: there exists `φ : ℝ` such that
`u * cos θ + v * sin θ = √(u ^ 2 + v ^ 2) * cos (θ - φ)` for all `θ`. -/
lemma exists_cos_sub_eq (u v : ℝ) :
    ∃ φ : ℝ, ∀ θ : ℝ, u * Real.cos θ + v * Real.sin θ =
      Real.sqrt (u ^ 2 + v ^ 2) * Real.cos (θ - φ) := by
  by_cases h0 : Real.sqrt (u ^ 2 + v ^ 2) = 0
  · refine ⟨0, fun θ => ?_⟩
    have huv : u ^ 2 + v ^ 2 = 0 := by
      have := Real.sqrt_eq_zero (by positivity : 0 ≤ u ^ 2 + v ^ 2) |>.mp h0
      exact this
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    simp [hu, hv]
  · let z : ℂ := ⟨u, v⟩
    have hnorm : ‖z‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [z, sq]
    refine ⟨Complex.arg z, fun θ => ?_⟩
    have hu : u = Real.sqrt (u ^ 2 + v ^ 2) * Real.cos (Complex.arg z) := by
      rw [← hnorm]
      simp [z]
    have hv : v = Real.sqrt (u ^ 2 + v ^ 2) * Real.sin (Complex.arg z) := by
      rw [← hnorm]
      simp [z]
    calc
      u * Real.cos θ + v * Real.sin θ
          = (Real.sqrt (u ^ 2 + v ^ 2) * Real.cos (Complex.arg z)) * Real.cos θ +
            (Real.sqrt (u ^ 2 + v ^ 2) * Real.sin (Complex.arg z)) * Real.sin θ :=
          congrArg₂ (· * Real.cos θ + · * Real.sin θ) hu hv
      _ = Real.sqrt (u ^ 2 + v ^ 2) * Real.cos (θ - Complex.arg z) := by
          rw [Real.cos_sub]; ring

/-- By the Riemann-Lebesgue lemma, for any measurable set `F : Set ℝ` of finite Lebesgue measure
and any phase sequence `φ : ℕ → ℝ`, the integrals `∫ x in F, cos (2 * n * x - 2 * φ n) ∂volume`
tend to `0` as `n → ∞`. -/
theorem tendsto_integral_cos_sub_set {F : Set ℝ} (hFm : MeasurableSet F)
    (hF_fin : volume F < ⊤) (φ : ℕ → ℝ) :
    Tendsto (fun n : ℕ => ∫ x in F, Real.cos (2 * (n : ℝ) * x - 2 * φ n) ∂volume)
      atTop (nhds 0) := by
  let χ : ℝ → ℂ := F.indicator (fun _ => (1 : ℂ))
  have hRL : Tendsto (fun n : ℕ => ∫ x : ℝ, (Real.fourierChar (-(x * ((n : ℝ) / Real.pi))) : ℂ) •
      χ x ∂volume) atTop (nhds 0) := by
    have hdiv : Tendsto (fun n : ℕ => (n : ℝ) / Real.pi) atTop (cocompact ℝ) :=
      (tendsto_natCast_atTop_atTop.atTop_div_const Real.pi_pos).mono_right atTop_le_cocompact
    exact (Real.tendsto_integral_exp_smul_cocompact χ).comp hdiv
  have hRL_norm : Tendsto (fun n : ℕ => ‖∫ x : ℝ,
      (Real.fourierChar (-(x * ((n : ℝ) / Real.pi))) : ℂ) • χ x ∂volume‖) atTop (nhds 0) := by
    simpa using hRL.norm
  have h_eq : ∀ n : ℕ,
      (∫ x : ℝ, (Real.fourierChar (-(x * ((n : ℝ) / Real.pi))) : ℂ) • χ x ∂volume) =
        (∫ x in F, Real.cos (2 * (n : ℝ) * x) ∂volume : ℝ) -
          Complex.I * (∫ x in F, Real.sin (2 * (n : ℝ) * x) ∂volume : ℝ) := by
    intro n
    have hpt : ∀ x, (Real.fourierChar (-(x * ((n : ℝ) / Real.pi))) : ℂ) • χ x =
        F.indicator (fun y => (Real.cos (2 * (n : ℝ) * y) : ℂ) -
          Complex.I * (Real.sin (2 * (n : ℝ) * y) : ℂ)) x := by
      intro x
      by_cases hx : x ∈ F
      · simp only [χ, Set.indicator_of_mem hx, smul_eq_mul, mul_one,
          Real.fourierChar_apply]
        have harg : 2 * Real.pi * -(x * ((n : ℝ) / Real.pi)) = -(2 * (n : ℝ) * x) := by
          field_simp [Real.pi_ne_zero]
        rw [harg, Complex.ofReal_neg, neg_mul, ← neg_mul, ← Complex.ofReal_neg,
          Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
      · simp [χ, hx]
    simp_rw [hpt]
    rw [integral_indicator hFm]
    have hcos_int : IntegrableOn (fun y => Real.cos (2 * (n : ℝ) * y)) F volume :=
      (integrableOn_const (hs := hF_fin.ne) (C := (1 : ℝ))).mono' (by fun_prop)
        (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    have hsin_int : IntegrableOn (fun y => Real.sin (2 * (n : ℝ) * y)) F volume :=
      (integrableOn_const (hs := hF_fin.ne) (C := (1 : ℝ))).mono' (by fun_prop)
        (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
    have hcos_c : Integrable (fun y => (Real.cos (2 * (n : ℝ) * y) : ℂ)) (volume.restrict F) :=
      hcos_int.ofReal
    have hsin_c : Integrable (fun y => Complex.I * (Real.sin (2 * (n : ℝ) * y) : ℂ))
        (volume.restrict F) :=
      hsin_int.ofReal.const_mul Complex.I
    rw [integral_sub hcos_c hsin_c, integral_const_mul]
    congr 1
    · exact Complex.ofRealCLM.integral_comp_comm hcos_int
    · congr 1
      exact Complex.ofRealCLM.integral_comp_comm hsin_int
  have hbound : ∀ n : ℕ,
      ‖∫ x in F, Real.cos (2 * (n : ℝ) * x - 2 * φ n) ∂volume‖ ≤
        2 * ‖∫ x : ℝ, (Real.fourierChar (-(x * ((n : ℝ) / Real.pi))) : ℂ) • χ x ∂volume‖ := by
    intro n
    have hcos_int : IntegrableOn (fun y => Real.cos (2 * (n : ℝ) * y)) F volume :=
      (integrableOn_const (hs := hF_fin.ne) (C := (1 : ℝ))).mono' (by fun_prop)
        (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    have hsin_int : IntegrableOn (fun y => Real.sin (2 * (n : ℝ) * y)) F volume :=
      (integrableOn_const (hs := hF_fin.ne) (C := (1 : ℝ))).mono' (by fun_prop)
        (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
    have hsplit : ∫ x in F, Real.cos (2 * (n : ℝ) * x - 2 * φ n) ∂volume =
        Real.cos (2 * φ n) * (∫ x in F, Real.cos (2 * (n : ℝ) * x) ∂volume) +
        Real.sin (2 * φ n) * (∫ x in F, Real.sin (2 * (n : ℝ) * x) ∂volume) := by
      have hpt : ∀ x, Real.cos (2 * (n : ℝ) * x - 2 * φ n) =
          Real.cos (2 * φ n) * Real.cos (2 * (n : ℝ) * x) +
          Real.sin (2 * φ n) * Real.sin (2 * (n : ℝ) * x) := fun x => by
        rw [Real.cos_sub]; ring
      simp_rw [hpt]
      rw [integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [Real.norm_eq_abs, hsplit]
    let z := ∫ x : ℝ, (Real.fourierChar (-(x * ((n : ℝ) / Real.pi))) : ℂ) • χ x ∂volume
    have hre : z.re = ∫ x in F, Real.cos (2 * (n : ℝ) * x) ∂volume := by
      dsimp only [z]; rw [h_eq n]; simp
    have him : z.im = -(∫ x in F, Real.sin (2 * (n : ℝ) * x) ∂volume) := by
      dsimp only [z]; rw [h_eq n]; simp
    calc
      |Real.cos (2 * φ n) * (∫ x in F, Real.cos (2 * (n : ℝ) * x) ∂volume) +
          Real.sin (2 * φ n) * (∫ x in F, Real.sin (2 * (n : ℝ) * x) ∂volume)|
          ≤ |Real.cos (2 * φ n) * (∫ x in F, Real.cos (2 * (n : ℝ) * x) ∂volume)| +
            |Real.sin (2 * φ n) * (∫ x in F, Real.sin (2 * (n : ℝ) * x) ∂volume)| := abs_add_le _ _
      _ = |Real.cos (2 * φ n)| * |z.re| + |Real.sin (2 * φ n)| * |z.im| := by
        rw [abs_mul, abs_mul, hre, him, abs_neg]
      _ ≤ 1 * ‖z‖ + 1 * ‖z‖ := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Complex.abs_re_le_norm z
        · exact Real.abs_sin_le_one _
        · exact Complex.abs_im_le_norm z
      _ = 2 * ‖z‖ := by ring
  refine squeeze_zero_norm hbound ?_
  simpa using hRL_norm.const_mul 2

/-- **Denjoy-Luzin Theorem**: If a trigonometric series
`∑ n, (a n * cos (n * x) + b n * sin (n * x))` converges absolutely on a measurable set `E ⊆ ℝ`
of positive Lebesgue measure, then `∑ n, √(a n ^ 2 + b n ^ 2)` converges. -/
theorem denjoy_luzin {a b : ℕ → ℝ} {E : Set ℝ} (hEm : MeasurableSet E) (hE_pos : 0 < volume E)
    (hconv : ∀ x ∈ E, Summable (fun n => |a n * Real.cos (n * x) + b n * Real.sin (n * x)|)) :
    Summable (fun n => Real.sqrt (a n ^ 2 + b n ^ 2)) := by
  -- Step 1: Polar representation a_n cos(n x) + b_n sin(n x) = r_n cos(n x - φ_n).
  let r : ℕ → ℝ := fun n => Real.sqrt (a n ^ 2 + b n ^ 2)
  choose φ hφ using fun n => exists_cos_sub_eq (a n) (b n)
  have hterm_eq : ∀ n x, |a n * Real.cos (n * x) + b n * Real.sin (n * x)| =
      r n * |Real.cos (n * x - φ n)| := by
    intro n x
    rw [hφ n ((n : ℝ) * x), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  -- Step 2: Restrict E to a bounded measurable subset s = E ∩ [-k, k] of positive finite measure.
  have hk_ex : ∃ k : ℕ, 0 < volume (E ∩ Set.Icc (-(k : ℝ)) k) := by
    by_contra h_none
    push Not at h_none
    have h0 : ∀ k : ℕ, volume (E ∩ Set.Icc (-(k : ℝ)) k) = 0 := fun k =>
      le_antisymm (h_none k) bot_le
    have hE_eq : E = ⋃ k : ℕ, E ∩ Set.Icc (-(k : ℝ)) k := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      refine ⟨fun hx => ?_, fun ⟨_, hx, _⟩ => hx⟩
      obtain ⟨k, hk⟩ := exists_nat_ge |x|
      refine ⟨k, hx, ?_, ?_⟩
      · linarith [neg_abs_le x]
      · linarith [le_abs_self x]
    have hE0 : volume E = 0 := by
      rw [hE_eq]
      exact measure_iUnion_null h0
    exact hE_pos.ne' hE0
  obtain ⟨k, hk_pos⟩ := hk_ex
  let s : Set ℝ := E ∩ Set.Icc (-(k : ℝ)) k
  have hs_sub : s ⊆ E := Set.inter_subset_left
  have hs_sub_Icc : s ⊆ Set.Icc (-(k : ℝ)) k := Set.inter_subset_right
  have hs_meas : MeasurableSet s := hEm.inter measurableSet_Icc
  have hs_fin : volume s < ⊤ := (measure_mono hs_sub_Icc).trans_lt measure_Icc_lt_top
  -- Step 3: Apply Egorov's theorem on s.
  let S : ℕ → ℝ → ℝ := fun N x =>
    ∑ n ∈ Finset.range N, |a n * Real.cos (n * x) + b n * Real.sin (n * x)|
  let f : ℕ → ℝ → ℝ := fun N => s.indicator (S N)
  let g : ℝ → ℝ := s.indicator (fun x =>
    ∑' n, |a n * Real.cos (n * x) + b n * Real.sin (n * x)|)
  have hf_meas : ∀ N, StronglyMeasurable (f N) := fun N =>
    (Continuous.stronglyMeasurable (by fun_prop)).indicator hs_meas
  have hfg_tend : ∀ x, Tendsto (fun N => f N x) atTop (nhds (g x)) := by
    intro x
    by_cases hx : x ∈ s
    · simp only [f, g, Set.indicator_of_mem hx]
      exact (hconv x (hs_sub hx)).hasSum.tendsto_sum_nat
    · simp [f, g, hx]
  have hg_meas : StronglyMeasurable g :=
    stronglyMeasurable_of_tendsto atTop hf_meas (tendsto_pi_nhds.mpr hfg_tend)
  have hε_pos : 0 < volume s / 2 := ENNReal.div_pos hk_pos.ne' (by norm_num)
  obtain ⟨t, hts, ht_meas, ht_le, ht_unif⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hf_meas hg_meas hs_meas hs_fin.ne
      (ae_of_all _ fun x _ => hfg_tend x) hε_pos
  let F : Set ℝ := s \ t
  have hF_sub_s : F ⊆ s := Set.sdiff_subset
  have hF_meas : MeasurableSet F := hs_meas.diff ht_meas
  have hF_fin : volume F < ⊤ := (measure_mono hF_sub_s).trans_lt hs_fin
  have hF_pos : 0 < volume F := by
    have hsplit : volume s ≤ volume F + volume t := by
      calc
        volume s ≤ volume (F ∪ t) := measure_mono (fun x hx => by
          by_cases hxt : x ∈ t
          · exact Or.inr hxt
          · exact Or.inl ⟨hx, hxt⟩)
        _ ≤ volume F + volume t := measure_union_le _ _
    have hhalf : volume s / 2 ≤ volume F := by
      have h1 : volume s ≤ volume F + volume s / 2 := hsplit.trans (add_le_add le_rfl ht_le)
      have h2 : volume s - volume s / 2 ≤ volume F := tsub_le_iff_right.mpr h1
      have h_eq : volume s - volume s / 2 = volume s / 2 := by
        nth_rw 1 [← ENNReal.add_halves (volume s)]
        exact ENNReal.add_sub_cancel_right (ENNReal.div_ne_top hs_fin.ne (by norm_num))
      rwa [h_eq] at h2
    exact hε_pos.trans_le hhalf
  have hF_toReal_pos : 0 < (volume F).toReal :=
    ENNReal.toReal_pos hF_pos.ne' hF_fin.ne
  -- Step 4: Uniform boundedness of g on F.
  rw [Metric.tendstoUniformlyOn_iff] at ht_unif
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht_unif 1 zero_lt_one)
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : -(k : ℝ) ≤ k))
    (Continuous.continuousOn (by fun_prop : Continuous (fun x => |S N₀ x|)))
  let M₀ : ℝ := |S N₀ x₀| + 1
  have hg_bound : ∀ x ∈ F, g x ≤ M₀ + 1 := by
    intro x hx
    have hdist := hN₀ N₀ le_rfl x hx
    rw [Real.dist_eq] at hdist
    have hf_eq : f N₀ x = S N₀ x := Set.indicator_of_mem (hF_sub_s hx) _
    have hSN₀ : |S N₀ x| ≤ M₀ := le_trans (hx₀ (hs_sub_Icc (hF_sub_s hx))) (by linarith)
    linarith [abs_sub_lt_iff.mp hdist, hSN₀, le_abs_self (S N₀ x)]
  -- Step 5: Lower bound on ∫_F |cos (n x - φ n)| via Riemann-Lebesgue.
  have hRL := tendsto_integral_cos_sub_set hF_meas hF_fin φ
  rw [Metric.tendsto_atTop] at hRL
  obtain ⟨N₁, hN₁⟩ := hRL ((volume F).toReal / 2) (by positivity)
  have hcos_int_lb : ∀ n ≥ N₁,
      (volume F).toReal / 4 ≤ ∫ x in F, |Real.cos (n * x - φ n)| ∂volume := by
    intro n hn
    have hRL_n : -(volume F).toReal / 2 ≤
        ∫ x in F, Real.cos (2 * (n : ℝ) * x - 2 * φ n) ∂volume := by
      have hdist := hN₁ n hn
      rw [Real.dist_eq, sub_zero] at hdist
      linarith [(abs_lt.mp hdist).1]
    have hint_abs : IntegrableOn (fun x => |Real.cos ((n : ℝ) * x - φ n)|) F volume :=
      (integrableOn_const (hs := hF_fin.ne) (C := (1 : ℝ))).mono' (by fun_prop)
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    have hint_sq : IntegrableOn
        (fun x => (1 + Real.cos (2 * (n : ℝ) * x - 2 * φ n)) / 2) F volume :=
      (integrableOn_const (hs := hF_fin.ne) (C := (1 : ℝ))).mono' (by fun_prop)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : |1 + Real.cos (2 * (n : ℝ) * x - 2 * φ n)| ≤ 2 :=
            abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (2 * (n : ℝ) * x - 2 * φ n)],
              by linarith [Real.cos_le_one (2 * (n : ℝ) * x - 2 * φ n)]⟩
          linarith)
    have hint_cos2 : IntegrableOn (fun x => Real.cos (2 * (n : ℝ) * x - 2 * φ n)) F volume :=
      (integrableOn_const (hs := hF_fin.ne) (C := (1 : ℝ))).mono' (by fun_prop)
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    have hpt_le : ∀ x, (1 + Real.cos (2 * (n : ℝ) * x - 2 * φ n)) / 2 ≤
        |Real.cos ((n : ℝ) * x - φ n)| := by
      intro x
      have hsq_id : Real.cos ((n : ℝ) * x - φ n) ^ 2 =
          (1 + Real.cos (2 * (n : ℝ) * x - 2 * φ n)) / 2 := by
        have h2 : 2 * (n : ℝ) * x - 2 * φ n = 2 * ((n : ℝ) * x - φ n) := by ring
        rw [h2, Real.cos_two_mul]
        ring
      rw [← hsq_id]
      have h1 : |Real.cos ((n : ℝ) * x - φ n)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [sq_abs (Real.cos ((n : ℝ) * x - φ n)), abs_nonneg (Real.cos ((n : ℝ) * x - φ n))]
    have hmono : ∫ x in F, (1 + Real.cos (2 * (n : ℝ) * x - 2 * φ n)) / 2 ∂volume ≤
        ∫ x in F, |Real.cos ((n : ℝ) * x - φ n)| ∂volume :=
      integral_mono hint_sq hint_abs hpt_le
    have heval : ∫ x in F, (1 + Real.cos (2 * (n : ℝ) * x - 2 * φ n)) / 2 ∂volume =
        (volume F).toReal / 2 +
          (1 / 2) * ∫ x in F, Real.cos (2 * (n : ℝ) * x - 2 * φ n) ∂volume := by
      have hpt2 : ∀ x, (1 + Real.cos (2 * (n : ℝ) * x - 2 * φ n)) / 2 =
          (1 / 2 : ℝ) + (1 / 2) * Real.cos (2 * (n : ℝ) * x - 2 * φ n) := fun x => by ring
      simp_rw [hpt2]
      rw [integral_add (integrableOn_const (hs := hF_fin.ne)) (hint_cos2.const_mul _),
        integral_const_mul, setIntegral_const]
      simp [Measure.real]
      ring
    linarith
  -- Step 6: Uniform upper bound on partial sums of r_n.
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, r n ≤
      (∑ n ∈ Finset.range N₁, r n) + 4 * (M₀ + 1) := by
    intro N
    have hterm_int : ∀ n, IntegrableOn (fun x => r n * |Real.cos ((n : ℝ) * x - φ n)|) F volume :=
      fun n => ((integrableOn_const (hs := hF_fin.ne) (C := (1 : ℝ))).mono' (by fun_prop)
        (ae_of_all _ fun x => by
          simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)).const_mul _
    have hsum_int : ∀ k, IntegrableOn
        (fun x => ∑ n ∈ Finset.range k, r n * |Real.cos ((n : ℝ) * x - φ n)|) F volume := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hterm_int k)
    have hS_eq : ∀ k, S k = fun x => ∑ n ∈ Finset.range k, r n * |Real.cos ((n : ℝ) * x - φ n)| :=
      fun k => funext fun x => Finset.sum_congr rfl fun n _ => hterm_eq n x
    have hint_S : IntegrableOn (S N) F volume := by
      rw [hS_eq N]
      exact hsum_int N
    have hint_ub : ∫ x in F, S N x ∂volume ≤ (M₀ + 1) * (volume F).toReal := by
      have hpt_le : ∀ x ∈ F, S N x ≤ M₀ + 1 := fun x hx => by
        have hS_le_g : S N x ≤ g x := by
          dsimp only [g]
          rw [Set.indicator_of_mem (hF_sub_s hx)]
          exact (hconv x (hs_sub (hF_sub_s hx))).sum_le_tsum (Finset.range N)
            fun n _ => abs_nonneg _
        exact hS_le_g.trans (hg_bound x hx)
      calc
        ∫ x in F, S N x ∂volume ≤ ∫ _ in F, (M₀ + 1 : ℝ) ∂volume := by
          refine setIntegral_mono_on hint_S (integrableOn_const (hs := hF_fin.ne)) hF_meas hpt_le
        _ = (M₀ + 1) * (volume F).toReal := by
          rw [setIntegral_const]; simp [Measure.real, mul_comm]
    have hint_eq_sum : ∫ x in F, S N x ∂volume =
        ∑ n ∈ Finset.range N, r n * ∫ x in F, |Real.cos ((n : ℝ) * x - φ n)| ∂volume := by
      rw [hS_eq N]
      clear hint_S hint_ub
      induction N with
      | zero => simp
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        rw [integral_add (hsum_int N) (hterm_int N), ih, integral_const_mul]
    have htail_lb : ((volume F).toReal / 4) * ∑ n ∈ Finset.Ico N₁ N, r n ≤
        (M₀ + 1) * (volume F).toReal := by
      calc
        ((volume F).toReal / 4) * ∑ n ∈ Finset.Ico N₁ N, r n
            = ∑ n ∈ Finset.Ico N₁ N, r n * ((volume F).toReal / 4) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ ∑ n ∈ Finset.Ico N₁ N, r n * ∫ x in F, |Real.cos ((n : ℝ) * x - φ n)| ∂volume := by
          refine Finset.sum_le_sum fun n hn => ?_
          exact mul_le_mul_of_nonneg_left (hcos_int_lb n (Finset.mem_Ico.mp hn).1)
            (Real.sqrt_nonneg _)
        _ ≤ ∑ n ∈ Finset.range N, r n * ∫ x in F, |Real.cos ((n : ℝ) * x - φ n)| ∂volume := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2) fun n _ _ => ?_
          exact mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun x => abs_nonneg _)
        _ = ∫ x in F, S N x ∂volume := hint_eq_sum.symm
        _ ≤ (M₀ + 1) * (volume F).toReal := hint_ub
    have htail_div : ∑ n ∈ Finset.Ico N₁ N, r n ≤ 4 * (M₀ + 1) := by
      have h1 : ((volume F).toReal / 4) * ∑ n ∈ Finset.Ico N₁ N, r n ≤
          ((volume F).toReal / 4) * (4 * (M₀ + 1)) := by
        linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    by_cases hle : N ≤ N₁
    · calc
        ∑ n ∈ Finset.range N, r n ≤ ∑ n ∈ Finset.range N₁, r n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hle)
            fun n _ _ => Real.sqrt_nonneg _
        _ ≤ (∑ n ∈ Finset.range N₁, r n) + 4 * (M₀ + 1) := by
          linarith [show 0 ≤ M₀ + 1 by positivity]
    · have hlt : N₁ ≤ N := le_of_not_ge hle
      have hsplit : ∑ n ∈ Finset.range N, r n =
          ∑ n ∈ Finset.range N₁, r n + ∑ n ∈ Finset.Ico N₁ N, r n :=
        (Finset.sum_range_add_sum_Ico r hlt).symm
      linarith
  exact summable_of_sum_range_le (fun n => Real.sqrt_nonneg _) hsum_le

/-- Corollary of the Denjoy-Luzin theorem: `∑ n, |a n|` converges. -/
theorem summable_abs_left_of_denjoy_luzin {a b : ℕ → ℝ} {E : Set ℝ} (hEm : MeasurableSet E)
    (hE_pos : 0 < volume E)
    (hconv : ∀ x ∈ E, Summable (fun n => |a n * Real.cos (n * x) + b n * Real.sin (n * x)|)) :
    Summable (fun n => |a n|) := by
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
    (denjoy_luzin hEm hE_pos hconv)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (b n)])

/-- Corollary of the Denjoy-Luzin theorem: `∑ n, |b n|` converges. -/
theorem summable_abs_right_of_denjoy_luzin {a b : ℕ → ℝ} {E : Set ℝ} (hEm : MeasurableSet E)
    (hE_pos : 0 < volume E)
    (hconv : ∀ x ∈ E, Summable (fun n => |a n * Real.cos (n * x) + b n * Real.sin (n * x)|)) :
    Summable (fun n => |b n|) := by
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
    (denjoy_luzin hEm hE_pos hconv)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a n)])

end DenjoyLuzin
