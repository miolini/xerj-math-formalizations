module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace NoetherSecond

open MeasureTheory intervalIntegral Filter

/-- Partial derivative of `L(t, q, v)` with respect to the `i`-th field coordinate `q_i`,
evaluated along `φ`. -/
noncomputable def L_q {n : ℕ} (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (φ : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  fderiv ℝ (fun q : Fin n → ℝ => L t q (deriv φ t)) (φ t) (Pi.single i 1)

/-- Partial derivative of `L(t, q, v)` with respect to the `i`-th velocity coordinate `v_i`,
evaluated along `φ`. -/
noncomputable def L_v {n : ℕ} (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (φ : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  fderiv ℝ (fun v : Fin n → ℝ => L t (φ t) v) (deriv φ t) (Pi.single i 1)

/-- Euler-Lagrange expression `E_i(φ)(t) = ∂L/∂q_i - d/dt (∂L/∂v_i)`. -/
noncomputable def eulerLagrange {n : ℕ} (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (φ : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  L_q L φ i t - deriv (L_v L φ i) t

/-- First variation `δS[φ; η]` of the action `S[φ] = ∫_a^b L(t, φ(t), φ'(t)) dt`. -/
noncomputable def firstVariation {n : ℕ} (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (φ η : ℝ → Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ∑ i : Fin n,
    (L_q L φ i t * η t i + L_v L φ i t * deriv (fun s => η s i) t)

/-- Local gauge transformation operator `R_i(ε)(t) = a_i(t) ε(t) + b_i(t) ε'(t)`. -/
noncomputable def gaugeOp {n : ℕ} (aCoeff bCoeff : ℝ → Fin n → ℝ) (ε : ℝ → ℝ)
    (t : ℝ) (i : Fin n) : ℝ :=
  aCoeff t i * ε t + bCoeff t i * deriv ε t

/-- Formal adjoint `R^*(E)(t) = ∑_i (a_i(t) E_i(t) - d/dt (b_i(t) E_i(t)))`. -/
noncomputable def gaugeOpAdj {n : ℕ} (aCoeff bCoeff E : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, (aCoeff t i * E t i - deriv (fun s => bCoeff s i * E s i) t)

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hadd' : (∫ t in a..b, f i t + ∑ j ∈ s, f j t) =
        (∫ t in a..b, f i t) + ∫ t in a..b, ∑ j ∈ s, f j t := by
      simpa using hadd
    rw [hadd', ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t => ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Integration by parts for the first variation: when `η a = 0` and `η b = 0`,
`δS[φ; η] = ∫_a^b ∑_i E_i(φ)(t) η_i(t) dt`. -/
theorem firstVariation_eq_eulerLagrange {n : ℕ}
    (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (φ η : ℝ → Fin n → ℝ) (a b : ℝ)
    (hLq : ∀ i, ContinuousOn (L_q L φ i) (Set.uIcc a b))
    (hLv : ∀ i, ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ (L_v L φ i) t)
    (hLv' : ∀ i, ContinuousOn (deriv (L_v L φ i)) (Set.uIcc a b))
    (hη : ∀ i, ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ (fun s => η s i) t)
    (hη' : ∀ i, ContinuousOn (deriv (fun s => η s i)) (Set.uIcc a b))
    (ha : η a = 0) (hb : η b = 0) :
    firstVariation L φ η a b =
      ∫ t in a..b, ∑ i : Fin n, eulerLagrange L φ i t * η t i := by
  have hcont_term : ∀ i : Fin n, IntervalIntegrable
      (fun t => L_q L φ i t * η t i + L_v L φ i t * deriv (fun s => η s i) t) volume a b := by
    intro i
    have hη_cont : ContinuousOn (fun t => η t i) (Set.uIcc a b) :=
      fun t ht => (hη i t ht).continuousAt.continuousWithinAt
    have hLv_cont : ContinuousOn (L_v L φ i) (Set.uIcc a b) :=
      fun t ht => (hLv i t ht).continuousAt.continuousWithinAt
    exact ((hLq i).mul hη_cont).add (hLv_cont.mul (hη' i)) |>.intervalIntegrable
  have hcont_el : ∀ i : Fin n, IntervalIntegrable
      (fun t => eulerLagrange L φ i t * η t i) volume a b := by
    intro i
    have hη_cont : ContinuousOn (fun t => η t i) (Set.uIcc a b) :=
      fun t ht => (hη i t ht).continuousAt.continuousWithinAt
    exact (((hLq i).sub (hLv' i)).mul hη_cont).intervalIntegrable
  rw [firstVariation, intervalIntegral_sum Finset.univ _ a b (fun i _ => hcont_term i),
    intervalIntegral_sum Finset.univ _ a b (fun i _ => hcont_el i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hη_cont : ContinuousOn (fun t => η t i) (Set.uIcc a b) :=
    fun t ht => (hη i t ht).continuousAt.continuousWithinAt
  have hLv_cont : ContinuousOn (L_v L φ i) (Set.uIcc a b) :=
    fun t ht => (hLv i t ht).continuousAt.continuousWithinAt
  have hibp : ∫ t in a..b, L_v L φ i t * deriv (fun s => η s i) t =
      L_v L φ i b * η b i - L_v L φ i a * η a i -
        ∫ t in a..b, deriv (L_v L φ i) t * η t i := by
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t ht => (hLv i t ht).hasDerivAt)
      (fun t ht => (hη i t ht).hasDerivAt)
      (hLv' i).intervalIntegrable
      (hη' i).intervalIntegrable
  rw [ha, hb] at hibp
  simp only [Pi.zero_apply, mul_zero, sub_zero, zero_sub] at hibp
  have hadd1 : (∫ t in a..b, L_q L φ i t * η t i + L_v L φ i t * deriv (fun s => η s i) t) =
      (∫ t in a..b, L_q L φ i t * η t i) +
        ∫ t in a..b, L_v L φ i t * deriv (fun s => η s i) t := by
    simpa using intervalIntegral.integral_add (μ := volume)
      ((hLq i).mul hη_cont).intervalIntegrable (hLv_cont.mul (hη' i)).intervalIntegrable
  have hsub1 : (∫ t in a..b, L_q L φ i t * η t i - deriv (L_v L φ i) t * η t i) =
      (∫ t in a..b, L_q L φ i t * η t i) -
        ∫ t in a..b, deriv (L_v L φ i) t * η t i := by
    simpa using intervalIntegral.integral_sub (μ := volume)
      ((hLq i).mul hη_cont).intervalIntegrable ((hLv' i).mul hη_cont).intervalIntegrable
  rw [hadd1, hibp]
  have hsub : ∫ t in a..b, eulerLagrange L φ i t * η t i =
      ∫ t in a..b, L_q L φ i t * η t i - deriv (L_v L φ i) t * η t i := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [eulerLagrange, sub_mul]
  rw [hsub, hsub1]
  ring

private noncomputable def bumpPoly (c d t : ℝ) : ℝ :=
  if c ≤ t ∧ t ≤ d then (t - c) ^ 2 * (d - t) ^ 2 else 0

private lemma hasDerivAt_bumpPoly (c d : ℝ) (hcd : c < d) (t : ℝ) :
    HasDerivAt (bumpPoly c d)
      (if c ≤ t ∧ t ≤ d then
        2 * (t - c) * (d - t) ^ 2 - 2 * (t - c) ^ 2 * (d - t)
      else 0) t := by
  let P : ℝ → ℝ := fun x => (x - c) ^ 2 * (d - x) ^ 2
  let P' : ℝ → ℝ := fun x => 2 * (x - c) * (d - x) ^ 2 - 2 * (x - c) ^ 2 * (d - x)
  have hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x := by
    intro x
    have h1 : HasDerivAt (fun y => (y - c) ^ 2) (2 * (x - c)) x := by
      have hsub : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
      have hsq := hsub.mul hsub
      simp only [← sq] at hsq
      convert hsq using 1
      ring
    have h2 : HasDerivAt (fun y => (d - y) ^ 2) (-2 * (d - x)) x := by
      have hsub : HasDerivAt (fun y : ℝ => d - y) (-1) x := (hasDerivAt_id x).const_sub d
      have hsq := hsub.mul hsub
      simp only [← sq] at hsq
      convert hsq using 1
      ring
    convert h1.mul h2 using 1
    simp only [P']
    ring
  by_cases hct : t < c
  · have hev : bumpPoly c d =ᶠ[nhds t] 0 := by
      filter_upwards [Iio_mem_nhds hct] with x hx
      simp [bumpPoly, not_le.mpr (lt_of_lt_of_le hx le_rfl)]
    rw [ite_eq_right_iff.mpr fun h => by linarith]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases htd : d < t
    · have hev : bumpPoly c d =ᶠ[nhds t] 0 := by
        filter_upwards [Ioi_mem_nhds htd] with x hx
        simp [bumpPoly, not_le.mpr hx]
      rw [ite_eq_right_iff.mpr fun h => by linarith]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · push Not at hct htd
      by_cases hc_eq : t = c
      · subst t
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨le_rfl, hcd.le⟩ h]
        rw [show 2 * (c - c) * (d - c) ^ 2 - 2 * (c - c) ^ 2 * (d - c) = 0 by ring]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hle : ∀ᶠ s in nhdsWithin (0 : ℝ) {0}ᶜ,
            ‖s⁻¹ • (bumpPoly c d (c + s) - bumpPoly c d c)‖ ≤ |s| * (|d - c| + |s|) ^ 2 := by
          filter_upwards [self_mem_nhdsWithin] with s _
          by_cases hs : c ≤ c + s ∧ c + s ≤ d
          · have hbc : bumpPoly c d c = 0 := by simp [bumpPoly, hcd.le]
            have hbs : bumpPoly c d (c + s) = s ^ 2 * (d - (c + s)) ^ 2 := by
              simp [bumpPoly, hs]
            rw [hbs, hbc, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
            have hs_ne : s ≠ 0 := by
              intro h0; subst h0; simp at *
            by_cases hs0 : s = 0
            · subst hs0; simp
            · have hinv : |s|⁻¹ * (|s| ^ 2 * |d - (c + s)| ^ 2) = |s| * |d - (c + s)| ^ 2 := by
                rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hs0), one_mul]
              rw [hinv]
              gcongr
              calc |d - (c + s)| = |(d - c) + (-s)| := by ring_nf
                _ ≤ |d - c| + |-s| := abs_add_le _ _
                _ = |d - c| + |s| := by rw [abs_neg]
          · have hbc : bumpPoly c d c = 0 := by simp [bumpPoly, hcd.le]
            have hbs : bumpPoly c d (c + s) = 0 := by
              simp only [bumpPoly, ite_eq_right_iff.mpr fun h => absurd h hs]
            rw [hbs, hbc, sub_zero, smul_zero, norm_zero]
            positivity
        refine squeeze_zero_norm' hle ?_
        have htend : Tendsto (fun s : ℝ => |s| * (|d - c| + |s|) ^ 2) (nhds 0) (nhds 0) := by
          have hc : Continuous (fun s : ℝ => |s| * (|d - c| + |s|) ^ 2) := by fun_prop
          simpa using hc.tendsto 0
        exact htend.mono_left nhdsWithin_le_nhds
      · by_cases hd_eq : t = d
        · subst t
          rw [ite_eq_left_iff.mpr fun h => absurd ⟨hcd.le, le_rfl⟩ h]
          rw [show 2 * (d - c) * (d - d) ^ 2 - 2 * (d - c) ^ 2 * (d - d) = 0 by ring]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have hle : ∀ᶠ s in nhdsWithin (0 : ℝ) {0}ᶜ,
              ‖s⁻¹ • (bumpPoly c d (d + s) - bumpPoly c d d)‖ ≤ (|d - c| + |s|) ^ 2 * |s| := by
            filter_upwards [self_mem_nhdsWithin] with s _
            by_cases hs : c ≤ d + s ∧ d + s ≤ d
            · have hbd : bumpPoly c d d = 0 := by simp [bumpPoly, hcd.le]
              have hbs : bumpPoly c d (d + s) = (d + s - c) ^ 2 * (-s) ^ 2 := by
                simp only [bumpPoly, hs, and_self, ↓reduceIte]
                ring_nf
              rw [hbs, hbd, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_neg]
              by_cases hs0 : s = 0
              · subst hs0; simp
              · have hinv : |s|⁻¹ * (|d + s - c| ^ 2 * |s| ^ 2) = |d + s - c| ^ 2 * |s| := by
                  field_simp [abs_ne_zero.mpr hs0]
                rw [hinv]
                gcongr
                calc |d + s - c| = |(d - c) + s| := by ring_nf
                  _ ≤ |d - c| + |s| := abs_add_le _ _
            · have hbd : bumpPoly c d d = 0 := by simp [bumpPoly, hcd.le]
              have hbs : bumpPoly c d (d + s) = 0 := by
                simp only [bumpPoly, ite_eq_right_iff.mpr fun h => absurd h hs]
              rw [hbs, hbd, sub_zero, smul_zero, norm_zero]
              positivity
          refine squeeze_zero_norm' hle ?_
          have htend : Tendsto (fun s : ℝ => (|d - c| + |s|) ^ 2 * |s|) (nhds 0) (nhds 0) := by
            have hc : Continuous (fun s : ℝ => (|d - c| + |s|) ^ 2 * |s|) := by fun_prop
            simpa using hc.tendsto 0
          exact htend.mono_left nhdsWithin_le_nhds
        · have hct_lt : c < t := lt_of_le_of_ne hct (Ne.symm hc_eq)
          have htd_lt : t < d := lt_of_le_of_ne htd hd_eq
          rw [ite_eq_left_iff.mpr fun h => absurd ⟨hct, htd⟩ h]
          have hev : bumpPoly c d =ᶠ[nhds t] P := by
            filter_upwards [Ioo_mem_nhds hct_lt htd_lt] with x hx
            simp [bumpPoly, P, hx.1.le, hx.2.le]
          exact (hP_deriv t).congr_of_eventuallyEq hev

private lemma continuous_deriv_bumpPoly (c d : ℝ) (hcd : c < d) :
    Continuous (deriv (bumpPoly c d)) := by
  have hderiv : deriv (bumpPoly c d) = fun t =>
      if c ≤ t ∧ t ≤ d then
        2 * (t - c) * (d - t) ^ 2 - 2 * (t - c) ^ 2 * (d - t)
      else 0 := by
    funext t
    exact (hasDerivAt_bumpPoly c d hcd t).deriv
  rw [hderiv]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases hct : t < c
  · have hev : (fun x => if c ≤ x ∧ x ≤ d then
        2 * (x - c) * (d - x) ^ 2 - 2 * (x - c) ^ 2 * (d - x) else 0) =ᶠ[nhds t] 0 := by
      filter_upwards [Iio_mem_nhds hct] with x hx
      simp [not_le.mpr hx]
    exact continuousAt_const.congr hev.symm
  · by_cases htd : d < t
    · have hev : (fun x => if c ≤ x ∧ x ≤ d then
          2 * (x - c) * (d - x) ^ 2 - 2 * (x - c) ^ 2 * (d - x) else 0) =ᶠ[nhds t] 0 := by
        filter_upwards [Ioi_mem_nhds htd] with x hx
        simp [not_le.mpr hx]
      exact continuousAt_const.congr hev.symm
    · push Not at hct htd
      let Q : ℝ → ℝ := fun x => 2 * (x - c) * (d - x) ^ 2 - 2 * (x - c) ^ 2 * (d - x)
      have hQ_cont : Continuous Q := by fun_prop
      have hzero_c : Q c = 0 := by simp [Q]
      have hzero_d : Q d = 0 := by simp [Q]
      have hle : ∀ x, (if c ≤ x ∧ x ≤ d then Q x else 0) =
          Q (min (max x c) d) := by
        intro x
        by_cases hx : c ≤ x ∧ x ≤ d
        · rw [ite_eq_left_iff.mpr fun h => absurd hx h, max_eq_left hx.1, min_eq_left hx.2]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hx]
          by_cases hxc : x < c
          · rw [max_eq_right hxc.le, min_eq_left hcd.le, hzero_c]
          · have hdx : d < x := lt_of_not_ge fun h => hx ⟨not_lt.mp hxc, h⟩
            rw [max_eq_left (hcd.le.trans hdx.le), min_eq_right hdx.le, hzero_d]
      change ContinuousAt (fun x => if c ≤ x ∧ x ≤ d then Q x else 0) t
      simp_rw [hle]
      exact (hQ_cont.comp ((continuous_id.max continuous_const).min continuous_const)).continuousAt

/-- **Fundamental lemma of calculus of variations** on `[a, b]`:
If `f` is continuous on `[a, b]` (`a < b`) and `∫_a^b f(t) ε(t) dt = 0` for every `C^1` function
`ε` vanishing with its derivative at `a` and `b`, then `f(t) = 0` for all `t ∈ [a, b]`. -/
theorem fundamental_lemma_calc_var {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hint : ∀ ε : ℝ → ℝ, Differentiable ℝ ε → Continuous (deriv ε) →
      ε a = 0 → ε b = 0 → deriv ε a = 0 → deriv ε b = 0 →
      ∫ t in a..b, f t * ε t = 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := by
  have hIoo : ∀ t ∈ Set.Ioo a b, f t = 0 := by
    intro t₀ ht₀
    by_contra hne
    wlog hpos : 0 < f t₀ generalizing f
    · have hf_neg : ContinuousOn (-f) (Set.Icc a b) := hf.neg
      have hint_neg : ∀ ε : ℝ → ℝ, Differentiable ℝ ε → Continuous (deriv ε) →
          ε a = 0 → ε b = 0 → deriv ε a = 0 → deriv ε b = 0 →
          ∫ t in a..b, (-f) t * ε t = 0 := by
        intro ε hε hε' ha hb ha' hb'
        have h1 := hint ε hε hε' ha hb ha' hb'
        simpa [neg_mul, intervalIntegral.integral_neg] using congr_arg Neg.neg h1
      have hneg_pos : 0 < (-f) t₀ := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hne)
      exact this hf_neg hint_neg (neg_ne_zero.mpr hne) hneg_pos
    have hcontAt : ContinuousWithinAt f (Set.Icc a b) t₀ := hf t₀ ⟨ht₀.1.le, ht₀.2.le⟩
    have hnhds : ContinuousAt f t₀ := hcontAt.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hnhds (f t₀ / 2) (by linarith)
    let δ' : ℝ := min (δ / 2) (min ((t₀ - a) / 2) ((b - t₀) / 2))
    have hδ'_pos : 0 < δ' := lt_min (by linarith) (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
    let c : ℝ := t₀ - δ'
    let d : ℝ := t₀ + δ'
    have hδ'_a : δ' ≤ (t₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ'_b : δ' ≤ (b - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hac : a < c := by linarith [ht₀.1]
    have hdb : d < b := by linarith [ht₀.2]
    have hcd : c < d := by linarith
    have hf_pos_on : ∀ t ∈ Set.Icc c d, f t₀ / 2 ≤ f t := by
      intro t ht
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ' ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [ht.1, ht.2]
      have hft := hδ hdist
      rw [Real.dist_eq, abs_lt] at hft
      linarith
    let ε := bumpPoly c d
    have hε_diff : Differentiable ℝ ε := fun x => (hasDerivAt_bumpPoly c d hcd x).differentiableAt
    have hε_cont : Continuous (deriv ε) := continuous_deriv_bumpPoly c d hcd
    have hε_a : ε a = 0 := by simp [ε, bumpPoly, not_le.mpr hac]
    have hε_b : ε b = 0 := by simp [ε, bumpPoly, not_le.mpr hdb]
    have hε'_a : deriv ε a = 0 := by
      rw [(hasDerivAt_bumpPoly c d hcd a).deriv, ite_eq_right_iff.mpr fun h => by linarith]
    have hε'_b : deriv ε b = 0 := by
      rw [(hasDerivAt_bumpPoly c d hcd b).deriv, ite_eq_right_iff.mpr fun h => by linarith]
    have h0 := hint ε hε_diff hε_cont hε_a hε_b hε'_a hε'_b
    have hnonneg : ∀ t ∈ Set.Ioc a b, 0 ≤ f t * ε t := by
      intro t _
      by_cases hcd_t : c ≤ t ∧ t ≤ d
      · exact mul_nonneg (by linarith [hf_pos_on t hcd_t]) (by simp [ε, bumpPoly, hcd_t]; positivity)
      · simp [ε, bumpPoly, hcd_t]
    have hpos_int : 0 < ∫ t in a..b, f t * ε t := by
      have hcont_int : ContinuousOn (fun t => f t * ε t) (Set.Icc a b) :=
        hf.mul hε_diff.continuous.continuousOn
      have hpos_t0 : 0 < f t₀ * ε t₀ := by
        have hc_le : c ≤ t₀ := by linarith
        have hd_le : t₀ ≤ d := by linarith
        have hε_t0 : 0 < ε t₀ := by
          simp only [ε, bumpPoly, hc_le, hd_le, and_self, ↓reduceIte]
          have h1 : 0 < t₀ - c := by linarith
          have h2 : 0 < d - t₀ := by linarith
          positivity
        exact mul_pos hpos hε_t0
      exact intervalIntegral.integral_pos hab hcont_int hnonneg ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, hpos_t0⟩
    linarith
  intro t ht
  by_cases hta : t = a
  · rw [hta]
    have : (nhdsWithin a (Set.Ioo a b)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact Set.left_mem_Icc.mpr hab.le)
    have hlim : Tendsto f (nhdsWithin a (Set.Ioo a b)) (nhds (f a)) :=
      (hf a (hta ▸ ht)).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
    have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) (nhdsWithin a (Set.Ioo a b)) (nhds 0) :=
      tendsto_const_nhds
    have heq : f =ᶠ[nhdsWithin a (Set.Ioo a b)] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hIoo x hx
    exact tendsto_nhds_unique (hlim.congr' heq) h0
  · by_cases htb : t = b
    · rw [htb]
      have : (nhdsWithin b (Set.Ioo a b)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact Set.right_mem_Icc.mpr hab.le)
      have hlim : Tendsto f (nhdsWithin b (Set.Ioo a b)) (nhds (f b)) :=
        (hf b (htb ▸ ht)).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
      have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) (nhdsWithin b (Set.Ioo a b)) (nhds 0) :=
        tendsto_const_nhds
      have heq : f =ᶠ[nhdsWithin b (Set.Ioo a b)] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact hIoo x hx
      exact tendsto_nhds_unique (hlim.congr' heq) h0
    · exact hIoo t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩

/-- **Noether's second theorem**:
If the action functional `S[φ] = ∫_a^b L(t, φ(t), φ'(t)) dt` is infinitesimally invariant
under local gauge transformations `δφ_i = R_i(ε) = a_i ε + b_i ε'` for every `C^1` gauge
parameter `ε` vanishing with its derivative at the endpoints `a` and `b`, then the
Euler-Lagrange expressions `E_i(φ)` satisfy the off-shell differential identity
`∑_i (a_i(t) E_i(φ)(t) - d/dt (b_i(t) E_i(φ)(t))) = 0` on `[a, b]`. -/
theorem noether_second_theorem {n : ℕ}
    (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (φ aCoeff bCoeff : ℝ → Fin n → ℝ) (a b : ℝ) (hab : a < b)
    (ha_cont : ∀ i, ContinuousOn (fun t => aCoeff t i) (Set.Icc a b))
    (hb_diff : ∀ i, ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ (fun s => bCoeff s i) t)
    (hb'_cont : ∀ i, ContinuousOn (deriv (fun s => bCoeff s i)) (Set.Icc a b))
    (hEL_diff : ∀ i, ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ (eulerLagrange L φ i) t)
    (hEL'_cont : ∀ i, ContinuousOn (deriv (eulerLagrange L φ i)) (Set.Icc a b))
    (hinv : ∀ ε : ℝ → ℝ, Differentiable ℝ ε → Continuous (deriv ε) →
      ε a = 0 → ε b = 0 → deriv ε a = 0 → deriv ε b = 0 →
      ∫ t in a..b, ∑ i : Fin n, eulerLagrange L φ i t * gaugeOp aCoeff bCoeff ε t i = 0) :
    ∀ t ∈ Set.Icc a b, gaugeOpAdj aCoeff bCoeff (fun s i => eulerLagrange L φ i s) t = 0 := by
  have hEL_cont : ∀ i : Fin n, ContinuousOn (eulerLagrange L φ i) (Set.Icc a b) :=
    fun i t ht => (hEL_diff i t (by simpa [Set.uIcc_of_le hab.le] using ht)).continuousAt.continuousWithinAt
  have hbE_diff : ∀ i : Fin n, ∀ t ∈ Set.uIcc a b,
      DifferentiableAt ℝ (fun s => bCoeff s i * eulerLagrange L φ i s) t :=
    fun i t ht => (hb_diff i t ht).mul (hEL_diff i t ht)
  have hbE'_cont : ∀ i : Fin n,
      ContinuousOn (deriv (fun s => bCoeff s i * eulerLagrange L φ i s)) (Set.Icc a b) := by
    intro i
    have hderiv_eq : Set.EqOn (deriv (fun s => bCoeff s i * eulerLagrange L φ i s))
        (fun s => deriv (fun u => bCoeff u i) s * eulerLagrange L φ i s +
          bCoeff s i * deriv (eulerLagrange L φ i) s) (Set.Icc a b) := by
      intro t ht
      have htu : t ∈ Set.uIcc a b := by simpa [Set.uIcc_of_le hab.le] using ht
      exact ((hb_diff i t htu).hasDerivAt.mul (hEL_diff i t htu).hasDerivAt).deriv
    have hb_cont : ContinuousOn (fun s => bCoeff s i) (Set.Icc a b) :=
      fun t ht => (hb_diff i t (by simpa [Set.uIcc_of_le hab.le] using ht)).continuousAt.continuousWithinAt
    exact ((hb'_cont i).mul (hEL_cont i) |>.add (hb_cont.mul (hEL'_cont i))).congr hderiv_eq
  have hadj_cont : ContinuousOn
      (gaugeOpAdj aCoeff bCoeff (fun s i => eulerLagrange L φ i s)) (Set.Icc a b) := by
    refine continuousOn_sum_finset Finset.univ _ (Set.Icc a b) fun i _ => ?_
    exact ((ha_cont i).mul (hEL_cont i)).sub (hbE'_cont i)
  refine fundamental_lemma_calc_var hab hadj_cont fun ε hε hε' ha hb ha' hb' => ?_
  have h0 := hinv ε hε hε' ha hb ha' hb'
  have hterm : ∀ i : Fin n, IntervalIntegrable
      (fun t => eulerLagrange L φ i t * gaugeOp aCoeff bCoeff ε t i) volume a b := by
    intro i
    have hcont : ContinuousOn (fun t => eulerLagrange L φ i t * gaugeOp aCoeff bCoeff ε t i)
        (Set.Icc a b) := by
      refine (hEL_cont i).mul ?_
      have hb_cont : ContinuousOn (fun s => bCoeff s i) (Set.Icc a b) :=
        fun t ht => (hb_diff i t (by simpa [Set.uIcc_of_le hab.le] using ht)).continuousAt.continuousWithinAt
      exact ((ha_cont i).mul hε.continuous.continuousOn).add
        (hb_cont.mul hε'.continuousOn)
    rw [← Set.uIcc_of_le hab.le] at hcont
    exact hcont.intervalIntegrable
  have hadj_term : ∀ i : Fin n, IntervalIntegrable
      (fun t => (aCoeff t i * eulerLagrange L φ i t -
        deriv (fun s => bCoeff s i * eulerLagrange L φ i s) t) * ε t) volume a b := by
    intro i
    have hcont : ContinuousOn (fun t => (aCoeff t i * eulerLagrange L φ i t -
        deriv (fun s => bCoeff s i * eulerLagrange L φ i s) t) * ε t) (Set.Icc a b) :=
      (((ha_cont i).mul (hEL_cont i)).sub (hbE'_cont i)).mul hε.continuous.continuousOn
    rw [← Set.uIcc_of_le hab.le] at hcont
    exact hcont.intervalIntegrable
  have hsum_eq : (∫ t in a..b, gaugeOpAdj aCoeff bCoeff (fun s i => eulerLagrange L φ i s) t * ε t) =
      ∫ t in a..b, ∑ i : Fin n, eulerLagrange L φ i t * gaugeOp aCoeff bCoeff ε t i := by
    simp_rw [gaugeOpAdj, Finset.sum_mul]
    rw [intervalIntegral_sum Finset.univ _ a b (fun i _ => hadj_term i),
      intervalIntegral_sum Finset.univ _ a b (fun i _ => hterm i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbE'_int : IntervalIntegrable
        (deriv (fun s => bCoeff s i * eulerLagrange L φ i s)) volume a b := by
      have hc := hbE'_cont i
      rw [← Set.uIcc_of_le hab.le] at hc
      exact hc.intervalIntegrable
    have hibp : ∫ t in a..b, (bCoeff t i * eulerLagrange L φ i t) * deriv ε t =
        (bCoeff b i * eulerLagrange L φ i b) * ε b -
          (bCoeff a i * eulerLagrange L φ i a) * ε a -
          ∫ t in a..b, deriv (fun s => bCoeff s i * eulerLagrange L φ i s) t * ε t :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t ht => (hbE_diff i t ht).hasDerivAt)
        (fun t _ => (hε t).hasDerivAt)
        hbE'_int
        (hε'.intervalIntegrable a b)
    rw [ha, hb] at hibp
    simp only [mul_zero, sub_zero, zero_sub] at hibp
    have haE_int : IntervalIntegrable (fun t => aCoeff t i * eulerLagrange L φ i t * ε t)
        volume a b := by
      have hc := ((ha_cont i).mul (hEL_cont i)).mul hε.continuous.continuousOn
      rw [← Set.uIcc_of_le hab.le] at hc
      exact hc.intervalIntegrable
    have hderivE_int : IntervalIntegrable
        (fun t => deriv (fun s => bCoeff s i * eulerLagrange L φ i s) t * ε t) volume a b := by
      have hc := (hbE'_cont i).mul hε.continuous.continuousOn
      rw [← Set.uIcc_of_le hab.le] at hc
      exact hc.intervalIntegrable
    have hbE_dε_int : IntervalIntegrable
        (fun t => (bCoeff t i * eulerLagrange L φ i t) * deriv ε t) volume a b := by
      have hb_cont : ContinuousOn (fun s => bCoeff s i) (Set.Icc a b) :=
        fun t ht => (hb_diff i t (by simpa [Set.uIcc_of_le hab.le] using ht)).continuousAt.continuousWithinAt
      have hc := (hb_cont.mul (hEL_cont i)).mul hε'.continuousOn
      rw [← Set.uIcc_of_le hab.le] at hc
      exact hc.intervalIntegrable
    have h1 : (∫ t in a..b, (aCoeff t i * eulerLagrange L φ i t -
        deriv (fun s => bCoeff s i * eulerLagrange L φ i s) t) * ε t) =
        (∫ t in a..b, aCoeff t i * eulerLagrange L φ i t * ε t) -
          ∫ t in a..b, deriv (fun s => bCoeff s i * eulerLagrange L φ i s) t * ε t := by
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub haE_int hderivE_int
    have h2 : (∫ t in a..b, eulerLagrange L φ i t * gaugeOp aCoeff bCoeff ε t i) =
        (∫ t in a..b, aCoeff t i * eulerLagrange L φ i t * ε t) +
          ∫ t in a..b, (bCoeff t i * eulerLagrange L φ i t) * deriv ε t := by
      have hring : ∀ t, eulerLagrange L φ i t * gaugeOp aCoeff bCoeff ε t i =
          aCoeff t i * eulerLagrange L φ i t * ε t +
            (bCoeff t i * eulerLagrange L φ i t) * deriv ε t := by
        intro t; simp only [gaugeOp]; ring
      simp_rw [hring]
      exact intervalIntegral.integral_add haE_int hbE_dε_int
    rw [h1, h2, hibp]
    ring
  rw [hsum_eq, h0]

end NoetherSecond
