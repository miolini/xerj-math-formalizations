module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ReynoldsTransport

open MeasureTheory intervalIntegral Matrix Filter Topology
open scoped Matrix

/-! ### 1D Reynolds Transport Theorem (Leibniz Integral Rule with Moving Endpoints) -/

/-- Moving upper-limit Leibniz rule: if `f` is continuous near `(t₀, u t₀)` and
`t ↦ ∫ x in c..u t₀, f t x` is differentiable at `t₀` with derivative `∫ x in c..u t₀, f_t t₀ x`
(via dominated convergence), then `t ↦ ∫ x in c..u t, f t x` has derivative
`(∫ x in c..u t₀, f_t t₀ x) + f t₀ (u t₀) * u'` at `t₀`. -/
theorem hasDerivAt_intervalIntegral_moving_upper
    {f : ℝ → ℝ → ℝ} {f_t : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {c t₀ u' : ℝ}
    {bound : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hu : HasDerivAt u u' t₀)
    (hf_cont : ContinuousAt (Function.uncurry f) (t₀, u t₀))
    (hf_int_nhds : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Metric.ball (u t₀) ε,
      IntervalIntegrable (f t) volume c y ∧ IntervalIntegrable (f t) volume (u t₀) y)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (f t) (volume.restrict (Set.uIoc c (u t₀))))
    (hF_int : IntervalIntegrable (f t₀) volume c (u t₀))
    (hF'_meas : AEStronglyMeasurable (f_t t₀) (volume.restrict (Set.uIoc c (u t₀))))
    (h_bound : ∀ᵐ x ∂volume, x ∈ Set.uIoc c (u t₀) →
      ∀ t ∈ Metric.ball t₀ ε, ‖f_t t x‖ ≤ bound x)
    (h_int_bound : IntervalIntegrable bound volume c (u t₀))
    (h_deriv : ∀ᵐ x ∂volume, x ∈ Set.uIoc c (u t₀) →
      ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s => f s x) (f_t t x) t) :
    HasDerivAt (fun t => ∫ x in c..u t, f t x)
      ((∫ x in c..u t₀, f_t t₀ x) + f t₀ (u t₀) * u') t₀ := by
  let y₀ := u t₀
  let I_t := ∫ x in c..y₀, f_t t₀ x
  let G : ℝ × ℝ → ℝ := fun p => ∫ x in c..p.2, f p.1 x
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    I_t • ContinuousLinearMap.fst ℝ ℝ ℝ + (f t₀ y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hG_t : HasDerivAt (fun t => ∫ x in c..y₀, f t x) I_t t₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f)
      (F' := f_t) (x₀ := t₀) (s := Metric.ball t₀ ε)
      (Metric.ball_mem_nhds t₀ hε) hF_meas hF_int hF'_meas h_bound h_int_bound h_deriv).2
  have hG_fderiv : HasFDerivAt G L (t₀, y₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h_part1 : (fun h : ℝ × ℝ =>
        (∫ x in c..(y₀ + h.2), f (t₀ + h.1) x) - (∫ x in c..y₀, f (t₀ + h.1) x) -
          f t₀ y₀ * h.2) =o[𝓝 (0 : ℝ × ℝ)] id := by
      rw [Asymptotics.isLittleO_iff]
      intro δ hδ
      have hcont0 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, y₀), ‖f p.1 p.2 - f t₀ y₀‖ ≤ δ := by
        have := hf_cont.eventually (Metric.closedBall_mem_nhds (f t₀ y₀) hδ)
        filter_upwards [this] with p hp
        simpa [Real.dist_eq, Function.uncurry] using hp
      rw [Metric.eventually_nhds_iff] at hcont0
      rcases hcont0 with ⟨r, hr_pos, hr⟩
      have h_ev_int : ∀ᶠ h : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ),
          IntervalIntegrable (f (t₀ + h.1)) volume c (y₀ + h.2) ∧
          IntervalIntegrable (f (t₀ + h.1)) volume c y₀ ∧
          IntervalIntegrable (f (t₀ + h.1)) volume y₀ (y₀ + h.2) := by
        have h1 : ∀ᶠ h : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ), ∀ y ∈ Metric.ball y₀ ε,
            IntervalIntegrable (f (t₀ + h.1)) volume c y ∧
            IntervalIntegrable (f (t₀ + h.1)) volume y₀ y := by
          have ht : Tendsto (fun h : ℝ × ℝ => t₀ + h.1) (𝓝 (0 : ℝ × ℝ)) (𝓝 t₀) := by
            convert (continuousAt_const.add continuousAt_fst :
              ContinuousAt ((fun _ : ℝ × ℝ => t₀) + Prod.fst) (0 : ℝ × ℝ)).tendsto using 1
            simp
          exact ht.eventually hf_int_nhds
        have h2 : ∀ᶠ h : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ), y₀ + h.2 ∈ Metric.ball y₀ ε := by
          have hy : Tendsto (fun h : ℝ × ℝ => y₀ + h.2) (𝓝 (0 : ℝ × ℝ)) (𝓝 y₀) := by
            convert (continuousAt_const.add continuousAt_snd :
              ContinuousAt ((fun _ : ℝ × ℝ => y₀) + Prod.snd) (0 : ℝ × ℝ)).tendsto using 1
            simp
          exact hy.eventually (Metric.ball_mem_nhds y₀ hε)
        have h3 : ∀ᶠ h : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ), y₀ ∈ Metric.ball y₀ ε :=
          Filter.Eventually.of_forall fun _ => Metric.mem_ball_self hε
        filter_upwards [h1, h2, h3] with h hh1 hh2 hh3
        exact ⟨(hh1 (y₀ + h.2) hh2).1, (hh1 y₀ hh3).1, (hh1 (y₀ + h.2) hh2).2⟩
      have h_ball : ∀ᶠ h : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ), ‖h‖ < r := by
        have := Metric.ball_mem_nhds (0 : ℝ × ℝ) hr_pos
        filter_upwards [this] with h hh
        simpa [dist_eq_norm] using hh
      filter_upwards [h_ev_int, h_ball] with h ⟨hint_cy, hint_cy₀, _⟩ h_norm
      have h_split : (∫ x in c..(y₀ + h.2), f (t₀ + h.1) x) - (∫ x in c..y₀, f (t₀ + h.1) x) =
          ∫ x in y₀..(y₀ + h.2), f (t₀ + h.1) x := by
        have := intervalIntegral.integral_add_adjacent_intervals hint_cy₀
          (by simpa [sub_eq_add_neg] using hint_cy₀.symm.trans hint_cy)
        linarith
      have h_const : f t₀ y₀ * h.2 = ∫ _x in y₀..(y₀ + h.2), f t₀ y₀ := by
        simp [intervalIntegral.integral_const, mul_comm]
      rw [h_split, h_const, ← intervalIntegral.integral_sub
        (by simpa using hint_cy₀.symm.trans hint_cy) intervalIntegrable_const]
      have h_bound_uIcc : ∀ x ∈ Set.uIcc y₀ (y₀ + h.2),
          ‖f (t₀ + h.1) x - f t₀ y₀‖ ≤ δ := by
        intro x hx
        have hx_dist : ‖x - y₀‖ ≤ ‖h.2‖ := by
          rcases Set.mem_uIcc.mp hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx1)]
            calc x - y₀ ≤ (y₀ + h.2) - y₀ := sub_le_sub_right hx2 y₀
              _ = h.2 := by ring
              _ ≤ |h.2| := le_abs_self h.2
          · rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx2)]
            calc -(x - y₀) = y₀ - x := by ring
              _ ≤ y₀ - (y₀ + h.2) := sub_le_sub_left hx1 y₀
              _ = -h.2 := by ring
              _ ≤ |h.2| := neg_le_abs h.2
        have hp_dist : dist (t₀ + h.1, x) (t₀, y₀) < r := by
          rw [Prod.dist_eq, max_lt_iff]
          have h1 : dist (t₀ + h.1) t₀ < r := by
            rw [dist_eq_norm, add_sub_cancel_left]
            exact lt_of_le_of_lt (norm_fst_le h) h_norm
          have h2 : dist x y₀ < r := by
            rw [dist_eq_norm]
            exact lt_of_le_of_lt (le_trans hx_dist (norm_snd_le h)) h_norm
          exact ⟨h1, h2⟩
        exact hr hp_dist
      have h_int_le := intervalIntegral.norm_integral_le_of_norm_le_const
        fun x hx => h_bound_uIcc x (Set.uIoc_subset_uIcc hx)
      rw [add_sub_cancel_left] at h_int_le
      calc ‖∫ x in y₀..(y₀ + h.2), (f (t₀ + h.1) x - f t₀ y₀)‖
          ≤ δ * ‖h.2‖ := by simpa [Real.norm_eq_abs] using h_int_le
        _ ≤ δ * ‖h‖ := mul_le_mul_of_nonneg_left (norm_snd_le h) hδ.le
    have h_part2 : (fun h : ℝ × ℝ =>
        (∫ x in c..y₀, f (t₀ + h.1) x) - (∫ x in c..y₀, f t₀ x) -
          I_t * h.1) =o[𝓝 (0 : ℝ × ℝ)] id := by
      have hG_o : (fun h₁ : ℝ =>
          (∫ x in c..y₀, f (t₀ + h₁) x) - (∫ x in c..y₀, f t₀ x) - I_t * h₁) =o[𝓝 (0 : ℝ)] id := by
        refine (hasDerivAt_iff_isLittleO_nhds_zero.mp hG_t).congr'
          (Filter.Eventually.of_forall fun h₁ => by simp [mul_comm])
          (Filter.Eventually.of_forall fun _ => rfl)
      have hfst : Tendsto (fun h : ℝ × ℝ => h.1) (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (continuousAt_fst : ContinuousAt Prod.fst (0 : ℝ × ℝ)).tendsto
      have h_comp := hG_o.comp_tendsto hfst
      have h_bigO : (id ∘ fun h : ℝ × ℝ => h.1) =O[𝓝 (0 : ℝ × ℝ)] id :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).isBigO_id (𝓝 (0 : ℝ × ℝ))
      exact h_comp.trans_isBigO h_bigO
    have h_sum := h_part1.add h_part2
    refine h_sum.congr' (Filter.Eventually.of_forall fun h => ?_) (Filter.Eventually.of_forall fun _ => rfl)
    simp [G, L]
    ring
  have h_comp := hG_fderiv.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk hu)
  exact h_comp.congr_deriv (by simp [L]; ring)

/-- **1D Reynolds transport theorem (Leibniz integral rule with moving endpoints)**:
`d/dt ∫_{a(t)}^{b(t)} f(t, x) dx = ∫_{a(t)}^{b(t)} ∂f/∂t (t, x) dx + f(t, b(t)) b'(t) - f(t, a(t)) a'(t)`. -/
theorem reynolds_transport_1d
    {f f_t : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t₀ a' b' : ℝ}
    {bound : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀)
    (hfa_cont : ContinuousAt (Function.uncurry f) (t₀, a t₀))
    (hfb_cont : ContinuousAt (Function.uncurry f) (t₀, b t₀))
    (hf_int_a : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Metric.ball (a t₀) ε,
      IntervalIntegrable (f t) volume (a t₀) y)
    (hf_int_b : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Metric.ball (b t₀) ε,
      IntervalIntegrable (f t) volume (a t₀) y ∧ IntervalIntegrable (f t) volume (b t₀) y)
    (hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (f t) (volume.restrict (Set.uIoc (a t₀) (b t₀))))
    (hF_int : IntervalIntegrable (f t₀) volume (a t₀) (b t₀))
    (hF'_meas : AEStronglyMeasurable (f_t t₀) (volume.restrict (Set.uIoc (a t₀) (b t₀))))
    (h_bound : ∀ᵐ x ∂volume, x ∈ Set.uIoc (a t₀) (b t₀) →
      ∀ t ∈ Metric.ball t₀ ε, ‖f_t t x‖ ≤ bound x)
    (h_int_bound : IntervalIntegrable bound volume (a t₀) (b t₀))
    (h_deriv : ∀ᵐ x ∂volume, x ∈ Set.uIoc (a t₀) (b t₀) →
      ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s => f s x) (f_t t x) t) :
    HasDerivAt (fun t => ∫ x in a t..b t, f t x)
      ((∫ x in a t₀..b t₀, f_t t₀ x) + f t₀ (b t₀) * b' - f t₀ (a t₀) * a') t₀ := by
  let c := a t₀
  have hb_deriv : HasDerivAt (fun t => ∫ x in c..b t, f t x)
      ((∫ x in c..b t₀, f_t t₀ x) + f t₀ (b t₀) * b') t₀ :=
    hasDerivAt_intervalIntegral_moving_upper hε hb hfb_cont hf_int_b hF_meas hF_int
      hF'_meas h_bound h_int_bound h_deriv
  have ha_deriv : HasDerivAt (fun t => ∫ x in c..a t, f t x)
      (0 + f t₀ (a t₀) * a') t₀ := by
    have hF_meas_c : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (f t) (volume.restrict (Set.uIoc c c)) := by
      simp
    have hF_int_c : IntervalIntegrable (f t₀) volume c c := IntervalIntegrable.refl
    have hF'_meas_c : AEStronglyMeasurable (f_t t₀) (volume.restrict (Set.uIoc c c)) := by
      simp
    have h_bound_c : ∀ᵐ x ∂volume, x ∈ Set.uIoc c c →
        ∀ t ∈ Metric.ball t₀ ε, ‖f_t t x‖ ≤ bound x := by
      simp
    have h_int_bound_c : IntervalIntegrable bound volume c c := IntervalIntegrable.refl
    have h_deriv_c : ∀ᵐ x ∂volume, x ∈ Set.uIoc c c →
        ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s => f s x) (f_t t x) t := by
      simp
    have hf_int_a' : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Metric.ball c ε,
        IntervalIntegrable (f t) volume c y ∧ IntervalIntegrable (f t) volume c y := by
      filter_upwards [hf_int_a] with t ht y hy
      exact ⟨ht y hy, ht y hy⟩
    simpa [c] using hasDerivAt_intervalIntegral_moving_upper hε ha hfa_cont hf_int_a'
      hF_meas_c hF_int_c hF'_meas_c h_bound_c h_int_bound_c h_deriv_c
  have hsub := hb_deriv.sub ha_deriv
  have heq : ∀ᶠ t in 𝓝 t₀, (∫ x in c..b t, f t x) - (∫ x in c..a t, f t x) =
      ∫ x in a t..b t, f t x := by
    have ha_ball : ∀ᶠ t in 𝓝 t₀, a t ∈ Metric.ball (a t₀) ε :=
      ha.continuousAt.eventually (Metric.ball_mem_nhds (a t₀) hε)
    have hb_ball : ∀ᶠ t in 𝓝 t₀, b t ∈ Metric.ball (b t₀) ε :=
      hb.continuousAt.eventually (Metric.ball_mem_nhds (b t₀) hε)
    filter_upwards [hf_int_a, hf_int_b, ha_ball, hb_ball] with t hta htb ha_m hb_m
    have h1 : IntervalIntegrable (f t) volume c (a t) := hta (a t) ha_m
    have h2 : IntervalIntegrable (f t) volume c (b t) := (htb (b t) hb_m).1
    have h3 : IntervalIntegrable (f t) volume (a t) (b t) := h1.symm.trans h2
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h3]
  have hsub' := hsub.congr_of_eventuallyEq (Filter.Eventually.mono heq fun _ ht => ht.symm)
  convert hsub' using 1
  ring

/-! ### Jacobi's Formula and Euler's Expansion Formula -/

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t₀ : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ j ∈ s, (∏ i ∈ s.erase j, f i t₀) * f' j) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t₀ := hasDerivAt_const t₀ 1
    simpa using h0
  | @insert a s ha ih =>
    have ha_d : HasDerivAt (f a) (f' a) t₀ := hf a (Finset.mem_insert_self a s)
    have hs_d := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := ha_d.mul hs_d
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · exact Finset.prod_insert (f := fun i => f i t) ha
    · rw [Finset.sum_insert ha, Finset.erase_insert ha]
      have hsum_s : (∑ j ∈ s, (∏ i ∈ (insert a s).erase j, f i t₀) * f' j) =
          f a t₀ * ∑ j ∈ s, (∏ i ∈ s.erase j, f i t₀) * f' j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : a ≠ j := fun h => ha (h ▸ hj)
        have h_not_mem : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
        have hpi : (∏ i ∈ insert a (s.erase j), f i t₀) = f a t₀ * ∏ i ∈ s.erase j, f i t₀ :=
          Finset.prod_insert h_not_mem
        rw [Finset.erase_insert_of_ne hne, hpi, mul_assoc]
      rw [hsum_s]
      ring

/-- **Jacobi's formula** for the derivative of the determinant:
`d/dt det(A(t)) = trace(adjugate(A(t)) * A'(t))`. -/
theorem hasDerivAt_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hA : ∀ i j : ι, HasDerivAt (fun t => A t i j) (A' i j) t₀) :
    HasDerivAt (fun t => (A t).det) ((A t₀).adjugate * A').trace t₀ := by
  have hdet : (fun t => (A t).det) =
      fun t => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A t (σ i) i := by
    ext t
    exact Matrix.det_apply' (A t)
  rw [hdet]
  have hsum : HasDerivAt
      (fun t => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A t (σ i) i)
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ∑ j : ι, (∏ i ∈ Finset.univ.erase j, A t₀ (σ i) i) * A' (σ j) j) t₀ := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    exact (hasDerivAt_finset_prod Finset.univ fun i _ => hA (σ i) i).const_mul
      (Equiv.Perm.sign σ : ℝ)
  refine hsum.congr_deriv ?_
  have hswap : (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ∑ j : ι, (∏ i ∈ Finset.univ.erase j, A t₀ (σ i) i) * A' (σ j) j) =
      ∑ j : ι, ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ((∏ i ∈ Finset.univ.erase j, A t₀ (σ i) i) * A' (σ j) j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  have hcol : ∀ j : ι,
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ((∏ i ∈ Finset.univ.erase j, A t₀ (σ i) i) * A' (σ j) j)) =
      ((A t₀).adjugate * A') j j := by
    intro j
    have hupd : ((A t₀).updateCol j (fun i => A' i j)).det =
        ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
          ((∏ i ∈ Finset.univ.erase j, A t₀ (σ i) i) * A' (σ j) j) := by
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      refine congrArg ((Equiv.Perm.sign σ : ℝ) * ·) ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [Matrix.updateCol_self]
      have hprod : (∏ i ∈ Finset.univ.erase j, (A t₀).updateCol j (fun i => A' i j) (σ i) i) =
          ∏ i ∈ Finset.univ.erase j, A t₀ (σ i) i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        exact Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)
      rw [hprod, mul_comm]
    rw [← hupd, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  simp_rw [hcol]
  rfl

/-- **Jacobi's formula (invertible case)**:
If `det(A(t₀)) ≠ 0`, then `d/dt det(A(t)) = det(A(t₀)) * trace(A(t₀)⁻¹ * A'(t₀))`. -/
theorem hasDerivAt_det_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hA : ∀ i j : ι, HasDerivAt (fun t => A t i j) (A' i j) t₀)
    (hdet : (A t₀).det ≠ 0) :
    HasDerivAt (fun t => (A t).det) ((A t₀).det * ((A t₀)⁻¹ * A').trace) t₀ := by
  have hd := hasDerivAt_det hA
  refine hd.congr_deriv ?_
  have hadj : (A t₀).adjugate = (A t₀).det • (A t₀)⁻¹ := by
    have h := Matrix.mul_adjugate (A t₀)
    have hinv := congrArg ((A t₀)⁻¹ * ·) h
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hinv
    exact hinv
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **Euler's expansion formula**:
If the deformation gradient `F(t, X)` satisfies `∂F/∂t = Dv * F` at `t₀` and `det(F(t₀, X)) ≠ 0`,
then the Jacobian determinant `J(t, X) = det(F(t, X))` satisfies `∂J/∂t = trace(Dv) * J = (∇·v) * J`. -/
theorem euler_expansion_formula {n : ℕ}
    {F : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Dv : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ} {t₀ : ℝ}
    (hF : ∀ i j : Fin n, HasDerivAt (fun t => F t X i j) ((Dv * F t₀ X) i j) t₀)
    (hdet : (F t₀ X).det ≠ 0) :
    HasDerivAt (fun t => (F t X).det) (Dv.trace * (F t₀ X).det) t₀ := by
  have hd := hasDerivAt_det_of_det_ne_zero hF hdet
  refine hd.congr_deriv ?_
  have htr : ((F t₀ X)⁻¹ * (Dv * F t₀ X)).trace = Dv.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
  rw [htr, mul_comm]

/-- Bridge from a `C²` flow `Φ(t, X)` with velocity `∂Φ/∂t = v(t, Φ(t, X))` to the
evolution equation `∂(D_X Φ)/∂t = (D_x v) * (D_X Φ)` via symmetry of mixed partial derivatives. -/
theorem hasDerivAt_jacobian_of_flow {n : ℕ}
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {v : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {t₀ : ℝ} {X : Fin n → ℝ}
    (hΦ_c2 : ContDiff ℝ 2 (Function.uncurry Φ))
    (hv_diff : DifferentiableAt ℝ (v t₀) (Φ t₀ X))
    (hflow : ∀ t Y, HasDerivAt (fun s => Φ s Y) (v t (Φ t Y)) t) :
    ∀ i j : Fin n,
      HasDerivAt (fun t => fderiv ℝ (Φ t) X (Pi.single j 1) i)
        ((LinearMap.toMatrix' (fderiv ℝ (v t₀) (Φ t₀ X)).toLinearMap *
          LinearMap.toMatrix' (fderiv ℝ (Φ t₀) X).toLinearMap) i j) t₀ := by
  intro i j
  let Ψ : ℝ × (Fin n → ℝ) → (Fin n → ℝ) := Function.uncurry Φ
  have hΨ_c2 : ContDiff ℝ 2 Ψ := hΦ_c2
  have hsymm := ((hΨ_c2.contDiffAt (x := (t₀, X))).isSymmSndFDerivAt (by simp)).eq
    (1, 0) (0, Pi.single j 1)
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) (t₀, X) :=
    (hΨ_c2.fderiv_right (m := 1) (by decide)).differentiable (by decide) (t₀, X)
  have h_clm1 : fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ Ψ p (0, Pi.single j 1)) (t₀, X) (1, 0) =
      fderiv ℝ (fderiv ℝ Ψ) (t₀, X) (1, 0) (0, Pi.single j 1) := by
    rw [fderiv_clm_apply hf_diff (differentiableAt_const _)]
    simp
  have h_clm2 : fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ Ψ p (1, 0)) (t₀, X) (0, Pi.single j 1) =
      fderiv ℝ (fderiv ℝ Ψ) (t₀, X) (0, Pi.single j 1) (1, 0) := by
    rw [fderiv_clm_apply hf_diff (differentiableAt_const _)]
    simp
  have h1 : fderiv ℝ (fun t => fderiv ℝ (fun Y => Φ t Y) X (Pi.single j 1)) t₀ 1 =
      fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ Ψ p (0, Pi.single j 1)) (t₀, X) (1, 0) := by
    have heq : (fun t => fderiv ℝ (fun Y => Φ t Y) X (Pi.single j 1)) =
        (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ Ψ p (0, Pi.single j 1)) ∘ (fun t => (t, X)) := by
      ext t k
      have hcomp : HasFDerivAt (fun Y => Ψ (t, Y))
          ((fderiv ℝ Ψ (t, X)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) X := by
        refine (hΨ_c2.differentiable (by decide) (t, X)).hasFDerivAt.comp X ?_
        exact (hasFDerivAt_const t X).prodMk (hasFDerivAt_id X)
      have hf_eq : fderiv ℝ (fun Y => Φ t Y) X = fderiv ℝ (fun Y => Ψ (t, Y)) X := rfl
      rw [hf_eq, hcomp.fderiv]
      simp
    rw [heq]
    have hdiff_p : DifferentiableAt ℝ
        (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ Ψ p (0, Pi.single j 1)) (t₀, X) :=
      hf_diff.clm_apply (differentiableAt_const _)
    have h_line : HasFDerivAt (fun t : ℝ => (t, X))
        (ContinuousLinearMap.inl ℝ ℝ (Fin n → ℝ)) t₀ :=
      (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const X t₀)
    have hcomp := (hdiff_p.hasFDerivAt.comp t₀ h_line).fderiv
    rw [hcomp]
    simp
  have h2 : fderiv ℝ (fun Y => fderiv ℝ (fun t => Φ t Y) t₀ 1) X (Pi.single j 1) =
      fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ Ψ p (1, 0)) (t₀, X) (0, Pi.single j 1) := by
    have heq : (fun Y => fderiv ℝ (fun t => Φ t Y) t₀ 1) =
        (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ Ψ p (1, 0)) ∘ (fun Y => (t₀, Y)) := by
      ext Y k
      have h_inl : HasFDerivAt (fun t : ℝ => (t, Y)) (ContinuousLinearMap.inl ℝ ℝ (Fin n → ℝ)) t₀ := by
        convert (hasFDerivAt_id (𝕜 := ℝ) t₀).prodMk (hasFDerivAt_const Y t₀)
        · rfl
        · rfl
      have hcomp : HasFDerivAt (fun t => Ψ (t, Y))
          ((fderiv ℝ Ψ (t₀, Y)).comp (ContinuousLinearMap.inl ℝ ℝ (Fin n → ℝ))) t₀ := by
        simpa [Function.comp] using
          (hΨ_c2.differentiable (by decide) (t₀, Y)).hasFDerivAt.comp t₀ h_inl
      have hf_eq : fderiv ℝ (fun t => Φ t Y) t₀ = fderiv ℝ (fun t => Ψ (t, Y)) t₀ := rfl
      rw [hf_eq, hcomp.fderiv]
      simp
    rw [heq]
    have hdiff_p : DifferentiableAt ℝ
        (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ Ψ p (1, 0)) (t₀, X) :=
      hf_diff.clm_apply (differentiableAt_const _)
    have h_line : HasFDerivAt (fun Y : Fin n → ℝ => (t₀, Y))
        (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) X :=
      (hasFDerivAt_const t₀ X).prodMk (hasFDerivAt_id X)
    have hcomp := (hdiff_p.hasFDerivAt.comp X h_line).fderiv
    rw [hcomp]
    simp
  have hdiff_t : DifferentiableAt ℝ (fun t => fderiv ℝ (Φ t) X (Pi.single j 1)) t₀ := by
    have heq : (fun t => fderiv ℝ (Φ t) X (Pi.single j 1)) =
        (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ Ψ p (0, Pi.single j 1)) ∘ (fun t => (t, X)) := by
      ext t k
      have hcomp : HasFDerivAt (fun Y => Ψ (t, Y))
          ((fderiv ℝ Ψ (t, X)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) X := by
        refine (hΨ_c2.differentiable (by decide) (t, X)).hasFDerivAt.comp X ?_
        exact (hasFDerivAt_const t X).prodMk (hasFDerivAt_id X)
      have hf_eq : fderiv ℝ (fun Y => Φ t Y) X = fderiv ℝ (fun Y => Ψ (t, Y)) X := rfl
      rw [hf_eq, hcomp.fderiv]
      simp
    rw [heq]
    exact (hf_diff.clm_apply (differentiableAt_const _)).comp t₀
      ((differentiableAt_id).prodMk (differentiableAt_const _))
  have hderiv_t : HasDerivAt (fun t => fderiv ℝ (Φ t) X (Pi.single j 1) i)
      (fderiv ℝ (fun t => fderiv ℝ (Φ t) X (Pi.single j 1)) t₀ 1 i) t₀ := by
    have hproj : HasFDerivAt (fun w : Fin n → ℝ => w i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
        (fderiv ℝ (Φ t₀) X (Pi.single j 1)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
    exact (hproj.comp t₀ hdiff_t.hasFDerivAt).hasDerivAt
  refine hderiv_t.congr_deriv ?_
  have h_eval : fderiv ℝ (fun t => fderiv ℝ (Φ t) X (Pi.single j 1)) t₀ 1 =
      fderiv ℝ (fun Y => fderiv ℝ (fun t => Φ t Y) t₀ 1) X (Pi.single j 1) := by
    rw [h1, h2, h_clm1, h_clm2, hsymm]
  rw [h_eval]
  have h_ode : (fun Y => fderiv ℝ (fun t => Φ t Y) t₀ 1) = fun Y => v t₀ (Φ t₀ Y) := by
    ext Y k
    exact congrFun (hflow t₀ Y).deriv k
  rw [h_ode]
  have hΦ_diff : DifferentiableAt ℝ (Φ t₀) X := by
    have := (hΨ_c2.differentiable (by decide) (t₀, X))
    exact this.comp X ((differentiableAt_const t₀).prodMk differentiableAt_id)
  have hchain : fderiv ℝ (fun Y => v t₀ (Φ t₀ Y)) X =
      (fderiv ℝ (v t₀) (Φ t₀ X)).comp (fderiv ℝ (Φ t₀) X) :=
    (hv_diff.hasFDerivAt.comp X hΦ_diff.hasFDerivAt).fderiv
  rw [hchain]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.toMatrix'_apply, Matrix.mul_apply,
    ContinuousLinearMap.coe_coe]
  have hsum : (fderiv ℝ (Φ t₀) X (Pi.single j 1)) =
      ∑ k : Fin n, (fderiv ℝ (Φ t₀) X (Pi.single j 1) k) • Pi.single k (1 : ℝ) := by
    ext m
    simp [Pi.single_apply]
  calc fderiv ℝ (v t₀) (Φ t₀ X) (fderiv ℝ (Φ t₀) X (Pi.single j 1)) i
      = fderiv ℝ (v t₀) (Φ t₀ X)
          (∑ k : Fin n, (fderiv ℝ (Φ t₀) X (Pi.single j 1) k) • Pi.single k (1 : ℝ)) i := by
        rw [← hsum]
    _ = ∑ k : Fin n, (fderiv ℝ (Φ t₀) X (Pi.single j 1) k) *
          (fderiv ℝ (v t₀) (Φ t₀ X) (Pi.single k 1) i) := by
        rw [map_sum]
        simp [map_smul, Finset.sum_apply]
    _ = ∑ k : Fin n, fderiv ℝ (v t₀) (Φ t₀ X) (Pi.single k 1) i *
          fderiv ℝ (Φ t₀) X (Pi.single j 1) k := by
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! ### nD Reynolds Transport Theorem -/

/-- **Material derivative**: along the trajectory `t ↦ Φ(t, X)` with velocity `v(t₀, Φ(t₀, X))`,
`d/dt f(t, Φ(t, X)) = ∂f/∂t + ∇f · v`. -/
theorem material_deriv {n : ℕ}
    {f : ℝ → (Fin n → ℝ) → ℝ} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {v : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {f_t : ℝ → (Fin n → ℝ) → ℝ} {grad_f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {t₀ : ℝ} {X : Fin n → ℝ}
    (hf_diff : HasFDerivAt (Function.uncurry f)
      ((f_t t₀ (Φ t₀ X)) • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ) +
        (∑ k : Fin n, (grad_f t₀ (Φ t₀ X) k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))) (t₀, Φ t₀ X))
    (hΦ_deriv : HasDerivAt (fun t => Φ t X) (v t₀ (Φ t₀ X)) t₀) :
    HasDerivAt (fun t => f t (Φ t X))
      (f_t t₀ (Φ t₀ X) + grad_f t₀ (Φ t₀ X) ⬝ᵥ v t₀ (Φ t₀ X)) t₀ := by
  have hcomp := hf_diff.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk hΦ_deriv)
  exact hcomp.congr_deriv (by simp [dotProduct, mul_comm])

/-- **nD Reynolds transport theorem**:
For a material domain `Ω₀ ⊆ ℝⁿ`, flow `Φ(t, X)` with Jacobian determinant `J(t, X)`,
and scalar field `f(t, x)` satisfying the material derivative and Euler expansion laws,
`d/dt ∫_{Ω₀} f(t, Φ(t, X)) J(t, X) dX = ∫_{Ω₀} (∂f/∂t + ∇f · v + f (∇·v)) J(t, X) dX`. -/
theorem reynolds_transport_nd {n : ℕ}
    {Ω₀ : Set (Fin n → ℝ)}
    {f f_t : ℝ → (Fin n → ℝ) → ℝ}
    {Φ v grad_f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {div_v J : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ : ℝ} {bound : (Fin n → ℝ) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun X => f t (Φ t X) * J t X) (volume.restrict Ω₀))
    (hF_int : IntegrableOn (fun X => f t₀ (Φ t₀ X) * J t₀ X) Ω₀ volume)
    (hF'_meas : AEStronglyMeasurable
      (fun X => (f_t t₀ (Φ t₀ X) + grad_f t₀ (Φ t₀ X) ⬝ᵥ v t₀ (Φ t₀ X) +
        f t₀ (Φ t₀ X) * div_v t₀ (Φ t₀ X)) * J t₀ X)
      (volume.restrict Ω₀))
    (h_bound : ∀ᵐ X ∂(volume.restrict Ω₀), ∀ t ∈ Metric.ball t₀ ε,
      ‖(f_t t (Φ t X) + grad_f t (Φ t X) ⬝ᵥ v t (Φ t X) +
        f t (Φ t X) * div_v t (Φ t X)) * J t X‖ ≤ bound X)
    (h_int_bound : IntegrableOn bound Ω₀ volume)
    (h_mat : ∀ᵐ X ∂(volume.restrict Ω₀), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s => f s (Φ s X))
        (f_t t (Φ t X) + grad_f t (Φ t X) ⬝ᵥ v t (Φ t X)) t)
    (h_euler : ∀ᵐ X ∂(volume.restrict Ω₀), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s => J s X) (div_v t (Φ t X) * J t X) t) :
    HasDerivAt (fun t => ∫ X in Ω₀, f t (Φ t X) * J t X)
      (∫ X in Ω₀, (f_t t₀ (Φ t₀ X) + grad_f t₀ (Φ t₀ X) ⬝ᵥ v t₀ (Φ t₀ X) +
        f t₀ (Φ t₀ X) * div_v t₀ (Φ t₀ X)) * J t₀ X) t₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hε)
    hF_meas hF_int hF'_meas h_bound h_int_bound ?_).2
  filter_upwards [h_mat, h_euler] with X hX_mat hX_euler t ht
  have hprod := (hX_mat t ht).mul (hX_euler t ht)
  refine hprod.congr_deriv ?_
  ring

end ReynoldsTransport
