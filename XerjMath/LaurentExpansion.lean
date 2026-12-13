module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Laurent Expansion Theorem

This file formalizes the Laurent expansion theorem for a function `f : ℂ → ℂ` holomorphic on an
open annulus `annulus c r R = {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < R}` (`0 ≤ r < R`):

1. The Laurent coefficients
   `laurentPos f c ρ n = (2 * π * I)⁻¹ * ∮ w in C(c, ρ), f w / (w - c) ^ (n + 1)`
   and
   `laurentNeg f c ρ m = (2 * π * I)⁻¹ * ∮ w in C(c, ρ), f w * (w - c) ^ m`
   are independent of `ρ ∈ (r, R)`.
2. For every `z ∈ annulus c r R`, both series converge absolutely and
   `f z = (∑' n : ℕ, a n * (z - c) ^ n) + (∑' m : ℕ, b m * (z - c) ^ (-(m + 1 : ℤ)))`
   where `a n = laurentPos f c ρ n` and `b m = laurentNeg f c ρ m` (representing `b_{m+1}`).
3. Uniqueness of the Laurent coefficients.

## Main declarations

* `LaurentExpansion.annulus`: the open annulus `{z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < R}`.
* `LaurentExpansion.laurentPos`, `LaurentExpansion.laurentNeg`: the Laurent coefficients.
* `LaurentExpansion.laurentPos_eq_of_mem_Ioo`, `LaurentExpansion.laurentNeg_eq_of_mem_Ioo`:
  independence of the contour radius `ρ ∈ (r, R)`.
* `LaurentExpansion.cauchy_integral_annulus`: Cauchy's integral formula on an annulus.
* `LaurentExpansion.laurent_expansion`: existence and series representation on `annulus c r R`.
* `LaurentExpansion.laurent_uniqueness`: uniqueness of Laurent series coefficients.
-/

open Complex Metric Filter Topology

namespace LaurentExpansion

public section

/-- The open annulus centered at `c` with inner radius `r` and outer radius `R`. -/
def annulus (c : ℂ) (r R : ℝ) : Set ℂ :=
  {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < R}

/-- The nonnegative-index Laurent coefficient `a_n = (2πi)⁻¹ ∮_{C(c, ρ)} f(w) (w - c)^{-(n+1)} dw`. -/
noncomputable def laurentPos (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) (n : ℕ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ w in C(c, ρ), f w / (w - c) ^ (n + 1)

/-- The negative-index Laurent coefficient `b_{m+1} = (2πi)⁻¹ ∮_{C(c, ρ)} f(w) (w - c)^m dw`. -/
noncomputable def laurentNeg (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) (m : ℕ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ w in C(c, ρ), f w * (w - c) ^ m

private lemma continuousOn_sphere_of_differentiableOn_annulus {f : ℂ → ℂ} {c : ℂ} {r R ρ : ℝ}
    (hf : DifferentiableOn ℂ f (annulus c r R)) (hρ : ρ ∈ Set.Ioo r R) (hr0 : 0 ≤ r) :
    ContinuousOn f (sphere c |ρ|) := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hr0 hρ.1
  rw [abs_of_pos hρ_pos]
  refine hf.continuousOn.mono fun w hw => ?_
  rw [mem_sphere_iff_norm] at hw
  exact ⟨hw ▸ hρ.1, hw ▸ hρ.2⟩

private lemma circleIntegrable_annulus {f : ℂ → ℂ} {c : ℂ} {r R ρ : ℝ}
    (hf : DifferentiableOn ℂ f (annulus c r R)) (hρ : ρ ∈ Set.Ioo r R) (hr0 : 0 ≤ r) :
    CircleIntegrable f c ρ :=
  (continuousOn_sphere_of_differentiableOn_annulus hf hρ hr0).circleIntegrable'

/-- Independence of `laurentPos` from the contour radius `ρ ∈ (r, R)`. -/
theorem laurentPos_eq_of_mem_Ioo {f : ℂ → ℂ} {c : ℂ} {r R ρ₁ ρ₂ : ℝ} (hr0 : 0 ≤ r)
    (hf : DifferentiableOn ℂ f (annulus c r R))
    (hρ₁ : ρ₁ ∈ Set.Ioo r R) (hρ₂ : ρ₂ ∈ Set.Ioo r R) (n : ℕ) :
    laurentPos f c ρ₁ n = laurentPos f c ρ₂ n := by
  wlog hle : ρ₁ ≤ ρ₂ generalizing ρ₁ ρ₂
  · exact (this hρ₂ hρ₁ (le_of_not_ge hle)).symm
  unfold laurentPos
  congr 1
  have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_lt hr0 hρ₁.1
  have hsub1 : closedBall c ρ₂ \ ball c ρ₁ ⊆ annulus c r R := by
    intro w ⟨hw2, hw1⟩
    rw [mem_closedBall, dist_eq_norm] at hw2
    rw [mem_ball, dist_eq_norm, not_lt] at hw1
    exact ⟨lt_of_lt_of_le hρ₁.1 hw1, lt_of_le_of_lt hw2 hρ₂.2⟩
  have hsub2 : ball c ρ₂ \ closedBall c ρ₁ ⊆ annulus c r R := by
    intro w ⟨hw2, hw1⟩
    rw [mem_ball, dist_eq_norm] at hw2
    rw [mem_closedBall, dist_eq_norm, not_le] at hw1
    exact ⟨lt_trans hρ₁.1 hw1, lt_trans hw2 hρ₂.2⟩
  have hne : ∀ w ∈ closedBall c ρ₂ \ ball c ρ₁, w - c ≠ 0 := fun w hw h0 => by
    have := (hsub1 hw).1
    rw [h0, norm_zero] at this
    linarith
  have hc : ContinuousOn (fun w => f w / (w - c) ^ (n + 1)) (closedBall c ρ₂ \ ball c ρ₁) := by
    refine (hf.continuousOn.mono hsub1).div ?_ (fun w hw => pow_ne_zero _ (hne w hw))
    exact (continuousOn_id.sub continuousOn_const).pow (n + 1)
  have hd : ∀ w ∈ (ball c ρ₂ \ closedBall c ρ₁) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun w => f w / (w - c) ^ (n + 1)) w := by
    intro w ⟨hw, _⟩
    have hw_ann : w ∈ annulus c r R := hsub2 hw
    have hw_ne : w - c ≠ 0 := fun h0 => by
      have := hw_ann.1
      rw [h0, norm_zero] at this
      linarith
    have hf_at : DifferentiableAt ℂ f w := by
      refine hf.differentiableAt ?_
      have hopen : IsOpen (annulus c r R) := by
        have : annulus c r R = (fun z => ‖z - c‖) ⁻¹' Set.Ioo r R := rfl
        rw [this]
        exact isOpen_Ioo.preimage (continuous_norm.comp (continuous_id.sub continuous_const))
      exact hopen.mem_nhds hw_ann
    refine hf_at.div ?_ (pow_ne_zero _ hw_ne)
    exact by fun_prop
  exact (circleIntegral_eq_of_differentiable_on_annulus_off_countable hρ₁_pos hle
    Set.countable_empty hc hd).symm

/-- Independence of `laurentNeg` from the contour radius `ρ ∈ (r, R)`. -/
theorem laurentNeg_eq_of_mem_Ioo {f : ℂ → ℂ} {c : ℂ} {r R ρ₁ ρ₂ : ℝ} (hr0 : 0 ≤ r)
    (hf : DifferentiableOn ℂ f (annulus c r R))
    (hρ₁ : ρ₁ ∈ Set.Ioo r R) (hρ₂ : ρ₂ ∈ Set.Ioo r R) (m : ℕ) :
    laurentNeg f c ρ₁ m = laurentNeg f c ρ₂ m := by
  wlog hle : ρ₁ ≤ ρ₂ generalizing ρ₁ ρ₂
  · exact (this hρ₂ hρ₁ (le_of_not_ge hle)).symm
  unfold laurentNeg
  congr 1
  have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_lt hr0 hρ₁.1
  have hsub1 : closedBall c ρ₂ \ ball c ρ₁ ⊆ annulus c r R := by
    intro w ⟨hw2, hw1⟩
    rw [mem_closedBall, dist_eq_norm] at hw2
    rw [mem_ball, dist_eq_norm, not_lt] at hw1
    exact ⟨lt_of_lt_of_le hρ₁.1 hw1, lt_of_le_of_lt hw2 hρ₂.2⟩
  have hsub2 : ball c ρ₂ \ closedBall c ρ₁ ⊆ annulus c r R := by
    intro w ⟨hw2, hw1⟩
    rw [mem_ball, dist_eq_norm] at hw2
    rw [mem_closedBall, dist_eq_norm, not_le] at hw1
    exact ⟨lt_trans hρ₁.1 hw1, lt_trans hw2 hρ₂.2⟩
  have hc : ContinuousOn (fun w => f w * (w - c) ^ m) (closedBall c ρ₂ \ ball c ρ₁) :=
    (hf.continuousOn.mono hsub1).mul ((continuousOn_id.sub continuousOn_const).pow m)
  have hd : ∀ w ∈ (ball c ρ₂ \ closedBall c ρ₁) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun w => f w * (w - c) ^ m) w := by
    intro w ⟨hw, _⟩
    have hw_ann : w ∈ annulus c r R := hsub2 hw
    have hf_at : DifferentiableAt ℂ f w := by
      refine hf.differentiableAt ?_
      have hopen : IsOpen (annulus c r R) := by
        have : annulus c r R = (fun z => ‖z - c‖) ⁻¹' Set.Ioo r R := rfl
        rw [this]
        exact isOpen_Ioo.preimage (continuous_norm.comp (continuous_id.sub continuous_const))
      exact hopen.mem_nhds hw_ann
    exact hf_at.mul (by fun_prop)
  exact (circleIntegral_eq_of_differentiable_on_annulus_off_countable hρ₁_pos hle
    Set.countable_empty hc hd).symm

/-- **Cauchy's integral formula on an annulus**: for `r < r₁ < ‖z - c‖ < R₁ < R`,
`2πi * f z = ∮_{C(c, R₁)} f(w)/(w - z) dw - ∮_{C(c, r₁)} f(w)/(w - z) dw`. -/
theorem cauchy_integral_annulus {f : ℂ → ℂ} {c z : ℂ} {r r₁ R₁ R : ℝ} (hr0 : 0 ≤ r)
    (hf : DifferentiableOn ℂ f (annulus c r R))
    (hr₁ : r < r₁) (hz₁ : r₁ < ‖z - c‖) (hz₂ : ‖z - c‖ < R₁) (hR₁ : R₁ < R) :
    (2 * Real.pi * I) * f z =
      (∮ w in C(c, R₁), f w / (w - z)) - (∮ w in C(c, r₁), f w / (w - z)) := by
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt hr0 hr₁
  have hR₁_pos : 0 < R₁ := lt_trans hr₁_pos (lt_trans hz₁ hz₂)
  have hle : r₁ ≤ R₁ := le_of_lt (lt_trans hz₁ hz₂)
  let q : ℂ → ℂ := fun w => if w = z then deriv f z else (f w - f z) / (w - z)
  have hsub1 : closedBall c R₁ \ ball c r₁ ⊆ annulus c r R := by
    intro w ⟨hw2, hw1⟩
    rw [mem_closedBall, dist_eq_norm] at hw2
    rw [mem_ball, dist_eq_norm, not_lt] at hw1
    exact ⟨lt_of_lt_of_le hr₁ hw1, lt_of_le_of_lt hw2 hR₁⟩
  have hsub2 : ball c R₁ \ closedBall c r₁ ⊆ annulus c r R := by
    intro w ⟨hw2, hw1⟩
    rw [mem_ball, dist_eq_norm] at hw2
    rw [mem_closedBall, dist_eq_norm, not_le] at hw1
    exact ⟨lt_trans hr₁ hw1, lt_trans hw2 hR₁⟩
  have hopen_ann : IsOpen (annulus c r R) := by
    have : annulus c r R = (fun w => ‖w - c‖) ⁻¹' Set.Ioo r R := rfl
    rw [this]
    exact isOpen_Ioo.preimage (continuous_norm.comp (continuous_id.sub continuous_const))
  have hz_ann : z ∈ annulus c r R := ⟨lt_trans hr₁ hz₁, lt_trans hz₂ hR₁⟩
  have hf_at_z : DifferentiableAt ℂ f z := hf.differentiableAt (hopen_ann.mem_nhds hz_ann)
  have hq_cont : ContinuousOn q (closedBall c R₁ \ ball c r₁) := by
    intro w hw
    by_cases hwz : w = z
    · subst hwz
      have hhas : HasDerivAt f (deriv f w) w := hf_at_z.hasDerivAt
      have htend : Tendsto (fun u => (f u - f w) / (u - w)) (𝓝[≠] w) (𝓝 (deriv f w)) := by
        have h := hhas.tendsto_slope
        refine h.congr fun u => ?_
        rw [slope_def_field]
      have h_ev : ∀ᶠ u in 𝓝[≠] w, q u = (f u - f w) / (u - w) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : u ≠ w := hu
        simp [q, hu']
      have hcw : ContinuousWithinAt q ({w}ᶜ) w := by
        rw [ContinuousWithinAt]
        have hqw : q w = deriv f w := by simp [q]
        rw [hqw]
        exact htend.congr' (h_ev.mono fun _ h => h.symm)
      rw [continuousWithinAt_compl_self] at hcw
      exact hcw.continuousWithinAt
    · have hopen_compl : IsOpen ({z}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      have h_ev : ∀ᶠ u in 𝓝 w, q u = (f u - f z) / (u - z) := by
        filter_upwards [hopen_compl.mem_nhds hwz] with u hu
        have hu' : u ≠ z := hu
        simp [q, hu']
      have hc_div : ContinuousWithinAt (fun u => (f u - f z) / (u - z))
          (closedBall c R₁ \ ball c r₁) w := by
        refine ((hf.continuousOn.mono hsub1 w hw).sub continuousWithinAt_const).div
          ((continuousAt_id.sub continuousAt_const).continuousWithinAt) (sub_ne_zero.mpr hwz)
      exact hc_div.congr_of_eventuallyEq (nhdsWithin_le_nhds h_ev) (by simp [q, hwz])
  have hq_diff : ∀ w ∈ (ball c R₁ \ closedBall c r₁) \ {z}, DifferentiableAt ℂ q w := by
    intro w ⟨hw, hwz⟩
    have hwz' : w ≠ z := hwz
    have hopen_compl : IsOpen ({z}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have h_ev : q =ᶠ[𝓝 w] fun u => (f u - f z) / (u - z) := by
      filter_upwards [hopen_compl.mem_nhds hwz'] with u hu
      have hu' : u ≠ z := hu
      simp [q, hu']
    have hf_at_w : DifferentiableAt ℂ f w := hf.differentiableAt (hopen_ann.mem_nhds (hsub2 hw))
    have hd_div : DifferentiableAt ℂ (fun u => (f u - f z) / (u - z)) w :=
      (hf_at_w.sub_const _).div (differentiableAt_id.sub_const z) (sub_ne_zero.mpr hwz')
    exact hd_div.congr_of_eventuallyEq h_ev
  have hq_eq := circleIntegral_eq_of_differentiable_on_annulus_off_countable hr₁_pos hle
    (Set.countable_singleton z) hq_cont hq_diff
  have hR₁_split : (∮ w in C(c, R₁), q w) =
      (∮ w in C(c, R₁), f w / (w - z)) - (2 * Real.pi * I) * f z := by
    have hq_congr : (∮ w in C(c, R₁), q w) = ∮ w in C(c, R₁), (f w / (w - z) - f z / (w - z)) := by
      refine circleIntegral.integral_congr hR₁_pos.le fun w hw => ?_
      have hwz : w ≠ z := fun h => by
        rw [h, mem_sphere_iff_norm] at hw
        linarith
      simp only [q, hwz, ↓reduceIte]
      ring
    have hint1 : CircleIntegrable (fun w => f w / (w - z)) c R₁ := by
      refine ContinuousOn.circleIntegrable' ?_
      intro w hw
      rw [abs_of_pos hR₁_pos] at hw
      have hw_ann : w ∈ annulus c r R := by
        rw [mem_sphere_iff_norm] at hw
        exact ⟨hw ▸ lt_trans hr₁ (lt_trans hz₁ hz₂), hw ▸ hR₁⟩
      have hwz : w ≠ z := fun h => by
        rw [h, mem_sphere_iff_norm] at hw
        linarith
      exact ((hf.differentiableAt (hopen_ann.mem_nhds hw_ann)).continuousAt.div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hwz)).continuousWithinAt
    have hint2 : CircleIntegrable (fun w => f z / (w - z)) c R₁ := by
      refine ContinuousOn.circleIntegrable' ?_
      intro w hw
      rw [abs_of_pos hR₁_pos] at hw
      have hwz : w ≠ z := fun h => by
        rw [h, mem_sphere_iff_norm] at hw
        linarith
      exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hwz)).continuousWithinAt
    have h_const_int : (∮ w in C(c, R₁), f z / (w - z)) = (2 * Real.pi * I) * f z := by
      have hmul : (fun w => f z / (w - z)) = fun w => f z * (w - z)⁻¹ := by
        ext w; ring
      rw [hmul, circleIntegral.integral_const_mul]
      have hz_ball : z ∈ ball c R₁ := by
        rw [mem_ball, dist_eq_norm]
        exact hz₂
      have h1 := circleIntegral.integral_sub_inv_of_mem_ball hz_ball
      rw [h1]
      ring
    rw [hq_congr, circleIntegral.integral_sub hint1 hint2, h_const_int]
  have hr₁_split : (∮ w in C(c, r₁), q w) = ∮ w in C(c, r₁), f w / (w - z) := by
    have hq_congr : (∮ w in C(c, r₁), q w) = ∮ w in C(c, r₁), (f w / (w - z) - f z / (w - z)) := by
      refine circleIntegral.integral_congr hr₁_pos.le fun w hw => ?_
      have hwz : w ≠ z := fun h => by
        rw [h, mem_sphere_iff_norm] at hw
        linarith
      simp only [q, hwz, ↓reduceIte]
      ring
    have hint1 : CircleIntegrable (fun w => f w / (w - z)) c r₁ := by
      refine ContinuousOn.circleIntegrable' ?_
      intro w hw
      rw [abs_of_pos hr₁_pos] at hw
      have hw_ann : w ∈ annulus c r R := by
        rw [mem_sphere_iff_norm] at hw
        exact ⟨hw ▸ hr₁, hw ▸ lt_trans (lt_trans hz₁ hz₂) hR₁⟩
      have hwz : w ≠ z := fun h => by
        rw [h, mem_sphere_iff_norm] at hw
        linarith
      exact ((hf.differentiableAt (hopen_ann.mem_nhds hw_ann)).continuousAt.div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hwz)).continuousWithinAt
    have hint2 : CircleIntegrable (fun w => f z / (w - z)) c r₁ := by
      refine ContinuousOn.circleIntegrable' ?_
      intro w hw
      rw [abs_of_pos hr₁_pos] at hw
      have hwz : w ≠ z := fun h => by
        rw [h, mem_sphere_iff_norm] at hw
        linarith
      exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hwz)).continuousWithinAt
    have h_const_zero : (∮ w in C(c, r₁), f z / (w - z)) = 0 := by
      refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr₁_pos.le
        Set.countable_empty ?_ ?_
      · refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
        intro w hw h0
        rw [mem_closedBall, dist_eq_norm] at hw
        have : w = z := sub_eq_zero.mp h0
        rw [this] at hw
        linarith
      · intro w ⟨hw, _⟩
        have hwz : w ≠ z := fun h => by
          rw [h, mem_ball, dist_eq_norm] at hw
          linarith
        exact (differentiableAt_const _).div (differentiableAt_id.sub_const z)
          (sub_ne_zero.mpr hwz)
    rw [hq_congr, circleIntegral.integral_sub hint1 hint2, h_const_zero, sub_zero]
  rw [hq_eq, hr₁_split] at hR₁_split
  rw [hR₁_split]
  ring

private lemma geom_partial_sum_sub_inv (u v : ℂ) (hv : v ≠ 0) (huv : u ≠ v) (N : ℕ) :
    (1 : ℂ) / (v - u) - ∑ n ∈ Finset.range N, u ^ n / v ^ (n + 1) =
      (u / v) ^ N / (v - u) := by
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ, pow_succ, div_pow]
    field_simp [hv, hvu]
    ring

/-- **Laurent expansion theorem**: for `f : ℂ → ℂ` differentiable on `annulus c r R` (`0 ≤ r < R`),
and any `ρ ∈ (r, R)`, the Laurent series with coefficients `a n = laurentPos f c ρ n` and
`b m = laurentNeg f c ρ m` converges to `f z` for every `z ∈ annulus c r R`. -/
theorem laurent_expansion {f : ℂ → ℂ} {c : ℂ} {r R ρ : ℝ} (hr0 : 0 ≤ r)
    (hf : DifferentiableOn ℂ f (annulus c r R)) (hρ : ρ ∈ Set.Ioo r R)
    {z : ℂ} (hz : z ∈ annulus c r R) :
    Summable (fun n : ℕ => laurentPos f c ρ n * (z - c) ^ n) ∧
    Summable (fun m : ℕ => laurentNeg f c ρ m * (z - c) ^ (-(m + 1 : ℤ))) ∧
    f z = (∑' n : ℕ, laurentPos f c ρ n * (z - c) ^ n) +
      (∑' m : ℕ, laurentNeg f c ρ m * (z - c) ^ (-(m + 1 : ℤ))) := by
  obtain ⟨r₁, hr₁, hz₁⟩ := exists_between hz.1
  obtain ⟨R₁, hz₂, hR₁⟩ := exists_between hz.2
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt hr0 hr₁
  have hR₁_pos : 0 < R₁ := lt_trans hr₁_pos (lt_trans hz₁ hz₂)
  have h_ann_R₁ : R₁ ∈ Set.Ioo r R := ⟨lt_trans hr₁ (lt_trans hz₁ hz₂), hR₁⟩
  have h_ann_r₁ : r₁ ∈ Set.Ioo r R := ⟨hr₁, lt_trans (lt_trans hz₁ hz₂) hR₁⟩
  have hpos_eq : ∀ n, laurentPos f c ρ n = laurentPos f c R₁ n := fun n =>
    laurentPos_eq_of_mem_Ioo hr0 hf hρ h_ann_R₁ n
  have hneg_eq : ∀ m, laurentNeg f c ρ m = laurentNeg f c r₁ m := fun m =>
    laurentNeg_eq_of_mem_Ioo hr0 hf hρ h_ann_r₁ m
  have hopen_ann : IsOpen (annulus c r R) := by
    have : annulus c r R = (fun w => ‖w - c‖) ⁻¹' Set.Ioo r R := rfl
    rw [this]
    exact isOpen_Ioo.preimage (continuous_norm.comp (continuous_id.sub continuous_const))
  have hc_R₁ : ContinuousOn f (sphere c R₁) := by
    simpa [abs_of_pos hR₁_pos] using continuousOn_sphere_of_differentiableOn_annulus hf h_ann_R₁ hr0
  obtain ⟨M₁, hM₁⟩ := (isCompact_sphere c R₁).exists_bound_of_continuousOn hc_R₁
  have hc_r₁ : ContinuousOn f (sphere c r₁) := by
    simpa [abs_of_pos hr₁_pos] using continuousOn_sphere_of_differentiableOn_annulus hf h_ann_r₁ hr0
  obtain ⟨M₂, hM₂⟩ := (isCompact_sphere c r₁).exists_bound_of_continuousOn hc_r₁
  let M₁' := max M₁ 0
  let M₂' := max M₂ 0
  have hM₁_nonneg : 0 ≤ M₁' := le_max_right _ _
  have hM₂_nonneg : 0 ≤ M₂' := le_max_right _ _
  have hM₁_bound : ∀ w ∈ sphere c R₁, ‖f w‖ ≤ M₁' := fun w hw => le_trans (hM₁ w hw) (le_max_left _ _)
  have hM₂_bound : ∀ w ∈ sphere c r₁, ‖f w‖ ≤ M₂' := fun w hw => le_trans (hM₂ w hw) (le_max_left _ _)
  have h_outer_term_bound : ∀ n : ℕ,
      ‖laurentPos f c R₁ n * (z - c) ^ n‖ ≤ M₁' * (‖z - c‖ / R₁) ^ n := by
    intro n
    have h_int_bound : ‖∮ w in C(c, R₁), f w / (w - c) ^ (n + 1)‖ ≤
        2 * Real.pi * R₁ * (M₁' / R₁ ^ (n + 1)) := by
      have h_sphere : ∀ w ∈ sphere c |R₁|, ‖f w / (w - c) ^ (n + 1)‖ ≤ M₁' / R₁ ^ (n + 1) := by
        intro w hw
        rw [abs_of_pos hR₁_pos] at hw
        have hwc : ‖w - c‖ = R₁ := by simpa [mem_sphere_iff_norm] using hw
        rw [norm_div, norm_pow, hwc]
        exact div_le_div_of_nonneg_right (hM₁_bound w hw) (by positivity)
      simpa [abs_of_pos hR₁_pos] using circleIntegral.norm_integral_le_of_norm_le_const' h_sphere
    unfold laurentPos
    rw [norm_mul, norm_mul, norm_inv, norm_pow]
    have h2pi : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [h2pi]
    calc
      (2 * Real.pi)⁻¹ * ‖∮ w in C(c, R₁), f w / (w - c) ^ (n + 1)‖ * ‖z - c‖ ^ n
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R₁ * (M₁' / R₁ ^ (n + 1))) * ‖z - c‖ ^ n := by
            gcongr
      _ = M₁' * (‖z - c‖ / R₁) ^ n := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hR₁_ne : R₁ ≠ 0 := hR₁_pos.ne'
            rw [div_pow, pow_succ']
            field_simp [hpi, hR₁_ne]
  have h_inner_term_bound : ∀ m : ℕ,
      ‖laurentNeg f c r₁ m * (z - c) ^ (-(m + 1 : ℤ))‖ ≤
        (M₂' * r₁ / ‖z - c‖) * (r₁ / ‖z - c‖) ^ m := by
    intro m
    have h_int_bound : ‖∮ w in C(c, r₁), f w * (w - c) ^ m‖ ≤
        2 * Real.pi * r₁ * (M₂' * r₁ ^ m) := by
      have h_sphere : ∀ w ∈ sphere c |r₁|, ‖f w * (w - c) ^ m‖ ≤ M₂' * r₁ ^ m := by
        intro w hw
        rw [abs_of_pos hr₁_pos] at hw
        have hwc : ‖w - c‖ = r₁ := by simpa [mem_sphere_iff_norm] using hw
        rw [norm_mul, norm_pow, hwc]
        exact mul_le_mul_of_nonneg_right (hM₂_bound w hw) (by positivity)
      simpa [abs_of_pos hr₁_pos] using circleIntegral.norm_integral_le_of_norm_le_const' h_sphere
    unfold laurentNeg
    rw [norm_mul, norm_mul, norm_inv, norm_zpow]
    have h2pi : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [h2pi]
    have hzc_pos : 0 < ‖z - c‖ := lt_trans hr₁_pos hz₁
    calc
      (2 * Real.pi)⁻¹ * ‖∮ w in C(c, r₁), f w * (w - c) ^ m‖ * ‖z - c‖ ^ (-(m + 1 : ℤ))
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r₁ * (M₂' * r₁ ^ m)) * ‖z - c‖ ^ (-(m + 1 : ℤ)) := by
            gcongr
      _ = (M₂' * r₁ / ‖z - c‖) * (r₁ / ‖z - c‖) ^ m := by
            rw [zpow_neg]
            norm_cast
            rw [pow_succ', div_pow]
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hzc_ne : ‖z - c‖ ≠ 0 := hzc_pos.ne'
            field_simp [hpi, hzc_ne]
  have hsum_pos : Summable (fun n : ℕ => laurentPos f c ρ n * (z - c) ^ n) := by
    simp_rw [hpos_eq]
    refine Summable.of_norm_bounded (g := fun n => M₁' * (‖z - c‖ / R₁) ^ n) ?_ h_outer_term_bound
    exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one hR₁_pos).mpr hz₂)).mul_left M₁'
  have hsum_neg : Summable (fun m : ℕ => laurentNeg f c ρ m * (z - c) ^ (-(m + 1 : ℤ))) := by
    simp_rw [hneg_eq]
    refine Summable.of_norm_bounded (g := fun m => (M₂' * r₁ / ‖z - c‖) * (r₁ / ‖z - c‖) ^ m) ?_
      h_inner_term_bound
    have hzc_pos : 0 < ‖z - c‖ := lt_trans hr₁_pos hz₁
    exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one hzc_pos).mpr hz₁)).mul_left _
  have h_outer_tendsto : Tendsto
      (fun N => ∑ n ∈ Finset.range N, laurentPos f c R₁ n * (z - c) ^ n) atTop
      (𝓝 ((2 * Real.pi * I)⁻¹ * ∮ w in C(c, R₁), f w / (w - z))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_ratio_lt : ‖z - c‖ / R₁ < 1 := (div_lt_one hR₁_pos).mpr hz₂
    have htend0 : Tendsto (fun N : ℕ =>
        R₁ * (M₁' / (R₁ - ‖z - c‖)) * (‖z - c‖ / R₁) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h_ratio_lt).const_mul _
    rw [Metric.tendsto_atTop] at htend0
    obtain ⟨N₀, hN₀⟩ := htend0 ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hint_f : CircleIntegrable (fun w => f w / (w - z)) c R₁ := by
      refine ContinuousOn.circleIntegrable' ?_
      intro w hw
      rw [abs_of_pos hR₁_pos] at hw
      have hw_ann : w ∈ annulus c r R := by
        rw [mem_sphere_iff_norm] at hw
        exact ⟨hw ▸ lt_trans hr₁ (lt_trans hz₁ hz₂), hw ▸ hR₁⟩
      have hwz : w ≠ z := fun h => by rw [h, mem_sphere_iff_norm] at hw; linarith
      exact ((hf.differentiableAt (hopen_ann.mem_nhds hw_ann)).continuousAt.div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hwz)).continuousWithinAt
    have hint_term : ∀ n, CircleIntegrable (fun w => f w / (w - c) ^ (n + 1) * (z - c) ^ n) c R₁ := by
      intro n
      refine ContinuousOn.circleIntegrable' ?_
      intro w hw
      rw [abs_of_pos hR₁_pos] at hw
      have hw_ann : w ∈ annulus c r R := by
        rw [mem_sphere_iff_norm] at hw
        exact ⟨hw ▸ lt_trans hr₁ (lt_trans hz₁ hz₂), hw ▸ hR₁⟩
      have hwc : w - c ≠ 0 := fun h0 => by
        rw [mem_sphere_iff_norm, h0, norm_zero] at hw; linarith
      exact (((hf.differentiableAt (hopen_ann.mem_nhds hw_ann)).continuousAt.div
        ((continuousAt_id.sub continuousAt_const).pow (n + 1)) (pow_ne_zero _ hwc)).mul
        continuousAt_const).continuousWithinAt
    have hsum_int : ∑ n ∈ Finset.range N, laurentPos f c R₁ n * (z - c) ^ n =
        (2 * Real.pi * I)⁻¹ * ∮ w in C(c, R₁),
          ∑ n ∈ Finset.range N, f w / (w - c) ^ (n + 1) * (z - c) ^ n := by
      rw [circleIntegral.integral_fun_sum (fun n _ => hint_term n), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold laurentPos
      have hmul : (fun w => f w / (w - c) ^ (n + 1) * (z - c) ^ n) =
          fun w => (z - c) ^ n * (f w / (w - c) ^ (n + 1)) := by
        ext w; ring
      rw [hmul, circleIntegral.integral_const_mul]
      ring
    have hsum_integrable : CircleIntegrable
        (fun w => ∑ n ∈ Finset.range N, f w / (w - c) ^ (n + 1) * (z - c) ^ n) c R₁ :=
      CircleIntegrable.fun_sum (Finset.range N) fun n _ => hint_term n
    rw [dist_comm, Complex.dist_eq]
    rw [hsum_int, ← mul_sub, ← circleIntegral.integral_sub hint_f hsum_integrable]
    have h_rem_bound : ‖∮ w in C(c, R₁),
        (f w / (w - z) - ∑ n ∈ Finset.range N, f w / (w - c) ^ (n + 1) * (z - c) ^ n)‖ ≤
        2 * Real.pi * R₁ * (M₁' / (R₁ - ‖z - c‖) * (‖z - c‖ / R₁) ^ N) := by
      have h_sphere : ∀ w ∈ sphere c |R₁|,
          ‖f w / (w - z) - ∑ n ∈ Finset.range N, f w / (w - c) ^ (n + 1) * (z - c) ^ n‖ ≤
            M₁' / (R₁ - ‖z - c‖) * (‖z - c‖ / R₁) ^ N := by
        intro w hw
        rw [abs_of_pos hR₁_pos] at hw
        have hwc_norm : ‖w - c‖ = R₁ := by simpa [mem_sphere_iff_norm] using hw
        have hwc_ne : w - c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hwc_norm; linarith
        have hwz_ne : z - c ≠ w - c := fun h0 => by
          have : ‖z - c‖ = R₁ := h0 ▸ hwc_norm
          linarith
        have h_alg : f w / (w - z) - ∑ n ∈ Finset.range N, f w / (w - c) ^ (n + 1) * (z - c) ^ n =
            f w * (((z - c) / (w - c)) ^ N / ((w - c) - (z - c))) := by
          have hg := geom_partial_sum_sub_inv (z - c) (w - c) hwc_ne hwz_ne N
          have h_sub_eq : (w - c) - (z - c) = w - z := by ring
          rw [h_sub_eq] at hg
          calc
            f w / (w - z) - ∑ n ∈ Finset.range N, f w / (w - c) ^ (n + 1) * (z - c) ^ n
                = f w * ((1 : ℂ) / (w - z) - ∑ n ∈ Finset.range N, (z - c) ^ n / (w - c) ^ (n + 1)) := by
                  rw [mul_sub, Finset.mul_sum]
                  congr 1
                  · have hne : w - z ≠ 0 := fun h0 => by
                      rw [sub_eq_zero.mp h0] at hwz_ne
                      exact hwz_ne rfl
                    field_simp [hne]
                  · refine Finset.sum_congr rfl fun n _ => ?_; ring
            _ = f w * (((z - c) / (w - c)) ^ N / (w - z)) := by rw [hg]
            _ = f w * (((z - c) / (w - c)) ^ N / ((w - c) - (z - c))) := by rw [h_sub_eq]
        rw [h_alg, norm_mul, norm_div, norm_pow, norm_div, hwc_norm]
        have h_wz_lower : R₁ - ‖z - c‖ ≤ ‖(w - c) - (z - c)‖ := by
          have := norm_sub_norm_le (w - c) (z - c)
          linarith
        have hR₁_sub_pos : 0 < R₁ - ‖z - c‖ := sub_pos.mpr hz₂
        calc
          ‖f w‖ * ((‖z - c‖ / R₁) ^ N / ‖(w - c) - (z - c)‖)
              ≤ M₁' * ((‖z - c‖ / R₁) ^ N / (R₁ - ‖z - c‖)) := by
                gcongr
                exact hM₁_bound w hw
          _ = M₁' / (R₁ - ‖z - c‖) * (‖z - c‖ / R₁) ^ N := by ring
      simpa [abs_of_pos hR₁_pos] using circleIntegral.norm_integral_le_of_norm_le_const' h_sphere
    have h2pi : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [norm_mul, norm_inv, h2pi]
    have h_bound_N := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h_bound_N
    calc
      (2 * Real.pi)⁻¹ * ‖∮ w in C(c, R₁),
          (f w / (w - z) - ∑ n ∈ Finset.range N, f w / (w - c) ^ (n + 1) * (z - c) ^ n)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R₁ * (M₁' / (R₁ - ‖z - c‖) * (‖z - c‖ / R₁) ^ N)) := by
            gcongr
      _ = R₁ * (M₁' / (R₁ - ‖z - c‖)) * (‖z - c‖ / R₁) ^ N := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi]
      _ < ε := h_bound_N
  have h_inner_tendsto : Tendsto
      (fun N => ∑ m ∈ Finset.range N, laurentNeg f c r₁ m * (z - c) ^ (-(m + 1 : ℤ))) atTop
      (𝓝 (-((2 * Real.pi * I)⁻¹ * ∮ w in C(c, r₁), f w / (w - z)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hzc_pos : 0 < ‖z - c‖ := lt_trans hr₁_pos hz₁
    have h_ratio_lt : r₁ / ‖z - c‖ < 1 := (div_lt_one hzc_pos).mpr hz₁
    have htend0 : Tendsto (fun N : ℕ =>
        r₁ * (M₂' / (‖z - c‖ - r₁)) * (r₁ / ‖z - c‖) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h_ratio_lt).const_mul _
    rw [Metric.tendsto_atTop] at htend0
    obtain ⟨N₀, hN₀⟩ := htend0 ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hint_f : CircleIntegrable (fun w => -(f w / (w - z))) c r₁ := by
      refine CircleIntegrable.neg ?_
      refine ContinuousOn.circleIntegrable' ?_
      intro w hw
      rw [abs_of_pos hr₁_pos] at hw
      have hw_ann : w ∈ annulus c r R := by
        rw [mem_sphere_iff_norm] at hw
        exact ⟨hw ▸ hr₁, hw ▸ lt_trans (lt_trans hz₁ hz₂) hR₁⟩
      have hwz : w ≠ z := fun h => by rw [h, mem_sphere_iff_norm] at hw; linarith
      exact ((hf.differentiableAt (hopen_ann.mem_nhds hw_ann)).continuousAt.div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hwz)).continuousWithinAt
    have hint_term : ∀ m : ℕ, CircleIntegrable (fun w => f w * (w - c) ^ m * (z - c) ^ (-(m + 1 : ℤ))) c r₁ := by
      intro m
      refine ContinuousOn.circleIntegrable' ?_
      intro w hw
      rw [abs_of_pos hr₁_pos] at hw
      have hw_ann : w ∈ annulus c r R := by
        rw [mem_sphere_iff_norm] at hw
        exact ⟨hw ▸ hr₁, hw ▸ lt_trans (lt_trans hz₁ hz₂) hR₁⟩
      exact (((hf.differentiableAt (hopen_ann.mem_nhds hw_ann)).continuousAt.mul
        ((continuousAt_id.sub continuousAt_const).pow m)).mul continuousAt_const).continuousWithinAt
    have hsum_int : ∑ m ∈ Finset.range N, laurentNeg f c r₁ m * (z - c) ^ (-(m + 1 : ℤ)) =
        (2 * Real.pi * I)⁻¹ * ∮ w in C(c, r₁),
          ∑ m ∈ Finset.range N, f w * (w - c) ^ m * (z - c) ^ (-(m + 1 : ℤ)) := by
      rw [circleIntegral.integral_fun_sum (fun m _ => hint_term m), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold laurentNeg
      have hmul : (fun w => f w * (w - c) ^ m * (z - c) ^ (-(m + 1 : ℤ))) =
          fun w => (z - c) ^ (-(m + 1 : ℤ)) * (f w * (w - c) ^ m) := by
        ext w; ring
      rw [hmul, circleIntegral.integral_const_mul]
      ring
    have hsum_integrable : CircleIntegrable
        (fun w => ∑ m ∈ Finset.range N, f w * (w - c) ^ m * (z - c) ^ (-(m + 1 : ℤ))) c r₁ :=
      CircleIntegrable.fun_sum (Finset.range N) fun m _ => hint_term m
    rw [dist_comm, Complex.dist_eq, hsum_int]
    have h_neg_eq : -((2 * Real.pi * I)⁻¹ * ∮ w in C(c, r₁), f w / (w - z)) =
        (2 * Real.pi * I)⁻¹ * ∮ w in C(c, r₁), -(f w / (w - z)) := by
      have hmul : (fun w => -(f w / (w - z))) = fun w => (-1 : ℂ) * (f w / (w - z)) := by
        ext w; ring
      rw [hmul, circleIntegral.integral_const_mul]
      ring
    rw [h_neg_eq, ← mul_sub, ← circleIntegral.integral_sub hint_f hsum_integrable]
    have h_rem_bound : ‖∮ w in C(c, r₁),
        (-(f w / (w - z)) - ∑ m ∈ Finset.range N, f w * (w - c) ^ m * (z - c) ^ (-(m + 1 : ℤ)))‖ ≤
        2 * Real.pi * r₁ * (M₂' / (‖z - c‖ - r₁) * (r₁ / ‖z - c‖) ^ N) := by
      have h_sphere : ∀ w ∈ sphere c |r₁|,
          ‖-(f w / (w - z)) - ∑ m ∈ Finset.range N, f w * (w - c) ^ m * (z - c) ^ (-(m + 1 : ℤ))‖ ≤
            M₂' / (‖z - c‖ - r₁) * (r₁ / ‖z - c‖) ^ N := by
        intro w hw
        rw [abs_of_pos hr₁_pos] at hw
        have hwc_norm : ‖w - c‖ = r₁ := by simpa [mem_sphere_iff_norm] using hw
        have hzc_ne : z - c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hzc_pos; linarith
        have hwz_ne : w - c ≠ z - c := fun h0 => by
          have : ‖z - c‖ = r₁ := h0 ▸ hwc_norm
          linarith
        have h_alg : -(f w / (w - z)) - ∑ m ∈ Finset.range N, f w * (w - c) ^ m * (z - c) ^ (-(m + 1 : ℤ)) =
            f w * (((w - c) / (z - c)) ^ N / ((z - c) - (w - c))) := by
          have hg := geom_partial_sum_sub_inv (w - c) (z - c) hzc_ne hwz_ne N
          have h_sub_eq : (z - c) - (w - c) = -(w - z) := by ring
          calc
            -(f w / (w - z)) - ∑ m ∈ Finset.range N, f w * (w - c) ^ m * (z - c) ^ (-(m + 1 : ℤ))
                = f w * ((1 : ℂ) / ((z - c) - (w - c)) -
                    ∑ m ∈ Finset.range N, (w - c) ^ m / (z - c) ^ (m + 1)) := by
                  rw [mul_sub, Finset.mul_sum, h_sub_eq]
                  congr 1
                  · have hne : w - z ≠ 0 := fun h0 => by
                      rw [sub_eq_zero.mp h0] at hwz_ne
                      exact hwz_ne rfl
                    field_simp [hne]
                  · refine Finset.sum_congr rfl fun m _ => ?_
                    rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast]
                    ring
            _ = f w * (((w - c) / (z - c)) ^ N / ((z - c) - (w - c))) := by rw [hg]
        rw [h_alg, norm_mul, norm_div, norm_pow, norm_div, hwc_norm]
        have h_zw_lower : ‖z - c‖ - r₁ ≤ ‖(z - c) - (w - c)‖ := by
          have := norm_sub_norm_le (z - c) (w - c)
          linarith
        have h_sub_pos : 0 < ‖z - c‖ - r₁ := sub_pos.mpr hz₁
        calc
          ‖f w‖ * ((r₁ / ‖z - c‖) ^ N / ‖(z - c) - (w - c)‖)
              ≤ M₂' * ((r₁ / ‖z - c‖) ^ N / (‖z - c‖ - r₁)) := by
                gcongr
                exact hM₂_bound w hw
          _ = M₂' / (‖z - c‖ - r₁) * (r₁ / ‖z - c‖) ^ N := by ring
      simpa [abs_of_pos hr₁_pos] using circleIntegral.norm_integral_le_of_norm_le_const' h_sphere
    have h2pi : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [norm_mul, norm_inv, h2pi]
    have h_bound_N := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h_bound_N
    calc
      (2 * Real.pi)⁻¹ * ‖∮ w in C(c, r₁),
          (-(f w / (w - z)) - ∑ m ∈ Finset.range N, f w * (w - c) ^ m * (z - c) ^ (-(m + 1 : ℤ)))‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r₁ * (M₂' / (‖z - c‖ - r₁) * (r₁ / ‖z - c‖) ^ N)) := by
            gcongr
      _ = r₁ * (M₂' / (‖z - c‖ - r₁)) * (r₁ / ‖z - c‖) ^ N := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi]
      _ < ε := h_bound_N
  refine ⟨hsum_pos, hsum_neg, ?_⟩
  have h_tsum_pos : (∑' n : ℕ, laurentPos f c ρ n * (z - c) ^ n) =
      (2 * Real.pi * I)⁻¹ * ∮ w in C(c, R₁), f w / (w - z) := by
    simp_rw [hpos_eq]
    have hsum_R₁ : Summable (fun n : ℕ => laurentPos f c R₁ n * (z - c) ^ n) := by
      simpa [hpos_eq] using hsum_pos
    exact tendsto_nhds_unique hsum_R₁.hasSum.tendsto_sum_nat h_outer_tendsto
  have h_tsum_neg : (∑' m : ℕ, laurentNeg f c ρ m * (z - c) ^ (-(m + 1 : ℤ))) =
      -((2 * Real.pi * I)⁻¹ * ∮ w in C(c, r₁), f w / (w - z)) := by
    simp_rw [hneg_eq]
    have hsum_r₁ : Summable (fun m : ℕ => laurentNeg f c r₁ m * (z - c) ^ (-(m + 1 : ℤ))) := by
      simpa [hneg_eq] using hsum_neg
    exact tendsto_nhds_unique hsum_r₁.hasSum.tendsto_sum_nat h_inner_tendsto
  rw [h_tsum_pos, h_tsum_neg]
  have hcauchy := cauchy_integral_annulus hr0 hf hr₁ hz₁ hz₂ hR₁
  have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  calc
    f z = (2 * Real.pi * I)⁻¹ * ((2 * Real.pi * I) * f z) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
    _ = (2 * Real.pi * I)⁻¹ * ((∮ w in C(c, R₁), f w / (w - z)) - (∮ w in C(c, r₁), f w / (w - z))) := by
          rw [hcauchy]
    _ = (2 * Real.pi * I)⁻¹ * (∮ w in C(c, R₁), f w / (w - z)) +
          -((2 * Real.pi * I)⁻¹ * ∮ w in C(c, r₁), f w / (w - z)) := by ring

private lemma continuousAt_finset_sum' {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (z : ℂ)
    (h : ∀ i ∈ s, ContinuousAt (F i) z) : ContinuousAt (fun w => ∑ i ∈ s, F i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Uniqueness of Laurent coefficients**: if `f z = ∑' n, a n * (z - c)^n + ∑' m, b m * (z - c)^(-(m+1))`
for all `z ∈ annulus c r R`, then `a n = laurentPos f c ρ n` and `b m = laurentNeg f c ρ m`
for every `ρ ∈ (r, R)`. -/
theorem laurent_uniqueness {f : ℂ → ℂ} {c : ℂ} {r R ρ : ℝ} (hr0 : 0 ≤ r)
    (hf : DifferentiableOn ℂ f (annulus c r R)) (hρ : ρ ∈ Set.Ioo r R) (a b : ℕ → ℂ)
    (hsum_pos : ∀ z ∈ annulus c r R, Summable (fun n : ℕ => a n * (z - c) ^ n))
    (hsum_neg : ∀ z ∈ annulus c r R, Summable (fun m : ℕ => b m * (z - c) ^ (-(m + 1 : ℤ))))
    (hf_eq : ∀ z ∈ annulus c r R,
      f z = (∑' n : ℕ, a n * (z - c) ^ n) + (∑' m : ℕ, b m * (z - c) ^ (-(m + 1 : ℤ)))) :
    (∀ k : ℕ, a k = laurentPos f c ρ k) ∧ (∀ m : ℕ, b m = laurentNeg f c ρ m) := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hr0 hρ.1
  obtain ⟨ρ₁, hρ₁_gt, hρ₁_lt⟩ := exists_between hρ.2
  obtain ⟨ρ₂, hρ₂_gt, hρ₂_lt⟩ := exists_between hρ.1
  have hρ₂_pos : 0 < ρ₂ := lt_of_le_of_lt hr0 hρ₂_gt
  have hz₁_mem : c + ρ₁ ∈ annulus c r R := by
    refine ⟨?_, ?_⟩ <;> simp [abs_of_pos (lt_trans hρ_pos hρ₁_gt), lt_trans hρ.1 hρ₁_gt, hρ₁_lt]
  have hz₂_mem : c + ρ₂ ∈ annulus c r R := by
    refine ⟨?_, ?_⟩ <;> simp [abs_of_pos hρ₂_pos, hρ₂_gt, lt_trans hρ₂_lt hρ.2]
  have h_a_tend : Tendsto (fun n : ℕ => ‖a n * ((c + ρ₁) - c) ^ n‖) atTop (𝓝 0) := by
    simpa using (hsum_pos _ hz₁_mem).tendsto_atTop_zero.norm
  have h_b_tend : Tendsto (fun m : ℕ => ‖b m * ((c + ρ₂) - c) ^ (-(m + 1 : ℤ))‖) atTop (𝓝 0) := by
    simpa using (hsum_neg _ hz₂_mem).tendsto_atTop_zero.norm
  obtain ⟨C₁, hC₁⟩ := h_a_tend.bddAbove_range
  obtain ⟨C₂, hC₂⟩ := h_b_tend.bddAbove_range
  have hC₁_bound : ∀ n, ‖a n‖ * ρ₁ ^ n ≤ C₁ := fun n => by
    have hmem := hC₁ ⟨n, rfl⟩
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (lt_trans hρ_pos hρ₁_gt).le] using hmem
  have hC₂_bound : ∀ m, ‖b m‖ * ρ₂ ^ (-(m + 1 : ℤ)) ≤ C₂ := fun m => by
    have hmem := hC₂ ⟨m, rfl⟩
    simpa [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ₂_pos.le] using hmem
  have hC₁_nonneg : 0 ≤ C₁ := le_trans (by positivity) (hC₁_bound 0)
  have hC₂_nonneg : 0 ≤ C₂ := le_trans (by positivity) (hC₂_bound 0)
  have hr₁_lt : ρ / ρ₁ < 1 := (div_lt_one (lt_trans hρ_pos hρ₁_gt)).mpr hρ₁_gt
  have hr₂_lt : ρ₂ / ρ < 1 := (div_lt_one hρ_pos).mpr hρ₂_lt
  have h_sphere_mem : ∀ w ∈ sphere c |ρ|, w ∈ annulus c r R := fun w hw => by
    rw [abs_of_pos hρ_pos, mem_sphere_iff_norm] at hw
    exact ⟨hw ▸ hρ.1, hw ▸ hρ.2⟩
  have hopen_ann : IsOpen (annulus c r R) := by
    have : annulus c r R = (fun w => ‖w - c‖) ⁻¹' Set.Ioo r R := rfl
    rw [this]
    exact isOpen_Ioo.preimage (continuous_norm.comp (continuous_id.sub continuous_const))
  have h_coeff_extract : ∀ (j : ℤ),
      (∮ w in C(c, ρ), f w * (w - c) ^ j) =
        (if j < 0 then 2 * Real.pi * I * a ((-j - 1).toNat)
         else 2 * Real.pi * I * b j.toNat) := by
    intro j
    let tailConst : ℕ → ℝ := fun N =>
      2 * Real.pi * ρ *
        ((C₁ / (1 - ρ / ρ₁) * (ρ / ρ₁) ^ N +
          C₂ * (ρ₂ / ρ) / (1 - ρ₂ / ρ) * (ρ₂ / ρ) ^ N) * ρ ^ j)
    have h_partial_tend : Tendsto (fun N : ℕ =>
        ∮ w in C(c, ρ),
          ((∑ n ∈ Finset.range N, a n * (w - c) ^ n) +
           (∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ)))) * (w - c) ^ j)
        atTop (𝓝 (∮ w in C(c, ρ), f w * (w - c) ^ j)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht₁ : Tendsto (fun N : ℕ => C₁ / (1 - ρ / ρ₁) * (ρ / ρ₁) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ_pos.le (lt_trans hρ_pos hρ₁_gt).le) hr₁_lt).const_mul _
      have ht₂ : Tendsto (fun N : ℕ => C₂ * (ρ₂ / ρ) / (1 - ρ₂ / ρ) * (ρ₂ / ρ) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ₂_pos.le hρ_pos.le) hr₂_lt).const_mul _
      have htend_rem : Tendsto tailConst atTop (𝓝 0) := by
        simpa [tailConst] using ((ht₁.add ht₂).mul_const (ρ ^ j)).const_mul (2 * Real.pi * ρ)
      rw [Metric.tendsto_atTop] at htend_rem
      obtain ⟨N₀, hN₀⟩ := htend_rem ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      have hint_f : CircleIntegrable (fun w => f w * (w - c) ^ j) c ρ := by
        refine ContinuousOn.circleIntegrable' ?_
        intro w hw
        have hw_ann := h_sphere_mem w hw
        have hwc : w - c ≠ 0 := fun h0 => by
          have := hw_ann.1
          rw [h0, norm_zero] at this
          linarith
        exact ((hf.differentiableAt (hopen_ann.mem_nhds hw_ann)).continuousAt.mul
          ((continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl hwc))).continuousWithinAt
      have hint_p : CircleIntegrable (fun w =>
          ((∑ n ∈ Finset.range N, a n * (w - c) ^ n) +
           (∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ)))) * (w - c) ^ j) c ρ := by
        refine ContinuousOn.circleIntegrable' ?_
        intro w hw
        have hw_ann := h_sphere_mem w hw
        have hwc : w - c ≠ 0 := fun h0 => by
          have := hw_ann.1
          rw [h0, norm_zero] at this
          linarith
        have hc1 : ContinuousAt (fun w => ∑ n ∈ Finset.range N, a n * (w - c) ^ n) w :=
          continuousAt_finset_sum' (Finset.range N) _ w fun n _ =>
            continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow n)
        have hc2 : ContinuousAt (fun w => ∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ))) w :=
          continuousAt_finset_sum' (Finset.range N) _ w fun m _ =>
            continuousAt_const.mul
              ((continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl hwc))
        exact ((hc1.add hc2).mul
          ((continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl hwc))).continuousWithinAt
      rw [dist_comm, Complex.dist_eq, ← circleIntegral.integral_sub hint_f hint_p]
      have h_rem_sphere : ∀ w ∈ sphere c |ρ|,
          ‖f w * (w - c) ^ j -
            ((∑ n ∈ Finset.range N, a n * (w - c) ^ n) +
             (∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ)))) * (w - c) ^ j‖ ≤
            ((C₁ / (1 - ρ / ρ₁) * (ρ / ρ₁) ^ N +
              C₂ * (ρ₂ / ρ) / (1 - ρ₂ / ρ) * (ρ₂ / ρ) ^ N) * ρ ^ j) := by
        intro w hw
        have hw_ann := h_sphere_mem w hw
        rw [abs_of_pos hρ_pos] at hw
        have hwc_norm : ‖w - c‖ = ρ := by simpa [mem_sphere_iff_norm] using hw
        rw [← sub_mul, norm_mul, norm_zpow, hwc_norm, hf_eq w hw_ann]
        refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hρ_pos.le j)
        have h1 : Summable (fun n : ℕ => a (n + N) * (w - c) ^ (n + N)) :=
          (hsum_pos w hw_ann).comp_injective (add_left_injective N)
        have h2 : Summable (fun m : ℕ => b (m + N) * (w - c) ^ (-((m + N : ℕ) + 1 : ℤ))) :=
          (hsum_neg w hw_ann).comp_injective (add_left_injective N)
        have h_tsum_split1 : (∑' n : ℕ, a n * (w - c) ^ n) - ∑ n ∈ Finset.range N, a n * (w - c) ^ n =
            ∑' n : ℕ, a (n + N) * (w - c) ^ (n + N) := by
          rw [← (hsum_pos w hw_ann).sum_add_tsum_nat_add N, add_sub_cancel_left]
        have h_tsum_split2 : (∑' m : ℕ, b m * (w - c) ^ (-(m + 1 : ℤ))) -
            ∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ)) =
            ∑' m : ℕ, b (m + N) * (w - c) ^ (-((m + N : ℕ) + 1 : ℤ)) := by
          rw [← (hsum_neg w hw_ann).sum_add_tsum_nat_add N, add_sub_cancel_left]
        have h_sub_eq : (∑' n : ℕ, a n * (w - c) ^ n) + (∑' m : ℕ, b m * (w - c) ^ (-(m + 1 : ℤ))) -
            ((∑ n ∈ Finset.range N, a n * (w - c) ^ n) +
             (∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ)))) =
            (∑' n : ℕ, a (n + N) * (w - c) ^ (n + N)) +
            (∑' m : ℕ, b (m + N) * (w - c) ^ (-((m + N : ℕ) + 1 : ℤ))) := by
          rw [← h_tsum_split1, ← h_tsum_split2]; ring
        rw [h_sub_eq]
        refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
        · have h_geom : Summable (fun n : ℕ => C₁ * (ρ / ρ₁) ^ N * (ρ / ρ₁) ^ n) :=
            (summable_geometric_of_lt_one (div_nonneg hρ_pos.le (lt_trans hρ_pos hρ₁_gt).le) hr₁_lt).mul_left _
          have h_le : ∀ n : ℕ, ‖a (n + N) * (w - c) ^ (n + N)‖ ≤ C₁ * (ρ / ρ₁) ^ N * (ρ / ρ₁) ^ n := by
            intro n
            rw [norm_mul, norm_pow, hwc_norm]
            have hbound := hC₁_bound (n + N)
            have hρ₁_pos : 0 < ρ₁ := lt_trans hρ_pos hρ₁_gt
            calc
              ‖a (n + N)‖ * ρ ^ (n + N) = (‖a (n + N)‖ * ρ₁ ^ (n + N)) * (ρ / ρ₁) ^ (n + N) := by
                    rw [div_pow]
                    field_simp [hρ₁_pos.ne']
              _ ≤ C₁ * (ρ / ρ₁) ^ (n + N) := by gcongr
              _ = C₁ * (ρ / ρ₁) ^ N * (ρ / ρ₁) ^ n := by rw [pow_add]; ring
          have h_tsum_le := le_trans (norm_tsum_le_tsum_norm h1.norm)
            (h1.norm.tsum_le_tsum h_le h_geom)
          rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hρ_pos.le (lt_trans hρ_pos hρ₁_gt).le) hr₁_lt] at h_tsum_le
          simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h_tsum_le
        · have h_geom : Summable (fun m : ℕ => C₂ * (ρ₂ / ρ) * (ρ₂ / ρ) ^ N * (ρ₂ / ρ) ^ m) :=
            (summable_geometric_of_lt_one (div_nonneg hρ₂_pos.le hρ_pos.le) hr₂_lt).mul_left _
          have h_le : ∀ m : ℕ,
              ‖b (m + N) * (w - c) ^ (-((m + N : ℕ) + 1 : ℤ))‖ ≤
                C₂ * (ρ₂ / ρ) * (ρ₂ / ρ) ^ N * (ρ₂ / ρ) ^ m := by
            intro m
            rw [norm_mul, norm_zpow, hwc_norm]
            have hbound := hC₂_bound (m + N)
            calc
              ‖b (m + N)‖ * ρ ^ (-((m + N : ℕ) + 1 : ℤ))
                  = (‖b (m + N)‖ * ρ₂ ^ (-((m + N : ℕ) + 1 : ℤ))) * (ρ₂ / ρ) ^ (m + N + 1) := by
                    rw [zpow_neg, zpow_neg]
                    norm_cast
                    rw [div_pow]
                    field_simp [hρ_pos.ne', hρ₂_pos.ne']
              _ ≤ C₂ * (ρ₂ / ρ) ^ (m + N + 1) := by gcongr
              _ = C₂ * (ρ₂ / ρ) * (ρ₂ / ρ) ^ N * (ρ₂ / ρ) ^ m := by
                    rw [pow_succ, pow_add]; ring
          have h_tsum_le := le_trans (norm_tsum_le_tsum_norm h2.norm)
            (h2.norm.tsum_le_tsum h_le h_geom)
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr₂_lt] at h_tsum_le
          simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h_tsum_le
      have h_int_bound := circleIntegral.norm_integral_le_of_norm_le_const' h_rem_sphere
      rw [abs_of_pos hρ_pos] at h_int_bound
      have h_tail_lt := hN₀ N hN
      have h1_nonneg : 0 ≤ C₁ / (1 - ρ / ρ₁) := div_nonneg hC₁_nonneg (sub_nonneg.mpr hr₁_lt.le)
      have h2_nonneg : 0 ≤ C₂ * (ρ₂ / ρ) / (1 - ρ₂ / ρ) :=
        div_nonneg (mul_nonneg hC₂_nonneg (div_nonneg hρ₂_pos.le hρ_pos.le)) (sub_nonneg.mpr hr₂_lt.le)
      have h3_nonneg : 0 ≤ ρ ^ j := zpow_nonneg hρ_pos.le j
      have h4_nonneg : 0 ≤ (ρ / ρ₁) ^ N := pow_nonneg (div_nonneg hρ_pos.le (lt_trans hρ_pos hρ₁_gt).le) N
      have h5_nonneg : 0 ≤ (ρ₂ / ρ) ^ N := pow_nonneg (div_nonneg hρ₂_pos.le hρ_pos.le) N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hρ_pos.le)
        (mul_nonneg (add_nonneg (mul_nonneg h1_nonneg h4_nonneg) (mul_nonneg h2_nonneg h5_nonneg)) h3_nonneg))] at h_tail_lt
      exact lt_of_le_of_lt h_int_bound h_tail_lt
    have h_ev_const : ∀ᶠ N in atTop,
        (∮ w in C(c, ρ),
          ((∑ n ∈ Finset.range N, a n * (w - c) ^ n) +
           (∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ)))) * (w - c) ^ j) =
        (if j < 0 then 2 * Real.pi * I * a ((-j - 1).toNat)
         else 2 * Real.pi * I * b j.toNat) := by
      rw [eventually_atTop]
      refine ⟨max ((-j - 1).toNat) j.toNat + 1, fun N hN => ?_⟩
      have hint_a : ∀ n, CircleIntegrable (fun w => a n * (w - c) ^ ((n : ℤ) + j)) c ρ := fun n => by
        refine ContinuousOn.circleIntegrable' ?_
        intro w hw
        have hwc : w - c ≠ 0 := fun h0 => by
          rw [abs_of_pos hρ_pos, mem_sphere_iff_norm, h0, norm_zero] at hw; linarith
        exact (continuousAt_const.mul
          ((continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl hwc))).continuousWithinAt
      have hint_b : ∀ m, CircleIntegrable (fun w => b m * (w - c) ^ (-(m + 1 : ℤ) + j)) c ρ := fun m => by
        refine ContinuousOn.circleIntegrable' ?_
        intro w hw
        have hwc : w - c ≠ 0 := fun h0 => by
          rw [abs_of_pos hρ_pos, mem_sphere_iff_norm, h0, norm_zero] at hw; linarith
        exact (continuousAt_const.mul
          ((continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl hwc))).continuousWithinAt
      have h_alg : (∮ w in C(c, ρ),
          ((∑ n ∈ Finset.range N, a n * (w - c) ^ n) +
           (∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ)))) * (w - c) ^ j) =
          (∮ w in C(c, ρ), ∑ n ∈ Finset.range N, a n * (w - c) ^ ((n : ℤ) + j)) +
          (∮ w in C(c, ρ), ∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ) + j)) := by
        have hcongr : (∮ w in C(c, ρ),
            ((∑ n ∈ Finset.range N, a n * (w - c) ^ n) +
             (∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ)))) * (w - c) ^ j) =
            ∮ w in C(c, ρ),
              ((∑ n ∈ Finset.range N, a n * (w - c) ^ ((n : ℤ) + j)) +
               (∑ m ∈ Finset.range N, b m * (w - c) ^ (-(m + 1 : ℤ) + j))) := by
          refine circleIntegral.integral_congr hρ_pos.le fun w hw => ?_
          have hwc : w - c ≠ 0 := fun h0 => by
            rw [mem_sphere_iff_norm, h0, norm_zero] at hw; linarith
          rw [add_mul, Finset.sum_mul, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun n _ => ?_
            rw [mul_assoc, ← zpow_natCast (w - c) n, ← zpow_add₀ hwc]
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [mul_assoc, ← zpow_add₀ hwc]
        rw [hcongr, circleIntegral.integral_add
          (CircleIntegrable.fun_sum (Finset.range N) fun n _ => hint_a n)
          (CircleIntegrable.fun_sum (Finset.range N) fun m _ => hint_b m)]
      rw [h_alg, circleIntegral.integral_fun_sum (fun n _ => hint_a n),
        circleIntegral.integral_fun_sum (fun m _ => hint_b m)]
      have h_zpow_int : ∀ k : ℤ, (∮ w in C(c, ρ), (w - c) ^ k) =
          if k = -1 then 2 * Real.pi * I else 0 := fun k => by
        by_cases hk : k = -1
        · subst hk
          simpa using circleIntegral.integral_sub_center_inv c hρ_pos.ne'
        · simp [hk, circleIntegral.integral_sub_zpow_of_ne hk c c ρ]
      have h_sum_a : ∑ n ∈ Finset.range N, (∮ w in C(c, ρ), a n * (w - c) ^ ((n : ℤ) + j)) =
          if j < 0 then 2 * Real.pi * I * a ((-j - 1).toNat) else 0 := by
        have h_term : ∀ n, (∮ w in C(c, ρ), a n * (w - c) ^ ((n : ℤ) + j)) =
            if (n : ℤ) + j = -1 then 2 * Real.pi * I * a n else 0 := fun n => by
          rw [circleIntegral.integral_const_mul, h_zpow_int]
          split_ifs <;> ring
        simp_rw [h_term]
        split_ifs with hj
        · have hk_lt : (-j - 1).toNat ∈ Finset.range N := by
            rw [Finset.mem_range]
            exact lt_of_le_of_lt (le_max_left _ _) hN
          rw [Finset.sum_eq_single ((-j - 1).toNat)]
          · split_ifs <;> first | rfl | omega
          · intro n _ hn
            split_ifs <;> first | rfl | omega
          · intro hnot; exact absurd hk_lt hnot
        · refine Finset.sum_eq_zero fun n _ => ?_
          split_ifs <;> first | rfl | omega
      have h_sum_b : ∑ m ∈ Finset.range N, (∮ w in C(c, ρ), b m * (w - c) ^ (-(m + 1 : ℤ) + j)) =
          if j < 0 then 0 else 2 * Real.pi * I * b j.toNat := by
        have h_term : ∀ m, (∮ w in C(c, ρ), b m * (w - c) ^ (-(m + 1 : ℤ) + j)) =
            if -(m + 1 : ℤ) + j = -1 then 2 * Real.pi * I * b m else 0 := fun m => by
          rw [circleIntegral.integral_const_mul, h_zpow_int]
          split_ifs <;> ring
        simp_rw [h_term]
        split_ifs with hj
        · refine Finset.sum_eq_zero fun m _ => ?_
          split_ifs <;> first | rfl | omega
        · have hm_lt : j.toNat ∈ Finset.range N := by
            rw [Finset.mem_range]
            exact lt_of_le_of_lt (le_max_right _ _) hN
          rw [Finset.sum_eq_single j.toNat]
          · split_ifs <;> first | rfl | omega
          · intro m _ hm
            split_ifs <;> first | rfl | omega
          · intro hnot; exact absurd hm_lt hnot
      rw [h_sum_a, h_sum_b]
      split_ifs <;> simp
    exact (tendsto_nhds_unique
      (tendsto_const_nhds.congr' (h_ev_const.mono fun _ h => h.symm))
      h_partial_tend).symm
  have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  constructor
  · intro k
    have h := h_coeff_extract (-(k + 1 : ℤ))
    have hlt : (-(k + 1 : ℤ)) < 0 := by omega
    have htoNat : (-(-(k + 1 : ℤ)) - 1).toNat = k := by omega
    simp only [hlt, ↓reduceIte, htoNat] at h
    unfold laurentPos
    have hcongr : (∮ w in C(c, ρ), f w / (w - c) ^ (k + 1)) =
        ∮ w in C(c, ρ), f w * (w - c) ^ (-(k + 1 : ℤ)) := by
      refine circleIntegral.integral_congr hρ_pos.le fun w _ => ?_
      rw [div_eq_mul_inv, ← zpow_natCast (w - c) (k + 1), ← zpow_neg]
      push_cast
      rfl
    rw [hcongr, h, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
  · intro m
    have h := h_coeff_extract (m : ℤ)
    have hnot : ¬ ((m : ℤ) < 0) := by omega
    have htoNat : (m : ℤ).toNat = m := Int.toNat_natCast m
    simp only [hnot, ↓reduceIte, htoNat] at h
    unfold laurentNeg
    have hcongr : (∮ w in C(c, ρ), f w * (w - c) ^ m) =
        ∮ w in C(c, ρ), f w * (w - c) ^ (m : ℤ) := by
      refine circleIntegral.integral_congr hρ_pos.le fun w _ => ?_
      rw [zpow_natCast]
    rw [hcongr, h, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]

end

end LaurentExpansion

