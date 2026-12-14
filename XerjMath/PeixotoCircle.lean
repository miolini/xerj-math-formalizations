module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Peixoto's Theorem on the Circle `S¹`

We formalize Peixoto's theorem for `C¹` vector fields on the 1-dimensional circle
`ℝ / ℤ` (represented as `1`-periodic `C¹` functions `v : ℝ → ℝ`):
1. **Hyperbolicity**: `IsHyperbolic v` means every zero `v x = 0` is nondegenerate
   (`deriv v x ≠ 0`).
2. **Openness**: Hyperbolic fields form an open subset in the `C¹`-norm `c1Norm`.
3. **Density**: Hyperbolic fields are dense in the `C¹`-norm via Sard's lemma
   applied to regular-value shifts `v - c`.
4. **Finiteness & Alternating Stability**: Every hyperbolic `1`-periodic `C¹` field
   has finitely many zeros in `[0, 1)`, an even number of zeros, and consecutive
   zeros have opposite derivative signs (alternating sinks and sources).
5. **Topological Conjugacy**: Any two hyperbolic `1`-periodic `C¹` fields with the
   same nonzero number of zeros in `[0, 1)` are topologically conjugate via an
   orientation-preserving `1`-periodic homeomorphism `h : ℝ ≃ₜ ℝ` (`h (x + 1) = h x + 1`)
   preserving the sign of the vector field everywhere.
-/

@[expose] public section

namespace PeixotoCircle

open MeasureTheory

/-- A `1`-periodic `C¹` vector field on `ℝ / ℤ` is hyperbolic if every zero is
nondegenerate (`deriv v x ≠ 0`). -/
def IsHyperbolic (v : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, v x = 0 → deriv v x ≠ 0

/-- The `C¹`-norm of a `1`-periodic `C¹` function on `[0, 1]`. -/
noncomputable def c1Norm (v : ℝ → ℝ) : ℝ :=
  sSup ((fun x : ℝ => max |v x| |deriv v x|) '' Set.Icc 0 1)

private theorem deriv_periodic_of_periodic {v : ℝ → ℝ} (hv : Function.Periodic v 1) :
    Function.Periodic (deriv v) 1 := by
  intro x
  have hfun : (fun y => v (y + 1)) = v := funext hv
  calc deriv v (x + 1) = deriv (fun y => v (y + 1)) x := by
        rw [deriv_comp_add_const]
    _ = deriv v x := by rw [hfun]

private theorem abs_le_c1Norm {v : ℝ → ℝ} (hv_per : Function.Periodic v 1)
    (hv_c1 : ContDiff ℝ 1 v) (x : ℝ) :
    |v x| ≤ c1Norm v ∧ |deriv v x| ≤ c1Norm v := by
  let g : ℝ → ℝ := fun y => max |v y| |deriv v y|
  have hdiff : Differentiable ℝ v := hv_c1.differentiable one_ne_zero
  have hderiv_cont : Continuous (deriv v) := hv_c1.continuous_deriv le_rfl
  have hg_cont : Continuous g :=
    (hdiff.continuous.abs).max hderiv_cont.abs
  have hbdd : BddAbove (g '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hg_cont).bddAbove
  let y : ℝ := Int.fract x
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hv_eq : v x = v y := by
    have hxy : x = y + (Int.floor x : ℤ) := by
      dsimp only [y]; rw [Int.fract_add_floor]
    rw [hxy]
    simpa using hv_per.int_mul (Int.floor x) y
  have hdv_eq : deriv v x = deriv v y := by
    have hxy : x = y + (Int.floor x : ℤ) := by
      dsimp only [y]; rw [Int.fract_add_floor]
    rw [hxy]
    simpa using (deriv_periodic_of_periodic hv_per).int_mul (Int.floor x) y
  have hle : g y ≤ c1Norm v := le_csSup hbdd ⟨y, hy_mem, rfl⟩
  rw [hv_eq, hdv_eq]
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- Wait-free helper: `Function.Periodic.int_mul` gives `v (y + k * 1) = v y`. -/
private theorem c1Norm_sub_const {c : ℝ} :
    c1Norm (fun _ : ℝ => -c) = |c| := by
  have himg : ((fun x : ℝ => max |(-c : ℝ)| |deriv (fun _ : ℝ => -c) x|) '' Set.Icc 0 1) = {|c|} := by
    ext r
    simp only [deriv_const', abs_neg, abs_zero, max_eq_left (abs_nonneg c), Set.mem_image,
      Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  simp only [c1Norm, himg, csSup_singleton]

/-- **Openness of hyperbolic vector fields**: if `v` is `1`-periodic, `C¹`, and
hyperbolic, then every `1`-periodic `C¹` field `w` sufficiently close to `v` in `c1Norm`
is also hyperbolic. -/
theorem isOpen_isHyperbolic {v : ℝ → ℝ} (hv_per : Function.Periodic v 1)
    (hv_c1 : ContDiff ℝ 1 v) (hv_hyp : IsHyperbolic v) :
    ∃ δ > 0, ∀ w : ℝ → ℝ, Function.Periodic w 1 → ContDiff ℝ 1 w →
      c1Norm (w - v) < δ → IsHyperbolic w := by
  let f : ℝ → ℝ := fun x => |v x| + |deriv v x|
  have hdiff : Differentiable ℝ v := hv_c1.differentiable one_ne_zero
  have hderiv_cont : Continuous (deriv v) := hv_c1.continuous_deriv le_rfl
  have hf_cont : Continuous f := hdiff.continuous.abs.add hderiv_cont.abs
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    hf_cont.continuousOn
  have hm_pos : 0 < f x₀ := by
    by_cases hv0 : v x₀ = 0
    · have hdv0 : deriv v x₀ ≠ 0 := hv_hyp x₀ hv0
      have h1 : 0 ≤ |v x₀| := abs_nonneg _
      have h2 : 0 < |deriv v x₀| := abs_pos.mpr hdv0
      dsimp only [f]; linarith
    · have h1 : 0 < |v x₀| := abs_pos.mpr hv0
      have h2 : 0 ≤ |deriv v x₀| := abs_nonneg _
      dsimp only [f]; linarith
  refine ⟨f x₀ / 2, half_pos hm_pos, fun w hw_per hw_c1 hw_dist x hwx => ?_⟩
  have hsub_per : Function.Periodic (w - v) 1 := fun y => by
    simp only [Pi.sub_apply, hw_per y, hv_per y]
  have hsub_c1 : ContDiff ℝ 1 (w - v) := hw_c1.sub hv_c1
  have hbound := abs_le_c1Norm hsub_per hsub_c1 x
  have h1 : |(w - v) x| < f x₀ / 2 := hbound.1.trans_lt hw_dist
  have h2 : |deriv (w - v) x| < f x₀ / 2 := hbound.2.trans_lt hw_dist
  have hfx : f x₀ ≤ f x := by
    let y : ℝ := Int.fract x
    have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hv_eq : v x = v y := by
      have hxy : x = y + (Int.floor x : ℤ) := by dsimp only [y]; rw [Int.fract_add_floor]
      rw [hxy]; simpa using hv_per.int_mul (Int.floor x) y
    have hdv_eq : deriv v x = deriv v y := by
      have hxy : x = y + (Int.floor x : ℤ) := by dsimp only [y]; rw [Int.fract_add_floor]
      rw [hxy]; simpa using (deriv_periodic_of_periodic hv_per).int_mul (Int.floor x) y
    have hmin := hx₀_min hy_mem
    dsimp only [f] at hmin ⊢
    rw [hv_eq, hdv_eq]
    exact hmin
  have hderiv_sub : deriv (w - v) x = deriv w x - deriv v x :=
    deriv_sub (hw_c1.differentiable one_ne_zero x) (hv_c1.differentiable one_ne_zero x)
  rw [Pi.sub_apply, hwx, zero_sub, abs_neg] at h1
  rw [hderiv_sub] at h2
  intro hdw0
  rw [hdw0, zero_sub, abs_neg] at h2
  dsimp only [f] at hfx
  linarith

/-- **Density of hyperbolic vector fields**: every `1`-periodic `C¹` vector field `v`
can be approximated arbitrarily closely in `c1Norm` by a hyperbolic `1`-periodic `C¹`
field `v - c` (via Sard's lemma). -/
theorem dense_isHyperbolic {v : ℝ → ℝ} (hv_per : Function.Periodic v 1)
    (hv_c1 : ContDiff ℝ 1 v) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ → ℝ, Function.Periodic w 1 ∧ ContDiff ℝ 1 w ∧
      c1Norm (w - v) < ε ∧ IsHyperbolic w := by
  let s : Set ℝ := {x : ℝ | deriv v x = 0}
  have hdiff : Differentiable ℝ v := hv_c1.differentiable one_ne_zero
  have hsard : volume (v '' s) = 0 := by
    let f' : ℝ → (ℝ →L[ℝ] ℝ) := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv v x)
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (s := s) (f := v) (f' := f')
      (fun x _ => (hdiff x).hasDerivAt.hasFDerivAt.hasFDerivWithinAt) (fun x hx => ?_)
    have hdet : (f' x).det = deriv v x := by
      rw [ContinuousLinearMap.det]
      simp [f']
    rw [hdet]
    exact hx
  have hvol_pos : 0 < volume (Set.Ioo (-ε) ε) := by
    rw [Real.volume_Ioo]
    simp only [ENNReal.ofReal_pos]
    linarith
  have hnot_sub : ¬ Set.Ioo (-ε) ε ⊆ v '' s := by
    intro hsub
    have hle : volume (Set.Ioo (-ε) ε) ≤ volume (v '' s) := measure_mono hsub
    rw [hsard] at hle
    exact (not_le_of_gt hvol_pos) hle
  obtain ⟨c, hc_mem, hc_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨fun x => v x - c, fun x => by simp [hv_per x], hv_c1.sub contDiff_const, ?_, ?_⟩
  · have hsub : (fun x => v x - c) - v = fun _ => -c := by ext x; simp
    rw [hsub, c1Norm_sub_const]
    exact abs_lt.mpr hc_mem
  · intro x hwx
    have hvx : v x = c := sub_eq_zero.mp hwx
    have hdvx : deriv v x ≠ 0 := by
      intro h0
      exact hc_not ⟨x, h0, hvx⟩
    have hderiv_w : deriv (fun y => v y - c) x = deriv v x := by
      rw [deriv_sub_const]
    rw [hderiv_w]
    exact hdvx

/-- Every hyperbolic `1`-periodic `C¹` vector field has finitely many zeros in `[0, 1)`. -/
theorem finite_zeros_Ico {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v) (hv_hyp : IsHyperbolic v) :
    {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ v x = 0}.Finite := by
  let Z : Set ℝ := {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ v x = 0}
  have hdiff : Differentiable ℝ v := hv_c1.differentiable one_ne_zero
  have hloc : ∀ x : ℝ, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ (U ∩ Z).Subsingleton := by
    intro x
    by_cases hvx : v x = 0
    · have hdv : deriv v x ≠ 0 := hv_hyp x hvx
      have htend : Filter.Tendsto (slope v x) (nhdsWithin x {x}ᶜ)
          (nhds (deriv v x)) :=
        hasDerivAt_iff_tendsto_slope.mp (hdiff x).hasDerivAt
      have hne : ∀ᶠ y in nhdsWithin x {x}ᶜ, slope v x y ≠ 0 :=
        htend.eventually (isOpen_ne.mem_nhds hdv)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
      obtain ⟨δ, hδ_pos, hδ⟩ := hne
      refine ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, ?_⟩
      intro y hy z hz
      have hy_eq : y = x := by
        by_contra hyx
        have h1 := hδ hy.1 hyx
        rw [slope_def_field, hy.2.2, hvx, sub_self, zero_div] at h1
        exact h1 rfl
      have hz_eq : z = x := by
        by_contra hzx
        have h1 := hδ hz.1 hzx
        rw [slope_def_field, hz.2.2, hvx, sub_self, zero_div] at h1
        exact h1 rfl
      rw [hy_eq, hz_eq]
    · have hU : {y : ℝ | v y ≠ 0} ∈ nhds x :=
        (isOpen_ne.preimage hdiff.continuous).mem_nhds hvx
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hU
      refine ⟨U, hU_open, hxU, ?_⟩
      intro y hy _ hy'
      exact absurd hy.2.2 (hU_sub hy.1)
  choose U hU_open hxU hU_sub using hloc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ x : ℝ, U x := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨t, ht_sub⟩ := isCompact_Icc.elim_finite_subcover U hU_open hcov
  have hZ_sub : Z ⊆ ⋃ x ∈ t, U x ∩ Z := by
    intro y hy
    have hy_icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.1, hy.1.2.le⟩
    obtain ⟨x, hx_t, hy_U⟩ := Set.mem_iUnion₂.mp (ht_sub hy_icc)
    exact Set.mem_iUnion₂.mpr ⟨x, hx_t, hy_U, hy⟩
  exact (t.finite_toSet.biUnion fun x _ => (hU_sub x).finite).subset hZ_sub

private theorem deriv_sign_opposite_of_no_zero_between {v : ℝ → ℝ}
    (hv_c1 : ContDiff ℝ 1 v) {a b : ℝ} (hab : a < b)
    (hva : v a = 0) (hvb : v b = 0) (hdva : deriv v a ≠ 0) (hdvb : deriv v b ≠ 0)
    (hno : ∀ y ∈ Set.Ioo a b, v y ≠ 0) :
    (0 < deriv v a ∧ deriv v b < 0 ∧ ∀ y ∈ Set.Ioo a b, 0 < v y) ∨
    (deriv v a < 0 ∧ 0 < deriv v b ∧ ∀ y ∈ Set.Ioo a b, v y < 0) := by
  have hdiff : Differentiable ℝ v := hv_c1.differentiable one_ne_zero
  have hcont : Continuous v := hdiff.continuous
  let mid := (a + b) / 2
  have hmid_mem : mid ∈ Set.Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hconst_pos : (∀ y ∈ Set.Ioo a b, 0 < v y) ∨ (∀ y ∈ Set.Ioo a b, v y < 0) := by
    rcases lt_or_gt_of_ne (hno mid hmid_mem) with hmid_neg | hmid_pos
    · right
      intro y hy
      by_contra hge
      rw [not_lt] at hge
      rcases eq_or_lt_of_le hge with hy0 | hy_pos
      · exact hno y hy hy0.symm
      · rcases le_total y mid with hym | hmy
        · obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Ioo' hym hcont.continuousOn
            ⟨hmid_neg, hy_pos⟩
          have hz_ioo : z ∈ Set.Ioo a b := ⟨hy.1.trans hz_mem.1, hz_mem.2.trans hmid_mem.2⟩
          exact hno z hz_ioo hz0
        · obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Ioo hmy hcont.continuousOn
            ⟨hmid_neg, hy_pos⟩
          have hz_ioo : z ∈ Set.Ioo a b := ⟨hmid_mem.1.trans hz_mem.1, hz_mem.2.trans hy.2⟩
          exact hno z hz_ioo hz0
    · left
      intro y hy
      by_contra hle
      rw [not_lt] at hle
      rcases eq_or_lt_of_le hle with hy0 | hy_neg
      · exact hno y hy hy0
      · rcases le_total y mid with hym | hmy
        · obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Ioo hym hcont.continuousOn
            ⟨hy_neg, hmid_pos⟩
          have hz_ioo : z ∈ Set.Ioo a b := ⟨hy.1.trans hz_mem.1, hz_mem.2.trans hmid_mem.2⟩
          exact hno z hz_ioo hz0
        · obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Ioo' hmy hcont.continuousOn
            ⟨hy_neg, hmid_pos⟩
          have hz_ioo : z ∈ Set.Ioo a b := ⟨hmid_mem.1.trans hz_mem.1, hz_mem.2.trans hy.2⟩
          exact hno z hz_ioo hz0
  rcases hconst_pos with hpos | hneg
  · left
    refine ⟨?_, ?_, hpos⟩
    · have htend : Filter.Tendsto (slope v a) (nhdsWithin a (Set.Ioi a)) (nhds (deriv v a)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hdiff a).hasDerivAt).mono_left
          (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
      have hge0 : 0 ≤ deriv v a := by
        apply ge_of_tendsto htend
        filter_upwards [Ioo_mem_nhdsGT hab] with y hy
        rw [slope_def_field, hva, sub_zero]
        exact div_nonneg (hpos y hy).le (sub_pos.mpr hy.1).le
      exact lt_of_le_of_ne hge0 hdva.symm
    · have htend : Filter.Tendsto (slope v b) (nhdsWithin b (Set.Iio b)) (nhds (deriv v b)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hdiff b).hasDerivAt).mono_left
          (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))
      have hle0 : deriv v b ≤ 0 := by
        apply le_of_tendsto htend
        filter_upwards [Ioo_mem_nhdsLT hab] with y hy
        rw [slope_def_field, hvb, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hpos y hy).le (sub_neg.mpr hy.2).le
      exact lt_of_le_of_ne hle0 hdvb
  · right
    refine ⟨?_, ?_, hneg⟩
    · have htend : Filter.Tendsto (slope v a) (nhdsWithin a (Set.Ioi a)) (nhds (deriv v a)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hdiff a).hasDerivAt).mono_left
          (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
      have hle0 : deriv v a ≤ 0 := by
        apply le_of_tendsto htend
        filter_upwards [Ioo_mem_nhdsGT hab] with y hy
        rw [slope_def_field, hva, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg (hneg y hy).le (sub_pos.mpr hy.1).le
      exact lt_of_le_of_ne hle0 hdva
    · have htend : Filter.Tendsto (slope v b) (nhdsWithin b (Set.Iio b)) (nhds (deriv v b)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hdiff b).hasDerivAt).mono_left
          (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))
      have hge0 : 0 ≤ deriv v b := by
        apply ge_of_tendsto htend
        filter_upwards [Ioo_mem_nhdsLT hab] with y hy
        rw [slope_def_field, hvb, sub_zero]
        exact div_nonneg_of_nonpos (hneg y hy).le (sub_neg.mpr hy.2).le
      exact lt_of_le_of_ne hge0 hdvb.symm

/-- Extended `ℤ`-indexed sequence of zeros of `v` from `[0, 1)`. -/
noncomputable def extZeros {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v) (hv_hyp : IsHyperbolic v)
    (hm : 0 < (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card) (k : ℤ) : ℝ :=
  let Z := (finite_zeros_Ico hv_c1 hv_hyp).toFinset
  let m := Z.card
  let xs := Z.orderEmbOfFin rfl
  let r : ℕ := (k % (m : ℤ)).toNat
  have hr : r < m := by
    have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    have h1 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm_pos.ne'
    have h2 : k % (m : ℤ) < m := Int.emod_lt_of_pos k hm_pos
    omega
  xs ⟨r, hr⟩ + ((k / (m : ℤ) : ℤ) : ℝ)

private theorem extZeros_add_card {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v) (hv_hyp : IsHyperbolic v)
    (hm : 0 < (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card) (k : ℤ) :
    extZeros hv_c1 hv_hyp hm (k + (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card) =
      extZeros hv_c1 hv_hyp hm k + 1 := by
  dsimp only [extZeros]
  set m := (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hmod : (k + (m : ℤ)) % (m : ℤ) = k % (m : ℤ) := Int.add_emod_right k m
  have hdiv : (k + (m : ℤ)) / (m : ℤ) = k / (m : ℤ) + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hm_pos.ne']
  have hfin : (⟨((k + (m : ℤ)) % (m : ℤ)).toNat, by
        have := Int.emod_nonneg (k + m) hm_pos.ne'
        have := Int.emod_lt_of_pos (k + m) hm_pos
        omega⟩ : Fin m) =
      ⟨(k % (m : ℤ)).toNat, by
        have := Int.emod_nonneg k hm_pos.ne'
        have := Int.emod_lt_of_pos k hm_pos
        omega⟩ := by
    ext; simp [hmod]
  rw [hfin, hdiv]
  push_cast
  ring

private theorem extZeros_strictMono {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v) (hv_hyp : IsHyperbolic v)
    (hm : 0 < (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card) :
    StrictMono (extZeros hv_c1 hv_hyp hm) := by
  intro k₁ k₂ hk
  dsimp only [extZeros]
  set Z := (finite_zeros_Ico hv_c1 hv_hyp).toFinset
  set m := Z.card
  set xs := Z.orderEmbOfFin rfl
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hdiv_le : k₁ / (m : ℤ) ≤ k₂ / (m : ℤ) := Int.ediv_le_ediv hm_pos hk.le
  rcases eq_or_lt_of_le hdiv_le with hdiv_eq | hdiv_lt
  · have hmod_lt : k₁ % (m : ℤ) < k₂ % (m : ℤ) := by
      have h1 := Int.mul_ediv_add_emod k₁ (m : ℤ)
      have h2 := Int.mul_ediv_add_emod k₂ (m : ℤ)
      nlinarith
    have hr₁ : (k₁ % (m : ℤ)).toNat < Z.card := by
      have := Int.emod_nonneg k₁ hm_pos.ne'
      have := Int.emod_lt_of_pos k₁ hm_pos
      omega
    have hr₂ : (k₂ % (m : ℤ)).toNat < Z.card := by
      have := Int.emod_nonneg k₂ hm_pos.ne'
      have := Int.emod_lt_of_pos k₂ hm_pos
      omega
    have hr_lt : (k₁ % (m : ℤ)).toNat < (k₂ % (m : ℤ)).toNat := by
      have h1 := Int.emod_nonneg k₁ hm_pos.ne'
      have h2 := Int.emod_nonneg k₂ hm_pos.ne'
      omega
    have hxs_lt : xs ⟨(k₁ % (m : ℤ)).toNat, hr₁⟩ < xs ⟨(k₂ % (m : ℤ)).toNat, hr₂⟩ :=
      xs.strictMono (Fin.mk_lt_mk.mpr hr_lt)
    rw [hdiv_eq]
    linarith
  · have hr₁ : (k₁ % (m : ℤ)).toNat < Z.card := by
      have := Int.emod_nonneg k₁ hm_pos.ne'
      have := Int.emod_lt_of_pos k₁ hm_pos
      omega
    have hr₂ : (k₂ % (m : ℤ)).toNat < Z.card := by
      have := Int.emod_nonneg k₂ hm_pos.ne'
      have := Int.emod_lt_of_pos k₂ hm_pos
      omega
    have hmem₁ : xs ⟨(k₁ % (m : ℤ)).toNat, hr₁⟩ ∈ Set.Ico (0 : ℝ) 1 := by
      have h := Finset.orderEmbOfFin_mem Z rfl ⟨(k₁ % (m : ℤ)).toNat, hr₁⟩
      have hz := (Set.Finite.mem_toFinset (finite_zeros_Ico hv_c1 hv_hyp)).mp h
      exact hz.1
    have hmem₂ : xs ⟨(k₂ % (m : ℤ)).toNat, hr₂⟩ ∈ Set.Ico (0 : ℝ) 1 := by
      have h := Finset.orderEmbOfFin_mem Z rfl ⟨(k₂ % (m : ℤ)).toNat, hr₂⟩
      have hz := (Set.Finite.mem_toFinset (finite_zeros_Ico hv_c1 hv_hyp)).mp h
      exact hz.1
    have hq : ((k₁ / (m : ℤ) : ℤ) : ℝ) + 1 ≤ ((k₂ / (m : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hdiv_lt
    linarith [hmem₁.2, hmem₂.1]

private theorem extZeros_zero {v : ℝ → ℝ} (hv_per : Function.Periodic v 1)
    (hv_c1 : ContDiff ℝ 1 v) (hv_hyp : IsHyperbolic v)
    (hm : 0 < (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card) (k : ℤ) :
    v (extZeros hv_c1 hv_hyp hm k) = 0 := by
  dsimp only [extZeros]
  set Z := (finite_zeros_Ico hv_c1 hv_hyp).toFinset
  have h := Finset.orderEmbOfFin_mem Z rfl ⟨(k % (Z.card : ℤ)).toNat, by
    have hm_pos : (0 : ℤ) < Z.card := Int.natCast_pos.mpr hm
    have h1 : 0 ≤ k % (Z.card : ℤ) := Int.emod_nonneg k hm_pos.ne'
    have h2 : k % (Z.card : ℤ) < Z.card := Int.emod_lt_of_pos k hm_pos
    omega⟩
  have hz := ((Set.Finite.mem_toFinset (finite_zeros_Ico hv_c1 hv_hyp)).mp h).2
  simpa using (hv_per.int_mul (k / (Z.card : ℤ)) _).trans hz

private theorem extZeros_no_zero_between {v : ℝ → ℝ} (hv_per : Function.Periodic v 1)
    (hv_c1 : ContDiff ℝ 1 v) (hv_hyp : IsHyperbolic v)
    (hm : 0 < (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card) (k : ℤ)
    {y : ℝ} (hy : y ∈ Set.Ioo (extZeros hv_c1 hv_hyp hm k) (extZeros hv_c1 hv_hyp hm (k + 1))) :
    v y ≠ 0 := by
  intro hvy
  let Z := (finite_zeros_Ico hv_c1 hv_hyp).toFinset
  let m := Z.card
  let xs := Z.orderEmbOfFin rfl
  have hfy_zero : v (Int.fract y) = 0 := by
    have hy_eq : y = Int.fract y + (Int.floor y : ℤ) := by rw [Int.fract_add_floor]
    rw [hy_eq] at hvy
    have h1 := hv_per.int_mul (Int.floor y) (Int.fract y)
    simp only [mul_one] at h1
    exact h1.symm.trans hvy
  have hfy_mem : Int.fract y ∈ Z := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨Int.fract_nonneg y, Int.fract_lt_one y⟩, hfy_zero⟩
  have hfy_ex : ∃ i : Fin m, xs i = Int.fract y := by
    have hmem : Int.fract y ∈ Set.range xs := by
      rw [Finset.range_orderEmbOfFin]
      exact hfy_mem
    exact hmem
  obtain ⟨i, hi⟩ := hfy_ex
  let k' : ℤ := (i : ℤ) + (m : ℤ) * Int.floor y
  have hk'_eq : extZeros hv_c1 hv_hyp hm k' = y := by
    dsimp only [extZeros]
    have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    have hi_nonneg : 0 ≤ (i : ℤ) := Int.natCast_nonneg i
    have hi_lt : (i : ℤ) < m := Int.ofNat_lt.mpr i.isLt
    have hmod : k' % (m : ℤ) = i := by
      dsimp only [k']
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi_nonneg hi_lt]
    have hdiv : k' / (m : ℤ) = Int.floor y := by
      dsimp only [k']
      rw [Int.add_mul_ediv_left _ _ hm_pos.ne', Int.ediv_eq_zero_of_lt hi_nonneg hi_lt, zero_add]
    have hfin : (⟨(k' % (Z.card : ℤ)).toNat, by
        have h1 := Int.emod_nonneg k' (Int.natCast_pos.mpr hm).ne'
        have h2 := Int.emod_lt_of_pos k' (Int.natCast_pos.mpr hm)
        dsimp only [Z] at h1 h2 ⊢
        omega⟩ : Fin Z.card) = i := by
      ext
      dsimp only [m] at hmod
      simp [hmod]
    rw [hfin, hdiv]
    change xs i + (Int.floor y : ℝ) = y
    rw [hi, Int.fract_add_floor]
  rw [← hk'_eq] at hy
  have h1 : k < k' := (extZeros_strictMono hv_c1 hv_hyp hm).lt_iff_lt.mp hy.1
  have h2 : k' < k + 1 := (extZeros_strictMono hv_c1 hv_hyp hm).lt_iff_lt.mp hy.2
  omega

/-- **Alternating stability and even number of zeros**:
For a hyperbolic `1`-periodic `C¹` vector field `v` on `ℝ / ℤ`:
1. The number of zeros `m` in `[0, 1)` is even (`Even m`).
2. Consecutive zeros along the circle have opposite derivative signs
   (`deriv v (xs k) * deriv v (xs (k + 1)) < 0`). -/
theorem even_zeros_and_alternating_stability {v : ℝ → ℝ} (hv_per : Function.Periodic v 1)
    (hv_c1 : ContDiff ℝ 1 v) (hv_hyp : IsHyperbolic v) :
    Even (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card ∧
      ∀ (hm : 0 < (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card) (k : ℤ),
        deriv v (extZeros hv_c1 hv_hyp hm k) * deriv v (extZeros hv_c1 hv_hyp hm (k + 1)) < 0 := by
  by_cases hm : 0 < (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card
  · have halt : ∀ k : ℤ,
        deriv v (extZeros hv_c1 hv_hyp hm k) * deriv v (extZeros hv_c1 hv_hyp hm (k + 1)) < 0 := by
      intro k
      have hab := extZeros_strictMono hv_c1 hv_hyp hm (lt_add_one k)
      have hva := extZeros_zero hv_per hv_c1 hv_hyp hm k
      have hvb := extZeros_zero hv_per hv_c1 hv_hyp hm (k + 1)
      have hdva := hv_hyp _ hva
      have hdvb := hv_hyp _ hvb
      have hno : ∀ y ∈ Set.Ioo (extZeros hv_c1 hv_hyp hm k) (extZeros hv_c1 hv_hyp hm (k + 1)),
          v y ≠ 0 := fun y hy => extZeros_no_zero_between hv_per hv_c1 hv_hyp hm k hy
      rcases deriv_sign_opposite_of_no_zero_between hv_c1 hab hva hvb hdva hdvb hno with
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact mul_neg_of_pos_of_neg h1 h2
      · exact mul_neg_of_neg_of_pos h1 h2
    refine ⟨?_, fun _ => halt⟩
    set m := (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card
    have hsign_step : ∀ n : ℕ,
        (0 < deriv v (extZeros hv_c1 hv_hyp hm (n : ℤ)) ↔
          0 < deriv v (extZeros hv_c1 hv_hyp hm 0)) ↔ Even n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := halt (n : ℤ)
        have hne_n : deriv v (extZeros hv_c1 hv_hyp hm (n : ℤ)) ≠ 0 :=
          hv_hyp _ (extZeros_zero hv_per hv_c1 hv_hyp hm n)
        have hne_sn : deriv v (extZeros hv_c1 hv_hyp hm ((n + 1 : ℕ) : ℤ)) ≠ 0 :=
          hv_hyp _ (extZeros_zero hv_per hv_c1 hv_hyp hm (n + 1 : ℕ))
        have hopp : (0 < deriv v (extZeros hv_c1 hv_hyp hm ((n + 1 : ℕ) : ℤ))) ↔
            ¬ (0 < deriv v (extZeros hv_c1 hv_hyp hm (n : ℤ))) := by
          push_cast
          rcases lt_or_gt_of_ne hne_n with hn_neg | hn_pos
          · have hsn_pos : 0 < deriv v (extZeros hv_c1 hv_hyp hm ((n : ℤ) + 1)) := by
              by_contra hle
              rw [not_lt] at hle
              have hsn_neg : deriv v (extZeros hv_c1 hv_hyp hm ((n : ℤ) + 1)) < 0 :=
                lt_of_le_of_ne hle (by simpa using hne_sn)
              have := mul_pos_of_neg_of_neg hn_neg hsn_neg
              linarith
            simp [hsn_pos, hn_neg.not_gt]
          · have hsn_neg : deriv v (extZeros hv_c1 hv_hyp hm ((n : ℤ) + 1)) < 0 := by
              by_contra hge
              rw [not_lt] at hge
              have hsn_pos : 0 < deriv v (extZeros hv_c1 hv_hyp hm ((n : ℤ) + 1)) :=
                lt_of_le_of_ne hge (Ne.symm (by simpa using hne_sn))
              have := mul_pos hn_pos hsn_pos
              linarith
            simp [hn_pos, hsn_neg.not_gt]
        rw [hopp, Nat.even_add_one, ← ih]
        tauto
    have hm_eq : extZeros hv_c1 hv_hyp hm (m : ℤ) = extZeros hv_c1 hv_hyp hm 0 + 1 := by
      simpa using extZeros_add_card hv_c1 hv_hyp hm 0
    have hdv_eq : deriv v (extZeros hv_c1 hv_hyp hm (m : ℤ)) =
        deriv v (extZeros hv_c1 hv_hyp hm 0) := by
      rw [hm_eq]
      exact deriv_periodic_of_periodic hv_per _
    exact (hsign_step m).mp (by rw [hdv_eq])
  · have hm0 : (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card = 0 := by omega
    exact ⟨by rw [hm0]; exact Even.zero, fun h => absurd h hm⟩

private theorem existsUnique_extZeros_interval {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_hyp : IsHyperbolic v) (hm : 0 < (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card)
    (x : ℝ) :
    ∃! k : ℤ, extZeros hv_c1 hv_hyp hm k ≤ x ∧ x < extZeros hv_c1 hv_hyp hm (k + 1) := by
  let f := extZeros hv_c1 hv_hyp hm
  have hf_mono : StrictMono f := extZeros_strictMono hv_c1 hv_hyp hm
  let m : ℤ := (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card
  have hf_add : ∀ k n : ℤ, f (k + n * m) = f k + (n : ℝ) := by
    intro k n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : k + ((n : ℤ) + 1) * m = (k + (n : ℤ) * m) + m := by ring
      change extZeros hv_c1 hv_hyp hm (k + ((n : ℤ) + 1) * m) = _
      rw [h1, extZeros_add_card hv_c1 hv_hyp hm (k + (n : ℤ) * m)]
      change f (k + (n : ℤ) * m) + 1 = _
      rw [ih]; push_cast; ring
    | pred n ih =>
      have h1 : k + (-(n : ℤ) - 1) * m + m = k + -(n : ℤ) * m := by ring
      have h2 : f (k + -(n : ℤ) * m) = f (k + (-(n : ℤ) - 1) * m) + 1 := by
        dsimp only [f, m]
        rw [← h1, extZeros_add_card]
      rw [ih] at h2
      push_cast at h2 ⊢; linarith
  have hnonempty : ∃ k : ℤ, f k ≤ x := by
    obtain ⟨n, hn⟩ := exists_int_gt (f 0 - x)
    refine ⟨(-n) * m, ?_⟩
    have h := hf_add 0 (-n)
    rw [zero_add] at h
    rw [h]
    push_cast
    linarith
  have hbdd : ∃ K : ℤ, ∀ k : ℤ, f k ≤ x → k ≤ K := by
    obtain ⟨n, hn⟩ := exists_int_gt (x - f 0)
    refine ⟨n * m, fun k hk => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : f (n * m) < f k := hf_mono hlt
    have h := hf_add 0 n
    rw [zero_add] at h
    rw [h] at hlt'
    linarith
  obtain ⟨k, hfk, hk_max⟩ := Int.exists_greatest_of_bdd hbdd hnonempty
  have hfx_lt : x < f (k + 1) := by
    by_contra hge
    rw [not_lt] at hge
    have := hk_max (k + 1) hge
    omega
  refine ⟨k, ⟨hfk, hfx_lt⟩, fun k' hk' => ?_⟩
  · change f k' ≤ x ∧ x < f (k' + 1) at hk'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have hle : k' + 1 ≤ k := h1
      have := lt_of_lt_of_le hk'.2 (hf_mono.monotone hle)
      linarith
    · have hle : k + 1 ≤ k' := h2
      have := lt_of_lt_of_le hfx_lt (hf_mono.monotone hle)
      linarith

/-- **Peixoto's topological conjugacy theorem on `S¹`**:
Any two hyperbolic `1`-periodic `C¹` vector fields `v` and `w` with the same
nonzero number of zeros in `[0, 1)` are topologically conjugate via an
orientation-preserving `1`-periodic homeomorphism `h : ℝ ≃ₜ ℝ` (`h (x + 1) = h x + 1`)
that preserves zeros and signs everywhere. -/
theorem peixoto_conjugacy {v w : ℝ → ℝ}
    (hv_per : Function.Periodic v 1) (hv_c1 : ContDiff ℝ 1 v) (hv_hyp : IsHyperbolic v)
    (hw_per : Function.Periodic w 1) (hw_c1 : ContDiff ℝ 1 w) (hw_hyp : IsHyperbolic w)
    (hcard : (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card =
      (finite_zeros_Ico hw_c1 hw_hyp).toFinset.card)
    (hm : 0 < (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card) :
    ∃ h : ℝ ≃ₜ ℝ,
      StrictMono h ∧
      (∀ x : ℝ, h (x + 1) = h x + 1) ∧
      (∀ x : ℝ, (v x = 0 ↔ w (h x) = 0) ∧ (0 < v x ↔ 0 < w (h x)) ∧ (v x < 0 ↔ w (h x) < 0)) := by
  have hmw : 0 < (finite_zeros_Ico hw_c1 hw_hyp).toFinset.card := hcard ▸ hm
  let xs := extZeros hv_c1 hv_hyp hm
  let ys := extZeros hw_c1 hw_hyp hmw
  have hxs_mono : StrictMono xs := extZeros_strictMono hv_c1 hv_hyp hm
  have hys_mono : StrictMono ys := extZeros_strictMono hw_c1 hw_hyp hmw
  have halt_v := (even_zeros_and_alternating_stability hv_per hv_c1 hv_hyp).2 hm
  have halt_w := (even_zeros_and_alternating_stability hw_per hw_c1 hw_hyp).2 hmw
  have hs0 : ∃ s₀ : ℤ, (0 < deriv v (xs 0) ↔ 0 < deriv w (ys s₀)) := by
    by_cases h0 : (0 < deriv v (xs 0) ↔ 0 < deriv w (ys 0))
    · exact ⟨0, h0⟩
    · refine ⟨1, ?_⟩
      have hne_v0 : deriv v (xs 0) ≠ 0 := hv_hyp _ (extZeros_zero hv_per hv_c1 hv_hyp hm 0)
      have hne_w0 : deriv w (ys 0) ≠ 0 := hw_hyp _ (extZeros_zero hw_per hw_c1 hw_hyp hmw 0)
      have hne_w1 : deriv w (ys 1) ≠ 0 := hw_hyp _ (extZeros_zero hw_per hw_c1 hw_hyp hmw 1)
      have hmul := halt_w 0
      simp only [zero_add] at hmul
      rcases lt_or_gt_of_ne hne_w0 with hw0_neg | hw0_pos
      · have hw1_pos : 0 < deriv w (ys 1) := by
          by_contra hle; rw [not_lt] at hle
          have hw1_neg := lt_of_le_of_ne hle hne_w1
          linarith [mul_pos_of_neg_of_neg hw0_neg hw1_neg]
        have hv0_pos : 0 < deriv v (xs 0) := by
          by_contra hle
          exact h0 ⟨fun h => absurd h hle, fun h => absurd h hw0_neg.not_gt⟩
        tauto
      · have hw1_neg : deriv w (ys 1) < 0 := by
          by_contra hge; rw [not_lt] at hge
          have hw1_pos := lt_of_le_of_ne hge hne_w1.symm
          linarith [mul_pos hw0_pos hw1_pos]
        have hv0_neg : ¬ 0 < deriv v (xs 0) := by
          intro h
          exact h0 ⟨fun _ => hw0_pos, fun _ => h⟩
        have hw1_not : ¬ 0 < deriv w (ys 1) := hw1_neg.not_gt
        tauto
  obtain ⟨s₀, hs₀⟩ := hs0
  have hsign_match : ∀ k : ℤ, (0 < deriv v (xs k) ↔ 0 < deriv w (ys (k + s₀))) := by
    intro k
    have hstep_v : ∀ j : ℤ, (0 < deriv v (xs (j + 1)) ↔ ¬ (0 < deriv v (xs j))) := by
      intro j
      have hmul := halt_v j
      have hne_j : deriv v (xs j) ≠ 0 := hv_hyp _ (extZeros_zero hv_per hv_c1 hv_hyp hm j)
      have hne_j1 : deriv v (xs (j + 1)) ≠ 0 := hv_hyp _ (extZeros_zero hv_per hv_c1 hv_hyp hm (j + 1))
      rcases lt_or_gt_of_ne hne_j with hj_neg | hj_pos
      · have hj1_pos : 0 < deriv v (xs (j + 1)) := by
          by_contra hle; rw [not_lt] at hle
          linarith [mul_pos_of_neg_of_neg hj_neg (lt_of_le_of_ne hle hne_j1)]
        simp [hj1_pos, hj_neg.not_gt]
      · have hj1_neg : deriv v (xs (j + 1)) < 0 := by
          by_contra hge; rw [not_lt] at hge
          linarith [mul_pos hj_pos (lt_of_le_of_ne hge hne_j1.symm)]
        simp [hj_pos, hj1_neg.not_gt]
    have hstep_w : ∀ j : ℤ, (0 < deriv w (ys (j + 1)) ↔ ¬ (0 < deriv w (ys j))) := by
      intro j
      have hmul := halt_w j
      have hne_j : deriv w (ys j) ≠ 0 := hw_hyp _ (extZeros_zero hw_per hw_c1 hw_hyp hmw j)
      have hne_j1 : deriv w (ys (j + 1)) ≠ 0 := hw_hyp _ (extZeros_zero hw_per hw_c1 hw_hyp hmw (j + 1))
      rcases lt_or_gt_of_ne hne_j with hj_neg | hj_pos
      · have hj1_pos : 0 < deriv w (ys (j + 1)) := by
          by_contra hle; rw [not_lt] at hle
          linarith [mul_pos_of_neg_of_neg hj_neg (lt_of_le_of_ne hle hne_j1)]
        simp [hj1_pos, hj_neg.not_gt]
      · have hj1_neg : deriv w (ys (j + 1)) < 0 := by
          by_contra hge; rw [not_lt] at hge
          linarith [mul_pos hj_pos (lt_of_le_of_ne hge hne_j1.symm)]
        simp [hj_pos, hj1_neg.not_gt]
    induction k using Int.induction_on with
    | zero => simpa using hs₀
    | succ k ih =>
      have h1 : (k : ℤ) + 1 + s₀ = (k + s₀) + 1 := by ring
      simp only [h1, hstep_v, hstep_w, ih]
    | pred k ih =>
      have h1 : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
      have h2 : ((-(k : ℤ) - 1) + s₀) + 1 = -(k : ℤ) + s₀ := by ring
      have hv1 := hstep_v (-(k : ℤ) - 1)
      have hw1 := hstep_w ((-(k : ℤ) - 1) + s₀)
      rw [h1] at hv1
      rw [h2] at hw1
      have h3 : -(k : ℤ) - 1 + s₀ = -(k : ℤ) + s₀ - 1 := by ring
      tauto
  let idx : ℝ → ℤ := fun x => Classical.choose (existsUnique_extZeros_interval hv_c1 hv_hyp hm x)
  have hidx_spec : ∀ x : ℝ, xs (idx x) ≤ x ∧ x < xs (idx x + 1) := fun x =>
    (Classical.choose_spec (existsUnique_extZeros_interval hv_c1 hv_hyp hm x)).1
  have hidx_uniq : ∀ x : ℝ, ∀ k : ℤ, xs k ≤ x → x < xs (k + 1) → k = idx x := fun x k h1 h2 =>
    (Classical.choose_spec (existsUnique_extZeros_interval hv_c1 hv_hyp hm x)).2 k ⟨h1, h2⟩
  let seg : ℤ → ℝ → ℝ := fun k x =>
    ys (k + s₀) + ((x - xs k) / (xs (k + 1) - xs k)) * (ys (k + s₀ + 1) - ys (k + s₀))
  let hfun : ℝ → ℝ := fun x => seg (idx x) x
  have hseg_left : ∀ k : ℤ, seg k (xs k) = ys (k + s₀) := fun k => by
    simp [seg]
  have hseg_right : ∀ k : ℤ, seg k (xs (k + 1)) = ys (k + s₀ + 1) := fun k => by
    have hne : xs (k + 1) - xs k ≠ 0 := sub_ne_zero.mpr (hxs_mono (lt_add_one k)).ne'
    simp [seg, hne]
  have hseg_mono : ∀ k : ℤ, StrictMono (seg k) := fun k a b hab => by
    have hdx : 0 < xs (k + 1) - xs k := sub_pos.mpr (hxs_mono (lt_add_one k))
    have hdy : 0 < ys (k + s₀ + 1) - ys (k + s₀) := sub_pos.mpr (hys_mono (lt_add_one (k + s₀)))
    dsimp only [seg]
    have hfrac : (a - xs k) / (xs (k + 1) - xs k) < (b - xs k) / (xs (k + 1) - xs k) :=
      div_lt_div_of_pos_right (sub_lt_sub_right hab _) hdx
    linarith [mul_lt_mul_of_pos_right hfrac hdy]
  have hfun_at_xs : ∀ k : ℤ, hfun (xs k) = ys (k + s₀) := fun k => by
    have hk : k = idx (xs k) := hidx_uniq (xs k) k le_rfl (hxs_mono (lt_add_one k))
    dsimp only [hfun]
    rw [← hk, hseg_left]
  have hfun_mono : StrictMono hfun := by
    intro a b hab
    have ha := hidx_spec a
    have hb := hidx_spec b
    have hidx_le : idx a ≤ idx b := by
      by_contra hlt
      rw [not_le] at hlt
      have := lt_of_lt_of_le hb.2 ((hxs_mono.monotone (by omega : idx b + 1 ≤ idx a)).trans ha.1)
      linarith
    rcases eq_or_lt_of_le hidx_le with heq | hlt
    · dsimp only [hfun]
      rw [← heq]
      exact hseg_mono (idx a) hab
    · have ha_lt : hfun a < ys (idx a + s₀ + 1) := by
        dsimp only [hfun]
        rw [← hseg_right (idx a)]
        exact hseg_mono (idx a) ha.2
      have hb_ge : ys (idx b + s₀) ≤ hfun b := by
        dsimp only [hfun]
        rw [← hseg_left (idx b)]
        exact (hseg_mono (idx b)).monotone hb.1
      have hys_le : ys (idx a + s₀ + 1) ≤ ys (idx b + s₀) :=
        hys_mono.monotone (by omega)
      linarith
  have hfun_per : ∀ x : ℝ, hfun (x + 1) = hfun x + 1 := by
    intro x
    set mx := (finite_zeros_Ico hv_c1 hv_hyp).toFinset.card
    set my := (finite_zeros_Ico hw_c1 hw_hyp).toFinset.card
    have hm_eq : (mx : ℤ) = my := by exact_mod_cast hcard
    have hx := hidx_spec x
    have hk_add : idx x + (mx : ℤ) = idx (x + 1) := by
      apply hidx_uniq
      · dsimp only [mx, xs]
        rw [extZeros_add_card hv_c1 hv_hyp hm]; linarith [hx.1]
      · have h1 : idx x + (mx : ℤ) + 1 = (idx x + 1) + (mx : ℤ) := by ring
        rw [h1]
        dsimp only [mx, xs]
        rw [extZeros_add_card hv_c1 hv_hyp hm]; linarith [hx.2]
    dsimp only [hfun]
    rw [← hk_add]
    dsimp only [seg]
    have hxs1 : xs (idx x + (mx : ℤ)) = xs (idx x) + 1 := by
      dsimp only [mx, xs]; exact extZeros_add_card hv_c1 hv_hyp hm _
    have hxs2 : xs (idx x + (mx : ℤ) + 1) = xs (idx x + 1) + 1 := by
      have : idx x + (mx : ℤ) + 1 = (idx x + 1) + (mx : ℤ) := by ring
      rw [this]; dsimp only [mx, xs]; exact extZeros_add_card hv_c1 hv_hyp hm _
    have hys1 : ys (idx x + (mx : ℤ) + s₀) = ys (idx x + s₀) + 1 := by
      have : idx x + (mx : ℤ) + s₀ = (idx x + s₀) + (my : ℤ) := by rw [hm_eq]; ring
      rw [this]
      dsimp only [my, ys]
      rw [extZeros_add_card hw_c1 hw_hyp hmw]
    have hys2 : ys (idx x + (mx : ℤ) + s₀ + 1) = ys (idx x + s₀ + 1) + 1 := by
      have : idx x + (mx : ℤ) + s₀ + 1 = (idx x + s₀ + 1) + (my : ℤ) := by rw [hm_eq]; ring
      rw [this]
      dsimp only [my, ys]
      rw [extZeros_add_card hw_c1 hw_hyp hmw]
    rw [hxs1, hxs2, hys1, hys2]
    ring
  have hfun_cont : Continuous hfun := by
    rw [continuous_iff_continuousAt]
    intro x
    set k := idx x
    have hx := hidx_spec x
    change xs k ≤ x ∧ x < xs (k + 1) at hx
    rcases eq_or_lt_of_le hx.1 with hxeq | hx_gt
    · -- `x = xs k`: check left and right continuity
      have hright : ContinuousWithinAt hfun (Set.Ici x) x := by
        have hseg_cont : ContinuousWithinAt (seg k) (Set.Ici x) x :=
          (by fun_prop : Continuous (seg k)).continuousWithinAt
        refine hseg_cont.congr_of_eventuallyEq ?_ (by simp [hfun, k])
        have hIco : Set.Ico x (xs (k + 1)) ∈ nhdsWithin x (Set.Ici x) :=
          Ico_mem_nhdsGE hx.2
        filter_upwards [hIco] with y hy
        have hy_idx : k = idx y :=
          hidx_uniq y k (hxeq ▸ hy.1) hy.2
        dsimp only [hfun]; rw [← hy_idx]
      have hleft : ContinuousWithinAt hfun (Set.Iic x) x := by
        have hseg_cont : ContinuousWithinAt (seg (k - 1)) (Set.Iic x) x :=
          (by fun_prop : Continuous (seg (k - 1))).continuousWithinAt
        have hval : seg (k - 1) x = hfun x := by
          rw [← hxeq, hfun_at_xs]
          have h1 : k - 1 + 1 = k := sub_add_cancel _ _
          have h2 : k - 1 + s₀ + 1 = k + s₀ := by ring
          have := hseg_right (k - 1)
          rw [h1, h2] at this
          exact this
        refine hseg_cont.congr_of_eventuallyEq ?_ hval.symm
        have hIoc : Set.Ioc (xs (k - 1)) x ∈ nhdsWithin x (Set.Iic x) :=
          Ioc_mem_nhdsLE (hxeq ▸ hxs_mono (sub_lt_self k zero_lt_one))
        filter_upwards [hIoc] with y hy
        rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
        · exact hval.symm
        · have hy_idx : k - 1 = idx y :=
            hidx_uniq y (k - 1) hy.1.le (by rw [sub_add_cancel, hxeq]; exact hy_lt)
          dsimp only [hfun]; rw [← hy_idx]
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici] at hunion
      exact hunion.continuousAt Filter.univ_mem
    · -- `xs k < x < xs (k + 1)`: locally equal to `seg k`
      have hseg_cont : ContinuousAt (seg k) x :=
        (by fun_prop : Continuous (seg k)).continuousAt
      refine hseg_cont.congr ?_
      have hIoo : Set.Ioo (xs k) (xs (k + 1)) ∈ nhds x :=
        Ioo_mem_nhds hx_gt hx.2
      filter_upwards [hIoo] with y hy
      have hy_idx : k = idx y := hidx_uniq y k hy.1.le hy.2
      dsimp only [hfun]; rw [← hy_idx]
  have hfun_surj : Function.Surjective hfun := by
    intro y
    obtain ⟨n₁, hn₁⟩ := exists_int_gt (hfun 0 - y)
    obtain ⟨n₂, hn₂⟩ := exists_int_gt (y - hfun 0)
    have hper_int : ∀ n : ℤ, hfun (n : ℝ) = hfun 0 + (n : ℝ) := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => push_cast at ih ⊢; rw [hfun_per, ih]; ring
      | pred n ih =>
        have h := hfun_per ((-(n : ℤ) - 1 : ℤ) : ℝ)
        have h1 : ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
        rw [h1, ih] at h
        push_cast at h ⊢; linarith
    have hle : hfun ((-n₁ : ℤ) : ℝ) ≤ y := by rw [hper_int]; push_cast; linarith
    have hge : y ≤ hfun (n₂ : ℝ) := by rw [hper_int]; linarith
    have hle_dom : ((-n₁ : ℤ) : ℝ) ≤ (n₂ : ℝ) := by
      by_contra hlt
      rw [not_le] at hlt
      have := hfun_mono hlt
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle_dom hfun_cont.continuousOn ⟨hle, hge⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective hfun hfun_mono hfun_surj
  refine ⟨e.toHomeomorph, hfun_mono, hfun_per, fun x => ?_⟩
  change (v x = 0 ↔ w (hfun x) = 0) ∧ (0 < v x ↔ 0 < w (hfun x)) ∧ (v x < 0 ↔ w (hfun x) < 0)
  have hx := hidx_spec x
  rcases eq_or_lt_of_le hx.1 with hxeq | hx_gt
  · rw [← hxeq, hfun_at_xs]
    have hv0 : v (xs (idx x)) = 0 := extZeros_zero hv_per hv_c1 hv_hyp hm (idx x)
    have hw0 : w (ys (idx x + s₀)) = 0 := extZeros_zero hw_per hw_c1 hw_hyp hmw (idx x + s₀)
    simp [hv0, hw0]
  · have hy_mem : hfun x ∈ Set.Ioo (ys (idx x + s₀)) (ys (idx x + s₀ + 1)) := by
      constructor
      · rw [← hfun_at_xs (idx x)]; exact hfun_mono hx_gt
      · have h1 : ys (idx x + s₀ + 1) = hfun (xs (idx x + 1)) := by
          rw [hfun_at_xs]; congr 1; ring
        rw [h1]; exact hfun_mono hx.2
    have hno_v := extZeros_no_zero_between hv_per hv_c1 hv_hyp hm (idx x) ⟨hx_gt, hx.2⟩
    have hno_w := extZeros_no_zero_between hw_per hw_c1 hw_hyp hmw (idx x + s₀) hy_mem
    have hsign_v := deriv_sign_opposite_of_no_zero_between hv_c1 (hxs_mono (lt_add_one (idx x)))
      (extZeros_zero hv_per hv_c1 hv_hyp hm (idx x))
      (extZeros_zero hv_per hv_c1 hv_hyp hm (idx x + 1))
      (hv_hyp _ (extZeros_zero hv_per hv_c1 hv_hyp hm (idx x)))
      (hv_hyp _ (extZeros_zero hv_per hv_c1 hv_hyp hm (idx x + 1)))
      (fun y hy => extZeros_no_zero_between hv_per hv_c1 hv_hyp hm (idx x) hy)
    have hsign_w := deriv_sign_opposite_of_no_zero_between hw_c1 (hys_mono (lt_add_one (idx x + s₀)))
      (extZeros_zero hw_per hw_c1 hw_hyp hmw (idx x + s₀))
      (extZeros_zero hw_per hw_c1 hw_hyp hmw (idx x + s₀ + 1))
      (hw_hyp _ (extZeros_zero hw_per hw_c1 hw_hyp hmw (idx x + s₀)))
      (hw_hyp _ (extZeros_zero hw_per hw_c1 hw_hyp hmw (idx x + s₀ + 1)))
      (fun y hy => extZeros_no_zero_between hw_per hw_c1 hw_hyp hmw (idx x + s₀) hy)
    have hmatch := hsign_match (idx x)
    rcases hsign_v with ⟨hdv_pos, _, hv_pos⟩ | ⟨hdv_neg, _, hv_neg⟩ <;>
      rcases hsign_w with ⟨hdw_pos, _, hw_pos⟩ | ⟨hdw_neg, _, hw_neg⟩
    · have hvx := hv_pos x ⟨hx_gt, hx.2⟩
      have hwx := hw_pos (hfun x) hy_mem
      simp [hvx.ne', hwx.ne', hvx, hwx, hvx.not_gt, hwx.not_gt]
    · exact absurd (hmatch.mp hdv_pos) hdw_neg.not_gt
    · exact absurd (hmatch.mpr hdw_pos) hdv_neg.not_gt
    · have hvx := hv_neg x ⟨hx_gt, hx.2⟩
      have hwx := hw_neg (hfun x) hy_mem
      simp [hvx.ne, hwx.ne, hvx, hwx, hvx.not_gt, hwx.not_gt]

end PeixotoCircle
