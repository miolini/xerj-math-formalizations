module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.MetricSpace.Basic

/-!
# 1D C¹ Whitney extension theorem

This file formalizes the 1D `C^1` Whitney extension theorem (`Q7996766` in the Xerj Math
observatory): for a closed subset `K ⊆ ℝ` and functions `f, f' : ℝ → ℝ`, there exists a
`C^1` function `F : ℝ → ℝ` (`ContDiff ℝ 1 F`) extending `(f, f')` on `K` (i.e., `F x = f x`
and `deriv F x = f' x` for all `x ∈ K`) if and only if `f` and `f'` are continuous on `K`
and the first-order Taylor remainder `(f y - f x - f' x * (y - x)) / (y - x)` tends to `0`
uniformly on compact subsets of `K`.

The extension is constructed explicitly via cubic Hermite interpolation on the bounded
connected components of `Kᶜ` and affine Taylor extensions on any unbounded components.

## Main definitions and results

* `WhitneyExtension.HasWhitneyC1Data`: continuity of `f, f'` on `K` and uniform Taylor
  remainder convergence on compact subsets of `K`.
* `WhitneyExtension.hasWhitneyC1Data_of_contDiff`: necessity (`ContDiff ℝ 1` implies
  `HasWhitneyC1Data` on any closed `K`).
* `WhitneyExtension.exists_contDiff_one_extension`: sufficiency (`HasWhitneyC1Data` on
  closed `K` implies existence of a `ContDiff ℝ 1` extension `F`).
* `WhitneyExtension.whitney_extension_c1`: the full equivalence.
-/

public section

open Filter Metric Set Topology

namespace WhitneyExtension

/-- A pair of functions `(f, f')` satisfies the 1D `C^1` Whitney condition on `K ⊆ ℝ` if
`f` and `f'` are continuous on `K` and the first-order Taylor remainder
`|f y - f x - f' x * (y - x)| / |y - x|` converges to `0` uniformly on compact subsets of `K`. -/
def HasWhitneyC1Data (K : Set ℝ) (f f' : ℝ → ℝ) : Prop :=
  ContinuousOn f K ∧ ContinuousOn f' K ∧
    ∀ C ⊆ K, IsCompact C → ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ C, ∀ y ∈ C, |y - x| ≤ δ → |f y - f x - f' x * (y - x)| ≤ ε * |y - x|

/-- Necessity: if `F : ℝ → ℝ` is `C^1` and agrees with `(f, f')` on `K`, then `(f, f')`
satisfies `HasWhitneyC1Data K f f'`. -/
theorem hasWhitneyC1Data_of_contDiff {K : Set ℝ} {f f' F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (h_ext : ∀ x ∈ K, F x = f x ∧ deriv F x = f' x) :
    HasWhitneyC1Data K f f' := by
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hF'_cont : Continuous (deriv F) := (contDiff_one_iff_deriv.1 hF).2
  refine ⟨?_, ?_, ?_⟩
  · exact hF.continuous.continuousOn.congr fun x hx => (h_ext x hx).1.symm
  · exact hF'_cont.continuousOn.congr fun x hx => (h_ext x hx).2.symm
  · intro C hCK hC ε hε
    rcases C.eq_empty_or_nonempty with rfl | hC_ne
    · exact ⟨1, one_pos, fun x hx => False.elim hx⟩
    · obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
      have h_uc : UniformContinuousOn (deriv F) (closedBall (0 : ℝ) R) :=
        (isCompact_closedBall (0 : ℝ) R).uniformContinuousOn_of_continuous hF'_cont.continuousOn
      rcases Metric.uniformContinuousOn_iff.1 h_uc ε hε with ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ / 2, half_pos hδ_pos, fun x hx y hy hxy => ?_⟩
      rw [(h_ext x (hCK hx)).1.symm, (h_ext y (hCK hy)).1.symm, (h_ext x (hCK hx)).2.symm]
      rcases eq_or_ne x y with rfl | hne
      · simp
      · have h_mvt : ∃ c ∈ uIoo x y, F y - F x = deriv F c * (y - x) := by
          rcases lt_trichotomy x y with hlt | rfl | hgt
          · obtain ⟨c, hc, h_eq⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt
              hF.continuous.continuousOn (fun z _ => (hF_diff z).hasDerivAt)
            refine ⟨c, Set.Ioo_subset_uIoo hc, ?_⟩
            rw [h_eq, div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
          · exact absurd rfl hne
          · obtain ⟨c, hc, h_eq⟩ := exists_hasDerivAt_eq_slope F (deriv F) hgt
              hF.continuous.continuousOn (fun z _ => (hF_diff z).hasDerivAt)
            refine ⟨c, Set.uIoo_comm (a := y) (b := x) ▸ Set.Ioo_subset_uIoo hc, ?_⟩
            have h_eq' : (F y - F x) / (y - x) = deriv F c := by
              have : (F y - F x) / (y - x) = (F x - F y) / (x - y) := by
                field_simp [sub_ne_zero.2 hgt.ne, sub_ne_zero.2 hgt.ne']
                ring
              rw [this, h_eq]
            rw [← h_eq', div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm)]
        rcases h_mvt with ⟨c, hc, h_eq⟩
        have hc_dist : dist c x < δ := by
          have hc_mem : c ∈ uIcc x y := uIoo_subset_uIcc_self hc
          have h_le : dist c x ≤ dist y x := by
            rw [Real.dist_eq, Real.dist_eq]
            rcases le_total x y with hxy_le | hyx_le
            · rw [uIcc_of_le hxy_le] at hc_mem
              rw [abs_of_nonneg (sub_nonneg.2 hc_mem.1), abs_of_nonneg (sub_nonneg.2 hxy_le)]
              linarith [hc_mem.2]
            · rw [uIcc_of_ge hyx_le] at hc_mem
              rw [abs_of_nonpos (sub_nonpos.2 hc_mem.2), abs_of_nonpos (sub_nonpos.2 hyx_le)]
              linarith [hc_mem.1]
          simp only [Real.dist_eq] at h_le ⊢
          linarith
        have hc_ball : c ∈ closedBall (0 : ℝ) R := by
          have hx_ball := hR hx
          have hy_ball := hR hy
          rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx_ball hy_ball ⊢
          have hc_mem := uIoo_subset_uIcc_self hc
          rcases le_total x y with hle | hle
          · rw [uIcc_of_le hle] at hc_mem
            exact ⟨by linarith [hx_ball.1, hc_mem.1], by linarith [hy_ball.2, hc_mem.2]⟩
          · rw [uIcc_of_ge hle] at hc_mem
            exact ⟨by linarith [hy_ball.1, hc_mem.1], by linarith [hx_ball.2, hc_mem.2]⟩
        have h_deriv_diff : |deriv F c - deriv F x| < ε := by
          simpa [Real.dist_eq] using hδ c hc_ball x (hR hx) hc_dist
        calc |F y - F x - deriv F x * (y - x)|
            = |(deriv F c - deriv F x) * (y - x)| := by rw [h_eq]; ring_nf
          _ = |deriv F c - deriv F x| * |y - x| := abs_mul _ _
          _ ≤ ε * |y - x| := mul_le_mul_of_nonneg_right h_deriv_diff.le (abs_nonneg _)

section ExtensionConstruction

/-- Left endpoint of the component of `Kᶜ` containing `x`, if `K ∩ (-∞, x]` is nonempty. -/
private noncomputable def leftEnd (K : Set ℝ) (x : ℝ) : ℝ :=
  sSup (K ∩ Set.Iic x)

/-- Right endpoint of the component of `Kᶜ` containing `x`, if `K ∩ [x, ∞)` is nonempty. -/
private noncomputable def rightEnd (K : Set ℝ) (x : ℝ) : ℝ :=
  sInf (K ∩ Set.Ici x)

private lemma leftEnd_mem {K : Set ℝ} (hK : IsClosed K) {x : ℝ}
    (hL : (K ∩ Set.Iic x).Nonempty) : leftEnd K x ∈ K ∧ leftEnd K x ≤ x := by
  have h_bdd : BddAbove (K ∩ Set.Iic x) := ⟨x, fun _ hz => hz.2⟩
  have h_closed : IsClosed (K ∩ Set.Iic x) := hK.inter isClosed_Iic
  have hmem := h_closed.csSup_mem hL h_bdd
  exact ⟨hmem.1, hmem.2⟩

private lemma rightEnd_mem {K : Set ℝ} (hK : IsClosed K) {x : ℝ}
    (hR : (K ∩ Set.Ici x).Nonempty) : rightEnd K x ∈ K ∧ x ≤ rightEnd K x := by
  have h_bdd : BddBelow (K ∩ Set.Ici x) := ⟨x, fun _ hz => hz.2⟩
  have h_closed : IsClosed (K ∩ Set.Ici x) := hK.inter isClosed_Ici
  have hmem := h_closed.csInf_mem hR h_bdd
  exact ⟨hmem.1, hmem.2⟩

private lemma leftEnd_lt {K : Set ℝ} (hK : IsClosed K) {x : ℝ} (hx : x ∉ K)
    (hL : (K ∩ Set.Iic x).Nonempty) : leftEnd K x < x := by
  obtain ⟨hm, hle⟩ := leftEnd_mem hK hL
  exact lt_of_le_of_ne hle fun h => hx (h ▸ hm)

private lemma lt_rightEnd {K : Set ℝ} (hK : IsClosed K) {x : ℝ} (hx : x ∉ K)
    (hR : (K ∩ Set.Ici x).Nonempty) : x < rightEnd K x := by
  obtain ⟨hm, hle⟩ := rightEnd_mem hK hR
  exact lt_of_le_of_ne hle fun h => hx (h.symm ▸ hm)

private lemma Ioo_subset_compl {K : Set ℝ} (_hK : IsClosed K) {x : ℝ} (_hx : x ∉ K)
    (_hL : (K ∩ Set.Iic x).Nonempty) (_hR : (K ∩ Set.Ici x).Nonempty) :
    Set.Ioo (leftEnd K x) (rightEnd K x) ⊆ Kᶜ := by
  intro z hz hzK
  rcases le_or_gt z x with hzx | hxz
  · have h_le : z ≤ leftEnd K x := le_csSup ⟨x, fun _ hw => hw.2⟩ ⟨hzK, hzx⟩
    linarith [hz.1]
  · have h_le : rightEnd K x ≤ z := csInf_le ⟨x, fun _ hw => hw.2⟩ ⟨hzK, hxz.le⟩
    linarith [hz.2]

private lemma Iio_subset_compl {K : Set ℝ} {x : ℝ}
    (hL_empty : ¬ (K ∩ Set.Iic x).Nonempty) (_hR : (K ∩ Set.Ici x).Nonempty) :
    Set.Iio (rightEnd K x) ⊆ Kᶜ := by
  intro z hz hzK
  rcases le_or_gt z x with hzx | hxz
  · exact hL_empty ⟨z, hzK, hzx⟩
  · have h_le : rightEnd K x ≤ z := csInf_le ⟨x, fun _ hw => hw.2⟩ ⟨hzK, hxz.le⟩
    linarith [Set.mem_Iio.1 hz]

private lemma Ioi_subset_compl {K : Set ℝ} {x : ℝ}
    (_hL : (K ∩ Set.Iic x).Nonempty) (hR_empty : ¬ (K ∩ Set.Ici x).Nonempty) :
    Set.Ioi (leftEnd K x) ⊆ Kᶜ := by
  intro z hz hzK
  rcases le_or_gt z x with hzx | hxz
  · have h_le : z ≤ leftEnd K x := le_csSup ⟨x, fun _ hw => hw.2⟩ ⟨hzK, hzx⟩
    linarith [Set.mem_Ioi.1 hz]
  · exact hR_empty ⟨z, hzK, hxz.le⟩

private lemma leftEnd_const_on_Ioo {K : Set ℝ} (hK : IsClosed K) {x z : ℝ} (hx : x ∉ K)
    (hL : (K ∩ Set.Iic x).Nonempty) (hR : (K ∩ Set.Ici x).Nonempty)
    (hz : z ∈ Set.Ioo (leftEnd K x) (rightEnd K x)) :
    (K ∩ Set.Iic z).Nonempty ∧ leftEnd K z = leftEnd K x ∧
    (K ∩ Set.Ici z).Nonempty ∧ rightEnd K z = rightEnd K x := by
  obtain ⟨haK, _⟩ := leftEnd_mem hK hL
  obtain ⟨hbK, _⟩ := rightEnd_mem hK hR
  have hLz : (K ∩ Set.Iic z).Nonempty := ⟨leftEnd K x, haK, hz.1.le⟩
  have hRz : (K ∩ Set.Ici z).Nonempty := ⟨rightEnd K x, hbK, hz.2.le⟩
  have h_sub := Ioo_subset_compl hK hx hL hR
  have h_eq_L : K ∩ Set.Iic z = K ∩ Set.Iic x := by
    ext w; constructor
    · rintro ⟨hwK, hwz⟩
      refine ⟨hwK, ?_⟩
      by_contra hwx
      replace hwx := not_le.1 hwx
      have hwb : w < rightEnd K x := lt_of_le_of_lt hwz hz.2
      have hwa : leftEnd K x < w := lt_of_le_of_lt (leftEnd_mem hK hL).2 hwx
      exact h_sub ⟨hwa, hwb⟩ hwK
    · rintro ⟨hwK, hwx⟩
      have h_le : w ≤ leftEnd K x := le_csSup ⟨x, fun _ hu => hu.2⟩ ⟨hwK, hwx⟩
      exact ⟨hwK, le_trans h_le hz.1.le⟩
  have h_eq_R : K ∩ Set.Ici z = K ∩ Set.Ici x := by
    ext w; constructor
    · rintro ⟨hwK, hwz⟩
      refine ⟨hwK, ?_⟩
      by_contra hwx
      replace hwx := not_le.1 hwx
      have hwa : leftEnd K x < w := lt_of_lt_of_le hz.1 hwz
      have hwb : w < rightEnd K x := lt_of_lt_of_le hwx (rightEnd_mem hK hR).2
      exact h_sub ⟨hwa, hwb⟩ hwK
    · rintro ⟨hwK, hwx⟩
      refine ⟨hwK, ?_⟩
      have h_le : rightEnd K x ≤ w := csInf_le ⟨x, fun _ hu => hu.2⟩ ⟨hwK, hwx⟩
      exact le_trans hz.2.le h_le
  exact ⟨hLz, by simp [leftEnd, h_eq_L], hRz, by simp [rightEnd, h_eq_R]⟩

/-- Cubic Hermite extension on a bounded component `(a, b)` of `Kᶜ`. -/
private noncomputable def hermiteVal (f f' : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  let h := b - a
  let t := (x - a) / h
  f a + f' a * (x - a) +
    (f b - f a - f' a * h) * (t ^ 2 * (3 - 2 * t)) +
    h * (f' b - f' a) * (t ^ 2 * (t - 1))

/-- Derivative of the cubic Hermite extension on `(a, b)`. -/
private noncomputable def hermiteDeriv (f f' : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  let h := b - a
  let t := (x - a) / h
  f' a +
    ((f b - f a - f' a * h) / h) * (6 * t * (1 - t)) +
    (f' b - f' a) * (3 * t ^ 2 - 2 * t)

private lemma hasDerivAt_hermiteVal (f f' : ℝ → ℝ) {a b : ℝ} (hab : a < b) (x : ℝ) :
    HasDerivAt (hermiteVal f f' a b) (hermiteDeriv f f' a b x) x := by
  have hh : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have ht : HasDerivAt (fun z => (z - a) / (b - a)) (1 / (b - a)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).div_const (b - a)
  have h1 : HasDerivAt (fun z => f a + f' a * (z - a)) (f' a) x := by
    have := ((hasDerivAt_id x).sub_const a).const_mul (f' a)
    simpa using this.const_add (f a)
  have h2 : HasDerivAt (fun z => ((z - a) / (b - a)) ^ 2 * (3 - 2 * ((z - a) / (b - a))))
      ((6 * ((x - a) / (b - a)) * (1 - (x - a) / (b - a))) / (b - a)) x := by
    have hsq : HasDerivAt (fun z => ((z - a) / (b - a)) ^ 2)
        (2 * ((x - a) / (b - a)) * (1 / (b - a))) x := by
      simpa only [sq] using (HasDerivAt.fun_mul ht ht).congr_deriv (by ring)
    have hlin : HasDerivAt (fun z => 3 - 2 * ((z - a) / (b - a))) (-2 * (1 / (b - a))) x := by
      simpa using (ht.const_mul 2).const_sub 3
    convert hsq.mul hlin using 1
    field_simp
    ring
  have h3 : HasDerivAt (fun z => ((z - a) / (b - a)) ^ 2 * (((z - a) / (b - a)) - 1))
      ((3 * ((x - a) / (b - a)) ^ 2 - 2 * ((x - a) / (b - a))) / (b - a)) x := by
    have hsq : HasDerivAt (fun z => ((z - a) / (b - a)) ^ 2)
        (2 * ((x - a) / (b - a)) * (1 / (b - a))) x := by
      simpa only [sq] using (HasDerivAt.fun_mul ht ht).congr_deriv (by ring)
    have hlin : HasDerivAt (fun z => (z - a) / (b - a) - 1) (1 / (b - a)) x :=
      ht.sub_const 1
    convert hsq.mul hlin using 1
    field_simp
    ring
  have h2m := h2.const_mul (f b - f a - f' a * (b - a))
  have h3m := h3.const_mul ((b - a) * (f' b - f' a))
  convert (h1.add h2m).add h3m using 1
  · ext z; simp only [Pi.add_apply]; unfold hermiteVal; field_simp
  · unfold hermiteDeriv; field_simp

/-- The explicit 1D `C^1` Whitney extension `F` of `(f, f')` from a closed set `K`. -/
private noncomputable def whitneyFun (K : Set ℝ) (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  letI : Decidable (x ∈ K) := Classical.propDecidable _
  if _hx : x ∈ K then f x
  else
    letI : Decidable ((K ∩ Set.Iic x).Nonempty) := Classical.propDecidable _
    letI : Decidable ((K ∩ Set.Ici x).Nonempty) := Classical.propDecidable _
    if _hL : (K ∩ Set.Iic x).Nonempty then
      if _hR : (K ∩ Set.Ici x).Nonempty then
        hermiteVal f f' (leftEnd K x) (rightEnd K x) x
      else
        f (leftEnd K x) + f' (leftEnd K x) * (x - leftEnd K x)
    else
      if _hR : (K ∩ Set.Ici x).Nonempty then
        f (rightEnd K x) + f' (rightEnd K x) * (x - rightEnd K x)
      else 0

/-- The explicit derivative `F'` of the 1D `C^1` Whitney extension. -/
private noncomputable def whitneyDeriv (K : Set ℝ) (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  letI : Decidable (x ∈ K) := Classical.propDecidable _
  if _hx : x ∈ K then f' x
  else
    letI : Decidable ((K ∩ Set.Iic x).Nonempty) := Classical.propDecidable _
    letI : Decidable ((K ∩ Set.Ici x).Nonempty) := Classical.propDecidable _
    if _hL : (K ∩ Set.Iic x).Nonempty then
      if _hR : (K ∩ Set.Ici x).Nonempty then
        hermiteDeriv f f' (leftEnd K x) (rightEnd K x) x
      else f' (leftEnd K x)
    else
      if _hR : (K ∩ Set.Ici x).Nonempty then
        f' (rightEnd K x)
      else 0

private lemma hermiteDeriv_sub_left_le (f f' : ℝ → ℝ) {a b x : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    |hermiteDeriv f f' a b x - f' a| ≤
      2 * (|f b - f a - f' a * (b - a)| / (b - a)) + |f' b - f' a| := by
  unfold hermiteDeriv
  set h := b - a
  set t := (x - a) / h
  have hh_pos : 0 < h := sub_pos.2 hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hax) hh_pos.le
  have ht1 : t ≤ 1 := (div_le_one hh_pos).2 (sub_le_sub_right hxb a)
  have h_poly1 : |6 * t * (1 - t)| ≤ 2 := by
    have h_nn : 0 ≤ 6 * t * (1 - t) := mul_nonneg (mul_nonneg (by norm_num) ht0) (sub_nonneg.2 ht1)
    rw [abs_of_nonneg h_nn]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have h_poly2 : |3 * t ^ 2 - 2 * t| ≤ 1 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (t - 1 / 3)]
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]
  calc |f' a + ((f b - f a - f' a * h) / h) * (6 * t * (1 - t)) +
          (f' b - f' a) * (3 * t ^ 2 - 2 * t) - f' a|
      = |((f b - f a - f' a * h) / h) * (6 * t * (1 - t)) +
          (f' b - f' a) * (3 * t ^ 2 - 2 * t)| := by ring_nf
    _ ≤ |((f b - f a - f' a * h) / h) * (6 * t * (1 - t))| +
          |(f' b - f' a) * (3 * t ^ 2 - 2 * t)| := abs_add_le _ _
    _ = (|f b - f a - f' a * h| / h) * |6 * t * (1 - t)| +
          |f' b - f' a| * |3 * t ^ 2 - 2 * t| := by
        simp only [abs_mul, abs_div, abs_of_pos hh_pos]
    _ ≤ (|f b - f a - f' a * h| / h) * 2 + |f' b - f' a| * 1 := by
        gcongr
    _ = 2 * (|f b - f a - f' a * h| / h) + |f' b - f' a| := by ring

private lemma hermiteDeriv_sub_right_le (f f' : ℝ → ℝ) {a b x : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    |hermiteDeriv f f' a b x - f' b| ≤
      2 * (|f b - f a - f' a * (b - a)| / (b - a)) + 2 * |f' b - f' a| := by
  unfold hermiteDeriv
  set h := b - a
  set t := (x - a) / h
  have hh_pos : 0 < h := sub_pos.2 hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hax) hh_pos.le
  have ht1 : t ≤ 1 := (div_le_one hh_pos).2 (sub_le_sub_right hxb a)
  have h_poly1 : |6 * t * (1 - t)| ≤ 2 := by
    have h_nn : 0 ≤ 6 * t * (1 - t) := mul_nonneg (mul_nonneg (by norm_num) ht0) (sub_nonneg.2 ht1)
    rw [abs_of_nonneg h_nn]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have h_poly2 : |3 * t ^ 2 - 2 * t - 1| ≤ 2 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (t - 1 / 3)]
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]
  calc |f' a + ((f b - f a - f' a * h) / h) * (6 * t * (1 - t)) +
          (f' b - f' a) * (3 * t ^ 2 - 2 * t) - f' b|
      = |((f b - f a - f' a * h) / h) * (6 * t * (1 - t)) +
          (f' b - f' a) * (3 * t ^ 2 - 2 * t - 1)| := by ring_nf
    _ ≤ |((f b - f a - f' a * h) / h) * (6 * t * (1 - t))| +
          |(f' b - f' a) * (3 * t ^ 2 - 2 * t - 1)| := abs_add_le _ _
    _ = (|f b - f a - f' a * h| / h) * |6 * t * (1 - t)| +
          |f' b - f' a| * |3 * t ^ 2 - 2 * t - 1| := by
        simp only [abs_mul, abs_div, abs_of_pos hh_pos]
    _ ≤ (|f b - f a - f' a * h| / h) * 2 + |f' b - f' a| * 2 := by
        gcongr
    _ = 2 * (|f b - f a - f' a * h| / h) + 2 * |f' b - f' a| := by ring

private lemma whitneyDeriv_continuousAt_compl {K : Set ℝ} (hK : IsClosed K) (f f' : ℝ → ℝ)
    {x : ℝ} (hx : x ∉ K) : ContinuousAt (whitneyDeriv K f f') x := by
  classical
  by_cases hL : (K ∩ Set.Iic x).Nonempty
  · by_cases hR : (K ∩ Set.Ici x).Nonempty
    · have ha_lt : leftEnd K x < x := leftEnd_lt hK hx hL
      have hb_gt : x < rightEnd K x := lt_rightEnd hK hx hR
      have h_sub := Ioo_subset_compl hK hx hL hR
      have h_ev : whitneyDeriv K f f' =ᶠ[𝓝 x] hermiteDeriv f f' (leftEnd K x) (rightEnd K x) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ha_lt, hb_gt⟩] with z hz
        have hz_not : z ∉ K := h_sub hz
        obtain ⟨hLz, hLeq, hRz, hReq⟩ := leftEnd_const_on_Ioo hK hx hL hR hz
        simp [whitneyDeriv, hz_not, hLz, hRz, hLeq, hReq]
      refine ContinuousAt.congr ?_ h_ev.symm
      unfold hermiteDeriv
      fun_prop (disch := exact sub_ne_zero.2 (lt_trans ha_lt hb_gt).ne')
    · have ha_lt : leftEnd K x < x := leftEnd_lt hK hx hL
      have h_sub := Ioi_subset_compl hL hR
      have h_ev : whitneyDeriv K f f' =ᶠ[𝓝 x] fun _ => f' (leftEnd K x) := by
        filter_upwards [isOpen_Ioi.mem_nhds ha_lt] with z hz
        have hz_not : z ∉ K := h_sub hz
        have hz_gt : leftEnd K x < z := Set.mem_Ioi.1 hz
        have hLz : (K ∩ Set.Iic z).Nonempty := ⟨leftEnd K x, (leftEnd_mem hK hL).1, hz_gt.le⟩
        have hRz : ¬ (K ∩ Set.Ici z).Nonempty := by
          rintro ⟨w, hwK, hwz⟩
          have hw_ge : z ≤ w := Set.mem_Ici.1 hwz
          rcases le_or_gt w x with hwx | hxw
          · have h_le : w ≤ leftEnd K x := le_csSup ⟨x, fun _ hu => hu.2⟩ ⟨hwK, hwx⟩
            linarith
          · exact hR ⟨w, hwK, hxw.le⟩
        have h_eq_L : K ∩ Set.Iic z = K ∩ Set.Iic x := by
          ext w; constructor
          · rintro ⟨hwK, hwz⟩; refine ⟨hwK, ?_⟩
            by_contra hwx; replace hwx := not_le.1 hwx
            exact hR ⟨w, hwK, hwx.le⟩
          · rintro ⟨hwK, hwx⟩
            have h_le : w ≤ leftEnd K x := le_csSup ⟨x, fun _ hu => hu.2⟩ ⟨hwK, hwx⟩
            exact ⟨hwK, le_trans h_le hz_gt.le⟩
        simp [whitneyDeriv, hz_not, hLz, hRz]
        simp [leftEnd, h_eq_L]
      exact continuousAt_const.congr h_ev.symm
  · by_cases hR : (K ∩ Set.Ici x).Nonempty
    · have hb_gt : x < rightEnd K x := lt_rightEnd hK hx hR
      have h_sub := Iio_subset_compl hL hR
      have h_ev : whitneyDeriv K f f' =ᶠ[𝓝 x] fun _ => f' (rightEnd K x) := by
        filter_upwards [isOpen_Iio.mem_nhds hb_gt] with z hz
        have hz_not : z ∉ K := h_sub hz
        have hz_lt : z < rightEnd K x := Set.mem_Iio.1 hz
        have hRz : (K ∩ Set.Ici z).Nonempty := ⟨rightEnd K x, (rightEnd_mem hK hR).1, hz_lt.le⟩
        have hLz : ¬ (K ∩ Set.Iic z).Nonempty := by
          rintro ⟨w, hwK, hwz⟩
          have hw_le : w ≤ z := Set.mem_Iic.1 hwz
          rcases le_or_gt w x with hwx | hxw
          · exact hL ⟨w, hwK, hwx⟩
          · have h_le : rightEnd K x ≤ w := csInf_le ⟨x, fun _ hu => hu.2⟩ ⟨hwK, hxw.le⟩
            linarith
        have h_eq_R : K ∩ Set.Ici z = K ∩ Set.Ici x := by
          ext w; constructor
          · rintro ⟨hwK, hwz⟩; refine ⟨hwK, ?_⟩
            by_contra hwx; replace hwx := not_le.1 hwx
            exact hL ⟨w, hwK, hwx.le⟩
          · rintro ⟨hwK, hwx⟩
            have h_le : rightEnd K x ≤ w := csInf_le ⟨x, fun _ hu => hu.2⟩ ⟨hwK, hwx⟩
            exact ⟨hwK, le_trans hz_lt.le h_le⟩
        simp [whitneyDeriv, hz_not, hLz, hRz]
        simp [rightEnd, h_eq_R]
      exact continuousAt_const.congr h_ev.symm
    · have hK_empty : K = ∅ := by
        ext w; constructor
        · intro hw
          rcases le_or_gt w x with hwx | hxw
          · exact False.elim (hL ⟨w, hw, hwx⟩)
          · exact False.elim (hR ⟨w, hw, hxw.le⟩)
        · exact False.elim
      subst hK_empty
      have h_ev : whitneyDeriv ∅ f f' =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards with z
        simp [whitneyDeriv]
      exact continuousAt_const.congr h_ev.symm

private lemma hasDerivAt_whitneyFun_compl {K : Set ℝ} (hK : IsClosed K) (f f' : ℝ → ℝ)
    {x : ℝ} (hx : x ∉ K) : HasDerivAt (whitneyFun K f f') (whitneyDeriv K f f' x) x := by
  classical
  by_cases hL : (K ∩ Set.Iic x).Nonempty
  · by_cases hR : (K ∩ Set.Ici x).Nonempty
    · have ha_lt : leftEnd K x < x := leftEnd_lt hK hx hL
      have hb_gt : x < rightEnd K x := lt_rightEnd hK hx hR
      have h_sub := Ioo_subset_compl hK hx hL hR
      have h_ev : whitneyFun K f f' =ᶠ[𝓝 x] hermiteVal f f' (leftEnd K x) (rightEnd K x) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ha_lt, hb_gt⟩] with z hz
        have hz_not : z ∉ K := h_sub hz
        obtain ⟨hLz, hLeq, hRz, hReq⟩ := leftEnd_const_on_Ioo hK hx hL hR hz
        simp [whitneyFun, hz_not, hLz, hRz, hLeq, hReq]
      have h_eq_d : whitneyDeriv K f f' x = hermiteDeriv f f' (leftEnd K x) (rightEnd K x) x := by
        simp [whitneyDeriv, hx, hL, hR]
      rw [h_eq_d]
      exact (hasDerivAt_hermiteVal f f' (lt_trans ha_lt hb_gt) x).congr_of_eventuallyEq h_ev
    · have ha_lt : leftEnd K x < x := leftEnd_lt hK hx hL
      have h_sub := Ioi_subset_compl hL hR
      have h_ev : whitneyFun K f f' =ᶠ[𝓝 x]
          fun z => f (leftEnd K x) + f' (leftEnd K x) * (z - leftEnd K x) := by
        filter_upwards [isOpen_Ioi.mem_nhds ha_lt] with z hz
        have hz_not : z ∉ K := h_sub hz
        have hz_gt : leftEnd K x < z := Set.mem_Ioi.1 hz
        have hLz : (K ∩ Set.Iic z).Nonempty := ⟨leftEnd K x, (leftEnd_mem hK hL).1, hz_gt.le⟩
        have hRz : ¬ (K ∩ Set.Ici z).Nonempty := by
          rintro ⟨w, hwK, hwz⟩
          have hw_ge : z ≤ w := Set.mem_Ici.1 hwz
          rcases le_or_gt w x with hwx | hxw
          · have h_le : w ≤ leftEnd K x := le_csSup ⟨x, fun _ hu => hu.2⟩ ⟨hwK, hwx⟩
            linarith
          · exact hR ⟨w, hwK, hxw.le⟩
        have h_eq_L : K ∩ Set.Iic z = K ∩ Set.Iic x := by
          ext w; constructor
          · rintro ⟨hwK, hwz⟩; refine ⟨hwK, ?_⟩
            by_contra hwx; replace hwx := not_le.1 hwx
            exact hR ⟨w, hwK, hwx.le⟩
          · rintro ⟨hwK, hwx⟩
            have h_le : w ≤ leftEnd K x := le_csSup ⟨x, fun _ hu => hu.2⟩ ⟨hwK, hwx⟩
            exact ⟨hwK, le_trans h_le hz_gt.le⟩
        simp [whitneyFun, hz_not, hLz, hRz]
        simp [leftEnd, h_eq_L]
      have h_eq_d : whitneyDeriv K f f' x = f' (leftEnd K x) := by
        simp [whitneyDeriv, hx, hL, hR]
      rw [h_eq_d]
      have hd : HasDerivAt (fun z => f (leftEnd K x) + f' (leftEnd K x) * (z - leftEnd K x))
          (f' (leftEnd K x)) x := by
        simpa using (((hasDerivAt_id x).sub_const (leftEnd K x)).const_mul (f' (leftEnd K x))).const_add
          (f (leftEnd K x))
      exact hd.congr_of_eventuallyEq h_ev
  · by_cases hR : (K ∩ Set.Ici x).Nonempty
    · have hb_gt : x < rightEnd K x := lt_rightEnd hK hx hR
      have h_sub := Iio_subset_compl hL hR
      have h_ev : whitneyFun K f f' =ᶠ[𝓝 x]
          fun z => f (rightEnd K x) + f' (rightEnd K x) * (z - rightEnd K x) := by
        filter_upwards [isOpen_Iio.mem_nhds hb_gt] with z hz
        have hz_not : z ∉ K := h_sub hz
        have hz_lt : z < rightEnd K x := Set.mem_Iio.1 hz
        have hRz : (K ∩ Set.Ici z).Nonempty := ⟨rightEnd K x, (rightEnd_mem hK hR).1, hz_lt.le⟩
        have hLz : ¬ (K ∩ Set.Iic z).Nonempty := by
          rintro ⟨w, hwK, hwz⟩
          have hw_le : w ≤ z := Set.mem_Iic.1 hwz
          rcases le_or_gt w x with hwx | hxw
          · exact hL ⟨w, hwK, hwx⟩
          · have h_le : rightEnd K x ≤ w := csInf_le ⟨x, fun _ hu => hu.2⟩ ⟨hwK, hxw.le⟩
            linarith
        have h_eq_R : K ∩ Set.Ici z = K ∩ Set.Ici x := by
          ext w; constructor
          · rintro ⟨hwK, hwz⟩; refine ⟨hwK, ?_⟩
            by_contra hwx; replace hwx := not_le.1 hwx
            exact hL ⟨w, hwK, hwx.le⟩
          · rintro ⟨hwK, hwx⟩
            have h_le : rightEnd K x ≤ w := csInf_le ⟨x, fun _ hu => hu.2⟩ ⟨hwK, hwx⟩
            exact ⟨hwK, le_trans hz_lt.le h_le⟩
        simp [whitneyFun, hz_not, hLz, hRz]
        simp [rightEnd, h_eq_R]
      have h_eq_d : whitneyDeriv K f f' x = f' (rightEnd K x) := by
        simp [whitneyDeriv, hx, hL, hR]
      rw [h_eq_d]
      have hd : HasDerivAt (fun z => f (rightEnd K x) + f' (rightEnd K x) * (z - rightEnd K x))
          (f' (rightEnd K x)) x := by
        simpa using (((hasDerivAt_id x).sub_const (rightEnd K x)).const_mul (f' (rightEnd K x))).const_add
          (f (rightEnd K x))
      exact hd.congr_of_eventuallyEq h_ev
    · have hK_empty : K = ∅ := by
        ext w; constructor
        · intro hw
          rcases le_or_gt w x with hwx | hxw
          · exact False.elim (hL ⟨w, hw, hwx⟩)
          · exact False.elim (hR ⟨w, hw, hxw.le⟩)
        · exact False.elim
      subst hK_empty
      have h_ev : whitneyFun ∅ f f' =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards with z; simp [whitneyFun]
      have h_eq_d : whitneyDeriv ∅ f f' x = 0 := by simp [whitneyDeriv]
      rw [h_eq_d]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev

private lemma whitneyDeriv_continuousAt_mem {K : Set ℝ} (hK : IsClosed K)
    {f f' : ℝ → ℝ} (hdata : HasWhitneyC1Data K f f') {x : ℝ} (hx : x ∈ K) :
    ContinuousAt (whitneyDeriv K f f') x := by
  classical
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hx_deriv : whitneyDeriv K f f' x = f' x := by simp [whitneyDeriv, hx]
  rw [hx_deriv]
  -- Compact neighborhood C of x in K: C = K ∩ [x - 1, x + 1]
  let C : Set ℝ := K ∩ Set.Icc (x - 1) (x + 1)
  have hC_comp : IsCompact C := (isCompact_Icc.inter_left hK)
  have hC_sub : C ⊆ K := Set.inter_subset_left
  -- Uniform Taylor remainder on C with tolerance ε / 8
  rcases hdata.2.2 C hC_sub hC_comp (ε / 8) (by positivity) with ⟨δ₁, hδ₁_pos, hδ₁⟩
  -- Continuity of f' on K at x with tolerance ε / 8
  have h_cont_f' := Metric.continuousOn_iff.1 hdata.2.1 x hx (ε / 8) (by positivity)
  rcases h_cont_f' with ⟨δ₂, hδ₂_pos, hδ₂⟩
  -- Uniform continuity of f' on C with tolerance ε / 8
  have h_uc_f' : UniformContinuousOn f' C :=
    hC_comp.uniformContinuousOn_of_continuous (hdata.2.1.mono hC_sub)
  rcases Metric.uniformContinuousOn_iff.1 h_uc_f' (ε / 8) (by positivity) with ⟨δ₃, hδ₃_pos, hδ₃⟩
  let r : ℝ := min (min δ₁ δ₂) (min (δ₃ / 2) (1 / 2))
  have hr_pos : 0 < r := by positivity
  have hr_half : r ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr_δ₁ : r ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_δ₂ : r ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_δ₃ : r < δ₃ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₃_pos)
  have h_gap_right : ∃ δ_R > 0, ∀ y, x < y → y < x + δ_R → y ∉ K →
      (K ∩ Set.Iic y).Nonempty → (K ∩ Set.Ici y).Nonempty →
      x + r < rightEnd K y →
      |hermiteDeriv f f' (leftEnd K y) (rightEnd K y) y - f' x| < ε := by
    by_cases h_ex : ∃ y₀, x < y₀ ∧ y₀ < x + r / 2 ∧ y₀ ∉ K ∧
        (K ∩ Set.Iic y₀).Nonempty ∧ (K ∩ Set.Ici y₀).Nonempty ∧ x + r < rightEnd K y₀
    · rcases h_ex with ⟨y₀, hy₀_gt, hy₀_lt, hy₀_not, hL₀, hR₀, hb₀_gt⟩
      set a₀ := leftEnd K y₀
      set b₀ := rightEnd K y₀
      have ha₀_ge : x ≤ a₀ := le_csSup ⟨y₀, fun _ hw => hw.2⟩ ⟨hx, hy₀_gt.le⟩
      have ha₀_lt : a₀ < y₀ := leftEnd_lt hK hy₀_not hL₀
      by_cases hxa : x < a₀
      · refine ⟨min (a₀ - x) (r / 2), lt_min (sub_pos.2 hxa) (half_pos hr_pos),
          fun y hy_gt hy_lt hy_not hLy hRy hb_gt => ?_⟩
        have h_le : rightEnd K y ≤ a₀ := csInf_le ⟨y, fun _ hw => hw.2⟩
          ⟨(leftEnd_mem hK hL₀).1, hy_lt.le.trans (by linarith [min_le_left (a₀ - x) (r / 2)])⟩
        linarith [ha₀_lt, hy₀_lt]
      · have ha₀_eq : a₀ = x := le_antisymm (not_lt.1 hxa) ha₀_ge
        have hh₀_pos : 0 < b₀ - x := by linarith
        have h_cont_h : ContinuousAt (hermiteDeriv f f' x b₀) x := by
          unfold hermiteDeriv
          fun_prop (disch := exact hh₀_pos.ne')
        have h_val_x : hermiteDeriv f f' x b₀ x = f' x := by
          unfold hermiteDeriv; simp
        rcases Metric.continuousAt_iff.1 h_cont_h ε hε with ⟨δ₀, hδ₀_pos, hδ₀⟩
        rw [h_val_x] at hδ₀
        refine ⟨min δ₀ (r / 2), lt_min hδ₀_pos (half_pos hr_pos),
          fun y hy_gt hy_lt hy_not hLy hRy _ => ?_⟩
        have hy_mem : y ∈ Set.Ioo a₀ b₀ := ⟨ha₀_eq ▸ hy_gt, by linarith [min_le_right δ₀ (r / 2)]⟩
        obtain ⟨_, hLeq, _, hReq⟩ := leftEnd_const_on_Ioo hK hy₀_not hL₀ hR₀ hy_mem
        rw [hLeq, hReq, show leftEnd K y₀ = x from ha₀_eq]
        refine hδ₀ ?_
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy_gt)]
        linarith [min_le_left δ₀ (r / 2)]
    · refine ⟨r / 2, half_pos hr_pos, fun y hy_gt hy_lt hy_not hLy hRy hb_gt => ?_⟩
      exact absurd ⟨y, hy_gt, hy_lt, hy_not, hLy, hRy, hb_gt⟩ h_ex
  have h_gap_left : ∃ δ_L > 0, ∀ y, x - δ_L < y → y < x → y ∉ K →
      (K ∩ Set.Iic y).Nonempty → (K ∩ Set.Ici y).Nonempty →
      leftEnd K y < x - r →
      |hermiteDeriv f f' (leftEnd K y) (rightEnd K y) y - f' x| < ε := by
    by_cases h_ex : ∃ y₀, x - r / 2 < y₀ ∧ y₀ < x ∧ y₀ ∉ K ∧
        (K ∩ Set.Iic y₀).Nonempty ∧ (K ∩ Set.Ici y₀).Nonempty ∧ leftEnd K y₀ < x - r
    · rcases h_ex with ⟨y₀, hy₀_gt, hy₀_lt, hy₀_not, hL₀, hR₀, ha₀_lt⟩
      set a₀ := leftEnd K y₀
      set b₀ := rightEnd K y₀
      have hb₀_le : b₀ ≤ x := csInf_le ⟨y₀, fun _ hw => hw.2⟩ ⟨hx, hy₀_lt.le⟩
      have hb₀_gt : y₀ < b₀ := lt_rightEnd hK hy₀_not hR₀
      by_cases hbx : b₀ < x
      · refine ⟨min (x - b₀) (r / 2), lt_min (sub_pos.2 hbx) (half_pos hr_pos),
          fun y hy_gt hy_lt hy_not hLy hRy ha_lt => ?_⟩
        have h_le : b₀ ≤ leftEnd K y := le_csSup ⟨y, fun _ hw => hw.2⟩
          ⟨(rightEnd_mem hK hR₀).1, Set.mem_Iic.2 (by have := min_le_left (x - b₀) (r / 2); linarith)⟩
        linarith [hb₀_gt, hy₀_gt, hr_pos]
      · have hb₀_eq : b₀ = x := le_antisymm hb₀_le (not_lt.1 hbx)
        have hh₀_pos : 0 < x - a₀ := by linarith
        have h_cont_h : ContinuousAt (hermiteDeriv f f' a₀ x) x := by
          unfold hermiteDeriv
          fun_prop (disch := exact hh₀_pos.ne')
        have h_val_x : hermiteDeriv f f' a₀ x x = f' x := by
          unfold hermiteDeriv
          simp [hh₀_pos.ne']
          ring
        rcases Metric.continuousAt_iff.1 h_cont_h ε hε with ⟨δ₀, hδ₀_pos, hδ₀⟩
        rw [h_val_x] at hδ₀
        refine ⟨min δ₀ (r / 2), lt_min hδ₀_pos (half_pos hr_pos),
          fun y hy_gt hy_lt hy_not hLy hRy _ => ?_⟩
        have hy_mem : y ∈ Set.Ioo a₀ b₀ := ⟨by linarith [min_le_right δ₀ (r / 2)], hb₀_eq ▸ hy_lt⟩
        obtain ⟨_, hLeq, _, hReq⟩ := leftEnd_const_on_Ioo hK hy₀_not hL₀ hR₀ hy_mem
        rw [hLeq, hReq, show rightEnd K y₀ = x from hb₀_eq]
        refine hδ₀ ?_
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy_lt)]
        linarith [min_le_left δ₀ (r / 2)]
    · refine ⟨r / 2, half_pos hr_pos, fun y hy_gt hy_lt hy_not hLy hRy ha_lt => ?_⟩
      exact absurd ⟨y, hy_gt, hy_lt, hy_not, hLy, hRy, ha_lt⟩ h_ex
  rcases h_gap_right with ⟨δ_R, hδ_R_pos, h_right⟩
  rcases h_gap_left with ⟨δ_L, hδ_L_pos, h_left⟩
  refine ⟨min (r / 2) (min δ_R δ_L), by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy
  have hy_r2 : |y - x| < r / 2 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_δR : |y - x| < δ_R := lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _))
  have hy_δL : |y - x| < δ_L := lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _))
  by_cases hyK : y ∈ K
  · simp only [whitneyDeriv, hyK, ↓reduceDIte]
    have hy_δ₂ : dist y x < δ₂ := by
      rw [Real.dist_eq]; linarith
    exact (hδ₂ y hyK hy_δ₂).trans (by linarith)
  · rcases lt_or_gt_of_ne (show y ≠ x from fun h => hyK (h ▸ hx)) with hyx | hxy
    · -- y < x
      have hRy : (K ∩ Set.Ici y).Nonempty := ⟨x, hx, hyx.le⟩
      by_cases hLy : (K ∩ Set.Iic y).Nonempty
      · simp only [whitneyDeriv, hyK, hLy, hRy, ↓reduceDIte]
        set a := leftEnd K y
        set b := rightEnd K y
        have ha_mem : a ∈ K := (leftEnd_mem hK hLy).1
        have hb_mem : b ∈ K := (rightEnd_mem hK hRy).1
        have ha_lt : a < y := leftEnd_lt hK hyK hLy
        have hb_gt : y < b := lt_rightEnd hK hyK hRy
        have hb_le : b ≤ x := csInf_le ⟨y, fun _ hw => hw.2⟩ ⟨hx, hyx.le⟩
        by_cases ha_far : a < x - r
        · exact h_left y (by linarith [abs_lt.1 hy_δL]) hyx hyK hLy hRy ha_far
        · push Not at ha_far
          have haC : a ∈ C := ⟨ha_mem, by linarith, by linarith⟩
          have hbC : b ∈ C := ⟨hb_mem, by linarith [abs_lt.1 hy_r2], by linarith⟩
          have hba_pos : 0 < b - a := sub_pos.2 (lt_trans ha_lt hb_gt)
          have hba_le : b - a ≤ r := by linarith
          have h_tay : |f b - f a - f' a * (b - a)| ≤ (ε / 8) * (b - a) := by
            have := hδ₁ a haC b hbC (by rw [abs_of_pos hba_pos]; exact le_trans hba_le hr_δ₁)
            rwa [abs_of_pos hba_pos] at this
          have h_tay_div : |f b - f a - f' a * (b - a)| / (b - a) ≤ ε / 8 :=
            (div_le_iff₀ hba_pos).2 h_tay
          have h_fb_fa : |f' b - f' a| < ε / 8 := by
            have hba_δ₃ : dist b a < δ₃ := by
              rw [Real.dist_eq, abs_of_pos hba_pos]
              exact lt_of_le_of_lt hba_le hr_δ₃
            simpa [Real.dist_eq] using hδ₃ b hbC a haC hba_δ₃
          have h_bx_δ₂ : dist b x < δ₂ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hb_le)]
            rw [abs_of_neg (sub_neg.2 hyx)] at hy_r2
            have : r / 2 ≤ δ₂ := le_trans (half_le_self hr_pos.le) hr_δ₂
            linarith
          have h_fb_fx : |f' b - f' x| < ε / 8 := by
            simpa [Real.dist_eq] using hδ₂ b hb_mem h_bx_δ₂
          have h_herm := hermiteDeriv_sub_right_le f f' (lt_trans ha_lt hb_gt) ha_lt.le hb_gt.le
          calc |hermiteDeriv f f' a b y - f' x|
              ≤ |hermiteDeriv f f' a b y - f' b| + |f' b - f' x| := abs_sub_le _ _ _
            _ ≤ (2 * (|f b - f a - f' a * (b - a)| / (b - a)) + 2 * |f' b - f' a|) + |f' b - f' x| := by gcongr
            _ < (2 * (ε / 8) + 2 * (ε / 8)) + ε / 8 := by linarith
            _ < ε := by linarith
      · simp only [whitneyDeriv, hyK, hLy, hRy, ↓reduceDIte]
        set b := rightEnd K y
        have hb_mem : b ∈ K := (rightEnd_mem hK hRy).1
        have hb_gt : y < b := lt_rightEnd hK hyK hRy
        have hb_le : b ≤ x := csInf_le ⟨y, fun _ hw => hw.2⟩ ⟨hx, hyx.le⟩
        have h_bx_δ₂ : dist b x < δ₂ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hb_le)]
          rw [abs_of_neg (sub_neg.2 hyx)] at hy_r2
          have : r / 2 ≤ δ₂ := le_trans (half_le_self hr_pos.le) hr_δ₂
          linarith
        exact (hδ₂ b hb_mem h_bx_δ₂).trans (by linarith)
    · -- x < y
      have hLy : (K ∩ Set.Iic y).Nonempty := ⟨x, hx, hxy.le⟩
      by_cases hRy : (K ∩ Set.Ici y).Nonempty
      · simp only [whitneyDeriv, hyK, hLy, hRy, ↓reduceDIte]
        set a := leftEnd K y
        set b := rightEnd K y
        have ha_mem : a ∈ K := (leftEnd_mem hK hLy).1
        have hb_mem : b ∈ K := (rightEnd_mem hK hRy).1
        have ha_lt : a < y := leftEnd_lt hK hyK hLy
        have hb_gt : y < b := lt_rightEnd hK hyK hRy
        have ha_ge : x ≤ a := le_csSup ⟨y, fun _ hw => hw.2⟩ ⟨hx, hxy.le⟩
        by_cases hb_far : x + r < b
        · exact h_right y hxy (by linarith [abs_lt.1 hy_δR]) hyK hLy hRy hb_far
        · push Not at hb_far
          have haC : a ∈ C := ⟨ha_mem, by linarith, by linarith [abs_lt.1 hy_r2]⟩
          have hbC : b ∈ C := ⟨hb_mem, by linarith, by linarith⟩
          have hba_pos : 0 < b - a := sub_pos.2 (lt_trans ha_lt hb_gt)
          have hba_le : b - a ≤ r := by linarith
          have h_tay : |f b - f a - f' a * (b - a)| ≤ (ε / 8) * (b - a) := by
            have := hδ₁ a haC b hbC (by rw [abs_of_pos hba_pos]; exact le_trans hba_le hr_δ₁)
            rwa [abs_of_pos hba_pos] at this
          have h_tay_div : |f b - f a - f' a * (b - a)| / (b - a) ≤ ε / 8 :=
            (div_le_iff₀ hba_pos).2 h_tay
          have h_fb_fa : |f' b - f' a| < ε / 8 := by
            have hba_δ₃ : dist b a < δ₃ := by
              rw [Real.dist_eq, abs_of_pos hba_pos]
              exact lt_of_le_of_lt hba_le hr_δ₃
            simpa [Real.dist_eq] using hδ₃ b hbC a haC hba_δ₃
          have h_ax_δ₂ : dist a x < δ₂ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ha_ge)]
            rw [abs_of_pos (sub_pos.2 hxy)] at hy_r2
            have : r / 2 ≤ δ₂ := le_trans (half_le_self hr_pos.le) hr_δ₂
            linarith
          have h_fa_fx : |f' a - f' x| < ε / 8 := by
            simpa [Real.dist_eq] using hδ₂ a ha_mem h_ax_δ₂
          have h_herm := hermiteDeriv_sub_left_le f f' (lt_trans ha_lt hb_gt) ha_lt.le hb_gt.le
          calc |hermiteDeriv f f' a b y - f' x|
              ≤ |hermiteDeriv f f' a b y - f' a| + |f' a - f' x| := abs_sub_le _ _ _
            _ ≤ (2 * (|f b - f a - f' a * (b - a)| / (b - a)) + |f' b - f' a|) + |f' a - f' x| := by gcongr
            _ < (2 * (ε / 8) + ε / 8) + ε / 8 := by linarith
            _ < ε := by linarith
      · simp only [whitneyDeriv, hyK, hLy, hRy, ↓reduceDIte]
        set a := leftEnd K y
        have ha_mem : a ∈ K := (leftEnd_mem hK hLy).1
        have ha_lt : a < y := leftEnd_lt hK hyK hLy
        have ha_ge : x ≤ a := le_csSup ⟨y, fun _ hw => hw.2⟩ ⟨hx, hxy.le⟩
        have h_ax_δ₂ : dist a x < δ₂ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ha_ge)]
          rw [abs_of_pos (sub_pos.2 hxy)] at hy_r2
          have : r / 2 ≤ δ₂ := le_trans (half_le_self hr_pos.le) hr_δ₂
          linarith
        exact (hδ₂ a ha_mem h_ax_δ₂).trans (by linarith)

private lemma whitneyDeriv_continuous {K : Set ℝ} (hK : IsClosed K)
    {f f' : ℝ → ℝ} (hdata : HasWhitneyC1Data K f f') :
    Continuous (whitneyDeriv K f f') := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ K
  · exact whitneyDeriv_continuousAt_mem hK hdata hx
  · exact whitneyDeriv_continuousAt_compl hK f f' hx

private lemma whitneyFun_continuousOn_Icc {K : Set ℝ} (_hK : IsClosed K) {f f' : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (ha : a ∈ K) (hb : b ∈ K) (h_sub : Set.Ioo a b ⊆ Kᶜ) :
    ContinuousOn (whitneyFun K f f') (Set.Icc a b) := by
  have h_eq : Set.EqOn (whitneyFun K f f') (hermiteVal f f' a b) (Set.Icc a b) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | haz
    · simp [whitneyFun, ha, hermiteVal, sub_self, zero_div]
    · rcases eq_or_lt_of_le hz.2 with hzb_eq | hzb
      · have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
        rw [hzb_eq]
        simp [whitneyFun, hb, hermiteVal, div_self hba]
        ring
      · have hz_not : z ∉ K := h_sub ⟨haz, hzb⟩
        have hLz : (K ∩ Set.Iic z).Nonempty := ⟨a, ha, haz.le⟩
        have hRz : (K ∩ Set.Ici z).Nonempty := ⟨b, hb, hzb.le⟩
        have ha_eq : leftEnd K z = a := by
          apply le_antisymm
          · refine csSup_le hLz fun w ⟨hwK, hwz⟩ => ?_
            by_contra hwa; replace hwa := not_le.1 hwa
            exact h_sub ⟨hwa, lt_of_le_of_lt hwz hzb⟩ hwK
          · exact le_csSup ⟨z, fun _ hw => hw.2⟩ ⟨ha, haz.le⟩
        have hb_eq : rightEnd K z = b := by
          apply le_antisymm
          · exact csInf_le ⟨z, fun _ hw => hw.2⟩ ⟨hb, hzb.le⟩
          · refine le_csInf hRz fun w ⟨hwK, hwz⟩ => ?_
            by_contra hwb; replace hwb := not_le.1 hwb
            exact h_sub ⟨lt_of_lt_of_le haz hwz, hwb⟩ hwK
        simp [whitneyFun, hz_not, hLz, hRz, ha_eq, hb_eq]
  have h_cont : Continuous (hermiteVal f f' a b) := by
    unfold hermiteVal
    fun_prop (disch := exact sub_ne_zero.2 hab.ne')
  exact h_cont.continuousOn.congr h_eq

private lemma hasDerivAt_whitneyFun_mem {K : Set ℝ} (hK : IsClosed K)
    {f f' : ℝ → ℝ} (hdata : HasWhitneyC1Data K f f') {x : ℝ} (hx : x ∈ K) :
    HasDerivAt (whitneyFun K f f') (whitneyDeriv K f f' x) x := by
  have hx_val : whitneyFun K f f' x = f x := by simp [whitneyFun, hx]
  have hx_deriv : whitneyDeriv K f f' x = f' x := by simp [whitneyDeriv, hx]
  rw [hx_deriv, hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have h_cont := Metric.continuousAt_iff.1 ((whitneyDeriv_continuous hK hdata).continuousAt (x := x)) (ε / 2) (by positivity)
  rcases h_cont with ⟨δ₁, hδ₁_pos, hδ₁⟩
  let C : Set ℝ := K ∩ Set.Icc (x - 1) (x + 1)
  have hC_comp : IsCompact C := isCompact_Icc.inter_left hK
  rcases hdata.2.2 C Set.inter_subset_left hC_comp (ε / 2) (by positivity) with ⟨δ₂, hδ₂_pos, hδ₂⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (min δ₁ δ₂) 1, by positivity, fun h hh => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hh
  set y := x + h
  have hy_sub : y - x = h := by ring
  have hy_abs : |y - x| < min (min δ₁ δ₂) 1 := by rwa [hy_sub]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hx_val, smul_eq_mul]
  change |whitneyFun K f f' y - f x - h * f' x| ≤ ε * |h|
  have h_goal : |whitneyFun K f f' y - f x - f' x * (y - x)| ≤ ε * |y - x| := by
    by_cases hyK : y ∈ K
    · simp only [whitneyFun, hyK, ↓reduceDIte]
      have hxC : x ∈ C := ⟨hx, by linarith, by linarith⟩
      have hyC : y ∈ C := ⟨hyK, by linarith [abs_lt.1 hy_abs, min_le_right (min δ₁ δ₂) (1 : ℝ)],
        by linarith [abs_lt.1 hy_abs, min_le_right (min δ₁ δ₂) (1 : ℝ)]⟩
      have hy_δ₂ : |y - x| ≤ δ₂ :=
        le_trans (le_of_lt hy_abs) (le_trans (min_le_left _ _) (min_le_right _ _))
      exact (hδ₂ x hxC y hyC hy_δ₂).trans (by gcongr; linarith)
    · rcases lt_or_gt_of_ne (show y ≠ x from fun heq => hyK (heq ▸ hx)) with hyx | hxy
      · -- y < x
        have hy_neg : x - y < min (min δ₁ δ₂) 1 := by
          rwa [abs_of_neg (sub_neg.2 hyx), neg_sub] at hy_abs
        have hRy : (K ∩ Set.Ici y).Nonempty := ⟨x, hx, hyx.le⟩
        by_cases hLy : (K ∩ Set.Iic y).Nonempty
        · set a := leftEnd K y
          set b := rightEnd K y
          have hb_mem : b ∈ K := (rightEnd_mem hK hRy).1
          have hb_gt : y < b := lt_rightEnd hK hyK hRy
          have hb_le : b ≤ x := csInf_le ⟨y, fun _ hw => hw.2⟩ ⟨hx, hyx.le⟩
          have ha_lt : a < y := leftEnd_lt hK hyK hLy
          have h_sub := Ioo_subset_compl hK hyK hLy hRy
          have h_cont_on : ContinuousOn (whitneyFun K f f') (Set.Icc a b) :=
            whitneyFun_continuousOn_Icc hK (lt_trans ha_lt hb_gt) (leftEnd_mem hK hLy).1 hb_mem h_sub
          have h_mvt : ∃ c ∈ Set.Ioo y b, whitneyFun K f f' b - whitneyFun K f f' y =
              whitneyDeriv K f f' c * (b - y) := by
            obtain ⟨c, hc, h_eq⟩ := exists_hasDerivAt_eq_slope (whitneyFun K f f') (whitneyDeriv K f f')
              hb_gt (h_cont_on.mono (Set.Icc_subset_Icc ha_lt.le le_rfl))
              fun z hz => hasDerivAt_whitneyFun_compl hK f f' (h_sub ⟨lt_trans ha_lt hz.1, hz.2⟩)
            refine ⟨c, hc, ?_⟩
            rw [h_eq, div_mul_cancel₀ _ (sub_ne_zero.2 hb_gt.ne')]
          rcases h_mvt with ⟨c, hc, h_eq⟩
          have hc_dist : dist c x < δ₁ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.2 (lt_of_lt_of_le hc.2 hb_le))]
            linarith [hc.1, min_le_left (min δ₁ δ₂) (1 : ℝ), min_le_left δ₁ δ₂]
          have hc_deriv : |whitneyDeriv K f f' c - f' x| < ε / 2 := by
            have := hδ₁ hc_dist
            rwa [Real.dist_eq, show whitneyDeriv K f f' x = f' x by simp [whitneyDeriv, hx]] at this
          have hb_val : whitneyFun K f f' b = f b := by simp [whitneyFun, hb_mem]
          have h_yb_fx : |whitneyFun K f f' y - f b - f' x * (y - b)| ≤ (ε / 2) * (b - y) := by
            have h_id : whitneyFun K f f' y - f b - f' x * (y - b) =
                (f' x - whitneyDeriv K f f' c) * (b - y) := by
              rw [← hb_val, show whitneyFun K f f' y - whitneyFun K f f' b =
                -(whitneyFun K f f' b - whitneyFun K f f' y) by ring, h_eq]
              ring
            rw [h_id, abs_mul, abs_sub_comm, abs_of_pos (sub_pos.2 hb_gt)]
            exact mul_le_mul_of_nonneg_right hc_deriv.le (sub_pos.2 hb_gt).le
          have hxC : x ∈ C := ⟨hx, by linarith, by linarith⟩
          have hbC : b ∈ C := ⟨hb_mem, by linarith [min_le_right (min δ₁ δ₂) (1 : ℝ)], by linarith⟩
          have h_bx_δ₂ : |b - x| ≤ δ₂ := by
            rw [abs_of_nonpos (sub_nonpos.2 hb_le)]
            linarith [min_le_left (min δ₁ δ₂) (1 : ℝ), min_le_right δ₁ δ₂]
          have h_tay_b : |f b - f x - f' x * (b - x)| ≤ (ε / 2) * (x - b) := by
            simpa [abs_of_nonpos (sub_nonpos.2 hb_le)] using hδ₂ x hxC b hbC h_bx_δ₂
          have h_split : whitneyFun K f f' y - f x - f' x * (y - x) =
              (whitneyFun K f f' y - f b - f' x * (y - b)) + (f b - f x - f' x * (b - x)) := by ring
          rw [h_split, abs_of_neg (sub_neg.2 hyx)]
          calc |(whitneyFun K f f' y - f b - f' x * (y - b)) + (f b - f x - f' x * (b - x))|
              ≤ |whitneyFun K f f' y - f b - f' x * (y - b)| + |f b - f x - f' x * (b - x)| :=
                abs_add_le _ _
            _ ≤ (ε / 2) * (b - y) + (ε / 2) * (x - b) := add_le_add h_yb_fx h_tay_b
            _ = (ε / 2) * (x - y) := by ring
            _ ≤ ε * (x - y) := by nlinarith [sub_pos.2 hyx]
            _ = ε * -(y - x) := by ring
        · -- unbounded left
          set b := rightEnd K y
          have hb_mem : b ∈ K := (rightEnd_mem hK hRy).1
          have hb_gt : y < b := lt_rightEnd hK hyK hRy
          have hb_le : b ≤ x := csInf_le ⟨y, fun _ hw => hw.2⟩ ⟨hx, hyx.le⟩
          have hy_val : whitneyFun K f f' y = f b + f' b * (y - b) := by
            simp [whitneyFun, hyK, hLy, hRy, b]
          have h_bx_δ₁ : dist b x < δ₁ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hb_le)]
            linarith [min_le_left (min δ₁ δ₂) (1 : ℝ), min_le_left δ₁ δ₂]
          have h_fb_fx : |f' b - f' x| < ε / 2 := by
            have := hδ₁ h_bx_δ₁
            rwa [Real.dist_eq, show whitneyDeriv K f f' b = f' b by simp [whitneyDeriv, hb_mem],
              show whitneyDeriv K f f' x = f' x by simp [whitneyDeriv, hx]] at this
          have hxC : x ∈ C := ⟨hx, by linarith, by linarith⟩
          have hbC : b ∈ C := ⟨hb_mem, by linarith [min_le_right (min δ₁ δ₂) (1 : ℝ)], by linarith⟩
          have h_bx_δ₂ : |b - x| ≤ δ₂ := by
            rw [abs_of_nonpos (sub_nonpos.2 hb_le)]
            linarith [min_le_left (min δ₁ δ₂) (1 : ℝ), min_le_right δ₁ δ₂]
          have h_tay_b : |f b - f x - f' x * (b - x)| ≤ (ε / 2) * (x - b) := by
            simpa [abs_of_nonpos (sub_nonpos.2 hb_le)] using hδ₂ x hxC b hbC h_bx_δ₂
          have h_split : whitneyFun K f f' y - f x - f' x * (y - x) =
              (f' b - f' x) * (y - b) + (f b - f x - f' x * (b - x)) := by
            rw [hy_val]; ring
          rw [h_split, abs_of_neg (sub_neg.2 hyx)]
          calc |(f' b - f' x) * (y - b) + (f b - f x - f' x * (b - x))|
              ≤ |(f' b - f' x) * (y - b)| + |f b - f x - f' x * (b - x)| := abs_add_le _ _
            _ = |f' b - f' x| * (b - y) + |f b - f x - f' x * (b - x)| := by
                rw [abs_mul, abs_of_neg (sub_neg.2 hb_gt)]; ring
            _ ≤ (ε / 2) * (b - y) + (ε / 2) * (x - b) := by gcongr
            _ = (ε / 2) * (x - y) := by ring
            _ ≤ ε * (x - y) := by nlinarith [sub_pos.2 hyx]
            _ = ε * -(y - x) := by ring
      · -- x < y
        have hy_pos : y - x < min (min δ₁ δ₂) 1 := by
          rwa [abs_of_pos (sub_pos.2 hxy)] at hy_abs
        have hLy : (K ∩ Set.Iic y).Nonempty := ⟨x, hx, hxy.le⟩
        by_cases hRy : (K ∩ Set.Ici y).Nonempty
        · set a := leftEnd K y
          set b := rightEnd K y
          have ha_mem : a ∈ K := (leftEnd_mem hK hLy).1
          have ha_lt : a < y := leftEnd_lt hK hyK hLy
          have ha_ge : x ≤ a := le_csSup ⟨y, fun _ hw => hw.2⟩ ⟨hx, hxy.le⟩
          have hb_gt : y < b := lt_rightEnd hK hyK hRy
          have h_sub := Ioo_subset_compl hK hyK hLy hRy
          have h_cont_on : ContinuousOn (whitneyFun K f f') (Set.Icc a b) :=
            whitneyFun_continuousOn_Icc hK (lt_trans ha_lt hb_gt) ha_mem (rightEnd_mem hK hRy).1 h_sub
          have h_mvt : ∃ c ∈ Set.Ioo a y, whitneyFun K f f' y - whitneyFun K f f' a =
              whitneyDeriv K f f' c * (y - a) := by
            obtain ⟨c, hc, h_eq⟩ := exists_hasDerivAt_eq_slope (whitneyFun K f f') (whitneyDeriv K f f')
              ha_lt (h_cont_on.mono (Set.Icc_subset_Icc le_rfl hb_gt.le))
              fun z hz => hasDerivAt_whitneyFun_compl hK f f' (h_sub ⟨hz.1, lt_trans hz.2 hb_gt⟩)
            refine ⟨c, hc, ?_⟩
            rw [h_eq, div_mul_cancel₀ _ (sub_ne_zero.2 ha_lt.ne')]
          rcases h_mvt with ⟨c, hc, h_eq⟩
          have hc_dist : dist c x < δ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_trans ha_ge hc.1.le))]
            linarith [hc.2, min_le_left (min δ₁ δ₂) (1 : ℝ), min_le_left δ₁ δ₂]
          have hc_deriv : |whitneyDeriv K f f' c - f' x| < ε / 2 := by
            have := hδ₁ hc_dist
            rwa [Real.dist_eq, show whitneyDeriv K f f' x = f' x by simp [whitneyDeriv, hx]] at this
          have ha_val : whitneyFun K f f' a = f a := by simp [whitneyFun, ha_mem]
          have h_ya_fx : |whitneyFun K f f' y - f a - f' x * (y - a)| ≤ (ε / 2) * (y - a) := by
            have h_id : whitneyFun K f f' y - f a - f' x * (y - a) =
                (whitneyDeriv K f f' c - f' x) * (y - a) := by
              rw [← ha_val, h_eq]; ring
            rw [h_id, abs_mul, abs_of_pos (sub_pos.2 ha_lt)]
            exact mul_le_mul_of_nonneg_right hc_deriv.le (sub_pos.2 ha_lt).le
          have hxC : x ∈ C := ⟨hx, by linarith, by linarith⟩
          have haC : a ∈ C := ⟨ha_mem, by linarith, by linarith [min_le_right (min δ₁ δ₂) (1 : ℝ)]⟩
          have h_ax_δ₂ : |a - x| ≤ δ₂ := by
            rw [abs_of_nonneg (sub_nonneg.2 ha_ge)]
            linarith [min_le_left (min δ₁ δ₂) (1 : ℝ), min_le_right δ₁ δ₂]
          have h_tay_a : |f a - f x - f' x * (a - x)| ≤ (ε / 2) * (a - x) := by
            simpa [abs_of_nonneg (sub_nonneg.2 ha_ge)] using hδ₂ x hxC a haC h_ax_δ₂
          have h_split : whitneyFun K f f' y - f x - f' x * (y - x) =
              (whitneyFun K f f' y - f a - f' x * (y - a)) + (f a - f x - f' x * (a - x)) := by ring
          rw [h_split, abs_of_pos (sub_pos.2 hxy)]
          calc |(whitneyFun K f f' y - f a - f' x * (y - a)) + (f a - f x - f' x * (a - x))|
              ≤ |whitneyFun K f f' y - f a - f' x * (y - a)| + |f a - f x - f' x * (a - x)| :=
                abs_add_le _ _
            _ ≤ (ε / 2) * (y - a) + (ε / 2) * (a - x) := add_le_add h_ya_fx h_tay_a
            _ = (ε / 2) * (y - x) := by ring
            _ ≤ ε * (y - x) := by nlinarith [sub_pos.2 hxy]
        · -- unbounded right
          set a := leftEnd K y
          have ha_mem : a ∈ K := (leftEnd_mem hK hLy).1
          have ha_lt : a < y := leftEnd_lt hK hyK hLy
          have ha_ge : x ≤ a := le_csSup ⟨y, fun _ hw => hw.2⟩ ⟨hx, hxy.le⟩
          have hy_val : whitneyFun K f f' y = f a + f' a * (y - a) := by
            simp [whitneyFun, hyK, hLy, hRy, a]
          have h_ax_δ₁ : dist a x < δ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ha_ge)]
            linarith [min_le_left (min δ₁ δ₂) (1 : ℝ), min_le_left δ₁ δ₂]
          have h_fa_fx : |f' a - f' x| < ε / 2 := by
            have := hδ₁ h_ax_δ₁
            rwa [Real.dist_eq, show whitneyDeriv K f f' a = f' a by simp [whitneyDeriv, ha_mem],
              show whitneyDeriv K f f' x = f' x by simp [whitneyDeriv, hx]] at this
          have hxC : x ∈ C := ⟨hx, by linarith, by linarith⟩
          have haC : a ∈ C := ⟨ha_mem, by linarith, by linarith [min_le_right (min δ₁ δ₂) (1 : ℝ)]⟩
          have h_ax_δ₂ : |a - x| ≤ δ₂ := by
            rw [abs_of_nonneg (sub_nonneg.2 ha_ge)]
            linarith [min_le_left (min δ₁ δ₂) (1 : ℝ), min_le_right δ₁ δ₂]
          have h_tay_a : |f a - f x - f' x * (a - x)| ≤ (ε / 2) * (a - x) := by
            simpa [abs_of_nonneg (sub_nonneg.2 ha_ge)] using hδ₂ x hxC a haC h_ax_δ₂
          have h_split : whitneyFun K f f' y - f x - f' x * (y - x) =
              (f' a - f' x) * (y - a) + (f a - f x - f' x * (a - x)) := by
            rw [hy_val]; ring
          rw [h_split, abs_of_pos (sub_pos.2 hxy)]
          calc |(f' a - f' x) * (y - a) + (f a - f x - f' x * (a - x))|
              ≤ |(f' a - f' x) * (y - a)| + |f a - f x - f' x * (a - x)| := abs_add_le _ _
            _ = |f' a - f' x| * (y - a) + |f a - f x - f' x * (a - x)| := by
                rw [abs_mul, abs_of_pos (sub_pos.2 ha_lt)]
            _ ≤ (ε / 2) * (y - a) + (ε / 2) * (a - x) := by gcongr
            _ = (ε / 2) * (y - x) := by ring
            _ ≤ ε * (y - x) := by nlinarith [sub_pos.2 hxy]
  simpa [hy_sub, mul_comm] using h_goal

end ExtensionConstruction

/-- Sufficiency: if `K ⊆ ℝ` is closed and `(f, f')` satisfies `HasWhitneyC1Data K f f'`,
then there exists `F : ℝ → ℝ` with `ContDiff ℝ 1 F` such that `F x = f x` and
`deriv F x = f' x` for all `x ∈ K`. -/
theorem exists_contDiff_one_extension {K : Set ℝ} (hK : IsClosed K) {f f' : ℝ → ℝ}
    (hdata : HasWhitneyC1Data K f f') :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ x ∈ K, F x = f x ∧ deriv F x = f' x := by
  refine ⟨whitneyFun K f f', ?_, fun x hx => ?_⟩
  · have h_deriv : ∀ x, HasDerivAt (whitneyFun K f f') (whitneyDeriv K f f' x) x := fun x => by
      by_cases hx : x ∈ K
      · exact hasDerivAt_whitneyFun_mem hK hdata hx
      · exact hasDerivAt_whitneyFun_compl hK f f' hx
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (h_deriv x).differentiableAt, ?_⟩
    have h_eq : deriv (whitneyFun K f f') = whitneyDeriv K f f' :=
      funext fun x => (h_deriv x).deriv
    rw [h_eq]
    exact whitneyDeriv_continuous hK hdata
  · have hd : HasDerivAt (whitneyFun K f f') (whitneyDeriv K f f' x) x :=
      hasDerivAt_whitneyFun_mem hK hdata hx
    refine ⟨by simp [whitneyFun, hx], ?_⟩
    rw [hd.deriv]
    simp [whitneyDeriv, hx]

/-- **1D C¹ Whitney extension theorem**:
For a closed subset `K ⊆ ℝ` and functions `f, f' : ℝ → ℝ`, there exists a `C^1` function
`F : ℝ → ℝ` extending `(f, f')` on `K` if and only if `(f, f')` satisfies
`HasWhitneyC1Data K f f'`. -/
theorem whitney_extension_c1 {K : Set ℝ} (hK : IsClosed K) {f f' : ℝ → ℝ} :
    (∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ x ∈ K, F x = f x ∧ deriv F x = f' x) ↔
      HasWhitneyC1Data K f f' :=
  ⟨fun ⟨_, hF, h_ext⟩ => hasWhitneyC1Data_of_contDiff hF h_ext,
   exists_contDiff_one_extension hK⟩

end WhitneyExtension
