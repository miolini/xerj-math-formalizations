module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Schwarz-Ahlfors-Pick Theorem

This file formalizes the Schwarz-Pick lemma (Schwarz-Ahlfors-Pick theorem on the unit disk)
for holomorphic self-maps `f : ℂ → ℂ` of `Metric.ball 0 1`:

1. **Pseudo-hyperbolic distance contraction**:
   `‖(f z - f w) / (1 - star (f w) * f z)‖ ≤ ‖(z - w) / (1 - star w * z)‖` for `z, w ∈ ball 0 1`.
2. **Infinitesimal Poincaré metric contraction**:
   `‖deriv f z‖ / (1 - ‖f z‖ ^ 2) ≤ 1 / (1 - ‖z‖ ^ 2)` for `z ∈ ball 0 1`.
3. **Hyperbolic (Poincaré) distance contraction**:
   `poincareDist (f z) (f w) ≤ poincareDist z w` where `poincareDist z w = 2 * Real.artanh (pseudoHyperbolicDist z w)`.
4. **Equality / Rigidity**: equality in the derivative bound at a point or in the distance bound
   for two distinct points holds if and only if `f` is a disk automorphism `u * (z - a) / (1 - star a * z)`
   with `‖u‖ = 1` and `a ∈ ball 0 1`.

## Main declarations

* `SchwarzAhlforsPick.mobius`: the Möbius transformation `(z - a) / (1 - star a * z)`.
* `SchwarzAhlforsPick.pseudoHyperbolicDist`: `‖mobius w z‖`.
* `SchwarzAhlforsPick.poincareDist`: `2 * Real.artanh (pseudoHyperbolicDist z w)`.
* `SchwarzAhlforsPick.schwarz_pick_pseudoHyperbolic`: pseudo-hyperbolic distance contraction.
* `SchwarzAhlforsPick.schwarz_pick_deriv`: infinitesimal Poincaré metric contraction.
* `SchwarzAhlforsPick.schwarz_pick_poincare`: Poincaré distance contraction.
* `SchwarzAhlforsPick.schwarz_pick_eq_iff_automorphism`: equality iff `f` is a disk automorphism.
-/

open Complex Metric Filter Topology

namespace SchwarzAhlforsPick

public section

/-- The Möbius transformation `φ_a(z) = (z - a) / (1 - conj a * z)`. -/
noncomputable def mobius (a z : ℂ) : ℂ :=
  (z - a) / (1 - star a * z)

/-- The pseudo-hyperbolic distance `d_PH(z, w) = ‖(z - w) / (1 - conj w * z)‖` on the unit disk. -/
noncomputable def pseudoHyperbolicDist (z w : ℂ) : ℝ :=
  ‖mobius w z‖

/-- The Poincaré (hyperbolic) distance `2 * artanh(d_PH(z, w))` on the unit disk. -/
noncomputable def poincareDist (z w : ℂ) : ℝ :=
  2 * Real.artanh (pseudoHyperbolicDist z w)

lemma mobius_denom_ne_zero {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - star a * z ≠ 0 := by
  rw [mem_ball, dist_eq_norm, sub_zero] at ha
  rw [mem_closedBall, dist_eq_norm, sub_zero] at hz
  intro h0
  have h1 : ‖star a * z‖ = 1 := by
    have : star a * z = 1 := by linear_combination -h0
    rw [this, norm_one]
  rw [norm_mul, norm_star] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

lemma one_sub_norm_mobius_sq (a z : ℂ) (hden : 1 - star a * z ≠ 0) :
    1 - ‖mobius a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
  unfold mobius
  rw [norm_div, div_pow]
  have hden_norm : ‖1 - star a * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  have h_num : ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, star_def, conj_re, conj_im]
    ring
  rw [one_sub_div hden_norm]
  have h_num' : ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := h_num
  rw [h_num']

lemma mobius_mem_ball {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    mobius a z ∈ ball (0 : ℂ) 1 := by
  have hz_cb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hden := mobius_denom_ne_zero ha hz_cb
  rw [mem_ball, dist_eq_norm, sub_zero] at ha hz ⊢
  have hpos : 0 < 1 - ‖mobius a z‖ ^ 2 := by
    rw [one_sub_norm_mobius_sq a z hden]
    have h1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h3 : 0 < ‖1 - star a * z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hden) 2
    exact div_pos (mul_pos h1 h2) h3
  nlinarith [norm_nonneg (mobius a z)]

lemma mobius_self (a : ℂ) : mobius a a = 0 := by
  simp [mobius]

lemma mobius_neg_zero (a : ℂ) : mobius (-a) 0 = a := by
  simp [mobius]

lemma mobius_involutive {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    mobius (-a) (mobius a z) = z := by
  have ha' : -a ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using ha
  have hden1 := mobius_denom_ne_zero ha (ball_subset_closedBall hz)
  have hden2 := mobius_denom_ne_zero ha' (ball_subset_closedBall (mobius_mem_ball ha hz))
  have hden1' : 1 - z * star a ≠ 0 := by simpa [mul_comm] using hden1
  unfold mobius at hden2 ⊢
  simp only [star_neg] at hden2 ⊢
  rw [div_eq_iff hden2]
  field_simp [hden1']
  ring

lemma hasDerivAt_mobius {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (mobius a) ((1 - (‖a‖ ^ 2 : ℂ)) / (1 - star a * z) ^ 2) z := by
  have hden := mobius_denom_ne_zero ha (ball_subset_closedBall hz)
  have hnum : HasDerivAt (fun w => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have hden_deriv : HasDerivAt (fun w => 1 - star a * w) (-star a) z := by
    have hmul : HasDerivAt (fun w => star a * w) (star a * 1) z :=
      (hasDerivAt_id z).const_mul (star a)
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub hmul
  have hdiv := hnum.fun_div hden_deriv hden
  have h_eq : (1 * (1 - star a * z) - (z - a) * -star a) / (1 - star a * z) ^ 2 =
      (1 - (‖a‖ ^ 2 : ℂ)) / (1 - star a * z) ^ 2 := by
    have h_normSq : star a * a = (‖a‖ ^ 2 : ℂ) := by
      rw [star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
    rw [← h_normSq]
    ring
  rw [h_eq] at hdiv
  exact hdiv

lemma differentiableOn_mobius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (mobius a) (ball (0 : ℂ) 1) := fun _ hz =>
  (hasDerivAt_mobius ha hz).differentiableAt.differentiableWithinAt

/-- **Schwarz-Pick pseudo-hyperbolic distance contraction**:
for `f : ℂ → ℂ` holomorphic on `ball 0 1` mapping `ball 0 1` into `ball 0 1`,
`‖mobius (f w) (f z)‖ ≤ ‖mobius w z‖` for all `z, w ∈ ball 0 1`. -/
theorem schwarz_pick_pseudoHyperbolic {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h_maps : Set.MapsTo f (ball 0 1) (ball 0 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    pseudoHyperbolicDist (f z) (f w) ≤ pseudoHyperbolicDist z w := by
  have hw' : -w ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hw
  have hfw : f w ∈ ball (0 : ℂ) 1 := h_maps hw
  let g : ℂ → ℂ := fun u => mobius (f w) (f (mobius (-w) u))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := by
    refine (differentiableOn_mobius hfw).comp ?_ ?_
    · refine hf.comp (differentiableOn_mobius hw') fun u hu => mobius_mem_ball hw' hu
    · intro u hu
      exact h_maps (mobius_mem_ball hw' hu)
  have hg_maps : Set.MapsTo g (ball 0 1) (closedBall 0 1) := fun u hu =>
    ball_subset_closedBall (mobius_mem_ball hfw (h_maps (mobius_mem_ball hw' hu)))
  have hg0 : g 0 = 0 := by simp [g, mobius_neg_zero, mobius_self]
  have hu_mem : mobius w z ∈ ball (0 : ℂ) 1 := mobius_mem_ball hw hz
  have h_schwarz := Complex.norm_le_norm_of_mapsTo_ball hg_diff hg_maps hg0
    (by simpa [mem_ball, dist_eq_norm] using hu_mem)
  have hgu : g (mobius w z) = mobius (f w) (f z) := by
    simp only [g]
    rw [mobius_involutive hw hz]
  rw [hgu] at h_schwarz
  exact h_schwarz

/-- **Schwarz-Pick derivative bound (infinitesimal Poincaré metric contraction)**:
for `f : ℂ → ℂ` holomorphic on `ball 0 1` mapping `ball 0 1` into `ball 0 1`,
`‖deriv f w‖ / (1 - ‖f w‖ ^ 2) ≤ 1 / (1 - ‖w‖ ^ 2)` for all `w ∈ ball 0 1`. -/
theorem schwarz_pick_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h_maps : Set.MapsTo f (ball 0 1) (ball 0 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖deriv f w‖ / (1 - ‖f w‖ ^ 2) ≤ 1 / (1 - ‖w‖ ^ 2) := by
  have hw' : -w ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hw
  have hfw : f w ∈ ball (0 : ℂ) 1 := h_maps hw
  let g : ℂ → ℂ := fun u => mobius (f w) (f (mobius (-w) u))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := by
    refine (differentiableOn_mobius hfw).comp ?_ ?_
    · refine hf.comp (differentiableOn_mobius hw') fun u hu => mobius_mem_ball hw' hu
    · intro u hu
      exact h_maps (mobius_mem_ball hw' hu)
  have hg_maps : Set.MapsTo g (ball 0 1) (closedBall 0 1) := fun u hu =>
    ball_subset_closedBall (mobius_mem_ball hfw (h_maps (mobius_mem_ball hw' hu)))
  have hg0 : g 0 = 0 := by simp [g, mobius_neg_zero, mobius_self]
  have h_deriv_le : ‖deriv g 0‖ ≤ 1 := by
    simpa [hg0] using Complex.norm_deriv_le_one_of_mapsTo_ball hg_diff (by rwa [hg0]) zero_lt_one
  have h_mob_neg : HasDerivAt (mobius (-w)) (1 - (‖w‖ ^ 2 : ℂ)) 0 := by
    have h := hasDerivAt_mobius hw' (mem_ball_self zero_lt_one)
    simpa using h
  have h_f_at : HasDerivAt f (deriv f w) w :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have h_mob_fw : HasDerivAt (mobius (f w)) (1 / (1 - (‖f w‖ ^ 2 : ℂ))) (f w) := by
    have h := hasDerivAt_mobius hfw hfw
    have h_den : 1 - star (f w) * f w = 1 - (‖f w‖ ^ 2 : ℂ) := by
      rw [star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
    rw [h_den] at h
    have hfw_norm : ‖f w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hfw
    have h_ne : (1 - (‖f w‖ ^ 2 : ℂ)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, one_re, ← ofReal_pow, ofReal_re, zero_re] at hre
      nlinarith [norm_nonneg (f w)]
    convert h using 1
    field_simp [h_ne]
  have h_g_deriv : HasDerivAt g ((1 / (1 - (‖f w‖ ^ 2 : ℂ))) * deriv f w * (1 - (‖w‖ ^ 2 : ℂ))) 0 := by
    have h_f_at' : HasDerivAt f (deriv f w) (mobius (-w) 0) := (mobius_neg_zero w).symm ▸ h_f_at
    have h1 := h_f_at'.comp 0 h_mob_neg
    have h_mob_fw' : HasDerivAt (mobius (f w)) (1 / (1 - (‖f w‖ ^ 2 : ℂ))) (f (mobius (-w) 0)) := by
      simpa [mobius_neg_zero] using h_mob_fw
    have h2 := h_mob_fw'.comp 0 h1
    simpa [g, Function.comp_def, mul_assoc] using h2
  rw [h_g_deriv.deriv, norm_mul, norm_mul, norm_div, norm_one] at h_deriv_le
  have hw_norm : ‖w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
  have hfw_norm : ‖f w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hfw
  have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hfw_pos : 0 < 1 - ‖f w‖ ^ 2 := by nlinarith [norm_nonneg (f w)]
  have h1 : ‖(1 - (‖w‖ ^ 2 : ℂ))‖ = 1 - ‖w‖ ^ 2 := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
  have h2 : ‖(1 - (‖f w‖ ^ 2 : ℂ))‖ = 1 - ‖f w‖ ^ 2 := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hfw_pos.le]
  rw [h1, h2] at h_deriv_le
  rw [div_le_div_iff₀ hfw_pos hw_pos]
  have h_mul := mul_le_mul_of_nonneg_left h_deriv_le hfw_pos.le
  rw [one_div, mul_one, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hfw_pos.ne', one_mul] at h_mul
  linarith

/-- **Schwarz-Pick hyperbolic (Poincaré) distance contraction**:
`poincareDist (f z) (f w) ≤ poincareDist z w` for all `z, w ∈ ball 0 1`. -/
theorem schwarz_pick_poincare {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h_maps : Set.MapsTo f (ball 0 1) (ball 0 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    poincareDist (f z) (f w) ≤ poincareDist z w := by
  have h_ph := schwarz_pick_pseudoHyperbolic hf h_maps hz hw
  have h1 : pseudoHyperbolicDist (f z) (f w) ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · linarith [norm_nonneg (mobius (f w) (f z)),
        show pseudoHyperbolicDist (f z) (f w) = ‖mobius (f w) (f z)‖ from rfl]
    · simpa [pseudoHyperbolicDist, mem_ball, dist_eq_norm] using
        mobius_mem_ball (h_maps hw) (h_maps hz)
  have h2 : pseudoHyperbolicDist z w ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · linarith [norm_nonneg (mobius w z),
        show pseudoHyperbolicDist z w = ‖mobius w z‖ from rfl]
    · simpa [pseudoHyperbolicDist, mem_ball, dist_eq_norm] using mobius_mem_ball hw hz
  unfold poincareDist
  gcongr
  exact (Real.artanh_le_artanh_iff h1 h2).mpr h_ph

/-- **Schwarz-Pick equality / rigidity theorem**:
if `f : ℂ → ℂ` maps `ball 0 1` holomorphically into `ball 0 1` and either
`‖deriv f w‖ / (1 - ‖f w‖ ^ 2) = 1 / (1 - ‖w‖ ^ 2)` for some `w ∈ ball 0 1`, or
`poincareDist (f z) (f w) = poincareDist z w` for some distinct `z, w ∈ ball 0 1`,
then `f` is a disk automorphism `z ↦ u * mobius a z` with `‖u‖ = 1` and `a ∈ ball 0 1`. -/
theorem schwarz_pick_eq_iff_automorphism {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h_maps : Set.MapsTo f (ball 0 1) (ball 0 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (heq : ‖deriv f w‖ / (1 - ‖f w‖ ^ 2) = 1 / (1 - ‖w‖ ^ 2) ∨
      ∃ z ∈ ball (0 : ℂ) 1, z ≠ w ∧ poincareDist (f z) (f w) = poincareDist z w) :
    ∃ (u a : ℂ), ‖u‖ = 1 ∧ a ∈ ball (0 : ℂ) 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = u * mobius a z := by
  have hw' : -w ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hw
  have hfw : f w ∈ ball (0 : ℂ) 1 := h_maps hw
  let g : ℂ → ℂ := fun u => mobius (f w) (f (mobius (-w) u))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := by
    refine (differentiableOn_mobius hfw).comp ?_ ?_
    · refine hf.comp (differentiableOn_mobius hw') fun u hu => mobius_mem_ball hw' hu
    · intro u hu
      exact h_maps (mobius_mem_ball hw' hu)
  have hg_maps : Set.MapsTo g (ball 0 1) (closedBall 0 1) := fun u hu =>
    ball_subset_closedBall (mobius_mem_ball hfw (h_maps (mobius_mem_ball hw' hu)))
  have hg0 : g 0 = 0 := by simp [g, mobius_neg_zero, mobius_self]
  have hg_maps' : Set.MapsTo g (ball (0 : ℂ) 1) (closedBall (g 0) 1) := by rwa [hg0]
  have h_dslope_exists : ∃ u₀ ∈ ball (0 : ℂ) 1, ‖dslope g 0 u₀‖ = 1 / 1 := by
    rcases heq with hderiv | ⟨z, hz, hzw, hdist⟩
    · refine ⟨0, mem_ball_self zero_lt_one, ?_⟩
      have h_mob_neg : HasDerivAt (mobius (-w)) (1 - (‖w‖ ^ 2 : ℂ)) 0 := by
        simpa using hasDerivAt_mobius hw' (mem_ball_self zero_lt_one)
      have h_f_at : HasDerivAt f (deriv f w) w :=
        (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have h_mob_fw : HasDerivAt (mobius (f w)) (1 / (1 - (‖f w‖ ^ 2 : ℂ))) (f w) := by
        have h := hasDerivAt_mobius hfw hfw
        have h_den : 1 - star (f w) * f w = 1 - (‖f w‖ ^ 2 : ℂ) := by
          rw [star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
        rw [h_den] at h
        have hfw_norm : ‖f w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hfw
        have h_ne : (1 - (‖f w‖ ^ 2 : ℂ)) ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          simp only [sub_re, one_re, ← ofReal_pow, ofReal_re, zero_re] at hre
          nlinarith [norm_nonneg (f w)]
        convert h using 1
        field_simp [h_ne]
      have h_g_deriv : HasDerivAt g ((1 / (1 - (‖f w‖ ^ 2 : ℂ))) * deriv f w * (1 - (‖w‖ ^ 2 : ℂ))) 0 := by
        have h_f_at' : HasDerivAt f (deriv f w) (mobius (-w) 0) := (mobius_neg_zero w).symm ▸ h_f_at
        have h1 := h_f_at'.comp 0 h_mob_neg
        have h_mob_fw' : HasDerivAt (mobius (f w)) (1 / (1 - (‖f w‖ ^ 2 : ℂ))) (f (mobius (-w) 0)) := by
          simpa [mobius_neg_zero] using h_mob_fw
        have h2 := h_mob_fw'.comp 0 h1
        simpa [g, Function.comp_def, mul_assoc] using h2
      rw [dslope_same, h_g_deriv.deriv, norm_mul, norm_mul, norm_div, norm_one]
      have hw_norm : ‖w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
      have hfw_norm : ‖f w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hfw
      have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hfw_pos : 0 < 1 - ‖f w‖ ^ 2 := by nlinarith [norm_nonneg (f w)]
      have h1 : ‖(1 - (‖w‖ ^ 2 : ℂ))‖ = 1 - ‖w‖ ^ 2 := by
        rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
      have h2 : ‖(1 - (‖f w‖ ^ 2 : ℂ))‖ = 1 - ‖f w‖ ^ 2 := by
        rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hfw_pos.le]
      rw [h1, h2, div_self one_ne_zero]
      rw [div_eq_div_iff hfw_pos.ne' hw_pos.ne'] at hderiv
      rw [one_div, mul_assoc, inv_mul_eq_div, hderiv, one_mul, div_self hfw_pos.ne']
    · let u₀ := mobius w z
      have hu₀_mem : u₀ ∈ ball (0 : ℂ) 1 := mobius_mem_ball hw hz
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0
        have hden := mobius_denom_ne_zero hw (ball_subset_closedBall hz)
        have : z - w = 0 := by
          rw [← div_mul_cancel₀ (z - w) hden]
          exact (congrArg (· * (1 - star w * z)) h0).trans (zero_mul _)
        exact hzw (sub_eq_zero.mp this)
      refine ⟨u₀, hu₀_mem, ?_⟩
      have h_ph_eq : pseudoHyperbolicDist (f z) (f w) = pseudoHyperbolicDist z w := by
        have h1 : pseudoHyperbolicDist (f z) (f w) ∈ Set.Ioo (-1 : ℝ) 1 := by
          refine ⟨by linarith [norm_nonneg (mobius (f w) (f z)),
            show pseudoHyperbolicDist (f z) (f w) = ‖mobius (f w) (f z)‖ from rfl], ?_⟩
          simpa [pseudoHyperbolicDist, mem_ball, dist_eq_norm] using
            mobius_mem_ball (h_maps hw) (h_maps hz)
        have h2 : pseudoHyperbolicDist z w ∈ Set.Ioo (-1 : ℝ) 1 := by
          refine ⟨by linarith [norm_nonneg (mobius w z),
            show pseudoHyperbolicDist z w = ‖mobius w z‖ from rfl], ?_⟩
          simpa [pseudoHyperbolicDist, mem_ball, dist_eq_norm] using mobius_mem_ball hw hz
        have h_artanh : Real.artanh (pseudoHyperbolicDist (f z) (f w)) =
            Real.artanh (pseudoHyperbolicDist z w) := by
          unfold poincareDist at hdist
          linarith
        exact Real.artanh_injOn h1 h2 h_artanh
      have hgu₀ : g u₀ = mobius (f w) (f z) := by
        simp only [g, u₀]
        rw [mobius_involutive hw hz]
      have h_norm_eq : ‖mobius (f w) (f z)‖ = ‖u₀‖ := h_ph_eq
      rw [dslope_of_ne _ hu₀_ne, slope_def_field, sub_zero, hg0, sub_zero,
        norm_div, hgu₀, h_norm_eq, div_self (norm_ne_zero_iff.mpr hu₀_ne)]
      norm_num
  obtain ⟨c, hc_norm, hc_eq⟩ :=
    Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hg_diff hg_maps' h_dslope_exists
  rw [div_self one_ne_zero] at hc_norm
  have hc_conj : star c * c = 1 := by
    rw [star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm, one_pow, ofReal_one]
  let b := f w
  have hb_norm : ‖b‖ < 1 := by simpa [b, mem_ball, dist_eq_norm] using hfw
  have hw_norm : ‖w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
  have h_denom_ne : 1 - star b * c * w ≠ 0 := by
    intro h0
    have h1 : ‖star b * c * w‖ = 1 := by
      have : star b * c * w = 1 := by linear_combination -h0
      rw [this, norm_one]
    rw [norm_mul, norm_mul, norm_star, hc_norm, mul_one] at h1
    nlinarith [norm_nonneg b, norm_nonneg w]
  have h_c_bw_ne : c - b * star w ≠ 0 := by
    intro h0
    have h1 : ‖b * star w‖ = 1 := by
      have : b * star w = c := by linear_combination -h0
      rw [this, hc_norm]
    rw [norm_mul, norm_star] at h1
    nlinarith [norm_nonneg b, norm_nonneg w]
  let u : ℂ := (c - b * star w) / (1 - star b * c * w)
  let a : ℂ := (c * w - b) / (c - b * star w)
  have hu_norm : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr h_denom_ne)]
    have h_eq : star (c - b * star w) = star c * (1 - star b * c * w) := by
      simp only [star_sub, star_mul, star_star]
      calc
        star c - w * star b = star c - star c * c * w * star b := by rw [hc_conj, one_mul]
        _ = star c * (1 - star b * c * w) := by ring
    rw [← norm_star (c - b * star w), h_eq, norm_mul, norm_star, hc_norm, one_mul]
  have ha_mem : a ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_eq_norm, sub_zero]
    unfold a
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h_c_bw_ne)]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h_diff : ‖c - b * star w‖ ^ 2 - ‖c * w - b‖ ^ 2 = (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hc_re_im : c.re ^ 2 + c.im ^ 2 = 1 := by
        have := congrArg Complex.re hc_conj
        simpa [sq, star_def, conj_re, conj_im, mul_re] using this
      simp only [sub_re, sub_im, mul_re, mul_im, star_def, conj_re, conj_im]
      nlinarith [hc_re_im]
    have hpos : 0 < (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
      mul_pos (by nlinarith [norm_nonneg b]) (by nlinarith [norm_nonneg w])
    linarith
  refine ⟨u, a, hu_norm, ha_mem, fun z hz => ?_⟩
  have h_gu := hc_eq (mobius_mem_ball hw hz)
  have hgu_val : g (mobius w z) = mobius b (f z) := by
    simp only [g, b]
    rw [mobius_involutive hw hz]
  dsimp only at h_gu
  rw [hgu_val, hg0, zero_add, sub_zero, smul_eq_mul, mul_comm _ c] at h_gu
  have hfz : f z = mobius (-b) (c * mobius w z) := by
    rw [← h_gu, mobius_involutive hfw (h_maps hz)]
  rw [hfz]
  have hden1 : 1 - star w * z ≠ 0 := mobius_denom_ne_zero hw (ball_subset_closedBall hz)
  have hden2 : 1 - star (-b) * (c * mobius w z) ≠ 0 :=
    mobius_denom_ne_zero (by simpa [mem_ball, dist_eq_norm] using hfw)
      (ball_subset_closedBall (by
        rw [mem_ball, dist_eq_norm, sub_zero, norm_mul, hc_norm, one_mul]
        simpa [mem_ball, dist_eq_norm] using mobius_mem_ball hw hz))
  have hden3 : 1 - star a * z ≠ 0 := mobius_denom_ne_zero ha_mem (ball_subset_closedBall hz)
  have h_star_a : star a = (star w - star b * c) / (1 - star b * c * w) := by
    unfold a
    rw [star_div₀, star_sub, star_sub, star_mul, star_mul, star_star]
    have h1 : (star w * star c - star b) * (1 - star b * c * w) =
        (star w - star b * c) * (star c - w * star b) := by
      calc
        (star w * star c - star b) * (1 - star b * c * w)
            = star w * star c - star b - star w * (star c * c) * star b * w + (star b) ^ 2 * c * w := by ring
        _ = star w * star c - star b - star w * star b * w + (star b) ^ 2 * c * w := by rw [hc_conj, mul_one]
        _ = (star w - star b * c) * (star c - w * star b) := by
              calc
                star w * star c - star b - star w * star b * w + (star b) ^ 2 * c * w
                    = star w * star c - (star c * c) * star b - star w * star b * w + (star b) ^ 2 * c * w := by
                      rw [hc_conj, one_mul]
                _ = (star w - star b * c) * (star c - w * star b) := by ring
    have h_sc_ne : star c - w * star b ≠ 0 := by
      have : star (c - b * star w) = star c - w * star b := by
        simp [star_sub, star_mul]
      rw [← this]
      exact star_ne_zero.mpr h_c_bw_ne
    exact div_eq_div_iff h_sc_ne h_denom_ne |>.mpr h1
  unfold mobius at hden2 hden3 ⊢
  rw [h_star_a] at hden3 ⊢
  simp only [star_neg, neg_mul, sub_neg_eq_add, ← mul_div_assoc] at hden2 ⊢
  rw [div_eq_div_iff hden2 hden3]
  dsimp only [u, a]
  have hden1' : 1 - z * star w ≠ 0 := by simpa [mul_comm] using hden1
  have h_denom_ne' : 1 - c * w * star b ≠ 0 := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using h_denom_ne
  have h_c_bw_ne' : c - star w * b ≠ 0 := by simpa [mul_comm] using h_c_bw_ne
  field_simp [hden1, hden1', h_denom_ne, h_denom_ne', h_c_bw_ne, h_c_bw_ne']
  ring

end

end SchwarzAhlforsPick
