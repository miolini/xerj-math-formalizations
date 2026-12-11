module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton's shell theorem

This file proves Newton's shell theorem (`Q2222575` in the Xerj Math observatory /
Mathlib 1000+ list) for a uniform thin spherical shell and for a uniform solid sphere:

* `ShellTheorem.shellPotential`: gravitational potential of a uniform thin spherical shell of
  radius `R` and mass `M` at distance `r` from the center, defined via the polar-angle surface
  integral.
* `ShellTheorem.shell_integral`: the core polar integral
  `(1 / 2) * ∫ θ in 0..π, sin θ / √(r² + R² - 2 r R cos θ) = (max r R)⁻¹` for `0 < R`, `0 ≤ r`,
  `r ≠ R`.
* `ShellTheorem.shellPotential_interior` and `ShellTheorem.hasDerivAt_shellPotential_interior`:
  inside the shell (`0 ≤ r < R`), the potential is constant (`-G * M / R`) and its radial
  derivative vanishes (`0`, zero gravitational force).
* `ShellTheorem.shellPotential_exterior` and `ShellTheorem.hasDerivAt_shellPotential_exterior`:
  outside the shell (`R < r`), the potential equals `-G * M / r` (identical to a point mass `M`
  at the center) and its radial derivative is `G * M / r²` (inverse-square law).
* `ShellTheorem.solidSpherePotential`, `ShellTheorem.solidSpherePotential_exterior`, and
  `ShellTheorem.solidSpherePotential_interior`: integrating concentric shells over `[0, R₀]`
  yields `-G * M / r` outside a uniform solid ball and `-(G * M / (2 * R₀³)) * (3 * R₀² - r²)`
  inside.
-/

open Real MeasureTheory intervalIntegral

namespace ShellTheorem

public section

/-- Gravitational potential of a uniform thin spherical shell of radius `R` and mass `M` at
radial distance `r` from the center, given by the polar-angle surface integral. -/
noncomputable def shellPotential (G M R r : ℝ) : ℝ :=
  -G * M * (1 / 2 : ℝ) *
    ∫ θ in (0 : ℝ)..Real.pi,
      Real.sin θ / Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos θ)

/-- Gravitational potential of a uniform solid sphere of radius `R₀` and mass `M` at radial
distance `r` from the center, obtained by integrating concentric thin shells of mass
`dM = (3 * M * s² / R₀³) ds` from `s = 0` to `s = R₀`. -/
noncomputable def solidSpherePotential (G M R₀ r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..R₀, shellPotential G (3 * M * s ^ 2 / R₀ ^ 3) s r

end

/-! ### Helper lemmas -/

private lemma shell_radicand_pos {R r : ℝ} (hR : 0 < R) (hne : |r| ≠ R) (θ : ℝ) :
    0 < r ^ 2 + R ^ 2 - 2 * r * R * Real.cos θ := by
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hbound : r * R * Real.cos θ ≤ |r| * R := by
    calc r * R * Real.cos θ ≤ |r * R * Real.cos θ| := le_abs_self _
      _ = |r| * |R| * |Real.cos θ| := by rw [abs_mul, abs_mul]
      _ = |r| * R * |Real.cos θ| := by rw [abs_of_pos hR]
      _ ≤ |r| * R * 1 := by gcongr
      _ = |r| * R := mul_one _
  have hsq : (|r| - R) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
  nlinarith

private lemma shell_integral_signed {R r : ℝ} (hR : 0 < R) (hne : |r| ≠ R) :
    (1 / 2 : ℝ) *
      ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ / Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos θ) =
      (max |r| R)⁻¹ := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_zero, zero_mul, sub_zero,
      abs_zero, max_eq_right hR.le, Real.sqrt_sq hR.le]
    rw [intervalIntegral.integral_div, integral_sin, Real.cos_zero,
      Real.cos_pi]
    field_simp [hR.ne']
    ring
  · set g : ℝ → ℝ := fun θ => r ^ 2 + R ^ 2 - 2 * r * R * Real.cos θ
    set F : ℝ → ℝ := fun θ => (1 / (r * R)) * Real.sqrt (g θ)
    have hg_pos : ∀ θ : ℝ, 0 < g θ := fun θ => shell_radicand_pos hR hne θ
    have hderiv : ∀ θ : ℝ, HasDerivAt F (Real.sin θ / Real.sqrt (g θ)) θ := fun θ => by
      have hg_deriv : HasDerivAt g (2 * r * R * Real.sin θ) θ := by
        have h1 := ((Real.hasDerivAt_cos θ).const_mul (2 * r * R)).const_sub (r ^ 2 + R ^ 2)
        convert h1 using 1
        ring
      have hsqrt_deriv : HasDerivAt (fun t => Real.sqrt (g t))
          ((1 / 2 : ℝ) * (g θ) ^ ((1 / 2 : ℝ) - 1) * (2 * r * R * Real.sin θ)) θ := by
        have h := hg_deriv.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (hg_pos θ).ne')
        convert h using 1
        · ext t; exact Real.sqrt_eq_rpow (g t)
        · ring
      have hF_deriv := hsqrt_deriv.const_mul (1 / (r * R))
      convert hF_deriv using 1
      have hsr : Real.sqrt (g θ) ≠ 0 := (Real.sqrt_pos.mpr (hg_pos θ)).ne'
      have hrpow : (g θ) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (g θ))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (hg_pos θ).le,
          ← Real.sqrt_eq_rpow]
      rw [hrpow]
      field_simp [hr0, hR.ne', hsr]
    have hcont : Continuous (fun θ => Real.sin θ / Real.sqrt (g θ)) :=
      Real.continuous_sin.div
        (Real.continuous_sqrt.comp (by unfold g; fun_prop))
        (fun θ => (Real.sqrt_pos.mpr (hg_pos θ)).ne')
    have hftc : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ / Real.sqrt (g θ) = F Real.pi - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
        (hcont.intervalIntegrable 0 Real.pi)
    rw [hftc]
    have hgpi : g Real.pi = (r + R) ^ 2 := by
      simp only [g, Real.cos_pi]; ring
    have hg0 : g 0 = (r - R) ^ 2 := by
      simp only [g, Real.cos_zero]; ring
    simp only [F, hgpi, hg0, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le]
      have h1 : |r + R| = r + R := abs_of_pos (by linarith [neg_abs_le r])
      have h2 : |r - R| = R - r := by
        rw [abs_sub_comm]; exact abs_of_pos (by linarith [le_abs_self r])
      rw [h1, h2]
      field_simp [hr0, hR.ne']
      ring
    · rw [max_eq_left hgt.le]
      rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
      · have habs : |r| = -r := abs_of_neg hr_neg
        have h1 : |r + R| = -(r + R) := abs_of_neg (by linarith)
        have h2 : |r - R| = -(r - R) := abs_of_neg (by linarith)
        rw [habs, h1, h2]
        field_simp [hr0, hR.ne']
        ring
      · have habs : |r| = r := abs_of_pos hr_pos
        have h1 : |r + R| = r + R := abs_of_pos (by linarith)
        have h2 : |r - R| = r - R := abs_of_pos (by linarith)
        rw [habs, h1, h2]
        field_simp [hr0, hR.ne']
        ring

public section

/-- **Core shell-potential integral**: for `0 < R`, `0 ≤ r`, `r ≠ R`,
`(1 / 2) * ∫ θ in 0..π, sin θ / √(r² + R² - 2 r R cos θ) = (max r R)⁻¹`. -/
theorem shell_integral {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hne : r ≠ R) :
    (1 / 2 : ℝ) *
      ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ / Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos θ) =
      (max r R)⁻¹ := by
  have h := shell_integral_signed hR (by rwa [abs_of_nonneg hr])
  rwa [abs_of_nonneg hr] at h

/-- **Newton's shell theorem (interior potential)**: inside a uniform thin spherical shell of
radius `R > 0` (`0 ≤ r < R`), the gravitational potential is constant and equal to `-G * M / R`. -/
theorem shellPotential_interior (G M : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hlt : r < R) :
    shellPotential G M R r = -G * M / R := by
  unfold shellPotential
  rw [mul_assoc (-G * M), shell_integral hR hr hlt.ne, max_eq_right hlt.le, div_eq_mul_inv]

/-- **Newton's shell theorem (zero interior gravitational force)**: inside a uniform thin
spherical shell of radius `R > 0` (`0 ≤ r < R`), the radial derivative of the gravitational
potential vanishes. -/
theorem hasDerivAt_shellPotential_interior (G M : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hlt : r < R) :
    HasDerivAt (shellPotential G M R) 0 r := by
  have hev : shellPotential G M R =ᶠ[nhds r] fun _ => -G * M / R := by
    have hmem : Set.Ioo (-R) R ∈ nhds r := Ioo_mem_nhds (by linarith) hlt
    filter_upwards [hmem] with t ht
    unfold shellPotential
    have habs : |t| < R := abs_lt.mpr ht
    rw [mul_assoc (-G * M), shell_integral_signed hR habs.ne, max_eq_right habs.le,
      div_eq_mul_inv]
  exact (hasDerivAt_const r (-G * M / R)).congr_of_eventuallyEq hev

/-- **Newton's shell theorem (exterior potential)**: outside a uniform thin spherical shell of
radius `R > 0` (`R < r`), the gravitational potential is `-G * M / r`, identical to that of a
point mass `M` located at the center. -/
theorem shellPotential_exterior (G M : ℝ) {R r : ℝ} (hR : 0 < R) (hgt : R < r) :
    shellPotential G M R r = -G * M / r := by
  unfold shellPotential
  have hr : 0 ≤ r := by linarith
  rw [mul_assoc (-G * M), shell_integral hR hr hgt.ne', max_eq_left hgt.le, div_eq_mul_inv]

/-- **Newton's shell theorem (exterior inverse-square law)**: outside a uniform thin spherical
shell of radius `R > 0` (`R < r`), the radial derivative of the potential is `G * M / r²`. -/
theorem hasDerivAt_shellPotential_exterior (G M : ℝ) {R r : ℝ} (hR : 0 < R) (hgt : R < r) :
    HasDerivAt (shellPotential G M R) (G * M / r ^ 2) r := by
  have hr0 : r ≠ 0 := by linarith
  have hev : shellPotential G M R =ᶠ[nhds r] fun t => -G * M / t := by
    filter_upwards [Ioi_mem_nhds hgt] with t ht
    exact shellPotential_exterior G M hR ht
  have hd : HasDerivAt (fun t : ℝ => -G * M / t) (G * M / r ^ 2) r := by
    have h := (hasDerivAt_inv hr0).const_mul (-G * M)
    convert h using 1
    · ext t; rw [div_eq_mul_inv]
    · field_simp [hr0]
  exact hd.congr_of_eventuallyEq hev

/-- **Solid sphere corollary (exterior)**: outside a uniform solid sphere of radius `R₀ > 0`
and mass `M` (`R₀ < r`), the gravitational potential is `-G * M / r`. -/
theorem solidSpherePotential_exterior (G M : ℝ) {R₀ r : ℝ} (hR₀ : 0 < R₀) (hgt : R₀ < r) :
    solidSpherePotential G M R₀ r = -G * M / r := by
  unfold solidSpherePotential
  have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) R₀,
      shellPotential G (3 * M * s ^ 2 / R₀ ^ 3) s r = (-G * 3 * M / (R₀ ^ 3 * r)) * s ^ 2 := by
    intro s hs
    rw [Set.uIcc_of_le hR₀.le] at hs
    by_cases hs0 : s = 0
    · subst hs0; simp [shellPotential]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      rw [shellPotential_exterior G _ hs_pos (lt_of_le_of_lt hs.2 hgt)]
      field_simp [hR₀.ne', (show r ≠ 0 by linarith)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_pow]
  field_simp [hR₀.ne', (show r ≠ 0 by linarith)]
  ring

/-- **Solid sphere corollary (interior)**: inside a uniform solid sphere of radius `R₀ > 0` and
mass `M` (`0 ≤ r ≤ R₀`), the gravitational potential is
`-(G * M / (2 * R₀³)) * (3 * R₀² - r²)`. -/
theorem solidSpherePotential_interior (G M : ℝ) {R₀ r : ℝ} (hR₀ : 0 < R₀)
    (hr0 : 0 ≤ r) (hr : r ≤ R₀) :
    solidSpherePotential G M R₀ r = -(G * M / (2 * R₀ ^ 3)) * (3 * R₀ ^ 2 - r ^ 2) := by
  unfold solidSpherePotential
  have hae1 : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) r →
      shellPotential G (3 * M * s ^ 2 / R₀ ^ 3) s r =
        (-G * 3 * M / (R₀ ^ 3 * r)) * s ^ 2 := by
    have hne : ∀ᵐ s ∂volume, s ≠ r := by
      rw [ae_iff]; simp
    filter_upwards [hne] with s hsr hs
    rw [Set.uIoc_of_le hr0] at hs
    have hs_lt : s < r := lt_of_le_of_ne hs.2 hsr
    have hr_pos : 0 < r := lt_trans hs.1 hs_lt
    rw [shellPotential_exterior G _ hs.1 hs_lt]
    field_simp [hR₀.ne', hr_pos.ne']
  have hae2 : ∀ᵐ s ∂volume, s ∈ Set.uIoc r R₀ →
      shellPotential G (3 * M * s ^ 2 / R₀ ^ 3) s r =
        (-G * 3 * M / R₀ ^ 3) * s := by
    filter_upwards with s hs
    rw [Set.uIoc_of_le hr] at hs
    have hs_pos : 0 < s := lt_of_le_of_lt hr0 hs.1
    rw [shellPotential_interior G _ hs_pos hr0 hs.1]
    field_simp [hR₀.ne', hs_pos.ne']
  have hint1 : IntervalIntegrable
      (fun s => shellPotential G (3 * M * s ^ 2 / R₀ ^ 3) s r) volume 0 r := by
    have hc : IntervalIntegrable (fun s => (-G * 3 * M / (R₀ ^ 3 * r)) * s ^ 2) volume 0 r :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 r
    refine hc.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae1] with s hs hmem
    exact (hs hmem).symm
  have hint2 : IntervalIntegrable
      (fun s => shellPotential G (3 * M * s ^ 2 / R₀ ^ 3) s r) volume r R₀ := by
    have hc : IntervalIntegrable (fun s => (-G * 3 * M / R₀ ^ 3) * s) volume r R₀ :=
      (continuous_const.mul continuous_id).intervalIntegrable r R₀
    refine hc.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae2] with s hs hmem
    exact (hs hmem).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id]
  by_cases hr_zero : r = 0
  · subst hr_zero
    field_simp [hR₀.ne']
    ring
  · field_simp [hR₀.ne', hr_zero]
    ring

end

end ShellTheorem
