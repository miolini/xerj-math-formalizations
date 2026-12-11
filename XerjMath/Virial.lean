module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Virial theorem

This file proves the **Virial theorem** (`Q620602` in the Xerj Math observatory) for a finite
system of particles in any real inner product space `E`:

* `Virial.hasDerivAt_virial`: **Clausius virial identity**
  `HasDerivAt (virial m r v) (2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t)) t`
  under Newton's second law `F i t = m i • a i t`.
* `Virial.clausius_virial_periodic`: exact period average for periodic motion.
* `Virial.clausius_virial_theorem` & `Virial.clausius_virial_theorem_of_bounded`:
  **Clausius virial theorem** for bounded motion on `[0, ∞)`.
* `Virial.euler_homogeneous`: **Euler's homogeneous function theorem** for differentiable
  potentials `V : (ι → E) → ℝ` homogeneous of degree `k : ℝ`.
* `Virial.virial_theorem_homogeneous`, `Virial.virial_time_average_eq`, and
  `Virial.virial_periodic_homogeneous`: classical **Virial theorem** `2 * ⟨T⟩ = k * ⟨V⟩` for
  degree-`k` homogeneous conservative potentials.
-/

open MeasureTheory Filter
open scoped Topology

namespace Virial

public section

/-- The Clausius virial `G(t) = ∑ i, m i * ⟨r i t, v i t⟩` of a finite system of particles. -/
def virial {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ι → ℝ) (r v : ι → ℝ → E) (t : ℝ) : ℝ :=
  ∑ i, m i * inner ℝ (r i t) (v i t)

/-- The total kinetic energy `T(t) = (1 / 2) * ∑ i, m i * ‖v i t‖ ^ 2`. -/
noncomputable def kineticEnergy {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (m : ι → ℝ) (v : ι → ℝ → E) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, m i * ‖v i t‖ ^ 2

/-- **Clausius virial identity**: if each particle trajectory `r i` has velocity `v i t` and
acceleration `a i t` at time `t`, and `F i t = m i • a i t` is the net force on particle `i`,
then `G(t) = ∑ i, m i * ⟨r i t, v i t⟩` has derivative `2 * T(t) + ∑ i, ⟨r i t, F i t⟩` at `t`. -/
theorem hasDerivAt_virial {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (m : ι → ℝ) (r v a F : ι → ℝ → E) (t : ℝ)
    (hr : ∀ i, HasDerivAt (r i) (v i t) t)
    (hv : ∀ i, HasDerivAt (v i) (a i t) t)
    (hF : ∀ i, F i t = m i • a i t) :
    HasDerivAt (virial m r v) (2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t)) t := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s => m i * inner ℝ (r i s) (v i s))
        (m i * ‖v i t‖ ^ 2 + inner ℝ (r i t) (F i t)) t := by
    intro i _
    have hinner : HasDerivAt (fun s => inner ℝ (r i s) (v i s))
        (inner ℝ (r i t) (a i t) + inner ℝ (v i t) (v i t)) t :=
      (hr i).inner ℝ (hv i)
    have hmul := hinner.const_mul (m i)
    have heq : m i * (inner ℝ (r i t) (a i t) + inner ℝ (v i t) (v i t)) =
        m i * ‖v i t‖ ^ 2 + inner ℝ (r i t) (F i t) := by
      rw [real_inner_self_eq_norm_sq, hF i, real_inner_smul_right]
      ring
    rwa [heq] at hmul
  have hsum := HasDerivAt.fun_sum hterm
  have hval : ∑ i, (m i * ‖v i t‖ ^ 2 + inner ℝ (r i t) (F i t)) =
      2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t) := by
    rw [Finset.sum_add_distrib, kineticEnergy]
    ring
  rwa [hval] at hsum

/-- **Clausius virial theorem** (periodic motion): if the motion is periodic with period `P`,
then the exact period integral `∫ t in 0..P, (2 * T(t) + ∑ i, ⟨r i t, F i t⟩)` vanishes. -/
theorem clausius_virial_periodic {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (m : ι → ℝ) (r v a F : ι → ℝ → E) {P : ℝ}
    (hr : ∀ t ∈ Set.uIcc 0 P, ∀ i, HasDerivAt (r i) (v i t) t)
    (hv : ∀ t ∈ Set.uIcc 0 P, ∀ i, HasDerivAt (v i) (a i t) t)
    (hF : ∀ t ∈ Set.uIcc 0 P, ∀ i, F i t = m i • a i t)
    (hint : IntervalIntegrable (fun t => 2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t))
      volume 0 P)
    (hper_r : ∀ i, r i P = r i 0) (hper_v : ∀ i, v i P = v i 0) :
    ∫ t in (0 : ℝ)..P, (2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t)) = 0 := by
  have hderiv : ∀ t ∈ Set.uIcc 0 P,
      HasDerivAt (virial m r v) (2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t)) t :=
    fun t ht => hasDerivAt_virial m r v a F t (hr t ht) (hv t ht) (hF t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hGeq : virial m r v P = virial m r v 0 := by
    dsimp [virial]
    refine Finset.sum_congr rfl fun i _ => by rw [hper_r i, hper_v i]
  rw [hGeq, sub_self]

/-- **Clausius virial theorem** (bounded virial): if the virial `G(t)` is bounded on `[0, ∞)`,
then the long-time average `(1 / τ) * ∫ t in 0..τ, (2 * T(t) + ∑ i, ⟨r i t, F i t⟩)` converges
to `0` as `τ → ∞`. -/
theorem clausius_virial_theorem {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (m : ι → ℝ) (r v a F : ι → ℝ → E)
    (hr : ∀ t ≥ 0, ∀ i, HasDerivAt (r i) (v i t) t)
    (hv : ∀ t ≥ 0, ∀ i, HasDerivAt (v i) (a i t) t)
    (hF : ∀ t ≥ 0, ∀ i, F i t = m i • a i t)
    (hint : ∀ τ ≥ 0,
      IntervalIntegrable (fun t => 2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t))
        volume 0 τ)
    (hbdd : ∃ C : ℝ, ∀ t ≥ 0, |virial m r v t| ≤ C) :
    Tendsto (fun τ : ℝ =>
        (1 / τ) * ∫ t in (0 : ℝ)..τ, (2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t)))
      atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
  have hupper : Tendsto (fun τ : ℝ => (2 * C) / τ) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 * C)
  have hlower : Tendsto (fun τ : ℝ => -((2 * C) / τ)) atTop (nhds 0) := by
    simpa using hupper.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hderiv : ∀ t ∈ Set.uIcc 0 τ,
        HasDerivAt (virial m r v) (2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hτ.le] at ht
      exact hasDerivAt_virial m r v a F t (hr t ht.1) (hv t ht.1) (hF t ht.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint τ hτ.le)]
    have hdiff : |virial m r v τ - virial m r v 0| ≤ 2 * C := by
      have h1 := abs_sub (virial m r v τ) (virial m r v 0)
      linarith [hC τ hτ.le, hC 0 le_rfl]
    have h1 := (abs_le.mp hdiff).1
    rw [one_div_mul_eq_div, ← neg_div]
    exact div_le_div_of_nonneg_right h1 hτ.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hderiv : ∀ t ∈ Set.uIcc 0 τ,
        HasDerivAt (virial m r v) (2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hτ.le] at ht
      exact hasDerivAt_virial m r v a F t (hr t ht.1) (hv t ht.1) (hF t ht.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint τ hτ.le)]
    have hdiff : |virial m r v τ - virial m r v 0| ≤ 2 * C := by
      have h1 := abs_sub (virial m r v τ) (virial m r v 0)
      linarith [hC τ hτ.le, hC 0 le_rfl]
    have h2 := (abs_le.mp hdiff).2
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h2 hτ.le

/-- **Clausius virial theorem** for bounded positions and velocities on `[0, ∞)`. -/
theorem clausius_virial_theorem_of_bounded {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (m : ι → ℝ) (r v a F : ι → ℝ → E)
    (hr : ∀ t ≥ 0, ∀ i, HasDerivAt (r i) (v i t) t)
    (hv : ∀ t ≥ 0, ∀ i, HasDerivAt (v i) (a i t) t)
    (hF : ∀ t ≥ 0, ∀ i, F i t = m i • a i t)
    (hint : ∀ τ ≥ 0,
      IntervalIntegrable (fun t => 2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t))
        volume 0 τ)
    (hbdd_r : ∃ R : ℝ, ∀ t ≥ 0, ∀ i, ‖r i t‖ ≤ R)
    (hbdd_v : ∃ V : ℝ, ∀ t ≥ 0, ∀ i, ‖v i t‖ ≤ V) :
    Tendsto (fun τ : ℝ =>
        (1 / τ) * ∫ t in (0 : ℝ)..τ, (2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t)))
      atTop (nhds 0) := by
  obtain ⟨R, hR⟩ := hbdd_r
  obtain ⟨V, hV⟩ := hbdd_v
  refine clausius_virial_theorem m r v a F hr hv hF hint ⟨∑ i, |m i| * (R * V), fun t ht => ?_⟩
  dsimp [virial]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have hcs : |inner ℝ (r i t) (v i t)| ≤ ‖r i t‖ * ‖v i t‖ := abs_real_inner_le_norm _ _
  have hmul : ‖r i t‖ * ‖v i t‖ ≤ R * V :=
    mul_le_mul (hR t ht i) (hV t ht i) (norm_nonneg _) ((norm_nonneg _).trans (hR t ht i))
  exact mul_le_mul_of_nonneg_left (hcs.trans hmul) (abs_nonneg _)

/-- **Euler's homogeneous function theorem** for a differentiable potential `V : (ι → E) → ℝ`
homogeneous of degree `k : ℝ`: if `V` has Fréchet derivative
`∑ i, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i)` at `x`, then
`∑ i, inner ℝ (x i) (g i) = k * V x`. -/
theorem euler_homogeneous {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (V : (ι → E) → ℝ) (k : ℝ) (x g : ι → E)
    (hhom : ∀ s : ℝ, 0 < s → V (s • x) = s ^ k * V x)
    (hV : HasFDerivAt V (∑ i, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i)) x) :
    ∑ i, inner ℝ (x i) (g i) = k * V x := by
  have hray : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hlhs : HasDerivAt (fun s : ℝ => V (s • x)) (∑ i, inner ℝ (x i) (g i)) 1 := by
    have hV' : HasFDerivAt V
        (∑ i, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i)) ((1 : ℝ) • x) := by
      simpa using hV
    have hcomp := hV'.comp_hasDerivAt (1 : ℝ) hray
    have hval : (∑ i, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i)) x =
        ∑ i, inner ℝ (x i) (g i) := by
      have hsum : ∀ (s : Finset ι),
          (∑ i ∈ s, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i)) x =
            ∑ i ∈ s, inner ℝ (x i) (g i) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp [ih, real_inner_comm]
      exact hsum Finset.univ
    rwa [hval] at hcomp
  have hrhs : HasDerivAt (fun s : ℝ => s ^ k * V x) (k * V x) 1 := by
    have hpow := (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero) (p := k)
    have hmul := hpow.mul_const (V x)
    simpa using hmul
  have heq : (fun s : ℝ => V (s • x)) =ᶠ[𝓝 (1 : ℝ)] fun s : ℝ => s ^ k * V x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    exact hhom s hs
  exact (hrhs.congr_of_eventuallyEq heq).unique hlhs |>.symm

/-- **Virial theorem** for a degree-`k` homogeneous conservative potential `V`: if the forces are
`F i t = -(g i t)` where `g · t` is the gradient of `V` at `r · t` and the virial is bounded on
`[0, ∞)`, then the long-time average `(1 / τ) * ∫ t in 0..τ, (2 * T(t) - k * V(r(t)))` converges
to `0` as `τ → ∞`. -/
theorem virial_theorem_homogeneous {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (m : ι → ℝ) (r v a : ι → ℝ → E) (V : (ι → E) → ℝ) (k : ℝ) (g : ℝ → ι → E)
    (hhom : ∀ x : ι → E, ∀ s : ℝ, 0 < s → V (s • x) = s ^ k * V x)
    (hV : ∀ t ≥ 0, HasFDerivAt V
      (∑ i, (innerSL ℝ (g t i)).comp (ContinuousLinearMap.proj i)) (fun i => r i t))
    (hr : ∀ t ≥ 0, ∀ i, HasDerivAt (r i) (v i t) t)
    (hv : ∀ t ≥ 0, ∀ i, HasDerivAt (v i) (a i t) t)
    (hnewton : ∀ t ≥ 0, ∀ i, m i • a i t = -(g t i))
    (hint : ∀ τ ≥ 0,
      IntervalIntegrable (fun t => 2 * kineticEnergy m v t - k * V (fun i => r i t)) volume 0 τ)
    (hbdd : ∃ C : ℝ, ∀ t ≥ 0, |virial m r v t| ≤ C) :
    Tendsto (fun τ : ℝ =>
        (1 / τ) * ∫ t in (0 : ℝ)..τ, (2 * kineticEnergy m v t - k * V (fun i => r i t)))
      atTop (nhds 0) := by
  let F : ι → ℝ → E := fun i t => -(g t i)
  have hforce : ∀ t ≥ 0, ∑ i, inner ℝ (r i t) (F i t) = -(k * V (fun i => r i t)) := by
    intro t ht
    have heul := euler_homogeneous V k (fun i => r i t) (g t) (hhom _) (hV t ht)
    dsimp [F]
    simp only [inner_neg_right, Finset.sum_neg_distrib, heul]
  have hclaus := clausius_virial_theorem m r v a F hr hv
    (fun t ht i => (hnewton t ht i).symm)
    (fun τ hτ => by
      refine (hint τ hτ).congr fun t ht => ?_
      rw [Set.uIoc_of_le hτ] at ht
      rw [hforce t ht.1.le, sub_eq_add_neg])
    hbdd
  refine hclaus.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hτ] at ht
  rw [hforce t ht.1, sub_eq_add_neg]

/-- **Virial theorem** (time-average equation `2 * ⟨T⟩ = k * ⟨V⟩`): under the hypotheses of
`virial_theorem_homogeneous`, if the long-time averages of kinetic energy `T_avg` and potential
energy `V_avg` exist, then `2 * T_avg = k * V_avg`. -/
theorem virial_time_average_eq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (m : ι → ℝ) (r v a : ι → ℝ → E) (V : (ι → E) → ℝ) (k : ℝ) (g : ℝ → ι → E)
    {T_avg V_avg : ℝ}
    (hhom : ∀ x : ι → E, ∀ s : ℝ, 0 < s → V (s • x) = s ^ k * V x)
    (hV : ∀ t ≥ 0, HasFDerivAt V
      (∑ i, (innerSL ℝ (g t i)).comp (ContinuousLinearMap.proj i)) (fun i => r i t))
    (hr : ∀ t ≥ 0, ∀ i, HasDerivAt (r i) (v i t) t)
    (hv : ∀ t ≥ 0, ∀ i, HasDerivAt (v i) (a i t) t)
    (hnewton : ∀ t ≥ 0, ∀ i, m i • a i t = -(g t i))
    (hintT : ∀ τ ≥ 0, IntervalIntegrable (kineticEnergy m v) volume 0 τ)
    (hintV : ∀ τ ≥ 0, IntervalIntegrable (fun t => V (fun i => r i t)) volume 0 τ)
    (hbdd : ∃ C : ℝ, ∀ t ≥ 0, |virial m r v t| ≤ C)
    (hTavg : Tendsto (fun τ : ℝ => (1 / τ) * ∫ t in (0 : ℝ)..τ, kineticEnergy m v t)
      atTop (nhds T_avg))
    (hVavg : Tendsto (fun τ : ℝ => (1 / τ) * ∫ t in (0 : ℝ)..τ, V (fun i => r i t))
      atTop (nhds V_avg)) :
    2 * T_avg = k * V_avg := by
  have hint : ∀ τ ≥ 0,
      IntervalIntegrable (fun t => 2 * kineticEnergy m v t - k * V (fun i => r i t)) volume 0 τ :=
    fun τ hτ => ((hintT τ hτ).const_mul 2).sub ((hintV τ hτ).const_mul k)
  have hzero := virial_theorem_homogeneous m r v a V k g hhom hV hr hv hnewton hint hbdd
  have hdiff : Tendsto (fun τ : ℝ =>
      (1 / τ) * ∫ t in (0 : ℝ)..τ, (2 * kineticEnergy m v t - k * V (fun i => r i t)))
      atTop (nhds (2 * T_avg - k * V_avg)) := by
    have hcomb := (hTavg.const_mul 2).sub (hVavg.const_mul k)
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    rw [intervalIntegral.integral_sub ((hintT τ hτ).const_mul 2) ((hintV τ hτ).const_mul k),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have h0 : 2 * T_avg - k * V_avg = 0 := tendsto_nhds_unique hdiff hzero
  linarith

/-- **Virial theorem** (periodic motion in a degree-`k` homogeneous potential):
`2 * ∫ t in 0..P, T(t) = k * ∫ t in 0..P, V(r(t))`. -/
theorem virial_periodic_homogeneous {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (m : ι → ℝ) (r v a : ι → ℝ → E) (V : (ι → E) → ℝ) (k : ℝ) (g : ℝ → ι → E) {P : ℝ}
    (hP : 0 ≤ P)
    (hhom : ∀ x : ι → E, ∀ s : ℝ, 0 < s → V (s • x) = s ^ k * V x)
    (hV : ∀ t ∈ Set.uIcc 0 P, HasFDerivAt V
      (∑ i, (innerSL ℝ (g t i)).comp (ContinuousLinearMap.proj i)) (fun i => r i t))
    (hr : ∀ t ∈ Set.uIcc 0 P, ∀ i, HasDerivAt (r i) (v i t) t)
    (hv : ∀ t ∈ Set.uIcc 0 P, ∀ i, HasDerivAt (v i) (a i t) t)
    (hnewton : ∀ t ∈ Set.uIcc 0 P, ∀ i, m i • a i t = -(g t i))
    (hintT : IntervalIntegrable (kineticEnergy m v) volume 0 P)
    (hintV : IntervalIntegrable (fun t => V (fun i => r i t)) volume 0 P)
    (hper_r : ∀ i, r i P = r i 0) (hper_v : ∀ i, v i P = v i 0) :
    2 * ∫ t in (0 : ℝ)..P, kineticEnergy m v t =
      k * ∫ t in (0 : ℝ)..P, V (fun i => r i t) := by
  let F : ι → ℝ → E := fun i t => -(g t i)
  have hforce : ∀ t ∈ Set.uIcc 0 P, ∑ i, inner ℝ (r i t) (F i t) = -(k * V (fun i => r i t)) := by
    intro t ht
    have heul := euler_homogeneous V k (fun i => r i t) (g t) (hhom _) (hV t ht)
    dsimp [F]
    simp only [inner_neg_right, Finset.sum_neg_distrib, heul]
  have hint_sub : IntervalIntegrable
      (fun t => 2 * kineticEnergy m v t - k * V (fun i => r i t)) volume 0 P :=
    (hintT.const_mul 2).sub (hintV.const_mul k)
  have hper := clausius_virial_periodic m r v a F hr hv
    (fun t ht i => (hnewton t ht i).symm)
    (hint_sub.congr fun t ht => by
      have ht' : t ∈ Set.uIcc 0 P := by
        rw [Set.uIoc_of_le hP] at ht
        rw [Set.uIcc_of_le hP]
        exact ⟨ht.1.le, ht.2⟩
      rw [hforce t ht', sub_eq_add_neg])
    hper_r hper_v
  have h0 : ∫ t in (0 : ℝ)..P, (2 * kineticEnergy m v t - k * V (fun i => r i t)) = 0 := by
    have heq :
        ∫ t in (0 : ℝ)..P, (2 * kineticEnergy m v t - k * V (fun i => r i t)) =
          ∫ t in (0 : ℝ)..P, (2 * kineticEnergy m v t + ∑ i, inner ℝ (r i t) (F i t)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [hforce t ht, sub_eq_add_neg]
    exact heq.trans hper
  have hsplit :
      ∫ t in (0 : ℝ)..P, (2 * kineticEnergy m v t - k * V (fun i => r i t)) =
        2 * (∫ t in (0 : ℝ)..P, kineticEnergy m v t) -
          k * (∫ t in (0 : ℝ)..P, V (fun i => r i t)) := by
    rw [intervalIntegral.integral_sub (hintT.const_mul 2) (hintV.const_mul k),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

end

end Virial
