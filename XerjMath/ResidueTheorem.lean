module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Cauchy's Residue Theorem

This file formalizes Cauchy's residue theorem for a function `f : ℂ → ℂ` on a closed disk
`Metric.closedBall c R`: if `f` is continuous on `closedBall c R \ S` and complex differentiable
on `ball c R \ S` for a finite set of interior singularities `S ⊆ ball c R`, and near each
`a ∈ S`, `f(z) - ∑_{m=1}^{N_a} c_{a,m} (z - a)^{-m}` extends analytically to `a`, then
`∮ z in C(c, R), f z = (2 * π * I) * ∑ a ∈ S, c_{a,1}`.

## Main declarations

* `ResidueTheorem.principalPart`: the finite Laurent principal part
  `∑ m ∈ Finset.range N, coeff (m + 1) / (z - a) ^ (m + 1)`.
* `ResidueTheorem.HasPoleExpansion`: `f z - principalPart N coeff a z` agrees on a punctured
  neighborhood of `a` with a function analytic at `a`.
* `ResidueTheorem.circleIntegral_principalPart`: the circle integral of `principalPart N coeff a`
  around `C(c, R)` for `a ∈ ball c R`.
* `ResidueTheorem.cauchy_residue_theorem`: Cauchy's residue theorem on `closedBall c R`.
-/

open Complex Metric Filter Topology

namespace ResidueTheorem

public section

/-- The principal part of order `N` at `a` with coefficients `coeff 1, ..., coeff N`:
`∑_{m=1}^{N} coeff m / (z - a)^m`. -/
noncomputable def principalPart (N : ℕ) (coeff : ℕ → ℂ) (a z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, coeff (m + 1) / (z - a) ^ (m + 1)

/-- `f` has a pole expansion of order at most `N` at `a` with coefficients `coeff` if
`f z - principalPart N coeff a z` extends analytically to `a`. -/
def HasPoleExpansion (f : ℂ → ℂ) (a : ℂ) (N : ℕ) (coeff : ℕ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧ ∀ᶠ z in 𝓝[≠] a, f z - principalPart N coeff a z = h z

lemma differentiableAt_principalPart {N : ℕ} {coeff : ℕ → ℂ} {a z : ℂ} (hz : z ≠ a) :
    DifferentiableAt ℂ (principalPart N coeff a) z := by
  unfold principalPart
  refine DifferentiableAt.fun_sum fun m _ => ?_
  refine (differentiableAt_const _).div ?_ (pow_ne_zero _ (sub_ne_zero.mpr hz))
  exact by fun_prop

lemma continuousAt_principalPart {N : ℕ} {coeff : ℕ → ℂ} {a z : ℂ} (hz : z ≠ a) :
    ContinuousAt (principalPart N coeff a) z :=
  (differentiableAt_principalPart hz).continuousAt

lemma circleIntegrable_one_div_sub_pow {c a : ℂ} {R : ℝ} (ha : a ∈ ball c R) (k : ℕ) :
    CircleIntegrable (fun z => (1 : ℂ) / (z - a) ^ k) c R := by
  refine ContinuousOn.circleIntegrable' ?_
  intro z hz
  have hne : z - a ≠ 0 := by
    intro h0
    have hza : z = a := sub_eq_zero.mp h0
    rw [hza] at hz
    have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg _) (by simpa [mem_ball, dist_eq_norm] using ha)
    rw [mem_sphere_iff_norm, abs_of_pos hR_pos] at hz
    rw [mem_ball, dist_eq_norm] at ha
    linarith
  exact (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow k)
    (pow_ne_zero _ hne)).continuousWithinAt

lemma circleIntegrable_principalPart {c a : ℂ} {R : ℝ} (ha : a ∈ ball c R)
    (N : ℕ) (coeff : ℕ → ℂ) :
    CircleIntegrable (principalPart N coeff a) c R := by
  unfold principalPart
  refine CircleIntegrable.fun_sum (Finset.range N) fun m _ => ?_
  have h : (fun z => coeff (m + 1) / (z - a) ^ (m + 1)) =
      (fun z => coeff (m + 1) * ((1 : ℂ) / (z - a) ^ (m + 1))) := by
    ext z; ring
  rw [h]
  exact (circleIntegrable_one_div_sub_pow ha (m + 1)).const_mul _

lemma circleIntegral_one_div_sub_eq {c a : ℂ} {R : ℝ} (ha : a ∈ ball c R) :
    (∮ z in C(c, R), (1 : ℂ) / (z - a)) = 2 * Real.pi * I := by
  have hd : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (closedBall c R) :=
    differentiableOn_const 1
  have h := hd.circleIntegral_one_div_sub_pow_smul 0 ha
  simpa using h

lemma circleIntegral_one_div_sub_pow_succ_eq_zero {c a : ℂ} {R : ℝ} (ha : a ∈ ball c R)
    (m : ℕ) :
    (∮ z in C(c, R), (1 : ℂ) / (z - a) ^ (m + 2)) = 0 := by
  have hd : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (closedBall c R) :=
    differentiableOn_const 1
  have h := hd.circleIntegral_one_div_sub_pow_smul (m + 1) ha
  simp only [smul_eq_mul, one_div, mul_one, iteratedDeriv_succ', deriv_const'] at h
  simpa [iteratedDeriv_const_zero] using h

/-- The circle integral of `principalPart N coeff a` around `C(c, R)` for `a ∈ ball c R`
is `(2 * π * I) * coeff 1` when `1 ≤ N` (and `0` when `N = 0`). -/
theorem circleIntegral_principalPart {c a : ℂ} {R : ℝ} (ha : a ∈ ball c R)
    (N : ℕ) (coeff : ℕ → ℂ) :
    (∮ z in C(c, R), principalPart N coeff a z) =
      (2 * Real.pi * I) * (if 1 ≤ N then coeff 1 else 0) := by
  unfold principalPart
  have hint : ∀ m ∈ Finset.range N,
      CircleIntegrable (fun z => coeff (m + 1) / (z - a) ^ (m + 1)) c R := by
    intro m _
    have h : (fun z => coeff (m + 1) / (z - a) ^ (m + 1)) =
        (fun z => coeff (m + 1) * ((1 : ℂ) / (z - a) ^ (m + 1))) := by
      ext z; ring
    rw [h]
    exact (circleIntegrable_one_div_sub_pow ha (m + 1)).const_mul _
  rw [circleIntegral.integral_fun_sum hint]
  cases N with
  | zero => simp
  | succ N' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.reduceLeDiff, ↓reduceIte, zero_add, pow_one]
    have h0 : (∮ z in C(c, R), coeff 1 / (z - a)) = (2 * Real.pi * I) * coeff 1 := by
      have hmul : (fun z => coeff 1 / (z - a)) = fun z => coeff 1 * ((1 : ℂ) / (z - a)) := by
        ext z; ring
      rw [hmul, circleIntegral.integral_const_mul, circleIntegral_one_div_sub_eq ha, mul_comm]
    have hrest : ∑ k ∈ Finset.range N', (∮ z in C(c, R), coeff (k + 2) / (z - a) ^ (k + 2)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hmul : (fun z => coeff (k + 2) / (z - a) ^ (k + 2)) =
          fun z => coeff (k + 2) * ((1 : ℂ) / (z - a) ^ (k + 2)) := by
        ext z; ring
      rw [hmul, circleIntegral.integral_const_mul,
        circleIntegral_one_div_sub_pow_succ_eq_zero ha k, mul_zero]
    rw [hrest, zero_add, h0]

private lemma continuousAt_finset_sum' {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (z : ℂ)
    (h : ∀ i ∈ s, ContinuousAt (F i) z) : ContinuousAt (fun w => ∑ i ∈ s, F i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Cauchy's residue theorem** on a closed disk (general order `N : ℂ → ℕ`). -/
theorem cauchy_residue_theorem_general {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    {S : Finset ℂ} (hS : ∀ a ∈ S, a ∈ ball c R)
    {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (closedBall c R \ (S : Set ℂ)))
    (hf_diff : ∀ z ∈ ball c R \ (S : Set ℂ), DifferentiableAt ℂ f z)
    (N : ℂ → ℕ) (coeff : ℂ → ℕ → ℂ)
    (hpole : ∀ a ∈ S, HasPoleExpansion f a (N a) (coeff a)) :
    (∮ z in C(c, R), f z) =
      (2 * Real.pi * I) * ∑ a ∈ S, (if 1 ≤ N a then coeff a 1 else 0) := by
  classical
  choose h h_anal h_eq using fun a (ha : a ∈ S) => hpole a ha
  let g : ℂ → ℂ := fun z => f z - ∑ a ∈ S, principalPart (N a) (coeff a) a z
  let G : ℂ → ℂ := fun z =>
    if hz : z ∈ S then h z hz z - ∑ b ∈ S.erase z, principalPart (N b) (coeff b) b z else g z
  have hG_eq_on_sphere : ∀ z ∈ sphere c R, G z = g z := by
    intro z hz
    have hz_not_mem : z ∉ S := by
      intro hzS
      have hball := hS z hzS
      rw [mem_ball, dist_eq_norm] at hball
      rw [mem_sphere_iff_norm] at hz
      linarith
    simp [G, hz_not_mem]
  have hG_cont : ContinuousOn G (closedBall c R) := by
    intro z hz
    by_cases hzS : z ∈ S
    · have h1 : ContinuousAt (fun w => h z hzS w - ∑ b ∈ S.erase z, principalPart (N b) (coeff b) b w) z := by
        refine (h_anal z hzS).continuousAt.sub ?_
        refine continuousAt_finset_sum' (S.erase z) _ z fun b hb => ?_
        exact continuousAt_principalPart (Finset.ne_of_mem_erase hb).symm
      have h_ev : ∀ᶠ w in 𝓝[≠] z,
          G w = h z hzS w - ∑ b ∈ S.erase z, principalPart (N b) (coeff b) b w := by
        have hopen : IsOpen (((S.erase z : Finset ℂ) : Set ℂ)ᶜ) :=
          (Finset.finite_toSet _).isClosed.isOpen_compl
        have h_ev_nhds : ∀ᶠ w in 𝓝[≠] z, w ∉ S := by
          have hz_mem : z ∈ (((S.erase z : Finset ℂ) : Set ℂ)ᶜ) := by simp
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hz_mem), self_mem_nhdsWithin]
            with w hw1 hw2
          intro hwS
          exact hw1 (Finset.mem_erase.mpr ⟨hw2, hwS⟩)
        filter_upwards [h_eq z hzS, h_ev_nhds] with w hw_eq hw_notS
        have hGw : G w = g w := by simp [G, hw_notS]
        rw [hGw]
        simp only [g]
        rw [← Finset.add_sum_erase S _ hzS]
        linear_combination hw_eq
      have hG_at_z : G z = h z hzS z - ∑ b ∈ S.erase z, principalPart (N b) (coeff b) b z := by
        simp [G, hzS]
      have hcont_within : ContinuousWithinAt G ({z}ᶜ) z :=
        h1.continuousWithinAt.congr_of_eventuallyEq h_ev hG_at_z
      have hcont_at : ContinuousAt G z := by
        rw [← continuousWithinAt_compl_self]
        exact hcont_within
      exact hcont_at.continuousWithinAt
    · have hopen_compl : IsOpen ((S : Set ℂ)ᶜ) := (Finset.finite_toSet S).isClosed.isOpen_compl
      have h_eq_nhds : ∀ᶠ w in 𝓝 z, G w = g w := by
        filter_upwards [hopen_compl.mem_nhds hzS] with w hw
        have hw' : w ∉ S := hw
        simp [G, hw']
      have hg_cont : ContinuousWithinAt g (closedBall c R) z := by
        have hf_c : ContinuousWithinAt f (closedBall c R \ (S : Set ℂ)) z :=
          hf_cont z ⟨hz, hzS⟩
        have hf_c' : ContinuousWithinAt f (closedBall c R) z := by
          have hmem : closedBall c R \ (S : Set ℂ) ∈ 𝓝[closedBall c R] z :=
            inter_mem_nhdsWithin _ (hopen_compl.mem_nhds hzS)
          exact hf_c.mono_left (le_inf inf_le_left (le_principal_iff.mpr hmem))
        refine hf_c'.fun_sub ?_
        refine ContinuousAt.continuousWithinAt (continuousAt_finset_sum' S _ z fun b hb => ?_)
        exact continuousAt_principalPart (fun hzb => hzS (hzb ▸ hb))
      exact hg_cont.congr_of_eventuallyEq (nhdsWithin_le_nhds h_eq_nhds) (by simp [G, hzS])
  have hG_diff : ∀ z ∈ ball c R \ (S : Set ℂ), DifferentiableAt ℂ G z := by
    intro z ⟨hz_ball, hzS⟩
    have hopen_compl : IsOpen ((S : Set ℂ)ᶜ) := (Finset.finite_toSet S).isClosed.isOpen_compl
    have h_eq_nhds : G =ᶠ[𝓝 z] g := by
      filter_upwards [hopen_compl.mem_nhds hzS] with w hw
      have hw' : w ∉ S := hw
      simp [G, hw']
    have hg_diff : DifferentiableAt ℂ g z := by
      refine (hf_diff z ⟨hz_ball, hzS⟩).fun_sub ?_
      refine DifferentiableAt.fun_sum fun b hb => ?_
      exact differentiableAt_principalPart (fun hzb => hzS (hzb ▸ hb))
    exact hg_diff.congr_of_eventuallyEq h_eq_nhds
  have hG_int_zero : (∮ z in C(c, R), G z) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hR (Finset.countable_toSet S)
      hG_cont hG_diff
  have hg_int_zero : (∮ z in C(c, R), g z) = 0 := by
    rw [← hG_int_zero]
    exact circleIntegral.integral_congr hR fun z hz => (hG_eq_on_sphere z hz).symm
  have hf_int : CircleIntegrable f c R := by
    refine ContinuousOn.circleIntegrable' ?_
    intro z hz
    rw [abs_of_nonneg hR] at hz
    have hz_cb : z ∈ closedBall c R := sphere_subset_closedBall hz
    have hz_notS : z ∉ S := fun hzS => by
      have hball := hS z hzS
      rw [mem_ball, dist_eq_norm] at hball
      rw [mem_sphere_iff_norm] at hz
      linarith
    have hopen_compl : IsOpen ((S : Set ℂ)ᶜ) := (Finset.finite_toSet S).isClosed.isOpen_compl
    have hmem : closedBall c R \ (S : Set ℂ) ∈ 𝓝[sphere c |R|] z := by
      rw [abs_of_nonneg hR]
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (hopen_compl.mem_nhds hz_notS))
        fun w ⟨hw1, hw2⟩ => ⟨sphere_subset_closedBall hw1, hw2⟩
    exact (hf_cont z ⟨hz_cb, hz_notS⟩).mono_left (le_inf inf_le_left (le_principal_iff.mpr hmem))
  have hP_int : CircleIntegrable (fun z => ∑ a ∈ S, principalPart (N a) (coeff a) a z) c R :=
    CircleIntegrable.fun_sum S fun a ha => circleIntegrable_principalPart (hS a ha) (N a) (coeff a)
  have hsub : (∮ z in C(c, R), g z) =
      (∮ z in C(c, R), f z) - ∮ z in C(c, R), ∑ a ∈ S, principalPart (N a) (coeff a) a z :=
    circleIntegral.integral_sub hf_int hP_int
  rw [hg_int_zero, eq_comm, sub_eq_zero] at hsub
  rw [hsub, circleIntegral.integral_fun_sum fun a ha =>
    circleIntegrable_principalPart (hS a ha) (N a) (coeff a)]
  have hsum : ∑ a ∈ S, (∮ z in C(c, R), principalPart (N a) (coeff a) a z) =
      ∑ a ∈ S, (2 * Real.pi * I) * (if 1 ≤ N a then coeff a 1 else 0) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    exact circleIntegral_principalPart (hS a ha) (N a) (coeff a)
  rw [hsum, ← Finset.mul_sum]

/-- **Cauchy's residue theorem** on a closed disk `closedBall c R`:
for `f : ℂ → ℂ` continuous on `closedBall c R \ S` and complex differentiable on `ball c R \ S`,
with finite interior singularities `S ⊆ ball c R` where `f z - ∑_{m=1}^{N a} coeff a m (z - a)^{-m}`
extends analytically to `a` (`1 ≤ N a`), the circle integral is `(2 * π * I) * ∑ a ∈ S, coeff a 1`. -/
theorem cauchy_residue_theorem {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    {S : Finset ℂ} (hS : ∀ a ∈ S, a ∈ ball c R)
    {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (closedBall c R \ (S : Set ℂ)))
    (hf_diff : ∀ z ∈ ball c R \ (S : Set ℂ), DifferentiableAt ℂ f z)
    (N : ℂ → ℕ) (hN : ∀ a ∈ S, 1 ≤ N a) (coeff : ℂ → ℕ → ℂ)
    (hpole : ∀ a ∈ S, HasPoleExpansion f a (N a) (coeff a)) :
    (∮ z in C(c, R), f z) = (2 * Real.pi * I) * ∑ a ∈ S, coeff a 1 := by
  rw [cauchy_residue_theorem_general hR hS hf_cont hf_diff N coeff hpole]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  simp [hN a ha]

end

end ResidueTheorem
