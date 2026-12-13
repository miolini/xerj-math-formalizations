module

public import Mathlib

/-!
# Stone's Theorem on One-Parameter Unitary Groups

This file formalizes **Stone's theorem** for strongly continuous one-parameter unitary groups
`U : ℝ → (H →L[ℂ] H)` on a complex Hilbert space `H`.

Given a strongly continuous one-parameter unitary group `U` (satisfying `U 0 = 1`,
`U (s + t) = (U s).comp (U t)`, `⟪U t x, U t y⟫_ℂ = ⟪x, y⟫_ℂ`, and `t ↦ U t x` continuous),
we define its infinitesimal generator `generator U x = (-Complex.I) • deriv (fun t => U t x) 0`
on the domain `domain U = {x : H | ∃ y, HasDerivAt (fun t => U t x) y 0}` and prove:

1. `StoneUnitaryGroup.domain_dense`: `domain U` is dense in `H`.
2. `StoneUnitaryGroup.generator_symmetric`: `generator U` is symmetric on `domain U`.
3. `StoneUnitaryGroup.hasDerivAt_unitary_of_mem_domain`: `domain U` is `U t`-invariant,
   `U t (generator U x) = generator U (U t x)`, and `(d/dt) U t x = i • U t (generator U x)`.
4. `StoneUnitaryGroup.generator_selfAdjoint_range`: `range (A - i I) = H` and
   `range (A + i I) = H` on `domain U` (essential/genuine self-adjointness).
-/

@[expose] public section

namespace StoneUnitaryGroup

open MeasureTheory Filter Topology
open scoped InnerProductSpace

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The domain of the infinitesimal generator of a one-parameter group `U : ℝ → (H →L[ℂ] H)`. -/
def domain (U : ℝ → H →L[ℂ] H) : Submodule ℂ H where
  carrier := {x : H | ∃ y : H, HasDerivAt (fun t : ℝ => U t x) y 0}
  zero_mem' := ⟨0, by simpa using hasDerivAt_const (0 : ℝ) (0 : H)⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    refine ⟨y₁ + y₂, ?_⟩
    have h : HasDerivAt (fun t : ℝ => U t x₁ + U t x₂) (y₁ + y₂) 0 := hy₁.add hy₂
    simpa only [map_add] using h
  smul_mem' := by
    rintro c x ⟨y, hy⟩
    refine ⟨c • y, ?_⟩
    have h : HasDerivAt (fun t : ℝ => c • U t x) (c • y) 0 := hy.const_smul c
    simpa only [map_smul] using h

/-- The infinitesimal generator `A x = (-i) • (d/dt)|_{t=0} U(t) x`. -/
noncomputable def generator (U : ℝ → H →L[ℂ] H) (x : H) : H :=
  (-Complex.I) • deriv (fun t : ℝ => U t x) 0

lemma hasDerivAt_generator {U : ℝ → H →L[ℂ] H} {x : H} (hx : x ∈ domain U) :
    HasDerivAt (fun t : ℝ => U t x) (Complex.I • generator U x) 0 := by
  obtain ⟨y, hy⟩ := hx
  have h_eq : Complex.I • generator U x = y := by
    rw [generator, hy.deriv, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rwa [h_eq]

lemma generator_add {U : ℝ → H →L[ℂ] H} {x₁ x₂ : H}
    (hx₁ : x₁ ∈ domain U) (hx₂ : x₂ ∈ domain U) :
    generator U (x₁ + x₂) = generator U x₁ + generator U x₂ := by
  have h1 := hasDerivAt_generator hx₁
  have h2 := hasDerivAt_generator hx₂
  have h12 : HasDerivAt (fun t : ℝ => U t (x₁ + x₂))
      (Complex.I • generator U x₁ + Complex.I • generator U x₂) 0 := by
    have h : HasDerivAt (fun t : ℝ => U t x₁ + U t x₂)
        (Complex.I • generator U x₁ + Complex.I • generator U x₂) 0 := h1.add h2
    simpa only [map_add] using h
  rw [generator, h12.deriv, ← smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

lemma generator_smul {U : ℝ → H →L[ℂ] H} (c : ℂ) {x : H} (hx : x ∈ domain U) :
    generator U (c • x) = c • generator U x := by
  have h := hasDerivAt_generator hx
  have hc : HasDerivAt (fun t : ℝ => U t (c • x)) (c • (Complex.I • generator U x)) 0 := by
    have h' : HasDerivAt (fun t : ℝ => c • U t x) (c • (Complex.I • generator U x)) 0 :=
      h.const_smul c
    simpa only [map_smul] using h'
  rw [generator, hc.deriv, smul_comm c Complex.I, smul_smul, neg_mul, Complex.I_mul_I,
    neg_neg, one_smul]

end Definitions

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Time-invariance and differentiability along the flow**: for `x ∈ domain U` and any `t : ℝ`,
`U t x ∈ domain U`, `U t (generator U x) = generator U (U t x)`, and
`(d/ds) U s x |_{s = t} = i • U t (generator U x)`. -/
theorem hasDerivAt_unitary_of_mem_domain (U : ℝ → H →L[ℂ] H)
    (hU_add : ∀ s t : ℝ, U (s + t) = (U s).comp (U t))
    {x : H} (hx : x ∈ domain U) (t : ℝ) :
    U t x ∈ domain U ∧
      HasDerivAt (fun s : ℝ => U s x) (Complex.I • U t (generator U x)) t ∧
      U t (generator U x) = generator U (U t x) := by
  have h0 : HasDerivAt (fun h : ℝ => U h x) (Complex.I • generator U x) 0 :=
    hasDerivAt_generator hx
  have h_comp : HasDerivAt (fun h : ℝ => U t (U h x)) (U t (Complex.I • generator U x)) 0 :=
    ((U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h0
  have h_eq1 : (fun h : ℝ => U t (U h x)) = fun h : ℝ => U h (U t x) := by
    ext h
    calc
      U t (U h x) = ((U t).comp (U h)) x := rfl
      _ = U (t + h) x := by rw [← hU_add t h]
      _ = U (h + t) x := by rw [add_comm]
      _ = ((U h).comp (U t)) x := by rw [hU_add h t]
      _ = U h (U t x) := rfl
  have h_eq2 : (fun h : ℝ => U t (U h x)) = fun h : ℝ => U (t + h) x := by
    ext h
    calc
      U t (U h x) = ((U t).comp (U h)) x := rfl
      _ = U (t + h) x := by rw [← hU_add t h]
  have h_Ut : HasDerivAt (fun h : ℝ => U h (U t x)) (U t (Complex.I • generator U x)) 0 := by
    rwa [← h_eq1]
  have h_mem : U t x ∈ domain U := ⟨_, h_Ut⟩
  have h_comm : U t (generator U x) = generator U (U t x) := by
    have h_gen_Ut : generator U (U t x) = (-Complex.I) • (U t (Complex.I • generator U x)) := by
      rw [generator, h_Ut.deriv]
    rw [h_gen_Ut, map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have h_shift : HasDerivAt (fun s : ℝ => U s x) (U t (Complex.I • generator U x)) t := by
    have h_comp2 : HasDerivAt (fun h : ℝ => U (t + h) x) (U t (Complex.I • generator U x)) 0 := by
      rwa [← h_eq2]
    have h_aff : HasDerivAt (fun s : ℝ => (fun h => U (t + h) x) (s - t))
        ((1 : ℝ) • U t (Complex.I • generator U x)) t :=
      h_comp2.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    simpa [add_sub_cancel] using h_aff
  rw [map_smul] at h_shift
  exact ⟨h_mem, h_shift, h_comm⟩

omit [CompleteSpace H] in
/-- **Symmetry of the generator**: for all `x, y ∈ domain U`,
`⟪generator U x, y⟫_ℂ = ⟪x, generator U y⟫_ℂ`. -/
theorem generator_symmetric (U : ℝ → H →L[ℂ] H)
    (hU_zero : U 0 = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ s t : ℝ, U (s + t) = (U s).comp (U t))
    (hU_inner : ∀ t : ℝ, ∀ x y : H, ⟪U t x, U t y⟫_ℂ = ⟪x, y⟫_ℂ)
    {x y : H} (hx : x ∈ domain U) (hy : y ∈ domain U) :
    ⟪generator U x, y⟫_ℂ = ⟪x, generator U y⟫_ℂ := by
  have hx0 : HasDerivAt (fun t : ℝ => U t x) (Complex.I • generator U x) 0 :=
    hasDerivAt_generator hx
  have hy0 : HasDerivAt (fun t : ℝ => U t y) (Complex.I • generator U y) 0 :=
    hasDerivAt_generator hy
  have hy_neg : HasDerivAt (fun t : ℝ => U (-t) y) (-(Complex.I • generator U y)) 0 := by
    simpa [Function.comp_def] using hy0.scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
  have h_lhs : HasDerivAt (fun t : ℝ => ⟪U t x, y⟫_ℂ) ⟪Complex.I • generator U x, y⟫_ℂ 0 := by
    simpa using hx0.inner (𝕜 := ℂ) (hasDerivAt_const (0 : ℝ) y)
  have h_rhs : HasDerivAt (fun t : ℝ => ⟪x, U (-t) y⟫_ℂ)
      ⟪x, -(Complex.I • generator U y)⟫_ℂ 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).inner (𝕜 := ℂ) hy_neg
  have h_fun_eq : (fun t : ℝ => ⟪U t x, y⟫_ℂ) = fun t : ℝ => ⟪x, U (-t) y⟫_ℂ := by
    ext t
    have h_inv : U t (U (-t) y) = y := by
      calc
        U t (U (-t) y) = ((U t).comp (U (-t))) y := rfl
        _ = U (t + -t) y := by rw [← hU_add t (-t)]
        _ = U 0 y := by simp
        _ = y := by simp [hU_zero]
    calc
      ⟪U t x, y⟫_ℂ = ⟪U t x, U t (U (-t) y)⟫_ℂ := by rw [h_inv]
      _ = ⟪x, U (-t) y⟫_ℂ := hU_inner t x (U (-t) y)
  rw [h_fun_eq] at h_lhs
  have h_deriv_eq := h_lhs.unique h_rhs
  simp only [inner_smul_left, inner_neg_right, inner_smul_right, Complex.conj_I] at h_deriv_eq
  have h_neg_I : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  apply mul_left_cancel₀ h_neg_I
  calc
    (-Complex.I) * ⟪generator U x, y⟫_ℂ = -(Complex.I * ⟪x, generator U y⟫_ℂ) := h_deriv_eq
    _ = (-Complex.I) * ⟪x, generator U y⟫_ℂ := by ring

/-- **Density of the domain** (Part 1 of Stone's theorem): for a strongly continuous
one-parameter group `U`, `domain U` is dense in `H`. -/
theorem domain_dense (U : ℝ → H →L[ℂ] H)
    (hU_zero : U 0 = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ s t : ℝ, U (s + t) = (U s).comp (U t))
    (hU_cont : ∀ x : H, Continuous (fun t : ℝ => U t x)) :
    Dense (domain U : Set H) := by
  rw [dense_iff_closure_eq]
  ext x
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro δ hδ
  have h_cont : Continuous (fun t : ℝ => U t x) := hU_cont x
  have h_int_deriv : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, U s x) (U 0 x) 0 :=
    intervalIntegral.integral_hasDerivAt_right (h_cont.intervalIntegrable _ _)
      (h_cont.stronglyMeasurableAtFilter _ _) h_cont.continuousAt
  have h_tendsto : Tendsto (fun ε : ℝ => (ε⁻¹ : ℝ) • ∫ s in (0 : ℝ)..ε, U s x)
      (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    have h_slope := h_int_deriv.tendsto_slope_zero
    simpa [slope, hU_zero] using h_slope
  have h_ev : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ),
      dist x ((ε⁻¹ : ℝ) • ∫ s in (0 : ℝ)..ε, U s x) < δ := by
    have h_dist := (tendsto_const_nhds (x := x)).dist h_tendsto
    rw [dist_self] at h_dist
    exact h_dist.eventually (gt_mem_nhds hδ)
  have h_ev' := h_ev.and self_mem_nhdsWithin
  obtain ⟨ε, h_dist_ε, hε_ne⟩ := h_ev'.exists
  refine ⟨(ε⁻¹ : ℝ) • ∫ s in (0 : ℝ)..ε, U s x, ?_, by simpa [dist_comm] using h_dist_ε⟩
  have h_int_deriv_ε : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, U s x) (U ε x) ε :=
    intervalIntegral.integral_hasDerivAt_right (h_cont.intervalIntegrable _ _)
      (h_cont.stronglyMeasurableAtFilter _ _) h_cont.continuousAt
  have h_shift_deriv : HasDerivAt (fun h : ℝ => ∫ s in (0 : ℝ)..(ε + h), U s x) (U ε x) 0 := by
    simpa [Function.comp_def] using
      h_int_deriv_ε.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add ε) (add_zero ε).symm
  have h_diff_deriv : HasDerivAt
      (fun h : ℝ => (ε⁻¹ : ℝ) • ((∫ s in (0 : ℝ)..(ε + h), U s x) - ∫ s in (0 : ℝ)..h, U s x))
      ((ε⁻¹ : ℝ) • (U ε x - U 0 x)) 0 :=
    (h_shift_deriv.sub h_int_deriv).const_smul (ε⁻¹ : ℝ)
  refine ⟨(ε⁻¹ : ℝ) • (U ε x - U 0 x), ?_⟩
  have h_fun_eq : (fun h : ℝ => U h ((ε⁻¹ : ℝ) • ∫ s in (0 : ℝ)..ε, U s x)) =
      fun h : ℝ => (ε⁻¹ : ℝ) • ((∫ s in (0 : ℝ)..(ε + h), U s x) - ∫ s in (0 : ℝ)..h, U s x) := by
    ext h
    rw [ContinuousLinearMap.map_smul_of_tower]
    congr 1
    rw [← (U h).intervalIntegral_comp_comm (h_cont.intervalIntegrable 0 ε)]
    have h_comp_eq : (fun s : ℝ => U h (U s x)) = fun s : ℝ => U (s + h) x := by
      ext s
      calc
        U h (U s x) = ((U h).comp (U s)) x := rfl
        _ = U (h + s) x := by rw [← hU_add h s]
        _ = U (s + h) x := by rw [add_comm]
    rw [h_comp_eq, intervalIntegral.integral_comp_add_right (fun s => U s x) h, zero_add]
    exact (intervalIntegral.integral_interval_sub_left
      (h_cont.intervalIntegrable 0 (ε + h)) (h_cont.intervalIntegrable 0 h)).symm
  rwa [h_fun_eq]

private lemma integrableOn_exp_neg_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : ℝ → H →L[ℂ] H)
    (hU_inner : ∀ t : ℝ, ∀ x y : H, ⟪U t x, U t y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hU_cont : ∀ x : H, Continuous (fun t : ℝ => U t x)) (y : H) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) • U t y) (Set.Ici (-1 : ℝ)) := by
  have h_loc : LocallyIntegrableOn (fun t : ℝ => U t y) (Set.Ici (-1 : ℝ)) :=
    (hU_cont y).continuousOn.locallyIntegrableOn measurableSet_Ici
  have h_bigo : (fun t : ℝ => U t y) =O[atTop] fun t : ℝ => Real.exp (0 * t) := by
    refine Asymptotics.IsBigO.of_bound ‖y‖ ?_
    filter_upwards with t
    have h_norm : ‖U t y‖ = ‖y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp only [← inner_self_eq_norm_sq (𝕜 := ℂ), hU_inner]
    simp [h_norm]
  simpa using integrableOn_exp_neg_smul_of_isBigO_exp h_loc h_bigo (by norm_num : (0 : ℝ) < 1)

private lemma setIntegral_Ioi_sub_Ioi_eq_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}
    (hf_int : IntegrableOn f (Set.Ici (min a b))) :
    ∫ u in Set.Ioi a, f u ∂volume - ∫ u in Set.Ioi b, f u ∂volume = ∫ u in a..b, f u := by
  rcases le_total a b with hab | hba
  · have h_union : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
      ext u
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu
        by_cases hub : u ≤ b
        · exact Or.inl ⟨hu, hub⟩
        · exact Or.inr (lt_of_not_ge hub)
      · rintro (⟨hu, _⟩ | hu)
        · exact hu
        · exact hab.trans_lt hu
    have h_disj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    have h_int_ab : IntegrableOn f (Set.Ioc a b) :=
      hf_int.mono_set (fun u hu => (min_le_left a b).trans hu.1.le)
    have h_int_b : IntegrableOn f (Set.Ioi b) :=
      hf_int.mono_set (fun u hu => (min_le_left a b).trans (hab.trans hu.le))
    have h_eq : ∫ u in Set.Ioi a, f u ∂volume =
        ∫ u in Set.Ioc a b, f u ∂volume + ∫ u in Set.Ioi b, f u ∂volume := by
      rw [h_union]
      exact setIntegral_union h_disj measurableSet_Ioi h_int_ab h_int_b
    rw [h_eq, add_sub_cancel_right, intervalIntegral.integral_of_le hab]
  · have h_union : Set.Ioi b = Set.Ioc b a ∪ Set.Ioi a := by
      ext u
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu
        by_cases hua : u ≤ a
        · exact Or.inl ⟨hu, hua⟩
        · exact Or.inr (lt_of_not_ge hua)
      · rintro (⟨hu, _⟩ | hu)
        · exact hu
        · exact hba.trans_lt hu
    have h_disj : Disjoint (Set.Ioc b a) (Set.Ioi a) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    have h_int_ba : IntegrableOn f (Set.Ioc b a) :=
      hf_int.mono_set (fun u hu => (min_le_right a b).trans hu.1.le)
    have h_int_a : IntegrableOn f (Set.Ioi a) :=
      hf_int.mono_set (fun u hu => (min_le_right a b).trans (hba.trans hu.le))
    have h_eq : ∫ u in Set.Ioi b, f u ∂volume =
        ∫ u in Set.Ioc b a, f u ∂volume + ∫ u in Set.Ioi a, f u ∂volume := by
      rw [h_union]
      exact setIntegral_union h_disj measurableSet_Ioi h_int_ba h_int_a
    rw [h_eq, intervalIntegral.integral_of_ge hba]
    abel

private lemma generator_range_add_I (U : ℝ → H →L[ℂ] H)
    (hU_zero : U 0 = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ s t : ℝ, U (s + t) = (U s).comp (U t))
    (hU_inner : ∀ t : ℝ, ∀ x y : H, ⟪U t x, U t y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hU_cont : ∀ x : H, Continuous (fun t : ℝ => U t x)) :
    ∀ y : H, ∃ x ∈ domain U, generator U x + Complex.I • x = y := by
  intro y
  let g : ℝ → H := fun t => Real.exp (-t) • U t y
  have hg_int_Ici : IntegrableOn g (Set.Ici (-1 : ℝ)) :=
    integrableOn_exp_neg_unitary U hU_inner hU_cont y
  have hg_int_Ioi : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    hg_int_Ici.mono_set (fun t ht => (by norm_num : (-1 : ℝ) ≤ 0).trans (Set.mem_Ioi.mp ht).le)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp continuous_neg).smul (hU_cont y)
  let x : H := (-Complex.I) • ∫ t in Set.Ioi (0 : ℝ), g t
  have hx_deriv : HasDerivAt (fun h : ℝ => U h x) (x + Complex.I • y) 0 := by
    have h_exp : HasDerivAt (fun h : ℝ => Real.exp h) 1 0 := by
      simpa using Real.hasDerivAt_exp (0 : ℝ)
    have h_int_deriv : HasDerivAt (fun h : ℝ => ∫ u in (0 : ℝ)..h, g u) (g 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    have h_sub_deriv : HasDerivAt
        (fun h : ℝ => (∫ u in Set.Ioi (0 : ℝ), g u) - ∫ u in (0 : ℝ)..h, g u) (-g 0) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (∫ u in Set.Ioi (0 : ℝ), g u)).sub h_int_deriv using 1
      simp
    have h_smul_deriv : HasDerivAt
        (fun h : ℝ => Real.exp h •
          ((∫ u in Set.Ioi (0 : ℝ), g u) - ∫ u in (0 : ℝ)..h, g u))
        ((1 : ℝ) • ((∫ u in Set.Ioi (0 : ℝ), g u) - ∫ u in (0 : ℝ)..(0 : ℝ), g u) +
          Real.exp (0 : ℝ) • (-g 0)) 0 := by
      convert h_exp.smul h_sub_deriv using 1
      rw [add_comm]
    have h_smul_deriv' : HasDerivAt
        (fun h : ℝ => Real.exp h •
          ((∫ u in Set.Ioi (0 : ℝ), g u) - ∫ u in (0 : ℝ)..h, g u))
        ((∫ u in Set.Ioi (0 : ℝ), g u) - y) 0 := by
      simpa [g, hU_zero, sub_eq_add_neg, neg_smul, one_smul] using h_smul_deriv
    have h_full_deriv : HasDerivAt
        (fun h : ℝ => (-Complex.I) • (Real.exp h •
          ((∫ u in Set.Ioi (0 : ℝ), g u) - ∫ u in (0 : ℝ)..h, g u)))
        ((-Complex.I) • ((∫ u in Set.Ioi (0 : ℝ), g u) - y)) 0 :=
      h_smul_deriv'.const_smul (-Complex.I)
    have h_rhs_eq : (-Complex.I) • ((∫ u in Set.Ioi (0 : ℝ), g u) - y) =
        x + Complex.I • y := by
      simp only [x, smul_sub, neg_smul, sub_neg_eq_add]
    rw [h_rhs_eq] at h_full_deriv
    refine h_full_deriv.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hh
    simp only [x, map_smul]
    congr 1
    rw [← (U h).integral_comp_comm hg_int_Ioi]
    have h_eq_integrand : (fun t : ℝ => U h (g t)) = fun t : ℝ => Real.exp h • g (t + h) := by
      ext t
      simp only [g, ContinuousLinearMap.map_smul_of_tower, smul_smul]
      have h_exp_eq : Real.exp (-t) = Real.exp h * Real.exp (-(t + h)) := by
        rw [← Real.exp_add]
        ring_nf
      have h_U_eq : U h (U t y) = U (t + h) y := by
        calc
          U h (U t y) = ((U h).comp (U t)) y := rfl
          _ = U (h + t) y := by rw [← hU_add h t]
          _ = U (t + h) y := by rw [add_comm]
      rw [h_U_eq, h_exp_eq, mul_smul]
    have h_shift : ∫ t in Set.Ioi (0 : ℝ), g (t + h) = ∫ u in Set.Ioi h, g u := by
      have h_ind : (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun s => g (s + h)) t) =
          fun t : ℝ => (Set.Ioi h).indicator g (t + h) := by
        ext t
        by_cases ht : 0 < t
        · have hth : h < t + h := by linarith
          simp [ht, hth]
        · have hth : ¬ h < t + h := by linarith
          simp [ht, hth]
      rw [← integral_indicator measurableSet_Ioi, h_ind,
        integral_add_right_eq_self (fun u => (Set.Ioi h).indicator g u) h,
        integral_indicator measurableSet_Ioi]
    have h_sub_Ioi : ∫ u in Set.Ioi h, g u ∂volume =
        (∫ u in Set.Ioi (0 : ℝ), g u ∂volume) - ∫ u in (0 : ℝ)..h, g u := by
      have h_int_min : IntegrableOn g (Set.Ici (min 0 h)) :=
        hg_int_Ici.mono_set (fun u hu => by
          have : (-1 : ℝ) ≤ min 0 h := le_min (by norm_num) hh.1.le
          exact this.trans hu)
      have h_sub := setIntegral_Ioi_sub_Ioi_eq_interval h_int_min
      rw [← h_sub]
      abel
    rw [h_eq_integrand, integral_smul, h_shift, h_sub_Ioi]
  refine ⟨x, ⟨_, hx_deriv⟩, ?_⟩
  simp only [generator, hx_deriv.deriv, x, smul_add, smul_smul, mul_neg, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul]
  norm_num

/-- **Self-adjointness (deficiency indices `(0, 0)`)**: for a strongly continuous
one-parameter unitary group `U`, both `A - i I` and `A + i I` are surjective onto `H`. -/
theorem generator_selfAdjoint_range (U : ℝ → H →L[ℂ] H)
    (hU_zero : U 0 = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ s t : ℝ, U (s + t) = (U s).comp (U t))
    (hU_inner : ∀ t : ℝ, ∀ x y : H, ⟪U t x, U t y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hU_cont : ∀ x : H, Continuous (fun t : ℝ => U t x)) :
    (∀ y : H, ∃ x ∈ domain U, generator U x - Complex.I • x = y) ∧
    (∀ y : H, ∃ x ∈ domain U, generator U x + Complex.I • x = y) := by
  refine ⟨fun y => ?_, generator_range_add_I U hU_zero hU_add hU_inner hU_cont⟩
  let V : ℝ → H →L[ℂ] H := fun t => U (-t)
  have hV_zero : V 0 = ContinuousLinearMap.id ℂ H := by simpa [V] using hU_zero
  have hV_add : ∀ s t : ℝ, V (s + t) = (V s).comp (V t) := fun s t => by
    simp only [V, neg_add_rev, add_comm (-t) (-s)]
    exact hU_add (-s) (-t)
  have hV_inner : ∀ t : ℝ, ∀ x z : H, ⟪V t x, V t z⟫_ℂ = ⟪x, z⟫_ℂ := fun t x z =>
    hU_inner (-t) x z
  have hV_cont : ∀ x : H, Continuous (fun t : ℝ => V t x) := fun x =>
    (hU_cont x).comp continuous_neg
  obtain ⟨x, hxV, hx_eq⟩ :=
    generator_range_add_I V hV_zero hV_add hV_inner hV_cont (-y)
  obtain ⟨w, hw⟩ := hxV
  have hw' : HasDerivAt (fun t : ℝ => U t x) (-w) 0 := by
    simpa [V, Function.comp_def] using hw.scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
  have hxU : x ∈ domain U := ⟨-w, hw'⟩
  have h_gen_eq : generator V x = -generator U x := by
    rw [generator, generator, hw.deriv, hw'.deriv, smul_neg, neg_neg]
  refine ⟨x, hxU, ?_⟩
  rw [h_gen_eq] at hx_eq
  calc
    generator U x - Complex.I • x = -((-generator U x) + Complex.I • x) := by abel
    _ = -(-y) := by rw [hx_eq]
    _ = y := neg_neg y

end MainTheorems

end StoneUnitaryGroup
