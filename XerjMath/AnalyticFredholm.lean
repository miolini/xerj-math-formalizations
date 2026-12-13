module

public import Mathlib

/-!
# The Analytic Fredholm Theorem

This file formalizes the **Analytic Fredholm theorem** for analytic operator-valued functions
`T : ℂ → (E →L[ℂ] E)` on a connected open domain `U ⊆ ℂ`:

- `AnalyticFredholm.analytic_fredholm`: For any complex Banach space `E`, connected open
  `U : Set ℂ`, and `T : ℂ → (E →L[ℂ] E)` analytic on `U` such that each `T z` (`z ∈ U`) lies
  in the operator-norm closure of finite-rank operators, either `1 - T z` is nowhere invertible
  on `U`, or `{z ∈ U | ¬ IsUnit (1 - T z)}` is discrete in `U` (every `z₀ ∈ U` has a punctured
  neighborhood on which `1 - T z` is invertible) and `z ↦ Ring.inverse (1 - T z)` is analytic on
  `{z ∈ U | IsUnit (1 - T z)}`.
- `AnalyticFredholm.analytic_fredholm_compact`: Specialization to compact operators
  (`IsCompactOperator (T z)`) on a complex Hilbert space `H`.
-/

@[expose] public section

namespace AnalyticFredholm

open Filter Topology

private lemma compactOperator_mem_closure_finiteRank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    K ∈ closure {F : H →L[ℂ] H | FiniteDimensional ℂ (LinearMap.range (F : H →ₗ[ℂ] H))} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hS_compact : IsCompact (closure (K '' Metric.ball (0 : H) 1)) :=
    hK.isCompact_closure_image_ball 1
  obtain ⟨t, _, ht_fin, ht_cover⟩ := hS_compact.finite_cover_balls (e := ε / 4) (by positivity)
  let W : Submodule ℂ H := Submodule.span ℂ t
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ ht_fin
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let F : H →L[ℂ] H := W.starProjection.comp K
  refine ⟨F, ?_, ?_⟩
  · have h_le : LinearMap.range (F : H →ₗ[ℂ] H) ≤ W := by
      rintro _ ⟨x, rfl⟩
      exact W.starProjection_apply (K x) ▸ (W.orthogonalProjectionOnto (K x)).2
    exact Submodule.finiteDimensional_of_le h_le
  · rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ ε / 2) fun x => ?_).trans_lt (by linarith)
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : H := ((2 * ‖x‖)⁻¹ : ℝ) • x
      have hu_ball : u ∈ Metric.ball (0 : H) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [inv_mul_lt_iff₀ (by positivity)]
        linarith
      have hKu : K u ∈ closure (K '' Metric.ball (0 : H) 1) :=
        subset_closure ⟨u, hu_ball, rfl⟩
      have h_cov := ht_cover hKu
      simp only [Set.mem_iUnion, exists_prop] at h_cov
      obtain ⟨y, hy_mem, hy_dist⟩ := h_cov
      have hy_W : y ∈ W := Submodule.subset_span hy_mem
      have h_proj : ‖K u - F u‖ ≤ ‖K u - y‖ := by
        change ‖K u - W.starProjection (K u)‖ ≤ ‖K u - y‖
        rw [W.starProjection_minimal (K u)]
        exact ciInf_le (f := fun w : W => ‖K u - w.1‖)
          ⟨(0 : ℝ), by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨y, hy_W⟩
      have h_lt : ‖K u - F u‖ < ε / 4 := h_proj.trans_lt (by simpa [dist_eq_norm] using hy_dist)
      have h_scale : K x - F x = (2 * ‖x‖) • (K u - F u) := by
        simp only [u, ContinuousLinearMap.map_smul_of_tower, smul_sub, smul_smul,
          mul_inv_cancel₀ (by positivity : 2 * ‖x‖ ≠ 0), one_smul]
      rw [sub_apply, h_scale, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        (2 * ‖x‖) * ‖K u - F u‖ ≤ (2 * ‖x‖) * (ε / 4) :=
          mul_le_mul_of_nonneg_left h_lt.le (by positivity)
        _ = (ε / 2) * ‖x‖ := by ring

private lemma isUnit_one_sub_finiteRange_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Submodule ℂ E} [FiniteDimensional ℂ W] (G : E →L[ℂ] W) :
    IsUnit (1 - W.subtypeL.comp G) ↔
      LinearMap.det (LinearMap.id - (G.toLinearMap.comp W.subtype)) ≠ 0 := by
  let L : W →ₗ[ℂ] W := LinearMap.id - (G.toLinearMap.comp W.subtype)
  constructor
  · intro hU
    obtain ⟨u, hu⟩ := hU
    have h_inj : Function.Injective L := by
      intro w₁ w₂ hw
      have h_eq : (1 - W.subtypeL.comp G) w₁.1 = (1 - W.subtypeL.comp G) w₂.1 := by
        have hw1 : (1 - W.subtypeL.comp G) w₁.1 = (L w₁).1 := rfl
        have hw2 : (1 - W.subtypeL.comp G) w₂.1 = (L w₂).1 := rfl
        rw [hw1, hw2, hw]
      have h_eq' : u.1 w₁.1 = u.1 w₂.1 := by
        simpa [hu] using h_eq
      have h_inv := congr_arg u.inv h_eq'
      have hu1 : u.inv (u.1 w₁.1) = w₁.1 := by
        change (u.inv * u.1) w₁.1 = w₁.1
        simp
      have hu2 : u.inv (u.1 w₂.1) = w₂.1 := by
        change (u.inv * u.1) w₂.1 = w₂.1
        simp
      rw [hu1, hu2] at h_inv
      exact Subtype.ext h_inv
    intro h_det
    have h_ker : LinearMap.ker L ≠ ⊥ := LinearMap.det_eq_zero_iff_ker_ne_bot.mp h_det
    exact h_ker (LinearMap.ker_eq_bot.mpr h_inj)
  · intro h_det
    have h_ker_bot : LinearMap.ker L = ⊥ :=
      by_contra fun hne => h_det (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
    have h_inj : Function.Injective L := LinearMap.ker_eq_bot.mp h_ker_bot
    have h_bij : Function.Bijective L := ⟨h_inj, LinearMap.injective_iff_surjective.mp h_inj⟩
    let Linv_lm : W →ₗ[ℂ] W := (LinearEquiv.ofBijective L h_bij).symm.toLinearMap
    let Linv : W →L[ℂ] W := ⟨Linv_lm, LinearMap.continuous_of_finiteDimensional Linv_lm⟩
    let inv_clm : E →L[ℂ] E := ContinuousLinearMap.id ℂ E + W.subtypeL.comp (Linv.comp G)
    refine ⟨⟨1 - W.subtypeL.comp G, inv_clm, ?_, ?_⟩, rfl⟩
    · ext x
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype]
      have hL : L (Linv (G x)) = G x :=
        (LinearEquiv.ofBijective L h_bij).apply_symm_apply (G x)
      have hL' : (Linv (G x)).1 - (G (Linv (G x)).1).1 = (G x).1 :=
        congr_arg Subtype.val hL
      have hL'' : (Linv (G x)).1 = (G x).1 + (G (Linv (G x)).1).1 :=
        eq_add_of_sub_eq hL'
      change (x + (Linv (G x)).1) - (G (x + (Linv (G x)).1)).1 = x
      rw [map_add, Submodule.coe_add]
      calc
        x + (Linv (G x)).1 - ((G x).1 + (G (Linv (G x)).1).1)
            = x + ((Linv (G x)).1 - (G (Linv (G x)).1).1 - (G x).1) := by abel
        _ = x + 0 := by rw [hL', sub_self]
        _ = x := add_zero x
    · ext x
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype]
      have hG : G (x - (G x).1) = L (G x) := by
        simp [L, map_sub]
      have hL : Linv (L (G x)) = G x :=
        (LinearEquiv.ofBijective L h_bij).symm_apply_apply (G x)
      have hL' : (Linv (G (x - (G x).1))).1 = (G x).1 := by
        rw [hG, hL]
      change (x - (G x).1) + (Linv (G (x - (G x).1))).1 = x
      rw [hL']
      abel

private lemma local_analytic_fredholm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {T : ℂ → (E →L[ℂ] E)} {z₀ : ℂ}
    (hT_an : AnalyticAt ℂ T z₀)
    (hT_approx : T z₀ ∈ closure {F : E →L[ℂ] E | FiniteDimensional ℂ (LinearMap.range (F : E →ₗ[ℂ] E))}) :
    (∃ r > 0, ∀ z ∈ Metric.ball z₀ r, ¬ IsUnit (1 - T z)) ∨
      (∀ᶠ z in 𝓝[≠] z₀, IsUnit (1 - T z)) := by
  rw [Metric.mem_closure_iff] at hT_approx
  obtain ⟨F, hF_rank, hF_dist⟩ := hT_approx (1 / 4) (by norm_num)
  have h_cont : ContinuousAt T z₀ := hT_an.continuousAt
  have h_ball_T : ∀ᶠ z in 𝓝 z₀, ‖T z - T z₀‖ < 1 / 4 := by
    simpa [dist_eq_norm] using h_cont.eventually (Metric.ball_mem_nhds (T z₀) (by norm_num))
  have h_an_near : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ T z := hT_an.eventually_analyticAt
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (h_ball_T.and h_an_near)
  let R : ℂ → (E →L[ℂ] E) := fun z => T z - F
  have hR_norm : ∀ z ∈ Metric.ball z₀ r, ‖R z‖ < 1 / 2 := by
    intro z hz
    have hTz : ‖T z - T z₀‖ < 1 / 4 := (hr_sub hz).1
    have hTF : ‖T z₀ - F‖ < 1 / 4 := by simpa [dist_eq_norm] using hF_dist
    calc
      ‖R z‖ = ‖(T z - T z₀) + (T z₀ - F)‖ := by simp [R]
      _ ≤ ‖T z - T z₀‖ + ‖T z₀ - F‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hTz hTF
      _ = 1 / 2 := by norm_num
  have hR_unit : ∀ z ∈ Metric.ball z₀ r, IsUnit (1 - R z) := fun z hz =>
    (Units.oneSub (R z) ((hR_norm z hz).trans (by norm_num))).isUnit
  have hR_an : ∀ z ∈ Metric.ball z₀ r, AnalyticAt ℂ (fun w => Ring.inverse (1 - R w)) z := by
    intro z hz
    obtain ⟨u, hu⟩ := hR_unit z hz
    have h_sub_an : AnalyticAt ℂ (fun w => 1 - R w) z :=
      analyticAt_const.sub ((hr_sub hz).2.sub analyticAt_const)
    have h_inv_an : AnalyticAt ℂ Ring.inverse (1 - R z) := by
      rw [← hu]
      exact analyticAt_inverse u
    exact h_inv_an.comp (f := fun w => 1 - R w) h_sub_an
  let W : Submodule ℂ E := LinearMap.range (F : E →ₗ[ℂ] E)
  have : FiniteDimensional ℂ W := hF_rank
  let F_W : E →L[ℂ] W := F.codRestrict W (fun x => LinearMap.mem_range_self (F : E →ₗ[ℂ] E) x)
  let G : ℂ → (E →L[ℂ] W) := fun z => F_W.comp (Ring.inverse (1 - R z))
  have h_isUnit_iff : ∀ z ∈ Metric.ball z₀ r,
      IsUnit (1 - T z) ↔ IsUnit (1 - W.subtypeL.comp (G z)) := by
    intro z hz
    obtain ⟨u, hu⟩ := hR_unit z hz
    have h_fac : 1 - T z = (1 - W.subtypeL.comp (G z)) * (1 - R z) := by
      ext x
      have h_inv_eq : Ring.inverse (1 - R z) * (1 - R z) = 1 := by
        rw [← hu, Ring.inverse_unit, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h_inv_x : Ring.inverse (1 - R z) ((1 - R z) x) = x := by
        simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
          congr_fun (congr_arg DFunLike.coe h_inv_eq) x
      simp only [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype, G, F_W, R]
      change x - T z x = x - (T z - F) x - F (Ring.inverse (1 - R z) ((1 - R z) x))
      rw [h_inv_x]
      simp
      abel
    rw [h_fac]
    exact ⟨fun h => u.isUnit.mul_right_iff.mp (hu ▸ h),
      fun h => h.mul (hu ▸ u.isUnit)⟩
  let b := Module.Free.chooseBasis ℂ W
  let detFn : ℂ → ℂ := fun z =>
    LinearMap.det (LinearMap.id - ((G z).toLinearMap.comp W.subtype))
  have h_det_eq : ∀ z, detFn z =
      Matrix.det (1 - LinearMap.toMatrix b b ((G z).toLinearMap.comp W.subtype)) := by
    intro z
    dsimp only [detFn]
    rw [← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_id]
  have h_det_an : AnalyticAt ℂ detFn z₀ := by
    have h_entry_an : ∀ i j, AnalyticAt ℂ
        (fun z => LinearMap.toMatrix b b ((G z).toLinearMap.comp W.subtype) i j) z₀ := by
      intro i j
      let π : W →L[ℂ] ℂ := ⟨b.coord i, LinearMap.continuous_of_finiteDimensional _⟩
      have h_eq : (fun z => LinearMap.toMatrix b b ((G z).toLinearMap.comp W.subtype) i j) =
          fun z => π (F_W (Ring.inverse (1 - R z) (b j).1)) := by
        ext z
        simp [LinearMap.toMatrix_apply, π, G, b.coord_apply]
      rw [h_eq]
      have h_eval_an : AnalyticAt ℂ (fun z => Ring.inverse (1 - R z) (b j).1) z₀ :=
        ((ContinuousLinearMap.apply ℂ E (b j).1).analyticAt _).comp
          (hR_an z₀ (Metric.mem_ball_self hr_pos))
      exact (π.analyticAt _).comp ((F_W.analyticAt _).comp h_eval_an)
    have h_mat_an : AnalyticAt ℂ
        (fun z => (1 - LinearMap.toMatrix b b ((G z).toLinearMap.comp W.subtype)).det) z₀ := by
      simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
      refine AnalyticAt.mul analyticAt_const ?_
      refine Finset.analyticAt_fun_prod _ fun i _ => ?_
      by_cases hi : σ i = i
      · simp only [Matrix.sub_apply, Matrix.one_apply, hi, ↓reduceIte]
        exact analyticAt_const.sub (h_entry_an i i)
      · simp only [Matrix.sub_apply, Matrix.one_apply, hi, ↓reduceIte, zero_sub]
        exact (h_entry_an (σ i) i).neg
    simpa only [← h_det_eq] using h_mat_an
  rcases h_det_an.eventually_eq_zero_or_eventually_ne_zero with h_zero | h_ne
  · left
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp h_zero
    refine ⟨min r r', lt_min hr_pos hr'_pos, fun z hz => ?_⟩
    have hz1 : z ∈ Metric.ball z₀ r := Metric.ball_subset_ball (min_le_left _ _) hz
    have hz2 : z ∈ Metric.ball z₀ r' := Metric.ball_subset_ball (min_le_right _ _) hz
    rw [h_isUnit_iff z hz1, isUnit_one_sub_finiteRange_iff]
    exact not_not.mpr (hr'_sub hz2)
  · right
    have h_ball_nhds : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr_pos)
    filter_upwards [h_ball_nhds, h_ne] with z hz_ball hz_det
    rw [h_isUnit_iff z hz_ball, isUnit_one_sub_finiteRange_iff]
    exact hz_det

/-- **Analytic Fredholm theorem** (Banach space version for finite-rank approximable operators):
Let `E` be a complex Banach space, `U ⊆ ℂ` a connected open set, and `T : ℂ → (E →L[ℂ] E)`
analytic on `U` such that `T z` lies in the closure of finite-rank operators for all `z ∈ U`.
Then either `1 - T z` is not invertible for any `z ∈ U`, OR every point `z₀ ∈ U` has a
punctured neighborhood on which `1 - T z` is invertible (so `{z ∈ U | ¬ IsUnit (1 - T z)}` is
discrete and closed in `U`) and `z ↦ Ring.inverse (1 - T z)` is analytic on
`{z ∈ U | IsUnit (1 - T z)}`. -/
theorem analytic_fredholm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {T : ℂ → (E →L[ℂ] E)} (hT_an : AnalyticOnNhd ℂ T U)
    (hT_approx : ∀ z ∈ U, T z ∈ closure {F : E →L[ℂ] E | FiniteDimensional ℂ (LinearMap.range (F : E →ₗ[ℂ] E))}) :
    (∀ z ∈ U, ¬ IsUnit (1 - T z)) ∨
      ((∀ z₀ ∈ U, ∀ᶠ z in 𝓝[≠] z₀, IsUnit (1 - T z)) ∧
        AnalyticOnNhd ℂ (fun z => Ring.inverse (1 - T z)) {z ∈ U | IsUnit (1 - T z)}) := by
  let U₀ : Set ℂ := {z ∈ U | ∃ r > 0, ∀ w ∈ Metric.ball z r, ¬ IsUnit (1 - T w)}
  let U₁ : Set ℂ := {z ∈ U | ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - T w)}
  have hU₀_open : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, r, hr_pos, hr_sing⟩
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hzU)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z (lt_min hr_pos hr'_pos)) fun w hw => ?_
    have hwU : w ∈ U := hr'_sub (Metric.ball_subset_ball (min_le_right _ _) hw)
    have hw_r : w ∈ Metric.ball z r := Metric.ball_subset_ball (min_le_left _ _) hw
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw_r)
    exact ⟨hwU, δ, hδ_pos, fun v hv => hr_sing v (hδ_sub hv)⟩
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hz_ev⟩
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hzU)
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hz_ev)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z (lt_min hr₁_pos hr₂_pos)) fun w hw => ?_
    have hwU : w ∈ U := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hw)
    refine ⟨hwU, ?_⟩
    by_cases hwz : w = z
    · rwa [hwz]
    · have hw_r₂ : w ∈ Metric.ball z r₂ := Metric.ball_subset_ball (min_le_right _ _) hw
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw_r₂)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w (lt_min hδ_pos (dist_pos.mpr hwz)))]
        with v hv
      have hv_r₂ : v ∈ Metric.ball z r₂ :=
        hδ_sub (Metric.ball_subset_ball (min_le_left _ _) hv)
      have hv_ne : v ≠ z := by
        intro hvz
        have : dist v w < dist w z := Metric.ball_subset_ball (min_le_right _ _) hv
        rw [hvz, dist_comm] at this
        exact lt_irrefl _ this
      exact hr₂_sub hv_r₂ hv_ne
  have h_disj : Disjoint U₀ U₁ := by
    rw [Set.disjoint_left]
    rintro z ⟨_, r, hr_pos, hr_sing⟩ ⟨_, hz_ev⟩
    have h_ev : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball z r ∧ IsUnit (1 - T w) :=
      Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr_pos)) hz_ev
    obtain ⟨w, hw_ball, hw_unit⟩ := h_ev.exists
    exact hr_sing w hw_ball hw_unit
  have h_cover : U ⊆ U₀ ∪ U₁ := by
    intro z hzU
    rcases local_analytic_fredholm (hT_an z hzU) (hT_approx z hzU) with h0 | h1
    · exact Or.inl ⟨hzU, h0⟩
    · exact Or.inr ⟨hzU, h1⟩
  have h_split : U ⊆ U₀ ∨ U ⊆ U₁ :=
    hU_conn.subset_or_subset hU₀_open hU₁_open h_disj h_cover
  rcases h_split with h_all_sing | h_punctured
  · left
    intro z hzU
    obtain ⟨_, r, hr_pos, hr_sing⟩ := h_all_sing hzU
    exact hr_sing z (Metric.mem_ball_self hr_pos)
  · right
    refine ⟨fun z₀ hz₀ => (h_punctured hz₀).2, fun z ⟨hzU, hz_unit⟩ => ?_⟩
    obtain ⟨u, hu⟩ := hz_unit
    have h_sub_an : AnalyticAt ℂ (fun w => 1 - T w) z := analyticAt_const.sub (hT_an z hzU)
    have h_inv_an : AnalyticAt ℂ Ring.inverse (1 - T z) := by
      rw [← hu]
      exact analyticAt_inverse u
    exact h_inv_an.comp (f := fun w => 1 - T w) h_sub_an

/-- **Analytic Fredholm theorem** (Hilbert space version for compact operators):
If `H` is a complex Hilbert space, `U ⊆ ℂ` is connected and open, and `T : ℂ → (H →L[ℂ] H)`
is analytic on `U` with `IsCompactOperator (T z)` for all `z ∈ U`, then either `1 - T z` is
nowhere invertible on `U`, or every `z₀ ∈ U` has a punctured neighborhood on which `1 - T z`
is invertible and `z ↦ Ring.inverse (1 - T z)` is analytic on `{z ∈ U | IsUnit (1 - T z)}`. -/
theorem analytic_fredholm_compact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {T : ℂ → (H →L[ℂ] H)} (hT_an : AnalyticOnNhd ℂ T U)
    (hT_compact : ∀ z ∈ U, IsCompactOperator (T z)) :
    (∀ z ∈ U, ¬ IsUnit (1 - T z)) ∨
      ((∀ z₀ ∈ U, ∀ᶠ z in 𝓝[≠] z₀, IsUnit (1 - T z)) ∧
        AnalyticOnNhd ℂ (fun z => Ring.inverse (1 - T z)) {z ∈ U | IsUnit (1 - T z)}) :=
  analytic_fredholm hU_open hU_conn hT_an fun z hz =>
    compactOperator_mem_closure_finiteRank (hT_compact z hz)

end AnalyticFredholm
