module

public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace AtkinsonTheorem

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded linear operator `T : H →L[ℂ] H` is **Fredholm** if its kernel is
finite-dimensional, its range is closed, and its cokernel `H ⧸ range T` is finite-dimensional. -/
structure IsFredholm (T : H →L[ℂ] H) : Prop where
  ker_finiteDimensional : FiniteDimensional ℂ (LinearMap.ker (T : H →ₗ[ℂ] H))
  range_closed : IsClosed (LinearMap.range (T : H →ₗ[ℂ] H) : Set H)
  coker_finiteDimensional : FiniteDimensional ℂ (H ⧸ LinearMap.range (T : H →ₗ[ℂ] H))

/-- A bounded linear operator `K : H →L[ℂ] H` has **finite rank** if its range is
finite-dimensional. -/
def IsFiniteRank (K : H →L[ℂ] H) : Prop :=
  FiniteDimensional ℂ (LinearMap.range (K : H →ₗ[ℂ] H))

/-- Every finite-rank bounded linear operator is compact. -/
theorem isCompactOperator_of_isFiniteRank {K : H →L[ℂ] H} (hK : IsFiniteRank K) :
    IsCompactOperator (K : H → H) := by
  have : FiniteDimensional ℂ (LinearMap.range (K : H →ₗ[ℂ] H)) := hK
  have : ProperSpace (LinearMap.range (K : H →ₗ[ℂ] H)) := FiniteDimensional.proper ℂ _
  let K₀ : H →L[ℂ] LinearMap.range (K : H →ₗ[ℂ] H) :=
    K.codRestrict (LinearMap.range (K : H →ₗ[ℂ] H)) (fun x => ⟨x, rfl⟩)
  have hK₀ : IsCompactOperator (K₀ : H → LinearMap.range (K : H →ₗ[ℂ] H)) :=
    (isCompactOperator_id (E := LinearMap.range (K : H →ₗ[ℂ] H))).comp_clm K₀
  have hcomp : (K : H → H) = (LinearMap.range (K : H →ₗ[ℂ] H)).subtypeL ∘ K₀ := rfl
  rw [hcomp]
  exact hK₀.clm_comp (LinearMap.range (K : H →ₗ[ℂ] H)).subtypeL

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `K : H →L[ℂ] H` is compact on a Hilbert space, then its adjoint `K†` is compact. -/
theorem isCompactOperator_adjoint {K : H →L[ℂ] H} (hK : IsCompactOperator (K : H → H)) :
    IsCompactOperator (ContinuousLinearMap.adjoint K : H → H) := by
  change IsCompactOperator (((ContinuousLinearMap.adjoint K : H →L[ℂ] H) : H →ₗ[ℂ] H) : H → H)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (((ContinuousLinearMap.adjoint K : H →L[ℂ] H) : H →ₗ[ℂ] H)) zero_lt_one]
  refine IsSeqCompact.isCompact fun x hx => ?_
  have happrox : ∀ n : ℕ, ∃ z ∈ Metric.closedBall (0 : H) 1,
      dist (x n) (ContinuousLinearMap.adjoint K z) < (n + 1 : ℝ)⁻¹ := by
    intro n
    obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp (hx n) (n + 1 : ℝ)⁻¹ (by positivity)
    rcases hw with ⟨z, hz, rfl⟩
    exact ⟨z, hz, hdist⟩
  choose z hz_ball hdist_approx using happrox
  have hz_bd : ∀ n, ‖ContinuousLinearMap.adjoint K (z n)‖ ≤ ‖ContinuousLinearMap.adjoint K‖ := by
    intro n
    calc ‖ContinuousLinearMap.adjoint K (z n)‖
        ≤ ‖ContinuousLinearMap.adjoint K‖ * ‖z n‖ :=
          (ContinuousLinearMap.adjoint K).le_opNorm (z n)
      _ ≤ ‖ContinuousLinearMap.adjoint K‖ * 1 := by
          gcongr
          simpa using hz_ball n
      _ = ‖ContinuousLinearMap.adjoint K‖ := mul_one _
  have hK_bd : Bornology.IsBounded (Set.range fun n => ContinuousLinearMap.adjoint K (z n)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨‖ContinuousLinearMap.adjoint K‖, by rintro _ ⟨n, rfl⟩; simpa using hz_bd n⟩
  have hcomp := hK.isCompact_closure_image_of_bounded hK_bd
  obtain ⟨w, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact fun n =>
    subset_closure (Set.mem_image_of_mem K ⟨n, rfl⟩)
  have hKcauchy : CauchySeq (fun k => K (ContinuousLinearMap.adjoint K (z (φ k)))) :=
    hlim.cauchySeq
  have hzcauchy : CauchySeq (fun k => ContinuousLinearMap.adjoint K (z (φ k))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hKc := Metric.cauchySeq_iff.mp hKcauchy (ε ^ 2 / 2) (by positivity)
    obtain ⟨N, hN⟩ := hKc
    refine ⟨N, fun k hk l hl => ?_⟩
    have hdist_K := hN k hk l hl
    rw [dist_eq_norm, ← map_sub] at hdist_K
    have hnorm_sq : ‖ContinuousLinearMap.adjoint K (z (φ k)) -
        ContinuousLinearMap.adjoint K (z (φ l))‖ ^ 2 ≤
        2 * ‖K (ContinuousLinearMap.adjoint K (z (φ k)) -
          ContinuousLinearMap.adjoint K (z (φ l)))‖ := by
      have h1 : ‖ContinuousLinearMap.adjoint K (z (φ k)) -
            ContinuousLinearMap.adjoint K (z (φ l))‖ ^ 2 =
          RCLike.re (@inner ℂ H _
            (ContinuousLinearMap.adjoint K (z (φ k)) - ContinuousLinearMap.adjoint K (z (φ l)))
            (ContinuousLinearMap.adjoint K (z (φ k)) - ContinuousLinearMap.adjoint K (z (φ l)))) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        norm_cast
      have h2 : @inner ℂ H _
            (ContinuousLinearMap.adjoint K (z (φ k)) - ContinuousLinearMap.adjoint K (z (φ l)))
            (ContinuousLinearMap.adjoint K (z (φ k)) - ContinuousLinearMap.adjoint K (z (φ l))) =
          @inner ℂ H _ (z (φ k) - z (φ l))
            (K (ContinuousLinearMap.adjoint K (z (φ k)) -
              ContinuousLinearMap.adjoint K (z (φ l)))) := by
        rw [← map_sub]
        exact ContinuousLinearMap.adjoint_inner_left K _ (z (φ k) - z (φ l))
      rw [h1, h2]
      calc RCLike.re (@inner ℂ H _ (z (φ k) - z (φ l))
              (K (ContinuousLinearMap.adjoint K (z (φ k)) -
                ContinuousLinearMap.adjoint K (z (φ l)))))
          ≤ ‖@inner ℂ H _ (z (φ k) - z (φ l))
              (K (ContinuousLinearMap.adjoint K (z (φ k)) -
                ContinuousLinearMap.adjoint K (z (φ l))))‖ := RCLike.re_le_norm _
        _ ≤ ‖z (φ k) - z (φ l)‖ *
              ‖K (ContinuousLinearMap.adjoint K (z (φ k)) -
                ContinuousLinearMap.adjoint K (z (φ l)))‖ := norm_inner_le_norm _ _
        _ ≤ 2 * ‖K (ContinuousLinearMap.adjoint K (z (φ k)) -
                ContinuousLinearMap.adjoint K (z (φ l)))‖ := by
            gcongr
            calc ‖z (φ k) - z (φ l)‖
                ≤ ‖z (φ k)‖ + ‖z (φ l)‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (by simpa using hz_ball (φ k)) (by simpa using hz_ball (φ l))
              _ = 2 := by norm_num
    have hsq_lt : ‖ContinuousLinearMap.adjoint K (z (φ k)) -
        ContinuousLinearMap.adjoint K (z (φ l))‖ ^ 2 < ε ^ 2 := by
      calc _ ≤ 2 * ‖K (ContinuousLinearMap.adjoint K (z (φ k)) -
                ContinuousLinearMap.adjoint K (z (φ l)))‖ := hnorm_sq
        _ < 2 * (ε ^ 2 / 2) := by linarith
        _ = ε ^ 2 := by ring
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hzcauchy
  have hxy : Filter.Tendsto (fun k => x (φ k)) Filter.atTop (nhds y) := by
    rw [Metric.tendsto_nhds] at hy ⊢
    intro ε hε
    have hinv_tend : Filter.Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
    filter_upwards [hy (ε / 2) (by positivity), hinv_tend (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))]
      with k hk1 hk2
    calc dist (x (φ k)) y
        ≤ dist (x (φ k)) (ContinuousLinearMap.adjoint K (z (φ k))) +
            dist (ContinuousLinearMap.adjoint K (z (φ k))) y := dist_triangle _ _ _
      _ < ((φ k : ℝ) + 1)⁻¹ + ε / 2 := add_lt_add (hdist_approx (φ k)) hk1
      _ < ε / 2 + ε / 2 := by linarith [show ((φ k : ℝ) + 1)⁻¹ < ε / 2 from hk2]
      _ = ε := add_halves ε
  exact ⟨y, isClosed_closure.mem_of_tendsto hxy (Filter.Eventually.of_forall fun k => hx (φ k)),
    φ, hφ, hxy⟩

private lemma finiteDimensional_ker_one_sub_compact {K : H →L[ℂ] H}
    (hK : IsCompactOperator (K : H → H)) :
    FiniteDimensional ℂ (LinearMap.ker ((1 - K : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
  let N := LinearMap.ker ((1 - K : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hN_closed : IsClosed (N : Set H) := (1 - K).isClosed_ker
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have hinv : ∀ v ∈ N, (K : H →ₗ[ℂ] H) v ∈ N := by
    intro v hv
    have hv' : v - K v = 0 := by simpa [N, LinearMap.mem_ker] using hv
    have hKv : K v = v := (sub_eq_zero.mp hv').symm
    simpa [hKv] using hv
  have hK_res : IsCompactOperator ((K : H →ₗ[ℂ] H).restrict hinv) :=
    hK.restrict' hinv
  have hid_eq : ((K : H →ₗ[ℂ] H).restrict hinv : N → N) = _root_.id := by
    ext ⟨v, hv⟩
    have hv' : v - K v = 0 := by simpa [N, LinearMap.mem_ker] using hv
    exact (sub_eq_zero.mp hv').symm
  rw [hid_eq, isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)] at hK_res
  exact hK_res

private lemma isClosed_range_one_sub_compact {K : H →L[ℂ] H}
    (hK : IsCompactOperator (K : H → H)) :
    IsClosed (LinearMap.range ((1 - K : H →L[ℂ] H) : H →ₗ[ℂ] H) : Set H) := by
  let T := (1 - K : H →L[ℂ] H)
  let N := LinearMap.ker (T : H →ₗ[ℂ] H)
  have hN_closed : IsClosed (N : Set H) := T.isClosed_ker
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have : N.HasOrthogonalProjection := inferInstance
  have hNort_closed : IsClosed (Nᗮ : Set H) := N.isClosed_orthogonal
  have : CompleteSpace Nᗮ := hNort_closed.completeSpace_coe
  let T₀ : Nᗮ →L[ℂ] H := T.comp Nᗮ.subtypeL
  have hanti : ∃ c : ℝ, 0 < c ∧ ∀ x : Nᗮ, c * ‖x‖ ≤ ‖T₀ x‖ := by
    by_contra hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ x : Nᗮ, ‖x‖ = 1 ∧ ‖T₀ x‖ < (n + 1 : ℝ)⁻¹ := by
      intro n
      have hn := hnot (n + 1 : ℝ)⁻¹ (by positivity)
      obtain ⟨x, hx⟩ := hn
      have hx0 : x ≠ 0 := by
        intro h0
        simp [h0] at hx
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_lt_iff₀ hnorm_pos]
        simpa [mul_comm] using hx
    choose x hx1 hx_lt using hex
    have hbd : Bornology.IsBounded (Set.range fun n => (x n : H)) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      simpa using (hx1 n).le
    have hcomp := hK.isCompact_closure_image_of_bounded hbd
    obtain ⟨y, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact fun n =>
      subset_closure (Set.mem_image_of_mem K ⟨n, rfl⟩)
    have hTlim : Filter.Tendsto (fun k => T (x (φ k) : H)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => (hx_lt (φ k)).le) ?_
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hxlim : Filter.Tendsto (fun k => (x (φ k) : H)) Filter.atTop (nhds y) := by
      have heq : (fun k => (x (φ k) : H)) = fun k => T (x (φ k) : H) + K (x (φ k) : H) := by
        funext k
        simp [T]
      rw [heq]
      simpa using hTlim.add hlim
    have hy_mem : y ∈ Nᗮ := hNort_closed.mem_of_tendsto hxlim (Filter.Eventually.of_forall fun k => (x (φ k)).2)
    have hTy : T y = 0 := tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hxlim) hTlim
    have hy_ker : y ∈ N := hTy
    have hy0 : y = 0 := by
      have hinner : @inner ℂ H _ y y = 0 := (N.mem_orthogonal' y).mp hy_mem y hy_ker
      exact inner_self_eq_zero.mp hinner
    have hy_norm : ‖y‖ = 1 := by
      have hnorm : Filter.Tendsto (fun k => ‖(x (φ k) : H)‖) Filter.atTop (nhds ‖y‖) :=
        hxlim.norm
      have h1 : (fun k => ‖(x (φ k) : H)‖) = fun _ => (1 : ℝ) := by
        funext k; exact hx1 (φ k)
      rw [h1] at hnorm
      exact tendsto_nhds_unique hnorm tendsto_const_nhds
    rw [hy0, norm_zero] at hy_norm
    linarith
  obtain ⟨c, hc0, hc⟩ := hanti
  have hantilip : AntilipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc0.le⟩ T₀ := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hle := hc (x - y)
    calc ‖x - y‖
        = c⁻¹ * (c * ‖x - y‖) := by field_simp [hc0.ne']
      _ ≤ c⁻¹ * ‖T₀ (x - y)‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc0.le)
  have hrange_eq : Set.range T₀ = (LinearMap.range (T : H →ₗ[ℂ] H) : Set H) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    · rintro ⟨x, rfl⟩
      let u := N.starProjection x
      let v := x - N.starProjection x
      have huN : u ∈ N := N.starProjection_apply_mem x
      have hvN : v ∈ Nᗮ := fun w hw => inner_eq_zero_symm.mp (N.starProjection_inner_eq_zero x w hw)
      refine ⟨⟨v, hvN⟩, ?_⟩
      have hu0 : T u = 0 := huN
      have huv : u + v = x := by simp [u, v]
      simp [T₀, ← huv, map_add, hu0]
  rw [← hrange_eq]
  exact hantilip.isComplete_range T₀.uniformContinuous |>.isClosed

/-- **Atkinson's theorem** (sufficiency of parametrix):
If `T : H →L[ℂ] H` is invertible modulo compact operators, then `T` is Fredholm. -/
theorem isFredholm_of_invertible_mod_compact {T : H →L[ℂ] H}
    (h : ∃ S : H →L[ℂ] H,
      IsCompactOperator ((S * T - 1 : H →L[ℂ] H) : H → H) ∧
      IsCompactOperator ((T * S - 1 : H →L[ℂ] H) : H → H)) :
    IsFredholm T := by
  obtain ⟨S, hST, hTS⟩ := h
  have hK₁ : IsCompactOperator ((1 - S * T : H →L[ℂ] H) : H → H) := by
    simpa [neg_sub] using hST.neg
  have hK₂ : IsCompactOperator ((1 - T * S : H →L[ℂ] H) : H → H) := by
    simpa [neg_sub] using hTS.neg
  have hker : FiniteDimensional ℂ (LinearMap.ker (T : H →ₗ[ℂ] H)) := by
    have hle : LinearMap.ker (T : H →ₗ[ℂ] H) ≤
        LinearMap.ker ((1 - (1 - S * T) : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      intro x hx
      have hTx : T x = 0 := hx
      simp [LinearMap.mem_ker, hTx]
    have : FiniteDimensional ℂ (LinearMap.ker ((1 - (1 - S * T) : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
      finiteDimensional_ker_one_sub_compact hK₁
    exact Submodule.finiteDimensional_of_le hle
  let R₀ := LinearMap.range ((1 - (1 - T * S) : H →L[ℂ] H) : H →ₗ[ℂ] H)
  -- R₀ = range (T * S) ≤ range T
  have hR₀_eq : LinearMap.range ((1 - (1 - T * S) : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      LinearMap.range ((T * S : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    congr 1; ext x; simp
  have hR₀_le : LinearMap.range ((1 - (1 - T * S) : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
      LinearMap.range (T : H →ₗ[ℂ] H) := by
    rw [hR₀_eq]
    rintro y ⟨x, rfl⟩
    exact ⟨S x, rfl⟩
  have hR₀_closed : IsClosed (LinearMap.range ((1 - (1 - T * S) : H →L[ℂ] H) : H →ₗ[ℂ] H) : Set H) := by
    simpa using isClosed_range_one_sub_compact hK₂
  have hR₀_coker : FiniteDimensional ℂ (H ⧸ LinearMap.range ((1 - (1 - T * S) : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
    let K₂' := (1 - T * S : H →L[ℂ] H)
    let R₁ := LinearMap.range ((1 - K₂' : H →L[ℂ] H) : H →ₗ[ℂ] H)
    have hR₁_closed : IsClosed (R₁ : Set H) := hR₀_closed
    have hR₁_ort_le : R₁ᗮ ≤ LinearMap.ker ((1 - ContinuousLinearMap.adjoint K₂' : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      intro y hy
      have hinner : ∀ x : H, @inner ℂ H _ x ((1 - ContinuousLinearMap.adjoint K₂') y) = 0 := by
        intro x
        have h1 : @inner ℂ H _ ((1 - K₂') x) y = 0 := (R₁.mem_orthogonal y).mp hy ((1 - K₂') x) ⟨x, rfl⟩
        simpa [inner_sub_left, inner_sub_right,
          ContinuousLinearMap.adjoint_inner_right] using h1
      have h0 : (1 - ContinuousLinearMap.adjoint K₂') y = 0 :=
        inner_self_eq_zero.mp (hinner ((1 - ContinuousLinearMap.adjoint K₂') y))
      exact h0
    have : FiniteDimensional ℂ (LinearMap.ker ((1 - ContinuousLinearMap.adjoint K₂' : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
      finiteDimensional_ker_one_sub_compact (isCompactOperator_adjoint hK₂)
    have : FiniteDimensional ℂ (R₁ᗮ) := Submodule.finiteDimensional_of_le hR₁_ort_le
    have : CompleteSpace R₁ := hR₁_closed.completeSpace_coe
    let f : R₁ᗮ →ₗ[ℂ] H ⧸ R₁ := R₁.mkQ.comp R₁ᗮ.subtype
    have hf_surj : Function.Surjective f := by
      intro q
      obtain ⟨x, rfl⟩ := R₁.mkQ_surjective q
      have hu : R₁.starProjection x ∈ R₁ := R₁.starProjection_apply_mem x
      have hv : x - R₁.starProjection x ∈ R₁ᗮ := fun w hw =>
        inner_eq_zero_symm.mp (R₁.starProjection_inner_eq_zero x w hw)
      refine ⟨⟨x - R₁.starProjection x, hv⟩, ?_⟩
      simp only [f, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have hdiff : x - R₁.starProjection x - x = -R₁.starProjection x := by abel
      rw [hdiff]
      exact R₁.neg_mem hu
    exact Module.Finite.of_surjective f hf_surj
  have : FiniteDimensional ℂ (H ⧸ LinearMap.range ((1 - (1 - T * S) : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
    hR₀_coker
  have hcoker : FiniteDimensional ℂ (H ⧸ LinearMap.range (T : H →ₗ[ℂ] H)) :=
    Module.Finite.of_surjective (Submodule.factor hR₀_le) (Submodule.factor_surjective hR₀_le)
  have hclosed : IsClosed (LinearMap.range (T : H →ₗ[ℂ] H) : Set H) := by
    let Q := LinearMap.range ((1 - (1 - T * S) : H →L[ℂ] H) : H →ₗ[ℂ] H)
    have hsub_closed : IsClosed ((LinearMap.range (T : H →ₗ[ℂ] H)).map Q.mkQ : Set (H ⧸ Q)) :=
      Submodule.isClosed_of_finiteDimensional _
    have hpre : (LinearMap.range (T : H →ₗ[ℂ] H) : Set H) =
        Q.mkQ ⁻¹' ((LinearMap.range (T : H →ₗ[ℂ] H)).map Q.mkQ : Set (H ⧸ Q)) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_map, Submodule.mkQ_apply]
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        have hdiff : x - y ∈ Q := (Submodule.Quotient.eq Q).mp hyx.symm
        have heq : x = y + (x - y) := by abel
        rw [heq]
        exact (LinearMap.range (T : H →ₗ[ℂ] H)).add_mem hy (hR₀_le hdiff)
    rw [hpre]
    exact hsub_closed.preimage continuous_quot_mk
  exact ⟨hker, hclosed, hcoker⟩

/-- **Atkinson's theorem** (necessity / existence of finite-rank parametrix):
If `T : H →L[ℂ] H` is Fredholm, then there exists `S : H →L[ℂ] H` such that
`S * T - 1` and `T * S - 1` have finite rank (and hence are compact). -/
theorem invertible_mod_finiteRank_of_isFredholm {T : H →L[ℂ] H} (hT : IsFredholm T) :
    ∃ S : H →L[ℂ] H, IsFiniteRank (S * T - 1) ∧ IsFiniteRank (T * S - 1) := by
  let N := LinearMap.ker (T : H →ₗ[ℂ] H)
  let R := LinearMap.range (T : H →ₗ[ℂ] H)
  have hN_closed : IsClosed (N : Set H) := T.isClosed_ker
  have hR_closed : IsClosed (R : Set H) := hT.range_closed
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have : CompleteSpace R := hR_closed.completeSpace_coe
  have hNort_closed : IsClosed (Nᗮ : Set H) := N.isClosed_orthogonal
  have : CompleteSpace Nᗮ := hNort_closed.completeSpace_coe
  let T₀ : Nᗮ →L[ℂ] R := (T.comp Nᗮ.subtypeL).codRestrict R (fun x => ⟨x.1, rfl⟩)
  have hT₀_inj : Function.Injective T₀ := by
    intro x y hxy
    have hsub : T (x.1 - y.1) = 0 := by
      have hval := congrArg Subtype.val hxy
      change T x.1 = T y.1 at hval
      rw [map_sub, hval, sub_self]
    have hker : x.1 - y.1 ∈ N := hsub
    have hort : x.1 - y.1 ∈ Nᗮ := Nᗮ.sub_mem x.2 y.2
    have h0 : x.1 - y.1 = 0 := by
      have hmem : x.1 - y.1 ∈ N ⊓ Nᗮ := ⟨hker, hort⟩
      rwa [Submodule.inf_orthogonal_eq_bot N, Submodule.mem_bot] at hmem
    exact Subtype.ext (sub_eq_zero.mp h0)
  have hT₀_ker : LinearMap.ker (T₀ : Nᗮ →ₗ[ℂ] R) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hT₀_inj
  have hT₀_range : LinearMap.range (T₀ : Nᗮ →ₗ[ℂ] R) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hy
    have huN : N.starProjection x ∈ N := N.starProjection_apply_mem x
    have hvN : x - N.starProjection x ∈ Nᗮ := fun w hw =>
      inner_eq_zero_symm.mp (N.starProjection_inner_eq_zero x w hw)
    refine ⟨⟨x - N.starProjection x, hvN⟩, Subtype.ext ?_⟩
    have hu0 : T (N.starProjection x) = 0 := huN
    change T (x - N.starProjection x) = y
    rw [map_sub, hu0, sub_zero]
    exact hx
  let T₀_equiv := ContinuousLinearEquiv.ofBijective T₀ hT₀_ker hT₀_range
  let S : H →L[ℂ] H := Nᗮ.subtypeL.comp (T₀_equiv.symm.toContinuousLinearMap.comp R.orthogonalProjectionOnto)
  refine ⟨S, ?_, ?_⟩
  · have hST_vanish : ∀ x ∈ Nᗮ, (S * T - 1) x = 0 := by
      intro x hx
      have hTx : T x ∈ R := ⟨x, rfl⟩
      have hproj : R.orthogonalProjectionOnto (T x) = ⟨T x, hTx⟩ := by
        ext
        simp [Submodule.starProjection_eq_self_iff.mpr hTx]
      have hT₀x : T₀ ⟨x, hx⟩ = ⟨T x, hTx⟩ := rfl
      have hsymm : T₀_equiv.symm ⟨T x, hTx⟩ = ⟨x, hx⟩ := by
        rw [← hT₀x]
        exact T₀_equiv.symm_apply_apply ⟨x, hx⟩
      simp [S, hproj, hsymm]
    have hrange_le : LinearMap.range ((S * T - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
        Submodule.map ((S * T - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) N := by
      rintro y ⟨x, rfl⟩
      have huN : N.starProjection x ∈ N := N.starProjection_apply_mem x
      have hvN : x - N.starProjection x ∈ Nᗮ := fun w hw =>
        inner_eq_zero_symm.mp (N.starProjection_inner_eq_zero x w hw)
      refine ⟨N.starProjection x, huN, ?_⟩
      have heq : N.starProjection x + (x - N.starProjection x) = x := by abel
      conv_rhs => rw [← heq]
      simp only [LinearMap.map_add, ContinuousLinearMap.coe_coe]
      rw [hST_vanish _ hvN, add_zero]
    have := hT.ker_finiteDimensional
    have : FiniteDimensional ℂ (Submodule.map ((S * T - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) N) :=
      Module.Finite.map _ _
    exact Submodule.finiteDimensional_of_le hrange_le
  · have hTS_vanish : ∀ y ∈ R, (T * S - 1) y = 0 := by
      intro y hy
      have hproj : R.orthogonalProjectionOnto y = ⟨y, hy⟩ := by
        ext
        simp [Submodule.starProjection_eq_self_iff.mpr hy]
      have hT_inv : T ((T₀_equiv.symm ⟨y, hy⟩ : Nᗮ) : H) = y :=
        congrArg Subtype.val (T₀_equiv.apply_symm_apply ⟨y, hy⟩)
      simp [S, hproj, hT_inv]
    have hRort_fd : FiniteDimensional ℂ (Rᗮ) := by
      let f : Rᗮ →ₗ[ℂ] H ⧸ R := R.mkQ.comp Rᗮ.subtype
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro ⟨y, hy⟩ h0
        have hyR : y ∈ R := (Submodule.Quotient.mk_eq_zero R).mp h0
        have hmem : y ∈ R ⊓ Rᗮ := ⟨hyR, hy⟩
        rw [Submodule.inf_orthogonal_eq_bot R, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      have := hT.coker_finiteDimensional
      exact Module.Finite.of_injective f hf_inj
    have hrange_le : LinearMap.range ((T * S - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
        Submodule.map ((T * S - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) Rᗮ := by
      rintro z ⟨y, rfl⟩
      have huR : R.starProjection y ∈ R := R.starProjection_apply_mem y
      have hvR : y - R.starProjection y ∈ Rᗮ := fun w hw =>
        inner_eq_zero_symm.mp (R.starProjection_inner_eq_zero y w hw)
      refine ⟨y - R.starProjection y, hvR, ?_⟩
      have heq : R.starProjection y + (y - R.starProjection y) = y := by abel
      conv_rhs => rw [← heq]
      simp only [LinearMap.map_add, ContinuousLinearMap.coe_coe]
      rw [hTS_vanish _ huR, zero_add]
    have := hRort_fd
    have : FiniteDimensional ℂ (Submodule.map ((T * S - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) Rᗮ) :=
      Module.Finite.map _ _
    exact Submodule.finiteDimensional_of_le hrange_le

/-- **Atkinson's theorem** (Calkin algebra characterization, compact operators):
`T : H →L[ℂ] H` is Fredholm if and only if `T` is invertible modulo compact operators. -/
theorem atkinson_theorem (T : H →L[ℂ] H) :
    IsFredholm T ↔
      ∃ S : H →L[ℂ] H,
        IsCompactOperator ((S * T - 1 : H →L[ℂ] H) : H → H) ∧
        IsCompactOperator ((T * S - 1 : H →L[ℂ] H) : H → H) := by
  constructor
  · intro hT
    obtain ⟨S, hST, hTS⟩ := invertible_mod_finiteRank_of_isFredholm hT
    exact ⟨S, isCompactOperator_of_isFiniteRank hST, isCompactOperator_of_isFiniteRank hTS⟩
  · exact isFredholm_of_invertible_mod_compact

/-- **Atkinson's theorem** (finite-rank parametrix characterization):
`T : H →L[ℂ] H` is Fredholm if and only if `T` is invertible modulo finite-rank operators. -/
theorem atkinson_theorem_finiteRank (T : H →L[ℂ] H) :
    IsFredholm T ↔
      ∃ S : H →L[ℂ] H, IsFiniteRank (S * T - 1) ∧ IsFiniteRank (T * S - 1) := by
  constructor
  · exact invertible_mod_finiteRank_of_isFredholm
  · rintro ⟨S, hST, hTS⟩
    exact isFredholm_of_invertible_mod_compact
      ⟨S, isCompactOperator_of_isFiniteRank hST, isCompactOperator_of_isFiniteRank hTS⟩

end AtkinsonTheorem
