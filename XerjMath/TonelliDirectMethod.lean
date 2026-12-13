module

public import Mathlib

/-!
# Tonelli's Theorem (Direct Method in Calculus of Variations)

Formalization of Tonelli's direct-method existence and uniqueness theorems in
reflexive Banach spaces and Hilbert spaces:
1. `isCompact_closedBall_weakSpace`: In any reflexive real normed space `E`,
   closed balls are compact in the weak topology `WeakSpace ℝ E` (via
   Banach-Alaoglu `WeakDual.isCompact_closedBall` on the bidual).
2. `isCompact_closedBall_weakSpace_hilbert`: Direct Riesz-representation version
   in any real Hilbert space `H`.
3. `tonelli_reflexive` / `tonelli_hilbert`: Any coercive, weakly lower
   semicontinuous functional `F : E → ℝ` on a nonempty weakly closed subset `K`
   attains its global minimum on `K`.
4. `tonelli_reflexive_convex` / `tonelli_hilbert_convex`: Any coercive,
   continuous, convex functional `F : E → ℝ` on a nonempty closed convex subset
   `K` attains its global minimum on `K` (via Mazur's lemma).
5. `unique_minimizer_of_strictConvexOn`: Uniqueness of the global minimizer
   when `F` is strictly convex on `K`.
-/

public section

namespace TonelliDirectMethod

section WeakCompactness

/-- In any reflexive real normed space `E` (meaning the canonical evaluation map
`x ↦ (φ ↦ φ x)` into the bidual `StrongDual ℝ (StrongDual ℝ E)` is surjective),
every closed ball `Metric.closedBall 0 R` is compact in `WeakSpace ℝ E`. -/
theorem isCompact_closedBall_weakSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (heval : Function.Surjective (fun x : E => (ContinuousLinearMap.apply ℝ ℝ x : StrongDual ℝ E →L[ℝ] ℝ)))
    (R : ℝ) :
    IsCompact ((toWeakSpace ℝ E) '' Metric.closedBall (0 : E) R) := by
  let evalLM : E →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
    { toFun := fun x => ContinuousLinearMap.apply ℝ ℝ x
      map_add' := fun x y => by ext φ; simp
      map_smul' := fun c x => by ext φ; simp }
  let evalCLM : E →L[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
    LinearMap.mkContinuous evalLM 1 (fun x => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (evalLM x) (norm_nonneg x) fun φ => ?_
      dsimp only [evalLM]
      simpa [mul_comm] using φ.le_opNorm x)
  have hnorm_eval : ∀ x : E, ‖evalCLM x‖ = ‖x‖ := by
    intro x
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound (evalCLM x) (norm_nonneg x) fun φ => ?_
      dsimp only [evalCLM, evalLM]
      simpa [mul_comm] using φ.le_opNorm x
    · by_cases hx : x = 0
      · subst hx; rw [norm_zero]; exact norm_nonneg (evalCLM 0)
      · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
        calc ‖x‖ = ‖φ x‖ := by rw [hφ_val]; simp
          _ = ‖evalCLM x φ‖ := rfl
          _ ≤ ‖evalCLM x‖ * ‖φ‖ := (evalCLM x).le_opNorm φ
          _ = ‖evalCLM x‖ := by rw [hφ_norm, mul_one]
  have hinj : Function.Injective evalCLM := by
    intro x y hxy
    have h0 : evalCLM (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hnorm0 : ‖evalCLM (x - y)‖ = 0 := by rw [h0]; exact ContinuousLinearMap.opNorm_zero
    rw [hnorm_eval, norm_eq_zero, sub_eq_zero] at hnorm0
    exact hnorm0
  let equiv : E ≃ StrongDual ℝ (StrongDual ℝ E) := Equiv.ofBijective evalCLM ⟨hinj, heval⟩
  let J : WeakSpace ℝ E → WeakDual ℝ (StrongDual ℝ E) := fun x =>
    (WeakDual.toStrongDual (𝕜 := ℝ) (E := StrongDual ℝ E)).symm
      (equiv ((toWeakSpace ℝ E).symm x))
  let J_inv : WeakDual ℝ (StrongDual ℝ E) → WeakSpace ℝ E := fun y =>
    toWeakSpace ℝ E (equiv.symm (WeakDual.toStrongDual y))
  have hJ_cont : Continuous J := by
    refine WeakBilin.continuous_of_continuous_eval _ fun φ => ?_
    change Continuous fun x : WeakSpace ℝ E => φ ((toWeakSpace ℝ E).symm x)
    exact LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ E).flip) φ
  have hJ_inv_cont : Continuous J_inv := by
    refine WeakBilin.continuous_of_continuous_eval _ fun φ => ?_
    change Continuous fun y : WeakDual ℝ (StrongDual ℝ E) => φ ((toWeakSpace ℝ E).symm (J_inv y))
    have h1 : (fun y : WeakDual ℝ (StrongDual ℝ E) => φ ((toWeakSpace ℝ E).symm (J_inv y))) =
        fun y => y φ := by
      ext y
      dsimp only [J_inv]
      rw [LinearEquiv.symm_apply_apply]
      have h_eq : evalCLM (equiv.symm (WeakDual.toStrongDual y)) = WeakDual.toStrongDual y :=
        equiv.apply_symm_apply _
      exact congrFun (congrArg DFunLike.coe h_eq) φ
    rw [h1]
    exact LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ (StrongDual ℝ E))) φ
  let homeo : WeakSpace ℝ E ≃ₜ WeakDual ℝ (StrongDual ℝ E) :=
    { toFun := J
      invFun := J_inv
      left_inv := fun x => by
        dsimp only [J, J_inv]
        simp [equiv.symm_apply_apply]
      right_inv := fun y => by
        dsimp only [J, J_inv]
        simp [equiv.apply_symm_apply]
      continuous_toFun := hJ_cont
      continuous_invFun := hJ_inv_cont }
  have himg : (toWeakSpace ℝ E) '' Metric.closedBall (0 : E) R =
      homeo ⁻¹' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) R) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h1 : WeakDual.toStrongDual (homeo (toWeakSpace ℝ E v)) = evalCLM v := by
        change WeakDual.toStrongDual (J (toWeakSpace ℝ E v)) = evalCLM v
        dsimp only [J]
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
        rfl
      have hdist : ∀ f : StrongDual ℝ (StrongDual ℝ E), dist f 0 = ‖f‖ := fun f => dist_zero_right f
      rw [h1, hdist, hnorm_eval v]
      exact hv
    · intro hx
      refine ⟨(toWeakSpace ℝ E).symm x, ?_, (toWeakSpace ℝ E).apply_symm_apply x⟩
      have h1 : WeakDual.toStrongDual (homeo x) = evalCLM ((toWeakSpace ℝ E).symm x) := by
        change WeakDual.toStrongDual (J x) = evalCLM ((toWeakSpace ℝ E).symm x)
        dsimp only [J]
        rw [LinearEquiv.apply_symm_apply]
        rfl
      have hdist : ∀ f : StrongDual ℝ (StrongDual ℝ E), dist f 0 = ‖f‖ := fun f => dist_zero_right f
      rw [h1, hdist, hnorm_eval] at hx
      exact hx
  rw [himg]
  exact homeo.isCompact_preimage.mpr (WeakDual.isCompact_closedBall 0 R)

/-- In any real Hilbert space `H`, every closed ball `Metric.closedBall 0 R`
is compact in `WeakSpace ℝ H`. -/
theorem isCompact_closedBall_weakSpace_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (R : ℝ) :
    IsCompact ((toWeakSpace ℝ H) '' Metric.closedBall (0 : H) R) := by
  let toD := InnerProductSpace.toDual ℝ H
  let J : WeakSpace ℝ H → WeakDual ℝ H := fun x =>
    (WeakDual.toStrongDual (𝕜 := ℝ) (E := H)).symm (toD ((toWeakSpace ℝ H).symm x))
  let J_inv : WeakDual ℝ H → WeakSpace ℝ H := fun y =>
    toWeakSpace ℝ H (toD.symm (WeakDual.toStrongDual y))
  have hJ_cont : Continuous J := by
    refine WeakBilin.continuous_of_continuous_eval _ fun y => ?_
    change Continuous fun x : WeakSpace ℝ H => (J x) y
    have h1 : (fun x : WeakSpace ℝ H => (J x) y) =
        fun x => (toD y) ((toWeakSpace ℝ H).symm x) := by
      ext x
      dsimp only [J]
      change (toD ((toWeakSpace ℝ H).symm x)) y = (toD y) ((toWeakSpace ℝ H).symm x)
      rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
      exact (real_inner_comm _ _).symm
    rw [h1]
    exact LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ H).flip) (toD y)
  have hJ_inv_cont : Continuous J_inv := by
    refine WeakBilin.continuous_of_continuous_eval _ fun φ => ?_
    change Continuous fun y : WeakDual ℝ H => φ ((toWeakSpace ℝ H).symm (J_inv y))
    have h1 : (fun y : WeakDual ℝ H => φ ((toWeakSpace ℝ H).symm (J_inv y))) =
        fun y => y (toD.symm φ) := by
      ext y
      dsimp only [J_inv]
      rw [LinearEquiv.symm_apply_apply]
      calc φ (toD.symm (WeakDual.toStrongDual y))
          = inner ℝ (toD.symm φ) (toD.symm (WeakDual.toStrongDual y)) :=
              (InnerProductSpace.toDual_symm_apply).symm
        _ = inner ℝ (toD.symm (WeakDual.toStrongDual y)) (toD.symm φ) := real_inner_comm _ _
        _ = (WeakDual.toStrongDual y) (toD.symm φ) := InnerProductSpace.toDual_symm_apply
        _ = y (toD.symm φ) := rfl
    rw [h1]
    exact LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ H)) (toD.symm φ)
  let homeo : WeakSpace ℝ H ≃ₜ WeakDual ℝ H :=
    { toFun := J
      invFun := J_inv
      left_inv := fun x => by dsimp only [J, J_inv]; simp
      right_inv := fun y => by dsimp only [J, J_inv]; simp
      continuous_toFun := hJ_cont
      continuous_invFun := hJ_inv_cont }
  have himg : (toWeakSpace ℝ H) '' Metric.closedBall (0 : H) R =
      homeo ⁻¹' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨v, hv, rfl⟩
      dsimp only [homeo, J]
      change ‖toD v‖ ≤ R
      rw [toD.norm_map]
      exact hv
    · intro hx
      refine ⟨(toWeakSpace ℝ H).symm x, ?_, (toWeakSpace ℝ H).apply_symm_apply x⟩
      dsimp only [homeo, J] at hx
      change ‖toD ((toWeakSpace ℝ H).symm x)‖ ≤ R at hx
      rw [toD.norm_map] at hx
      exact hx
  rw [himg]
  exact homeo.isCompact_preimage.mpr (WeakDual.isCompact_closedBall 0 R)

end WeakCompactness

section TonelliExistence

/-- **Tonelli's theorem (direct method in reflexive Banach spaces)**:
Let `E` be a reflexive real normed space, `K ⊆ E` a nonempty weakly closed subset,
and `F : E → ℝ` a functional that is weakly lower semicontinuous on `K` and coercive
on `K`. Then `F` attains its global minimum on `K`. -/
theorem tonelli_reflexive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (heval : Function.Surjective (fun x : E => (ContinuousLinearMap.apply ℝ ℝ x : StrongDual ℝ E →L[ℝ] ℝ)))
    {K : Set E} (hK_ne : K.Nonempty) (hK_wclosed : IsClosed ((toWeakSpace ℝ E) '' K))
    {F : E → ℝ}
    (hF_wlsc : LowerSemicontinuousOn (F ∘ (toWeakSpace ℝ E).symm) ((toWeakSpace ℝ E) '' K))
    (hF_coer : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ K, R < ‖x‖ → M ≤ F x) :
    ∃ x_min ∈ K, ∀ x ∈ K, F x_min ≤ F x := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  obtain ⟨R₀, hR₀⟩ := hF_coer (F x₀ + 1)
  let R : ℝ := max R₀ ‖x₀‖
  let K_R : Set E := K ∩ Metric.closedBall (0 : E) R
  have hx₀_KR : x₀ ∈ K_R := ⟨hx₀, by simp [R]⟩
  have hKR_compact : IsCompact ((toWeakSpace ℝ E) '' K_R) := by
    have himg : (toWeakSpace ℝ E) '' K_R =
        ((toWeakSpace ℝ E) '' K) ∩ ((toWeakSpace ℝ E) '' Metric.closedBall (0 : E) R) :=
      Set.image_inter (toWeakSpace ℝ E).injective
    rw [himg, Set.inter_comm]
    exact (isCompact_closedBall_weakSpace heval R).inter_right hK_wclosed
  have hKR_wlsc : LowerSemicontinuousOn (F ∘ (toWeakSpace ℝ E).symm) ((toWeakSpace ℝ E) '' K_R) :=
    hF_wlsc.mono (Set.image_mono Set.inter_subset_left)
  obtain ⟨y_min, hy_mem, hy_min⟩ :=
    hKR_wlsc.exists_isMinOn ⟨toWeakSpace ℝ E x₀, Set.mem_image_of_mem _ hx₀_KR⟩ hKR_compact
  obtain ⟨x_min, hx_min_KR, rfl⟩ := hy_mem
  refine ⟨x_min, hx_min_KR.1, fun x hx => ?_⟩
  by_cases hnorm : ‖x‖ ≤ R
  · have hx_KR : x ∈ K_R := ⟨hx, by simpa using hnorm⟩
    have hle := hy_min (Set.mem_image_of_mem _ hx_KR)
    simpa using hle
  · push Not at hnorm
    have hlt_R₀ : R₀ < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hnorm
    have hx₀_le : F x_min ≤ F x₀ := by
      have hle := hy_min (Set.mem_image_of_mem _ hx₀_KR)
      simpa using hle
    have hcoer := hR₀ x hx hlt_R₀
    linarith

/-- **Tonelli's theorem (direct method in Hilbert spaces)**:
Every coercive, weakly lower semicontinuous functional `F : H → ℝ` on a nonempty
weakly closed subset `K` of a real Hilbert space `H` attains its global minimum on `K`. -/
theorem tonelli_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hK_ne : K.Nonempty) (hK_wclosed : IsClosed ((toWeakSpace ℝ H) '' K))
    {F : H → ℝ}
    (hF_wlsc : LowerSemicontinuousOn (F ∘ (toWeakSpace ℝ H).symm) ((toWeakSpace ℝ H) '' K))
    (hF_coer : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ K, R < ‖x‖ → M ≤ F x) :
    ∃ x_min ∈ K, ∀ x ∈ K, F x_min ≤ F x := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  obtain ⟨R₀, hR₀⟩ := hF_coer (F x₀ + 1)
  let R : ℝ := max R₀ ‖x₀‖
  let K_R : Set H := K ∩ Metric.closedBall (0 : H) R
  have hx₀_KR : x₀ ∈ K_R := ⟨hx₀, by simp [R]⟩
  have hKR_compact : IsCompact ((toWeakSpace ℝ H) '' K_R) := by
    have himg : (toWeakSpace ℝ H) '' K_R =
        ((toWeakSpace ℝ H) '' K) ∩ ((toWeakSpace ℝ H) '' Metric.closedBall (0 : H) R) :=
      Set.image_inter (toWeakSpace ℝ H).injective
    rw [himg, Set.inter_comm]
    exact (isCompact_closedBall_weakSpace_hilbert R).inter_right hK_wclosed
  have hKR_wlsc : LowerSemicontinuousOn (F ∘ (toWeakSpace ℝ H).symm) ((toWeakSpace ℝ H) '' K_R) :=
    hF_wlsc.mono (Set.image_mono Set.inter_subset_left)
  obtain ⟨y_min, hy_mem, hy_min⟩ :=
    hKR_wlsc.exists_isMinOn ⟨toWeakSpace ℝ H x₀, Set.mem_image_of_mem _ hx₀_KR⟩ hKR_compact
  obtain ⟨x_min, hx_min_KR, rfl⟩ := hy_mem
  refine ⟨x_min, hx_min_KR.1, fun x hx => ?_⟩
  by_cases hnorm : ‖x‖ ≤ R
  · have hx_KR : x ∈ K_R := ⟨hx, by simpa using hnorm⟩
    have hle := hy_min (Set.mem_image_of_mem _ hx_KR)
    simpa using hle
  · push Not at hnorm
    have hlt_R₀ : R₀ < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hnorm
    have hx₀_le : F x_min ≤ F x₀ := by
      have hle := hy_min (Set.mem_image_of_mem _ hx₀_KR)
      simpa using hle
    have hcoer := hR₀ x hx hlt_R₀
    linarith

/-- Mazur's lemma helper: a closed convex subset of a real normed space is weakly closed. -/
lemma isClosed_toWeakSpace_of_isClosed_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    IsClosed ((toWeakSpace ℝ E) '' K) := by
  have h := hK_conv.toWeakSpace_closure ℝ
  rw [hK_closed.closure_eq] at h
  rw [h]
  exact isClosed_closure

/-- A continuous convex functional `F : E → ℝ` on a closed convex subset `K` is
weakly lower semicontinuous on `K`. -/
lemma weak_lsc_of_continuousOn_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_closed : IsClosed K)
    {F : E → ℝ} (hF_cont : ContinuousOn F K) (hF_conv : ConvexOn ℝ K F) :
    LowerSemicontinuousOn (F ∘ (toWeakSpace ℝ E).symm) ((toWeakSpace ℝ E) '' K) := by
  intro y hy c hc
  have hsub_closed : IsClosed {x ∈ K | F x ≤ c} := by
    have hclosed_sub : IsClosed ((Subtype.val : K → E) '' (K.domRestrict F ⁻¹' Set.Iic c)) := by
      have hpre : IsClosed (K.domRestrict F ⁻¹' Set.Iic c) :=
        isClosed_Iic.preimage hF_cont.domRestrict
      exact hK_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hpre
    convert hclosed_sub using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Set.domRestrict_apply,
      Set.mem_Iic, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hx, hFx⟩ => ⟨hx, hFx⟩, fun ⟨hx, hFx⟩ => ⟨hx, hFx⟩⟩
  have hsub_conv : Convex ℝ {x ∈ K | F x ≤ c} := hF_conv.convex_le c
  have hwclosed : IsClosed ((toWeakSpace ℝ E) '' {x ∈ K | F x ≤ c}) :=
    isClosed_toWeakSpace_of_isClosed_convex hsub_closed hsub_conv
  have hnot : y ∉ (toWeakSpace ℝ E) '' {x ∈ K | F x ≤ c} := by
    rintro ⟨x, ⟨_, hFx⟩, rfl⟩
    change c < F x at hc
    linarith
  have hnhds := hwclosed.isOpen_compl.mem_nhds hnot
  refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono hnhds fun z hz hz_in => ?_)
  obtain ⟨x, hx, rfl⟩ := hz_in
  by_contra! hle
  exact hz ⟨x, ⟨hx, hle⟩, rfl⟩

/-- **Tonelli's theorem for convex functionals in reflexive Banach spaces**:
Every coercive, continuous, convex functional `F : E → ℝ` on a nonempty closed
convex subset `K` of a reflexive real normed space `E` attains its global minimum on `K`. -/
theorem tonelli_reflexive_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (heval : Function.Surjective (fun x : E => (ContinuousLinearMap.apply ℝ ℝ x : StrongDual ℝ E →L[ℝ] ℝ)))
    {K : Set E} (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {F : E → ℝ} (hF_cont : ContinuousOn F K) (hF_conv : ConvexOn ℝ K F)
    (hF_coer : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ K, R < ‖x‖ → M ≤ F x) :
    ∃ x_min ∈ K, ∀ x ∈ K, F x_min ≤ F x :=
  tonelli_reflexive heval hK_ne (isClosed_toWeakSpace_of_isClosed_convex hK_closed hK_conv)
    (weak_lsc_of_continuousOn_convex hK_closed hF_cont hF_conv) hF_coer

/-- **Tonelli's theorem for convex functionals in Hilbert spaces**:
Every coercive, continuous, convex functional `F : H → ℝ` on a nonempty closed
convex subset `K` of a real Hilbert space `H` attains its global minimum on `K`. -/
theorem tonelli_hilbert_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {F : H → ℝ} (hF_cont : ContinuousOn F K) (hF_conv : ConvexOn ℝ K F)
    (hF_coer : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ K, R < ‖x‖ → M ≤ F x) :
    ∃ x_min ∈ K, ∀ x ∈ K, F x_min ≤ F x :=
  tonelli_hilbert hK_ne (isClosed_toWeakSpace_of_isClosed_convex hK_closed hK_conv)
    (weak_lsc_of_continuousOn_convex hK_closed hF_cont hF_conv) hF_coer

/-- **Uniqueness of minimizers under strict convexity**:
If `F : E → ℝ` is strictly convex on a convex set `K`, then any two global
minimizers of `F` on `K` are equal. -/
theorem unique_minimizer_of_strictConvexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {F : E → ℝ} (hF_sconv : StrictConvexOn ℝ K F)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K)
    (hmin₁ : ∀ x ∈ K, F x₁ ≤ F x) (hmin₂ : ∀ x ∈ K, F x₂ ≤ F x) :
    x₁ = x₂ := by
  by_contra hne
  have hhalf_mem : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ K :=
    hK_conv hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := hF_sconv.2 hx₁ hx₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : F x₁ = F x₂ := le_antisymm (hmin₁ x₂ hx₂) (hmin₂ x₁ hx₁)
  have hmin_le : F x₁ ≤ F ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₁ _ hhalf_mem
  dsimp only [smul_eq_mul] at hlt
  linarith

end TonelliExistence

end TonelliDirectMethod
