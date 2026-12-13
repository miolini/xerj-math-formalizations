module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace AdiabaticTheorem

open Complex MeasureTheory intervalIntegral

section GeneralAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- If `P(s)^2 = P(s)` and `P` is differentiable at `s`, then `P(s) * P'(s) * P(s) = 0`. -/
lemma proj_deriv_proj_eq_zero {P : ℝ → A} (hP_idem : ∀ t, P t * P t = P t)
    {s : ℝ} (hP_diff : DifferentiableAt ℝ P s) :
    P s * deriv P s * P s = 0 := by
  have hsq : HasDerivAt (fun t => P t * P t) (deriv P s * P s + P s * deriv P s) s :=
    hP_diff.hasDerivAt.mul hP_diff.hasDerivAt
  have hsq' : HasDerivAt (fun t => P t * P t) (deriv P s) s := by
    simpa [hP_idem] using hP_diff.hasDerivAt
  have heq : deriv P s * P s + P s * deriv P s = deriv P s := hsq.unique hsq'
  have h1 : P s * (deriv P s * P s + P s * deriv P s) * P s = P s * deriv P s * P s := by
    rw [heq]
  rw [mul_add, add_mul, mul_assoc, mul_assoc, hP_idem s,
    ← mul_assoc (P s) (P s) (deriv P s), hP_idem s] at h1
  have h2 : P s * deriv P s * P s + P s * deriv P s * P s = P s * deriv P s * P s := by
    simpa [mul_assoc] using h1
  calc P s * deriv P s * P s
      = (P s * deriv P s * P s + P s * deriv P s * P s) - P s * deriv P s * P s := by
          abel
    _ = P s * deriv P s * P s - P s * deriv P s * P s := by rw [h2]
    _ = 0 := sub_self _

/-- Commutator identity for Kato's generator `K_P(s) = [P'(s), P(s)]`:
`[[P'(s), P(s)], P(s)] = P'(s)`. -/
lemma kato_commutator_identity {P : ℝ → A} (hP_idem : ∀ t, P t * P t = P t)
    {s : ℝ} (hP_diff : DifferentiableAt ℝ P s) :
    (deriv P s * P s - P s * deriv P s) * P s -
      P s * (deriv P s * P s - P s * deriv P s) = deriv P s := by
  have hsq : HasDerivAt (fun t => P t * P t) (deriv P s * P s + P s * deriv P s) s :=
    hP_diff.hasDerivAt.mul hP_diff.hasDerivAt
  have hsq' : HasDerivAt (fun t => P t * P t) (deriv P s) s := by
    simpa [hP_idem] using hP_diff.hasDerivAt
  have heq : deriv P s * P s + P s * deriv P s = deriv P s := hsq.unique hsq'
  have h0 : P s * deriv P s * P s = 0 := proj_deriv_proj_eq_zero hP_idem hP_diff
  calc (deriv P s * P s - P s * deriv P s) * P s - P s * (deriv P s * P s - P s * deriv P s)
      = deriv P s * (P s * P s) - P s * deriv P s * P s -
          (P s * deriv P s * P s - (P s * P s) * deriv P s) := by noncomm_ring
    _ = deriv P s * P s - 0 - (0 - P s * deriv P s) := by rw [hP_idem s, h0]
    _ = deriv P s * P s + P s * deriv P s := by noncomm_ring
    _ = deriv P s := heq

/-- **Kato's adiabatic intertwining theorem**:
If `P(s)` is a differentiable family of projections (`P(s)^2 = P(s)`) commuting with `H(s)`,
and `U_ad(s)` (with inverse `V_ad(s)`) solves Kato's adiabatic equation
`U_ad'(s) = (-i T H(s) + [P'(s), P(s)]) U_ad(s)` with `U_ad(0) = 1`, then `U_ad(s)`
intertwines `P(0)` and `P(s)`: `P(s) * U_ad(s) = U_ad(s) * P(0)` for all `s ∈ [0, 1]`. -/
theorem kato_intertwining [CompleteSpace A] (H P U_ad V_ad : ℝ → A) (T : ℝ)
    (hP_idem : ∀ s, P s * P s = P s)
    (hP_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ P s)
    (hHP : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s * P s = P s * H s)
    (hU0 : U_ad 0 = 1)
    (hVU : ∀ s ∈ Set.Icc (0 : ℝ) 1, V_ad s * U_ad s = 1)
    (hUV : ∀ s ∈ Set.Icc (0 : ℝ) 1, U_ad s * V_ad s = 1)
    (hU_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt U_ad
      ((-I * (T : ℂ)) • H s * U_ad s + (deriv P s * P s - P s * deriv P s) * U_ad s) s)
    (hV_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt V_ad
      (-(V_ad s * ((-I * (T : ℂ)) • H s + (deriv P s * P s - P s * deriv P s)))) s) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, P s * U_ad s = U_ad s * P 0 := by
  let W : ℝ → A := fun s => V_ad s * P s * U_ad s
  have hW_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt W 0 s := by
    intro s hs
    have h1 := (hV_deriv s hs).mul (hP_diff s hs).hasDerivAt
    have h2 := h1.mul (hU_deriv s hs)
    convert h2 using 1
    have hcomm := kato_commutator_identity hP_idem (hP_diff s hs)
    have hHP_s := hHP s hs
    calc (0 : A)
        = V_ad s * (((-I * (T : ℂ)) • (P s * H s - H s * P s)) +
            (deriv P s - ((deriv P s * P s - P s * deriv P s) * P s -
              P s * (deriv P s * P s - P s * deriv P s)))) * U_ad s := by
            rw [hHP_s, sub_self, smul_zero, zero_add, hcomm, sub_self, mul_zero, zero_mul]
      _ = (-(V_ad s * ((-I * (T : ℂ)) • H s + (deriv P s * P s - P s * deriv P s))) * P s +
            V_ad s * deriv P s) * U_ad s +
          V_ad s * P s *
            ((-I * (T : ℂ)) • H s * U_ad s + (deriv P s * P s - P s * deriv P s) * U_ad s) := by
          simp only [neg_mul, neg_smul, smul_sub, smul_mul_assoc]
          noncomm_ring
  have hW_const : ∀ s ∈ Set.Icc (0 : ℝ) 1, W s = W 0 := by
    intro s hs
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s)
      (f := W) (f' := fun _ => (0 : A))
      (fun t ht => hW_deriv t (by rw [Set.uIcc_of_le hs.1] at ht; exact ⟨ht.1, ht.2.trans hs.2⟩))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hFTC
    exact (sub_eq_zero.mp hFTC.symm)
  intro s hs
  have hs0 := hW_const s hs
  have hV0 : V_ad 0 = 1 := by
    have h := hVU 0 (Set.left_mem_Icc.mpr zero_le_one)
    rwa [hU0, mul_one] at h
  simp only [W, hU0, hV0, one_mul, mul_one] at hs0
  calc P s * U_ad s
      = (U_ad s * V_ad s) * (P s * U_ad s) := by rw [hUV s hs, one_mul]
    _ = U_ad s * (V_ad s * P s * U_ad s) := by noncomm_ring
    _ = U_ad s * P 0 := by rw [hs0]

/-- Reduced resolvent commutator identity:
If `(H(s) - E(s) • 1) R(s) = 1 - P(s)`, `R(s) (H(s) - E(s) • 1) = 1 - P(s)`,
`H(s) P(s) = E(s) • P(s)`, `P(s) H(s) = E(s) • P(s)`, and `P(s)^2 = P(s)`,
then `F(s) := R(s) P'(s) P(s) - P(s) P'(s) R(s)` satisfies `[H(s), F(s)] = P'(s)`. -/
lemma reduced_resolvent_commutator {H P R : ℝ → A} {E : ℝ → ℂ}
    (hP_idem : ∀ t, P t * P t = P t)
    (hHP : ∀ s, H s * P s = E s • P s)
    (hPH : ∀ s, P s * H s = E s • P s)
    (hHR : ∀ s, (H s - E s • 1) * R s = 1 - P s)
    (hRH : ∀ s, R s * (H s - E s • 1) = 1 - P s)
    {s : ℝ} (hP_diff : DifferentiableAt ℝ P s) :
    H s * (R s * deriv P s * P s - P s * deriv P s * R s) -
      (R s * deriv P s * P s - P s * deriv P s * R s) * H s = deriv P s := by
  have hsq : HasDerivAt (fun t => P t * P t) (deriv P s * P s + P s * deriv P s) s :=
    hP_diff.hasDerivAt.mul hP_diff.hasDerivAt
  have hsq' : HasDerivAt (fun t => P t * P t) (deriv P s) s := by
    simpa [hP_idem] using hP_diff.hasDerivAt
  have heq : deriv P s * P s + P s * deriv P s = deriv P s := hsq.unique hsq'
  have h0 : P s * deriv P s * P s = 0 := proj_deriv_proj_eq_zero hP_idem hP_diff
  have hHR' : H s * R s = E s • R s + (1 - P s) := by
    have h := hHR s
    rw [sub_mul, smul_mul_assoc, one_mul] at h
    exact eq_add_of_sub_eq' h
  have hRH' : R s * H s = E s • R s + (1 - P s) := by
    have h := hRH s
    rw [mul_sub, mul_smul_comm, mul_one] at h
    exact eq_add_of_sub_eq' h
  calc H s * (R s * deriv P s * P s - P s * deriv P s * R s) -
        (R s * deriv P s * P s - P s * deriv P s * R s) * H s
      = (H s * R s) * (deriv P s * P s) - (H s * P s) * (deriv P s * R s) -
          (R s * deriv P s * (P s * H s) - P s * deriv P s * (R s * H s)) := by
          noncomm_ring
    _ = (E s • R s + (1 - P s)) * (deriv P s * P s) - (E s • P s) * (deriv P s * R s) -
          (R s * deriv P s * (E s • P s) - P s * deriv P s * (E s • R s + (1 - P s))) := by
          rw [hHR', hHP s, hPH s, hRH']
    _ = (1 - P s) * (deriv P s * P s) + P s * deriv P s * (1 - P s) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
          noncomm_ring
    _ = (deriv P s * P s - P s * deriv P s * P s) + (P s * deriv P s - P s * deriv P s * P s) := by
          noncomm_ring
    _ = deriv P s * P s + P s * deriv P s := by
          rw [h0, sub_zero, sub_zero]
    _ = deriv P s := heq

/-- **Quantum adiabatic theorem**:
For a family `H(s)` on `s ∈ [0, 1]` with gapped projection `P(s)` (`H(s) P(s) = E(s) P(s)`),
reduced resolvent `R(s)`, and `C^1` auxiliary operator `F(s) = R(s) P'(s) P(s) - P(s) P'(s) R(s)`,
the true Schrödinger evolution `U_T'(s) = -i T H(s) U_T(s)` (with `‖U_T(s)‖ ≤ M`, `‖V_T(s)‖ ≤ M`)
satisfies `‖U_T(s) * P(0) - P(s) * U_T(s) * P(0)‖ ≤ C / T` for all `T > 0` and `s ∈ [0, 1]`. -/
theorem quantum_adiabatic_theorem [CompleteSpace A] (H P R U_T V_T : ℝ → A) (E : ℝ → ℂ)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (hP_idem : ∀ s, P s * P s = P s)
    (hP_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ P s)
    (hP'_cont : ContinuousOn (deriv P) (Set.Icc (0 : ℝ) 1))
    (hR_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ R s)
    (hP'_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv P) s)
    (hF'_cont : ContinuousOn (deriv (fun s => R s * deriv P s * P s - P s * deriv P s * R s))
      (Set.Icc (0 : ℝ) 1))
    (hHP : ∀ s, H s * P s = E s • P s)
    (hPH : ∀ s, P s * H s = E s • P s)
    (hHR : ∀ s, (H s - E s • 1) * R s = 1 - P s)
    (hRH : ∀ s, R s * (H s - E s • 1) = 1 - P s)
    (hU0 : U_T 0 = 1)
    (hVU : ∀ s ∈ Set.Icc (0 : ℝ) 1, V_T s * U_T s = 1)
    (hUV : ∀ s ∈ Set.Icc (0 : ℝ) 1, U_T s * V_T s = 1)
    (hU_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖U_T s‖ ≤ M)
    (hV_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖V_T s‖ ≤ M)
    (hU_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt U_T ((-I * (T : ℂ)) • H s * U_T s) s)
    (hV_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt V_T ((I * (T : ℂ)) • (V_T s * H s)) s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖U_T s * P 0 - P s * U_T s * P 0‖ ≤ C / T := by
  let F : ℝ → A := fun s => R s * deriv P s * P s - P s * deriv P s * R s
  have hF_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ F s := by
    intro s hs
    exact (((hR_diff s hs).mul (hP'_diff s hs)).mul (hP_diff s hs)).sub
      (((hP_diff s hs).mul (hP'_diff s hs)).mul (hR_diff s hs))
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    fun s hs => (hF_diff s hs).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn V_T (Set.Icc (0 : ℝ) 1) :=
    fun s hs => (hV_deriv s hs).continuousAt.continuousWithinAt
  have hU_cont : ContinuousOn U_T (Set.Icc (0 : ℝ) 1) :=
    fun s hs => (hU_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  obtain ⟨MF', hMF'⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'_cont
  let MF_pos : ℝ := max MF 0
  let MF'_pos : ℝ := max MF' 0
  have hMF_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖F s‖ ≤ MF_pos :=
    fun s hs => (hMF s hs).trans (le_max_left _ _)
  have hMF'_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv F s‖ ≤ MF'_pos :=
    fun s hs => (hMF' s hs).trans (le_max_left _ _)
  refine ⟨(2 * M * MF_pos + M ^ 3 * MF'_pos) * ‖P 0‖, by positivity, fun s hs => ?_⟩
  have hIcc_sub : Set.Icc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_right hs.2
  have huIcc_sub : Set.uIcc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hs.1]
    exact hIcc_sub
  have hG1 : ∀ u ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun t => V_T t * P t * U_T t) (V_T u * deriv P u * U_T u) u := by
    intro u hu
    have hu1 := huIcc_sub hu
    have hd := ((hV_deriv u hu1).mul (hP_diff u hu1).hasDerivAt).mul (hU_deriv u hu1)
    convert hd using 1
    have hcommHP : H u * P u = P u * H u := (hHP u).trans (hPH u).symm
    simp only [Pi.mul_apply, neg_mul, neg_smul, mul_neg, smul_mul_assoc, mul_smul_comm,
      mul_assoc, add_mul, hcommHP]
    abel
  have hG2 : ∀ u ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun t => V_T t * F t * U_T t)
        ((I * (T : ℂ)) • (V_T u * deriv P u * U_T u) + V_T u * deriv F u * U_T u) u := by
    intro u hu
    have hu1 := huIcc_sub hu
    have hd := ((hV_deriv u hu1).mul (hF_diff u hu1).hasDerivAt).mul (hU_deriv u hu1)
    convert hd using 1
    have hcomm := reduced_resolvent_commutator hP_idem hHP hPH hHR hRH (hP_diff u hu1)
    calc (I * (T : ℂ)) • (V_T u * deriv P u * U_T u) + V_T u * deriv F u * U_T u
        = (I * (T : ℂ)) • (V_T u * (H u * F u - F u * H u) * U_T u) +
            V_T u * deriv F u * U_T u := by rw [hcomm]
      _ = ((I * (T : ℂ)) • (V_T u * H u) * F u + V_T u * deriv F u) * U_T u +
            V_T u * F u * ((-I * (T : ℂ)) • H u * U_T u) := by
          simp only [neg_mul, neg_smul, mul_neg, sub_eq_add_neg, smul_add, smul_neg,
            smul_mul_assoc, mul_smul_comm, mul_assoc, add_mul, mul_add]
          abel
  have hG1_int : IntervalIntegrable (fun u => V_T u * deriv P u * U_T u) volume 0 s := by
    have hc : ContinuousOn (fun u => V_T u * deriv P u * U_T u) (Set.uIcc 0 s) :=
      ((hV_cont.mono huIcc_sub).mul (hP'_cont.mono huIcc_sub)).mul (hU_cont.mono huIcc_sub)
    exact hc.intervalIntegrable
  have hG2_int : IntervalIntegrable
      (fun u => (I * (T : ℂ)) • (V_T u * deriv P u * U_T u) + V_T u * deriv F u * U_T u)
      volume 0 s := by
    have hc1 : ContinuousOn (fun u => V_T u * deriv P u * U_T u) (Set.uIcc 0 s) :=
      ((hV_cont.mono huIcc_sub).mul (hP'_cont.mono huIcc_sub)).mul (hU_cont.mono huIcc_sub)
    have hc2 : ContinuousOn (fun u => V_T u * deriv F u * U_T u) (Set.uIcc 0 s) :=
      ((hV_cont.mono huIcc_sub).mul (hF'_cont.mono huIcc_sub)).mul (hU_cont.mono huIcc_sub)
    exact ((continuousOn_const.smul hc1).add hc2).intervalIntegrable
  have hFTC1 : ∫ u in (0 : ℝ)..s, V_T u * deriv P u * U_T u =
      V_T s * P s * U_T s - V_T 0 * P 0 * U_T 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG1 hG1_int
  have hFTC2 : ∫ u in (0 : ℝ)..s,
      ((I * (T : ℂ)) • (V_T u * deriv P u * U_T u) + V_T u * deriv F u * U_T u) =
      V_T s * F s * U_T s - V_T 0 * F 0 * U_T 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG2 hG2_int
  have h_add : ∫ u in (0 : ℝ)..s,
      ((I * (T : ℂ)) • (V_T u * deriv P u * U_T u) + V_T u * deriv F u * U_T u) =
      (I * (T : ℂ)) • (∫ u in (0 : ℝ)..s, V_T u * deriv P u * U_T u) +
        ∫ u in (0 : ℝ)..s, V_T u * deriv F u * U_T u := by
    have hc2 : ContinuousOn (fun u => V_T u * deriv F u * U_T u) (Set.uIcc 0 s) :=
      ((hV_cont.mono huIcc_sub).mul (hF'_cont.mono huIcc_sub)).mul (hU_cont.mono huIcc_sub)
    have hadd := intervalIntegral.integral_add (μ := volume)
      (hG1_int.smul (I * (T : ℂ))) hc2.intervalIntegrable
    simpa [intervalIntegral.integral_smul] using hadd
  have hV0 : V_T 0 = 1 := by
    have h := hVU 0 (Set.left_mem_Icc.mpr zero_le_one)
    rwa [hU0, mul_one] at h
  rw [h_add, hFTC1] at hFTC2
  have h_iT : I * (T : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne')
  have h_diff_VPU : V_T s * P s * U_T s - P 0 =
      (I * (T : ℂ))⁻¹ • (V_T s * F s * U_T s - F 0 -
        ∫ u in (0 : ℝ)..s, V_T u * deriv F u * U_T u) := by
    have h_eq : (I * (T : ℂ)) • (V_T s * P s * U_T s - P 0) =
        V_T s * F s * U_T s - F 0 - ∫ u in (0 : ℝ)..s, V_T u * deriv F u * U_T u := by
      simp only [hU0, hV0, one_mul, mul_one] at hFTC2
      exact eq_sub_of_add_eq hFTC2
    rw [← h_eq, smul_smul, inv_mul_cancel₀ h_iT, one_smul]
  have h_diff_PU : P s * U_T s - U_T s * P 0 =
      (I * (T : ℂ))⁻¹ • (F s * U_T s - U_T s * F 0 -
        U_T s * ∫ u in (0 : ℝ)..s, V_T u * deriv F u * U_T u) := by
    have hmul := congr_arg (fun X => U_T s * X) h_diff_VPU
    simp only [mul_sub, ← mul_assoc, hUV s hs, one_mul, mul_smul_comm] at hmul
    exact hmul
  have h_int_norm : ‖∫ u in (0 : ℝ)..s, V_T u * deriv F u * U_T u‖ ≤ M ^ 2 * MF'_pos := by
    have hle : ∀ u ∈ Set.Icc (0 : ℝ) s, ‖V_T u * deriv F u * U_T u‖ ≤ M ^ 2 * MF'_pos := by
      intro u hu
      have hu1 := hIcc_sub hu
      calc ‖V_T u * deriv F u * U_T u‖
          ≤ ‖V_T u‖ * ‖deriv F u‖ * ‖U_T u‖ := (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ M * MF'_pos * M := by
            gcongr
            · exact hV_bound u hu1
            · exact hMF'_le u hu1
            · exact hU_bound u hu1
        _ = M ^ 2 * MF'_pos := by ring
    calc ‖∫ u in (0 : ℝ)..s, V_T u * deriv F u * U_T u‖
        ≤ (M ^ 2 * MF'_pos) * |s - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
            rw [Set.uIoc_of_le hs.1] at hu
            exact hle u ⟨hu.1.le, hu.2⟩
      _ = (M ^ 2 * MF'_pos) * s := by rw [sub_zero, abs_of_nonneg hs.1]
      _ ≤ (M ^ 2 * MF'_pos) * 1 := by gcongr; exact hs.2
      _ = M ^ 2 * MF'_pos := mul_one _
  have h_PU_norm : ‖P s * U_T s - U_T s * P 0‖ ≤ (2 * M * MF_pos + M ^ 3 * MF'_pos) / T := by
    have hnorm_iT : ‖(I * (T : ℂ))⁻¹‖ = 1 / T := by
      rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hT.le, one_div]
    rw [h_diff_PU, norm_smul, hnorm_iT, one_div, inv_mul_eq_div]
    gcongr
    calc ‖F s * U_T s - U_T s * F 0 - U_T s * ∫ u in (0 : ℝ)..s, V_T u * deriv F u * U_T u‖
        ≤ ‖F s * U_T s - U_T s * F 0‖ +
            ‖U_T s * ∫ u in (0 : ℝ)..s, V_T u * deriv F u * U_T u‖ := norm_sub_le _ _
      _ ≤ (‖F s * U_T s‖ + ‖U_T s * F 0‖) +
            ‖U_T s‖ * ‖∫ u in (0 : ℝ)..s, V_T u * deriv F u * U_T u‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_mul_le _ _
      _ ≤ (‖F s‖ * ‖U_T s‖ + ‖U_T s‖ * ‖F 0‖) +
            ‖U_T s‖ * ‖∫ u in (0 : ℝ)..s, V_T u * deriv F u * U_T u‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ ≤ (MF_pos * M + M * MF_pos) + M * (M ^ 2 * MF'_pos) := by
          gcongr
          · exact hMF_le s hs
          · exact hU_bound s hs
          · exact hU_bound s hs
          · exact hMF_le 0 (Set.left_mem_Icc.mpr zero_le_one)
          · exact hU_bound s hs
      _ = 2 * M * MF_pos + M ^ 3 * MF'_pos := by ring
  calc ‖U_T s * P 0 - P s * U_T s * P 0‖
      = ‖-(P s * U_T s - U_T s * P 0) * P 0‖ := by
          congr 1
          rw [neg_mul, sub_mul, neg_sub, mul_assoc (U_T s) (P 0) (P 0), hP_idem 0]
    _ ≤ ‖-(P s * U_T s - U_T s * P 0)‖ * ‖P 0‖ := norm_mul_le _ _
    _ = ‖P s * U_T s - U_T s * P 0‖ * ‖P 0‖ := by rw [norm_neg]
    _ ≤ ((2 * M * MF_pos + M ^ 3 * MF'_pos) / T) * ‖P 0‖ := by
          gcongr
    _ = (2 * M * MF_pos + M ^ 3 * MF'_pos) * ‖P 0‖ / T := by ring

end GeneralAlgebra

end AdiabaticTheorem
