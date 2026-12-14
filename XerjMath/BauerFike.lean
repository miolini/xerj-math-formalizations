module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bauer-Fike Theorem

This file formalizes the Bauer-Fike eigenvalue perturbation theorem in `XerjMath/BauerFike.lean`:
- `BauerFike.matrixToCLM`: the continuous linear operator on a normed space `W ≃ₗ[𝕜] (n → 𝕜)`
  induced by a matrix `M : Matrix n n 𝕜`.
- `BauerFike.condNumber`: the condition number `κ(V) = ‖V‖ * ‖V⁻¹‖` with respect to the
  induced operator norm.
- `BauerFike.bauer_fike_general`: Bauer-Fike theorem for any induced operator norm on `n → 𝕜`
  satisfying `‖diagonal d‖ ≤ ⨆ i, ‖d i‖`.
- `BauerFike.bauer_fike_piLp`: Bauer-Fike theorem for all `ℓ_p` induced operator norms (`1 ≤ p ≤ ∞`).
- `BauerFike.bauer_fike_euclidean`: specialization to the Euclidean (`ℓ_2`) spectral norm over `ℂ`.
- `BauerFike.bauer_fike_sup`: specialization to the `ℓ_∞` sup norm on `n → 𝕜`.
-/

public section

namespace BauerFike

open Matrix

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-- The continuous linear map on `W` induced by `M : Matrix n n 𝕜` via `e : (n → 𝕜) ≃ₗ[𝕜] W`. -/
@[expose] noncomputable def matrixToCLM (e : (n → 𝕜) ≃ₗ[𝕜] W) (M : Matrix n n 𝕜) : W →L[𝕜] W :=
  ((e.toLinearMap.comp (Matrix.toLin' M)).comp e.symm.toLinearMap).toContinuousLinearMap

@[simp]
theorem matrixToCLM_apply (e : (n → 𝕜) ≃ₗ[𝕜] W) (M : Matrix n n 𝕜) (w : W) :
    matrixToCLM e M w = e (M *ᵥ e.symm w) := rfl

@[simp]
theorem matrixToCLM_one (e : (n → 𝕜) ≃ₗ[𝕜] W) :
    matrixToCLM e (1 : Matrix n n 𝕜) = ContinuousLinearMap.id 𝕜 W := by
  ext w
  simp

theorem matrixToCLM_mul (e : (n → 𝕜) ≃ₗ[𝕜] W) (M N : Matrix n n 𝕜) :
    matrixToCLM e (M * N) = (matrixToCLM e M).comp (matrixToCLM e N) := by
  ext w
  simp [Matrix.mulVec_mulVec]

/-- Condition number `κ(V) = ‖V‖ * ‖V⁻¹‖` under the induced operator norm on `W`. -/
@[expose] noncomputable def condNumber (e : (n → 𝕜) ≃ₗ[𝕜] W) (V : Matrix n n 𝕜) : ℝ :=
  ‖matrixToCLM e V‖ * ‖matrixToCLM e V⁻¹‖

theorem condNumber_nonneg (e : (n → 𝕜) ≃ₗ[𝕜] W) (V : Matrix n n 𝕜) :
    0 ≤ condNumber e V :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **Bauer-Fike theorem (general induced operator norm)**:
Let `A = V * diagonal d * V⁻¹` be a diagonalizable matrix over `𝕜`, and let `μ : 𝕜` be an
eigenvalue of `A + E` (`∃ x ≠ 0, (A + E) *ᵥ x = μ • x`). Under any induced operator norm on
`W ≃ₗ[𝕜] (n → 𝕜)` satisfying `‖diagonal c‖ ≤ ⨆ i, ‖c i‖` for `Nonempty n`, there exists
`i : n` such that `‖μ - d i‖ ≤ condNumber e V * ‖matrixToCLM e E‖`. -/
theorem bauer_fike_general (e : (n → 𝕜) ≃ₗ[𝕜] W)
    (h_diag_norm : ∀ c : n → 𝕜, ‖matrixToCLM e (Matrix.diagonal c)‖ ≤ ⨆ i, ‖c i‖)
    (A E V : Matrix n n 𝕜) (d : n → 𝕜)
    (hV : IsUnit V.det)
    (hA : A = V * Matrix.diagonal d * V⁻¹)
    (μ : 𝕜) (x : n → 𝕜) (hx : x ≠ 0) (hx_eig : (A + E) *ᵥ x = μ • x) :
    ∃ i : n, ‖μ - d i‖ ≤ condNumber e V * ‖matrixToCLM e E‖ := by
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx (funext fun i => (IsEmpty.false i).elim)
  by_cases h_mem : ∃ i : n, μ = d i
  · obtain ⟨i, hi⟩ := h_mem
    refine ⟨i, ?_⟩
    rw [hi, sub_self, norm_zero]
    exact mul_nonneg (condNumber_nonneg e V) (norm_nonneg _)
  · push Not at h_mem
    let c : n → 𝕜 := fun i => (d i - μ)⁻¹
    have hc_mul : ∀ i : n, c i * (d i - μ) = 1 := fun i =>
      inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (h_mem i)))
    have hV_inv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
    have hV_mul : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV
    have hD_inv : Matrix.diagonal c * (Matrix.diagonal d - μ • (1 : Matrix n n 𝕜)) = 1 := by
      rw [Matrix.mul_sub, Matrix.diagonal_mul_diagonal, Matrix.mul_smul, Matrix.mul_one]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
        calc c i * d i - μ * c i = c i * (d i - μ) := by ring
          _ = 1 := hc_mul i
      · simp [hij]
    have hA_sub : A - μ • (1 : Matrix n n 𝕜) =
        V * (Matrix.diagonal d - μ • (1 : Matrix n n 𝕜)) * V⁻¹ := by
      rw [hA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hV_mul]
    have h_inv_id : (V * Matrix.diagonal c * V⁻¹) * (A - μ • (1 : Matrix n n 𝕜)) = 1 := by
      rw [hA_sub]
      calc (V * Matrix.diagonal c * V⁻¹) * (V * (Matrix.diagonal d - μ • 1) * V⁻¹)
          = V * Matrix.diagonal c * (V⁻¹ * V) * (Matrix.diagonal d - μ • 1) * V⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal c * (Matrix.diagonal d - μ • 1)) * V⁻¹ := by
              rw [hV_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hD_inv, Matrix.mul_one, hV_mul]
    have h_eq : (A - μ • (1 : Matrix n n 𝕜)) *ᵥ x = -(E *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h_add : A *ᵥ x + E *ᵥ x = μ • x := by
        simpa [Matrix.add_mulVec] using hx_eig
      rw [← h_add, sub_add_eq_sub_sub, sub_self, zero_sub]
    have h_x_eq : x = -(V * Matrix.diagonal c * V⁻¹ * E) *ᵥ x := by
      calc x = (1 : Matrix n n 𝕜) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = ((V * Matrix.diagonal c * V⁻¹) * (A - μ • 1)) *ᵥ x := by rw [h_inv_id]
        _ = (V * Matrix.diagonal c * V⁻¹) *ᵥ ((A - μ • 1) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (V * Matrix.diagonal c * V⁻¹) *ᵥ (-(E *ᵥ x)) := by rw [h_eq]
        _ = -((V * Matrix.diagonal c * V⁻¹) *ᵥ (E *ᵥ x)) := Matrix.mulVec_neg _ _
        _ = -((V * Matrix.diagonal c * V⁻¹ * E) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = -(V * Matrix.diagonal c * V⁻¹ * E) *ᵥ x := (Matrix.neg_mulVec _ _).symm
    let w : W := e x
    have hw_ne : w ≠ 0 := fun h => hx (e.injective (by simpa [w] using h))
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have h_w_eq : w = -((matrixToCLM e V).comp ((matrixToCLM e (Matrix.diagonal c)).comp
        ((matrixToCLM e V⁻¹).comp (matrixToCLM e E)))) w := by
      have h2 := congrArg e h_x_eq
      dsimp [w]
      conv_lhs => rw [h2]
      simp only [e.symm_apply_apply, Matrix.neg_mulVec, map_neg, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    have h_norm_le : ‖w‖ ≤ (condNumber e V * ‖matrixToCLM e (Matrix.diagonal c)‖ *
        ‖matrixToCLM e E‖) * ‖w‖ := by
      conv_lhs => rw [h_w_eq, norm_neg]
      have h_op := ContinuousLinearMap.le_opNorm
        ((matrixToCLM e V).comp ((matrixToCLM e (Matrix.diagonal c)).comp
          ((matrixToCLM e V⁻¹).comp (matrixToCLM e E)))) w
      have h_c1 := ContinuousLinearMap.opNorm_comp_le (matrixToCLM e V)
        ((matrixToCLM e (Matrix.diagonal c)).comp ((matrixToCLM e V⁻¹).comp (matrixToCLM e E)))
      have h_c2 := ContinuousLinearMap.opNorm_comp_le (matrixToCLM e (Matrix.diagonal c))
        ((matrixToCLM e V⁻¹).comp (matrixToCLM e E))
      have h_c3 := ContinuousLinearMap.opNorm_comp_le (matrixToCLM e V⁻¹) (matrixToCLM e E)
      have h_norm_prod : ‖(matrixToCLM e V).comp ((matrixToCLM e (Matrix.diagonal c)).comp
            ((matrixToCLM e V⁻¹).comp (matrixToCLM e E)))‖ ≤
          condNumber e V * ‖matrixToCLM e (Matrix.diagonal c)‖ * ‖matrixToCLM e E‖ := by
        calc ‖(matrixToCLM e V).comp ((matrixToCLM e (Matrix.diagonal c)).comp
                ((matrixToCLM e V⁻¹).comp (matrixToCLM e E)))‖
            ≤ ‖matrixToCLM e V‖ * ‖(matrixToCLM e (Matrix.diagonal c)).comp
                ((matrixToCLM e V⁻¹).comp (matrixToCLM e E))‖ := h_c1
          _ ≤ ‖matrixToCLM e V‖ * (‖matrixToCLM e (Matrix.diagonal c)‖ *
                ‖(matrixToCLM e V⁻¹).comp (matrixToCLM e E)‖) :=
              mul_le_mul_of_nonneg_left h_c2 (norm_nonneg _)
          _ ≤ ‖matrixToCLM e V‖ * (‖matrixToCLM e (Matrix.diagonal c)‖ *
                (‖matrixToCLM e V⁻¹‖ * ‖matrixToCLM e E‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_c3 (norm_nonneg _)) (norm_nonneg _)
          _ = condNumber e V * ‖matrixToCLM e (Matrix.diagonal c)‖ * ‖matrixToCLM e E‖ := by
              dsimp [condNumber]; ring
      exact le_trans h_op (mul_le_mul_of_nonneg_right h_norm_prod (norm_nonneg w))
    have h_one_le : 1 ≤ condNumber e V * ‖matrixToCLM e (Matrix.diagonal c)‖ * ‖matrixToCLM e E‖ :=
      le_of_mul_le_mul_right (by simpa using h_norm_le) hw_pos
    obtain ⟨i, hi⟩ := Finite.exists_max (fun i : n => ‖c i‖)
    have h_sup_le : (⨆ i : n, ‖c i‖) ≤ ‖c i‖ := ciSup_le hi
    have h_diag_c : ‖matrixToCLM e (Matrix.diagonal c)‖ ≤ ‖c i‖ :=
      le_trans (h_diag_norm c) h_sup_le
    have h_one_le' : 1 ≤ condNumber e V * ‖c i‖ * ‖matrixToCLM e E‖ := by
      have h_nonneg : 0 ≤ condNumber e V * ‖matrixToCLM e E‖ :=
        mul_nonneg (condNumber_nonneg e V) (norm_nonneg _)
      calc 1 ≤ condNumber e V * ‖matrixToCLM e (Matrix.diagonal c)‖ * ‖matrixToCLM e E‖ := h_one_le
        _ = (condNumber e V * ‖matrixToCLM e E‖) * ‖matrixToCLM e (Matrix.diagonal c)‖ := by ring
        _ ≤ (condNumber e V * ‖matrixToCLM e E‖) * ‖c i‖ :=
            mul_le_mul_of_nonneg_left h_diag_c h_nonneg
        _ = condNumber e V * ‖c i‖ * ‖matrixToCLM e E‖ := by ring
    have h_ci_pos : 0 < ‖d i - μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (h_mem i)))
    have h_ci_eq : ‖c i‖ = ‖d i - μ‖⁻¹ := by simp [c, norm_inv]
    rw [h_ci_eq] at h_one_le'
    refine ⟨i, ?_⟩
    rw [norm_sub_rev]
    have h_mul : ‖d i - μ‖ * 1 ≤ ‖d i - μ‖ * (condNumber e V * ‖d i - μ‖⁻¹ * ‖matrixToCLM e E‖) :=
      mul_le_mul_of_nonneg_left h_one_le' h_ci_pos.le
    have h_cancel : ‖d i - μ‖ * (condNumber e V * ‖d i - μ‖⁻¹ * ‖matrixToCLM e E‖) =
        condNumber e V * ‖matrixToCLM e E‖ := by
      have hne0 : ‖d i - μ‖ ≠ 0 := h_ci_pos.ne'
      field_simp [hne0]
    linarith

end General

section ConcreteNorms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Diagonal operator norm bound for `PiLp p (fun _ : n => 𝕜)` (`1 ≤ p ≤ ∞`). -/
theorem diagonal_opNorm_le_piLp (p : ENNReal) [Fact (1 ≤ p)] (c : n → 𝕜) :
    ‖matrixToCLM (WithLp.linearEquiv p 𝕜 (n → 𝕜)).symm (Matrix.diagonal c)‖ ≤ ⨆ i, ‖c i‖ := by
  have hp : 1 ≤ p := Fact.out
  by_cases hne : Nonempty n
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i : n => ‖c i‖)
    have hC0 : 0 ≤ ⨆ i : n, ‖c i‖ := le_ciSup_of_le (Finite.bddAbove_range _) i₀ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun w => ?_
    by_cases hp_top : p = ⊤
    · subst hp_top
      rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      refine ciSup_le fun i => ?_
      have h_mul : ‖(matrixToCLM (WithLp.linearEquiv ⊤ 𝕜 (n → 𝕜)).symm (Matrix.diagonal c) w).ofLp i‖ =
          ‖c i‖ * ‖w.ofLp i‖ := by
        simp [Matrix.mulVec_diagonal, norm_mul]
      rw [h_mul]
      exact mul_le_mul (le_ciSup (Finite.bddAbove_range (fun j => ‖c j‖)) i)
        (le_ciSup (Finite.bddAbove_range (fun j => ‖w.ofLp j‖)) i) (norm_nonneg _) hC0
    · have hp_pos : 0 < p.toReal := by
        have h1 : (1 : ℝ) ≤ p.toReal := by
          simpa using ENNReal.toReal_mono hp_top hp
        linarith
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
      have h_sum : ∑ i : n, ‖(matrixToCLM (WithLp.linearEquiv p 𝕜 (n → 𝕜)).symm
            (Matrix.diagonal c) w).ofLp i‖ ^ p.toReal ≤
          (⨆ i : n, ‖c i‖) ^ p.toReal * ∑ i : n, ‖w.ofLp i‖ ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h_mul : ‖(matrixToCLM (WithLp.linearEquiv p 𝕜 (n → 𝕜)).symm
              (Matrix.diagonal c) w).ofLp i‖ = ‖c i‖ * ‖w.ofLp i‖ := by
          simp [Matrix.mulVec_diagonal, norm_mul]
        rw [h_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (le_ciSup (Finite.bddAbove_range (fun j => ‖c j‖)) i) hp_pos.le)
          (Real.rpow_nonneg (norm_nonneg _) _)
      have h_rpow := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
        h_sum (one_div_nonneg.mpr hp_pos.le)
      refine le_trans h_rpow ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hC0 _)
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul hC0, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  · rw [not_nonempty_iff] at hne
    refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun w => ?_
    have hw0 : w = 0 := by ext i; exact (IsEmpty.false i).elim
    simp [hw0]

/-- **Bauer-Fike theorem for `ℓ_p` induced operator norms** (`1 ≤ p ≤ ∞`). -/
theorem bauer_fike_piLp (p : ENNReal) [Fact (1 ≤ p)]
    (A E V : Matrix n n 𝕜) (d : n → 𝕜) (hV : IsUnit V.det)
    (hA : A = V * Matrix.diagonal d * V⁻¹)
    (μ : 𝕜) (x : n → 𝕜) (hx : x ≠ 0) (hx_eig : (A + E) *ᵥ x = μ • x) :
    ∃ i : n, ‖μ - d i‖ ≤
      condNumber (WithLp.linearEquiv p 𝕜 (n → 𝕜)).symm V *
        ‖matrixToCLM (WithLp.linearEquiv p 𝕜 (n → 𝕜)).symm E‖ :=
  bauer_fike_general (WithLp.linearEquiv p 𝕜 (n → 𝕜)).symm
    (diagonal_opNorm_le_piLp p) A E V d hV hA μ x hx hx_eig

/-- **Bauer-Fike theorem (Euclidean / spectral `ℓ_2` norm over `ℂ`)**. -/
theorem bauer_fike_euclidean
    (A E V : Matrix n n ℂ) (d : n → ℂ) (hV : IsUnit V.det)
    (hA : A = V * Matrix.diagonal d * V⁻¹)
    (μ : ℂ) (x : n → ℂ) (hx : x ≠ 0) (hx_eig : (A + E) *ᵥ x = μ • x) :
    ∃ i : n, ‖μ - d i‖ ≤
      condNumber (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm V *
        ‖matrixToCLM (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm E‖ := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  exact bauer_fike_piLp 2 A E V d hV hA μ x hx hx_eig

/-- **Bauer-Fike theorem (`ℓ_∞` sup norm on `n → 𝕜`)**. -/
theorem bauer_fike_sup
    (A E V : Matrix n n 𝕜) (d : n → 𝕜) (hV : IsUnit V.det)
    (hA : A = V * Matrix.diagonal d * V⁻¹)
    (μ : 𝕜) (x : n → 𝕜) (hx : x ≠ 0) (hx_eig : (A + E) *ᵥ x = μ • x) :
    ∃ i : n, ‖μ - d i‖ ≤
      condNumber (LinearEquiv.refl 𝕜 (n → 𝕜)) V *
        ‖matrixToCLM (LinearEquiv.refl 𝕜 (n → 𝕜)) E‖ := by
  refine bauer_fike_general (LinearEquiv.refl 𝕜 (n → 𝕜)) (fun c => ?_) A E V d hV hA μ x hx hx_eig
  by_cases hne : Nonempty n
  · obtain ⟨i₀, _⟩ := Finite.exists_max (fun i : n => ‖c i‖)
    have hC0 : 0 ≤ ⨆ i : n, ‖c i‖ := le_ciSup_of_le (Finite.bddAbove_range _) i₀ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun w => ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg w))]
    intro i
    have h_mul : ‖(matrixToCLM (LinearEquiv.refl 𝕜 (n → 𝕜)) (Matrix.diagonal c) w) i‖ =
        ‖c i‖ * ‖w i‖ := by
      simp [Matrix.mulVec_diagonal, norm_mul]
    rw [h_mul]
    exact mul_le_mul (le_ciSup (Finite.bddAbove_range (fun j => ‖c j‖)) i)
      (norm_le_pi_norm w i) (norm_nonneg _) hC0
  · rw [not_nonempty_iff] at hne
    refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun w => ?_
    have hw0 : w = 0 := funext fun i => (IsEmpty.false i).elim
    simp [hw0]

end ConcreteNorms

end BauerFike
