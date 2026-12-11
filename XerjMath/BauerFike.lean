module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bauer–Fike Theorem

This file formalizes the **Bauer–Fike theorem** on eigenvalue perturbation bounds for
diagonalizable operators and matrices:

* `BauerFike.diagCLM`: the diagonal continuous linear operator on `PiLp p (fun _ : ι => 𝕜)`.
* `BauerFike.bauer_fike_piLp`: Bauer–Fike theorem for any `p`-norm (`1 ≤ p ≤ ∞`) over `ℝ` or `ℂ`:
  if `T = V ∘ D ∘ V⁻¹` and `μ` is an eigenvalue of `T + δT`, then
  `∃ i, ‖μ - d i‖ ≤ ‖V‖ * ‖V⁻¹‖ * ‖δT‖`.
* `BauerFike.bauer_fike_euclidean`: specialization to `EuclideanSpace 𝕜 (Fin n)` (`L²` operator norm).
* `BauerFike.bauer_fike_isometry`: unitary/isometric specialization (`V : E ≃ₗᵢ[𝕜] E`):
  `∃ i, ‖μ - d i‖ ≤ ‖δT‖`.
* `BauerFike.matOp2` / `BauerFike.bauer_fike_matrix`: matrix form over `ℂ` with the Euclidean `L²`
  operator norm for `A = V * Matrix.diagonal d * V⁻¹`.
* `BauerFike.rowSumNorm` / `BauerFike.bauer_fike_matrix_linfty`: matrix form with the `L∞`
  maximum row-sum norm `max_i ∑_j ‖M i j‖`.
-/

namespace BauerFike

private lemma piLp_norm_le_of_forall_norm_le {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (p : ENNReal) [Fact (1 ≤ p)] (u v : PiLp p (fun _ : ι => 𝕜))
    (h : ∀ i, ‖u i‖ ≤ ‖v i‖) : ‖u‖ ≤ ‖v‖ := by
  by_cases hp : p = ⊤
  · subst hp
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact ciSup_mono (Set.finite_range _).bddAbove h
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)) hp
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
      (by positivity)
    exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp0.le

public section

/-- The diagonal continuous linear operator `(diagCLM p d) y i = d i * y i` on
`PiLp p (fun _ : ι => 𝕜)`. -/
noncomputable def diagCLM {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (p : ENNReal) [Fact (1 ≤ p)] (d : ι → 𝕜) :
    PiLp p (fun _ : ι => 𝕜) →L[𝕜] PiLp p (fun _ : ι => 𝕜) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp p (fun i => d i * y i)
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }

@[simp]
theorem diagCLM_apply {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (p : ENNReal) [Fact (1 ≤ p)] (d : ι → 𝕜) (y : PiLp p (fun _ : ι => 𝕜)) (i : ι) :
    diagCLM p d y i = d i * y i := by
  simp [diagCLM]

/-- **Bauer–Fike theorem (general `PiLp p` operator-norm form, `1 ≤ p ≤ ∞`)**:
Let `T, δT` be linear operators on `PiLp p (fun _ : ι => 𝕜)` (`𝕜 = ℝ` or `ℂ`) with
`T = V ∘ diag(d) ∘ V⁻¹` for a continuous linear equivalence `V`. For every eigenvalue `μ` of
`T + δT`, there exists `i : ι` such that `‖μ - d i‖ ≤ ‖V‖ * ‖V⁻¹‖ * ‖δT‖`. -/
theorem bauer_fike_piLp {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (p : ENNReal) [Fact (1 ≤ p)]
    (V : PiLp p (fun _ : ι => 𝕜) ≃L[𝕜] PiLp p (fun _ : ι => 𝕜))
    (d : ι → 𝕜)
    (T δT : PiLp p (fun _ : ι => 𝕜) →L[𝕜] PiLp p (fun _ : ι => 𝕜))
    (hT : T = V.toContinuousLinearMap.comp ((diagCLM p d).comp V.symm.toContinuousLinearMap))
    {μ : 𝕜} {x : PiLp p (fun _ : ι => 𝕜)} (hx : x ≠ 0) (heig : (T + δT) x = μ • x) :
    ∃ i : ι, ‖μ - d i‖ ≤ ‖V.toContinuousLinearMap‖ * ‖V.symm.toContinuousLinearMap‖ * ‖δT‖ := by
  set y := V.symm x
  have hy : y ≠ 0 := by
    intro h0
    apply hx
    have := congrArg V h0
    simpa [y] using this
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hy
    ext i
    exact False.elim (by simpa [h] using Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => ‖μ - d i‖) hne
  refine ⟨i₀, ?_⟩
  set m : ℝ := ‖μ - d i₀‖
  have hm_nonneg : 0 ≤ m := norm_nonneg _
  have hVy : V y = x := V.apply_symm_apply x
  have hrel : μ • y - diagCLM p d y = V.symm (δT (V y)) := by
    have h1 : V (diagCLM p d y) + δT x = μ • x := by
      have := heig
      rw [hT] at this
      simpa [y] using this
    have h2 : V.symm (V (diagCLM p d y) + δT x) = V.symm (μ • x) := congrArg V.symm h1
    rw [map_add, map_smul, V.symm_apply_apply] at h2
    rw [hVy]
    exact (eq_sub_of_add_eq' h2).symm
  have hcoord : ∀ i, ‖((m : 𝕜) • y) i‖ ≤ ‖(μ • y - diagCLM p d y) i‖ := by
    intro i
    change ‖(m : 𝕜) * y i‖ ≤ ‖μ * y i - d i * y i‖
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hm_nonneg, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (norm_nonneg _)
  have hlow : m * ‖y‖ ≤ ‖μ • y - diagCLM p d y‖ := by
    have h1 := piLp_norm_le_of_forall_norm_le p ((m : 𝕜) • y) (μ • y - diagCLM p d y) hcoord
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hm_nonneg] at h1
    exact h1
  have hup : ‖μ • y - diagCLM p d y‖ ≤
      ‖V.toContinuousLinearMap‖ * ‖V.symm.toContinuousLinearMap‖ * ‖δT‖ * ‖y‖ := by
    rw [hrel]
    calc
      ‖V.symm (δT (V y))‖
        ≤ ‖V.symm.toContinuousLinearMap‖ * ‖δT (V y)‖ :=
            V.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖V.symm.toContinuousLinearMap‖ * (‖δT‖ * ‖V y‖) :=
            mul_le_mul_of_nonneg_left (δT.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖V.symm.toContinuousLinearMap‖ * (‖δT‖ * (‖V.toContinuousLinearMap‖ * ‖y‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (V.toContinuousLinearMap.le_opNorm _) (norm_nonneg _))
              (norm_nonneg _)
      _ = ‖V.toContinuousLinearMap‖ * ‖V.symm.toContinuousLinearMap‖ * ‖δT‖ * ‖y‖ := by ring
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  exact le_of_mul_le_mul_right (hlow.trans hup) hy_pos

/-- **Bauer–Fike theorem (Euclidean `L²` operator-norm form on `EuclideanSpace 𝕜 (Fin n)`)**. -/
theorem bauer_fike_euclidean {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (V : EuclideanSpace 𝕜 (Fin n) ≃L[𝕜] EuclideanSpace 𝕜 (Fin n))
    (d : Fin n → 𝕜)
    (T δT : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))
    (hT : T = V.toContinuousLinearMap.comp ((diagCLM 2 d).comp V.symm.toContinuousLinearMap))
    {μ : 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : x ≠ 0) (heig : (T + δT) x = μ • x) :
    ∃ i : Fin n, ‖μ - d i‖ ≤ ‖V.toContinuousLinearMap‖ * ‖V.symm.toContinuousLinearMap‖ * ‖δT‖ :=
  bauer_fike_piLp 2 V d T δT hT hx heig

/-- **Bauer–Fike theorem for normal / unitary diagonalization**:
When `V` is a linear isometry equivalence (`V : E ≃ₗᵢ[𝕜] E`), the condition number is `1` and
every eigenvalue `μ` of `T + δT` satisfies `∃ i, ‖μ - d i‖ ≤ ‖δT‖`. -/
theorem bauer_fike_isometry {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (p : ENNReal) [Fact (1 ≤ p)]
    (V : PiLp p (fun _ : ι => 𝕜) ≃ₗᵢ[𝕜] PiLp p (fun _ : ι => 𝕜))
    (d : ι → 𝕜)
    (T δT : PiLp p (fun _ : ι => 𝕜) →L[𝕜] PiLp p (fun _ : ι => 𝕜))
    (hT : T = V.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((diagCLM p d).comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap))
    {μ : 𝕜} {x : PiLp p (fun _ : ι => 𝕜)} (hx : x ≠ 0) (heig : (T + δT) x = μ • x) :
    ∃ i : ι, ‖μ - d i‖ ≤ ‖δT‖ := by
  obtain ⟨i, hi⟩ := bauer_fike_piLp p V.toContinuousLinearEquiv d T δT hT hx heig
  refine ⟨i, hi.trans ?_⟩
  have hV : ‖V.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hVs : ‖V.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hprod : ‖V.toContinuousLinearEquiv.toContinuousLinearMap‖ *
      ‖V.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hV hVs (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc
    ‖V.toContinuousLinearEquiv.toContinuousLinearMap‖ *
        ‖V.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖δT‖
      ≤ 1 * ‖δT‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    _ = ‖δT‖ := one_mul _

/-- A matrix `M : Matrix (Fin n) (Fin n) 𝕜` viewed as a continuous linear operator on
`PiLp p (fun _ : Fin n => 𝕜)`. -/
noncomputable def matOp {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ENNReal) [Fact (1 ≤ p)]
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    PiLp p (fun _ : Fin n => 𝕜) →L[𝕜] PiLp p (fun _ : Fin n => 𝕜) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp p (M.mulVec v.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }

private lemma matOp_mul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ENNReal) [Fact (1 ≤ p)]
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    matOp p (A * B) = (matOp p A).comp (matOp p B) := by
  ext v i
  simp [matOp, Matrix.mulVec_mulVec]

private lemma matOp_add {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ENNReal) [Fact (1 ≤ p)]
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    matOp p (A + B) = matOp p A + matOp p B := by
  ext v i
  simp [matOp, Matrix.add_mulVec]

private lemma matOp_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ENNReal) [Fact (1 ≤ p)] :
    matOp p (1 : Matrix (Fin n) (Fin n) 𝕜) = ContinuousLinearMap.id 𝕜 _ := by
  ext v i
  simp [matOp]

private lemma matOp_diagonal {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ENNReal) [Fact (1 ≤ p)]
    (d : Fin n → 𝕜) :
    matOp p (Matrix.diagonal d) = diagCLM p d := by
  ext v i
  simp [matOp, diagCLM, Matrix.mulVec_diagonal]

/-- **Bauer–Fike theorem (matrix form, `p`-operator norm)**:
If `A = V * Matrix.diagonal d * V⁻¹` with `IsUnit V.det`, and `μ` is an eigenvalue of
`A + E_pert` (`∃ x ≠ 0, (A + E_pert).mulVec x = μ • x`), then
`∃ i, ‖μ - d i‖ ≤ ‖matOp p V‖ * ‖matOp p V⁻¹‖ * ‖matOp p E_pert‖`. -/
theorem bauer_fike_matrix {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ENNReal) [Fact (1 ≤ p)]
    (A E_pert V : Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → 𝕜)
    (hV : IsUnit V.det) (hA : A = V * Matrix.diagonal d * V⁻¹)
    {μ : 𝕜} {x : Fin n → 𝕜} (hx : x ≠ 0) (heig : (A + E_pert).mulVec x = μ • x) :
    ∃ i : Fin n, ‖μ - d i‖ ≤ ‖matOp p V‖ * ‖matOp p V⁻¹‖ * ‖matOp p E_pert‖ := by
  have hVVinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV
  have hVinvV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
  let Vequiv : PiLp p (fun _ : Fin n => 𝕜) ≃L[𝕜] PiLp p (fun _ : Fin n => 𝕜) :=
    { toLinearMap := (matOp p V).toLinearMap
      invFun := matOp p V⁻¹
      left_inv := fun v => by
        have h : (matOp p V⁻¹).comp (matOp p V) = ContinuousLinearMap.id 𝕜 _ := by
          rw [← matOp_mul, hVinvV, matOp_one]
        simpa using congrArg (fun f => f v) h
      right_inv := fun v => by
        have h : (matOp p V).comp (matOp p V⁻¹) = ContinuousLinearMap.id 𝕜 _ := by
          rw [← matOp_mul, hVVinv, matOp_one]
        simpa using congrArg (fun f => f v) h
      continuous_toFun := (matOp p V).continuous
      continuous_invFun := (matOp p V⁻¹).continuous }
  have hV_clm : Vequiv.toContinuousLinearMap = matOp p V := by ext v i; rfl
  have hVs_clm : Vequiv.symm.toContinuousLinearMap = matOp p V⁻¹ := by ext v i; rfl
  have hT : matOp p A =
      Vequiv.toContinuousLinearMap.comp ((diagCLM p d).comp Vequiv.symm.toContinuousLinearMap) := by
    rw [hV_clm, hVs_clm, hA, matOp_mul, matOp_mul, matOp_diagonal,
      ContinuousLinearMap.comp_assoc]
  have hx' : WithLp.toLp p x ≠ 0 := by
    intro h0
    apply hx
    exact congrArg WithLp.ofLp h0
  have heig' : (matOp p A + matOp p E_pert) (WithLp.toLp p x) = μ • WithLp.toLp p x := by
    rw [← matOp_add]
    ext i
    simpa [matOp] using congrFun heig i
  simpa [hV_clm, hVs_clm] using
    bauer_fike_piLp p Vequiv d (matOp p A) (matOp p E_pert) hT hx' heig'

/-- The `L∞` (maximum row-sum) matrix norm `sup_i ∑_j ‖M i j‖`. -/
noncomputable def rowSumNorm {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (M : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  ⨆ i : Fin n, ∑ j : Fin n, ‖M i j‖

private lemma opNorm_matOp_top_le_rowSumNorm {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    ‖matOp ⊤ M‖ ≤ rowSumNorm M := by
  by_cases hn : Nonempty (Fin n)
  · have : Nonempty (Fin n) := hn
    obtain ⟨i₀⟩ := hn
    have hnonneg : 0 ≤ rowSumNorm M :=
      le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (le_ciSup (f := fun i : Fin n => ∑ j : Fin n, ‖M i j‖)
          (Set.finite_range _).bddAbove i₀)
    refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun v => ?_
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i => ?_
    change ‖(M.mulVec v.ofLp) i‖ ≤ rowSumNorm M * ‖v‖
    calc
      ‖(M.mulVec v.ofLp) i‖
        = ‖∑ j : Fin n, M i j * v.ofLp j‖ := rfl
      _ ≤ ∑ j : Fin n, ‖M i j * v.ofLp j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖M i j‖ * ‖v.ofLp j‖ := by simp only [norm_mul]
      _ ≤ ∑ j : Fin n, ‖M i j‖ * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact PiLp.norm_apply_le v j
      _ = (∑ j : Fin n, ‖M i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ rowSumNorm M * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (le_ciSup (f := fun i : Fin n => ∑ j : Fin n, ‖M i j‖)
                (Set.finite_range _).bddAbove i)
              (norm_nonneg _)
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have hzero : rowSumNorm M = 0 := by simp [rowSumNorm]
    rw [hzero]
    refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => ?_
    have hv : matOp ⊤ M v = 0 := by ext i; exact isEmptyElim i
    simp [hv]

/-- **Bauer–Fike theorem (`L∞` maximum row-sum matrix norm form)**:
If `A = V * Matrix.diagonal d * V⁻¹` with `IsUnit V.det`, and `μ` is an eigenvalue of
`A + E_pert`, then `∃ i, ‖μ - d i‖ ≤ rowSumNorm V * rowSumNorm V⁻¹ * rowSumNorm E_pert`. -/
theorem bauer_fike_matrix_linfty {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A E_pert V : Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → 𝕜)
    (hV : IsUnit V.det) (hA : A = V * Matrix.diagonal d * V⁻¹)
    {μ : 𝕜} {x : Fin n → 𝕜} (hx : x ≠ 0) (heig : (A + E_pert).mulVec x = μ • x) :
    ∃ i : Fin n, ‖μ - d i‖ ≤ rowSumNorm V * rowSumNorm V⁻¹ * rowSumNorm E_pert := by
  obtain ⟨i, hi⟩ := bauer_fike_matrix ⊤ A E_pert V d hV hA hx heig
  refine ⟨i, hi.trans ?_⟩
  have h1 := opNorm_matOp_top_le_rowSumNorm V
  have h2 := opNorm_matOp_top_le_rowSumNorm V⁻¹
  have h3 := opNorm_matOp_top_le_rowSumNorm E_pert
  have h12 : ‖matOp ⊤ V‖ * ‖matOp ⊤ V⁻¹‖ ≤ rowSumNorm V * rowSumNorm V⁻¹ :=
    mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)
  exact mul_le_mul h12 h3 (norm_nonneg _)
    (mul_nonneg (le_trans (norm_nonneg _) h1) (le_trans (norm_nonneg _) h2))

end

end BauerFike
