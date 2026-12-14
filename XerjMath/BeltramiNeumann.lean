module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Measurable Riemann Mapping Theorem (Beltrami Neumann Series)

This file formalizes the **Beltrami Neumann series** for the measurable Riemann mapping
theorem on a complex Banach space `E`:
1. **Operator norm bound and Neumann series** (`beltramiOpNorm_le`, `neumannSeries`,
   `neumannSeries_summable`):
   Given a Beurling-type operator `T : E →L[ℂ] E` with `‖T‖ ≤ 1` and `M : E →L[ℂ] E`
   with `‖M‖ ≤ k < 1`, `‖M ∘L T‖ ≤ k < 1` and `∑' n, (M ∘L T)^n` converges in operator norm.
2. **Invertibility and `(1 - k)⁻¹` bound** (`one_sub_beltrami_isUnit`, `neumannSeries_norm_le`,
   `ringInverse_one_sub_beltrami_norm_le`):
   `1 - M ∘L T` is a unit in `E →L[ℂ] E` with inverse `neumannSeries (M ∘L T)` and
   `‖(1 - M ∘L T)⁻¹‖ ≤ (1 - k)⁻¹`.
3. **Unique solution to the inhomogeneous Beltrami equation** (`beltrami_unique_solution`):
   For every `g : E`, there exists a unique `h : E` solving `h - M (T h) = g`, given by
   `h = neumannSeries (M ∘L T) g` with `‖h‖ ≤ (1 - k)⁻¹ * ‖g‖`.
4. **Lipschitz and analytic dependence** (`beltrami_solution_lipschitz`,
   `beltrami_solution_differentiableOn`, `beltrami_solution_analyticOnNhd`):
   The solution `h(μ)` depends Lipschitz continuously on `M_μ` with constant
   `(1 - k)⁻² ‖g‖`, is complex Fréchet differentiable on `{μ | ‖M_μ ∘L T‖ < 1}`, and for
   complex scalar families `z ↦ z • M` (`|z| < 1`) is complex analytic on `Metric.ball 0 1`.
-/

public section

namespace BeltramiNeumann

open Filter Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## Section 1: Neumann Series and Invertibility of `I - M ∘ T` -/

/-- If `‖T‖ ≤ 1` and `‖M‖ ≤ k`, then `‖M ∘L T‖ ≤ k`. -/
theorem beltramiOpNorm_le {T M : E →L[ℂ] E} {k : ℝ} (hT : ‖T‖ ≤ 1) (hM : ‖M‖ ≤ k) :
    ‖M.comp T‖ ≤ k := by
  calc ‖M.comp T‖ ≤ ‖M‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le M T
    _ ≤ k * 1 := mul_le_mul hM hT (norm_nonneg T) ((norm_nonneg M).trans hM)
    _ = k := mul_one k

private lemma opNorm_pow_le (A : E →L[ℂ] E) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  cases n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  | succ m =>
    exact norm_pow_le' A (Nat.succ_pos m)

variable [CompleteSpace E]

/-- The Neumann series `∑' n : ℕ, A ^ n` in `E →L[ℂ] E`. -/
def neumannSeries (A : E →L[ℂ] E) : E →L[ℂ] E :=
  ∑' n : ℕ, A ^ n

/-- For `‖A‖ < 1`, the Neumann series `∑' n : ℕ, A ^ n` is summable in `E →L[ℂ] E`. -/
theorem neumannSeries_summable {A : E →L[ℂ] E} (hA : ‖A‖ < 1) :
    Summable (fun n : ℕ => A ^ n) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg A) hA)
    (opNorm_pow_le A)

omit [CompleteSpace E] in
theorem neumannSeries_norm_le_of_le {A : E →L[ℂ] E} {k : ℝ} (hk_nonneg : 0 ≤ k) (hk : k < 1)
    (hA : ‖A‖ ≤ k) : ‖neumannSeries A‖ ≤ (1 - k)⁻¹ := by
  have hA_lt : ‖A‖ < 1 := lt_of_le_of_lt hA hk
  have h_norm_sum : Summable (fun n : ℕ => ‖A ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (opNorm_pow_le A n).trans (pow_le_pow_left₀ (norm_nonneg A) hA n))
      (summable_geometric_of_lt_one hk_nonneg hk)
  calc ‖∑' n : ℕ, A ^ n‖
      ≤ ∑' n : ℕ, ‖A ^ n‖ := norm_tsum_le_tsum_norm h_norm_sum
    _ ≤ ∑' n : ℕ, k ^ n :=
        h_norm_sum.tsum_le_tsum
          (fun n => (opNorm_pow_le A n).trans (pow_le_pow_left₀ (norm_nonneg A) hA n))
          (summable_geometric_of_lt_one hk_nonneg hk)
    _ = (1 - k)⁻¹ := tsum_geometric_of_lt_one hk_nonneg hk

theorem one_sub_mul_neumannSeries {A : E →L[ℂ] E} (hA : ‖A‖ < 1) :
    (1 - A) * neumannSeries A = 1 := by
  have h_sum := neumannSeries_summable hA
  have h_shift : A * neumannSeries A = ∑' n : ℕ, A ^ (n + 1) := by
    change A * (∑' n : ℕ, A ^ n) = ∑' n : ℕ, A ^ (n + 1)
    have h_tsum := h_sum.tsum_mul_left A
    simpa [pow_succ'] using h_tsum.symm
  have h_succ : (1 : E →L[ℂ] E) + ∑' n : ℕ, A ^ (n + 1) = neumannSeries A := by
    rw [neumannSeries, h_sum.tsum_eq_zero_add, pow_zero]
  rw [sub_mul, one_mul, h_shift]
  exact sub_eq_iff_eq_add.mpr h_succ.symm

theorem neumannSeries_mul_one_sub {A : E →L[ℂ] E} (hA : ‖A‖ < 1) :
    neumannSeries A * (1 - A) = 1 := by
  have h_sum := neumannSeries_summable hA
  have h_shift : neumannSeries A * A = ∑' n : ℕ, A ^ (n + 1) := by
    rw [neumannSeries]
    have h_tsum := h_sum.tsum_mul_right A
    simpa [pow_succ] using h_tsum.symm
  have h_succ : (1 : E →L[ℂ] E) + ∑' n : ℕ, A ^ (n + 1) = neumannSeries A := by
    rw [neumannSeries, h_sum.tsum_eq_zero_add, pow_zero]
  rw [mul_sub, mul_one, h_shift]
  exact sub_eq_iff_eq_add.mpr h_succ.symm

/-- For `‖T‖ ≤ 1` and `‖M‖ ≤ k < 1`, `1 - M.comp T` is invertible in `E →L[ℂ] E`. -/
theorem one_sub_beltrami_isUnit {T M : E →L[ℂ] E} {k : ℝ} (hT : ‖T‖ ≤ 1)
    (hM : ‖M‖ ≤ k) (hk : k < 1) :
    IsUnit (1 - M.comp T) := by
  have hA : ‖M.comp T‖ < 1 := lt_of_le_of_lt (beltramiOpNorm_le hT hM) hk
  exact ⟨⟨1 - M.comp T, neumannSeries (M.comp T),
    one_sub_mul_neumannSeries hA, neumannSeries_mul_one_sub hA⟩, rfl⟩

theorem ringInverse_one_sub_eq_neumannSeries {A : E →L[ℂ] E} (hA : ‖A‖ < 1) :
    Ring.inverse (1 - A) = neumannSeries A := by
  let u : (E →L[ℂ] E)ˣ :=
    ⟨1 - A, neumannSeries A, one_sub_mul_neumannSeries hA, neumannSeries_mul_one_sub hA⟩
  have hu : (u : E →L[ℂ] E) = 1 - A := rfl
  rw [← hu, Ring.inverse_unit u]
  rfl

/-- Operator norm bound `‖(I - M ∘ T)⁻¹‖ ≤ (1 - k)⁻¹` for `‖T‖ ≤ 1` and `‖M‖ ≤ k < 1`. -/
theorem ringInverse_one_sub_beltrami_norm_le {T M : E →L[ℂ] E} {k : ℝ}
    (hT : ‖T‖ ≤ 1) (hM : ‖M‖ ≤ k) (hk : k < 1) :
    ‖Ring.inverse (1 - M.comp T)‖ ≤ (1 - k)⁻¹ := by
  have hA_le : ‖M.comp T‖ ≤ k := beltramiOpNorm_le hT hM
  have hA_lt : ‖M.comp T‖ < 1 := lt_of_le_of_lt hA_le hk
  rw [ringInverse_one_sub_eq_neumannSeries hA_lt]
  exact neumannSeries_norm_le_of_le ((norm_nonneg _).trans hA_le) hk hA_le

/-! ## Section 2: Unique Solution of the Inhomogeneous Beltrami Equation -/

/-- **Unique Solution of the Inhomogeneous Beltrami Equation**:
For `‖T‖ ≤ 1`, `‖M‖ ≤ k < 1`, and every `g : E`, there exists a unique `h : E` satisfying
`h - M (T h) = g`, namely `h = neumannSeries (M.comp T) g`, with `‖h‖ ≤ (1 - k)⁻¹ * ‖g‖`. -/
theorem beltrami_unique_solution {T M : E →L[ℂ] E} {k : ℝ}
    (hT : ‖T‖ ≤ 1) (hM : ‖M‖ ≤ k) (hk : k < 1) (g : E) :
    ∃! h : E, h - M (T h) = g ∧
      h = neumannSeries (M.comp T) g ∧
      ‖h‖ ≤ (1 - k)⁻¹ * ‖g‖ := by
  have hA_le : ‖M.comp T‖ ≤ k := beltramiOpNorm_le hT hM
  have hA_lt : ‖M.comp T‖ < 1 := lt_of_le_of_lt hA_le hk
  have h_left := one_sub_mul_neumannSeries hA_lt
  have h_right := neumannSeries_mul_one_sub hA_lt
  let h₀ : E := neumannSeries (M.comp T) g
  have h₀_eq : h₀ - M (T h₀) = g := by
    have h1 := congrArg (fun op : E →L[ℂ] E => op g) h_left
    simpa [h₀] using h1
  have h₀_norm : ‖h₀‖ ≤ (1 - k)⁻¹ * ‖g‖ := by
    refine (neumannSeries (M.comp T)).le_opNorm g |>.trans ?_
    exact mul_le_mul_of_nonneg_right
      (neumannSeries_norm_le_of_le ((norm_nonneg _).trans hA_le) hk hA_le) (norm_nonneg g)
  refine ⟨h₀, ⟨h₀_eq, rfl, h₀_norm⟩, fun h ⟨hh_eq, _⟩ => ?_⟩
  have h_apply : (1 - M.comp T) h = g := by
    simpa using hh_eq
  have h2 := congrArg (neumannSeries (M.comp T)) h_apply
  have h3 := congrArg (fun op : E →L[ℂ] E => op h) h_right
  simpa [h₀] using h3.symm.trans h2

/-! ## Section 3: Lipschitz and Analytic Dependence on the Beltrami Coefficient -/

/-- **Lipschitz Dependence of the Beltrami Solution**:
If `‖T‖ ≤ 1` and `‖M₁‖ ≤ k < 1`, `‖M₂‖ ≤ k < 1`, then the solutions
`h₁ = neumannSeries (M₁ ∘L T) g` and `h₂ = neumannSeries (M₂ ∘L T) g` satisfy
`‖h₁ - h₂‖ ≤ (1 - k)⁻¹ ^ 2 * ‖g‖ * ‖M₁ - M₂‖`. -/
theorem beltrami_solution_lipschitz {T M₁ M₂ : E →L[ℂ] E} {k : ℝ}
    (hT : ‖T‖ ≤ 1) (hM₁ : ‖M₁‖ ≤ k) (hM₂ : ‖M₂‖ ≤ k) (hk : k < 1) (g : E) :
    ‖neumannSeries (M₁.comp T) g - neumannSeries (M₂.comp T) g‖ ≤
      (1 - k)⁻¹ ^ 2 * ‖g‖ * ‖M₁ - M₂‖ := by
  let h₁ := neumannSeries (M₁.comp T) g
  let h₂ := neumannSeries (M₂.comp T) g
  have hA₁ : ‖M₁.comp T‖ < 1 := lt_of_le_of_lt (beltramiOpNorm_le hT hM₁) hk
  have hA₂ : ‖M₂.comp T‖ < 1 := lt_of_le_of_lt (beltramiOpNorm_le hT hM₂) hk
  have h₁_eq : h₁ - M₁ (T h₁) = g := by
    have h := congrArg (fun op : E →L[ℂ] E => op g) (one_sub_mul_neumannSeries hA₁)
    simpa [h₁] using h
  have h₂_eq : h₂ - M₂ (T h₂) = g := by
    have h := congrArg (fun op : E →L[ℂ] E => op g) (one_sub_mul_neumannSeries hA₂)
    simpa [h₂] using h
  have h_diff_eq : (1 - M₁.comp T) (h₁ - h₂) = (M₁ - M₂) (T h₂) := by
    simp only [map_sub]
    calc (1 - M₁.comp T) h₁ - (1 - M₁.comp T) h₂
        = (h₁ - M₁ (T h₁)) - (h₂ - M₁ (T h₂)) := by simp
      _ = (h₁ - M₁ (T h₁)) - (h₂ - M₂ (T h₂)) + (M₁ (T h₂) - M₂ (T h₂)) := by abel
      _ = g - g + (M₁ (T h₂) - M₂ (T h₂)) := by rw [h₁_eq, h₂_eq]
      _ = M₁ (T h₂) - M₂ (T h₂) := by abel
      _ = (M₁ - M₂) (T h₂) := by simp
  have h_inv_apply : h₁ - h₂ = neumannSeries (M₁.comp T) ((M₁ - M₂) (T h₂)) := by
    have h_l := congrArg (neumannSeries (M₁.comp T)) h_diff_eq
    have h_r := congrArg (fun op : E →L[ℂ] E => op (h₁ - h₂)) (neumannSeries_mul_one_sub hA₁)
    simpa using h_r.symm.trans h_l
  have hk_nn : 0 ≤ k := (norm_nonneg (M₁.comp T)).trans (beltramiOpNorm_le hT hM₁)
  have h_inv_bd : ‖neumannSeries (M₁.comp T)‖ ≤ (1 - k)⁻¹ :=
    neumannSeries_norm_le_of_le hk_nn hk (beltramiOpNorm_le hT hM₁)
  have h₂_bd : ‖h₂‖ ≤ (1 - k)⁻¹ * ‖g‖ := by
    refine (neumannSeries (M₂.comp T)).le_opNorm g |>.trans ?_
    exact mul_le_mul_of_nonneg_right
      (neumannSeries_norm_le_of_le hk_nn hk (beltramiOpNorm_le hT hM₂)) (norm_nonneg g)
  have h_one_sub_pos : 0 ≤ (1 - k)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [h_inv_apply]
  calc ‖neumannSeries (M₁.comp T) ((M₁ - M₂) (T h₂))‖
      ≤ ‖neumannSeries (M₁.comp T)‖ * ‖(M₁ - M₂) (T h₂)‖ :=
        (neumannSeries (M₁.comp T)).le_opNorm _
    _ ≤ (1 - k)⁻¹ * (‖M₁ - M₂‖ * ‖T h₂‖) := by
        gcongr
        exact (M₁ - M₂).le_opNorm (T h₂)
    _ ≤ (1 - k)⁻¹ * (‖M₁ - M₂‖ * (1 * ‖h₂‖)) := by
        gcongr
        exact (T.le_opNorm h₂).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg h₂))
    _ ≤ (1 - k)⁻¹ * (‖M₁ - M₂‖ * ((1 - k)⁻¹ * ‖g‖)) := by
        rw [one_mul]
        gcongr
    _ = (1 - k)⁻¹ ^ 2 * ‖g‖ * ‖M₁ - M₂‖ := by ring

/-- **Complex Fréchet Differentiability of the Beltrami Solution**:
For any complex Banach space `B`, any continuous `ℂ`-linear map `M : B →L[ℂ] (E →L[ℂ] E)`,
`T : E →L[ℂ] E`, and `g : E`, the solution map `μ ↦ Ring.inverse (1 - (M μ).comp T) g`
is complex differentiable on the open unit ball `{μ : B | ‖(M μ).comp T‖ < 1}`. -/
theorem beltrami_solution_differentiableOn {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : E →L[ℂ] E) (M : B →L[ℂ] (E →L[ℂ] E)) (g : E) :
    DifferentiableOn ℂ (fun μ : B => (Ring.inverse (1 - (M μ).comp T)) g)
      {μ : B | ‖(M μ).comp T‖ < 1} := by
  intro μ hμ
  have h_unit : IsUnit (1 - (M μ).comp T) := by
    have hA : ‖(M μ).comp T‖ < 1 := hμ
    exact ⟨⟨1 - (M μ).comp T, neumannSeries ((M μ).comp T),
      one_sub_mul_neumannSeries hA, neumannSeries_mul_one_sub hA⟩, rfl⟩
  have h_comp : DifferentiableAt ℂ (fun ν : B => 1 - (M ν).comp T) μ := by
    have h1 : DifferentiableAt ℂ (fun ν : B => (M ν).comp T) μ :=
      ((ContinuousLinearMap.compL ℂ E E E).flip T).comp M |>.differentiableAt
    exact (differentiableAt_const _).sub h1
  have h_inv : DifferentiableAt ℂ (fun ν : B => Ring.inverse (1 - (M ν).comp T)) μ :=
    DifferentiableAt.comp (g := Ring.inverse) μ (differentiableAt_inverse (𝕜 := ℂ) h_unit) h_comp
  have h_eval : DifferentiableAt ℂ (fun ν : B => (Ring.inverse (1 - (M ν).comp T)) g) μ :=
    ((ContinuousLinearMap.apply ℂ E g).differentiableAt).comp μ h_inv
  exact h_eval.differentiableWithinAt

/-- **Complex Analyticity of the Beltrami Solution**:
For `‖T‖ ≤ 1`, `‖M‖ ≤ 1`, and `g : E`, the scalar Beltrami solution
`z ↦ neumannSeries ((z • M).comp T) g` is complex analytic on the open unit disk
`Metric.ball (0 : ℂ) 1`. -/
theorem beltrami_solution_analyticOnNhd {T M : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) (hM : ‖M‖ ≤ 1)
    (g : E) :
    AnalyticOnNhd ℂ (fun z : ℂ => neumannSeries ((z • M).comp T) g) (Metric.ball 0 1) := by
  have h_eq : Set.EqOn (fun z : ℂ => neumannSeries ((z • M).comp T) g)
      (fun z : ℂ => (Ring.inverse (1 - (z • M).comp T)) g) (Metric.ball 0 1) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hA : ‖(z • M).comp T‖ < 1 := by
      calc ‖(z • M).comp T‖ ≤ ‖z • M‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖z‖ * ‖M‖) * 1 := by
            gcongr
            rw [norm_smul]
        _ ≤ ‖z‖ * 1 * 1 := by gcongr
        _ < 1 := by simpa using hz1
    dsimp only
    rw [ringInverse_one_sub_eq_neumannSeries hA]
  have h_diff : DifferentiableOn ℂ (fun z : ℂ => (Ring.inverse (1 - (z • M).comp T)) g)
      (Metric.ball 0 1) := by
    let M_lin : ℂ →L[ℂ] (E →L[ℂ] E) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) M
    have h_sub : Metric.ball (0 : ℂ) 1 ⊆ {z : ℂ | ‖(M_lin z).comp T‖ < 1} := by
      intro z hz
      have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      change ‖(z • M).comp T‖ < 1
      calc ‖(z • M).comp T‖ ≤ ‖z • M‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖z‖ * ‖M‖) * 1 := by
            gcongr
            rw [norm_smul]
        _ ≤ ‖z‖ * 1 * 1 := by gcongr
        _ < 1 := by simpa using hz1
    have h_diff' := (beltrami_solution_differentiableOn T M_lin g).mono h_sub
    simpa [M_lin] using h_diff'
  exact (h_diff.analyticOnNhd Metric.isOpen_ball).congr Metric.isOpen_ball h_eq.symm

end

end BeltramiNeumann
