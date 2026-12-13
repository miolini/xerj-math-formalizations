module

public import Mathlib

/-!
# Floquet's Theorem

This file formalizes Floquet's theorem for `T`-periodic linear ordinary differential
equations `Φ'(t) = A(t) * Φ(t)` on `Matrix (Fin n) (Fin n) ℂ`:

1. `ode_linear_unique`: Uniqueness of solutions to `y'(t) = A(t) *ᵥ y(t)` and
   `Y'(t) = A(t) * Y(t)` when `A` is continuous.
2. `fundamental_isUnit`: Every fundamental matrix solution `Φ` with `IsUnit (Φ 0)` is
   invertible for all `t : ℝ`.
3. `monodromy_shift`: For `T`-periodic `A`, `Φ(t + T) = Φ(t) * M` for all `t : ℝ`,
   where the monodromy matrix `M = (Φ 0)⁻¹ * Φ T` is invertible.
4. `exists_matrix_log`: Every invertible complex matrix `M : Matrix (Fin n) (Fin n) ℂ`
   admits a complex matrix logarithm `B` with `NormedSpace.exp (T • B) = M` (for `T ≠ 0`).
5. `floquet_theorem`: There exist a matrix `B` and a `T`-periodic `C¹` invertible
   matrix function `P(t) = Φ(t) * NormedSpace.exp (-t • B)` such that
   `Φ(t) = P(t) * NormedSpace.exp (t • B)` for all `t : ℝ`, and `y(t)` solves
   `y'(t) = A(t) *ᵥ y(t)` iff `z(t) = (P t)⁻¹ *ᵥ y(t)` solves `z'(t) = B *ᵥ z(t)`.
-/

@[expose] public section

namespace Floquet

open scoped Matrix BigOperators Matrix.Norms.Operator

section MatrixNorm

lemma matrix_topologicalSpace_eq (n : ℕ) :
    (instTopologicalSpaceMatrix : TopologicalSpace (Matrix (Fin n) (Fin n) ℂ)) =
    (Matrix.linftyOpNormedAddCommGroup (n := Fin n) (α := ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let T₁ : TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) := instTopologicalSpaceMatrix
  let T₂ : TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
    (Matrix.linftyOpNormedAddCommGroup (n := Fin n) (α := ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  refine le_antisymm ?_ ?_
  · rw [← continuous_id_iff_le]
    change @Continuous (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) T₁ T₂ id
    exact @LinearMap.continuous_of_finiteDimensional ℝ _ _ _ _ T₁ _ _ _ _ _ T₂ _ _ _ _ _
      (LinearMap.id : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
  · rw [← continuous_id_iff_le]
    change @Continuous (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) T₂ T₁ id
    exact @LinearMap.continuous_of_finiteDimensional ℝ _ _ _ _ T₂ _ _ _ _ _ T₁ _ _ _ _ _
      (LinearMap.id : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)

/-- Uniqueness for linear matrix ODEs `Y'(t) = A(t) * Y(t)` when `A` is continuous. -/
lemma matrix_ode_unique {n : ℕ} {A Y₁ Y₂ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : Continuous A)
    (hY₁ : ∀ t, HasDerivAt Y₁ (A t * Y₁ t) t)
    (hY₂ : ∀ t, HasDerivAt Y₂ (A t * Y₂ t) t)
    {t₀ : ℝ} (heq : Y₁ t₀ = Y₂ t₀) :
    ∀ t : ℝ, Y₁ t = Y₂ t := by
  intro t
  let a := min t₀ t - 1
  let b := max t₀ t + 1
  have hab : a ≤ b := by
    have : min t₀ t ≤ max t₀ t := min_le_max
    dsimp only [a, b]; linarith
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn hA.continuousOn
  let Knn : NNReal := ⟨max K 0, le_max_right _ _⟩
  have hv : ∀ s ∈ Set.Icc a b,
      LipschitzOnWith Knn (fun Y : Matrix (Fin n) (Fin n) ℂ => A s * Y) Set.univ := by
    intro s hs X₁ _ X₂ _
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← mul_sub]
    calc ENNReal.ofReal ‖A s * (X₁ - X₂)‖
        ≤ ENNReal.ofReal (‖A s‖ * ‖X₁ - X₂‖) := ENNReal.ofReal_le_ofReal (norm_mul_le _ _)
      _ ≤ ENNReal.ofReal ((Knn : ℝ) * ‖X₁ - X₂‖) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          change ‖A s‖ ≤ max K 0
          exact le_trans (hK s hs) (le_max_left _ _)
      _ = (Knn : ENNReal) * ENNReal.ofReal ‖X₁ - X₂‖ := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
  have ht : t ∈ Set.Icc a b := ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
  exact ODE_solution_unique_of_mem_Icc (fun s hs => hv s (Set.Ioo_subset_Icc_self hs)) ht₀
    (fun s _ => (hY₁ s).continuousAt.continuousWithinAt)
    (fun s _ => hY₁ s)
    (fun _ _ => Set.mem_univ _)
    (fun s _ => (hY₂ s).continuousAt.continuousWithinAt)
    (fun s _ => hY₂ s)
    (fun _ _ => Set.mem_univ _)
    heq ht

/-- Uniqueness for linear vector ODEs `y'(t) = A(t) *ᵥ y(t)` when `A` is continuous. -/
lemma vec_ode_unique {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {y₁ y₂ : ℝ → (Fin n → ℂ)}
    (hA : Continuous A)
    (hy₁ : ∀ t, HasDerivAt y₁ (A t *ᵥ y₁ t) t)
    (hy₂ : ∀ t, HasDerivAt y₂ (A t *ᵥ y₂ t) t)
    {t₀ : ℝ} (heq : y₁ t₀ = y₂ t₀) :
    ∀ t : ℝ, y₁ t = y₂ t := by
  -- Embed vectors as the first column of a matrix (or all columns equal)
  let toCol : (Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v i _ => v i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let Y₁ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => toCol (y₁ t)
  let Y₂ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => toCol (y₂ t)
  have hmul_toCol : ∀ (s : ℝ) (v : Fin n → ℂ), toCol (A s *ᵥ v) = A s * toCol v := by
    intro s v
    ext i j
    rw [Matrix.mul_apply]
    rfl
  have hY₁ : ∀ t, HasDerivAt Y₁ (A t * Y₁ t) t := by
    intro t
    have hd := toCol.hasFDerivAt.comp_hasDerivAt t (hy₁ t)
    convert hd using 1
    · exact matrix_topologicalSpace_eq n
    · rfl
    · exact (hmul_toCol t (y₁ t)).symm
  have hY₂ : ∀ t, HasDerivAt Y₂ (A t * Y₂ t) t := by
    intro t
    have hd := toCol.hasFDerivAt.comp_hasDerivAt t (hy₂ t)
    convert hd using 1
    · exact matrix_topologicalSpace_eq n
    · rfl
    · exact (hmul_toCol t (y₂ t)).symm
  have hYeq : Y₁ t₀ = Y₂ t₀ := by
    ext i j; exact congrFun heq i
  intro t
  by_cases hn : 0 < n
  · have h := matrix_ode_unique hA hY₁ hY₂ hYeq t
    ext i
    exact congrFun (congrFun h i) ⟨0, hn⟩
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    ext i; exact Fin.elim0 i

/-- Every fundamental matrix solution `Φ` of `Φ'(t) = A(t) * Φ(t)` with `IsUnit (Φ 0)`
is invertible for all `t : ℝ`. -/
theorem fundamental_isUnit {n : ℕ} {A Φ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : Continuous A) (hΦ : ∀ t, HasDerivAt Φ (A t * Φ t) t)
    (hΦ₀ : IsUnit (Φ 0)) (t : ℝ) :
    IsUnit (Φ t) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  by_contra hdet
  obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let y : ℝ → (Fin n → ℂ) := fun s => Φ s *ᵥ u
  have hy : ∀ s, HasDerivAt y (A s *ᵥ y s) s := by
    intro s
    rw [hasDerivAt_pi]
    intro i
    have hrow : (fun r => (Φ r *ᵥ u) i) = fun r => ∑ j, Φ r i j * u j := rfl
    have hderiv : HasDerivAt (fun r => ∑ j, Φ r i j * u j)
        (∑ j, (A s * Φ s) i j * u j) s := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hΦ s)) i)) j).mul_const (u j)
    have heq_rhs : ∑ j, (A s * Φ s) i j * u j = (A s *ᵥ y s) i := by
      simp only [y, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [heq_rhs] at hderiv
    exact hderiv
  have hzero : ∀ s, HasDerivAt (fun _ : ℝ => (0 : Fin n → ℂ)) (A s *ᵥ (0 : Fin n → ℂ)) s := by
    intro s
    simpa [Matrix.mulVec_zero] using hasDerivAt_const s (0 : Fin n → ℂ)
  have hy0 := vec_ode_unique hA hy hzero hu_mul 0
  have h0_inj : Function.Injective (Φ 0).mulVec :=
    Matrix.mulVec_injective_of_isUnit hΦ₀
  apply hu_ne
  apply h0_inj
  simpa [y, Matrix.mulVec_zero] using hy0

/-- **Monodromy shift property**: If `A` is `T`-periodic and continuous, and `Φ` is a
fundamental matrix solution with `IsUnit (Φ 0)`, then `M = (Φ 0)⁻¹ * Φ T` is invertible
and `Φ(t + T) = Φ(t) * M` for all `t : ℝ`. -/
theorem monodromy_shift {n : ℕ} {T : ℝ} {A Φ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA_cont : Continuous A) (hA_per : ∀ t, A (t + T) = A t)
    (hΦ : ∀ t, HasDerivAt Φ (A t * Φ t) t) (hΦ₀ : IsUnit (Φ 0)) :
    let M := (Φ 0)⁻¹ * Φ T
    IsUnit M ∧ ∀ t : ℝ, Φ (t + T) = Φ t * M := by
  intro M
  have hT_unit : IsUnit (Φ T) := fundamental_isUnit hA_cont hΦ hΦ₀ T
  have h0_inv_unit : IsUnit (Φ 0)⁻¹ := by
    obtain ⟨u, hu⟩ := hΦ₀
    refine ⟨u⁻¹, ?_⟩
    rw [← hu, Matrix.coe_units_inv]
  refine ⟨h0_inv_unit.mul hT_unit, ?_⟩
  have hY₁ : ∀ t, HasDerivAt (fun s => Φ (s + T)) (A t * Φ (t + T)) t := by
    intro t
    have hadd : HasDerivAt (fun s : ℝ => s + T) 1 t := by
      simpa using (hasDerivAt_id t).add_const T
    have hcomp := HasDerivAt.scomp t (hΦ (t + T)) hadd
    convert hcomp using 1
    · exact matrix_topologicalSpace_eq n
    · rfl
    · rw [one_smul, hA_per t]
  have hY₂ : ∀ t, HasDerivAt (fun s => Φ s * M) (A t * (Φ t * M)) t := by
    intro t
    convert (hΦ t).mul_const M using 1
    · exact matrix_topologicalSpace_eq n
    · rw [Matrix.mul_assoc]
  have heq0 : Φ (0 + T) = Φ 0 * M := by
    simp only [zero_add, M, ← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΦ₀), Matrix.one_mul]
  exact matrix_ode_unique hA_cont hY₁ hY₂ heq0

end MatrixNorm

section MatrixLogarithm

open scoped Matrix DirectSum Matrix.Norms.Operator

/-- Truncated Mercator series `∑_{1 ≤ k < m} ((-1)^(k+1) / k) • N^k`. -/
noncomputable def log1pSeries {E : Type*} [Ring E] [Algebra ℂ E] (m : ℕ) (N : E) : E :=
  ∑ k ∈ Finset.Ico 1 m, ((-1 : ℂ) ^ (k + 1) / (k : ℂ)) • N ^ k

lemma commute_log1pSeries {E : Type*} [Ring E] [Algebra ℂ E] (m : ℕ) (N : E) :
    Commute N (log1pSeries m N) := by
  dsimp only [log1pSeries]
  refine Commute.sum_right _ _ _ fun k _ => ?_
  exact (Commute.pow_right rfl k).smul_right _

/-- For a nilpotent element `N` (`N ^ m = 0`) in a `NormedAlgebra ℂ E`,
`NormedSpace.exp (log1pSeries m N) = 1 + N`. -/
lemma exp_log1pSeries_of_nilpotent {E : Type*} [NormedRing E] [NormedAlgebra ℚ E]
    [NormedAlgebra ℂ E] [CompleteSpace E] {m : ℕ} {N : E} (hN : N ^ m = 0) :
    NormedSpace.exp (log1pSeries m N) = 1 + N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero] at hN
    have : (1 : E) = 0 := hN
    have h0 : ∀ x : E, x = 0 := fun x => by simpa [this] using (one_mul x).symm
    rw [h0 (NormedSpace.exp _), h0 (1 + N)]
  · by_cases hm1 : m = 1
    · subst hm1
      simp only [pow_one] at hN
      simp [log1pSeries, hN]
    · have hm2 : 2 ≤ m := by omega
      let L : ℝ → E := fun t =>
        ∑ k ∈ Finset.Ico 1 m, (((-1 : ℂ) ^ (k + 1) / (k : ℂ)) * (t : ℂ) ^ k) • N ^ k
      let L' : ℝ → E := fun t =>
        ∑ k ∈ Finset.Ico 1 m, ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (k - 1)) • N ^ k
      have hL1 : L 1 = log1pSeries m N := by
        simp [L, log1pSeries]
      have hL0 : L 0 = 0 := by
        dsimp only [L]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk0 : k ≠ 0 := by omega
        simp [hk0]
      have hL_deriv : ∀ t : ℝ, HasDerivAt L (L' t) t := by
        intro t
        dsimp only [L, L']
        refine HasDerivAt.fun_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow : HasDerivAt (fun s : ℝ => (s : ℂ) ^ k) ((k : ℂ) * (t : ℂ) ^ (k - 1)) t := by
          simpa using ((hasDerivAt_pow k (t : ℂ)).comp_ofReal)
        have hcoeff : HasDerivAt (fun s : ℝ => ((-1 : ℂ) ^ (k + 1) / (k : ℂ)) * (s : ℂ) ^ k)
            ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (k - 1)) t := by
          have := hpow.const_mul ((-1 : ℂ) ^ (k + 1) / (k : ℂ))
          convert this using 1
          field_simp
        exact hcoeff.smul_const (N ^ k)
      have hL'_id : ∀ t : ℝ, L' t * (1 + (t : ℂ) • N) = N := by
        intro t
        dsimp only [L']
        have hmul :
            (∑ k ∈ Finset.Ico 1 m, ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (k - 1)) • N ^ k) *
              (1 + (t : ℂ) • N) =
            (∑ k ∈ Finset.Ico 1 m, ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (k - 1)) • N ^ k) +
              ∑ k ∈ Finset.Ico 1 m, ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ k) • N ^ (k + 1) := by
          rw [mul_add, mul_one, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, smul_smul]
          congr 1
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
        rw [hmul]
        have hshift :
            (∑ k ∈ Finset.Ico 1 m, ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (k - 1)) • N ^ k) =
            N + ∑ k ∈ Finset.Ico 1 (m - 1), ((-1 : ℂ) ^ (k + 2) * (t : ℂ) ^ k) • N ^ (k + 1) := by
          rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) hm2]
          rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
          have h1 : ((-1 : ℂ) ^ (1 + 1) * (t : ℂ) ^ (1 - 1)) • N ^ 1 = N := by norm_num
          rw [h1]
          congr 1
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro j hj
            simp only [Finset.mem_Ico] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            have hk2 : 2 ≤ k := hk.1
            rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega]
        have htail :
            (∑ k ∈ Finset.Ico 1 m, ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ k) • N ^ (k + 1)) =
            ∑ k ∈ Finset.Ico 1 (m - 1), ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ k) • N ^ (k + 1) := by
          rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m - 1) (by omega : m - 1 ≤ m)]
          have hlast : Finset.Ico (m - 1) m = {m - 1} := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          rw [hlast, Finset.sum_singleton, show m - 1 + 1 = m by omega, hN, smul_zero, add_zero]
        rw [hshift, htail, add_assoc]
        have hcancel :
            (∑ k ∈ Finset.Ico 1 (m - 1), ((-1 : ℂ) ^ (k + 2) * (t : ℂ) ^ k) • N ^ (k + 1)) +
              ∑ k ∈ Finset.Ico 1 (m - 1), ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ k) • N ^ (k + 1) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [← add_smul]
          have hcoeff : (-1 : ℂ) ^ (k + 2) * (t : ℂ) ^ k + (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ k = 0 := by
            rw [pow_succ]; ring
          rw [hcoeff, zero_smul]
        rw [hcancel, add_zero]
      have hcomm_L : ∀ s t : ℝ, Commute (L s) (L t) := by
        intro s t
        dsimp only [L]
        refine Commute.sum_left _ _ _ fun k₁ _ => Commute.sum_right _ _ _ fun k₂ _ => ?_
        exact ((Commute.pow_pow_self N k₁ k₂).smul_left _).smul_right _
      have hexp_neg_deriv : ∀ t : ℝ,
          HasDerivAt (fun s => NormedSpace.exp (-L s)) (NormedSpace.exp (-L t) * (-L' t)) t := by
        intro t
        have hdiff : HasDerivAt (fun s => -L s + L t) (-L' t) t := by
          simpa using (hL_deriv t).neg.add_const (L t)
        have hexp0 : HasDerivAt (fun s => NormedSpace.exp (-L s + L t)) (-L' t) t := by
          have h0 : HasFDerivAt (NormedSpace.exp : E → E) (1 : E →L[ℝ] E) (-L t + L t) := by
            rw [neg_add_cancel]
            exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E)
          exact h0.comp_hasDerivAt t hdiff
        have heq_fn : (fun s => NormedSpace.exp (-L s)) =
            fun s => NormedSpace.exp (-L t) * NormedSpace.exp (-L s + L t) := by
          ext s
          have hcs : Commute (-L t) (-L s + L t) :=
            ((hcomm_L t s).neg_left.neg_right).add_right ((hcomm_L t t).neg_left)
          rw [← NormedSpace.exp_add_of_commute hcs]
          simp
        rw [heq_fn]
        exact hexp0.const_mul (NormedSpace.exp (-L t))
      let h : ℝ → E := fun t => NormedSpace.exp (-L t) * (1 + (t : ℂ) • N)
      have hh_deriv : ∀ t : ℝ, HasDerivAt h 0 t := by
        intro t
        have hlin : HasDerivAt (fun s : ℝ => (1 : E) + (s : ℂ) • N) N t := by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
          convert (hasDerivAt_const t (1 : E)).add (h1.smul_const N) using 1
          simp
        have hprod := (hexp_neg_deriv t).mul hlin
        convert hprod using 1
        rw [mul_neg, neg_mul, mul_assoc (NormedSpace.exp (-L t)) (L' t), hL'_id t, neg_add_cancel]
      have hh_const : h 1 = h 0 := is_const_of_deriv_eq_zero
        (fun t => (hh_deriv t).differentiableAt) (fun t => (hh_deriv t).deriv) 1 0
      have hh0 : h 0 = 1 := by
        simp [h, hL0]
      rw [hh0] at hh_const
      dsimp only [h] at hh_const
      simp only [Complex.ofReal_one, one_smul, hL1] at hh_const
      have hmul_exp : NormedSpace.exp (log1pSeries m N) * NormedSpace.exp (-log1pSeries m N) = 1 := by
        rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
          NormedSpace.exp_zero]
      calc NormedSpace.exp (log1pSeries m N)
          = NormedSpace.exp (log1pSeries m N) * (NormedSpace.exp (-log1pSeries m N) * (1 + N)) := by
            rw [hh_const, mul_one]
        _ = (NormedSpace.exp (log1pSeries m N) * NormedSpace.exp (-log1pSeries m N)) * (1 + N) := by
            rw [mul_assoc]
        _ = 1 + N := by rw [hmul_exp, one_mul]

/-- Spectral projection identity: if `P^2 = P` and `Commute P X`, then
`NormedSpace.exp (P * X) = (1 - P) + P * NormedSpace.exp X`. -/
lemma exp_proj_mul {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {P X : E} (hP : P * P = P) (hcomm : Commute P X) :
    NormedSpace.exp (P * X) = (1 - P) + P * NormedSpace.exp X := by
  have hpow : ∀ k : ℕ, 1 ≤ k → (P * X) ^ k = P * X ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · rw [pow_succ, ih hkpos, pow_succ]
          calc P * X ^ k * (P * X) = P * (X ^ k * P) * X := by simp only [mul_assoc]
            _ = P * (P * X ^ k) * X := by rw [(hcomm.symm.pow_left k).eq]
            _ = (P * P) * X ^ k * X := by simp only [mul_assoc]
            _ = P * (X ^ k * X) := by rw [hP]; simp only [mul_assoc]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hs1 : Summable fun k : ℕ => (Nat.factorial k : ℝ)⁻¹ • (P * X) ^ k :=
    NormedSpace.expSeries_summable' (P * X)
  have hs2 : Summable fun k : ℕ => (Nat.factorial k : ℝ)⁻¹ • X ^ k :=
    NormedSpace.expSeries_summable' X
  have h1 : (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • (P * X) ^ k) =
      1 + ∑' k : ℕ, (Nat.factorial (k + 1) : ℝ)⁻¹ • (P * X) ^ (k + 1) := by
    rw [hs1.tsum_eq_zero_add]
    simp
  have h2 : (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • X ^ k) =
      1 + ∑' k : ℕ, (Nat.factorial (k + 1) : ℝ)⁻¹ • X ^ (k + 1) := by
    rw [hs2.tsum_eq_zero_add]
    simp
  dsimp only
  rw [h1, h2, mul_add, mul_one]
  have htail : (∑' k : ℕ, (Nat.factorial (k + 1) : ℝ)⁻¹ • (P * X) ^ (k + 1)) =
      P * ∑' k : ℕ, (Nat.factorial (k + 1) : ℝ)⁻¹ • X ^ (k + 1) := by
    have hterm : ∀ k : ℕ,
        (Nat.factorial (k + 1) : ℝ)⁻¹ • (P * X) ^ (k + 1) =
        P * ((Nat.factorial (k + 1) : ℝ)⁻¹ • X ^ (k + 1)) := by
      intro k
      rw [hpow (k + 1) (Nat.succ_pos k), mul_smul_comm]
    simp_rw [hterm]
    exact ((ContinuousLinearMap.mul ℝ E P).map_tsum (hs2.comp_injective Nat.succ_injective)).symm
  rw [htail]
  abel

/-- Every invertible complex matrix `M : Matrix (Fin n) (Fin n) ℂ` has a complex
matrix logarithm `B` satisfying `NormedSpace.exp (T • B) = M` (for `T ≠ 0`). -/
theorem exists_matrix_log {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M)
    {T : ℝ} (hT : T ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp (T • B) = M := by
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.mulVecLin M
  let V : ℂ → Submodule ℂ (Fin n → ℂ) := f.maxGenEigenspace
  have hsup : ⨆ μ : ℂ, V μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top f
  have hind : iSupIndep V := f.independent_genEigenspace ⊤
  have hint : DirectSum.IsInternal V :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup
  let e : (Fin n → ℂ) ≃ₗ[ℂ] ⨁ μ : ℂ, V μ :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hint).symm
  let projLin : ℂ → Module.End ℂ (Fin n → ℂ) := fun μ =>
    (V μ).subtype.comp ((DirectSum.component ℂ ℂ (fun ν => ↥(V ν)) μ).comp e.toLinearMap)
  let P : ℂ → Matrix (Fin n) (Fin n) ℂ := fun μ => LinearMap.toMatrix' (projLin μ)
  let S : Finset ℂ := M.charpoly.roots.toFinset.erase 0
  have hV0 : V 0 = ⊥ := by
    dsimp only [V]
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Module.End.mem_maxGenEigenspace] at hx
    obtain ⟨k, hk⟩ := hx
    simp only [zero_smul, sub_zero] at hk
    have hinj : Function.Injective f := Matrix.mulVec_injective_of_isUnit hM
    exact (hinj.iterate k) (by simpa [pow_apply_eq_iterate] using hk)
  have hmem_S : ∀ μ : ℂ, V μ ≠ ⊥ → μ ∈ S := by
    intro μ hne
    have hμ0 : μ ≠ 0 := fun h0 => hne (h0 ▸ hV0)
    rw [Finset.mem_erase]
    refine ⟨hμ0, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero,
      Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have hnotinj : ¬ Function.Injective (f - μ • (1 : Module.End ℂ (Fin n → ℂ))) := by
      intro hinj
      have hker : ∀ y : Fin n → ℂ, (f - μ • 1) y = 0 → y = 0 := fun y hy =>
        hinj (by simpa using hy)
      have hbot : V μ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        dsimp only [V] at hx
        rw [Module.End.mem_maxGenEigenspace] at hx
        obtain ⟨k, hk⟩ := hx
        induction k generalizing x with
        | zero => simpa using hk
        | succ k ih =>
            rw [pow_succ, mul_apply_eq_comp] at hk
            have hx1 : (f - μ • 1) x = 0 := ih ((f - μ • 1) x) hk
            exact hker x hx1
      exact hne hbot
    have hdet0 : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
      by_contra hne0
      apply hnotinj
      have hunit : IsUnit (M - μ • 1) := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        intro h0
        apply hne0
        rw [← neg_sub, Matrix.det_neg, h0, mul_zero]
      have hlin : (f - μ • 1 : Module.End ℂ (Fin n → ℂ)) = Matrix.mulVecLin (M - μ • 1) := by
        ext x i; simp [f]
      rw [hlin]
      exact Matrix.mulVec_injective_of_isUnit hunit
    have hdiag : (Matrix.diagonal fun _ : Fin n => μ) - M =
        μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M := by
      ext i j; simp [Matrix.diagonal, Matrix.one_apply]
    simpa [Matrix.scalar_apply, hdiag] using hdet0
  have he_of : ∀ (μ : ℂ) (y : V μ), e (y : Fin n → ℂ) = DirectSum.of (fun ν => ↥(V ν)) μ y := by
    intro μ y
    rw [← LinearEquiv.eq_symm_apply]
    change (y : Fin n → ℂ) = DirectSum.coeLinearMap V (DirectSum.of (fun ν => ↥(V ν)) μ y)
    simp [DirectSum.coeLinearMap_of]
  have hcomp_of : ∀ (μ ν : ℂ) (y : V ν),
      DirectSum.component ℂ ℂ (fun ξ => ↥(V ξ)) μ (DirectSum.of (fun ξ => ↥(V ξ)) ν y) =
        if h : ν = μ then h ▸ y else 0 := by
    intro μ ν y
    by_cases h : ν = μ
    · subst h
      dsimp only [DirectSum.component]
      rw [DFinsupp.lapply_apply, DirectSum.of_eq_same]
      simp
    · dsimp only [DirectSum.component]
      rw [DFinsupp.lapply_apply]
      simp only [h, ↓reduceDIte]
      change (DFinsupp.single (β := fun ξ => ↥(V ξ)) ν y) μ = 0
      exact DFinsupp.single_eq_of_ne (Ne.symm h)
  have hproj_idem : ∀ μ, P μ * P μ = P μ := by
    intro μ
    rw [← LinearMap.toMatrix'_mul]
    congr 1
    refine LinearMap.ext fun x => ?_
    have hmem : projLin μ x ∈ V μ := (DirectSum.component ℂ ℂ (fun ν => V ν) μ (e x)).2
    have heq : (e : (Fin n → ℂ) →ₗ[ℂ] ⨁ ξ, V ξ) (projLin μ x) =
        DirectSum.of (fun ν => V ν) μ ⟨projLin μ x, hmem⟩ :=
      he_of μ ⟨projLin μ x, hmem⟩
    change (V μ).subtype (DirectSum.component ℂ ℂ (fun ν => V ν) μ
      ((e : (Fin n → ℂ) →ₗ[ℂ] ⨁ ξ, V ξ) (projLin μ x))) = projLin μ x
    rw [heq, hcomp_of μ μ]
    simp
  have hproj_orth : ∀ μ ν, μ ≠ ν → P μ * P ν = 0 := by
    intro μ ν hne
    rw [← LinearMap.toMatrix'_mul, ← map_zero LinearMap.toMatrix']
    congr 1
    refine LinearMap.ext fun x => ?_
    have hmem : projLin ν x ∈ V ν := (DirectSum.component ℂ ℂ (fun ξ => V ξ) ν (e x)).2
    have heq : (e : (Fin n → ℂ) →ₗ[ℂ] ⨁ ξ, V ξ) (projLin ν x) =
        DirectSum.of (fun ξ => V ξ) ν ⟨projLin ν x, hmem⟩ :=
      he_of ν ⟨projLin ν x, hmem⟩
    change (V μ).subtype (DirectSum.component ℂ ℂ (fun ξ => V ξ) μ
      ((e : (Fin n → ℂ) →ₗ[ℂ] ⨁ ξ, V ξ) (projLin ν x))) = 0
    rw [heq, hcomp_of μ ν]
    simp [hne.symm]
  have hdec : ∀ x : Fin n → ℂ, ∑ ν ∈ S, projLin ν x = x := by
    intro x
    have hx_dec : DirectSum.coeLinearMap V (e x) = x := e.symm_apply_apply x
    conv_rhs => rw [← hx_dec, DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
    have hproj_eq : ∀ ν, ((e x) ν : Fin n → ℂ) = projLin ν x := fun _ => rfl
    simp_rw [hproj_eq]
    refine (Finset.sum_subset (fun ν hν => ?_) (fun ν _ hν => ?_)).symm
    · rw [DFinsupp.mem_support_iff] at hν
      apply hmem_S ν
      intro hbot
      apply hν
      have : Subsingleton (V ν) := by rw [hbot]; infer_instance
      exact Subsingleton.elim _ 0
    · simp only [DFinsupp.mem_support_iff, not_not] at hν
      dsimp only [projLin, LinearMap.comp_apply]
      change (((e x) ν : V ν) : Fin n → ℂ) = 0
      rw [hν]; rfl
  have hsum_P : ∑ ν ∈ S, P ν = 1 := by
    rw [← LinearMap.toMatrix'_one, ← map_sum]
    congr 1
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sum_apply, one_apply_eq_self]
    exact hdec x
  have hproj_f : ∀ μ (x : Fin n → ℂ), projLin μ (f x) = f (projLin μ x) := by
    intro μ x
    have hx := hdec x
    conv_lhs => rw [← hx, map_sum, map_sum]
    rw [Finset.sum_eq_single μ (fun ν _ hne => ?_) (fun hμ => ?_)]
    · have hmem : f (projLin μ x) ∈ V μ :=
        f.mapsTo_maxGenEigenspace_of_comm rfl μ
          (DirectSum.component ℂ ℂ (fun ξ => V ξ) μ (e x)).2
      have heq : (e : (Fin n → ℂ) →ₗ[ℂ] ⨁ ξ, V ξ) (f (projLin μ x)) =
          DirectSum.of (fun ξ => V ξ) μ ⟨f (projLin μ x), hmem⟩ :=
        he_of μ ⟨f (projLin μ x), hmem⟩
      change (V μ).subtype (DirectSum.component ℂ ℂ (fun ξ => V ξ) μ
        ((e : (Fin n → ℂ) →ₗ[ℂ] ⨁ ξ, V ξ) (f (projLin μ x)))) = f (projLin μ x)
      rw [heq, hcomp_of μ μ]
      simp
    · have hmem : f (projLin ν x) ∈ V ν :=
        f.mapsTo_maxGenEigenspace_of_comm rfl ν
          (DirectSum.component ℂ ℂ (fun ξ => V ξ) ν (e x)).2
      have heq : (e : (Fin n → ℂ) →ₗ[ℂ] ⨁ ξ, V ξ) (f (projLin ν x)) =
          DirectSum.of (fun ξ => V ξ) ν ⟨f (projLin ν x), hmem⟩ :=
        he_of ν ⟨f (projLin ν x), hmem⟩
      change (V μ).subtype (DirectSum.component ℂ ℂ (fun ξ => V ξ) μ
        ((e : (Fin n → ℂ) →ₗ[ℂ] ⨁ ξ, V ξ) (f (projLin ν x)))) = 0
      rw [heq, hcomp_of μ ν]
      simp [hne]
    · have hbot : V μ = ⊥ := by
        by_contra hne
        exact hμ (hmem_S μ hne)
      have : Subsingleton (V μ) := by rw [hbot]; infer_instance
      have h2 : projLin μ x = 0 := by simp [projLin, Subsingleton.elim _ (0 : V μ)]
      rw [h2, map_zero, map_zero]
  have hproj_comm_M : ∀ μ, Commute (P μ) M := by
    intro μ
    dsimp only [Commute, SemiconjBy]
    have hM' : M = LinearMap.toMatrix' f := (Matrix.toMatrix'_mulVecLin M).symm
    rw [hM', ← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul]
    congr 1
    refine LinearMap.ext fun x => ?_
    exact hproj_f μ x
  have hnilp : ∀ μ : ℂ, ((M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) * P μ) ^ n = 0 := by
    intro μ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i; exact Fin.elim0 i
    · have hpow : ((M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) * P μ) ^ n =
          (M - μ • 1) ^ n * P μ := by
        have hcomm : Commute (M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) (P μ) :=
          (hproj_comm_M μ).symm.sub_left ((Commute.one_left (P μ)).smul_left μ)
        rw [hcomm.mul_pow]
        have hPn_all : ∀ k : ℕ, 1 ≤ k → P μ ^ k = P μ := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
              rcases Nat.eq_zero_or_pos k with rfl | hk'
              · simp
              · rw [pow_succ, ih hk', hproj_idem μ]
        rw [hPn_all n hn]
      rw [hpow, ← map_zero LinearMap.toMatrix']
      have hM' : M = LinearMap.toMatrix' f := (Matrix.toMatrix'_mulVecLin M).symm
      have htoMatrix_pow : ∀ (g : Module.End ℂ (Fin n → ℂ)) (k : ℕ),
          (LinearMap.toMatrix' g) ^ k = LinearMap.toMatrix' (g ^ k) := by
        intro g k
        induction k with
        | zero => simp [LinearMap.toMatrix'_one]
        | succ k ih => rw [pow_succ, pow_succ, ih, LinearMap.toMatrix'_mul]
      rw [hM', ← LinearMap.toMatrix'_one, ← map_smul, ← map_sub, htoMatrix_pow, ← LinearMap.toMatrix'_mul]
      congr 1
      refine LinearMap.ext fun x => ?_
      have hmem : projLin μ x ∈ V μ := (DirectSum.component ℂ ℂ (fun ν => V ν) μ (e x)).2
      dsimp only [V] at hmem
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank f μ, Module.finrank_fin_fun] at hmem
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hmem
      simpa using hmem
  let B_elem : ℂ → Matrix (Fin n) (Fin n) ℂ := fun μ =>
    P μ * ((Complex.log μ) • 1 + log1pSeries n (μ⁻¹ • ((M - μ • 1) * P μ)))
  have hB_orth : ∀ μ ν, μ ≠ ν → B_elem μ * B_elem ν = 0 := by
    intro μ ν hne
    dsimp only [B_elem]
    have hcomm : Commute ((Complex.log μ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        log1pSeries n (μ⁻¹ • ((M - μ • 1) * P μ))) (P ν) := by
      refine Commute.add_left ((Commute.one_left _).smul_left _) ?_
      dsimp only [log1pSeries]
      refine Commute.sum_left _ _ _ fun k _ => ?_
      refine ((Commute.mul_left ?_ ?_).smul_left _ |>.pow_left k).smul_left _
      · exact (hproj_comm_M ν).symm.sub_left ((Commute.one_left _).smul_left _)
      · dsimp only [Commute, SemiconjBy]
        rw [hproj_orth μ ν hne, hproj_orth ν μ (Ne.symm hne)]
    rw [mul_assoc (P μ), ← mul_assoc _ (P ν), hcomm.eq, mul_assoc (P ν), ← mul_assoc (P μ) (P ν),
      hproj_orth μ ν hne, zero_mul]
  have hB_comm : ∀ μ ν, Commute (B_elem μ) (B_elem ν) := by
    intro μ ν
    by_cases hne : μ = ν
    · subst hne; rfl
    · dsimp only [Commute, SemiconjBy]
      rw [hB_orth μ ν hne, hB_orth ν μ (Ne.symm hne)]
  let B₀ : Matrix (Fin n) (Fin n) ℂ := ∑ μ ∈ S, B_elem μ
  refine ⟨(T⁻¹ : ℝ) • B₀, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hT, one_smul]
  dsimp only [B₀]
  have hexp_elem : ∀ μ ∈ S,
      NormedSpace.exp (B_elem μ) = (1 - P μ) + P μ * M := by
    intro μ hμ
    have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp hμ).1
    have hcomm_PX : Commute (P μ)
        ((Complex.log μ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
          log1pSeries n (μ⁻¹ • ((M - μ • 1) * P μ))) := by
      refine Commute.add_right ((Commute.one_right _).smul_right _) ?_
      dsimp only [log1pSeries]
      refine Commute.sum_right _ _ _ fun k _ => ?_
      exact ((Commute.mul_right ((hproj_comm_M μ).sub_right
        ((Commute.one_right _).smul_right _)) rfl).smul_right _ |>.pow_right k).smul_right _
    dsimp only [B_elem]
    have hexp_proj : NormedSpace.exp (P μ * ((Complex.log μ) • 1 +
        log1pSeries n (μ⁻¹ • ((M - μ • 1) * P μ)))) =
        (1 - P μ) + P μ * NormedSpace.exp ((Complex.log μ) • 1 +
          log1pSeries n (μ⁻¹ • ((M - μ • 1) * P μ))) := by
      convert exp_proj_mul (hproj_idem μ) hcomm_PX
      all_goals exact matrix_topologicalSpace_eq n
    rw [hexp_proj]
    have hcomm_log : Commute ((Complex.log μ) • (1 : Matrix (Fin n) (Fin n) ℂ))
        (log1pSeries n (μ⁻¹ • ((M - μ • 1) * P μ))) :=
      (Commute.one_left _).smul_left _
    have hexp_add : NormedSpace.exp ((Complex.log μ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
          log1pSeries n (μ⁻¹ • ((M - μ • 1) * P μ))) =
        NormedSpace.exp ((Complex.log μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          NormedSpace.exp (log1pSeries n (μ⁻¹ • ((M - μ • 1) * P μ))) := by
      convert NormedSpace.exp_add_of_commute hcomm_log
      all_goals exact matrix_topologicalSpace_eq n
    rw [hexp_add]
    have hexp_log : NormedSpace.exp ((Complex.log μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = μ • 1 := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      have hterm : ∀ k : ℕ,
          (Nat.factorial k : ℝ)⁻¹ • ((Complex.log μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k =
          ((Nat.factorial k : ℝ)⁻¹ • (Complex.log μ) ^ k) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        intro k
        rw [smul_pow, one_pow, smul_assoc]
      simp_rw [hterm]
      have hs : Summable fun k : ℕ => (Nat.factorial k : ℝ)⁻¹ • (Complex.log μ) ^ k :=
        NormedSpace.expSeries_summable' (Complex.log μ)
      have hmap := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ)
        (1 : Matrix (Fin n) (Fin n) ℂ)).map_tsum hs
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hmap
      have htsum : (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹ • (Complex.log μ) ^ k) •
            (1 : Matrix (Fin n) (Fin n) ℂ)) =
          (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • (Complex.log μ) ^ k) •
            (1 : Matrix (Fin n) (Fin n) ℂ) := by
        exact hmap.symm
      rw [htsum, ← congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (Complex.log μ),
        Complex.exp_eq_exp_ℂ.symm, Complex.exp_log hμ0]
    have hnilp_scaled : (μ⁻¹ • ((M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) * P μ)) ^ n = 0 := by
      rw [smul_pow, hnilp μ, smul_zero]
    have hexp_nilp : NormedSpace.exp (log1pSeries n (μ⁻¹ • ((M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) * P μ))) =
        1 + μ⁻¹ • ((M - μ • 1) * P μ) := by
      convert exp_log1pSeries_of_nilpotent hnilp_scaled
      exact matrix_topologicalSpace_eq n
    rw [hexp_log, hexp_nilp]
    calc (1 - P μ) + P μ * ((μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (1 + μ⁻¹ • ((M - μ • 1) * P μ)))
        = (1 - P μ) + P μ * (μ • 1 + (M - μ • 1) * P μ) := by
          congr 2
          rw [mul_add, mul_one, smul_mul_assoc, one_mul, smul_smul,
            mul_inv_cancel₀ hμ0, one_smul]
      _ = (1 - P μ) + (μ • P μ + P μ * (M - μ • 1) * P μ) := by
          rw [mul_add, mul_smul_comm, mul_one, mul_assoc]
      _ = (1 - P μ) + (μ • P μ + (M - μ • 1) * (P μ * P μ)) := by
          congr 2
          rw [← mul_assoc, ((hproj_comm_M μ).sub_right ((Commute.one_right _).smul_right _)).eq,
            mul_assoc]
      _ = (1 - P μ) + P μ * M := by
          rw [hproj_idem μ, sub_mul, smul_mul_assoc, one_mul, (hproj_comm_M μ).eq]
          abel
  have hT_mul_P : ∀ T_set : Finset ℂ, T_set ⊆ S → ∀ ν ∈ S,
      NormedSpace.exp (∑ μ ∈ T_set, B_elem μ) * P ν = if ν ∈ T_set then P ν * M else P ν := by
    intro T_set hTS ν hν
    induction T_set using Finset.induction with
    | empty =>
        have hexp0 : NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
          exact NormedSpace.exp_zero
        simp [hexp0]
    | @insert μ T' hμT' ih =>
        have hμS : μ ∈ S := hTS (Finset.mem_insert_self μ T')
        have hT'S : T' ⊆ S := Finset.Subset.trans (Finset.subset_insert μ T') hTS
        have hcomm_step : Commute (B_elem μ) (∑ ξ ∈ T', B_elem ξ) :=
          Commute.sum_right _ _ _ fun ξ _ => hB_comm μ ξ
        have hexp_step : NormedSpace.exp (∑ ξ ∈ insert μ T', B_elem ξ) =
            NormedSpace.exp (B_elem μ) * NormedSpace.exp (∑ ξ ∈ T', B_elem ξ) := by
          rw [Finset.sum_insert hμT']
          convert NormedSpace.exp_add_of_commute hcomm_step
          all_goals exact matrix_topologicalSpace_eq n
        rw [hexp_step, hexp_elem μ hμS, Matrix.mul_assoc, ih hT'S]
        by_cases hνT' : ν ∈ T'
        · have hμν : μ ≠ ν := fun h => hμT' (h ▸ hνT')
          have hmem_ins : ν ∈ insert μ T' := Finset.mem_insert_of_mem hνT'
          simp only [hνT', hmem_ins, ↓reduceIte]
          rw [add_mul, sub_mul, one_mul, ← mul_assoc (P μ) (P ν) M, hproj_orth μ ν hμν,
            zero_mul, sub_zero, ← mul_assoc (P μ * M) (P ν) M, (hproj_comm_M μ).eq,
            mul_assoc M (P μ) (P ν), hproj_orth μ ν hμν, mul_zero, zero_mul, add_zero]
        · by_cases hμν : μ = ν
          · subst hμν
            have hmem_ins : μ ∈ insert μ T' := Finset.mem_insert_self μ T'
            simp only [hνT', hmem_ins, ↓reduceIte]
            rw [add_mul, sub_mul, one_mul, hproj_idem μ, sub_self, zero_add,
              mul_assoc, (hproj_comm_M μ).symm.eq, ← mul_assoc, hproj_idem μ]
          · have hnot_ins : ν ∉ insert μ T' := by simp [Ne.symm hμν, hνT']
            simp only [hνT', hnot_ins, ↓reduceIte]
            rw [add_mul, sub_mul, one_mul, hproj_orth μ ν hμν, sub_zero,
              (hproj_comm_M μ).eq, mul_assoc M (P μ) (P ν), hproj_orth μ ν hμν,
              mul_zero, add_zero]
  calc NormedSpace.exp (∑ μ ∈ S, B_elem μ)
      = NormedSpace.exp (∑ μ ∈ S, B_elem μ) * ∑ ν ∈ S, P ν := by rw [hsum_P, mul_one]
    _ = ∑ ν ∈ S, NormedSpace.exp (∑ μ ∈ S, B_elem μ) * P ν := Finset.mul_sum _ _ _
    _ = ∑ ν ∈ S, P ν * M := by
        refine Finset.sum_congr rfl fun ν hν => ?_
        rw [hT_mul_P S (Finset.Subset.refl S) ν hν]
        simp [hν]
    _ = (∑ ν ∈ S, P ν) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hsum_P, one_mul]

end MatrixLogarithm

section FloquetTheorem

open scoped Matrix.Norms.Operator

/-- **Floquet's theorem**: For a `T`-periodic (`T > 0`) continuous matrix function
`A : ℝ → Matrix (Fin n) (Fin n) ℂ` and any fundamental matrix solution `Φ`
(`Φ'(t) = A(t) * Φ(t)`, `IsUnit (Φ 0)`), there exist a constant matrix
`B : Matrix (Fin n) (Fin n) ℂ` and a `T`-periodic, `C¹`, everywhere invertible matrix
function `P : ℝ → Matrix (Fin n) (Fin n) ℂ` such that
`Φ(t) = P(t) * NormedSpace.exp (t • B)` for all `t : ℝ`. -/
theorem floquet_theorem {n : ℕ} {T : ℝ} (hT : 0 < T)
    {A Φ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA_cont : Continuous A) (hA_per : ∀ t, A (t + T) = A t)
    (hΦ : ∀ t, HasDerivAt Φ (A t * Φ t) t) (hΦ₀ : IsUnit (Φ 0)) :
    ∃ (B : Matrix (Fin n) (Fin n) ℂ) (P : ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ t, P (t + T) = P t) ∧
      (∀ t, IsUnit (P t)) ∧
      (∀ t, HasDerivAt P (A t * P t - P t * B) t) ∧
      (∀ t, Φ t = P t * NormedSpace.exp (t • B)) := by
  obtain ⟨hM_unit, hshift⟩ := monodromy_shift hA_cont hA_per hΦ hΦ₀
  obtain ⟨B, hB⟩ := exists_matrix_log hM_unit hT.ne'
  let P : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => Φ t * NormedSpace.exp ((-t) • B)
  refine ⟨B, P, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [P]
    rw [hshift t]
    have hexp_add : NormedSpace.exp ((-(t + T)) • B) =
        NormedSpace.exp ((-T) • B) * NormedSpace.exp ((-t) • B) := by
      have h1 : (-(t + T)) • B = (-T) • B + (-t) • B := by
        rw [neg_add, add_smul]; abel
      rw [h1]
      exact NormedSpace.exp_add_of_commute ((Commute.refl B).smul_left _ |>.smul_right _)
    have hM_exp : ((Φ 0)⁻¹ * Φ T) * NormedSpace.exp ((-T) • B) = 1 := by
      rw [← hB]
      have hcomm : Commute (T • B) ((-T) • B) :=
        ((Commute.refl B).smul_left _).smul_right _
      have hexp : NormedSpace.exp (T • B) * NormedSpace.exp ((-T) • B) = 1 := by
        convert (NormedSpace.exp_add_of_commute hcomm).symm.trans
          (by rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero])
        all_goals exact matrix_topologicalSpace_eq n
      exact hexp
    rw [hexp_add, ← Matrix.mul_assoc, Matrix.mul_assoc (Φ t), hM_exp, Matrix.mul_one]
  · intro t
    have hΦt : IsUnit (Φ t) := fundamental_isUnit hA_cont hΦ hΦ₀ t
    have hexp_unit : IsUnit (NormedSpace.exp ((-t) • B)) := by
      refine ⟨⟨NormedSpace.exp ((-t) • B), NormedSpace.exp (t • B), ?_, ?_⟩, rfl⟩
      · have hcomm : Commute ((-t) • B) (t • B) := ((Commute.refl B).smul_left _).smul_right _
        convert (NormedSpace.exp_add_of_commute hcomm).symm.trans
          (by rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero])
        all_goals exact matrix_topologicalSpace_eq n
      · have hcomm : Commute (t • B) ((-t) • B) := ((Commute.refl B).smul_left _).smul_right _
        convert (NormedSpace.exp_add_of_commute hcomm).symm.trans
          (by rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero])
        all_goals exact matrix_topologicalSpace_eq n
    exact hΦt.mul hexp_unit
  · intro t
    dsimp only [P]
    have hexp_deriv : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • B))
        (NormedSpace.exp ((-t) • B) * (-B)) t := by
      have h1 := hasDerivAt_exp_smul_const (-B) t
      convert h1 using 1
      · exact matrix_topologicalSpace_eq n
      · funext s
        have hsm : (-s) • B = s • (-B) := by rw [neg_smul, smul_neg]
        rw [hsm]
        congr 1
      · have hsm : (-t) • B = t • (-B) := by rw [neg_smul, smul_neg]
        rw [hsm]
        congr 2
    have hprod := (hΦ t).mul hexp_deriv
    convert hprod using 1
    · exact matrix_topologicalSpace_eq n
    · simp only [Matrix.mul_assoc, mul_neg, sub_eq_add_neg]
  · intro t
    dsimp only [P]
    have hcomm : Commute ((-t) • B) (t • B) := ((Commute.refl B).smul_left _).smul_right _
    have hexp : NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B) = 1 := by
      convert (NormedSpace.exp_add_of_commute hcomm).symm.trans
        (by rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero])
      all_goals exact matrix_topologicalSpace_eq n
    rw [Matrix.mul_assoc, hexp, Matrix.mul_one]

end FloquetTheorem

end Floquet
