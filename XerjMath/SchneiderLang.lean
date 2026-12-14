module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Schneider-Lang Theorem

This file formalizes the Schneider-Lang theorem (`Q2862403`): given entire functions
`f_0, ..., f_{m-1} : ℂ → ℂ` (`m ≥ 2`) satisfying a system of polynomial differential equations
`f_i' = Q_i(f_0, ..., f_{m-1})` over a number field `K ⊆ ℂ`, such that `f_0, f_1` are
algebraically independent over `ℂ` and have finite orders of growth `≤ ρ₁, ρ₂`, the set `S ⊆ ℂ`
of points `w` where `f_i(w) ∈ K` for all `i` is finite with cardinality at most
`(ρ₁ + ρ₂) * [K : ℚ]`.

We also deduce a meromorphic version for `f_i = g_i / h` where `g_i, h` are entire of order `≤ ρ`.

## Main statements

* `SchneiderLang.schneider_lang`: the Schneider-Lang theorem for entire functions with
  explicit cardinality bound `(S.card : ℝ) ≤ (ρ₁ + ρ₂) * (Module.finrank ℚ K : ℝ)`.
* `SchneiderLang.schneider_lang_meromorphic`: the Schneider-Lang theorem for meromorphic
  quotients `f_i = g_i / h` of entire functions of order `≤ ρ`, with bound
  `(S.card : ℝ) ≤ 2 * ρ * (Module.finrank ℚ K : ℝ)`.
-/

@[expose] public section

open Complex Filter Topology MvPolynomial NumberField
open scoped BigOperators

namespace SchneiderLang

section MultiPointSchwarz

private lemma exists_pow_mul_of_iteratedDeriv_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (w : ℂ) : ∀ M : ℕ, (∀ k < M, iteratedDeriv k F w = 0) →
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z : ℂ, F z = (z - w) ^ M * H z
  | 0, _ => ⟨F, hF, fun z => by simp⟩
  | M + 1, h_van => by
    obtain ⟨H₁, hH₁_diff, hH₁_eq⟩ :=
      exists_pow_mul_of_iteratedDeriv_eq_zero hF w M fun k hk => h_van k (hk.trans M.lt_succ_self)
    have hH₁_an : ∀ z : ℂ, AnalyticAt ℂ H₁ z := fun z => hH₁_diff.analyticAt z
    obtain ⟨R₂, _, hR₂_eq⟩ :=
      iteratedDeriv_mul_pow_sub_of_analytic (k := M) (t := 0) (z₀ := w) hH₁_an
        (fun z => by simpa using hH₁_eq z)
    have h_val := hR₂_eq w
    rw [h_van M M.lt_succ_self] at h_val
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one,
      sub_self, zero_mul, add_zero] at h_val
    have hH₁_w : H₁ w = 0 := by
      rcases mul_eq_zero.mp h_val.symm with h_fac | h_zero
      · exact absurd h_fac (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))
      · exact h_zero
    set H₂ : ℂ → ℂ := dslope H₁ w
    have hH₂_diff : Differentiable ℂ H₂ := fun z => by
      by_cases hz : z = w
      · subst hz
        exact ((hH₁_diff.analyticAt z).hasFPowerSeriesAt.dslope_fslope).analyticAt.differentiableAt
      · exact (differentiableAt_dslope_of_ne hz).mpr (hH₁_diff z)
    refine ⟨H₂, hH₂_diff, fun z => ?_⟩
    rw [hH₁_eq z, pow_succ, mul_assoc]
    congr 1
    exact (sub_smul_dslope_of_zero hH₁_w z).symm

private lemma exists_prod_pow_mul_of_iteratedDeriv_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (M : ℕ) : ∀ S : Finset ℂ, (∀ w ∈ S, ∀ k < M, iteratedDeriv k F w = 0) →
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z : ℂ, F z = (∏ w ∈ S, (z - w) ^ M) * H z := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨F, hF, fun z => by simp⟩
  | @insert a s has ih =>
    intro h_van
    obtain ⟨H₁, hH₁_diff, hH₁_eq⟩ := ih fun w hw k hk => h_van w (Finset.mem_insert_of_mem hw) k hk
    have hH₁_van : ∀ k < M, iteratedDeriv k H₁ a = 0 := by
      intro k hk
      by_contra h_ne
      have h_min : ∃ k₀ ≤ k, iteratedDeriv k₀ H₁ a ≠ 0 ∧ ∀ j < k₀, iteratedDeriv j H₁ a = 0 := by
        induction k using Nat.strong_induction_on with
        | ind k ih_k =>
          by_cases h_prev : ∀ j < k, iteratedDeriv j H₁ a = 0
          · exact ⟨k, le_rfl, h_ne, h_prev⟩
          · push Not at h_prev
            obtain ⟨j, hj, hj_ne⟩ := h_prev
            obtain ⟨k₀, hk₀_le, hk₀_ne, hk₀_van⟩ := ih_k j hj (hj.trans hk) hj_ne
            exact ⟨k₀, hk₀_le.trans hj.le, hk₀_ne, hk₀_van⟩
      obtain ⟨k₀, hk₀_le, hk₀_ne, hk₀_van⟩ := h_min
      obtain ⟨H₂, hH₂_diff, hH₂_eq⟩ := exists_pow_mul_of_iteratedDeriv_eq_zero hH₁_diff a k₀ hk₀_van
      have h_prod_eq : ∀ z : ℂ, F z = (z - a) ^ k₀ * ((∏ w ∈ s, (z - w) ^ M) * H₂ z) := by
        intro z
        rw [hH₁_eq z, hH₂_eq z]
        ring
      have h_an : ∀ z : ℂ, AnalyticAt ℂ (fun z => (∏ w ∈ s, (z - w) ^ M) * H₂ z) z := by
        intro z
        refine AnalyticAt.mul ?_ (hH₂_diff.analyticAt z)
        exact Finset.analyticAt_fun_prod s fun w _ => ((analyticAt_id.sub analyticAt_const).pow M)
      obtain ⟨R₂, _, hR₂_eq⟩ :=
        iteratedDeriv_mul_pow_sub_of_analytic (k := k₀) (t := 0) (z₀ := a) h_an
          (fun z => by simpa using h_prod_eq z)
      have h_at_a := hR₂_eq a
      rw [h_van a (Finset.mem_insert_self a s) k₀ (lt_of_le_of_lt hk₀_le hk)] at h_at_a
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one,
        sub_self, zero_mul, add_zero] at h_at_a
      have hH₂_a : H₂ a = 0 := by
        rcases mul_eq_zero.mp h_at_a.symm with h_fac | h_prod_zero
        · exact absurd h_fac (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k₀))
        · rcases mul_eq_zero.mp h_prod_zero with h_prod0 | hH₂_0
          · rw [Finset.prod_eq_zero_iff] at h_prod0
            obtain ⟨w, hws, hw0⟩ := h_prod0
            have h_aw : a = w := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hw0)
            exact absurd (h_aw ▸ hws) has
          · exact hH₂_0
      obtain ⟨R₃, _, hR₃_eq⟩ :=
        iteratedDeriv_mul_pow_sub_of_analytic (k := k₀) (t := 0) (z₀ := a)
          (fun z => hH₂_diff.analyticAt z) (fun z => by simpa using hH₂_eq z)
      have hH₁_at_a := hR₃_eq a
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        sub_self, zero_mul, add_zero, hH₂_a, mul_zero] at hH₁_at_a
      exact hk₀_ne hH₁_at_a
    obtain ⟨H₂, hH₂_diff, hH₂_eq⟩ := exists_pow_mul_of_iteratedDeriv_eq_zero hH₁_diff a M hH₁_van
    refine ⟨H₂, hH₂_diff, fun z => ?_⟩
    rw [hH₁_eq z, hH₂_eq z, Finset.prod_insert has]
    ring

private lemma schwarz_multi {F : ℂ → ℂ} (hF : Differentiable ℂ F) {S : Finset ℂ}
    {k₀ : ℕ} (h_van : ∀ w ∈ S, ∀ k < k₀, iteratedDeriv k F w = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ S) {R M_R : ℝ} (hR_pos : 0 < R)
    (hS_bound : ∀ w ∈ S, ‖w‖ ≤ R / 2) (hF_bound : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ M_R) :
    ‖iteratedDeriv k₀ F z₀‖ * (R / 2) ^ (S.card * k₀) ≤
      (k₀.factorial : ℝ) * (∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R := by
  classical
  obtain ⟨H, hH_diff, hH_eq⟩ := exists_prod_pow_mul_of_iteratedDeriv_eq_zero hF k₀ S h_van
  have hF_fac : ∀ z : ℂ,
      F z = (z - z₀) ^ k₀ * ((∏ w ∈ S.erase z₀, (z - w) ^ k₀) * H z) := by
    intro z
    rw [hH_eq z, ← Finset.mul_prod_erase S (fun w => (z - w) ^ k₀) hz₀]
    ring
  have h_an : ∀ z : ℂ, AnalyticAt ℂ (fun z => (∏ w ∈ S.erase z₀, (z - w) ^ k₀) * H z) z := by
    intro z
    refine AnalyticAt.mul ?_ (hH_diff.analyticAt z)
    exact Finset.analyticAt_fun_prod (S.erase z₀) fun w _ =>
      ((analyticAt_id.sub analyticAt_const).pow k₀)
  obtain ⟨R₂, _, hR₂_eq⟩ :=
    iteratedDeriv_mul_pow_sub_of_analytic (k := k₀) (t := 0) (z₀ := z₀) h_an
      (fun z => by simpa using hF_fac z)
  have h_deriv_z₀ := hR₂_eq z₀
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one,
    sub_self, zero_mul, add_zero] at h_deriv_z₀
  have h_norm_H : ‖H z₀‖ * (R / 2) ^ (S.card * k₀) ≤ M_R := by
    have h_max : ‖H z₀‖ ≤ M_R / (R / 2) ^ (S.card * k₀) := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le
        (U := Metric.ball (0 : ℂ) R) Metric.isBounded_ball
        hH_diff.diffContOnCl ?_ ?_
      · rw [frontier_ball (0 : ℂ) hR_pos.ne']
        intro z hz
        rw [Metric.mem_sphere, dist_zero_right] at hz
        have h_prod_ge : (R / 2) ^ (S.card * k₀) ≤ ‖∏ w ∈ S, (z - w) ^ k₀‖ := by
          rw [norm_prod]
          have h_each : ∀ w ∈ S, (R / 2) ^ k₀ ≤ ‖(z - w) ^ k₀‖ := by
            intro w hw
            rw [norm_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ k₀
            have h1 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
            linarith [hS_bound w hw]
          calc (R / 2) ^ (S.card * k₀)
            _ = ∏ _w ∈ S, (R / 2) ^ k₀ := by
                rw [Finset.prod_const, ← pow_mul, mul_comm]
            _ ≤ ∏ w ∈ S, ‖(z - w) ^ k₀‖ := by
                gcongr with w hw
                exact h_each w hw
        have h_prod_pos : 0 < ‖∏ w ∈ S, (z - w) ^ k₀‖ :=
          lt_of_lt_of_le (by positivity) h_prod_ge
        have hHz : ‖H z‖ = ‖F z‖ / ‖∏ w ∈ S, (z - w) ^ k₀‖ := by
          rw [hH_eq z, norm_mul, mul_div_cancel_left₀ _ h_prod_pos.ne']
        rw [hHz]
        have hFz : ‖F z‖ ≤ M_R := hF_bound z hz
        have hM_nonneg : 0 ≤ M_R := (norm_nonneg (F z)).trans hFz
        exact div_le_div₀ hM_nonneg hFz (by positivity) h_prod_ge
      · rw [closure_ball (0 : ℂ) hR_pos.ne', Metric.mem_closedBall, dist_zero_right]
        linarith [hS_bound z₀ hz₀]
    rwa [le_div_iff₀ (by positivity)] at h_max
  calc ‖iteratedDeriv k₀ F z₀‖ * (R / 2) ^ (S.card * k₀)
    _ = ((k₀.factorial : ℝ) * (∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * ‖H z₀‖) *
          (R / 2) ^ (S.card * k₀) := by
        rw [h_deriv_z₀, norm_mul, norm_mul, Complex.norm_natCast, norm_prod]
        simp_rw [norm_pow]
        ring
    _ = (k₀.factorial : ℝ) * (∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) *
          (‖H z₀‖ * (R / 2) ^ (S.card * k₀)) := by ring
    _ ≤ (k₀.factorial : ℝ) * (∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R := by
        gcongr

end MultiPointSchwarz

section ODEDifferentiation

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def polyHouse {m : ℕ} (P : MvPolynomial (Fin m) K) : ℝ :=
  ∑ c ∈ P.support, house (P.coeff c)

private lemma polyHouse_nonneg {m : ℕ} (P : MvPolynomial (Fin m) K) : 0 ≤ polyHouse P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private lemma polyHouse_add_le {m : ℕ} (P R : MvPolynomial (Fin m) K) :
    polyHouse (P + R) ≤ polyHouse P + polyHouse R := by
  classical
  dsimp [polyHouse]
  have h1 : ∑ c ∈ (P + R).support, house ((P + R).coeff c) ≤
      ∑ c ∈ P.support ∪ R.support, house (P.coeff c + R.coeff c) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg MvPolynomial.support_add
      (fun _ _ _ => house_nonneg _)).trans_eq ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  have h2 : ∑ c ∈ P.support ∪ R.support, house (P.coeff c + R.coeff c) ≤
      ∑ c ∈ P.support ∪ R.support, (house (P.coeff c) + house (R.coeff c)) :=
    Finset.sum_le_sum fun c _ => house_add_le _ _
  have h3 : ∑ c ∈ P.support ∪ R.support, (house (P.coeff c) + house (R.coeff c)) =
      (∑ c ∈ P.support ∪ R.support, house (P.coeff c)) +
      (∑ c ∈ P.support ∪ R.support, house (R.coeff c)) := Finset.sum_add_distrib
  have h4 : ∑ c ∈ P.support ∪ R.support, house (P.coeff c) = ∑ c ∈ P.support, house (P.coeff c) :=
    (Finset.sum_subset Finset.subset_union_left fun c _ hc => by
      simp [MvPolynomial.notMem_support_iff.mp hc, house]).symm
  have h5 : ∑ c ∈ P.support ∪ R.support, house (R.coeff c) = ∑ c ∈ R.support, house (R.coeff c) :=
    (Finset.sum_subset Finset.subset_union_right fun c _ hc => by
      simp [MvPolynomial.notMem_support_iff.mp hc, house]).symm
  exact h1.trans (h2.trans_eq (by rw [h3, h4, h5]))

private lemma polyHouse_sum_le {m : ℕ} {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin m) K) :
    polyHouse (∑ i ∈ s, P i) ≤ ∑ i ∈ s, polyHouse (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyHouse]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    refine (polyHouse_add_le _ _).trans ?_
    gcongr

private lemma polyHouse_monomial {m : ℕ} (c : Fin m →₀ ℕ) (α : K) :
    polyHouse (MvPolynomial.monomial c α) = house α := by
  classical
  dsimp [polyHouse]
  by_cases h : α = 0
  · subst h; simp [house]
  · simp [MvPolynomial.support_monomial, h]

private lemma polyHouse_mul_le {m : ℕ} (P R : MvPolynomial (Fin m) K) :
    polyHouse (P * R) ≤ polyHouse P * polyHouse R := by
  classical
  have h_eq : P * R = ∑ a ∈ P.support, ∑ b ∈ R.support,
      MvPolynomial.monomial (a + b) (P.coeff a * R.coeff b) := by
    conv_lhs => rw [P.as_sum, R.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.monomial_mul_monomial]
  rw [h_eq]
  calc polyHouse (∑ a ∈ P.support, ∑ b ∈ R.support,
        MvPolynomial.monomial (a + b) (P.coeff a * R.coeff b))
    _ ≤ ∑ a ∈ P.support, polyHouse (∑ b ∈ R.support,
        MvPolynomial.monomial (a + b) (P.coeff a * R.coeff b)) := polyHouse_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ R.support,
        polyHouse (MvPolynomial.monomial (a + b) (P.coeff a * R.coeff b)) :=
        Finset.sum_le_sum fun a _ => polyHouse_sum_le _ _
    _ = ∑ a ∈ P.support, ∑ b ∈ R.support, house (P.coeff a * R.coeff b) := by
        simp_rw [polyHouse_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ R.support, house (P.coeff a) * house (R.coeff b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => house_mul_le _ _
    _ = polyHouse P * polyHouse R := by
        dsimp [polyHouse]
        rw [Finset.sum_mul_sum]

private noncomputable def odeDeriv {m : ℕ} (Q : Fin m → MvPolynomial (Fin m) K) :
    MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K where
  toFun P := ∑ i : Fin m, MvPolynomial.pderiv i P * Q i
  map_add' P R := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    dsimp
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      smul_eq_mul, ← Algebra.smul_def, smul_mul_assoc]

omit [NumberField K] in
private lemma differentiable_eval₂ {m : ℕ} (σ : K →+* ℂ) (f : Fin m → ℂ → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (P : MvPolynomial (Fin m) K) :
    Differentiable ℂ (fun z => MvPolynomial.eval₂ σ (fun i => f i z) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [MvPolynomial.eval₂_C]
  | add P R hP hR =>
    simp only [MvPolynomial.eval₂_add]
    exact hP.add hR
  | mul_X P i hP =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hP.mul (hf i)

omit [NumberField K] in
private lemma deriv_eval₂_eq {m : ℕ} (σ : K →+* ℂ) (Q : Fin m → MvPolynomial (Fin m) K)
    (f : Fin m → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (hODE : ∀ i z, deriv (f i) z = MvPolynomial.eval₂ σ (fun j => f j z) (Q i))
    (P : MvPolynomial (Fin m) K) (z : ℂ) :
    deriv (fun w => MvPolynomial.eval₂ σ (fun i => f i w) P) z =
      MvPolynomial.eval₂ σ (fun i => f i z) (odeDeriv Q P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [odeDeriv, MvPolynomial.eval₂_C]
  | add P R hP hR =>
    have hP_diff := differentiable_eval₂ σ f hf P z
    have hR_diff := differentiable_eval₂ σ f hf R z
    simp only [MvPolynomial.eval₂_add, map_add]
    have h_fn : (fun w => MvPolynomial.eval₂ σ (fun i => f i w) P +
        MvPolynomial.eval₂ σ (fun i => f i w) R) =
        (fun w => MvPolynomial.eval₂ σ (fun i => f i w) P) +
        (fun w => MvPolynomial.eval₂ σ (fun i => f i w) R) := rfl
    rw [h_fn, deriv_add hP_diff hR_diff, hP, hR]
  | mul_X P i hP =>
    have hP_diff := differentiable_eval₂ σ f hf P z
    have hfi_diff := hf i z
    have h_lhs : deriv (fun w => MvPolynomial.eval₂ σ (fun j => f j w) (P * MvPolynomial.X i)) z =
        MvPolynomial.eval₂ σ (fun j => f j z) (odeDeriv Q P) * f i z +
        MvPolynomial.eval₂ σ (fun j => f j z) P *
          MvPolynomial.eval₂ σ (fun j => f j z) (Q i) := by
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      rw [show (fun w => MvPolynomial.eval₂ σ (fun j => f j w) P * f i w) =
          (fun w => MvPolynomial.eval₂ σ (fun j => f j w) P) * f i from rfl]
      rw [deriv_mul hP_diff hfi_diff, hP, hODE i z]
    have h_rhs : odeDeriv Q (P * MvPolynomial.X i) =
        odeDeriv Q P * MvPolynomial.X i + P * Q i := by
      dsimp [odeDeriv]
      have h_term : ∀ j : Fin m,
          MvPolynomial.pderiv j (P * MvPolynomial.X i) * Q j =
          (MvPolynomial.pderiv j P * Q j) * MvPolynomial.X i +
            (if i = j then P * Q i else 0) := by
        intro j
        rw [Derivation.leibniz, MvPolynomial.pderiv_X]
        by_cases hij : i = j
        · subst hij
          simp only [Pi.single_eq_same, ↓reduceIte, smul_eq_mul, mul_one, add_mul]
          ring
        · simp only [Pi.single_apply, hij, ↓reduceIte, smul_eq_mul, mul_zero, zero_add, add_zero]
          ring
      simp_rw [h_term, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp [Finset.sum_ite_eq]
    rw [h_lhs, h_rhs, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X]

omit [NumberField K] in
private lemma iteratedDeriv_eval₂_eq {m : ℕ} (σ : K →+* ℂ) (Q : Fin m → MvPolynomial (Fin m) K)
    (f : Fin m → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (hODE : ∀ i z, deriv (f i) z = MvPolynomial.eval₂ σ (fun j => f j z) (Q i))
    (k : ℕ) (P : MvPolynomial (Fin m) K) (z : ℂ) :
    iteratedDeriv k (fun w => MvPolynomial.eval₂ σ (fun i => f i w) P) z =
      MvPolynomial.eval₂ σ (fun i => f i z) ((odeDeriv Q)^[k] P) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have h_fun : iteratedDeriv k (fun w => MvPolynomial.eval₂ σ (fun i => f i w) P) =
        fun w => MvPolynomial.eval₂ σ (fun i => f i w) ((odeDeriv Q)^[k] P) := by
      ext w; exact ih w
    rw [h_fun]
    exact deriv_eval₂_eq σ Q f hf hODE ((odeDeriv Q)^[k] P) z

omit [NumberField K] in
private lemma totalDegree_pderiv_le {m : ℕ} (i : Fin m) (P : MvPolynomial (Fin m) K) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree_eq, Finset.sup_le_iff]
  intro c hc
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hc
  have h_supp : c + Finsupp.single i 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply hc
    simp [h0]
  calc c.toMultiset.card
    _ ≤ (c + Finsupp.single i 1).toMultiset.card := by
        simp [Finsupp.toMultiset_add]
    _ = (c + Finsupp.single i 1).sum (fun _ e => e) := by
        rw [Finsupp.card_toMultiset]
        rfl
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree h_supp

omit [NumberField K] in
private lemma totalDegree_odeDeriv_le {m : ℕ} (Q : Fin m → MvPolynomial (Fin m) K)
    (P : MvPolynomial (Fin m) K) :
    (odeDeriv Q P).totalDegree ≤ P.totalDegree + Finset.univ.sup (fun i => (Q i).totalDegree) := by
  dsimp [odeDeriv]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  exact add_le_add (totalDegree_pderiv_le i P)
    (Finset.le_sup (f := fun i => (Q i).totalDegree) (Finset.mem_univ i))

omit [NumberField K] in
private lemma totalDegree_iterated_odeDeriv_le {m : ℕ} (Q : Fin m → MvPolynomial (Fin m) K)
    (k : ℕ) (P : MvPolynomial (Fin m) K) :
    ((odeDeriv Q)^[k] P).totalDegree ≤
      P.totalDegree + k * Finset.univ.sup (fun i => (Q i).totalDegree) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (totalDegree_odeDeriv_le Q _).trans ?_
    calc ((odeDeriv Q)^[k] P).totalDegree + Finset.univ.sup (fun i => (Q i).totalDegree)
      _ ≤ (P.totalDegree + k * Finset.univ.sup (fun i => (Q i).totalDegree)) +
            Finset.univ.sup (fun i => (Q i).totalDegree) := add_le_add ih le_rfl
      _ = P.totalDegree + (k + 1) * Finset.univ.sup (fun i => (Q i).totalDegree) := by ring

private lemma house_natCast (n : ℕ) : house (n : K) = (n : ℝ) := by
  simpa using house_intCast (K := K) (n : ℤ)

private lemma polyHouse_pderiv_le {m : ℕ} (i : Fin m) (P : MvPolynomial (Fin m) K) :
    polyHouse (MvPolynomial.pderiv i P) ≤ (P.totalDegree : ℝ) * polyHouse P := by
  classical
  dsimp [polyHouse]
  have h_term : ∀ c ∈ (MvPolynomial.pderiv i P).support,
      house ((MvPolynomial.pderiv i P).coeff c) ≤
        (P.totalDegree : ℝ) * house (P.coeff (c + Finsupp.single i 1)) := by
    intro c hc
    rw [MvPolynomial.coeff_pderiv]
    refine (house_mul_le _ _).trans ?_
    have h_supp : c + Finsupp.single i 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, h0, zero_mul] at hc
      exact hc rfl
    have h_deg : c i + 1 ≤ P.totalDegree := by
      have h1 := MvPolynomial.le_totalDegree h_supp
      have h2 : c i + 1 = (c + Finsupp.single i (1 : ℕ)) i := by simp
      rw [h2]
      refine le_trans ?_ h1
      change (c + Finsupp.single i (1 : ℕ)) i ≤
        ∑ x ∈ (c + Finsupp.single i (1 : ℕ)).support, (c + Finsupp.single i (1 : ℕ)) x
      refine Finset.single_le_sum (fun _ _ => Nat.zero_le _) ?_
      rw [Finsupp.mem_support_iff]
      simp
    have h_house_nat : house ((c i + 1 : ℕ) : K) = ((c i + 1 : ℕ) : ℝ) := house_natCast (c i + 1)
    have h_cast : ((c i : K) + 1) = ((c i + 1 : ℕ) : K) := by push_cast; rfl
    rw [h_cast, h_house_nat, mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h_deg) (house_nonneg _)
  calc ∑ c ∈ (MvPolynomial.pderiv i P).support, house ((MvPolynomial.pderiv i P).coeff c)
    _ ≤ ∑ c ∈ (MvPolynomial.pderiv i P).support,
          (P.totalDegree : ℝ) * house (P.coeff (c + Finsupp.single i 1)) :=
        Finset.sum_le_sum h_term
    _ = (P.totalDegree : ℝ) * ∑ c ∈ (MvPolynomial.pderiv i P).support,
          house (P.coeff (c + Finsupp.single i 1)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (P.totalDegree : ℝ) * ∑ d ∈ P.support, house (P.coeff d) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h_inj : Set.InjOn (fun c : Fin m →₀ ℕ => c + Finsupp.single i 1)
            (MvPolynomial.pderiv i P).support := fun _ _ _ _ h => add_right_cancel h
        rw [← Finset.sum_image (f := fun d => house (P.coeff d)) h_inj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => house_nonneg _)
        intro d hd
        rw [Finset.mem_image] at hd
        obtain ⟨c, hc, rfl⟩ := hd
        rw [MvPolynomial.mem_support_iff]
        intro h0
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, h0, zero_mul] at hc
        exact hc rfl

private lemma polyHouse_odeDeriv_le {m : ℕ} (Q : Fin m → MvPolynomial (Fin m) K)
    (P : MvPolynomial (Fin m) K) :
    polyHouse (odeDeriv Q P) ≤
      (P.totalDegree : ℝ) * (∑ i : Fin m, polyHouse (Q i)) * polyHouse P := by
  dsimp [odeDeriv]
  refine (polyHouse_sum_le _ _).trans ?_
  calc ∑ i : Fin m, polyHouse (MvPolynomial.pderiv i P * Q i)
    _ ≤ ∑ i : Fin m, polyHouse (MvPolynomial.pderiv i P) * polyHouse (Q i) :=
        Finset.sum_le_sum fun i _ => polyHouse_mul_le _ _
    _ ≤ ∑ i : Fin m, (P.totalDegree : ℝ) * polyHouse P * polyHouse (Q i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (polyHouse_pderiv_le i P) (polyHouse_nonneg _)
    _ = (P.totalDegree : ℝ) * (∑ i : Fin m, polyHouse (Q i)) * polyHouse P := by
        rw [← Finset.mul_sum]; ring

private lemma polyHouse_iterated_odeDeriv_le {m : ℕ} (Q : Fin m → MvPolynomial (Fin m) K)
    (k : ℕ) (P : MvPolynomial (Fin m) K) :
    polyHouse ((odeDeriv Q)^[k] P) ≤
      (((P.totalDegree + k * Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) *
        (∑ i : Fin m, polyHouse (Q i))) ^ k * polyHouse P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (polyHouse_odeDeriv_le Q _).trans ?_
    have h_deg : (((odeDeriv Q)^[k] P).totalDegree : ℝ) ≤
        ((P.totalDegree + (k + 1) * Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) := by
      exact_mod_cast (totalDegree_iterated_odeDeriv_le Q k P).trans
        (add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.le_succ k)))
    have hH_nonneg : 0 ≤ ∑ i : Fin m, polyHouse (Q i) :=
      Finset.sum_nonneg fun i _ => polyHouse_nonneg _
    have hC_nonneg : 0 ≤ ((P.totalDegree + (k + 1) *
        Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) *
        (∑ i : Fin m, polyHouse (Q i)) :=
      mul_nonneg (Nat.cast_nonneg _) hH_nonneg
    calc (((odeDeriv Q)^[k] P).totalDegree : ℝ) * (∑ i : Fin m, polyHouse (Q i)) *
          polyHouse ((odeDeriv Q)^[k] P)
      _ ≤ (((P.totalDegree + (k + 1) *
            Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) *
            (∑ i : Fin m, polyHouse (Q i))) *
          ((((P.totalDegree + k * Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) *
            (∑ i : Fin m, polyHouse (Q i))) ^ k * polyHouse P) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_deg hH_nonneg) ih
            (polyHouse_nonneg _) hC_nonneg
      _ ≤ (((P.totalDegree + (k + 1) *
            Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) *
            (∑ i : Fin m, polyHouse (Q i))) *
          ((((P.totalDegree + (k + 1) *
            Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) *
            (∑ i : Fin m, polyHouse (Q i))) ^ k * polyHouse P) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (polyHouse_nonneg _))
            hC_nonneg
          gcongr
          exact Nat.le_succ k
      _ = (((P.totalDegree + (k + 1) *
            Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) *
            (∑ i : Fin m, polyHouse (Q i))) ^ (k + 1) * polyHouse P := by
          rw [pow_succ']; ring

private lemma exists_int_denom_clear (T : Finset K) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ x ∈ T, ∃ y : 𝓞 K, (y : K) = (d : K) * x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, one_ne_zero, fun _ hx => by simp at hx⟩
  | @insert a T ha ih =>
    obtain ⟨d₁, hd₁, hT⟩ := ih
    obtain ⟨n, d₂, hd₂, hnd₂⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
    have hd₂_ne : d₂ ≠ 0 := nonZeroDivisors.ne_zero hd₂
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂_ne, fun x hx => ?_⟩
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxT
    · refine ⟨d₁ * n, ?_⟩
      have hd₂_K : (d₂ : K) ≠ 0 := by
        intro h0
        apply hd₂_ne
        exact RingOfIntegers.coe_eq_zero_iff.mp h0
      rw [← hnd₂]
      push_cast
      field_simp [hd₂_K]
    · obtain ⟨y, hy⟩ := hT x hxT
      refine ⟨d₂ * y, ?_⟩
      calc ((d₂ * y : 𝓞 K) : K) = (d₂ : K) * (y : K) := by push_cast; rfl
        _ = (d₂ : K) * ((d₁ : K) * x) := by rw [hy]
        _ = ((d₁ * d₂ : 𝓞 K) : K) * x := by push_cast; ring

end ODEDifferentiation

section MainTheorem

open NumberField

private lemma house_finset_prod_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    (s : Finset ι) (g : ι → K) :
    house (∏ i ∈ s, g i) ≤ ∏ i ∈ s, house (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

private lemma house_eval₂_le {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (P : MvPolynomial (Fin m) K) (y : Fin m → K) {Y : ℝ} (hY1 : 1 ≤ Y)
    (hy : ∀ i, house (y i) ≤ Y) :
    house (MvPolynomial.eval₂ (RingHom.id K) y P) ≤ polyHouse P * Y ^ P.totalDegree := by
  classical
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY1
  conv_lhs => rw [P.as_sum, MvPolynomial.eval₂_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ c ∈ P.support, house (MvPolynomial.eval₂ (RingHom.id K) y
        (MvPolynomial.monomial c (P.coeff c)))
    _ ≤ ∑ c ∈ P.support, house (P.coeff c) * Y ^ P.totalDegree := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [MvPolynomial.eval₂_monomial, RingHom.id_apply]
        refine (house_mul_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
        rw [Finsupp.prod]
        calc house (∏ i ∈ c.support, y i ^ c i)
          _ ≤ ∏ i ∈ c.support, house (y i ^ c i) := house_finset_prod_le _ _
          _ = ∏ i ∈ c.support, house (y i) ^ c i := by
              refine Finset.prod_congr rfl fun i _ => house_pow _ _
          _ ≤ ∏ i ∈ c.support, Y ^ c i := by
              gcongr
              · exact fun _ _ => pow_nonneg (house_nonneg _) _
              · exact house_nonneg _
              · exact hy _
          _ = Y ^ (∑ i ∈ c.support, c i) := by
              rw [← Finset.prod_pow_eq_pow_sum]
          _ ≤ Y ^ P.totalDegree := by
              refine pow_le_pow_right₀ hY1 ?_
              exact MvPolynomial.le_totalDegree hc
    _ = polyHouse P * Y ^ P.totalDegree := by
        rw [← Finset.sum_mul]
        rfl

private lemma eval₂_clear_denom_mem_ringOfIntegers {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (d_val : 𝓞 K) (y : Fin m → K) (hy : ∀ i, ∃ yi : 𝓞 K, (yi : K) = (d_val : K) * y i)
    (P : MvPolynomial (Fin m) K) (hP : ∀ c, ∃ ac : 𝓞 K, (ac : K) = P.coeff c)
    {N : ℕ} (hN : P.totalDegree ≤ N) :
    ∃ z : 𝓞 K, (z : K) = (d_val : K) ^ N * MvPolynomial.eval₂ (RingHom.id K) y P := by
  classical
  choose yi hyi using hy
  choose ac hac using hP
  have h_term : ∀ c ∈ P.support, ∃ zc : 𝓞 K,
      (zc : K) = (d_val : K) ^ N *
        MvPolynomial.eval₂ (RingHom.id K) y (MvPolynomial.monomial c (P.coeff c)) := by
    intro c hc
    have hc_deg : c.sum (fun _ e => e) ≤ N := (MvPolynomial.le_totalDegree hc).trans hN
    refine ⟨ac c * d_val ^ (N - c.sum (fun _ e => e)) * ∏ i ∈ c.support, yi i ^ c i, ?_⟩
    rw [MvPolynomial.eval₂_monomial, RingHom.id_apply, Finsupp.prod]
    have h_prod_yi : (∏ i ∈ c.support, ((yi i : K) ^ c i)) =
        (d_val : K) ^ (c.sum (fun _ e => e)) * ∏ i ∈ c.support, y i ^ c i := by
      calc ∏ i ∈ c.support, ((yi i : K) ^ c i)
        _ = ∏ i ∈ c.support, (((d_val : K) * y i) ^ c i) := by
            refine Finset.prod_congr rfl fun i _ => by rw [hyi i]
        _ = ∏ i ∈ c.support, ((d_val : K) ^ c i * y i ^ c i) := by
            refine Finset.prod_congr rfl fun i _ => mul_pow _ _ _
        _ = (∏ i ∈ c.support, (d_val : K) ^ c i) * ∏ i ∈ c.support, y i ^ c i :=
            Finset.prod_mul_distrib
        _ = (d_val : K) ^ (c.sum (fun _ e => e)) * ∏ i ∈ c.support, y i ^ c i := by
            rw [Finset.prod_pow_eq_pow_sum]; rfl
    calc ((ac c * d_val ^ (N - c.sum (fun _ e => e)) *
            ∏ i ∈ c.support, yi i ^ c i : 𝓞 K) : K)
      _ = (ac c : K) * (d_val : K) ^ (N - c.sum (fun _ e => e)) *
            ∏ i ∈ c.support, (yi i : K) ^ c i := by push_cast; rfl
      _ = P.coeff c * (d_val : K) ^ (N - c.sum (fun _ e => e)) *
            ((d_val : K) ^ (c.sum (fun _ e => e)) * ∏ i ∈ c.support, y i ^ c i) := by
          rw [hac c, h_prod_yi]
      _ = ((d_val : K) ^ (N - c.sum (fun _ e => e)) * (d_val : K) ^ (c.sum (fun _ e => e))) *
            (P.coeff c * ∏ i ∈ c.support, y i ^ c i) := by ring
      _ = (d_val : K) ^ N * (P.coeff c * ∏ i ∈ c.support, y i ^ c i) := by
          rw [← pow_add, Nat.sub_add_cancel hc_deg]
  choose zc hzc using h_term
  refine ⟨∑ c ∈ P.support.attach, zc c.1 c.2, ?_⟩
  push_cast
  conv_rhs => rw [P.as_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  rw [← Finset.sum_attach P.support]
  exact Finset.sum_congr rfl fun c _ => hzc c.1 c.2

private lemma coeff_pderiv_mem_ringOfIntegers {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (i : Fin m) (P : MvPolynomial (Fin m) K) (hP : ∀ c, ∃ ac : 𝓞 K, (ac : K) = P.coeff c) :
    ∀ c, ∃ ac : 𝓞 K, (ac : K) = (MvPolynomial.pderiv i P).coeff c := by
  intro c
  obtain ⟨a, ha⟩ := hP (c + Finsupp.single i (1 : ℕ))
  refine ⟨a * ((c i + 1 : ℕ) : 𝓞 K), ?_⟩
  rw [MvPolynomial.coeff_pderiv]
  push_cast
  simp only [ha]

private lemma coeff_mul_mem_ringOfIntegers {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (P R : MvPolynomial (Fin m) K) (hP : ∀ c, ∃ ac : 𝓞 K, (ac : K) = P.coeff c)
    (hR : ∀ c, ∃ rc : 𝓞 K, (rc : K) = R.coeff c) :
    ∀ c, ∃ bc : 𝓞 K, (bc : K) = (P * R).coeff c := by
  classical
  intro c
  rw [MvPolynomial.coeff_mul]
  choose ap hap using hP
  choose ar har using hR
  refine ⟨∑ x ∈ Finset.antidiagonal c, ap x.1 * ar x.2, ?_⟩
  push_cast
  exact Finset.sum_congr rfl fun x _ => by simp only [hap, har]

private lemma odeDeriv_iterate_smul {K : Type*} [Field K] {m : ℕ}
    (Q : Fin m → MvPolynomial (Fin m) K) (a : K) (P : MvPolynomial (Fin m) K) (k : ℕ) :
    (odeDeriv Q)^[k] (a • P) = a • (odeDeriv Q)^[k] P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

private lemma coeff_odeDeriv_clear_denom {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (d_Q : 𝓞 K) (Q : Fin m → MvPolynomial (Fin m) K)
    (hQ : ∀ i c, ∃ qc : 𝓞 K, (qc : K) = (d_Q : K) * (Q i).coeff c)
    (P : MvPolynomial (Fin m) K) (hP : ∀ c, ∃ ac : 𝓞 K, (ac : K) = P.coeff c)
    (k : ℕ) :
    ∀ c, ∃ ac : 𝓞 K, (ac : K) = (d_Q : K) ^ k * ((odeDeriv Q)^[k] P).coeff c := by
  induction k generalizing P with
  | zero =>
    intro c
    simpa using hP c
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h_step : ∀ c, ∃ ac : 𝓞 K, (ac : K) = (d_Q : K) * (odeDeriv Q P).coeff c := by
      intro c
      dsimp [odeDeriv]
      rw [MvPolynomial.coeff_sum]
      have h_term : ∀ i : Fin m, ∃ ai : 𝓞 K,
          (ai : K) = (d_Q : K) * (MvPolynomial.pderiv i P * Q i).coeff c := by
        intro i
        have hQi : ∀ d, ∃ qd : 𝓞 K, (qd : K) = ((d_Q : K) • Q i).coeff d := by
          intro d
          obtain ⟨q, hq⟩ := hQ i d
          exact ⟨q, by rw [AddMonoidAlgebra.coeff_smul]; exact hq⟩
        obtain ⟨ai, hai⟩ := coeff_mul_mem_ringOfIntegers (MvPolynomial.pderiv i P)
          ((d_Q : K) • Q i) (coeff_pderiv_mem_ringOfIntegers i P hP) hQi c
        refine ⟨ai, ?_⟩
        rw [hai, Algebra.mul_smul_comm, AddMonoidAlgebra.coeff_smul]
        rfl
      choose ai hai using h_term
      refine ⟨∑ i : Fin m, ai i, ?_⟩
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hai i
    intro c
    have h_lin : ((odeDeriv Q)^[k] ((d_Q : K) • odeDeriv Q P)).coeff c =
        (d_Q : K) * ((odeDeriv Q)^[k] (odeDeriv Q P)).coeff c := by
      rw [odeDeriv_iterate_smul, AddMonoidAlgebra.coeff_smul]
      rfl
    obtain ⟨ac, hac⟩ := ih ((d_Q : K) • odeDeriv Q P) (fun d => by
      obtain ⟨a, ha⟩ := h_step d
      exact ⟨a, by rw [AddMonoidAlgebra.coeff_smul]; exact ha⟩) c
    refine ⟨ac, ?_⟩
    rw [hac, h_lin, pow_succ']
    ring

private lemma norm_algNorm_ge_one_of_ne_zero {K : Type*} [Field K] [NumberField K]
    (γ : 𝓞 K) (hγ : γ ≠ 0) :
    (1 : ℝ) ≤ ‖Algebra.norm ℚ (γ : K)‖ := by
  have hγ_K : (γ : K) ≠ 0 := fun h0 => hγ (RingOfIntegers.coe_eq_zero_iff.mp h0)
  have h_int : IsIntegral ℤ (Algebra.norm ℚ (γ : K)) :=
    Algebra.isIntegral_norm ℚ (RingOfIntegers.isIntegral_coe γ)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_int
  have hn_ne : n ≠ 0 := by
    intro h0
    subst h0
    simp only [Int.cast_zero, eq_intCast] at hn
    exact hγ_K (Algebra.norm_eq_zero_iff.mp hn.symm)
  rw [← hn, eq_intCast]
  change (1 : ℝ) ≤ (|(n : ℚ)| : ℝ)
  norm_cast
  exact Int.one_le_abs hn_ne

private lemma exists_min_iteratedDeriv_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_ne : ∃ z, F z ≠ 0) {S : Finset ℂ} (hS : S.Nonempty) :
    ∃ k₀ : ℕ, ∃ z₀ ∈ S, iteratedDeriv k₀ F z₀ ≠ 0 ∧
      ∀ w ∈ S, ∀ k < k₀, iteratedDeriv k F w = 0 := by
  classical
  obtain ⟨w₀, hw₀⟩ := hS
  have h_ex : ∃ k : ℕ, ∃ w ∈ S, iteratedDeriv k F w ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have h_w₀ : ∀ k : ℕ, iteratedDeriv k F w₀ = 0 := fun k => h_all k w₀ hw₀
    have h_an : AnalyticOnNhd ℂ F Set.univ :=
      Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
    have h_top : analyticOrderAt F w₀ = ⊤ := by
      by_contra h_ne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h_ne
      have h_le : ((n + 1 : ℕ) : ENat) ≤ analyticOrderAt F w₀ := by
        rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h_an w₀ (Set.mem_univ w₀))]
        exact fun i _ => h_w₀ i
      rw [← hn] at h_le
      norm_cast at h_le
      omega
    have h_ev : ∀ᶠ z in 𝓝 w₀, F z = 0 := analyticOrderAt_eq_top.mp h_top
    have h_eq := h_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ w₀) (h_ev.filter_mono nhdsWithin_le_nhds).frequently
    obtain ⟨z, hz⟩ := hF_ne
    exact hz (h_eq (Set.mem_univ z))
  let k₀ := Nat.find h_ex
  obtain ⟨z₀, hz₀, hk₀⟩ := Nat.find_spec h_ex
  refine ⟨k₀, z₀, hz₀, hk₀, fun w hw k hk => ?_⟩
  by_contra h_ne
  exact Nat.find_min h_ex hk ⟨w, hw, h_ne⟩

private lemma const_of_bounded_order_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (h_bound : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ (0 : ℝ))) :
    ∃ c : ℂ, f = fun _ => c := by
  refine ⟨f 0, funext fun z => ?_⟩
  refine hf.apply_eq_apply_of_bounded ?_ z 0
  refine isBounded_iff_forall_norm_le.mpr ⟨C * Real.exp C, ?_⟩
  rintro _ ⟨w, rfl⟩
  simpa using h_bound w

private lemma exists_large_nat_rpow_gt (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧ B < (M : ℝ) ^ δ := by
  refine ⟨Nat.ceil (B ^ (1 / δ)) + 1, Nat.le_add_left 1 _, ?_⟩
  have h1 : B ^ (1 / δ) < ((Nat.ceil (B ^ (1 / δ)) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (B ^ (1 / δ))]
  have h2 : (B ^ (1 / δ)) ^ δ < ((Nat.ceil (B ^ (1 / δ)) + 1 : ℕ) : ℝ) ^ δ :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hB.le _) h1 hδ
  rwa [← Real.rpow_mul hB.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at h2

private lemma odeDeriv_iterate_sum {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (Q : Fin m → MvPolynomial (Fin m) K) (s : Finset ι) (g : ι → MvPolynomial (Fin m) K)
    (k : ℕ) :
    (odeDeriv Q)^[k] (∑ i ∈ s, g i) = ∑ i ∈ s, (odeDeriv Q)^[k] (g i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [Function.iterate_succ_apply']

private lemma schneider_lang_contradiction {s d K₀ M k₀ : ℕ} {ρ₁ ρ₂ δ C_final : ℝ}
    (_hρ_pos : 0 < ρ₁ + ρ₂) (hδ_pos : 0 < δ) (hC_final_pos : 0 < C_final)
    (hM1 : 1 ≤ M) (hk₀_ge_M : M ≤ k₀) (_hK₀_pos : 0 < K₀)
    (h_diff_pos : δ < (s : ℝ) / (ρ₁ + ρ₂) - ((d : ℝ) + (d : ℝ) / (K₀ : ℝ)))
    (hM_gt : 2 ^ s * C_final < (M : ℝ) ^ δ)
    (h_final_ineq : ((k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂)) / 2) ^ (s * k₀) ≤
      (C_final / (2 ^ s)) ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ))) :
    False := by
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le hM1 hk₀_ge_M
  have h_lhs_rewrite : ((k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂)) / 2) ^ (s * k₀) =
      (k₀ : ℝ) ^ (((s : ℝ) / (ρ₁ + ρ₂)) * (k₀ : ℝ)) / (2 ^ s) ^ k₀ := by
    rw [div_pow, ← Real.rpow_natCast ((k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂))) (s * k₀),
      ← Real.rpow_mul (Nat.cast_nonneg _), pow_mul]
    congr 1
    congr 1
    push_cast
    ring
  rw [h_lhs_rewrite, div_le_iff₀ (by positivity)] at h_final_ineq
  have h_rpow_le : (k₀ : ℝ) ^ (((s : ℝ) / (ρ₁ + ρ₂)) * (k₀ : ℝ)) ≤
      (2 ^ s * C_final) ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
    calc (k₀ : ℝ) ^ (((s : ℝ) / (ρ₁ + ρ₂)) * (k₀ : ℝ))
      _ ≤ (C_final / 2 ^ s) ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) *
            (2 ^ s) ^ k₀ := h_final_ineq
      _ = C_final ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
          calc (C_final / 2 ^ s) ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) *
                (2 ^ s) ^ k₀
            _ = ((C_final / 2 ^ s) ^ k₀ * (2 ^ s) ^ k₀) *
                  (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by ring
            _ = ((C_final / 2 ^ s) * 2 ^ s) ^ k₀ *
                  (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by rw [← mul_pow]
            _ = C_final ^ k₀ *
                  (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
                rw [div_mul_cancel₀ _ (by positivity)]
      _ ≤ (2 ^ s * C_final) ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
          gcongr
          exact le_mul_of_one_le_left hC_final_pos.le
            (by exact_mod_cast Nat.one_le_pow s 2 (by norm_num))
  have h_k_pow : (k₀ : ℝ) ^ (δ * (k₀ : ℝ)) ≤ (2 ^ s * C_final) ^ k₀ := by
    have h_split : (k₀ : ℝ) ^ (((s : ℝ) / (ρ₁ + ρ₂)) * (k₀ : ℝ)) =
        (k₀ : ℝ) ^ ((((s : ℝ) / (ρ₁ + ρ₂)) - ((d : ℝ) + (d : ℝ) / (K₀ : ℝ))) * (k₀ : ℝ)) *
          (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
      rw [← Real.rpow_add (by exact_mod_cast hk₀_pos)]
      congr 1
      ring
    rw [h_split] at h_rpow_le
    have h_pos_f : 0 < (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hk₀_pos) _
    have h_le1 := le_of_mul_le_mul_right h_rpow_le h_pos_f
    refine le_trans ?_ h_le1
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk₀_ge_M.trans' hM1)
      (mul_le_mul_of_nonneg_right h_diff_pos.le (Nat.cast_nonneg _))
  have h_k_delta : (k₀ : ℝ) ^ δ ≤ 2 ^ s * C_final := by
    have h_1 : ((k₀ : ℝ) ^ (δ * (k₀ : ℝ))) ^ (1 / (k₀ : ℝ)) ≤
        ((2 ^ s * C_final) ^ k₀) ^ (1 / (k₀ : ℝ)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h_k_pow (by positivity)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_assoc,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hk₀_pos.ne'), mul_one] at h_1
    rw [← Real.rpow_natCast (2 ^ s * C_final) k₀, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hk₀_pos.ne'), Real.rpow_one] at h_1
    exact h_1
  have h_M_delta : (M : ℝ) ^ δ ≤ 2 ^ s * C_final :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hk₀_ge_M) hδ_pos.le).trans h_k_delta
  linarith

private lemma siegel_house_const (K : Type*) [Field K] [NumberField K] :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧
      ∀ {α β : Type} [Fintype α] [Fintype β] {p q : ℕ}
        (a : Matrix α β (𝓞 K)) (A : ℝ),
        0 < p → p < q → Fintype.card α = p → Fintype.card β = q → a ≠ 0 →
        (∀ k l, house (a k l : K) ≤ A) → 0 ≤ A →
        ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
          ∀ l, house (ξ l : K) ≤ c₁ * ((c₁ * q * A) ^ ((p : ℝ) / (q - p))) := by
  classical
  have h_a₀_ne : (fun (_ : Fin 1) (_ : Fin 3) => (1 : 𝓞 K)) ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 0) 0
    simp at this
  have h_a₀_bound : ∀ (k : Fin 1) (l : Fin 3), house (((1 : 𝓞 K) : K)) ≤ (1 : ℝ) := by
    intro _ _; simp [house]
  obtain ⟨ξ₀, hξ₀_ne, _, hξ₀_house⟩ := NumberField.house.exists_ne_zero_int_vec_house_le
    (a := fun (_ : Fin 1) (_ : Fin 3) => (1 : 𝓞 K)) (p := 1) (q := 3) (A := 1)
    (h0p := by norm_num) (hpq := by norm_num) (cardα := by simp) (cardβ := by simp)
    (ha := h_a₀_ne) (habs := h_a₀_bound)
  have h_ex_c : ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {α β : Type} [Fintype α] [Fintype β] {p q : ℕ}
        (a : Matrix α β (𝓞 K)) (A : ℝ),
        0 < p → p < q → Fintype.card α = p → Fintype.card β = q → a ≠ 0 →
        (∀ k l, house (a k l : K) ≤ A) →
        ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
          ∀ l, house (ξ l : K) ≤ c₀ * ((c₀ * q * A) ^ ((p : ℝ) / (q - p))) := by
    refine ⟨_, ?_, fun {α β} _ _ {p q} a A h0p hpq hcα hcβ ha hA =>
      NumberField.house.exists_ne_zero_int_vec_house_le
        (a := a) (p := p) (q := q) (A := A) (h0p := h0p) (hpq := hpq)
        (cardα := hcα) (cardβ := hcβ) (ha := ha) (habs := hA)⟩
    by_contra h_le
    push Not at h_le
    have h_ex : ∃ l₀ : Fin 3, ξ₀ l₀ ≠ 0 := by
      by_contra h_all; push Not at h_all; exact hξ₀_ne (funext h_all)
    obtain ⟨l₀, hl₀⟩ := h_ex
    have h1 : (1 : ℝ) ≤ house (ξ₀ l₀ : K) :=
      one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe (ξ₀ l₀))
        (fun h0 => hl₀ (RingOfIntegers.coe_eq_zero_iff.mp h0))
    have h2 := hξ₀_house l₀
    have h_exp : ((1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rw [h_exp] at h2
    rcases eq_or_lt_of_le h_le with h0 | hneg
    · rw [h0, zero_mul] at h2; linarith
    · have h_arg_neg : _ * ((3 : ℕ) : ℝ) * (1 : ℝ) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by norm_num)) (by norm_num)
      rw [Real.rpow_def_of_neg h_arg_neg] at h2
      have h_cos : Real.cos ((1 / 2 : ℝ) * Real.pi) = 0 := by
        rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
      simp only [h_cos, mul_zero] at h2
      linarith
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := h_ex_c
  refine ⟨max c₀ 1, le_max_right c₀ 1, fun {α β} _ _ {p q} a A h0p hpq hcα hcβ ha hA hA0 => ?_⟩
  obtain ⟨ξ, hξ_ne, hξ_mul, hξ_house⟩ := hc₀ a A h0p hpq hcα hcβ ha hA
  refine ⟨ξ, hξ_ne, hξ_mul, fun l => (hξ_house l).trans ?_⟩
  have h_exp_nn : 0 ≤ (p : ℝ) / ((q : ℝ) - (p : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (by exact_mod_cast hpq) |>.le)
  have h_nonneg : 0 ≤ c₀ * (q : ℝ) * A :=
    mul_nonneg (mul_nonneg hc₀_pos.le (Nat.cast_nonneg _)) hA0
  gcongr
  · exact le_max_left _ 1
  · exact le_max_left _ 1

set_option maxHeartbeats 400000 in
/-- **The Schneider-Lang Theorem** (entire functions, finite set bound):
Let `K` be a number field with an embedding `σ : K →+* ℂ`, and let `f : Fin m → ℂ → ℂ` (`m ≥ 2`)
be entire functions satisfying polynomial differential equations `f_i' = Q_i(f_0, ..., f_{m-1})`
over `K`. If `f_0, f_1` are algebraically independent over `ℂ` and have finite orders of growth
`≤ ρ₁` and `≤ ρ₂` (`ρ₁, ρ₂ ≥ 0`), then any finite set `S ⊆ ℂ` of points `w` where `f_i(w) ∈ K`
for all `i` satisfies `(S.card : ℝ) ≤ (ρ₁ + ρ₂) * (Module.finrank ℚ K : ℝ)`. -/
theorem schneider_lang {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {m : ℕ} (hm : 2 ≤ m) (Q : Fin m → MvPolynomial (Fin m) K)
    (f : Fin m → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (hODE : ∀ i z, deriv (f i) z = MvPolynomial.eval₂ σ (fun j => f j z) (Q i))
    (h_indep : AlgebraicIndependent ℂ (fun i : Fin 2 => f ⟨i, by omega⟩))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    {C₀ : ℝ}
    (h_bound₁ : ∀ z : ℂ, ‖f ⟨0, by omega⟩ z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ ρ₁))
    (h_bound₂ : ∀ z : ℂ, ‖f ⟨1, by omega⟩ z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ ρ₂))
    (S : Finset ℂ) (hS : ∀ w ∈ S, ∀ i : Fin m, ∃ y : K, σ y = f i w) :
    (S.card : ℝ) ≤ (ρ₁ + ρ₂) * (Module.finrank ℚ K : ℝ) := by
  classical
  have hρ_pos : 0 < ρ₁ + ρ₂ := by
    by_contra h_le
    have hρ_zero : ρ₁ + ρ₂ = 0 := le_antisymm (not_lt.mp h_le) (add_nonneg hρ₁ hρ₂)
    have hρ₁_zero : ρ₁ = 0 := le_antisymm (by linarith) hρ₁
    subst hρ₁_zero
    obtain ⟨c, hc⟩ := const_of_bounded_order_zero (hf ⟨0, by omega⟩) h_bound₁
    let P₀ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - MvPolynomial.C c
    have hP₀_ne : P₀ ≠ 0 := by
      intro h0
      have h_coeff := congr_arg (fun p : MvPolynomial (Fin 2) ℂ =>
        p.coeff (Finsupp.single 0 (1 : ℕ))) h0
      change (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c).coeff (Finsupp.single 0 (1 : ℕ)) =
        (0 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.single 0 (1 : ℕ)) at h_coeff
      rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
        AddMonoidAlgebra.coeff_zero] at h_coeff
      have h_ne : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ 0 := by simp
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, h_ne.symm] at h_coeff
    have h_aeval : MvPolynomial.aeval (fun i : Fin 2 => f ⟨i, by omega⟩) P₀ = 0 := by
      ext z
      simp [P₀, hc]
    exact hP₀_ne ((algebraicIndependent_iff.mp h_indep) P₀ h_aeval)
  by_contra h_gt
  push Not at h_gt
  set d : ℕ := Module.finrank ℚ K
  set s : ℕ := S.card
  have hd_pos : 0 < d := Module.finrank_pos
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
    have h_nonneg : 0 ≤ (ρ₁ + ρ₂) * (d : ℝ) := by positivity
    linarith [show (s : ℝ) = 0 by exact_mod_cast hs0]
  have hS_ne : S.Nonempty := Finset.card_pos.mp hs_pos
  set ε : ℝ := (s : ℝ) / (ρ₁ + ρ₂) - (d : ℝ)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    rw [sub_pos, lt_div_iff₀ hρ_pos]
    linarith
  set δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  set K₀ : ℕ := Nat.ceil ((d : ℝ) / δ) + 1
  have hK₀_pos : 1 ≤ K₀ := Nat.le_add_left 1 _
  have hK₀_bound : (d : ℝ) / (K₀ : ℝ) < δ := by
    have h1 : (d : ℝ) / δ < (K₀ : ℝ) := by
      dsimp [K₀]
      push_cast
      linarith [Nat.le_ceil ((d : ℝ) / δ)]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ_pos] at h1
    linarith
  have h_y : ∀ w : S, ∀ i : Fin m, ∃ y : K, σ y = f i w.1 := fun w i => hS w.1 w.2 i
  choose y hy using h_y
  let T_val : Finset K := Finset.univ.image (fun p : S × Fin m => y p.1 p.2)
  obtain ⟨d_val, hd_val_ne, hd_val_clear⟩ := exists_int_denom_clear T_val
  have hy_clear : ∀ w : S, ∀ i : Fin m, ∃ yi : 𝓞 K, (yi : K) = (d_val : K) * y w i := by
    intro w i
    exact hd_val_clear (y w i) (Finset.mem_image.mpr ⟨(w, i), Finset.mem_univ _, rfl⟩)
  let T_Q : Finset K := Finset.univ.biUnion fun i : Fin m =>
    (Q i).support.image fun c => (Q i).coeff c
  obtain ⟨d_Q, hd_Q_ne, hd_Q_clear⟩ := exists_int_denom_clear T_Q
  have hQ_clear : ∀ i c, ∃ qc : 𝓞 K, (qc : K) = (d_Q : K) * (Q i).coeff c := by
    intro i c
    by_cases hc : c ∈ (Q i).support
    · exact hd_Q_clear ((Q i).coeff c) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩)
    · rw [MvPolynomial.notMem_support_iff.mp hc, mul_zero]
      exact ⟨0, by simp⟩
  have h_prod_ne : (Finset.univ : Finset (S × Fin m)).Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hS_ne
    exact ⟨(⟨w₀, hw₀⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  set Y : ℝ := max (Finset.univ.sup' h_prod_ne (fun p : S × Fin m => house (y p.1 p.2))) 1
  have hY1 : 1 ≤ Y := le_max_right _ _
  have hY_bound : ∀ w : S, ∀ i : Fin m, house (y w i) ≤ Y := fun w i =>
    (Finset.le_sup' (fun p : S × Fin m => house (y p.1 p.2))
      (Finset.mem_univ (w, i))).trans (le_max_left _ _)
  set D : ℕ := Finset.univ.sup (fun i : Fin m => (Q i).totalDegree)
  set H : ℝ := max (∑ i : Fin m, polyHouse (Q i)) 1
  have hH1 : 1 ≤ H := le_max_right _ _
  have hH_bound : ∑ i : Fin m, polyHouse (Q i) ≤ H := le_max_left _ _
  have hd_val_K_ne : (d_val : K) ≠ 0 := fun h0 => hd_val_ne (RingOfIntegers.coe_eq_zero_iff.mp h0)
  have hd_Q_K_ne : (d_Q : K) ≠ 0 := fun h0 => hd_Q_ne (RingOfIntegers.coe_eq_zero_iff.mp h0)
  have hd_val_house1 : 1 ≤ house (d_val : K) :=
    one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe d_val) hd_val_K_ne
  have hd_Q_house1 : 1 ≤ house (d_Q : K) :=
    one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe d_Q) hd_Q_K_ne
  set C : ℝ := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have h_b₁ : ∀ z : ℂ, ‖f ⟨0, by omega⟩ z‖ ≤ C * Real.exp (C * ‖z‖ ^ ρ₁) := by
    intro z
    refine (h_bound₁ z).trans ?_
    have h_exp : Real.exp (C₀ * ‖z‖ ^ ρ₁) ≤ Real.exp (C * ‖z‖ ^ ρ₁) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact Real.rpow_nonneg (norm_nonneg z) ρ₁
    exact mul_le_mul (le_max_left _ _) h_exp (Real.exp_pos _).le hC_pos.le
  have h_b₂ : ∀ z : ℂ, ‖f ⟨1, by omega⟩ z‖ ≤ C * Real.exp (C * ‖z‖ ^ ρ₂) := by
    intro z
    refine (h_bound₂ z).trans ?_
    have h_exp : Real.exp (C₀ * ‖z‖ ^ ρ₂) ≤ Real.exp (C * ‖z‖ ^ ρ₂) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact Real.rpow_nonneg (norm_nonneg z) ρ₂
    exact mul_le_mul (le_max_left _ _) h_exp (Real.exp_pos _).le hC_pos.le
  have hS_univ_ne : (Finset.univ : Finset S).Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hS_ne
    exact ⟨⟨w₀, hw₀⟩, Finset.mem_univ _⟩
  set R_S : ℝ := 1 + 2 * Finset.univ.sup' hS_univ_ne (fun w : S => ‖(w : ℂ)‖)
  have hR_S1 : 1 ≤ R_S := by
    have h_sup_nn : 0 ≤ Finset.univ.sup' hS_univ_ne (fun w : S => ‖(w : ℂ)‖) := by
      obtain ⟨w₀, hw₀⟩ := hS_ne
      exact le_trans (norm_nonneg _) (Finset.le_sup' (fun w : S => ‖(w : ℂ)‖)
        (Finset.mem_univ ⟨w₀, hw₀⟩))
    linarith
  have hS_norm : ∀ w ∈ S, ‖w‖ ≤ R_S / 2 := by
    intro w hw
    have h1 : ‖w‖ ≤ Finset.univ.sup' hS_univ_ne (fun u : S => ‖(u : ℂ)‖) :=
      Finset.le_sup' (fun u : S => ‖(u : ℂ)‖) (Finset.mem_univ ⟨w, hw⟩)
    have h2 : Finset.univ.sup' hS_univ_ne (fun u : S => ‖(u : ℂ)‖) ≤ R_S / 2 := by
      dsimp [R_S]
      linarith
    exact le_trans h1 h2
  obtain ⟨c₁, hc₁1, h_siegel_const⟩ := siegel_house_const K
  have h_siegel_all :
      ∀ (M L₁ L₂ : ℕ), 1 ≤ M → s * M < L₁ * L₂ →
        ∀ (A_mat : Matrix (S × Fin M) (Fin L₁ × Fin L₂) (𝓞 K)), A_mat ≠ 0 →
        ∀ (A : ℝ), (∀ r l, house (A_mat r l : K) ≤ A) →
        ∃ ξ : Fin L₁ × Fin L₂ → 𝓞 K, ξ ≠ 0 ∧ Matrix.mulVec A_mat ξ = 0 ∧
          ∀ l, house (ξ l : K) ≤
            c₁ * ((c₁ * ((L₁ * L₂ : ℕ) : ℝ) * A) ^
              (((s * M : ℕ) : ℝ) / (((L₁ * L₂ : ℕ) : ℝ) - ((s * M : ℕ) : ℝ)))) := by
    intro M L₁ L₂ hM hpq A_mat hA0 A hA
    have hp_pos' : 0 < s * M := Nat.mul_pos hs_pos hM
    have hA_nn : 0 ≤ A := (house_nonneg _).trans (hA (⟨hS_ne.choose, hS_ne.choose_spec⟩, ⟨0, hM⟩)
      (⟨0, Nat.pos_of_mul_pos_right (lt_trans hp_pos' hpq)⟩,
        ⟨0, Nat.pos_of_mul_pos_left (lt_trans hp_pos' hpq)⟩))
    exact h_siegel_const A_mat A hp_pos' hpq (by simp [s]) (by simp) hA0 hA hA_nn
  -- M-independent constant for the final contradiction
  set C_deg : ℕ := 4 * (K₀ + 1) * s + D
  have hC_deg_pos : 1 ≤ C_deg := by
    dsimp [C_deg]
    have h1 : 1 ≤ 4 * (K₀ + 1) * s := by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos K₀)) hs_pos
    omega
  set C_A : ℝ := max (house (d_val : K) ^ C_deg * house (d_Q : K) *
    ((C_deg : ℝ) * H) * Y ^ C_deg) 1
  have hC_A1 : 1 ≤ C_A := le_max_right _ _
  set C_A' : ℝ := max (c₁ * (4 * ((K₀ : ℝ) + 1) * s) * 2 * C_A) 1
  have hC_A'1 : 1 ≤ C_A' := le_max_right _ _
  set C_exp : ℝ := 2 * (2 ^ ρ₁ + 2 ^ ρ₂) * ((K₀ : ℝ) + 1) * s
  set C_final : ℝ :=
    (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) *
    (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ (d - 1) *
    (max R_S 1 ^ s) *
    (4 * ((K₀ : ℝ) + 1) * s * c₁) ^ d *
    (2 ^ d) *
    (C_A' ^ ((d : ℝ) / (K₀ : ℝ))) *
    (C ^ (4 * (K₀ + 1) * s)) *
    Real.exp (C * C_exp) *
    (2 ^ s)
  have hC_final_pos : 0 < C_final := by positivity
  obtain ⟨M₀, hM₀_ge1, hM₀_gt⟩ := exists_large_nat_rpow_gt (2 ^ s * C_final) δ (by positivity) hδ_pos
  set M_R_S : ℕ := Nat.ceil (R_S ^ (ρ₁ + ρ₂)) + 1
  set M : ℕ := max M₀ M_R_S
  have hM1 : 1 ≤ M := le_trans hM₀_ge1 (le_max_left _ _)
  have hM_RS : R_S ≤ (M : ℝ) ^ (1 / (ρ₁ + ρ₂)) := by
    have h1 : R_S ^ (ρ₁ + ρ₂) ≤ (M : ℝ) := by
      have h_le : (M_R_S : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      refine le_trans ?_ h_le
      dsimp [M_R_S]
      push_cast
      linarith [Nat.le_ceil (R_S ^ (ρ₁ + ρ₂))]
    have h2 : (R_S ^ (ρ₁ + ρ₂)) ^ (1 / (ρ₁ + ρ₂)) ≤ (M : ℝ) ^ (1 / (ρ₁ + ρ₂)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 (by positivity)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hρ_pos.ne', Real.rpow_one] at h2
  -- Auxiliary polynomial construction at level M
  set p : ℕ := s * M
  set N_q : ℕ := (K₀ + 1) * s * M
  have hp_pos : 0 < p := Nat.mul_pos hs_pos hM1
  have hNq_ge1 : 1 ≤ N_q := by
    dsimp [N_q]
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos K₀) hs_pos) hM1
  set L₁ : ℕ := Nat.ceil ((N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)))
  set L₂ : ℕ := Nat.ceil ((N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)))
  have hL₁_pos : 1 ≤ L₁ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hNq_ge1) _)
  have hL₂_pos : 1 ≤ L₂ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hNq_ge1) _)
  set q : ℕ := L₁ * L₂
  have hq_ge : N_q ≤ q := by
    have h_real : (N_q : ℝ) ≤ (L₁ : ℝ) * (L₂ : ℝ) := by
      calc (N_q : ℝ)
        _ = (N_q : ℝ) ^ ((ρ₂ + ρ₁) / (ρ₁ + ρ₂)) := by
            rw [add_comm ρ₂ ρ₁, div_self hρ_pos.ne', Real.rpow_one]
        _ = (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂) + ρ₁ / (ρ₁ + ρ₂)) := by
            rw [add_div]
        _ = (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) * (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) :=
            Real.rpow_add (by exact_mod_cast hNq_ge1) _ _
        _ ≤ (L₁ : ℝ) * (L₂ : ℝ) :=
            mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _)
              (Real.rpow_nonneg (by positivity) _) (by positivity)
    exact_mod_cast h_real
  have hp_lt_q : p < q := by
    have h1 : p < (K₀ + 1) * p := by
      have : 1 < K₀ + 1 := by omega
      nlinarith
    exact lt_of_lt_of_le (by simpa [N_q, p, mul_assoc] using h1) hq_ge
  have hq_sub_p : K₀ * p ≤ q - p := by
    have h1 : (K₀ + 1) * p ≤ q := by simpa [N_q, p, mul_assoc] using hq_ge
    calc K₀ * p = K₀ * p + p - p := (Nat.add_sub_cancel (K₀ * p) p).symm
      _ = (K₀ + 1) * p - p := by dsimp [K₀]; ring_nf
      _ ≤ q - p := Nat.sub_le_sub_right h1 p
  have hNq_1_R : (1 : ℝ) ≤ (N_q : ℝ) := by exact_mod_cast hNq_ge1
  have hL₁_le : (L₁ : ℝ) ≤ 2 * (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) := by
    have h1 : (L₁ : ℝ) < (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) :=
      Real.one_le_rpow hNq_1_R (div_nonneg hρ₂ hρ_pos.le)
    linarith
  have hL₂_le : (L₂ : ℝ) ≤ 2 * (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) := by
    have h1 : (L₂ : ℝ) < (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 : (1 : ℝ) ≤ (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) :=
      Real.one_le_rpow hNq_1_R (div_nonneg hρ₁ hρ_pos.le)
    linarith
  have hq_le : (q : ℝ) ≤ 4 * (N_q : ℝ) := by
    calc (q : ℝ) = (L₁ : ℝ) * (L₂ : ℝ) := by dsimp [q]; push_cast; rfl
      _ ≤ (2 * (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂))) * (2 * (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂))) :=
          mul_le_mul hL₁_le hL₂_le (Nat.cast_nonneg _)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = 4 * ((N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) * (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂))) := by ring
      _ = 4 * (N_q : ℝ) := by
          rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hNq_1_R), ← add_div, add_comm ρ₂ ρ₁,
            div_self hρ_pos.ne', Real.rpow_one]
  have hL_sum_le : L₁ + L₂ ≤ 4 * (K₀ + 1) * s * M := by
    have h1 : (L₁ : ℝ) ≤ 2 * (N_q : ℝ) := by
      refine hL₁_le.trans ?_
      have h_le : (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) ≤ (N_q : ℝ) := by
        calc (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂))
          _ ≤ (N_q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
              hNq_1_R (div_le_one_of_le₀ (by linarith) hρ_pos.le)
          _ = (N_q : ℝ) := Real.rpow_one _
      linarith
    have h2 : (L₂ : ℝ) ≤ 2 * (N_q : ℝ) := by
      refine hL₂_le.trans ?_
      have h_le : (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) ≤ (N_q : ℝ) := by
        calc (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂))
          _ ≤ (N_q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
              hNq_1_R (div_le_one_of_le₀ (by linarith) hρ_pos.le)
          _ = (N_q : ℝ) := Real.rpow_one _
      linarith
    have h_real : ((L₁ + L₂ : ℕ) : ℝ) ≤ ((4 * (K₀ + 1) * s * M : ℕ) : ℝ) := by
      push_cast
      dsimp [N_q] at h1 h2
      push_cast at h1 h2
      linarith
    exact_mod_cast h_real
  -- Build the integer matrix a : Matrix (S × Fin M) (Fin L₁ × Fin L₂) (𝓞 K)
  set N_deg : ℕ := L₁ + L₂ + M * D
  have hN_deg_le : N_deg ≤ C_deg * M := by
    dsimp [N_deg, C_deg]
    calc L₁ + L₂ + M * D
      _ ≤ 4 * (K₀ + 1) * s * M + M * D := add_le_add hL_sum_le le_rfl
      _ = (4 * (K₀ + 1) * s + D) * M := by ring
  let monom_l : Fin L₁ × Fin L₂ → MvPolynomial (Fin m) K :=
    fun l => MvPolynomial.X ⟨0, by omega⟩ ^ l.1.1 * MvPolynomial.X ⟨1, by omega⟩ ^ l.2.1
  have h_monom_coeff : ∀ l c, ∃ ac : 𝓞 K, (ac : K) = (monom_l l).coeff c := by
    intro l c
    dsimp [monom_l]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have h_monom_deg : ∀ l, (monom_l l).totalDegree ≤ L₁ + L₂ := by
    intro l
    dsimp [monom_l]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add ?_ ?_
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
  have h_monom_house : ∀ l, polyHouse (monom_l l) ≤ 1 := by
    intro l
    dsimp [monom_l]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, polyHouse_monomial]
    rw [house, map_one, norm_one]
  have h_entry_int : ∀ (r : S × Fin M) (l : Fin L₁ × Fin L₂), ∃ a_rl : 𝓞 K,
      (a_rl : K) = (d_val : K) ^ N_deg * (d_Q : K) ^ M *
        MvPolynomial.eval₂ (RingHom.id K) (y r.1) ((odeDeriv Q)^[r.2.1] (monom_l l)) := by
    intro r l
    have h_deg : ((odeDeriv Q)^[r.2.1] (monom_l l)).totalDegree ≤ N_deg := by
      refine (totalDegree_iterated_odeDeriv_le Q r.2.1 (monom_l l)).trans ?_
      exact add_le_add (h_monom_deg l) (Nat.mul_le_mul_right D (Nat.le_of_lt r.2.isLt))
    have h_coeff : ∀ c, ∃ ac : 𝓞 K,
        (ac : K) = ((d_Q : K) ^ M • (odeDeriv Q)^[r.2.1] (monom_l l)).coeff c := by
      intro c
      obtain ⟨ac, hac⟩ := coeff_odeDeriv_clear_denom d_Q Q hQ_clear (monom_l l)
        (h_monom_coeff l) r.2.1 c
      refine ⟨d_Q ^ (M - r.2.1) * ac, ?_⟩
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      calc ((d_Q ^ (M - r.2.1) * ac : 𝓞 K) : K)
        _ = (d_Q : K) ^ (M - r.2.1) * (ac : K) := by push_cast; rfl
        _ = (d_Q : K) ^ (M - r.2.1) *
              ((d_Q : K) ^ r.2.1 * ((odeDeriv Q)^[r.2.1] (monom_l l)).coeff c) := by rw [hac]
        _ = (d_Q : K) ^ M * ((odeDeriv Q)^[r.2.1] (monom_l l)).coeff c := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt r.2.isLt)]
    have h_deg_smul : ((d_Q : K) ^ M • (odeDeriv Q)^[r.2.1] (monom_l l)).totalDegree ≤ N_deg := by
      exact (MvPolynomial.totalDegree_smul_le _ _).trans h_deg
    obtain ⟨z, hz⟩ := eval₂_clear_denom_mem_ringOfIntegers d_val (y r.1) (hy_clear r.1)
      ((d_Q : K) ^ M • (odeDeriv Q)^[r.2.1] (monom_l l)) h_coeff h_deg_smul
    refine ⟨z, ?_⟩
    rw [hz, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, RingHom.id_apply]
    ring
  choose a ha using h_entry_int
  let A_mat : Matrix (S × Fin M) (Fin L₁ × Fin L₂) (𝓞 K) := Matrix.of a
  have hA_bound : ∀ r l, house (A_mat r l : K) ≤ (C_A * (M : ℝ)) ^ M := by
    intro r l
    dsimp [A_mat]
    rw [ha r l]
    refine (house_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (house_mul_le _ _) (house_nonneg _)).trans ?_
    rw [house_pow, house_pow]
    have h_eval := house_eval₂_le ((odeDeriv Q)^[r.2.1] (monom_l l)) (y r.1) hY1 (hY_bound r.1)
    have h_deg_k : ((odeDeriv Q)^[r.2.1] (monom_l l)).totalDegree ≤ N_deg :=
      (totalDegree_iterated_odeDeriv_le Q r.2.1 (monom_l l)).trans
        (add_le_add (h_monom_deg l) (Nat.mul_le_mul_right D (Nat.le_of_lt r.2.isLt)))
    have h_ph : polyHouse ((odeDeriv Q)^[r.2.1] (monom_l l)) ≤
        ((N_deg : ℝ) * H) ^ r.2.1 := by
      refine (polyHouse_iterated_odeDeriv_le Q r.2.1 (monom_l l)).trans ?_
      calc ((((monom_l l).totalDegree + r.2.1 * Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) :
            ℝ) * ∑ i : Fin m, polyHouse (Q i)) ^ r.2.1 * polyHouse (monom_l l)
        _ ≤ ((N_deg : ℝ) * H) ^ r.2.1 * 1 := by
            refine mul_le_mul (pow_le_pow_left₀
              (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => polyHouse_nonneg _))
              ?_ _) (h_monom_house l) (polyHouse_nonneg _)
              (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hH1)) _)
            refine mul_le_mul ?_ hH_bound (Finset.sum_nonneg fun _ _ => polyHouse_nonneg _)
              (Nat.cast_nonneg _)
            exact_mod_cast (add_le_add (h_monom_deg l) (Nat.mul_le_mul_right D (Nat.le_of_lt r.2.isLt)))
        _ = ((N_deg : ℝ) * H) ^ r.2.1 := mul_one _
    have h_N_deg_H_1 : 1 ≤ (N_deg : ℝ) * H := by
      have h_pos : 1 ≤ N_deg :=
        hL₁_pos.trans ((Nat.le_add_right L₁ L₂).trans (Nat.le_add_right _ (M * D)))
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast h_pos) hH1
    have h_dval_pow : house (d_val : K) ^ N_deg ≤ house (d_val : K) ^ (C_deg * M) :=
      pow_le_pow_right₀ hd_val_house1 hN_deg_le
    have h_Y_pow : Y ^ ((odeDeriv Q)^[r.2.1] (monom_l l)).totalDegree ≤ Y ^ (C_deg * M) :=
      pow_le_pow_right₀ hY1 (h_deg_k.trans hN_deg_le)
    have h_ph_M : polyHouse ((odeDeriv Q)^[r.2.1] (monom_l l)) ≤ ((N_deg : ℝ) * H) ^ M :=
      h_ph.trans (pow_le_pow_right₀ h_N_deg_H_1 (Nat.le_of_lt r.2.isLt))
    calc house (d_val : K) ^ N_deg * house (d_Q : K) ^ M *
          house (MvPolynomial.eval₂ (RingHom.id K) (y r.1) ((odeDeriv Q)^[r.2.1] (monom_l l)))
      _ ≤ house (d_val : K) ^ N_deg * house (d_Q : K) ^ M *
            (polyHouse ((odeDeriv Q)^[r.2.1] (monom_l l)) *
              Y ^ ((odeDeriv Q)^[r.2.1] (monom_l l)).totalDegree) :=
          mul_le_mul_of_nonneg_left h_eval (by positivity)
      _ ≤ house (d_val : K) ^ (C_deg * M) * house (d_Q : K) ^ M *
            (((N_deg : ℝ) * H) ^ M * Y ^ (C_deg * M)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h_dval_pow (pow_nonneg (house_nonneg _) _))
            (mul_le_mul h_ph_M h_Y_pow (pow_nonneg (zero_le_one.trans hY1) _)
              (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hH1)) _))
            (mul_nonneg (polyHouse_nonneg _) (pow_nonneg (zero_le_one.trans hY1) _))
            (mul_nonneg (pow_nonneg (house_nonneg _) _) (pow_nonneg (house_nonneg _) _))
      _ ≤ house (d_val : K) ^ (C_deg * M) * house (d_Q : K) ^ M *
            ((((C_deg : ℝ) * (M : ℝ)) * H) ^ M * Y ^ (C_deg * M)) := by
          gcongr
          exact_mod_cast hN_deg_le
      _ = (house (d_val : K) ^ C_deg * house (d_Q : K) *
            ((C_deg : ℝ) * H) * Y ^ C_deg * (M : ℝ)) ^ M := by
          simp only [pow_mul, mul_pow]
          ring
      _ ≤ (C_A * (M : ℝ)) ^ M := by
          gcongr
          exact le_max_left _ _
  -- Apply Siegel's lemma (or trivial vector when A_mat = 0)
  have h_siegel : ∃ ξ : Fin L₁ × Fin L₂ → 𝓞 K, ξ ≠ 0 ∧ Matrix.mulVec A_mat ξ = 0 ∧
      ∀ l, house (ξ l : K) ≤ c₁ * ((C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ))) := by
    by_cases hA0 : A_mat = 0
    · refine ⟨fun l => if l = (⟨0, hL₁_pos⟩, ⟨0, hL₂_pos⟩) then 1 else 0, ?_, ?_, ?_⟩
      · intro h0
        have := congr_fun h0 (⟨0, hL₁_pos⟩, ⟨0, hL₂_pos⟩)
        simp at this
      · simp [hA0]
      · intro l
        by_cases hl : l = (⟨0, hL₁_pos⟩, ⟨0, hL₂_pos⟩)
        · simp only [hl, ↓reduceIte]
          have h_h1 : house ((1 : 𝓞 K) : K) = 1 := by simp [house]
          rw [h_h1]
          have h_pow1 : 1 ≤ (C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ)) :=
            Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hC_A'1 (by exact_mod_cast hM1))
              (by positivity)
          exact one_le_mul_of_one_le_of_one_le hc₁1 h_pow1
        · simp only [hl, ↓reduceIte]
          have h_h0 : house ((0 : 𝓞 K) : K) = 0 := by simp [house]
          rw [h_h0]
          positivity
    · obtain ⟨ξ, hξ_ne, hξ_mul, hξ_house⟩ :=
        h_siegel_all M L₁ L₂ hM1 hp_lt_q A_mat hA0 ((C_A * (M : ℝ)) ^ M) hA_bound
      refine ⟨ξ, hξ_ne, hξ_mul, fun l => ?_⟩
      refine (hξ_house l).trans ?_
      have h_base : c₁ * ((L₁ * L₂ : ℕ) : ℝ) * (C_A * (M : ℝ)) ^ M ≤
          (C_A' * (M : ℝ)) ^ M := by
        have hM_le_2pow : (M : ℝ) ≤ (2 : ℝ) ^ M := by
          exact_mod_cast Nat.lt_two_pow_self.le
        calc c₁ * ((L₁ * L₂ : ℕ) : ℝ) * (C_A * (M : ℝ)) ^ M
          _ = c₁ * (q : ℝ) * (C_A * (M : ℝ)) ^ M := by rfl
          _ ≤ c₁ * (4 * ((K₀ : ℝ) + 1) * s * (M : ℝ)) * (C_A * (M : ℝ)) ^ M := by
              gcongr
              dsimp [N_q] at hq_le
              push_cast at hq_le
              linarith [hq_le]
          _ ≤ c₁ * (4 * ((K₀ : ℝ) + 1) * s * (2 : ℝ) ^ M) * (C_A * (M : ℝ)) ^ M := by
              gcongr
          _ ≤ (c₁ * (4 * ((K₀ : ℝ) + 1) * s) * 2 * C_A * (M : ℝ)) ^ M := by
              have hc₁_pow : c₁ ≤ c₁ ^ M := le_self_pow₀ hc₁1 (by omega)
              have h4_pow : 4 * ((K₀ : ℝ) + 1) * s ≤ (4 * ((K₀ : ℝ) + 1) * s) ^ M :=
                le_self_pow₀ (by
                  have h1 : 1 ≤ 4 * (K₀ + 1) * s :=
                    Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos K₀)) hs_pos
                  exact_mod_cast h1) (by omega)
              calc c₁ * (4 * ((K₀ : ℝ) + 1) * s * (2 : ℝ) ^ M) * (C_A * (M : ℝ)) ^ M
                _ = c₁ * (4 * ((K₀ : ℝ) + 1) * s) * (2 : ℝ) ^ M * (C_A * (M : ℝ)) ^ M := by ring
                _ ≤ c₁ ^ M * (4 * ((K₀ : ℝ) + 1) * s) ^ M * (2 : ℝ) ^ M * (C_A * (M : ℝ)) ^ M := by
                    gcongr
                _ = (c₁ * (4 * ((K₀ : ℝ) + 1) * s) * 2 * C_A * (M : ℝ)) ^ M := by
                    simp only [mul_pow]; ring
          _ ≤ (C_A' * (M : ℝ)) ^ M := by
              gcongr
              exact le_max_left _ _
      have h_exp : ((s * M : ℕ) : ℝ) / (((L₁ * L₂ : ℕ) : ℝ) - ((s * M : ℕ) : ℝ)) ≤ 1 / (K₀ : ℝ) := by
        rw [div_le_div_iff₀ (by
          have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hp_lt_q
          simpa [p, q] using show (0 : ℝ) < (q : ℝ) - (p : ℝ) by linarith)
          (by exact_mod_cast (by omega : 0 < K₀))]
        rw [one_mul]
        have h1 : (K₀ : ℝ) * (p : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
          have h2 : K₀ * p + p ≤ q := by
            have := hq_sub_p
            omega
          have h3 : ((K₀ * p + p : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
          push_cast at h3
          linarith
        dsimp [p, q] at h1
        push_cast at h1 ⊢
        linarith [h1]
      have h_base1 : 1 ≤ (C_A' * (M : ℝ)) ^ M :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC_A'1 (by exact_mod_cast hM1))
      calc c₁ * (c₁ * ((L₁ * L₂ : ℕ) : ℝ) * (C_A * (M : ℝ)) ^ M) ^
              (((s * M : ℕ) : ℝ) / (((L₁ * L₂ : ℕ) : ℝ) - ((s * M : ℕ) : ℝ)))
        _ ≤ c₁ * ((C_A' * (M : ℝ)) ^ M) ^
              (((s * M : ℕ) : ℝ) / (((L₁ * L₂ : ℕ) : ℝ) - ((s * M : ℕ) : ℝ))) := by
            gcongr
            have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hp_lt_q
            exact div_nonneg (Nat.cast_nonneg _) (by simpa [p, q] using sub_pos.mpr this |>.le)
        _ ≤ c₁ * ((C_A' * (M : ℝ)) ^ M) ^ (1 / (K₀ : ℝ)) := by
            gcongr
        _ = c₁ * (C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div]
  obtain ⟨ξ, hξ_ne, hξ_mul, hξ_house⟩ := h_siegel
  -- Define auxiliary polynomial P_poly and function F
  let P_poly : MvPolynomial (Fin m) K :=
    ∑ l : Fin L₁ × Fin L₂, MvPolynomial.C ((ξ l : 𝓞 K) : K) * monom_l l
  let F : ℂ → ℂ := fun z => MvPolynomial.eval₂ σ (fun i => f i z) P_poly
  have hF_diff : Differentiable ℂ F := differentiable_eval₂ σ f hf P_poly
  have hF_ne : ∃ z : ℂ, F z ≠ 0 := by
    by_contra h0
    push Not at h0
    let P_ℂ : MvPolynomial (Fin 2) ℂ :=
      ∑ l : Fin L₁ × Fin L₂,
        MvPolynomial.C (σ (ξ l : K)) * MvPolynomial.X 0 ^ l.1.1 * MvPolynomial.X 1 ^ l.2.1
    have hP_ℂ_ne : P_ℂ ≠ 0 := by
      have h_ex : ∃ l, ξ l ≠ 0 := by
        by_contra h_all
        push Not at h_all
        exact hξ_ne (funext h_all)
      obtain ⟨l₀, hl₀⟩ := h_ex
      intro h_zero
      let c₀ : Fin 2 →₀ ℕ := Finsupp.single 0 l₀.1.1 + Finsupp.single 1 l₀.2.1
      have h_coeff := congr_arg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff c₀) h_zero
      have h_eval_c₀ : P_ℂ.coeff c₀ = σ (ξ l₀ : K) := by
        dsimp [P_ℂ]
        rw [MvPolynomial.coeff_sum]
        have h_term : ∀ l : Fin L₁ × Fin L₂,
            (MvPolynomial.C (σ (ξ l : K)) *
              MvPolynomial.X (0 : Fin 2) ^ l.1.1 * MvPolynomial.X (1 : Fin 2) ^ l.2.1).coeff c₀ =
              if l = l₀ then σ (ξ l₀ : K) else 0 := by
          intro l
          rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
          simp only [MvPolynomial.coeff_monomial]
          have h_inj : (Finsupp.single (0 : Fin 2) l.1.1 + Finsupp.single 1 l.2.1 = c₀) ↔
              l = l₀ := by
            constructor
            · intro h_eq
              have h_0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) h_eq
              have h_1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) h_eq
              simp [c₀] at h_0 h_1
              ext <;> simp [h_0, h_1]
            · rintro rfl; rfl
          by_cases h_eq : l = l₀
          · subst h_eq; dsimp [c₀]; simp
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h_eq),
              ite_eq_right_iff.mpr (fun h_c => absurd (h_inj.mp h_c) h_eq)]
        simp only [h_term, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h_eval_c₀, AddMonoidAlgebra.coeff_zero] at h_coeff
      apply hl₀
      exact RingOfIntegers.coe_eq_zero_iff.mp (σ.injective (by simpa using h_coeff))
    have h_aeval : MvPolynomial.aeval (fun i : Fin 2 => f ⟨i, by omega⟩) P_ℂ = 0 := by
      ext z
      have h_eq : (MvPolynomial.aeval (fun i : Fin 2 => f ⟨i, by omega⟩) P_ℂ) z = F z := by
        dsimp [P_ℂ, F, P_poly, monom_l]
        simp only [map_sum, MvPolynomial.eval₂_sum, map_mul, MvPolynomial.eval₂_mul,
          map_pow, MvPolynomial.eval₂_pow, MvPolynomial.aeval_X, MvPolynomial.eval₂_X,
          MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
        simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
        simp only [mul_assoc]
        rfl
      rw [h_eq, h0 z]
      rfl
    exact hP_ℂ_ne ((algebraicIndependent_iff.mp h_indep) P_ℂ h_aeval)
  -- Minimal order of nonvanishing on S
  obtain ⟨k₀, z₀, hz₀, hk₀_ne, hk₀_min⟩ := exists_min_iteratedDeriv_ne_zero hF_diff hF_ne hS_ne
  have hk₀_ge_M : M ≤ k₀ := by
    by_contra h_lt
    push Not at h_lt
    have h_zero : iteratedDeriv k₀ F z₀ = 0 := by
      rw [show iteratedDeriv k₀ F z₀ =
          MvPolynomial.eval₂ σ (fun i => f i z₀) ((odeDeriv Q)^[k₀] P_poly) from
        iteratedDeriv_eval₂_eq σ Q f hf hODE k₀ P_poly z₀]
      have h_sum : (odeDeriv Q)^[k₀] P_poly =
          ∑ l : Fin L₁ × Fin L₂, (ξ l : K) • (odeDeriv Q)^[k₀] (monom_l l) := by
        dsimp [P_poly]
        rw [odeDeriv_iterate_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, odeDeriv_iterate_smul]
      rw [h_sum, MvPolynomial.eval₂_sum]
      have h_mul := congr_fun hξ_mul (⟨z₀, hz₀⟩, ⟨k₀, h_lt⟩)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h_mul
      have h_σ : σ (∑ l : Fin L₁ × Fin L₂,
          (d_val : K) ^ N_deg * (d_Q : K) ^ M * ((ξ l : K) *
            MvPolynomial.eval₂ (RingHom.id K) (y ⟨z₀, hz₀⟩) ((odeDeriv Q)^[k₀] (monom_l l)))) =
          0 := by
        have h_int_zero : (∑ l : Fin L₁ × Fin L₂,
            A_mat (⟨z₀, hz₀⟩, ⟨k₀, h_lt⟩) l * ξ l : 𝓞 K) = 0 := h_mul
        have h_K_zero := congr_arg (fun x : 𝓞 K => (x : K)) h_int_zero
        push_cast at h_K_zero
        have h_rw : (∑ l : Fin L₁ × Fin L₂, (A_mat (⟨z₀, hz₀⟩, ⟨k₀, h_lt⟩) l : K) * (ξ l : K)) =
            ∑ l : Fin L₁ × Fin L₂, (d_val : K) ^ N_deg * (d_Q : K) ^ M *
              ((ξ l : K) * MvPolynomial.eval₂ (RingHom.id K) (y ⟨z₀, hz₀⟩)
                ((odeDeriv Q)^[k₀] (monom_l l))) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp [A_mat]
          rw [ha (⟨z₀, hz₀⟩, ⟨k₀, h_lt⟩) l]
          dsimp
          ring
        rw [← h_rw, h_K_zero, map_zero]
      rw [← Finset.mul_sum, map_mul, map_mul, map_pow, map_pow] at h_σ
      have h_dval_σ : σ (d_val : K) ≠ 0 := fun h0 => hd_val_K_ne (σ.injective (by simpa using h0))
      have h_dQ_σ : σ (d_Q : K) ≠ 0 := fun h0 => hd_Q_K_ne (σ.injective (by simpa using h0))
      have h_sum_σ : σ (∑ l : Fin L₁ × Fin L₂, (ξ l : K) *
          MvPolynomial.eval₂ (RingHom.id K) (y ⟨z₀, hz₀⟩) ((odeDeriv Q)^[k₀] (monom_l l))) = 0 := by
        rcases mul_eq_zero.mp h_σ with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact absurd (eq_zero_of_pow_eq_zero h1) h_dval_σ
          · exact absurd (eq_zero_of_pow_eq_zero h2) h_dQ_σ
        · exact h3
      rw [← h_sum_σ, map_sum]
      have h_smul_l : ∀ l : Fin L₁ × Fin L₂,
          MvPolynomial.eval₂ σ (fun i => f i z₀) ((ξ l : K) • (odeDeriv Q)^[k₀] (monom_l l)) =
          σ (ξ l : K) * MvPolynomial.eval₂ σ (fun i => f i z₀) ((odeDeriv Q)^[k₀] (monom_l l)) := by
        intro l
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_C]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_smul_l l, map_mul]
      congr 1
      have h_eval_y : σ (MvPolynomial.eval₂ (RingHom.id K) (y ⟨z₀, hz₀⟩)
            ((odeDeriv Q)^[k₀] (monom_l l))) =
          MvPolynomial.eval₂ σ (fun i => f i z₀) ((odeDeriv Q)^[k₀] (monom_l l)) := by
        rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
        congr 1
        funext i
        exact hy ⟨z₀, hz₀⟩ i
      exact h_eval_y.symm
    exact hk₀_ne h_zero
  -- Liouville lower bound at (k₀, z₀)
  set N₀ : ℕ := L₁ + L₂ + k₀ * D
  have hN₀_le : N₀ ≤ C_deg * k₀ := by
    dsimp [N₀, C_deg]
    calc L₁ + L₂ + k₀ * D
      _ ≤ 4 * (K₀ + 1) * s * M + k₀ * D := add_le_add hL_sum_le le_rfl
      _ ≤ 4 * (K₀ + 1) * s * k₀ + k₀ * D := by gcongr
      _ = (4 * (K₀ + 1) * s + D) * k₀ := by ring
  have hP_poly_deg : P_poly.totalDegree ≤ L₁ + L₂ := by
    dsimp [P_poly]
    refine MvPolynomial.totalDegree_finsetSum_le fun l _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact h_monom_deg l
  have hP_poly_coeff : ∀ c, ∃ ac : 𝓞 K, (ac : K) = P_poly.coeff c := by
    intro c
    dsimp [P_poly]
    rw [MvPolynomial.coeff_sum]
    have h_term : ∀ l : Fin L₁ × Fin L₂, ∃ al : 𝓞 K,
        (al : K) = (MvPolynomial.C ((ξ l : 𝓞 K) : K) * monom_l l).coeff c := by
      intro l
      obtain ⟨b, hb⟩ := h_monom_coeff l c
      refine ⟨ξ l * b, ?_⟩
      rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, smul_eq_mul]
      push_cast
      simp only [hb]
    choose al hal using h_term
    refine ⟨∑ l : Fin L₁ × Fin L₂, al l, ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun l _ => hal l
  have h_γ : ∃ γ : 𝓞 K, (γ : K) = (d_val : K) ^ N₀ * (d_Q : K) ^ k₀ *
      MvPolynomial.eval₂ (RingHom.id K) (y ⟨z₀, hz₀⟩) ((odeDeriv Q)^[k₀] P_poly) := by
    have h_deg : ((d_Q : K) ^ k₀ • (odeDeriv Q)^[k₀] P_poly).totalDegree ≤ N₀ :=
      (MvPolynomial.totalDegree_smul_le _ _).trans
        ((totalDegree_iterated_odeDeriv_le Q k₀ P_poly).trans
          (add_le_add hP_poly_deg le_rfl))
    have h_coeff : ∀ c, ∃ ac : 𝓞 K,
        (ac : K) = ((d_Q : K) ^ k₀ • (odeDeriv Q)^[k₀] P_poly).coeff c := by
      intro c
      obtain ⟨ac, hac⟩ := coeff_odeDeriv_clear_denom d_Q Q hQ_clear P_poly hP_poly_coeff k₀ c
      exact ⟨ac, by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; exact hac⟩
    obtain ⟨γ, hγ⟩ := eval₂_clear_denom_mem_ringOfIntegers d_val (y ⟨z₀, hz₀⟩)
      (hy_clear ⟨z₀, hz₀⟩) ((d_Q : K) ^ k₀ • (odeDeriv Q)^[k₀] P_poly) h_coeff h_deg
    refine ⟨γ, ?_⟩
    rw [hγ, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, RingHom.id_apply]
    ring
  obtain ⟨γ, hγ⟩ := h_γ
  have h_eval_γ : σ (γ : K) =
      σ (d_val : K) ^ N₀ * σ (d_Q : K) ^ k₀ * iteratedDeriv k₀ F z₀ := by
    rw [hγ, map_mul, map_mul, map_pow, map_pow]
    congr 1
    rw [iteratedDeriv_eval₂_eq σ Q f hf hODE k₀ P_poly z₀]
    rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
    congr 1
    funext i
    exact hy ⟨z₀, hz₀⟩ i
  have hγ_ne : γ ≠ 0 := by
    intro h0
    apply hk₀_ne
    have h_σ0 : σ (γ : K) = 0 := by simp [h0]
    rw [h_eval_γ] at h_σ0
    have h_dval_σ : σ (d_val : K) ≠ 0 := fun h => hd_val_K_ne (σ.injective (by simpa using h))
    have h_dQ_σ : σ (d_Q : K) ≠ 0 := fun h => hd_Q_K_ne (σ.injective (by simpa using h))
    rcases mul_eq_zero.mp h_σ0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact absurd (eq_zero_of_pow_eq_zero h1) h_dval_σ
      · exact absurd (eq_zero_of_pow_eq_zero h2) h_dQ_σ
    · exact h3
  have h_liouville : (1 : ℝ) ≤ ‖σ (γ : K)‖ * house (γ : K) ^ (d - 1) :=
    (norm_algNorm_ge_one_of_ne_zero γ hγ_ne).trans
      (NumberField.norm_norm_le_norm_mul_house_pow (γ : K) σ)
  -- Schwarz upper bound on R = k₀^(1/(ρ₁+ρ₂)) + R_S
  set R : ℝ := (k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂)) + R_S
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le hM1 hk₀_ge_M
  have hR_pos : 0 < R := by positivity
  have hR_le_2k : R ≤ 2 * (k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂)) := by
    have h1 : R_S ≤ (k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂)) := by
      refine hM_RS.trans ?_
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hk₀_ge_M) (by positivity)
    dsimp [R]
    linarith
  have hS_bound_R : ∀ w ∈ S, ‖w‖ ≤ R / 2 := fun w hw =>
    (hS_norm w hw).trans (by dsimp [R]; linarith [Real.rpow_nonneg (Nat.cast_nonneg k₀) (1 / (ρ₁ + ρ₂))])
  set max_ξ : ℝ := c₁ * ((C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ)))
  have h_max_ξ_pos : 0 < max_ξ := by positivity
  set M_R : ℝ := (q : ℝ) * max_ξ *
    (C * Real.exp (C * R ^ ρ₁)) ^ L₁ * (C * Real.exp (C * R ^ ρ₂)) ^ L₂
  have hM_R_bound : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ M_R := by
    intro z hz
    dsimp [F, P_poly]
    rw [MvPolynomial.eval₂_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l : Fin L₁ × Fin L₂,
          ‖MvPolynomial.eval₂ σ (fun i => f i z)
            (MvPolynomial.C (ξ l : K) * monom_l l)‖
      _ ≤ ∑ _l : Fin L₁ × Fin L₂, max_ξ *
            (C * Real.exp (C * R ^ ρ₁)) ^ L₁ * (C * Real.exp (C * R ^ ρ₂)) ^ L₂ := by
          refine Finset.sum_le_sum fun l _ => ?_
          dsimp [monom_l]
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_mul,
            MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
            MvPolynomial.eval₂_X, norm_mul, norm_mul, norm_pow, norm_pow]
          have h_ξ_norm : ‖σ (ξ l : K)‖ ≤ max_ξ :=
            (NumberField.norm_embedding_le_house (ξ l : K) σ).trans (hξ_house l)
          have h_f0 : ‖f ⟨0, by omega⟩ z‖ ^ l.1.1 ≤ (C * Real.exp (C * R ^ ρ₁)) ^ L₁ := by
            have h_le1 : ‖f ⟨0, by omega⟩ z‖ ≤ C * Real.exp (C * R ^ ρ₁) := by
              rw [← hz]; exact h_b₁ z
            have h_c_ge1 : 1 ≤ C * Real.exp (C * R ^ ρ₁) :=
              one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_exp (by positivity))
            exact (pow_le_pow_left₀ (norm_nonneg _) h_le1 _).trans
              (pow_le_pow_right₀ h_c_ge1 (Nat.le_of_lt l.1.isLt))
          have h_f1 : ‖f ⟨1, by omega⟩ z‖ ^ l.2.1 ≤ (C * Real.exp (C * R ^ ρ₂)) ^ L₂ := by
            have h_le2 : ‖f ⟨1, by omega⟩ z‖ ≤ C * Real.exp (C * R ^ ρ₂) := by
              rw [← hz]; exact h_b₂ z
            have h_c_ge1 : 1 ≤ C * Real.exp (C * R ^ ρ₂) :=
              one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_exp (by positivity))
            exact (pow_le_pow_left₀ (norm_nonneg _) h_le2 _).trans
              (pow_le_pow_right₀ h_c_ge1 (Nat.le_of_lt l.2.isLt))
          calc ‖σ (ξ l : K)‖ * (‖f ⟨0, by omega⟩ z‖ ^ l.1.1 * ‖f ⟨1, by omega⟩ z‖ ^ l.2.1)
            _ ≤ max_ξ * ((C * Real.exp (C * R ^ ρ₁)) ^ L₁ *
                  (C * Real.exp (C * R ^ ρ₂)) ^ L₂) :=
                mul_le_mul h_ξ_norm (mul_le_mul h_f0 h_f1 (by positivity) (by positivity))
                  (by positivity) h_max_ξ_pos.le
            _ = max_ξ * (C * Real.exp (C * R ^ ρ₁)) ^ L₁ * (C * Real.exp (C * R ^ ρ₂)) ^ L₂ := by
                ring
      _ = M_R := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          dsimp [M_R, q]
          push_cast
          ring
  have h_schwarz := schwarz_multi hF_diff hk₀_min hz₀ hR_pos hS_bound_R hM_R_bound
  -- Combine Liouville + Schwarz
  have h_polyHouse_P : polyHouse P_poly ≤ (q : ℝ) * max_ξ := by
    dsimp [P_poly]
    refine (polyHouse_sum_le _ _).trans ?_
    have h_sum_le : ∑ l : Fin L₁ × Fin L₂, polyHouse (MvPolynomial.C (ξ l : K) * monom_l l) ≤
        ∑ _l : Fin L₁ × Fin L₂, max_ξ := by
      refine Finset.sum_le_sum fun l _ => ?_
      refine (polyHouse_mul_le _ _).trans ?_
      have h_C_house : polyHouse (MvPolynomial.C (ξ l : K) : MvPolynomial (Fin m) K) ≤ max_ξ := by
        rw [← MvPolynomial.monomial_zero', polyHouse_monomial]
        exact hξ_house l
      calc polyHouse (MvPolynomial.C (ξ l : K) : MvPolynomial (Fin m) K) * polyHouse (monom_l l)
        _ ≤ max_ξ * 1 := mul_le_mul h_C_house (h_monom_house l) (polyHouse_nonneg _)
            h_max_ξ_pos.le
        _ = max_ξ := mul_one max_ξ
    refine h_sum_le.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
  have h_house_γ : house (γ : K) ≤
      (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ k₀ *
        (k₀ : ℝ) ^ k₀ * ((q : ℝ) * max_ξ) := by
    rw [hγ]
    refine (house_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (house_mul_le _ _) (house_nonneg _)).trans ?_
    rw [house_pow, house_pow]
    have h_eval := house_eval₂_le ((odeDeriv Q)^[k₀] P_poly) (y ⟨z₀, hz₀⟩) hY1 (hY_bound ⟨z₀, hz₀⟩)
    have h_deg_k : ((odeDeriv Q)^[k₀] P_poly).totalDegree ≤ N₀ :=
      (totalDegree_iterated_odeDeriv_le Q k₀ P_poly).trans (add_le_add hP_poly_deg le_rfl)
    have h_ph : polyHouse ((odeDeriv Q)^[k₀] P_poly) ≤
        ((N₀ : ℝ) * H) ^ k₀ * ((q : ℝ) * max_ξ) := by
      refine (polyHouse_iterated_odeDeriv_le Q k₀ P_poly).trans ?_
      calc (((P_poly.totalDegree + k₀ * Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) *
            ∑ i : Fin m, polyHouse (Q i)) ^ k₀ * polyHouse P_poly
        _ ≤ ((N₀ : ℝ) * H) ^ k₀ * ((q : ℝ) * max_ξ) := by
            refine mul_le_mul (pow_le_pow_left₀
              (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => polyHouse_nonneg _))
              ?_ _) h_polyHouse_P (polyHouse_nonneg _)
              (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hH1)) _)
            refine mul_le_mul ?_ hH_bound (Finset.sum_nonneg fun _ _ => polyHouse_nonneg _)
              (Nat.cast_nonneg _)
            exact_mod_cast (add_le_add hP_poly_deg le_rfl)
    have h_dval_pow : house (d_val : K) ^ N₀ ≤ house (d_val : K) ^ (C_deg * k₀) :=
      pow_le_pow_right₀ hd_val_house1 hN₀_le
    have h_Y_pow : Y ^ ((odeDeriv Q)^[k₀] P_poly).totalDegree ≤ Y ^ (C_deg * k₀) :=
      pow_le_pow_right₀ hY1 (h_deg_k.trans hN₀_le)
    have h_ph' : polyHouse ((odeDeriv Q)^[k₀] P_poly) ≤
        ((C_deg : ℝ) * (k₀ : ℝ) * H) ^ k₀ * ((q : ℝ) * max_ξ) := by
      refine h_ph.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hH1)) ?_ _
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hH1)
      exact_mod_cast hN₀_le
    calc house (d_val : K) ^ N₀ * house (d_Q : K) ^ k₀ *
          house (MvPolynomial.eval₂ (RingHom.id K) (y ⟨z₀, hz₀⟩) ((odeDeriv Q)^[k₀] P_poly))
      _ ≤ house (d_val : K) ^ N₀ * house (d_Q : K) ^ k₀ *
            (polyHouse ((odeDeriv Q)^[k₀] P_poly) * Y ^ ((odeDeriv Q)^[k₀] P_poly).totalDegree) :=
          mul_le_mul_of_nonneg_left h_eval (by positivity)
      _ ≤ house (d_val : K) ^ (C_deg * k₀) * house (d_Q : K) ^ k₀ *
            ((((C_deg : ℝ) * (k₀ : ℝ) * H) ^ k₀ * ((q : ℝ) * max_ξ)) * Y ^ (C_deg * k₀)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h_dval_pow (pow_nonneg (house_nonneg _) _))
            (mul_le_mul h_ph' h_Y_pow (pow_nonneg (zero_le_one.trans hY1) _)
              (mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (Nat.cast_nonneg _)) (zero_le_one.trans hH1)) _) (by positivity)))
            (mul_nonneg (polyHouse_nonneg _) (pow_nonneg (zero_le_one.trans hY1) _))
            (mul_nonneg (pow_nonneg (house_nonneg _) _) (pow_nonneg (house_nonneg _) _))
      _ = (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ k₀ *
            (k₀ : ℝ) ^ k₀ * ((q : ℝ) * max_ξ) := by
          simp only [pow_mul, mul_pow]
          ring
  -- Bound the exponential factor in M_R
  have h_exp_bound : Real.exp (C * R ^ ρ₁) ^ L₁ * Real.exp (C * R ^ ρ₂) ^ L₂ ≤
      Real.exp (C * C_exp) ^ k₀ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have h_Rρ₁ : (L₁ : ℝ) * (C * R ^ ρ₁) ≤ C * (2 * 2 ^ ρ₁ * ((K₀ : ℝ) + 1) * s) * (k₀ : ℝ) := by
      have h_pow1 : R ^ ρ₁ ≤ 2 ^ ρ₁ * (k₀ : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) := by
        calc R ^ ρ₁
          _ ≤ (2 * (k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂))) ^ ρ₁ :=
              Real.rpow_le_rpow hR_pos.le hR_le_2k hρ₁
          _ = 2 ^ ρ₁ * ((k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂))) ^ ρ₁ :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = 2 ^ ρ₁ * (k₀ : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_eq_div]
      have h_Nq_le_k : (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) * (k₀ : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) ≤
          ((K₀ : ℝ) + 1) * s * (k₀ : ℝ) := by
        have h_Nq_k : (N_q : ℝ) ≤ ((K₀ : ℝ) + 1) * s * (k₀ : ℝ) := by
          dsimp [N_q]
          push_cast
          gcongr
        have h_k_nn : (0 : ℝ) ≤ ((K₀ : ℝ) + 1) * s * (k₀ : ℝ) := by positivity
        calc (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) * (k₀ : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂))
          _ ≤ (((K₀ : ℝ) + 1) * s * (k₀ : ℝ)) ^ (ρ₂ / (ρ₁ + ρ₂)) *
                (((K₀ : ℝ) + 1) * s * (k₀ : ℝ)) ^ (ρ₁ / (ρ₁ + ρ₂)) := by
              gcongr
              exact le_mul_of_one_le_left (Nat.cast_nonneg _)
                (one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hs_pos))
          _ = ((K₀ : ℝ) + 1) * s * (k₀ : ℝ) := by
              rw [← Real.rpow_add (by positivity), ← add_div, add_comm ρ₂ ρ₁,
                div_self hρ_pos.ne', Real.rpow_one]
      calc (L₁ : ℝ) * (C * R ^ ρ₁)
        _ ≤ (2 * (N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂))) * (C * (2 ^ ρ₁ * (k₀ : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)))) :=
            mul_le_mul hL₁_le (mul_le_mul_of_nonneg_left h_pow1 hC_pos.le) (by positivity)
              (by positivity)
        _ = C * (2 * 2 ^ ρ₁) * ((N_q : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) * (k₀ : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂))) := by
            ring
        _ ≤ C * (2 * 2 ^ ρ₁) * (((K₀ : ℝ) + 1) * s * (k₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left h_Nq_le_k (by positivity)
        _ = C * (2 * 2 ^ ρ₁ * ((K₀ : ℝ) + 1) * s) * (k₀ : ℝ) := by ring
    have h_Rρ₂ : (L₂ : ℝ) * (C * R ^ ρ₂) ≤ C * (2 * 2 ^ ρ₂ * ((K₀ : ℝ) + 1) * s) * (k₀ : ℝ) := by
      have h_pow2 : R ^ ρ₂ ≤ 2 ^ ρ₂ * (k₀ : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) := by
        calc R ^ ρ₂
          _ ≤ (2 * (k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂))) ^ ρ₂ :=
              Real.rpow_le_rpow hR_pos.le hR_le_2k hρ₂
          _ = 2 ^ ρ₂ * ((k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂))) ^ ρ₂ :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = 2 ^ ρ₂ * (k₀ : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_eq_div]
      have h_Nq_le_k : (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) * (k₀ : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)) ≤
          ((K₀ : ℝ) + 1) * s * (k₀ : ℝ) := by
        have h_Nq_k : (N_q : ℝ) ≤ ((K₀ : ℝ) + 1) * s * (k₀ : ℝ) := by
          dsimp [N_q]
          push_cast
          gcongr
        calc (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) * (k₀ : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂))
          _ ≤ (((K₀ : ℝ) + 1) * s * (k₀ : ℝ)) ^ (ρ₁ / (ρ₁ + ρ₂)) *
                (((K₀ : ℝ) + 1) * s * (k₀ : ℝ)) ^ (ρ₂ / (ρ₁ + ρ₂)) := by
              gcongr
              exact le_mul_of_one_le_left (Nat.cast_nonneg _)
                (one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hs_pos))
          _ = ((K₀ : ℝ) + 1) * s * (k₀ : ℝ) := by
              rw [← Real.rpow_add (by positivity), ← add_div, div_self hρ_pos.ne', Real.rpow_one]
      calc (L₂ : ℝ) * (C * R ^ ρ₂)
        _ ≤ (2 * (N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂))) * (C * (2 ^ ρ₂ * (k₀ : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂)))) :=
            mul_le_mul hL₂_le (mul_le_mul_of_nonneg_left h_pow2 hC_pos.le) (by positivity)
              (by positivity)
        _ = C * (2 * 2 ^ ρ₂) * ((N_q : ℝ) ^ (ρ₁ / (ρ₁ + ρ₂)) * (k₀ : ℝ) ^ (ρ₂ / (ρ₁ + ρ₂))) := by
            ring
        _ ≤ C * (2 * 2 ^ ρ₂) * (((K₀ : ℝ) + 1) * s * (k₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left h_Nq_le_k (by positivity)
        _ = C * (2 * 2 ^ ρ₂ * ((K₀ : ℝ) + 1) * s) * (k₀ : ℝ) := by ring
    calc (L₁ : ℝ) * (C * R ^ ρ₁) + (L₂ : ℝ) * (C * R ^ ρ₂)
      _ ≤ C * (2 * 2 ^ ρ₁ * ((K₀ : ℝ) + 1) * s) * (k₀ : ℝ) +
          C * (2 * 2 ^ ρ₂ * ((K₀ : ℝ) + 1) * s) * (k₀ : ℝ) := add_le_add h_Rρ₁ h_Rρ₂
      _ = (k₀ : ℝ) * (C * C_exp) := by dsimp [C_exp]; ring
  -- Final chain of inequalities
  have h_q_max_ξ : (q : ℝ) * max_ξ ≤
      (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) *
        (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) := by
    have hq_2pow : (q : ℝ) ≤ 4 * ((K₀ : ℝ) + 1) * s * (2 : ℝ) ^ k₀ := by
      have hM_2pow : (M : ℝ) ≤ (2 : ℝ) ^ k₀ := by
        have h1 : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
        have h2 : 2 ^ M ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀_ge_M
        exact_mod_cast h1.trans h2
      have h_Nq_2 : (N_q : ℝ) ≤ ((K₀ : ℝ) + 1) * s * (2 : ℝ) ^ k₀ := by
        dsimp [N_q]
        push_cast
        exact mul_le_mul_of_nonneg_left hM_2pow (by positivity)
      linarith [hq_le, h_Nq_2]
    have h_max_ξ_k : max_ξ ≤ c₁ * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) := by
      dsimp [max_ξ]
      have h_M1_R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have h_base_1 : 1 ≤ C_A' * (M : ℝ) := one_le_mul_of_one_le_of_one_le hC_A'1 h_M1_R
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc₁1)
      calc (C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ))
        _ ≤ (C_A' * (k₀ : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
              (by exact_mod_cast hk₀_ge_M) (zero_le_one.trans hC_A'1)) (by positivity)
        _ ≤ (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (h_base_1.trans (mul_le_mul_of_nonneg_left
              (by exact_mod_cast hk₀_ge_M) (zero_le_one.trans hC_A'1)))
              (div_le_div_of_nonneg_right (by exact_mod_cast hk₀_ge_M) (Nat.cast_nonneg _))
    calc (q : ℝ) * max_ξ
      _ ≤ (4 * ((K₀ : ℝ) + 1) * s * (2 : ℝ) ^ k₀) *
            (c₁ * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ))) :=
          mul_le_mul hq_2pow h_max_ξ_k h_max_ξ_pos.le (by positivity)
      _ = (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) *
            (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) := by ring
  have h_M_R_le : M_R ≤
      (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
        (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀ := by
    dsimp [M_R]
    have h_C_pow : C ^ L₁ * C ^ L₂ ≤ (C ^ (4 * (K₀ + 1) * s)) ^ k₀ := by
      rw [← pow_add, ← pow_mul]
      refine pow_le_pow_right₀ hC1 ?_
      calc L₁ + L₂ ≤ 4 * (K₀ + 1) * s * M := hL_sum_le
        _ ≤ 4 * (K₀ + 1) * s * k₀ := by gcongr
    calc (q : ℝ) * max_ξ * (C * Real.exp (C * R ^ ρ₁)) ^ L₁ *
          (C * Real.exp (C * R ^ ρ₂)) ^ L₂
      _ = ((q : ℝ) * max_ξ) * (C ^ L₁ * C ^ L₂) *
            (Real.exp (C * R ^ ρ₁) ^ L₁ * Real.exp (C * R ^ ρ₂) ^ L₂) := by
          simp only [mul_pow]; ring
      _ ≤ ((4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) *
            (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ))) *
            (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀ := by
          gcongr
      _ = (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
            (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀ := by ring
  have h_prod_w : ∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀ ≤ (max R_S 1 ^ s) ^ k₀ := by
    have h_each : ∀ w ∈ S.erase z₀, ‖z₀ - w‖ ≤ max R_S 1 := by
      intro w hw
      have hwS : w ∈ S := Finset.mem_of_mem_erase hw
      have h1 : ‖z₀ - w‖ ≤ ‖z₀‖ + ‖w‖ := norm_sub_le z₀ w
      exact (h1.trans (by linarith [hS_norm z₀ hz₀, hS_norm w hwS])).trans (le_max_left _ _)
    calc ∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀
      _ ≤ ∏ _w ∈ S.erase z₀, (max R_S 1) ^ k₀ := by
          gcongr with w hw
          exact h_each w hw
      _ = (max R_S 1) ^ ((S.erase z₀).card * k₀) := by
          rw [Finset.prod_const, ← pow_mul, mul_comm]
      _ ≤ (max R_S 1) ^ (s * k₀) := by
          gcongr
          · exact le_max_right _ _
          · exact Finset.card_erase_le
      _ = (max R_S 1 ^ s) ^ k₀ := by rw [pow_mul]
  have h_final_ineq : ((k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂)) / 2) ^ (s * k₀) ≤
      (C_final / (2 ^ s)) ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
    have h_lhs_le : ((k₀ : ℝ) ^ (1 / (ρ₁ + ρ₂)) / 2) ^ (s * k₀) ≤ (R / 2) ^ (s * k₀) := by
      gcongr
      dsimp [R]
      linarith [hR_S1]
    refine h_lhs_le.trans ?_
    set B_h : ℝ := house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg
    set B_4 : ℝ := 4 * ((K₀ : ℝ) + 1) * s * c₁
    have hB_4_ge1 : 1 ≤ B_4 := by
      dsimp [B_4]
      have : (1 : ℝ) ≤ 4 * ((K₀ : ℝ) + 1) * s := by
        have h1 : 1 ≤ 4 * (K₀ + 1) * s :=
          Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos K₀)) hs_pos
        exact_mod_cast h1
      exact one_le_mul_of_one_le_of_one_le this hc₁1
    have hB_h_nn : 0 ≤ B_h := by
      dsimp [B_h]
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (house_nonneg _) _) (house_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hH1))) (pow_nonneg (zero_le_one.trans hY1) _)
    have h_house_γ' : house (γ : K) ≤
        B_h ^ k₀ * (k₀ : ℝ) ^ k₀ *
          (B_4 * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ))) :=
      h_house_γ.trans (mul_le_mul_of_nonneg_left h_q_max_ξ (by positivity))
    calc (R / 2) ^ (s * k₀)
      _ ≤ (‖σ (γ : K)‖ * house (γ : K) ^ (d - 1)) * (R / 2) ^ (s * k₀) :=
          le_mul_of_one_le_left (by positivity) h_liouville
      _ = ‖σ (d_val : K)‖ ^ N₀ * ‖σ (d_Q : K)‖ ^ k₀ *
            (‖iteratedDeriv k₀ F z₀‖ * (R / 2) ^ (s * k₀)) * house (γ : K) ^ (d - 1) := by
          rw [h_eval_γ, norm_mul, norm_mul, norm_pow, norm_pow]
          ring
      _ ≤ (max ‖σ (d_val : K)‖ 1 ^ (C_deg * k₀) * max ‖σ (d_Q : K)‖ 1 ^ k₀) *
            ((k₀.factorial : ℝ) * (∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R) *
            house (γ : K) ^ (d - 1) := by
          have h_n1 : ‖σ (d_val : K)‖ ^ N₀ ≤ max ‖σ (d_val : K)‖ 1 ^ (C_deg * k₀) :=
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _).trans
              (pow_le_pow_right₀ (le_max_right _ _) hN₀_le)
          have h_n2 : ‖σ (d_Q : K)‖ ^ k₀ ≤ max ‖σ (d_Q : K)‖ 1 ^ k₀ :=
            pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
          refine mul_le_mul (mul_le_mul (mul_le_mul h_n1 h_n2 (pow_nonneg (norm_nonneg _) _)
            (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _))
            h_schwarz (mul_nonneg (norm_nonneg _) (by positivity))
            (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
              (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)))
            le_rfl (pow_nonneg (house_nonneg _) _) (by positivity)
      _ ≤ (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
            ((k₀ : ℝ) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
              (B_4 * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
                (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀)) *
            (B_h ^ k₀ * (k₀ : ℝ) ^ k₀ *
              (B_4 * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)))) ^ (d - 1) := by
          have h_f_pow : (k₀.factorial : ℝ) ≤ (k₀ : ℝ) ^ k₀ := by
            exact_mod_cast Nat.factorial_le_pow k₀
          have h_lhs_pow : max ‖σ (d_val : K)‖ 1 ^ (C_deg * k₀) * max ‖σ (d_Q : K)‖ 1 ^ k₀ =
              (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ := by
            rw [mul_pow, pow_mul]
          rw [h_lhs_pow]
          have h_B4_nn : 0 ≤ B_4 := zero_le_one.trans hB_4_ge1
          have h_MR_nn : 0 ≤ M_R := by positivity
          have h_prod_nn : 0 ≤ (k₀ : ℝ) ^ k₀ * (max R_S 1 ^ s) ^ k₀ := by positivity
          have h_lhs_nn : 0 ≤ (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ :=
            pow_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
              (zero_le_one.trans (le_max_right _ _))) _
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul h_f_pow h_prod_w (by positivity) (by positivity))
              h_M_R_le h_MR_nn (by positivity)) h_lhs_nn)
            (pow_le_pow_left₀ (house_nonneg _) h_house_γ' _) (pow_nonneg (house_nonneg _) _)
            (mul_nonneg h_lhs_nn (by positivity))
      _ = (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
            (B_h ^ (d - 1)) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
            B_4 ^ d * ((2 ^ d) ^ k₀) *
            ((C_A' ^ ((d : ℝ) / (K₀ : ℝ))) ^ k₀) *
            ((C ^ (4 * (K₀ + 1) * s)) ^ k₀) * Real.exp (C * C_exp) ^ k₀ *
            ((k₀ : ℝ) ^ (d * k₀) * ((k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ d) := by
          have hd_sub : (d - 1) + 1 = d := Nat.sub_add_cancel hd_pos
          have h_C_A'k : (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) =
              C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ)) :=
            Real.mul_rpow (zero_le_one.trans hC_A'1) (Nat.cast_nonneg _)
          have h_CA'_d : (C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ d =
              (C_A' ^ ((d : ℝ) / (K₀ : ℝ))) ^ k₀ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hC_A'1),
              ← Real.rpow_natCast (C_A' ^ ((d : ℝ) / (K₀ : ℝ))),
              ← Real.rpow_mul (zero_le_one.trans hC_A'1)]
            congr 1
            ring
          have h_2d : (2 : ℝ) ^ k₀ * ((2 : ℝ) ^ k₀) ^ (d - 1) = (2 ^ d) ^ k₀ := by
            rw [mul_comm ((2 : ℝ) ^ k₀), ← pow_succ, hd_sub, ← pow_mul, mul_comm, pow_mul]
          have h_B4d : B_4 * B_4 ^ (d - 1) = B_4 ^ d := by
            rw [mul_comm B_4, ← pow_succ, hd_sub]
          have h_kd : (k₀ : ℝ) ^ k₀ * ((k₀ : ℝ) ^ k₀) ^ (d - 1) = (k₀ : ℝ) ^ (d * k₀) := by
            rw [mul_comm ((k₀ : ℝ) ^ k₀), ← pow_succ, hd_sub, ← pow_mul, mul_comm]
          have h_Bh : (B_h ^ k₀) ^ (d - 1) = (B_h ^ (d - 1)) ^ k₀ := by
            rw [← pow_mul, mul_comm, pow_mul]
          calc (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
                ((k₀ : ℝ) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
                  (B_4 * 2 ^ k₀ * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
                    (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀)) *
                (B_h ^ k₀ * (k₀ : ℝ) ^ k₀ *
                  (B_4 * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)))) ^ (d - 1)
            _ = (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
                  ((k₀ : ℝ) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
                    (B_4 * 2 ^ k₀ * (C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
                      (k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) *
                      (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀)) *
                  ((B_h ^ k₀) ^ (d - 1) * ((k₀ : ℝ) ^ k₀) ^ (d - 1) *
                    (B_4 ^ (d - 1) * (2 ^ k₀) ^ (d - 1) *
                      (C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ (d - 1))) := by
                simp only [mul_pow, h_C_A'k]
            _ = (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
                  (B_h ^ k₀) ^ (d - 1) * (max R_S 1 ^ s) ^ k₀ *
                  (B_4 * B_4 ^ (d - 1)) * (2 ^ k₀ * (2 ^ k₀) ^ (d - 1)) *
                  ((C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ (d - 1) *
                    (C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ)))) *
                  (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀ *
                  ((k₀ : ℝ) ^ k₀ * ((k₀ : ℝ) ^ k₀) ^ (d - 1)) := by ring
            _ = (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
                  (B_h ^ (d - 1)) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
                  B_4 ^ d * (2 ^ d) ^ k₀ *
                  (C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ d *
                  (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀ *
                  (k₀ : ℝ) ^ (d * k₀) := by
                rw [h_Bh, h_B4d, h_2d, h_kd, ← pow_succ _ (d - 1), hd_sub]
            _ = (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
                  (B_h ^ (d - 1)) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
                  B_4 ^ d * ((2 ^ d) ^ k₀) *
                  ((C_A' ^ ((d : ℝ) / (K₀ : ℝ))) ^ k₀) *
                  ((C ^ (4 * (K₀ + 1) * s)) ^ k₀) * Real.exp (C * C_exp) ^ k₀ *
                  ((k₀ : ℝ) ^ (d * k₀) * ((k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ d) := by
                rw [mul_pow (C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ))) ((k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) d,
                  h_CA'_d]; ring
      _ ≤ (C_final / (2 ^ s)) ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
          have h_B4_pow : B_4 ^ d ≤ (B_4 ^ d) ^ k₀ :=
            le_self_pow₀ (one_le_pow₀ hB_4_ge1) hk₀_pos.ne'
          have h_k_exp : (k₀ : ℝ) ^ (d * k₀) * ((k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ d =
              (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
            rw [← Real.rpow_natCast (k₀ : ℝ) (d * k₀),
              ← Real.rpow_natCast ((k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) d,
              ← Real.rpow_mul (Nat.cast_nonneg _),
              ← Real.rpow_add (by exact_mod_cast hk₀_pos)]
            congr 1
            push_cast
            ring
          rw [h_k_exp]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          calc (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
                (B_h ^ (d - 1)) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
                B_4 ^ d * ((2 ^ d) ^ k₀) *
                ((C_A' ^ ((d : ℝ) / (K₀ : ℝ))) ^ k₀) *
                ((C ^ (4 * (K₀ + 1) * s)) ^ k₀) * Real.exp (C * C_exp) ^ k₀
            _ ≤ (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
                  (B_h ^ (d - 1)) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
                  (B_4 ^ d) ^ k₀ * ((2 ^ d) ^ k₀) *
                  ((C_A' ^ ((d : ℝ) / (K₀ : ℝ))) ^ k₀) *
                  ((C ^ (4 * (K₀ + 1) * s)) ^ k₀) * Real.exp (C * C_exp) ^ k₀ := by
                gcongr
            _ = (C_final / (2 ^ s)) ^ k₀ := by
                dsimp [C_final, B_h, B_4]
                rw [mul_div_cancel_right₀ _ (by positivity)]
                simp only [mul_pow]
  exact schneider_lang_contradiction hρ_pos hδ_pos hC_final_pos hM1 hk₀_ge_M
    (Nat.succ_pos _)
    (by dsimp [δ, ε, K₀] at hK₀_bound ⊢; linarith)
    (by
      have h_M₀_delta : (M₀ : ℝ) ^ δ ≤ (M : ℝ) ^ δ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_max_left _ _)) hδ_pos.le
      linarith)
    h_final_ineq

/-- **Schneider-Lang theorem (finiteness form)**: under the hypotheses of `schneider_lang`,
the set of points `w ∈ ℂ` where `f_i(w) ∈ K` for all `i` is finite. -/
theorem schneider_lang_finite {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {m : ℕ} (hm : 2 ≤ m) (Q : Fin m → MvPolynomial (Fin m) K)
    (f : Fin m → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (hODE : ∀ i z, deriv (f i) z = MvPolynomial.eval₂ σ (fun j => f j z) (Q i))
    (h_indep : AlgebraicIndependent ℂ (fun i : Fin 2 => f ⟨i, by omega⟩))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    {C₀ : ℝ}
    (h_bound₁ : ∀ z : ℂ, ‖f ⟨0, by omega⟩ z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ ρ₁))
    (h_bound₂ : ∀ z : ℂ, ‖f ⟨1, by omega⟩ z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ ρ₂)) :
    Set.Finite { w : ℂ | ∀ i : Fin m, ∃ y : K, σ y = f i w } := by
  by_contra h_inf
  obtain ⟨S, hS_sub, hS_card⟩ :=
    Set.Infinite.exists_subset_card_eq h_inf (Nat.floor ((ρ₁ + ρ₂) * (Module.finrank ℚ K : ℝ)) + 1)
  have h_le := schneider_lang σ hm Q f hf hODE h_indep hρ₁ hρ₂ h_bound₁ h_bound₂
    S (fun w hw => hS_sub hw)
  rw [hS_card] at h_le
  have h_lt : (ρ₁ + ρ₂) * (Module.finrank ℚ K : ℝ) <
      ((Nat.floor ((ρ₁ + ρ₂) * (Module.finrank ℚ K : ℝ)) + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  linarith

private lemma differentiableAt_eval₂ {K : Type*} [Field K] (σ : K →+* ℂ)
    {m : ℕ} (f : Fin m → ℂ → ℂ) {z : ℂ} (hf : ∀ i, DifferentiableAt ℂ (f i) z)
    (P : MvPolynomial (Fin m) K) :
    DifferentiableAt ℂ (fun w => MvPolynomial.eval₂ σ (fun i => f i w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.eval₂_C]
  | add P R hP hR =>
    simp only [MvPolynomial.eval₂_add]
    exact hP.add hR
  | mul_X P i hP =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hP.mul (hf i)

private lemma deriv_eval₂_eq_at {K : Type*} [Field K] (σ : K →+* ℂ)
    {m : ℕ} (Q : Fin m → MvPolynomial (Fin m) K) (f : Fin m → ℂ → ℂ)
    {z : ℂ} (hf : ∀ i, DifferentiableAt ℂ (f i) z)
    (hODE : ∀ i, deriv (f i) z = MvPolynomial.eval₂ σ (fun j => f j z) (Q i))
    (P : MvPolynomial (Fin m) K) :
    deriv (fun w => MvPolynomial.eval₂ σ (fun i => f i w) P) z =
      MvPolynomial.eval₂ σ (fun i => f i z) (odeDeriv Q P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [odeDeriv, MvPolynomial.eval₂_C]
  | add P R hP hR =>
    have hP_diff := differentiableAt_eval₂ σ f hf P
    have hR_diff := differentiableAt_eval₂ σ f hf R
    simp only [MvPolynomial.eval₂_add, map_add]
    have h_fn : (fun w => MvPolynomial.eval₂ σ (fun i => f i w) P +
        MvPolynomial.eval₂ σ (fun i => f i w) R) =
        (fun w => MvPolynomial.eval₂ σ (fun i => f i w) P) +
        (fun w => MvPolynomial.eval₂ σ (fun i => f i w) R) := rfl
    rw [h_fn, deriv_add hP_diff hR_diff, hP, hR]
  | mul_X P i hP =>
    have hP_diff := differentiableAt_eval₂ σ f hf P
    have hfi_diff := hf i
    have h_lhs : deriv (fun w => MvPolynomial.eval₂ σ (fun j => f j w) (P * MvPolynomial.X i)) z =
        MvPolynomial.eval₂ σ (fun j => f j z) (odeDeriv Q P) * f i z +
        MvPolynomial.eval₂ σ (fun j => f j z) P *
          MvPolynomial.eval₂ σ (fun j => f j z) (Q i) := by
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      rw [show (fun w => MvPolynomial.eval₂ σ (fun j => f j w) P * f i w) =
          (fun w => MvPolynomial.eval₂ σ (fun j => f j w) P) * f i from rfl]
      rw [deriv_mul hP_diff hfi_diff, hP, hODE i]
    have h_rhs : odeDeriv Q (P * MvPolynomial.X i) =
        odeDeriv Q P * MvPolynomial.X i + P * Q i := by
      dsimp [odeDeriv]
      have h_term : ∀ j : Fin m,
          MvPolynomial.pderiv j (P * MvPolynomial.X i) * Q j =
          (MvPolynomial.pderiv j P * Q j) * MvPolynomial.X i +
            (if i = j then P * Q i else 0) := by
        intro j
        rw [Derivation.leibniz, MvPolynomial.pderiv_X]
        by_cases hij : i = j
        · subst hij
          simp only [Pi.single_eq_same, ↓reduceIte, smul_eq_mul, mul_one, add_mul]
          ring
        · simp only [Pi.single_apply, hij, ↓reduceIte, smul_eq_mul, mul_zero, zero_add, add_zero]
          ring
      simp_rw [h_term, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp [Finset.sum_ite_eq]
    rw [h_lhs, h_rhs, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X]

private lemma iteratedDeriv_eval₂_eq_on {K : Type*} [Field K] (σ : K →+* ℂ)
    {m : ℕ} (Q : Fin m → MvPolynomial (Fin m) K) (f : Fin m → ℂ → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hODE : ∀ i, ∀ z ∈ U, deriv (f i) z = MvPolynomial.eval₂ σ (fun j => f j z) (Q i))
    (k : ℕ) (P : MvPolynomial (Fin m) K) {z : ℂ} (hz : z ∈ U) :
    iteratedDeriv k (fun w => MvPolynomial.eval₂ σ (fun i => f i w) P) z =
      MvPolynomial.eval₂ σ (fun i => f i z) ((odeDeriv Q)^[k] P) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    have h_ev : (fun w => iteratedDeriv k (fun u => MvPolynomial.eval₂ σ (fun i => f i u) P) w) =ᶠ[𝓝 z]
        (fun w => MvPolynomial.eval₂ σ (fun i => f i w) ((odeDeriv Q)^[k] P)) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih hw
    rw [h_ev.deriv_eq]
    exact deriv_eval₂_eq_at σ Q f (fun i => (hf i).differentiableAt (hU.mem_nhds hz))
      (fun i => hODE i z hz) ((odeDeriv Q)^[k] P)

private lemma mero_M_R_bound {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {m : ℕ} (hm : 2 ≤ m) (g : Fin m → ℂ → ℂ) (h : ℂ → ℂ)
    {L₁ L₂ : ℕ} (ξ : Fin L₁ × Fin L₂ → 𝓞 K) {ρ C R max_ξ : ℝ}
    (hC_pos : 0 < C) (h_max_ξ_pos : 0 < max_ξ)
    (hξ_house : ∀ l, house (ξ l : K) ≤ max_ξ)
    (h_bh : ∀ z : ℂ, ‖h z‖ ≤ C * Real.exp (C * ‖z‖ ^ ρ))
    (h_b₁ : ∀ z : ℂ, ‖g ⟨0, by omega⟩ z‖ ≤ C * Real.exp (C * ‖z‖ ^ ρ))
    (h_b₂ : ∀ z : ℂ, ‖g ⟨1, by omega⟩ z‖ ≤ C * Real.exp (C * ‖z‖ ^ ρ))
    (z : ℂ) (hz : ‖z‖ = R) :
    ‖∑ l : Fin L₁ × Fin L₂,
        σ (ξ l : K) * g ⟨0, by omega⟩ z ^ l.1.1 * g ⟨1, by omega⟩ z ^ l.2.1 *
          h z ^ (L₁ + L₂ - l.1.1 - l.2.1)‖ ≤
      ((L₁ * L₂ : ℕ) : ℝ) * max_ξ * C ^ (L₁ + L₂) * Real.exp (C * R ^ ρ) ^ (L₁ + L₂) := by
  refine (norm_sum_le _ _).trans ?_
  have h_term_le : ∀ l : Fin L₁ × Fin L₂,
      ‖σ (ξ l : K) * g ⟨0, by omega⟩ z ^ l.1.1 * g ⟨1, by omega⟩ z ^ l.2.1 *
        h z ^ (L₁ + L₂ - l.1.1 - l.2.1)‖ ≤
      max_ξ * C ^ (L₁ + L₂) * Real.exp (C * R ^ ρ) ^ (L₁ + L₂) := by
    intro l
    simp only [norm_mul, norm_pow]
    have h_norm_ξ : ‖σ (ξ l : K)‖ ≤ max_ξ :=
      (NumberField.norm_embedding_le_house (ξ l : K) σ).trans (hξ_house l)
    have h_norm_0 : ‖g ⟨0, by omega⟩ z‖ ≤ C * Real.exp (C * R ^ ρ) := by
      rw [← hz]; exact h_b₁ z
    have h_norm_1 : ‖g ⟨1, by omega⟩ z‖ ≤ C * Real.exp (C * R ^ ρ) := by
      rw [← hz]; exact h_b₂ z
    have h_norm_h : ‖h z‖ ≤ C * Real.exp (C * R ^ ρ) := by
      rw [← hz]; exact h_bh z
    have h_split_exp : l.1.1 + l.2.1 + (L₁ + L₂ - l.1.1 - l.2.1) = L₁ + L₂ := by omega
    have h_p0 : ‖g ⟨0, by omega⟩ z‖ ^ l.1.1 ≤ (C * Real.exp (C * R ^ ρ)) ^ l.1.1 :=
      pow_le_pow_left₀ (norm_nonneg _) h_norm_0 _
    have h_p1 : ‖g ⟨1, by omega⟩ z‖ ^ l.2.1 ≤ (C * Real.exp (C * R ^ ρ)) ^ l.2.1 :=
      pow_le_pow_left₀ (norm_nonneg _) h_norm_1 _
    have h_ph : ‖h z‖ ^ (L₁ + L₂ - l.1.1 - l.2.1) ≤
        (C * Real.exp (C * R ^ ρ)) ^ (L₁ + L₂ - l.1.1 - l.2.1) :=
      pow_le_pow_left₀ (norm_nonneg _) h_norm_h _
    have h_base_nn : 0 ≤ C * Real.exp (C * R ^ ρ) := mul_nonneg hC_pos.le (Real.exp_pos _).le
    calc ‖σ (ξ l : K)‖ * ‖g ⟨0, by omega⟩ z‖ ^ l.1.1 * ‖g ⟨1, by omega⟩ z‖ ^ l.2.1 *
          ‖h z‖ ^ (L₁ + L₂ - l.1.1 - l.2.1)
      _ ≤ max_ξ * (C * Real.exp (C * R ^ ρ)) ^ l.1.1 *
            (C * Real.exp (C * R ^ ρ)) ^ l.2.1 *
            (C * Real.exp (C * R ^ ρ)) ^ (L₁ + L₂ - l.1.1 - l.2.1) :=
          mul_le_mul (mul_le_mul (mul_le_mul h_norm_ξ h_p0 (pow_nonneg (norm_nonneg _) _) h_max_ξ_pos.le)
            h_p1 (pow_nonneg (norm_nonneg _) _)
            (mul_nonneg h_max_ξ_pos.le (pow_nonneg h_base_nn _)))
            h_ph (pow_nonneg (norm_nonneg _) _)
            (mul_nonneg (mul_nonneg h_max_ξ_pos.le (pow_nonneg h_base_nn _)) (pow_nonneg h_base_nn _))
      _ = max_ξ * (C * Real.exp (C * R ^ ρ)) ^ (l.1.1 + l.2.1 + (L₁ + L₂ - l.1.1 - l.2.1)) := by
          simp only [pow_add]; ring
      _ = max_ξ * C ^ (L₁ + L₂) * Real.exp (C * R ^ ρ) ^ (L₁ + L₂) := by
          rw [h_split_exp, mul_pow]; ring
  calc ∑ l : Fin L₁ × Fin L₂,
        ‖σ (ξ l : K) * g ⟨0, by omega⟩ z ^ l.1.1 * g ⟨1, by omega⟩ z ^ l.2.1 *
          h z ^ (L₁ + L₂ - l.1.1 - l.2.1)‖
    _ ≤ ∑ _l : Fin L₁ × Fin L₂,
          max_ξ * C ^ (L₁ + L₂) * Real.exp (C * R ^ ρ) ^ (L₁ + L₂) :=
        Finset.sum_le_sum fun l _ => h_term_le l
    _ = ((L₁ * L₂ : ℕ) : ℝ) * max_ξ * C ^ (L₁ + L₂) * Real.exp (C * R ^ ρ) ^ (L₁ + L₂) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

private lemma mero_house_γ {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (Q : Fin m → MvPolynomial (Fin m) K) (d_val d_Q : 𝓞 K)
    (y : Fin m → K) (P_poly : MvPolynomial (Fin m) K) (γ : 𝓞 K)
    {C_deg k₀ N₀ : ℕ} {H Y q max_ξ : ℝ}
    (hY1 : 1 ≤ Y) (hH1 : 1 ≤ H) (hH_bound : ∑ i : Fin m, polyHouse (Q i) ≤ H)
    (hY_bound : ∀ i, house (y i) ≤ Y)
    (hd_val_house1 : 1 ≤ house (d_val : K))
    (hq_nn : 0 ≤ q) (hmax_nn : 0 ≤ max_ξ)
    (hN₀_le : N₀ ≤ C_deg * k₀)
    (h_deg_it : ((odeDeriv Q)^[k₀] P_poly).totalDegree ≤ C_deg * k₀)
    (h_deg_sub : P_poly.totalDegree + k₀ * Finset.univ.sup (fun i => (Q i).totalDegree) ≤ C_deg * k₀)
    (h_polyHouse_P : polyHouse P_poly ≤ q * max_ξ)
    (hγ : (γ : K) = (d_val : K) ^ N₀ * (d_Q : K) ^ k₀ *
      MvPolynomial.eval₂ (RingHom.id K) y ((odeDeriv Q)^[k₀] P_poly)) :
    house (γ : K) ≤
      (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ k₀ *
        (k₀ : ℝ) ^ k₀ * (q * max_ξ) := by
  rw [hγ]
  have h_house_eval := house_eval₂_le ((odeDeriv Q)^[k₀] P_poly) y hY1 hY_bound
  have h_pHouse_it : polyHouse ((odeDeriv Q)^[k₀] P_poly) ≤
      ((C_deg : ℝ) * k₀ * H) ^ k₀ * (q * max_ξ) := by
    refine (polyHouse_iterated_odeDeriv_le Q k₀ P_poly).trans ?_
    have h_deg_sub_R : ((P_poly.totalDegree + k₀ * Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) ≤
        (C_deg : ℝ) * k₀ := by
      exact_mod_cast h_deg_sub
    have h_sum_nn : 0 ≤ ∑ i : Fin m, polyHouse (Q i) :=
      Finset.sum_nonneg fun _ _ => polyHouse_nonneg _
    have h_fac_le : (((P_poly.totalDegree + k₀ * Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) : ℝ) *
          ∑ i : Fin m, polyHouse (Q i)) ^ k₀ ≤ ((C_deg : ℝ) * k₀ * H) ^ k₀ :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) h_sum_nn)
        (mul_le_mul h_deg_sub_R hH_bound h_sum_nn (by positivity)) k₀
    exact mul_le_mul h_fac_le h_polyHouse_P (polyHouse_nonneg _) (by positivity)
  have h_dval_pow : house (d_val : K) ^ N₀ ≤ (house (d_val : K) ^ C_deg) ^ k₀ := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hd_val_house1 hN₀_le
  have h_Y_pow : Y ^ ((odeDeriv Q)^[k₀] P_poly).totalDegree ≤ (Y ^ C_deg) ^ k₀ := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hY1 h_deg_it
  have h_nn_d : 0 ≤ house (d_val : K) ^ N₀ * house (d_Q : K) ^ k₀ :=
    mul_nonneg (pow_nonneg (house_nonneg _) _) (pow_nonneg (house_nonneg _) _)
  have h_nn_d' : 0 ≤ (house (d_val : K) ^ C_deg) ^ k₀ * house (d_Q : K) ^ k₀ :=
    mul_nonneg (pow_nonneg (pow_nonneg (house_nonneg _) _) _) (pow_nonneg (house_nonneg _) _)
  have h_nn_C : 0 ≤ (C_deg : ℝ) * (k₀ : ℝ) * H :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (zero_le_one.trans hH1)
  calc house ((d_val : K) ^ N₀ * (d_Q : K) ^ k₀ *
        MvPolynomial.eval₂ (RingHom.id K) y ((odeDeriv Q)^[k₀] P_poly))
    _ ≤ house ((d_val : K) ^ N₀ * (d_Q : K) ^ k₀) *
          house (MvPolynomial.eval₂ (RingHom.id K) y ((odeDeriv Q)^[k₀] P_poly)) :=
        house_mul_le _ _
    _ ≤ (house (d_val : K) ^ N₀ * house (d_Q : K) ^ k₀) *
          (polyHouse ((odeDeriv Q)^[k₀] P_poly) * Y ^ ((odeDeriv Q)^[k₀] P_poly).totalDegree) := by
        refine mul_le_mul ((house_mul_le _ _).trans ?_) h_house_eval (house_nonneg _) h_nn_d
        rw [house_pow, house_pow]
    _ ≤ ((house (d_val : K) ^ C_deg) ^ k₀ * house (d_Q : K) ^ k₀) *
          ((((C_deg : ℝ) * k₀ * H) ^ k₀ * (q * max_ξ)) * (Y ^ C_deg) ^ k₀) := by
        refine mul_le_mul (mul_le_mul h_dval_pow le_rfl (pow_nonneg (house_nonneg _) _)
          (pow_nonneg (pow_nonneg (house_nonneg _) _) _))
          (mul_le_mul h_pHouse_it h_Y_pow (pow_nonneg (zero_le_one.trans hY1) _)
            (mul_nonneg (pow_nonneg h_nn_C _) (mul_nonneg hq_nn hmax_nn)))
          (mul_nonneg (polyHouse_nonneg _) (pow_nonneg (zero_le_one.trans hY1) _)) h_nn_d'
    _ = (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ k₀ *
          (k₀ : ℝ) ^ k₀ * (q * max_ξ) := by
        simp only [mul_pow]; ring

private lemma mero_exp_bound {R ρ C C_exp : ℝ} {L₁ L₂ N_q k₀ K₀ s : ℕ}
    (hρ : 0 ≤ ρ) (hρ_pos : 0 < ρ) (hR_pos : 0 < R) (hC_pos : 0 < C)
    (hR_le_2k : R ≤ 2 * (k₀ : ℝ) ^ (1 / (2 * ρ)))
    (hL₁_le : (L₁ : ℝ) ≤ 2 * (N_q : ℝ) ^ (1 / 2 : ℝ))
    (hL₂_eq : L₂ = L₁)
    (hs_pos : 0 < s) (hk₀_pos : 0 < k₀) (hNq_le : (N_q : ℝ) ≤ ((K₀ : ℝ) + 1) * s * (k₀ : ℝ))
    (hC_exp : C_exp = 4 * 2 ^ ρ * ((K₀ : ℝ) + 1) * s) :
    Real.exp (C * R ^ ρ) ^ (L₁ + L₂) ≤ Real.exp (C * C_exp) ^ k₀ := by
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have h_pow1 : R ^ ρ ≤ 2 ^ ρ * (k₀ : ℝ) ^ (1 / 2 : ℝ) := by
    calc R ^ ρ
      _ ≤ (2 * (k₀ : ℝ) ^ (1 / (2 * ρ))) ^ ρ := Real.rpow_le_rpow hR_pos.le hR_le_2k hρ
      _ = 2 ^ ρ * ((k₀ : ℝ) ^ (1 / (2 * ρ))) ^ ρ :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = 2 ^ ρ * (k₀ : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 2
          field_simp [hρ_pos.ne']
  have h_Nq_le_k : (N_q : ℝ) ^ (1 / 2 : ℝ) * (k₀ : ℝ) ^ (1 / 2 : ℝ) ≤
      ((K₀ : ℝ) + 1) * s * (k₀ : ℝ) := by
    calc (N_q : ℝ) ^ (1 / 2 : ℝ) * (k₀ : ℝ) ^ (1 / 2 : ℝ)
      _ ≤ (((K₀ : ℝ) + 1) * s * (k₀ : ℝ)) ^ (1 / 2 : ℝ) *
            (((K₀ : ℝ) + 1) * s * (k₀ : ℝ)) ^ (1 / 2 : ℝ) := by
          gcongr
          exact le_mul_of_one_le_left (Nat.cast_nonneg _)
            (one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hs_pos))
      _ = ((K₀ : ℝ) + 1) * s * (k₀ : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
  calc ((L₁ + L₂ : ℕ) : ℝ) * (C * R ^ ρ)
    _ ≤ (4 * (N_q : ℝ) ^ (1 / 2 : ℝ)) * (C * (2 ^ ρ * (k₀ : ℝ) ^ (1 / 2 : ℝ))) := by
        have hL12 : ((L₁ + L₂ : ℕ) : ℝ) ≤ 4 * (N_q : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hL₂_eq]; push_cast; linarith [hL₁_le]
        exact mul_le_mul hL12 (mul_le_mul_of_nonneg_left h_pow1 hC_pos.le) (by positivity) (by positivity)
    _ = C * (4 * 2 ^ ρ) * ((N_q : ℝ) ^ (1 / 2 : ℝ) * (k₀ : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ C * (4 * 2 ^ ρ) * (((K₀ : ℝ) + 1) * s * (k₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left h_Nq_le_k (by positivity)
    _ = (k₀ : ℝ) * (C * C_exp) := by rw [hC_exp]; ring

private lemma mero_final_ineq {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (d_val d_Q : 𝓞 K) (γ : 𝓞 K) (F F₀ : ℂ → ℂ) (S : Finset ℂ) (z₀ : ℂ)
    {d s K₀ C_deg M k₀ N₀ L₁ L₂ q : ℕ}
    {ρ C_exp C C_A' C_h_inv R R_S H Y c₁ max_ξ M_R C_final : ℝ}
    (hd_pos : 0 < d) (hs_pos : 0 < s)
    (hk₀_ge_M : M ≤ k₀) (hk₀_pos : 0 < k₀)
    (hC1 : 1 ≤ C) (hC_A'1 : 1 ≤ C_A') (hC_h_inv_1 : 1 ≤ C_h_inv) (hR_S1 : 1 ≤ R_S)
    (hH1 : 1 ≤ H) (hY1 : 1 ≤ Y) (hc₁1 : 1 ≤ c₁)
    (hR_pos : 0 < R) (h_max_ξ_pos : 0 < max_ξ)
    (hN₀_le : N₀ ≤ C_deg * k₀) (hL_sum_le : L₁ + L₂ ≤ 4 * (K₀ + 1) * s * M)
    (hR_ge : (k₀ : ℝ) ^ (1 / (2 * ρ)) ≤ R)
    (hM_R_eq : M_R = (q : ℝ) * max_ξ * C ^ (L₁ + L₂) * Real.exp (C * R ^ ρ) ^ (L₁ + L₂))
    (h_schwarz : ‖iteratedDeriv k₀ F z₀‖ * (R / 2) ^ (S.card * k₀) ≤
      ((k₀.factorial : ℝ) * ∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R)
    (hs_card : S.card = s)
    (h_norm_F₀ : ‖iteratedDeriv k₀ F₀ z₀‖ ≤ ‖iteratedDeriv k₀ F z₀‖ * C_h_inv ^ (L₁ + L₂))
    (h_eval_γ : σ (γ : K) = σ (d_val : K) ^ N₀ * σ (d_Q : K) ^ k₀ * iteratedDeriv k₀ F₀ z₀)
    (h_liouville : (1 : ℝ) ≤ ‖σ (γ : K)‖ * house (γ : K) ^ (d - 1))
    (h_house_γ : house (γ : K) ≤
      (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ k₀ *
        (k₀ : ℝ) ^ k₀ * ((q : ℝ) * max_ξ))
    (hC_final_eq : C_final =
      2 ^ s * (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) *
        (C_h_inv ^ (4 * (K₀ + 1) * s)) *
        (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ (d - 1) *
        max R_S 1 ^ s *
        (4 * ((K₀ : ℝ) + 1) * s * c₁) ^ d * 2 ^ d * C_A' ^ ((d : ℝ) / (K₀ : ℝ)) *
        C ^ (4 * (K₀ + 1) * s) * Real.exp (C * C_exp))
    (h_q_max_ξ : (q : ℝ) * max_ξ ≤
      (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)))
    (h_M_R_le : M_R ≤
      (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
        (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀)
    (h_prod_w : ∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀ ≤ (max R_S 1 ^ s) ^ k₀) :
    ((k₀ : ℝ) ^ (1 / (2 * ρ)) / 2) ^ (s * k₀) ≤
      (C_final / (2 ^ s)) ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
  have hM_R_nn : 0 ≤ M_R := by
    rw [hM_R_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_max_ξ_pos.le)
      (pow_nonneg (zero_le_one.trans hC1) _)) (pow_nonneg (Real.exp_pos _).le _)
  have h_lhs_le : ((k₀ : ℝ) ^ (1 / (2 * ρ)) / 2) ^ (s * k₀) ≤ (R / 2) ^ (s * k₀) := by
    gcongr
  refine h_lhs_le.trans ?_
  set B_h : ℝ := house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg
  set B_4 : ℝ := 4 * ((K₀ : ℝ) + 1) * s * c₁
  have hB_4_ge1 : 1 ≤ B_4 := by
    dsimp [B_4]
    have : (1 : ℝ) ≤ 4 * ((K₀ : ℝ) + 1) * s := by
      have h1 : 1 ≤ 4 * (K₀ + 1) * s := by
        have : 0 < K₀ + 1 := Nat.succ_pos K₀
        exact Nat.mul_pos (Nat.mul_pos (by norm_num) this) hs_pos
      exact_mod_cast h1
    exact one_le_mul_of_one_le_of_one_le this hc₁1
  have hB_h_nn : 0 ≤ B_h := by
    dsimp [B_h]
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (house_nonneg _) _) (house_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hH1))) (pow_nonneg (zero_le_one.trans hY1) _)
  have h_house_γ' : house (γ : K) ≤
      B_h ^ k₀ * (k₀ : ℝ) ^ k₀ * (B_4 * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ))) :=
    h_house_γ.trans (mul_le_mul_of_nonneg_left h_q_max_ξ
      (mul_nonneg (pow_nonneg hB_h_nn _) (pow_nonneg (Nat.cast_nonneg _) _)))
  have h_Ch_pow : C_h_inv ^ (L₁ + L₂) ≤ (C_h_inv ^ (4 * (K₀ + 1) * s)) ^ k₀ := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hC_h_inv_1 (hL_sum_le.trans (Nat.mul_le_mul_left _ hk₀_ge_M))
  have h_schwarz' : ‖iteratedDeriv k₀ F z₀‖ * (R / 2) ^ (s * k₀) ≤
      ((k₀.factorial : ℝ) * ∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R := by
    simpa only [hs_card] using h_schwarz
  have h_fact_nn : 0 ≤ (k₀.factorial : ℝ) := Nat.cast_nonneg _
  have h_prod_nn : 0 ≤ ∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀ :=
    Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
  have h_Ch_nn : 0 ≤ C_h_inv ^ (L₁ + L₂) := pow_nonneg (zero_le_one.trans hC_h_inv_1) _
  have h_d_nn : 0 ≤ max ‖σ (d_val : K)‖ 1 ^ (C_deg * k₀) * max ‖σ (d_Q : K)‖ 1 ^ k₀ :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
      (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
  have h_R2_nn : 0 ≤ (R / 2) ^ (s * k₀) := pow_nonneg (div_nonneg hR_pos.le zero_le_two) _
  have h_MR_ub_nn : 0 ≤ B_4 * 2 ^ k₀ * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
      (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hB_4_ge1)
      (pow_nonneg zero_le_two _))
      (Real.rpow_nonneg (mul_nonneg (zero_le_one.trans hC_A'1) (Nat.cast_nonneg _)) _))
      (pow_nonneg (pow_nonneg (zero_le_one.trans hC1) _) _))
      (pow_nonneg (Real.exp_pos _).le _)
  calc (R / 2) ^ (s * k₀)
    _ ≤ (‖σ (γ : K)‖ * house (γ : K) ^ (d - 1)) * (R / 2) ^ (s * k₀) :=
        le_mul_of_one_le_left h_R2_nn h_liouville
    _ = ‖σ (d_val : K)‖ ^ N₀ * ‖σ (d_Q : K)‖ ^ k₀ *
          (‖iteratedDeriv k₀ F₀ z₀‖ * (R / 2) ^ (s * k₀)) * house (γ : K) ^ (d - 1) := by
        rw [h_eval_γ, norm_mul, norm_mul, norm_pow, norm_pow]; ring
    _ ≤ (max ‖σ (d_val : K)‖ 1 ^ (C_deg * k₀) * max ‖σ (d_Q : K)‖ 1 ^ k₀) *
          ((k₀.factorial : ℝ) * (∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R * C_h_inv ^ (L₁ + L₂)) *
          house (γ : K) ^ (d - 1) := by
        have h_n1 : ‖σ (d_val : K)‖ ^ N₀ ≤ max ‖σ (d_val : K)‖ 1 ^ (C_deg * k₀) :=
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _).trans
            (pow_le_pow_right₀ (le_max_right _ _) hN₀_le)
        have h_n2 : ‖σ (d_Q : K)‖ ^ k₀ ≤ max ‖σ (d_Q : K)‖ 1 ^ k₀ :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
        have h_F₀_schwarz : ‖iteratedDeriv k₀ F₀ z₀‖ * (R / 2) ^ (s * k₀) ≤
            (k₀.factorial : ℝ) * (∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R * C_h_inv ^ (L₁ + L₂) := by
          calc ‖iteratedDeriv k₀ F₀ z₀‖ * (R / 2) ^ (s * k₀)
            _ ≤ (‖iteratedDeriv k₀ F z₀‖ * C_h_inv ^ (L₁ + L₂)) * (R / 2) ^ (s * k₀) := by gcongr
            _ = (‖iteratedDeriv k₀ F z₀‖ * (R / 2) ^ (s * k₀)) * C_h_inv ^ (L₁ + L₂) := by ring
            _ ≤ ((k₀.factorial : ℝ) * (∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R) *
                  C_h_inv ^ (L₁ + L₂) := by gcongr
            _ = (k₀.factorial : ℝ) * (∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R *
                  C_h_inv ^ (L₁ + L₂) := by ring
        refine mul_le_mul (mul_le_mul (mul_le_mul h_n1 h_n2 (pow_nonneg (norm_nonneg _) _)
          (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _))
          h_F₀_schwarz (mul_nonneg (norm_nonneg _) h_R2_nn) h_d_nn)
          le_rfl (pow_nonneg (house_nonneg _) _)
          (mul_nonneg h_d_nn (mul_nonneg (mul_nonneg (mul_nonneg h_fact_nn h_prod_nn) hM_R_nn) h_Ch_nn))
    _ ≤ (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
          ((k₀ : ℝ) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
            (B_4 * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
              (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀) *
            (C_h_inv ^ (4 * (K₀ + 1) * s)) ^ k₀) *
          (B_h ^ k₀ * (k₀ : ℝ) ^ k₀ *
            (B_4 * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)))) ^ (d - 1) := by
        have h_fact : (k₀.factorial : ℝ) ≤ (k₀ : ℝ) ^ k₀ := by
          exact_mod_cast Nat.factorial_le_pow k₀
        have h_d_prod : max ‖σ (d_val : K)‖ 1 ^ (C_deg * k₀) * max ‖σ (d_Q : K)‖ 1 ^ k₀ =
            (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ := by
          rw [pow_mul, mul_pow]
        rw [h_d_prod]
        have h_inner : (k₀.factorial : ℝ) * (∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R *
              C_h_inv ^ (L₁ + L₂) ≤
            (k₀ : ℝ) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
              (B_4 * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
                (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀) *
              (C_h_inv ^ (4 * (K₀ + 1) * s)) ^ k₀ :=
          mul_le_mul (mul_le_mul (mul_le_mul h_fact h_prod_w h_prod_nn (pow_nonneg (Nat.cast_nonneg _) _))
            h_M_R_le hM_R_nn (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
              (pow_nonneg (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _) _)))
            h_Ch_pow h_Ch_nn
            (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
              (pow_nonneg (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _) _)) h_MR_ub_nn)
        refine mul_le_mul (mul_le_mul le_rfl h_inner
          (mul_nonneg (mul_nonneg (mul_nonneg h_fact_nn h_prod_nn) hM_R_nn) h_Ch_nn)
          (by rw [← h_d_prod]; exact h_d_nn))
          (pow_le_pow_left₀ (house_nonneg _) h_house_γ' (d - 1))
          (pow_nonneg (house_nonneg _) _)
          (mul_nonneg (by rw [← h_d_prod]; exact h_d_nn)
            (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
              (pow_nonneg (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _) _)) h_MR_ub_nn)
              (pow_nonneg (pow_nonneg (zero_le_one.trans hC_h_inv_1) _) _)))
    _ = (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
          (C_h_inv ^ (4 * (K₀ + 1) * s)) ^ k₀ *
          (B_h ^ (d - 1)) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
          B_4 ^ d * ((2 ^ d) ^ k₀) *
          ((C_A' ^ ((d : ℝ) / (K₀ : ℝ))) ^ k₀) *
          ((C ^ (4 * (K₀ + 1) * s)) ^ k₀) * Real.exp (C * C_exp) ^ k₀ *
          ((k₀ : ℝ) ^ (d * k₀) * ((k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ d) := by
        have hd_sub : (d - 1) + 1 = d := Nat.sub_add_cancel hd_pos
        have h_C_A'k : (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) =
            C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ)) :=
          Real.mul_rpow (zero_le_one.trans hC_A'1) (Nat.cast_nonneg _)
        have h_CA'_d : (C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ d = (C_A' ^ ((d : ℝ) / (K₀ : ℝ))) ^ k₀ := by
          rw [← Real.rpow_natCast (C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ))) d,
            ← Real.rpow_natCast (C_A' ^ ((d : ℝ) / (K₀ : ℝ))) k₀,
            ← Real.rpow_mul (zero_le_one.trans hC_A'1),
            ← Real.rpow_mul (zero_le_one.trans hC_A'1)]
          congr 1; ring
        have h_2d : (2 : ℝ) ^ k₀ * ((2 : ℝ) ^ k₀) ^ (d - 1) = (2 ^ d) ^ k₀ := by
          rw [mul_comm ((2 : ℝ) ^ k₀), ← pow_succ, hd_sub, ← pow_mul, mul_comm, pow_mul]
        have h_B4d : B_4 * B_4 ^ (d - 1) = B_4 ^ d := by
          rw [mul_comm B_4, ← pow_succ, hd_sub]
        have h_kd : (k₀ : ℝ) ^ k₀ * ((k₀ : ℝ) ^ k₀) ^ (d - 1) = (k₀ : ℝ) ^ (d * k₀) := by
          rw [mul_comm ((k₀ : ℝ) ^ k₀), ← pow_succ, hd_sub, ← pow_mul, mul_comm]
        have h_Bh : (B_h ^ k₀) ^ (d - 1) = (B_h ^ (d - 1)) ^ k₀ := by
          rw [← pow_mul, mul_comm, pow_mul]
        calc (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
              ((k₀ : ℝ) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
                (B_4 * 2 ^ k₀ * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
                  (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀) *
                (C_h_inv ^ (4 * (K₀ + 1) * s)) ^ k₀) *
              (B_h ^ k₀ * (k₀ : ℝ) ^ k₀ *
                (B_4 * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)))) ^ (d - 1)
          _ = (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
                (C_h_inv ^ (4 * (K₀ + 1) * s)) ^ k₀ *
                (B_h ^ k₀) ^ (d - 1) * (max R_S 1 ^ s) ^ k₀ *
                (B_4 * B_4 ^ (d - 1)) * (2 ^ k₀ * (2 ^ k₀) ^ (d - 1)) *
                ((C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ (d - 1) *
                  (C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ)))) *
                (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀ *
                ((k₀ : ℝ) ^ k₀ * ((k₀ : ℝ) ^ k₀) ^ (d - 1)) := by
              simp only [mul_pow, h_C_A'k]; ring
          _ = (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
                (C_h_inv ^ (4 * (K₀ + 1) * s)) ^ k₀ *
                (B_h ^ (d - 1)) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
                B_4 ^ d * ((2 ^ d) ^ k₀) *
                ((C_A' ^ ((d : ℝ) / (K₀ : ℝ))) ^ k₀) *
                ((C ^ (4 * (K₀ + 1) * s)) ^ k₀) * Real.exp (C * C_exp) ^ k₀ *
                ((k₀ : ℝ) ^ (d * k₀) * ((k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ d) := by
              rw [h_Bh, h_B4d, h_2d, h_kd, ← pow_succ _ (d - 1), hd_sub,
                mul_pow (C_A' ^ ((k₀ : ℝ) / (K₀ : ℝ))) ((k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) d,
                h_CA'_d]; ring
    _ ≤ (C_final / (2 ^ s)) ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
        have h_B4_pow : B_4 ^ d ≤ (B_4 ^ d) ^ k₀ :=
          le_self_pow₀ (one_le_pow₀ hB_4_ge1) hk₀_pos.ne'
        have h_k_exp : (k₀ : ℝ) ^ (d * k₀) * ((k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) ^ d =
            (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) := by
          rw [← Real.rpow_natCast (k₀ : ℝ) (d * k₀),
            ← Real.rpow_natCast ((k₀ : ℝ) ^ ((k₀ : ℝ) / (K₀ : ℝ))) d,
            ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_add (by exact_mod_cast hk₀_pos)]
          congr 1; push_cast; ring
        rw [h_k_exp]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        calc (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
              (C_h_inv ^ (4 * (K₀ + 1) * s)) ^ k₀ *
              (B_h ^ (d - 1)) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
              B_4 ^ d * ((2 ^ d) ^ k₀) *
              ((C_A' ^ ((d : ℝ) / (K₀ : ℝ))) ^ k₀) *
              ((C ^ (4 * (K₀ + 1) * s)) ^ k₀) * Real.exp (C * C_exp) ^ k₀
          _ ≤ (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) ^ k₀ *
                (C_h_inv ^ (4 * (K₀ + 1) * s)) ^ k₀ *
                (B_h ^ (d - 1)) ^ k₀ * (max R_S 1 ^ s) ^ k₀ *
                (B_4 ^ d) ^ k₀ * ((2 ^ d) ^ k₀) *
                ((C_A' ^ ((d : ℝ) / (K₀ : ℝ))) ^ k₀) *
                ((C ^ (4 * (K₀ + 1) * s)) ^ k₀) * Real.exp (C * C_exp) ^ k₀ := by gcongr
          _ = (C_final / (2 ^ s)) ^ k₀ := by
              rw [hC_final_eq]
              dsimp [B_h, B_4]
              rw [div_pow, eq_div_iff (pow_ne_zero _ (pow_ne_zero s two_ne_zero))]
              simp only [mul_pow]
              ring

private lemma mero_q_max_xi {K₀ s M k₀ q : ℕ} {c₁ C_A' max_ξ : ℝ}
    (hk₀_ge_M : M ≤ k₀) (hM1 : 1 ≤ M) (hc₁1 : 1 ≤ c₁) (hC_A'1 : 1 ≤ C_A')
    (h_max_ξ_pos : 0 < max_ξ)
    (hq_le : (q : ℝ) ≤ 4 * ((K₀ : ℝ) + 1) * s * (M : ℝ))
    (h_max_ξ_eq : max_ξ = c₁ * ((C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ)))) :
    (q : ℝ) * max_ξ ≤
      (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) := by
  have h4_nn : 0 ≤ 4 * ((K₀ : ℝ) + 1) * s :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
      (Nat.cast_nonneg _)
  have hq_2pow : (q : ℝ) ≤ 4 * ((K₀ : ℝ) + 1) * s * (2 : ℝ) ^ k₀ := by
    have hM_2pow : (M : ℝ) ≤ (2 : ℝ) ^ k₀ := by
      have h1 : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
      have h2 : 2 ^ M ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀_ge_M
      exact_mod_cast h1.trans h2
    have h_Nq_2 : 4 * ((K₀ : ℝ) + 1) * s * (M : ℝ) ≤ 4 * ((K₀ : ℝ) + 1) * s * (2 : ℝ) ^ k₀ :=
      mul_le_mul_of_nonneg_left hM_2pow h4_nn
    linarith [hq_le, h_Nq_2]
  have h_max_ξ_k : max_ξ ≤ c₁ * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) := by
    rw [h_max_ξ_eq]
    have h_M1_R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have h_base_1 : 1 ≤ C_A' * (M : ℝ) := one_le_mul_of_one_le_of_one_le hC_A'1 h_M1_R
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc₁1)
    calc (C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ))
      _ ≤ (C_A' * (k₀ : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans hC_A'1) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hk₀_ge_M) (zero_le_one.trans hC_A'1))
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ ≤ (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (h_base_1.trans (mul_le_mul_of_nonneg_left
            (by exact_mod_cast hk₀_ge_M) (zero_le_one.trans hC_A'1)))
            (div_le_div_of_nonneg_right (by exact_mod_cast hk₀_ge_M) (Nat.cast_nonneg _))
  calc (q : ℝ) * max_ξ
    _ ≤ (4 * ((K₀ : ℝ) + 1) * s * (2 : ℝ) ^ k₀) *
          (c₁ * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ))) :=
        mul_le_mul hq_2pow h_max_ξ_k h_max_ξ_pos.le (mul_nonneg h4_nn (pow_nonneg zero_le_two _))
    _ = (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) *
          (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) := by ring

private lemma mero_final_contradiction {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (d_val d_Q : 𝓞 K) (γ : 𝓞 K) (F F₀ : ℂ → ℂ) (S : Finset ℂ) (z₀ : ℂ)
    {d s K₀ C_deg M M₀ k₀ N₀ L₁ L₂ q : ℕ}
    {ρ δ C_exp C C_A' C_h_inv R R_S H Y c₁ max_ξ M_R C_final : ℝ}
    (h2ρ_pos : 0 < 2 * ρ) (hδ_pos : 0 < δ) (hd_pos : 0 < d) (hs_pos : 0 < s)
    (hM1 : 1 ≤ M) (hk₀_ge_M : M ≤ k₀) (hk₀_pos : 0 < k₀) (hK₀_pos : 0 < K₀)
    (hC1 : 1 ≤ C) (hC_A'1 : 1 ≤ C_A') (hC_h_inv_1 : 1 ≤ C_h_inv) (hR_S1 : 1 ≤ R_S)
    (hH1 : 1 ≤ H) (hY1 : 1 ≤ Y) (hc₁1 : 1 ≤ c₁)
    (hR_pos : 0 < R) (h_max_ξ_pos : 0 < max_ξ) (hC_final_pos : 0 < C_final)
    (h_diff_pos : δ < (s : ℝ) / (2 * ρ) - ((d : ℝ) + (d : ℝ) / (K₀ : ℝ)))
    (hM₀_gt : 2 ^ s * C_final < (M₀ : ℝ) ^ δ) (hM₀_le : M₀ ≤ M)
    (hN₀_le : N₀ ≤ C_deg * k₀) (hL_sum_le : L₁ + L₂ ≤ 4 * (K₀ + 1) * s * M)
    (hq_le : (q : ℝ) ≤ 4 * ((K₀ : ℝ) + 1) * s * (M : ℝ))
    (hS_norm : ∀ w ∈ S, ‖w‖ ≤ R_S / 2) (hz₀ : z₀ ∈ S)
    (hR_ge : (k₀ : ℝ) ^ (1 / (2 * ρ)) ≤ R)
    (h_max_ξ_eq : max_ξ = c₁ * ((C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ))))
    (h_exp_bound : Real.exp (C * R ^ ρ) ^ (L₁ + L₂) ≤ Real.exp (C * C_exp) ^ k₀)
    (hM_R_eq : M_R = (q : ℝ) * max_ξ * C ^ (L₁ + L₂) * Real.exp (C * R ^ ρ) ^ (L₁ + L₂))
    (h_schwarz : ‖iteratedDeriv k₀ F z₀‖ * (R / 2) ^ (S.card * k₀) ≤
      ((k₀.factorial : ℝ) * ∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀) * M_R)
    (hs_card : S.card = s)
    (h_norm_F₀ : ‖iteratedDeriv k₀ F₀ z₀‖ ≤ ‖iteratedDeriv k₀ F z₀‖ * C_h_inv ^ (L₁ + L₂))
    (h_eval_γ : σ (γ : K) = σ (d_val : K) ^ N₀ * σ (d_Q : K) ^ k₀ * iteratedDeriv k₀ F₀ z₀)
    (h_liouville : (1 : ℝ) ≤ ‖σ (γ : K)‖ * house (γ : K) ^ (d - 1))
    (h_house_γ : house (γ : K) ≤
      (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ k₀ *
        (k₀ : ℝ) ^ k₀ * ((q : ℝ) * max_ξ))
    (hC_final_eq : C_final =
      2 ^ s * (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) *
        (C_h_inv ^ (4 * (K₀ + 1) * s)) *
        (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ (d - 1) *
        max R_S 1 ^ s *
        (4 * ((K₀ : ℝ) + 1) * s * c₁) ^ d * 2 ^ d * C_A' ^ ((d : ℝ) / (K₀ : ℝ)) *
        C ^ (4 * (K₀ + 1) * s) * Real.exp (C * C_exp)) :
    False := by
  have h_q_max_ξ : (q : ℝ) * max_ξ ≤
      (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) *
        (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) :=
    mero_q_max_xi hk₀_ge_M hM1 hc₁1 hC_A'1 h_max_ξ_pos hq_le h_max_ξ_eq
  have h_M_R_le : M_R ≤
      (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
        (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀ := by
    rw [hM_R_eq]
    have h_C_pow : C ^ (L₁ + L₂) ≤ (C ^ (4 * (K₀ + 1) * s)) ^ k₀ := by
      rw [← pow_mul]
      refine pow_le_pow_right₀ hC1 ?_
      exact hL_sum_le.trans (Nat.mul_le_mul_left _ hk₀_ge_M)
    have h4_nn : 0 ≤ 4 * ((K₀ : ℝ) + 1) * s * c₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
        (Nat.cast_nonneg _)) (zero_le_one.trans hc₁1)
    have h_ub_nn : 0 ≤ (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) *
        (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) :=
      mul_nonneg (mul_nonneg h4_nn (pow_nonneg zero_le_two _))
        (Real.rpow_nonneg (mul_nonneg (zero_le_one.trans hC_A'1) (Nat.cast_nonneg _)) _)
    calc (q : ℝ) * max_ξ * C ^ (L₁ + L₂) * Real.exp (C * R ^ ρ) ^ (L₁ + L₂)
      _ = ((q : ℝ) * max_ξ) * C ^ (L₁ + L₂) * Real.exp (C * R ^ ρ) ^ (L₁ + L₂) := by ring
      _ ≤ ((4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) *
            (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ))) *
            (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀ :=
          mul_le_mul (mul_le_mul h_q_max_ξ h_C_pow (pow_nonneg (zero_le_one.trans hC1) _) h_ub_nn)
            h_exp_bound (pow_nonneg (Real.exp_pos _).le _)
            (mul_nonneg h_ub_nn (pow_nonneg (pow_nonneg (zero_le_one.trans hC1) _) _))
      _ = (4 * ((K₀ : ℝ) + 1) * s * c₁) * (2 ^ k₀) * (C_A' * (k₀ : ℝ)) ^ ((k₀ : ℝ) / (K₀ : ℝ)) *
            (C ^ (4 * (K₀ + 1) * s)) ^ k₀ * Real.exp (C * C_exp) ^ k₀ := by ring
  have h_prod_w : ∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀ ≤ (max R_S 1 ^ s) ^ k₀ := by
    have h_each : ∀ w ∈ S.erase z₀, ‖z₀ - w‖ ≤ max R_S 1 := by
      intro w hw
      have hwS : w ∈ S := Finset.mem_of_mem_erase hw
      have h1 : ‖z₀ - w‖ ≤ ‖z₀‖ + ‖w‖ := norm_sub_le z₀ w
      exact (h1.trans (by linarith [hS_norm z₀ hz₀, hS_norm w hwS])).trans (le_max_left _ _)
    calc ∏ w ∈ S.erase z₀, ‖z₀ - w‖ ^ k₀
      _ ≤ ∏ _w ∈ S.erase z₀, (max R_S 1) ^ k₀ := by
          gcongr with w hw; exact h_each w hw
      _ = (max R_S 1) ^ ((S.erase z₀).card * k₀) := by
          rw [Finset.prod_const, ← pow_mul, mul_comm]
      _ ≤ (max R_S 1) ^ (s * k₀) := by
          gcongr
          · exact le_max_right _ _
          · rw [← hs_card]; exact Finset.card_erase_le
      _ = (max R_S 1 ^ s) ^ k₀ := by rw [pow_mul]
  have hM_R_nn_unused : True := trivial
  have h_final_ineq : ((k₀ : ℝ) ^ (1 / (2 * ρ)) / 2) ^ (s * k₀) ≤
      (C_final / (2 ^ s)) ^ k₀ * (k₀ : ℝ) ^ (((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) * (k₀ : ℝ)) :=
    mero_final_ineq σ d_val d_Q γ F F₀ S z₀ hd_pos hs_pos hk₀_ge_M hk₀_pos
      hC1 hC_A'1 hC_h_inv_1 hR_S1 hH1 hY1 hc₁1 hR_pos h_max_ξ_pos hN₀_le hL_sum_le
      hR_ge hM_R_eq h_schwarz hs_card h_norm_F₀ h_eval_γ h_liouville h_house_γ hC_final_eq
      h_q_max_ξ h_M_R_le h_prod_w
  exact schneider_lang_contradiction (ρ₁ := ρ) (ρ₂ := ρ)
    (by rw [← two_mul]; exact h2ρ_pos) hδ_pos hC_final_pos hM1 hk₀_ge_M
    hK₀_pos (by rw [← two_mul]; exact h_diff_pos)
    (by
      have h_M₀_delta : (M₀ : ℝ) ^ δ ≤ (M : ℝ) ^ δ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hM₀_le) hδ_pos.le
      linarith)
    (by rw [← two_mul]; exact h_final_ineq)

private lemma mero_xi_house_bound
    {K₀ s M L₁ L₂ : ℕ} {c₁ C_A C_A' : ℝ}
    (hs_pos : 0 < s) (hM1 : 1 ≤ M) (hc₁1 : 1 ≤ c₁) (hC_A_nn : 0 ≤ C_A) (hC_A'1 : 1 ≤ C_A')
    (hC_A'_ge : c₁ * (4 * ((K₀ : ℝ) + 1) * s) * 2 * C_A ≤ C_A')
    (hq_le_R : ((L₁ * L₂ : ℕ) : ℝ) ≤ 4 * ((K₀ : ℝ) + 1) * s * (M : ℝ))
    (hp_lt_q : s * M < L₁ * L₂)
    (hq_sub_p : K₀ * (s * M) ≤ L₁ * L₂ - s * M)
    (hK₀_pos : 0 < K₀)
    {x : ℝ}
    (hx : x ≤ c₁ * (c₁ * ((L₁ * L₂ : ℕ) : ℝ) * (C_A * (M : ℝ)) ^ M) ^
      (((s * M : ℕ) : ℝ) / (((L₁ * L₂ : ℕ) : ℝ) - ((s * M : ℕ) : ℝ)))) :
    x ≤ c₁ * (C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ)) := by
  refine hx.trans ?_
  have h_CA_M_nn : 0 ≤ (C_A * (M : ℝ)) ^ M :=
    pow_nonneg (mul_nonneg hC_A_nn (Nat.cast_nonneg _)) _
  have h4_nn : 0 ≤ 4 * ((K₀ : ℝ) + 1) * s :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
      (Nat.cast_nonneg _)
  have h_base : c₁ * ((L₁ * L₂ : ℕ) : ℝ) * (C_A * (M : ℝ)) ^ M ≤ (C_A' * (M : ℝ)) ^ M := by
    have hM_le_2pow : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self.le
    calc c₁ * ((L₁ * L₂ : ℕ) : ℝ) * (C_A * (M : ℝ)) ^ M
      _ ≤ c₁ * (4 * ((K₀ : ℝ) + 1) * s * (M : ℝ)) * (C_A * (M : ℝ)) ^ M := by
          gcongr
      _ ≤ c₁ * (4 * ((K₀ : ℝ) + 1) * s * (2 : ℝ) ^ M) * (C_A * (M : ℝ)) ^ M := by gcongr
      _ ≤ (c₁ * (4 * ((K₀ : ℝ) + 1) * s) * 2 * C_A * (M : ℝ)) ^ M := by
          have hc₁_pow : c₁ ≤ c₁ ^ M := le_self_pow₀ hc₁1 (by omega)
          have h4_pow : 4 * ((K₀ : ℝ) + 1) * s ≤ (4 * ((K₀ : ℝ) + 1) * s) ^ M :=
            le_self_pow₀ (by
              have h1 : 1 ≤ 4 * (K₀ + 1) * s :=
                Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos K₀)) hs_pos
              exact_mod_cast h1) (by omega)
          calc c₁ * (4 * ((K₀ : ℝ) + 1) * s * (2 : ℝ) ^ M) * (C_A * (M : ℝ)) ^ M
            _ = c₁ * (4 * ((K₀ : ℝ) + 1) * s) * (2 : ℝ) ^ M * (C_A * (M : ℝ)) ^ M := by ring
            _ ≤ c₁ ^ M * (4 * ((K₀ : ℝ) + 1) * s) ^ M * (2 : ℝ) ^ M * (C_A * (M : ℝ)) ^ M := by
                gcongr
            _ = (c₁ * (4 * ((K₀ : ℝ) + 1) * s) * 2 * C_A * (M : ℝ)) ^ M := by
                simp only [mul_pow]; ring
      _ ≤ (C_A' * (M : ℝ)) ^ M := by
          gcongr
  have h_pq_R : ((s * M : ℕ) : ℝ) < ((L₁ * L₂ : ℕ) : ℝ) := by exact_mod_cast hp_lt_q
  have h_exp : ((s * M : ℕ) : ℝ) / (((L₁ * L₂ : ℕ) : ℝ) - ((s * M : ℕ) : ℝ)) ≤ 1 / (K₀ : ℝ) := by
    rw [div_le_div_iff₀ (sub_pos.mpr h_pq_R) (by exact_mod_cast hK₀_pos), one_mul]
    have h1 : K₀ * (s * M) + (s * M) ≤ L₁ * L₂ := by omega
    have h2 : (K₀ : ℝ) * ((s * M : ℕ) : ℝ) + ((s * M : ℕ) : ℝ) ≤ ((L₁ * L₂ : ℕ) : ℝ) := by
      have h2' : ((K₀ * (s * M) + (s * M) : ℕ) : ℝ) ≤ ((L₁ * L₂ : ℕ) : ℝ) := by exact_mod_cast h1
      simpa only [Nat.cast_add, Nat.cast_mul] using h2'
    linarith
  have h_base1 : 1 ≤ (C_A' * (M : ℝ)) ^ M :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC_A'1 (by exact_mod_cast hM1))
  have h_exp_nn : 0 ≤ ((s * M : ℕ) : ℝ) / (((L₁ * L₂ : ℕ) : ℝ) - ((s * M : ℕ) : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr h_pq_R).le
  have h_lhs_nn : 0 ≤ c₁ * ((L₁ * L₂ : ℕ) : ℝ) * (C_A * (M : ℝ)) ^ M :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hc₁1) (Nat.cast_nonneg _)) h_CA_M_nn
  calc c₁ * (c₁ * ((L₁ * L₂ : ℕ) : ℝ) * (C_A * (M : ℝ)) ^ M) ^
          (((s * M : ℕ) : ℝ) / (((L₁ * L₂ : ℕ) : ℝ) - ((s * M : ℕ) : ℝ)))
    _ ≤ c₁ * ((C_A' * (M : ℝ)) ^ M) ^
          (((s * M : ℕ) : ℝ) / (((L₁ * L₂ : ℕ) : ℝ) - ((s * M : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_lhs_nn h_base h_exp_nn)
          (zero_le_one.trans hc₁1)
    _ ≤ c₁ * ((C_A' * (M : ℝ)) ^ M) ^ (1 / (K₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h_base1 h_exp)
          (zero_le_one.trans hc₁1)
    _ = c₁ * (C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (zero_le_one.trans hC_A'1) (Nat.cast_nonneg _)),
          mul_one_div]

/-- **Schneider-Lang theorem (meromorphic form)**: if `f_i = g_i / h` are meromorphic functions
with entire `g_i` and `h` (`h ≠ 0`), satisfying a system of polynomial ODEs over a number field `K`
on `{ z | h z ≠ 0 }`, such that `f_0, f_1` are algebraically independent on `{ z | h z ≠ 0 }` and
`g_0, g_1, h` have growth order `≤ ρ` (`ρ ≥ 0`), then any finite set `S ⊆ { z | h z ≠ 0 }` where
`f_i(w) ∈ K` for all `i` satisfies `(S.card : ℝ) ≤ 2 * ρ * (Module.finrank ℚ K : ℝ)`. -/
theorem schneider_lang_meromorphic {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {m : ℕ} (hm : 2 ≤ m) (Q : Fin m → MvPolynomial (Fin m) K)
    (g : Fin m → ℂ → ℂ) (h : ℂ → ℂ)
    (hg : ∀ i, Differentiable ℂ (g i)) (hh : Differentiable ℂ h)
    (hODE : ∀ i z, h z ≠ 0 →
      deriv (fun w => g i w / h w) z = MvPolynomial.eval₂ σ (fun j => g j z / h z) (Q i))
    (h_indep : AlgebraicIndependent ℂ
      (fun i : Fin 2 => fun z : { z : ℂ // h z ≠ 0 } => g ⟨i, by omega⟩ z.1 / h z.1))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {C₀ : ℝ}
    (h_bound_h : ∀ z : ℂ, ‖h z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ ρ))
    (h_bound₀ : ∀ z : ℂ, ‖g ⟨0, by omega⟩ z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ ρ))
    (h_bound₁ : ∀ z : ℂ, ‖g ⟨1, by omega⟩ z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ ρ))
    (S : Finset ℂ) (hS_h : ∀ w ∈ S, h w ≠ 0)
    (hS : ∀ w ∈ S, ∀ i : Fin m, ∃ y : K, σ y = g i w / h w) :
    (S.card : ℝ) ≤ 2 * ρ * (Module.finrank ℚ K : ℝ) := by
  classical
  let f : Fin m → ℂ → ℂ := fun i z => g i z / h z
  have hU_open : IsOpen { z : ℂ | h z ≠ 0 } := hh.continuous.isOpen_preimage _ isOpen_ne
  have hf_on : ∀ i, DifferentiableOn ℂ (f i) { z : ℂ | h z ≠ 0 } := by
    intro i z hz
    exact ((hg i z).div (hh z) hz).differentiableWithinAt
  have hρ_pos : 0 < ρ := by
    by_contra h_le
    have hρ_zero : ρ = 0 := le_antisymm (not_lt.mp h_le) hρ
    subst hρ_zero
    obtain ⟨c₀, hc₀⟩ := const_of_bounded_order_zero (hg ⟨0, by omega⟩) h_bound₀
    obtain ⟨ch, hch⟩ := const_of_bounded_order_zero hh h_bound_h
    have hch_ne : ch ≠ 0 := by
      intro h0
      have h_empty : IsEmpty { z : ℂ // h z ≠ 0 } := ⟨fun ⟨z, hz⟩ => hz (by rw [hch, h0])⟩
      have h_one_zero : MvPolynomial.aeval
          (fun i : Fin 2 => fun z : { z : ℂ // h z ≠ 0 } => g ⟨i, by omega⟩ z.1 / h z.1)
          (1 : MvPolynomial (Fin 2) ℂ) = 0 := by
        ext ⟨z, hz⟩
        exact (h_empty.false ⟨z, hz⟩).elim
      have h10 := (algebraicIndependent_iff.mp h_indep) 1 h_one_zero
      exact one_ne_zero h10
    let P₀ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.C ch - MvPolynomial.C c₀
    have hP₀_ne : P₀ ≠ 0 := by
      intro h0
      have h_coeff := congr_arg (fun p : MvPolynomial (Fin 2) ℂ =>
        p.coeff (Finsupp.single 0 (1 : ℕ))) h0
      change (MvPolynomial.X (0 : Fin 2) * MvPolynomial.C ch - MvPolynomial.C c₀).coeff
          (Finsupp.single 0 (1 : ℕ)) =
        (0 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.single 0 (1 : ℕ)) at h_coeff
      rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
        AddMonoidAlgebra.coeff_zero, mul_comm (MvPolynomial.X (0 : Fin 2)),
        Finsupp.add_apply, Finsupp.neg_apply, MvPolynomial.coeff_C_mul] at h_coeff
      have h_ne : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ 0 := by simp
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, h_ne.symm, hch_ne] at h_coeff
    have h_aeval : MvPolynomial.aeval
        (fun i : Fin 2 => fun z : { z : ℂ // h z ≠ 0 } => g ⟨i, by omega⟩ z.1 / h z.1) P₀ = 0 := by
      ext ⟨z, hz⟩
      simp [P₀, hc₀, hch, div_mul_cancel₀ _ hch_ne]
    exact hP₀_ne ((algebraicIndependent_iff.mp h_indep) P₀ h_aeval)
  have h2ρ_pos : 0 < 2 * ρ := by linarith
  by_contra h_gt
  push Not at h_gt
  set d : ℕ := Module.finrank ℚ K
  set s : ℕ := S.card
  have hd_pos : 0 < d := Module.finrank_pos
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
    have h_nonneg : 0 ≤ 2 * ρ * (d : ℝ) := by positivity
    linarith [show (s : ℝ) = 0 by exact_mod_cast hs0]
  have hS_ne : S.Nonempty := Finset.card_pos.mp hs_pos
  set ε : ℝ := (s : ℝ) / (2 * ρ) - (d : ℝ)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    rw [sub_pos, lt_div_iff₀ h2ρ_pos]
    linarith
  set δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  set K₀ : ℕ := Nat.ceil ((d : ℝ) / δ) + 1
  have hK₀_pos : 1 ≤ K₀ := Nat.le_add_left 1 _
  have hK₀_bound : (d : ℝ) / (K₀ : ℝ) < δ := by
    have h1 : (d : ℝ) / δ < (K₀ : ℝ) := by
      dsimp [K₀]; push_cast; linarith [Nat.le_ceil ((d : ℝ) / δ)]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ_pos] at h1
    linarith
  have h_y : ∀ w : S, ∀ i : Fin m, ∃ y : K, σ y = f i w.1 := fun w i => hS w.1 w.2 i
  choose y hy using h_y
  let T_val : Finset K := Finset.univ.image (fun p : S × Fin m => y p.1 p.2)
  obtain ⟨d_val, hd_val_ne, hd_val_clear⟩ := exists_int_denom_clear T_val
  have hy_clear : ∀ w : S, ∀ i : Fin m, ∃ yi : 𝓞 K, (yi : K) = (d_val : K) * y w i := fun w i =>
    hd_val_clear (y w i) (Finset.mem_image.mpr ⟨(w, i), Finset.mem_univ _, rfl⟩)
  let T_Q : Finset K := Finset.univ.biUnion fun i : Fin m =>
    (Q i).support.image fun c => (Q i).coeff c
  obtain ⟨d_Q, hd_Q_ne, hd_Q_clear⟩ := exists_int_denom_clear T_Q
  have hQ_clear : ∀ i : Fin m, ∀ c : Fin m →₀ ℕ,
      ∃ qc : 𝓞 K, (qc : K) = (d_Q : K) * (Q i).coeff c := by
    intro i c
    by_cases hc : c ∈ (Q i).support
    · exact hd_Q_clear ((Q i).coeff c)
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩)
    · rw [MvPolynomial.notMem_support_iff.mp hc, mul_zero]
      exact ⟨0, by simp⟩
  have hS_univ_ne : (Finset.univ : Finset S).Nonempty := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩, Finset.mem_univ _⟩
  set Y : ℝ := 1 + Finset.univ.sup' hS_univ_ne (fun w : S => ∑ i : Fin m, house (y w i))
  have hY1 : 1 ≤ Y := le_add_of_le_of_nonneg le_rfl
    (Finset.le_sup'_of_le _ (Finset.mem_univ (⟨hS_ne.choose, hS_ne.choose_spec⟩ : S))
      (Finset.sum_nonneg fun _ _ => house_nonneg _))
  have hY_bound : ∀ (w : S) (i : Fin m), house (y w i) ≤ Y := by
    intro w i
    have h1 : house (y w i) ≤ ∑ j : Fin m, house (y w j) :=
      Finset.single_le_sum (fun j _ => house_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ j : Fin m, house (y w j) ≤
        Finset.univ.sup' hS_univ_ne (fun w' : S => ∑ j : Fin m, house (y w' j)) :=
      Finset.le_sup' (fun w' : S => ∑ j : Fin m, house (y w' j)) (Finset.mem_univ w)
    linarith
  set D : ℕ := Finset.univ.sup (fun i : Fin m => (Q i).totalDegree)
  set H : ℝ := 1 + ∑ i : Fin m, polyHouse (Q i)
  have hH1 : 1 ≤ H := le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ => polyHouse_nonneg _)
  have hH_bound : ∑ i : Fin m, polyHouse (Q i) ≤ H := by linarith
  have hd_val_K_ne : (d_val : K) ≠ 0 := by exact_mod_cast hd_val_ne
  have hd_Q_K_ne : (d_Q : K) ≠ 0 := by exact_mod_cast hd_Q_ne
  have hd_val_house1 : 1 ≤ house (d_val : K) :=
    one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe d_val) hd_val_K_ne
  have hd_Q_house1 : 1 ≤ house (d_Q : K) :=
    one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe d_Q) hd_Q_K_ne
  set C : ℝ := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have h_bh : ∀ z : ℂ, ‖h z‖ ≤ C * Real.exp (C * ‖z‖ ^ ρ) := by
    intro z
    refine (h_bound_h z).trans (mul_le_mul (le_max_left _ _) ?_ (Real.exp_pos _).le hC_pos.le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg z) _))
  have h_b₁ : ∀ z : ℂ, ‖g ⟨0, by omega⟩ z‖ ≤ C * Real.exp (C * ‖z‖ ^ ρ) := by
    intro z
    refine (h_bound₀ z).trans (mul_le_mul (le_max_left _ _) ?_ (Real.exp_pos _).le hC_pos.le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg z) _))
  have h_b₂ : ∀ z : ℂ, ‖g ⟨1, by omega⟩ z‖ ≤ C * Real.exp (C * ‖z‖ ^ ρ) := by
    intro z
    refine (h_bound₁ z).trans (mul_le_mul (le_max_left _ _) ?_ (Real.exp_pos _).le hC_pos.le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg z) _))
  set C_h_inv : ℝ := ∑ w ∈ S, (‖h w‖⁻¹ + 1)
  have hC_h_inv_1 : 1 ≤ C_h_inv := by
    obtain ⟨w₀, hw₀⟩ := hS_ne
    have h1 : 1 ≤ ‖h w₀‖⁻¹ + 1 := le_add_of_nonneg_of_le (inv_nonneg.mpr (norm_nonneg _)) le_rfl
    exact h1.trans (Finset.single_le_sum (f := fun w => ‖h w‖⁻¹ + 1) (fun w _ => by positivity) hw₀)
  have hC_h_inv_bound : ∀ w ∈ S, ‖h w‖⁻¹ ≤ C_h_inv := fun w hw =>
    (le_add_of_le_of_nonneg le_rfl zero_le_one).trans
      (Finset.single_le_sum (f := fun w' => ‖h w'‖⁻¹ + 1) (fun w' _ => by positivity) hw)
  set R_S : ℝ := 1 + 2 * Finset.univ.sup' hS_univ_ne (fun w : S => ‖w.1‖)
  have hR_S1 : 1 ≤ R_S := le_add_of_le_of_nonneg le_rfl
    (mul_nonneg zero_le_two (Finset.le_sup'_of_le _
      (Finset.mem_univ (⟨hS_ne.choose, hS_ne.choose_spec⟩ : S)) (norm_nonneg _)))
  have hS_norm : ∀ w ∈ S, ‖w‖ ≤ R_S / 2 := by
    intro w hw
    have h1 : ‖w‖ ≤ Finset.univ.sup' hS_univ_ne (fun w' : S => ‖w'.1‖) :=
      Finset.le_sup' (fun w' : S => ‖w'.1‖) (Finset.mem_univ (⟨w, hw⟩ : S))
    linarith
  obtain ⟨c₁, hc₁1, h_siegel_const⟩ := siegel_house_const K
  have h_siegel_all : ∀ (M L₁ L₂ : ℕ), 1 ≤ M → s * M < L₁ * L₂ →
      ∀ (A_mat : Matrix (S × Fin M) (Fin L₁ × Fin L₂) (𝓞 K)), A_mat ≠ 0 →
      ∀ (A : ℝ), (∀ r l, house (A_mat r l : K) ≤ A) →
      ∃ ξ : (Fin L₁ × Fin L₂) → 𝓞 K, ξ ≠ 0 ∧ A_mat.mulVec ξ = 0 ∧
        ∀ l, house (ξ l : K) ≤ c₁ * ((c₁ * ((L₁ * L₂ : ℕ) : ℝ) * A) ^ (((s * M : ℕ) : ℝ) / (((L₁ * L₂ : ℕ) : ℝ) - ((s * M : ℕ) : ℝ)))) := by
    intro M L₁ L₂ hM1 h_lt A_mat hA_ne A hA_bound
    have h0p : 0 < s * M := Nat.mul_pos hs_pos hM1
    have hA0 : 0 ≤ A := (house_nonneg _).trans (hA_bound (⟨hS_ne.choose, hS_ne.choose_spec⟩, ⟨0, hM1⟩)
      (⟨0, Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at h_lt; omega)⟩,
       ⟨0, Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at h_lt; omega)⟩))
    have hcα : Fintype.card (S × Fin M) = s * M := by simp [s]
    have hcβ : Fintype.card (Fin L₁ × Fin L₂) = L₁ * L₂ := by simp
    exact h_siegel_const A_mat A h0p h_lt hcα hcβ hA_ne hA_bound hA0
  set C_deg : ℕ := 4 * (K₀ + 1) * s + D
  have hC_deg_pos : 1 ≤ C_deg := by
    have : 1 ≤ 4 * (K₀ + 1) * s := Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos K₀)) hs_pos
    dsimp [C_deg]; omega
  set C_A : ℝ := house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg
  have hC_A1 : 1 ≤ C_A := by
    have h1 : 1 ≤ (C_deg : ℝ) * H := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hC_deg_pos) hH1
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd_val_house1) hd_Q_house1) h1)
      (one_le_pow₀ hY1)
  set C_A' : ℝ := max (c₁ * (4 * ((K₀ : ℝ) + 1) * s) * 2 * C_A) 1
  have hC_A'1 : 1 ≤ C_A' := le_max_right _ _
  set C_exp : ℝ := 4 * 2 ^ ρ * ((K₀ : ℝ) + 1) * s
  set C_final : ℝ :=
    (2 ^ s * (max ‖σ (d_val : K)‖ 1 ^ C_deg * max ‖σ (d_Q : K)‖ 1) *
      (C_h_inv ^ (4 * (K₀ + 1) * s)) *
      (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ (d - 1) *
      max R_S 1 ^ s *
      (4 * ((K₀ : ℝ) + 1) * s * c₁) ^ d * 2 ^ d * C_A' ^ ((d : ℝ) / (K₀ : ℝ)) *
      C ^ (4 * (K₀ + 1) * s) * Real.exp (C * C_exp))
  have hC_final_pos : 0 < C_final := by
    have h_max1 : 0 < max ‖σ (d_val : K)‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h_max2 : 0 < max ‖σ (d_Q : K)‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h_maxRS : 0 < max R_S 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h_CA_pos : 0 < house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg :=
      lt_of_lt_of_le zero_lt_one hC_A1
    positivity
  obtain ⟨M₀, hM₀_ge1, hM₀_gt⟩ := exists_large_nat_rpow_gt (2 ^ s * C_final) δ (by positivity) hδ_pos
  set M_R_S : ℕ := Nat.ceil (R_S ^ (2 * ρ)) + 1
  set M : ℕ := max M₀ M_R_S
  have hM1 : 1 ≤ M := le_trans hM₀_ge1 (le_max_left M₀ M_R_S)
  have hM_RS : R_S ≤ (M : ℝ) ^ (1 / (2 * ρ)) := by
    have h1 : R_S ^ (2 * ρ) ≤ (M : ℝ) := by
      have h_ceil : R_S ^ (2 * ρ) ≤ (M_R_S : ℝ) := by
        dsimp [M_R_S]; push_cast; linarith [Nat.le_ceil (R_S ^ (2 * ρ))]
      exact h_ceil.trans (by exact_mod_cast le_max_right M₀ M_R_S)
    calc R_S = (R_S ^ (2 * ρ)) ^ (1 / (2 * ρ)) := by
          rw [← Real.rpow_mul (by linarith), mul_one_div_cancel h2ρ_pos.ne', Real.rpow_one]
      _ ≤ (M : ℝ) ^ (1 / (2 * ρ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  set p : ℕ := s * M
  set N_q : ℕ := (K₀ + 1) * p
  have hp_pos : 0 < p := Nat.mul_pos hs_pos hM1
  have hNq_ge1 : 1 ≤ N_q := Nat.mul_pos (Nat.succ_pos K₀) hp_pos
  set L₁ : ℕ := Nat.ceil ((N_q : ℝ) ^ (1 / 2 : ℝ))
  set L₂ : ℕ := Nat.ceil ((N_q : ℝ) ^ (1 / 2 : ℝ))
  have hL₁_pos : 1 ≤ L₁ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hNq_ge1) _)
  have hL₂_pos : 1 ≤ L₂ := hL₁_pos
  set q : ℕ := L₁ * L₂
  have hq_ge : N_q ≤ q := by
    have h_real : (N_q : ℝ) ≤ (L₁ : ℝ) * (L₂ : ℝ) := by
      calc (N_q : ℝ)
        _ = (N_q : ℝ) ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = (N_q : ℝ) ^ (1 / 2 : ℝ) * (N_q : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_add (by exact_mod_cast hNq_ge1) _ _
        _ ≤ (L₁ : ℝ) * (L₂ : ℝ) :=
            mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _)
              (Real.rpow_nonneg (by positivity) _) (by positivity)
    exact_mod_cast h_real
  have hp_lt_q : p < q := by
    have h1 : p < (K₀ + 1) * p := by
      have : 1 < K₀ + 1 := by omega
      nlinarith
    exact lt_of_lt_of_le (by simpa [N_q, p, mul_assoc] using h1) hq_ge
  have hq_sub_p : K₀ * p ≤ q - p := by
    have h1 : (K₀ + 1) * p ≤ q := by simpa [N_q, p, mul_assoc] using hq_ge
    calc K₀ * p = K₀ * p + p - p := (Nat.add_sub_cancel (K₀ * p) p).symm
      _ = (K₀ + 1) * p - p := by dsimp [K₀]; ring_nf
      _ ≤ q - p := Nat.sub_le_sub_right h1 p
  have hNq_1_R : (1 : ℝ) ≤ (N_q : ℝ) := by exact_mod_cast hNq_ge1
  have hL₁_le : (L₁ : ℝ) ≤ 2 * (N_q : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (L₁ : ℝ) < (N_q : ℝ) ^ (1 / 2 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (N_q : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hNq_1_R (by norm_num)
    linarith
  have hL₂_le : (L₂ : ℝ) ≤ 2 * (N_q : ℝ) ^ (1 / 2 : ℝ) := hL₁_le
  have hq_le : (q : ℝ) ≤ 4 * (N_q : ℝ) := by
    calc (q : ℝ) = (L₁ : ℝ) * (L₂ : ℝ) := by dsimp [q]; push_cast; rfl
      _ ≤ (2 * (N_q : ℝ) ^ (1 / 2 : ℝ)) * (2 * (N_q : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hL₁_le hL₂_le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * ((N_q : ℝ) ^ (1 / 2 : ℝ) * (N_q : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 4 * (N_q : ℝ) := by
          rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hNq_1_R)]; norm_num
  have hL_sum_le : L₁ + L₂ ≤ 4 * (K₀ + 1) * s * M := by
    have h1 : (L₁ : ℝ) ≤ 2 * (N_q : ℝ) := by
      refine hL₁_le.trans ?_
      have h_le : (N_q : ℝ) ^ (1 / 2 : ℝ) ≤ (N_q : ℝ) := by
        calc (N_q : ℝ) ^ (1 / 2 : ℝ)
          _ ≤ (N_q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNq_1_R (by norm_num)
          _ = (N_q : ℝ) := Real.rpow_one _
      linarith
    have h_real : ((L₁ + L₂ : ℕ) : ℝ) ≤ ((4 * (K₀ + 1) * s * M : ℕ) : ℝ) := by
      push_cast; dsimp [N_q, p] at h1; push_cast at h1; linarith
    exact_mod_cast h_real
  set N_deg : ℕ := L₁ + L₂ + M * D
  have hN_deg_le : N_deg ≤ C_deg * M := by
    dsimp [N_deg, C_deg]
    calc L₁ + L₂ + M * D
      _ ≤ 4 * (K₀ + 1) * s * M + M * D := add_le_add hL_sum_le le_rfl
      _ = (4 * (K₀ + 1) * s + D) * M := by ring
  let monom_l : Fin L₁ × Fin L₂ → MvPolynomial (Fin m) K :=
    fun l => MvPolynomial.X ⟨0, by omega⟩ ^ l.1.1 * MvPolynomial.X ⟨1, by omega⟩ ^ l.2.1
  have h_monom_coeff : ∀ l c, ∃ ac : 𝓞 K, (ac : K) = (monom_l l).coeff c := by
    intro l c
    dsimp [monom_l]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have h_monom_deg : ∀ l, (monom_l l).totalDegree ≤ L₁ + L₂ := by
    intro l
    dsimp [monom_l]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add ?_ ?_
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_; simp [MvPolynomial.totalDegree_X]
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_; simp [MvPolynomial.totalDegree_X]
  have h_monom_house : ∀ l, polyHouse (monom_l l) ≤ 1 := by
    intro l
    dsimp [monom_l]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, polyHouse_monomial]
    rw [house, map_one, norm_one]
  have ha_ex : ∀ (r : S × Fin M) (l : Fin L₁ × Fin L₂), ∃ a_rl : 𝓞 K,
      (a_rl : K) = (d_val : K) ^ N_deg * (d_Q : K) ^ M *
        MvPolynomial.eval₂ (RingHom.id K) (y r.1) ((odeDeriv Q)^[r.2.1] (monom_l l)) := by
    intro r l
    have h_deg : ((odeDeriv Q)^[r.2.1] (monom_l l)).totalDegree ≤ N_deg := by
      refine (totalDegree_iterated_odeDeriv_le Q r.2.1 (monom_l l)).trans ?_
      exact add_le_add (h_monom_deg l) (Nat.mul_le_mul_right D (Nat.le_of_lt r.2.isLt))
    have h_coeff : ∀ c, ∃ ac : 𝓞 K,
        (ac : K) = ((d_Q : K) ^ M • (odeDeriv Q)^[r.2.1] (monom_l l)).coeff c := by
      intro c
      obtain ⟨ac, hac⟩ := coeff_odeDeriv_clear_denom d_Q Q hQ_clear (monom_l l)
        (h_monom_coeff l) r.2.1 c
      refine ⟨d_Q ^ (M - r.2.1) * ac, ?_⟩
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      calc ((d_Q ^ (M - r.2.1) * ac : 𝓞 K) : K)
        _ = (d_Q : K) ^ (M - r.2.1) * (ac : K) := by push_cast; rfl
        _ = (d_Q : K) ^ (M - r.2.1) *
              ((d_Q : K) ^ r.2.1 * ((odeDeriv Q)^[r.2.1] (monom_l l)).coeff c) := by rw [hac]
        _ = (d_Q : K) ^ M * ((odeDeriv Q)^[r.2.1] (monom_l l)).coeff c := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt r.2.isLt)]
    have h_deg_smul : ((d_Q : K) ^ M • (odeDeriv Q)^[r.2.1] (monom_l l)).totalDegree ≤ N_deg :=
      (MvPolynomial.totalDegree_smul_le _ _).trans h_deg
    obtain ⟨z, hz⟩ := eval₂_clear_denom_mem_ringOfIntegers d_val (y r.1) (hy_clear r.1)
      ((d_Q : K) ^ M • (odeDeriv Q)^[r.2.1] (monom_l l)) h_coeff h_deg_smul
    refine ⟨z, ?_⟩
    rw [hz, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, RingHom.id_apply]
    ring
  choose a ha using ha_ex
  let A_mat : Matrix (S × Fin M) (Fin L₁ × Fin L₂) (𝓞 K) := Matrix.of a
  have hA_bound : ∀ r l, house (A_mat r l : K) ≤ (C_A * (M : ℝ)) ^ M := by
    intro r l
    dsimp [A_mat]
    rw [ha r l]
    refine (house_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (house_mul_le _ _) (house_nonneg _)).trans ?_
    rw [house_pow, house_pow]
    have h_eval := house_eval₂_le ((odeDeriv Q)^[r.2.1] (monom_l l)) (y r.1) hY1 (hY_bound r.1)
    have h_deg_k : ((odeDeriv Q)^[r.2.1] (monom_l l)).totalDegree ≤ N_deg :=
      (totalDegree_iterated_odeDeriv_le Q r.2.1 (monom_l l)).trans
        (add_le_add (h_monom_deg l) (Nat.mul_le_mul_right D (Nat.le_of_lt r.2.isLt)))
    have h_ph : polyHouse ((odeDeriv Q)^[r.2.1] (monom_l l)) ≤ ((N_deg : ℝ) * H) ^ r.2.1 := by
      refine (polyHouse_iterated_odeDeriv_le Q r.2.1 (monom_l l)).trans ?_
      calc ((((monom_l l).totalDegree + r.2.1 * Finset.univ.sup (fun i => (Q i).totalDegree) : ℕ) :
            ℝ) * ∑ i : Fin m, polyHouse (Q i)) ^ r.2.1 * polyHouse (monom_l l)
        _ ≤ ((N_deg : ℝ) * H) ^ r.2.1 * 1 := by
            refine mul_le_mul (pow_le_pow_left₀
              (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => polyHouse_nonneg _))
              ?_ _) (h_monom_house l) (polyHouse_nonneg _)
              (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hH1)) _)
            refine mul_le_mul ?_ hH_bound (Finset.sum_nonneg fun _ _ => polyHouse_nonneg _)
              (Nat.cast_nonneg _)
            exact_mod_cast (add_le_add (h_monom_deg l) (Nat.mul_le_mul_right D (Nat.le_of_lt r.2.isLt)))
        _ = ((N_deg : ℝ) * H) ^ r.2.1 := mul_one _
    have h_N_deg_H_1 : 1 ≤ (N_deg : ℝ) * H := by
      have h_pos : 1 ≤ N_deg :=
        hL₁_pos.trans ((Nat.le_add_right L₁ L₂).trans (Nat.le_add_right _ (M * D)))
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast h_pos) hH1
    have h_dval_pow : house (d_val : K) ^ N_deg ≤ house (d_val : K) ^ (C_deg * M) :=
      pow_le_pow_right₀ hd_val_house1 hN_deg_le
    have h_Y_pow : Y ^ ((odeDeriv Q)^[r.2.1] (monom_l l)).totalDegree ≤ Y ^ (C_deg * M) :=
      pow_le_pow_right₀ hY1 (h_deg_k.trans hN_deg_le)
    have h_ph_M : polyHouse ((odeDeriv Q)^[r.2.1] (monom_l l)) ≤ ((N_deg : ℝ) * H) ^ M :=
      h_ph.trans (pow_le_pow_right₀ h_N_deg_H_1 (Nat.le_of_lt r.2.isLt))
    calc (house (d_val : K) ^ N_deg * house (d_Q : K) ^ M) *
          house (MvPolynomial.eval₂ (RingHom.id K) (y r.1) ((odeDeriv Q)^[r.2.1] (monom_l l)))
      _ ≤ (house (d_val : K) ^ (C_deg * M) * house (d_Q : K) ^ M) *
            (polyHouse ((odeDeriv Q)^[r.2.1] (monom_l l)) *
              Y ^ ((odeDeriv Q)^[r.2.1] (monom_l l)).totalDegree) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_dval_pow (by positivity)) h_eval
            (house_nonneg _) (by positivity)
      _ ≤ (house (d_val : K) ^ (C_deg * M) * house (d_Q : K) ^ M) *
            (((N_deg : ℝ) * H) ^ M * Y ^ (C_deg * M)) := by gcongr
      _ ≤ (house (d_val : K) ^ (C_deg * M) * house (d_Q : K) ^ M) *
            ((((C_deg : ℝ) * (M : ℝ)) * H) ^ M * Y ^ (C_deg * M)) := by
          gcongr
          exact_mod_cast hN_deg_le
      _ = (C_A * (M : ℝ)) ^ M := by
          dsimp [C_A]
          simp only [pow_mul, mul_pow]
          ring
  have h_exists_ξ : ∃ ξ : (Fin L₁ × Fin L₂) → 𝓞 K, ξ ≠ 0 ∧ A_mat.mulVec ξ = 0 ∧
      ∀ l, house (ξ l : K) ≤ c₁ * ((c₁ * (q : ℕ) * (C_A * (M : ℝ)) ^ M) ^ ((p : ℝ) / ((q : ℝ) - (p : ℝ)))) := by
    by_cases hA0 : A_mat = 0
    · refine ⟨fun l => if l = (⟨0, hL₁_pos⟩, ⟨0, hL₂_pos⟩) then 1 else 0, ?_, ?_, ?_⟩
      · intro h0
        have := congr_fun h0 (⟨0, hL₁_pos⟩, ⟨0, hL₂_pos⟩)
        simp at this
      · rw [hA0, Matrix.zero_mulVec]
      · intro l
        dsimp
        by_cases h_l : l = (⟨0, hL₁_pos⟩, ⟨0, hL₂_pos⟩)
        · simp only [h_l, ↓reduceIte]
          rw [show ((1 : 𝓞 K) : K) = 1 from rfl, show house (1 : K) = 1 by simp [house]]
          have h1 : 1 ≤ c₁ * (q : ℝ) * (C_A * (M : ℝ)) ^ M := by
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
              have : 1 ≤ q := Nat.mul_pos hL₁_pos hL₂_pos
              exact_mod_cast this
            have hM_1 : 1 ≤ (C_A * (M : ℝ)) ^ M :=
              one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC_A1 (by exact_mod_cast hM1))
            exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc₁1 hq1) hM_1
          have h_exp_nn : 0 ≤ (p : ℝ) / ((q : ℝ) - (p : ℝ)) :=
            div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (by exact_mod_cast hp_lt_q) |>.le)
          exact one_le_mul_of_one_le_of_one_le hc₁1 (Real.one_le_rpow h1 h_exp_nn)
        · simp only [h_l, ↓reduceIte]
          rw [show ((0 : 𝓞 K) : K) = 0 from rfl, show house (0 : K) = 0 by simp [house]]
          have h_exp_nn : 0 ≤ (p : ℝ) / ((q : ℝ) - (p : ℝ)) :=
            div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (by exact_mod_cast hp_lt_q) |>.le)
          have h_base_nn : 0 ≤ c₁ * (q : ℝ) * (C_A * (M : ℝ)) ^ M :=
            mul_nonneg (mul_nonneg (zero_le_one.trans hc₁1) (Nat.cast_nonneg _))
              (pow_nonneg (mul_nonneg (zero_le_one.trans hC_A1) (Nat.cast_nonneg _)) _)
          exact mul_nonneg (zero_le_one.trans hc₁1) (Real.rpow_nonneg h_base_nn _)
    · exact h_siegel_all M L₁ L₂ hM1 (by simpa [p, q] using hp_lt_q) A_mat hA0
        ((C_A * (M : ℝ)) ^ M) hA_bound
  obtain ⟨ξ, hξ_ne, hξ_mul, hξ_house⟩ := h_exists_ξ
  let P_poly : MvPolynomial (Fin m) K :=
    ∑ l : Fin L₁ × Fin L₂, MvPolynomial.C (ξ l : K) * monom_l l
  let F : ℂ → ℂ := fun z =>
    ∑ l : Fin L₁ × Fin L₂,
      σ (ξ l : K) * (g ⟨0, by omega⟩ z) ^ l.1.1 * (g ⟨1, by omega⟩ z) ^ l.2.1 *
        (h z) ^ (L₁ + L₂ - l.1.1 - l.2.1)
  let F₀ : ℂ → ℂ := fun z => MvPolynomial.eval₂ σ (fun j => f j z) P_poly
  have hF_diff : Differentiable ℂ F :=
    Differentiable.fun_sum fun l _ => by fun_prop
  have hF₀_diffOn : DifferentiableOn ℂ F₀ { z : ℂ | h z ≠ 0 } := by
    intro z hz
    exact (differentiableAt_eval₂ σ f
      (fun i => (hf_on i z hz).differentiableAt (hU_open.mem_nhds hz)) P_poly).differentiableWithinAt
  have hF_eq_mul : ∀ z : ℂ, h z ≠ 0 → F z = (h z) ^ (L₁ + L₂) * F₀ z := by
    intro z hz
    dsimp [F, F₀, P_poly, f]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [monom_l]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
    have h_le : l.1.1 + l.2.1 ≤ L₁ + L₂ := by omega
    have h_split : (h z) ^ (L₁ + L₂) =
        (h z) ^ l.1.1 * (h z) ^ l.2.1 * (h z) ^ (L₁ + L₂ - l.1.1 - l.2.1) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    rw [div_pow, div_pow]
    calc σ (ξ l : K) * g ⟨0, by omega⟩ z ^ l.1.1 * g ⟨1, by omega⟩ z ^ l.2.1 *
          h z ^ (L₁ + L₂ - l.1.1 - l.2.1)
      _ = h z ^ (L₁ + L₂) * (σ (ξ l : K) *
            ((g ⟨0, by omega⟩ z ^ l.1.1 / h z ^ l.1.1) *
             (g ⟨1, by omega⟩ z ^ l.2.1 / h z ^ l.2.1))) := by
          rw [h_split]
          field_simp [hz]
  have hF_ne : ∃ z : ℂ, F z ≠ 0 := by
    let P_2var : MvPolynomial (Fin 2) ℂ :=
      ∑ l : Fin L₁ × Fin L₂,
        MvPolynomial.C (σ (ξ l : K)) *
          (MvPolynomial.X 0) ^ l.1.1 * (MvPolynomial.X 1) ^ l.2.1
    have hP2_ne : P_2var ≠ 0 := by
      have h_ex : ∃ l₀ : Fin L₁ × Fin L₂, ξ l₀ ≠ 0 := by
        by_contra h_all; push Not at h_all; exact hξ_ne (funext h_all)
      obtain ⟨l₀, hl₀⟩ := h_ex
      intro h0
      let α₀ : Fin 2 →₀ ℕ := Finsupp.single 0 l₀.1.1 + Finsupp.single 1 l₀.2.1
      have h_coeff := congr_arg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff α₀) h0
      rw [AddMonoidAlgebra.coeff_zero] at h_coeff
      have h_sum_coeff : P_2var.coeff α₀ = σ (ξ l₀ : K) := by
        dsimp [P_2var]
        rw [MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single l₀]
        · have h_term : MvPolynomial.C (σ (ξ l₀ : K)) *
              (MvPolynomial.X (0 : Fin 2)) ^ l₀.1.1 * (MvPolynomial.X (1 : Fin 2)) ^ l₀.2.1 =
              MvPolynomial.monomial α₀ (σ (ξ l₀ : K)) := by
            rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
          rw [h_term, MvPolynomial.coeff_monomial]
          simp
        · intro l hl hne
          have h_term : MvPolynomial.C (σ (ξ l : K)) *
              (MvPolynomial.X (0 : Fin 2)) ^ l.1.1 * (MvPolynomial.X (1 : Fin 2)) ^ l.2.1 =
              MvPolynomial.monomial (Finsupp.single 0 l.1.1 + Finsupp.single 1 l.2.1) (σ (ξ l : K)) := by
            rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
          rw [h_term, MvPolynomial.coeff_monomial]
          split_ifs with heq
          · exfalso
            apply hne
            have h_0 := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) heq
            have h_1 := congr_arg (fun d : Fin 2 →₀ ℕ => d 1) heq
            simp [α₀] at h_0 h_1
            ext <;> [exact h_0; exact h_1]
          · rfl
        · intro h_nmem; exact absurd (Finset.mem_univ l₀) h_nmem
      rw [h_sum_coeff] at h_coeff
      exact hl₀ (RingOfIntegers.coe_eq_zero_iff.mp (σ.map_eq_zero_iff.mp h_coeff))
    have h_aeval_ne : MvPolynomial.aeval
        (fun i : Fin 2 => fun z : { z : ℂ // h z ≠ 0 } => g ⟨i, by omega⟩ z.1 / h z.1) P_2var ≠ 0 :=
      fun h0 => hP2_ne ((algebraicIndependent_iff.mp h_indep) P_2var h0)
    have h_ex_z : ∃ z : { z : ℂ // h z ≠ 0 },
        MvPolynomial.aeval
          (fun i : Fin 2 => fun w : { z : ℂ // h z ≠ 0 } => g ⟨i, by omega⟩ w.1 / h w.1) P_2var z ≠ 0 := by
      by_contra h_all; push Not at h_all; exact h_aeval_ne (funext h_all)
    obtain ⟨⟨z, hz⟩, hz_ne⟩ := h_ex_z
    refine ⟨z, ?_⟩
    rw [hF_eq_mul z hz]
    refine mul_ne_zero (pow_ne_zero _ hz) ?_
    have h_eq : F₀ z = MvPolynomial.aeval
        (fun i : Fin 2 => fun w : { z : ℂ // h z ≠ 0 } => g ⟨i, by omega⟩ w.1 / h w.1)
        P_2var ⟨z, hz⟩ := by
      dsimp [F₀, P_poly, P_2var, monom_l, f]
      simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, map_sum, map_mul, map_pow,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.sum_apply, Pi.mul_apply,
        Pi.pow_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Fin.val_zero, Fin.val_one]
      ring
    rw [h_eq]
    exact hz_ne
  obtain ⟨k₀, z₀, hz₀, hk₀_ne, hk₀_min⟩ := exists_min_iteratedDeriv_ne_zero hF_diff hF_ne hS_ne
  have hF_vanish_M : ∀ (w : S) (k : ℕ), k < M → iteratedDeriv k F₀ w.1 = 0 := by
    intro w k hk
    rw [iteratedDeriv_eval₂_eq_on σ Q f hU_open hf_on (fun i z hz => hODE i z hz) k P_poly
      (hS_h w.1 w.2)]
    have h_ode_sum : (odeDeriv Q)^[k] P_poly =
        ∑ l : Fin L₁ × Fin L₂, MvPolynomial.C (ξ l : K) * ((odeDeriv Q)^[k] (monom_l l)) := by
      dsimp [P_poly]
      rw [odeDeriv_iterate_sum Q Finset.univ (fun l => MvPolynomial.C (ξ l : K) * monom_l l) k]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, odeDeriv_iterate_smul,
        Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [h_ode_sum, MvPolynomial.eval₂_sum]
    have h_mulVec_zero := congr_fun hξ_mul (w, ⟨k, hk⟩)
    simp only [Matrix.mulVec, dotProduct] at h_mulVec_zero
    have h_sum_K : (∑ l : Fin L₁ × Fin L₂, (A_mat (w, ⟨k, hk⟩) l : K) * (ξ l : K)) = 0 := by
      have h_coe := congr_arg (fun x : 𝓞 K => (x : K)) h_mulVec_zero
      push_cast at h_coe
      exact h_coe
    have h_scaled' : (d_val : K) ^ N_deg * (d_Q : K) ^ M *
        (∑ l : Fin L₁ × Fin L₂, (ξ l : K) *
          MvPolynomial.eval₂ (RingHom.id K) (y w) ((odeDeriv Q)^[k] (monom_l l))) =
        ∑ l : Fin L₁ × Fin L₂, (A_mat (w, ⟨k, hk⟩) l : K) * (ξ l : K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [A_mat]
      have h_ha := ha (w, ⟨k, hk⟩) l
      dsimp only at h_ha
      change (d_val : K) ^ N_deg * (d_Q : K) ^ M *
          ((ξ l : K) * MvPolynomial.eval₂ (RingHom.id K) (y w) ((odeDeriv Q)^[k] (monom_l l))) =
        (a (w, ⟨k, hk⟩) l : K) * (ξ l : K)
      rw [h_ha]
      ring
    rw [h_sum_K] at h_scaled'
    have h_sum_y : ∑ l : Fin L₁ × Fin L₂, (ξ l : K) *
        MvPolynomial.eval₂ (RingHom.id K) (y w) ((odeDeriv Q)^[k] (monom_l l)) = 0 :=
      (mul_eq_zero.mp h_scaled').resolve_left
        (mul_ne_zero (pow_ne_zero _ hd_val_K_ne) (pow_ne_zero _ hd_Q_K_ne))
    have h_eq_σ : ∑ l : Fin L₁ × Fin L₂,
        MvPolynomial.eval₂ σ (fun j => f j w.1)
          (MvPolynomial.C (ξ l : K) * (odeDeriv Q)^[k] (monom_l l)) =
        σ (∑ l : Fin L₁ × Fin L₂, (ξ l : K) *
          MvPolynomial.eval₂ (RingHom.id K) (y w) ((odeDeriv Q)^[k] (monom_l l))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, map_mul]
      congr 1
      have h_hy : (fun j => f j w.1) = (fun j => σ (y w j)) := funext fun j => (hy w j).symm
      rw [h_hy, MvPolynomial.hom_eval₂, RingHom.comp_id]
    rw [h_eq_σ, h_sum_y, map_zero]
  -- Strong induction on j < k₀: iteratedDeriv j F₀ z₀ = 0
  have hF₀_vanish_z₀ : ∀ j : ℕ, j < k₀ → iteratedDeriv j F₀ z₀ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have h_ev : F =ᶠ[𝓝 z₀] (fun z => (h z) ^ (L₁ + L₂) * F₀ z) := by
        filter_upwards [hU_open.mem_nhds (hS_h z₀ hz₀)] with z hz
        exact hF_eq_mul z hz
      have h_eq_deriv := h_ev.iteratedDeriv_eq j
      have h_zero := hk₀_min z₀ hz₀ j hj
      rw [h_eq_deriv] at h_zero
      have h_F₀_cd : ContDiffAt ℂ j F₀ z₀ :=
        ((hF₀_diffOn.analyticOnNhd hU_open z₀ (hS_h z₀ hz₀)).contDiffAt).of_le le_top
      have h_pow_cd : ContDiffAt ℂ j (fun z => (h z) ^ (L₁ + L₂)) z₀ :=
        ((hh.analyticAt z₀).contDiffAt.pow _).of_le le_top
      rw [iteratedDeriv_fun_mul h_pow_cd h_F₀_cd] at h_zero
      have h_sum_single : ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) * iteratedDeriv i (fun z => (h z) ^ (L₁ + L₂)) z₀ *
            iteratedDeriv (j - i) F₀ z₀ =
          (h z₀) ^ (L₁ + L₂) * iteratedDeriv j F₀ z₀ := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i hi hi0
          have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
          have h_sub_lt : j - i < j := Nat.sub_lt_self hi_pos (Finset.mem_range.mp hi |> Nat.lt_succ_iff.mp)
          rw [ih (j - i) h_sub_lt (h_sub_lt.trans hj), mul_zero]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
      rw [h_sum_single] at h_zero
      exact (mul_eq_zero.mp h_zero).resolve_left (pow_ne_zero _ (hS_h z₀ hz₀))
  -- Compute iteratedDeriv k₀ F z₀ = (h z₀)^(L₁+L₂) * iteratedDeriv k₀ F₀ z₀
  have hF_k₀_eq : iteratedDeriv k₀ F z₀ = (h z₀) ^ (L₁ + L₂) * iteratedDeriv k₀ F₀ z₀ := by
    have h_ev : F =ᶠ[𝓝 z₀] (fun z => (h z) ^ (L₁ + L₂) * F₀ z) := by
      filter_upwards [hU_open.mem_nhds (hS_h z₀ hz₀)] with z hz
      exact hF_eq_mul z hz
    rw [h_ev.iteratedDeriv_eq k₀]
    have h_F₀_cd : ContDiffAt ℂ k₀ F₀ z₀ :=
      ((hF₀_diffOn.analyticOnNhd hU_open z₀ (hS_h z₀ hz₀)).contDiffAt).of_le le_top
    have h_pow_cd : ContDiffAt ℂ k₀ (fun z => (h z) ^ (L₁ + L₂)) z₀ :=
      ((hh.analyticAt z₀).contDiffAt.pow _).of_le le_top
    rw [iteratedDeriv_fun_mul h_pow_cd h_F₀_cd, Finset.sum_eq_single 0]
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, tsub_zero]
    · intro i hi hi0
      have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      have h_sub_lt : k₀ - i < k₀ := Nat.sub_lt_self hi_pos (Finset.mem_range.mp hi |> Nat.lt_succ_iff.mp)
      rw [hF₀_vanish_z₀ (k₀ - i) h_sub_lt, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k₀)) h0
  have hk₀_ge_M : M ≤ k₀ := by
    by_contra h_lt
    push Not at h_lt
    have h0 := hF_vanish_M ⟨z₀, hz₀⟩ k₀ h_lt
    rw [h0, mul_zero] at hF_k₀_eq
    exact hk₀_ne hF_k₀_eq
  set N₀ : ℕ := L₁ + L₂ + k₀ * D
  have hN₀_le : N₀ ≤ C_deg * k₀ := by
    have h1 : L₁ + L₂ ≤ 4 * (K₀ + 1) * s * M := hL_sum_le
    have h2 : 4 * (K₀ + 1) * s * M ≤ 4 * (K₀ + 1) * s * k₀ :=
      Nat.mul_le_mul_left _ hk₀_ge_M
    dsimp [N₀, C_deg]
    nlinarith
  have hP_poly_deg : P_poly.totalDegree ≤ L₁ + L₂ := by
    dsimp [P_poly]
    refine MvPolynomial.totalDegree_finsetSum_le fun l _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact h_monom_deg l
  have hP_poly_coeff : ∀ c : Fin m →₀ ℕ, ∃ ac : 𝓞 K, (ac : K) = P_poly.coeff c := by
    intro c
    dsimp [P_poly]
    rw [MvPolynomial.coeff_sum]
    have h_term : ∀ l : Fin L₁ × Fin L₂, ∃ tc : 𝓞 K,
        (tc : K) = (MvPolynomial.C (ξ l : K) * monom_l l).coeff c := by
      intro l
      obtain ⟨ac, hac⟩ := h_monom_coeff l c
      refine ⟨ξ l * ac, ?_⟩
      rw [MvPolynomial.coeff_C_mul]
      push_cast
      rw [← hac]
    choose tc htc using h_term
    refine ⟨∑ l : Fin L₁ × Fin L₂, tc l, ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun l _ => htc l
  have h_γ : ∃ γ : 𝓞 K, (γ : K) = (d_val : K) ^ N₀ * (d_Q : K) ^ k₀ *
      MvPolynomial.eval₂ (RingHom.id K) (y ⟨z₀, hz₀⟩) ((odeDeriv Q)^[k₀] P_poly) := by
    have h_deg : ((d_Q : K) ^ k₀ • (odeDeriv Q)^[k₀] P_poly).totalDegree ≤ N₀ := by
      refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
      refine (totalDegree_iterated_odeDeriv_le Q k₀ P_poly).trans ?_
      exact add_le_add hP_poly_deg le_rfl
    have h_coeff : ∀ c, ∃ ac : 𝓞 K,
        (ac : K) = ((d_Q : K) ^ k₀ • (odeDeriv Q)^[k₀] P_poly).coeff c := by
      intro c
      obtain ⟨ac, hac⟩ := coeff_odeDeriv_clear_denom d_Q Q hQ_clear P_poly hP_poly_coeff k₀ c
      exact ⟨ac, by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; exact hac⟩
    obtain ⟨γ, hγ⟩ := eval₂_clear_denom_mem_ringOfIntegers d_val (y ⟨z₀, hz₀⟩)
      (hy_clear ⟨z₀, hz₀⟩) ((d_Q : K) ^ k₀ • (odeDeriv Q)^[k₀] P_poly) h_coeff h_deg
    refine ⟨γ, ?_⟩
    rw [hγ, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, RingHom.id_apply]
    ring
  obtain ⟨γ, hγ⟩ := h_γ
  have h_eval_γ : σ (γ : K) =
      σ (d_val : K) ^ N₀ * σ (d_Q : K) ^ k₀ * iteratedDeriv k₀ F₀ z₀ := by
    rw [hγ]
    simp only [map_mul, map_pow]
    congr 1
    rw [iteratedDeriv_eval₂_eq_on σ Q f hU_open hf_on (fun i z hz => hODE i z hz) k₀ P_poly
      (hS_h z₀ hz₀)]
    have h_hy : (fun j => f j z₀) = (fun j => σ (y ⟨z₀, hz₀⟩ j)) :=
      funext fun j => (hy ⟨z₀, hz₀⟩ j).symm
    rw [h_hy, MvPolynomial.hom_eval₂, RingHom.comp_id]
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have h_σ0 : σ (γ : K) = 0 := by simp [h0]
    rw [h_σ0] at h_eval_γ
    have hd1 : σ (d_val : K) ≠ 0 := fun h => hd_val_K_ne (σ.map_eq_zero_iff.mp h)
    have hd2 : σ (d_Q : K) ≠ 0 := fun h => hd_Q_K_ne (σ.map_eq_zero_iff.mp h)
    have hF₀_ne : iteratedDeriv k₀ F₀ z₀ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hF_k₀_eq
      exact hk₀_ne hF_k₀_eq
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd1) (pow_ne_zero _ hd2)) hF₀_ne h_eval_γ.symm
  have h_liouville : (1 : ℝ) ≤ ‖σ (γ : K)‖ * (house (γ : K)) ^ (d - 1) :=
    (norm_algNorm_ge_one_of_ne_zero γ hγ_ne).trans
      (NumberField.norm_norm_le_norm_mul_house_pow (γ : K) σ)
  set R : ℝ := (k₀ : ℝ) ^ (1 / (2 * ρ)) + R_S
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le hM1 hk₀_ge_M
  have hR_pos : 0 < R := by positivity
  have hR_le_2k : R ≤ 2 * (k₀ : ℝ) ^ (1 / (2 * ρ)) := by
    have h1 : R_S ≤ (k₀ : ℝ) ^ (1 / (2 * ρ)) := by
      refine hM_RS.trans ?_
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hk₀_ge_M) (by positivity)
    dsimp [R]; linarith
  have hS_bound_R : ∀ w ∈ S, ‖w‖ ≤ R / 2 := fun w hw =>
    (hS_norm w hw).trans (by dsimp [R]; linarith [Real.rpow_nonneg (Nat.cast_nonneg k₀) (1 / (2 * ρ))])
  set max_ξ : ℝ := c₁ * ((C_A' * (M : ℝ)) ^ ((M : ℝ) / (K₀ : ℝ)))
  have h_Nq_eq : N_q = (K₀ + 1) * s * M := by dsimp only [N_q, p]; rw [mul_assoc]
  have hq_le_M : (q : ℝ) ≤ 4 * ((K₀ : ℝ) + 1) * s * (M : ℝ) := by
    have hq_le' : (q : ℝ) ≤ 4 * (((K₀ + 1) * s * M : ℕ) : ℝ) := by
      rw [← h_Nq_eq]; exact hq_le
    push_cast at hq_le'; linarith [hq_le']
  have hξ_house_bound : ∀ l, house (ξ l : K) ≤ max_ξ := fun l =>
    mero_xi_house_bound hs_pos hM1 hc₁1 (zero_le_one.trans hC_A1) hC_A'1 (le_max_left _ _)
      hq_le_M hp_lt_q hq_sub_p (by omega) (hξ_house l)
  have h_max_ξ_pos : 0 < max_ξ := by positivity
  set M_R : ℝ := (q : ℝ) * max_ξ * C ^ (L₁ + L₂) * Real.exp (C * R ^ ρ) ^ (L₁ + L₂)
  have hM_R_bound : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ M_R := fun z hz =>
    mero_M_R_bound σ hm g h ξ hC_pos h_max_ξ_pos hξ_house_bound h_bh h_b₁ h_b₂ z hz
  have h_schwarz := schwarz_multi hF_diff hk₀_min hz₀ hR_pos hS_bound_R hM_R_bound
  have h_norm_F₀ : ‖iteratedDeriv k₀ F₀ z₀‖ ≤ ‖iteratedDeriv k₀ F z₀‖ * C_h_inv ^ (L₁ + L₂) := by
    have h_eq : iteratedDeriv k₀ F₀ z₀ = iteratedDeriv k₀ F z₀ * (h z₀)⁻¹ ^ (L₁ + L₂) := by
      rw [hF_k₀_eq, inv_pow]
      field_simp [hS_h z₀ hz₀]
    rw [h_eq, norm_mul, norm_pow, norm_inv]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (hC_h_inv_bound z₀ hz₀) _)
      (norm_nonneg _)
  -- Bound house ↑γ
  have h_polyHouse_P : polyHouse P_poly ≤ (q : ℝ) * max_ξ := by
    dsimp [P_poly]
    refine (polyHouse_sum_le _ _).trans ?_
    have h_sum_le : ∑ l : Fin L₁ × Fin L₂, polyHouse (MvPolynomial.C (ξ l : K) * monom_l l) ≤
        ∑ _l : Fin L₁ × Fin L₂, max_ξ := by
      refine Finset.sum_le_sum fun l _ => ?_
      refine (polyHouse_mul_le _ _).trans ?_
      have h_C_house : polyHouse (MvPolynomial.C (ξ l : K) : MvPolynomial (Fin m) K) ≤ max_ξ := by
        rw [← MvPolynomial.monomial_zero', polyHouse_monomial]
        exact hξ_house_bound l
      calc polyHouse (MvPolynomial.C (ξ l : K) : MvPolynomial (Fin m) K) * polyHouse (monom_l l)
        _ ≤ max_ξ * 1 := mul_le_mul h_C_house (h_monom_house l) (polyHouse_nonneg _) h_max_ξ_pos.le
        _ = max_ξ := mul_one max_ξ
    refine h_sum_le.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
  have h_house_γ : house (γ : K) ≤
      (house (d_val : K) ^ C_deg * house (d_Q : K) * ((C_deg : ℝ) * H) * Y ^ C_deg) ^ k₀ *
        (k₀ : ℝ) ^ k₀ * ((q : ℝ) * max_ξ) := by
    have h_sup_eq : Finset.univ.sup (fun i : Fin m => (Q i).totalDegree) = D := rfl
    have h_deg_sub : P_poly.totalDegree + k₀ * Finset.univ.sup (fun i => (Q i).totalDegree) ≤ C_deg * k₀ := by
      rw [h_sup_eq]; exact (add_le_add hP_poly_deg le_rfl).trans hN₀_le
    have h_deg_it : ((odeDeriv Q)^[k₀] P_poly).totalDegree ≤ C_deg * k₀ :=
      (totalDegree_iterated_odeDeriv_le Q k₀ P_poly).trans h_deg_sub
    exact mero_house_γ Q d_val d_Q (y ⟨z₀, hz₀⟩) P_poly γ hY1 hH1 hH_bound (hY_bound ⟨z₀, hz₀⟩)
      hd_val_house1 (Nat.cast_nonneg q) h_max_ξ_pos.le hN₀_le h_deg_it h_deg_sub h_polyHouse_P hγ
  -- Bound the exponential factor
  have h_exp_bound : Real.exp (C * R ^ ρ) ^ (L₁ + L₂) ≤ Real.exp (C * C_exp) ^ k₀ :=
    mero_exp_bound hρ hρ_pos hR_pos hC_pos hR_le_2k hL₁_le rfl hs_pos hk₀_pos
      (by
        rw [h_Nq_eq]; push_cast; rw [mul_assoc]
        have h_nonneg : 0 ≤ ((K₀ : ℝ) + 1) * (s : ℝ) :=
          mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk₀_ge_M) h_nonneg) rfl
  have h_diff_pos : δ < (s : ℝ) / (2 * ρ) - ((d : ℝ) + (d : ℝ) / (K₀ : ℝ)) := by
    have hδ_eq : δ = ((s : ℝ) / (2 * ρ) - (d : ℝ)) / 2 := rfl
    linarith
  exact mero_final_contradiction σ d_val d_Q γ F F₀ S z₀ h2ρ_pos hδ_pos hd_pos hs_pos
    hM1 hk₀_ge_M hk₀_pos (by omega) hC1 hC_A'1 hC_h_inv_1 hR_S1 hH1 hY1 hc₁1 hR_pos
    h_max_ξ_pos hC_final_pos h_diff_pos hM₀_gt (le_max_left _ _)
    hN₀_le hL_sum_le hq_le_M hS_norm hz₀ (le_add_of_nonneg_right (zero_le_one.trans hR_S1)) rfl
    h_exp_bound rfl h_schwarz rfl h_norm_F₀ h_eval_γ h_liouville h_house_γ rfl

end MainTheorem

end SchneiderLang
