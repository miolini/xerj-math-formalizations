module

public import Mathlib

/-!
# Lax-Richtmyer Equivalence Theorem

This file formalizes the Lax-Richtmyer equivalence theorem for linear evolution equations
on a real Banach space: given a well-posed linear evolution semigroup `E(t)` on `[0, T]`
and a consistent one-step finite-difference scheme `C(Δt)`, the scheme is Lax-Richtmyer
stable if and only if it is convergent.

## Main Definitions and Results
- `LaxRichtmyer.IsStable`: Lax-Richtmyer stability (`∃ Δt₀ > 0, ∃ M, ∀ n Δt, ... ‖C Δt ^ n‖ ≤ M`).
- `LaxRichtmyer.IsConsistent`: consistency on a dense subspace uniformly along trajectories.
- `LaxRichtmyer.IsConvergent`: convergence `C(Δt)^n x → E(t) x` as `Δt → 0`, `n * Δt → t`.
- `LaxRichtmyer.lax_richtmyer_telescoping`: telescoping error identity for `C(Δt)^n - E(n * Δt)`.
- `LaxRichtmyer.lax_richtmyer_equivalence`: `IsStable C T ↔ IsConvergent C E T`.
-/

public section

namespace LaxRichtmyer

open Metric

/-- Lax-Richtmyer stability on `[0, T]`: there exist `Δt₀ > 0` and `M : ℝ` such that
`‖C Δt ^ n‖ ≤ M` for all `0 < Δt ≤ Δt₀` and `n * Δt ≤ T`. -/
def IsStable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : ℝ → (X →L[ℝ] X)) (T : ℝ) : Prop :=
  ∃ Δt₀ > 0, ∃ M : ℝ, ∀ (n : ℕ) (Δt : ℝ), 0 < Δt → Δt ≤ Δt₀ → (n : ℝ) * Δt ≤ T →
    ‖C Δt ^ n‖ ≤ M

/-- Consistency of the one-step scheme `C` with the evolution family `E` on a subspace `D`
uniformly along trajectories on `[0, T]`. -/
def IsConsistent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C E : ℝ → (X →L[ℝ] X)) (D : Submodule ℝ X) (T : ℝ) : Prop :=
  ∀ u ∈ D, ∀ ε > 0, ∃ δ > 0, ∀ Δt : ℝ, 0 < Δt → Δt < δ → ∀ s ∈ Set.Icc 0 T,
    ‖(C Δt - E Δt) (E s u)‖ ≤ ε * Δt

/-- Convergence of the scheme `C` to `E` on `[0, T]`: for every `t ∈ [0, T]` and `x : X`,
`C(Δt)^n x → E(t) x` as `Δt → 0⁺` and `n * Δt → t` with `n * Δt ≤ T`. -/
def IsConvergent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C E : ℝ → (X →L[ℝ] X)) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ (x : X), ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (Δt : ℝ),
    0 < Δt → Δt < δ → (n : ℝ) * Δt ≤ T → |(n : ℝ) * Δt - t| < δ →
      ‖(C Δt ^ n) x - E t x‖ ≤ ε

/-- Telescoping identity for the global discretization error:
`C(Δt)^n u - E(n * Δt) u = ∑ j ∈ Finset.range n, C(Δt)^(n - 1 - j) ((C(Δt) - E(Δt)) (E(j * Δt) u))`. -/
theorem lax_richtmyer_telescoping {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C E : ℝ → (X →L[ℝ] X))
    (hE_zero : E 0 = ContinuousLinearMap.id ℝ X)
    (hE_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → E (s + t) = E s ∘L E t)
    (n : ℕ) (Δt : ℝ) (hΔt : 0 ≤ Δt) (u : X) :
    (C Δt ^ n) u - E ((n : ℝ) * Δt) u =
      ∑ j ∈ Finset.range n,
        (C Δt ^ (n - 1 - j)) ((C Δt - E Δt) (E ((j : ℝ) * Δt) u)) := by
  induction n with
  | zero =>
      simp [hE_zero]
  | succ m ihm =>
      have h_semigroup : E (((m + 1 : ℕ) : ℝ) * Δt) = E Δt ∘L E ((m : ℝ) * Δt) := by
        have hmul : (((m + 1 : ℕ) : ℝ) * Δt) = Δt + (m : ℝ) * Δt := by
          push_cast; ring
        rw [hmul]
        exact hE_add Δt ((m : ℝ) * Δt) hΔt (mul_nonneg (Nat.cast_nonneg m) hΔt)
      have h_pow : (C Δt ^ (m + 1)) u = C Δt ((C Δt ^ m) u) := by
        rw [pow_succ']
        rfl
      rw [h_pow, h_semigroup, ContinuousLinearMap.comp_apply]
      have h_split : C Δt ((C Δt ^ m) u) - E Δt (E ((m : ℝ) * Δt) u) =
          C Δt ((C Δt ^ m) u - E ((m : ℝ) * Δt) u) +
            (C Δt - E Δt) (E ((m : ℝ) * Δt) u) := by
        rw [map_sub]
        change C Δt ((C Δt ^ m) u) - E Δt (E ((m : ℝ) * Δt) u) =
          (C Δt ((C Δt ^ m) u) - C Δt (E ((m : ℝ) * Δt) u)) + (C Δt (E ((m : ℝ) * Δt) u) - E Δt (E ((m : ℝ) * Δt) u))
        abel
      rw [h_split, ihm, map_sum, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have h_exp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
        rw [h_exp, pow_succ']
        rfl
      · simp

/-- **Lax-Richtmyer equivalence theorem**: For a well-posed linear evolution semigroup `E`
on `[0, T]` and a consistent one-step scheme `C`, `C` is Lax-Richtmyer stable if and only if
`C` is convergent. -/
theorem lax_richtmyer_equivalence {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X]
    (C E : ℝ → (X →L[ℝ] X)) (D : Submodule ℝ X) (hD_dense : Dense (D : Set X))
    (T : ℝ) (hT : 0 < T)
    (hE_zero : E 0 = ContinuousLinearMap.id ℝ X)
    (hE_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → E (s + t) = E s ∘L E t)
    (hE_bound : ∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ‖E t‖ ≤ K)
    (hE_cont : ∀ x : X, ContinuousOn (fun t => E t x) (Set.Icc 0 T))
    (h_cons : IsConsistent C E D T) :
    IsStable C T ↔ IsConvergent C E T := by
  obtain ⟨K, hK⟩ := hE_bound
  have hK_nonneg : 0 ≤ K := le_trans (norm_nonneg (E 0)) (hK 0 ⟨le_rfl, hT.le⟩)
  constructor
  · intro ⟨Δt₀, hΔt₀, M, hM⟩ t ht x ε hε
    have hM_nonneg : 0 ≤ M := by
      have := hM 0 (min Δt₀ T) (lt_min hΔt₀ hT) (min_le_left _ _) (by simp [hT.le])
      exact le_trans (norm_nonneg _) this
    let α : ℝ := M + K + 1
    have hα : 0 < α := by positivity
    obtain ⟨u, huD, hux⟩ := Metric.mem_closure_iff.mp (hD_dense x) (ε / (4 * α)) (by positivity)
    have h_ux_norm : ‖x - u‖ < ε / (4 * α) := by simpa [dist_eq_norm] using hux
    have h_cons_u := h_cons u huD (ε / (4 * T * (M + 1))) (by positivity)
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := h_cons_u
    have h_cont_u : ContinuousWithinAt (fun s => E s u) (Set.Icc 0 T) t := hE_cont u t ht
    rw [Metric.continuousWithinAt_iff] at h_cont_u
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := h_cont_u (ε / 4) (by positivity)
    let δ : ℝ := min Δt₀ (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min hΔt₀ (lt_min hδ₁ hδ₂)
    refine ⟨δ, hδ, fun n Δt hΔt_pos hΔt_lt hnΔt_le hnΔt_close => ?_⟩
    have hΔt_le_Δt₀ : Δt ≤ Δt₀ := (le_of_lt hΔt_lt).trans (min_le_left _ _)
    have hΔt_lt_δ₁ : Δt < δ₁ := lt_of_lt_of_le hΔt_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hnΔt_close_δ₂ : |(n : ℝ) * Δt - t| < δ₂ :=
      lt_of_lt_of_le hnΔt_close ((min_le_right _ _).trans (min_le_right _ _))
    have hCn_bound : ‖C Δt ^ n‖ ≤ M := hM n Δt hΔt_pos hΔt_le_Δt₀ hnΔt_le
    have h_term1 : ‖(C Δt ^ n) (x - u)‖ ≤ ε / 4 := by
      calc ‖(C Δt ^ n) (x - u)‖ ≤ ‖C Δt ^ n‖ * ‖x - u‖ := (C Δt ^ n).le_opNorm _
        _ ≤ M * (ε / (4 * α)) := mul_le_mul hCn_bound h_ux_norm.le (norm_nonneg _) hM_nonneg
        _ ≤ α * (ε / (4 * α)) := mul_le_mul_of_nonneg_right (by dsimp only [α]; linarith) (by positivity)
        _ = ε / 4 := by field_simp [hα.ne']
    have h_term2 : ‖(C Δt ^ n) u - E ((n : ℝ) * Δt) u‖ ≤ ε / 4 := by
      rw [lax_richtmyer_telescoping C E hE_zero hE_add n Δt hΔt_pos.le u]
      have h_each : ∀ j ∈ Finset.range n,
          ‖(C Δt ^ (n - 1 - j)) ((C Δt - E Δt) (E ((j : ℝ) * Δt) u))‖ ≤
            M * ((ε / (4 * T * (M + 1))) * Δt) := by
        intro j hj
        have hjn : j < n := Finset.mem_range.mp hj
        have hjΔt_mem : (j : ℝ) * Δt ∈ Set.Icc 0 T := by
          refine ⟨mul_nonneg (Nat.cast_nonneg j) hΔt_pos.le, ?_⟩
          have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hjn.le
          exact (mul_le_mul_of_nonneg_right hj_le hΔt_pos.le).trans hnΔt_le
        have h_stab_j : ‖C Δt ^ (n - 1 - j)‖ ≤ M := by
          refine hM (n - 1 - j) Δt hΔt_pos hΔt_le_Δt₀ ?_
          have h_le : ((n - 1 - j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
          exact (mul_le_mul_of_nonneg_right h_le hΔt_pos.le).trans hnΔt_le
        have h_cons_j := hδ₁_spec Δt hΔt_pos hΔt_lt_δ₁ ((j : ℝ) * Δt) hjΔt_mem
        calc ‖(C Δt ^ (n - 1 - j)) ((C Δt - E Δt) (E ((j : ℝ) * Δt) u))‖
            ≤ ‖C Δt ^ (n - 1 - j)‖ * ‖(C Δt - E Δt) (E ((j : ℝ) * Δt) u)‖ :=
              (C Δt ^ (n - 1 - j)).le_opNorm _
          _ ≤ M * ((ε / (4 * T * (M + 1))) * Δt) :=
              mul_le_mul h_stab_j h_cons_j (norm_nonneg _) hM_nonneg
      calc ‖∑ j ∈ Finset.range n, (C Δt ^ (n - 1 - j)) ((C Δt - E Δt) (E ((j : ℝ) * Δt) u))‖
          ≤ ∑ j ∈ Finset.range n, ‖(C Δt ^ (n - 1 - j)) ((C Δt - E Δt) (E ((j : ℝ) * Δt) u))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, (M * ((ε / (4 * T * (M + 1))) * Δt)) :=
            Finset.sum_le_sum h_each
        _ = ((n : ℝ) * Δt) * (M * (ε / (4 * T * (M + 1)))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ T * (M * (ε / (4 * T * (M + 1)))) :=
            mul_le_mul_of_nonneg_right hnΔt_le (by positivity)
        _ ≤ T * ((M + 1) * (ε / (4 * T * (M + 1)))) := by
            refine mul_le_mul_of_nonneg_left ?_ hT.le
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 4 := by
            have hM1 : M + 1 ≠ 0 := by linarith
            field_simp [hT.ne', hM1]
    have h_term3 : ‖E ((n : ℝ) * Δt) u - E t u‖ ≤ ε / 4 := by
      have hnΔt_mem : (n : ℝ) * Δt ∈ Set.Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg n) hΔt_pos.le, hnΔt_le⟩
      have hdist : dist ((n : ℝ) * Δt) t < δ₂ := by
        simpa [Real.dist_eq] using hnΔt_close_δ₂
      simpa [dist_eq_norm] using (hδ₂_spec hnΔt_mem hdist).le
    have h_term4 : ‖E t (u - x)‖ ≤ ε / 4 := by
      calc ‖E t (u - x)‖ ≤ ‖E t‖ * ‖u - x‖ := (E t).le_opNorm _
        _ ≤ K * (ε / (4 * α)) := by
            rw [norm_sub_rev]
            exact mul_le_mul (hK t ht) h_ux_norm.le (norm_nonneg _) hK_nonneg
        _ ≤ α * (ε / (4 * α)) := mul_le_mul_of_nonneg_right (by dsimp only [α]; linarith) (by positivity)
        _ = ε / 4 := by field_simp [hα.ne']
    have h_decomp : (C Δt ^ n) x - E t x =
        (C Δt ^ n) (x - u) + ((C Δt ^ n) u - E ((n : ℝ) * Δt) u) +
          (E ((n : ℝ) * Δt) u - E t u) + E t (u - x) := by
      rw [map_sub, map_sub]
      abel
    rw [h_decomp]
    calc ‖(C Δt ^ n) (x - u) + ((C Δt ^ n) u - E ((n : ℝ) * Δt) u) +
          (E ((n : ℝ) * Δt) u - E t u) + E t (u - x)‖
        ≤ ‖(C Δt ^ n) (x - u) + ((C Δt ^ n) u - E ((n : ℝ) * Δt) u) +
            (E ((n : ℝ) * Δt) u - E t u)‖ + ‖E t (u - x)‖ := norm_add_le _ _
      _ ≤ ‖(C Δt ^ n) (x - u) + ((C Δt ^ n) u - E ((n : ℝ) * Δt) u)‖ +
            ‖E ((n : ℝ) * Δt) u - E t u‖ + ‖E t (u - x)‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ (‖(C Δt ^ n) (x - u)‖ + ‖(C Δt ^ n) u - E ((n : ℝ) * Δt) u‖) +
            ‖E ((n : ℝ) * Δt) u - E t u‖ + ‖E t (u - x)‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 := by gcongr
      _ = ε := by ring
  · intro h_conv
    by_contra h_not_stab
    simp only [IsStable, not_exists, not_and, not_forall, not_le] at h_not_stab
    have h_seq : ∀ k : ℕ, ∃ (n : ℕ) (Δt : ℝ),
        0 < Δt ∧ Δt ≤ 1 / ((k : ℝ) + 1) ∧ (n : ℝ) * Δt ≤ T ∧ (k : ℝ) < ‖C Δt ^ n‖ := by
      intro k
      obtain ⟨n, Δt, hΔt_pos, hΔt_le, hnΔt_le, hk⟩ :=
        h_not_stab (1 / ((k : ℝ) + 1)) (by positivity) k
      exact ⟨n, Δt, hΔt_pos, hΔt_le, hnΔt_le, hk⟩
    choose n_seq Δt_seq hΔt_pos hΔt_le hnΔt_le hk_gt using h_seq
    let g : ℕ → (X →L[ℝ] X) := fun k => C (Δt_seq k) ^ (n_seq k)
    have h_ptwise : ∀ x : X, ∃ B : ℝ, ∀ k : ℕ, ‖g k x‖ ≤ B := by
      intro x
      have h_cover : ∀ t ∈ Set.Icc 0 T, ∃ δ > 0, ∀ (n : ℕ) (Δt : ℝ),
          0 < Δt → Δt < δ → (n : ℝ) * Δt ≤ T → |(n : ℝ) * Δt - t| < δ →
            ‖(C Δt ^ n) x‖ ≤ K * ‖x‖ + 1 := by
        intro t ht
        obtain ⟨δ, hδ, hδ_spec⟩ := h_conv t ht x 1 zero_lt_one
        refine ⟨δ, hδ, fun n Δt hΔt_pos hΔt_lt hnΔt_le hnΔt_close => ?_⟩
        have h1 := hδ_spec n Δt hΔt_pos hΔt_lt hnΔt_le hnΔt_close
        have h2 : ‖E t x‖ ≤ K * ‖x‖ := le_trans ((E t).le_opNorm x)
          (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg x))
        calc ‖(C Δt ^ n) x‖ = ‖((C Δt ^ n) x - E t x) + E t x‖ := by abel_nf
          _ ≤ ‖(C Δt ^ n) x - E t x‖ + ‖E t x‖ := norm_add_le _ _
          _ ≤ 1 + K * ‖x‖ := add_le_add h1 h2
          _ = K * ‖x‖ + 1 := add_comm _ _
      choose δ_fn hδ_pos hδ_bound using fun t : Set.Icc 0 T => h_cover t.1 t.2
      let U : Set.Icc 0 T → Set ℝ := fun t => Metric.ball t.1 (δ_fn t)
      have hU_open : ∀ t : Set.Icc 0 T, IsOpen (U t) := fun t => Metric.isOpen_ball
      have h_sub_cover : Set.Icc 0 T ⊆ ⋃ t : Set.Icc 0 T, U t := fun s hs =>
        Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδ_pos ⟨s, hs⟩)⟩
      obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U hU_open h_sub_cover
      have hF_ne : F.Nonempty := by
        by_contra hF_empty
        rw [Finset.not_nonempty_iff_eq_empty.mp hF_empty] at hF
        have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
        have := hF h0
        simp at this
      let δ₀ : ℝ := F.inf' hF_ne δ_fn
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hF_ne).mpr fun t _ => hδ_pos t
      obtain ⟨K₀', hK₀'⟩ := exists_nat_one_div_lt hδ₀_pos
      let K₀ : ℕ := max K₀' 1
      have hK₀_pos : 0 < K₀ := by positivity
      have hK₀ : 1 / ((K₀ : ℝ) + 1) < δ₀ := by
        calc 1 / ((K₀ : ℝ) + 1) ≤ 1 / ((K₀' : ℝ) + 1) := by
              apply div_le_div_of_nonneg_left zero_le_one (by positivity)
              exact_mod_cast Nat.succ_le_succ (le_max_left K₀' 1)
          _ < δ₀ := hK₀'
      let B : ℝ := max (K * ‖x‖ + 1)
        (Finset.sup' (Finset.range K₀) ⟨0, Finset.mem_range.mpr hK₀_pos⟩ fun k => ‖g k x‖)
      refine ⟨B, fun k => ?_⟩
      by_cases hk : k < K₀
      · exact le_trans (Finset.le_sup' (fun j => ‖g j x‖) (Finset.mem_range.mpr hk))
          (le_max_right _ _)
      · push Not at hk
        have hΔt_lt_δ₀ : Δt_seq k < δ₀ := by
          calc Δt_seq k ≤ 1 / ((k : ℝ) + 1) := hΔt_le k
            _ ≤ 1 / ((K₀ : ℝ) + 1) := by
                apply div_le_div_of_nonneg_left zero_le_one (by positivity)
                exact_mod_cast Nat.succ_le_succ hk
            _ < δ₀ := hK₀
        have hnΔt_mem : (n_seq k : ℝ) * Δt_seq k ∈ Set.Icc 0 T :=
          ⟨mul_nonneg (Nat.cast_nonneg _) (hΔt_pos k).le, hnΔt_le k⟩
        obtain ⟨t, htF, ht_mem⟩ := Set.mem_iUnion₂.mp (hF hnΔt_mem)
        have hδ₀_le_t : δ₀ ≤ δ_fn t := Finset.inf'_le δ_fn htF
        have h_dist : |(n_seq k : ℝ) * Δt_seq k - t.1| < δ_fn t := by
          simpa [U, Metric.mem_ball, Real.dist_eq] using ht_mem
        exact le_trans (hδ_bound t (n_seq k) (Δt_seq k) (hΔt_pos k)
          (lt_of_lt_of_le hΔt_lt_δ₀ hδ₀_le_t) (hnΔt_le k) h_dist) (le_max_left _ _)
    obtain ⟨B', hB'⟩ := banach_steinhaus h_ptwise
    obtain ⟨k, hk⟩ := exists_nat_gt B'
    have h1 := hB' k
    have h2 := hk_gt k
    linarith

end LaxRichtmyer

end section
