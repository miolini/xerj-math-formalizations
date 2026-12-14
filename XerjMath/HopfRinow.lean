/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Hopf-Rinow Theorem (Locally Compact Length Metric Spaces)

This file formalizes the Hopf-Rinow theorem for locally compact metric spaces `X` with the
approximate midpoint property `HasApproxMidpoints X`:
1. `hopf_rinow_proper`: `CompleteSpace X ↔ ProperSpace X`.
2. `exists_exactMidpoint`: every pair `(a, b)` in a proper space with `HasApproxMidpoints`
   admits an exact midpoint `m` with `dist a m = dist a b / 2` and `dist m b = dist a b / 2`.
3. `hopf_rinow_geodesic`: in a complete, locally compact metric space with `HasApproxMidpoints`,
   every pair `x, y : X` is joined by a minimizing isometric geodesic `γ : ℝ → X` with
   `γ 0 = x`, `γ (dist x y) = y`, and `∀ s ∈ [0, dist x y], ∀ t ∈ [0, dist x y], dist (γ s) (γ t) = |s - t|`.
-/

@[expose] public section

namespace HopfRinow

open Metric Filter Topology

/-- A metric space has the approximate midpoint property if for every `x, y : X` and `ε > 0`,
there exists `z : X` with `dist x z ≤ dist x y / 2 + ε` and `dist z y ≤ dist x y / 2 + ε`. -/
def HasApproxMidpoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x y : X) {ε : ℝ}, 0 < ε → ∃ z : X, dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε

section Helpers

private lemma exists_dyadic_approx {X : Type*} [MetricSpace X] (hX : HasApproxMidpoints X) :
    ∀ (n : ℕ) (x y : X) (k : ℕ), k ≤ 2 ^ n → ∀ {ε : ℝ}, 0 < ε →
      ∃ z : X, dist x z ≤ (k : ℝ) / (2 ^ n : ℝ) * dist x y + ε ∧
               dist z y ≤ (1 - (k : ℝ) / (2 ^ n : ℝ)) * dist x y + ε := by
  intro n
  induction n with
  | zero =>
    intro x y k hk ε hε
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · refine ⟨x, ?_, ?_⟩
      · simp; exact hε.le
      · simp; linarith
    · refine ⟨y, ?_, ?_⟩
      · simp; linarith
      · simp; exact hε.le
  | succ n ih =>
    intro x y k hk ε hε
    obtain ⟨m, hm1, hm2⟩ := hX x y (by positivity : 0 < ε / 4)
    by_cases hk_half : k ≤ 2 ^ n
    · obtain ⟨z, hz1, hz2⟩ := ih x m k hk_half (half_pos hε)
      refine ⟨z, ?_, ?_⟩
      · have h1 : (k : ℝ) / (2 ^ n : ℝ) * dist x m ≤
            (k : ℝ) / (2 ^ (n + 1) : ℝ) * dist x y + (k : ℝ) / (2 ^ n : ℝ) * (ε / 4) := by
          have h_le : (k : ℝ) / (2 ^ n : ℝ) * dist x m ≤
              (k : ℝ) / (2 ^ n : ℝ) * (dist x y / 2 + ε / 4) :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
          have h_eq : (k : ℝ) / (2 ^ n : ℝ) * (dist x y / 2 + ε / 4) =
              (k : ℝ) / (2 ^ (n + 1) : ℝ) * dist x y + (k : ℝ) / (2 ^ n : ℝ) * (ε / 4) := by
            rw [pow_succ]; ring
          linarith
        have h2 : (k : ℝ) / (2 ^ n : ℝ) * (ε / 4) ≤ ε / 4 := by
          have hk_le1 : (k : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast hk_half
          nlinarith
        linarith
      · have h_tri : dist z y ≤ dist z m + dist m y := dist_triangle z m y
        have h_coeff : (1 - (k : ℝ) / (2 ^ n : ℝ)) * dist x m + dist x y / 2 ≤
            (1 - (k : ℝ) / (2 ^ (n + 1) : ℝ)) * dist x y + (1 - (k : ℝ) / (2 ^ n : ℝ)) * (ε / 4) := by
          have h_nn : 0 ≤ 1 - (k : ℝ) / (2 ^ n : ℝ) := by
            rw [sub_nonneg, div_le_one (by positivity)]
            exact_mod_cast hk_half
          have h1 : (1 - (k : ℝ) / (2 ^ n : ℝ)) * dist x m ≤
              (1 - (k : ℝ) / (2 ^ n : ℝ)) * (dist x y / 2 + ε / 4) :=
            mul_le_mul_of_nonneg_left hm1 h_nn
          have h_eq : (1 - (k : ℝ) / (2 ^ n : ℝ)) * (dist x y / 2 + ε / 4) + dist x y / 2 =
              (1 - (k : ℝ) / (2 ^ (n + 1) : ℝ)) * dist x y +
                (1 - (k : ℝ) / (2 ^ n : ℝ)) * (ε / 4) := by
            rw [pow_succ]; ring
          linarith
        have h2 : (1 - (k : ℝ) / (2 ^ n : ℝ)) * (ε / 4) ≤ ε / 4 := by
          have h_le1 : 1 - (k : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
            have : 0 ≤ (k : ℝ) / (2 ^ n : ℝ) := by positivity
            linarith
          nlinarith
        linarith
    · have hk_sub : k - 2 ^ n ≤ 2 ^ n := by omega
      obtain ⟨z, hz1, hz2⟩ := ih m y (k - 2 ^ n) hk_sub (half_pos hε)
      have hk_cast : ((k - 2 ^ n : ℕ) : ℝ) = (k : ℝ) - (2 ^ n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      refine ⟨z, ?_, ?_⟩
      · have h_tri : dist x z ≤ dist x m + dist m z := dist_triangle x m z
        have h_nn : 0 ≤ ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) := by positivity
        have h1 : ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) * dist m y ≤
            ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) * (dist x y / 2 + ε / 4) :=
          mul_le_mul_of_nonneg_left hm2 h_nn
        have h_eq : dist x y / 2 + ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) * (dist x y / 2) =
            (k : ℝ) / (2 ^ (n + 1) : ℝ) * dist x y := by
          rw [hk_cast, pow_succ]
          have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
          field_simp [h2n]; ring
        have h_eps : ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) * (ε / 4) ≤ ε / 4 := by
          have h_le1 : ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast hk_sub
          nlinarith
        linarith
      · have h_nn : 0 ≤ 1 - ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) := by
          rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hk_sub
        have h1 : (1 - ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ)) * dist m y ≤
            (1 - ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ)) * (dist x y / 2 + ε / 4) :=
          mul_le_mul_of_nonneg_left hm2 h_nn
        have h_eq : (1 - ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ)) * (dist x y / 2) =
            (1 - (k : ℝ) / (2 ^ (n + 1) : ℝ)) * dist x y := by
          rw [hk_cast, pow_succ]
          have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
          field_simp [h2n]; ring
        have h_eps : (1 - ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ)) * (ε / 4) ≤ ε / 4 := by
          have h_le1 : 1 - ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
            have : 0 ≤ ((k - 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) := by positivity
            linarith
          nlinarith
        linarith

private lemma exists_point_in_ball_near {X : Type*} [MetricSpace X] (hX : HasApproxMidpoints X)
    (x₀ y : X) {R δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : 2 * δ < R)
    (hy_hi : dist x₀ y ≤ R + δ / 4) (hy_lo : R - δ < dist x₀ y) :
    ∃ w ∈ closedBall x₀ (R - δ), dist w y ≤ 2 * δ := by
  have hxy_pos : 0 < dist x₀ y := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + δ / 4) / (δ / 4))
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h_step : dist x₀ y / (2 ^ n : ℝ) < δ / 4 := by
    have h_lt : (n : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : (R + δ / 4) / (2 ^ n : ℝ) < δ / 4 := by
      rw [div_lt_iff₀ h2n_pos]
      have h_mul : R + δ / 4 < (n : ℝ) * (δ / 4) := (div_lt_iff₀ (by positivity)).mp hn
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hy_hi h2n_pos.le) h1
  let target : ℝ := (R - 5 * δ / 4) * (2 ^ n : ℝ) / dist x₀ y
  have h_target_pos : 0 < target := div_pos (mul_pos (by linarith) h2n_pos) hxy_pos
  let k : ℕ := Nat.floor target
  have hk_le_target : (k : ℝ) ≤ target := Nat.floor_le h_target_pos.le
  have h_target_lt_2n : target < (2 ^ n : ℝ) := by
    dsimp [target]
    rw [div_lt_iff₀ hxy_pos]
    have : R - 5 * δ / 4 < dist x₀ y := by linarith
    rw [mul_comm (2 ^ n : ℝ) (dist x₀ y)]
    exact mul_lt_mul_of_pos_right this h2n_pos
  have hk_le_2n : k ≤ 2 ^ n := by
    have : (k : ℝ) ≤ (2 ^ n : ℝ) := hk_le_target.trans h_target_lt_2n.le
    exact_mod_cast this
  obtain ⟨w, hw1, hw2⟩ := exists_dyadic_approx hX n x₀ y k hk_le_2n (by positivity : 0 < δ / 4)
  refine ⟨w, ?_, ?_⟩
  · rw [mem_closedBall, dist_comm]
    have h_mul : (k : ℝ) / (2 ^ n : ℝ) * dist x₀ y ≤ R - 5 * δ / 4 := by
      calc (k : ℝ) / (2 ^ n : ℝ) * dist x₀ y
          ≤ target / (2 ^ n : ℝ) * dist x₀ y := by gcongr
        _ = R - 5 * δ / 4 := by
            dsimp [target]; field_simp [h2n_pos.ne', hxy_pos.ne']
    linarith
  · have h_lt_floor : target < (k : ℝ) + 1 := Nat.lt_floor_add_one target
    have h_mul_lo : R - 3 * δ / 2 < (k : ℝ) / (2 ^ n : ℝ) * dist x₀ y := by
      have h1 : target / (2 ^ n : ℝ) * dist x₀ y < ((k : ℝ) + 1) / (2 ^ n : ℝ) * dist x₀ y := by
        gcongr
      have h2 : target / (2 ^ n : ℝ) * dist x₀ y = R - 5 * δ / 4 := by
        dsimp [target]; field_simp [h2n_pos.ne', hxy_pos.ne']
      have h3 : ((k : ℝ) + 1) / (2 ^ n : ℝ) * dist x₀ y =
          (k : ℝ) / (2 ^ n : ℝ) * dist x₀ y + dist x₀ y / (2 ^ n : ℝ) := by ring
      linarith
    linarith

end Helpers

/-- **Part 1 — Hopf-Rinow Theorem (Completeness ↔ Properness)**:
A locally compact metric space with the approximate midpoint property is complete if and only if
it is proper (every closed ball is compact). -/
theorem hopf_rinow_proper {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    (hX : HasApproxMidpoints X) : CompleteSpace X ↔ ProperSpace X := by
  refine ⟨fun h_comp => ?_, fun h_prop => inferInstance⟩
  refine ⟨fun x₀ r₀ => ?_⟩
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ IsCompact (closedBall x₀ r)}
  have hS_zero : 0 ∈ S := ⟨le_rfl, by simp⟩
  obtain ⟨r₁, hr₁_pos, hr₁_comp⟩ := exists_isCompact_closedBall x₀
  have hS_pos : r₁ ∈ S := ⟨hr₁_pos.le, hr₁_comp⟩
  suffices h_unbdd : ¬ BddAbove S by
    have : ∃ r ∈ S, r₀ < r := by
      by_contra h_all
      push Not at h_all
      exact h_unbdd ⟨r₀, fun r hr => h_all r hr⟩
    rcases this with ⟨r, ⟨_, hr_comp⟩, hr_gt⟩
    exact hr_comp.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hr_gt.le)
  intro h_bdd
  let R : ℝ := sSup S
  have hR_pos : 0 < R := lt_of_lt_of_le hr₁_pos (le_csSup h_bdd hS_pos)
  have h_lt_R_comp : ∀ r < R, IsCompact (closedBall x₀ r) := by
    intro r hr
    obtain ⟨s, hs_mem, hrs⟩ := exists_lt_of_lt_csSup ⟨0, hS_zero⟩ hr
    exact hs_mem.2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hrs.le)
  have hR_comp : IsCompact (closedBall x₀ R) := by
    rw [isCompact_iff_totallyBounded_isComplete]
    refine ⟨?_, isClosed_closedBall.isComplete⟩
    rw [Metric.totallyBounded_iff]
    intro ε hε
    let δ : ℝ := min (ε / 4) (R / 3)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : 2 * δ < R := by
      have : δ ≤ R / 3 := min_le_right _ _
      linarith
    have hR_sub_comp : IsCompact (closedBall x₀ (R - δ)) := h_lt_R_comp (R - δ) (by linarith)
    obtain ⟨F, hF_fin, hF_cov⟩ :=
      Metric.totallyBounded_iff.mp hR_sub_comp.totallyBounded δ hδ_pos
    refine ⟨F, hF_fin, fun y hy => ?_⟩
    rw [mem_closedBall, dist_comm] at hy
    by_cases hy_in : dist x₀ y ≤ R - δ
    · have hy_mem : y ∈ closedBall x₀ (R - δ) := by rwa [mem_closedBall, dist_comm]
      rcases Set.mem_iUnion₂.mp (hF_cov hy_mem) with ⟨p, hpF, hp_ball⟩
      refine Set.mem_iUnion₂.mpr ⟨p, hpF, ?_⟩
      rw [mem_ball] at hp_ball ⊢
      have : δ ≤ ε := by have := min_le_left (ε / 4) (R / 3); linarith
      linarith
    · push Not at hy_in
      obtain ⟨w, hw_mem, hwy⟩ :=
        exists_point_in_ball_near hX x₀ y hδ_pos hδ_lt (by linarith) hy_in
      rcases Set.mem_iUnion₂.mp (hF_cov hw_mem) with ⟨p, hpF, hp_ball⟩
      refine Set.mem_iUnion₂.mpr ⟨p, hpF, ?_⟩
      rw [mem_ball] at hp_ball ⊢
      have h_eps : 3 * δ < ε := by
        have : δ ≤ ε / 4 := min_le_left _ _
        linarith
      calc dist y p ≤ dist y w + dist w p := dist_triangle y w p
        _ = dist w y + dist w p := by rw [dist_comm y w]
        _ < 2 * δ + δ := add_lt_add_of_le_of_lt hwy hp_ball
        _ = 3 * δ := by ring
        _ < ε := h_eps
  -- Now cover `closedBall x₀ R` by finitely many compact balls to extend beyond `R`.
  have h_cov_open : ∀ p : X, ∃ r_p > 0, IsCompact (closedBall p r_p) :=
    fun p => exists_isCompact_closedBall p
  choose rad hrad_pos hrad_comp using h_cov_open
  have h_sub_union : closedBall x₀ R ⊆
      ⋃ p ∈ closedBall x₀ R, ball p (rad p) := by
    intro p hp
    exact Set.mem_iUnion₂.mpr ⟨p, hp, mem_ball_self (hrad_pos p)⟩
  obtain ⟨G, hG_sub, hG_fin, hG_cov⟩ := hR_comp.elim_finite_subcover_image
    (fun p _ => isOpen_ball) h_sub_union
  have h_exist_eta : ∃ η > 0, closedBall x₀ (R + η) ⊆
      ⋃ (p : G), closedBall p.1 (rad p.1) := by
    by_contra h_no
    push Not at h_no
    have h_seq : ∀ n : ℕ, ∃ y : X, dist x₀ y ≤ R + min (R / 12) (1 / ((n : ℝ) + 1)) ∧
        y ∉ ⋃ (p : G), closedBall p.1 (rad p.1) := by
      intro n
      have hη : 0 < min (R / 12) (1 / ((n : ℝ) + 1)) := by positivity
      obtain ⟨y, hy1, hy2⟩ := Set.not_subset.mp (h_no _ hη)
      rw [mem_closedBall, dist_comm] at hy1
      exact ⟨y, hy1, hy2⟩
    choose y hy_dist hy_not using h_seq
    have h_near : ∀ n : ℕ, ∃ z ∈ closedBall x₀ R, dist z (y n) ≤ 8 / ((n : ℝ) + 1) := by
      intro n
      let δ_n : ℝ := min (R / 3) (4 / ((n : ℝ) + 1))
      have hδn_pos : 0 < δ_n := by positivity
      by_cases hy_in : dist x₀ (y n) ≤ R
      · exact ⟨y n, by rwa [mem_closedBall, dist_comm], by simp; positivity⟩
      · push Not at hy_in
        have h_hi : dist x₀ (y n) ≤ R + δ_n / 4 := by
          have h1 : min (R / 12) (1 / ((n : ℝ) + 1)) ≤ δ_n / 4 := by
            dsimp [δ_n]
            rw [le_div_iff₀ (by positivity)]
            have h_left : min (R / 12) (1 / ((n : ℝ) + 1)) * 4 ≤ R / 3 := by
              have := min_le_left (R / 12) (1 / ((n : ℝ) + 1))
              linarith
            have h_right : min (R / 12) (1 / ((n : ℝ) + 1)) * 4 ≤ 4 / ((n : ℝ) + 1) := by
              calc min (R / 12) (1 / ((n : ℝ) + 1)) * 4
                  ≤ 1 / ((n : ℝ) + 1) * 4 := by gcongr; exact min_le_right _ _
                _ = 4 / ((n : ℝ) + 1) := by ring
            exact le_min h_left h_right
          linarith [hy_dist n]
        have h_lo : R - δ_n < dist x₀ (y n) := by linarith
        obtain ⟨w, hw_mem, hwy⟩ :=
          exists_point_in_ball_near hX x₀ (y n) hδn_pos (by
            have : δ_n ≤ R / 3 := min_le_left _ _; linarith) h_hi h_lo
        refine ⟨w, closedBall_subset_closedBall (by linarith) hw_mem, ?_⟩
        have h2d : 2 * δ_n ≤ 8 / ((n : ℝ) + 1) := by
          calc 2 * δ_n ≤ 2 * (4 / ((n : ℝ) + 1)) := by gcongr; exact min_le_right _ _
            _ = 8 / ((n : ℝ) + 1) := by ring
        linarith
    choose z hz_mem hz_dist using h_near
    obtain ⟨z₀, hz₀_mem, φ, hφ_mono, hφ_lim⟩ := hR_comp.tendsto_subseq hz_mem
    have hy_lim : Tendsto (fun n => y (φ n)) atTop (𝓝 z₀) := by
      rw [Metric.tendsto_atTop] at hφ_lim ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hφ_lim (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (16 / ε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      have hφ_ge : n ≤ φ n := hφ_mono.id_le n
      have h_zy : dist (z (φ n)) (y (φ n)) < ε / 2 := by
        have h1 : 8 / (((φ n : ℕ) : ℝ) + 1) < ε / 2 := by
          have h_n2 : (N₂ : ℝ) < ((φ n : ℕ) : ℝ) + 1 := by
            have : N₂ ≤ φ n := le_trans hn2 hφ_ge
            have : (N₂ : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast this
            linarith
          have h_gt : 16 / ε < ((φ n : ℕ) : ℝ) + 1 := lt_trans hN₂ h_n2
          rw [div_lt_iff₀ (by positivity)] at h_gt ⊢
          linarith
        exact lt_of_le_of_lt (hz_dist (φ n)) h1
      calc dist (y (φ n)) z₀ ≤ dist (y (φ n)) (z (φ n)) + dist (z (φ n)) z₀ :=
            dist_triangle _ _ _
        _ = dist (z (φ n)) (y (φ n)) + dist (z (φ n)) z₀ := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add h_zy (hN₁ n hn1)
        _ = ε := by ring
    have hz₀_open : z₀ ∈ ⋃ p ∈ G, ball p (rad p) := hG_cov hz₀_mem
    have h_open_union : IsOpen (⋃ p ∈ G, ball p (rad p)) :=
      isOpen_biUnion fun _ _ => isOpen_ball
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h_open_union.mem_nhds hz₀_open |> hy_lim.eventually)
    rcases Set.mem_iUnion₂.mp (hN N le_rfl) with ⟨p, hpG, hp_ball⟩
    exact hy_not (φ N) (Set.mem_iUnion.mpr ⟨⟨p, hpG⟩, ball_subset_closedBall hp_ball⟩)
  obtain ⟨η, hη_pos, hη_sub⟩ := h_exist_eta
  have : Finite G := hG_fin
  have hU_comp : IsCompact (⋃ (p : G), closedBall p.1 (rad p.1)) :=
    isCompact_iUnion fun p => hrad_comp p.1
  have h_ball_comp : IsCompact (closedBall x₀ (R + η)) :=
    hU_comp.of_isClosed_subset isClosed_closedBall hη_sub
  have h_mem_S : R + η ∈ S := ⟨by linarith, h_ball_comp⟩
  linarith [le_csSup h_bdd h_mem_S]

/-- **Existence of exact midpoints** in a proper metric space with `HasApproxMidpoints`. -/
theorem exists_exactMidpoint {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (a b : X) :
    ∃ m : X, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2 := by
  have h_seq : ∀ n : ℕ, ∃ z : X, dist a z ≤ dist a b / 2 + 1 / ((n : ℝ) + 1) ∧
      dist z b ≤ dist a b / 2 + 1 / ((n : ℝ) + 1) :=
    fun n => hX a b (by positivity)
  choose z hz1 hz2 using h_seq
  have hz_mem : ∀ n : ℕ, z n ∈ closedBall a (dist a b / 2 + 1) := fun n => by
    rw [mem_closedBall, dist_comm]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [hz1 n]
  obtain ⟨m, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall a (dist a b / 2 + 1)).tendsto_subseq hz_mem
  have hm1 : dist a m ≤ dist a b / 2 := by
    have h_lim : Tendsto (fun n => dist a (z (φ n))) atTop (𝓝 (dist a m)) :=
      tendsto_const_nhds.dist hφ_lim
    have h_ub : Tendsto (fun n => dist a b / 2 + 1 / (((φ n : ℕ) : ℝ) + 1)) atTop
        (𝓝 (dist a b / 2)) := by
      have h_zero : Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
        have : Tendsto (fun n : ℕ => ((φ n : ℕ) : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop |>.atTop_add tendsto_const_nhds
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop this
      simpa using tendsto_const_nhds.add h_zero
    exact le_of_tendsto_of_tendsto h_lim h_ub (Eventually.of_forall fun n => hz1 (φ n))
  have hm2 : dist m b ≤ dist a b / 2 := by
    have h_lim : Tendsto (fun n => dist (z (φ n)) b) atTop (𝓝 (dist m b)) :=
      hφ_lim.dist tendsto_const_nhds
    have h_ub : Tendsto (fun n => dist a b / 2 + 1 / (((φ n : ℕ) : ℝ) + 1)) atTop
        (𝓝 (dist a b / 2)) := by
      have h_zero : Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
        have : Tendsto (fun n : ℕ => ((φ n : ℕ) : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop |>.atTop_add tendsto_const_nhds
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop this
      simpa using tendsto_const_nhds.add h_zero
    exact le_of_tendsto_of_tendsto h_lim h_ub (Eventually.of_forall fun n => hz2 (φ n))
  have h_tri := dist_triangle a m b
  exact ⟨m, by linarith, by linarith⟩

section GeodesicHelpers

private noncomputable def exactMid {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (a b : X) : X :=
  Classical.choose (exists_exactMidpoint hX a b)

private lemma dist_exactMid_left {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (a b : X) : dist a (exactMid hX a b) = dist a b / 2 :=
  (Classical.choose_spec (exists_exactMidpoint hX a b)).1

private lemma dist_exactMid_right {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (a b : X) : dist (exactMid hX a b) b = dist a b / 2 :=
  (Classical.choose_spec (exists_exactMidpoint hX a b)).2

private noncomputable def dyadicPath {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (x y : X) : (n : ℕ) → ℕ → X
  | 0, 0 => x
  | 0, _ + 1 => y
  | n + 1, k =>
    if k % 2 = 0 then dyadicPath hX x y n (k / 2)
    else exactMid hX (dyadicPath hX x y n (k / 2)) (dyadicPath hX x y n (k / 2 + 1))

private lemma dyadicPath_zero {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (x y : X) (n : ℕ) : dyadicPath hX x y n 0 = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dyadicPath, ih]

private lemma dyadicPath_end {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (x y : X) (n : ℕ) : dyadicPath hX x y n (2 ^ n) = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h_even : 2 ^ (n + 1) % 2 = 0 := by simp [pow_succ]
    have h_div : 2 ^ (n + 1) / 2 = 2 ^ n := by simp [pow_succ]
    simp [dyadicPath, h_even, h_div, ih]

private lemma dyadicPath_double {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (x y : X) (n k : ℕ) :
    dyadicPath hX x y (n + 1) (2 * k) = dyadicPath hX x y n k := by
  simp [dyadicPath]

private lemma dyadicPath_step {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (x y : X) (n : ℕ) :
    ∀ k < 2 ^ n, dist (dyadicPath hX x y n k) (dyadicPath hX x y n (k + 1)) =
      dist x y / (2 ^ n : ℝ) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [dyadicPath]
  | succ n ih =>
    intro k hk
    have hk_half : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
    have ih_k := ih (k / 2) hk_half
    by_cases heven : k % 2 = 0
    · have h_odd : (k + 1) % 2 ≠ 0 := by omega
      have h_div : (k + 1) / 2 = k / 2 := by omega
      simp only [dyadicPath, heven, ↓reduceIte, h_odd, h_div]
      rw [dist_exactMid_left, ih_k, pow_succ]
      ring
    · have h_even1 : (k + 1) % 2 = 0 := by omega
      have h_div1 : (k + 1) / 2 = k / 2 + 1 := by omega
      simp only [dyadicPath, heven, ↓reduceIte, h_even1, h_div1]
      rw [dist_exactMid_right, ih_k, pow_succ]
      ring

private lemma dyadicPath_dist {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (x y : X) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 2 ^ n) :
    dist (dyadicPath hX x y n j) (dyadicPath hX x y n k) =
      ((k : ℝ) - (j : ℝ)) / (2 ^ n : ℝ) * dist x y := by
  have h_le : ∀ a b : ℕ, a ≤ b → b ≤ 2 ^ n →
      dist (dyadicPath hX x y n a) (dyadicPath hX x y n b) ≤
        ((b : ℝ) - (a : ℝ)) / (2 ^ n : ℝ) * dist x y := by
    intro a b hab hb
    induction hab with
    | refl => simp
    | @step m hm ih =>
      have hm_lt : m < 2 ^ n := by omega
      have h_tri := dist_triangle (dyadicPath hX x y n a) (dyadicPath hX x y n m)
        (dyadicPath hX x y n (m + 1))
      have h_step := dyadicPath_step hX x y n m hm_lt
      have h_ih := ih (by omega)
      have h_eq : ((m : ℝ) - (a : ℝ)) / (2 ^ n : ℝ) * dist x y + dist x y / (2 ^ n : ℝ) =
          (((m.succ : ℕ) : ℝ) - (a : ℝ)) / (2 ^ n : ℝ) * dist x y := by
        push_cast; ring
      change dist (dyadicPath hX x y n a) (dyadicPath hX x y n (m + 1)) ≤ _
      linarith
  have h1 := h_le 0 j (Nat.zero_le j) (by omega)
  have h2 := h_le j k hjk hk
  have h3 := h_le k (2 ^ n) hk le_rfl
  rw [dyadicPath_zero] at h1
  rw [dyadicPath_end] at h3
  have h_tri := le_trans (dist_triangle x (dyadicPath hX x y n j) y)
    (add_le_add le_rfl (dist_triangle (dyadicPath hX x y n j) (dyadicPath hX x y n k) y))
  have h_sum : ((j : ℝ) - (0 : ℝ)) / (2 ^ n : ℝ) * dist x y +
      (((k : ℝ) - (j : ℝ)) / (2 ^ n : ℝ) * dist x y +
        (((2 ^ n : ℕ) : ℝ) - (k : ℝ)) / (2 ^ n : ℝ) * dist x y) = dist x y := by
    push_cast
    have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
    field_simp [h2n]; ring
  linarith

private lemma dyadicPath_mul_pow {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : HasApproxMidpoints X) (x y : X) (n m k : ℕ) :
    dyadicPath hX x y (n + m) (k * 2 ^ m) = dyadicPath hX x y n k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, pow_succ, ← mul_assoc, mul_comm (k * 2 ^ m) 2, dyadicPath_double, ih]

end GeodesicHelpers

/-- **Part 2 — Hopf-Rinow Geodesic Existence**:
In a complete, locally compact metric space with the approximate midpoint property, every pair
`x, y : X` is joined by a minimizing isometric geodesic `γ : ℝ → X` with `γ 0 = x`,
`γ (dist x y) = y`, and `∀ s ∈ [0, dist x y], ∀ t ∈ [0, dist x y], dist (γ s) (γ t) = |s - t|`. -/
theorem hopf_rinow_geodesic {X : Type*} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
    (hX : HasApproxMidpoints X) (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t| := by
  have : ProperSpace X := (hopf_rinow_proper hX).mp inferInstance
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | h_pos
  · refine ⟨fun _ => x, rfl, ?_, ?_⟩
    · exact dist_eq_zero.mp h0.symm
    · intro s hs t ht
      rw [← h0, Set.Icc_self] at hs ht
      rw [hs, ht, dist_self, sub_self, abs_zero]
  · let L : ℝ := dist x y
    let approx : ℝ → ℕ → X := fun s n =>
      dyadicPath hX x y n (min (2 ^ n) (Nat.floor (s / L * (2 ^ n : ℝ))))
    have h_cauchy : ∀ s ∈ Set.Icc 0 L, CauchySeq (approx s) := by
      intro s hs
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * L / ε)
      refine ⟨N, fun m hm n hn => ?_⟩
      let M : ℕ := max m n
      let km : ℕ := min (2 ^ m) (Nat.floor (s / L * (2 ^ m : ℝ)))
      let kn : ℕ := min (2 ^ n) (Nat.floor (s / L * (2 ^ n : ℝ)))
      have hkm_le : km ≤ 2 ^ m := min_le_left _ _
      have hkn_le : kn ≤ 2 ^ n := min_le_left _ _
      have hm_eq : approx s m = dyadicPath hX x y M (km * 2 ^ (M - m)) := by
        dsimp [approx]
        rw [← dyadicPath_mul_pow hX x y m (M - m) km, Nat.add_sub_cancel' (le_max_left m n)]
      have hn_eq : approx s n = dyadicPath hX x y M (kn * 2 ^ (M - n)) := by
        dsimp [approx]
        rw [← dyadicPath_mul_pow hX x y n (M - n) kn, Nat.add_sub_cancel' (le_max_right m n)]
      have hm_M : km * 2 ^ (M - m) ≤ 2 ^ M := by
        calc km * 2 ^ (M - m) ≤ 2 ^ m * 2 ^ (M - m) := by gcongr
          _ = 2 ^ M := by rw [← pow_add, Nat.add_sub_cancel' (le_max_left m n)]
      have hn_M : kn * 2 ^ (M - n) ≤ 2 ^ M := by
        calc kn * 2 ^ (M - n) ≤ 2 ^ n * 2 ^ (M - n) := by gcongr
          _ = 2 ^ M := by rw [← pow_add, Nat.add_sub_cancel' (le_max_right m n)]
      have h_dist_dy : dist (approx s m) (approx s n) =
          |(km : ℝ) / (2 ^ m : ℝ) - (kn : ℝ) / (2 ^ n : ℝ)| * L := by
        have hm_div : (km : ℝ) / (2 ^ m : ℝ) = ((km * 2 ^ (M - m) : ℕ) : ℝ) / (2 ^ M : ℝ) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          norm_cast
          calc km * 2 ^ M = km * (2 ^ m * 2 ^ (M - m)) := by
                rw [← pow_add, Nat.add_sub_cancel' (le_max_left m n)]
            _ = km * 2 ^ (M - m) * 2 ^ m := by ring
        have hn_div : (kn : ℝ) / (2 ^ n : ℝ) = ((kn * 2 ^ (M - n) : ℕ) : ℝ) / (2 ^ M : ℝ) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          norm_cast
          calc kn * 2 ^ M = kn * (2 ^ n * 2 ^ (M - n)) := by
                rw [← pow_add, Nat.add_sub_cancel' (le_max_right m n)]
            _ = kn * 2 ^ (M - n) * 2 ^ n := by ring
        rw [hm_eq, hn_eq, hm_div, hn_div]
        rcases le_total (km * 2 ^ (M - m)) (kn * 2 ^ (M - n)) with hmn | hnm
        · rw [dyadicPath_dist hX x y M hmn hn_M]
          have h_le' : ((km * 2 ^ (M - m) : ℕ) : ℝ) / (2 ^ M : ℝ) ≤
              ((kn * 2 ^ (M - n) : ℕ) : ℝ) / (2 ^ M : ℝ) := by
            gcongr
          rw [abs_of_nonpos (sub_nonpos.mpr h_le'), neg_sub, ← sub_div, ← Nat.cast_sub hmn]
        · rw [dist_comm, dyadicPath_dist hX x y M hnm hm_M]
          have h_le' : ((kn * 2 ^ (M - n) : ℕ) : ℝ) / (2 ^ M : ℝ) ≤
              ((km * 2 ^ (M - m) : ℕ) : ℝ) / (2 ^ M : ℝ) := by
            gcongr
          rw [abs_of_nonneg (sub_nonneg.mpr h_le'), ← sub_div, ← Nat.cast_sub hnm]
      have h_approx_err : ∀ r : ℕ,
          |s / L - ((min (2 ^ r) (Nat.floor (s / L * (2 ^ r : ℝ))) : ℕ) : ℝ) / (2 ^ r : ℝ)| ≤
            1 / (2 ^ r : ℝ) := by
        intro r
        have h_sL_le : s / L ≤ 1 := (div_le_one h_pos).mpr hs.2
        have h_sL_nn : 0 ≤ s / L := div_nonneg hs.1 h_pos.le
        have h_fl_le : Nat.floor (s / L * (2 ^ r : ℝ)) ≤ 2 ^ r := by
          have : s / L * (2 ^ r : ℝ) ≤ (2 ^ r : ℝ) := mul_le_of_le_one_left (by positivity) h_sL_le
          exact_mod_cast (Nat.floor_le (mul_nonneg h_sL_nn (by positivity))).trans this
        rw [min_eq_right h_fl_le]
        have h1 := Nat.floor_le (mul_nonneg h_sL_nn (by positivity) : 0 ≤ s / L * (2 ^ r : ℝ))
        have h2 := Nat.lt_floor_add_one (s / L * (2 ^ r : ℝ))
        rw [abs_le]
        constructor
        · have h_nn : 0 ≤ s / L - (Nat.floor (s / L * (2 ^ r : ℝ)) : ℝ) / (2 ^ r : ℝ) := by
            rw [sub_nonneg, div_le_iff₀ (by positivity)]
            exact h1
          linarith [(by positivity : (0 : ℝ) ≤ 1 / (2 ^ r : ℝ))]
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
          linarith
      have hm_err : |s / L - (km : ℝ) / (2 ^ m : ℝ)| ≤ 1 / (2 ^ m : ℝ) := by
        simpa [km] using h_approx_err m
      have hn_err : |s / L - (kn : ℝ) / (2 ^ n : ℝ)| ≤ 1 / (2 ^ n : ℝ) := by
        simpa [kn] using h_approx_err n
      have h_tri_r : |(km : ℝ) / (2 ^ m : ℝ) - (kn : ℝ) / (2 ^ n : ℝ)| ≤
          1 / (2 ^ m : ℝ) + 1 / (2 ^ n : ℝ) := by
        have h1 := abs_sub_le ((km : ℝ) / (2 ^ m : ℝ)) (s / L) ((kn : ℝ) / (2 ^ n : ℝ))
        rw [abs_sub_comm ((km : ℝ) / (2 ^ m : ℝ)) (s / L)] at h1
        linarith
      rw [h_dist_dy]
      have h_pow_N : 2 * L / (2 ^ N : ℝ) < ε := by
        have h_lt : (N : ℝ) < (2 ^ N : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := N)
        have h_gt : 2 * L / ε < (2 ^ N : ℝ) := lt_trans hN h_lt
        rw [div_lt_iff₀ (by positivity)] at h_gt ⊢
        linarith
      have hm_pow : (2 ^ N : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm
      have hn_pow : (2 ^ N : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
      calc |(km : ℝ) / (2 ^ m : ℝ) - (kn : ℝ) / (2 ^ n : ℝ)| * L
          ≤ (1 / (2 ^ m : ℝ) + 1 / (2 ^ n : ℝ)) * L := mul_le_mul_of_nonneg_right h_tri_r h_pos.le
        _ ≤ (1 / (2 ^ N : ℝ) + 1 / (2 ^ N : ℝ)) * L := by
            gcongr
        _ = 2 * L / (2 ^ N : ℝ) := by ring
        _ < ε := h_pow_N
    have : Nonempty X := ⟨x⟩
    let γ : ℝ → X := fun s => limUnder atTop (approx s)
    have hγ_lim : ∀ s ∈ Set.Icc 0 L, Tendsto (approx s) atTop (𝓝 (γ s)) :=
      fun s hs => (h_cauchy s hs).tendsto_limUnder
    refine ⟨γ, ?_, ?_, ?_⟩
    · have h_const : approx 0 = fun _ => x := by
        ext n
        simp [approx, dyadicPath_zero]
      have h_lim := hγ_lim 0 ⟨le_rfl, h_pos.le⟩
      rw [h_const] at h_lim
      exact tendsto_nhds_unique h_lim tendsto_const_nhds
    · have h_const : approx L = fun _ => y := by
        ext n
        have h_eq : min (2 ^ n) (Nat.floor (L / L * (2 ^ n : ℝ))) = 2 ^ n := by
          have hL_ne : L ≠ 0 := h_pos.ne'
          rw [div_self hL_ne, one_mul]
          have : Nat.floor (2 ^ n : ℝ) = 2 ^ n := by simpa using Nat.floor_natCast (2 ^ n)
          rw [this, min_self]
        dsimp [approx]
        rw [h_eq, dyadicPath_end]
      have h_lim := hγ_lim L ⟨h_pos.le, le_rfl⟩
      rw [h_const] at h_lim
      exact tendsto_nhds_unique h_lim tendsto_const_nhds
    · intro s hs t ht
      have h_lim_dist : Tendsto (fun n => dist (approx s n) (approx t n)) atTop (𝓝 (dist (γ s) (γ t))) :=
        (hγ_lim s hs).dist (hγ_lim t ht)
      have h_dy_lim : Tendsto (fun n => dist (approx s n) (approx t n)) atTop (𝓝 |s - t|) := by
        have h_approx_err : ∀ u ∈ Set.Icc 0 L, ∀ r : ℕ,
            |u - ((min (2 ^ r) (Nat.floor (u / L * (2 ^ r : ℝ))) : ℕ) : ℝ) / (2 ^ r : ℝ) * L| ≤
              L / (2 ^ r : ℝ) := by
          intro u hu r
          have h_uL_le : u / L ≤ 1 := (div_le_one h_pos).mpr hu.2
          have h_uL_nn : 0 ≤ u / L := div_nonneg hu.1 h_pos.le
          have h_fl_le : Nat.floor (u / L * (2 ^ r : ℝ)) ≤ 2 ^ r := by
            have : u / L * (2 ^ r : ℝ) ≤ (2 ^ r : ℝ) := mul_le_of_le_one_left (by positivity) h_uL_le
            exact_mod_cast (Nat.floor_le (mul_nonneg h_uL_nn (by positivity))).trans this
          rw [min_eq_right h_fl_le]
          have h1 := Nat.floor_le (mul_nonneg h_uL_nn (by positivity) : 0 ≤ u / L * (2 ^ r : ℝ))
          have h2 := Nat.lt_floor_add_one (u / L * (2 ^ r : ℝ))
          have h_eq : u - (Nat.floor (u / L * (2 ^ r : ℝ)) : ℝ) / (2 ^ r : ℝ) * L =
              (u / L - (Nat.floor (u / L * (2 ^ r : ℝ)) : ℝ) / (2 ^ r : ℝ)) * L := by
            rw [sub_mul, div_mul_cancel₀ _ h_pos.ne']
          rw [h_eq, abs_mul, abs_of_pos h_pos]
          have h_abs_u : |u / L - (Nat.floor (u / L * (2 ^ r : ℝ)) : ℝ) / (2 ^ r : ℝ)| ≤ 1 / (2 ^ r : ℝ) := by
            rw [abs_le]
            constructor
            · have h_nn : 0 ≤ u / L - (Nat.floor (u / L * (2 ^ r : ℝ)) : ℝ) / (2 ^ r : ℝ) := by
                rw [sub_nonneg, div_le_iff₀ (by positivity)]
                exact h1
              linarith [(by positivity : (0 : ℝ) ≤ 1 / (2 ^ r : ℝ))]
            · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
              linarith
          calc |u / L - (Nat.floor (u / L * (2 ^ r : ℝ)) : ℝ) / (2 ^ r : ℝ)| * L
              ≤ (1 / (2 ^ r : ℝ)) * L := mul_le_mul_of_nonneg_right h_abs_u h_pos.le
            _ = L / (2 ^ r : ℝ) := by ring
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * L / ε)
        refine ⟨N, fun n hn => ?_⟩
        let ks := min (2 ^ n) (Nat.floor (s / L * (2 ^ n : ℝ)))
        let kt := min (2 ^ n) (Nat.floor (t / L * (2 ^ n : ℝ)))
        have h_dist_st : dist (approx s n) (approx t n) =
            |(ks : ℝ) / (2 ^ n : ℝ) * L - (kt : ℝ) / (2 ^ n : ℝ) * L| := by
          dsimp [approx]
          rcases le_total ks kt with hst | hts
          · rw [dyadicPath_dist hX x y n hst (min_le_left _ _)]
            have h_le' : (ks : ℝ) / (2 ^ n : ℝ) * L ≤ (kt : ℝ) / (2 ^ n : ℝ) * L := by gcongr
            rw [abs_of_nonpos (sub_nonpos.mpr h_le'), neg_sub]
            ring
          · rw [dist_comm, dyadicPath_dist hX x y n hts (min_le_left _ _)]
            have h_le' : (kt : ℝ) / (2 ^ n : ℝ) * L ≤ (ks : ℝ) / (2 ^ n : ℝ) * L := by gcongr
            rw [abs_of_nonneg (sub_nonneg.mpr h_le')]
            ring
        rw [Real.dist_eq, h_dist_st]
        have hs_e : |s - (ks : ℝ) / (2 ^ n : ℝ) * L| ≤ L / (2 ^ n : ℝ) := by
          simpa [ks] using h_approx_err s hs n
        have ht_e : |t - (kt : ℝ) / (2 ^ n : ℝ) * L| ≤ L / (2 ^ n : ℝ) := by
          simpa [kt] using h_approx_err t ht n
        have h_tri_e : abs (|(ks : ℝ) / (2 ^ n : ℝ) * L - (kt : ℝ) / (2 ^ n : ℝ) * L| - |s - t|) ≤
            2 * L / (2 ^ n : ℝ) := by
          have h1 : |(ks : ℝ) / (2 ^ n : ℝ) * L - (kt : ℝ) / (2 ^ n : ℝ) * L - (s - t)| ≤
              |(ks : ℝ) / (2 ^ n : ℝ) * L - s| + |t - (kt : ℝ) / (2 ^ n : ℝ) * L| := by
            have : (ks : ℝ) / (2 ^ n : ℝ) * L - (kt : ℝ) / (2 ^ n : ℝ) * L - (s - t) =
                ((ks : ℝ) / (2 ^ n : ℝ) * L - s) + (t - (kt : ℝ) / (2 ^ n : ℝ) * L) := by ring
            rw [this]
            exact abs_add_le _ _
          rw [abs_sub_comm ((ks : ℝ) / (2 ^ n : ℝ) * L) s] at h1
          have h2 : abs (|(ks : ℝ) / (2 ^ n : ℝ) * L - (kt : ℝ) / (2 ^ n : ℝ) * L| - |s - t|) ≤
              |(ks : ℝ) / (2 ^ n : ℝ) * L - (kt : ℝ) / (2 ^ n : ℝ) * L - (s - t)| :=
            abs_abs_sub_abs_le_abs_sub _ _
          have h_two : L / (2 ^ n : ℝ) + L / (2 ^ n : ℝ) = 2 * L / (2 ^ n : ℝ) := by ring
          linarith
        have h_lt : (N : ℝ) < (2 ^ N : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := N)
        have hn_pow : (2 ^ N : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
        have h_pow_N : 2 * L / (2 ^ n : ℝ) < ε := by
          have h_gt : 2 * L / ε < (2 ^ N : ℝ) := lt_trans hN h_lt
          have h_gt' : 2 * L / ε < (2 ^ n : ℝ) := lt_of_lt_of_le h_gt hn_pow
          rw [div_lt_iff₀ (by positivity)] at h_gt' ⊢
          linarith
        linarith
      exact tendsto_nhds_unique h_lim_dist h_dy_lim

end HopfRinow
