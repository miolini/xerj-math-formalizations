/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Fenchel's Theorem on Total Curvature

This file formalizes Fenchel's theorem (`Q5443004`):
1. Spherical triangle inequality for `Real.arccos (inner ℝ a b)` on the unit sphere.
2. Open-hemisphere criterion: if `arccos ⟪x, p⟫ + arccos ⟪x, q⟫ < π`, then `0 < ⟪x, p + q⟫`.
3. Discrete spherical-polygon Fenchel theorem (`fenchel_spherical_polygon`): any closed spherical
   polygon not contained in any open hemisphere has total turning angle `≥ 2π`.
4. Discrete polygonal Fenchel theorem (`fenchel_discrete`): any closed polygon in an inner product
   space has total exterior turning angle `≥ 2π`.
5. Smooth `C²` Fenchel theorem (`fenchel_smooth`): any closed `C²` unit-speed curve `γ : ℝ → E`
   of period `L > 0` satisfies `∫ s in 0..L, ‖γ''(s)‖ ≥ 2π`.
-/

@[expose] public section

namespace FenchelCurvature

open Real InnerProductSpace

/-! ### 1. Spherical Triangle Inequality and Hemisphere Criterion -/

/-- Spherical distance `arccos ⟪a, c⟫` satisfies the triangle inequality on the unit sphere. -/
theorem spherical_triangle_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    Real.arccos (inner ℝ a c) ≤ Real.arccos (inner ℝ a b) + Real.arccos (inner ℝ b c) := by
  set α := Real.arccos (inner ℝ a b)
  set β := Real.arccos (inner ℝ b c)
  by_cases hpi : Real.pi ≤ α + β
  · exact (Real.arccos_le_pi _).trans hpi
  · push Not at hpi
    have hα0 : 0 ≤ α := Real.arccos_nonneg _
    have hβ0 : 0 ≤ β := Real.arccos_nonneg _
    have hab_le : |inner ℝ a b| ≤ 1 := by
      simpa [ha, hb] using abs_real_inner_le_norm a b
    have hbc_le : |inner ℝ b c| ≤ 1 := by
      simpa [hb, hc] using abs_real_inner_le_norm b c
    have hab_range : inner ℝ a b ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hab_le
    have hbc_range : inner ℝ b c ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hbc_le
    have hcos_α : Real.cos α = inner ℝ a b := Real.cos_arccos hab_range.1 hab_range.2
    have hcos_β : Real.cos β = inner ℝ b c := Real.cos_arccos hbc_range.1 hbc_range.2
    have hsin_α : Real.sin α = √(1 - (inner ℝ a b) ^ 2) := Real.sin_arccos _
    have hsin_β : Real.sin β = √(1 - (inner ℝ b c) ^ 2) := Real.sin_arccos _
    -- Orthogonal projections `a⊥ = a - ⟪a, b⟫ b` and `c⊥ = c - ⟪c, b⟫ b`
    let aPerp : E := a - inner ℝ a b • b
    let cPerp : E := c - inner ℝ c b • b
    have haPerp_sq : ‖aPerp‖ ^ 2 = 1 - (inner ℝ a b) ^ 2 := by
      dsimp [aPerp]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, ha, hb, mul_one, one_pow,
        inner_smul_right, sq_abs]
      ring
    have hcPerp_sq : ‖cPerp‖ ^ 2 = 1 - (inner ℝ b c) ^ 2 := by
      dsimp [cPerp]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hc, hb, mul_one, one_pow,
        inner_smul_right, real_inner_comm c b, sq_abs]
      ring
    have haPerp_norm : ‖aPerp‖ = √(1 - (inner ℝ a b) ^ 2) := by
      rw [← haPerp_sq, Real.sqrt_sq (norm_nonneg _)]
    have hcPerp_norm : ‖cPerp‖ = √(1 - (inner ℝ b c) ^ 2) := by
      rw [← hcPerp_sq, Real.sqrt_sq (norm_nonneg _)]
    have hinner_perp : inner ℝ aPerp cPerp = inner ℝ a c - inner ℝ a b * inner ℝ b c := by
      dsimp [aPerp, cPerp]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hb, one_pow,
        real_inner_comm c b, RCLike.conj_to_real]
      ring
    have hcs : |inner ℝ aPerp cPerp| ≤ ‖aPerp‖ * ‖cPerp‖ := abs_real_inner_le_norm aPerp cPerp
    have hcos_le : Real.cos (α + β) ≤ inner ℝ a c := by
      rw [Real.cos_add, hcos_α, hcos_β, hsin_α, hsin_β, ← haPerp_norm, ← hcPerp_norm]
      have h1 : -inner ℝ aPerp cPerp ≤ ‖aPerp‖ * ‖cPerp‖ := neg_le.mp (abs_le.mp hcs).1
      linarith [hinner_perp]
    rw [← Real.arccos_cos (by linarith : 0 ≤ α + β) hpi.le]
    exact Real.arccos_le_arccos hcos_le

/-- If `x, p, q` are unit vectors with `arccos ⟪x, p⟫ + arccos ⟪x, q⟫ < π`, then `0 < ⟪x, p + q⟫`. -/
theorem hemisphere_of_sum_arccos_lt_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q x : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1)
    (hlt : Real.arccos (inner ℝ x p) + Real.arccos (inner ℝ x q) < Real.pi) :
    0 < inner ℝ x (p + q) := by
  set α := Real.arccos (inner ℝ x p)
  set β := Real.arccos (inner ℝ x q)
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hβ0 : 0 ≤ β := Real.arccos_nonneg _
  have hxp_le : |inner ℝ x p| ≤ 1 := by simpa [hx, hp] using abs_real_inner_le_norm x p
  have hxq_le : |inner ℝ x q| ≤ 1 := by simpa [hx, hq] using abs_real_inner_le_norm x q
  have hxp_range : inner ℝ x p ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hxp_le
  have hxq_range : inner ℝ x q ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hxq_le
  have hcos_α : Real.cos α = inner ℝ x p := Real.cos_arccos hxp_range.1 hxp_range.2
  have hcos_β : Real.cos β = inner ℝ x q := Real.cos_arccos hxq_range.1 hxq_range.2
  rw [inner_add_right, ← hcos_α, ← hcos_β, Real.cos_add_cos]
  have h1 : 0 < Real.cos ((α + β) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < Real.cos ((α - β) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

/-- Triangle inequality along a chain of unit vectors. -/
private lemma spherical_chain_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℕ → E} (hu : ∀ k, ‖u k‖ = 1) :
    ∀ a b : ℕ, a ≤ b →
      Real.arccos (inner ℝ (u a) (u b)) ≤ ∑ k ∈ Finset.Ico a b, Real.arccos (inner ℝ (u k) (u (k + 1))) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    rw [real_inner_self_eq_norm_sq, hu a, one_pow, Real.arccos_one]
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    exact (spherical_triangle_ineq (hu a) (hu m) (hu (m + 1))).trans (by linarith)

/-! ### 2. Discrete Fenchel Theorem -/

/-- **Fenchel's theorem for spherical polygons**: if a closed spherical polygon `u 0, ..., u n = u 0`
(`n > 0`) is not contained in any open hemisphere, then its total spherical length is at least `2π`. -/
theorem fenchel_spherical_polygon {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (_hn : 0 < n) {u : ℕ → E} (hu : ∀ k, ‖u k‖ = 1) (hper : u n = u 0)
    (hnot_hemi : ∀ w : E, w ≠ 0 → ∃ k < n, inner ℝ (u k) w ≤ 0) :
    2 * Real.pi ≤ ∑ k ∈ Finset.range n, Real.arccos (inner ℝ (u k) (u (k + 1))) := by
  by_contra hlt
  push Not at hlt
  let θ : ℕ → ℝ := fun k => Real.arccos (inner ℝ (u k) (u (k + 1)))
  let L : ℝ := ∑ k ∈ Finset.range n, θ k
  have hθ_nn : ∀ k, 0 ≤ θ k := fun k => Real.arccos_nonneg _
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun k _ => hθ_nn k
  -- Case `L = 0`: every `u k = u 0`, so `w = u 0` gives `⟪u k, w⟫ = 1 > 0`
  by_cases hL0 : L = 0
  · have hθ0 : ∀ k ∈ Finset.range n, θ k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hθ_nn k).mp hL0
    have hinner_eq1 : ∀ k < n, inner ℝ (u k) (u (k + 1)) = 1 := by
      intro k hk
      have h0 : Real.arccos (inner ℝ (u k) (u (k + 1))) = 0 := hθ0 k (Finset.mem_range.mpr hk)
      have hle : |inner ℝ (u k) (u (k + 1))| ≤ 1 := by
        simpa [hu k, hu (k + 1)] using abs_real_inner_le_norm (u k) (u (k + 1))
      have hcos := congr_arg Real.cos h0
      rw [Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2, Real.cos_zero] at hcos
      exact hcos
    have hu_const : ∀ k ≤ n, u k = u 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
        have hm : m < n := Nat.lt_of_succ_le hk
        have h1 : ‖u (m + 1) - u m‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hu (m + 1), hu m, one_pow, real_inner_comm, hinner_eq1 m hm]
          ring
        have heq : u (m + 1) = u m := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
        exact heq.trans (ih hm.le)
    have hne0 : u 0 ≠ 0 := by intro h0; have := hu 0; rw [h0, norm_zero] at this; norm_num at this
    obtain ⟨k, hk, hle0⟩ := hnot_hemi (u 0) hne0
    rw [hu_const k hk.le, real_inner_self_eq_norm_sq, hu 0, one_pow] at hle0
    linarith
  -- Case `0 < L < 2π`
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, θ j
    have hS0 : S 0 = 0 := Finset.sum_range_zero _
    have hSn : S n = L := rfl
    have hex_gt : ∃ k : ℕ, L / 2 < S k := ⟨n, by linarith⟩
    let m1 := Nat.find hex_gt
    have hm1_gt : L / 2 < S m1 := Nat.find_spec hex_gt
    have hm1_pos : 0 < m1 := by
      by_contra h0
      have hm0 : m1 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, hS0] at hm1_gt
      linarith
    have hm1_le_n : m1 ≤ n := Nat.find_min' hex_gt (by linarith : L / 2 < S n)
    set m := m1 - 1
    have hm_lt : m < n := by omega
    have hm_succ : m + 1 = m1 := by omega
    have hSm_le : S m ≤ L / 2 := by
      have hmin := Nat.find_min hex_gt (show m < m1 by omega)
      exact not_lt.mp hmin
    have hSm1_eq : S (m + 1) = S m + θ m := Finset.sum_range_succ θ m
    set r : ℝ := L / 2 - S m
    have hr_nn : 0 ≤ r := by dsimp [r]; linarith
    have hr_lt : r < θ m := by
      have hgt : L / 2 < S m + θ m := by rw [← hSm1_eq, hm_succ]; exact hm1_gt
      dsimp [r]; linarith
    -- Show `θ m < π` (otherwise complementary arc has length `L - π < π`, contradiction)
    have hθm_lt_pi : θ m < Real.pi := by
      by_contra hge
      have hθm_eq : θ m = Real.pi := le_antisymm (Real.arccos_le_pi _) (not_lt.mp hge)
      have hinner_neg1 : inner ℝ (u m) (u (m + 1)) = -1 := by
        have hle : |inner ℝ (u m) (u (m + 1))| ≤ 1 := by
          simpa [hu m, hu (m + 1)] using abs_real_inner_le_norm (u m) (u (m + 1))
        have hcos := congr_arg Real.cos hθm_eq
        rw [Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2, Real.cos_pi] at hcos
        exact hcos
      have hu_anti : u (m + 1) = -u m := by
        have h1 : ‖u (m + 1) + u m‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hu (m + 1), hu m, one_pow, real_inner_comm, hinner_neg1]
          ring
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
      have hcomp1 : Real.arccos (inner ℝ (u (m + 1)) (u n)) ≤ ∑ k ∈ Finset.Ico (m + 1) n, θ k :=
        spherical_chain_ineq hu (m + 1) n hm_lt
      have hcomp2 : Real.arccos (inner ℝ (u 0) (u m)) ≤ ∑ k ∈ Finset.Ico 0 m, θ k :=
        spherical_chain_ineq hu 0 m (Nat.zero_le m)
      have htri : Real.arccos (inner ℝ (u (m + 1)) (u m)) ≤
          Real.arccos (inner ℝ (u (m + 1)) (u n)) + Real.arccos (inner ℝ (u 0) (u m)) := by
        rw [hper]
        exact spherical_triangle_ineq (hu (m + 1)) (hu 0) (hu m)
      have hsum_split : (∑ k ∈ Finset.Ico (m + 1) n, θ k) + (∑ k ∈ Finset.Ico 0 m, θ k) = L - θ m := by
        have h1 : ∑ k ∈ Finset.range n, θ k = (∑ k ∈ Finset.Ico 0 (m + 1), θ k) + ∑ k ∈ Finset.Ico (m + 1) n, θ k := by
          rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive θ (Nat.zero_le (m + 1)) hm_lt]
        have h2 : ∑ k ∈ Finset.Ico 0 (m + 1), θ k = (∑ k ∈ Finset.Ico 0 m, θ k) + θ m :=
          Finset.sum_Ico_succ_top (Nat.zero_le m) θ
        change L = _ at h1
        linarith
      have hanti_arccos : Real.arccos (inner ℝ (u (m + 1)) (u m)) = Real.pi := by
        rw [hu_anti, inner_neg_left, real_inner_self_eq_norm_sq, hu m, one_pow, Real.arccos_neg_one]
      linarith
    -- Construct `q` on the geodesic arc from `u m` to `u (m + 1)` at angle `r` from `u m`
    set a := u m
    set b := u (m + 1)
    have ha_norm : ‖a‖ = 1 := hu m
    have hb_norm : ‖b‖ = 1 := hu (m + 1)
    have hcos_θm : Real.cos (θ m) = inner ℝ a b := by
      have hle : |inner ℝ a b| ≤ 1 := by simpa [ha_norm, hb_norm] using abs_real_inner_le_norm a b
      exact Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2
    have hθm_pos : 0 < θ m := lt_of_le_of_lt hr_nn hr_lt
    have hsin_θm_pos : 0 < Real.sin (θ m) := Real.sin_pos_of_pos_of_lt_pi hθm_pos hθm_lt_pi
    let v := b - inner ℝ a b • a
    have hv_orth : inner ℝ a v = 0 := by
      dsimp [v]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ha_norm, one_pow, mul_one,
        sub_self]
    have hv_sq : ‖v‖ ^ 2 = (Real.sin (θ m)) ^ 2 := by
      dsimp [v]
      have hba : inner ℝ b a = Real.cos (θ m) := by rw [real_inner_comm]; exact hcos_θm.symm
      have hab : inner ℝ a b = Real.cos (θ m) := hcos_θm.symm
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, ha_norm, hb_norm, mul_one, one_pow,
        inner_smul_right, sq_abs, hba, hab, Real.sin_sq]
      ring
    have hv_norm : ‖v‖ = Real.sin (θ m) := by
      rw [← Real.sqrt_sq (norm_nonneg v), hv_sq, Real.sqrt_sq hsin_θm_pos.le]
    let e := (‖v‖)⁻¹ • v
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hv_norm ▸ hsin_θm_pos.ne')]
    have hae_orth : inner ℝ a e = 0 := by
      dsimp [e]; rw [inner_smul_right, hv_orth, mul_zero]
    have hb_eq : b = Real.cos (θ m) • a + Real.sin (θ m) • e := by
      dsimp [e, v]
      rw [smul_smul, hv_norm, mul_inv_cancel₀ hsin_θm_pos.ne', one_smul, hcos_θm]
      abel
    let q := Real.cos r • a + Real.sin r • e
    have hq_norm : ‖q‖ = 1 := by
      have hsq : ‖q‖ ^ 2 = 1 := by
        dsimp [q]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          ha_norm, he_norm, mul_one, mul_one, inner_smul_left, inner_smul_right, hae_orth,
          mul_zero, RCLike.conj_to_real, mul_zero, sq_abs, sq_abs]
        linarith [Real.sin_sq_add_cos_sq r]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg q])
    have harccos_aq : Real.arccos (inner ℝ a q) = r := by
      have h1 : inner ℝ a q = Real.cos r := by
        dsimp [q]
        rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          ha_norm, one_pow, hae_orth, mul_one, mul_zero, add_zero]
      rw [h1, Real.arccos_cos hr_nn (by linarith : r ≤ Real.pi)]
    have harccos_qb : Real.arccos (inner ℝ q b) = θ m - r := by
      have hea_orth : inner ℝ e a = 0 := by rw [real_inner_comm]; exact hae_orth
      have h1 : inner ℝ q b = Real.cos (θ m - r) := by
        have hqb : inner ℝ q b =
            Real.cos r * Real.cos (θ m) + Real.sin r * Real.sin (θ m) := by
          dsimp [q]
          rw [hb_eq]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, ha_norm, he_norm, one_pow,
            hae_orth, hea_orth, RCLike.conj_to_real]
          ring
        rw [hqb, Real.cos_sub (θ m) r]
        ring
      rw [h1, Real.arccos_cos (by linarith) (by linarith)]
    -- Now for every `k < n`, `arccos ⟪u k, u 0⟫ + arccos ⟪u k, q⟫ ≤ L / 2 < π`, so `0 < ⟪u k, u 0 + q⟫`!
    have hpos_all : ∀ k < n, 0 < inner ℝ (u k) (u 0 + q) := by
      intro k hk
      refine hemisphere_of_sum_arccos_lt_pi (hu 0) hq_norm (hu k) ?_
      by_cases hkm : k ≤ m
      · have h1 : Real.arccos (inner ℝ (u k) (u 0)) ≤ S k := by
          dsimp [S]
          rw [real_inner_comm, Finset.range_eq_Ico]
          exact spherical_chain_ineq hu 0 k (Nat.zero_le k)
        have h2 : Real.arccos (inner ℝ (u k) q) ≤ (∑ j ∈ Finset.Ico k m, θ j) + r := by
          calc Real.arccos (inner ℝ (u k) q)
              ≤ Real.arccos (inner ℝ (u k) a) + Real.arccos (inner ℝ a q) :=
                spherical_triangle_ineq (hu k) ha_norm hq_norm
            _ ≤ (∑ j ∈ Finset.Ico k m, θ j) + r := by
                rw [harccos_aq]
                linarith [spherical_chain_ineq hu k m hkm]
        have hsum_split : S k + ∑ j ∈ Finset.Ico k m, θ j = S m := by
          dsimp [S]
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
          exact Finset.sum_Ico_consecutive θ (Nat.zero_le k) hkm
        dsimp [r] at h2 ⊢
        linarith
      · have hmk : m + 1 ≤ k := by omega
        have h1 : Real.arccos (inner ℝ (u k) (u 0)) ≤ ∑ j ∈ Finset.Ico k n, θ j := by
          rw [← hper]
          exact spherical_chain_ineq hu k n hk.le
        have h2 : Real.arccos (inner ℝ (u k) q) ≤ (θ m - r) + ∑ j ∈ Finset.Ico (m + 1) k, θ j := by
          calc Real.arccos (inner ℝ (u k) q)
              ≤ Real.arccos (inner ℝ (u k) b) + Real.arccos (inner ℝ b q) :=
                spherical_triangle_ineq (hu k) hb_norm hq_norm
            _ ≤ (θ m - r) + ∑ j ∈ Finset.Ico (m + 1) k, θ j := by
                have hqb : Real.arccos (inner ℝ b q) = θ m - r := by
                  rw [real_inner_comm]; exact harccos_qb
                have hbuk : Real.arccos (inner ℝ (u k) b) =
                    Real.arccos (inner ℝ (u (m + 1)) (u k)) := by
                  rw [real_inner_comm]
                rw [hqb, hbuk]
                linarith [spherical_chain_ineq hu (m + 1) k hmk]
        have hsum_split : (∑ j ∈ Finset.Ico (m + 1) k, θ j) + ∑ j ∈ Finset.Ico k n, θ j =
            ∑ j ∈ Finset.Ico (m + 1) n, θ j :=
          Finset.sum_Ico_consecutive θ hmk hk.le
        have hsum_tail : S m + θ m + ∑ j ∈ Finset.Ico (m + 1) n, θ j = L := by
          dsimp [S, L]
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            ← Finset.sum_Ico_succ_top (Nat.zero_le m) θ]
          exact Finset.sum_Ico_consecutive θ (Nat.zero_le (m + 1)) hm_lt
        dsimp [r] at h2 ⊢
        linarith
    have hw_ne : u 0 + q ≠ 0 := by
      intro h0
      obtain ⟨k, hk, hle0⟩ := hnot_hemi (u 0) (by intro hu0; have := hu 0; rw [hu0, norm_zero] at this; norm_num at this)
      have hkp := hpos_all k hk
      rw [h0, inner_zero_right] at hkp
      exact lt_irrefl 0 hkp
    obtain ⟨k, hk, hle0⟩ := hnot_hemi (u 0 + q) hw_ne
    exact absurd (hpos_all k hk) (not_lt.mpr hle0)

/-- **Discrete Fenchel theorem for closed polygons** in an inner product space:
if `v 0, ..., v n = v 0` (`n > 0`) is a closed polygon with non-zero edges `e k = v (k + 1) - v k`,
and `u k = ‖e k‖⁻¹ • e k` are the unit edge directions (with `u n = u 0`), then the sum of
exterior turning angles is at least `2π`. -/
theorem fenchel_discrete {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {v : ℕ → E} (hper : v n = v 0) (hne : ∀ k < n, v (k + 1) - v k ≠ 0) :
    let u : ℕ → E := fun k =>
      let m := k % n
      (‖v (m + 1) - v m‖)⁻¹ • (v (m + 1) - v m)
    2 * Real.pi ≤ ∑ k ∈ Finset.range n, Real.arccos (inner ℝ (u k) (u (k + 1))) := by
  intro u
  have hu : ∀ k, ‖u k‖ = 1 := by
    intro k
    have hm : k % n < n := Nat.mod_lt k hn
    have hne_m : v (k % n + 1) - v (k % n) ≠ 0 := hne (k % n) hm
    dsimp [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne_m)]
  have hu_per : u n = u 0 := by simp [u]
  have hnot_hemi : ∀ w : E, w ≠ 0 → ∃ k < n, inner ℝ (u k) w ≤ 0 := by
    intro w _
    by_contra hpos
    push Not at hpos
    have hsum_pos : 0 < ∑ k ∈ Finset.range n, inner ℝ (v (k + 1) - v k) w := by
      refine Finset.sum_pos (fun k hk => ?_) ⟨0, Finset.mem_range.mpr hn⟩
      have hk' : k < n := Finset.mem_range.mp hk
      have hnorm_pos : 0 < ‖v (k + 1) - v k‖ := norm_pos_iff.mpr (hne k hk')
      have huk : u k = (‖v (k + 1) - v k‖)⁻¹ • (v (k + 1) - v k) := by
        dsimp [u]; rw [Nat.mod_eq_of_lt hk']
      have h1 : inner ℝ (v (k + 1) - v k) w = ‖v (k + 1) - v k‖ * inner ℝ (u k) w := by
        rw [huk, inner_smul_left, RCLike.conj_to_real, ← mul_assoc,
          mul_inv_cancel₀ hnorm_pos.ne', one_mul]
      rw [h1]
      exact mul_pos hnorm_pos (hpos k hk')
    have hsum_zero : ∑ k ∈ Finset.range n, inner ℝ (v (k + 1) - v k) w = 0 := by
      rw [← sum_inner, Finset.sum_range_sub (fun k => v k) n, hper, sub_self, inner_zero_left]
    linarith
  exact fenchel_spherical_polygon hn hu hu_per hnot_hemi

/-! ### 3. Smooth `C²` Fenchel Theorem -/

/-- Elementary bound `x - x ^ 3 / 6 ≤ sin x` for `0 ≤ x`. -/
private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hf_deriv : ∀ t, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have hpow := (hasDerivAt_pow 3 t).div_const 6
      have hsub := (hasDerivAt_id t).sub hpow
      rw [show (1 - t ^ 2 / 2) = 1 - (↑3 * t ^ (3 - 1)) / 6 by norm_num; ring]
      exact hsub
    exact h1.sub h2
  have hf_nonneg_deriv : ∀ t, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := by
    intro t
    have habs : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 :=
      sq_le_sq.mpr habs
    have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    linarith
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun t => (hf_deriv t).differentiableAt)
    fun t => by rw [(hf_deriv t).deriv]; exact hf_nonneg_deriv t
  have h0 : f 0 = 0 := by simp [f]
  have hfx : f 0 ≤ f x := hmono hx
  dsimp [f] at h0 hfx
  linarith

/-- For unit vectors `a, b`, `arccos ⟪a, b⟫ ≤ (1 + ε) * ‖b - a‖` when `‖b - a‖` is small. -/
private lemma arccos_inner_le_mul_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → ‖b - a‖ < δ →
      Real.arccos (inner ℝ a b) ≤ (1 + ε) * ‖b - a‖ := by
  let δ := min 1 ((4 / Real.pi) * √(6 * ε / (1 + ε)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ_pos, fun a b ha hb hba => ?_⟩
  set θ := Real.arccos (inner ℝ a b)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hab_le : |inner ℝ a b| ≤ 1 := by simpa [ha, hb] using abs_real_inner_le_norm a b
  have hcos_θ : Real.cos θ = inner ℝ a b := Real.cos_arccos (abs_le.mp hab_le).1 (abs_le.mp hab_le).2
  have hnorm_sq : ‖b - a‖ ^ 2 = 2 * (1 - Real.cos θ) := by
    rw [norm_sub_sq_real, hb, ha, one_pow, real_inner_comm, ← hcos_θ]
    ring
  have hsin_half : Real.sin (θ / 2) = ‖b - a‖ / 2 := by
    have hcos2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsq : Real.sin (θ / 2) ^ 2 = (‖b - a‖ / 2) ^ 2 := by linarith
    have hs_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith [norm_nonneg (b - a)]
  have hjordan : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hθ_half_le : θ / 2 ≤ (Real.pi / 4) * ‖b - a‖ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [hsin_half] at hjordan
    calc θ / 2 = (Real.pi / 2) * ((2 / Real.pi) * (θ / 2)) := by field_simp
      _ ≤ (Real.pi / 2) * (‖b - a‖ / 2) := mul_le_mul_of_nonneg_left hjordan (by positivity)
      _ = (Real.pi / 4) * ‖b - a‖ := by ring
  have hθ_half_lt : θ / 2 < √(6 * ε / (1 + ε)) := by
    have hlt2 : ‖b - a‖ < (4 / Real.pi) * √(6 * ε / (1 + ε)) := lt_of_lt_of_le hba (min_le_right _ _)
    calc θ / 2 ≤ (Real.pi / 4) * ‖b - a‖ := hθ_half_le
      _ < (Real.pi / 4) * ((4 / Real.pi) * √(6 * ε / (1 + ε))) :=
        mul_lt_mul_of_pos_left hlt2 (by positivity)
      _ = √(6 * ε / (1 + ε)) := by field_simp
  have hx_sq : (θ / 2) ^ 2 ≤ 6 * ε / (1 + ε) := by
    have h1 : (θ / 2) ^ 2 < (√(6 * ε / (1 + ε))) ^ 2 :=
      pow_lt_pow_left₀ hθ_half_lt (by linarith) (by norm_num)
    rw [Real.sq_sqrt (by positivity)] at h1
    exact h1.le
  have hcube : θ / 2 ≤ (1 + ε) * Real.sin (θ / 2) := by
    have hsin_lb := sub_cube_div_six_le_sin (by linarith : 0 ≤ θ / 2)
    have hfrac : (θ / 2) / (1 + ε) ≤ θ / 2 - (θ / 2) ^ 3 / 6 := by
      have h1 : 1 - (θ / 2) ^ 2 / 6 ≥ 1 / (1 + ε) := by
        have h2 : (θ / 2) ^ 2 / 6 ≤ ε / (1 + ε) := by
          calc (θ / 2) ^ 2 / 6 ≤ (6 * ε / (1 + ε)) / 6 := div_le_div_of_nonneg_right hx_sq (by norm_num)
            _ = ε / (1 + ε) := by ring
        have h3 : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp; ring
        linarith
      have h1' : (θ / 2) * (1 / (1 + ε)) ≤ (θ / 2) * (1 - (θ / 2) ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith [show (θ / 2) * (1 / (1 + ε)) = (θ / 2) / (1 + ε) by ring,
        show (θ / 2) * (1 - (θ / 2) ^ 2 / 6) = θ / 2 - (θ / 2) ^ 3 / 6 by ring]
    have hle1 : (θ / 2) / (1 + ε) ≤ Real.sin (θ / 2) := hfrac.trans hsin_lb
    rw [mul_comm]
    exact (div_le_iff₀ (by linarith)).mp hle1
  rw [hsin_half] at hcube
  linarith

/-- For a `C¹` unit-norm curve `u : ℝ → E`, the spherical distance `arccos ⟪u a, u b⟫` is at most
the arc length `∫ s in a..b, ‖deriv u s‖`. -/
private lemma arccos_le_integral_norm_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : ℝ → E}
    (hC1 : ContDiff ℝ 1 u) (hunit : ∀ s, ‖u s‖ = 1) {a b : ℝ} (hab : a ≤ b) :
    Real.arccos (inner ℝ (u a) (u b)) ≤ ∫ s in a..b, ‖deriv u s‖ := by
  by_cases heq : a = b
  · subst heq
    rw [real_inner_self_eq_norm_sq, hunit a, one_pow, Real.arccos_one, intervalIntegral.integral_same]
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  have hu_cont : Continuous u := hC1.continuous
  have hdu_cont : Continuous (deriv u) := hC1.continuous_deriv (by norm_num)
  have hu_diff : ∀ s, DifferentiableAt ℝ u s := fun s => (hC1.differentiable (by norm_num)).differentiableAt
  have hdu_int : ∀ x y, IntervalIntegrable (fun s => ‖deriv u s‖) MeasureTheory.volume x y :=
    fun x y => hdu_cont.norm.intervalIntegrable x y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hI_nn : 0 ≤ ∫ s in a..b, ‖deriv u s‖ :=
    intervalIntegral.integral_nonneg hab fun s _ => norm_nonneg _
  set ε' := ε / ((∫ s in a..b, ‖deriv u s‖) + 1)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := arccos_inner_le_mul_norm_sub (E := E) hε'_pos
  have huc : UniformContinuousOn u (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hu_cont.continuousOn
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    have : 0 < (b - a) / η := div_pos (sub_pos.mpr hab_lt) hη_pos
    linarith
  let h : ℝ := (b - a) / N
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab_lt) (Nat.cast_pos.mpr hN_pos)
  have hh_lt : h < η := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    exact (div_lt_iff₀ hη_pos).mp hN |>.trans_eq (mul_comm _ _)
  let t : ℕ → ℝ := fun k => a + k * h
  have ht0 : t 0 = a := by simp [t]
  have htN : t N = b := by
    dsimp [t, h]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring
  have ht_mem : ∀ k ≤ N, t k ∈ Set.Icc a b := by
    intro k hk
    dsimp [t]
    constructor
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    · have hk' : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
      have h1 : (k : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right hk' hh_pos.le
      have h2 : (N : ℝ) * h = b - a := by dsimp [h]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']
      linarith
  have hchain : Real.arccos (inner ℝ (u a) (u b)) ≤
      ∑ k ∈ Finset.range N, Real.arccos (inner ℝ (u (t k)) (u (t (k + 1)))) := by
    rw [← ht0, ← htN, Finset.range_eq_Ico]
    exact spherical_chain_ineq (fun k => hunit (t k)) 0 N (Nat.zero_le N)
  have hstep : ∀ k ∈ Finset.range N,
      Real.arccos (inner ℝ (u (t k)) (u (t (k + 1)))) ≤
        (1 + ε') * ∫ s in t k..t (k + 1), ‖deriv u s‖ := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hdist : dist (t (k + 1)) (t k) < η := by
      rw [Real.dist_eq, show t (k + 1) - t k = h by dsimp [t]; push_cast; ring, abs_of_pos hh_pos]
      exact hh_lt
    have hnorm_lt : ‖u (t (k + 1)) - u (t k)‖ < δ := by
      rw [← dist_eq_norm]
      exact hη (t (k + 1)) (ht_mem (k + 1) hkN) (t k) (ht_mem k hkN.le) hdist
    have h1 := hδ (u (t k)) (u (t (k + 1))) (hunit _) (hunit _) hnorm_lt
    have h2 : ‖u (t (k + 1)) - u (t k)‖ ≤ ∫ s in t k..t (k + 1), ‖deriv u s‖ := by
      have hftc : ∫ s in t k..t (k + 1), deriv u s = u (t (k + 1)) - u (t k) :=
        intervalIntegral.integral_deriv_eq_sub (fun s _ => hu_diff s)
          (hdu_cont.intervalIntegrable _ _)
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm (by dsimp [t]; push_cast; linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hsum_int : ∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), ‖deriv u s‖ =
      ∫ s in a..b, ‖deriv u s‖ := by
    rw [← ht0, ← htN]
    exact intervalIntegral.sum_integral_adjacent_intervals fun k _ => hdu_int (t k) (t (k + 1))
  calc Real.arccos (inner ℝ (u a) (u b))
      ≤ ∑ k ∈ Finset.range N, Real.arccos (inner ℝ (u (t k)) (u (t (k + 1)))) := hchain
    _ ≤ ∑ k ∈ Finset.range N, (1 + ε') * ∫ s in t k..t (k + 1), ‖deriv u s‖ :=
        Finset.sum_le_sum hstep
    _ = (1 + ε') * ∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), ‖deriv u s‖ :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 + ε') * (∫ s in a..b, ‖deriv u s‖) := by rw [hsum_int]
    _ = (∫ s in a..b, ‖deriv u s‖) + ε' * (∫ s in a..b, ‖deriv u s‖) := by ring
    _ ≤ (∫ s in a..b, ‖deriv u s‖) + ε := by
        have hle1 : ε' * (∫ s in a..b, ‖deriv u s‖) ≤ ε := by
          dsimp [ε']
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        linarith

/-- **Fenchel's theorem for smooth `C²` closed unit-speed curves**:
if `γ : ℝ → E` is `C²`, `L`-periodic (`L > 0`), and unit-speed (`‖γ'(s)‖ = 1`),
then its total curvature is at least `2π`: `2 * π ≤ ∫ s in 0..L, ‖γ''(s)‖`. -/
theorem fenchel_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {γ : ℝ → E} {L : ℝ} (hL : 0 < L) (hC2 : ContDiff ℝ 2 γ)
    (hper : ∀ s, γ (s + L) = γ s) (hunit : ∀ s, ‖deriv γ s‖ = 1) :
    2 * Real.pi ≤ ∫ s in (0 : ℝ)..L, ‖deriv (deriv γ) s‖ := by
  by_contra hlt
  push Not at hlt
  set u := deriv γ
  have hC1_u : ContDiff ℝ 1 u := (contDiff_succ_iff_deriv.mp hC2).2.2
  have hu_cont : Continuous u := hC1_u.continuous
  have hdu_cont : Continuous (deriv u) := hC1_u.continuous_deriv (by norm_num)
  have hγ_diff : ∀ s, DifferentiableAt ℝ γ s := fun s => (hC2.differentiable (by norm_num)).differentiableAt
  have hu_per : u L = u 0 := by
    have hfun : (fun s => γ (s + L)) = γ := funext hper
    have hderiv : deriv (fun s => γ (s + L)) 0 = deriv γ (0 + L) :=
      deriv_comp_add_const γ L 0
    rw [hfun, zero_add] at hderiv
    simpa [u] using hderiv.symm
  set I := ∫ s in (0 : ℝ)..L, ‖deriv u s‖
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hL.le fun s _ => norm_nonneg _
  let F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, ‖deriv u t‖
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b => hdu_cont.norm.intervalIntegrable a b) 0
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hFL : F L = I := rfl
  have hIVT : I / 2 ∈ Set.Icc (F 0) (F L) := ⟨by linarith, by linarith⟩
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc hL.le hF_cont.continuousOn hIVT
  set p := u 0
  set q := u s₁
  set w := p + q
  have hpos_all : ∀ s ∈ Set.Icc (0 : ℝ) L, 0 < inner ℝ (u s) w := by
    intro s hs
    refine hemisphere_of_sum_arccos_lt_pi (hunit 0) (hunit s₁) (hunit s) ?_
    by_cases hss₁ : s ≤ s₁
    · have h1 : Real.arccos (inner ℝ (u s) p) ≤ ∫ t in (0 : ℝ)..s, ‖deriv u t‖ := by
        rw [real_inner_comm]
        exact arccos_le_integral_norm_deriv hC1_u hunit hs.1
      have h2 : Real.arccos (inner ℝ (u s) q) ≤ ∫ t in s..s₁, ‖deriv u t‖ :=
        arccos_le_integral_norm_deriv hC1_u hunit hss₁
      have hadd : (∫ t in (0 : ℝ)..s, ‖deriv u t‖) + ∫ t in s..s₁, ‖deriv u t‖ = F s₁ :=
        intervalIntegral.integral_add_adjacent_intervals
          (hdu_cont.norm.intervalIntegrable 0 s) (hdu_cont.norm.intervalIntegrable s s₁)
      linarith [hs₁_eq]
    · have hs₁s : s₁ ≤ s := le_of_not_ge hss₁
      have h1 : Real.arccos (inner ℝ (u s) q) ≤ ∫ t in s₁..s, ‖deriv u t‖ := by
        rw [real_inner_comm]
        exact arccos_le_integral_norm_deriv hC1_u hunit hs₁s
      have h2 : Real.arccos (inner ℝ (u s) p) ≤ ∫ t in s..L, ‖deriv u t‖ := by
        rw [← hu_per]
        exact arccos_le_integral_norm_deriv hC1_u hunit hs.2
      have hadd1 : (∫ t in s₁..s, ‖deriv u t‖) + ∫ t in s..L, ‖deriv u t‖ =
          ∫ t in s₁..L, ‖deriv u t‖ :=
        intervalIntegral.integral_add_adjacent_intervals
          (hdu_cont.norm.intervalIntegrable s₁ s) (hdu_cont.norm.intervalIntegrable s L)
      have hadd2 : F s₁ + ∫ t in s₁..L, ‖deriv u t‖ = I :=
        intervalIntegral.integral_add_adjacent_intervals
          (hdu_cont.norm.intervalIntegrable 0 s₁) (hdu_cont.norm.intervalIntegrable s₁ L)
      linarith [hs₁_eq]
  have hint_pos : 0 < ∫ s in (0 : ℝ)..L, inner ℝ (u s) w := by
    refine intervalIntegral.integral_pos hL (hu_cont.inner continuous_const).continuousOn
      (fun s hs => (hpos_all s ⟨hs.1.le, hs.2⟩).le) ⟨0, ⟨le_rfl, hL.le⟩, hpos_all 0 ⟨le_rfl, hL.le⟩⟩
  have hint_zero : ∫ s in (0 : ℝ)..L, inner ℝ (u s) w = 0 := by
    have hcomm : ∫ s in (0 : ℝ)..L, inner ℝ (u s) w = inner ℝ (∫ s in (0 : ℝ)..L, u s) w := by
      have := (innerSL ℝ w).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
        (hu_cont.intervalIntegrable 0 L)
      simpa [real_inner_comm] using this
    have hftc : ∫ s in (0 : ℝ)..L, u s = γ L - γ 0 :=
      intervalIntegral.integral_deriv_eq_sub (fun s _ => hγ_diff s) (hu_cont.intervalIntegrable 0 L)
    rw [hcomm, hftc, show γ L = γ (0 + L) by rw [zero_add], hper 0, sub_self, inner_zero_left]
  linarith

end FenchelCurvature

end
