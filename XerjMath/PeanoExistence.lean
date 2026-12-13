module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic

/-!
# Peano Existence Theorem

This file formalizes the **Peano existence theorem** (Q740093) for ordinary differential
equations in `Fin n → ℝ`: if `f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)` is continuous and bounded
by `M` on the closed rectangle `[t₀ - a, t₀ + a] × closedBall y₀ b`, then the initial value
problem `y'(t) = f(t, y(t))`, `y(t₀) = y₀` has at least one solution on `[t₀, t₀ + h]`
where `h = min a (b / M)`.

The proof constructs explicit Euler polygonal approximations, applies the Arzela-Ascoli
theorem (`BoundedContinuousFunction.arzela_ascoli`) to extract a uniformly convergent
subsequence, and verifies `HasDerivWithinAt` using uniform continuity of `f` on the
compact rectangle.
-/

namespace PeanoExistence

open BoundedContinuousFunction

private def ramp (δ u : ℝ) : ℝ := max 0 (min δ u)

private lemma ramp_monotone {δ : ℝ} : Monotone (ramp δ) := by
  intro u v huv
  exact max_le_max_left 0 (min_le_min_left δ huv)

private lemma sum_ramp_eq {N : ℕ} {δ u : ℝ} (hδ : 0 ≤ δ) (hu0 : 0 ≤ u)
    (huN : u ≤ (N : ℝ) * δ) :
    ∑ k ∈ Finset.range N, ramp δ (u - (k : ℝ) * δ) = u := by
  induction N generalizing u with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at huN
    have : u = 0 := le_antisymm huN hu0
    simp [this]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hle : u ≤ (N : ℝ) * δ
    · have htail : ramp δ (u - (N : ℝ) * δ) = 0 := by
        unfold ramp
        exact max_eq_left (min_le_of_right_le (by linarith))
      rw [ih hu0 hle, htail, add_zero]
    · push Not at hle
      have hhead : ∑ k ∈ Finset.range N, ramp δ (u - (k : ℝ) * δ) = (N : ℝ) * δ := by
        have hterm : ∀ k ∈ Finset.range N, ramp δ (u - (k : ℝ) * δ) = δ := by
          intro k hk
          have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
          have hge : δ ≤ u - (k : ℝ) * δ := by
            have : ((k : ℝ) + 1) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hk' hδ
            linarith
          unfold ramp
          rw [min_eq_left hge, max_eq_right hδ]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hlast : ramp δ (u - (N : ℝ) * δ) = u - (N : ℝ) * δ := by
        have h1 : 0 ≤ u - (N : ℝ) * δ := by linarith
        have h2 : u - (N : ℝ) * δ ≤ δ := by
          have : ((N + 1 : ℕ) : ℝ) * δ = (N : ℝ) * δ + δ := by push_cast; ring
          linarith
        unfold ramp
        rw [min_eq_right h2, max_eq_right h1]
      rw [hhead, hlast]
      ring

private lemma ramp_eq_zero_of_le {δ u : ℝ} (h : u ≤ 0) : ramp δ u = 0 := by
  unfold ramp
  exact max_eq_left (min_le_of_right_le h)

private lemma ramp_eq_self_of_ge {δ u : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ u) : ramp δ u = δ := by
  unfold ramp
  rw [min_eq_left h, max_eq_right hδ]

private noncomputable def eulerPts {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t₀ δ : ℝ) (y₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => y₀
  | k + 1 =>
    let yk := eulerPts f t₀ δ y₀ k
    yk + δ • f (t₀ + (k : ℝ) * δ, yk)

private lemma eulerPts_mem_closedBall {n : ℕ}
    (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    {t₀ a b M h : ℝ} (hb : 0 < b) (hM : 0 < M) (hh0 : 0 ≤ h)
    (hh_le_a : h ≤ a) (hMh_le_b : M * h ≤ b)
    {y₀ : Fin n → ℝ}
    (hf_bound : ∀ t ∈ Set.Icc (t₀ - a) (t₀ + a), ∀ y ∈ Metric.closedBall y₀ b,
      ‖f (t, y)‖ ≤ M)
    (N : ℕ) (hN : 0 < N) :
    let δ := h / (N : ℝ)
    ∀ k ≤ N, eulerPts f t₀ δ y₀ k ∈ Metric.closedBall y₀ b ∧
      ‖eulerPts f t₀ δ y₀ k - y₀‖ ≤ (k : ℝ) * (M * δ) := by
  intro δ
  have hδ_nonneg : 0 ≤ δ := div_nonneg hh0 (Nat.cast_nonneg N)
  intro k hk
  induction k with
  | zero =>
    simp [eulerPts, Metric.mem_closedBall, dist_self, le_of_lt hb]
  | succ k ih =>
    obtain ⟨hk_ball, hk_norm⟩ := ih (Nat.le_of_succ_le hk)
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_succ_le hk
    have hkδ_nonneg : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_nonneg
    have hkδ_le_h : (k : ℝ) * δ ≤ h := by
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      calc (k : ℝ) * δ ≤ (N : ℝ) * (h / (N : ℝ)) := mul_le_mul_of_nonneg_right hk_le hδ_nonneg
        _ = h := by field_simp [hN_ne]
    have htk_mem : t₀ + (k : ℝ) * δ ∈ Set.Icc (t₀ - a) (t₀ + a) :=
      ⟨by linarith, by linarith⟩
    have hf_le : ‖f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)‖ ≤ M :=
      hf_bound _ htk_mem _ hk_ball
    have hstep_norm : ‖eulerPts f t₀ δ y₀ (k + 1) - y₀‖ ≤ ((k + 1 : ℕ) : ℝ) * (M * δ) := by
      simp only [eulerPts]
      have htri : ‖eulerPts f t₀ δ y₀ k + δ • f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) - y₀‖ ≤
          ‖eulerPts f t₀ δ y₀ k - y₀‖ + ‖δ • f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)‖ := by
        rw [add_sub_right_comm]
        exact norm_add_le _ _
      have hsmul : ‖δ • f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)‖ ≤ M * δ := by
        rw [norm_smul, Real.norm_of_nonneg hδ_nonneg]
        calc δ * ‖f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)‖
            ≤ δ * M := mul_le_mul_of_nonneg_left hf_le hδ_nonneg
          _ = M * δ := mul_comm δ M
      push_cast
      linarith
    have hbound_b : ((k + 1 : ℕ) : ℝ) * (M * δ) ≤ b := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      calc ((k + 1 : ℕ) : ℝ) * (M * δ)
          ≤ (N : ℝ) * (M * (h / (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hk1_le (mul_nonneg (le_of_lt hM) hδ_nonneg)
        _ = M * h := by field_simp [hN_ne]
        _ ≤ b := hMh_le_b
    refine ⟨?_, hstep_norm⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_trans hstep_norm hbound_b

private noncomputable def eulerPoly {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t₀ h : ℝ) (y₀ : Fin n → ℝ) (N : ℕ) (t : ℝ) : Fin n → ℝ :=
  let δ := h / (N : ℝ)
  y₀ + ∑ k ∈ Finset.range N,
    ramp δ (t - (t₀ + (k : ℝ) * δ)) • f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)

private lemma eulerPoly_at_grid {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t₀ h : ℝ) (y₀ : Fin n → ℝ) {N : ℕ} (hh0 : 0 ≤ h) (_hN : 0 < N) :
    let δ := h / (N : ℝ)
    ∀ m ≤ N, eulerPoly f t₀ h y₀ N (t₀ + (m : ℝ) * δ) = eulerPts f t₀ δ y₀ m := by
  intro δ m hm
  have hδ_nonneg : 0 ≤ δ := div_nonneg hh0 (Nat.cast_nonneg N)
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, eulerPoly, eulerPts]
    have hzero : ∑ k ∈ Finset.range N,
        ramp δ (t₀ - (t₀ + (k : ℝ) * δ)) • f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hle : t₀ - (t₀ + (k : ℝ) * δ) ≤ 0 := by
        have := mul_nonneg (Nat.cast_nonneg k) hδ_nonneg
        linarith
      rw [ramp_eq_zero_of_le hle, zero_smul]
    rw [hzero, add_zero]
  | succ m ih =>
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    have ih' := ih hm'
    simp only [eulerPoly] at ih' ⊢
    have hdiff : ∑ k ∈ Finset.range N,
        ramp δ (t₀ + ((m + 1 : ℕ) : ℝ) * δ - (t₀ + (k : ℝ) * δ)) •
          f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) -
        ∑ k ∈ Finset.range N,
        ramp δ (t₀ + (m : ℝ) * δ - (t₀ + (k : ℝ) * δ)) •
          f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) =
        δ • f (t₀ + (m : ℝ) * δ, eulerPts f t₀ δ y₀ m) := by
      rw [← Finset.sum_sub_distrib]
      simp only [← sub_smul]
      rw [Finset.sum_eq_single m]
      · have hlast' : t₀ + ((m + 1 : ℕ) : ℝ) * δ - (t₀ + (m : ℝ) * δ) = δ := by push_cast; ring
        have hprev' : t₀ + (m : ℝ) * δ - (t₀ + (m : ℝ) * δ) = 0 := by ring
        rw [hlast', hprev', ramp_eq_self_of_ge hδ_nonneg le_rfl, ramp_eq_zero_of_le le_rfl, sub_zero]
      · intro k _ hkm
        rcases lt_or_gt_of_ne hkm with hlt | hgt
        · have hk1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
          have h1 : δ ≤ t₀ + ((m + 1 : ℕ) : ℝ) * δ - (t₀ + (k : ℝ) * δ) := by
            have : ((k : ℝ) + 1) * δ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right hk1 hδ_nonneg
            push_cast
            linarith
          have h2 : δ ≤ t₀ + (m : ℝ) * δ - (t₀ + (k : ℝ) * δ) := by
            have : ((k : ℝ) + 1) * δ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right hk1 hδ_nonneg
            linarith
          rw [ramp_eq_self_of_ge hδ_nonneg h1, ramp_eq_self_of_ge hδ_nonneg h2, sub_self, zero_smul]
        · have hm1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hgt
          have h1 : t₀ + ((m + 1 : ℕ) : ℝ) * δ - (t₀ + (k : ℝ) * δ) ≤ 0 := by
            have : ((m : ℝ) + 1) * δ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right hm1 hδ_nonneg
            push_cast
            linarith
          have h2 : t₀ + (m : ℝ) * δ - (t₀ + (k : ℝ) * δ) ≤ 0 := by
            have : ((m : ℝ) + 1) * δ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right hm1 hδ_nonneg
            linarith
          rw [ramp_eq_zero_of_le h1, ramp_eq_zero_of_le h2, sub_self, zero_smul]
      · intro hm_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_of_succ_le hm)) hm_not
    have hlast : ramp δ (t₀ + ((m + 1 : ℕ) : ℝ) * δ - (t₀ + (m : ℝ) * δ)) = δ := by
      have heq : t₀ + ((m + 1 : ℕ) : ℝ) * δ - (t₀ + (m : ℝ) * δ) = δ := by push_cast; ring
      rw [heq, ramp_eq_self_of_ge hδ_nonneg le_rfl]
    have hprev : ramp δ (t₀ + (m : ℝ) * δ - (t₀ + (m : ℝ) * δ)) = 0 := by
      rw [sub_self, ramp_eq_zero_of_le le_rfl]
    -- Use hdiff to update from ih'
    have hsplit : y₀ + ∑ k ∈ Finset.range N,
        ramp δ (t₀ + ((m + 1 : ℕ) : ℝ) * δ - (t₀ + (k : ℝ) * δ)) •
          f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) =
        (y₀ + ∑ k ∈ Finset.range N,
          ramp δ (t₀ + (m : ℝ) * δ - (t₀ + (k : ℝ) * δ)) •
            f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)) +
        (∑ k ∈ Finset.range N,
          ramp δ (t₀ + ((m + 1 : ℕ) : ℝ) * δ - (t₀ + (k : ℝ) * δ)) •
            f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) -
          ∑ k ∈ Finset.range N,
          ramp δ (t₀ + (m : ℝ) * δ - (t₀ + (k : ℝ) * δ)) •
            f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)) := by abel
    rw [hsplit, ih']
    simp only [hdiff, eulerPts]

private lemma eulerPoly_lipschitz {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    {t₀ a b M h : ℝ} (hb : 0 < b) (hM : 0 < M) (hh0 : 0 ≤ h)
    (hh_le_a : h ≤ a) (hMh_le_b : M * h ≤ b)
    {y₀ : Fin n → ℝ}
    (hf_bound : ∀ t ∈ Set.Icc (t₀ - a) (t₀ + a), ∀ y ∈ Metric.closedBall y₀ b,
      ‖f (t, y)‖ ≤ M)
    {N : ℕ} (hN : 0 < N) :
    ∀ t₁ ∈ Set.Icc t₀ (t₀ + h), ∀ t₂ ∈ Set.Icc t₀ (t₀ + h),
      ‖eulerPoly f t₀ h y₀ N t₂ - eulerPoly f t₀ h y₀ N t₁‖ ≤ M * |t₂ - t₁| := by
  intro t₁ ht₁ t₂ ht₂
  let δ := h / (N : ℝ)
  have hδ_nonneg : 0 ≤ δ := div_nonneg hh0 (Nat.cast_nonneg N)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hNδ : (N : ℝ) * δ = h := by simp [δ]; field_simp [hN_ne]
  have hf_k : ∀ k ∈ Finset.range N,
      ‖f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)‖ ≤ M := by
    intro k hk
    have hk_le : k ≤ N := Nat.le_of_lt (Finset.mem_range.mp hk)
    have hk_ball := (eulerPts_mem_closedBall f hb hM hh0 hh_le_a hMh_le_b hf_bound N hN k hk_le).1
    have hk_real : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le
    have htk : t₀ + (k : ℝ) * δ ∈ Set.Icc (t₀ - a) (t₀ + a) := by
      have h1 : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_nonneg
      have h2 : (k : ℝ) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hk_real hδ_nonneg
      rw [hNδ] at h2
      exact ⟨by linarith, by linarith⟩
    exact hf_bound _ htk _ hk_ball
  have haux : ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Icc t₀ (t₀ + h) → s₂ ∈ Set.Icc t₀ (t₀ + h) → s₁ ≤ s₂ →
      ‖eulerPoly f t₀ h y₀ N s₂ - eulerPoly f t₀ h y₀ N s₁‖ ≤ M * (s₂ - s₁) := by
    intro s₁ s₂ hs₁ hs₂ hs12
    have hdiff : eulerPoly f t₀ h y₀ N s₂ - eulerPoly f t₀ h y₀ N s₁ =
        ∑ k ∈ Finset.range N,
          (ramp δ (s₂ - (t₀ + (k : ℝ) * δ)) - ramp δ (s₁ - (t₀ + (k : ℝ) * δ))) •
            f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) := by
      simp only [eulerPoly, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      simp_rw [← sub_smul]
      rfl
    rw [hdiff]
    have hsum_eq : ∑ k ∈ Finset.range N,
        (ramp δ (s₂ - (t₀ + (k : ℝ) * δ)) - ramp δ (s₁ - (t₀ + (k : ℝ) * δ))) = s₂ - s₁ := by
      rw [Finset.sum_sub_distrib]
      have hs2_eq : ∑ k ∈ Finset.range N, ramp δ (s₂ - (t₀ + (k : ℝ) * δ)) = s₂ - t₀ := by
        have h1 : 0 ≤ s₂ - t₀ := sub_nonneg.mpr hs₂.1
        have h2 : s₂ - t₀ ≤ (N : ℝ) * δ := by rw [hNδ]; linarith [hs₂.2]
        simpa [sub_sub] using sum_ramp_eq hδ_nonneg h1 h2
      have hs1_eq : ∑ k ∈ Finset.range N, ramp δ (s₁ - (t₀ + (k : ℝ) * δ)) = s₁ - t₀ := by
        have h1 : 0 ≤ s₁ - t₀ := sub_nonneg.mpr hs₁.1
        have h2 : s₁ - t₀ ≤ (N : ℝ) * δ := by rw [hNδ]; linarith [hs₁.2]
        simpa [sub_sub] using sum_ramp_eq hδ_nonneg h1 h2
      rw [hs2_eq, hs1_eq]
      ring
    calc ‖∑ k ∈ Finset.range N,
            (ramp δ (s₂ - (t₀ + (k : ℝ) * δ)) - ramp δ (s₁ - (t₀ + (k : ℝ) * δ))) •
              f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)‖
        ≤ ∑ k ∈ Finset.range N,
            ‖(ramp δ (s₂ - (t₀ + (k : ℝ) * δ)) - ramp δ (s₁ - (t₀ + (k : ℝ) * δ))) •
              f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N,
            (ramp δ (s₂ - (t₀ + (k : ℝ) * δ)) - ramp δ (s₁ - (t₀ + (k : ℝ) * δ))) * M := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hnonneg : 0 ≤ ramp δ (s₂ - (t₀ + (k : ℝ) * δ)) - ramp δ (s₁ - (t₀ + (k : ℝ) * δ)) :=
            sub_nonneg.mpr (ramp_monotone (by linarith))
          rw [norm_smul, Real.norm_of_nonneg hnonneg]
          exact mul_le_mul_of_nonneg_left (hf_k k hk) hnonneg
      _ = (∑ k ∈ Finset.range N,
            (ramp δ (s₂ - (t₀ + (k : ℝ) * δ)) - ramp δ (s₁ - (t₀ + (k : ℝ) * δ)))) * M := by
          rw [← Finset.sum_mul]
      _ = M * (s₂ - s₁) := by rw [hsum_eq, mul_comm]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
    exact haux t₁ t₂ ht₁ ht₂ h12
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr h21), neg_sub]
    exact haux t₂ t₁ ht₂ ht₁ h21

private lemma eulerPoly_continuous {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t₀ h : ℝ) (y₀ : Fin n → ℝ) (N : ℕ) :
    Continuous (eulerPoly f t₀ h y₀ N) := by
  unfold eulerPoly
  refine continuous_const.add ?_
  let δ := h / (N : ℝ)
  have hsum : ∀ s : Finset ℕ, Continuous (fun t =>
      ∑ k ∈ s, ramp δ (t - (t₀ + (k : ℝ) * δ)) • f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine Continuous.add ?_ ih
      have hc : Continuous (fun t : ℝ => ramp δ (t - (t₀ + (a : ℝ) * δ))) := by
        unfold ramp
        exact continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
      exact hc.smul continuous_const
  exact hsum (Finset.range N)

/-- **Peano existence theorem**: for any continuous vector field `f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)`
bounded by `M > 0` on the closed rectangle `[t₀ - a, t₀ + a] × closedBall y₀ b`, the initial
value problem `y'(t) = f(t, y(t))`, `y(t₀) = y₀` has a solution `y` on `[t₀, t₀ + h]` with
`h = min a (b / M)`. -/
public theorem peano_existence {n : ℕ}
    (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    {t₀ a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (y₀ : Fin n → ℝ)
    (hf_cont : ContinuousOn f (Set.Icc (t₀ - a) (t₀ + a) ×ˢ Metric.closedBall y₀ b))
    (hf_bound : ∀ t ∈ Set.Icc (t₀ - a) (t₀ + a), ∀ y ∈ Metric.closedBall y₀ b,
      ‖f (t, y)‖ ≤ M) :
    let h := min a (b / M)
    ∃ y : ℝ → (Fin n → ℝ),
      y t₀ = y₀ ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + h), y t ∈ Metric.closedBall y₀ b) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + h),
        HasDerivWithinAt y (f (t, y t)) (Set.Icc t₀ (t₀ + h)) t) := by
  intro h
  have hh_pos : 0 < h := lt_min ha (div_pos hb hM)
  have hh0 : 0 ≤ h := le_of_lt hh_pos
  have hh_le_a : h ≤ a := min_le_left a (b / M)
  have hMh_le_b : M * h ≤ b := by
    have : h ≤ b / M := min_le_right a (b / M)
    exact (le_div_iff₀' hM).mp this
  let I : Set ℝ := Set.Icc t₀ (t₀ + h)
  let seq : ℕ → (I →ᵇ (Fin n → ℝ)) := fun m =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => eulerPoly f t₀ h y₀ (m + 1) t.1,
        (eulerPoly_continuous f t₀ h y₀ (m + 1)).comp continuous_subtypeVal⟩
  have hseq_lip : ∀ m (t₁ t₂ : I), dist (seq m t₁) (seq m t₂) ≤ M * dist t₁ t₂ := by
    intro m t₁ t₂
    rw [dist_comm, dist_eq_norm, Subtype.dist_eq, dist_comm, Real.dist_eq]
    exact eulerPoly_lipschitz f hb hM hh0 hh_le_a hMh_le_b hf_bound (Nat.succ_pos m)
      t₁.1 t₁.2 t₂.1 t₂.2
  have hseq_ball : ∀ m (t : I), seq m t ∈ Metric.closedBall y₀ b := by
    intro m t
    rw [Metric.mem_closedBall, dist_eq_norm]
    have ht0 : t₀ ∈ I := ⟨le_rfl, by linarith⟩
    have h0 : eulerPoly f t₀ h y₀ (m + 1) t₀ = y₀ := by
      have heq := eulerPoly_at_grid f t₀ h y₀ hh0 (Nat.succ_pos m) 0 (Nat.zero_le _)
      simpa [eulerPts] using heq
    have hlip := hseq_lip m t ⟨t₀, ht0⟩
    simp only [seq, mkOfCompact_apply, ContinuousMap.coe_mk] at hlip ⊢
    rw [h0] at hlip
    have hdist : dist t ⟨t₀, ht0⟩ ≤ h := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.2.1)]
      linarith [t.2.2]
    calc ‖eulerPoly f t₀ h y₀ (m + 1) t.1 - y₀‖
        ≤ M * dist t ⟨t₀, ht0⟩ := by simpa [dist_eq_norm] using hlip
      _ ≤ M * h := mul_le_mul_of_nonneg_left hdist (le_of_lt hM)
      _ ≤ b := hMh_le_b
  let A : Set (I →ᵇ (Fin n → ℝ)) := Set.range seq
  have hA_ball : ∀ (g : I →ᵇ (Fin n → ℝ)) (t : I), g ∈ A → g t ∈ Metric.closedBall y₀ b := by
    rintro g t ⟨m, rfl⟩
    exact hseq_ball m t
  have hA_equi : Equicontinuous ((↑) : A → I → (Fin n → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy g => ?_⟩
    rcases g with ⟨g, m, rfl⟩
    rw [dist_comm] at hy
    calc dist (seq m x) (seq m y) ≤ M * dist x y := hseq_lip m x y
      _ < M * (ε / (M + 1)) := mul_lt_mul_of_pos_left hy hM
      _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < M + 1)]
        nlinarith
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall y₀ b)
      (isCompact_closedBall y₀ b) A hA_ball hA_equi
  obtain ⟨yLim, hyLim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp.isSeqCompact (fun m => subset_closure ⟨m, rfl⟩)
  have htend_pt : ∀ t : I, Filter.Tendsto (fun m => seq (φ m) t) Filter.atTop (nhds (yLim t)) := by
    intro t
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hφ_tendsto ε hε
    exact ⟨K, fun m hm => lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist _) (hK m hm)⟩
  let y : ℝ → (Fin n → ℝ) := fun t => if ht : t ∈ I then yLim ⟨t, ht⟩ else y₀
  have hy_t0 : y t₀ = y₀ := by
    have ht0 : t₀ ∈ I := ⟨le_rfl, by linarith⟩
    have hseq0 : ∀ m, seq (φ m) ⟨t₀, ht0⟩ = y₀ := by
      intro m
      have heq := eulerPoly_at_grid f t₀ h y₀ hh0 (Nat.succ_pos (φ m)) 0 (Nat.zero_le _)
      simpa [seq, eulerPts] using heq
    have htend := htend_pt ⟨t₀, ht0⟩
    have heq : yLim ⟨t₀, ht0⟩ = y₀ := tendsto_nhds_unique htend (by simp [hseq0])
    simp [y, ht0, heq]
  have hy_ball : ∀ t ∈ I, y t ∈ Metric.closedBall y₀ b := by
    intro t ht
    have htend := htend_pt ⟨t, ht⟩
    have hmem : yLim ⟨t, ht⟩ ∈ Metric.closedBall y₀ b :=
      Metric.isClosed_closedBall.mem_of_tendsto htend
        (Filter.Eventually.of_forall fun m => hseq_ball (φ m) ⟨t, ht⟩)
    simpa [y, ht] using hmem
  have hy_deriv : ∀ t ∈ I, HasDerivWithinAt y (f (t, y t)) I t := by
    intro t ht
    rw [hasDerivWithinAt_iff_tendsto]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let R : Set (ℝ × (Fin n → ℝ)) := Set.Icc (t₀ - a) (t₀ + a) ×ˢ Metric.closedBall y₀ b
    have hR_comp : IsCompact R := isCompact_Icc.prod (isCompact_closedBall y₀ b)
    have hR_unif : UniformContinuousOn f R := hR_comp.uniformContinuousOn_of_continuous hf_cont
    rw [Metric.uniformContinuousOn_iff] at hR_unif
    obtain ⟨η, hη_pos, hη⟩ := hR_unif (ε / 2) (by linarith)
    let η' := min (η / 4) (η / (4 * (M + 1)))
    have hη'_pos : 0 < η' := lt_min (by linarith) (div_pos hη_pos (by linarith))
    refine ⟨η', hη'_pos, fun s hs hst => ?_⟩
    rw [Real.dist_eq] at hst
    -- Choose m large enough so that step size δ < η' and ‖seq (φ m) - yLim‖ < η'
    have hunif_conv : ∀ᶠ m in Filter.atTop, dist (seq (φ m)) yLim < η' :=
      hφ_tendsto.eventually (Metric.ball_mem_nhds yLim hη'_pos)
    have hstep_small : ∀ᶠ m in Filter.atTop, h / ((φ m + 1 : ℕ) : ℝ) < η' := by
      have htend0 : Filter.Tendsto (fun m => h / ((φ m + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have hcast : Filter.Tendsto (fun m : ℕ => ((φ m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b'
          obtain ⟨m₀, hm₀⟩ := exists_nat_gt b'
          refine ⟨m₀, fun m hm => ?_⟩
          have hle1 : m₀ ≤ φ m + 1 := le_trans hm (le_trans (hφ_mono.id_le m) (Nat.le_succ _))
          have hle2 : (m₀ : ℝ) ≤ ((φ m + 1 : ℕ) : ℝ) := by exact_mod_cast hle1
          linarith
        exact tendsto_const_nhds.div_atTop hcast
      exact (htend0.eventually (Metric.ball_mem_nhds 0 hη'_pos)).mono fun m hm => by
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg hh0 (Nat.cast_nonneg _))] at hm
        exact hm
    have hbound_m : ∀ᶠ m in Filter.atTop,
        ‖eulerPoly f t₀ h y₀ (φ m + 1) s - eulerPoly f t₀ h y₀ (φ m + 1) t -
          (s - t) • f (t, y t)‖ ≤ (ε / 2) * |s - t| := by
      filter_upwards [hunif_conv, hstep_small] with m hm_dist hm_step
      let N := φ m + 1
      let δ := h / (N : ℝ)
      have hN : 0 < N := Nat.succ_pos (φ m)
      have hδ_nonneg : 0 ≤ δ := div_nonneg hh0 (Nat.cast_nonneg N)
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      have hNδ : (N : ℝ) * δ = h := by simp [δ]; field_simp [hN_ne]
      have hdiff_eq : eulerPoly f t₀ h y₀ N s - eulerPoly f t₀ h y₀ N t - (s - t) • f (t, y t) =
          ∑ k ∈ Finset.range N,
            (ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ))) •
              (f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) - f (t, y t)) := by
        have hsum_st : ∑ k ∈ Finset.range N,
            (ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ))) = s - t := by
          rw [Finset.sum_sub_distrib]
          have hs_eq : ∑ k ∈ Finset.range N, ramp δ (s - (t₀ + (k : ℝ) * δ)) = s - t₀ := by
            simpa [sub_sub] using sum_ramp_eq hδ_nonneg (sub_nonneg.mpr hs.1)
              (by rw [hNδ]; linarith [hs.2])
          have ht_eq : ∑ k ∈ Finset.range N, ramp δ (t - (t₀ + (k : ℝ) * δ)) = t - t₀ := by
            simpa [sub_sub] using sum_ramp_eq hδ_nonneg (sub_nonneg.mpr ht.1)
              (by rw [hNδ]; linarith [ht.2])
          rw [hs_eq, ht_eq]
          ring
        dsimp only [eulerPoly, δ]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        conv_lhs => rhs; rw [← hsum_st, Finset.sum_smul]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← sub_smul, ← smul_sub]
      rw [hdiff_eq]
      have hterm_bound : ∀ k ∈ Finset.range N,
          ‖(ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ))) •
            (f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) - f (t, y t))‖ ≤
            |ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ))| * (ε / 2) := by
        intro k hk
        rw [norm_smul, Real.norm_eq_abs]
        by_cases hzero : ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ)) = 0
        · simp [hzero]
        · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hk_le : k ≤ N := Nat.le_of_lt (Finset.mem_range.mp hk)
          have htk_I : t₀ + (k : ℝ) * δ ∈ I := by
            have hk_real : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le
            have h1 : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_nonneg
            have h2 : (k : ℝ) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hk_real hδ_nonneg
            rw [hNδ] at h2
            exact ⟨by linarith, by linarith⟩
          have htk_R : t₀ + (k : ℝ) * δ ∈ Set.Icc (t₀ - a) (t₀ + a) :=
            ⟨by linarith [htk_I.1], by linarith [htk_I.2]⟩
          have ht_R : t ∈ Set.Icc (t₀ - a) (t₀ + a) :=
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hyk_ball : eulerPts f t₀ δ y₀ k ∈ Metric.closedBall y₀ b :=
            (eulerPts_mem_closedBall f hb hM hh0 hh_le_a hMh_le_b hf_bound N hN k hk_le).1
          have hyt_ball : y t ∈ Metric.closedBall y₀ b := hy_ball t ht
          have htk_close : |t₀ + (k : ℝ) * δ - t| ≤ |s - t| + δ := by
            -- If ramp δ (s - tk) ≠ ramp δ (t - tk), then tk ≤ max s t and min s t ≤ tk + δ
            by_contra hfar
            push Not at hfar
            rcases le_total (t₀ + (k : ℝ) * δ) t with hkt | htk
            · have hle1 : δ ≤ t - (t₀ + (k : ℝ) * δ) := by
                rw [abs_of_nonpos (sub_nonpos.mpr hkt)] at hfar
                linarith [abs_nonneg (s - t)]
              have hle2 : δ ≤ s - (t₀ + (k : ℝ) * δ) := by
                rw [abs_of_nonpos (sub_nonpos.mpr hkt)] at hfar
                have : t - s ≤ |s - t| := by rw [abs_sub_comm]; exact le_abs_self _
                linarith
              apply hzero
              rw [ramp_eq_self_of_ge hδ_nonneg hle2, ramp_eq_self_of_ge hδ_nonneg hle1, sub_self]
            · have hge1 : t - (t₀ + (k : ℝ) * δ) ≤ 0 := by linarith
              have hge2 : s - (t₀ + (k : ℝ) * δ) ≤ 0 := by
                rw [abs_of_nonneg (sub_nonneg.mpr htk)] at hfar
                have : s - t ≤ |s - t| := le_abs_self _
                linarith [hδ_nonneg]
              apply hzero
              rw [ramp_eq_zero_of_le hge2, ramp_eq_zero_of_le hge1, sub_self]
          have hdist_prod : dist (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) (t, y t) < η := by
            rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
            have hδ_lt : δ < η' := hm_step
            have h1 : |t₀ + (k : ℝ) * δ - t| < η := by
              have hη'1 : η' ≤ η / 4 := min_le_left _ _
              linarith
            have hgrid : eulerPoly f t₀ h y₀ N (t₀ + (k : ℝ) * δ) = eulerPts f t₀ δ y₀ k :=
              eulerPoly_at_grid f t₀ h y₀ hh0 hN k hk_le
            have hpoly_t : ‖eulerPoly f t₀ h y₀ N t - y t‖ < η' := by
              have hd : dist (seq (φ m) ⟨t, ht⟩) (yLim ⟨t, ht⟩) ≤ dist (seq (φ m)) yLim :=
                BoundedContinuousFunction.dist_coe_le_dist _
              have hd' : dist (seq (φ m) ⟨t, ht⟩) (yLim ⟨t, ht⟩) < η' := lt_of_le_of_lt hd hm_dist
              simpa [seq, y, ht, dist_eq_norm] using hd'
            have hlip_tk : ‖eulerPts f t₀ δ y₀ k - eulerPoly f t₀ h y₀ N t‖ ≤ M * |t₀ + (k : ℝ) * δ - t| := by
              rw [← hgrid]
              exact eulerPoly_lipschitz f hb hM hh0 hh_le_a hMh_le_b hf_bound hN t ht
                (t₀ + (k : ℝ) * δ) htk_I
            have h2 : ‖eulerPts f t₀ δ y₀ k - y t‖ < η := by
              have htri : ‖eulerPts f t₀ δ y₀ k - y t‖ ≤
                  ‖eulerPts f t₀ δ y₀ k - eulerPoly f t₀ h y₀ N t‖ +
                  ‖eulerPoly f t₀ h y₀ N t - y t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              have hη'1 : η' ≤ η / 4 := min_le_left _ _
              have hη'2 : η' ≤ η / (4 * (M + 1)) := min_le_right _ _
              have hM_bound : M * |t₀ + (k : ℝ) * δ - t| < M * (2 * η') :=
                mul_lt_mul_of_pos_left (by linarith) hM
              have hM_bound2 : M * (2 * η') ≤ η / 2 := by
                have : M * (2 * η') ≤ M * (2 * (η / (4 * (M + 1)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη'2 (by norm_num)) (le_of_lt hM)
                have hpos1 : 0 < M + 1 := by linarith
                rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
                have heq : M * (2 * (η / (4 * (M + 1)))) * 2 = η * (M / (M + 1)) := by
                  field_simp [ne_of_gt hpos1]; ring
                have hdiv_le : M / (M + 1) ≤ 1 :=
                  div_le_one_of_le₀ (by linarith) (le_of_lt hpos1)
                nlinarith
              linarith
            exact ⟨h1, h2⟩
          exact le_of_lt (by simpa [dist_eq_norm] using hη _ ⟨htk_R, hyk_ball⟩ _ ⟨ht_R, hyt_ball⟩ hdist_prod)
      have hsum_abs : ∑ k ∈ Finset.range N,
          |ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ))| = |s - t| := by
        rcases le_total t s with hts | hst_le
        · have hpos : ∀ k ∈ Finset.range N,
              0 ≤ ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ)) :=
            fun k _ => sub_nonneg.mpr (ramp_monotone (by linarith))
          rw [Finset.sum_congr rfl fun k hk => abs_of_nonneg (hpos k hk),
            abs_of_nonneg (sub_nonneg.mpr hts), Finset.sum_sub_distrib]
          have hs_eq : ∑ k ∈ Finset.range N, ramp δ (s - (t₀ + (k : ℝ) * δ)) = s - t₀ := by
            simpa [sub_sub] using sum_ramp_eq hδ_nonneg (sub_nonneg.mpr hs.1)
              (by rw [hNδ]; linarith [hs.2])
          have ht_eq : ∑ k ∈ Finset.range N, ramp δ (t - (t₀ + (k : ℝ) * δ)) = t - t₀ := by
            simpa [sub_sub] using sum_ramp_eq hδ_nonneg (sub_nonneg.mpr ht.1)
              (by rw [hNδ]; linarith [ht.2])
          rw [hs_eq, ht_eq]
          ring
        · have hneg : ∀ k ∈ Finset.range N,
              ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ)) ≤ 0 :=
            fun k _ => sub_nonpos.mpr (ramp_monotone (by linarith))
          rw [Finset.sum_congr rfl fun k hk => abs_of_nonpos (hneg k hk),
            Finset.sum_neg_distrib, Finset.sum_sub_distrib, abs_of_nonpos (sub_nonpos.mpr hst_le)]
          have hs_eq : ∑ k ∈ Finset.range N, ramp δ (s - (t₀ + (k : ℝ) * δ)) = s - t₀ := by
            simpa [sub_sub] using sum_ramp_eq hδ_nonneg (sub_nonneg.mpr hs.1)
              (by rw [hNδ]; linarith [hs.2])
          have ht_eq : ∑ k ∈ Finset.range N, ramp δ (t - (t₀ + (k : ℝ) * δ)) = t - t₀ := by
            simpa [sub_sub] using sum_ramp_eq hδ_nonneg (sub_nonneg.mpr ht.1)
              (by rw [hNδ]; linarith [ht.2])
          rw [hs_eq, ht_eq]
          ring
      calc ‖∑ k ∈ Finset.range N,
              (ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ))) •
                (f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) - f (t, y t))‖
          ≤ ∑ k ∈ Finset.range N,
              ‖(ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ))) •
                (f (t₀ + (k : ℝ) * δ, eulerPts f t₀ δ y₀ k) - f (t, y t))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N,
              |ramp δ (s - (t₀ + (k : ℝ) * δ)) - ramp δ (t - (t₀ + (k : ℝ) * δ))| * (ε / 2) :=
            Finset.sum_le_sum hterm_bound
        _ = (ε / 2) * |s - t| := by rw [← Finset.sum_mul, hsum_abs, mul_comm]
    have htend_s : Filter.Tendsto (fun m => eulerPoly f t₀ h y₀ (φ m + 1) s) Filter.atTop (nhds (y s)) := by
      simpa [seq, y, hs] using htend_pt ⟨s, hs⟩
    have htend_t : Filter.Tendsto (fun m => eulerPoly f t₀ h y₀ (φ m + 1) t) Filter.atTop (nhds (y t)) := by
      simpa [seq, y, ht] using htend_pt ⟨t, ht⟩
    have htend_norm : Filter.Tendsto
        (fun m => ‖eulerPoly f t₀ h y₀ (φ m + 1) s - eulerPoly f t₀ h y₀ (φ m + 1) t -
          (s - t) • f (t, y t)‖)
        Filter.atTop (nhds ‖y s - y t - (s - t) • f (t, y t)‖) :=
      ((htend_s.sub htend_t).sub tendsto_const_nhds).norm
    have hle : ‖y s - y t - (s - t) • f (t, y t)‖ ≤ (ε / 2) * |s - t| :=
      le_of_tendsto htend_norm hbound_m
    by_cases hst_eq : s = t
    · subst hst_eq; simpa using hε
    · have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst_eq)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
        Real.norm_eq_abs]
      calc |s - t|⁻¹ * ‖y s - y t - (s - t) • f (t, y t)‖
          ≤ |s - t|⁻¹ * ((ε / 2) * |s - t|) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg _))
        _ = ε / 2 := by field_simp [ne_of_gt hst_pos]
        _ < ε := half_lt_self hε
  exact ⟨y, hy_t0, hy_ball, hy_deriv⟩

end PeanoExistence
