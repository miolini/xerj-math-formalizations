module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Universal Approximation Theorem (Cybenko / Hornik)

This file formalizes the **Universal Approximation Theorem** for single-hidden-layer
feedforward neural networks
$$x \mapsto \sum_{i=1}^m \alpha_i \, \sigma(\langle w_i, x \rangle + b_i)$$
on any compact subset `K ⊆ EuclideanSpace ℝ (Fin n)`.

## Main results

- `UniversalApproximation.IsSigmoidal`: `σ : ℝ → ℝ` tends to `0` at `-∞` and `1` at `+∞`.
- `UniversalApproximation.approx_1d_of_sigmoidal`: any continuous function on `[c, d]`
  is uniformly approximated by finite linear combinations of `t ↦ σ (w_i * t + b_i)`.
- `UniversalApproximation.universal_approximation_sigmoidal`: for any continuous
  sigmoidal activation `σ`, any compact `K ⊆ EuclideanSpace ℝ (Fin n)`, any continuous
  `f : C(K, ℝ)`, and any `ε > 0`, there exists a single-hidden-layer neural network
  `g(x) = ∑ i : Fin m, α i * σ (⟪w i, x⟫_ℝ + b i)` with `∀ x ∈ K, |f x - g x| < ε`.
- `UniversalApproximation.universal_approximation_hypercube`: specialization to `[0, 1]^n`.
- `UniversalApproximation.universal_approximation_relu`: specialization to ReLU
  `t ↦ max 0 t`, deduced via `t ↦ max 0 t - max 0 (t - 1)`.
-/

public section

namespace UniversalApproximation

open Filter Topology
open scoped RealInnerProductSpace

/-- A function `σ : ℝ → ℝ` is **sigmoidal** if `σ(t) → 0` as `t → -∞` and `σ(t) → 1` as `t → +∞`. -/
def IsSigmoidal (σ : ℝ → ℝ) : Prop :=
  Tendsto σ atBot (nhds 0) ∧ Tendsto σ atTop (nhds 1)

/-- Single-hidden-layer neural network evaluation with `m` hidden units,
output weights `α`, input weights `w`, and biases `b`. -/
noncomputable def evalNet {n m : ℕ} (σ : ℝ → ℝ) (α : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, α i * σ (⟪w i, x⟫ + b i)

/-- Every continuous sigmoidal function is globally bounded on `ℝ`. -/
lemma sigmoidal_bounded {σ : ℝ → ℝ} (hcont : Continuous σ) (hsig : IsSigmoidal σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, |σ t| ≤ B := by
  have h1 : ∀ᶠ t in atBot, dist (σ t) 0 < 1 := hsig.1 (Metric.ball_mem_nhds 0 one_pos)
  rw [eventually_atBot] at h1
  obtain ⟨L₁, hL₁⟩ := h1
  have h2 : ∀ᶠ t in atTop, dist (σ t) 1 < 1 := hsig.2 (Metric.ball_mem_nhds 1 one_pos)
  rw [eventually_atTop] at h2
  obtain ⟨L₂, hL₂⟩ := h2
  have hcomp : IsCompact (Set.Icc (min L₁ L₂) (max L₁ L₂)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max (max M 2) 1, by positivity, fun t => ?_⟩
  by_cases ht1 : t ≤ L₁
  · have h1 := hL₁ t ht1
    rw [Real.dist_eq, sub_zero] at h1
    exact le_trans h1.le (le_trans (by norm_num) (le_trans (le_max_right M 2) (le_max_left _ 1)))
  · by_cases ht2 : L₂ ≤ t
    · have h2 := hL₂ t ht2
      rw [Real.dist_eq] at h2
      have htri : |σ t| ≤ |σ t - 1| + 1 := by
        calc |σ t| = |(σ t - 1) + 1| := by ring_nf
          _ ≤ |σ t - 1| + |1| := abs_add_le _ _
          _ = |σ t - 1| + 1 := by norm_num
      exact le_trans (by linarith) (le_trans (le_max_right M 2) (le_max_left _ 1))
    · push Not at ht1 ht2
      have ht_mem : t ∈ Set.Icc (min L₁ L₂) (max L₁ L₂) :=
        ⟨le_trans (min_le_left _ _) ht1.le, le_trans ht2.le (le_max_right _ _)⟩
      have hMt := hM t ht_mem
      rw [Real.norm_eq_abs] at hMt
      exact le_trans hMt (le_trans (le_max_left M 2) (le_max_left _ 1))

/-- **1D Sigmoidal Approximation Lemma**: any continuous function `h : ℝ → ℝ` on `[c, d]`
(`c ≤ d`) can be uniformly approximated within `ε > 0` by a finite linear combination
`∑ i : Fin m, α i * σ (w i * t + b i)`. -/
theorem approx_1d_of_sigmoidal {σ : ℝ → ℝ} (hcont : Continuous σ) (hsig : IsSigmoidal σ)
    {c d : ℝ} (hcd : c ≤ d) {h : ℝ → ℝ} (hh : Continuous h) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (α w b : Fin m → ℝ), ∀ t ∈ Set.Icc c d,
      |h t - ∑ i : Fin m, α i * σ (w i * t + b i)| < ε := by
  obtain ⟨B, hBpos, hB⟩ := sigmoidal_bounded hcont hsig
  rcases eq_or_lt_of_le hcd with hcd_eq | hlt
  · subst hcd_eq
    set η : ℝ := ε / (2 * (|h c| + 1))
    have hη : 0 < η := by positivity
    have htop : ∀ᶠ t in atTop, dist (σ t) 1 < η := hsig.2 (Metric.ball_mem_nhds 1 hη)
    rw [eventually_atTop] at htop
    obtain ⟨M₀, hM₀⟩ := htop
    refine ⟨1, fun _ => h c, fun _ => 0, fun _ => M₀, fun t ht => ?_⟩
    have htc : t = c := le_antisymm ht.2 ht.1
    subst htc
    simp only [Fin.sum_univ_one, zero_mul, zero_add]
    have h1 := hM₀ M₀ le_rfl
    rw [Real.dist_eq] at h1
    calc |h t - h t * σ M₀| = |h t| * |1 - σ M₀| := by rw [← abs_mul]; congr 1; ring
      _ = |h t| * |σ M₀ - 1| := by rw [abs_sub_comm]
      _ ≤ |h t| * η := mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
      _ < (|h t| + 1) * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
      _ = ε / 2 := by simp only [η]; field_simp
      _ < ε := half_lt_self hε
  · have hunif : UniformContinuousOn h (Set.Icc c d) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hh.continuousOn
    set ε₁ : ℝ := ε / (6 * (B + 1))
    have hε₁ : 0 < ε₁ := by positivity
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hunif ε₁ hε₁
    obtain ⟨N, hN⟩ := exists_nat_gt ((d - c) / δ₀)
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · have : (d - c) / δ₀ < 0 := by simpa using hN
        linarith [div_pos (sub_pos.mpr hlt) hδ₀pos]
      · exact hpos
    set δ : ℝ := (d - c) / N
    have hδpos : 0 < δ := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hNpos)
    have hδ_lt : δ < δ₀ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
      have h1 := (div_lt_iff₀ hδ₀pos).mp hN
      linarith
    let pt : ℕ → ℝ := fun k => c + k * δ
    have hpt_mem : ∀ k ≤ N, pt k ∈ Set.Icc c d := by
      intro k hk
      refine ⟨?_, ?_⟩
      · simp only [pt]
        have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδpos.le
        linarith
      · simp only [pt, δ]
        have hk' : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
        have : (k : ℝ) * ((d - c) / N) ≤ N * ((d - c) / N) :=
          mul_le_mul_of_nonneg_right hk' (div_nonneg (sub_nonneg.mpr hlt.le) (Nat.cast_nonneg _))
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNpos.ne')] at this
        linarith
    have hpt_osc : ∀ k < N, |h (pt (k + 1)) - h (pt k)| < ε₁ := by
      intro k hk
      apply hδ₀ (pt (k + 1)) (hpt_mem (k + 1) hk) (pt k) (hpt_mem k hk.le)
      rw [Real.dist_eq]
      have hdiff : pt (k + 1) - pt k = δ := by simp [pt]; ring
      rw [hdiff, abs_of_pos hδpos]
      exact hδ_lt
    let S_coeff : ℝ := |h c| + ∑ k : Fin N, |h (pt (k.1 + 1)) - h (pt k.1)|
    set η : ℝ := ε / (6 * (S_coeff + 1))
    have hSnn : 0 ≤ S_coeff := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hη : 0 < η := by positivity
    have hbot : ∀ᶠ t in atBot, dist (σ t) 0 < η := hsig.1 (Metric.ball_mem_nhds 0 hη)
    rw [eventually_atBot] at hbot
    obtain ⟨L₁, hL₁⟩ := hbot
    have htop : ∀ᶠ t in atTop, dist (σ t) 1 < η := hsig.2 (Metric.ball_mem_nhds 1 hη)
    rw [eventually_atTop] at htop
    obtain ⟨L₂, hL₂⟩ := htop
    set d_min : ℝ := min 1 δ
    have hdmin_pos : 0 < d_min := lt_min one_pos hδpos
    set M : ℝ := max ((max (-L₁) L₂ + 1) / d_min) 1
    have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hM_top : ∀ u ≥ M * d_min, |σ u - 1| < η := by
      intro u hu
      have h1 : L₂ ≤ u := by
        have hM1 : (max (-L₁) L₂ + 1) / d_min ≤ M := le_max_left _ _
        have h2 := mul_le_mul_of_nonneg_right hM1 hdmin_pos.le
        rw [div_mul_cancel₀ _ hdmin_pos.ne'] at h2
        linarith [le_max_right (-L₁) L₂]
      simpa [Real.dist_eq] using hL₂ u h1
    have hM_bot : ∀ u ≤ -M * δ, |σ u| < η := by
      intro u hu
      have h1 : u ≤ L₁ := by
        have hM1 : (max (-L₁) L₂ + 1) / d_min ≤ M := le_max_left _ _
        have h2 := mul_le_mul_of_nonneg_right hM1 hdmin_pos.le
        rw [div_mul_cancel₀ _ hdmin_pos.ne'] at h2
        have h3 : M * d_min ≤ M * δ := mul_le_mul_of_nonneg_left (min_le_right _ _) hMpos.le
        linarith [le_max_left (-L₁) L₂]
      simpa [Real.dist_eq, sub_zero] using hL₁ u h1
    -- Construct the `N + 1` units: unit `0` for `h c`, units `k.succ` for `k : Fin N`
    let α : Fin (N + 1) → ℝ := Fin.cons (h c) (fun k : Fin N => h (pt (k.1 + 1)) - h (pt k.1))
    let w : Fin (N + 1) → ℝ := fun _ => M
    let b : Fin (N + 1) → ℝ := Fin.cons (-M * (c - 1)) (fun k : Fin N => -M * pt k.1)
    refine ⟨N + 1, α, w, b, fun t ht => ?_⟩
    -- Find `j : Fin N` such that `pt j ≤ t ≤ pt (j + 1)`
    have hptN : pt N = d := by
      simp only [pt, δ]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNpos.ne')]
      ring
    have hex_j : ∃ j : Fin N, pt j.1 ≤ t ∧ t ≤ pt (j.1 + 1) := by
      by_cases htd : t = d
      · refine ⟨⟨N - 1, Nat.sub_lt hNpos one_pos⟩, ?_, ?_⟩
        · rw [htd, ← hptN]
          simp only [pt]
          have : (↑(N - 1) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
          nlinarith [hδpos.le]
        · rw [htd, ← hptN, show N - 1 + 1 = N by omega]
      · have ht_lt_d : t < d := lt_of_le_of_ne ht.2 htd
        have hidx_lt : (t - c) / δ < N := by
          rw [div_lt_iff₀ hδpos]
          have : (N : ℝ) * δ = d - c := by
            simp only [δ]
            exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNpos.ne')
          linarith
        have hidx_nn : 0 ≤ (t - c) / δ := div_nonneg (sub_nonneg.mpr ht.1) hδpos.le
        set j_nat : ℕ := Nat.floor ((t - c) / δ)
        have hj_lt : j_nat < N := by
          rw [← Nat.cast_lt (α := ℝ)]
          exact lt_of_le_of_lt (Nat.floor_le hidx_nn) hidx_lt
        refine ⟨⟨j_nat, hj_lt⟩, ?_, ?_⟩
        · simp only [pt]
          have := mul_le_mul_of_nonneg_right (Nat.floor_le hidx_nn) hδpos.le
          rw [div_mul_cancel₀ _ hδpos.ne'] at this
          linarith
        · simp only [pt]
          have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t - c) / δ)) hδpos
          rw [div_mul_cancel₀ _ hδpos.ne'] at this
          push_cast; linarith
    obtain ⟨j, hj1, hj2⟩ := hex_j
    -- Rewrite the sum using `Fin.sum_univ_succ`
    have hsum_eq : (∑ i : Fin (N + 1), α i * σ (w i * t + b i)) =
        h c * σ (M * (t - (c - 1))) +
          ∑ k : Fin N, (h (pt (k.1 + 1)) - h (pt k.1)) * σ (M * (t - pt k.1)) := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [α, w, b, Fin.cons_zero]
        congr 2; ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [α, w, b, Fin.cons_succ]
        congr 2; ring
    rw [hsum_eq]
    -- Telescope `h c + ∑ k < j, (h (pt (k + 1)) - h (pt k)) = h (pt j)`
    have htele : h c + ∑ k : Fin N, (if k.1 < j.1 then h (pt (k.1 + 1)) - h (pt k.1) else 0) =
        h (pt j.1) := by
      have hsub : ∀ m ≤ N, h c + ∑ k ∈ Finset.range m, (h (pt (k + 1)) - h (pt k)) = h (pt m) := by
        intro m _
        induction m with
        | zero => simp [pt]
        | succ m ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ih (Nat.le_of_succ_le (by assumption))]
          ring
      have hfin : (∑ k : Fin N, if k.1 < j.1 then h (pt (k.1 + 1)) - h (pt k.1) else 0) =
          ∑ k ∈ Finset.range j.1, (h (pt (k + 1)) - h (pt k)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
          exact hk
        · intro k₁ _ k₂ _ heq; exact Fin.ext heq
        · intro k hk
          simp only [Finset.mem_range] at hk
          exact ⟨⟨k, lt_trans hk j.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk, rfl⟩
        · intro k _; rfl
      rw [hfin]
      exact hsub j.1 j.2.le
    -- Decompose `h t - sum` into telescope error + boundary term + sum of tail terms
    have h_osc_t : |h t - h (pt j.1)| < ε₁ := by
      apply hδ₀ t ht (pt j.1) (hpt_mem j.1 j.2.le)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj1)]
      have hdiff : pt (j.1 + 1) - pt j.1 = δ := by simp [pt]; ring
      linarith
    have h0_err : |h c * (σ (M * (t - (c - 1))) - 1)| ≤ |h c| * η := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (hM_top _ ?_).le (abs_nonneg _)
      have h1 : 1 ≤ t - (c - 1) := by linarith [ht.1]
      have h2 : d_min ≤ 1 := min_le_left _ _
      nlinarith [hMpos.le]
    have hterm_err : ∀ k : Fin N,
        |(if k.1 < j.1 then h (pt (k.1 + 1)) - h (pt k.1) else 0) -
          (h (pt (k.1 + 1)) - h (pt k.1)) * σ (M * (t - pt k.1))| ≤
          |h (pt (k.1 + 1)) - h (pt k.1)| * η +
            if k.1 = j.1 ∨ k.1 = j.1 + 1 then ε₁ * B else 0 := by
      intro k
      by_cases hkj : k.1 < j.1
      · have hne : ¬(k.1 = j.1 ∨ k.1 = j.1 + 1) := by omega
        simp only [hkj, ↓reduceIte, hne]
        rw [show (h (pt (k.1 + 1)) - h (pt k.1)) -
            (h (pt (k.1 + 1)) - h (pt k.1)) * σ (M * (t - pt k.1)) =
            (h (pt (k.1 + 1)) - h (pt k.1)) * (1 - σ (M * (t - pt k.1))) by ring]
        rw [abs_mul, abs_sub_comm 1, add_zero]
        refine mul_le_mul_of_nonneg_left (hM_top _ ?_).le (abs_nonneg _)
        have hk1 : (k.1 + 1 : ℕ) ≤ j.1 := hkj
        have htk : δ ≤ t - pt k.1 := by
          have : pt (k.1 + 1) ≤ pt j.1 := by
            simp only [pt]
            have : ((k.1 + 1 : ℕ) : ℝ) ≤ j.1 := Nat.cast_le.mpr hk1
            nlinarith [hδpos.le]
          have : pt (k.1 + 1) - pt k.1 = δ := by simp [pt]; ring
          linarith
        have h2 : d_min ≤ δ := min_le_right _ _
        nlinarith [hMpos.le]
      · by_cases hnear : k.1 = j.1 ∨ k.1 = j.1 + 1
        · simp only [hkj, ↓reduceIte, hnear, zero_sub, abs_neg]
          rw [abs_mul]
          have hosc := hpt_osc k.1 k.2
          have hB_k := hB (M * (t - pt k.1))
          have h1 : |h (pt (k.1 + 1)) - h (pt k.1)| * |σ (M * (t - pt k.1))| ≤ ε₁ * B :=
            mul_le_mul hosc.le hB_k (abs_nonneg _) hε₁.le
          have h2 : 0 ≤ |h (pt (k.1 + 1)) - h (pt k.1)| * η :=
            mul_nonneg (abs_nonneg _) hη.le
          linarith
        · simp only [hkj, ↓reduceIte, hnear, zero_sub, abs_neg, add_zero]
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left (hM_bot _ ?_).le (abs_nonneg _)
          have hk2 : j.1 + 2 ≤ k.1 := by omega
          have htk : t - pt k.1 ≤ -δ := by
            have : pt (j.1 + 2) ≤ pt k.1 := by
              simp only [pt]
              have : ((j.1 + 2 : ℕ) : ℝ) ≤ k.1 := Nat.cast_le.mpr hk2
              nlinarith [hδpos.le]
            have : pt (j.1 + 2) - pt (j.1 + 1) = δ := by simp [pt]; ring
            linarith
          nlinarith [hMpos.le]
    have hsum_err : ∑ k : Fin N,
        |(if k.1 < j.1 then h (pt (k.1 + 1)) - h (pt k.1) else 0) -
          (h (pt (k.1 + 1)) - h (pt k.1)) * σ (M * (t - pt k.1))| ≤
        (∑ k : Fin N, |h (pt (k.1 + 1)) - h (pt k.1)|) * η + 2 * (ε₁ * B) := by
      calc ∑ k : Fin N, _ ≤ ∑ k : Fin N, (|h (pt (k.1 + 1)) - h (pt k.1)| * η +
            if k.1 = j.1 ∨ k.1 = j.1 + 1 then ε₁ * B else 0) :=
          Finset.sum_le_sum fun k _ => hterm_err k
        _ = (∑ k : Fin N, |h (pt (k.1 + 1)) - h (pt k.1)|) * η +
            ∑ k : Fin N, (if k.1 = j.1 ∨ k.1 = j.1 + 1 then ε₁ * B else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ _ := by
          refine add_le_add (le_refl _) ?_
          have hcard : (Finset.univ.filter fun k : Fin N => k.1 = j.1 ∨ k.1 = j.1 + 1).card ≤ 2 := by
            have hsub : (Finset.univ.filter fun k : Fin N => k.1 = j.1 ∨ k.1 = j.1 + 1).image Fin.val ⊆
                {j.1, j.1 + 1} := by
              intro m hm
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
              obtain ⟨k, hk, rfl⟩ := hm
              simp [hk]
            calc _ = ((Finset.univ.filter fun k : Fin N => k.1 = j.1 ∨ k.1 = j.1 + 1).image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ ({j.1, j.1 + 1} : Finset ℕ).card := Finset.card_le_card hsub
              _ ≤ 2 := Finset.card_le_two
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hε₁.le hBpos.le)
    have hdecomp : h t - (h c * σ (M * (t - (c - 1))) +
          ∑ k : Fin N, (h (pt (k.1 + 1)) - h (pt k.1)) * σ (M * (t - pt k.1))) =
        (h t - h (pt j.1)) - h c * (σ (M * (t - (c - 1))) - 1) +
          ∑ k : Fin N, ((if k.1 < j.1 then h (pt (k.1 + 1)) - h (pt k.1) else 0) -
            (h (pt (k.1 + 1)) - h (pt k.1)) * σ (M * (t - pt k.1))) := by
      rw [← htele, Finset.sum_sub_distrib]
      ring
    rw [hdecomp]
    calc |(h t - h (pt j.1)) - h c * (σ (M * (t - (c - 1))) - 1) + _|
        ≤ |(h t - h (pt j.1)) - h c * (σ (M * (t - (c - 1))) - 1)| +
          |∑ k : Fin N, ((if k.1 < j.1 then h (pt (k.1 + 1)) - h (pt k.1) else 0) -
            (h (pt (k.1 + 1)) - h (pt k.1)) * σ (M * (t - pt k.1)))| := abs_add_le _ _
      _ ≤ (|h t - h (pt j.1)| + |h c * (σ (M * (t - (c - 1))) - 1)|) +
          ∑ k : Fin N, |(if k.1 < j.1 then h (pt (k.1 + 1)) - h (pt k.1) else 0) -
            (h (pt (k.1 + 1)) - h (pt k.1)) * σ (M * (t - pt k.1))| :=
          add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (ε₁ + |h c| * η) + ((∑ k : Fin N, |h (pt (k.1 + 1)) - h (pt k.1)|) * η + 2 * (ε₁ * B)) := by
          linarith [h_osc_t, h0_err, hsum_err]
      _ = ε₁ * (1 + 2 * B) + S_coeff * η := by simp only [S_coeff]; ring
      _ < ε₁ * (2 * (B + 1)) + (S_coeff + 1) * η := by
          have h1 : ε₁ * (1 + 2 * B) < ε₁ * (2 * (B + 1)) :=
            mul_lt_mul_of_pos_left (by linarith) hε₁
          have h2 : S_coeff * η < (S_coeff + 1) * η :=
            mul_lt_mul_of_pos_right (lt_add_one _) hη
          linarith
      _ = ε / 3 + ε / 6 := by
          simp only [ε₁, η]
          have hBne : B + 1 ≠ 0 := by linarith
          have hSne : S_coeff + 1 ≠ 0 := by linarith
          field_simp; ring
      _ < ε := by linarith

section MultiDim

variable {n : ℕ}

private noncomputable def cosMap (K : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)) :
    C(K, ℝ) where
  toFun x := Real.cos ⟪w, x.1⟫
  continuous_toFun := Real.continuous_cos.comp (continuous_const.inner continuous_subtypeVal)

private noncomputable def sinMap (K : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)) :
    C(K, ℝ) where
  toFun x := Real.sin ⟪w, x.1⟫
  continuous_toFun := Real.continuous_sin.comp (continuous_const.inner continuous_subtypeVal)

private def trigGen (K : Set (EuclideanSpace ℝ (Fin n))) : Set C(K, ℝ) :=
  {f | ∃ w, f = cosMap K w ∨ f = sinMap K w}

private lemma one_mem_trigSpan (K : Set (EuclideanSpace ℝ (Fin n))) :
    (1 : C(K, ℝ)) ∈ Submodule.span ℝ (trigGen K) := by
  have h1 : (1 : C(K, ℝ)) = cosMap K 0 := by
    ext x; simp [cosMap]
  rw [h1]
  exact Submodule.subset_span ⟨0, Or.inl rfl⟩

private lemma mul_mem_trigSpan (K : Set (EuclideanSpace ℝ (Fin n)))
    {f g : C(K, ℝ)} (hf : f ∈ Submodule.span ℝ (trigGen K))
    (hg : g ∈ Submodule.span ℝ (trigGen K)) :
    f * g ∈ Submodule.span ℝ (trigGen K) := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    induction hg using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w₁, rfl | rfl⟩ := hu <;> obtain ⟨w₂, rfl | rfl⟩ := hv
      · have hmul : cosMap K w₁ * cosMap K w₂ =
            (1 / 2 : ℝ) • cosMap K (w₁ + w₂) + (1 / 2 : ℝ) • cosMap K (w₁ - w₂) := by
          ext x
          simp only [FunLike.coe_mul, Pi.mul_apply, FunLike.coe_add, Pi.add_apply,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, cosMap, ContinuousMap.coe_mk,
            inner_add_left, inner_sub_left]
          linarith [Real.cos_add ⟪w₁, x.1⟫ ⟪w₂, x.1⟫, Real.cos_sub ⟪w₁, x.1⟫ ⟪w₂, x.1⟫]
        rw [hmul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w₁ + w₂, Or.inl rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w₁ - w₂, Or.inl rfl⟩))
      · have hmul : cosMap K w₁ * sinMap K w₂ =
            (1 / 2 : ℝ) • sinMap K (w₁ + w₂) - (1 / 2 : ℝ) • sinMap K (w₁ - w₂) := by
          ext x
          simp only [FunLike.coe_mul, Pi.mul_apply, FunLike.coe_sub, Pi.sub_apply,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, cosMap, sinMap,
            ContinuousMap.coe_mk, inner_add_left, inner_sub_left]
          linarith [Real.sin_add ⟪w₁, x.1⟫ ⟪w₂, x.1⟫, Real.sin_sub ⟪w₁, x.1⟫ ⟪w₂, x.1⟫]
        rw [hmul]
        exact Submodule.sub_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w₁ + w₂, Or.inr rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w₁ - w₂, Or.inr rfl⟩))
      · have hmul : sinMap K w₁ * cosMap K w₂ =
            (1 / 2 : ℝ) • sinMap K (w₁ + w₂) + (1 / 2 : ℝ) • sinMap K (w₁ - w₂) := by
          ext x
          simp only [FunLike.coe_mul, Pi.mul_apply, FunLike.coe_add, Pi.add_apply,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sinMap, cosMap,
            ContinuousMap.coe_mk, inner_add_left, inner_sub_left]
          linarith [Real.sin_add ⟪w₁, x.1⟫ ⟪w₂, x.1⟫, Real.sin_sub ⟪w₁, x.1⟫ ⟪w₂, x.1⟫]
        rw [hmul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w₁ + w₂, Or.inr rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w₁ - w₂, Or.inr rfl⟩))
      · have hmul : sinMap K w₁ * sinMap K w₂ =
            (1 / 2 : ℝ) • cosMap K (w₁ - w₂) - (1 / 2 : ℝ) • cosMap K (w₁ + w₂) := by
          ext x
          simp only [FunLike.coe_mul, Pi.mul_apply, FunLike.coe_sub, Pi.sub_apply,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sinMap, cosMap,
            ContinuousMap.coe_mk, inner_add_left, inner_sub_left]
          linarith [Real.cos_add ⟪w₁, x.1⟫ ⟪w₂, x.1⟫, Real.cos_sub ⟪w₁, x.1⟫ ⟪w₂, x.1⟫]
        rw [hmul]
        exact Submodule.sub_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w₁ - w₂, Or.inl rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w₁ + w₂, Or.inl rfl⟩))
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
    | smul a _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ih
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
  | smul a _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ih

private def trigSubalgebra (K : Set (EuclideanSpace ℝ (Fin n))) : Subalgebra ℝ C(K, ℝ) where
  carrier := Submodule.span ℝ (trigGen K)
  one_mem' := one_mem_trigSpan K
  mul_mem' := mul_mem_trigSpan K
  zero_mem' := (Submodule.span ℝ (trigGen K)).zero_mem
  add_mem' := (Submodule.span ℝ (trigGen K)).add_mem
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (one_mem_trigSpan K)

private lemma trigSubalgebra_separatesPoints (K : Set (EuclideanSpace ℝ (Fin n))) :
    (trigSubalgebra K).SeparatesPoints := by
  intro x y hxy
  have hdiff : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)
  have hnorm : 0 < ‖x.1 - y.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff)
  set s : ℝ := Real.pi / (2 * ‖x.1 - y.1‖ ^ 2)
  set w : EuclideanSpace ℝ (Fin n) := s • (x.1 - y.1)
  have hw_diff : ⟪w, x.1⟫ - ⟪w, y.1⟫ = Real.pi / 2 := by
    rw [← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [s]
    field_simp
  by_cases hcos : cosMap K w x = cosMap K w y
  · refine ⟨sinMap K w, ⟨sinMap K w, Submodule.subset_span ⟨w, Or.inr rfl⟩, rfl⟩, ?_⟩
    intro hsin
    have hcos_eq : Real.cos ⟪w, x.1⟫ = Real.cos ⟪w, y.1⟫ := hcos
    have hsin_eq : Real.sin ⟪w, x.1⟫ = Real.sin ⟪w, y.1⟫ := hsin
    have h1 : Real.cos (⟪w, x.1⟫ - ⟪w, y.1⟫) = 1 := by
      rw [Real.cos_sub, hcos_eq, hsin_eq, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    rw [hw_diff, Real.cos_pi_div_two] at h1
    norm_num at h1
  · exact ⟨cosMap K w, ⟨cosMap K w, Submodule.subset_span ⟨w, Or.inl rfl⟩, rfl⟩, hcos⟩

/-- **Universal Approximation Theorem (Sigmoidal Activation)**:
For any continuous sigmoidal activation `σ : ℝ → ℝ`, any compact `K ⊆ EuclideanSpace ℝ (Fin n)`,
any continuous function `f : C(K, ℝ)`, and any `ε > 0`, there exists a single-hidden-layer
neural network `g(x) = ∑ i : Fin m, α i * σ (⟪w i, x⟫_ℝ + b i)` such that
`∀ x ∈ K, |f x - g x| < ε`. -/
theorem universal_approximation_sigmoidal {σ : ℝ → ℝ} (hcont : Continuous σ)
    (hsig : IsSigmoidal σ) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (f : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (α : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ),
      ∀ x (hx : x ∈ K), |f ⟨x, hx⟩ - evalNet σ α w b x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (trigSubalgebra K) (trigSubalgebra_separatesPoints K)
  have hf_mem : f ∈ (trigSubalgebra K).topologicalClosure := by rw [hdense]; trivial
  obtain ⟨g, hg_mem, hg_dist⟩ :=
    Metric.mem_closure_iff.mp hf_mem (ε / 2) (half_pos hε)
  -- `g ∈ trigSubalgebra K` is a finite linear combination of `cosMap K w_j` and `sinMap K w_j`
  have hg_approx : ∀ (u : C(K, ℝ)), u ∈ Submodule.span ℝ (trigGen K) →
      ∀ δ > 0, ∃ (m : ℕ) (α : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ),
        ∀ x (hx : x ∈ K), |u ⟨x, hx⟩ - evalNet σ α w b x| < δ := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      intro δ hδ
      obtain ⟨w₀, rfl | rfl⟩ := hv
      · by_cases hKe : K.Nonempty
        · have hcont_inner : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => ⟪w₀, x⟫) K :=
            (continuous_const.inner continuous_id).continuousOn
          obtain ⟨x_min, hx_min, hmin⟩ := hK.exists_isMinOn hKe hcont_inner
          obtain ⟨x_max, hx_max, hmax⟩ := hK.exists_isMaxOn hKe hcont_inner
          have hcd : ⟪w₀, x_min⟫ ≤ ⟪w₀, x_max⟫ := hmin hx_max
          obtain ⟨m, α, w1, b1, h1d⟩ :=
            approx_1d_of_sigmoidal hcont hsig hcd Real.continuous_cos hδ
          refine ⟨m, α, fun i => w1 i • w₀, b1, fun x hx => ?_⟩
          simpa [evalNet, cosMap, real_inner_smul_left] using
            h1d ⟪w₀, x⟫ ⟨hmin hx, hmax hx⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hKe
          refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun x hx => ?_⟩
          simp [hKe] at hx
      · by_cases hKe : K.Nonempty
        · have hcont_inner : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => ⟪w₀, x⟫) K :=
            (continuous_const.inner continuous_id).continuousOn
          obtain ⟨x_min, hx_min, hmin⟩ := hK.exists_isMinOn hKe hcont_inner
          obtain ⟨x_max, hx_max, hmax⟩ := hK.exists_isMaxOn hKe hcont_inner
          have hcd : ⟪w₀, x_min⟫ ≤ ⟪w₀, x_max⟫ := hmin hx_max
          obtain ⟨m, α, w1, b1, h1d⟩ :=
            approx_1d_of_sigmoidal hcont hsig hcd Real.continuous_sin hδ
          refine ⟨m, α, fun i => w1 i • w₀, b1, fun x hx => ?_⟩
          simpa [evalNet, sinMap, real_inner_smul_left] using
            h1d ⟪w₀, x⟫ ⟨hmin hx, hmax hx⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hKe
          refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun x hx => ?_⟩
          simp [hKe] at hx
    | zero =>
      intro δ hδ
      exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun x hx => by simpa [evalNet] using hδ⟩
    | add u₁ u₂ _ _ ih1 ih2 =>
      intro δ hδ
      obtain ⟨m₁, α₁, w₁, b₁, h₁⟩ := ih1 (δ / 2) (half_pos hδ)
      obtain ⟨m₂, α₂, w₂, b₂, h₂⟩ := ih2 (δ / 2) (half_pos hδ)
      refine ⟨m₁ + m₂, Fin.append α₁ α₂, Fin.append w₁ w₂, Fin.append b₁ b₂, fun x hx => ?_⟩
      have heval : evalNet σ (Fin.append α₁ α₂) (Fin.append w₁ w₂) (Fin.append b₁ b₂) x =
          evalNet σ α₁ w₁ b₁ x + evalNet σ α₂ w₂ b₂ x := by
        simp only [evalNet, Fin.sum_univ_add]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp
      rw [add_apply, heval]
      calc |u₁ ⟨x, hx⟩ + u₂ ⟨x, hx⟩ - (evalNet σ α₁ w₁ b₁ x + evalNet σ α₂ w₂ b₂ x)|
          = |(u₁ ⟨x, hx⟩ - evalNet σ α₁ w₁ b₁ x) + (u₂ ⟨x, hx⟩ - evalNet σ α₂ w₂ b₂ x)| := by
            congr 1; ring
        _ ≤ |u₁ ⟨x, hx⟩ - evalNet σ α₁ w₁ b₁ x| + |u₂ ⟨x, hx⟩ - evalNet σ α₂ w₂ b₂ x| :=
            abs_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add (h₁ x hx) (h₂ x hx)
        _ = δ := add_halves δ
    | smul a u _ ih =>
      intro δ hδ
      by_cases ha : a = 0
      · subst ha
        exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun x hx => by simpa [evalNet] using hδ⟩
      · have hδa : 0 < δ / |a| := div_pos hδ (abs_pos.mpr ha)
        obtain ⟨m, α, w, b, hm⟩ := ih (δ / |a|) hδa
        refine ⟨m, fun i => a * α i, w, b, fun x hx => ?_⟩
        have heval : evalNet σ (fun i => a * α i) w b x = a * evalNet σ α w b x := by
          simp only [evalNet, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [smul_apply, smul_eq_mul, heval, ← mul_sub, abs_mul]
        calc |a| * |u ⟨x, hx⟩ - evalNet σ α w b x| < |a| * (δ / |a|) :=
            mul_lt_mul_of_pos_left (hm x hx) (abs_pos.mpr ha)
          _ = δ := mul_div_cancel₀ _ (abs_ne_zero.mpr ha)
  obtain ⟨m, α, w, b, hnet⟩ := hg_approx g hg_mem (ε / 2) (half_pos hε)
  refine ⟨m, α, w, b, fun x hx => ?_⟩
  have hfg : |f ⟨x, hx⟩ - g ⟨x, hx⟩| < ε / 2 := by
    have h1 := ContinuousMap.norm_coe_le_norm (f - g) ⟨x, hx⟩
    have h2 : ‖f - g‖ < ε / 2 := by rwa [dist_eq_norm] at hg_dist
    simpa [Real.norm_eq_abs] using lt_of_le_of_lt h1 h2
  calc |f ⟨x, hx⟩ - evalNet σ α w b x|
      = |(f ⟨x, hx⟩ - g ⟨x, hx⟩) + (g ⟨x, hx⟩ - evalNet σ α w b x)| := by congr 1; ring
    _ ≤ |f ⟨x, hx⟩ - g ⟨x, hx⟩| + |g ⟨x, hx⟩ - evalNet σ α w b x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfg (hnet x hx)
    _ = ε := add_halves ε

/-- **Universal Approximation Theorem on the unit hypercube `[0, 1]^n`**. -/
theorem universal_approximation_hypercube {σ : ℝ → ℝ} (hcont : Continuous σ)
    (hsig : IsSigmoidal σ)
    (f : C({x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (α : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ),
      ∀ x (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1), |f ⟨x, hx⟩ - evalNet σ α w b x| < ε := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  have hK : IsCompact K := by
    have heq : K = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm ''
        (Set.pi Set.univ fun _ => Set.Icc 0 1) := by
      ext x
      simp only [K, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
      constructor
      · intro hx; exact ⟨PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ) x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    rw [heq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous
  exact universal_approximation_sigmoidal hcont hsig hK f hε

/-- **Universal Approximation Theorem for ReLU** (`t ↦ max 0 t`):
any continuous function on a compact `K ⊆ EuclideanSpace ℝ (Fin n)` is uniformly approximated
by a single-hidden-layer ReLU neural network. -/
theorem universal_approximation_relu {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (f : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (α : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ),
      ∀ x (hx : x ∈ K), |f ⟨x, hx⟩ - evalNet (fun t => max 0 t) α w b x| < ε := by
  let σ_ramp : ℝ → ℝ := fun t => max 0 t - max 0 (t - 1)
  have hcont : Continuous σ_ramp :=
    (continuous_const.max continuous_id).sub
      (continuous_const.max (continuous_id.sub continuous_const))
  have hsig : IsSigmoidal σ_ramp := by
    refine ⟨?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot 0] with t ht
      simp [σ_ramp, max_eq_left ht, max_eq_left (by linarith : t - 1 ≤ 0)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      simp only [σ_ramp, max_eq_right (by linarith : (0 : ℝ) ≤ t),
        max_eq_right (by linarith : (0 : ℝ) ≤ t - 1)]
      ring
  obtain ⟨m, α, w, b, hnet⟩ := universal_approximation_sigmoidal hcont hsig hK f hε
  refine ⟨m + m, Fin.append α (fun i => -α i), Fin.append w w,
    Fin.append b (fun i => b i - 1), fun x hx => ?_⟩
  have heval : evalNet (fun t => max 0 t) (Fin.append α (fun i => -α i))
      (Fin.append w w) (Fin.append b (fun i => b i - 1)) x = evalNet σ_ramp α w b x := by
    simp only [evalNet, Fin.sum_univ_add, Fin.append_left, Fin.append_right, σ_ramp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_sub_assoc]
    ring
  rw [heval]
  exact hnet x hx

end MultiDim

end UniversalApproximation

end