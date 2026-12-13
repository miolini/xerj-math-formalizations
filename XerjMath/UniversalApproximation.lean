module

public import Mathlib

/-!
# Cybenko's Universal Approximation Theorem

This file formalizes **Cybenko's Universal Approximation Theorem** (1989) for single-hidden-layer
feedforward neural networks with a continuous sigmoidal activation function `σ : ℝ → ℝ`:
the linear span `ShallowNet σ K` of ridge functions `x ↦ σ (⟪w, x⟫ + b)` is dense in `C(K, ℝ)`
for every compact subset `K ⊆ EuclideanSpace ℝ (Fin d)`, and in particular on the unit cube
`[0, 1]^d`.
-/

@[expose] public section

namespace UniversalApproximation

open Filter Topology
open scoped RealInnerProductSpace

/-- A continuous function `σ : ℝ → ℝ` is **sigmoidal** if `σ(t) → 1` as `t → +∞` and
`σ(t) → 0` as `t → -∞`. -/
def IsSigmoidal (σ : ℝ → ℝ) : Prop :=
  Continuous σ ∧ Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0)

/-- The space of single-hidden-layer neural networks with activation `σ` on `K`,
defined as the `ℝ`-linear span of ridge functions `x ↦ σ (⟪w, x⟫ + b)`. -/
def ShallowNet (σ : ℝ → ℝ) {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ C(K, ℝ) :=
  Submodule.span ℝ
    {f : C(K, ℝ) | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      ∀ x : K, f x = σ (⟪w, (x : EuclideanSpace ℝ (Fin d))⟫ + b)}

private lemma sigmoidal_bounded {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, |σ s| ≤ M := by
  obtain ⟨hcont, htop, hbot⟩ := hσ
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (htop (Metric.ball_mem_nhds 1 zero_lt_one))
  obtain ⟨A₂, hA₂⟩ := eventually_atBot.mp (hbot (Metric.ball_mem_nhds 0 zero_lt_one))
  let A := max (max |A₁| |A₂|) 1
  have h_bdd : BddAbove ((fun s => |σ s|) '' Set.Icc (-A) A) :=
    (isCompact_Icc.image hcont.abs).bddAbove
  obtain ⟨C, hC⟩ := h_bdd
  refine ⟨max C 2, by positivity, fun s => ?_⟩
  rcases le_total (-A) s with hs1 | hs1
  · rcases le_total s A with hs2 | hs2
    · exact le_trans (hC ⟨s, ⟨hs1, hs2⟩, rfl⟩) (le_max_left _ _)
    · have h1 : A₁ ≤ s := le_trans (le_abs_self A₁) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hs2)
      have hd := hA₁ s h1
      rw [Metric.mem_ball, Real.dist_eq] at hd
      have : |σ s| ≤ 2 := by
        calc |σ s| = |(σ s - 1) + 1| := by ring_nf
          _ ≤ |σ s - 1| + |(1 : ℝ)| := abs_add_le _ _
          _ ≤ 1 + 1 := by linarith [abs_one (α := ℝ)]
          _ = 2 := by norm_num
      exact le_trans this (le_max_right _ _)
  · have h2 : s ≤ A₂ := by
      have : -A ≤ A₂ := by
        have : -A₂ ≤ A := le_trans (neg_le_abs A₂) (le_trans (le_max_right _ _) (le_max_left _ _))
        linarith
      exact hs1.trans this
    have hd := hA₂ s h2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hd
    exact le_trans hd.le (le_trans (by norm_num) (le_max_right C 2))

private noncomputable def sigRidge {σ : ℝ → ℝ} (hσ : Continuous σ) {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : C(K, ℝ) :=
  ⟨fun x => σ (⟪w, (x : EuclideanSpace ℝ (Fin d))⟫ + b),
    hσ.comp ((Continuous.inner continuous_const continuous_subtypeVal).add continuous_const)⟩

private lemma sigRidge_mem {σ : ℝ → ℝ} (hσ : Continuous σ) {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    sigRidge hσ K w b ∈ ShallowNet σ K :=
  Submodule.subset_span ⟨w, b, fun _ => rfl⟩

private noncomputable def cosRidge {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : C(K, ℝ) :=
  ⟨fun x => Real.cos (⟪w, (x : EuclideanSpace ℝ (Fin d))⟫ + b),
    Real.continuous_cos.comp
      ((Continuous.inner continuous_const continuous_subtypeVal).add continuous_const)⟩

private lemma cosRidge_mem_closure {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    cosRidge K w b ∈ (ShallowNet σ K).topologicalClosure := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  change cosRidge K w b ∈ closure (ShallowNet σ K : Set C(K, ℝ))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M_σ, hM_pos, hM_bound⟩ := sigmoidal_bounded hσ
  let l : C(K, ℝ) :=
    ⟨fun x => ⟪w, (x : EuclideanSpace ℝ (Fin d))⟫ + b,
      (Continuous.inner continuous_const continuous_subtypeVal).add continuous_const⟩
  let R : ℝ := ‖l‖ + 1
  have hR_pos : 0 < R := by positivity
  have hl_bound : ∀ x : K, l x ∈ Set.Icc (-R) R := fun x => by
    have hnx : |l x| ≤ ‖l‖ := ContinuousMap.norm_coe_le_norm l x
    exact abs_le.mp (le_trans hnx (by linarith))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (8 * R * (2 * M_σ + 1) / ε)
  let N' := max N 1
  have hN'_pos : (0 : ℝ) < N' := by positivity
  let h : ℝ := 2 * R / N'
  have hh_pos : 0 < h := by positivity
  have hh_lt : h * (2 * M_σ + 1) < ε / 4 := by
    have hN_lt : 8 * R * (2 * M_σ + 1) / ε < N' :=
      lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_left N 1)
    have h1 : 8 * R * (2 * M_σ + 1) < N' * ε := (div_lt_iff₀ hε).mp hN_lt
    dsimp only [h]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN'_pos]
    linarith
  let t : ℕ → ℝ := fun k => -R + k * h
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hσ.2.1 (ε / 4) (by positivity)
  let δ := ε / (4 * (2 * (N' : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp hσ.2.1 δ hδ_pos
  obtain ⟨L₂, hL₂⟩ := eventually_atBot.mp (hσ.2.2 (Metric.ball_mem_nhds 0 hδ_pos))
  let L : ℝ := (max (max L₁ (-L₂)) 1) / h
  have hL_pos : 0 < L := by positivity
  have hL_top : ∀ s : ℝ, h ≤ s → |σ (L * s) - 1| < δ := fun s hs => by
    have hs1 : L₁ ≤ L * s := by
      have hLh : L₁ ≤ L * h := by
        dsimp only [L]
        rw [div_mul_cancel₀ _ hh_pos.ne']
        exact le_trans (le_max_left _ _) (le_max_left _ _)
      exact hLh.trans (mul_le_mul_of_nonneg_left hs hL_pos.le)
    simpa [Real.dist_eq] using hL₁ (L * s) hs1
  have hL_bot : ∀ s : ℝ, s ≤ -h → |σ (L * s)| < δ := fun s hs => by
    have hs2 : L * s ≤ L₂ := by
      have hLh : L * (-h) ≤ L₂ := by
        dsimp only [L]
        rw [mul_neg, div_mul_cancel₀ _ hh_pos.ne']
        have : -L₂ ≤ max (max L₁ (-L₂)) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
        linarith
      exact (mul_le_mul_of_nonneg_left hs hL_pos.le).trans hLh
    simpa [Real.dist_eq, sub_zero] using hL₂ (L * s) hs2
  let T : ℕ → ℝ := fun k => Real.cos (t (k + 1)) - Real.cos (t k)
  let f : C(K, ℝ) :=
    Real.cos (-R) • sigRidge hσ.1 K 0 B +
      ∑ k ∈ Finset.range N', T k • sigRidge hσ.1 K (L • w) (L * (b - t k))
  have hf_mem : f ∈ ShallowNet σ K := by
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (sigRidge_mem hσ.1 K 0 B))
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (sigRidge_mem hσ.1 K _ _))
  refine ⟨f, hf_mem, ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  rw [Real.dist_eq]
  let u : ℝ := l x
  have hu_mem : u ∈ Set.Icc (-R) R := hl_bound x
  let m : ℕ := if u = R then N' - 1 else Nat.floor ((u + R) / h)
  have hm_lt : m < N' := by
    by_cases huR : u = R
    · simp only [m, huR, ↓reduceIte]
      have : 1 ≤ N' := le_max_right N 1
      omega
    · simp only [m, huR, ↓reduceIte]
      have hu_lt : u < R := lt_of_le_of_ne hu_mem.2 huR
      have h_div_lt : (u + R) / h < N' := by
        rw [div_lt_iff₀ hh_pos]
        dsimp only [h]
        rw [mul_div_cancel₀ _ hN'_pos.ne']
        linarith
      have huR_nonneg : 0 ≤ u + R := by linarith [hu_mem.1]
      exact Nat.floor_lt (div_nonneg huR_nonneg hh_pos.le) |>.mpr h_div_lt
  have htm_le : t m ≤ u := by
    by_cases huR : u = R
    · simp only [m, huR, ↓reduceIte, t]
      have h1 : 1 ≤ N' := le_max_right N 1
      have h_cast : ((N' - 1 : ℕ) : ℝ) = (N' : ℝ) - 1 := by
        rw [Nat.cast_sub h1, Nat.cast_one]
      rw [h_cast]
      have : (N' : ℝ) * h = 2 * R := by
        dsimp only [h]
        exact mul_div_cancel₀ _ hN'_pos.ne'
      linarith
    · simp only [m, huR, ↓reduceIte, t]
      have huR_nonneg : 0 ≤ u + R := by linarith [hu_mem.1]
      have hfl : (Nat.floor ((u + R) / h) : ℝ) ≤ (u + R) / h :=
        Nat.floor_le (div_nonneg huR_nonneg hh_pos.le)
      have hfl' := mul_le_mul_of_nonneg_right hfl hh_pos.le
      rw [div_mul_cancel₀ _ hh_pos.ne'] at hfl'
      linarith
  have hu_le_tm1 : u ≤ t (m + 1) := by
    by_cases huR : u = R
    · simp only [m, huR, ↓reduceIte, t]
      have h1 : 1 ≤ N' := le_max_right N 1
      have h_cast : ((N' - 1 + 1 : ℕ) : ℝ) = N' := by
        rw [Nat.sub_add_cancel h1]
      rw [h_cast]
      have : (N' : ℝ) * h = 2 * R := by
        dsimp only [h]
        exact mul_div_cancel₀ _ hN'_pos.ne'
      linarith
    · simp only [m, huR, ↓reduceIte, t]
      have hfl : (u + R) / h < ((Nat.floor ((u + R) / h) : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hfl' := mul_lt_mul_of_pos_right hfl hh_pos
      rw [div_mul_cancel₀ _ hh_pos.ne'] at hfl'
      push_cast
      linarith
  have h_sig_eq : ∀ k, sigRidge hσ.1 K (L • w) (L * (b - t k)) x = σ (L * (u - t k)) := by
    intro k
    dsimp only [sigRidge, ContinuousMap.coe_mk, u, l]
    rw [real_inner_smul_left]
    ring_nf
  have h_sig0_eq : sigRidge hσ.1 K 0 B x = σ B := by
    simp [sigRidge]
  have h_cos_eq : cosRidge K w b x = Real.cos u := rfl
  have h_tele : ∑ k ∈ Finset.range m, T k = Real.cos (t m) - Real.cos (-R) := by
    have := Finset.sum_range_sub (fun k => Real.cos (t k)) m
    simpa [T, t] using this
  have h_split_sum :
      ∑ k ∈ Finset.range N', T k * (if k < m then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range m, T k := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have h_filt : (Finset.range N').filter (· < m) = Finset.range m := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [h_filt]
  have h_fx_sub :
      cosRidge K w b x - f x =
        Real.cos (-R) * (1 - σ B) +
          (Real.cos u - Real.cos (t m)) +
          ∑ k ∈ Finset.range N', T k * ((if k < m then (1 : ℝ) else 0) - σ (L * (u - t k))) := by
    have h_f_eval : f x =
        Real.cos (-R) * σ B + ∑ k ∈ Finset.range N', T k * σ (L * (u - t k)) := by
      simp only [f, add_apply, smul_apply, sum_apply,
        smul_eq_mul, h_sig0_eq, h_sig_eq]
    rw [h_cos_eq, h_f_eval]
    have h_sub_sum :
        ∑ k ∈ Finset.range N', T k * ((if k < m then (1 : ℝ) else 0) - σ (L * (u - t k))) =
          (∑ k ∈ Finset.range N', T k * (if k < m then (1 : ℝ) else 0)) -
            ∑ k ∈ Finset.range N', T k * σ (L * (u - t k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h_sub_sum, h_split_sum, h_tele]
    ring
  have h_term1 : |Real.cos (-R) * (1 - σ B)| < ε / 4 := by
    have hB_lt : |1 - σ B| < ε / 4 := by
      simpa [Real.dist_eq, abs_sub_comm] using hB B le_rfl
    rw [abs_mul]
    calc |Real.cos (-R)| * |1 - σ B| ≤ 1 * |1 - σ B| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |1 - σ B| := one_mul _
      _ < ε / 4 := hB_lt
  have h_term2 : |Real.cos u - Real.cos (t m)| ≤ h := by
    calc |Real.cos u - Real.cos (t m)| ≤ |u - t m| := Real.abs_cos_sub_cos_le _ _
      _ = u - t m := abs_of_nonneg (sub_nonneg.mpr htm_le)
      _ ≤ t (m + 1) - t m := sub_le_sub_right hu_le_tm1 _
      _ = h := by dsimp only [t]; push_cast; ring
  have h_T_le_2 : ∀ k, |T k| ≤ 2 := fun k => by
    calc |Real.cos (t (k + 1)) - Real.cos (t k)|
        ≤ |Real.cos (t (k + 1))| + |Real.cos (t k)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have h_T_le_h : ∀ k, |T k| ≤ h := fun k => by
    calc |Real.cos (t (k + 1)) - Real.cos (t k)|
        ≤ |t (k + 1) - t k| := Real.abs_cos_sub_cos_le _ _
      _ = |h| := by dsimp only [t]; push_cast; ring_nf
      _ = h := abs_of_pos hh_pos
  have h_term3 :
      |∑ k ∈ Finset.range N', T k * ((if k < m then (1 : ℝ) else 0) - σ (L * (u - t k)))| ≤
        (N' : ℝ) * (2 * δ) + (if m < N' then h * M_σ else 0) +
          (if m + 1 < N' then h * M_σ else 0) := by
    have h_each : ∀ k ∈ Finset.range N',
        |T k * ((if k < m then (1 : ℝ) else 0) - σ (L * (u - t k)))| ≤
          2 * δ + (if k = m then h * M_σ else 0) + (if k = m + 1 then h * M_σ else 0) := by
      intro k _
      rw [abs_mul]
      by_cases hk_lt : k < m
      · have h_diff : h ≤ u - t k := by
          have hk1 : (k + 1 : ℝ) ≤ m := by exact_mod_cast hk_lt
          have ht_le : t k + h ≤ t m := by
            dsimp only [t]
            nlinarith
          linarith
        have h_sig_lt : |1 - σ (L * (u - t k))| < δ := by
          rw [abs_sub_comm]
          exact hL_top (u - t k) h_diff
        simp only [hk_lt, ↓reduceIte, show k ≠ m by omega, show k ≠ m + 1 by omega, add_zero]
        have := mul_le_mul (h_T_le_2 k) h_sig_lt.le (abs_nonneg _) (by positivity)
        linarith
      · by_cases hk_eq : k = m
        · subst hk_eq
          simp only [lt_irrefl, ↓reduceIte, zero_sub, abs_neg, show m ≠ m + 1 by omega, add_zero]
          have := mul_le_mul (h_T_le_h m) (hM_bound (L * (u - t m))) (abs_nonneg _) hh_pos.le
          linarith [show (0 : ℝ) ≤ 2 * δ by positivity]
        · by_cases hk_eq1 : k = m + 1
          · subst hk_eq1
            simp only [show ¬(m + 1 < m) by omega, ↓reduceIte, zero_sub, abs_neg,
              show m + 1 ≠ m by omega, add_zero]
            have := mul_le_mul (h_T_le_h (m + 1)) (hM_bound (L * (u - t (m + 1))))
              (abs_nonneg _) hh_pos.le
            linarith [show (0 : ℝ) ≤ 2 * δ by positivity]
          · have hk_ge2 : m + 2 ≤ k := by omega
            have h_diff : u - t k ≤ -h := by
              have hk2 : (m + 2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
              have ht_le : t (m + 1) + h ≤ t k := by
                dsimp only [t]
                push_cast
                nlinarith
              linarith
            have h_sig_lt : |σ (L * (u - t k))| < δ := hL_bot (u - t k) h_diff
            simp only [hk_lt, ↓reduceIte, zero_sub, abs_neg, hk_eq, hk_eq1, add_zero]
            have := mul_le_mul (h_T_le_2 k) h_sig_lt.le (abs_nonneg _) (by positivity)
            linarith
    calc |∑ k ∈ Finset.range N', T k * ((if k < m then (1 : ℝ) else 0) - σ (L * (u - t k)))|
        ≤ ∑ k ∈ Finset.range N',
            |T k * ((if k < m then (1 : ℝ) else 0) - σ (L * (u - t k)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N',
            (2 * δ + (if k = m then h * M_σ else 0) + (if k = m + 1 then h * M_σ else 0)) :=
          Finset.sum_le_sum h_each
      _ = (N' : ℝ) * (2 * δ) +
            (∑ k ∈ Finset.range N', if k = m then h * M_σ else 0) +
            (∑ k ∈ Finset.range N', if k = m + 1 then h * M_σ else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (N' : ℝ) * (2 * δ) + (if m < N' then h * M_σ else 0) +
            (if m + 1 < N' then h * M_σ else 0) := by
          simp only [Finset.sum_ite_eq', Finset.mem_range]
  have h_N'_delta : (N' : ℝ) * (2 * δ) < ε / 4 := by
    dsimp only [δ]
    rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (2 * (N' : ℝ) + 1))]
    nlinarith
  have h_m_le : (if m < N' then h * M_σ else 0) ≤ h * M_σ := by
    by_cases h1 : m < N' <;> simp [h1, mul_nonneg hh_pos.le hM_pos.le]
  have h_m1_le : (if m + 1 < N' then h * M_σ else 0) ≤ h * M_σ := by
    by_cases h1 : m + 1 < N' <;> simp [h1, mul_nonneg hh_pos.le hM_pos.le]
  rw [h_fx_sub]
  calc |Real.cos (-R) * (1 - σ B) + (Real.cos u - Real.cos (t m)) +
          ∑ k ∈ Finset.range N', T k * ((if k < m then (1 : ℝ) else 0) - σ (L * (u - t k)))|
      ≤ |Real.cos (-R) * (1 - σ B)| + |Real.cos u - Real.cos (t m)| +
          |∑ k ∈ Finset.range N', T k * ((if k < m then (1 : ℝ) else 0) - σ (L * (u - t k)))| := by
        linarith [abs_add_le (Real.cos (-R) * (1 - σ B) + (Real.cos u - Real.cos (t m)))
          (∑ k ∈ Finset.range N', T k * ((if k < m then (1 : ℝ) else 0) - σ (L * (u - t k)))),
          abs_add_le (Real.cos (-R) * (1 - σ B)) (Real.cos u - Real.cos (t m))]
    _ < ε / 4 + h + (ε / 4 + h * M_σ + h * M_σ) := by linarith
    _ = ε / 2 + h * (2 * M_σ + 1) := by ring
    _ < ε / 2 + ε / 4 := by linarith
    _ < ε := by linarith

private noncomputable def cosSpanSubalgebra {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    Subalgebra ℝ C(K, ℝ) :=
  let M : Submodule ℝ C(K, ℝ) :=
    Submodule.span ℝ {f : C(K, ℝ) | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), f = cosRidge K w b}
  { carrier := M
    one_mem' := Submodule.subset_span ⟨0, 0, by
      ext x
      simp [cosRidge]⟩
    zero_mem' := M.zero_mem
    add_mem' := M.add_mem
    algebraMap_mem' := fun r => by
      change algebraMap ℝ C(K, ℝ) r ∈ M
      rw [Algebra.algebraMap_eq_smul_one]
      exact M.smul_mem r (Submodule.subset_span ⟨0, 0, by ext x; simp [cosRidge]⟩)
    mul_mem' := by
      intro f g hf hg
      change f ∈ M at hf
      change g ∈ M at hg
      induction hf using Submodule.span_induction generalizing g with
      | mem f₁ hf₁ =>
        obtain ⟨w₁, b₁, rfl⟩ := hf₁
        induction hg using Submodule.span_induction with
        | mem g₁ hg₁ =>
          obtain ⟨w₂, b₂, rfl⟩ := hg₁
          have h_eq :
              cosRidge K w₁ b₁ * cosRidge K w₂ b₂ =
                (1 / 2 : ℝ) • cosRidge K (w₁ + w₂) (b₁ + b₂) +
                  (1 / 2 : ℝ) • cosRidge K (w₁ - w₂) (b₁ - b₂) := by
            ext x
            simp only [mul_apply, add_apply, smul_apply, smul_eq_mul, cosRidge,
              ContinuousMap.coe_mk, inner_add_left, inner_sub_left]
            have h_add : ⟪w₁, (x : EuclideanSpace ℝ (Fin d))⟫ +
                ⟪w₂, (x : EuclideanSpace ℝ (Fin d))⟫ + (b₁ + b₂) =
                (⟪w₁, (x : EuclideanSpace ℝ (Fin d))⟫ + b₁) +
                (⟪w₂, (x : EuclideanSpace ℝ (Fin d))⟫ + b₂) := by ring
            have h_sub : ⟪w₁, (x : EuclideanSpace ℝ (Fin d))⟫ -
                ⟪w₂, (x : EuclideanSpace ℝ (Fin d))⟫ + (b₁ - b₂) =
                (⟪w₁, (x : EuclideanSpace ℝ (Fin d))⟫ + b₁) -
                (⟪w₂, (x : EuclideanSpace ℝ (Fin d))⟫ + b₂) := by ring
            rw [h_add, h_sub]
            linarith [Real.cos_add (⟪w₁, (x : EuclideanSpace ℝ (Fin d))⟫ + b₁)
              (⟪w₂, (x : EuclideanSpace ℝ (Fin d))⟫ + b₂),
              Real.cos_sub (⟪w₁, (x : EuclideanSpace ℝ (Fin d))⟫ + b₁)
              (⟪w₂, (x : EuclideanSpace ℝ (Fin d))⟫ + b₂)]
          rw [h_eq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w₁ + w₂, b₁ + b₂, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w₁ - w₂, b₁ - b₂, rfl⟩))
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
        | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ (ih1 hg) (ih2 hg)
      | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (ih hg) }

private lemma cosSpanSubalgebra_separatesPoints {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    (cosSpanSubalgebra K).SeparatesPoints := by
  intro x y hxy
  have hxy' : (x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)
  have hnorm_pos : 0 < ‖(x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))‖ :=
    norm_pos_iff.mpr hxy'
  let w : EuclideanSpace ℝ (Fin d) :=
    (Real.pi / ‖(x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))‖ ^ 2) •
      ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))
  let b : ℝ := -⟪w, (y : EuclideanSpace ℝ (Fin d))⟫
  refine ⟨cosRidge K w b, ⟨cosRidge K w b, Submodule.subset_span ⟨w, b, rfl⟩, rfl⟩, ?_⟩
  have hy_val : cosRidge K w b y = 1 := by
    simp [cosRidge, b]
  have hx_val : cosRidge K w b x = -1 := by
    have h_arg : ⟪w, (x : EuclideanSpace ℝ (Fin d))⟫ + b = Real.pi := by
      dsimp only [b]
      rw [← sub_eq_add_neg, ← inner_sub_right]
      dsimp only [w]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h_ne : ‖(x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 hnorm_pos.ne'
      exact div_mul_cancel₀ Real.pi h_ne
    simp [cosRidge, h_arg]
  rw [hx_val, hy_val]
  norm_num

/-- **Cybenko's Universal Approximation Theorem** (submodule closure form):
for any continuous sigmoidal function `σ : ℝ → ℝ` and any compact subset
`K ⊆ EuclideanSpace ℝ (Fin d)`, `ShallowNet σ K` is dense in `C(K, ℝ)`. -/
theorem shallowNet_topologicalClosure_eq_top {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    (ShallowNet σ K).topologicalClosure = ⊤ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h_sub : (cosSpanSubalgebra K).toSubmodule ≤ (ShallowNet σ K).topologicalClosure := by
    intro f hf
    change f ∈ Submodule.span ℝ
      {f : C(K, ℝ) | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), f = cosRidge K w b} at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨w, b, rfl⟩ := hg
      exact cosRidge_mem_closure hσ K hK w b
    | zero => exact (ShallowNet σ K).topologicalClosure.zero_mem
    | add _ _ _ _ ih1 ih2 => exact (ShallowNet σ K).topologicalClosure.add_mem ih1 ih2
    | smul c _ _ ih => exact (ShallowNet σ K).topologicalClosure.smul_mem c ih
  have h_cl : (cosSpanSubalgebra K).toSubmodule.topologicalClosure ≤
      (ShallowNet σ K).topologicalClosure := by
    intro g hg
    change g ∈ closure ((cosSpanSubalgebra K).toSubmodule : Set C(K, ℝ)) at hg
    exact (ShallowNet σ K).isClosed_topologicalClosure.closure_subset_iff.mpr h_sub hg
  have h_sw : (cosSpanSubalgebra K).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (cosSpanSubalgebra K) (cosSpanSubalgebra_separatesPoints K)
  have h_top : (cosSpanSubalgebra K).toSubmodule.topologicalClosure = ⊤ := by
    ext g
    simp only [Submodule.mem_top, iff_true]
    have hg : g ∈ (cosSpanSubalgebra K).topologicalClosure := by rw [h_sw]; trivial
    exact hg
  rw [h_top] at h_cl
  exact top_unique h_cl

/-- **Cybenko's Universal Approximation Theorem**:
for any continuous sigmoidal function `σ : ℝ → ℝ`, any compact `K ⊆ EuclideanSpace ℝ (Fin d)`,
any continuous target `g : C(K, ℝ)`, and any `ε > 0`, there exists a single-hidden-layer
neural network `f ∈ ShallowNet σ K` such that `∀ x : K, |g x - f x| < ε`. -/
theorem cybenko_universal_approximation {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (g : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ ShallowNet σ K, ∀ x : K, |g x - f x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hg_cl : g ∈ (ShallowNet σ K).topologicalClosure := by
    rw [shallowNet_topologicalClosure_eq_top hσ K hK]
    trivial
  change g ∈ closure (ShallowNet σ K : Set C(K, ℝ)) at hg_cl
  rw [Metric.mem_closure_iff] at hg_cl
  obtain ⟨f, hf_mem, hf_dist⟩ := hg_cl ε hε
  refine ⟨f, hf_mem, ?_⟩
  rw [ContinuousMap.dist_lt_iff hε] at hf_dist
  intro x
  simpa [Real.dist_eq] using hf_dist x

/-- **Cybenko's Universal Approximation Theorem on the unit cube `[0, 1]^d`**:
for any continuous sigmoidal function `σ : ℝ → ℝ`, any continuous `g : C(K, ℝ)` on the unit cube
`K = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}`, and any `ε > 0`,
there exists `f ∈ ShallowNet σ K` with `∀ x : K, |g x - f x| < ε`. -/
theorem cybenko_universal_approximation_cube {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) (d : ℕ)
    (g : C({x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ ShallowNet σ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1},
      ∀ x, |g x - f x| < ε := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  have hK : IsCompact K := by
    have h_pi : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have h_img : K = (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ''
        Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hx
        exact ⟨WithLp.ofLp x, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    rw [h_img]
    exact h_pi.image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  exact cybenko_universal_approximation hσ K hK g hε

end UniversalApproximation
