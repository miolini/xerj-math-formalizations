/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Dudley's Entropy Integral Theorem

This file formalizes Dudley's chaining theorem and entropy integral bound for sub-Gaussian
processes on pseudo-metric spaces:
1. (`expected_max_le_of_hasSubgaussianMGF`) Finite maximum inequality (Pisier/Massart):
   if `Y : ι → Ω → ℝ` is a finite family of random variables with `HasSubgaussianMGF (Y i) c P`,
   then `E[max_i Y_i] ≤ √(2 * c * log (card ι))`.
2. (`dudley_chaining_sum`) Dyadic chaining bound on any finite subset `S ⊆ T` for a process
   `(X t)` with sub-Gaussian increments `HasSubgaussianMGF (X s - X t) (Real.toNNReal (dist s t ^ 2)) P`.
3. (`dudley_entropy_integral`) Dudley's entropy integral bound:
   `E[sup_{t ∈ S} (X t - X t₀)] ≤ 12 * ∫ ε in Set.Ioc 0 D, √(log (coveringNumber (Real.toNNReal (ε / 2)) Set.univ).toNat)`
   assuming integrability of the entropy integrand.
-/

namespace DudleyEntropy

open MeasureTheory ProbabilityTheory Metric Finset
open scoped ENNReal NNReal

private lemma integrable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset α} (hs : s.Nonempty) {f : α → Ω → ℝ}
    (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω => s.sup' hs (fun a => f a ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have h_eq : (fun ω => (insert a t).sup' hs (fun b => f b ω)) =
          fun ω => max (f a ω) (t.sup' ht (fun b => f b ω)) := by
        ext ω; exact Finset.sup'_insert ht (fun b => f b ω)
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a t)).sup
        (ih ht fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma integrable_finset_sum' {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω => ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum' {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) P) :
    ∫ ω, ∑ a ∈ s, f a ω ∂P = ∑ a ∈ s, ∫ ω, f a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum' t fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {c₁ c₂ : ℝ≥0} (h : HasSubgaussianMGF Y c₁ P) (hle : c₁ ≤ c₂) :
    HasSubgaussianMGF Y c₂ P where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans (Real.exp_le_exp.mpr (by gcongr))

/-- **Finite maximum inequality for sub-Gaussian random variables**:
if `Y : ι → Ω → ℝ` is a nonempty finite family with `HasSubgaussianMGF (Y i) c P`, then
`∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => Y i ω) ∂P ≤ √(2 * c * Real.log (Fintype.card ι))`. -/
theorem expected_max_le_of_hasSubgaussianMGF {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {Y : ι → Ω → ℝ} {c : ℝ≥0} (hY : ∀ i, HasSubgaussianMGF (Y i) c P) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => Y i ω) ∂P ≤
      √(2 * (c : ℝ) * Real.log (Fintype.card ι)) := by
  let M : Ω → ℝ := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => Y i ω)
  have hM_int : Integrable M P := by
    refine integrable_finset_sup' Finset.univ_nonempty fun i _ => (hY i).integrable
  have h_bound_t : ∀ t : ℝ, 0 < t →
      ∫ ω, M ω ∂P ≤ Real.log (Fintype.card ι) / t + (c : ℝ) * t / 2 := by
    intro t ht
    have h_exp_int : Integrable (fun ω => Real.exp (t * M ω)) P := by
      have h_le : ∀ ω, Real.exp (t * M ω) ≤ ∑ i : ι, Real.exp (t * Y i ω) := by
        intro ω
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Y i ω)
        rw [show M ω = Y i₀ ω from hi₀]
        exact Finset.single_le_sum (f := fun i => Real.exp (t * Y i ω))
          (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
      refine Integrable.mono' (integrable_finset_sum' _ fun i _ => ?_) ?_
        (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact h_le ω)
      · exact (hY i).integrable_exp_mul t
      · exact Real.continuous_exp.comp_aestronglyMeasurable (hM_int.aestronglyMeasurable.const_mul t)
    have h_jensen : Real.exp (t * ∫ ω, M ω ∂P) ≤ ∫ ω, Real.exp (t * M ω) ∂P := by
      rw [← integral_const_mul]
      exact (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
        isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) (hM_int.const_mul t) h_exp_int)
    have h_sum_le : ∫ ω, Real.exp (t * M ω) ∂P ≤
        (Fintype.card ι : ℝ) * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      calc ∫ ω, Real.exp (t * M ω) ∂P
        _ ≤ ∫ ω, ∑ i : ι, Real.exp (t * Y i ω) ∂P := by
            refine integral_mono h_exp_int
              (integrable_finset_sum' _ fun i _ => (hY i).integrable_exp_mul t) fun ω => ?_
            obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Y i ω)
            rw [show M ω = Y i₀ ω from hi₀]
            exact Finset.single_le_sum (f := fun i => Real.exp (t * Y i ω))
              (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
        _ = ∑ i : ι, ∫ ω, Real.exp (t * Y i ω) ∂P :=
            integral_finset_sum' _ fun i _ => (hY i).integrable_exp_mul t
        _ ≤ ∑ _i : ι, Real.exp ((c : ℝ) * t ^ 2 / 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            simpa [mgf] using (hY i).mgf_le t
        _ = (Fintype.card ι : ℝ) * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have h_log := Real.log_le_log (Real.exp_pos _) (h_jensen.trans h_sum_le)
    rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h_log
    rw [← le_div_iff₀' ht] at h_log
    calc ∫ ω, M ω ∂P
      _ ≤ (Real.log (Fintype.card ι) + (c : ℝ) * t ^ 2 / 2) / t := h_log
      _ = Real.log (Fintype.card ι) / t + (c : ℝ) * t / 2 := by
          field_simp [ht.ne']
  by_cases hc : (c : ℝ) = 0
  · have h_nonpos : ∫ ω, M ω ∂P ≤ 0 := by
      have h_card : 1 ≤ Fintype.card ι := Fintype.card_pos
      rcases eq_or_lt_of_le h_card with h1 | h1
      · have h_log0 : Real.log (Fintype.card ι) = 0 := by rw [← h1]; simp
        have := h_bound_t 1 one_pos
        simpa [hc, h_log0] using this
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have h_t : 0 < Real.log (Fintype.card ι) / ε :=
          div_pos (Real.log_pos (by exact_mod_cast h1)) hε
        have := h_bound_t (Real.log (Fintype.card ι) / ε) h_t
        rw [hc, zero_mul, zero_div, add_zero, div_div_cancel₀ (Real.log_pos (by exact_mod_cast h1)).ne'] at this
        linarith
    have h_eq : (2 : ℝ) * (c : ℝ) * Real.log (Fintype.card ι) = 0 := by simp [hc]
    simpa [h_eq] using h_nonpos
  · have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne c.2 (Ne.symm hc)
    by_cases hcard : Fintype.card ι = 1
    · have h_log0 : Real.log (Fintype.card ι) = 0 := by rw [hcard]; simp
      simp only [h_log0, mul_zero, Real.sqrt_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have ht : 0 < 2 * ε / (c : ℝ) := by positivity
      have := h_bound_t (2 * ε / (c : ℝ)) ht
      rw [h_log0, zero_div, zero_add] at this
      have h_eq : (c : ℝ) * (2 * ε / (c : ℝ)) / 2 = ε := by field_simp [hc_pos.ne']
      linarith
    · have hcard_gt : 1 < Fintype.card ι := lt_of_le_of_ne Fintype.card_pos (Ne.symm hcard)
      have hlog_pos : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast hcard_gt)
      let t : ℝ := √(2 * Real.log (Fintype.card ι) / (c : ℝ))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have ht_sq : t ^ 2 = 2 * Real.log (Fintype.card ι) / (c : ℝ) :=
        Real.sq_sqrt (by positivity)
      calc ∫ ω, M ω ∂P
        _ ≤ Real.log (Fintype.card ι) / t + (c : ℝ) * t / 2 := h_bound_t t ht_pos
        _ = √(2 * (c : ℝ) * Real.log (Fintype.card ι)) := by
            have h1 : Real.log (Fintype.card ι) / t + (c : ℝ) * t / 2 =
                (2 * Real.log (Fintype.card ι) + (c : ℝ) * t ^ 2) / (2 * t) := by
              field_simp [ht_pos.ne']
            rw [h1, ht_sq, mul_div_cancel₀ _ hc_pos.ne']
            have h2 : (2 * Real.log (Fintype.card ι) + 2 * Real.log (Fintype.card ι)) / (2 * t) =
                (2 * Real.log (Fintype.card ι)) / t := by ring
            rw [h2]
            have h_sq_eq : ((2 * Real.log (Fintype.card ι)) / t) ^ 2 =
                2 * (c : ℝ) * Real.log (Fintype.card ι) := by
              rw [div_pow, ht_sq]
              field_simp [hc_pos.ne', hlog_pos.ne']
            rw [← h_sq_eq, Real.sqrt_sq (by positivity)]

private lemma exists_finset_isCover {T : Type*} [PseudoMetricSpace T]
    {ε : ℝ≥0} {S : Finset T} (_hS : S.Nonempty) :
    ∃ N : Finset T, N ⊆ S ∧ IsCover ε (S : Set T) (N : Set T) ∧
      N.card ≤ (coveringNumber ε (S : Set T)).toNat := by
  classical
  have h_fin : coveringNumber ε (S : Set T) < ⊤ :=
    lt_of_le_of_lt (coveringNumber_le_encard_self (S : Set T)) (by simp)
  have h_ne : coveringNumber ε (S : Set T) ≠ ⊤ := h_fin.ne
  obtain ⟨C, hC_sub, hC_cov, hC_card⟩ :
      ∃ C ⊆ (S : Set T), IsCover ε (S : Set T) C ∧ C.encard = coveringNumber ε (S : Set T) := by
    have h_exists : ∃ N ∈ (S.powerset.filter (fun N : Finset T => IsCover ε (S : Set T) (N : Set T))),
        (N.card : ℕ∞) = coveringNumber ε (S : Set T) := by
      have h_mem_S : S ∈ S.powerset.filter (fun N : Finset T => IsCover ε (S : Set T) (N : Set T)) := by
        simp
      obtain ⟨N, hN_mem, hN_min⟩ := Finset.exists_min_image
        (S.powerset.filter (fun N : Finset T => IsCover ε (S : Set T) (N : Set T))) Finset.card ⟨S, h_mem_S⟩
      refine ⟨N, hN_mem, le_antisymm ?_ ?_⟩
      · simp only [coveringNumber, le_iInf_iff]
        intro C hC_sub hC_cov
        have hC_fin : C.Finite := (S.finite_toSet).subset hC_sub
        let N' : Finset T := hC_fin.toFinset
        have hN'_mem : N' ∈ S.powerset.filter (fun N : Finset T => IsCover ε (S : Set T) (N : Set T)) := by
          simp only [Finset.mem_filter, Finset.mem_powerset, N', Set.Finite.toFinset_subset]
          exact ⟨hC_sub, by simpa using hC_cov⟩
        have h_le := hN_min N' hN'_mem
        simpa [N', hC_fin.encard_eq_coe_toFinset_card] using Nat.cast_le (α := ℕ∞).mpr h_le
      · simp only [Finset.mem_filter, Finset.mem_powerset] at hN_mem
        simpa using hN_mem.2.coveringNumber_le_encard hN_mem.1
    rcases h_exists with ⟨N, hN_mem, hN_card⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hN_mem
    exact ⟨N, hN_mem.1, hN_mem.2, by simpa using hN_card⟩
  have hC_fin : C.Finite := (S.finite_toSet).subset hC_sub
  refine ⟨hC_fin.toFinset, by simpa using hC_sub, by simpa using hC_cov, ?_⟩
  rw [← ENat.natCast_toNat h_ne] at hC_card
  have h_eq : hC_fin.toFinset.card = (coveringNumber ε (S : Set T)).toNat := by
    have := hC_card
    rw [hC_fin.encard_eq_coe_toFinset_card] at this
    exact Nat.cast_injective this
  exact h_eq.le

/-- **Dudley's dyadic chaining sum bound** on a finite subset `S ⊆ T`. -/
theorem dudley_chaining_sum {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [PseudoMetricSpace T]
    {X : T → Ω → ℝ}
    (hX : ∀ s t : T, HasSubgaussianMGF (fun ω => X s ω - X t ω)
      (Real.toNNReal (dist s t ^ 2)) P)
    {S : Finset T} (hS : S.Nonempty) (t₀ : T) (ht₀ : t₀ ∈ S)
    {D : ℝ} (hD : 0 < D) (hDiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D)
    (K : ℕ) (hK : 1 ≤ K)
    (hK_eps : ∀ s ∈ S, ∀ t ∈ S, D * (2 : ℝ) ^ (-(K : ℤ)) < dist s t ∨ dist s t = 0) :
    ∫ ω, S.sup' hS (fun t => X t ω - X t₀ ω) ∂P ≤
      ∑ k ∈ Finset.Icc 1 K, 6 * (D * (2 : ℝ) ^ (-(k : ℤ))) *
        √(Real.log (coveringNumber (Real.toNNReal (D * (2 : ℝ) ^ (-(k : ℤ)))) (S : Set T)).toNat) := by
  classical
  let ε : ℕ → ℝ := fun k => D * (2 : ℝ) ^ (-(k : ℤ))
  have hε_pos : ∀ k, 0 < ε k := fun k => by positivity
  -- Choose minimal covers `N k ⊆ S` for each `1 ≤ k ≤ K`, and `N 0 = {t₀}`
  have h_cov : ∀ k : ℕ, ∃ N : Finset T, N ⊆ S ∧ N.Nonempty ∧
      IsCover (Real.toNNReal (ε k)) (S : Set T) (N : Set T) ∧
      (k = 0 → N = {t₀}) ∧
      (1 ≤ k → N.card ≤ (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨{t₀}, Finset.singleton_subset_iff.mpr ht₀, Finset.singleton_nonempty t₀, ?_, fun _ => rfl, by omega⟩
      intro s hs
      refine ⟨t₀, by simp, ?_⟩
      change edist s t₀ ≤ _
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by simpa [ε] using hDiam s hs t₀ ht₀)
    · obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_finset_isCover (ε := Real.toNNReal (ε k)) hS
      have hN_ne : N.Nonempty := by
        by_contra hN_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hN_emp
        obtain ⟨s, hs⟩ := hS
        obtain ⟨y, hy, _⟩ := hN_cov hs
        simp [hN_emp] at hy
      exact ⟨N, hN_sub, hN_ne, hN_cov, fun h => absurd h hk0, fun _ => hN_card⟩
  choose N hN_sub hN_ne hN_cov hN_zero hN_card using h_cov
  -- Projection `π k s ∈ N k` with `dist s (π k s) ≤ ε k`, and `π K s = s` (up to `dist = 0`)
  have h_proj : ∀ k : ℕ, ∀ s ∈ S, ∃ y ∈ N k, dist s y ≤ ε k ∧
      (k = K → dist s y = 0) := by
    intro k s hs
    obtain ⟨y, hy_N, hy_edist⟩ := hN_cov k hs
    have hy_dist : dist s y ≤ ε k := by
      change edist s y ≤ _ at hy_edist
      rw [edist_dist] at hy_edist
      have h_or : dist s y ≤ ε k ∨ dist s y ≤ 0 := by simpa using hy_edist
      rcases h_or with h | h
      · exact h
      · exact h.trans (hε_pos k).le
    refine ⟨y, hy_N, hy_dist, ?_⟩
    intro hk
    rw [hk] at hy_dist hy_N
    rcases hK_eps s hs y (hN_sub K hy_N) with h_gt | h_eq
    · exact absurd hy_dist (not_le_of_gt h_gt)
    · exact h_eq
  choose π hπ_mem hπ_dist hπ_K using fun k => fun (s : { s // s ∈ S }) => h_proj k s.1 s.2
  have hπ_zero : ∀ s : { s // s ∈ S }, π 0 s = t₀ := fun s => by
    have := hπ_mem 0 s
    rw [hN_zero 0 rfl, Finset.mem_singleton] at this
    exact this
  -- Pointwise telescope bound using the active pair sets `Q k`
  let Q : ℕ → Finset (T × T) := fun k =>
    Finset.image (fun s : { s // s ∈ S } => (π k s, π (k - 1) s)) Finset.univ
  have : Nonempty { s : T // s ∈ S } := hS.to_subtype
  have hQ_ne : ∀ k, (Q k).Nonempty := fun k =>
    Finset.image_nonempty.mpr Finset.univ_nonempty
  have : ∀ k, Nonempty { p : T × T // p ∈ Q k } := fun k => (hQ_ne k).to_subtype
  have h_telescope : ∀ ω, S.sup' hS (fun t => X t ω - X t₀ ω) ≤
      ∑ k ∈ Finset.Icc 1 K,
        (Finset.univ.sup' (Finset.univ_nonempty (α := { p : T × T // p ∈ Q k }))
          (fun p => X p.1.1 ω - X p.1.2 ω)) +
        (Finset.univ.sup' (Finset.univ_nonempty (α := { s : T // s ∈ S }))
          (fun s => X s.1 ω - X (π K s) ω)) := by
    intro ω
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := Finset.exists_mem_eq_sup' hS (fun t => X t ω - X t₀ ω)
    rw [hs₀_eq]
    let s : { s // s ∈ S } := ⟨s₀, hs₀_mem⟩
    have h_sum_eq : X s₀ ω - X t₀ ω =
        (∑ k ∈ Finset.Icc 1 K, (X (π k s) ω - X (π (k - 1) s) ω)) + (X s₀ ω - X (π K s) ω) := by
      have h_tel : ∀ m : ℕ, 1 ≤ m →
          ∑ k ∈ Finset.Icc 1 m, (X (π k s) ω - X (π (k - 1) s) ω) =
          X (π m s) ω - X (π 0 s) ω := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          rcases eq_or_ne m 0 with rfl | hm0
          · simp
          · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), Nat.add_sub_cancel]; ring
      rw [h_tel K hK, hπ_zero s]
      ring
    rw [h_sum_eq]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun k hk => ?_
      have h_mem : (⟨(π k s, π (k - 1) s), Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩ :
          { p : T × T // p ∈ Q k }) ∈ Finset.univ := Finset.mem_univ _
      exact Finset.le_sup' (fun p : { p : T × T // p ∈ Q k } => X p.1.1 ω - X p.1.2 ω) h_mem
    · exact Finset.le_sup' (fun s' : { s // s ∈ S } => X s'.1 ω - X (π K s') ω) (Finset.mem_univ s)
  -- Bound the expectation of the last term (distance 0 -> integral ≤ 0)
  have h_last_le : ∫ ω, Finset.univ.sup' (Finset.univ_nonempty (α := { s : T // s ∈ S }))
      (fun s => X s.1 ω - X (π K s) ω) ∂P ≤ 0 := by
    have h_subg : ∀ s : { s // s ∈ S }, HasSubgaussianMGF (fun ω => X s.1 ω - X (π K s) ω) 0 P := by
      intro s
      have hd0 : dist s.1 (π K s) = 0 := hπ_K K s rfl
      simpa [hd0] using hX s.1 (π K s)
    simpa using expected_max_le_of_hasSubgaussianMGF h_subg
  -- Bound each step `k ∈ [1, K]`
  have h_step_le : ∀ k ∈ Finset.Icc 1 K,
      ∫ ω, Finset.univ.sup' (Finset.univ_nonempty (α := { p : T × T // p ∈ Q k }))
        (fun p => X p.1.1 ω - X p.1.2 ω) ∂P ≤
      6 * ε k * √(Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    let c_k : ℝ≥0 := Real.toNNReal ((3 * ε k) ^ 2)
    have h_subg_k : ∀ p : { p : T × T // p ∈ Q k },
        HasSubgaussianMGF (fun ω => X p.1.1 ω - X p.1.2 ω) c_k P := by
      intro ⟨p, hp⟩
      rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
      have h_dist_le : dist (π k s) (π (k - 1) s) ≤ 3 * ε k := by
        have h1 : dist (π k s) s.1 ≤ ε k := by rw [dist_comm]; exact hπ_dist k s
        have h2 : dist s.1 (π (k - 1) s) ≤ ε (k - 1) := hπ_dist (k - 1) s
        have h_eps_eq : ε (k - 1) = 2 * ε k := by
          dsimp [ε]
          rw [show -((k - 1 : ℕ) : ℤ) = -(k : ℤ) + 1 by omega, zpow_add₀ (by norm_num)]
          ring
        linarith [dist_triangle (π k s) s.1 (π (k - 1) s)]
      have h_sq_le : Real.toNNReal (dist (π k s) (π (k - 1) s) ^ 2) ≤ c_k := by
        refine Real.toNNReal_le_toNNReal ?_
        exact pow_le_pow_left₀ dist_nonneg h_dist_le 2
      exact hasSubgaussianMGF_mono (hX (π k s) (π (k - 1) s)) h_sq_le
    have h_max_k := expected_max_le_of_hasSubgaussianMGF h_subg_k
    have h_card_k : Fintype.card { p : T × T // p ∈ Q k } ≤
        ((coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat) ^ 2 := by
      rw [Fintype.card_coe]
      have h_sub_prod : Q k ⊆ N k ×ˢ N (k - 1) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
        exact Finset.mem_product.mpr ⟨hπ_mem k s, hπ_mem (k - 1) s⟩
      have h_cov_mono : (coveringNumber (Real.toNNReal (ε (k - 1))) (S : Set T)).toNat ≤
          (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat := by
        have h_anti : coveringNumber (Real.toNNReal (ε (k - 1))) (S : Set T) ≤
            coveringNumber (Real.toNNReal (ε k)) (S : Set T) := by
          refine coveringNumber_anti (Real.toNNReal_le_toNNReal ?_)
          dsimp [ε]
          rw [show -((k - 1 : ℕ) : ℤ) = -(k : ℤ) + 1 by omega, zpow_add₀ (by norm_num)]
          linarith [hε_pos k]
        have h_fin : coveringNumber (Real.toNNReal (ε k)) (S : Set T) ≠ ⊤ :=
          (lt_of_le_of_lt (coveringNumber_le_encard_self (S : Set T)) (by simp)).ne
        exact ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat h_fin] using h_anti)
      have h_cov_pos : 0 < (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat := by
        have h_pos_enat : 0 < coveringNumber (Real.toNNReal (ε k)) (S : Set T) :=
          coveringNumber_pos_iff.mpr (by exact_mod_cast hS)
        have h_fin : coveringNumber (Real.toNNReal (ε k)) (S : Set T) ≠ ⊤ :=
          (lt_of_le_of_lt (coveringNumber_le_encard_self (S : Set T)) (by simp)).ne
        exact Nat.pos_of_ne_zero fun h0 => by
          rw [ENat.toNat_eq_zero] at h0
          rcases h0 with h0 | h0
          · exact h_pos_enat.ne' h0
          · exact h_fin h0
      calc (Q k).card
        _ ≤ (N k ×ˢ N (k - 1)).card := Finset.card_le_card h_sub_prod
        _ = (N k).card * (N (k - 1)).card := Finset.card_product _ _
        _ ≤ (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat *
            (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat := by
            refine Nat.mul_le_mul (hN_card k hk1) ?_
            rcases eq_or_ne (k - 1) 0 with h0 | h0
            · rw [hN_zero (k - 1) h0, Finset.card_singleton]
              exact h_cov_pos
            · exact (hN_card (k - 1) (by omega)).trans h_cov_mono
        _ = ((coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat) ^ 2 := by ring
    refine h_max_k.trans ?_
    have h_card_pos : (0 : ℝ) < (Fintype.card { p : T × T // p ∈ Q k } : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have h_log_le : Real.log (Fintype.card { p : T × T // p ∈ Q k }) ≤
        2 * Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat := by
      have h_cov_pos : 0 < (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat := by
        have h_pos_enat : 0 < coveringNumber (Real.toNNReal (ε k)) (S : Set T) :=
          coveringNumber_pos_iff.mpr (by exact_mod_cast hS)
        have h_fin : coveringNumber (Real.toNNReal (ε k)) (S : Set T) ≠ ⊤ :=
          (lt_of_le_of_lt (coveringNumber_le_encard_self (S : Set T)) (by simp)).ne
        exact Nat.pos_of_ne_zero fun h0 => by
          rw [ENat.toNat_eq_zero] at h0
          rcases h0 with h0 | h0
          · exact h_pos_enat.ne' h0
          · exact h_fin h0
      calc Real.log (Fintype.card { p : T × T // p ∈ Q k })
        _ ≤ Real.log (((coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat : ℝ) ^ 2) := by
            refine Real.log_le_log h_card_pos ?_
            exact_mod_cast h_card_k
        _ = 2 * Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat := by
            rw [Real.log_pow]; ring
    have h_ck_eq : (c_k : ℝ) = 9 * (ε k) ^ 2 := by
      dsimp [c_k]
      exact (Real.coe_toNNReal _ (sq_nonneg _)).trans (by ring)
    calc √(2 * (c_k : ℝ) * Real.log (Fintype.card { p : T × T // p ∈ Q k }))
      _ ≤ √(2 * (9 * (ε k) ^ 2) * (2 * Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat)) := by
          rw [h_ck_eq]
          refine Real.sqrt_le_sqrt ?_
          gcongr
      _ = √((6 * ε k) ^ 2 * Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat) := by
          congr 1; ring
      _ = 6 * ε k * √(Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- Integrate `h_telescope` and combine
  have h_sup_int : Integrable (fun ω => S.sup' hS (fun t => X t ω - X t₀ ω)) P :=
    integrable_finset_sup' hS fun t _ => (hX t t₀).integrable
  have h_step_int : ∀ k ∈ Finset.Icc 1 K, Integrable
      (fun ω => Finset.univ.sup' (Finset.univ_nonempty (α := { p : T × T // p ∈ Q k }))
        (fun p => X p.1.1 ω - X p.1.2 ω)) P := fun k _ =>
    integrable_finset_sup' Finset.univ_nonempty fun p _ => (hX p.1.1 p.1.2).integrable
  have h_last_int : Integrable (fun ω => Finset.univ.sup'
      (Finset.univ_nonempty (α := { s : T // s ∈ S })) (fun s => X s.1 ω - X (π K s) ω)) P :=
    integrable_finset_sup' Finset.univ_nonempty fun s _ => (hX s.1 (π K s)).integrable
  calc ∫ ω, S.sup' hS (fun t => X t ω - X t₀ ω) ∂P
    _ ≤ ∫ ω, (∑ k ∈ Finset.Icc 1 K,
          Finset.univ.sup' (Finset.univ_nonempty (α := { p : T × T // p ∈ Q k }))
            (fun p => X p.1.1 ω - X p.1.2 ω)) +
          Finset.univ.sup' (Finset.univ_nonempty (α := { s : T // s ∈ S }))
            (fun s => X s.1 ω - X (π K s) ω) ∂P := by
        refine integral_mono h_sup_int ?_ h_telescope
        exact (integrable_finset_sum' _ h_step_int).add h_last_int
    _ = ∑ k ∈ Finset.Icc 1 K, ∫ ω, Finset.univ.sup'
          (Finset.univ_nonempty (α := { p : T × T // p ∈ Q k }))
            (fun p => X p.1.1 ω - X p.1.2 ω) ∂P +
        ∫ ω, Finset.univ.sup' (Finset.univ_nonempty (α := { s : T // s ∈ S }))
          (fun s => X s.1 ω - X (π K s) ω) ∂P := by
        rw [integral_add (integrable_finset_sum' _ h_step_int) h_last_int,
          integral_finset_sum' _ h_step_int]
    _ ≤ ∑ k ∈ Finset.Icc 1 K, 6 * ε k *
          √(Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat) + 0 :=
        add_le_add (Finset.sum_le_sum h_step_le) h_last_le
    _ = ∑ k ∈ Finset.Icc 1 K, 6 * (D * (2 : ℝ) ^ (-(k : ℤ))) *
          √(Real.log (coveringNumber (Real.toNNReal (D * (2 : ℝ) ^ (-(k : ℤ)))) (S : Set T)).toNat) := by
        simp [ε]

/-- **Dudley's entropy integral theorem**: for any nonempty finite subset `S ⊆ T` of diameter
at most `D > 0` in a totally bounded pseudo-metric space `T`, and any sub-Gaussian process `X`
on `T`, `E[sup_{t ∈ S} (X t - X t₀)] ≤ 12 * ∫ δ in Set.Ioc 0 D, √(log (coveringNumber (δ / 2) univ).toNat)`. -/
theorem dudley_entropy_integral {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [PseudoMetricSpace T]
    {X : T → Ω → ℝ}
    (hX : ∀ s t : T, HasSubgaussianMGF (fun ω => X s ω - X t ω)
      (Real.toNNReal (dist s t ^ 2)) P)
    {S : Finset T} (hS : S.Nonempty) (t₀ : T) (ht₀ : t₀ ∈ S)
    {D : ℝ} (hD : 0 < D) (hDiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D)
    (hTB : ∀ δ : ℝ, 0 < δ → coveringNumber (Real.toNNReal δ) (Set.univ : Set T) < ⊤)
    (hInt : IntegrableOn
      (fun δ : ℝ => √(Real.log (coveringNumber (Real.toNNReal (δ / 2)) (Set.univ : Set T)).toNat))
      (Set.Ioc 0 D) volume) :
    ∫ ω, S.sup' hS (fun t => X t ω - X t₀ ω) ∂P ≤
      12 * ∫ δ in Set.Ioc 0 D,
        √(Real.log (coveringNumber (Real.toNNReal (δ / 2)) (Set.univ : Set T)).toNat) := by
  -- Pick `K ≥ 1` such that `D * 2^(-K) < dist s t` for all `s ≠ t` in `S` with `dist s t ≠ 0`
  have hK_exists : ∃ K : ℕ, 1 ≤ K ∧
      ∀ s ∈ S, ∀ t ∈ S, D * (2 : ℝ) ^ (-(K : ℤ)) < dist s t ∨ dist s t = 0 := by
    let diffs : Finset ℝ := ((S ×ˢ S).image (fun p => dist p.1 p.2)).filter (fun d => 0 < d)
    by_cases h_emp : diffs.Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image diffs id h_emp
      have hm_pos : 0 < m := (Finset.mem_filter.mp hm_mem).2
      obtain ⟨K, hK_gt⟩ := exists_nat_gt (D / m)
      refine ⟨max K 1, le_max_right _ _, fun s hs t ht => ?_⟩
      by_cases hd0 : dist s t = 0
      · exact Or.inr hd0
      · left
        have hd_mem : dist s t ∈ diffs := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩,
            lt_of_le_of_ne dist_nonneg (Ne.symm hd0)⟩
        have hm_le : m ≤ dist s t := hm_min _ hd_mem
        have h_pow_ge : (D / m) < (2 : ℝ) ^ (max K 1 : ℕ) :=
          hK_gt.trans_le (by
            exact_mod_cast (le_max_left K 1).trans (Nat.lt_pow_self (by omega : 1 < 2) (n := max K 1)).le)
        have h_lt_m : D * (2 : ℝ) ^ (-(max K 1 : ℤ)) < m := by
          rw [zpow_neg, show (2 : ℝ) ^ (max K 1 : ℤ) = (2 : ℝ) ^ (max K 1 : ℕ) by norm_cast,
            ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hm_pos] at h_pow_ge
          linarith
        simpa [Nat.cast_max] using h_lt_m.trans_le hm_le
    · refine ⟨1, le_rfl, fun s hs t ht => Or.inr ?_⟩
      by_contra hd0
      have hd_pos : 0 < dist s t := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      exact h_emp ⟨dist s t, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩, hd_pos⟩⟩
  rcases hK_exists with ⟨K, hK, hK_eps⟩
  have h_chain := dudley_chaining_sum hX hS t₀ ht₀ hD hDiam K hK hK_eps
  refine h_chain.trans ?_
  let ε : ℕ → ℝ := fun k => D * (2 : ℝ) ^ (-(k : ℤ))
  let g : ℝ → ℝ := fun δ =>
    √(Real.log (coveringNumber (Real.toNNReal (δ / 2)) (Set.univ : Set T)).toNat)
  have hg_nonneg : ∀ δ, 0 ≤ g δ := fun δ => Real.sqrt_nonneg _
  have h_term_le : ∀ k ∈ Finset.Icc 1 K,
      6 * ε k * √(Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat) ≤
        12 * ∫ δ in Set.Ioc (ε (k + 1)) (ε k), g δ := by
    intro k hk
    have hε_k_pos : 0 < ε k := by positivity
    have hε_next : ε (k + 1) = ε k / 2 := by
      dsimp [ε]
      rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    have h_mono : ∀ δ ∈ Set.Ioc (ε (k + 1)) (ε k),
        √(Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat) ≤ g δ := by
      intro δ hδ
      have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hδ.1
      have h_sub_le : coveringNumber (Real.toNNReal (ε k)) (S : Set T) ≤
          coveringNumber (Real.toNNReal (δ / 2)) (Set.univ : Set T) := by
        have h1 : coveringNumber (Real.toNNReal (ε k)) (S : Set T) ≤
            coveringNumber (Real.toNNReal (ε k) / 2) (Set.univ : Set T) :=
          coveringNumber_subset_le (Set.subset_univ _)
        have h2 : coveringNumber (Real.toNNReal (ε k) / 2) (Set.univ : Set T) ≤
            coveringNumber (Real.toNNReal (δ / 2)) (Set.univ : Set T) := by
          refine coveringNumber_anti ?_
          rw [show (Real.toNNReal (ε k) / (2 : ℝ≥0)) = Real.toNNReal (ε k / 2) by
            rw [Real.toNNReal_div hε_k_pos.le]; simp]
          exact Real.toNNReal_le_toNNReal (by linarith [hδ.2])
        exact h1.trans h2
      have h_fin_univ : coveringNumber (Real.toNNReal (δ / 2)) (Set.univ : Set T) ≠ ⊤ :=
        (hTB (δ / 2) (by positivity)).ne
      have h_toNat_le : (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat ≤
          (coveringNumber (Real.toNNReal (δ / 2)) (Set.univ : Set T)).toNat :=
        ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat h_fin_univ] using h_sub_le)
      have h_S_pos : 0 < (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat := by
        have h_pos_enat : 0 < coveringNumber (Real.toNNReal (ε k)) (S : Set T) :=
          coveringNumber_pos_iff.mpr (by exact_mod_cast hS)
        have h_fin_S : coveringNumber (Real.toNNReal (ε k)) (S : Set T) ≠ ⊤ :=
          (lt_of_le_of_lt (coveringNumber_le_encard_self (S : Set T)) (by simp)).ne
        exact Nat.pos_of_ne_zero fun h0 => by
          rw [ENat.toNat_eq_zero] at h0
          rcases h0 with h0 | h0
          · exact h_pos_enat.ne' h0
          · exact h_fin_S h0
      refine Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast h_S_pos) (by exact_mod_cast h_toNat_le))
    have h_int_sub : Set.Ioc (ε (k + 1)) (ε k) ⊆ Set.Ioc 0 D := by
      intro δ hδ
      refine ⟨lt_of_le_of_lt (by positivity) hδ.1, hδ.2.trans ?_⟩
      dsimp [ε]
      exact mul_le_of_le_one_right hD.le (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
    have h_int_const : ∫ _δ in Set.Ioc (ε (k + 1)) (ε k),
        √(Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat) ≤
        ∫ δ in Set.Ioc (ε (k + 1)) (ε k), g δ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hInt.mono_set h_int_sub) measurableSet_Ioc h_mono
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [hε_next, hε_k_pos])] at h_int_const
    have h_len : ε k - ε (k + 1) = ε k / 2 := by linarith [hε_next]
    rw [h_len] at h_int_const
    linarith
  have h_sum_int : ∑ k ∈ Finset.Icc 1 K, ∫ δ in Set.Ioc (ε (k + 1)) (ε k), g δ ≤
      ∫ δ in Set.Ioc 0 D, g δ := by
    have h_disj : (Finset.Icc 1 K : Set ℕ).PairwiseDisjoint (fun k => Set.Ioc (ε (k + 1)) (ε k)) := by
      intro i hi j hj hij
      rw [Function.onFun, Set.disjoint_iff]
      intro δ ⟨hδi, hδj⟩
      rcases lt_or_gt_of_ne hij with h_lt | h_gt
      · have : ε j ≤ ε (i + 1) := by
          dsimp [ε]
          exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) hD.le
        linarith [hδi.1, hδj.2]
      · have : ε i ≤ ε (j + 1) := by
          dsimp [ε]
          exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) hD.le
        linarith [hδj.1, hδi.2]
    have h_union_sub : (⋃ k ∈ Finset.Icc 1 K, Set.Ioc (ε (k + 1)) (ε k)) ⊆ Set.Ioc 0 D := by
      refine Set.iUnion₂_subset fun k _ => fun δ hδ => ⟨lt_of_le_of_lt (by positivity) hδ.1, ?_⟩
      refine hδ.2.trans ?_
      dsimp [ε]
      exact mul_le_of_le_one_right hD.le (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
    rw [← integral_biUnion_finset (Finset.Icc 1 K) (fun _ _ => measurableSet_Ioc) h_disj
      (fun k _ => hInt.mono_set (fun δ hδ => ⟨lt_of_le_of_lt (by positivity) hδ.1,
        hδ.2.trans (mul_le_of_le_one_right hD.le (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)))⟩))]
    exact setIntegral_mono_set hInt (ae_of_all _ fun δ => hg_nonneg δ)
      (Filter.Eventually.of_forall h_union_sub)
  calc ∑ k ∈ Finset.Icc 1 K, 6 * ε k *
        √(Real.log (coveringNumber (Real.toNNReal (ε k)) (S : Set T)).toNat)
    _ ≤ ∑ k ∈ Finset.Icc 1 K, 12 * ∫ δ in Set.Ioc (ε (k + 1)) (ε k), g δ :=
        Finset.sum_le_sum h_term_le
    _ = 12 * ∑ k ∈ Finset.Icc 1 K, ∫ δ in Set.Ioc (ε (k + 1)) (ε k), g δ := by
        rw [Finset.mul_sum]
    _ ≤ 12 * ∫ δ in Set.Ioc 0 D, g δ := by gcongr

end DudleyEntropy
