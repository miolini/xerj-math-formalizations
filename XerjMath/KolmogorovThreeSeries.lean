module

public import Mathlib

/-!
# Kolmogorov's Three-Series Theorem

For a sequence of independent real random variables `X : ℕ → Ω → ℝ` on a probability space
`(Ω, μ)` and `c > 0`, let `Y n = Set.indicator {ω | |X n ω| ≤ c} (X n)` be the `c`-truncation.
We prove:
1. `kolmogorov_maximal_ineq`: For independent mean-zero `L²` variables `Z`,
   `μ {ω | ∃ k < n, ε ≤ |∑ i ∈ Finset.range (k + 1), Z i ω|} ≤ (∑ i < n, Var(Z i)) / ε²`.
2. `kolmogorov_one_series`: Independent mean-zero `L²` variables with `∑' n, Var(Z n) < ∞`
   yield an a.e. convergent series.
3. `kolmogorov_two_series`: Independent `L²` variables with convergent `∑ n, E[Y n]` and
   `∑' n, Var(Y n) < ∞` yield an a.e. convergent series.
4. `kolmogorov_reverse_maximal_ineq`: For bounded (`|W i| ≤ M`) independent mean-zero
   variables, `Var(S_n) * (1 - P(max_{k < n} |S_{k+1}| ≥ λ)) ≤ (λ + M)²`.
5. `kolmogorov_three_series` & `kolmogorov_three_series_exists`: `∑ n, X n` converges a.e. if
   and only if for every (equivalently some) `c > 0`, (i) `∑' n, P(|X n| > c) < ∞`,
   (ii) `∑ n, E[Y n]` converges, and (iii) `∑' n, Var(Y n) < ∞`.
-/

@[expose]
public section

namespace KolmogorovThreeSeries

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-- Truncation of `X n` at level `c`: `X n` on `{|X n| ≤ c}` and `0` elsewhere. -/
noncomputable def truncVar {Ω : Type*} (c : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Set.indicator {ω' | |X n ω'| ≤ c} (X n) ω

lemma measurable_truncVar {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (n : ℕ) : Measurable (truncVar c X n) :=
  (hX n).indicator (measurableSet_le (hX n).abs measurable_const)

lemma abs_truncVar_le {Ω : Type*} {c : ℝ} (hc : 0 ≤ c) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    |truncVar c X n ω| ≤ c := by
  by_cases h : |X n ω| ≤ c
  · rw [truncVar, Set.indicator_of_mem h]
    exact h
  · rw [truncVar, Set.indicator_of_notMem h, abs_zero]
    exact hc

lemma truncVar_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {c : ℝ} (hc : 0 ≤ c) {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    MemLp (truncVar c X n) 2 μ :=
  MemLp.of_bound ((measurable_truncVar c hX n).aestronglyMeasurable) c
    (ae_of_all μ fun ω => by simpa [Real.norm_eq_abs] using abs_truncVar_le hc X n ω)

private lemma iIndepFun_truncVar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ) {X : ℕ → Ω → ℝ} (_hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ) : iIndepFun (truncVar c X) μ := by
  have h_eq : truncVar c X = fun n ω => (Set.Icc (-c) c).indicator id (X n ω) := by
    ext n ω
    by_cases h : |X n ω| ≤ c
    · have h' : X n ω ∈ Set.Icc (-c) c := abs_le.mp h
      rw [truncVar, Set.indicator_of_mem h, Set.indicator_of_mem h', id_eq]
    · have h' : X n ω ∉ Set.Icc (-c) c := fun hc => h (abs_le.mpr hc)
      rw [truncVar, Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [h_eq]
  exact hX_indep.comp (fun _ => (Set.Icc (-c) c).indicator id) fun _ =>
    measurable_id.indicator measurableSet_Icc

private lemma partialSum_measurable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (k : ℕ) :
    Measurable (fun ω => ∑ i ∈ Finset.range k, Z i ω) :=
  Finset.measurable_sum _ fun i _ => hZ i

private lemma firstExit_measurableSet {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (ε : ℝ) (k : ℕ) :
    MeasurableSet {ω | (∀ j < k, |∑ i ∈ Finset.range (j + 1), Z i ω| < ε) ∧
      ε ≤ |∑ i ∈ Finset.range (k + 1), Z i ω|} := by
  have h1 : MeasurableSet {ω | ∀ j < k, |∑ i ∈ Finset.range (j + 1), Z i ω| < ε} := by
    have h_eq : {ω | ∀ j < k, |∑ i ∈ Finset.range (j + 1), Z i ω| < ε} =
        ⋂ j : Fin k, {ω | |∑ i ∈ Finset.range (j.1 + 1), Z i ω| < ε} := by
      ext ω
      simp [Fin.forall_iff]
    rw [h_eq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt (partialSum_measurable hZ (j.1 + 1)).abs measurable_const
  exact h1.inter (measurableSet_le measurable_const (partialSum_measurable hZ (k + 1)).abs)

private lemma firstExit_pairwiseDisjoint {Ω : Type*} (Z : ℕ → Ω → ℝ) (ε : ℝ) :
    Pairwise fun k₁ k₂ => Disjoint
      {ω | (∀ j < k₁, |∑ i ∈ Finset.range (j + 1), Z i ω| < ε) ∧
        ε ≤ |∑ i ∈ Finset.range (k₁ + 1), Z i ω|}
      {ω | (∀ j < k₂, |∑ i ∈ Finset.range (j + 1), Z i ω| < ε) ∧
        ε ≤ |∑ i ∈ Finset.range (k₂ + 1), Z i ω|} := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro ω h1 h2
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact not_le_of_gt (h2.1 k₁ hlt) h1.2
  · exact hne rfl
  · exact not_le_of_gt (h1.1 k₂ hgt) h2.2

private lemma firstExit_iUnion {Ω : Type*} (Z : ℕ → Ω → ℝ) (ε : ℝ) (n : ℕ) :
    (⋃ k ∈ Finset.range n,
      {ω | (∀ j < k, |∑ i ∈ Finset.range (j + 1), Z i ω| < ε) ∧
        ε ≤ |∑ i ∈ Finset.range (k + 1), Z i ω|}) =
      {ω | ∃ k < n, ε ≤ |∑ i ∈ Finset.range (k + 1), Z i ω|} := by
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨k, hk, _, hk_ge⟩
    exact ⟨k, hk, hk_ge⟩
  · rintro ⟨k, hk, hk_ge⟩
    classical
    have hex : ∃ m, ε ≤ |∑ i ∈ Finset.range (m + 1), Z i ω| := ⟨k, hk_ge⟩
    let m := Nat.find hex
    have hm_le : m ≤ k := Nat.find_le hk_ge
    refine ⟨m, lt_of_le_of_lt hm_le hk, fun j hj => ?_, Nat.find_spec hex⟩
    exact lt_of_not_ge (Nat.find_min hex hj)

private lemma indepFun_firstExit_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ) (ε : ℝ) (k n : ℕ) (hkn : k + 1 ≤ n)
    {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    let S := fun m ω => ∑ i ∈ Finset.range m, Z i ω
    let A := {ω | (∀ j < k, |S (j + 1) ω| < ε) ∧ ε ≤ |S (k + 1) ω|}
    IndepFun (fun ω => A.indicator (fun ω' => φ (S (k + 1) ω')) ω)
      (fun ω => ψ (S n ω - S (k + 1) ω)) μ := by
  intro S A
  let idxS : Finset ℕ := Finset.range (k + 1)
  let idxT : Finset ℕ := Finset.Ico (k + 1) n
  have hST : Disjoint idxS idxT := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    rw [Finset.mem_range] at hiS
    rw [Finset.mem_Ico] at hiT
    omega
  have h_ind := hZ_indep.indepFun_finset idxS idxT hST hZ_meas
  let sumPrefix : ℕ → (idxS → ℝ) → ℝ := fun m v =>
    ∑ i : idxS, if i.1 < m then v i else 0
  have h_sumPrefix_meas : ∀ m, Measurable (sumPrefix m) := fun m =>
    Finset.measurable_sum _ fun i _ => by
      split_ifs
      · exact measurable_pi_apply i
      · exact measurable_const
  let Av : Set (idxS → ℝ) :=
    {v | (∀ j < k, |sumPrefix (j + 1) v| < ε) ∧ ε ≤ |sumPrefix (k + 1) v|}
  have hAv_meas : MeasurableSet Av := by
    have h1 : MeasurableSet {v : idxS → ℝ | ∀ j < k, |sumPrefix (j + 1) v| < ε} := by
      have h_eq : {v : idxS → ℝ | ∀ j < k, |sumPrefix (j + 1) v| < ε} =
          ⋂ j : Fin k, {v | |sumPrefix (j.1 + 1) v| < ε} := by
        ext v
        simp [Fin.forall_iff]
      rw [h_eq]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt (h_sumPrefix_meas (j.1 + 1)).abs measurable_const
    exact h1.inter (measurableSet_le measurable_const (h_sumPrefix_meas (k + 1)).abs)
  have h_left_meas : Measurable (fun v : idxS → ℝ => Av.indicator (fun v' => φ (sumPrefix (k + 1) v')) v) :=
    (hφ.comp (h_sumPrefix_meas (k + 1))).indicator hAv_meas
  have h_right_meas : Measurable (fun v : idxT → ℝ => ψ (∑ i : idxT, v i)) :=
    hψ.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have h_sumPrefix_eq : ∀ m ≤ k + 1, ∀ ω, sumPrefix m (fun i : idxS => Z i.1 ω) = S m ω := by
    intro m hm ω
    simp only [sumPrefix, S]
    rw [Finset.univ_eq_attach, Finset.sum_attach idxS (fun i => if i < m then Z i ω else 0)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have h_filt : Finset.filter (· < m) idxS = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, idxS, Finset.mem_range]
      omega
    rw [h_filt]
  have h_left_eq : (fun ω => A.indicator (fun ω' => φ (S (k + 1) ω')) ω) =
      (fun v : idxS → ℝ => Av.indicator (fun v' => φ (sumPrefix (k + 1) v')) v) ∘
        (fun ω (i : idxS) => Z i.1 ω) := by
    ext ω
    have hA_iff : ω ∈ A ↔ (fun (i : idxS) => Z i.1 ω) ∈ Av := by
      simp only [A, Av, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hj => ?_, ?_⟩
        · simpa only [h_sumPrefix_eq (j + 1) (by omega) ω] using h1 j hj
        · simpa only [h_sumPrefix_eq (k + 1) le_rfl ω] using h2
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hj => ?_, ?_⟩
        · simpa only [h_sumPrefix_eq (j + 1) (by omega) ω] using h1 j hj
        · simpa only [h_sumPrefix_eq (k + 1) le_rfl ω] using h2
    by_cases hω : ω ∈ A
    · have hω' : (fun (i : idxS) => Z i.1 ω) ∈ Av := hA_iff.mp hω
      simp [Set.indicator_of_mem hω, Set.indicator_of_mem hω', h_sumPrefix_eq (k + 1) le_rfl ω]
    · have hω' : (fun (i : idxS) => Z i.1 ω) ∉ Av := fun h => hω (hA_iff.mpr h)
      simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
  have h_right_eq : (fun ω => ψ (S n ω - S (k + 1) ω)) =
      (fun v : idxT → ℝ => ψ (∑ i : idxT, v i)) ∘ (fun ω (i : idxT) => Z i.1 ω) := by
    ext ω
    simp only [Function.comp_apply, S]
    congr 1
    rw [Finset.univ_eq_attach, Finset.sum_attach idxT (fun i => Z i ω)]
    have h_split := Finset.sum_range_add_sum_Ico (fun i => Z i ω) hkn
    linarith
  rw [h_left_eq, h_right_eq]
  exact h_ind.comp h_left_meas h_right_meas

private lemma memLp_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun ω => ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (fun ω => ∑ i ∈ insert a s, f i ω) =
        fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (fun ω => ∑ i ∈ insert a s, f i ω) =
        fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (fun ω => ∑ i ∈ insert a s, f i ω) =
        fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    have h_int_s : Integrable (fun ω => ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [h_eq, integral_add (hf a (Finset.mem_insert_self a s)) h_int_s,
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma variance_sum_eq_sum_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_memLp : ∀ i, MemLp (Z i) 2 μ) (s : Finset ℕ) :
    variance (∑ i ∈ s, Z i) μ = ∑ i ∈ s, variance (Z i) μ :=
  IndepFun.variance_sum (fun i _ => hZ_memLp i) (fun _ _ _ _ hij => hZ_indep.indepFun hij)

private lemma integral_sq_eq_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_memLp : MemLp Y 2 μ)
    (hY_mean : ∫ ω, Y ω ∂μ = 0) :
    ∫ ω, Y ω ^ 2 ∂μ = variance Y μ := by
  rw [variance_eq_sub hY_memLp, hY_mean]
  simp [sq]

/-- **Kolmogorov's maximal inequality**: For independent mean-zero `L²` random variables
`Z 0, ..., Z (n - 1)` and `ε > 0`,
`μ {ω | ∃ k < n, ε ≤ |∑ i ∈ Finset.range (k + 1), Z i ω|} ≤ (∑ i ∈ Finset.range n, variance (Z i) μ) / ε²`. -/
theorem kolmogorov_maximal_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ) (hZ_memLp : ∀ i, MemLp (Z i) 2 μ)
    (hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (μ {ω | ∃ k < n, ε ≤ |∑ i ∈ Finset.range (k + 1), Z i ω|}).toReal ≤
      (∑ i ∈ Finset.range n, variance (Z i) μ) / ε ^ 2 := by
  let S : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range m, Z i ω
  let A : ℕ → Set Ω := fun k =>
    {ω | (∀ j < k, |S (j + 1) ω| < ε) ∧ ε ≤ |S (k + 1) ω|}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k => firstExit_measurableSet hZ_meas ε k
  have hA_disj : Pairwise fun k₁ k₂ => Disjoint (A k₁) (A k₂) :=
    firstExit_pairwiseDisjoint Z ε
  have hS_memLp : ∀ m, MemLp (S m) 2 μ := fun m =>
    memLp_finset_sum' _ fun i _ => hZ_memLp i
  have hS_sq_int : ∀ m, Integrable (fun ω => S m ω ^ 2) μ := fun m =>
    (hS_memLp m).integrable_sq
  have h_step : ∀ k ∈ Finset.range n,
      ε ^ 2 * (μ (A k)).toReal ≤ ∫ ω in A k, S n ω ^ 2 ∂μ := by
    intro k hk
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    have h_ind : (fun ω => (A k).indicator (S (k + 1)) ω) ⟂ᵢ[μ] (fun ω => S n ω - S (k + 1) ω) :=
      indepFun_firstExit_comp hZ_meas hZ_indep ε k n hkn measurable_id measurable_id
    have h_left_memLp : MemLp (fun ω => (A k).indicator (S (k + 1)) ω) 2 μ :=
      (hS_memLp (k + 1)).indicator (hA_meas k).nullMeasurableSet
    have h_right_memLp : MemLp (fun ω => S n ω - S (k + 1) ω) 2 μ :=
      (hS_memLp n).sub (hS_memLp (k + 1))
    have h_cross_zero : ∫ ω, (A k).indicator (S (k + 1)) ω * (S n ω - S (k + 1) ω) ∂μ = 0 := by
      rw [show ∫ ω, (A k).indicator (S (k + 1)) ω * (S n ω - S (k + 1) ω) ∂μ =
          (∫ ω, (A k).indicator (S (k + 1)) ω ∂μ) * ∫ ω, (S n ω - S (k + 1) ω) ∂μ from
        h_ind.integral_mul_eq_mul_integral h_left_memLp.aestronglyMeasurable
          h_right_memLp.aestronglyMeasurable]
      have h_rhs_zero : ∫ ω, (S n ω - S (k + 1) ω) ∂μ = 0 := by
        have h1 : Integrable (S n) μ := (hS_memLp n).integrable (by norm_num)
        have h2 : Integrable (S (k + 1)) μ := (hS_memLp (k + 1)).integrable (by norm_num)
        rw [integral_sub h1 h2]
        have hS_mean : ∀ m, ∫ ω, S m ω ∂μ = 0 := fun m => by
          simp only [S]
          rw [integral_finset_sum' _ fun i _ => (hZ_memLp i).integrable (by norm_num)]
          simp [hZ_mean]
        rw [hS_mean n, hS_mean (k + 1), sub_zero]
      rw [h_rhs_zero, mul_zero]
    have h_set_cross_zero :
        ∫ ω in A k, S (k + 1) ω * (S n ω - S (k + 1) ω) ∂μ = 0 := by
      have h_eq : (fun ω => (A k).indicator (S (k + 1)) ω * (S n ω - S (k + 1) ω)) =
          (A k).indicator (fun ω => S (k + 1) ω * (S n ω - S (k + 1) ω)) := by
        ext ω
        by_cases hω : ω ∈ A k <;> simp [hω]
      rw [← integral_indicator (hA_meas k), ← h_eq, h_cross_zero]
    have h_decomp : ∫ ω in A k, S n ω ^ 2 ∂μ =
        ∫ ω in A k, S (k + 1) ω ^ 2 ∂μ +
          2 * ∫ ω in A k, S (k + 1) ω * (S n ω - S (k + 1) ω) ∂μ +
          ∫ ω in A k, (S n ω - S (k + 1) ω) ^ 2 ∂μ := by
      have h_int1 : IntegrableOn (fun ω => S (k + 1) ω ^ 2) (A k) μ :=
        (hS_sq_int (k + 1)).integrableOn
      have h_int2 : IntegrableOn (fun ω => S (k + 1) ω * (S n ω - S (k + 1) ω)) (A k) μ :=
        (hS_memLp (k + 1)).integrable_mul h_right_memLp |>.integrableOn
      have h_int3 : IntegrableOn (fun ω => (S n ω - S (k + 1) ω) ^ 2) (A k) μ :=
        h_right_memLp.integrable_sq.integrableOn
      have h_fn : ∀ ω, S n ω ^ 2 = S (k + 1) ω ^ 2 +
          2 * (S (k + 1) ω * (S n ω - S (k + 1) ω)) + (S n ω - S (k + 1) ω) ^ 2 := fun ω => by ring
      simp_rw [h_fn]
      have h_add1 := integral_add (h_int1.add (h_int2.const_mul 2)) h_int3
      have h_add2 := integral_add h_int1 (h_int2.const_mul 2)
      have h_mul2 := integral_const_mul (μ := μ.restrict (A k)) 2
        (fun ω => S (k + 1) ω * (S n ω - S (k + 1) ω))
      dsimp only [Pi.add_apply] at h_add1 h_add2
      rw [h_add1, h_add2, h_mul2]
    have h_sq_nonneg : 0 ≤ ∫ ω in A k, (S n ω - S (k + 1) ω) ^ 2 ∂μ :=
      integral_nonneg fun ω => sq_nonneg _
    have h_eps_le : ε ^ 2 * (μ (A k)).toReal ≤ ∫ ω in A k, S (k + 1) ω ^ 2 ∂μ := by
      have h_const : ∫ _ in A k, ε ^ 2 ∂μ = ε ^ 2 * (μ (A k)).toReal := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      rw [← h_const]
      refine setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top μ (A k)).ne))
        (hS_sq_int (k + 1)).integrableOn (hA_meas k) fun ω hω => ?_
      have h_abs : ε ≤ |S (k + 1) ω| := hω.2
      nlinarith [sq_abs (S (k + 1) ω)]
    linarith
  have h_sum_le : ε ^ 2 * (μ (⋃ k ∈ Finset.range n, A k)).toReal ≤ ∫ ω, S n ω ^ 2 ∂μ := by
    have h_meas_union : (μ (⋃ k ∈ Finset.range n, A k)).toReal =
        ∑ k ∈ Finset.range n, (μ (A k)).toReal := by
      rw [measure_biUnion_finset (fun i _ j _ hij => hA_disj hij) (fun k _ => hA_meas k)]
      exact ENNReal.toReal_sum fun k _ => (measure_lt_top μ (A k)).ne
    rw [h_meas_union, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range n, ε ^ 2 * (μ (A k)).toReal
          ≤ ∑ k ∈ Finset.range n, ∫ ω in A k, S n ω ^ 2 ∂μ := Finset.sum_le_sum h_step
      _ = ∫ ω in ⋃ k ∈ Finset.range n, A k, S n ω ^ 2 ∂μ := by
        rw [integral_biUnion_finset (Finset.range n) (fun k _ => hA_meas k)
          (fun i _ j _ hij => hA_disj hij) (fun k _ => (hS_sq_int n).integrableOn)]
      _ ≤ ∫ ω, S n ω ^ 2 ∂μ :=
        setIntegral_le_integral (hS_sq_int n) (ae_of_all μ fun ω => sq_nonneg _)
  have h_union_eq : (⋃ k ∈ Finset.range n, A k) =
      {ω | ∃ k < n, ε ≤ |∑ i ∈ Finset.range (k + 1), Z i ω|} :=
    firstExit_iUnion Z ε n
  have h_var_eq : ∫ ω, S n ω ^ 2 ∂μ = ∑ i ∈ Finset.range n, variance (Z i) μ := by
    have hS_mean_n : ∫ ω, S n ω ∂μ = 0 := by
      simp only [S]
      rw [integral_finset_sum' _ fun i _ => (hZ_memLp i).integrable (by norm_num)]
      simp [hZ_mean]
    rw [integral_sq_eq_variance (hS_memLp n) hS_mean_n]
    have h_sum_fn : S n = ∑ i ∈ Finset.range n, Z i := by
      ext ω
      simp [S, Finset.sum_apply]
    rw [h_sum_fn]
    exact variance_sum_eq_sum_variance hZ_indep hZ_memLp (Finset.range n)
  rw [h_union_eq] at h_sum_le
  rw [h_var_eq] at h_sum_le
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)

/-- **Kolmogorov's one-series theorem**: If `Z : ℕ → Ω → ℝ` are independent mean-zero `L²`
random variables with `Summable (fun n => variance (Z n) μ)`, then `∑ n, Z n` converges a.e. -/
theorem kolmogorov_one_series {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ n, Measurable (Z n))
    (hZ_indep : iIndepFun Z μ) (hZ_memLp : ∀ n, MemLp (Z n) 2 μ)
    (hZ_mean : ∀ n, ∫ ω, Z n ω ∂μ = 0)
    (hZ_var : Summable fun n => variance (Z n) μ) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, Z n ω) Filter.atTop (𝓝 L) := by
  let S : ℕ → Ω → ℝ := fun N ω => ∑ n ∈ Finset.range N, Z n ω
  have h_tail_bound : ∀ (N : ℕ) {ε : ℝ}, 0 < ε →
      μ {ω | ∃ k, ε ≤ |S (N + k + 1) ω - S N ω|} ≤
        ENNReal.ofReal ((∑' k, variance (Z (N + k)) μ) / ε ^ 2) := by
    intro N ε hε
    let Z' : ℕ → Ω → ℝ := fun k => Z (N + k)
    have hZ'_indep : iIndepFun Z' μ := hZ_indep.precomp (fun _ _ h => by omega)
    have h_mono : ∀ m : ℕ,
        μ {ω | ∃ k < m, ε ≤ |∑ i ∈ Finset.range (k + 1), Z' i ω|} ≤
          ENNReal.ofReal ((∑' k, variance (Z' k) μ) / ε ^ 2) := by
      intro m
      have h_ineq := kolmogorov_maximal_ineq (fun i => hZ_meas (N + i)) hZ'_indep
        (fun i => hZ_memLp (N + i)) (fun i => hZ_mean (N + i)) hε m
      have h_sum_le : ∑ i ∈ Finset.range m, variance (Z' i) μ ≤ ∑' k, variance (Z' k) μ := by
        have h_summ : Summable fun k => variance (Z' k) μ :=
          hZ_var.comp_injective (fun _ _ h => by omega)
        exact h_summ.sum_le_tsum (Finset.range m) (fun _ _ => variance_nonneg _ _)
      have h_le : (μ {ω | ∃ k < m, ε ≤ |∑ i ∈ Finset.range (k + 1), Z' i ω|}).toReal ≤
          (∑' k, variance (Z' k) μ) / ε ^ 2 :=
        h_ineq.trans (div_le_div_of_nonneg_right h_sum_le (sq_nonneg ε))
      rw [← ENNReal.ofReal_toReal (measure_lt_top μ _).ne]
      exact ENNReal.ofReal_le_ofReal h_le
    have h_union : {ω | ∃ k, ε ≤ |S (N + k + 1) ω - S N ω|} =
        ⋃ m : ℕ, {ω | ∃ k < m, ε ≤ |∑ i ∈ Finset.range (k + 1), Z' i ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Z']
      have h_sub_eq : ∀ k, ∑ i ∈ Finset.range (N + k + 1), Z i ω - ∑ i ∈ Finset.range N, Z i ω =
          ∑ i ∈ Finset.range (k + 1), Z (N + i) ω := fun k => by
        rw [show N + k + 1 = N + (k + 1) by omega, Finset.sum_range_add]
        ring
      simp_rw [h_sub_eq]
      exact ⟨fun ⟨k, hk⟩ => ⟨k + 1, k, Nat.lt_succ_self k, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
    rw [h_union]
    have h_dir : Monotone fun m : ℕ =>
        {ω | ∃ k < m, ε ≤ |∑ i ∈ Finset.range (k + 1), Z' i ω|} := by
      intro m₁ m₂ hm ω ⟨k, hk, h⟩
      exact ⟨k, lt_of_lt_of_le hk hm, h⟩
    rw [h_dir.measure_iUnion]
    exact iSup_le h_mono
  have h_cauchy : ∀ᵐ ω ∂μ, CauchySeq (fun N => S N ω) := by
    let bad : ℕ → Set Ω := fun p =>
      ⋂ N : ℕ, {ω | ∃ k, (1 / (2 * ((p : ℝ) + 1))) ≤ |S (N + k + 1) ω - S N ω|}
    have h_bad_zero : ∀ p : ℕ, μ (bad p) = 0 := by
      intro p
      let ε : ℝ := 1 / (2 * ((p : ℝ) + 1))
      have hε : 0 < ε := by positivity
      have h_le : ∀ N : ℕ, μ (bad p) ≤
          ENNReal.ofReal ((∑' k, variance (Z (N + k)) μ) / ε ^ 2) := fun N =>
        (measure_mono (Set.iInter_subset _ N)).trans (h_tail_bound N hε)
      have h_tendsto : Filter.Tendsto
          (fun N => ENNReal.ofReal ((∑' k, variance (Z (N + k)) μ) / ε ^ 2))
          Filter.atTop (𝓝 0) := by
        have h_sum_lim := hZ_var.hasSum.tendsto_sum_nat
        have h_tsum_eq : (fun N => ∑' k, variance (Z (N + k)) μ) =
            fun N => (∑' i, variance (Z i) μ) - ∑ i ∈ Finset.range N, variance (Z i) μ := by
          ext N
          have h_add := hZ_var.sum_add_tsum_nat_add N
          have h_comm : ∑' k, variance (Z (N + k)) μ = ∑' k, variance (Z (k + N)) μ :=
            tsum_congr fun k => by rw [Nat.add_comm]
          linarith
        have h_tsum_zero : Filter.Tendsto (fun N => ∑' k, variance (Z (N + k)) μ)
            Filter.atTop (𝓝 0) := by
          rw [h_tsum_eq]
          have h_sub := (tendsto_const_nhds (x := ∑' i, variance (Z i) μ)).sub h_sum_lim
          simpa [sub_self] using h_sub
        have h_div_zero : Filter.Tendsto (fun N => (∑' k, variance (Z (N + k)) μ) / ε ^ 2)
            Filter.atTop (𝓝 0) := by
          simpa using h_tsum_zero.div_const (ε ^ 2)
        have h_comp := (ENNReal.continuous_ofReal.tendsto 0).comp h_div_zero
        simpa [Function.comp_def, ENNReal.ofReal_zero] using h_comp
      exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h_tendsto h_le) bot_le
    have h_Union_zero : μ (⋃ p : ℕ, bad p) = 0 := measure_iUnion_null h_bad_zero
    rw [ae_iff]
    refine measure_mono_null (fun ω h_not_cauchy => ?_) h_Union_zero
    rw [Set.mem_ofPred_eq, Metric.cauchySeq_iff] at h_not_cauchy
    push Not at h_not_cauchy
    obtain ⟨δ, hδ_pos, hδ⟩ := h_not_cauchy
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt hδ_pos
    rw [Set.mem_iUnion]
    refine ⟨p, Set.mem_iInter.mpr fun N => ?_⟩
    obtain ⟨m, hm, n, hn, hmn⟩ := hδ N
    have h_tri : ∀ a b, N ≤ a → N ≤ b → δ ≤ dist (S a ω) (S b ω) →
        ∃ k, 1 / (2 * ((p : ℝ) + 1)) ≤ |S (N + k + 1) ω - S N ω| := by
      intro a b ha hb hab
      have h_le : δ ≤ |S a ω - S N ω| + |S b ω - S N ω| := by
        rw [Real.dist_eq] at hab
        calc
          δ ≤ |S a ω - S b ω| := hab
          _ = |(S a ω - S N ω) - (S b ω - S N ω)| := by ring_nf
          _ ≤ |S a ω - S N ω| + |S b ω - S N ω| := abs_sub _ _
      have h_half : 1 / (2 * ((p : ℝ) + 1)) ≤ |S a ω - S N ω| ∨
          1 / (2 * ((p : ℝ) + 1)) ≤ |S b ω - S N ω| := by
        by_contra h_both
        push Not at h_both
        have h1 : 1 / ((p : ℝ) + 1) < δ := hp
        have h_two : 2 * (1 / (2 * ((p : ℝ) + 1))) = 1 / ((p : ℝ) + 1) := by field_simp
        linarith
      rcases h_half with ha_ge | hb_ge
      · have ha_ne : a ≠ N := by
          intro h_eq
          subst h_eq
          simp only [sub_self, abs_zero] at ha_ge
          linarith [show (0 : ℝ) < 1 / (2 * ((p : ℝ) + 1)) by positivity]
        refine ⟨a - N - 1, ?_⟩
        rwa [show N + (a - N - 1) + 1 = a by omega]
      · have hb_ne : b ≠ N := by
          intro h_eq
          subst h_eq
          simp only [sub_self, abs_zero] at hb_ge
          linarith [show (0 : ℝ) < 1 / (2 * ((p : ℝ) + 1)) by positivity]
        refine ⟨b - N - 1, ?_⟩
        rwa [show N + (b - N - 1) + 1 = b by omega]
    exact h_tri m n hm hn hmn
  filter_upwards [h_cauchy] with ω hω
  exact cauchySeq_tendsto_of_complete hω

/-- **Kolmogorov's two-series theorem**: If `Y : ℕ → Ω → ℝ` are independent `L²` random
variables such that `∑ n, ∫ ω, Y n ω ∂μ` converges and `Summable (fun n => variance (Y n) μ)`,
then `∑ n, Y n` converges a.e. -/
theorem kolmogorov_two_series {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y μ) (hY_memLp : ∀ n, MemLp (Y n) 2 μ)
    {L₀ : ℝ} (hY_mean_conv : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ∫ ω, Y n ω ∂μ)
      Filter.atTop (𝓝 L₀))
    (hY_var : Summable fun n => variance (Y n) μ) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, Y n ω) Filter.atTop (𝓝 L) := by
  let Z : ℕ → Ω → ℝ := fun n ω => Y n ω - ∫ ω', Y n ω' ∂μ
  have hZ_meas : ∀ n, Measurable (Z n) := fun n => (hY_meas n).sub measurable_const
  have hZ_indep : iIndepFun Z μ :=
    hY_indep.comp (fun n x => x - ∫ ω', Y n ω' ∂μ) fun n => measurable_id.sub measurable_const
  have hZ_memLp : ∀ n, MemLp (Z n) 2 μ := fun n =>
    (hY_memLp n).sub (memLp_const _)
  have hZ_mean : ∀ n, ∫ ω, Z n ω ∂μ = 0 := fun n => by
    simp only [Z]
    rw [integral_sub ((hY_memLp n).integrable (by norm_num)) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hZ_var : Summable fun n => variance (Z n) μ := by
    have h_eq : (fun n => variance (Z n) μ) = fun n => variance (Y n) μ := by
      ext n
      exact variance_sub_const (hY_meas n).aestronglyMeasurable (∫ ω', Y n ω' ∂μ)
    rwa [h_eq]
  have hZ_conv := kolmogorov_one_series hZ_meas hZ_indep hZ_memLp hZ_mean hZ_var
  filter_upwards [hZ_conv] with ω ⟨L₁, hL₁⟩
  refine ⟨L₁ + L₀, ?_⟩
  have h_sum_eq : (fun N => ∑ n ∈ Finset.range N, Y n ω) =
      fun N => (∑ n ∈ Finset.range N, Z n ω) + ∑ n ∈ Finset.range N, ∫ ω', Y n ω' ∂μ := by
    ext N
    simp [Z, Finset.sum_sub_distrib]
  rw [h_sum_eq]
  exact hL₁.add hY_mean_conv

/-- **Reverse Kolmogorov maximal inequality** for bounded independent mean-zero random
variables: if `|W i| ≤ M` a.e., then for any `λ > 0` and `n : ℕ`,
`variance (∑ i ∈ Finset.range n, W i) μ * (1 - (μ {ω | ∃ k < n, lam ≤ |∑ i ∈ Finset.range (k + 1), W i ω|}).toReal) ≤ (lam + M) ^ 2`. -/
theorem kolmogorov_reverse_maximal_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ} (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : iIndepFun W μ) {M : ℝ} (hM : 0 ≤ M)
    (hW_bound : ∀ i, ∀ᵐ ω ∂μ, |W i ω| ≤ M)
    (hW_mean : ∀ i, ∫ ω, W i ω ∂μ = 0) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    variance (∑ i ∈ Finset.range n, W i) μ *
        (1 - (μ {ω | ∃ k < n, lam ≤ |∑ i ∈ Finset.range (k + 1), W i ω|}).toReal) ≤
      (lam + M) ^ 2 := by
  have hW_memLp : ∀ i, MemLp (W i) 2 μ := fun i =>
    MemLp.of_bound (hW_meas i).aestronglyMeasurable M
      (by filter_upwards [hW_bound i] with ω hω; simpa [Real.norm_eq_abs] using hω)
  let S : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range m, W i ω
  let A : ℕ → Set Ω := fun k =>
    {ω | (∀ j < k, |S (j + 1) ω| < lam) ∧ lam ≤ |S (k + 1) ω|}
  let U : Set Ω := ⋃ k ∈ Finset.range n, A k
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k => firstExit_measurableSet hW_meas lam k
  have hA_disj : Pairwise fun k₁ k₂ => Disjoint (A k₁) (A k₂) :=
    firstExit_pairwiseDisjoint W lam
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion (Finset.range n) fun k _ => hA_meas k
  have hS_memLp : ∀ m, MemLp (S m) 2 μ := fun m => memLp_finset_sum' _ fun i _ => hW_memLp i
  have hS_sq_int : ∀ m, Integrable (fun ω => S m ω ^ 2) μ := fun m => (hS_memLp m).integrable_sq
  have hS_mean : ∀ m, ∫ ω, S m ω ∂μ = 0 := fun m => by
    simp only [S]
    rw [integral_finset_sum' _ fun i _ => (hW_memLp i).integrable (by norm_num)]
    simp [hW_mean]
  have h_var_Sn : variance (∑ i ∈ Finset.range n, W i) μ = ∫ ω, S n ω ^ 2 ∂μ := by
    have h_fn : ∑ i ∈ Finset.range n, W i = S n := by ext ω; simp [S, Finset.sum_apply]
    rw [h_fn, integral_sq_eq_variance (hS_memLp n) (hS_mean n)]
  have h_step : ∀ k ∈ Finset.range n,
      ∫ ω in A k, S n ω ^ 2 ∂μ ≤
        ((lam + M) ^ 2 + variance (∑ i ∈ Finset.range n, W i) μ) * (μ (A k)).toReal := by
    intro k hk
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    have h_ind_cross : (fun ω => (A k).indicator (S (k + 1)) ω) ⟂ᵢ[μ] (fun ω => S n ω - S (k + 1) ω) :=
      indepFun_firstExit_comp hW_meas hW_indep lam k n hkn measurable_id measurable_id
    have h_left_memLp : MemLp (fun ω => (A k).indicator (S (k + 1)) ω) 2 μ :=
      (hS_memLp (k + 1)).indicator (hA_meas k).nullMeasurableSet
    have h_right_memLp : MemLp (fun ω => S n ω - S (k + 1) ω) 2 μ :=
      (hS_memLp n).sub (hS_memLp (k + 1))
    have h_set_cross_zero :
        ∫ ω in A k, S (k + 1) ω * (S n ω - S (k + 1) ω) ∂μ = 0 := by
      have h_rhs_zero : ∫ ω, (S n ω - S (k + 1) ω) ∂μ = 0 := by
        rw [integral_sub ((hS_memLp n).integrable (by norm_num))
          ((hS_memLp (k + 1)).integrable (by norm_num)),
          hS_mean n, hS_mean (k + 1), sub_zero]
      have h_cross_zero : ∫ ω, (A k).indicator (S (k + 1)) ω * (S n ω - S (k + 1) ω) ∂μ = 0 := by
        rw [show ∫ ω, (A k).indicator (S (k + 1)) ω * (S n ω - S (k + 1) ω) ∂μ =
            (∫ ω, (A k).indicator (S (k + 1)) ω ∂μ) * ∫ ω, (S n ω - S (k + 1) ω) ∂μ from
          h_ind_cross.integral_mul_eq_mul_integral h_left_memLp.aestronglyMeasurable
            h_right_memLp.aestronglyMeasurable, h_rhs_zero, mul_zero]
      have h_eq : (fun ω => (A k).indicator (S (k + 1)) ω * (S n ω - S (k + 1) ω)) =
          (A k).indicator (fun ω => S (k + 1) ω * (S n ω - S (k + 1) ω)) := by
        ext ω
        by_cases hω : ω ∈ A k <;> simp [hω]
      rw [← integral_indicator (hA_meas k), ← h_eq, h_cross_zero]
    have h_decomp : ∫ ω in A k, S n ω ^ 2 ∂μ =
        ∫ ω in A k, S (k + 1) ω ^ 2 ∂μ + ∫ ω in A k, (S n ω - S (k + 1) ω) ^ 2 ∂μ := by
      have h_int1 : IntegrableOn (fun ω => S (k + 1) ω ^ 2) (A k) μ :=
        (hS_sq_int (k + 1)).integrableOn
      have h_int2 : IntegrableOn (fun ω => S (k + 1) ω * (S n ω - S (k + 1) ω)) (A k) μ :=
        (hS_memLp (k + 1)).integrable_mul h_right_memLp |>.integrableOn
      have h_int3 : IntegrableOn (fun ω => (S n ω - S (k + 1) ω) ^ 2) (A k) μ :=
        h_right_memLp.integrable_sq.integrableOn
      have h_fn : ∀ ω, S n ω ^ 2 = S (k + 1) ω ^ 2 +
          2 * (S (k + 1) ω * (S n ω - S (k + 1) ω)) + (S n ω - S (k + 1) ω) ^ 2 := fun ω => by ring
      simp_rw [h_fn]
      have h_add1 := integral_add (h_int1.add (h_int2.const_mul 2)) h_int3
      have h_add2 := integral_add h_int1 (h_int2.const_mul 2)
      have h_mul2 := integral_const_mul (μ := μ.restrict (A k)) 2
        (fun ω => S (k + 1) ω * (S n ω - S (k + 1) ω))
      dsimp only [Pi.add_apply] at h_add1 h_add2
      rw [h_add1, h_add2, h_mul2, h_set_cross_zero, mul_zero, add_zero]
    have h_sk1_bound : ∫ ω in A k, S (k + 1) ω ^ 2 ∂μ ≤ (lam + M) ^ 2 * (μ (A k)).toReal := by
      have h_ae : ∀ᵐ ω ∂μ.restrict (A k), S (k + 1) ω ^ 2 ≤ (lam + M) ^ 2 := by
        have h_wk : ∀ᵐ ω ∂μ.restrict (A k), |W k ω| ≤ M := ae_restrict_of_ae (hW_bound k)
        filter_upwards [ae_restrict_mem (hA_meas k), h_wk] with ω hω hwk
        have h_prev : |S k ω| ≤ lam := by
          rcases k with _ | k'
          · simp [S, hlam.le]
          · exact (hω.1 k' (Nat.lt_succ_self k')).le
        have h_step_eq : S (k + 1) ω = S k ω + W k ω := by
          simp [S, Finset.sum_range_succ]
        have h_abs_le : |S (k + 1) ω| ≤ lam + M := by
          rw [h_step_eq]
          exact (abs_add_le _ _).trans (add_le_add h_prev hwk)
        nlinarith [sq_abs (S (k + 1) ω), abs_nonneg (S (k + 1) ω), hM, hlam]
      calc
        ∫ ω in A k, S (k + 1) ω ^ 2 ∂μ ≤ ∫ _ in A k, (lam + M) ^ 2 ∂μ :=
          integral_mono_ae (hS_sq_int (k + 1)).integrableOn
            (integrableOn_const (hs := (measure_lt_top μ (A k)).ne)) h_ae
        _ = (lam + M) ^ 2 * (μ (A k)).toReal := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    have h_tail_bound :
        ∫ ω in A k, (S n ω - S (k + 1) ω) ^ 2 ∂μ ≤
          variance (∑ i ∈ Finset.range n, W i) μ * (μ (A k)).toReal := by
      have h_ind_sq : (fun ω => (A k).indicator (fun _ => (1 : ℝ)) ω) ⟂ᵢ[μ]
          (fun ω => (S n ω - S (k + 1) ω) ^ 2) :=
        indepFun_firstExit_comp hW_meas hW_indep lam k n hkn
          measurable_const (measurable_id.pow_const 2)
      have h_ind_eq : ∫ ω in A k, (S n ω - S (k + 1) ω) ^ 2 ∂μ =
          (μ (A k)).toReal * ∫ ω, (S n ω - S (k + 1) ω) ^ 2 ∂μ := by
        have h1_memLp : MemLp (fun ω => (A k).indicator (fun _ => (1 : ℝ)) ω) 2 μ :=
          (memLp_const 1).indicator (hA_meas k).nullMeasurableSet
        have h_mul := h_ind_sq.integral_mul_eq_mul_integral h1_memLp.aestronglyMeasurable
          h_right_memLp.integrable_sq.aestronglyMeasurable
        have h_lhs : ∫ ω, (A k).indicator (fun _ => (1 : ℝ)) ω * (S n ω - S (k + 1) ω) ^ 2 ∂μ =
            ∫ ω in A k, (S n ω - S (k + 1) ω) ^ 2 ∂μ := by
          have h_eq : (fun ω => (A k).indicator (fun _ => (1 : ℝ)) ω * (S n ω - S (k + 1) ω) ^ 2) =
              (A k).indicator (fun ω => (S n ω - S (k + 1) ω) ^ 2) := by
            ext ω
            by_cases hω : ω ∈ A k <;> simp [hω]
          rw [h_eq, integral_indicator (hA_meas k)]
        have h_ind_one : ∫ ω, (A k).indicator (fun _ => (1 : ℝ)) ω ∂μ = (μ (A k)).toReal := by
          rw [integral_indicator (hA_meas k), setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def]
        dsimp only [Pi.mul_apply] at h_mul
        rw [← h_lhs, h_mul, h_ind_one]
      have h_var_tail : ∫ ω, (S n ω - S (k + 1) ω) ^ 2 ∂μ ≤
          variance (∑ i ∈ Finset.range n, W i) μ := by
        have h_tail_fn : (fun ω => S n ω - S (k + 1) ω) = ∑ i ∈ Finset.Ico (k + 1) n, W i := by
          ext ω
          simp only [S, Finset.sum_apply]
          linarith [Finset.sum_range_add_sum_Ico (fun i => W i ω) hkn]
        have h_tail_mean : ∫ ω, (S n ω - S (k + 1) ω) ∂μ = 0 := by
          rw [integral_sub ((hS_memLp n).integrable (by norm_num))
            ((hS_memLp (k + 1)).integrable (by norm_num)),
            hS_mean n, hS_mean (k + 1), sub_zero]
        rw [integral_sq_eq_variance h_right_memLp h_tail_mean, h_tail_fn,
          variance_sum_eq_sum_variance hW_indep hW_memLp (Finset.Ico (k + 1) n),
          variance_sum_eq_sum_variance hW_indep hW_memLp (Finset.range n)]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
          (fun _ _ _ => variance_nonneg _ _)
      rw [h_ind_eq]
      calc
        (μ (A k)).toReal * ∫ ω, (S n ω - S (k + 1) ω) ^ 2 ∂μ
            ≤ (μ (A k)).toReal * variance (∑ i ∈ Finset.range n, W i) μ :=
          mul_le_mul_of_nonneg_left h_var_tail ENNReal.toReal_nonneg
        _ = variance (∑ i ∈ Finset.range n, W i) μ * (μ (A k)).toReal := mul_comm _ _
    linarith
  have hU_bound : ∫ ω in U, S n ω ^ 2 ∂μ ≤
      ((lam + M) ^ 2 + variance (∑ i ∈ Finset.range n, W i) μ) * (μ U).toReal := by
    have h_meas_union : (μ U).toReal = ∑ k ∈ Finset.range n, (μ (A k)).toReal := by
      rw [show U = ⋃ k ∈ Finset.range n, A k from rfl,
        measure_biUnion_finset (fun i _ j _ hij => hA_disj hij) (fun k _ => hA_meas k)]
      exact ENNReal.toReal_sum fun k _ => (measure_lt_top μ (A k)).ne
    rw [h_meas_union, Finset.mul_sum, show U = ⋃ k ∈ Finset.range n, A k from rfl,
      integral_biUnion_finset (Finset.range n) (fun k _ => hA_meas k)
        (fun i _ j _ hij => hA_disj hij) (fun k _ => (hS_sq_int n).integrableOn)]
    exact Finset.sum_le_sum h_step
  have hUc_bound : ∫ ω in Uᶜ, S n ω ^ 2 ∂μ ≤ (lam + M) ^ 2 * (μ Uᶜ).toReal := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [S, mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg]
    · have h_const : ∫ _ in Uᶜ, (lam + M) ^ 2 ∂μ = (lam + M) ^ 2 * (μ Uᶜ).toReal := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      rw [← h_const]
      refine setIntegral_mono_on (hS_sq_int n).integrableOn
        (integrableOn_const (hs := (measure_lt_top μ Uᶜ).ne)) hU_meas.compl fun ω hω => ?_
      have h_not_in : ω ∉ {ω' | ∃ k < n, lam ≤ |S (k + 1) ω'|} := by
        rwa [← firstExit_iUnion W lam n]
      have h_lt : |S n ω| < lam := by
        by_contra h_ge
        push Not at h_ge
        exact h_not_in ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos,
          by rwa [Nat.sub_add_cancel hn_pos]⟩
      nlinarith [sq_abs (S n ω), abs_nonneg (S n ω), hM, hlam]
  have h_compl_meas : (μ Uᶜ).toReal = 1 - (μ U).toReal := by
    rw [measure_compl hU_meas (measure_lt_top μ U).ne, measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  have h_total : ∫ ω, S n ω ^ 2 ∂μ = ∫ ω in U, S n ω ^ 2 ∂μ + ∫ ω in Uᶜ, S n ω ^ 2 ∂μ :=
    (integral_add_compl hU_meas (hS_sq_int n)).symm
  rw [← h_var_Sn] at h_total
  have hU_eq : U = {ω | ∃ k < n, lam ≤ |∑ i ∈ Finset.range (k + 1), W i ω|} :=
    firstExit_iUnion W lam n
  rw [← hU_eq]
  rw [h_compl_meas] at hUc_bound
  linarith

/-- Backward direction of **Kolmogorov's three-series theorem**: if for some `c > 0`,
(i) `∑' n, (μ {ω | c < |X n ω|}).toReal < ∞`, (ii) `∑ n, ∫ ω, truncVar c X n ω ∂μ` converges,
and (iii) `∑' n, variance (truncVar c X n) μ < ∞`, then `∑ n, X n` converges a.e. -/
theorem kolmogorov_three_series_backward {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ) {c : ℝ} (hc : 0 < c)
    (h_tail : Summable fun n => (μ {ω | c < |X n ω|}).toReal)
    {L₀ : ℝ} (h_mean : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ∫ ω, truncVar c X n ω ∂μ)
      Filter.atTop (𝓝 L₀))
    (h_var : Summable fun n => variance (truncVar c X n) μ) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, X n ω) Filter.atTop (𝓝 L) := by
  have hY_conv := kolmogorov_two_series (measurable_truncVar c hX_meas)
    (iIndepFun_truncVar c hX_meas hX_indep)
    (fun n => truncVar_memLp hc.le hX_meas n) h_mean h_var
  have h_tail_ennreal : ∑' n, μ {ω | c < |X n ω|} ≠ ∞ := by
    have h_eq : (fun n => μ {ω | c < |X n ω|}) =
        fun n => ENNReal.ofReal (μ {ω | c < |X n ω|}).toReal := by
      ext n
      rw [ENNReal.ofReal_toReal (measure_lt_top μ _).ne]
    rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) h_tail]
    exact ENNReal.ofReal_ne_top
  have h_bc : ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, |X n ω| ≤ c := by
    have h_null := measure_limsup_atTop_eq_zero h_tail_ennreal
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at h_null
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h_null
    simp only [Set.mem_ofPred_eq, Filter.not_eventually, not_le, Filter.frequently_atTop] at hω
    simpa only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, exists_prop] using hω
  filter_upwards [hY_conv, h_bc] with ω ⟨L, hL⟩ h_ev
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N₀, hN₀⟩ := h_ev
  let diff : ℝ := ∑ n ∈ Finset.range N₀, (X n ω - truncVar c X n ω)
  refine ⟨L + diff, ?_⟩
  have h_eventually_eq : ∀ᶠ N in Filter.atTop,
      ∑ n ∈ Finset.range N, X n ω = (∑ n ∈ Finset.range N, truncVar c X n ω) + diff := by
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN => ?_⟩
    have h_split_X := Finset.sum_range_add_sum_Ico (fun n => X n ω) hN
    have h_split_Y := Finset.sum_range_add_sum_Ico (fun n => truncVar c X n ω) hN
    have h_ico : ∑ n ∈ Finset.Ico N₀ N, X n ω = ∑ n ∈ Finset.Ico N₀ N, truncVar c X n ω := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have h_le : |X n ω| ≤ c := hN₀ n (Finset.mem_Ico.mp hn).1
      rw [truncVar, Set.indicator_of_mem h_le]
    simp only [diff, Finset.sum_sub_distrib]
    linarith
  exact (hL.add_const diff).congr' (h_eventually_eq.mono fun _ h => h.symm)

private lemma iIndepFun_prod_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y μ) :
    iIndepFun (fun n (ω : Ω × Ω) => Y n ω.1 - Y n ω.2) (μ.prod μ) := by
  let W : ℕ → Ω × Ω → ℝ := fun n ω => Y n ω.1 - Y n ω.2
  have hW_meas : ∀ n, Measurable (W n) := fun n =>
    (hY_meas n).comp measurable_fst |>.sub ((hY_meas n).comp measurable_snd)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s U hU
  have h_inter_meas : MeasurableSet (⋂ i ∈ s, W i ⁻¹' U i) :=
    MeasurableSet.biInter (Finset.countable_toSet s) fun i hi =>
      MeasurableSet.preimage (hU i hi) (hW_meas i)
  rw [Measure.prod_apply h_inter_meas]
  have h_inner : ∀ ω₁ : Ω,
      μ (Prod.mk ω₁ ⁻¹' ⋂ i ∈ s, W i ⁻¹' U i) =
        ∏ i ∈ s, μ {ω₂ | Y i ω₁ - Y i ω₂ ∈ U i} := by
    intro ω₁
    have h_eq : (Prod.mk ω₁ ⁻¹' ⋂ i ∈ s, W i ⁻¹' U i) =
        ⋂ i ∈ s, Y i ⁻¹' ((fun y => Y i ω₁ - y) ⁻¹' U i) := by
      ext ω₂
      simp [W]
    rw [h_eq]
    exact hY_indep.measure_inter_preimage_eq_mul s fun i hi =>
      (hU i hi).preimage (measurable_const.sub measurable_id)
  simp_rw [h_inner]
  let g : ℕ → ℝ → ℝ≥0∞ := fun i x => μ {ω₂ | x - Y i ω₂ ∈ U i}
  have hg_meas : ∀ i ∈ s, Measurable (g i) := fun i hi => by
    have h_set_meas : MeasurableSet {p : ℝ × Ω | p.1 - Y i p.2 ∈ U i} :=
      MeasurableSet.preimage (hU i hi) (measurable_fst.sub ((hY_meas i).comp measurable_snd))
    exact measurable_measure_prodMk_left h_set_meas
  have h_prod_eq :
      ∫⁻ ω₁, (∏ i ∈ s, g i (Y i ω₁)) ∂μ = ∏ i ∈ s, ∫⁻ ω₁, g i (Y i ω₁) ∂μ := by
    classical
    have h_ind : iIndepFun (fun i ω₁ => if i ∈ s then g i (Y i ω₁) else 0) μ :=
      hY_indep.comp (fun i x => if i ∈ s then g i x else 0) fun i => by
        split_ifs with hi
        · exact hg_meas i hi
        · exact measurable_const
    have h_lhs : (fun ω₁ => ∏ i ∈ s, g i (Y i ω₁)) =
        fun ω₁ => ∏ i ∈ s, (if i ∈ s then g i (Y i ω₁) else 0) := by
      ext ω₁
      refine Finset.prod_congr rfl fun i hi => by simp [hi]
    rw [h_lhs]
    have h_int := lintegral_prod_eq_prod_lintegral_of_indepFun s
      (fun i ω₁ => if i ∈ s then g i (Y i ω₁) else 0) h_ind fun i => by
        split_ifs with hi
        · exact (hg_meas i hi).comp (hY_meas i)
        · exact measurable_const
    rw [h_int]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [hi]
  calc
    ∫⁻ ω₁, (∏ i ∈ s, μ {ω₂ | Y i ω₁ - Y i ω₂ ∈ U i}) ∂μ
        = ∫⁻ ω₁, (∏ i ∈ s, g i (Y i ω₁)) ∂μ := rfl
    _ = ∏ i ∈ s, ∫⁻ ω₁, g i (Y i ω₁) ∂μ := h_prod_eq
    _ = ∏ i ∈ s, (μ.prod μ) (W i ⁻¹' U i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Measure.prod_apply ((hU i hi).preimage (hW_meas i))]
      rfl

/-- Forward direction of **Kolmogorov's three-series theorem**: if `∑ n, X n` converges a.e.,
then for every `c > 0`, (i) `∑' n, (μ {ω | c < |X n ω|}).toReal < ∞`,
(ii) `∑ n, ∫ ω, truncVar c X n ω ∂μ` converges, and (iii) `∑' n, variance (truncVar c X n) μ < ∞`. -/
theorem kolmogorov_three_series_forward {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_conv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, X n ω)
      Filter.atTop (𝓝 L))
    {c : ℝ} (hc : 0 < c) :
    Summable (fun n => (μ {ω | c < |X n ω|}).toReal) ∧
      (∃ L₀ : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ∫ ω, truncVar c X n ω ∂μ)
        Filter.atTop (𝓝 L₀)) ∧
      Summable (fun n => variance (truncVar c X n) μ) := by
  -- Step 1: `(i)` via second Borel-Cantelli
  have hX_to_zero : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => X n ω) Filter.atTop (𝓝 0) := by
    filter_upwards [hX_conv] with ω ⟨L, hL⟩
    have h_shift : Filter.Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), X k ω) Filter.atTop (𝓝 L) :=
      hL.comp (Filter.tendsto_add_atTop_nat 1)
    have h_eq : (fun n => X n ω) =
        fun n => (∑ k ∈ Finset.range (n + 1), X k ω) - ∑ k ∈ Finset.range n, X k ω := by
      ext n
      rw [Finset.sum_range_succ]
      ring
    rw [h_eq]
    simpa [sub_self] using h_shift.sub hL
  have h_ev_le : ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, |X n ω| ≤ c := by
    filter_upwards [hX_to_zero] with ω hω
    have h_abs : Filter.Tendsto (fun n => |X n ω|) Filter.atTop (𝓝 0) := by
      simpa using hω.abs
    exact h_abs.eventually (Iic_mem_nhds hc)
  have h_tail_ne_top : ∑' n, μ {ω | c < |X n ω|} ≠ ∞ := by
    intro h_top
    let s : ℕ → Set Ω := fun n => {ω | c < |X n ω|}
    have hs_meas : ∀ n, MeasurableSet (s n) := fun n =>
      measurableSet_lt measurable_const (hX_meas n).abs
    have hs_indep : iIndepSet s μ := by
      rw [iIndepSet_iff]
      intro s' f hf
      refine (iIndep_iff _ _).1 ((iIndepFun_iff_iIndep _ _ _).1 hX_indep) s' fun n hn => ?_
      exact MeasurableSpace.generateFrom_le (fun u hu => by
        rcases hu with rfl
        exact ⟨{x : ℝ | c < |x|}, measurableSet_lt measurable_const measurable_abs, rfl⟩) _ (hf n hn)
    have h_one : μ (Filter.limsup s Filter.atTop) = 1 :=
      ProbabilityTheory.measure_limsup_eq_one hs_meas hs_indep h_top
    have h_zero : μ (Filter.limsup s Filter.atTop) = 0 := by
      rw [ae_iff] at h_ev_le
      refine measure_mono_null (fun ω hω => ?_) h_ev_le
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
      simpa [s] using hω
    have h_eq : (1 : ℝ≥0∞) = 0 := h_one.symm.trans h_zero
    exact one_ne_zero h_eq
  have h_tail : Summable fun n => (μ {ω | c < |X n ω|}).toReal :=
    ENNReal.summable_toReal h_tail_ne_top
  -- Step 2: `∑ n, Y n` converges a.e.
  let Y := truncVar c X
  have hY_meas : ∀ n, Measurable (Y n) := measurable_truncVar c hX_meas
  have hY_indep : iIndepFun Y μ := iIndepFun_truncVar c hX_meas hX_indep
  have hY_memLp : ∀ n, MemLp (Y n) 2 μ := fun n => truncVar_memLp hc.le hX_meas n
  have hY_conv : ∀ᵐ ω ∂μ, ∃ L : ℝ,
      Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, Y n ω) Filter.atTop (𝓝 L) := by
    filter_upwards [hX_conv, h_ev_le] with ω ⟨L, hL⟩ h_ev
    rw [Filter.eventually_atTop] at h_ev
    obtain ⟨N₀, hN₀⟩ := h_ev
    let diff : ℝ := ∑ n ∈ Finset.range N₀, (Y n ω - X n ω)
    refine ⟨L + diff, ?_⟩
    have h_eventually_eq : ∀ᶠ N in Filter.atTop,
        ∑ n ∈ Finset.range N, Y n ω = (∑ n ∈ Finset.range N, X n ω) + diff := by
      rw [Filter.eventually_atTop]
      refine ⟨N₀, fun N hN => ?_⟩
      have h_split_X := Finset.sum_range_add_sum_Ico (fun n => X n ω) hN
      have h_split_Y := Finset.sum_range_add_sum_Ico (fun n => Y n ω) hN
      have h_ico : ∑ n ∈ Finset.Ico N₀ N, Y n ω = ∑ n ∈ Finset.Ico N₀ N, X n ω := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have h_le : |X n ω| ≤ c := hN₀ n (Finset.mem_Ico.mp hn).1
        dsimp only [Y]
        rw [truncVar, Set.indicator_of_mem h_le]
      simp only [diff, Finset.sum_sub_distrib]
      linarith
    exact (hL.add_const diff).congr' (h_eventually_eq.mono fun _ h => h.symm)
  -- Step 3: Symmetrization on `Ω × Ω` to get `(iii)`
  let W : ℕ → Ω × Ω → ℝ := fun n ω => Y n ω.1 - Y n ω.2
  have hW_meas : ∀ n, Measurable (W n) := fun n =>
    (hY_meas n).comp measurable_fst |>.sub ((hY_meas n).comp measurable_snd)
  have hW_indep : iIndepFun W (μ.prod μ) := iIndepFun_prod_diff hY_meas hY_indep
  have hW_bound : ∀ n, ∀ᵐ ω ∂(μ.prod μ), |W n ω| ≤ 2 * c := fun n =>
    ae_of_all _ fun ω => by
      calc
        |Y n ω.1 - Y n ω.2| ≤ |Y n ω.1| + |Y n ω.2| := abs_sub _ _
        _ ≤ c + c := add_le_add (abs_truncVar_le hc.le X n ω.1) (abs_truncVar_le hc.le X n ω.2)
        _ = 2 * c := by ring
  have hW_memLp : ∀ n, MemLp (W n) 2 (μ.prod μ) := fun n =>
    MemLp.of_bound (hW_meas n).aestronglyMeasurable (2 * c)
      (by filter_upwards [hW_bound n] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have hW_mean : ∀ n, ∫ ω, W n ω ∂(μ.prod μ) = 0 := fun n => by
    have h1 : Integrable (fun ω : Ω × Ω => Y n ω.1) (μ.prod μ) :=
      ((hY_memLp n).comp_fst μ).integrable (by norm_num)
    have h2 : Integrable (fun ω : Ω × Ω => Y n ω.2) (μ.prod μ) :=
      ((hY_memLp n).comp_snd μ).integrable (by norm_num)
    have h_int1 : ∫ ω : Ω × Ω, Y n ω.1 ∂(μ.prod μ) = ∫ ω, Y n ω ∂μ := by
      rw [integral_prod _ h1]
      simp [integral_const, probReal_univ]
    have h_int2 : ∫ ω : Ω × Ω, Y n ω.2 ∂(μ.prod μ) = ∫ ω, Y n ω ∂μ := by
      rw [integral_prod_symm _ h2]
      simp [integral_const, probReal_univ]
    rw [integral_sub h1 h2, h_int1, h_int2, sub_self]
  have hW_conv : ∀ᵐ ω ∂(μ.prod μ), ∃ L : ℝ,
      Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, W n ω) Filter.atTop (𝓝 L) := by
    have h1 : ∀ᵐ ω : Ω × Ω ∂(μ.prod μ), ∃ L : ℝ,
        Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, Y n ω.1) Filter.atTop (𝓝 L) :=
      (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hY_conv
    have h2 : ∀ᵐ ω : Ω × Ω ∂(μ.prod μ), ∃ L : ℝ,
        Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, Y n ω.2) Filter.atTop (𝓝 L) :=
      (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hY_conv
    filter_upwards [h1, h2] with ω ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
    refine ⟨L₁ - L₂, ?_⟩
    simpa [W, Finset.sum_sub_distrib] using hL₁.sub hL₂
  have hW_bdd : ∀ᵐ ω ∂(μ.prod μ), ∃ B : ℕ,
      ∀ k, |∑ i ∈ Finset.range (k + 1), W i ω| < (B : ℝ) + 1 := by
    filter_upwards [hW_conv] with ω ⟨L, hL⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hL.eventually (Metric.ball_mem_nhds L zero_lt_one))
    let M : ℝ := max (|L| + 1) ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun m => |∑ i ∈ Finset.range m, W i ω|)
    obtain ⟨B, hB⟩ := exists_nat_gt M
    refine ⟨B, fun k => ?_⟩
    have hk_le : |∑ i ∈ Finset.range (k + 1), W i ω| ≤ M := by
      by_cases hkN : k + 1 ≤ N
      · exact le_trans (Finset.le_sup' (fun m => |∑ i ∈ Finset.range m, W i ω|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))) (le_max_right _ _)
      · have h_ball := hN (k + 1) (by omega)
        rw [Real.dist_eq] at h_ball
        have h_tri : |∑ i ∈ Finset.range (k + 1), W i ω| ≤ |L| + 1 := by
          have := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range (k + 1), W i ω) L
          linarith
        exact h_tri.trans (le_max_left _ _)
    linarith
  let E : ℕ → Set (Ω × Ω) := fun B => {ω | ∃ k, (B : ℝ) + 1 ≤ |∑ i ∈ Finset.range (k + 1), W i ω|}
  have hE_meas : ∀ B, MeasurableSet (E B) := fun B => by
    rw [show E B = ⋃ k : ℕ, {ω | (B : ℝ) + 1 ≤ |∑ i ∈ Finset.range (k + 1), W i ω|} by
      ext ω; simp [E]]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_le measurable_const (partialSum_measurable hW_meas (k + 1)).abs
  have hE_anti : Antitone E := by
    intro B₁ B₂ hB ω ⟨k, hk⟩
    exact ⟨k, le_trans (by gcongr) hk⟩
  have hE_inter_zero : (μ.prod μ) (⋂ B : ℕ, E B) = 0 := by
    rw [ae_iff] at hW_bdd
    refine measure_mono_null (fun ω hω => ?_) hW_bdd
    intro ⟨B, hB⟩
    have hEB := Set.mem_iInter.mp hω B
    obtain ⟨k, hk⟩ := hEB
    exact not_le_of_gt (hB k) hk
  have hE_tendsto : Filter.Tendsto (fun B => (μ.prod μ) (E B)) Filter.atTop (𝓝 0) := by
    rw [← hE_inter_zero]
    exact tendsto_measure_iInter_atTop (fun B => (hE_meas B).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top _ _⟩
  have hE_half : ∃ B : ℕ, (μ.prod μ) (E B) ≤ 1 / 2 := by
    have h_ev := hE_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))
    exact h_ev.exists
  obtain ⟨B, hB_le⟩ := hE_half
  have h_var_W_eq : ∀ n, variance (W n) (μ.prod μ) = 2 * variance (Y n) μ := fun n => by
    change Var[fun p : Ω × Ω => Y n p.1 + (-Y n) p.2; μ.prod μ] = 2 * variance (Y n) μ
    rw [variance_add_prod (hY_memLp n) (hY_memLp n).neg, variance_neg]
    ring
  have h_sum_var_bound : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, variance (Y i) μ ≤ ((B : ℝ) + 1 + 2 * c) ^ 2 := by
    intro n
    have h_rev := kolmogorov_reverse_maximal_ineq hW_meas hW_indep (by positivity : 0 ≤ 2 * c)
      hW_bound hW_mean (by positivity : 0 < (B : ℝ) + 1) n
    have h_sub_le : (μ.prod μ {ω | ∃ k < n, (B : ℝ) + 1 ≤ |∑ i ∈ Finset.range (k + 1), W i ω|}).toReal ≤
        1 / 2 := by
      have h_mono : μ.prod μ {ω | ∃ k < n, (B : ℝ) + 1 ≤ |∑ i ∈ Finset.range (k + 1), W i ω|} ≤
          (μ.prod μ) (E B) :=
        measure_mono fun ω ⟨k, _, hk⟩ => ⟨k, hk⟩
      have h_le' : (μ.prod μ {ω | ∃ k < n, (B : ℝ) + 1 ≤ |∑ i ∈ Finset.range (k + 1), W i ω|}).toReal ≤
          ((1 / 2 : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono (by norm_num) (h_mono.trans hB_le)
      simpa using h_le'
    have h_var_sum : variance (∑ i ∈ Finset.range n, W i) (μ.prod μ) =
        2 * ∑ i ∈ Finset.range n, variance (Y i) μ := by
      rw [variance_sum_eq_sum_variance hW_indep hW_memLp (Finset.range n)]
      simp_rw [h_var_W_eq, ← Finset.mul_sum]
    rw [h_var_sum] at h_rev
    have h_one_sub : (1 / 2 : ℝ) ≤
        1 - (μ.prod μ {ω | ∃ k < n, (B : ℝ) + 1 ≤ |∑ i ∈ Finset.range (k + 1), W i ω|}).toReal := by
      linarith
    have h_nonneg : 0 ≤ ∑ i ∈ Finset.range n, variance (Y i) μ :=
      Finset.sum_nonneg fun _ _ => variance_nonneg _ _
    nlinarith
  have h_var : Summable fun n => variance (Y n) μ :=
    summable_of_sum_range_le (fun n => variance_nonneg _ _) h_sum_var_bound
  -- Step 4: `(ii)` from `kolmogorov_one_series` applied to `Y n - E[Y n]`
  have h_mean_conv : ∃ L₀ : ℝ,
      Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ∫ ω, Y n ω ∂μ) Filter.atTop (𝓝 L₀) := by
    let Z : ℕ → Ω → ℝ := fun n ω => Y n ω - ∫ ω', Y n ω' ∂μ
    have hZ_meas : ∀ n, Measurable (Z n) := fun n => (hY_meas n).sub measurable_const
    have hZ_indep : iIndepFun Z μ :=
      hY_indep.comp (fun n x => x - ∫ ω', Y n ω' ∂μ) fun n => measurable_id.sub measurable_const
    have hZ_memLp : ∀ n, MemLp (Z n) 2 μ := fun n => (hY_memLp n).sub (memLp_const _)
    have hZ_mean : ∀ n, ∫ ω, Z n ω ∂μ = 0 := fun n => by
      simp only [Z]
      rw [integral_sub ((hY_memLp n).integrable (by norm_num)) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    have hZ_var : Summable fun n => variance (Z n) μ := by
      have h_eq : (fun n => variance (Z n) μ) = fun n => variance (Y n) μ := by
        ext n
        exact variance_sub_const (hY_meas n).aestronglyMeasurable (∫ ω', Y n ω' ∂μ)
      rwa [h_eq]
    have hZ_conv := kolmogorov_one_series hZ_meas hZ_indep hZ_memLp hZ_mean hZ_var
    have h_both : ∀ᵐ ω ∂μ, (∃ L₁, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, Y n ω)
        Filter.atTop (𝓝 L₁)) ∧
        (∃ L₂, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, Z n ω) Filter.atTop (𝓝 L₂)) :=
      hY_conv.and hZ_conv
    obtain ⟨ω, ⟨L₁, hL₁⟩, ⟨L₂, hL₂⟩⟩ := h_both.exists
    refine ⟨L₁ - L₂, ?_⟩
    have h_eq : (fun N => ∑ n ∈ Finset.range N, ∫ ω', Y n ω' ∂μ) =
        fun N => (∑ n ∈ Finset.range N, Y n ω) - ∑ n ∈ Finset.range N, Z n ω := by
      ext N
      simp [Z, Finset.sum_sub_distrib]
    rw [h_eq]
    exact hL₁.sub hL₂
  exact ⟨h_tail, h_mean_conv, h_var⟩

/-- **Kolmogorov's three-series theorem** (universal `c > 0` form): `∑ n, X n` converges a.e.
if and only if for every `c > 0`, the three series (tail probabilities, truncated means,
truncated variances) converge. -/
theorem kolmogorov_three_series {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ) :
    (∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, X n ω) Filter.atTop (𝓝 L)) ↔
      ∀ c : ℝ, 0 < c →
        Summable (fun n => (μ {ω | c < |X n ω|}).toReal) ∧
        (∃ L₀ : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ∫ ω, truncVar c X n ω ∂μ)
          Filter.atTop (𝓝 L₀)) ∧
        Summable (fun n => variance (truncVar c X n) μ) :=
  ⟨fun h_conv _ hc => kolmogorov_three_series_forward hX_meas hX_indep h_conv hc,
   fun h => let ⟨h1, ⟨_, h2⟩, h3⟩ := h 1 one_pos
     kolmogorov_three_series_backward hX_meas hX_indep one_pos h1 h2 h3⟩

/-- **Kolmogorov's three-series theorem** (existential `c > 0` form): `∑ n, X n` converges a.e.
if and only if there exists `c > 0` for which the three series converge. -/
theorem kolmogorov_three_series_exists {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ) :
    (∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, X n ω) Filter.atTop (𝓝 L)) ↔
      ∃ c : ℝ, 0 < c ∧
        Summable (fun n => (μ {ω | c < |X n ω|}).toReal) ∧
        (∃ L₀ : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ∫ ω, truncVar c X n ω ∂μ)
          Filter.atTop (𝓝 L₀)) ∧
        Summable (fun n => variance (truncVar c X n) μ) :=
  ⟨fun h_conv => ⟨1, one_pos, kolmogorov_three_series_forward hX_meas hX_indep h_conv one_pos⟩,
   fun ⟨_, hc, h1, ⟨_, h2⟩, h3⟩ =>
     kolmogorov_three_series_backward hX_meas hX_indep hc h1 h2 h3⟩

end KolmogorovThreeSeries
