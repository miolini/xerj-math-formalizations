module

public import Mathlib

/-!
# Hopf's Maximal Ergodic Theorem

This file formalizes **Hopf's maximal ergodic theorem** and the **weak-(1, 1) maximal ergodic
inequality** for a measure-preserving transformation `T : Ω → Ω` (`MeasurePreserving T μ μ`),
using Garsia's short proof.

## Main results

- `MaximalErgodic.birkhoffSum`: The `k`-th Birkhoff sum `∑ j ∈ Finset.range k, f (T^[j] x)`.
- `MaximalErgodic.maxBirkhoffSum`: The finite maximum `sup_{1 ≤ k ≤ n} birkhoffSum T f k x`.
- `MaximalErgodic.hopf_maximal_ergodic`: For `f ∈ L¹(μ)` and `1 ≤ n`,
  `0 ≤ ∫ x in {x | 0 < maxBirkhoffSum T f n x}, f x ∂μ` (and similarly on `{x | 0 ≤ maxBirkhoffSum T f n x}`).
- `MaximalErgodic.weak_maximal_ergodic`: For `[IsFiniteMeasure μ]`, `f ∈ L¹(μ)`, `α > 0`, and `1 ≤ n`,
  `α * (μ {x | α < maxBirkhoffAvg T f n x}).toReal ≤ ∫ x in {x | α < maxBirkhoffAvg T f n x}, f x ∂μ`
  and `α * (μ {x | α < maxBirkhoffAvg T f n x}).toReal ≤ ∫ x, |f x| ∂μ`.
-/

@[expose] public section

namespace MaximalErgodic

open MeasureTheory Filter

/-- The `k`-th Birkhoff sum of `f : Ω → ℝ` along `T : Ω → Ω`. -/
def birkhoffSum {Ω : Type*} (T : Ω → Ω) (f : Ω → ℝ) (k : ℕ) (x : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, f (T^[j] x)

/-- The finite maximum of the Birkhoff sums `birkhoffSum T f k x` for `1 ≤ k ≤ n`
(defined for `1 ≤ n`; for `n = 0`, defaults to `0`). -/
def maxBirkhoffSum {Ω : Type*} (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  if hn : (Finset.Icc 1 n).Nonempty then
    (Finset.Icc 1 n).sup' hn (fun k => birkhoffSum T f k x)
  else 0

/-- The finite maximum of the Birkhoff averages `birkhoffSum T f k x / k` for `1 ≤ k ≤ n`. -/
noncomputable def maxBirkhoffAvg {Ω : Type*} (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  if hn : (Finset.Icc 1 n).Nonempty then
    (Finset.Icc 1 n).sup' hn (fun k => birkhoffSum T f k x / (k : ℝ))
  else 0

private lemma birkhoffSum_succ_eq {Ω : Type*} (T : Ω → Ω) (f : Ω → ℝ) (k : ℕ) (x : Ω) :
    birkhoffSum T f (k + 1) x = f x + birkhoffSum T f k (T x) := by
  simp only [birkhoffSum, Finset.sum_range_succ']
  rw [add_comm]
  simp [Function.iterate_succ_apply]

private lemma integrable_birkhoffSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) (k : ℕ) :
    Integrable (birkhoffSum T f k) μ := by
  have h_fn : birkhoffSum T f k = fun x => ∑ j ∈ Finset.range k, f (T^[j] x) := by
    ext x
    simp [birkhoffSum]
  rw [h_fn]
  induction Finset.range k using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (fun x => ∑ j ∈ insert a s, f (T^[j] x)) =
        fun x => f (T^[a] x) + ∑ j ∈ s, f (T^[j] x) := by
      ext x
      rw [Finset.sum_insert ha]
    rw [h_eq]
    exact ((hT.iterate a).integrable_comp_of_integrable hf).add ih

private lemma integrable_finset_sup' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x => s.sup' hs (fun i => g i x)) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs_ne : s.Nonempty
    · have h_eq : (fun x => (insert a s).sup' hs (fun i => g i x)) =
          fun x => max (g a x) (s.sup' hs_ne (fun i => g i x)) := by
        ext x
        rw [Finset.sup'_insert]
      rw [h_eq]
      exact (hg a (Finset.mem_insert_self a s)).sup
        (ih hs_ne fun i hi => hg i (Finset.mem_insert_of_mem hi))
    · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs_ne
      simpa using hg a (Finset.mem_insert_self a ∅)

private lemma hopf_maximal_ergodic_set {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ)
    {n : ℕ} (hn : 1 ≤ n) {E : Set Ω} (hE_meas : NullMeasurableSet E μ)
    (hE_pos : ∀ x ∈ E, 0 ≤ maxBirkhoffSum T f n x)
    (hE_neg : ∀ x ∉ E, maxBirkhoffSum T f n x ≤ 0) :
    0 ≤ ∫ x in E, f x ∂μ := by
  let M : Ω → ℝ := maxBirkhoffSum T f n
  let Mpos : Ω → ℝ := fun x => max 0 (M x)
  have hM_int : Integrable M μ := by
    have hM_eq : M = fun x => (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun k => birkhoffSum T f k x) := by
      ext x
      have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      simp only [M, maxBirkhoffSum, hne, ↓reduceDIte]
    rw [hM_eq]
    exact integrable_finset_sup' (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun k x => birkhoffSum T f k x) fun k _ => integrable_birkhoffSum hT hf k
  have hMpos_int : Integrable Mpos μ := (integrable_zero _ _ _).sup hM_int
  have hMpos_T_int : Integrable (fun x => Mpos (T x)) μ :=
    hT.integrable_comp_of_integrable hMpos_int
  have h_le_all : ∀ x : Ω, M x ≤ f x + Mpos (T x) := by
    intro x
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    simp only [M, maxBirkhoffSum, hne, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have h_split := birkhoffSum_succ_eq T f (k - 1) x
    rw [Nat.sub_add_cancel hk1] at h_split
    rw [h_split]
    gcongr
    rcases Nat.eq_zero_or_pos (k - 1) with hk0 | hk_pos
    · rw [hk0]
      simp only [birkhoffSum, Finset.range_zero, Finset.sum_empty]
      exact le_max_left 0 (M (T x))
    · have h_mem : k - 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk_pos, by omega⟩
      have h_le_M : birkhoffSum T f (k - 1) (T x) ≤ M (T x) := by
        simp only [M, maxBirkhoffSum, hne, ↓reduceDIte]
        exact Finset.le_sup' (fun j => birkhoffSum T f j (T x)) h_mem
      exact h_le_M.trans (le_max_right 0 (M (T x)))
  have h_on_E : ∀ x ∈ E, Mpos x - Mpos (T x) ≤ f x := by
    intro x hx
    have hMx : 0 ≤ M x := hE_pos x hx
    have hMpos_eq : Mpos x = M x := max_eq_right hMx
    rw [hMpos_eq]
    linarith [h_le_all x]
  have h_on_Ec : ∀ x ∈ Eᶜ, Mpos x - Mpos (T x) ≤ 0 := by
    intro x hx
    have hMx : M x ≤ 0 := hE_neg x hx
    have hMpos_eq : Mpos x = 0 := max_eq_left hMx
    rw [hMpos_eq, zero_sub, neg_nonpos]
    exact le_max_left 0 (M (T x))
  have h_diff_int : Integrable (fun x => Mpos x - Mpos (T x)) μ :=
    hMpos_int.sub hMpos_T_int
  have h_total_zero : ∫ x, (Mpos x - Mpos (T x)) ∂μ = 0 := by
    have h_comp : ∫ x, Mpos (T x) ∂μ = ∫ x, Mpos x ∂μ := by
      have h_aesm : AEStronglyMeasurable Mpos (Measure.map T μ) := by
        rw [hT.map_eq]
        exact hMpos_int.aestronglyMeasurable
      rw [← integral_map hT.measurable.aemeasurable h_aesm, hT.map_eq]
    rw [integral_sub hMpos_int hMpos_T_int, h_comp, sub_self]
  have h_split_int : ∫ x, (Mpos x - Mpos (T x)) ∂μ =
      ∫ x in E, (Mpos x - Mpos (T x)) ∂μ + ∫ x in Eᶜ, (Mpos x - Mpos (T x)) ∂μ :=
    (integral_add_compl₀ hE_meas h_diff_int).symm
  have h_Ec_le : ∫ x in Eᶜ, (Mpos x - Mpos (T x)) ∂μ ≤ 0 :=
    integral_nonpos_of_ae (by
      filter_upwards [ae_restrict_mem₀ hE_meas.compl] with x hx
      exact h_on_Ec x hx)
  have h_E_le : ∫ x in E, (Mpos x - Mpos (T x)) ∂μ ≤ ∫ x in E, f x ∂μ :=
    setIntegral_mono_ae_restrict h_diff_int.integrableOn hf.integrableOn (by
      filter_upwards [ae_restrict_mem₀ hE_meas] with x hx
      exact h_on_E x hx)
  linarith

/-- **Hopf's maximal ergodic theorem** (strict positivity set `{x | 0 < maxBirkhoffSum T f n x}`):
for a measure-preserving transformation `T : Ω → Ω`, `f ∈ L¹(μ)`, and `1 ≤ n`,
`0 ≤ ∫ x in {x | 0 < maxBirkhoffSum T f n x}, f x ∂μ`. -/
theorem hopf_maximal_ergodic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ∫ x in {x | 0 < maxBirkhoffSum T f n x}, f x ∂μ := by
  have hM_aem : AEMeasurable (maxBirkhoffSum T f n) μ := by
    have hM_eq : maxBirkhoffSum T f n = fun x =>
        (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
          (fun k => birkhoffSum T f k x) := by
      ext x
      have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      simp only [maxBirkhoffSum, hne, ↓reduceDIte]
    rw [hM_eq]
    exact (integrable_finset_sup' (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun k x => birkhoffSum T f k x) fun k _ => integrable_birkhoffSum hT hf k).aestronglyMeasurable.aemeasurable
  have hE_meas : NullMeasurableSet {x | 0 < maxBirkhoffSum T f n x} μ :=
    nullMeasurableSet_lt aemeasurable_const hM_aem
  exact hopf_maximal_ergodic_set hT hf hn hE_meas
    (fun _ hx => le_of_lt hx) (fun _ hx => not_lt.mp hx)

/-- **Hopf's maximal ergodic theorem** (nonnegativity set `{x | 0 ≤ maxBirkhoffSum T f n x}`):
for a measure-preserving transformation `T : Ω → Ω`, `f ∈ L¹(μ)`, and `1 ≤ n`,
`0 ≤ ∫ x in {x | 0 ≤ maxBirkhoffSum T f n x}, f x ∂μ`. -/
theorem hopf_maximal_ergodic_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ∫ x in {x | 0 ≤ maxBirkhoffSum T f n x}, f x ∂μ := by
  have hM_aem : AEMeasurable (maxBirkhoffSum T f n) μ := by
    have hM_eq : maxBirkhoffSum T f n = fun x =>
        (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
          (fun k => birkhoffSum T f k x) := by
      ext x
      have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      simp only [maxBirkhoffSum, hne, ↓reduceDIte]
    rw [hM_eq]
    exact (integrable_finset_sup' (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun k x => birkhoffSum T f k x) fun k _ => integrable_birkhoffSum hT hf k).aestronglyMeasurable.aemeasurable
  have hE_meas : NullMeasurableSet {x | 0 ≤ maxBirkhoffSum T f n x} μ :=
    nullMeasurableSet_le aemeasurable_const hM_aem
  exact hopf_maximal_ergodic_set hT hf hn hE_meas
    (fun _ hx => hx) (fun _ hx => (not_le.mp hx).le)

/-- **Weak-(1, 1) maximal ergodic inequality**: for a finite measure `μ`, a measure-preserving
transformation `T : Ω → Ω`, `f ∈ L¹(μ)`, `α > 0`, and `1 ≤ n`,
`α * (μ {x | α < maxBirkhoffAvg T f n x}).toReal ≤ ∫ x in {x | α < maxBirkhoffAvg T f n x}, f x ∂μ`
and `α * (μ {x | α < maxBirkhoffAvg T f n x}).toReal ≤ ∫ x, |f x| ∂μ`. -/
theorem weak_maximal_ergodic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ) (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    α * (μ {x | α < maxBirkhoffAvg T f n x}).toReal ≤
        ∫ x in {x | α < maxBirkhoffAvg T f n x}, f x ∂μ ∧
      α * (μ {x | α < maxBirkhoffAvg T f n x}).toReal ≤ ∫ x, |f x| ∂μ := by
  let g : Ω → ℝ := fun x => f x - α
  have hg_int : Integrable g μ := hf.sub (integrable_const α)
  let A : Set Ω := {x | α < maxBirkhoffAvg T f n x}
  have hA_eq : A = {x | 0 < maxBirkhoffSum T g n x} := by
    ext x
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    simp only [A, Set.mem_ofPred_eq, maxBirkhoffAvg, maxBirkhoffSum, hne, ↓reduceDIte,
      Finset.lt_sup'_iff]
    constructor
    · rintro ⟨k, hk, hk_lt⟩
      refine ⟨k, hk, ?_⟩
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have h_eq : birkhoffSum T g k x = birkhoffSum T f k x - (k : ℝ) * α := by
        simp [birkhoffSum, g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [h_eq, sub_pos]
      rwa [lt_div_iff₀ hk_pos, mul_comm] at hk_lt
    · rintro ⟨k, hk, hk_lt⟩
      refine ⟨k, hk, ?_⟩
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have h_eq : birkhoffSum T g k x = birkhoffSum T f k x - (k : ℝ) * α := by
        simp [birkhoffSum, g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [h_eq, sub_pos] at hk_lt
      rwa [lt_div_iff₀ hk_pos, mul_comm]
  have h_hopf : 0 ≤ ∫ x in A, g x ∂μ := by
    rw [hA_eq]
    exact hopf_maximal_ergodic hT hg_int hn
  have h_sub : ∫ x in A, g x ∂μ = ∫ x in A, f x ∂μ - α * (μ A).toReal := by
    simp only [g]
    rw [integral_sub hf.integrableOn (integrable_const α).integrableOn, setIntegral_const,
      smul_eq_mul, measureReal_def, mul_comm]
  rw [h_sub, sub_nonneg] at h_hopf
  refine ⟨h_hopf, h_hopf.trans ?_⟩
  calc
    ∫ x in A, f x ∂μ ≤ ∫ x in A, |f x| ∂μ :=
      setIntegral_mono_ae hf.integrableOn hf.abs.integrableOn
        (ae_of_all _ fun x => le_abs_self (f x))
    _ ≤ ∫ x, |f x| ∂μ :=
      setIntegral_le_integral hf.abs (ae_of_all _ fun x => abs_nonneg (f x))

end MaximalErgodic
