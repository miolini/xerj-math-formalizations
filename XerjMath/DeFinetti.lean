module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UnitInterval

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# De Finetti's representation theorem

This file proves De Finetti's theorem (`Q4408070` in the Xerj Math observatory / Mathlib 1000+ list)
for infinite exchangeable sequences of binary (`Bool`) random variables:

* `DeFinetti.IsExchangeable`: an infinite sequence `X : ℕ → Ω → Bool` is exchangeable if for every
  `n : ℕ`, every permutation `σ : Equiv.Perm (Fin n)`, and every pattern `b : Fin n → Bool`,
  `μ {ω | ∀ i : Fin n, X (σ i) ω = b i} = μ {ω | ∀ i : Fin n, X i ω = b i}`.
* `DeFinetti.de_finetti_unique`: uniqueness of the directing probability measure on `unitInterval`
  (via Weierstrass polynomial approximation and Riesz–Markov–Kakutani uniqueness).
* `DeFinetti.de_finetti`: **De Finetti's theorem** — for any exchangeable sequence of measurable
  binary random variables `X : ℕ → Ω → Bool` on a probability space `(Ω, μ)`, there exists a
  unique probability measure `ν : ProbabilityMeasure unitInterval` such that for every `n : ℕ` and
  every pattern `b : Fin n → Bool` with `k = (Finset.univ.filter fun i => b i = true).card`,
  `(μ {ω | ∀ i : Fin n, X i ω = b i}).toReal = ∫ p : unitInterval, (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ∂ν`.
* `DeFinetti.de_finetti_Icc`: equivalent formulation as a Borel probability measure `ρ : Measure ℝ`
  supported on `Set.Icc (0 : ℝ) 1` with `∫ p in Set.Icc (0 : ℝ) 1, p ^ k * (1 - p) ^ (n - k) ∂ρ`.
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace DeFinetti

/-- Extending an injection `ι : Fin n → Fin N` (`n ≤ N`) to a permutation `σ : Equiv.Perm (Fin N)`
such that `σ ⟨i.val, ...⟩ = ι i` for all `i : Fin n`. -/
private lemma exists_perm_extending_inj {n N : ℕ} (hnN : n ≤ N) {ι : Fin n → Fin N}
    (hι : Function.Injective ι) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i : Fin n, σ ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩ = ι i := by
  classical
  let s : Finset (Fin N) := Finset.univ.image (fun i : Fin n => (⟨i.val, lt_of_lt_of_le i.isLt hnN⟩ : Fin N))
  let t : Finset (Fin N) := Finset.univ.image ι
  have hs_card : s.card = n := by
    rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_fin]
  have ht_card : t.card = n := by
    rw [Finset.card_image_of_injective _ hι, Finset.card_fin]
  have hcompl_card : (Finset.univ \ s).card = (Finset.univ \ t).card := by
    simp [Finset.card_sdiff, hs_card, ht_card]
  let e_compl : ↥(Finset.univ \ s) ≃ ↥(Finset.univ \ t) :=
    Finset.equivOfCardEq hcompl_card
  have hnot_s : ∀ j : Fin N, ¬ j.val < n → j ∈ Finset.univ \ s := fun j hj => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_image, not_exists]
    intro i hi
    have := congrArg Fin.val hi
    exact hj (this ▸ i.isLt)
  let toFun : Fin N → Fin N := fun j =>
    if hj : j.val < n then ι ⟨j.val, hj⟩
    else (e_compl ⟨j, hnot_s j hj⟩).1
  have htoFun_inj : Function.Injective toFun := by
    intro j₁ j₂ h
    dsimp only [toFun] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by simpa using congrArg Fin.val (hι h))
    · exfalso
      have hmem : (e_compl ⟨j₂, hnot_s j₂ h2⟩).1 ∈ Finset.univ \ t := (e_compl ⟨j₂, hnot_s j₂ h2⟩).2
      rw [← h] at hmem
      simp [t] at hmem
    · exfalso
      have hmem : (e_compl ⟨j₁, hnot_s j₁ h1⟩).1 ∈ Finset.univ \ t := (e_compl ⟨j₁, hnot_s j₁ h1⟩).2
      rw [h] at hmem
      simp [t] at hmem
    · have heq := e_compl.injective (Subtype.ext h)
      exact congrArg Subtype.val heq
  refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp htoFun_inj), fun i => ?_⟩
  simp [toFun, i.isLt]

/-- The ratio `(Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n` tends to `1` as `N → ∞`. -/
private lemma tendsto_descFactorial_div_pow (n : ℕ) :
    Tendsto (fun N : ℕ => (Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n) atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfactor : Tendsto (fun N : ℕ => ((N - n : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - (n : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N : ℕ => (n : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (n : ℝ)
        simpa using tendsto_const_nhds.sub h0
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_sub (by omega : n ≤ N)]
      field_simp [ne_of_gt hN_pos]
    have hprod := ih.mul hfactor
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N _
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- The cardinality of `{ι : Fin n → Fin N | Function.Injective ι}` is `Nat.descFactorial N n`. -/
private lemma card_injective_fin (n N : ℕ) :
    (Finset.univ.filter (fun ι : Fin n → Fin N => Function.Injective ι)).card =
      Nat.descFactorial N n := by
  classical
  have heq : (Finset.univ.filter (fun ι : Fin n → Fin N => Function.Injective ι)).card =
      Fintype.card (Fin n ↪ Fin N) := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun f => ⟨f.1, f.2⟩
        invFun := fun f => ⟨f.1, f.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Two `ProbabilityMeasure unitInterval` with the same moments `∫ p, (p : ℝ) ^ n ∂ν` are equal. -/
private lemma probMeasure_eq_of_moments_eq {ν₁ ν₂ : ProbabilityMeasure unitInterval}
    (hmom : ∀ n : ℕ, (∫ p : unitInterval, (p : ℝ) ^ n ∂(ν₁ : Measure unitInterval)) =
      ∫ p : unitInterval, (p : ℝ) ^ n ∂(ν₂ : Measure unitInterval)) :
    ν₁ = ν₂ := by
  have hpoly : ∀ P : ℝ[X],
      (∫ p : unitInterval, P.eval (p : ℝ) ∂(ν₁ : Measure unitInterval)) =
        ∫ p : unitInterval, P.eval (p : ℝ) ∂(ν₂ : Measure unitInterval) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ =>
      have hP1 : Integrable (fun p : unitInterval => P.eval (p : ℝ)) (ν₁ : Measure unitInterval) :=
        (P.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hQ1 : Integrable (fun p : unitInterval => Q.eval (p : ℝ)) (ν₁ : Measure unitInterval) :=
        (Q.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hP2 : Integrable (fun p : unitInterval => P.eval (p : ℝ)) (ν₂ : Measure unitInterval) :=
        (P.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hQ2 : Integrable (fun p : unitInterval => Q.eval (p : ℝ)) (ν₂ : Measure unitInterval) :=
        (Q.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp only [Polynomial.eval_add]
      rw [integral_add hP1 hQ1, integral_add hP2 hQ2, ihP, ihQ]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      rw [integral_const_mul, integral_const_mul, hmom n]
  have hcont : ∀ f : C(unitInterval, ℝ),
      (∫ p : unitInterval, f p ∂(ν₁ : Measure unitInterval)) =
        ∫ p : unitInterval, f p ∂(ν₂ : Measure unitInterval) := by
    intro f
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 f (ε / 2) (half_pos hε)
    have hP_pt : ∀ p : unitInterval, |P.eval (p : ℝ) - f p| < ε / 2 := fun p => by
      have h1 := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc (0 : ℝ) 1) - f) p
      have h2 : ‖P.eval (p : ℝ) - f p‖ < ε / 2 := lt_of_le_of_lt h1 hP
      rwa [Real.norm_eq_abs] at h2
    have hf1 : Integrable f (ν₁ : Measure unitInterval) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hf2 : Integrable f (ν₂ : Measure unitInterval) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hP1 : Integrable (fun p : unitInterval => P.eval (p : ℝ)) (ν₁ : Measure unitInterval) :=
      (P.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hP2 : Integrable (fun p : unitInterval => P.eval (p : ℝ)) (ν₂ : Measure unitInterval) :=
      (P.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hdiff1 : |(∫ p, f p ∂(ν₁ : Measure unitInterval)) -
        ∫ p, P.eval (p : ℝ) ∂(ν₁ : Measure unitInterval)| ≤ ε / 2 := by
      rw [← integral_sub hf1 hP1]
      have hnorm := norm_integral_le_integral_norm (f := fun p : unitInterval => f p - P.eval (p : ℝ))
        (μ := (ν₁ : Measure unitInterval))
      rw [Real.norm_eq_abs] at hnorm
      have hle : (∫ p : unitInterval, ‖f p - P.eval (p : ℝ)‖ ∂(ν₁ : Measure unitInterval)) ≤
          ∫ _ : unitInterval, (ε / 2) ∂(ν₁ : Measure unitInterval) :=
        integral_mono (hf1.sub hP1).norm (integrable_const _) fun p => by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact le_of_lt (hP_pt p)
      rw [integral_const, probReal_univ, one_smul] at hle
      linarith
    have hdiff2 : |(∫ p, f p ∂(ν₂ : Measure unitInterval)) -
        ∫ p, P.eval (p : ℝ) ∂(ν₂ : Measure unitInterval)| ≤ ε / 2 := by
      rw [← integral_sub hf2 hP2]
      have hnorm := norm_integral_le_integral_norm (f := fun p : unitInterval => f p - P.eval (p : ℝ))
        (μ := (ν₂ : Measure unitInterval))
      rw [Real.norm_eq_abs] at hnorm
      have hle : (∫ p : unitInterval, ‖f p - P.eval (p : ℝ)‖ ∂(ν₂ : Measure unitInterval)) ≤
          ∫ _ : unitInterval, (ε / 2) ∂(ν₂ : Measure unitInterval) :=
        integral_mono (hf2.sub hP2).norm (integrable_const _) fun p => by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact le_of_lt (hP_pt p)
      rw [integral_const, probReal_univ, one_smul] at hle
      linarith
    rw [Real.dist_eq]
    have hsplit : (∫ p, f p ∂(ν₁ : Measure unitInterval)) -
        (∫ p, f p ∂(ν₂ : Measure unitInterval)) =
        ((∫ p, f p ∂(ν₁ : Measure unitInterval)) - ∫ p, P.eval (p : ℝ) ∂(ν₁ : Measure unitInterval)) -
        ((∫ p, f p ∂(ν₂ : Measure unitInterval)) - ∫ p, P.eval (p : ℝ) ∂(ν₂ : Measure unitInterval)) := by
      rw [hpoly P]; ring
    rw [hsplit]
    linarith [abs_sub ((∫ p, f p ∂(ν₁ : Measure unitInterval)) - ∫ p, P.eval (p : ℝ) ∂(ν₁ : Measure unitInterval))
      ((∫ p, f p ∂(ν₂ : Measure unitInterval)) - ∫ p, P.eval (p : ℝ) ∂(ν₂ : Measure unitInterval))]
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => hcont f.toContinuousMap

end DeFinetti

public section

namespace DeFinetti

/-- An infinite sequence of random variables `X : ℕ → Ω → Bool` on `(Ω, μ)` is **exchangeable**
if every finite prefix distribution is invariant under all finite permutations. -/
def IsExchangeable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Bool) : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool),
    μ {ω | ∀ i : Fin n, X (σ i) ω = b i} = μ {ω | ∀ i : Fin n, X i ω = b i}

/-- **De Finetti's theorem (uniqueness)**: two probability measures on `unitInterval` having the
same Bernoulli mixture probabilities for all finite binary patterns are equal. -/
theorem de_finetti_unique {ν₁ ν₂ : ProbabilityMeasure unitInterval}
    (heq : ∀ (n : ℕ) (b : Fin n → Bool),
      (∫ p : unitInterval, (p : ℝ) ^ (Finset.univ.filter fun i => b i = true).card *
          (1 - (p : ℝ)) ^ (n - (Finset.univ.filter fun i => b i = true).card)
        ∂(ν₁ : Measure unitInterval)) =
      (∫ p : unitInterval, (p : ℝ) ^ (Finset.univ.filter fun i => b i = true).card *
          (1 - (p : ℝ)) ^ (n - (Finset.univ.filter fun i => b i = true).card)
        ∂(ν₂ : Measure unitInterval))) :
    ν₁ = ν₂ := by
  refine probMeasure_eq_of_moments_eq fun n => ?_
  have h := heq n (fun _ => true)
  simpa using h

/-- **De Finetti's representation theorem**: for any infinite exchangeable sequence of measurable
binary random variables `X : ℕ → Ω → Bool` on a probability space `(Ω, μ)`, there exists a unique
probability measure `ν : ProbabilityMeasure unitInterval` such that for every `n : ℕ` and every
pattern `b : Fin n → Bool`, letting `k = (Finset.univ.filter fun i => b i = true).card`,
`(μ {ω | ∀ i : Fin n, X i ω = b i}).toReal = ∫ p : unitInterval, (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ∂ν`. -/
theorem de_finetti {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool} (hmeas : ∀ i, Measurable (X i)) (hexch : IsExchangeable μ X) :
    ∃! ν : ProbabilityMeasure unitInterval, ∀ (n : ℕ) (b : Fin n → Bool),
      (μ {ω | ∀ i : Fin n, X i ω = b i}).toReal =
        ∫ p : unitInterval, (p : ℝ) ^ (Finset.univ.filter fun i => b i = true).card *
            (1 - (p : ℝ)) ^ (n - (Finset.univ.filter fun i => b i = true).card)
          ∂(ν : Measure unitInterval) := by
  classical
  -- Step 1: Construct the empirical frequency maps `S N : Ω → unitInterval` for `N ≥ 1`.
  let S_val : ℕ → Ω → ℝ := fun N ω =>
    if N = 0 then 0 else (∑ i : Fin N, if X i ω = true then (1 : ℝ) else 0) / (N : ℝ)
  have hS_mem : ∀ N ω, S_val N ω ∈ Set.Icc (0 : ℝ) 1 := fun N ω => by
    dsimp only [S_val]
    split_ifs with hN
    · exact ⟨le_refl 0, zero_le_one⟩
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (le_of_lt hN_pos)
      · rw [div_le_one hN_pos]
        calc
          ∑ i : Fin N, (if X i ω = true then (1 : ℝ) else 0)
            ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (N : ℝ) := by simp
  let S : ℕ → Ω → unitInterval := fun N ω => ⟨S_val N ω, hS_mem N ω⟩
  have hS_meas : ∀ N, Measurable (S N) := fun N => by
    refine Measurable.subtype_mk ?_
    dsimp only [S_val]
    split_ifs
    · exact measurable_const
    · refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
      exact Measurable.ite (hmeas i (measurableSet_singleton true)) measurable_const measurable_const
  let ν_seq : ℕ → ProbabilityMeasure unitInterval := fun N =>
    ⟨μ.map (S N), (Measure.isProbabilityMeasure_map_iff (hS_meas N).aemeasurable).mpr inferInstance⟩
  -- Step 2: By compactness of `ProbabilityMeasure unitInterval` (Prokhorov), extract a cluster point `ν`.
  obtain ⟨ν, _, hν_cluster⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := ν_seq) (by simp)
  -- Step 3: Show that for every `n : ℕ` and `b : Fin n → Bool`, the integral against `ν_seq N`
  -- converges to `(μ {ω | ∀ i : Fin n, X i ω = b i}).toReal`.
  have hrep : ∀ (n : ℕ) (b : Fin n → Bool),
      (μ {ω | ∀ i : Fin n, X i ω = b i}).toReal =
        ∫ p : unitInterval, (p : ℝ) ^ (Finset.univ.filter fun i => b i = true).card *
            (1 - (p : ℝ)) ^ (n - (Finset.univ.filter fun i => b i = true).card)
          ∂(ν : Measure unitInterval) := by
    intro n b
    set k : ℕ := (Finset.univ.filter fun i => b i = true).card
    set p_b : ℝ := (μ {ω | ∀ i : Fin n, X i ω = b i}).toReal
    let g_fn : unitInterval → ℝ := fun p => (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
    have hg_cont : Continuous g_fn :=
      (continuous_subtypeVal.pow k).mul ((continuous_const.sub continuous_subtypeVal).pow (n - k))
    let g_bcf : BoundedContinuousFunction unitInterval ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨g_fn, hg_cont⟩
    -- By continuity of `ρ ↦ ∫ g_bcf ∂ρ`, `∫ g_fn ∂ν` is a cluster point of `N ↦ ∫ g_fn ∂(ν_seq N)`.
    have hcont_int : Continuous (fun ρ : ProbabilityMeasure unitInterval => ∫ p, g_bcf p ∂(ρ : Measure unitInterval)) :=
      ProbabilityMeasure.continuous_integral g_bcf
    have hcluster_val : MapClusterPt (∫ p, g_fn p ∂(ν : Measure unitInterval)) atTop
        (fun N => ∫ p, g_fn p ∂(ν_seq N : Measure unitInterval)) :=
      hν_cluster.map hcont_int.continuousAt tendsto_map
    -- Prove `N ↦ ∫ g_fn ∂(ν_seq N)` converges to `p_b`.
    have htend : Tendsto (fun N => ∫ p, g_fn p ∂(ν_seq N : Measure unitInterval)) atTop (𝓝 p_b) := by
      -- For `N ≥ max n 1`, rewrite `∫ g_fn ∂(ν_seq N)` as the average over `ι : Fin n → Fin N`.
      have havg : ∀ N : ℕ, max n 1 ≤ N →
          (∫ p, g_fn p ∂(ν_seq N : Measure unitInterval)) =
            (1 / ((N : ℝ) ^ n)) * ∑ ι : Fin n → Fin N,
              (μ {ω | ∀ i : Fin n, X (ι i) ω = b i}).toReal := by
        intro N hN
        have hN_ne : N ≠ 0 := by omega
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmap_int : (∫ p, g_fn p ∂(ν_seq N : Measure unitInterval)) =
            ∫ ω, g_fn (S N ω) ∂μ :=
          integral_map (hS_meas N).aemeasurable hg_cont.aestronglyMeasurable
        rw [hmap_int]
        -- Pointwise expansion: `g_fn (S N ω) = (1 / N ^ n) * ∑ ι : Fin n → Fin N, indicator`.
        have hpt : ∀ ω : Ω, g_fn (S N ω) =
            (1 / ((N : ℝ) ^ n)) * ∑ ι : Fin n → Fin N,
              (if ∀ i : Fin n, X (ι i) ω = b i then (1 : ℝ) else 0) := by
          intro ω
          let f_ind : Fin n → Fin N → ℝ := fun i j => if X j ω = b i then (1 : ℝ) else 0
          have hprod_sum : (∏ i : Fin n, ∑ j : Fin N, f_ind i j) =
              ∑ ι : Fin n → Fin N, ∏ i : Fin n, f_ind i (ι i) :=
            Fintype.prod_sum f_ind
          have hprod_ind : ∀ ι : Fin n → Fin N,
              (∏ i : Fin n, f_ind i (ι i)) = if ∀ i : Fin n, X (ι i) ω = b i then (1 : ℝ) else 0 := by
            intro ι
            split_ifs with h
            · exact Finset.prod_eq_one fun i _ => by simp [f_ind, h i]
            · push Not at h
              obtain ⟨i₀, hi₀⟩ := h
              exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [f_ind, hi₀])
          simp_rw [hprod_ind] at hprod_sum
          -- Compute `∏ i : Fin n, ∑ j : Fin N, f_ind i j` in terms of `S_val N ω`.
          let M : ℝ := ∑ j : Fin N, if X j ω = true then (1 : ℝ) else 0
          have htrue_sum : ∀ i : Fin n, b i = true → (∑ j : Fin N, f_ind i j) = M := fun i hi => by
            dsimp only [M, f_ind]; simp [hi]
          have hfalse_sum : ∀ i : Fin n, b i ≠ true → (∑ j : Fin N, f_ind i j) = (N : ℝ) - M := fun i hi => by
            have hbi : b i = false := Bool.eq_false_iff.mpr hi
            dsimp only [M, f_ind]
            have hadd : (∑ j : Fin N, if X j ω = false then (1 : ℝ) else 0) +
                (∑ j : Fin N, if X j ω = true then (1 : ℝ) else 0) = (N : ℝ) := by
              rw [← Finset.sum_add_distrib]
              have h1 : ∀ j : Fin N, (if X j ω = false then (1 : ℝ) else 0) +
                  (if X j ω = true then (1 : ℝ) else 0) = 1 := fun j => by
                cases X j ω <;> simp
              simp [h1]
            rw [hbi]
            linarith
          have hprod_eval : (∏ i : Fin n, ∑ j : Fin N, f_ind i j) = M ^ k * ((N : ℝ) - M) ^ (n - k) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => b i = true)]
            have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), ∑ j : Fin N, f_ind i j) = M ^ k := by
              rw [Finset.prod_congr rfl fun i hi => htrue_sum i (Finset.mem_filter.mp hi).2,
                Finset.prod_const]
            have hcard_not : (Finset.univ.filter (fun i : Fin n => ¬ b i = true)).card = n - k := by
              have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
                (p := fun i => b i = true)
              rw [Finset.card_fin] at hadd
              omega
            have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ b i = true), ∑ j : Fin N, f_ind i j) =
                ((N : ℝ) - M) ^ (n - k) := by
              rw [Finset.prod_congr rfl fun i hi => hfalse_sum i (Finset.mem_filter.mp hi).2,
                Finset.prod_const, hcard_not]
            rw [h1, h2]
          rw [← hprod_sum, hprod_eval]
          have hk_le : k ≤ n := by
            have := Finset.card_le_univ (Finset.univ.filter fun i : Fin n => b i = true)
            simpa using this
          dsimp only [g_fn, S, S_val]
          simp only [hN_ne, ↓reduceIte]
          have h1m : 1 - M / (N : ℝ) = ((N : ℝ) - M) / (N : ℝ) := by
            field_simp [ne_of_gt hN_pos]
          rw [h1m, div_pow, div_pow]
          have hpow : (N : ℝ) ^ k * (N : ℝ) ^ (n - k) = (N : ℝ) ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hk_le]
          calc
            M ^ k / (N : ℝ) ^ k * (((N : ℝ) - M) ^ (n - k) / (N : ℝ) ^ (n - k))
              = M ^ k * ((N : ℝ) - M) ^ (n - k) / ((N : ℝ) ^ k * (N : ℝ) ^ (n - k)) := by ring
            _ = 1 / (N : ℝ) ^ n * (M ^ k * ((N : ℝ) - M) ^ (n - k)) := by rw [hpow]; ring
        simp_rw [hpt]
        rw [integral_const_mul]
        congr 1
        have hint_ind : ∀ ι : Fin n → Fin N,
            Integrable (fun ω => if ∀ i : Fin n, X (ι i) ω = b i then (1 : ℝ) else 0) μ := by
          intro ι
          have hm : MeasurableSet {ω | ∀ i : Fin n, X (ι i) ω = b i} := by
            have heq : {ω | ∀ i : Fin n, X (ι i) ω = b i} = ⋂ i : Fin n, {ω | X (ι i) ω = b i} := by
              ext ω; simp
            rw [heq]
            exact MeasurableSet.iInter fun i => hmeas (ι i) (measurableSet_singleton (b i))
          have hfun : (fun ω => if ∀ i : Fin n, X (ι i) ω = b i then (1 : ℝ) else 0) =
              Set.indicator {ω | ∀ i : Fin n, X (ι i) ω = b i} (fun _ => (1 : ℝ)) := by
            ext ω; simp [Set.indicator]
          rw [hfun]
          exact (integrable_const (1 : ℝ)).indicator hm
        have hsum_int : (∫ ω, ∑ ι : Fin n → Fin N, (if ∀ i : Fin n, X (ι i) ω = b i then (1 : ℝ) else 0) ∂μ) =
            ∑ ι : Fin n → Fin N, ∫ ω, (if ∀ i : Fin n, X (ι i) ω = b i then (1 : ℝ) else 0) ∂μ := by
          have hgen : ∀ s : Finset (Fin n → Fin N),
              Integrable (fun ω => ∑ ι ∈ s, (if ∀ i : Fin n, X (ι i) ω = b i then (1 : ℝ) else 0)) μ ∧
              (∫ ω, ∑ ι ∈ s, (if ∀ i : Fin n, X (ι i) ω = b i then (1 : ℝ) else 0) ∂μ) =
                ∑ ι ∈ s, ∫ ω, (if ∀ i : Fin n, X (ι i) ω = b i then (1 : ℝ) else 0) ∂μ := by
            intro s
            induction s using Finset.induction_on with
            | empty => exact ⟨by simp, by simp⟩
            | @insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact ⟨(hint_ind a).add ih.1, by rw [integral_add (hint_ind a) ih.1, ih.2]⟩
          exact (hgen Finset.univ).2
        rw [hsum_int]
        refine Finset.sum_congr rfl fun ι _ => ?_
        have hm : MeasurableSet {ω | ∀ i : Fin n, X (ι i) ω = b i} := by
          have heq : {ω | ∀ i : Fin n, X (ι i) ω = b i} = ⋂ i : Fin n, {ω | X (ι i) ω = b i} := by
            ext ω; simp
          rw [heq]
          exact MeasurableSet.iInter fun i => hmeas (ι i) (measurableSet_singleton (b i))
        have hfun : (fun ω => if ∀ i : Fin n, X (ι i) ω = b i then (1 : ℝ) else 0) =
            Set.indicator {ω | ∀ i : Fin n, X (ι i) ω = b i} (fun _ => (1 : ℝ)) := by
          ext ω; simp [Set.indicator]
        rw [hfun, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      -- By exchangeability, every injective `ι : Fin n → Fin N` has `(μ {ω | ∀ i, X (ι i) ω = b i}).toReal = p_b`.
      have hinj_eq : ∀ {N : ℕ}, n ≤ N → ∀ ι : Fin n → Fin N, Function.Injective ι →
          (μ {ω | ∀ i : Fin n, X (ι i) ω = b i}).toReal = p_b := by
        intro N hnN ι hι
        obtain ⟨σ, hσ⟩ := exists_perm_extending_inj hnN hι
        -- Sum over all extensions `c : Fin N → Bool` agreeing with `b` on the first `n` indices!
        let ext_set : Finset (Fin N → Bool) :=
          Finset.univ.filter fun c => ∀ i : Fin n, c ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩ = b i
        have hμ_eq : μ {ω | ∀ i : Fin n, X (ι i) ω = b i} = μ {ω | ∀ i : Fin n, X i ω = b i} := by
          have hLHS : {ω | ∀ i : Fin n, X (ι i) ω = b i} =
              ⋃ c ∈ ext_set, {ω | ∀ j : Fin N, X (σ j) ω = c j} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ext_set, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · intro h
              refine ⟨fun j => X (σ j) ω, fun i => ?_, fun _ => rfl⟩
              dsimp only
              rw [hσ i]; exact h i
            · rintro ⟨c, hc, hω⟩ i
              rw [← hσ i, hω, hc i]
          have hRHS : {ω | ∀ i : Fin n, X i ω = b i} =
              ⋃ c ∈ ext_set, {ω | ∀ j : Fin N, X j ω = c j} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ext_set, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · intro h
              exact ⟨fun j => X j ω, fun i => h i, fun _ => rfl⟩
            · rintro ⟨c, hc, hω⟩ i
              have := hω ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩
              simpa [hc i] using this
          have hdisj1 : Set.PairwiseDisjoint (↑ext_set : Set (Fin N → Bool))
              (fun c => {ω | ∀ j : Fin N, X (σ j) ω = c j}) := by
            intro c₁ _ c₂ _ hne
            rw [Function.onFun, Set.disjoint_left]
            intro ω h1 h2
            exact hne (funext fun j => (h1 j).symm.trans (h2 j))
          have hdisj2 : Set.PairwiseDisjoint (↑ext_set : Set (Fin N → Bool))
              (fun c => {ω | ∀ j : Fin N, X j ω = c j}) := by
            intro c₁ _ c₂ _ hne
            rw [Function.onFun, Set.disjoint_left]
            intro ω h1 h2
            exact hne (funext fun j => (h1 j).symm.trans (h2 j))
          have hm1 : ∀ c ∈ ext_set, MeasurableSet {ω | ∀ j : Fin N, X (σ j) ω = c j} := fun c _ => by
            have heq : {ω | ∀ j : Fin N, X (σ j) ω = c j} = ⋂ j : Fin N, {ω | X (σ j) ω = c j} := by
              ext ω; simp
            rw [heq]
            exact MeasurableSet.iInter fun j => hmeas (σ j) (measurableSet_singleton (c j))
          have hm2 : ∀ c ∈ ext_set, MeasurableSet {ω | ∀ j : Fin N, X j ω = c j} := fun c _ => by
            have heq : {ω | ∀ j : Fin N, X j ω = c j} = ⋂ j : Fin N, {ω | X j ω = c j} := by
              ext ω; simp
            rw [heq]
            exact MeasurableSet.iInter fun j => hmeas j (measurableSet_singleton (c j))
          rw [hLHS, hRHS, measure_biUnion_finset hdisj1 hm1, measure_biUnion_finset hdisj2 hm2]
          exact Finset.sum_congr rfl fun c _ => hexch N σ c
        dsimp only [p_b]
        rw [hμ_eq]
      -- Squeeze `∫ g_fn ∂(ν_seq N)` between `(descFactorial N n / N ^ n) * p_b` and
      -- `(descFactorial N n / N ^ n) * p_b + (1 - descFactorial N n / N ^ n)`.
      have hlo_tend : Tendsto (fun N : ℕ => ((Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n) * p_b)
          atTop (𝓝 p_b) := by
        simpa using (tendsto_descFactorial_div_pow n).mul_const p_b
      have hhi_tend : Tendsto (fun N : ℕ => ((Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n) * p_b +
          (1 - (Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n)) atTop (𝓝 p_b) := by
        have h1 : Tendsto (fun N : ℕ => 1 - (Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_descFactorial_div_pow n)
        simpa using hlo_tend.add h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (max n 1)] with N hN
        rw [havg N hN]
        have hnN : n ≤ N := le_trans (le_max_left _ _) hN
        have hN_pos : (0 : ℝ) < (N : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ι : Fin n → Fin N => Function.Injective ι)]
        have h1 : ∑ ι ∈ Finset.univ.filter (fun ι : Fin n → Fin N => Function.Injective ι),
            (μ {ω | ∀ i : Fin n, X (ι i) ω = b i}).toReal =
            (Nat.descFactorial N n : ℝ) * p_b := by
          rw [Finset.sum_congr rfl fun ι hι => hinj_eq hnN ι (Finset.mem_filter.mp hι).2,
            Finset.sum_const, nsmul_eq_mul, card_injective_fin]
        have h2 : 0 ≤ ∑ ι ∈ Finset.univ.filter (fun ι : Fin n → Fin N => ¬ Function.Injective ι),
            (μ {ω | ∀ i : Fin n, X (ι i) ω = b i}).toReal :=
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        rw [h1, mul_add]
        have h3 : 1 / (N : ℝ) ^ n * ((Nat.descFactorial N n : ℝ) * p_b) =
            (Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n * p_b := by ring
        have h4 : 0 ≤ 1 / (N : ℝ) ^ n *
            ∑ ι ∈ Finset.univ.filter (fun ι : Fin n → Fin N => ¬ Function.Injective ι),
              (μ {ω | ∀ i : Fin n, X (ι i) ω = b i}).toReal :=
          mul_nonneg (by positivity) h2
        linarith
      · filter_upwards [Filter.eventually_ge_atTop (max n 1)] with N hN
        rw [havg N hN]
        have hnN : n ≤ N := le_trans (le_max_left _ _) hN
        have hN_pos : (0 : ℝ) < (N : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ι : Fin n → Fin N => Function.Injective ι)]
        have h1 : ∑ ι ∈ Finset.univ.filter (fun ι : Fin n → Fin N => Function.Injective ι),
            (μ {ω | ∀ i : Fin n, X (ι i) ω = b i}).toReal =
            (Nat.descFactorial N n : ℝ) * p_b := by
          rw [Finset.sum_congr rfl fun ι hι => hinj_eq hnN ι (Finset.mem_filter.mp hι).2,
            Finset.sum_const, nsmul_eq_mul, card_injective_fin]
        have hcard_not : (Finset.univ.filter (fun ι : Fin n → Fin N => ¬ Function.Injective ι)).card +
            Nat.descFactorial N n = N ^ n := by
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n → Fin N))) (p := fun ι => Function.Injective ι)
          rw [card_injective_fin, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin] at hadd
          omega
        have h2 : ∑ ι ∈ Finset.univ.filter (fun ι : Fin n → Fin N => ¬ Function.Injective ι),
            (μ {ω | ∀ i : Fin n, X (ι i) ω = b i}).toReal ≤
            (N : ℝ) ^ n - (Nat.descFactorial N n : ℝ) := by
          calc
            ∑ ι ∈ Finset.univ.filter (fun ι : Fin n → Fin N => ¬ Function.Injective ι),
                (μ {ω | ∀ i : Fin n, X (ι i) ω = b i}).toReal
              ≤ ∑ _ι ∈ Finset.univ.filter (fun ι : Fin n → Fin N => ¬ Function.Injective ι), (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ =>
                  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
            _ = ((Finset.univ.filter (fun ι : Fin n → Fin N => ¬ Function.Injective ι)).card : ℝ) := by simp
            _ = (N : ℝ) ^ n - (Nat.descFactorial N n : ℝ) := by
                have hcast : ((Finset.univ.filter (fun ι : Fin n → Fin N => ¬ Function.Injective ι)).card : ℝ) +
                    (Nat.descFactorial N n : ℝ) = (N : ℝ) ^ n := by exact_mod_cast hcard_not
                linarith
        rw [h1, mul_add]
        have h3 : 1 / (N : ℝ) ^ n * ((Nat.descFactorial N n : ℝ) * p_b) =
            (Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n * p_b := by ring
        have h4 : 1 / (N : ℝ) ^ n * ((N : ℝ) ^ n - (Nat.descFactorial N n : ℝ)) =
            1 - (Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n := by
          field_simp [ne_of_gt hN_pos]
        have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (N : ℝ) ^ n)
        linarith
    exact (eq_of_nhds_neBot (ClusterPt.mono hcluster_val htend)).symm
  refine ⟨ν, hrep, fun ν' hν' => de_finetti_unique fun n b => ?_⟩
  rw [← hν' n b, hrep n b]

/-- **De Finetti's representation theorem (Borel measure on `[0, 1] ⊆ ℝ` form)**:
for any infinite exchangeable sequence of measurable binary random variables `X : ℕ → Ω → Bool` on
a probability space `(Ω, μ)`, there exists a Borel probability measure `ρ : Measure ℝ` supported
on `Set.Icc (0 : ℝ) 1` (`ρ (Set.Icc 0 1)ᶜ = 0`) such that for every `n : ℕ` and `b : Fin n → Bool`,
`(μ {ω | ∀ i : Fin n, X i ω = b i}).toReal = ∫ p in Set.Icc (0 : ℝ) 1, p ^ k * (1 - p) ^ (n - k) ∂ρ`. -/
theorem de_finetti_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool} (hmeas : ∀ i, Measurable (X i)) (hexch : IsExchangeable μ X) :
    ∃ (ρ : Measure ℝ), IsProbabilityMeasure ρ ∧ ρ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ (n : ℕ) (b : Fin n → Bool),
        (μ {ω | ∀ i : Fin n, X i ω = b i}).toReal =
          ∫ p in Set.Icc (0 : ℝ) 1,
            p ^ (Finset.univ.filter fun i => b i = true).card *
              (1 - p) ^ (n - (Finset.univ.filter fun i => b i = true).card) ∂ρ := by
  obtain ⟨ν, hν, _⟩ := de_finetti hmeas hexch
  let ρ : Measure ℝ := (ν : Measure unitInterval).map Subtype.val
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr ν.prop
  have hρ_supp : ρ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtypeVal measurableSet_Icc.compl]
    have hempty : (Subtype.val : unitInterval → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext p; simp
    rw [hempty, measure_empty]
  refine ⟨ρ, hρ_prob, hρ_supp, fun n b => ?_⟩
  rw [hν n b]
  set k : ℕ := (Finset.univ.filter fun i => b i = true).card
  have hrestrict : ρ.restrict (Set.Icc (0 : ℝ) 1) = ρ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρ_supp)
  rw [hrestrict]
  have hcont : Continuous (fun p : ℝ => p ^ k * (1 - p) ^ (n - k)) :=
    (continuous_id.pow k).mul ((continuous_const.sub continuous_id).pow (n - k))
  exact (integral_map measurable_subtypeVal.aemeasurable hcont.aestronglyMeasurable).symm

end DeFinetti

end
