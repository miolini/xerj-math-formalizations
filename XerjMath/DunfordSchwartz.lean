/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Dunford-Schwartz Ergodic Theorem

This file formalizes the Dunford-Schwartz maximal ergodic inequality, `L^2` contraction
interpolation for positive `L^1`-`L^∞` contractions, and the Dunford-Schwartz pointwise
and `L^1` ergodic theorems for Cesàro means of `L^1`-`L^∞` contractions.

## Main Definitions

* `DunfordSchwartz.IsDunfordSchwartz`: predicate for a positive linear operator `T`
  on real-valued functions that is both an `L^1(μ)` contraction and an `L^∞(μ)` contraction.
* `DunfordSchwartz.cesaroMean`: the Cesàro average
  `A_n f x = n⁻¹ * ∑ k ∈ Finset.range n, (T^[k] f) x`.

## Main Results

* `DunfordSchwartz.hopf_maximal_ergodic`: Hopf's maximal ergodic lemma on an arbitrary
  measure space.
* `DunfordSchwartz.maximal_ergodic_ineq`: the Dunford-Schwartz maximal ergodic inequality
  `λ * μ.real {x | ∃ n ∈ Finset.Icc 1 N, λ < A_n f x} ≤ ∫ x, |f x| ∂μ`.
* `DunfordSchwartz.l2_contraction`: `L^2` contraction `∫ (T f)^2 ∂μ ≤ ∫ f^2 ∂μ`
  for `f ∈ L^1 ∩ L^∞`.
* `DunfordSchwartz.dunford_schwartz_ae_converges`: almost-everywhere convergence of
  `cesaroMean T n f` for all `f ∈ L^1(μ)` on a finite measure space.
* `DunfordSchwartz.dunford_schwartz_L1_converges`: `L^1(μ)` convergence of
  `cesaroMean T n f` for all `f ∈ L^1(μ)` on a finite measure space.
-/

namespace DunfordSchwartz

open MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A positive `L^1`-`L^∞` contraction on `(X, μ)`:
`T` is linear, preserves `Integrable` functions, is positive (`0 ≤ᵐ f → 0 ≤ᵐ T f`),
contracts `L^1(μ)`, contracts `L^∞(μ)`, and respects `μ`-a.e. equality. -/
structure IsDunfordSchwartz (μ : Measure X) (T : (X → ℝ) → (X → ℝ)) : Prop where
  map_add : ∀ f g, T (f + g) = T f + T g
  map_smul : ∀ (c : ℝ) f, T (c • f) = c • T f
  ae_congr : ∀ {f g}, f =ᵐ[μ] g → T f =ᵐ[μ] T g
  integrable : ∀ {f}, Integrable f μ → Integrable (T f) μ
  nonneg : ∀ {f}, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T f x
  l1_contraction : ∀ {f}, Integrable f μ → ∫ x, |T f x| ∂μ ≤ ∫ x, |f x| ∂μ
  linfty_contraction : ∀ {f} {C : ℝ}, (∀ᵐ x ∂μ, |f x| ≤ C) → ∀ᵐ x ∂μ, |T f x| ≤ C

/-- The `n`-th Cesàro mean `(1/n) ∑_{k=0}^{n-1} T^k f` (with `0` for `n = 0`). -/
noncomputable def cesaroMean (T : (X → ℝ) → (X → ℝ)) (n : ℕ) (f : X → ℝ) : X → ℝ :=
  if n = 0 then 0 else fun x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (T^[k] f) x

lemma IsDunfordSchwartz.map_zero {T : (X → ℝ) → (X → ℝ)} (hT : IsDunfordSchwartz μ T) :
    T 0 = 0 := by
  have h := hT.map_smul 0 0
  simpa using h

lemma IsDunfordSchwartz.map_sub {T : (X → ℝ) → (X → ℝ)} (hT : IsDunfordSchwartz μ T)
    (f g : X → ℝ) : T (f - g) = T f - T g := by
  rw [sub_eq_add_neg, hT.map_add, ← neg_one_smul ℝ g, hT.map_smul, neg_one_smul,
    ← sub_eq_add_neg]

lemma IsDunfordSchwartz.map_sum {T : (X → ℝ) → (X → ℝ)} (hT : IsDunfordSchwartz μ T)
    {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) :
    T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hT.map_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, hT.map_add, ih, Finset.sum_insert ha]

lemma IsDunfordSchwartz.mono {T : (X → ℝ) → (X → ℝ)} (hT : IsDunfordSchwartz μ T)
    {f g : X → ℝ} (hfg : ∀ᵐ x ∂μ, f x ≤ g x) : ∀ᵐ x ∂μ, T f x ≤ T g x := by
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ (g - f) x := hfg.mono fun x hx => sub_nonneg.mpr hx
  have hTnonneg := hT.nonneg hnonneg
  filter_upwards [hTnonneg] with x hx
  have hsub : T (g - f) x = T g x - T f x := by rw [hT.map_sub]; rfl
  rw [hsub] at hx
  linarith

lemma IsDunfordSchwartz.iterate_integrable {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ k : ℕ, Integrable (T^[k] f) μ
  | 0 => hf
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact hT.integrable (hT.iterate_integrable hf k)

lemma IsDunfordSchwartz.iterate_nonneg {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∀ k : ℕ, ∀ᵐ x ∂μ, 0 ≤ (T^[k] f) x
  | 0 => hf
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact hT.nonneg (hT.iterate_nonneg hf k)

lemma IsDunfordSchwartz.iterate_ae_congr {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f g : X → ℝ} (hfg : f =ᵐ[μ] g) :
    ∀ k : ℕ, T^[k] f =ᵐ[μ] T^[k] g
  | 0 => hfg
  | k + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hT.ae_congr (hT.iterate_ae_congr hfg k)

lemma IsDunfordSchwartz.iterate_add {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) (f g : X → ℝ) :
    ∀ k : ℕ, T^[k] (f + g) = T^[k] f + T^[k] g
  | 0 => rfl
  | k + 1 => by
      simp only [Function.iterate_succ_apply', hT.iterate_add f g k, hT.map_add]

lemma IsDunfordSchwartz.iterate_sub {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) (f g : X → ℝ) :
    ∀ k : ℕ, T^[k] (f - g) = T^[k] f - T^[k] g
  | 0 => rfl
  | k + 1 => by
      simp only [Function.iterate_succ_apply', hT.iterate_sub f g k, hT.map_sub]

lemma IsDunfordSchwartz.iterate_smul {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) (c : ℝ) (f : X → ℝ) :
    ∀ k : ℕ, T^[k] (c • f) = c • T^[k] f
  | 0 => rfl
  | k + 1 => by
      simp only [Function.iterate_succ_apply', hT.iterate_smul c f k, hT.map_smul]

lemma IsDunfordSchwartz.iterate_linfty {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} {C : ℝ} (hf : ∀ᵐ x ∂μ, |f x| ≤ C) :
    ∀ k : ℕ, ∀ᵐ x ∂μ, |(T^[k] f) x| ≤ C
  | 0 => hf
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact hT.linfty_contraction (hT.iterate_linfty hf k)

lemma IsDunfordSchwartz.iterate_l1_contraction {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ k : ℕ, ∫ x, |(T^[k] f) x| ∂μ ≤ ∫ x, |f x| ∂μ
  | 0 => le_rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact (hT.l1_contraction (hT.iterate_integrable hf k)).trans
        (hT.iterate_l1_contraction hf k)

private lemma integrable_sum_range {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ n : ℕ, Integrable (fun x => ∑ k ∈ Finset.range n, (T^[k] f) x) μ
  | 0 => by simp
  | n + 1 => by
      simp only [Finset.sum_range_succ]
      exact (integrable_sum_range hT hf n).add (hT.iterate_integrable hf n)

private lemma integrable_abs_sum_range {g : ℕ → X → ℝ}
    (hg : ∀ n : ℕ, Integrable (g n) μ) :
    ∀ m : ℕ, Integrable (fun x => ∑ n ∈ Finset.range m, |g n x|) μ
  | 0 => by simp
  | m + 1 => by
      simp only [Finset.sum_range_succ]
      exact (integrable_abs_sum_range hg m).add (hg m).abs

lemma IsDunfordSchwartz.cesaroMean_integrable {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : Integrable f μ) (n : ℕ) :
    Integrable (cesaroMean T n f) μ := by
  unfold cesaroMean
  split_ifs
  · exact integrable_zero X ℝ μ
  · exact (integrable_sum_range hT hf n).const_mul _

/-- Partial sum `S_n f = ∑_{k=0}^{n-1} T^k f`. -/
noncomputable def partialSum (T : (X → ℝ) → (X → ℝ)) (n : ℕ) (f : X → ℝ) : X → ℝ :=
  ∑ k ∈ Finset.range n, T^[k] f

/-- Positive maximal partial sum over `0 ≤ n ≤ N` as a function on `X`. -/
noncomputable def maxPartialSum (T : (X → ℝ) → (X → ℝ)) : ℕ → (X → ℝ) → X → ℝ
  | 0, _, _ => 0
  | m + 1, f, x => max (maxPartialSum T m f x) (partialSum T (m + 1) f x)

omit [MeasurableSpace X] in
lemma maxPartialSum_nonneg (T : (X → ℝ) → (X → ℝ)) :
    ∀ (N : ℕ) (f : X → ℝ) (x : X), 0 ≤ maxPartialSum T N f x
  | 0, _, _ => le_rfl
  | m + 1, f, x => le_max_of_le_left (maxPartialSum_nonneg T m f x)

omit [MeasurableSpace X] in
lemma partialSum_le_maxPartialSum (T : (X → ℝ) → (X → ℝ)) :
    ∀ (N : ℕ) (n : ℕ) (_hn : n ≤ N) (f : X → ℝ) (x : X),
      partialSum T n f x ≤ maxPartialSum T N f x
  | 0, 0, _, f, x => by simp [partialSum, maxPartialSum]
  | m + 1, n, hn, f, x => by
      rcases Nat.lt_or_eq_of_le hn with hlt | rfl
      · exact (partialSum_le_maxPartialSum T m n (Nat.lt_succ_iff.mp hlt) f x).trans
          (le_max_left _ _)
      · exact le_max_right _ _

omit [MeasurableSpace X] in
lemma exists_eq_maxPartialSum (T : (X → ℝ) → (X → ℝ)) :
    ∀ (N : ℕ) (f : X → ℝ) (x : X), 0 < maxPartialSum T N f x →
      ∃ n ∈ Finset.Icc 1 N, maxPartialSum T N f x = partialSum T n f x
  | 0, f, x, h => by simp [maxPartialSum] at h
  | m + 1, f, x, h => by
      rcases le_total (maxPartialSum T m f x) (partialSum T (m + 1) f x) with hle | hle
      · refine ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩, ?_⟩
        simp [maxPartialSum, max_eq_right hle]
      · have hpos : 0 < maxPartialSum T m f x := by
          simpa [maxPartialSum, max_eq_left hle] using h
        obtain ⟨n, hn, hmn⟩ := exists_eq_maxPartialSum T m f x hpos
        refine ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
          Nat.le_succ_of_le (Finset.mem_Icc.mp hn).2⟩, ?_⟩
        simpa [maxPartialSum, max_eq_left hle] using hmn

lemma maxPartialSum_integrable {T : (X → ℝ) → (X → ℝ)} (hT : IsDunfordSchwartz μ T)
    {f : X → ℝ} (hf : Integrable f μ) (N : ℕ) :
    Integrable (maxPartialSum T N f) μ := by
  have hint : ∀ n : ℕ, Integrable (partialSum T n f) μ := by
    intro n
    have heq : partialSum T n f = fun x => ∑ k ∈ Finset.range n, (T^[k] f) x := by
      ext x; simp [partialSum]
    rw [heq]
    exact integrable_sum_range hT hf n
  have h_le : ∀ N' : ℕ, ∀ x, ‖maxPartialSum T N' f x‖ ≤
      ∑ n ∈ Finset.range (N' + 1), |partialSum T n f x| := by
    intro N' x
    rw [Real.norm_eq_abs, abs_of_nonneg (maxPartialSum_nonneg T N' f x)]
    induction N' with
    | zero => simp [maxPartialSum]
    | succ m ihm =>
        rw [Finset.sum_range_succ]
        have h1 : maxPartialSum T m f x ≤ ∑ n ∈ Finset.range (m + 1), |partialSum T n f x| := ihm
        have h2 : partialSum T (m + 1) f x ≤ |partialSum T (m + 1) f x| := le_abs_self _
        have h3 : 0 ≤ ∑ n ∈ Finset.range (m + 1), |partialSum T n f x| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h4 : 0 ≤ |partialSum T (m + 1) f x| := abs_nonneg _
        exact max_le (by linarith) (by linarith)
  have h_meas : ∀ N' : ℕ, AEStronglyMeasurable (maxPartialSum T N' f) μ := by
    intro N'
    induction N' with
    | zero => exact aestronglyMeasurable_zero
    | succ m ihm => exact ihm.sup (hint (m + 1)).aestronglyMeasurable
  refine Integrable.mono' (integrable_abs_sum_range hint (N + 1)) (h_meas N)
    (ae_of_all _ (h_le N))

/-- **Hopf's Maximal Ergodic Lemma**:
For any positive `L^1` contraction `T` on an arbitrary measure space `(X, μ)`,
if `E_N = {x | ∃ n ∈ 1..N, 0 < ∑_{k=0}^{n-1} T^k f x}`, then `0 ≤ ∫ x in E_N, f x ∂μ`. -/
theorem hopf_maximal_ergodic {T : (X → ℝ) → (X → ℝ)} (hT : IsDunfordSchwartz μ T)
    {f : X → ℝ} (hf : Integrable f μ) (N : ℕ) :
    0 ≤ ∫ x in {x | 0 < maxPartialSum T N f x}, f x ∂μ := by
  let M := maxPartialSum T N f
  let E : Set X := {x | 0 < M x}
  have hM_nonneg : ∀ x, 0 ≤ M x := maxPartialSum_nonneg T N f
  have hM_int : Integrable M μ := maxPartialSum_integrable hT hf N
  have hTM_int : Integrable (T M) μ := hT.integrable hM_int
  have hTM_nonneg : ∀ᵐ x ∂μ, 0 ≤ T M x := hT.nonneg (ae_of_all _ hM_nonneg)
  have h_le_all : ∀ n ∈ Finset.Icc 1 N, ∀ᵐ x ∂μ,
      partialSum T n f x ≤ f x + T M x := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have h_rec : partialSum T n f = f + T (partialSum T (n - 1) f) := by
      ext x
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
      conv_lhs => rw [hn_eq, partialSum, Finset.sum_range_succ']
      simp only [Function.iterate_zero, id_eq, partialSum, Function.iterate_succ_apply']
      rw [hT.map_sum, add_comm]
    have hS_le_M : ∀ x, partialSum T (n - 1) f x ≤ M x := fun x =>
      partialSum_le_maxPartialSum T N (n - 1) (by omega) f x
    have hT_mono := hT.mono (ae_of_all _ hS_le_M)
    filter_upwards [hT_mono] with x hx
    rw [congr_fun h_rec x]
    change f x + T (partialSum T (n - 1) f) x ≤ f x + T M x
    linarith
  have h_ae_bound : ∀ᵐ x ∂μ, ∀ n ∈ Finset.Icc 1 N,
      partialSum T n f x ≤ f x + T M x :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr h_le_all
  have h_diff_le_E : ∀ᵐ x ∂μ, x ∈ E → M x - T M x ≤ f x := by
    filter_upwards [h_ae_bound] with x hx hxE
    obtain ⟨n, hn_mem, hMx⟩ := exists_eq_maxPartialSum T N f x hxE
    have hxn := hx n hn_mem
    linarith
  have h_diff_le_Ec : ∀ᵐ x ∂μ, x ∉ E → M x - T M x ≤ 0 := by
    filter_upwards [hTM_nonneg] with x hxTM hxEc
    have hMx0 : M x = 0 := le_antisymm (not_lt.mp hxEc) (hM_nonneg x)
    linarith
  let M_mk := hM_int.aemeasurable.mk M
  let E₀ : Set X := {x | 0 < M_mk x}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_lt measurable_const hM_int.aemeasurable.measurable_mk
  have hE_ae : E₀ =ᵐ[μ] E := by
    filter_upwards [hM_int.aemeasurable.ae_eq_mk] with x hx
    simp only [E₀, E, M_mk, Set.mem_ofPred_eq, hx]
  have hE_meas : NullMeasurableSet E μ := hE₀_meas.nullMeasurableSet.congr hE_ae
  have h_int_E : ∫ x in E, (M x - T M x) ∂μ ≤ ∫ x in E, f x ∂μ := by
    rw [← setIntegral_congr_set hE_ae, ← setIntegral_congr_set hE_ae]
    refine setIntegral_mono_ae_restrict (hM_int.sub hTM_int).integrableOn hf.integrableOn ?_
    dsimp only [EventuallyLE]
    rw [ae_restrict_iff' hE₀_meas]
    filter_upwards [h_diff_le_E, hM_int.aemeasurable.ae_eq_mk] with x hx hmk hxE₀
    have hxE : x ∈ E := by simp only [E₀, E, M_mk, Set.mem_ofPred_eq] at hxE₀ ⊢; rw [hmk]; exact hxE₀
    exact hx hxE
  have h_int_Ec : ∫ x in Eᶜ, (M x - T M x) ∂μ ≤ 0 := by
    have h0 : ∫ _ in E₀ᶜ, (0 : ℝ) ∂μ = 0 := integral_zero X ℝ
    rw [← setIntegral_congr_set hE_ae.compl, ← h0]
    refine setIntegral_mono_ae_restrict (hM_int.sub hTM_int).integrableOn
      (integrable_zero X ℝ μ).integrableOn ?_
    dsimp only [EventuallyLE]
    rw [ae_restrict_iff' hE₀_meas.compl]
    filter_upwards [h_diff_le_Ec, hM_int.aemeasurable.ae_eq_mk] with x hx hmk hxE₀c
    have hxEc : x ∉ E := by simp only [Set.mem_compl_iff, E₀, E, M_mk, Set.mem_ofPred_eq] at hxE₀c ⊢; rw [hmk]; exact hxE₀c
    exact hx hxEc
  have h_sum_eq : (∫ x in E, (M x - T M x) ∂μ) + (∫ x in Eᶜ, (M x - T M x) ∂μ) =
      ∫ x, (M x - T M x) ∂μ :=
    integral_add_compl₀ hE_meas (hM_int.sub hTM_int)
  have h_whole_nonneg : 0 ≤ ∫ x, (M x - T M x) ∂μ := by
    rw [integral_sub hM_int hTM_int, sub_nonneg]
    have h1 : ∫ x, T M x ∂μ ≤ ∫ x, |T M x| ∂μ :=
      integral_mono hTM_int hTM_int.abs fun x => le_abs_self _
    have h2 : ∫ x, |T M x| ∂μ ≤ ∫ x, |M x| ∂μ := hT.l1_contraction hM_int
    have h3 : ∫ x, |M x| ∂μ = ∫ x, M x ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (hM_nonneg x))
    linarith
  linarith

/-- **Dunford-Schwartz Maximal Ergodic Inequality**:
On a finite measure space `(X, μ)`, for any `0 < λ` and `f ∈ L^1(μ)`,
`λ * μ.real {x | ∃ n ∈ Finset.Icc 1 N, λ < cesaroMean T n f x} ≤ ∫ x, |f x| ∂μ`. -/
theorem maximal_ergodic_ineq [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : Integrable f μ)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    lam * μ.real {x | ∃ n ∈ Finset.Icc 1 N, lam < cesaroMean T n f x} ≤
      ∫ x, |f x| ∂μ := by
  let g : X → ℝ := fun x => f x - lam
  have hg_int : Integrable g μ := hf.sub (integrable_const lam)
  have hT1 : ∀ᵐ x ∂μ, T (fun _ => 1) x ≤ 1 := by
    have h1 := hT.linfty_contraction (f := fun _ => (1 : ℝ)) (C := 1) (ae_of_all _ fun _ => by norm_num)
    filter_upwards [h1] with x hx
    exact (le_abs_self _).trans hx
  have hTk1 : ∀ k : ℕ, ∀ᵐ x ∂μ, (T^[k] (fun _ => (1 : ℝ))) x ≤ 1 := by
    intro k
    have hk := hT.iterate_linfty (f := fun _ => (1 : ℝ)) (C := 1)
      (ae_of_all _ fun _ => by norm_num) k
    filter_upwards [hk] with x hx
    exact (le_abs_self _).trans hx
  have h_ae_1 : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range (N + 1), (T^[k] (fun _ => (1 : ℝ))) x ≤ 1 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ => hTk1 k
  have hS_sub : ∀ n : ℕ, partialSum T n g =
      partialSum T n f - lam • partialSum T n (fun _ => 1) := by
    intro n
    ext x
    simp only [partialSum, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : T^[k] g = T^[k] f - lam • T^[k] (fun _ => 1) := by
      have hg_eq : g = f - lam • (fun _ => (1 : ℝ)) := by
        ext y; simp [g]
      rw [hg_eq, hT.iterate_sub, hT.iterate_smul]
    rw [h1]
    rfl
  let E : Set X := {x | ∃ n ∈ Finset.Icc 1 N, lam < cesaroMean T n f x}
  let E' : Set X := {x | 0 < maxPartialSum T N g x}
  have hE_sub : ∀ᵐ x ∂μ, x ∈ E → x ∈ E' := by
    filter_upwards [h_ae_1] with x hx1 hxE
    rcases hxE with ⟨n, hn, hlt⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn0 : n ≠ 0 := by omega
    have hmean : cesaroMean T n f x = (n : ℝ)⁻¹ * partialSum T n f x := by
      simp [cesaroMean, hn0, partialSum]
    rw [hmean] at hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hS_gt : n * lam < partialSum T n f x := by
      rwa [inv_mul_eq_div, lt_div_iff₀ hn_pos, mul_comm] at hlt
    have h1_sum : partialSum T n (fun _ => (1 : ℝ)) x ≤ n := by
      simp only [partialSum, Finset.sum_apply]
      calc ∑ k ∈ Finset.range n, (T^[k] (fun _ => (1 : ℝ))) x
          ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum fun k hk =>
              hx1 k (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega)))
        _ = n := by simp
    have hg_pos : 0 < partialSum T n g x := by
      rw [hS_sub n]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    exact lt_of_lt_of_le hg_pos (partialSum_le_maxPartialSum T N n (by omega) g x)
  have h_hopf := hopf_maximal_ergodic hT hg_int N
  have hE'_meas : NullMeasurableSet E' μ := by
    have hM_int := maxPartialSum_integrable hT hg_int N
    refine (measurableSet_lt (measurable_const : Measurable (fun _ : X => (0 : ℝ)))
      hM_int.aemeasurable.measurable_mk).nullMeasurableSet.congr ?_
    filter_upwards [hM_int.aemeasurable.ae_eq_mk] with x hx
    simp only [E', Set.mem_ofPred_eq, hx]
  have h_int_E' : 0 ≤ (∫ x in E', f x ∂μ) - lam * μ.real E' := by
    have h_eq : ∫ x in E', g x ∂μ = (∫ x in E', f x ∂μ) - ∫ x in E', lam ∂μ :=
      integral_sub hf.integrableOn (integrable_const lam).integrableOn
    have h_const : ∫ _ in E', lam ∂μ = lam * μ.real E' := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    linarith [h_hopf, h_eq, h_const]
  have h_f_le : ∫ x in E', f x ∂μ ≤ ∫ x, |f x| ∂μ := by
    have h1 : ∫ x in E', f x ∂μ ≤ ∫ x in E', |f x| ∂μ :=
      setIntegral_mono_ae hf.integrableOn hf.abs.integrableOn (ae_of_all _ fun x => le_abs_self (f x))
    have h2 : ∫ x in E', |f x| ∂μ ≤ ∫ x, |f x| ∂μ :=
      setIntegral_le_integral hf.abs (ae_of_all _ fun _ => abs_nonneg _)
    exact h1.trans h2
  have h_meas_le : μ.real E ≤ μ.real E' := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top μ E') (measure_mono_ae hE_sub)
  have h_lam_le : lam * μ.real E ≤ lam * μ.real E' :=
    mul_le_mul_of_nonneg_left h_meas_le hlam.le
  linarith

/-- Absolute-value version of the Dunford-Schwartz maximal ergodic inequality. -/
theorem maximal_ergodic_ineq_abs [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : Integrable f μ)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    lam * μ.real {x | ∃ n ∈ Finset.Icc 1 N, lam < |cesaroMean T n f x|} ≤
      ∫ x, |f x| ∂μ := by
  have h_abs_le : ∀ n : ℕ, ∀ᵐ x ∂μ, |cesaroMean T n f x| ≤ cesaroMean T n (fun y => |f y|) x := by
    intro n
    by_cases hn0 : n = 0
    · simp [cesaroMean, hn0]
    · have hk_le : ∀ k : ℕ, ∀ᵐ x ∂μ, |(T^[k] f) x| ≤ (T^[k] (fun y => |f y|)) x := by
        intro k
        have hpos : ∀ᵐ x ∂μ, (T^[k] f) x ≤ (T^[k] (fun y => |f y|)) x := by
          have h1 : ∀ᵐ x ∂μ, f x ≤ |f x| := ae_of_all _ fun x => le_abs_self _
          induction k with
          | zero => exact h1
          | succ m ihm =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact hT.mono ihm
        have hneg : ∀ᵐ x ∂μ, -(T^[k] f) x ≤ (T^[k] (fun y => |f y|)) x := by
          have h1 : ∀ᵐ x ∂μ, (-f) x ≤ |f x| := ae_of_all _ fun x => neg_le_abs _
          have hneg_it : ∀ m, (T^[m] (-f)) = -(T^[m] f) := by
            intro m
            have hneg_smul : (-f : X → ℝ) = (-1 : ℝ) • f := by ext y; simp
            rw [hneg_smul, hT.iterate_smul]
            ext y; simp
          have h_aux : ∀ᵐ x ∂μ, (T^[k] (-f)) x ≤ (T^[k] (fun y => |f y|)) x := by
            clear hpos
            induction k with
            | zero => exact h1
            | succ m ihm =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                exact hT.mono ihm
          filter_upwards [h_aux] with x hx
          rwa [congr_fun (hneg_it k) x] at hx
        filter_upwards [hpos, hneg] with x hx1 hx2
        exact abs_le.mpr ⟨by linarith, hx1⟩
      have h_ae_k : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range n, |(T^[k] f) x| ≤ (T^[k] (fun y => |f y|)) x :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ => hk_le k
      filter_upwards [h_ae_k] with x hx
      simp only [cesaroMean, hn0, ↓reduceIte]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hx)
  have h_ae_all : ∀ᵐ x ∂μ, ∀ n ∈ Finset.Icc 1 N,
      |cesaroMean T n f x| ≤ cesaroMean T n (fun y => |f y|) x :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun n _ => h_abs_le n
  have hsub : ∀ᵐ x ∂μ,
      x ∈ {x | ∃ n ∈ Finset.Icc 1 N, lam < |cesaroMean T n f x|} →
        x ∈ {x | ∃ n ∈ Finset.Icc 1 N, lam < cesaroMean T n (fun y => |f y|) x} := by
    filter_upwards [h_ae_all] with x hx ⟨n, hn, hlt⟩
    exact ⟨n, hn, lt_of_lt_of_le hlt (hx n hn)⟩
  have h_meas_le : μ.real {x | ∃ n ∈ Finset.Icc 1 N, lam < |cesaroMean T n f x|} ≤
      μ.real {x | ∃ n ∈ Finset.Icc 1 N, lam < cesaroMean T n (fun y => |f y|) x} := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  have h_max := maximal_ergodic_ineq hT hf.abs hlam N
  have h_abs_abs : ∫ x, ‖f x‖ ∂μ = ∫ x, |f x| ∂μ := by
    simp_rw [Real.norm_eq_abs]
  rw [show (∫ x, |(fun y => |f y|) x| ∂μ) = ∫ x, |f x| ∂μ from
    integral_congr_ae (ae_of_all _ fun x => abs_abs (f x))] at h_max
  exact (mul_le_mul_of_nonneg_left h_meas_le hlam.le).trans h_max

/-- `L^2` contraction for bounded functions under a positive `L^1`-`L^∞` contraction. -/
theorem l2_contraction [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf_int : Integrable f μ)
    {C : ℝ} (hf_bdd : ∀ᵐ x ∂μ, |f x| ≤ C) :
    ∫ x, (T f x) ^ 2 ∂μ ≤ ∫ x, (f x) ^ 2 ∂μ := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  have hne : (ae μ).NeBot := ae_neBot.mpr hμ
  let g : X → ℝ := fun x => |f x|
  have hg_int : Integrable g μ := hf_int.abs
  have hg_bdd : ∀ᵐ x ∂μ, |g x| ≤ C := by
    filter_upwards [hf_bdd] with x hx
    simpa [g, abs_abs] using hx
  have hg2_int : Integrable (fun x => (g x) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (C ^ 2))
      (hg_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hf_bdd] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hx' : g x ≤ C := hx
    exact sq_le_sq' (by linarith [abs_nonneg (f x)]) hx'
  have hTf_le_Tg : ∀ᵐ x ∂μ, |T f x| ≤ T g x := by
    have hpos := hT.mono (ae_of_all _ fun x => le_abs_self (f x))
    have hneg := hT.mono (ae_of_all _ fun x => neg_le_abs (f x))
    have hneg_eq : T (fun x => -f x) = fun x => -T f x := by
      have h : (fun x => -f x) = (-1 : ℝ) • f := by ext y; simp
      rw [h, hT.map_smul]
      ext y; simp
    rw [hneg_eq] at hneg
    filter_upwards [hpos, hneg] with x hx1 hx2
    exact abs_le.mpr ⟨by linarith, hx1⟩
  have hT1 : ∀ᵐ x ∂μ, T (fun _ => 1) x ≤ 1 := by
    have h1 := hT.linfty_contraction (f := fun _ => (1 : ℝ)) (C := 1) (ae_of_all _ fun _ => by norm_num)
    filter_upwards [h1] with x hx
    exact (le_abs_self _).trans hx
  have h_rat : ∀ q : ℚ, ∀ᵐ x ∂μ, 2 * (q : ℝ) * T g x ≤ T (fun y => (g y) ^ 2) x + (q : ℝ) ^ 2 := by
    intro q
    have hpt : ∀ x, ((2 * (q : ℝ)) • g) x ≤ ((fun y => (g y) ^ 2) + (q : ℝ) ^ 2 • (fun _ : X => (1 : ℝ))) x := fun x => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      nlinarith [sq_nonneg (g x - (q : ℝ))]
    have hmono := hT.mono (ae_of_all _ hpt)
    have hlin1 : T ((2 * (q : ℝ)) • g) = (2 * (q : ℝ)) • T g := hT.map_smul _ _
    have hlin2 : T ((fun y => (g y) ^ 2) + (q : ℝ) ^ 2 • (fun _ : X => (1 : ℝ))) =
        T (fun y => (g y) ^ 2) + (q : ℝ) ^ 2 • T (fun _ => 1) := by
      rw [hT.map_add, hT.map_smul]
    filter_upwards [hmono, hT1] with x hmx hx1
    rw [hlin1, hlin2] at hmx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmx
    have hq2 : 0 ≤ (q : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have h_ae_rat : ∀ᵐ x ∂μ, ∀ q : ℚ,
      2 * (q : ℝ) * T g x ≤ T (fun y => (g y) ^ 2) x + (q : ℝ) ^ 2 :=
    ae_all_iff.mpr h_rat
  have h_sq_le : ∀ᵐ x ∂μ, (T g x) ^ 2 ≤ T (fun y => (g y) ^ 2) x := by
    filter_upwards [h_ae_rat] with x hx
    have hle : ∀ r : ℝ, 2 * r * T g x - r ^ 2 ≤ T (fun y => (g y) ^ 2) x := by
      intro r
      by_contra hlt
      push Not at hlt
      have hcont : Continuous (fun t : ℝ => 2 * t * T g x - t ^ 2) := by fun_prop
      have hopen : IsOpen {t : ℝ | T (fun y => (g y) ^ 2) x < 2 * t * T g x - t ^ 2} :=
        isOpen_lt continuous_const hcont
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen r hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r - δ < r + δ by linarith)
      have hq_mem : (q : ℝ) ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
      have hq_lt : T (fun y => (g y) ^ 2) x < 2 * (q : ℝ) * T g x - (q : ℝ) ^ 2 := hball hq_mem
      have hq_le := hx q
      linarith
    have h0 := hle (T g x)
    linarith
  have hTg_bdd : ∀ᵐ x ∂μ, |T g x| ≤ C := hT.linfty_contraction hg_bdd
  have hTg_int : Integrable (T g) μ := hT.integrable hg_int
  have hTg2_int : Integrable (fun x => (T g x) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (C ^ 2))
      (hTg_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hTg_bdd] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hTf2_int : Integrable (fun x => (T f x) ^ 2) μ := by
    refine Integrable.mono' hTg2_int
      ((hT.integrable hf_int).aestronglyMeasurable.pow 2) ?_
    filter_upwards [hTf_le_Tg] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ T g x := (abs_nonneg (T f x)).trans hx
    exact sq_le_sq' (by linarith [abs_le.mp hx]) (abs_le.mp hx).2
  have hT_g2_int : Integrable (T (fun y => (g y) ^ 2)) μ := hT.integrable hg2_int
  calc ∫ x, (T f x) ^ 2 ∂μ
      ≤ ∫ x, (T g x) ^ 2 ∂μ := by
        refine integral_mono_ae hTf2_int hTg2_int ?_
        filter_upwards [hTf_le_Tg] with x hx
        have h1 : 0 ≤ T g x := (abs_nonneg (T f x)).trans hx
        exact sq_le_sq' (by linarith [abs_le.mp hx]) (abs_le.mp hx).2
    _ ≤ ∫ x, T (fun y => (g y) ^ 2) x ∂μ := integral_mono_ae hTg2_int hT_g2_int h_sq_le
    _ ≤ ∫ x, |T (fun y => (g y) ^ 2) x| ∂μ :=
        integral_mono hT_g2_int hT_g2_int.abs (fun x => le_abs_self _)
    _ ≤ ∫ x, |(g x) ^ 2| ∂μ := hT.l1_contraction hg2_int
    _ = ∫ x, (f x) ^ 2 ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [abs_of_nonneg (sq_nonneg _)]
        simp [g, sq_abs]

private def trunc (m : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  max (-(m : ℝ)) (min (m : ℝ) (f x))

omit [MeasurableSpace X] in
private lemma trunc_abs_le (m : ℕ) (f : X → ℝ) (x : X) : |trunc m f x| ≤ m := by
  unfold trunc
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

omit [MeasurableSpace X] in
private lemma trunc_abs_le_abs (m : ℕ) (f : X → ℝ) (x : X) : |trunc m f x| ≤ |f x| := by
  unfold trunc
  rw [abs_le]
  have h1 : -|f x| ≤ f x := neg_abs_le (f x)
  have h2 : f x ≤ |f x| := le_abs_self (f x)
  constructor
  · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (f x)]) h1)
  · exact max_le (by linarith [abs_nonneg (f x)]) ((min_le_right _ _).trans h2)

omit [MeasurableSpace X] in
private lemma trunc_tendsto (f : X → ℝ) (x : X) :
    Tendsto (fun m : ℕ => trunc m f x) atTop (𝓝 (f x)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |f x| + 1) fun m hm => ?_
  have hle : |f x| ≤ m := by
    have : (Nat.ceil |f x| : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
    exact (Nat.le_ceil |f x|).trans this
  have h1 : -(m : ℝ) ≤ f x := (neg_le_neg hle).trans (neg_abs_le (f x))
  have h2 : f x ≤ (m : ℝ) := (le_abs_self (f x)).trans hle
  simp [trunc, min_eq_right h2, max_eq_right h1]

private lemma trunc_integrable (m : ℕ) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (trunc m f) μ := by
  have h_meas : AEStronglyMeasurable (trunc m f) μ :=
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hf.aestronglyMeasurable)
  exact hf.abs.mono' h_meas (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact trunc_abs_le_abs m f x)

private lemma memLp_two_of_bdd [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hbdd : ∀ᵐ x ∂μ, |f x| ≤ C) :
    MemLp f 2 μ := by
  refine MemLp.of_bound hf C ?_
  filter_upwards [hbdd] with x hx
  simpa [Real.norm_eq_abs] using hx

private lemma l2_norm_sq_eq_integral {u : X →₂[μ] ℝ} :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [sq]

/-- Extension of `l2_contraction` to all `f ∈ L^2(μ)`. -/
theorem l2_contraction_memLp [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : MemLp f 2 μ) :
    MemLp (T f) 2 μ ∧ ∫ x, (T f x) ^ 2 ∂μ ≤ ∫ x, (f x) ^ 2 ∂μ := by
  have hf_int : Integrable f μ := hf.integrable one_le_two
  have hTf_int : Integrable (T f) μ := hT.integrable hf_int
  have hf2_int : Integrable (fun x => (f x) ^ 2) μ := by
    simpa [sq] using hf.integrable_sq
  have h_trunc_memLp : ∀ m : ℕ, MemLp (trunc m f) 2 μ := fun m =>
    memLp_two_of_bdd (trunc_integrable m hf_int).aestronglyMeasurable
      (ae_of_all _ (trunc_abs_le m f))
  have h_Ttrunc_memLp : ∀ m : ℕ, MemLp (T (trunc m f)) 2 μ := fun m =>
    memLp_two_of_bdd (hT.integrable (trunc_integrable m hf_int)).aestronglyMeasurable
      (hT.linfty_contraction (ae_of_all _ (trunc_abs_le m f)))
  let u : ℕ → (X →₂[μ] ℝ) := fun m => (h_Ttrunc_memLp m).toLp (T (trunc m f))
  let v : ℕ → (X →₂[μ] ℝ) := fun m => (h_trunc_memLp m).toLp (trunc m f)
  let f_L2 : X →₂[μ] ℝ := hf.toLp f
  have hv_tendsto : Tendsto v atTop (𝓝 f_L2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_sq : Tendsto (fun m => ‖v m - f_L2‖ ^ 2) atTop (𝓝 0) := by
      have h_eq : ∀ m, ‖v m - f_L2‖ ^ 2 = ∫ x, (trunc m f x - f x) ^ 2 ∂μ := by
        intro m
        rw [l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        have hvm : (v m : X → ℝ) =ᵐ[μ] trunc m f := MemLp.coeFn_toLp (h_trunc_memLp m)
        have hfL : (f_L2 : X → ℝ) =ᵐ[μ] f := MemLp.coeFn_toLp hf
        have hsub : ((v m - f_L2 : X →₂[μ] ℝ) : X → ℝ) =ᵐ[μ] (v m : X → ℝ) - (f_L2 : X → ℝ) :=
          Lp.coeFn_sub (v m) f_L2
        filter_upwards [hvm, hfL, hsub] with x hx1 hx2 hx3
        rw [hx3]
        simp [hx1, hx2]
      simp_rw [h_eq]
      have h_dom := tendsto_integral_of_dominated_convergence (fun x => 4 * (f x) ^ 2)
        (fun m => ((trunc_integrable m hf_int).sub hf_int).aestronglyMeasurable.pow 2)
        (hf2_int.const_mul 4)
        (fun m => ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |trunc m f x - f x| ≤ 2 * |f x| := by
            have := trunc_abs_le_abs m f x
            have := abs_sub (trunc m f x) (f x)
            linarith
          have h2 : (trunc m f x - f x) ^ 2 ≤ (2 * |f x|) ^ 2 :=
            sq_le_sq' (by linarith [abs_le.mp h1]) (abs_le.mp h1).2
          change (trunc m f x - f x) ^ 2 ≤ 4 * f x ^ 2
          linarith [show (2 * |f x|) ^ 2 = 4 * (f x) ^ 2 by rw [mul_pow, sq_abs]; ring])
        (ae_of_all _ fun x => by
          have ht := (trunc_tendsto f x).sub_const (f x)
          rw [sub_self] at ht
          simpa using ht.pow 2)
      simp only [Pi.pow_apply, Pi.sub_apply, integral_zero] at h_dom
      exact h_dom
    have h_sqrt : Tendsto (fun m => Real.sqrt (‖v m - f_L2‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp h_sq
    simpa [Real.sqrt_sq (norm_nonneg _)] using h_sqrt
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hv_cauchy : CauchySeq v := hv_tendsto.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv_cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h_le : ‖u m - u n‖ ^ 2 ≤ ‖v m - v n‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
      have hum : (u m : X → ℝ) =ᵐ[μ] T (trunc m f) := MemLp.coeFn_toLp (h_Ttrunc_memLp m)
      have hun : (u n : X → ℝ) =ᵐ[μ] T (trunc n f) := MemLp.coeFn_toLp (h_Ttrunc_memLp n)
      have hvm : (v m : X → ℝ) =ᵐ[μ] trunc m f := MemLp.coeFn_toLp (h_trunc_memLp m)
      have hvn : (v n : X → ℝ) =ᵐ[μ] trunc n f := MemLp.coeFn_toLp (h_trunc_memLp n)
      have hsub_u := Lp.coeFn_sub (u m) (u n)
      have hsub_v := Lp.coeFn_sub (v m) (v n)
      have h_eq1 : ∫ x, ((u m - u n : X →₂[μ] ℝ) x) ^ 2 ∂μ =
          ∫ x, (T (trunc m f - trunc n f) x) ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hum, hun, hsub_u] with x h1 h2 h3
        rw [h3]
        simp only [Pi.sub_apply, h1, h2, hT.map_sub]
      have h_eq2 : ∫ x, ((v m - v n : X →₂[μ] ℝ) x) ^ 2 ∂μ =
          ∫ x, (trunc m f x - trunc n f x) ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hvm, hvn, hsub_v] with x h1 h2 h3
        rw [h3]
        simp [h1, h2]
      rw [h_eq1, h_eq2]
      refine l2_contraction hT ((trunc_integrable m hf_int).sub (trunc_integrable n hf_int))
        (C := (m : ℝ) + n) ?_
      refine ae_of_all _ fun x => ?_
      exact (abs_sub _ _).trans (add_le_add (trunc_abs_le m f x) (trunc_abs_le n f x))
    have hnorm_le : ‖u m - u n‖ ≤ ‖v m - v n‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (u m - u n)), ← Real.sqrt_sq (norm_nonneg (v m - v n))]
      exact Real.sqrt_le_sqrt h_le
    rw [← dist_eq_norm (v m) (v n)] at hnorm_le
    rw [dist_eq_norm]
    exact hnorm_le.trans_lt (hN m hm n hn)
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hu_L1 : Tendsto (fun m => ∫ x, |T (trunc m f) x - T f x| ∂μ) atTop (𝓝 0) := by
    have hv_L1 : Tendsto (fun m => ∫ x, |trunc m f x - f x| ∂μ) atTop (𝓝 0) := by
      have hv_L1' := tendsto_integral_of_dominated_convergence (fun x => 2 * |f x|)
        (fun m => ((trunc_integrable m hf_int).sub hf_int).norm.aestronglyMeasurable)
        (hf_int.abs.const_mul 2)
        (fun m => ae_of_all _ fun x => by
          simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by linarith [trunc_abs_le_abs m f x]))
        (ae_of_all _ fun x => by
          have ht := (trunc_tendsto f x).sub_const (f x)
          rw [sub_self] at ht
          have h0 : Tendsto (fun n => |trunc n f x - f x|) atTop (𝓝 |0|) :=
            continuous_abs.continuousAt.tendsto.comp ht
          rw [abs_zero] at h0
          exact h0)
      simp only [Pi.sub_apply, Real.norm_eq_abs, integral_zero] at hv_L1'
      exact hv_L1'
    refine squeeze_zero (fun m => integral_nonneg fun x => abs_nonneg _) (fun m => ?_) hv_L1
    have h_eq : ∫ x, |T (trunc m f) x - T f x| ∂μ = ∫ x, |T (trunc m f - f) x| ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [hT.map_sub]
      rfl
    rw [h_eq]
    exact hT.l1_contraction ((trunc_integrable m hf_int).sub hf_int)
  have hu_lim_L1 : Tendsto (fun m => ∫ x, |T (trunc m f) x - (u_lim : X → ℝ) x| ∂μ) atTop (𝓝 0) := by
    have h_le : ∀ m, ∫ x, |T (trunc m f) x - (u_lim : X → ℝ) x| ∂μ ≤
        ((1 + μ.real Set.univ) / 2) * ‖u m - u_lim‖ := by
      intro m
      have h_eq : ∫ x, |T (trunc m f) x - (u_lim : X → ℝ) x| ∂μ =
          ∫ x, |((u m - u_lim : X →₂[μ] ℝ) x)| ∂μ := by
        refine integral_congr_ae ?_
        have hum : (u m : X → ℝ) =ᵐ[μ] T (trunc m f) := MemLp.coeFn_toLp (h_Ttrunc_memLp m)
        have hsub := Lp.coeFn_sub (u m) u_lim
        filter_upwards [hum, hsub] with x h1 h2
        rw [h2]
        simp [h1]
      rw [h_eq]
      set r : ℝ := ‖u m - u_lim‖
      have hr : 0 ≤ r := norm_nonneg _
      by_cases hr0 : r = 0
      · have hw0 : u m - u_lim = 0 := norm_eq_zero.mp hr0
        have h_ae0 : ((u m - u_lim : X →₂[μ] ℝ) : X → ℝ) =ᵐ[μ] 0 := by
          rw [hw0]; exact Lp.coeFn_zero _ _ _
        have h0 : ∫ x, |((u m - u_lim : X →₂[μ] ℝ) x)| ∂μ = 0 := by
          rw [integral_congr_ae (h_ae0.mono fun x hx => show |((u m - u_lim : X →₂[μ] ℝ) x)| = |(0 : ℝ)| by
            rw [hx]; rfl)]
          simp
        rw [h0, hr0, mul_zero]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        have hint_w : Integrable (fun x => |((u m - u_lim : X →₂[μ] ℝ) x)|) μ :=
          ((Lp.memLp (u m - u_lim)).integrable one_le_two).abs
        have hint_w2 : Integrable (fun x => ((u m - u_lim : X →₂[μ] ℝ) x) ^ 2) μ := by
          simpa [sq] using (Lp.memLp (u m - u_lim)).integrable_sq
        have h_pt : ∀ x, |((u m - u_lim : X →₂[μ] ℝ) x)| ≤
            ((u m - u_lim : X →₂[μ] ℝ) x) ^ 2 / (2 * r) + r / 2 := by
          intro x
          have hsq : 0 ≤ (|((u m - u_lim : X →₂[μ] ℝ) x)| - r) ^ 2 := sq_nonneg _
          have habs2 : |((u m - u_lim : X →₂[μ] ℝ) x)| ^ 2 = ((u m - u_lim : X →₂[μ] ℝ) x) ^ 2 :=
            sq_abs _
          have hmul : 2 * r * |((u m - u_lim : X →₂[μ] ℝ) x)| ≤
              ((u m - u_lim : X →₂[μ] ℝ) x) ^ 2 + r ^ 2 := by linarith
          rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * r)]
          have hrhs : (((u m - u_lim : X →₂[μ] ℝ) x) ^ 2 / (2 * r) + r / 2) * (2 * r) =
              ((u m - u_lim : X →₂[μ] ℝ) x) ^ 2 + r ^ 2 := by
            field_simp [hr_pos.ne']
          linarith
        have h_int_le : ∫ x, |((u m - u_lim : X →₂[μ] ℝ) x)| ∂μ ≤
            (∫ x, ((u m - u_lim : X →₂[μ] ℝ) x) ^ 2 ∂μ) / (2 * r) + (r / 2) * μ.real Set.univ := by
          calc ∫ x, |((u m - u_lim : X →₂[μ] ℝ) x)| ∂μ
              ≤ ∫ x, (((u m - u_lim : X →₂[μ] ℝ) x) ^ 2 / (2 * r) + r / 2) ∂μ :=
                integral_mono hint_w ((hint_w2.div_const _).add (integrable_const _)) h_pt
            _ = (∫ x, ((u m - u_lim : X →₂[μ] ℝ) x) ^ 2 ∂μ) / (2 * r) + (r / 2) * μ.real Set.univ := by
                rw [integral_add (hint_w2.div_const _) (integrable_const _),
                  integral_div, integral_const, Measure.real_def, smul_eq_mul, mul_comm (μ Set.univ).toReal]
        rw [← l2_norm_sq_eq_integral] at h_int_le
        have h_simp : r ^ 2 / (2 * r) + r / 2 * μ.real Set.univ = ((1 + μ.real Set.univ) / 2) * r := by
          field_simp [hr_pos.ne']
        change _ ≤ ((1 + μ.real Set.univ) / 2) * r
        linarith
    refine squeeze_zero (fun m => integral_nonneg fun _ => abs_nonneg _) h_le ?_
    have ht : Tendsto (fun m => ‖u m - u_lim‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
    simpa using tendsto_const_nhds.mul ht
  have h_ae_eq : (u_lim : X → ℝ) =ᵐ[μ] T f := by
    have h_zero : ∫ x, |(u_lim : X → ℝ) x - T f x| ∂μ = 0 := by
      have h_int_diff : Integrable (fun x => |(u_lim : X → ℝ) x - T f x|) μ :=
        (((Lp.memLp u_lim).integrable one_le_two).sub hTf_int).abs
      have h_le : ∀ m, ∫ x, |(u_lim : X → ℝ) x - T f x| ∂μ ≤
          (∫ x, |T (trunc m f) x - (u_lim : X → ℝ) x| ∂μ) +
            ∫ x, |T (trunc m f) x - T f x| ∂μ := by
        intro m
        have h1 : Integrable (fun x => |T (trunc m f) x - (u_lim : X → ℝ) x|) μ :=
          ((hT.integrable (trunc_integrable m hf_int)).sub ((Lp.memLp u_lim).integrable one_le_two)).abs
        have h2 : Integrable (fun x => |T (trunc m f) x - T f x|) μ :=
          ((hT.integrable (trunc_integrable m hf_int)).sub hTf_int).abs
        rw [← integral_add h1 h2]
        refine integral_mono h_int_diff (h1.add h2) fun x => ?_
        have htri := abs_sub_le ((u_lim : X → ℝ) x) (T (trunc m f) x) (T f x)
        rwa [abs_sub_comm ((u_lim : X → ℝ) x) (T (trunc m f) x)] at htri
      have h_lim : Tendsto (fun m =>
          (∫ x, |T (trunc m f) x - (u_lim : X → ℝ) x| ∂μ) +
            ∫ x, |T (trunc m f) x - T f x| ∂μ) atTop (𝓝 0) := by
        simpa using hu_lim_L1.add hu_L1
      exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h_lim h_le)
        (integral_nonneg fun _ => abs_nonneg _)
    have h_int_diff : Integrable (fun x => |(u_lim : X → ℝ) x - T f x|) μ :=
      (((Lp.memLp u_lim).integrable one_le_two).sub hTf_int).abs
    have h_ae0 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) h_int_diff).mp h_zero
    filter_upwards [h_ae0] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  refine ⟨(Lp.memLp u_lim).ae_eq h_ae_eq, ?_⟩
  have h_norm_u : Tendsto (fun m => ‖u m‖ ^ 2) atTop (𝓝 (‖u_lim‖ ^ 2)) :=
    (hu_lim.norm).pow 2
  have h_norm_v : Tendsto (fun m => ‖v m‖ ^ 2) atTop (𝓝 (‖f_L2‖ ^ 2)) :=
    (hv_tendsto.norm).pow 2
  have h_le_uv : ∀ m, ‖u m‖ ^ 2 ≤ ‖v m‖ ^ 2 := by
    intro m
    rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
    have hum : (u m : X → ℝ) =ᵐ[μ] T (trunc m f) := MemLp.coeFn_toLp (h_Ttrunc_memLp m)
    have hvm : (v m : X → ℝ) =ᵐ[μ] trunc m f := MemLp.coeFn_toLp (h_trunc_memLp m)
    have h_u_eq : ∫ x, ((u m : X →₂[μ] ℝ) x) ^ 2 ∂μ = ∫ x, (T (trunc m f) x) ^ 2 ∂μ :=
      integral_congr_ae (hum.mono fun x hx => by dsimp only; rw [hx])
    have h_v_eq : ∫ x, ((v m : X →₂[μ] ℝ) x) ^ 2 ∂μ = ∫ x, (trunc m f x) ^ 2 ∂μ :=
      integral_congr_ae (hvm.mono fun x hx => by dsimp only; rw [hx])
    rw [h_u_eq, h_v_eq]
    exact l2_contraction hT (trunc_integrable m hf_int) (ae_of_all _ (trunc_abs_le m f))
  have h_lim_le : ‖u_lim‖ ^ 2 ≤ ‖f_L2‖ ^ 2 :=
    le_of_tendsto_of_tendsto h_norm_u h_norm_v (Eventually.of_forall h_le_uv)
  have h_eq_Tf : ∫ x, (T f x) ^ 2 ∂μ = ‖u_lim‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    exact integral_congr_ae (h_ae_eq.symm.mono fun x hx => by dsimp only; rw [hx])
  have h_eq_f : ∫ x, (f x) ^ 2 ∂μ = ‖f_L2‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    have hfL : (f_L2 : X → ℝ) =ᵐ[μ] f := MemLp.coeFn_toLp hf
    exact integral_congr_ae (hfL.symm.mono fun x hx => by dsimp only; rw [hx])
  linarith

/-- Lift a Dunford-Schwartz operator `T` to a bounded linear contraction on `L^2(μ)`. -/
noncomputable def toL2Op [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) : (X →₂[μ] ℝ) →L[ℝ] (X →₂[μ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => (l2_contraction_memLp hT (Lp.memLp u)).1.toLp (T u)
      map_add' := fun u v => by
        rw [Lp.ext_iff]
        have h1 : (((l2_contraction_memLp hT (Lp.memLp (u + v))).1.toLp (T ⇑(u + v)) : X →₂[μ] ℝ) : X → ℝ) =ᵐ[μ]
            T ⇑(u + v) := MemLp.coeFn_toLp (l2_contraction_memLp hT (Lp.memLp (u + v))).1
        have h2 : (((l2_contraction_memLp hT (Lp.memLp u)).1.toLp (T ⇑u) : X →₂[μ] ℝ) : X → ℝ) =ᵐ[μ]
            T ⇑u := MemLp.coeFn_toLp (l2_contraction_memLp hT (Lp.memLp u)).1
        have h3 : (((l2_contraction_memLp hT (Lp.memLp v)).1.toLp (T ⇑v) : X →₂[μ] ℝ) : X → ℝ) =ᵐ[μ]
            T ⇑v := MemLp.coeFn_toLp (l2_contraction_memLp hT (Lp.memLp v)).1
        have hadd := Lp.coeFn_add ((l2_contraction_memLp hT (Lp.memLp u)).1.toLp (T ⇑u))
          ((l2_contraction_memLp hT (Lp.memLp v)).1.toLp (T ⇑v))
        have hT_uv : T ⇑(u + v : X →₂[μ] ℝ) =ᵐ[μ] T ⇑u + T ⇑v := by
          have huv := Lp.coeFn_add u v
          have h1' : T ⇑(u + v : X →₂[μ] ℝ) =ᵐ[μ] T ((u : X → ℝ) + (v : X → ℝ)) :=
            hT.ae_congr huv
          filter_upwards [h1'] with x hx
          rw [hx, hT.map_add]
        filter_upwards [h1, h2, h3, hadd, hT_uv] with x hx1 hx2 hx3 hxadd hxuv
        change (((l2_contraction_memLp hT (Lp.memLp (u + v))).1.toLp (T ⇑(u + v)) : X →₂[μ] ℝ) : X → ℝ) x = _
        rw [hx1, hxadd, Pi.add_apply, hx2, hx3, hxuv]
        rfl
      map_smul' := fun c u => by
        rw [Lp.ext_iff]
        have h1 : (((l2_contraction_memLp hT (Lp.memLp (c • u))).1.toLp (T ⇑(c • u)) : X →₂[μ] ℝ) : X → ℝ) =ᵐ[μ]
            T ⇑(c • u) := MemLp.coeFn_toLp (l2_contraction_memLp hT (Lp.memLp (c • u))).1
        have h2 : (((l2_contraction_memLp hT (Lp.memLp u)).1.toLp (T ⇑u) : X →₂[μ] ℝ) : X → ℝ) =ᵐ[μ]
            T ⇑u := MemLp.coeFn_toLp (l2_contraction_memLp hT (Lp.memLp u)).1
        have hsmul := Lp.coeFn_smul c ((l2_contraction_memLp hT (Lp.memLp u)).1.toLp (T ⇑u))
        have hT_cu : T ⇑(c • u : X →₂[μ] ℝ) =ᵐ[μ] c • T ⇑u := by
          have hcu := Lp.coeFn_smul c u
          have h1' : T ⇑(c • u : X →₂[μ] ℝ) =ᵐ[μ] T (c • (u : X → ℝ)) :=
            hT.ae_congr hcu
          filter_upwards [h1'] with x hx
          rw [hx, hT.map_smul]
        filter_upwards [h1, h2, hsmul, hT_cu] with x hx1 hx2 hxsmul hxcu
        change (((l2_contraction_memLp hT (Lp.memLp (c • u))).1.toLp (T ⇑(c • u)) : X →₂[μ] ℝ) : X → ℝ) x = _
        simp only [RingHom.id_apply]
        rw [hx1, hxsmul, Pi.smul_apply, hx2, hxcu]
        rfl }
    1
    (fun u => by
      rw [one_mul]
      have h_sq : ‖((l2_contraction_memLp hT (Lp.memLp u)).1.toLp (T ⇑u) : X →₂[μ] ℝ)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
        have h1 : (((l2_contraction_memLp hT (Lp.memLp u)).1.toLp (T ⇑u) : X →₂[μ] ℝ) : X → ℝ) =ᵐ[μ]
            T ⇑u := MemLp.coeFn_toLp (l2_contraction_memLp hT (Lp.memLp u)).1
        have h_eq : ∫ x, ((((l2_contraction_memLp hT (Lp.memLp u)).1.toLp (T ⇑u) : X →₂[μ] ℝ) : X → ℝ) x) ^ 2 ∂μ =
            ∫ x, (T ⇑u x) ^ 2 ∂μ := integral_congr_ae (h1.mono fun x hx => by dsimp only; rw [hx])
        rw [h_eq]
        exact (l2_contraction_memLp hT (Lp.memLp u)).2
      change ‖((l2_contraction_memLp hT (Lp.memLp u)).1.toLp (T ⇑u) : X →₂[μ] ℝ)‖ ≤ ‖u‖
      rw [← Real.sqrt_sq (norm_nonneg ((l2_contraction_memLp hT (Lp.memLp u)).1.toLp (T ⇑u))),
        ← Real.sqrt_sq (norm_nonneg u)]
      exact Real.sqrt_le_sqrt h_sq)

lemma toL2Op_norm_le_one [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) : ‖toL2Op hT‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma toL2Op_coeFn [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) (u : X →₂[μ] ℝ) :
    ((toL2Op hT u : X →₂[μ] ℝ) : X → ℝ) =ᵐ[μ] T u :=
  MemLp.coeFn_toLp (l2_contraction_memLp hT (Lp.memLp u)).1

/-- Hilbert-space orthogonal decomposition for `toL2Op hT`:
`Fix(T) ⊔ closure(Ran(I - T)) = ⊤`. -/
lemma l2_orthogonal_decomp [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) :
    LinearMap.eqLocus (toL2Op hT).toLinearMap (LinearMap.id : (X →₂[μ] ℝ) →ₗ[ℝ] (X →₂[μ] ℝ)) ⊔
      (LinearMap.range ((ContinuousLinearMap.id ℝ (X →₂[μ] ℝ) - toL2Op hT).toLinearMap)).topologicalClosure = ⊤ := by
  let L := toL2Op hT
  let S := LinearMap.eqLocus L.toLinearMap (LinearMap.id : (X →₂[μ] ℝ) →ₗ[ℝ] (X →₂[μ] ℝ))
  let R := (LinearMap.range ((ContinuousLinearMap.id ℝ (X →₂[μ] ℝ) - L).toLinearMap)).topologicalClosure
  have hL_norm : ‖L‖ ≤ 1 := toL2Op_norm_le_one hT
  have hLadj_norm : ‖ContinuousLinearMap.adjoint L‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hL_norm
  have h_eq : Rᗮ = S := by
    ext h
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hh
      have h_adj_fix : ContinuousLinearMap.adjoint L h = h := by
        apply ext_inner_right ℝ
        intro g
        have hg : g - L g ∈ R := Submodule.le_topologicalClosure _ ⟨g, rfl⟩
        have h0 := hh (g - L g) hg
        rw [inner_sub_left, sub_eq_zero] at h0
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
        rw [← h0, real_inner_comm]
      have h_sq : ‖L h - h‖ ^ 2 ≤ 0 := by
        calc ‖L h - h‖ ^ 2
            = ‖L h‖ ^ 2 - 2 * ⟪L h, h⟫_ℝ + ‖h‖ ^ 2 := norm_sub_sq_real (L h) h
          _ = ‖L h‖ ^ 2 - 2 * ⟪h, ContinuousLinearMap.adjoint L h⟫_ℝ + ‖h‖ ^ 2 := by
              rw [← ContinuousLinearMap.adjoint_inner_right]
          _ = ‖L h‖ ^ 2 - ‖h‖ ^ 2 := by
              rw [h_adj_fix, real_inner_self_eq_norm_sq]; ring
          _ ≤ 0 := by
              have h1 : ‖L h‖ ≤ ‖h‖ := (L.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg _) hL_norm)
              nlinarith [norm_nonneg (L h), norm_nonneg h]
      have h_zero : L h - h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h_sq (sq_nonneg _)))
      exact sub_eq_zero.mp h_zero
    · intro hh y hy
      have h_fix : L h = h := hh
      have h_adj_sq : ‖ContinuousLinearMap.adjoint L h - h‖ ^ 2 ≤ 0 := by
        calc ‖ContinuousLinearMap.adjoint L h - h‖ ^ 2
            = ‖ContinuousLinearMap.adjoint L h‖ ^ 2 - 2 * ⟪ContinuousLinearMap.adjoint L h, h⟫_ℝ + ‖h‖ ^ 2 :=
              norm_sub_sq_real (ContinuousLinearMap.adjoint L h) h
          _ = ‖ContinuousLinearMap.adjoint L h‖ ^ 2 - 2 * ⟪h, L h⟫_ℝ + ‖h‖ ^ 2 := by
              rw [ContinuousLinearMap.adjoint_inner_left]
          _ = ‖ContinuousLinearMap.adjoint L h‖ ^ 2 - ‖h‖ ^ 2 := by
              rw [h_fix, real_inner_self_eq_norm_sq]; ring
          _ ≤ 0 := by
              have h1 : ‖ContinuousLinearMap.adjoint L h‖ ≤ ‖h‖ :=
                ((ContinuousLinearMap.adjoint L).le_opNorm h).trans
                  (mul_le_of_le_one_left (norm_nonneg _) hLadj_norm)
              nlinarith [norm_nonneg (ContinuousLinearMap.adjoint L h), norm_nonneg h]
      have h_adj_fix : ContinuousLinearMap.adjoint L h = h :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h_adj_sq (sq_nonneg _))))
      have h_orth_ran : ∀ g : X →₂[μ] ℝ, ⟪g - L g, h⟫_ℝ = 0 := by
        intro g
        rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, h_adj_fix, sub_self]
      have h_mem_ran_orth : (LinearMap.range ((ContinuousLinearMap.id ℝ (X →₂[μ] ℝ) - L).toLinearMap)) ≤
          (Submodule.span ℝ {h})ᗮ := by
        rintro _ ⟨g, rfl⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        exact h_orth_ran g
      have h_cl : R ≤ (Submodule.span ℝ {h})ᗮ :=
        Submodule.topologicalClosure_minimal _ h_mem_ran_orth
          (Submodule.isClosed_orthogonal (Submodule.span ℝ {h}))
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h_cl hy)
  change S ⊔ R = ⊤
  rw [← h_eq, sup_comm]
  have : CompleteSpace R := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

private lemma cesaroMean_add {T : (X → ℝ) → (X → ℝ)} (hT : IsDunfordSchwartz μ T)
    (n : ℕ) (f g : X → ℝ) :
    cesaroMean T n (f + g) = cesaroMean T n f + cesaroMean T n g := by
  ext x
  by_cases hn : n = 0
  · simp [cesaroMean, hn]
  · simp only [cesaroMean, hn, ↓reduceIte, Pi.add_apply]
    have hsum : ∑ k ∈ Finset.range n, (T^[k] (f + g)) x =
        (∑ k ∈ Finset.range n, (T^[k] f) x) + ∑ k ∈ Finset.range n, (T^[k] g) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hT.iterate_add]; rfl
    rw [hsum, mul_add]

private lemma cesaroMean_sub {T : (X → ℝ) → (X → ℝ)} (hT : IsDunfordSchwartz μ T)
    (n : ℕ) (f g : X → ℝ) :
    cesaroMean T n (f - g) = cesaroMean T n f - cesaroMean T n g := by
  ext x
  by_cases hn : n = 0
  · simp [cesaroMean, hn]
  · simp only [cesaroMean, hn, ↓reduceIte, Pi.sub_apply]
    have hsum : ∑ k ∈ Finset.range n, (T^[k] (f - g)) x =
        (∑ k ∈ Finset.range n, (T^[k] f) x) - ∑ k ∈ Finset.range n, (T^[k] g) x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hT.iterate_sub]; rfl
    rw [hsum, mul_sub]

private lemma cesaroMean_ae_congr {T : (X → ℝ) → (X → ℝ)} (hT : IsDunfordSchwartz μ T)
    {f g : X → ℝ} (hfg : f =ᵐ[μ] g) (n : ℕ) :
    cesaroMean T n f =ᵐ[μ] cesaroMean T n g := by
  by_cases hn : n = 0
  · simp [cesaroMean, hn]
  · have hk : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range n, (T^[k] f) x = (T^[k] g) x :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ => hT.iterate_ae_congr hfg k
    filter_upwards [hk] with x hx
    simp only [cesaroMean, hn, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl hx

private lemma cesaroMean_fix [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {u : X →₂[μ] ℝ} (hu : toL2Op hT u = u) :
    ∀ᵐ x ∂μ, Tendsto (fun n => cesaroMean T n (u : X → ℝ) x) atTop (𝓝 ((u : X → ℝ) x)) := by
  have hTu : T ⇑u =ᵐ[μ] (u : X → ℝ) := by
    have h1 := toL2Op_coeFn hT u
    rw [hu] at h1
    exact h1.symm
  have hTk : ∀ k : ℕ, T^[k] ⇑u =ᵐ[μ] (u : X → ℝ) := by
    intro k
    induction k with
    | zero => exact EventuallyEq.rfl
    | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact (hT.ae_congr ihm).trans hTu
  have h_ae_all : ∀ᵐ x ∂μ, ∀ k : ℕ, (T^[k] ⇑u) x = (u : X → ℝ) x :=
    ae_all_iff.mpr hTk
  filter_upwards [h_ae_all] with x hx
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_
  have hn0 : n ≠ 0 := by omega
  simp only [cesaroMean, hn0, ↓reduceIte]
  have hsum : ∑ k ∈ Finset.range n, (T^[k] ⇑u) x = n * (u : X → ℝ) x := by
    calc ∑ k ∈ Finset.range n, (T^[k] ⇑u) x
        = ∑ _k ∈ Finset.range n, (u : X → ℝ) x := Finset.sum_congr rfl fun k _ => hx k
      _ = n * (u : X → ℝ) x := by simp
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), one_mul]

private lemma cesaroMean_coboundary {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {g : X → ℝ} {C : ℝ} (hg : ∀ᵐ x ∂μ, |g x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n => cesaroMean T n (g - T g) x) atTop (𝓝 0) := by
  have h_tel : ∀ n : ℕ, ∀ x, ∑ k ∈ Finset.range n, (T^[k] (g - T g)) x =
      g x - (T^[n] g) x := by
    intro n x
    induction n with
    | zero => simp
    | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, hT.iterate_sub]
        have h1 : (T^[m] (T g)) x = (T^[m + 1] g) x := by
          rw [Function.iterate_succ_apply]
        simp only [Pi.sub_apply, h1]
        ring
  have hTn : ∀ n : ℕ, ∀ᵐ x ∂μ, |(T^[n] g) x| ≤ C := hT.iterate_linfty hg
  have h_ae_all : ∀ᵐ x ∂μ, ∀ n : ℕ, |(T^[n] g) x| ≤ C := ae_all_iff.mpr hTn
  filter_upwards [hg, h_ae_all] with x hxg hx
  have hC0 : 0 ≤ C := (abs_nonneg (g x)).trans hxg
  have h_bound : ∀ᶠ n : ℕ in atTop, |cesaroMean T n (g - T g) x| ≤ (n : ℝ)⁻¹ * (2 * C) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    simp only [cesaroMean, hn0, ↓reduceIte, h_tel n x, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_sub _ _).trans (by linarith [hxg, hx n])
  have h_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (2 * C)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h_bound h_lim

private lemma l1_le_const_mul_l2 [IsFiniteMeasure μ] (u : X →₂[μ] ℝ) :
    ∫ x, |(u : X → ℝ) x| ∂μ ≤ ((1 + μ.real Set.univ) / 2) * ‖u‖ := by
  set r : ℝ := ‖u‖
  have hr : 0 ≤ r := norm_nonneg _
  by_cases hr0 : r = 0
  · have hu0 : u = 0 := norm_eq_zero.mp hr0
    have h_ae0 : (u : X → ℝ) =ᵐ[μ] 0 := by rw [hu0]; exact Lp.coeFn_zero _ _ _
    have h0 : ∫ x, |(u : X → ℝ) x| ∂μ = 0 := by
      rw [integral_congr_ae (h_ae0.mono fun x hx => show |(u : X → ℝ) x| = |(0 : ℝ)| by rw [hx]; rfl)]
      simp
    rw [h0, hr0, mul_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hint_u : Integrable (fun x => |(u : X → ℝ) x|) μ := ((Lp.memLp u).integrable one_le_two).abs
    have hint_u2 : Integrable (fun x => ((u : X → ℝ) x) ^ 2) μ := by
      simpa [sq] using (Lp.memLp u).integrable_sq
    have h_pt : ∀ x, |(u : X → ℝ) x| ≤ ((u : X → ℝ) x) ^ 2 / (2 * r) + r / 2 := by
      intro x
      have hsq : 0 ≤ (|(u : X → ℝ) x| - r) ^ 2 := sq_nonneg _
      have habs2 : |(u : X → ℝ) x| ^ 2 = ((u : X → ℝ) x) ^ 2 := sq_abs _
      have hmul : 2 * r * |(u : X → ℝ) x| ≤ ((u : X → ℝ) x) ^ 2 + r ^ 2 := by linarith
      rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * r)]
      have hrhs : (((u : X → ℝ) x) ^ 2 / (2 * r) + r / 2) * (2 * r) =
          ((u : X → ℝ) x) ^ 2 + r ^ 2 := by field_simp [hr_pos.ne']
      linarith
    have h_int_le : ∫ x, |(u : X → ℝ) x| ∂μ ≤
        (∫ x, ((u : X → ℝ) x) ^ 2 ∂μ) / (2 * r) + (r / 2) * μ.real Set.univ := by
      calc ∫ x, |(u : X → ℝ) x| ∂μ
          ≤ ∫ x, (((u : X → ℝ) x) ^ 2 / (2 * r) + r / 2) ∂μ :=
            integral_mono hint_u ((hint_u2.div_const _).add (integrable_const _)) h_pt
        _ = (∫ x, ((u : X → ℝ) x) ^ 2 ∂μ) / (2 * r) + (r / 2) * μ.real Set.univ := by
            rw [integral_add (hint_u2.div_const _) (integrable_const _),
              integral_div, integral_const, Measure.real_def, smul_eq_mul, mul_comm (μ Set.univ).toReal]
    rw [← l2_norm_sq_eq_integral] at h_int_le
    have h_simp : r ^ 2 / (2 * r) + r / 2 * μ.real Set.univ = ((1 + μ.real Set.univ) / 2) * r := by
      field_simp [hr_pos.ne']
    linarith

private lemma l1_approx_dense [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f₀ : X → ℝ, Integrable f₀ μ ∧ ∫ x, |f x - f₀ x| ∂μ < ε ∧
      ∃ f_lim₀ : X → ℝ, ∀ᵐ x ∂μ, Tendsto (fun n => cesaroMean T n f₀ x) atTop (𝓝 (f_lim₀ x)) := by
  have hf_L1 : Tendsto (fun m => ∫ x, |f x - trunc m f x| ∂μ) atTop (𝓝 0) := by
    have h_dom := tendsto_integral_of_dominated_convergence (fun x => 2 * |f x|)
      (fun m => (hf.sub (trunc_integrable m hf)).norm.aestronglyMeasurable)
      (hf.abs.const_mul 2)
      (fun m => ae_of_all _ fun x => by
        simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [trunc_abs_le_abs m f x]))
      (ae_of_all _ fun x => by
        have ht := (tendsto_const_nhds (x := f x)).sub (trunc_tendsto f x)
        rw [sub_self] at ht
        have h0 : Tendsto (fun m => |f x - trunc m f x|) atTop (𝓝 |0|) :=
          continuous_abs.continuousAt.tendsto.comp ht
        rw [abs_zero] at h0
        exact h0)
    simp only [Pi.sub_apply, Real.norm_eq_abs, integral_zero] at h_dom
    exact h_dom
  obtain ⟨m, hm⟩ := Filter.Eventually.exists (hf_L1.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))
  have hm_lt : ∫ x, |f x - trunc m f x| ∂μ < ε / 3 := hm
  have hw_mem : MemLp (trunc m f) 2 μ :=
    memLp_two_of_bdd (trunc_integrable m hf).aestronglyMeasurable (ae_of_all _ (trunc_abs_le m f))
  let w : X →₂[μ] ℝ := hw_mem.toLp (trunc m f)
  have h_decomp := l2_orthogonal_decomp hT
  have hw_mem_sup : w ∈ LinearMap.eqLocus (toL2Op hT).toLinearMap (LinearMap.id : (X →₂[μ] ℝ) →ₗ[ℝ] (X →₂[μ] ℝ)) ⊔
      (LinearMap.range ((ContinuousLinearMap.id ℝ (X →₂[μ] ℝ) - toL2Op hT).toLinearMap)).topologicalClosure := by
    rw [h_decomp]; exact Submodule.mem_top
  obtain ⟨h, hh_mem, r, hr_mem, hwr⟩ := Submodule.mem_sup.mp hw_mem_sup
  have hh_fix : toL2Op hT h = h := hh_mem
  let Cμ : ℝ := (1 + μ.real Set.univ) / 2
  have hCμ_pos : 0 < Cμ := by
    have : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    positivity
  have hr_cl : r ∈ closure ((LinearMap.range ((ContinuousLinearMap.id ℝ (X →₂[μ] ℝ) - toL2Op hT).toLinearMap)) : Set (X →₂[μ] ℝ)) :=
    hr_mem
  obtain ⟨y, ⟨g, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp hr_cl (ε / (3 * Cμ)) (by positivity)
  have hy_norm : ‖r - (g - toL2Op hT g)‖ < ε / (3 * Cμ) := by
    simpa [dist_eq_norm] using hy_dist
  have hg_int : Integrable (g : X → ℝ) μ := (Lp.memLp g).integrable one_le_two
  have hg_L1 : Tendsto (fun k => ∫ x, |(g : X → ℝ) x - trunc k (g : X → ℝ) x| ∂μ) atTop (𝓝 0) := by
    have h_dom := tendsto_integral_of_dominated_convergence (fun x => 2 * |(g : X → ℝ) x|)
      (fun k => (hg_int.sub (trunc_integrable k hg_int)).norm.aestronglyMeasurable)
      (hg_int.abs.const_mul 2)
      (fun k => ae_of_all _ fun x => by
        simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [trunc_abs_le_abs k (g : X → ℝ) x]))
      (ae_of_all _ fun x => by
        have ht := (tendsto_const_nhds (x := (g : X → ℝ) x)).sub (trunc_tendsto (g : X → ℝ) x)
        rw [sub_self] at ht
        have h0 : Tendsto (fun k => |(g : X → ℝ) x - trunc k (g : X → ℝ) x|) atTop (𝓝 |0|) :=
          continuous_abs.continuousAt.tendsto.comp ht
        rw [abs_zero] at h0
        exact h0)
    simp only [Pi.sub_apply, Real.norm_eq_abs, integral_zero] at h_dom
    exact h_dom
  obtain ⟨k, hk⟩ := Filter.Eventually.exists (hg_L1.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 6)))
  have hk_lt : ∫ x, |(g : X → ℝ) x - trunc k (g : X → ℝ) x| ∂μ < ε / 6 := hk
  let gb : X → ℝ := trunc k (g : X → ℝ)
  let f₀ : X → ℝ := (h : X → ℝ) + (gb - T gb)
  have hf₀_int : Integrable f₀ μ :=
    ((Lp.memLp h).integrable one_le_two).add ((trunc_integrable k hg_int).sub (hT.integrable (trunc_integrable k hg_int)))
  refine ⟨f₀, hf₀_int, ?_, (h : X → ℝ), ?_⟩
  · have hw_ae : (w : X → ℝ) =ᵐ[μ] trunc m f := MemLp.coeFn_toLp hw_mem
    have hwr_ae : (w : X → ℝ) =ᵐ[μ] (h : X → ℝ) + (r : X → ℝ) := by
      rw [← hwr]; exact Lp.coeFn_add h r
    have hr_diff_ae : ((r - (g - toL2Op hT g) : X →₂[μ] ℝ) : X → ℝ) =ᵐ[μ]
        (r : X → ℝ) - ((g : X → ℝ) - T (g : X → ℝ)) := by
      have hsub1 := Lp.coeFn_sub r (g - toL2Op hT g)
      have hsub2 := Lp.coeFn_sub g (toL2Op hT g)
      have hTg := toL2Op_coeFn hT g
      filter_upwards [hsub1, hsub2, hTg] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, Pi.sub_apply, hx3]
      rfl
    have h_term2 : ∫ x, |(r : X → ℝ) x - ((g : X → ℝ) x - T (g : X → ℝ) x)| ∂μ < ε / 3 := by
      have h_eq : ∫ x, |(r : X → ℝ) x - ((g : X → ℝ) x - T (g : X → ℝ) x)| ∂μ =
          ∫ x, |((r - (g - toL2Op hT g) : X →₂[μ] ℝ) : X → ℝ) x| ∂μ :=
        integral_congr_ae (hr_diff_ae.symm.mono fun x hx => by dsimp only; rw [← hx]; rfl)
      rw [h_eq]
      have h_le := l1_le_const_mul_l2 (r - (g - toL2Op hT g))
      have h_mul : Cμ * ‖r - (g - toL2Op hT g)‖ < ε / 3 := by
        calc Cμ * ‖r - (g - toL2Op hT g)‖
            < Cμ * (ε / (3 * Cμ)) := mul_lt_mul_of_pos_left hy_norm hCμ_pos
          _ = ε / 3 := by field_simp [hCμ_pos.ne']
      exact h_le.trans_lt h_mul
    have h_term3 : ∫ x, |((g : X → ℝ) x - T (g : X → ℝ) x) - (gb x - T gb x)| ∂μ < ε / 3 := by
      have h_tri : ∀ x, |((g : X → ℝ) x - T (g : X → ℝ) x) - (gb x - T gb x)| ≤
          |(g : X → ℝ) x - gb x| + |T ((g : X → ℝ) - gb) x| := by
        intro x
        have hsub : T ((g : X → ℝ) - gb) x = T (g : X → ℝ) x - T gb x := by
          rw [hT.map_sub]; rfl
        rw [hsub]
        have heq : ((g : X → ℝ) x - T (g : X → ℝ) x) - (gb x - T gb x) =
            ((g : X → ℝ) x - gb x) - (T (g : X → ℝ) x - T gb x) := by ring
        rw [heq]
        exact abs_sub _ _
      have hint_lhs : Integrable (fun x => |((g : X → ℝ) x - T (g : X → ℝ) x) - (gb x - T gb x)|) μ :=
        ((hg_int.sub (hT.integrable hg_int)).sub ((trunc_integrable k hg_int).sub (hT.integrable (trunc_integrable k hg_int)))).abs
      have hint_r1 : Integrable (fun x => |(g : X → ℝ) x - gb x|) μ :=
        (hg_int.sub (trunc_integrable k hg_int)).abs
      have hint_r2 : Integrable (fun x => |T ((g : X → ℝ) - gb) x|) μ :=
        (hT.integrable (hg_int.sub (trunc_integrable k hg_int))).abs
      have h_int_le := integral_mono hint_lhs (hint_r1.add hint_r2) h_tri
      have h_add := integral_add hint_r1 hint_r2
      dsimp only [Pi.add_apply] at h_add h_int_le
      have hT_l1 := hT.l1_contraction (hg_int.sub (trunc_integrable k hg_int))
      have h_eq_r1 : ∫ x, |((g : X → ℝ) - gb) x| ∂μ = ∫ x, |(g : X → ℝ) x - gb x| ∂μ := rfl
      linarith
    have h_tri_all : ∀ᵐ x ∂μ, |f x - f₀ x| ≤
        |f x - trunc m f x| + |(r : X → ℝ) x - ((g : X → ℝ) x - T (g : X → ℝ) x)| +
          |((g : X → ℝ) x - T (g : X → ℝ) x) - (gb x - T gb x)| := by
      filter_upwards [hw_ae, hwr_ae] with x h1 h2
      have h_eq_f : f x - f₀ x = (f x - trunc m f x) +
          ((r : X → ℝ) x - ((g : X → ℝ) x - T (g : X → ℝ) x)) +
          (((g : X → ℝ) x - T (g : X → ℝ) x) - (gb x - T gb x)) := by
        dsimp only [f₀]
        rw [← h1, h2]
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      rw [h_eq_f]
      linarith [abs_add_le (f x - trunc m f x) ((r : X → ℝ) x - ((g : X → ℝ) x - T (g : X → ℝ) x)),
        abs_add_le ((f x - trunc m f x) + ((r : X → ℝ) x - ((g : X → ℝ) x - T (g : X → ℝ) x)))
          (((g : X → ℝ) x - T (g : X → ℝ) x) - (gb x - T gb x))]
    have hint_t1 : Integrable (fun x => |f x - trunc m f x|) μ := (hf.sub (trunc_integrable m hf)).abs
    have hint_t2 : Integrable (fun x => |(r : X → ℝ) x - ((g : X → ℝ) x - T (g : X → ℝ) x)|) μ :=
      (((Lp.memLp r).integrable one_le_two).sub (hg_int.sub (hT.integrable hg_int))).abs
    have hint_t3 : Integrable (fun x => |((g : X → ℝ) x - T (g : X → ℝ) x) - (gb x - T gb x)|) μ :=
      ((hg_int.sub (hT.integrable hg_int)).sub ((trunc_integrable k hg_int).sub (hT.integrable (trunc_integrable k hg_int)))).abs
    have h_sum_int := integral_mono_ae (hf.sub hf₀_int).abs ((hint_t1.add hint_t2).add hint_t3) h_tri_all
    have h123 := integral_add (hint_t1.add hint_t2) hint_t3
    have h12 := integral_add hint_t1 hint_t2
    dsimp only [Pi.add_apply] at h123 h12 h_sum_int
    change ∫ x, |f x - f₀ x| ∂μ ≤ _ at h_sum_int
    linarith
  · have h1 := cesaroMean_fix hT hh_fix
    have h2 := cesaroMean_coboundary hT (ae_of_all _ (trunc_abs_le k (g : X → ℝ)))
    filter_upwards [h1, h2] with x hx1 hx2
    have h_add : (fun n => cesaroMean T n f₀ x) =
        fun n => cesaroMean T n (h : X → ℝ) x + cesaroMean T n (gb - T gb) x := by
      ext n
      dsimp only [f₀]
      rw [cesaroMean_add hT]
      rfl
    rw [h_add]
    simpa using hx1.add hx2

private lemma integral_sum_range_abs {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {g : X → ℝ} (hg : Integrable g μ) :
    ∀ n : ℕ, ∫ x, ∑ k ∈ Finset.range n, |(T^[k] g) x| ∂μ =
      ∑ k ∈ Finset.range n, ∫ x, |(T^[k] g) x| ∂μ
  | 0 => by simp
  | n + 1 => by
      simp only [Finset.sum_range_succ]
      rw [integral_add (integrable_abs_sum_range (fun k => hT.iterate_integrable hg k) n)
        (hT.iterate_integrable hg n).abs, integral_sum_range_abs hT hg n]

private lemma cesaroMean_l1_contraction {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {g : X → ℝ} (hg : Integrable g μ) (n : ℕ) :
    ∫ x, |cesaroMean T n g x| ∂μ ≤ ∫ x, |g x| ∂μ := by
  by_cases hn0 : n = 0
  · simp [cesaroMean, hn0]; exact integral_nonneg fun _ => abs_nonneg _
  · have h_pt : ∀ x, |cesaroMean T n g x| ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |(T^[k] g) x| := by
      intro x
      simp only [cesaroMean, hn0, ↓reduceIte, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have h_int_sum : Integrable (fun x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |(T^[k] g) x|) μ :=
      (integrable_abs_sum_range (fun k => hT.iterate_integrable hg k) n).const_mul _
    have h1 := integral_mono (hT.cesaroMean_integrable hg n).abs h_int_sum h_pt
    have h2 : ∫ x, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |(T^[k] g) x| ∂μ =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ x, |(T^[k] g) x| ∂μ := by
      rw [integral_const_mul, integral_sum_range_abs hT hg n]
    have h3 : ∑ k ∈ Finset.range n, ∫ x, |(T^[k] g) x| ∂μ ≤ n * ∫ x, |g x| ∂μ := by
      calc ∑ k ∈ Finset.range n, ∫ x, |(T^[k] g) x| ∂μ
          ≤ ∑ _k ∈ Finset.range n, ∫ x, |g x| ∂μ :=
            Finset.sum_le_sum fun k _ => hT.iterate_l1_contraction hg k
        _ = n * ∫ x, |g x| ∂μ := by simp
    have h4 : (n : ℝ)⁻¹ * (n * ∫ x, |g x| ∂μ) = ∫ x, |g x| ∂μ := by
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), one_mul]
    linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (n : ℝ)⁻¹)]

/-- **Dunford-Schwartz Pointwise Ergodic Theorem**:
On a finite measure space `(X, μ)`, for any positive `L^1`-`L^∞` contraction `T`
and any `f ∈ L^1(μ)`, the Cesàro means `cesaroMean T n f` converge `μ`-almost
everywhere to an integrable function `f_lim`. -/
theorem dunford_schwartz_ae_converges [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : Integrable f μ) :
    ∃ f_lim : X → ℝ, Integrable f_lim μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => cesaroMean T n f x) atTop (𝓝 (f_lim x)) := by
  have h_cauchy_ae : ∀ᵐ x ∂μ, CauchySeq (fun n => cesaroMean T n f x) := by
    rw [ae_iff]
    have h_eq_union : {x | ¬ CauchySeq (fun n => cesaroMean T n f x)} =
        ⋃ k : ℕ, {x | ∀ N₀ : ℕ, ∃ n ≥ N₀, ∃ p ≥ N₀,
          (1 / (k + 1 : ℝ)) < |cesaroMean T n f x - cesaroMean T p f x|} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Metric.cauchySeq_iff, not_forall, not_exists,
        not_lt, Real.dist_eq]
      constructor
      · rintro ⟨ε, hε, h⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        refine ⟨k, fun N₀ => ?_⟩
        obtain ⟨n, hn, p, hp, hnp⟩ := h N₀
        exact ⟨n, hn, p, hp, lt_of_lt_of_le hk hnp⟩
      · rintro ⟨k, h⟩
        refine ⟨1 / (k + 1 : ℝ), by positivity, fun N₀ => ?_⟩
        obtain ⟨n, hn, p, hp, hnp⟩ := h N₀
        exact ⟨n, hn, p, hp, hnp.le⟩
    rw [h_eq_union]
    refine measure_iUnion_null fun k => ?_
    set δ : ℝ := 1 / (k + 1 : ℝ)
    have hδ : 0 < δ := by positivity
    let S_k : Set X := {x | ∀ N₀ : ℕ, ∃ n ≥ N₀, ∃ p ≥ N₀,
      δ < |cesaroMean T n f x - cesaroMean T p f x|}
    have h_meas_le : ∀ m : ℕ, μ S_k ≤ ENNReal.ofReal ((3 / δ) * (1 / (m + 1 : ℝ))) := by
      intro m
      obtain ⟨f₀, hf₀_int, hf₀_err, f_lim₀, hf₀_lim⟩ :=
        l1_approx_dense hT hf (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))
      let Bad : Set X := ⋃ N : ℕ, {x | ∃ n ∈ Finset.Icc 1 N, δ / 3 < |cesaroMean T n (f - f₀) x|}
      have h_sub_bad : ∀ᵐ x ∂μ, x ∈ S_k → x ∈ Bad := by
        filter_upwards [hf₀_lim] with x hx_lim hxS
        have h_cauchy₀ : CauchySeq (fun n => cesaroMean T n f₀ x) := hx_lim.cauchySeq
        obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp h_cauchy₀ (δ / 3) (by positivity)
        obtain ⟨n, hn, p, hp, hnp⟩ := hxS (max N₀ 1)
        have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
        have hp1 : 1 ≤ p := le_trans (le_max_right _ _) hp
        have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
        have hp0 : N₀ ≤ p := le_trans (le_max_left _ _) hp
        have h_tri : |cesaroMean T n f x - cesaroMean T p f x| ≤
            |cesaroMean T n (f - f₀) x| + |cesaroMean T n f₀ x - cesaroMean T p f₀ x| +
              |cesaroMean T p (f - f₀) x| := by
          have heq : cesaroMean T n f x - cesaroMean T p f x =
              cesaroMean T n (f - f₀) x + (cesaroMean T n f₀ x - cesaroMean T p f₀ x) -
                cesaroMean T p (f - f₀) x := by
            rw [cesaroMean_sub hT, cesaroMean_sub hT]
            simp only [Pi.sub_apply]
            ring
          rw [heq]
          linarith [abs_sub (cesaroMean T n (f - f₀) x + (cesaroMean T n f₀ x - cesaroMean T p f₀ x))
              (cesaroMean T p (f - f₀) x),
            abs_add_le (cesaroMean T n (f - f₀) x) (cesaroMean T n f₀ x - cesaroMean T p f₀ x)]
        have hnp₀ : |cesaroMean T n f₀ x - cesaroMean T p f₀ x| < δ / 3 := by
          simpa [Real.dist_eq] using hN₀ n hn0 p hp0
        by_contra hnot
        simp only [Bad, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
        have hn_le : |cesaroMean T n (f - f₀) x| ≤ δ / 3 :=
          hnot (max n p) n (Finset.mem_Icc.mpr ⟨hn1, le_max_left _ _⟩)
        have hp_le : |cesaroMean T p (f - f₀) x| ≤ δ / 3 :=
          hnot (max n p) p (Finset.mem_Icc.mpr ⟨hp1, le_max_right _ _⟩)
        linarith
      have h_bad_le : μ Bad ≤ ENNReal.ofReal ((3 / δ) * (1 / (m + 1 : ℝ))) := by
        have h_mono_sets : Monotone (fun N : ℕ =>
            {x | ∃ n ∈ Finset.Icc 1 N, δ / 3 < |cesaroMean T n (f - f₀) x|}) := by
          intro a b hab x ⟨n, hn, hlt⟩
          exact ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hab⟩, hlt⟩
        have h_lim_meas : Tendsto (fun N : ℕ =>
            μ {x | ∃ n ∈ Finset.Icc 1 N, δ / 3 < |cesaroMean T n (f - f₀) x|}) atTop (𝓝 (μ Bad)) :=
          tendsto_measure_iUnion_atTop h_mono_sets
        have h_bound_N : ∀ N : ℕ,
            μ {x | ∃ n ∈ Finset.Icc 1 N, δ / 3 < |cesaroMean T n (f - f₀) x|} ≤
              ENNReal.ofReal ((3 / δ) * (1 / (m + 1 : ℝ))) := by
          intro N
          have h_ineq := maximal_ergodic_ineq_abs hT (hf.sub hf₀_int) (by positivity : 0 < δ / 3) N
          have h_real_le : μ.real {x | ∃ n ∈ Finset.Icc 1 N, δ / 3 < |cesaroMean T n (f - f₀) x|} ≤
              (3 / δ) * (1 / (m + 1 : ℝ)) := by
            have h1 : (δ / 3) * μ.real {x | ∃ n ∈ Finset.Icc 1 N, δ / 3 < |cesaroMean T n (f - f₀) x|} ≤
                1 / (m + 1 : ℝ) := by
              have h_eq : ∫ x, |(f - f₀) x| ∂μ = ∫ x, |f x - f₀ x| ∂μ := rfl
              rw [h_eq] at h_ineq
              linarith
            rw [← mul_le_mul_iff_right₀ (by positivity : 0 < δ / 3)]
            calc (δ / 3) * μ.real _ ≤ 1 / (m + 1 : ℝ) := h1
              _ = (δ / 3) * ((3 / δ) * (1 / (m + 1 : ℝ))) := by field_simp [hδ.ne']
          nth_rw 1 [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          rw [← Measure.real_def]
          exact ENNReal.ofReal_le_ofReal h_real_le
        exact le_of_tendsto h_lim_meas (Eventually.of_forall h_bound_N)
      exact (measure_mono_ae h_sub_bad).trans h_bad_le
    have h_lim_zero : Tendsto (fun m : ℕ => ENNReal.ofReal ((3 / δ) * (1 / (m + 1 : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (3 / δ) * (1 / (m + 1 : ℝ))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ => (3 / δ) * (1 / ((m : ℝ) + 1))) atTop (𝓝 ((3 / δ) * 0)) :=
          tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
        rw [mul_zero] at h0
        exact h0
      have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      simp only [ENNReal.ofReal_zero] at h2
      exact h2
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h_lim_zero h_meas_le) bot_le
  let f_lim : X → ℝ := fun x => limUnder atTop (fun n => cesaroMean T n f x)
  have h_tendsto_ae : ∀ᵐ x ∂μ, Tendsto (fun n => cesaroMean T n f x) atTop (𝓝 (f_lim x)) := by
    filter_upwards [h_cauchy_ae] with x hx
    exact hx.tendsto_limUnder
  have h_meas_lim : AEStronglyMeasurable f_lim μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hT.cesaroMean_integrable hf n).aestronglyMeasurable) h_tendsto_ae
  have h_fatou : ∫⁻ x, ‖f_lim x‖ₑ ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
    have h_lim_enorm : ∀ᵐ x ∂μ, Tendsto (fun n => ‖cesaroMean T n f x‖ₑ) atTop (𝓝 ‖f_lim x‖ₑ) := by
      filter_upwards [h_tendsto_ae] with x hx
      exact hx.eNorm
    have h_eq_liminf : ∫⁻ x, ‖f_lim x‖ₑ ∂μ = ∫⁻ x, Filter.liminf (fun n => ‖cesaroMean T n f x‖ₑ) atTop ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [h_lim_enorm] with x hx
      exact hx.liminf_eq.symm
    rw [h_eq_liminf]
    have h_f : ∫⁻ x, Filter.liminf (fun n => ‖cesaroMean T n f x‖ₑ) atTop ∂μ ≤
        Filter.liminf (fun n => ∫⁻ x, ‖cesaroMean T n f x‖ₑ ∂μ) atTop :=
      MeasureTheory.lintegral_liminf_le'
        (fun n => (hT.cesaroMean_integrable hf n).aestronglyMeasurable.eNorm)
    refine h_f.trans (Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall fun n => ?_))
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hT.cesaroMean_integrable hf n),
      ← ofReal_integral_norm_eq_lintegral_eNorm hf]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [Real.norm_eq_abs] using cesaroMean_l1_contraction hT hf n)
  have h_int_lim : Integrable f_lim μ := by
    refine ⟨h_meas_lim, ?_⟩
    exact lt_of_le_of_lt h_fatou hf.hasFiniteIntegral
  exact ⟨f_lim, h_int_lim, h_tendsto_ae⟩

/-- **Dunford-Schwartz `L^1` Ergodic Theorem**:
On a finite measure space `(X, μ)`, for any positive `L^1`-`L^∞` contraction `T`
and any `f ∈ L^1(μ)`, the Cesàro means `cesaroMean T n f` converge in `L^1(μ)`
to an integrable function `f_lim`. -/
theorem dunford_schwartz_L1_converges [IsFiniteMeasure μ] {T : (X → ℝ) → (X → ℝ)}
    (hT : IsDunfordSchwartz μ T) {f : X → ℝ} (hf : Integrable f μ) :
    ∃ f_lim : X → ℝ, Integrable f_lim μ ∧
      Tendsto (fun n => ∫ x, |cesaroMean T n f x - f_lim x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨f_lim, h_lim_int, h_ae⟩ := dunford_schwartz_ae_converges hT hf
  refine ⟨f_lim, h_lim_int, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf_L1 : Tendsto (fun m => ∫ x, |f x - trunc m f x| ∂μ) atTop (𝓝 0) := by
    have h_dom := tendsto_integral_of_dominated_convergence (fun x => 2 * |f x|)
      (fun m => (hf.sub (trunc_integrable m hf)).norm.aestronglyMeasurable)
      (hf.abs.const_mul 2)
      (fun m => ae_of_all _ fun x => by
        simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [trunc_abs_le_abs m f x]))
      (ae_of_all _ fun x => by
        have ht := (tendsto_const_nhds (x := f x)).sub (trunc_tendsto f x)
        rw [sub_self] at ht
        have h0 : Tendsto (fun m => |f x - trunc m f x|) atTop (𝓝 |0|) :=
          continuous_abs.continuousAt.tendsto.comp ht
        rw [abs_zero] at h0
        exact h0)
    simp only [Pi.sub_apply, Real.norm_eq_abs, integral_zero] at h_dom
    exact h_dom
  obtain ⟨m, hm⟩ := Filter.Eventually.exists (hf_L1.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  have hm_lt : ∫ x, |f x - trunc m f x| ∂μ < ε / 3 := hm
  let fb : X → ℝ := trunc m f
  have hfb_int : Integrable fb μ := trunc_integrable m hf
  obtain ⟨fb_lim, hfb_lim_int, hfb_ae⟩ := dunford_schwartz_ae_converges hT hfb_int
  have hfb_bdd : ∀ n : ℕ, ∀ᵐ x ∂μ, |cesaroMean T n fb x| ≤ m := by
    intro n
    by_cases hn0 : n = 0
    · simp [cesaroMean, hn0]
    · have hk := (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
        fun k _ => hT.iterate_linfty (ae_of_all _ (trunc_abs_le m f)) k
      filter_upwards [hk] with x hx
      simp only [cesaroMean, hn0, ↓reduceIte, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
      have hsum : |∑ k ∈ Finset.range n, (T^[k] fb) x| ≤ n * (m : ℝ) := by
        calc |∑ k ∈ Finset.range n, (T^[k] fb) x|
            ≤ ∑ k ∈ Finset.range n, |(T^[k] fb) x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range n, (m : ℝ) := Finset.sum_le_sum hx
          _ = n * (m : ℝ) := by simp
      have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (n : ℝ)⁻¹)
      have h2 : (n : ℝ)⁻¹ * (n * (m : ℝ)) = (m : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), one_mul]
      linarith
  have hfb_lim_bdd : ∀ᵐ x ∂μ, |fb_lim x| ≤ m := by
    have h_all := ae_all_iff.mpr hfb_bdd
    filter_upwards [hfb_ae, h_all] with x hx hx_all
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hx) (Eventually.of_forall hx_all)
  have hfb_L1 : Tendsto (fun n => ∫ x, |cesaroMean T n fb x - fb_lim x| ∂μ) atTop (𝓝 0) := by
    have h_dom := tendsto_integral_of_dominated_convergence (fun _ => 2 * (m : ℝ))
      (fun n => ((hT.cesaroMean_integrable hfb_int n).sub hfb_lim_int).norm.aestronglyMeasurable)
      (integrable_const _)
      (fun n => by
        filter_upwards [hfb_bdd n, hfb_lim_bdd] with x hx1 hx2
        simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith))
      (by
        filter_upwards [hfb_ae] with x hx
        have ht := hx.sub_const (fb_lim x)
        rw [sub_self] at ht
        have h0 : Tendsto (fun n => |cesaroMean T n fb x - fb_lim x|) atTop (𝓝 |0|) :=
          continuous_abs.continuousAt.tendsto.comp ht
        rw [abs_zero] at h0
        exact h0)
    simp only [Pi.sub_apply, Real.norm_eq_abs, integral_zero] at h_dom
    exact h_dom
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfb_L1 (ε / 3) (by positivity)
  have h_cesaro_L1 : ∀ (g : X → ℝ) (hg : Integrable g μ) (n : ℕ),
      ∫ x, |cesaroMean T n g x| ∂μ ≤ ∫ x, |g x| ∂μ :=
    fun g hg n => cesaroMean_l1_contraction hT hg n
  have h_lim_diff : ∫ x, |f_lim x - fb_lim x| ∂μ ≤ ∫ x, |f x - fb x| ∂μ := by
    have h_fatou : ∫⁻ x, ‖f_lim x - fb_lim x‖ₑ ∂μ ≤ ∫⁻ x, ‖f x - fb x‖ₑ ∂μ := by
      have h_lim_enorm : ∀ᵐ x ∂μ,
          Tendsto (fun n => ‖cesaroMean T n (f - fb) x‖ₑ) atTop (𝓝 ‖f_lim x - fb_lim x‖ₑ) := by
        filter_upwards [h_ae, hfb_ae] with x hx1 hx2
        have h_eq : (fun n => ‖cesaroMean T n (f - fb) x‖ₑ) =
            fun n => ‖cesaroMean T n f x - cesaroMean T n fb x‖ₑ := by
          ext n; rw [cesaroMean_sub hT]; rfl
        rw [h_eq]
        exact (hx1.sub hx2).eNorm
      have h_eq_liminf : ∫⁻ x, ‖f_lim x - fb_lim x‖ₑ ∂μ =
          ∫⁻ x, Filter.liminf (fun n => ‖cesaroMean T n (f - fb) x‖ₑ) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [h_lim_enorm] with x hx
        exact hx.liminf_eq.symm
      rw [h_eq_liminf]
      have h_f : ∫⁻ x, Filter.liminf (fun n => ‖cesaroMean T n (f - fb) x‖ₑ) atTop ∂μ ≤
          Filter.liminf (fun n => ∫⁻ x, ‖cesaroMean T n (f - fb) x‖ₑ ∂μ) atTop :=
        MeasureTheory.lintegral_liminf_le'
          (fun n => (hT.cesaroMean_integrable (hf.sub hfb_int) n).aestronglyMeasurable.eNorm)
      refine h_f.trans (Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall fun n => ?_))
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hT.cesaroMean_integrable (hf.sub hfb_int) n)]
      change _ ≤ ∫⁻ x, ‖(f - fb) x‖ₑ ∂μ
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf.sub hfb_int)]
      exact ENNReal.ofReal_le_ofReal (by
        simpa [Real.norm_eq_abs] using h_cesaro_L1 (f - fb) (hf.sub hfb_int) n)
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => abs_nonneg _),
      show (∫ x, |f_lim x - fb_lim x| ∂μ) = ∫ x, ‖(f_lim - fb_lim) x‖ ∂μ by simp [Real.norm_eq_abs],
      show (∫ x, |f x - fb x| ∂μ) = ∫ x, ‖(f - fb) x‖ ∂μ by simp [Real.norm_eq_abs],
      ofReal_integral_norm_eq_lintegral_eNorm (h_lim_int.sub hfb_lim_int),
      ofReal_integral_norm_eq_lintegral_eNorm (hf.sub hfb_int)]
    exact h_fatou
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h1 : Integrable (fun x => |cesaroMean T n f x - f_lim x|) μ :=
    ((hT.cesaroMean_integrable hf n).sub h_lim_int).abs
  have h2 : Integrable (fun x => |cesaroMean T n (f - fb) x|) μ :=
    (hT.cesaroMean_integrable (hf.sub hfb_int) n).abs
  have h3 : Integrable (fun x => |cesaroMean T n fb x - fb_lim x|) μ :=
    ((hT.cesaroMean_integrable hfb_int n).sub hfb_lim_int).abs
  have h4 : Integrable (fun x => |fb_lim x - f_lim x|) μ :=
    (hfb_lim_int.sub h_lim_int).abs
  have h_pt : ∀ x, |cesaroMean T n f x - f_lim x| ≤
      |cesaroMean T n (f - fb) x| + |cesaroMean T n fb x - fb_lim x| + |fb_lim x - f_lim x| := by
    intro x
    have heq : cesaroMean T n f x - f_lim x =
        cesaroMean T n (f - fb) x + (cesaroMean T n fb x - fb_lim x) + (fb_lim x - f_lim x) := by
      rw [cesaroMean_sub hT]; simp only [Pi.sub_apply]; ring
    rw [heq]
    linarith [abs_add_le (cesaroMean T n (f - fb) x) (cesaroMean T n fb x - fb_lim x),
      abs_add_le (cesaroMean T n (f - fb) x + (cesaroMean T n fb x - fb_lim x)) (fb_lim x - f_lim x)]
  have h_int_le := integral_mono h1 ((h2.add h3).add h4) h_pt
  have h234 := integral_add (h2.add h3) h4
  have h23 := integral_add h2 h3
  dsimp only [Pi.add_apply] at h234 h23 h_int_le
  have hN_lt : ∫ x, |cesaroMean T n fb x - fb_lim x| ∂μ < ε / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] using hN n hn
  have h_c1 : ∫ x, |cesaroMean T n (f - fb) x| ∂μ ≤ ∫ x, |f x - fb x| ∂μ :=
    h_cesaro_L1 (f - fb) (hf.sub hfb_int) n
  have h_c2 : ∫ x, |fb_lim x - f_lim x| ∂μ = ∫ x, |f_lim x - fb_lim x| ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => abs_sub_comm _ _)
  linarith

end DunfordSchwartz
