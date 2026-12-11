/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fintype.Pi

/-!
# Bang's Theorem (Tarski's Plank Problem)

This file formalizes **Bang's plank theorem** (Xerj Math `Q7686760`, MSC 52A20)
in a real inner product space `E`:
if a closed ball `Metric.closedBall c₀ R` (or a centrally symmetric compact convex
body `K`) is covered by finitely many planks `P(uᵢ, cᵢ, wᵢ) = {x | |⟪x, uᵢ⟫ - cᵢ| ≤ wᵢ / 2}`
with unit normals `‖uᵢ‖ = 1` and widths `wᵢ ≥ 0`, then `∑ i, wᵢ ≥ 2 * R` (respectively,
`∑ i, wᵢ ≥ minWidth K`).

## Main results

- `BangPlank.Plank`: the plank `{x : E | |⟪x, u⟫_ℝ - c| ≤ w / 2}`.
- `BangPlank.widthDir`: the directional width `sup_{x ∈ K} ⟪x, u⟫ - inf_{x ∈ K} ⟪x, u⟫`.
- `BangPlank.minWidth`: the minimal width `inf_{‖u‖ = 1} widthDir K u`.
- `BangPlank.bang_plank_ball`: Bang's finite sign-maximizer proof for any closed ball
  `Metric.closedBall c₀ R` in any real inner product space `E`.
- `BangPlank.bang_plank_of_closedBall_subset`: if `K` contains a closed ball of radius `R`
  and is covered by planks, then `2 * R ≤ ∑ i, wᵢ`.
- `BangPlank.closedBall_half_minWidth_subset_of_symmetric`: any centrally symmetric compact
  convex body `K` in a finite-dimensional real inner product space contains a closed ball
  of radius `minWidth K / 2`.
- `BangPlank.bang_plank_symmetric`: Bang's plank theorem for centrally symmetric compact
  convex bodies (`minWidth K ≤ ∑ i, wᵢ`).
-/

open Metric Set
open scoped InnerProductSpace

namespace BangPlank

/-! ### Public definitions and main theorems -/

public section

/-- A plank (strip between two parallel hyperplanes) with unit normal `u`, center offset `c`,
and width `w`: `{x : E | |⟪x, u⟫_ℝ - c| ≤ w / 2}`. -/
def Plank {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (c w : ℝ) : Set E :=
  {x : E | |⟪x, u⟫_ℝ - c| ≤ w / 2}

/-- Directional width of a set `K` in direction `u`:
`sSup ((fun x => ⟪x, u⟫_ℝ) '' K) - sInf ((fun x => ⟪x, u⟫_ℝ) '' K)`. -/
noncomputable def widthDir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (u : E) : ℝ :=
  sSup ((fun x => ⟪x, u⟫_ℝ) '' K) - sInf ((fun x => ⟪x, u⟫_ℝ) '' K)

/-- Minimal width of a set `K`: infimum of `widthDir K u` over all unit vectors `‖u‖ = 1`. -/
noncomputable def minWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) : ℝ :=
  ⨅ u : {u : E // ‖u‖ = 1}, widthDir K u.1

/-- **Bang's plank theorem for a closed ball** (Tarski's plank problem, ball case):
if `closedBall c₀ R` (`R ≥ 0`) in a real inner product space `E` is covered by `m` planks
`Plank (u i) (c i) (w i)` with `‖u i‖ = 1` and `0 ≤ w i`, then `2 * R ≤ ∑ i, w i`. -/
theorem bang_plank_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (c₀ : E) {R : ℝ} (_hR : 0 ≤ R)
    (u : Fin m → E) (hu : ∀ i, ‖u i‖ = 1)
    (c w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hcov : closedBall c₀ R ⊆ ⋃ i : Fin m, Plank (u i) (c i) (w i)) :
    2 * R ≤ ∑ i : Fin m, w i := by
  by_contra hlt
  push Not at hlt
  have hS_lt : ∑ i : Fin m, w i / 2 < R := by
    rw [← Finset.sum_div]
    linarith
  let δ : ℝ := (R - ∑ i : Fin m, w i / 2) / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let r : Fin m → ℝ := fun i => w i / 2 + δ
  have hr_pos : ∀ i, 0 < r i := fun i => add_pos_of_nonneg_of_pos (div_nonneg (hw i) zero_le_two) hδ_pos
  have hr_sum : ∑ i : Fin m, r i < R := by
    calc ∑ i : Fin m, r i
        = ∑ i : Fin m, w i / 2 + (m : ℝ) * δ := by
          simp [r, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ < ∑ i : Fin m, w i / 2 + ((m : ℝ) + 1) * δ := by gcongr; linarith
      _ = R := by
          dsimp [δ]
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          rw [mul_div_cancel₀ _ hm1]
          ring
  let c' : Fin m → ℝ := fun i => c i - ⟪c₀, u i⟫_ℝ
  let x : (Fin m → Bool) → E := fun ε =>
    ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) • r i • u i
  let F : (Fin m → Bool) → ℝ := fun ε =>
    ‖x ε‖ ^ 2 - 2 * ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c' i * r i
  have hne : (Finset.univ : Finset (Fin m → Bool)).Nonempty := Finset.univ_nonempty
  obtain ⟨ε, _, hε_max⟩ := Finset.exists_max_image Finset.univ F hne
  let z : E := c₀ + x ε
  have hz_ball : z ∈ closedBall c₀ R := by
    rw [mem_closedBall, dist_eq_norm, show z - c₀ = x ε by simp [z]]
    calc ‖x ε‖
        ≤ ∑ i : Fin m, ‖(if ε i then (1 : ℝ) else -1) • r i • u i‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, r i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, norm_smul, hu i, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (hr_pos i)]
          split_ifs <;> norm_num
      _ ≤ R := hr_sum.le
  have hk_cov := hcov hz_ball
  simp only [mem_iUnion] at hk_cov
  obtain ⟨k, hk⟩ := hk_cov
  -- Flip sign at index k to obtain a contradiction with maximality of F ε
  let ε' : Fin m → Bool := Function.update ε k (!ε k)
  let s_k : ℝ := if ε k then 1 else -1
  have hsk_sq : s_k ^ 2 = 1 := by dsimp [s_k]; split_ifs <;> norm_num
  let y_k : E := x ε - (s_k * r k) • u k
  have hx_eq : x ε = y_k + (s_k * r k) • u k := by simp [y_k]
  have hx'_eq : x ε' = y_k - (s_k * r k) • u k := by
    have hdiff : x ε - x ε' = (2 * s_k * r k) • u k := by
      dsimp [x]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · simp only [ε', Function.update_self]
        cases h : ε k <;> simp [s_k, h, smul_smul] <;> module
      · intro i _ hik
        simp [ε', Function.update_of_ne hik]
      · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
    calc x ε' = x ε - (x ε - x ε') := by abel
      _ = (y_k + (s_k * r k) • u k) - (2 * s_k * r k) • u k := by rw [← hx_eq, hdiff]
      _ = y_k - (s_k * r k) • u k := by module
  have hnorm_diff : ‖x ε‖ ^ 2 - ‖x ε'‖ ^ 2 = 4 * s_k * r k * ⟪y_k, u k⟫_ℝ := by
    have h1 : ‖x ε‖ ^ 2 = ‖y_k‖ ^ 2 + 2 * (s_k * r k) * ⟪y_k, u k⟫_ℝ + ‖(s_k * r k) • u k‖ ^ 2 := by
      rw [hx_eq, norm_add_sq_real, real_inner_smul_right]
      ring
    have h2 : ‖x ε'‖ ^ 2 = ‖y_k‖ ^ 2 - 2 * (s_k * r k) * ⟪y_k, u k⟫_ℝ + ‖(s_k * r k) • u k‖ ^ 2 := by
      rw [hx'_eq, norm_sub_sq_real, real_inner_smul_right]
      ring
    linarith [h1, h2]
  have hsum_diff :
      2 * ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c' i * r i -
      2 * ∑ i : Fin m, (if ε' i then (1 : ℝ) else -1) * c' i * r i =
      4 * s_k * c' k * r k := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp only [ε', Function.update_self]
      cases h : ε k <;> simp [s_k, h] <;> ring
    · intro i _ hik
      simp [ε', Function.update_of_ne hik]
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  have hF_diff : F ε - F ε' = 4 * r k * (s_k * (⟪z, u k⟫_ℝ - c k) - r k) := by
    have hinner_y : ⟪y_k, u k⟫_ℝ = ⟪x ε, u k⟫_ℝ - s_k * r k := by
      dsimp [y_k]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu k]
      ring
    have hz_inner : ⟪x ε, u k⟫_ℝ - c' k = ⟪z, u k⟫_ℝ - c k := by
      dsimp [z, c']
      rw [inner_add_left]
      ring
    calc F ε - F ε'
        = (‖x ε‖ ^ 2 - ‖x ε'‖ ^ 2) -
            (2 * ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c' i * r i -
             2 * ∑ i : Fin m, (if ε' i then (1 : ℝ) else -1) * c' i * r i) := by
          dsimp [F]; ring
      _ = 4 * s_k * r k * ⟪y_k, u k⟫_ℝ - 4 * s_k * c' k * r k := by rw [hnorm_diff, hsum_diff]
      _ = 4 * r k * (s_k * (⟪x ε, u k⟫_ℝ - c' k) - s_k ^ 2 * r k) := by
          rw [hinner_y]; ring
      _ = 4 * r k * (s_k * (⟪z, u k⟫_ℝ - c k) - r k) := by rw [hz_inner, hsk_sq, one_mul]
  have hF_nonneg : 0 ≤ F ε - F ε' := sub_nonneg.mpr (hε_max ε' (Finset.mem_univ ε'))
  rw [hF_diff] at hF_nonneg
  have hge_rk : r k ≤ s_k * (⟪z, u k⟫_ℝ - c k) := by
    nlinarith [hr_pos k]
  have habs_ge : r k ≤ |⟪z, u k⟫_ℝ - c k| := by
    calc r k ≤ s_k * (⟪z, u k⟫_ℝ - c k) := hge_rk
      _ ≤ |s_k * (⟪z, u k⟫_ℝ - c k)| := le_abs_self _
      _ = |s_k| * |⟪z, u k⟫_ℝ - c k| := abs_mul _ _
      _ = |⟪z, u k⟫_ℝ - c k| := by
          have : |s_k| = 1 := by dsimp [s_k]; split_ifs <;> norm_num
          rw [this, one_mul]
  have hk_mem : |⟪z, u k⟫_ℝ - c k| ≤ w k / 2 := hk
  dsimp [r] at habs_ge
  linarith

/-- If a set `K` contains a closed ball `closedBall x₀ R` (`R ≥ 0`) and is covered by
`m` planks `Plank (u i) (c i) (w i)`, then `2 * R ≤ ∑ i, w i`. -/
theorem bang_plank_of_closedBall_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {x₀ : E} {R : ℝ} (hR : 0 ≤ R) (hball : closedBall x₀ R ⊆ K)
    {m : ℕ} (u : Fin m → E) (hu : ∀ i, ‖u i‖ = 1)
    (c w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hcov : K ⊆ ⋃ i : Fin m, Plank (u i) (c i) (w i)) :
    2 * R ≤ ∑ i : Fin m, w i :=
  bang_plank_ball x₀ hR u hu c w hw (hball.trans hcov)

/-- In a finite-dimensional nontrivial real inner product space `E`, any centrally symmetric
compact convex nonempty set `K` (`∀ x ∈ K, 2 • x₀ - x ∈ K`) contains the closed ball
`closedBall x₀ (minWidth K / 2)`. -/
theorem closedBall_half_minWidth_subset_of_symmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    {x₀ : E} (hK_symm : ∀ x ∈ K, (2 : ℝ) • x₀ - x ∈ K) :
    closedBall x₀ (minWidth K / 2) ⊆ K := by
  intro y hy
  by_contra hyK
  obtain ⟨L, u, hLu, huLy⟩ :=
    geometric_hahn_banach_closed_point hK_conv hK_comp.isClosed hyK
  let v : E := (InnerProductSpace.toDual ℝ E).symm L
  have hv_apply : ∀ z : E, ⟪v, z⟫_ℝ = L z := fun z => InnerProductSpace.toDual_symm_apply
  have hv_ne : v ≠ 0 := by
    intro h0
    have hL0 : L = 0 := by
      ext z
      simp [← hv_apply z, h0]
    obtain ⟨a, ha⟩ := hK_ne
    have h1 := hLu a ha
    have h2 := huLy
    simp [hL0] at h1 h2
    linarith
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u_unit : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u_unit‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
  have hwidth_le : minWidth K ≤ widthDir K u_unit := by
    refine ciInf_le (f := fun v : {u : E // ‖u‖ = 1} => widthDir K v.1) ?_ ⟨u_unit, hu_norm⟩
    refine ⟨(0 : ℝ), fun y hy => ?_⟩
    rcases hy with ⟨w, rfl⟩
    dsimp [widthDir]
    have hcomp_im : IsCompact ((fun x => ⟪x, w.1⟫_ℝ) '' K) :=
      hK_comp.image (continuous_id.inner continuous_const)
    obtain ⟨x, hx⟩ := hK_ne
    have h1 := csInf_le hcomp_im.bddBelow ⟨x, hx, rfl⟩
    have h2 := le_csSup hcomp_im.bddAbove ⟨x, hx, rfl⟩
    linarith
  have hsup_lt : sSup ((fun x => ⟪x, u_unit⟫_ℝ) '' K) < ⟪y, u_unit⟫_ℝ := by
    have hcomp_im : IsCompact ((fun x => ⟪x, u_unit⟫_ℝ) '' K) :=
      hK_comp.image (continuous_id.inner continuous_const)
    obtain ⟨a, ha, hsup_eq⟩ := hcomp_im.sSup_mem (hK_ne.image _)
    rw [← hsup_eq]
    dsimp only [u_unit]
    have h1 : L a < L y := lt_trans (hLu a ha) huLy
    rw [← hv_apply a, ← hv_apply y] at h1
    rw [real_inner_smul_right, real_inner_smul_right]
    have h1' : ⟪a, v⟫_ℝ < ⟪y, v⟫_ℝ := by simpa [real_inner_comm] using h1
    exact mul_lt_mul_of_pos_left h1' (inv_pos.mpr hnv)
  have hinf_eq : sInf ((fun x => ⟪x, u_unit⟫_ℝ) '' K) =
      2 * ⟪x₀, u_unit⟫_ℝ - sSup ((fun x => ⟪x, u_unit⟫_ℝ) '' K) := by
    have hcomp_im : IsCompact ((fun x => ⟪x, u_unit⟫_ℝ) '' K) :=
      hK_comp.image (continuous_id.inner continuous_const)
    apply le_antisymm
    · refine le_sub_iff_add_le.mpr ?_
      have hsup_le : sSup ((fun x => ⟪x, u_unit⟫_ℝ) '' K) ≤
          2 * ⟪x₀, u_unit⟫_ℝ - sInf ((fun x => ⟪x, u_unit⟫_ℝ) '' K) := by
        refine csSup_le (hK_ne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx' : (2 : ℝ) • x₀ - x ∈ K := hK_symm x hx
        have hinf_le : ⟪(2 : ℝ) • x₀ - x, u_unit⟫_ℝ ≥ sInf ((fun z => ⟪z, u_unit⟫_ℝ) '' K) :=
          csInf_le hcomp_im.bddBelow ⟨_, hx', rfl⟩
        rw [inner_sub_left, real_inner_smul_left] at hinf_le
        linarith
      linarith
    · refine le_csInf (hK_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : (2 : ℝ) • x₀ - x ∈ K := hK_symm x hx
      have hle_sup : ⟪(2 : ℝ) • x₀ - x, u_unit⟫_ℝ ≤ sSup ((fun z => ⟪z, u_unit⟫_ℝ) '' K) :=
        le_csSup hcomp_im.bddAbove ⟨_, hx', rfl⟩
      rw [inner_sub_left, real_inner_smul_left] at hle_sup
      linarith
  have hdiff_lt : ⟪y - x₀, u_unit⟫_ℝ > minWidth K / 2 := by
    have hw_eq : widthDir K u_unit = 2 * (sSup ((fun x => ⟪x, u_unit⟫_ℝ) '' K) - ⟪x₀, u_unit⟫_ℝ) := by
      dsimp [widthDir]
      rw [hinf_eq]
      ring
    rw [inner_sub_left]
    linarith [hwidth_le, hw_eq, hsup_lt]
  have hnorm_ge : minWidth K / 2 < ‖y - x₀‖ := by
    calc minWidth K / 2 < ⟪y - x₀, u_unit⟫_ℝ := hdiff_lt
      _ ≤ |⟪y - x₀, u_unit⟫_ℝ| := le_abs_self _
      _ ≤ ‖y - x₀‖ * ‖u_unit‖ := abs_real_inner_le_norm _ _
      _ = ‖y - x₀‖ := by rw [hu_norm, mul_one]
  rw [mem_closedBall, dist_eq_norm] at hy
  linarith

/-- **Bang's plank theorem for centrally symmetric compact convex bodies**:
if a centrally symmetric compact convex nonempty set `K` in a finite-dimensional nontrivial
real inner product space `E` is covered by `m` planks `Plank (u i) (c i) (w i)` with
`‖u i‖ = 1` and `0 ≤ w i`, then `minWidth K ≤ ∑ i, w i`. -/
theorem bang_plank_symmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    {x₀ : E} (hK_symm : ∀ x ∈ K, (2 : ℝ) • x₀ - x ∈ K)
    {m : ℕ} (u : Fin m → E) (hu : ∀ i, ‖u i‖ = 1)
    (c w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hcov : K ⊆ ⋃ i : Fin m, Plank (u i) (c i) (w i)) :
    minWidth K ≤ ∑ i : Fin m, w i := by
  have hmw_nonneg : 0 ≤ minWidth K := by
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : E)
    have hnw₀ : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
    have : Nonempty {u : E // ‖u‖ = 1} :=
      ⟨⟨‖w₀‖⁻¹ • w₀, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw₀),
          inv_mul_cancel₀ hnw₀.ne']⟩⟩
    refine le_ciInf fun v => ?_
    dsimp [widthDir]
    have hcomp_im : IsCompact ((fun x => ⟪x, v.1⟫_ℝ) '' K) :=
      hK_comp.image (continuous_id.inner continuous_const)
    obtain ⟨x, hx⟩ := hK_ne
    have h1 := csInf_le hcomp_im.bddBelow ⟨x, hx, rfl⟩
    have h2 := le_csSup hcomp_im.bddAbove ⟨x, hx, rfl⟩
    linarith
  have hball := closedBall_half_minWidth_subset_of_symmetric hK_comp hK_conv hK_ne hK_symm
  have h := bang_plank_of_closedBall_subset (div_nonneg hmw_nonneg zero_le_two)
    hball u hu c w hw hcov
  linarith

end

end BangPlank
