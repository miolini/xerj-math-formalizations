/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mountain Pass Theorem (Ambrosetti–Rabinowitz)

This file formalizes the **Ambrosetti–Rabinowitz mountain pass theorem**
(Xerj Math `Q6925496`, MSC 58E05) via **Ekeland's variational principle** on the
complete metric space of continuous paths joining `0` and `e`.

## Main results

- `MountainPass.ekeland`: Ekeland's variational principle on a complete metric space.
- `MountainPass.SatisfiesPSAt`: Palais–Smale condition at level `c : ℝ`.
- `MountainPass.SatisfiesPS`: global Palais–Smale condition.
- `MountainPass.Path`: continuous paths `γ : [0, 1] → E` with `γ 0 = 0` and `γ 1 = e`.
- `MountainPass.mountainPassLevel`: the minimax value `c = inf_{γ ∈ Γ} max_{t ∈ [0,1]} I(γ(t))`.
- `MountainPass.exists_ps_sequence`: existence of a Palais–Smale sequence at level `c`.
- `MountainPass.mountain_pass_hasFDerivAt`: Ambrosetti–Rabinowitz mountain pass theorem
  for a `C¹` functional given by `HasFDerivAt I (I' x) x`.
- `MountainPass.mountain_pass`: Ambrosetti–Rabinowitz mountain pass theorem in terms of
  `fderiv ℝ I`.
-/

open Filter Metric Set
open scoped Topology BoundedContinuousFunction

namespace MountainPass

/-! ### Auxiliary lemmas -/

private lemma sSup_comp_continuous_le {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {f : K → ℝ} (_hf : Continuous f) {a : ℝ} (ha : ∀ t : K, f t ≤ a) :
    sSup (range f) ≤ a := by
  refine csSup_le (range_nonempty f) ?_
  rintro y ⟨t, rfl⟩
  exact ha t

private lemma le_sSup_comp_continuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : K → ℝ} (hf : Continuous f) (t : K) :
    f t ≤ sSup (range f) := by
  refine le_csSup ?_ (mem_range_self t)
  exact (isCompact_range hf).bddAbove

private lemma exists_max_comp_continuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {f : K → ℝ} (hf : Continuous f) :
    ∃ t : K, f t = sSup (range f) := by
  have hmem : sSup (range f) ∈ range f := (isCompact_range hf).sSup_mem (range_nonempty f)
  exact hmem

private lemma continuous_sSup_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : E → ℝ} (hI : Continuous I) :
    Continuous (fun γ : Icc (0 : ℝ) 1 →ᵇ E => sSup (range fun t => I (γ t))) := by
  rw [Metric.continuous_iff]
  intro γ₀ ε hε
  have hcov_ex : ∀ t : Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ x : E, dist x (γ₀ t) < δ → |I x - I (γ₀ t)| < ε / 4 := by
    intro t
    have hcont := (hI.continuousAt (x := γ₀ t)).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
    rw [Metric.eventually_nhds_iff] at hcont
    exact hcont
  choose δ_I hδ_I_pos hδ_I using hcov_ex
  have hpre : ∀ t : Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      ∀ s ∈ ball t r, dist (γ₀ s) (γ₀ t) < δ_I t / 2 := by
    intro t
    have hcont := (γ₀.continuous.continuousAt (x := t)).eventually
      (Metric.ball_mem_nhds _ (half_pos (hδ_I_pos t)))
    rw [Metric.eventually_nhds_iff] at hcont
    exact hcont
  choose r_f hr_pos hr_ball using hpre
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun t : Icc (0 : ℝ) 1 => ball t (r_f t)) (fun _ => isOpen_ball)
    (fun t _ => mem_iUnion.mpr ⟨t, mem_ball_self (hr_pos t)⟩)
  have hF_ne : F.Nonempty := by
    have ht0 : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ ⋃ t ∈ F, ball t (r_f t) :=
      hF (mem_univ _)
    simp only [mem_iUnion, exists_prop] at ht0
    exact ⟨ht0.choose, ht0.choose_spec.1⟩
  let δ : ℝ := F.inf' hF_ne (fun t => δ_I t / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun t _ => half_pos (hδ_I_pos t)
  refine ⟨δ, hδ_pos, fun γ hγ => ?_⟩
  have hpw : ∀ s : Icc (0 : ℝ) 1, |I (γ s) - I (γ₀ s)| < ε / 2 := by
    intro s
    have hs_mem := hF (mem_univ s)
    simp only [mem_iUnion, exists_prop] at hs_mem
    obtain ⟨t, htF, hst⟩ := hs_mem
    have hδ_le : δ ≤ δ_I t / 2 := Finset.inf'_le _ htF
    have hd1 : dist (γ₀ s) (γ₀ t) < δ_I t := lt_trans (hr_ball t s hst) (half_lt_self (hδ_I_pos t))
    have hd2 : dist (γ s) (γ₀ t) < δ_I t := by
      have htri : dist (γ s) (γ₀ t) ≤ dist (γ s) (γ₀ s) + dist (γ₀ s) (γ₀ t) := dist_triangle _ _ _
      have hcoe : dist (γ s) (γ₀ s) ≤ dist γ γ₀ := BoundedContinuousFunction.dist_coe_le_dist s
      linarith [hr_ball t s hst]
    have h1 := hδ_I t (γ s) hd2
    have h2 := hδ_I t (γ₀ s) hd1
    calc |I (γ s) - I (γ₀ s)|
        = |(I (γ s) - I (γ₀ t)) - (I (γ₀ s) - I (γ₀ t))| := by ring_nf
      _ ≤ |I (γ s) - I (γ₀ t)| + |I (γ₀ s) - I (γ₀ t)| := abs_sub _ _
      _ < ε / 4 + ε / 4 := add_lt_add h1 h2
      _ = ε / 2 := by ring
  have hle1 : sSup (range fun t => I (γ t)) ≤ sSup (range fun t => I (γ₀ t)) + ε / 2 := by
    refine sSup_comp_continuous_le (hI.comp γ.continuous) fun t => ?_
    have h1 := (abs_lt.mp (hpw t)).2
    have h2 : I (γ₀ t) ≤ sSup (range fun s => I (γ₀ s)) :=
      le_sSup_comp_continuous (hI.comp γ₀.continuous) t
    change (I ∘ ⇑γ) t ≤ _
    dsimp only [Function.comp_apply]
    linarith
  have hle2 : sSup (range fun t => I (γ₀ t)) ≤ sSup (range fun t => I (γ t)) + ε / 2 := by
    refine sSup_comp_continuous_le (hI.comp γ₀.continuous) fun t => ?_
    have h1 := (abs_lt.mp (hpw t)).1
    have h2 : I (γ t) ≤ sSup (range fun s => I (γ s)) :=
      le_sSup_comp_continuous (hI.comp γ.continuous) t
    change (I ∘ ⇑γ₀) t ≤ _
    dsimp only [Function.comp_apply]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma exists_unit_vec_dual_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc : c < ‖L‖) :
    ∃ v : E, ‖v‖ = 1 ∧ L v < -c := by
  have hex : ∃ w : E, c * ‖w‖ < ‖L w‖ := by
    by_contra h
    push Not at h
    exact (not_le.mpr hc) (ContinuousLinearMap.opNorm_le_bound L hc0 h)
  obtain ⟨w, hw⟩ := hex
  have hw0 : w ≠ 0 := by
    intro h
    subst h
    simp at hw
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let s : ℝ := if L w ≤ 0 then 1 else -1
  have hs_abs : |s| = 1 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hs_mul : s * L w = -|L w| := by
    dsimp only [s]
    split_ifs with hle
    · rw [one_mul, abs_of_nonpos hle, neg_neg]
    · rw [neg_one_mul, abs_of_pos (lt_of_not_ge hle)]
  refine ⟨(s * ‖w‖⁻¹) • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
      abs_of_pos (inv_pos.mpr hnw), inv_mul_cancel₀ hnw.ne']
  · rw [map_smul, smul_eq_mul, mul_assoc, mul_comm ‖w‖⁻¹, ← mul_assoc, hs_mul]
    rw [Real.norm_eq_abs] at hw
    have hdiv : c < |L w| / ‖w‖ := (lt_div_iff₀ hnw).mpr hw
    linarith [show |L w| * ‖w‖⁻¹ = |L w| / ‖w‖ from (div_eq_mul_inv _ _).symm]

/-! ### Public definitions and Ekeland's variational principle -/

public section

/-- **Ekeland's variational principle**: on a complete metric space `X`, for a continuous
function `φ : X → ℝ` bounded below by `m` and any `ε > 0`, `x₀ : X` with
`φ x₀ ≤ m + ε ^ 2`, there exists `x : X` such that `φ x ≤ φ x₀`, `dist x₀ x ≤ ε`, and
`φ x < φ y + ε * dist x y` for all `y ≠ x`. -/
theorem ekeland {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → ℝ} (hφ_cont : Continuous φ) {m : ℝ} (hφ_bdd : ∀ x, m ≤ φ x)
    {ε : ℝ} (hε : 0 < ε) (x₀ : X) (hx₀ : φ x₀ ≤ m + ε ^ 2) :
    ∃ x : X, φ x ≤ φ x₀ ∧ dist x₀ x ≤ ε ∧ ∀ y : X, y ≠ x → φ x < φ y + ε * dist x y := by
  let S : X → Set X := fun z => {y | φ y + ε * dist z y ≤ φ z}
  have hS_ne : ∀ z, (S z).Nonempty := fun z => ⟨z, by simp [S]⟩
  have hS_bdd : ∀ z, BddBelow (φ '' S z) := fun z => ⟨m, fun _ ⟨y, _, hy⟩ => hy ▸ hφ_bdd y⟩
  have hnext : ∀ z : X, ∃ y ∈ S z, 2 * φ y ≤ φ z + sInf (φ '' S z) := by
    intro z
    by_cases heq : φ z = sInf (φ '' S z)
    · exact ⟨z, by simp [S], by linarith⟩
    · have hle : sInf (φ '' S z) ≤ φ z := csInf_le (hS_bdd z) ⟨z, by simp [S], rfl⟩
      have hlt : sInf (φ '' S z) < φ z := lt_of_le_of_ne hle (Ne.symm heq)
      obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ :=
        exists_lt_of_csInf_lt (Nonempty.image φ (hS_ne z))
          (by linarith : sInf (φ '' S z) < (φ z + sInf (φ '' S z)) / 2)
      exact ⟨y, hy, by linarith⟩
  choose next hnext_mem hnext_le using hnext
  let seq : ℕ → X := Nat.rec x₀ (fun _ z => next z)
  have hstep : ∀ k : ℕ, φ (seq (k + 1)) + ε * dist (seq k) (seq (k + 1)) ≤ φ (seq k) :=
    fun k => hnext_mem (seq k)
  have hmono : Antitone (fun k => φ (seq k)) := antitone_nat_of_succ_le fun k => by
    have := hstep k
    have hd : 0 ≤ ε * dist (seq k) (seq (k + 1)) := mul_nonneg hε.le dist_nonneg
    linarith
  have htele : ∀ k l : ℕ, k ≤ l → φ (seq l) + ε * dist (seq k) (seq l) ≤ φ (seq k) := by
    intro k l hkl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (Nat.le_add_right k d)
      have h2 := hstep (k + d)
      have htri : dist (seq k) (seq (k + (d + 1))) ≤
          dist (seq k) (seq (k + d)) + dist (seq (k + d)) (seq (k + d + 1)) :=
        dist_triangle _ _ _
      have hmul := mul_le_mul_of_nonneg_left htri hε.le
      rw [show k + (d + 1) = k + d + 1 from (add_assoc k d 1).symm] at hmul ⊢
      linarith
  have hφ_conv : ∃ L : ℝ, Tendsto (fun k => φ (seq k)) atTop (𝓝 L) :=
    ⟨⨅ k, φ (seq k), tendsto_atTop_ciInf hmono ⟨m, fun _ ⟨k, hk⟩ => hk ▸ hφ_bdd _⟩⟩
  obtain ⟨L, hL⟩ := hφ_conv
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hcφ : CauchySeq (fun k => φ (seq k)) := hL.cauchySeq
    rw [Metric.cauchySeq_iff] at hcφ
    obtain ⟨N, hN⟩ := hcφ (ε * δ) (mul_pos hε hδ)
    refine ⟨N, fun k hk l hl => ?_⟩
    rcases le_total k l with hkl | hkl
    · have h1 := htele k l hkl
      have h2 := hN k hk l hl
      rw [Real.dist_eq, abs_lt] at h2
      have hmul : ε * dist (seq k) (seq l) < ε * δ := by linarith
      exact lt_of_mul_lt_mul_left hmul hε.le
    · rw [dist_comm]
      have h1 := htele l k hkl
      have h2 := hN l hl k hk
      rw [Real.dist_eq, abs_lt] at h2
      have hmul : ε * dist (seq l) (seq k) < ε * δ := by linarith
      exact lt_of_mul_lt_mul_left hmul hε.le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_mem : ∀ k : ℕ, x ∈ S (seq k) := by
    intro k
    have htend : Tendsto (fun l => φ (seq l) + ε * dist (seq k) (seq l)) atTop
        (𝓝 (φ x + ε * dist (seq k) x)) :=
      (hφ_cont.tendsto x |>.comp hx).add
        ((continuous_const.dist continuous_id |>.tendsto x |>.comp hx).const_mul ε)
    have hev : ∀ᶠ l in atTop, φ (seq l) + ε * dist (seq k) (seq l) ≤ φ (seq k) :=
      eventually_atTop.mpr ⟨k, fun l hl => htele k l hl⟩
    exact le_of_tendsto htend hev
  have hx0 : x ∈ S x₀ := hx_mem 0
  have hφx_le : φ x ≤ φ x₀ := by
    have : 0 ≤ ε * dist x₀ x := mul_nonneg hε.le dist_nonneg
    linarith [show φ x + ε * dist x₀ x ≤ φ x₀ from hx0]
  have hdist_le : dist x₀ x ≤ ε := by
    have h1 : φ x + ε * dist x₀ x ≤ φ x₀ := hx0
    have h2 : m ≤ φ x := hφ_bdd x
    have h3 : ε * dist x₀ x ≤ ε ^ 2 := by linarith
    nlinarith
  refine ⟨x, hφx_le, hdist_le, fun y hy => ?_⟩
  by_contra hnot
  push Not at hnot
  have hy_mem : ∀ k : ℕ, y ∈ S (seq k) := by
    intro k
    have h1 : φ y + ε * dist x y ≤ φ x := hnot
    have h2 : φ x + ε * dist (seq k) x ≤ φ (seq k) := hx_mem k
    have htri : dist (seq k) y ≤ dist (seq k) x + dist x y := dist_triangle _ _ _
    have hmul := mul_le_mul_of_nonneg_left htri hε.le
    change φ y + ε * dist (seq k) y ≤ φ (seq k)
    linarith
  have hinf_le : ∀ k : ℕ, sInf (φ '' S (seq k)) ≤ φ y :=
    fun k => csInf_le (hS_bdd (seq k)) ⟨y, hy_mem k, rfl⟩
  have hseq_le : ∀ k : ℕ, 2 * φ (seq (k + 1)) ≤ φ (seq k) + φ y := fun k => by
    linarith [hnext_le (seq k), hinf_le k]
  have htend1 : Tendsto (fun k => 2 * φ (seq (k + 1))) atTop (𝓝 (2 * φ x)) :=
    ((hφ_cont.tendsto x).comp (hx.comp (tendsto_add_atTop_nat 1))).const_mul 2
  have htend2 : Tendsto (fun k => φ (seq k) + φ y) atTop (𝓝 (φ x + φ y)) :=
    ((hφ_cont.tendsto x).comp hx).add_const (φ y)
  have hle_lim : 2 * φ x ≤ φ x + φ y := le_of_tendsto_of_tendsto htend1 htend2 (Eventually.of_forall hseq_le)
  have hd_pos : 0 < dist x y := dist_pos.mpr hy.symm
  have hmul_pos : 0 < ε * dist x y := mul_pos hε hd_pos
  linarith

/-- Palais–Smale condition at level `c : ℝ`: every sequence `x : ℕ → E` with
`I (x n) → c` and `‖I' (x n)‖ → 0` has a convergent subsequence. -/
def SatisfiesPSAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : E → ℝ) (I' : E → (E →L[ℝ] ℝ)) (c : ℝ) : Prop :=
  ∀ x : ℕ → E,
    Tendsto (fun n => I (x n)) atTop (𝓝 c) →
    Tendsto (fun n => ‖I' (x n)‖) atTop (𝓝 0) →
    ∃ u : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 u)

/-- Global Palais–Smale condition: every sequence `x : ℕ → E` with `I (x n)` bounded
and `‖I' (x n)‖ → 0` has a convergent subsequence. -/
def SatisfiesPS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : E → ℝ) (I' : E → (E →L[ℝ] ℝ)) : Prop :=
  ∀ x : ℕ → E,
    (∃ M : ℝ, ∀ n, |I (x n)| ≤ M) →
    Tendsto (fun n => ‖I' (x n)‖) atTop (𝓝 0) →
    ∃ u : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 u)

/-- Space of continuous paths `γ : [0, 1] → E` with `γ 0 = 0` and `γ 1 = e`. -/
abbrev Path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) : Type _ :=
  { γ : Icc (0 : ℝ) 1 →ᵇ E //
    γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
    γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = e }

private lemma isClosed_path_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) :
    IsClosed { γ : Icc (0 : ℝ) 1 →ᵇ E |
      γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
      γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = e } := by
  have h1 : IsClosed { γ : Icc (0 : ℝ) 1 →ᵇ E | γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 } :=
    isClosed_eq (continuous_eval_const _) continuous_const
  have h2 : IsClosed { γ : Icc (0 : ℝ) 1 →ᵇ E | γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = e } :=
    isClosed_eq (continuous_eval_const _) continuous_const
  exact h1.inter h2

noncomputable instance instCompleteSpacePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (e : E) : CompleteSpace (Path e) :=
  (isClosed_path_set e).completeSpace_coe

/-- The straight-line path `t ↦ t • e` in `Path e`. -/
noncomputable def linePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) :
    Path e :=
  ⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun t => (t : ℝ) • e, continuous_subtypeVal.smul continuous_const⟩,
    by simp, by simp⟩

instance instNonemptyPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) :
    Nonempty (Path e) :=
  ⟨linePath e⟩

/-- The minimax mountain pass level `c = inf_{γ ∈ Path e} sup_{t ∈ [0,1]} I(γ(t))`. -/
noncomputable def mountainPassLevel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : E → ℝ) (e : E) : ℝ :=
  ⨅ γ : Path e, sSup (range fun t : Icc (0 : ℝ) 1 => I (γ.1 t))

/-- Every path `γ ∈ Path e` attains norm `r` at some `t ∈ [0, 1]` when `‖e‖ > r > 0`,
so `mountainPassLevel I e ≥ α`. -/
theorem alpha_le_mountainPassLevel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : E → ℝ} (hI : Continuous I) {r α : ℝ} (hr : 0 < r)
    (h_sphere : ∀ x : E, ‖x‖ = r → α ≤ I x)
    {e : E} (he_norm : r < ‖e‖) :
    α ≤ mountainPassLevel I e := by
  refine le_ciInf fun γ => ?_
  let f : ℝ → ℝ := fun t => ‖γ.1 (projIcc 0 1 zero_le_one t)‖
  have hf_cont : Continuous f :=
    (γ.1.continuous.comp continuous_projIcc).norm
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [projIcc_left, γ.2.1, norm_zero]
  have hf1 : f 1 = ‖e‖ := by
    dsimp [f]
    rw [projIcc_right, γ.2.2]
  have hr_mem : r ∈ Icc (f 0) (f 1) := by rw [hf0, hf1]; exact ⟨hr.le, he_norm.le⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn hr_mem
  have hproj : projIcc 0 1 zero_le_one t = ⟨t, ht_mem⟩ :=
    projIcc_of_mem zero_le_one ht_mem
  have hnorm_t : ‖γ.1 ⟨t, ht_mem⟩‖ = r := by
    simpa [f, hproj] using ht_eq
  exact le_trans (h_sphere _ hnorm_t) (le_sSup_comp_continuous (hI.comp γ.1.continuous) ⟨t, ht_mem⟩)

/-- **Existence of a Palais–Smale sequence at the mountain pass level**:
under mountain pass geometry, for any `C¹` functional `I` on a Banach space `E`,
there exists a sequence `x : ℕ → E` with `I (x n) → mountainPassLevel I e` and `‖I' (x n)‖ → 0`. -/
theorem exists_ps_sequence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : E → ℝ} {I' : E → (E →L[ℝ] ℝ)}
    (hI_deriv : ∀ x : E, HasFDerivAt I (I' x) x)
    (hI'_cont : Continuous I')
    (hI0 : I 0 = 0)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (h_sphere : ∀ x : E, ‖x‖ = r → α ≤ I x)
    {e : E} (he_norm : r < ‖e‖) (he_le : I e ≤ 0) :
    ∃ x : ℕ → E,
      Tendsto (fun n => I (x n)) atTop (𝓝 (mountainPassLevel I e)) ∧
      Tendsto (fun n => ‖I' (x n)‖) atTop (𝓝 0) := by
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun x => (hI_deriv x).continuousAt
  set c : ℝ := mountainPassLevel I e
  have hc_ge : α ≤ c := alpha_le_mountainPassLevel hI_cont hr h_sphere he_norm
  let Φ : Path e → ℝ := fun γ => sSup (range fun t : Icc (0 : ℝ) 1 => I (γ.1 t))
  have hΦ_cont : Continuous Φ := (continuous_sSup_path hI_cont).comp continuous_subtypeVal
  have hΦ_alpha : ∀ γ : Path e, α ≤ Φ γ := by
    intro γ
    let f : ℝ → ℝ := fun t => ‖γ.1 (projIcc 0 1 zero_le_one t)‖
    have hf_cont : Continuous f :=
      (γ.1.continuous.comp continuous_projIcc).norm
    have hf0 : f 0 = 0 := by dsimp [f]; rw [projIcc_left, γ.2.1, norm_zero]
    have hf1 : f 1 = ‖e‖ := by dsimp [f]; rw [projIcc_right, γ.2.2]
    have hr_mem : r ∈ Icc (f 0) (f 1) := by rw [hf0, hf1]; exact ⟨hr.le, he_norm.le⟩
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn hr_mem
    have hproj : projIcc 0 1 zero_le_one t = ⟨t, ht_mem⟩ :=
      projIcc_of_mem zero_le_one ht_mem
    have hnorm_t : ‖γ.1 ⟨t, ht_mem⟩‖ = r := by simpa [f, hproj] using ht_eq
    exact le_trans (h_sphere _ hnorm_t)
      (le_sSup_comp_continuous (hI_cont.comp γ.1.continuous) ⟨t, ht_mem⟩)
  have hΦ_bdd : BddBelow (range Φ) := ⟨α, fun _ ⟨γ, hγ⟩ => hγ ▸ hΦ_alpha γ⟩
  have hΦ_ge : ∀ γ : Path e, c ≤ Φ γ := fun γ => ciInf_le hΦ_bdd γ
  have hstep : ∀ ε : ℝ, 0 < ε → ε < α / 2 →
      ∃ x : E, c - ε ≤ I x ∧ I x ≤ c + ε ^ 2 ∧ ‖I' x‖ ≤ 2 * ε := by
    intro ε hε hε_lt
    have hlt_inf : (⨅ γ : Path e, Φ γ) < c + ε ^ 2 := by
      change c < c + ε ^ 2
      linarith [sq_pos_of_pos hε]
    obtain ⟨γ₀, hγ₀⟩ := exists_lt_of_ciInf_lt hlt_inf
    obtain ⟨γ, hγ_le, _, hγ_min⟩ := ekeland hΦ_cont hΦ_ge hε γ₀ hγ₀.le
    have hc_le_γ : c ≤ Φ γ := hΦ_ge γ
    have hγ_le_c : Φ γ ≤ c + ε ^ 2 := le_trans hγ_le hγ₀.le
    by_contra hno
    push Not at hno
    let M : Set (Icc (0 : ℝ) 1) := {t | Φ γ - ε ≤ I (γ.1 t)}
    have hM_closed : IsClosed M :=
      isClosed_le continuous_const (hI_cont.comp γ.1.continuous)
    have hM_comp : IsCompact M := isCompact_univ.of_isClosed_subset hM_closed (subset_univ _)
    obtain ⟨t_max, ht_max⟩ := exists_max_comp_continuous (hI_cont.comp γ.1.continuous)
    change I (γ.1 t_max) = Φ γ at ht_max
    have hM_ne : M.Nonempty := ⟨t_max, by dsimp [M]; linarith [ht_max]⟩
    let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let t₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
    have ht₀_not : t₀ ∉ M := by
      dsimp [M]
      have h1 : I (γ.1 t₀) = 0 := by rw [γ.2.1, hI0]
      linarith
    have ht₁_not : t₁ ∉ M := by
      dsimp [M]
      have h1 : I (γ.1 t₁) = I e := by rw [γ.2.2]
      linarith
    have hM_gt : ∀ t ∈ M, 2 * ε < ‖I' (γ.1 t)‖ := by
      intro t ht
      have hle : I (γ.1 t) ≤ c + ε ^ 2 :=
        le_trans (le_sSup_comp_continuous (hI_cont.comp γ.1.continuous) t) hγ_le_c
      have hge : c - ε ≤ I (γ.1 t) := le_trans (by linarith) ht
      exact hno (γ.1 t) hge hle
    have hcover_ex : ∀ t ∈ M, ∃ v : E, ∃ δ : ℝ, 0 < δ ∧
        t₀ ∉ ball t δ ∧ t₁ ∉ ball t δ ∧ ‖v‖ = 1 ∧
        ∀ s ∈ ball t δ, I' (γ.1 s) v < -(3 / 2 * ε) := by
      intro t ht
      obtain ⟨v, hv_norm, hv_lt⟩ := exists_unit_vec_dual_lt (by positivity : 0 ≤ 2 * ε) (hM_gt t ht)
      have hcont_t : ContinuousAt (fun s : Icc (0 : ℝ) 1 => I' (γ.1 s) v) t :=
        ((hI'_cont.comp γ.1.continuous).clm_apply continuous_const).continuousAt
      have hev : ∀ᶠ s in 𝓝 t, I' (γ.1 s) v < -(3 / 2 * ε) :=
        hcont_t.eventually (Iio_mem_nhds (by linarith))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
      have hd0 : 0 < dist t t₀ := dist_pos.mpr (fun h => ht₀_not (h ▸ ht))
      have hd1 : 0 < dist t t₁ := dist_pos.mpr (fun h => ht₁_not (h ▸ ht))
      refine ⟨v, min δ₁ (min (dist t t₀) (dist t t₁) / 2), by positivity, ?_, ?_, hv_norm, fun s hs => ?_⟩
      · rw [mem_ball, dist_comm, not_lt]
        exact le_trans (min_le_right _ _) (by linarith [min_le_left (dist t t₀) (dist t t₁)])
      · rw [mem_ball, dist_comm, not_lt]
        exact le_trans (min_le_right _ _) (by linarith [min_le_right (dist t t₀) (dist t t₁)])
      · exact hδ₁ (lt_of_lt_of_le hs (min_le_left _ _))
    choose v_f δ_f hδ_pos ht0_not ht1_not hv_norm hball using
      fun t : M => hcover_ex t.1 t.2
    obtain ⟨F, hF_cov⟩ := hM_comp.elim_finite_subcover
      (fun t : M => ball t.1 (δ_f t)) (fun _ => isOpen_ball)
      (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hδ_pos ⟨t, ht⟩)⟩)
    let χ : M → Icc (0 : ℝ) 1 → ℝ := fun j s => max 0 (δ_f j - dist s j.1)
    have hχ_cont : ∀ j, Continuous (χ j) := fun j =>
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
    have hχ_nonneg : ∀ j s, 0 ≤ χ j s := fun j s => le_max_left _ _
    have hχ_pos_iff : ∀ j s, 0 < χ j s ↔ s ∈ ball j.1 (δ_f j) := by
      intro j s
      simp [χ, mem_ball, sub_pos]
    let S : Icc (0 : ℝ) 1 → ℝ := fun s => ∑ j ∈ F, χ j s
    have hS_cont : Continuous S := by
      dsimp only [S]
      fun_prop
    have hS_nonneg : ∀ s, 0 ≤ S s := fun s => Finset.sum_nonneg fun j _ => hχ_nonneg j s
    have hS_pos_M : ∀ s ∈ M, 0 < S s := by
      intro s hs
      have hs_mem := hF_cov hs
      simp only [mem_iUnion, exists_prop] at hs_mem
      obtain ⟨j, hjF, hj_ball⟩ := hs_mem
      exact Finset.sum_pos' (fun k _ => hχ_nonneg k s) ⟨j, hjF, (hχ_pos_iff j s).mpr hj_ball⟩
    obtain ⟨s_min_pt, hs_min_mem, hs_min_isMin⟩ := hM_comp.exists_isMinOn hM_ne hS_cont.continuousOn
    set s_min : ℝ := S s_min_pt
    have hs_min_pos : 0 < s_min := hS_pos_M s_min_pt hs_min_mem
    have hS_ge_min : ∀ s ∈ M, s_min ≤ S s := fun s hs => hs_min_isMin hs
    let w : Icc (0 : ℝ) 1 → E := fun s =>
      (max (S s) s_min)⁻¹ • ∑ j ∈ F, χ j s • v_f j
    have hw_cont : Continuous w := by
      refine Continuous.smul ?_ (by fun_prop)
      exact (hS_cont.max continuous_const).inv₀ fun s => ne_of_gt (lt_of_lt_of_le hs_min_pos (le_max_right _ _))
    have hw_norm : ∀ s, ‖w s‖ ≤ 1 := by
      intro s
      have hden_pos : 0 < max (S s) s_min := lt_of_lt_of_le hs_min_pos (le_max_right _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos)]
      calc (max (S s) s_min)⁻¹ * ‖∑ j ∈ F, χ j s • v_f j‖
          ≤ (max (S s) s_min)⁻¹ * ∑ j ∈ F, ‖χ j s • v_f j‖ := by
            gcongr; exact norm_sum_le _ _
        _ = (max (S s) s_min)⁻¹ * S s := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg j s), hv_norm j, mul_one]
        _ ≤ (max (S s) s_min)⁻¹ * max (S s) s_min := by gcongr; exact le_max_left _ _
        _ = 1 := inv_mul_cancel₀ hden_pos.ne'
    have hχ_t0 : ∀ j : M, χ j t₀ = 0 := fun j =>
      le_antisymm (not_lt.mp ((hχ_pos_iff j t₀).not.mpr (ht0_not j))) (hχ_nonneg j t₀)
    have hχ_t1 : ∀ j : M, χ j t₁ = 0 := fun j =>
      le_antisymm (not_lt.mp ((hχ_pos_iff j t₁).not.mpr (ht1_not j))) (hχ_nonneg j t₁)
    have hw0 : w t₀ = 0 := by simp [w, hχ_t0]
    have hw1 : w t₁ = 0 := by simp [w, hχ_t1]
    have hw_deriv : ∀ s ∈ M, I' (γ.1 s) (w s) < -(3 / 2 * ε) := by
      intro s hs
      have hSs : max (S s) s_min = S s := max_eq_left (hS_ge_min s hs)
      have hSs_pos : 0 < S s := hS_pos_M s hs
      dsimp only [w]
      rw [hSs, map_smul, map_sum, smul_eq_mul]
      simp_rw [map_smul, smul_eq_mul]
      have hlt_sum : ∑ j ∈ F, χ j s * I' (γ.1 s) (v_f j) < ∑ j ∈ F, χ j s * (-(3 / 2 * ε)) := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ?_
        · by_cases hj : 0 < χ j s
          · exact mul_le_mul_of_nonneg_left (hball j s ((hχ_pos_iff j s).mp hj)).le (hχ_nonneg j s)
          · have h0 : χ j s = 0 := le_antisymm (not_lt.mp hj) (hχ_nonneg j s)
            simp [h0]
        · have hs_mem := hF_cov hs
          simp only [mem_iUnion, exists_prop] at hs_mem
          obtain ⟨j, hjF, hj_ball⟩ := hs_mem
          exact ⟨j, hjF, mul_lt_mul_of_pos_left (hball j s hj_ball) ((hχ_pos_iff j s).mpr hj_ball)⟩
      have hsum_eq : ∑ j ∈ F, χ j s * (-(3 / 2 * ε)) = S s * (-(3 / 2 * ε)) := by
        rw [← Finset.sum_mul]
      rw [hsum_eq] at hlt_sum
      have := mul_lt_mul_of_pos_left hlt_sum (inv_pos.mpr hSs_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hSs_pos.ne', one_mul] at this
    -- Now pick h > 0 small enough using compactness of [0, 1] and continuity of I and I'
    have h_unif_I : ∀ s : Icc (0 : ℝ) 1, ∃ ηs : ℝ, 0 < ηs ∧
        ∀ s' ∈ ball s ηs, ∀ τ ∈ Icc (0 : ℝ) ηs,
          |I (γ.1 s' + τ • w s') - I (γ.1 s')| < ε / 2 := by
      intro s
      have hG₁_cont : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ =>
          |I (γ.1 p.1 + p.2 • w p.1) - I (γ.1 p.1)|) :=
        ((hI_cont.comp (γ.1.continuous.fst'.add (continuous_snd.smul (hw_cont.comp continuous_fst)))).sub
          (hI_cont.comp (γ.1.continuous.comp continuous_fst))).abs
      have hev := (hG₁_cont.continuousAt (x := (s, 0))).eventually
        (Iio_mem_nhds (by simpa using half_pos hε :
          |I (γ.1 (s, (0 : ℝ)).1 + (s, (0 : ℝ)).2 • w (s, (0 : ℝ)).1) - I (γ.1 (s, (0 : ℝ)).1)| < ε / 2))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ηs, hηs_pos, hηs⟩ := hev
      refine ⟨ηs / 2, half_pos hηs_pos, fun s' hs' τ hτ => ?_⟩
      refine hηs (y := (s', τ)) ?_
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨lt_trans (mem_ball.mp hs') (half_lt_self hηs_pos), ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      exact lt_of_le_of_lt hτ.2 (half_lt_self hηs_pos)
    have h_unif_I' : ∀ s : Icc (0 : ℝ) 1, ∃ ηs' : ℝ, 0 < ηs' ∧
        ∀ s' ∈ ball s ηs', ∀ τ ∈ Icc (0 : ℝ) ηs',
          ‖I' (γ.1 s' + τ • w s') - I' (γ.1 s')‖ < ε / 4 := by
      intro s
      have hG₂_cont : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ =>
          ‖I' (γ.1 p.1 + p.2 • w p.1) - I' (γ.1 p.1)‖) :=
        ((hI'_cont.comp (γ.1.continuous.fst'.add (continuous_snd.smul (hw_cont.comp continuous_fst)))).sub
          (hI'_cont.comp (γ.1.continuous.comp continuous_fst))).norm
      have hev := (hG₂_cont.continuousAt (x := (s, 0))).eventually
        (Iio_mem_nhds (by simpa using half_pos (half_pos hε) :
          ‖I' (γ.1 (s, (0 : ℝ)).1 + (s, (0 : ℝ)).2 • w (s, (0 : ℝ)).1) - I' (γ.1 (s, (0 : ℝ)).1)‖ < ε / 4))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ηs', hηs'_pos, hηs'⟩ := hev
      refine ⟨ηs' / 2, half_pos hηs'_pos, fun s' hs' τ hτ => ?_⟩
      refine hηs' (y := (s', τ)) ?_
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨lt_trans (mem_ball.mp hs') (half_lt_self hηs'_pos), ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      exact lt_of_le_of_lt hτ.2 (half_lt_self hηs'_pos)
    choose η₁ hη₁_pos hη₁_ball using h_unif_I
    choose η₂ hη₂_pos hη₂_ball using h_unif_I'
    obtain ⟨G, hG⟩ := isCompact_univ.elim_finite_subcover
      (fun s : Icc (0 : ℝ) 1 => ball s (min (η₁ s) (η₂ s))) (fun _ => isOpen_ball)
      (fun s _ => mem_iUnion.mpr ⟨s, mem_ball_self (lt_min (hη₁_pos s) (hη₂_pos s))⟩)
    have hG_ne : G.Nonempty := by
      have ht := hG (mem_univ t₀)
      simp only [mem_iUnion, exists_prop] at ht
      exact ⟨ht.choose, ht.choose_spec.1⟩
    set h : ℝ := min (1 / 4) (G.inf' hG_ne (fun s => min (η₁ s) (η₂ s)))
    have hh_pos : 0 < h := lt_min (by norm_num) ((Finset.lt_inf'_iff hG_ne).mpr fun s _ =>
      lt_min (hη₁_pos s) (hη₂_pos s))
    have hh_le_1 : h ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let η : Path e :=
      ⟨BoundedContinuousFunction.mkOfCompact
        ⟨fun s => γ.1 s + h • w s, γ.1.continuous.add (continuous_const.smul hw_cont)⟩,
        by change γ.1 t₀ + h • w t₀ = 0; rw [γ.2.1, hw0, smul_zero, add_zero],
        by change γ.1 t₁ + h • w t₁ = e; rw [γ.2.2, hw1, smul_zero, add_zero]⟩
    have hdist_η : dist γ η ≤ h := by
      change dist γ.1 η.1 ≤ h
      rw [BoundedContinuousFunction.dist_le hh_pos.le]
      intro s
      rw [BoundedContinuousFunction.mkOfCompact_apply]
      change dist (γ.1 s) (γ.1 s + h • w s) ≤ h
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hh_pos]
      exact mul_le_of_le_one_right hh_pos.le (hw_norm s)
    have hη_bound : ∀ s : Icc (0 : ℝ) 1, I (η.1 s) ≤ Φ γ - 5 / 4 * ε * h := by
      intro s
      have hs_cov := hG (mem_univ s)
      simp only [mem_iUnion, exists_prop] at hs_cov
      obtain ⟨s₀, hs₀G, hs_ball⟩ := hs_cov
      have hh_le_min : h ≤ min (η₁ s₀) (η₂ s₀) :=
        le_trans (min_le_right _ _) (Finset.inf'_le _ hs₀G)
      by_cases hsM : s ∈ M
      · -- By MVT along g(τ) = I (γ.1 s + τ • w s) on [0, h]
        let g : ℝ → ℝ := fun τ => I (γ.1 s + τ • w s)
        have hg_deriv : ∀ τ ∈ Icc 0 h, HasDerivAt g (I' (γ.1 s + τ • w s) (w s)) τ := by
          intro τ _
          have hline : HasDerivAt (fun τ => γ.1 s + τ • w s) (w s) τ := by
            simpa using ((hasDerivAt_id τ).smul_const (w s)).const_add (γ.1 s)
          exact (hI_deriv (γ.1 s + τ • w s)).comp_hasDerivAt τ hline
        obtain ⟨τ, hτ_mem, hτ_eq⟩ := exists_hasDerivAt_eq_slope g (fun τ => I' (γ.1 s + τ • w s) (w s))
          hh_pos (fun τ hτ => (hg_deriv τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ => hg_deriv τ ⟨hτ.1.le, hτ.2.le⟩)
        have hI'_close' : ‖I' (γ.1 s + τ • w s) - I' (γ.1 s)‖ < ε / 4 :=
          hη₂_ball s₀ s (lt_of_lt_of_le (mem_ball.mp hs_ball) (min_le_right _ _))
            τ ⟨hτ_mem.1.le, le_trans hτ_mem.2.le (le_trans hh_le_min (min_le_right _ _))⟩
        have hdiff_val : I' (γ.1 s + τ • w s) (w s) - I' (γ.1 s) (w s) ≤ ε / 4 := by
          calc I' (γ.1 s + τ • w s) (w s) - I' (γ.1 s) (w s)
              = (I' (γ.1 s + τ • w s) - I' (γ.1 s)) (w s) := rfl
            _ ≤ ‖(I' (γ.1 s + τ • w s) - I' (γ.1 s)) (w s)‖ := Real.le_norm_self _
            _ ≤ ‖I' (γ.1 s + τ • w s) - I' (γ.1 s)‖ * ‖w s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (ε / 4) * 1 := mul_le_mul hI'_close'.le (hw_norm s) (norm_nonneg _) (by positivity)
            _ = ε / 4 := mul_one _
        have hslope : g h - g 0 = I' (γ.1 s + τ • w s) (w s) * h := by
          rw [sub_zero, eq_div_iff hh_pos.ne'] at hτ_eq
          exact hτ_eq.symm
        have hg_h : g h = I (η.1 s) := rfl
        have hg_0 : g 0 = I (γ.1 s) := by simp [g]
        have hIγ : I (γ.1 s) ≤ Φ γ := le_sSup_comp_continuous (hI_cont.comp γ.1.continuous) s
        have hderiv_lt : I' (γ.1 s + τ • w s) (w s) ≤ -(5 / 4 * ε) := by
          linarith [hw_deriv s hsM]
        calc I (η.1 s) = I (γ.1 s) + I' (γ.1 s + τ • w s) (w s) * h := by linarith
          _ ≤ Φ γ + (-(5 / 4 * ε)) * h := by gcongr
          _ = Φ γ - 5 / 4 * ε * h := by ring
      · have hnotM : I (γ.1 s) < Φ γ - ε := lt_of_not_ge hsM
        have hI_close : |I (η.1 s) - I (γ.1 s)| < ε / 2 :=
          hη₁_ball s₀ s (lt_of_lt_of_le (mem_ball.mp hs_ball) (min_le_left _ _))
            h ⟨hh_pos.le, le_trans hh_le_min (min_le_left _ _)⟩
        have h1 : I (η.1 s) < Φ γ - ε / 2 := by linarith [(abs_lt.mp hI_close).2]
        have h3 : 5 / 4 * ε * h ≤ ε / 2 := by
          nlinarith [show h ≤ 1 / 4 from min_le_left _ _]
        linarith
    have hΦ_η : Φ η ≤ Φ γ - 5 / 4 * ε * h :=
      sSup_comp_continuous_le (hI_cont.comp η.1.continuous) hη_bound
    by_cases h_eq : η = γ
    · have h1 : Φ γ ≤ Φ γ - 5 / 4 * ε * h := h_eq ▸ hΦ_η
      have hpos : 0 < 5 / 4 * ε * h := by positivity
      linarith
    · have hmin := hγ_min η h_eq
      have hle : ε * dist γ η ≤ ε * h := mul_le_mul_of_nonneg_left hdist_η hε.le
      have hpos : 0 < 1 / 4 * ε * h := by positivity
      linarith
  -- Choose ε_n = min (α / 4) (1 / (n + 1)) to produce the Palais–Smale sequence
  let ε_seq : ℕ → ℝ := fun n => min (α / 4) (1 / ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε_seq n := fun n => lt_min (by positivity) (by positivity)
  have hε_lt : ∀ n, ε_seq n < α / 2 := fun n => lt_of_le_of_lt (min_le_left _ _) (by linarith)
  choose x hx_ge hx_le hx_deriv using fun n => hstep (ε_seq n) (hε_pos n) (hε_lt n)
  have hε_tend : Tendsto ε_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmin : min (α / 4) 0 = 0 := min_eq_right (by positivity)
    simpa [ε_seq, hmin] using (tendsto_const_nhds (x := α / 4)).min h1
  refine ⟨x, ?_, ?_⟩
  · have hlo : Tendsto (fun n => c - ε_seq n) atTop (𝓝 c) := by
      simpa using tendsto_const_nhds.sub hε_tend
    have hhi : Tendsto (fun n => c + ε_seq n ^ 2) atTop (𝓝 c) := by
      simpa using tendsto_const_nhds.add (hε_tend.pow 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi hx_ge hx_le
  · have hhi : Tendsto (fun n => 2 * ε_seq n) atTop (𝓝 0) := by
      simpa using hε_tend.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun n => norm_nonneg _) hx_deriv

/-- **Ambrosetti–Rabinowitz Mountain Pass Theorem** (explicit derivative form):
Let `E` be a real Banach space and `I : E → ℝ` a `C¹` functional satisfying the
Palais–Smale condition at `c = mountainPassLevel I e` and mountain-pass geometry
(`I 0 = 0`, `∀ ‖x‖ = r, α ≤ I x`, `‖e‖ > r`, `I e ≤ 0`).
Then `c ≥ α` is a critical value of `I`: there exists `u : E` such that
`I u = c` and `I' u = 0`. -/
theorem mountain_pass_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : E → ℝ} {I' : E → (E →L[ℝ] ℝ)}
    {e : E}
    (hI_deriv : ∀ x : E, HasFDerivAt I (I' x) x)
    (hI'_cont : Continuous I')
    (hPS : SatisfiesPSAt I I' (mountainPassLevel I e))
    (hI0 : I 0 = 0)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (h_sphere : ∀ x : E, ‖x‖ = r → α ≤ I x)
    (he_norm : r < ‖e‖) (he_le : I e ≤ 0) :
    ∃ u : E, I u = mountainPassLevel I e ∧ I' u = 0 ∧ α ≤ I u := by
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun x => (hI_deriv x).continuousAt
  obtain ⟨x, hx_I, hx_d⟩ := exists_ps_sequence hI_deriv hI'_cont hI0 hr hα h_sphere he_norm he_le
  obtain ⟨u, φ, hφ, hu⟩ := hPS x hx_I hx_d
  have hIu : I u = mountainPassLevel I e :=
    tendsto_nhds_unique ((hI_cont.tendsto u).comp hu) (hx_I.comp hφ.tendsto_atTop)
  have hI'u_norm : ‖I' u‖ = 0 :=
    tendsto_nhds_unique ((hI'_cont.norm.tendsto u).comp hu) (hx_d.comp hφ.tendsto_atTop)
  refine ⟨u, hIu, norm_eq_zero.mp hI'u_norm, ?_⟩
  rw [hIu]
  exact alpha_le_mountainPassLevel hI_cont hr h_sphere he_norm

/-- **Ambrosetti–Rabinowitz Mountain Pass Theorem** (`fderiv` form):
If `I : E → ℝ` is `C¹` on a real Banach space `E` (`∀ x, DifferentiableAt ℝ I x` and
`Continuous (fderiv ℝ I)`), satisfies the global Palais–Smale condition `SatisfiesPS`,
and has mountain-pass geometry (`I 0 = 0`, `∀ ‖x‖ = r, α ≤ I x`, `‖e‖ > r`, `I e ≤ 0`),
then `c = mountainPassLevel I e ≥ α` is a critical value: `∃ u : E, I u = c ∧ fderiv ℝ I u = 0`. -/
theorem mountain_pass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : E → ℝ}
    (hI_diff : ∀ x : E, DifferentiableAt ℝ I x)
    (hI'_cont : Continuous (fderiv ℝ I))
    (hPS : SatisfiesPS I (fderiv ℝ I))
    (hI0 : I 0 = 0)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (h_sphere : ∀ x : E, ‖x‖ = r → α ≤ I x)
    {e : E} (he_norm : r < ‖e‖) (he_le : I e ≤ 0) :
    ∃ u : E, I u = mountainPassLevel I e ∧ fderiv ℝ I u = 0 ∧ α ≤ I u := by
  have hPSAt : SatisfiesPSAt I (fderiv ℝ I) (mountainPassLevel I e) := by
    intro x hx_I hx_d
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hx_I) 1 zero_lt_one
    have hbdd : ∃ M : ℝ, ∀ n, |I (x n)| ≤ M := by
      let M₀ := max (|mountainPassLevel I e| + 1) (Finset.sup' (Finset.range (N + 1))
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun n => |I (x n)|))
      refine ⟨M₀, fun n => ?_⟩
      by_cases hn : n ≤ N
      · exact le_trans (Finset.le_sup' (fun k => |I (x k)|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
      · have h1 := hN n (le_of_not_ge hn)
        rw [Real.dist_eq, abs_lt] at h1
        have h2 : |I (x n)| ≤ |mountainPassLevel I e| + 1 := by
          rw [abs_le]
          constructor <;> linarith [le_abs_self (mountainPassLevel I e),
            neg_le_abs (mountainPassLevel I e)]
        exact le_trans h2 (le_max_left _ _)
    exact hPS x hbdd hx_d
  exact mountain_pass_hasFDerivAt (fun x => (hI_diff x).hasFDerivAt) hI'_cont hPSAt
    hI0 hr hα h_sphere he_norm he_le

end

end MountainPass

