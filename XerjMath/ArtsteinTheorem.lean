/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Artstein's Theorem and Sontag's Universal Formula

This file formalizes Artstein's theorem (1983) and Sontag's universal stabilizing feedback formula
(1989) for control-affine systems `x' = f(x) + g(x) u` on normed/Hilbert spaces:

* `ArtsteinTheorem.sontagFeedback`: Sontag's universal feedback law constructed from a control
  Lyapunov function `V`.
* `ArtsteinTheorem.sontagFeedback_stabilizing`: Strict Lyapunov decrease `DV(x)(f(x) + g(x)k(x)) < 0`
  for all `x ≠ 0`.
* `ArtsteinTheorem.sontagFeedback_continuous`: Under the small control property, Sontag's feedback
  law is continuous on the whole state space (including the origin).
* `ArtsteinTheorem.artstein_theorem`: Full equivalence between existence of a control Lyapunov
  function with the small control property and existence of a continuous stabilizing feedback law.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace ArtsteinTheorem

section Definitions

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- A `C¹` positive-definite function `V : E → ℝ` is a Control Lyapunov Function (CLF) for the
control-affine system `(f, g)` if whenever the control Lie derivative `u ↦ DV(x)(g(x) u)` vanishes
at `x ≠ 0`, the drift Lie derivative `DV(x)(f(x))` is strictly negative. -/
def IsCLF (f : E → E) (g : E → U →L[ℝ] E) (V : E → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧ V 0 = 0 ∧ (∀ x ≠ 0, 0 < V x) ∧
    ∀ x ≠ 0, (∀ u : U, fderiv ℝ V x (g x u) = 0) → fderiv ℝ V x (f x) < 0

/-- The small control property (SCP) for `V`: arbitrarily small controls suffice to achieve strict
Lyapunov decrease in a neighborhood of the origin. -/
def HasSmallControlProperty (f : E → E) (g : E → U →L[ℝ] E) (V : E → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ≠ 0, ‖x‖ < δ →
    ∃ u : U, ‖u‖ < ε ∧ fderiv ℝ V x (f x + g x u) < 0

/-- The drift Lie derivative `a(x) = DV(x)(f(x))`. -/
noncomputable def lieDerivDrift (f : E → E) (V : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ V x (f x)

/-- The Riesz representative `b(x) ∈ U` of the control Lie derivative `u ↦ DV(x)(g(x) u)`. -/
noncomputable def lieDerivControl (g : E → U →L[ℝ] E) (V : E → ℝ) (x : E) : U :=
  (InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ V x).comp (g x))

/-- **Sontag's Universal Formula** for a control-affine system with control Lyapunov function `V`:
`k(x) = -((a(x) + √(a(x)² + ‖b(x)‖⁴)) / ‖b(x)‖²) • b(x)` when `b(x) ≠ 0`, and `0` when `b(x) = 0`. -/
noncomputable def sontagFeedback (f : E → E) (g : E → U →L[ℝ] E) (V : E → ℝ) (x : E) : U :=
  let a := lieDerivDrift f V x
  let b := lieDerivControl g V x
  let β := ‖b‖ ^ 2
  if β = 0 then 0 else -((a + Real.sqrt (a ^ 2 + β ^ 2)) / β) • b

end Definitions

section Helpers

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma inner_lieDerivControl (g : E → U →L[ℝ] E) (V : E → ℝ) (x : E) (u : U) :
    ⟪lieDerivControl g V x, u⟫_ℝ = fderiv ℝ V x (g x u) := by
  dsimp [lieDerivControl]
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := U)]
  simp

omit [CompleteSpace U] in
private lemma fderiv_zero_of_isCLF {f : E → E} {g : E → U →L[ℝ] E} {V : E → ℝ}
    (hV : IsCLF f g V) : fderiv ℝ V 0 = 0 := by
  have h_min : IsLocalMin V 0 := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    · rw [hV.2.1]; exact (hV.2.2.1 x hx).le
  exact h_min.fderiv_eq_zero

private lemma continuous_lieDerivDrift {f : E → E} {V : E → ℝ}
    (hf : Continuous f) (hV : ContDiff ℝ 1 V) :
    Continuous (lieDerivDrift f V) := by
  have h_fderiv : Continuous (fderiv ℝ V) := hV.continuous_fderiv one_ne_zero
  exact h_fderiv.clm_apply hf

private lemma continuous_lieDerivControl {g : E → U →L[ℝ] E} {V : E → ℝ}
    (hg : Continuous g) (hV : ContDiff ℝ 1 V) :
    Continuous (lieDerivControl g V) := by
  have h_fderiv : Continuous (fderiv ℝ V) := hV.continuous_fderiv one_ne_zero
  have h_comp : Continuous (fun x => (fderiv ℝ V x).comp (g x)) := h_fderiv.clm_comp hg
  exact (InnerProductSpace.toDual ℝ U).symm.continuous.comp h_comp

private lemma sontag_rationalize (α β : ℝ) (hβ : 0 < β) :
    (α + Real.sqrt (α ^ 2 + β ^ 2)) / β = β / (Real.sqrt (α ^ 2 + β ^ 2) - α) := by
  have h_sq_gt : |α| < Real.sqrt (α ^ 2 + β ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg α) ?_
    linarith [sq_pos_of_pos hβ]
  have h_denom : 0 < Real.sqrt (α ^ 2 + β ^ 2) - α := by
    have := le_abs_self α
    linarith
  rw [div_eq_div_iff hβ.ne' h_denom.ne']
  have h_sqrt_sq : Real.sqrt (α ^ 2 + β ^ 2) ^ 2 = α ^ 2 + β ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

end Helpers

section MainTheorems

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- At the origin, Sontag's feedback vanishes for any CLF `V`. -/
@[simp]
theorem sontagFeedback_zero {f : E → E} {g : E → U →L[ℝ] E} {V : E → ℝ}
    (hV : IsCLF f g V) : sontagFeedback f g V 0 = 0 := by
  have hf0 : fderiv ℝ V 0 = 0 := fderiv_zero_of_isCLF hV
  have hb0 : lieDerivControl g V 0 = 0 := by
    dsimp [lieDerivControl]
    rw [hf0, ContinuousLinearMap.zero_comp, map_zero]
  simp [sontagFeedback, hb0]

/-- **Strict Lyapunov Decrease** for Sontag's universal formula: for all `x ≠ 0`,
`DV(x)(f(x) + g(x) k(x)) < 0`. -/
theorem sontagFeedback_stabilizing {f : E → E} {g : E → U →L[ℝ] E} {V : E → ℝ}
    (hV : IsCLF f g V) :
    ∀ x ≠ 0, fderiv ℝ V x (f x + g x (sontagFeedback f g V x)) < 0 := by
  intro x hx
  rw [map_add, ← inner_lieDerivControl g V x]
  dsimp [sontagFeedback]
  set a := lieDerivDrift f V x
  set b := lieDerivControl g V x
  set β := ‖b‖ ^ 2
  by_cases hβ : β = 0
  · simp only [hβ, ↓reduceIte, inner_zero_right, add_zero]
    have hb0 : b = 0 := by
      have hnorm : ‖b‖ = 0 := sq_eq_zero_iff.mp hβ
      exact norm_eq_zero.mp hnorm
    refine hV.2.2.2 x hx fun u => ?_
    rw [← inner_lieDerivControl g V x u]
    simp [b] at hb0
    rw [hb0, inner_zero_left]
  · simp only [hβ, ↓reduceIte]
    have hβ_pos : 0 < β := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hβ)
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    change a + -((a + Real.sqrt (a ^ 2 + β ^ 2)) / β) * β < 0
    rw [neg_mul, div_mul_cancel₀ _ hβ]
    have h_eq : a + -(a + Real.sqrt (a ^ 2 + β ^ 2)) = -Real.sqrt (a ^ 2 + β ^ 2) := by ring
    rw [h_eq, neg_lt_zero]
    exact Real.sqrt_pos.mpr (by positivity)

/-- **Continuity of Sontag's Universal Formula**: if `f, g` are continuous and `V` is a CLF
satisfying the small control property, then `sontagFeedback f g V` is continuous on `E`. -/
theorem sontagFeedback_continuous {f : E → E} {g : E → U →L[ℝ] E} {V : E → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hV : IsCLF f g V) (hSCP : HasSmallControlProperty f g V) :
    Continuous (sontagFeedback f g V) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    rw [sontagFeedback_zero hV]
    obtain ⟨δ₁, hδ₁, h_scp⟩ := hSCP (ε / 3) (by positivity)
    have hb_cont := continuous_lieDerivControl hg hV.1
    have hb0 : lieDerivControl g V 0 = 0 := by
      dsimp [lieDerivControl]
      rw [fderiv_zero_of_isCLF hV, ContinuousLinearMap.zero_comp, map_zero]
    have hb_at0 := Metric.continuousAt_iff.mp (hb_cont.continuousAt (x := 0)) (ε / 3) (by positivity)
    rw [hb0] at hb_at0
    obtain ⟨δ₂, hδ₂, h_b⟩ := hb_at0
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
    rw [dist_zero_right] at hx ⊢
    by_cases hx_zero : x = 0
    · simp [hx_zero, sontagFeedback_zero hV, hε]
    · have hx₁ : ‖x‖ < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
      have hx₂ : dist x 0 < δ₂ := by rw [dist_zero_right]; exact lt_of_lt_of_le hx (min_le_right _ _)
      have hbx : ‖lieDerivControl g V x‖ < ε / 3 := by simpa [dist_zero_right] using h_b hx₂
      dsimp [sontagFeedback]
      set a := lieDerivDrift f V x
      set b := lieDerivControl g V x
      set β := ‖b‖ ^ 2
      by_cases hβ : β = 0
      · simpa [hβ] using hε
      · simp only [hβ, ↓reduceIte]
        have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr (fun h => hβ (by simp [β, h]))
        have h_norm : ‖-((a + Real.sqrt (a ^ 2 + β ^ 2)) / β) • b‖ =
            |a + Real.sqrt (a ^ 2 + β ^ 2)| / ‖b‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hb_pos)]
          change |a + Real.sqrt (a ^ 2 + β ^ 2)| / ‖b‖ ^ 2 * ‖b‖ = _
          field_simp [hb_pos.ne']
        rw [h_norm]
        have h_sum_nn : 0 ≤ a + Real.sqrt (a ^ 2 + β ^ 2) := by
          have h1 : |a| ≤ Real.sqrt (a ^ 2 + β ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg β])
          linarith [neg_abs_le a]
        rw [abs_of_nonneg h_sum_nn, div_lt_iff₀ hb_pos]
        obtain ⟨u, hu_norm, hu_dec⟩ := h_scp x hx_zero hx₁
        rw [map_add, ← inner_lieDerivControl g V x] at hu_dec
        change a + ⟪b, u⟫_ℝ < 0 at hu_dec
        have h_a_lt : a < ‖b‖ * (ε / 3) := by
          have h_cs : |⟪b, u⟫_ℝ| ≤ ‖b‖ * ‖u‖ := abs_real_inner_le_norm b u
          have h1 : -⟪b, u⟫_ℝ ≤ ‖b‖ * ‖u‖ := (neg_le_abs _).trans h_cs
          have h2 : ‖b‖ * ‖u‖ < ‖b‖ * (ε / 3) := mul_lt_mul_of_pos_left hu_norm hb_pos
          linarith
        have h_sqrt_le : Real.sqrt (a ^ 2 + β ^ 2) ≤ |a| + β := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ |a| + β)]
          refine Real.sqrt_le_sqrt ?_
          rw [add_sq, sq_abs]
          have : 0 ≤ 2 * |a| * β := by positivity
          linarith
        rcases le_or_gt a 0 with ha_le | ha_pos
        · have h_num : a + Real.sqrt (a ^ 2 + β ^ 2) ≤ β := by
            rw [abs_of_nonpos ha_le] at h_sqrt_le
            linarith
          have h_beta_lt : β < ε * ‖b‖ := by
            change ‖b‖ ^ 2 < ε * ‖b‖
            rw [sq]
            exact mul_lt_mul_of_pos_right (by linarith) hb_pos
          linarith
        · have h_num : a + Real.sqrt (a ^ 2 + β ^ 2) ≤ 2 * a + β := by
            rw [abs_of_pos ha_pos] at h_sqrt_le
            linarith
          have h_2a : 2 * a < 2 * (‖b‖ * (ε / 3)) := by linarith
          have h_b2 : β < ‖b‖ * (ε / 3) := by
            change ‖b‖ ^ 2 < ‖b‖ * (ε / 3)
            rw [sq]
            exact mul_lt_mul_of_pos_left hbx hb_pos
          linarith
  · have ha_cont := continuous_lieDerivDrift hf hV.1
    have hb_cont := continuous_lieDerivControl hg hV.1
    let φ : E → ℝ := fun x =>
      let a := lieDerivDrift f V x
      let b := lieDerivControl g V x
      let β := ‖b‖ ^ 2
      (-β) / (Real.sqrt (a ^ 2 + β ^ 2) - a)
    have h_eq_on : {x : E | x ≠ 0} ∈ 𝓝 x₀ := isOpen_ne.mem_nhds hx₀
    have h_agree : ∀ᶠ x in 𝓝 x₀, sontagFeedback f g V x = φ x • lieDerivControl g V x := by
      filter_upwards [h_eq_on] with x hx
      dsimp [sontagFeedback, φ]
      set a := lieDerivDrift f V x
      set b := lieDerivControl g V x
      set β := ‖b‖ ^ 2
      by_cases hβ : β = 0
      · simp only [hβ, ↓reduceIte]
        have hb0 : b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hβ)
        simp [hb0]
      · simp only [hβ, ↓reduceIte]
        have hβ_pos : 0 < β := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hβ)
        rw [sontag_rationalize a β hβ_pos, neg_div]
    have hφ_cont : ContinuousAt φ x₀ := by
      have h_denom_ne : Real.sqrt (lieDerivDrift f V x₀ ^ 2 + (‖lieDerivControl g V x₀‖ ^ 2) ^ 2) -
          lieDerivDrift f V x₀ ≠ 0 := by
        set a₀ := lieDerivDrift f V x₀
        set b₀ := lieDerivControl g V x₀
        set β₀ := ‖b₀‖ ^ 2
        by_cases hβ₀ : β₀ = 0
        · have hb₀ : b₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hβ₀)
          have ha₀_neg : a₀ < 0 := by
            refine hV.2.2.2 x₀ hx₀ fun u => ?_
            rw [← inner_lieDerivControl g V x₀ u]
            change ⟪b₀, u⟫_ℝ = 0
            rw [hb₀, inner_zero_left]
          rw [hβ₀, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg ha₀_neg]
          linarith
        · have hβ₀_pos : 0 < β₀ := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hβ₀)
          have h_sq_gt : |a₀| < Real.sqrt (a₀ ^ 2 + β₀ ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hβ₀_pos])
          have := le_abs_self a₀
          linarith
      have h_num : ContinuousAt (fun x => -(‖lieDerivControl g V x‖ ^ 2)) x₀ :=
        ((hb_cont.norm.pow 2).neg).continuousAt
      have h_den : ContinuousAt (fun x =>
          Real.sqrt (lieDerivDrift f V x ^ 2 + (‖lieDerivControl g V x‖ ^ 2) ^ 2) -
            lieDerivDrift f V x) x₀ := by
        refine ContinuousAt.sub ?_ ha_cont.continuousAt
        exact (((ha_cont.pow 2).add ((hb_cont.norm.pow 2).pow 2)).sqrt).continuousAt
      exact h_num.div h_den h_denom_ne
    exact (hφ_cont.smul hb_cont.continuousAt).congr (EventuallyEq.symm h_agree)

/-- **Artstein's Theorem**: For a control-affine system `x' = f(x) + g(x) u` with continuous
`f, g` and a `C¹` positive-definite function `V : E → ℝ`, `V` is a Control Lyapunov Function
satisfying the small control property if and only if there exists a continuous feedback law
`k : E → U` with `k 0 = 0` such that `V` is a strict Lyapunov function for the closed-loop
system `x' = f(x) + g(x) k(x)`. -/
theorem artstein_theorem {f : E → E} {g : E → U →L[ℝ] E} {V : E → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hV_smooth : ContDiff ℝ 1 V) (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x) :
    (IsCLF f g V ∧ HasSmallControlProperty f g V) ↔
      ∃ k : E → U, Continuous k ∧ k 0 = 0 ∧
        ∀ x ≠ 0, fderiv ℝ V x (f x + g x (k x)) < 0 := by
  constructor
  · rintro ⟨hCLF, hSCP⟩
    exact ⟨sontagFeedback f g V, sontagFeedback_continuous hf hg hCLF hSCP,
      sontagFeedback_zero hCLF, sontagFeedback_stabilizing hCLF⟩
  · rintro ⟨k, hk_cont, hk0, hk_stab⟩
    refine ⟨⟨hV_smooth, hV0, hV_pos, fun x hx h_orth => ?_⟩, ?_⟩
    · have h1 := hk_stab x hx
      rw [map_add, h_orth (k x), add_zero] at h1
      exact h1
    · intro ε hε
      have hk_at0 := Metric.continuousAt_iff.mp (hk_cont.continuousAt (x := 0)) ε hε
      rw [hk0] at hk_at0
      obtain ⟨δ, hδ, h_ball⟩ := hk_at0
      refine ⟨δ, hδ, fun x hx h_x => ⟨k x, ?_, hk_stab x hx⟩⟩
      simpa [dist_zero_right] using h_ball (by simpa [dist_zero_right] using h_x)

end MainTheorems

end ArtsteinTheorem
