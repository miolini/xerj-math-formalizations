module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace SixCircles

/-- Cotangent of a real angle. -/
noncomputable def cot (θ : ℝ) : ℝ := Real.cos θ / Real.sin θ

/-- For positive triangle half-angles `α, β, γ > 0` with `α + β + γ = π / 2`,
the cotangent identity `cot α + cot β + cot γ = cot α * cot β * cot γ` holds. -/
theorem cot_sum_eq_mul {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hsum : α + β + γ = Real.pi / 2) :
    cot α + cot β + cot γ = cot α * cot β * cot γ := by
  have hα_lt : α < Real.pi / 2 := by linarith
  have hβ_lt : β < Real.pi / 2 := by linarith
  have hγ_lt : γ < Real.pi / 2 := by linarith
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith [Real.pi_pos])
  have hcos_eq : Real.cos (α + β) = Real.sin γ := by
    have h1 : α + β = Real.pi / 2 - γ := by linarith
    rw [h1, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin (α + β) = Real.cos γ := by
    have h1 : α + β = Real.pi / 2 - γ := by linarith
    rw [h1, Real.sin_pi_div_two_sub]
  rw [Real.cos_add] at hcos_eq
  rw [Real.sin_add] at hsin_eq
  simp only [cot]
  field_simp [hsα.ne', hsβ.ne', hsγ.ne']
  linear_combination -Real.cos γ * hcos_eq + Real.sin γ * hsin_eq

/-- Tangency equation for two externally tangent circles of radii `r₁, r₂` inscribed
in adjacent corners of a triangle with half-angles `α, β` and inradius `R_in`:
`r₁ cot α + 2 √(r₁ r₂) + r₂ cot β = R_in (cot α + cot β)`. -/
def TangencyEq (R_in α β r₁ r₂ : ℝ) : Prop :=
  r₁ * cot α + 2 * Real.sqrt (r₁ * r₂) + r₂ * cot β = R_in * (cot α + cot β)

private lemma cot_pos_of_mem_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi / 2) :
    0 < cot θ :=
  div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

/-- Phase-shift angle `δ` associated with two cotangents `p = cot α`, `q = cot β`, `s = cot γ`,
satisfying `cos δ = 1 / √(p q)` and `sin δ = √((p + q) / (p q s))`. -/
noncomputable def phaseAngle (p q : ℝ) : ℝ :=
  Real.arccos (1 / Real.sqrt (p * q))

private lemma phaseAngle_props {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hid : p + q + s = p * q * s) :
    0 < phaseAngle p q ∧ phaseAngle p q < Real.pi / 2 ∧
      Real.cos (phaseAngle p q) = 1 / Real.sqrt (p * q) ∧
      Real.sin (phaseAngle p q) = Real.sqrt ((p + q) / (p * q * s)) := by
  have hpq_gt1 : 1 < p * q := by
    by_contra hle
    push Not at hle
    have h1 : p * q * s ≤ s := by nlinarith
    linarith
  have hsqrt_gt1 : 1 < Real.sqrt (p * q) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hpq_gt1
  have hcos_pos : 0 < 1 / Real.sqrt (p * q) := div_pos one_pos (by linarith)
  have hcos_lt1 : 1 / Real.sqrt (p * q) < 1 := (div_lt_one (by linarith)).mpr hsqrt_gt1
  have hcos : Real.cos (phaseAngle p q) = 1 / Real.sqrt (p * q) :=
    Real.cos_arccos (by linarith) hcos_lt1.le
  have hpos : 0 < phaseAngle p q :=
    Real.arccos_pos.mpr hcos_lt1
  have hlt : phaseAngle p q < Real.pi / 2 :=
    Real.arccos_lt_pi_div_two.mpr hcos_pos
  have hsin_sq : Real.sin (phaseAngle p q) ^ 2 = (p + q) / (p * q * s) := by
    have h1 := Real.sin_sq_add_cos_sq (phaseAngle p q)
    rw [hcos, div_pow, one_pow, Real.sq_sqrt (mul_pos hp hq).le] at h1
    have hpqs_ne : p * q * s ≠ 0 := (mul_pos (mul_pos hp hq) hs).ne'
    have hpq_ne : p * q ≠ 0 := (mul_pos hp hq).ne'
    have h2 : (p + q) / (p * q * s) = 1 - 1 / (p * q) := by
      field_simp [hpqs_ne, hpq_ne]
      linarith
    linarith
  have hsin : Real.sin (phaseAngle p q) = Real.sqrt ((p + q) / (p * q * s)) := by
    rw [← hsin_sq, Real.sqrt_sq]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])).le
  exact ⟨hpos, hlt, hcos, hsin⟩

/-- Key step lemma: if `u = √(q s) sin θ` and `v = √(s p) sin(δ - θ)` with `δ = phaseAngle p q`,
then `p u² + 2 u v + q v² = p + q`. -/
theorem tangency_step_algebra {p q s θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hid : p + q + s = p * q * s) :
    let u := Real.sqrt (q * s) * Real.sin θ
    let v := Real.sqrt (s * p) * Real.sin (phaseAngle p q - θ)
    p * u ^ 2 + 2 * u * v + q * v ^ 2 = p + q := by
  intro u v
  obtain ⟨_, _, hcosδ, hsinδ⟩ := phaseAngle_props hp hq hs hid
  have hsin_sub : Real.sin (phaseAngle p q - θ) =
      Real.sqrt ((p + q) / (p * q * s)) * Real.cos θ -
        (1 / Real.sqrt (p * q)) * Real.sin θ := by
    rw [Real.sin_sub, hsinδ, hcosδ]
  have hsp_pos : 0 < s * p := mul_pos hs hp
  have hqs_pos : 0 < q * s := mul_pos hq hs
  have hpq_pos : 0 < p * q := mul_pos hp hq
  have hv_eq : v = (Real.sqrt (q * (p + q)) * Real.cos θ - Real.sqrt (q * s) * Real.sin θ) / q := by
    dsimp only [v]
    rw [hsin_sub, mul_sub]
    have hterm1 : Real.sqrt (s * p) * (Real.sqrt ((p + q) / (p * q * s)) * Real.cos θ) =
        Real.sqrt (q * (p + q)) * Real.cos θ / q := by
      have hsq : Real.sqrt (s * p) * Real.sqrt ((p + q) / (p * q * s)) =
          Real.sqrt (q * (p + q)) / q := by
        rw [← Real.sqrt_mul hsp_pos.le]
        have heq : s * p * ((p + q) / (p * q * s)) = q * (p + q) / q ^ 2 := by
          field_simp [hp.ne', hq.ne', hs.ne']
        rw [heq, Real.sqrt_div (mul_pos hq (add_pos hp hq)).le, Real.sqrt_sq hq.le]
      rw [← mul_assoc, hsq, div_mul_eq_mul_div]
    have hterm2 : Real.sqrt (s * p) * (1 / Real.sqrt (p * q) * Real.sin θ) =
        Real.sqrt (q * s) * Real.sin θ / q := by
      have hsq : Real.sqrt (s * p) * (1 / Real.sqrt (p * q)) = Real.sqrt (q * s) / q := by
        rw [mul_one_div, ← Real.sqrt_div hsp_pos.le]
        have heq : s * p / (p * q) = q * s / q ^ 2 := by
          field_simp [hp.ne', hq.ne', hs.ne']
        rw [heq, Real.sqrt_div hqs_pos.le, Real.sqrt_sq hq.le]
      rw [← mul_assoc, hsq, div_mul_eq_mul_div]
    rw [hterm1, hterm2, sub_div]
  have hquad : q * v ^ 2 + 2 * u * v + (p * u ^ 2 - (p + q)) = 0 := by
    rw [hv_eq]
    dsimp only [u]
    have h1 : Real.sqrt (q * (p + q)) ^ 2 = q * (p + q) :=
      Real.sq_sqrt (mul_pos hq (add_pos hp hq)).le
    have h2 : Real.sqrt (q * s) ^ 2 = q * s := Real.sq_sqrt hqs_pos.le
    have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    field_simp [hq.ne']
    have hnum : (Real.sqrt (q * (p + q)) * Real.cos θ - Real.sqrt (q * s) * Real.sin θ) *
        (Real.sqrt (q * (p + q)) * Real.cos θ - Real.sqrt (q * s) * Real.sin θ +
          2 * (Real.sqrt (q * s) * Real.sin θ)) =
        Real.sqrt (q * (p + q)) ^ 2 * Real.cos θ ^ 2 -
          Real.sqrt (q * s) ^ 2 * Real.sin θ ^ 2 := by ring
    rw [h1, h2] at hnum
    have hnum' : (Real.sqrt (q * (p + q)) * Real.cos θ - Real.sqrt (q * s) * Real.sin θ) *
        (Real.sqrt (q * (p + q)) * Real.cos θ - Real.sqrt (q * s) * Real.sin θ +
          2 * (Real.sqrt (q * s) * Real.sin θ)) +
        q * (p * (Real.sqrt (q * s) * Real.sin θ) ^ 2 - (p + q)) =
        q * (p + q) * Real.cos θ ^ 2 - q * s * Real.sin θ ^ 2 +
          q * (p * (q * s * Real.sin θ ^ 2) - (p + q)) := by
      have hp_sq : (Real.sqrt (q * s) * Real.sin θ) ^ 2 = q * s * Real.sin θ ^ 2 := by
        rw [mul_pow, h2]
      linear_combination hnum + (q * p) * hp_sq
    linear_combination hnum' + (q * (p + q)) * hcs - (q * Real.sin θ ^ 2) * hid
  linarith

/-- **Six circles theorem** (Evelyn-Money-Coutts-Tyrrell, 1974):
Given a triangle with half-angles `α, β, γ > 0` (`α + β + γ = π / 2`), inradius `R_in > 0`,
and an initial angle `θ₁` such that all six chain angles `θ₁, ..., θ₆` lie in `(0, π / 2)`,
the six circles satisfy the pairwise external tangency equations around the triangle and
close up after six steps: `r₇ = r₁` (strict 6-periodicity). -/
theorem six_circles_theorem {α β γ R_in θ₁ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hsum : α + β + γ = Real.pi / 2) (hR : 0 < R_in)
    (hθ₁ : 0 < θ₁ ∧ θ₁ < Real.pi / 2)
    (hθ₂ : 0 < phaseAngle (cot α) (cot β) - θ₁ ∧ phaseAngle (cot α) (cot β) - θ₁ < Real.pi / 2)
    (hθ₃ : 0 < phaseAngle (cot β) (cot γ) - (phaseAngle (cot α) (cot β) - θ₁) ∧
      phaseAngle (cot β) (cot γ) - (phaseAngle (cot α) (cot β) - θ₁) < Real.pi / 2)
    (hθ₄ : 0 < phaseAngle (cot γ) (cot α) -
        (phaseAngle (cot β) (cot γ) - (phaseAngle (cot α) (cot β) - θ₁)) ∧
      phaseAngle (cot γ) (cot α) -
        (phaseAngle (cot β) (cot γ) - (phaseAngle (cot α) (cot β) - θ₁)) < Real.pi / 2)
    (hθ₅ : 0 < phaseAngle (cot α) (cot β) - (phaseAngle (cot γ) (cot α) -
        (phaseAngle (cot β) (cot γ) - (phaseAngle (cot α) (cot β) - θ₁))) ∧
      phaseAngle (cot α) (cot β) - (phaseAngle (cot γ) (cot α) -
        (phaseAngle (cot β) (cot γ) - (phaseAngle (cot α) (cot β) - θ₁))) < Real.pi / 2)
    (hθ₆ : 0 < phaseAngle (cot β) (cot γ) - (phaseAngle (cot α) (cot β) -
        (phaseAngle (cot γ) (cot α) -
          (phaseAngle (cot β) (cot γ) - (phaseAngle (cot α) (cot β) - θ₁)))) ∧
      phaseAngle (cot β) (cot γ) - (phaseAngle (cot α) (cot β) -
        (phaseAngle (cot γ) (cot α) -
          (phaseAngle (cot β) (cot γ) - (phaseAngle (cot α) (cot β) - θ₁)))) < Real.pi / 2) :
    let p := cot α
    let q := cot β
    let s := cot γ
    let δ₃ := phaseAngle p q
    let δ₁ := phaseAngle q s
    let δ₂ := phaseAngle s p
    let θ₂ := δ₃ - θ₁
    let θ₃ := δ₁ - θ₂
    let θ₄ := δ₂ - θ₃
    let θ₅ := δ₃ - θ₄
    let θ₆ := δ₁ - θ₅
    let θ₇ := δ₂ - θ₆
    let r₁ := R_in * (q * s * Real.sin θ₁ ^ 2)
    let r₂ := R_in * (s * p * Real.sin θ₂ ^ 2)
    let r₃ := R_in * (p * q * Real.sin θ₃ ^ 2)
    let r₄ := R_in * (q * s * Real.sin θ₄ ^ 2)
    let r₅ := R_in * (s * p * Real.sin θ₅ ^ 2)
    let r₆ := R_in * (p * q * Real.sin θ₆ ^ 2)
    let r₇ := R_in * (q * s * Real.sin θ₇ ^ 2)
    TangencyEq R_in α β r₁ r₂ ∧
      TangencyEq R_in β γ r₂ r₃ ∧
      TangencyEq R_in γ α r₃ r₄ ∧
      TangencyEq R_in α β r₄ r₅ ∧
      TangencyEq R_in β γ r₅ r₆ ∧
      TangencyEq R_in γ α r₆ r₇ ∧
      r₇ = r₁ := by
  intro p q s δ₃ δ₁ δ₂ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ r₁ r₂ r₃ r₄ r₅ r₆ r₇
  have hp : 0 < p := cot_pos_of_mem_Ioo hα (by linarith)
  have hq : 0 < q := cot_pos_of_mem_Ioo hβ (by linarith)
  have hs : 0 < s := cot_pos_of_mem_Ioo hγ (by linarith)
  have hid₁ : p + q + s = p * q * s := cot_sum_eq_mul hα hβ hγ hsum
  have hid₂ : q + s + p = q * s * p := by linarith
  have hid₃ : s + p + q = s * p * q := by linarith
  have hθ₇_eq : θ₇ = θ₁ := by
    dsimp only [θ₇, θ₆, θ₅, θ₄, θ₃, θ₂]
    ring
  have hstep : ∀ {a₁ a₂ a₃ φ₁ : ℝ}, 0 < a₁ → 0 < a₂ → 0 < a₃ →
      a₁ + a₂ + a₃ = a₁ * a₂ * a₃ →
      0 < φ₁ → φ₁ < Real.pi / 2 →
      0 < phaseAngle a₁ a₂ - φ₁ → phaseAngle a₁ a₂ - φ₁ < Real.pi / 2 →
      R_in * (a₂ * a₃ * Real.sin φ₁ ^ 2) * a₁ +
        2 * Real.sqrt ((R_in * (a₂ * a₃ * Real.sin φ₁ ^ 2)) *
          (R_in * (a₃ * a₁ * Real.sin (phaseAngle a₁ a₂ - φ₁) ^ 2))) +
        R_in * (a₃ * a₁ * Real.sin (phaseAngle a₁ a₂ - φ₁) ^ 2) * a₂ =
        R_in * (a₁ + a₂) := by
    intro a₁ a₂ a₃ φ₁ ha₁ ha₂ ha₃ haid hφ₁0 hφ₁pi hφ₂0 hφ₂pi
    set u := Real.sqrt (a₂ * a₃) * Real.sin φ₁
    set v := Real.sqrt (a₃ * a₁) * Real.sin (phaseAngle a₁ a₂ - φ₁)
    have hu_nn : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _)
      (Real.sin_pos_of_pos_of_lt_pi hφ₁0 (by linarith [Real.pi_pos])).le
    have hv_nn : 0 ≤ v := mul_nonneg (Real.sqrt_nonneg _)
      (Real.sin_pos_of_pos_of_lt_pi hφ₂0 (by linarith [Real.pi_pos])).le
    have hu2 : a₂ * a₃ * Real.sin φ₁ ^ 2 = u ^ 2 := by
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt (mul_pos ha₂ ha₃).le]
    have hv2 : a₃ * a₁ * Real.sin (phaseAngle a₁ a₂ - φ₁) ^ 2 = v ^ 2 := by
      dsimp only [v]
      rw [mul_pow, Real.sq_sqrt (mul_pos ha₃ ha₁).le]
    have hsqrt : Real.sqrt ((R_in * u ^ 2) * (R_in * v ^ 2)) = R_in * (u * v) := by
      have heq : (R_in * u ^ 2) * (R_in * v ^ 2) = (R_in * (u * v)) ^ 2 := by ring
      rw [heq, Real.sqrt_sq (mul_nonneg hR.le (mul_nonneg hu_nn hv_nn))]
    rw [hu2, hv2, hsqrt]
    have halg := tangency_step_algebra ha₁ ha₂ ha₃ haid (θ := φ₁)
    nlinarith [halg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hstep hp hq hs hid₁ hθ₁.1 hθ₁.2 hθ₂.1 hθ₂.2
  · exact hstep hq hs hp hid₂ hθ₂.1 hθ₂.2 hθ₃.1 hθ₃.2
  · exact hstep hs hp hq hid₃ hθ₃.1 hθ₃.2 hθ₄.1 hθ₄.2
  · exact hstep hp hq hs hid₁ hθ₄.1 hθ₄.2 hθ₅.1 hθ₅.2
  · exact hstep hq hs hp hid₂ hθ₅.1 hθ₅.2 hθ₆.1 hθ₆.2
  · have hθ₇0 : 0 < θ₇ := by rw [hθ₇_eq]; exact hθ₁.1
    have hθ₇pi : θ₇ < Real.pi / 2 := by rw [hθ₇_eq]; exact hθ₁.2
    exact hstep hs hp hq hid₃ hθ₆.1 hθ₆.2 hθ₇0 hθ₇pi
  · simp only [r₇, r₁, hθ₇_eq]

end SixCircles
