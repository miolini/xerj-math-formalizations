module

public import XerjMath.SchneiderLang
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The Gelfond-Schneider Theorem

This file formalizes the Gelfond-Schneider theorem (`Q976033`), Hilbert's seventh problem,
as a direct application of the Schneider-Lang theorem (`SchneiderLang.schneider_lang`).

## Main statements

* `GelfondSchneider.gelfond_schneider_exp`: if `α` and `β` are algebraic over `ℚ`, `β ∉ ℚ`,
  and `exp(log_α) = α` with `log_α ≠ 0`, then `exp(β * log_α)` is transcendental over `ℚ`.
* `GelfondSchneider.gelfond_schneider`: if `α, β ∈ ℂ` are algebraic over `ℚ` with
  `α ≠ 0`, `α ≠ 1`, and `β ∉ ℚ`, then `α ^ β` is transcendental over `ℚ`.
* `GelfondSchneider.gelfond_schneider_log_ratio`: if `exp(l₁)` and `exp(l₂)` are algebraic
  over `ℚ` with `l₁ ≠ 0` and `l₂ / l₁ ∉ ℚ`, then `l₂ / l₁` is transcendental over `ℚ`.
-/

@[expose] public section

open Complex

namespace GelfondSchneider

/-- Any finite linear combination of distinct complex exponentials `z ↦ exp(c * z)` that
vanishes identically on `ℂ` has all coefficients equal to zero. -/
private lemma linearIndependent_exp_mul :
    ∀ (n : ℕ) (s : Finset ℂ), s.card ≤ n →
      ∀ (coeff : ℂ → ℂ),
        (∀ z : ℂ, ∑ c ∈ s, coeff c * Complex.exp (c * z) = 0) →
        ∀ c ∈ s, coeff c = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs coeff _ c hc
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst hs0
    simp at hc
  | succ n ih =>
    intro s hs coeff h_zero
    by_cases h_empty : s = ∅
    · subst h_empty
      intro c hc
      simp at hc
    · obtain ⟨c₀, hc₀⟩ := Finset.ne_empty_iff_nonempty.mp h_empty
      let s' : Finset ℂ := s.erase c₀
      have hs'_card : s'.card ≤ n := by
        have h : (s.erase c₀).card < s.card := Finset.card_erase_lt_of_mem hc₀
        change (s.erase c₀).card ≤ n
        omega
      have h_shifted : ∀ z : ℂ,
          coeff c₀ + ∑ c ∈ s', coeff c * Complex.exp ((c - c₀) * z) = 0 := by
        intro z
        have hz := h_zero z
        rw [← Finset.add_sum_erase s _ hc₀] at hz
        have hmul := congr_arg (· * Complex.exp (-c₀ * z)) hz
        simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
        have h0 : coeff c₀ * Complex.exp (c₀ * z) * Complex.exp (-c₀ * z) = coeff c₀ := by
          rw [mul_assoc, ← Complex.exp_add]
          have hexp : c₀ * z + -c₀ * z = 0 := by ring
          rw [hexp, Complex.exp_zero, mul_one]
        rw [h0] at hmul
        have hsum : ∑ c ∈ s', coeff c * Complex.exp (c * z) * Complex.exp (-c₀ * z) =
            ∑ c ∈ s', coeff c * Complex.exp ((c - c₀) * z) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          ring
        rwa [hsum] at hmul
      have h_deriv : ∀ z : ℂ,
          ∑ c ∈ s', (coeff c * (c - c₀)) * Complex.exp ((c - c₀) * z) = 0 := by
        intro z
        let G : ℂ → ℂ := fun w => coeff c₀ + ∑ c ∈ s', coeff c * Complex.exp ((c - c₀) * w)
        have hG_zero : G = 0 := funext h_shifted
        have h_term : ∀ c ∈ s',
            HasDerivAt (fun w : ℂ => coeff c * Complex.exp ((c - c₀) * w))
              ((coeff c * (c - c₀)) * Complex.exp ((c - c₀) * z)) z := by
          intro c _
          have h_lin : HasDerivAt (fun w : ℂ => (c - c₀) * w) (c - c₀) z := by
            simpa using (hasDerivAt_id z).const_mul (c - c₀)
          have h_exp : HasDerivAt (fun w : ℂ => Complex.exp ((c - c₀) * w))
              (Complex.exp ((c - c₀) * z) * (c - c₀)) z :=
            (Complex.hasDerivAt_exp ((c - c₀) * z)).comp z h_lin
          exact (h_exp.const_mul (coeff c)).congr_deriv (by ring)
        have h_sum_deriv :
            HasDerivAt (fun w : ℂ => ∑ c ∈ s', coeff c * Complex.exp ((c - c₀) * w))
              (∑ c ∈ s', (coeff c * (c - c₀)) * Complex.exp ((c - c₀) * z)) z :=
          HasDerivAt.fun_sum h_term
        have hG_deriv : HasDerivAt G
            (∑ c ∈ s', (coeff c * (c - c₀)) * Complex.exp ((c - c₀) * z)) z := by
          simpa [G] using h_sum_deriv.const_add (coeff c₀)
        have hG_deriv0 : deriv G z = 0 := by rw [hG_zero]; simp
        rw [hG_deriv.deriv] at hG_deriv0
        exact hG_deriv0
      let s'' : Finset ℂ := s'.image (· - c₀)
      have hs''_card : s''.card ≤ n := Finset.card_image_le.trans hs'_card
      have h_zero'' : ∀ z : ℂ,
          ∑ c' ∈ s'', (coeff (c' + c₀) * c') * Complex.exp (c' * z) = 0 := by
        intro z
        rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
        refine (Finset.sum_congr rfl fun c _ => ?_).trans (h_deriv z)
        rw [sub_add_cancel]
      have ih_res := ih s'' hs''_card (fun c' => coeff (c' + c₀) * c') h_zero''
      have hs'_zero : ∀ c ∈ s', coeff c = 0 := by
        intro c hc
        have hc_mem : c - c₀ ∈ s'' := Finset.mem_image_of_mem _ hc
        have hmul0 := ih_res (c - c₀) hc_mem
        rw [sub_add_cancel] at hmul0
        have hc_ne : c ≠ c₀ := Finset.ne_of_mem_erase hc
        exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hc_ne)
      intro c hc
      by_cases hcc₀ : c = c₀
      · subst hcc₀
        have h0 := h_zero 0
        rw [← Finset.add_sum_erase s _ hc₀] at h0
        have hsum0 : ∑ x ∈ s.erase c, coeff x * Complex.exp (x * 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hx0 : coeff x = 0 := hs'_zero x hx
            simp [hx0]
        rw [hsum0, add_zero, mul_zero, Complex.exp_zero, mul_one] at h0
        exact h0
      · exact hs'_zero c (Finset.mem_erase.mpr ⟨hcc₀, hc⟩)

/-- For irrational `β : ℂ`, the entire functions `z ↦ exp z` and `z ↦ exp (β * z)` are
algebraically independent over `ℂ`. -/
private lemma algebraicIndependent_exp_exp_mul {β : ℂ} (hβ : ¬ ∃ q : ℚ, (q : ℂ) = β) :
    AlgebraicIndependent ℂ
      (fun i : Fin 2 => if i = 0 then fun z : ℂ => Complex.exp z else fun z : ℂ => Complex.exp (β * z)) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  let f : Fin 2 → ℂ → ℂ :=
    fun i => if i = 0 then fun z : ℂ => Complex.exp z else fun z : ℂ => Complex.exp (β * z)
  let φ : (Fin 2 →₀ ℕ) → ℂ := fun d => (d 0 : ℂ) + (d 1 : ℂ) * β
  have hφ_inj : Function.Injective φ := by
    intro d₁ d₂ h_eq
    by_cases h1 : d₁ 1 = d₂ 1
    · have h0 : (d₁ 0 : ℂ) = (d₂ 0 : ℂ) := by
        have h' : (d₁ 0 : ℂ) + (d₁ 1 : ℂ) * β = (d₂ 0 : ℂ) + (d₂ 1 : ℂ) * β := h_eq
        rw [h1] at h'
        exact add_right_cancel h'
      have h0' : d₁ 0 = d₂ 0 := Nat.cast_injective h0
      ext i
      fin_cases i <;> assumption
    · exfalso
      have h_sub_ne : (d₁ 1 : ℂ) - (d₂ 1 : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne h1)
      have h_mul : ((d₁ 1 : ℂ) - (d₂ 1 : ℂ)) * β = (d₂ 0 : ℂ) - (d₁ 0 : ℂ) := by
        have h' : (d₁ 0 : ℂ) + (d₁ 1 : ℂ) * β = (d₂ 0 : ℂ) + (d₂ 1 : ℂ) * β := h_eq
        linear_combination h'
      have hβ_eq : β = ((d₂ 0 : ℂ) - (d₁ 0 : ℂ)) / ((d₁ 1 : ℂ) - (d₂ 1 : ℂ)) :=
        eq_div_of_mul_eq h_sub_ne (by linear_combination h_mul)
      refine hβ ⟨((d₂ 0 : ℚ) - (d₁ 0 : ℚ)) / ((d₁ 1 : ℚ) - (d₂ 1 : ℚ)), ?_⟩
      push_cast
      exact hβ_eq.symm
  let s : Finset ℂ := P.support.image φ
  let coeff : ℂ → ℂ := fun c => ∑ d ∈ P.support, if φ d = c then P.coeff d else 0
  have h_eval_zero : ∀ z : ℂ, ∑ c ∈ s, coeff c * Complex.exp (c * z) = 0 := by
    intro z
    have hz : (MvPolynomial.aeval f P) z = 0 := congr_fun hP z
    have h_aeval_eval : (MvPolynomial.aeval f P) z = MvPolynomial.eval (fun i => f i z) P := by
      let ev : (ℂ → ℂ) →+* ℂ := Pi.evalRingHom (fun _ : ℂ => ℂ) z
      have h_hom : ev.comp (algebraMap ℂ (ℂ → ℂ)) = RingHom.id ℂ := by
        ext x; rfl
      change ev (MvPolynomial.eval₂ (algebraMap ℂ (ℂ → ℂ)) f P) = _
      rw [MvPolynomial.hom_eval₂, h_hom]
      rfl
    rw [h_aeval_eval, MvPolynomial.eval_eq'] at hz
    have h_lhs : ∑ c ∈ s, coeff c * Complex.exp (c * z) =
        ∑ d ∈ P.support, P.coeff d * ∏ i : Fin 2, f i z ^ d i := by
      rw [Finset.sum_image (fun a _ b _ hab => hφ_inj hab)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hcoeff : coeff (φ d) = P.coeff d := by
        simp only [coeff]
        rw [Finset.sum_eq_single d]
        · simp
        · intro d' _ hd'
          simp [hφ_inj.ne hd']
        · intro hd_not
          exact False.elim (hd_not hd)
      rw [hcoeff]
      congr 1
      rw [Fin.prod_univ_two]
      simp only [f, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1
      simp only [φ]
      ring
    rw [h_lhs]
    exact hz
  have h_coeff_zero := linearIndependent_exp_mul s.card s le_rfl coeff h_eval_zero
  ext d
  by_cases hd : d ∈ P.support
  · have hmem : φ d ∈ s := Finset.mem_image_of_mem _ hd
    have hc0 := h_coeff_zero (φ d) hmem
    have hcoeff : coeff (φ d) = P.coeff d := by
      simp only [coeff]
      rw [Finset.sum_eq_single d]
      · simp
      · intro d' _ hd'
        simp [hφ_inj.ne hd']
      · intro hd_not
        exact False.elim (hd_not hd)
    rw [hcoeff] at hc0
    simpa using hc0
  · exact MvPolynomial.notMem_support_iff.mp hd

/-- **Gelfond-Schneider theorem (exponential form)**: if `α` and `β` are algebraic over `ℚ`
with `β ∉ ℚ`, and `log_α ≠ 0` satisfies `exp(log_α) = α`, then `exp(β * log_α)` is
transcendental over `ℚ`. -/
theorem gelfond_schneider_exp {α β log_α : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hβ_irr : ¬ ∃ q : ℚ, (q : ℂ) = β)
    (h_exp : Complex.exp log_α = α) (h_log_ne : log_α ≠ 0) :
    Transcendental ℚ (Complex.exp (β * log_α)) := by
  classical
  intro hγ
  let γ : ℂ := Complex.exp (β * log_α)
  change IsAlgebraic ℚ γ at hγ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ)
  have h_int : ∀ x ∈ ({α, β, γ} : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hα.isIntegral
    · exact hβ.isIntegral
    · exact hγ.isIntegral
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin h_int
  have : NumberField K := {}
  let σ : K →+* ℂ := K.val
  let αK : K := ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let βK : K := ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let γK : K := ⟨γ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let Q : Fin 2 → MvPolynomial (Fin 2) K :=
    fun i => if i = 0 then MvPolynomial.X 0 else MvPolynomial.C βK * MvPolynomial.X 1
  let f : Fin 2 → ℂ → ℂ :=
    fun i => if i = 0 then fun z : ℂ => Complex.exp z else fun z : ℂ => Complex.exp (β * z)
  have hf : ∀ i : Fin 2, Differentiable ℂ (f i) := by
    intro i
    fin_cases i
    · simp [f]
    · change Differentiable ℂ (fun z : ℂ => Complex.exp (β * z))
      exact Complex.differentiable_exp.comp (differentiable_id.const_mul β)
  have hODE : ∀ i : Fin 2, ∀ z : ℂ,
      deriv (f i) z = MvPolynomial.eval₂ σ (fun j => f j z) (Q i) := by
    intro i z
    fin_cases i
    · simp [f, Q]
    · have h_lin : HasDerivAt (fun w : ℂ => β * w) β z := by
        simpa using (hasDerivAt_id z).const_mul β
      have h_d : HasDerivAt (fun w : ℂ => Complex.exp (β * w))
          (Complex.exp (β * z) * β) z :=
        (Complex.hasDerivAt_exp (β * z)).comp z h_lin
      simpa [f, Q, σ, βK, mul_comm] using h_d.deriv
  have h_indep : AlgebraicIndependent ℂ (fun i : Fin 2 => f ⟨i, by omega⟩) := by
    convert algebraicIndependent_exp_exp_mul hβ_irr
  let C₀ : ℝ := max 1 ‖β‖
  have hC₀_ge_one : 1 ≤ C₀ := le_max_left 1 ‖β‖
  have hβ_le_C₀ : ‖β‖ ≤ C₀ := le_max_right 1 ‖β‖
  have h_bound₁ : ∀ z : ℂ, ‖f ⟨0, by omega⟩ z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ (1 : ℝ)) := by
    intro z
    change ‖Complex.exp z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ (1 : ℝ))
    rw [Real.rpow_one, Complex.norm_exp]
    have h1 : Real.exp z.re ≤ Real.exp (C₀ * ‖z‖) := by
      refine Real.exp_le_exp.mpr ?_
      have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
      have hnorm : ‖z‖ ≤ C₀ * ‖z‖ := le_mul_of_one_le_left (norm_nonneg z) hC₀_ge_one
      exact hre.trans hnorm
    calc Real.exp z.re
        ≤ Real.exp (C₀ * ‖z‖) := h1
      _ = 1 * Real.exp (C₀ * ‖z‖) := (one_mul _).symm
      _ ≤ C₀ * Real.exp (C₀ * ‖z‖) :=
          mul_le_mul_of_nonneg_right hC₀_ge_one (Real.exp_pos _).le
  have h_bound₂ : ∀ z : ℂ, ‖f ⟨1, by omega⟩ z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ (1 : ℝ)) := by
    intro z
    change ‖Complex.exp (β * z)‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ (1 : ℝ))
    rw [Real.rpow_one, Complex.norm_exp]
    have h1 : Real.exp (β * z).re ≤ Real.exp (C₀ * ‖z‖) := by
      refine Real.exp_le_exp.mpr ?_
      have hre : (β * z).re ≤ ‖β * z‖ := Complex.re_le_norm (β * z)
      rw [norm_mul] at hre
      exact hre.trans (mul_le_mul_of_nonneg_right hβ_le_C₀ (norm_nonneg z))
    calc Real.exp (β * z).re
        ≤ Real.exp (C₀ * ‖z‖) := h1
      _ = 1 * Real.exp (C₀ * ‖z‖) := (one_mul _).symm
      _ ≤ C₀ * Real.exp (C₀ * ‖z‖) :=
          mul_le_mul_of_nonneg_right hC₀_ge_one (Real.exp_pos _).le
  let N : ℕ := Nat.floor (2 * (Module.finrank ℚ K : ℝ)) + 1
  let S : Finset ℂ := (Finset.range N).image (fun m : ℕ => (m : ℂ) * log_α)
  have hS : ∀ w ∈ S, ∀ i : Fin 2, ∃ y : K, σ y = f i w := by
    intro w hw i
    rcases Finset.mem_image.mp hw with ⟨m, _, rfl⟩
    fin_cases i
    · refine ⟨αK ^ m, ?_⟩
      change α ^ m = Complex.exp ((m : ℂ) * log_α)
      rw [← h_exp, ← Complex.exp_natCast_mul]
    · refine ⟨γK ^ m, ?_⟩
      change Complex.exp (β * log_α) ^ m = Complex.exp (β * ((m : ℂ) * log_α))
      rw [← Complex.exp_natCast_mul]
      congr 1
      ring
  have h_bound := SchneiderLang.schneider_lang σ (by decide : 2 ≤ 2) Q f hf hODE h_indep
    (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one : (0 : ℝ) ≤ 1) h_bound₁ h_bound₂ S hS
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range N
    · intro m₁ m₂ hm
      exact Nat.cast_injective (mul_right_cancel₀ h_log_ne hm)
  rw [hS_card] at h_bound
  have hN_gt : (2 * (Module.finrank ℚ K : ℝ)) < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one (2 * (Module.finrank ℚ K : ℝ))
  linarith

/-- **Gelfond-Schneider theorem** (Hilbert's seventh problem, `Q976033`): if `α, β ∈ ℂ` are
algebraic over `ℚ` with `α ≠ 0`, `α ≠ 1`, and `β ∉ ℚ`, then `α ^ β` is transcendental
over `ℚ`. -/
theorem gelfond_schneider {α β : ℂ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hβ_irr : ¬ ∃ q : ℚ, (q : ℂ) = β) :
    Transcendental ℚ (α ^ β) := by
  have h_exp : Complex.exp (Complex.log α) = α := Complex.exp_log hα₀
  have h_log_ne : Complex.log α ≠ 0 := by
    intro h0
    apply hα₁
    rw [← h_exp, h0, Complex.exp_zero]
  have h_cpow : α ^ β = Complex.exp (β * Complex.log α) := by
    rw [Complex.cpow_def_of_ne_zero hα₀, mul_comm]
  rw [h_cpow]
  exact gelfond_schneider_exp hα hβ hβ_irr h_exp h_log_ne

/-- **Gelfond-Schneider theorem (logarithm ratio form)**: if `exp(l₁)` and `exp(l₂)` are
algebraic over `ℚ` with `l₁ ≠ 0` and `l₂ / l₁ ∉ ℚ`, then `l₂ / l₁` is transcendental over `ℚ`. -/
theorem gelfond_schneider_log_ratio {l₁ l₂ : ℂ} (hl₁ : l₁ ≠ 0)
    (h₁ : IsAlgebraic ℚ (Complex.exp l₁)) (h₂ : IsAlgebraic ℚ (Complex.exp l₂))
    (h_irr : ¬ ∃ q : ℚ, (q : ℂ) = l₂ / l₁) :
    Transcendental ℚ (l₂ / l₁) := by
  intro h_alg
  have h_trans := gelfond_schneider_exp h₁ h_alg h_irr rfl hl₁
  have h_eq : Complex.exp (l₂ / l₁ * l₁) = Complex.exp l₂ := by
    rw [div_mul_cancel₀ l₂ hl₁]
  rw [h_eq] at h_trans
  exact h_trans h₂

end GelfondSchneider
