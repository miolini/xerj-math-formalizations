module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace Equipartition

open MeasureTheory Filter

/-- **1D Equipartition theorem**:
For a differentiable Hamiltonian `H : ℝ → ℝ` at inverse temperature `β > 0`, if the
Boltzmann weight `exp(-β H(x))` and `x H'(x) exp(-β H(x))` are integrable with
`x exp(-β H(x)) → 0` as `x → ±∞`, then
`∫ x, x * H'(x) * exp(-β H(x)) dx = (1 / β) * ∫ x, exp(-β H(x)) dx`. -/
theorem equipartition_1d (H : ℝ → ℝ) (β : ℝ) (hβ : 0 < β)
    (hH : Differentiable ℝ H)
    (hZ_int : Integrable (fun x : ℝ => Real.exp (-β * H x)))
    (hxH'_int : Integrable (fun x : ℝ => x * deriv H x * Real.exp (-β * H x)))
    (hlim_pos : Tendsto (fun x : ℝ => x * Real.exp (-β * H x)) atTop (nhds 0))
    (hlim_neg : Tendsto (fun x : ℝ => x * Real.exp (-β * H x)) atBot (nhds 0)) :
    ∫ x : ℝ, x * deriv H x * Real.exp (-β * H x) =
      (1 / β) * ∫ x : ℝ, Real.exp (-β * H x) := by
  let F : ℝ → ℝ := fun x => x * Real.exp (-β * H x)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F
      (Real.exp (-β * H x) - β * (x * deriv H x * Real.exp (-β * H x))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun t : ℝ => -β * H t) (-β * deriv H x) x :=
      (hH x).hasDerivAt.const_mul (-β)
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-β * H t))
        (Real.exp (-β * H x) * (-β * deriv H x)) x := h2.exp
    convert h1.mul h3 using 1
    ring
  have hint_eq : ∀ R : ℝ,
      (∫ x in -R..R, Real.exp (-β * H x)) -
        β * (∫ x in -R..R, x * deriv H x * Real.exp (-β * H x)) =
        F R - F (-R) := by
    intro R
    have h_sub : ∫ x in -R..R,
        (Real.exp (-β * H x) - β * (x * deriv H x * Real.exp (-β * H x))) =
        F R - F (-R) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x) ?_
      exact (hZ_int.sub (hxH'_int.const_mul β)).intervalIntegrable
    rw [← h_sub]
    rw [intervalIntegral.integral_sub hZ_int.intervalIntegrable
      (hxH'_int.const_mul β).intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have htend_lhs : Tendsto (fun R : ℝ =>
      (∫ x in -R..R, Real.exp (-β * H x)) -
        β * (∫ x in -R..R, x * deriv H x * Real.exp (-β * H x))) atTop
      (nhds ((∫ x : ℝ, Real.exp (-β * H x)) -
        β * (∫ x : ℝ, x * deriv H x * Real.exp (-β * H x)))) := by
    have h1 := intervalIntegral_tendsto_integral hZ_int tendsto_neg_atTop_atBot tendsto_id
    have h2 := intervalIntegral_tendsto_integral hxH'_int tendsto_neg_atTop_atBot tendsto_id
    exact h1.sub (tendsto_const_nhds.mul h2)
  have htend_rhs : Tendsto (fun R : ℝ => F R - F (-R)) atTop (nhds 0) := by
    have h_neg : Tendsto (fun R : ℝ => F (-R)) atTop (nhds 0) :=
      hlim_neg.comp tendsto_neg_atTop_atBot
    change Tendsto (fun R : ℝ => F R - F (-R)) atTop (nhds 0)
    simpa only [sub_zero] using hlim_pos.sub h_neg
  have hlim_eq : (∫ x : ℝ, Real.exp (-β * H x)) -
      β * (∫ x : ℝ, x * deriv H x * Real.exp (-β * H x)) = 0 :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr fun R => (hint_eq R).symm)
  have hβ_ne : β ≠ 0 := hβ.ne'
  have h_sol : β * (∫ x : ℝ, x * deriv H x * Real.exp (-β * H x)) =
      ∫ x : ℝ, Real.exp (-β * H x) := by linarith
  calc ∫ x : ℝ, x * deriv H x * Real.exp (-β * H x)
      = (β * ∫ x : ℝ, x * deriv H x * Real.exp (-β * H x)) / β := by
          field_simp [hβ_ne]
    _ = (∫ x : ℝ, Real.exp (-β * H x)) / β := by rw [h_sol]
    _ = (1 / β) * ∫ x : ℝ, Real.exp (-β * H x) := by ring

/-- **Quadratic equipartition theorem**:
For a 1D quadratic degree of freedom `H(x) = a x^2` (`a > 0`) at inverse temperature `β > 0`,
the canonical expectation value of the energy satisfies `⟨a x^2⟩ = 1 / (2 β)`
(corresponding to `½ k_B T` per quadratic degree of freedom). -/
theorem quadratic_equipartition (a β : ℝ) (ha : 0 < a) (hβ : 0 < β) :
    (∫ x : ℝ, Real.exp (-β * (a * x ^ 2)))⁻¹ *
      ∫ x : ℝ, (a * x ^ 2) * Real.exp (-β * (a * x ^ 2)) = 1 / (2 * β) := by
  let H : ℝ → ℝ := fun x => a * x ^ 2
  have hH_diff : Differentiable ℝ H := by fun_prop
  have hH_deriv : ∀ x : ℝ, deriv H x = 2 * a * x := by
    intro x
    have hd : HasDerivAt H (2 * a * x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      convert hsq.const_mul a using 1
      ring
    exact hd.deriv
  have hba : 0 < β * a := mul_pos hβ ha
  have hZ_int : Integrable (fun x : ℝ => Real.exp (-β * H x)) := by
    have h := integrable_exp_neg_mul_sq hba
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [H]; ring_nf
  have hxH'_int : Integrable (fun x : ℝ => x * deriv H x * Real.exp (-β * H x)) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hba (by norm_num : (-1 : ℝ) < 2)).const_mul (2 * a)
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hH_deriv x]
    simp only [H]
    rw [show (x : ℝ) ^ (2 : ℝ) = x ^ (2 : ℕ) from Real.rpow_natCast x 2]
    rw [show -(β * a) * x ^ 2 = -β * (a * x ^ 2) by ring]
    ring
  have hlim_pos : Tendsto (fun x : ℝ => x * Real.exp (-β * H x)) atTop (nhds 0) := by
    have hbd : ∀ᶠ x in atTop, ‖x * Real.exp (-β * H x)‖ ≤ x * Real.exp (-(β * a) * x) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 ≤ x := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg hx_pos (Real.exp_pos _).le)]
      have hsq : x ≤ x ^ 2 := le_self_pow₀ hx (by norm_num)
      have harg : -β * H x ≤ -(β * a) * x := by
        simp only [H]
        nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hx_pos
    have h0 : Tendsto (fun x : ℝ => x * Real.exp (-(β * a) * x)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp := h.comp (tendsto_id.const_mul_atTop hba)
      have hcomp' : Tendsto (fun x : ℝ => (β * a * x) ^ 1 * Real.exp (-(β * a * x)) / (β * a))
          atTop (nhds 0) := by
        simpa only [Function.comp_apply, id_eq, zero_div] using hcomp.div_const (β * a)
      refine hcomp'.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
      simp only [pow_one]
      field_simp [hba.ne']
    exact squeeze_zero_norm' hbd h0
  have hlim_neg : Tendsto (fun x : ℝ => x * Real.exp (-β * H x)) atBot (nhds 0) := by
    have h0 : Tendsto (fun y : ℝ => (-y) * Real.exp (-β * H (-y))) atTop (nhds 0) := by
      have h := hlim_pos.neg
      simp only [neg_zero] at h
      refine h.congr fun y => ?_
      simp [H, neg_mul]
    have hcomp := h0.comp tendsto_neg_atBot_atTop
    exact hcomp.congr fun x => by simp [Function.comp_apply]
  have heq := equipartition_1d H β hβ hH_diff hZ_int hxH'_int hlim_pos hlim_neg
  have hZ_eq : ∫ x : ℝ, Real.exp (-β * (a * x ^ 2)) = Real.sqrt (Real.pi / (β * a)) := by
    have h := integral_gaussian (β * a)
    convert h using 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring_nf
  have hZ_pos : 0 < ∫ x : ℝ, Real.exp (-β * (a * x ^ 2)) := by
    rw [hZ_eq]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos hba)
  have h_lhs : ∫ x : ℝ, x * deriv H x * Real.exp (-β * H x) =
      2 * ∫ x : ℝ, (a * x ^ 2) * Real.exp (-β * (a * x ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hH_deriv x]
    simp only [H]
    ring
  rw [h_lhs] at heq
  simp only [H] at heq
  have h_int_eq : ∫ x : ℝ, (a * x ^ 2) * Real.exp (-β * (a * x ^ 2)) =
      (1 / (2 * β)) * ∫ x : ℝ, Real.exp (-β * (a * x ^ 2)) := by
    calc ∫ x : ℝ, (a * x ^ 2) * Real.exp (-β * (a * x ^ 2))
        = (2 * ∫ x : ℝ, (a * x ^ 2) * Real.exp (-β * (a * x ^ 2))) / 2 := by ring
      _ = ((1 / β) * ∫ x : ℝ, Real.exp (-β * (a * x ^ 2))) / 2 := by rw [heq]
      _ = (1 / (2 * β)) * ∫ x : ℝ, Real.exp (-β * (a * x ^ 2)) := by ring
  rw [h_int_eq]
  calc (∫ x : ℝ, Real.exp (-β * (a * x ^ 2)))⁻¹ *
        ((1 / (2 * β)) * ∫ x : ℝ, Real.exp (-β * (a * x ^ 2)))
      = (1 / (2 * β)) * ((∫ x : ℝ, Real.exp (-β * (a * x ^ 2)))⁻¹ *
          ∫ x : ℝ, Real.exp (-β * (a * x ^ 2))) := by ring
    _ = 1 / (2 * β) := by rw [inv_mul_cancel₀ hZ_pos.ne', mul_one]

/-- Auxiliary 1D boundary-vanishing integral: if `f : ℝ → ℝ` is differentiable and integrable
with integrable derivative and `f(x) → 0` as `x → ±∞`, then `∫ x, deriv f x dx = 0`. -/
private lemma integral_deriv_eq_zero_of_tendsto (f : ℝ → ℝ)
    (hf : Differentiable ℝ f)
    (hf' : Integrable (deriv f))
    (hlim_pos : Tendsto f atTop (nhds 0))
    (hlim_neg : Tendsto f atBot (nhds 0)) :
    ∫ x : ℝ, deriv f x = 0 := by
  have hint_eq : ∀ R : ℝ, ∫ x in -R..R, deriv f x = f R - f (-R) :=
    fun R => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hf x).hasDerivAt)
      hf'.intervalIntegrable
  have htend_lhs : Tendsto (fun R : ℝ => ∫ x in -R..R, deriv f x) atTop (nhds (∫ x : ℝ, deriv f x)) :=
    intervalIntegral_tendsto_integral hf' tendsto_neg_atTop_atBot tendsto_id
  have htend_rhs : Tendsto (fun R : ℝ => f R - f (-R)) atTop (nhds 0) := by
    have h_neg : Tendsto (fun R : ℝ => f (-R)) atTop (nhds 0) :=
      hlim_neg.comp tendsto_neg_atTop_atBot
    simpa using hlim_pos.sub h_neg
  refine tendsto_nhds_unique htend_lhs ?_
  simpa [hint_eq] using htend_rhs

/-- **General `n`-dimensional Equipartition theorem**:
For a differentiable Hamiltonian `H : (Fin n → ℝ) → ℝ` at inverse temperature `β > 0`,
under canonical integrability and vanishing boundary terms `x_i exp(-β H(x)) → 0` along
the `j`-th coordinate as `x_j → ±∞`,
`Z⁻¹ ∫ x, x_i (∂H/∂x_j)(x) exp(-β H(x)) dx = δ_{ij} / β`. -/
theorem equipartition_nd {m : ℕ} (H : (Fin (m + 1) → ℝ) → ℝ) (β : ℝ) (hβ : 0 < β)
    (hH : Differentiable ℝ H) (i j : Fin (m + 1))
    (hZ_pos : 0 < ∫ x : Fin (m + 1) → ℝ, Real.exp (-β * H x))
    (hZ_int : Integrable (fun x : Fin (m + 1) → ℝ => Real.exp (-β * H x)))
    (hxH'_int : Integrable (fun x : Fin (m + 1) → ℝ =>
      x i * fderiv ℝ H x (Pi.single j 1) * Real.exp (-β * H x)))
    (h_slice_Z : ∀ y : Fin m → ℝ, Integrable (fun t : ℝ =>
      Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y))))
    (h_slice_dH : ∀ y : Fin m → ℝ, Integrable (fun t : ℝ =>
      t * deriv (fun s : ℝ =>
        H (Fin.insertNth (α := fun _ => ℝ) j s y)) t *
      Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y))))
    (h_slice_dH_const : ∀ y : Fin m → ℝ, Integrable (fun t : ℝ =>
      deriv (fun s : ℝ =>
        Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j s y))) t))
    (hlim_pos : ∀ y : Fin m → ℝ, Tendsto (fun t : ℝ =>
      t * Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y))) atTop (nhds 0))
    (hlim_neg : ∀ y : Fin m → ℝ, Tendsto (fun t : ℝ =>
      t * Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y))) atBot (nhds 0))
    (hlim_pos0 : ∀ y : Fin m → ℝ, Tendsto (fun t : ℝ =>
      Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y))) atTop (nhds 0))
    (hlim_neg0 : ∀ y : Fin m → ℝ, Tendsto (fun t : ℝ =>
      Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y))) atBot (nhds 0)) :
    (∫ x : Fin (m + 1) → ℝ, Real.exp (-β * H x))⁻¹ *
      ∫ x : Fin (m + 1) → ℝ, x i * fderiv ℝ H x (Pi.single j 1) * Real.exp (-β * H x) =
      if i = j then 1 / β else 0 := by
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j
  have he_mp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have h_insert_hasDeriv : ∀ (y : Fin m → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => H (Fin.insertNth (α := fun _ => ℝ) j s y))
        (fderiv ℝ H (Fin.insertNth (α := fun _ => ℝ) j t y) (Pi.single j 1)) t := by
    intro y t
    let γ : ℝ → Fin (m + 1) → ℝ := fun s => Fin.insertNth (α := fun _ => ℝ) j s y
    have hγ : HasDerivAt γ (Pi.single j 1) t := by
      have h_aff : γ = fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) j 0 y + s • Pi.single j 1 := by
        funext s k
        by_cases hkj : k = j
        · subst hkj; simp [γ, Fin.insertNth_apply_same]
        · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
          simp [γ, Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
      rw [h_aff]
      simpa using ((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ))).const_add
        (Fin.insertNth (α := fun _ => ℝ) j 0 y)
    exact (hH (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have hZ_fubini : ∫ x : Fin (m + 1) → ℝ, Real.exp (-β * H x) =
      ∫ y : Fin m → ℝ, ∫ t : ℝ, Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y)) := by
    have h1 : ∫ x : Fin (m + 1) → ℝ, Real.exp (-β * H x) =
        ∫ p : ℝ × (Fin m → ℝ), Real.exp (-β * H (e.symm p)) :=
      (he_mp.symm.integral_comp' _).symm
    have h2 := integral_prod_symm (fun p : ℝ × (Fin m → ℝ) => Real.exp (-β * H (e.symm p)))
      ((he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hZ_int)
    exact h1.trans h2
  have hLHS_fubini : ∫ x : Fin (m + 1) → ℝ,
        x i * fderiv ℝ H x (Pi.single j 1) * Real.exp (-β * H x) =
      ∫ y : Fin m → ℝ, ∫ t : ℝ,
        (Fin.insertNth (α := fun _ => ℝ) j t y i) *
          deriv (fun s : ℝ => H (Fin.insertNth (α := fun _ => ℝ) j s y)) t *
          Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y)) := by
    have h1 : ∫ x : Fin (m + 1) → ℝ,
          x i * fderiv ℝ H x (Pi.single j 1) * Real.exp (-β * H x) =
        ∫ p : ℝ × (Fin m → ℝ),
          (e.symm p) i * fderiv ℝ H (e.symm p) (Pi.single j 1) *
            Real.exp (-β * H (e.symm p)) :=
      (he_mp.symm.integral_comp' _).symm
    have h2 := integral_prod_symm
      (fun p : ℝ × (Fin m → ℝ) =>
        (e.symm p) i * fderiv ℝ H (e.symm p) (Pi.single j 1) * Real.exp (-β * H (e.symm p)))
      ((he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hxH'_int)
    refine h1.trans (h2.trans ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [(h_insert_hasDeriv y t).deriv]
    rfl
  rw [hLHS_fubini]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    have h_inner : ∀ y : Fin m → ℝ,
        (∫ t : ℝ, Fin.insertNth (α := fun _ => ℝ) i t y i *
            deriv (fun s : ℝ => H (Fin.insertNth (α := fun _ => ℝ) i s y)) t *
            Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) i t y))) =
          (1 / β) * ∫ t : ℝ, Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) i t y)) := by
      intro y
      simp only [Fin.insertNth_apply_same]
      exact equipartition_1d (fun s => H (Fin.insertNth (α := fun _ => ℝ) i s y)) β hβ
        (fun s => (h_insert_hasDeriv y s).differentiableAt)
        (h_slice_Z y) (h_slice_dH y) (hlim_pos y) (hlim_neg y)
    simp_rw [h_inner, integral_const_mul, ← hZ_fubini]
    calc (∫ x : Fin (m + 1) → ℝ, Real.exp (-β * H x))⁻¹ *
          ((1 / β) * ∫ x : Fin (m + 1) → ℝ, Real.exp (-β * H x))
        = (1 / β) * ((∫ x : Fin (m + 1) → ℝ, Real.exp (-β * H x))⁻¹ *
            ∫ x : Fin (m + 1) → ℝ, Real.exp (-β * H x)) := by ring
      _ = 1 / β := by rw [inv_mul_cancel₀ hZ_pos.ne', mul_one]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hij]
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
    have h_inner : ∀ y : Fin m → ℝ,
        (∫ t : ℝ, Fin.insertNth (α := fun _ => ℝ) j t y i *
            deriv (fun s : ℝ => H (Fin.insertNth (α := fun _ => ℝ) j s y)) t *
            Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y))) = 0 := by
      intro y
      have h_eq : ∀ t : ℝ,
          Fin.insertNth (α := fun _ => ℝ) j t y i *
            deriv (fun s : ℝ => H (Fin.insertNth (α := fun _ => ℝ) j s y)) t *
            Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y)) =
          -(y i' / β) *
            deriv (fun s : ℝ => Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j s y))) t := by
        intro t
        have h_val : Fin.insertNth (α := fun _ => ℝ) j t y i = y i' := by
          rw [← hi', Fin.insertNth_apply_succAbove]
        have h_d : deriv (fun s : ℝ => Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j s y))) t =
            Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j t y)) *
              (-β * deriv (fun s : ℝ => H (Fin.insertNth (α := fun _ => ℝ) j s y)) t) := by
          have hd := ((h_insert_hasDeriv y t).const_mul (-β)).exp
          rw [← (h_insert_hasDeriv y t).deriv] at hd
          exact hd.deriv
        rw [h_val, h_d]
        field_simp [hβ.ne']
      simp_rw [h_eq, integral_const_mul]
      have h0 : ∫ t : ℝ, deriv (fun s : ℝ =>
          Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j s y))) t = 0 :=
        integral_deriv_eq_zero_of_tendsto
          (fun s => Real.exp (-β * H (Fin.insertNth (α := fun _ => ℝ) j s y)))
          (fun s => ((h_insert_hasDeriv y s).const_mul (-β)).exp.differentiableAt)
          (h_slice_dH_const y) (hlim_pos0 y) (hlim_neg0 y)
      rw [h0, mul_zero]
    simp_rw [h_inner, integral_zero, mul_zero]

end Equipartition
