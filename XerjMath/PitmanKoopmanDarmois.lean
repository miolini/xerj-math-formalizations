/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Pitman-Koopman-Darmois Theorem

This file formalizes the Pitman-Koopman-Darmois theorem on exponential families and
sufficient statistics:
* `PitmanKoopmanDarmois.IsExponentialFamily`: an `m`-parameter exponential family on `I ⊆ ℝ`.
* `PitmanKoopmanDarmois.HasNeymanFactorization`: Neyman-Fisher factorization of the `n`-fold
  product density `∏ i, f θ (x i) = g θ (T x) * h x`.
* `PitmanKoopmanDarmois.exponentialFamily_sufficient`: every `m`-parameter exponential family
  admits a sufficient statistic of dimension `m` for all sample sizes `n`.
* `PitmanKoopmanDarmois.pitman_koopman_darmois`: if a positive `C¹` density family `f θ` on an
  open interval `(a, b)` admits a `C¹` `m`-dimensional sufficient statistic `T` (`m < n`) via a
  regular Neyman-Fisher factorization with nondegenerate `m × m` Jacobian, then `f` is an
  `m`-parameter exponential family on `(a, b)`.
* `PitmanKoopmanDarmois.pitman_koopman_darmois_1d`: specialization to a 1-dimensional
  sufficient statistic (`m = 1`, `n ≥ 2`).
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace PitmanKoopmanDarmois

/-- A family of densities `f : Θ → ℝ → ℝ` forms an `m`-parameter exponential family on `I`
(for parameters `θ ∈ Θ_set`) if `f θ x = exp (∑ j, η θ j * K j x + A θ + B x)` on `I`. -/
def IsExponentialFamily {Θ : Type*} (Θ_set : Set Θ) (I : Set ℝ) (m : ℕ)
    (f : Θ → ℝ → ℝ) : Prop :=
  ∃ (η : Θ → Fin m → ℝ) (A : Θ → ℝ) (K : Fin m → ℝ → ℝ) (B : ℝ → ℝ),
    ∀ θ ∈ Θ_set, ∀ x ∈ I, f θ x = Real.exp (∑ j : Fin m, η θ j * K j x + A θ + B x)

/-- A statistic `T : (Fin n → ℝ) → α` satisfies the Neyman-Fisher factorization for `f` on `I`
(for `θ ∈ Θ_set`) if `∏ i, f θ (x i) = g θ (T x) * h x` with `g θ > 0` and `h > 0`. -/
def HasNeymanFactorization {Θ α : Type*} (Θ_set : Set Θ) (I : Set ℝ) (n : ℕ)
    (f : Θ → ℝ → ℝ) (T : (Fin n → ℝ) → α) (g : Θ → α → ℝ) (h : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ θ ∈ Θ_set, ∀ u, 0 < g θ u) ∧
  (∀ x, (∀ i, x i ∈ I) → 0 < h x) ∧
  (∀ θ ∈ Θ_set, ∀ x, (∀ i, x i ∈ I) → ∏ i : Fin n, f θ (x i) = g θ (T x) * h x)

/-- **Converse (Sufficiency of exponential families)**: any `m`-parameter exponential family
admits a Neyman-Fisher factorization with the `m`-dimensional additive sufficient statistic
`T x j = ∑ i, K j (x i)` for every sample size `n`. -/
theorem exponentialFamily_sufficient {Θ : Type*} {Θ_set : Set Θ} {I : Set ℝ} {m : ℕ}
    {f : Θ → ℝ → ℝ} (hf : IsExponentialFamily Θ_set I m f) (n : ℕ) :
    ∃ (T : (Fin n → ℝ) → Fin m → ℝ) (g : Θ → (Fin m → ℝ) → ℝ) (h : (Fin n → ℝ) → ℝ),
      HasNeymanFactorization Θ_set I n f T g h := by
  obtain ⟨η, A, K, B, h_exp⟩ := hf
  refine ⟨fun x j => ∑ i : Fin n, K j (x i),
    fun θ u => Real.exp (∑ j : Fin m, η θ j * u j + (n : ℝ) * A θ),
    fun x => Real.exp (∑ i : Fin n, B (x i)), ?_, ?_, ?_⟩
  · intro _ _ _; exact Real.exp_pos _
  · intro _ _; exact Real.exp_pos _
  · intro θ hθ x hx
    calc ∏ i : Fin n, f θ (x i)
      _ = ∏ i : Fin n, Real.exp (∑ j : Fin m, η θ j * K j (x i) + A θ + B (x i)) :=
          Finset.prod_congr rfl fun i _ => h_exp θ hθ (x i) (hx i)
      _ = Real.exp (∑ i : Fin n, (∑ j : Fin m, η θ j * K j (x i) + A θ + B (x i))) := by
          rw [Real.exp_sum]
      _ = Real.exp ((∑ j : Fin m, η θ j * ∑ i : Fin n, K j (x i)) + (n : ℝ) * A θ +
            ∑ i : Fin n, B (x i)) := by
          congr 1
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = Real.exp (∑ j : Fin m, η θ j * ∑ i : Fin n, K j (x i) + (n : ℝ) * A θ) *
            Real.exp (∑ i : Fin n, B (x i)) := by
          rw [← Real.exp_add]

section Helper

private lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
  rw [hasDerivAt_pi]
  intro k
  by_cases hk : k = i
  · subst hk
    have h_eq : (fun t : ℝ => Function.update x k t k) = id := by
      ext t; exact Function.update_self k t x
    rw [h_eq, Pi.single_eq_same]
    exact hasDerivAt_id (x k)
  · have h_eq : (fun t : ℝ => Function.update x i t k) = fun _ => x k := by
      ext t; exact Function.update_of_ne hk t x
    rw [h_eq]
    simpa [Pi.single_eq_of_ne hk] using hasDerivAt_const (x i) (x k)

private lemma partialDeriv_comp {n m : ℕ} {T : (Fin n → ℝ) → Fin m → ℝ} {φ : (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} (hT : DifferentiableAt ℝ T x) (hφ : DifferentiableAt ℝ φ (T x))
    (i : Fin n) :
    deriv (fun t : ℝ => φ (T (Function.update x i t))) (x i) =
      ∑ j : Fin m, fderiv ℝ φ (T x) (Pi.single j 1) *
        deriv (fun t : ℝ => T (Function.update x i t) j) (x i) := by
  have h_upd := hasDerivAt_update x i
  have hT' : HasFDerivAt T (fderiv ℝ T x) (Function.update x i (x i)) := by
    simpa only [Function.update_eq_self] using hT.hasFDerivAt
  have h_comp : HasDerivAt (fun t : ℝ => φ (T (Function.update x i t)))
      (fderiv ℝ φ (T x) (fderiv ℝ T x (Pi.single i 1))) (x i) := by
    have h1 := hT'.comp_hasDerivAt (x i) h_upd
    have hφ' : HasFDerivAt φ (fderiv ℝ φ (T x)) (T (Function.update x i (x i))) := by
      simpa only [Function.update_eq_self] using hφ.hasFDerivAt
    exact hφ'.comp_hasDerivAt (x i) h1
  rw [h_comp.deriv]
  have h_decomp : fderiv ℝ T x (Pi.single i 1) =
      ∑ j : Fin m, (fderiv ℝ T x (Pi.single i 1) j) • Pi.single j (1 : ℝ) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp
  conv_lhs => rw [h_decomp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 1
  have hTj : HasDerivAt (fun t : ℝ => T (Function.update x i t) j)
      (fderiv ℝ T x (Pi.single i 1) j) (x i) := by
    have h1 := hT'.comp_hasDerivAt (x i) h_upd
    exact (hasDerivAt_pi.mp h1) j
  exact hTj.deriv.symm

end Helper

/-- **Pitman-Koopman-Darmois theorem**: if a family of positive `C¹` densities `f θ` on an
open interval `(a, b)` admits a `C¹` `m`-dimensional sufficient statistic `T : (Fin n → ℝ) → Fin m → ℝ`
(`m < n`) via a Neyman-Fisher factorization `∏ i, f θ (x i) = g θ (T x) * h x` with `g θ`
differentiable and nondegenerate `m × m` Jacobian `∂_{i.succ} T_j` along `(x₀, c₁, ..., c_{n-1})`,
then `f` is an `m`-parameter exponential family on `(a, b)`. -/
theorem pitman_koopman_darmois {Θ : Type*} {Θ_set : Set Θ} {a b : ℝ} (_hab : a < b)
    {n m : ℕ} (hmn : m < n)
    {f : Θ → ℝ → ℝ} {T : (Fin n → ℝ) → Fin m → ℝ}
    {g : Θ → (Fin m → ℝ) → ℝ} {h : (Fin n → ℝ) → ℝ}
    (θ₀ : Θ) (hθ₀ : θ₀ ∈ Θ_set)
    (hf_pos : ∀ θ ∈ Θ_set, ∀ x ∈ Set.Ioo a b, 0 < f θ x)
    (hf_diff : ∀ θ ∈ Θ_set, DifferentiableOn ℝ (f θ) (Set.Ioo a b))
    (hT_diff : DifferentiableOn ℝ T {x | ∀ i, x i ∈ Set.Ioo a b})
    (hT_contDeriv : ∀ i j, ContinuousOn (fun x => deriv (fun t => T (Function.update x i t) j) (x i))
      {x | ∀ k, x k ∈ Set.Ioo a b})
    (hg_diff : ∀ θ ∈ Θ_set, Differentiable ℝ (g θ))
    (h_fac : HasNeymanFactorization Θ_set (Set.Ioo a b) n f T g h)
    (c : Fin n → ℝ) (hc : ∀ i, c i ∈ Set.Ioo a b)
    (h_jac : ∀ x₀ ∈ Set.Ioo a b,
      IsUnit (Matrix.of (fun (i j : Fin m) =>
        let x := Function.update c ⟨0, by omega⟩ x₀
        deriv (fun t => T (Function.update x ⟨i.1 + 1, by omega⟩ t) j) (x ⟨i.1 + 1, by omega⟩))).det) :
    IsExponentialFamily Θ_set (Set.Ioo a b) m f := by
  have : NeZero n := ⟨by omega⟩
  let ℓ : Θ → ℝ → ℝ := fun θ x => Real.log (f θ x) - Real.log (f θ₀ x)
  let φ : Θ → (Fin m → ℝ) → ℝ := fun θ u => Real.log (g θ u) - Real.log (g θ₀ u)
  have h_log_eq : ∀ θ ∈ Θ_set, ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ioo a b) →
      ∑ i : Fin n, ℓ θ (x i) = φ θ (T x) := by
    intro θ hθ x hx
    have hprod := h_fac.2.2 θ hθ x hx
    have hprod0 := h_fac.2.2 θ₀ hθ₀ x hx
    have hg_pos : 0 < g θ (T x) := h_fac.1 θ hθ (T x)
    have hg0_pos : 0 < g θ₀ (T x) := h_fac.1 θ₀ hθ₀ (T x)
    have hh_pos : 0 < h x := h_fac.2.1 x hx
    have h_ratio : (∏ i : Fin n, f θ (x i)) / (∏ i : Fin n, f θ₀ (x i)) =
        g θ (T x) / g θ₀ (T x) := by
      rw [hprod, hprod0]
      field_simp [hh_pos.ne', hg0_pos.ne']
    have h_log_ratio : Real.log ((∏ i : Fin n, f θ (x i)) / (∏ i : Fin n, f θ₀ (x i))) =
        Real.log (g θ (T x) / g θ₀ (T x)) := congrArg Real.log h_ratio
    rw [Real.log_div (Finset.prod_ne_zero_iff.mpr fun i _ => (hf_pos θ hθ _ (hx i)).ne')
      (Finset.prod_ne_zero_iff.mpr fun i _ => (hf_pos θ₀ hθ₀ _ (hx i)).ne'),
      Real.log_div hg_pos.ne' hg0_pos.ne',
      Real.log_prod (fun i _ => (hf_pos θ hθ _ (hx i)).ne'),
      Real.log_prod (fun i _ => (hf_pos θ₀ hθ₀ _ (hx i)).ne'),
      ← Finset.sum_sub_distrib] at h_log_ratio
    exact h_log_ratio
  have hℓ_diff : ∀ θ ∈ Θ_set, ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (ℓ θ) x := by
    intro θ hθ x hx
    have hd1 : DifferentiableAt ℝ (f θ) x :=
      (hf_diff θ hθ).differentiableAt (isOpen_Ioo.mem_nhds hx)
    have hd0 : DifferentiableAt ℝ (f θ₀) x :=
      (hf_diff θ₀ hθ₀).differentiableAt (isOpen_Ioo.mem_nhds hx)
    exact (hd1.log (hf_pos θ hθ x hx).ne').sub (hd0.log (hf_pos θ₀ hθ₀ x hx).ne')
  have hφ_diff : ∀ θ ∈ Θ_set, ∀ u, DifferentiableAt ℝ (φ θ) u := by
    intro θ hθ u
    exact ((hg_diff θ hθ u).log (h_fac.1 θ hθ u).ne').sub
      ((hg_diff θ₀ hθ₀ u).log (h_fac.1 θ₀ hθ₀ u).ne')
  have h_upd_mem : ∀ x₀ ∈ Set.Ioo a b, ∀ k : Fin n, Function.update c 0 x₀ k ∈ Set.Ioo a b := by
    intro x₀ hx₀ k
    by_cases hk : k = 0
    · subst hk; simpa using hx₀
    · simpa [Function.update_of_ne hk] using hc k
  have h_partial_eq : ∀ θ ∈ Θ_set, ∀ x₀ ∈ Set.Ioo a b, ∀ i : Fin n,
      deriv (ℓ θ) (Function.update c 0 x₀ i) =
        ∑ j : Fin m, fderiv ℝ (φ θ) (T (Function.update c 0 x₀)) (Pi.single j 1) *
          deriv (fun t => T (Function.update (Function.update c 0 x₀) i t) j)
            (Function.update c 0 x₀ i) := by
    intro θ hθ x₀ hx₀ i
    let x := Function.update c 0 x₀
    have hx : ∀ k, x k ∈ Set.Ioo a b := h_upd_mem x₀ hx₀
    have h_open_prod : IsOpen {y : Fin n → ℝ | ∀ k, y k ∈ Set.Ioo a b} := by
      have : {y : Fin n → ℝ | ∀ k, y k ∈ Set.Ioo a b} = Set.pi Set.univ (fun _ => Set.Ioo a b) := by
        ext y; simp
      rw [this]
      exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hTx : DifferentiableAt ℝ T x := hT_diff.differentiableAt (h_open_prod.mem_nhds hx)
    have h_lhs_deriv : HasDerivAt (fun t : ℝ => ∑ k : Fin n, ℓ θ (Function.update x i t k))
        (deriv (ℓ θ) (x i)) (x i) := by
      have h_eq_fn : (fun t : ℝ => ∑ k : Fin n, ℓ θ (Function.update x i t k)) =
          fun t : ℝ => ℓ θ t + ∑ k ∈ Finset.univ.erase i, ℓ θ (x k) := by
        ext t
        rw [← Finset.add_sum_erase Finset.univ (fun k => ℓ θ (Function.update x i t k))
          (Finset.mem_univ i), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [h_eq_fn]
      exact ((hℓ_diff θ hθ (x i) (hx i)).hasDerivAt).add_const _
    have h_ev_eq : (fun t : ℝ => ∑ k : Fin n, ℓ θ (Function.update x i t k)) =ᶠ[𝓝 (x i)]
        (fun t : ℝ => φ θ (T (Function.update x i t))) := by
      have h_nhds : Set.Ioo a b ∈ 𝓝 (x i) := isOpen_Ioo.mem_nhds (hx i)
      filter_upwards [h_nhds] with t ht
      refine h_log_eq θ hθ (Function.update x i t) fun k => ?_
      by_cases hk : k = i
      · subst hk; simpa using ht
      · simpa [Function.update_of_ne hk] using hx k
    have h_rhs_deriv : deriv (fun t : ℝ => φ θ (T (Function.update x i t))) (x i) =
        deriv (ℓ θ) (x i) := by
      rw [← h_ev_eq.deriv_eq, h_lhs_deriv.deriv]
    rw [← h_rhs_deriv]
    exact partialDeriv_comp hTx (hφ_diff θ hθ (T x)) i
  let J : ℝ → Matrix (Fin m) (Fin m) ℝ := fun x₀ =>
    Matrix.of fun i j =>
      let x := Function.update c 0 x₀
      deriv (fun t => T (Function.update x ⟨i.1 + 1, by omega⟩ t) j) (x ⟨i.1 + 1, by omega⟩)
  let v0 : ℝ → Fin m → ℝ := fun x₀ j =>
    let x := Function.update c 0 x₀
    deriv (fun t => T (Function.update x 0 t) j) (x 0)
  let k : Fin m → ℝ → ℝ := fun j x₀ =>
    ∑ l : Fin m, (J x₀)⁻¹ l j * v0 x₀ l
  have hk_eq : ∀ θ ∈ Θ_set, ∀ x₀ ∈ Set.Ioo a b,
      deriv (ℓ θ) x₀ = ∑ j : Fin m, deriv (ℓ θ) (c ⟨j.1 + 1, by omega⟩) * k j x₀ := by
    intro θ hθ x₀ hx₀
    have h0 : deriv (ℓ θ) x₀ =
        ∑ l : Fin m, fderiv ℝ (φ θ) (T (Function.update c 0 x₀)) (Pi.single l 1) * v0 x₀ l := by
      simpa [v0] using h_partial_eq θ hθ x₀ hx₀ 0
    let gradφ : Fin m → ℝ := fun l =>
      fderiv ℝ (φ θ) (T (Function.update c 0 x₀)) (Pi.single l 1)
    let dℓc : Fin m → ℝ := fun i => deriv (ℓ θ) (c ⟨i.1 + 1, by omega⟩)
    have h_mulVec : (J x₀).mulVec gradφ = dℓc := by
      ext i
      simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, gradφ, dℓc]
      have hi_ne : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ 0 := by
        simp [Fin.ext_iff]
      have hc_eq : Function.update c 0 x₀ ⟨i.1 + 1, by omega⟩ = c ⟨i.1 + 1, by omega⟩ :=
        Function.update_of_ne hi_ne x₀ c
      have h_peq := h_partial_eq θ hθ x₀ hx₀ ⟨i.1 + 1, by omega⟩
      rw [hc_eq] at h_peq
      simpa [mul_comm] using h_peq.symm
    have h_gradφ : gradφ = (J x₀)⁻¹.mulVec dℓc := by
      have h_det : IsUnit (J x₀).det := h_jac x₀ hx₀
      rw [← h_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_det, Matrix.one_mulVec]
    rw [h0]
    have h_sum : ∑ l : Fin m, gradφ l * v0 x₀ l =
        ∑ l : Fin m, (∑ j : Fin m, (J x₀)⁻¹ l j * dℓc j) * v0 x₀ l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_gradφ, Matrix.mulVec, dotProduct]
    rw [h_sum]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [k, dℓc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have h_upd_cont : Continuous (fun x₀ : ℝ => Function.update c 0 x₀) := by
    rw [continuous_pi_iff]
    intro i
    by_cases hi : i = 0
    · subst hi
      have h_eq : (fun x₀ : ℝ => Function.update c 0 x₀ 0) = id := by
        ext x₀; exact Function.update_self 0 x₀ c
      rw [h_eq]; exact continuous_id
    · simp only [Function.update_of_ne hi]; exact continuous_const
  have hJ_cont : ∀ i j, ContinuousOn (fun x₀ => J x₀ i j) (Set.Ioo a b) := by
    intro i j
    have h_map : Set.MapsTo (fun x₀ => Function.update c 0 x₀) (Set.Ioo a b)
        {y : Fin n → ℝ | ∀ k, y k ∈ Set.Ioo a b} := fun x₀ hx₀ => h_upd_mem x₀ hx₀
    exact (hT_contDeriv ⟨i.1 + 1, by omega⟩ j).comp h_upd_cont.continuousOn h_map
  have h_prod_cont : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) {F : ι → ℝ → ℝ},
      (∀ i ∈ s, ContinuousOn (F i) (Set.Ioo a b)) →
      ContinuousOn (fun x₀ => ∏ i ∈ s, F i x₀) (Set.Ioo a b) := by
    intro ι _ s F hF
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert i s his ih =>
      simp_rw [Finset.prod_insert his]
      exact (hF i (Finset.mem_insert_self i s)).mul
        (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
  have h_sum_cont : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) {F : ι → ℝ → ℝ},
      (∀ i ∈ s, ContinuousOn (F i) (Set.Ioo a b)) →
      ContinuousOn (fun x₀ => ∑ i ∈ s, F i x₀) (Set.Ioo a b) := by
    intro ι _ s F hF
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact (hF i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
  have h_det_cont : ContinuousOn (fun x₀ => (J x₀).det) (Set.Ioo a b) := by
    simp only [Matrix.det_apply]
    refine h_sum_cont Finset.univ fun σ _ => ?_
    exact ContinuousOn.const_smul (h_prod_cont Finset.univ fun i _ => hJ_cont (σ i) i) _
  have h_adj_cont : ∀ l j, ContinuousOn (fun x₀ => (J x₀).adjugate l j) (Set.Ioo a b) := by
    intro l j
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine h_sum_cont Finset.univ fun σ _ => ?_
    refine ContinuousOn.const_smul ?_ _
    refine h_prod_cont Finset.univ fun i _ => ?_
    by_cases hσ : σ i = j
    · simp only [Matrix.updateRow_apply, hσ, ↓reduceIte]
      exact continuousOn_const
    · simp only [Matrix.updateRow_apply, hσ, ↓reduceIte]
      exact hJ_cont (σ i) i
  have hv0_cont : ∀ l, ContinuousOn (fun x₀ => v0 x₀ l) (Set.Ioo a b) := by
    intro l
    have h_map : Set.MapsTo (fun x₀ => Function.update c 0 x₀) (Set.Ioo a b)
        {y : Fin n → ℝ | ∀ k, y k ∈ Set.Ioo a b} := fun x₀ hx₀ => h_upd_mem x₀ hx₀
    exact (hT_contDeriv 0 l).comp h_upd_cont.continuousOn h_map
  have hk_cont : ∀ j, ContinuousOn (k j) (Set.Ioo a b) := by
    intro j
    refine h_sum_cont Finset.univ fun l _ => ?_
    have h_inv_cont : ContinuousOn (fun x₀ => (J x₀)⁻¹ l j) (Set.Ioo a b) := by
      have h_eq : ∀ x₀, (J x₀)⁻¹ l j = (J x₀).det⁻¹ * (J x₀).adjugate l j := by
        intro x₀
        rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
      simp_rw [h_eq]
      refine (h_det_cont.inv₀ fun x₀ hx₀ => (h_jac x₀ hx₀).ne_zero).mul (h_adj_cont l j)
    exact h_inv_cont.mul (hv0_cont l)
  let η : Θ → Fin m → ℝ := fun θ j => deriv (ℓ θ) (c ⟨j.1 + 1, by omega⟩)
  let A : Θ → ℝ := fun θ => ℓ θ (c 0)
  let K : Fin m → ℝ → ℝ := fun j x => ∫ t in (c 0)..x, k j t
  let B : ℝ → ℝ := fun x => Real.log (f θ₀ x)
  refine ⟨η, A, K, B, fun θ hθ x hx => ?_⟩
  have h_uIcc_sub : Set.uIcc (c 0) x ⊆ Set.Ioo a b := by
    rw [Set.uIcc]
    intro t ht
    exact ⟨lt_of_lt_of_le (lt_min (hc 0).1 hx.1) ht.1,
           lt_of_le_of_lt ht.2 (max_lt (hc 0).2 hx.2)⟩
  have hk_int : ∀ j, IntervalIntegrable (k j) volume (c 0) x := fun j =>
    ((hk_cont j).mono h_uIcc_sub).intervalIntegrable
  have hℓ_deriv_int : IntervalIntegrable (deriv (ℓ θ)) volume (c 0) x := by
    have h_eq : Set.EqOn (fun t => ∑ j : Fin m, η θ j * k j t) (deriv (ℓ θ)) (Set.uIoc (c 0) x) :=
      fun t ht => (hk_eq θ hθ t (h_uIcc_sub (Set.uIoc_subset_uIcc ht))).symm
    have h_sum_int : IntervalIntegrable (fun t => ∑ j : Fin m, η θ j * k j t) volume (c 0) x := by
      convert IntervalIntegrable.sum Finset.univ fun j _ => (hk_int j).const_mul (η θ j) using 1
      ext t; simp [Finset.sum_apply]
    exact h_sum_int.congr h_eq
  have h_ftc : ∫ t in (c 0)..x, deriv (ℓ θ) t = ℓ θ x - ℓ θ (c 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (hℓ_diff θ hθ t (h_uIcc_sub ht)).hasDerivAt) hℓ_deriv_int
  have h_int_eq : ∫ t in (c 0)..x, deriv (ℓ θ) t = ∑ j : Fin m, η θ j * K j x := by
    have h_congr : ∫ t in (c 0)..x, deriv (ℓ θ) t =
        ∫ t in (c 0)..x, ∑ j : Fin m, η θ j * k j t :=
      intervalIntegral.integral_congr fun t ht => hk_eq θ hθ t (h_uIcc_sub ht)
    rw [h_congr]
    have h_sum_eq : ∀ s : Finset (Fin m),
        ∫ t in (c 0)..x, ∑ j ∈ s, η θ j * k j t =
        ∑ j ∈ s, ∫ t in (c 0)..x, η θ j * k j t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hjs ih =>
        simp_rw [Finset.sum_insert hjs]
        have hs_int : IntervalIntegrable (fun t => ∑ i ∈ s, η θ i * k i t) volume (c 0) x := by
          convert IntervalIntegrable.sum s fun i _ => (hk_int i).const_mul (η θ i) using 1
          ext t; simp [Finset.sum_apply]
        rw [intervalIntegral.integral_add ((hk_int j).const_mul (η θ j)) hs_int, ih]
    rw [h_sum_eq Finset.univ]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact intervalIntegral.integral_const_mul (η θ j) _
  have h_log_f : Real.log (f θ x) = ∑ j : Fin m, η θ j * K j x + A θ + B x := by
    have h1 : ℓ θ x - ℓ θ (c 0) = ∑ j : Fin m, η θ j * K j x := by linarith
    dsimp [ℓ, A, B] at h1 ⊢
    linarith
  rw [← Real.exp_log (hf_pos θ hθ x hx), h_log_f]

/-- **Pitman-Koopman-Darmois theorem (1D sufficient statistic)**: if a family of positive `C¹`
densities `f θ` on `(a, b)` admits a `C¹` 1-dimensional sufficient statistic `T : (Fin n → ℝ) → ℝ`
(`2 ≤ n`) with `∂₁ T (Function.update c 0 x₀) ≠ 0` for all `x₀ ∈ (a, b)`, then `f` is a
1-parameter exponential family on `(a, b)`. -/
theorem pitman_koopman_darmois_1d {Θ : Type*} {Θ_set : Set Θ} {a b : ℝ} (hab : a < b)
    {n : ℕ} (hn : 2 ≤ n)
    {f : Θ → ℝ → ℝ} {T : (Fin n → ℝ) → ℝ}
    {g : Θ → ℝ → ℝ} {h : (Fin n → ℝ) → ℝ}
    (θ₀ : Θ) (hθ₀ : θ₀ ∈ Θ_set)
    (hf_pos : ∀ θ ∈ Θ_set, ∀ x ∈ Set.Ioo a b, 0 < f θ x)
    (hf_diff : ∀ θ ∈ Θ_set, DifferentiableOn ℝ (f θ) (Set.Ioo a b))
    (hT_diff : DifferentiableOn ℝ T {x | ∀ i, x i ∈ Set.Ioo a b})
    (hT_contDeriv : ∀ i, ContinuousOn (fun x => deriv (fun t => T (Function.update x i t)) (x i))
      {x | ∀ k, x k ∈ Set.Ioo a b})
    (hg_diff : ∀ θ ∈ Θ_set, Differentiable ℝ (g θ))
    (h_fac : HasNeymanFactorization Θ_set (Set.Ioo a b) n f T g h)
    (c : Fin n → ℝ) (hc : ∀ i, c i ∈ Set.Ioo a b)
    (h_nondeg : ∀ x₀ ∈ Set.Ioo a b,
      let x := Function.update c ⟨0, by omega⟩ x₀
      deriv (fun t => T (Function.update x ⟨1, by omega⟩ t)) (x ⟨1, by omega⟩) ≠ 0) :
    IsExponentialFamily Θ_set (Set.Ioo a b) 1 f := by
  have : NeZero n := ⟨by omega⟩
  let T' : (Fin n → ℝ) → Fin 1 → ℝ := fun x _ => T x
  let g' : Θ → (Fin 1 → ℝ) → ℝ := fun θ u => g θ (u 0)
  have hT'_diff : DifferentiableOn ℝ T' {x | ∀ i, x i ∈ Set.Ioo a b} := by
    rw [differentiableOn_pi]
    intro _; exact hT_diff
  have hT'_contDeriv : ∀ i j, ContinuousOn
      (fun x => deriv (fun t => T' (Function.update x i t) j) (x i))
      {x | ∀ k, x k ∈ Set.Ioo a b} := fun i _ => hT_contDeriv i
  have hg'_diff : ∀ θ ∈ Θ_set, Differentiable ℝ (g' θ) := fun θ hθ =>
    (hg_diff θ hθ).comp (differentiable_apply 0)
  have h_fac' : HasNeymanFactorization Θ_set (Set.Ioo a b) n f T' g' h :=
    ⟨fun θ hθ u => h_fac.1 θ hθ (u 0), h_fac.2.1, fun θ hθ x hx => h_fac.2.2 θ hθ x hx⟩
  have h_jac : ∀ x₀ ∈ Set.Ioo a b,
      IsUnit (Matrix.of (fun (i j : Fin 1) =>
        let x := Function.update c 0 x₀
        deriv (fun t => T' (Function.update x ⟨i.1 + 1, by omega⟩ t) j)
          (x ⟨i.1 + 1, by omega⟩))).det := by
    intro x₀ hx₀
    rw [Matrix.det_unique]
    exact Ne.isUnit (h_nondeg x₀ hx₀)
  exact pitman_koopman_darmois hab (by omega : 1 < n) θ₀ hθ₀ hf_pos hf_diff
    hT'_diff hT'_contDeriv hg'_diff h_fac' c hc h_jac

end PitmanKoopmanDarmois
