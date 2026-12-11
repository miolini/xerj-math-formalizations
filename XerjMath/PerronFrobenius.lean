module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perron–Frobenius theorem (strictly positive matrices)

This file proves the Perron–Frobenius theorem (`Q1564541` in the Xerj Math observatory / Mathlib
1000+ list) for strictly positive real square matrices `A : Matrix (Fin n) (Fin n) ℝ` (`0 < n`,
`∀ i j, 0 < A i j`), using the elementary Collatz–Wielandt variational proof:

* `PerronFrobenius.perron_frobenius`: there exist a positive eigenvalue `r > 0` (the Perron root)
  and a strictly positive eigenvector `v` (`∀ i, 0 < v i`, `A.mulVec v = r • v`) such that:
  1. Every complex eigenvalue `μ : ℂ` of `A` satisfies `‖μ‖ ≤ r`, with strict inequality `‖μ‖ < r`
     whenever `μ ≠ (r : ℂ)`.
  2. Every real eigenvector `w` for `r` is a scalar multiple of `v` (`∃ c : ℝ, w = c • v`).
  3. Every strictly positive eigenvector `w` of `A` has eigenvalue `r`.
* `PerronFrobenius.spectral_radius_le`, `PerronFrobenius.spectral_radius_lt_of_ne`,
  `PerronFrobenius.eigenvector_eq_smul`, `PerronFrobenius.eigenvalue_eq_of_pos_eigenvector`:
  standalone statements of the individual parts.
-/

open Finset

namespace PerronFrobenius

private lemma mulVec_pos_of_nonneg_of_exists_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (hpos : ∃ j, 0 < x j) :
    ∀ i, 0 < A.mulVec x i := by
  obtain ⟨j₀, hj₀⟩ := hpos
  intro i
  have hterm : 0 < A i j₀ * x j₀ := mul_pos (hA i j₀) hj₀
  have hle : A i j₀ * x j₀ ≤ ∑ j : Fin n, A i j * x j :=
    Finset.single_le_sum (f := fun j => A i j * x j)
      (fun j _ => mul_nonneg (le_of_lt (hA i j)) (hx j)) (Finset.mem_univ j₀)
  exact lt_of_lt_of_le hterm hle

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma exists_collatz_wielandt_eigenpair {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j) :
    ∃ (r : ℝ) (v : Fin n → ℝ), 0 < r ∧ (∀ i, 0 < v i) ∧ A.mulVec v = r • v := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let Δ : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  have hΔ_nonempty : Δ.Nonempty := by
    refine ⟨Pi.single i₀ (1 : ℝ), fun i => ?_, ?_⟩
    · by_cases h : i = i₀
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
      have : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin n → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (continuous_finset_sum' _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    have hle : x i ≤ ∑ j, x j :=
      Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    linarith [hx.2]
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_mulVec_pos : ∀ x ∈ Δ, ∀ i, 0 < A.mulVec x i := by
    intro x hx
    have hex : ∃ j, 0 < x j := by
      by_contra h
      push Not at h
      have h0 : ∑ j, x j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hx.1 j)
      linarith [hx.2]
    exact mulVec_pos_of_nonneg_of_exists_pos hA hx.1 hex
  let g : (Fin n → ℝ) → ℝ := fun x =>
    Finset.univ.inf' Finset.univ_nonempty (fun i => A.mulVec (A.mulVec x) i / A.mulVec x i)
  have hmulVec_cont : ∀ i, Continuous (fun x : Fin n → ℝ => A.mulVec x i) := fun i =>
    continuous_finset_sum' Finset.univ (f := fun j (x : Fin n → ℝ) => A i j * x j) fun j _ =>
      continuous_const.mul (continuous_apply j)
  have hmulVec2_cont : ∀ i, Continuous (fun x : Fin n → ℝ => A.mulVec (A.mulVec x) i) := fun i =>
    continuous_finset_sum' Finset.univ (f := fun j (x : Fin n → ℝ) => A i j * A.mulVec x j) fun j _ =>
      continuous_const.mul (hmulVec_cont j)
  have hg_cont : ContinuousOn g Δ :=
    ContinuousOn.finset_inf'_apply Finset.univ_nonempty fun i _ =>
      (hmulVec2_cont i).continuousOn.div (hmulVec_cont i).continuousOn
        fun x hx => ne_of_gt (hΔ_mulVec_pos x hx i)
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hΔ_compact.exists_isMaxOn hΔ_nonempty hg_cont
  let r : ℝ := g x₀
  let v : Fin n → ℝ := A.mulVec x₀
  have hv_pos : ∀ i, 0 < v i := hΔ_mulVec_pos x₀ hx₀_mem
  have hAv_pos : ∀ i, 0 < A.mulVec v i :=
    mulVec_pos_of_nonneg_of_exists_pos hA (fun i => le_of_lt (hv_pos i)) ⟨i₀, hv_pos i₀⟩
  have hr_pos : 0 < r := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (hAv_pos i) (hv_pos i)
  have hr_le : ∀ i, r * v i ≤ A.mulVec v i := fun i => by
    have hinf : r ≤ A.mulVec v i / v i :=
      Finset.inf'_le (f := fun j => A.mulVec (A.mulVec x₀) j / A.mulVec x₀ j) (Finset.mem_univ i)
    exact (le_div_iff₀ (hv_pos i)).mp hinf
  have heig : A.mulVec v = r • v := by
    by_contra hne
    have hex_lt : ∃ j, r * v j < A.mulVec v j := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact le_antisymm (hall i) (hr_le i)
    let d : Fin n → ℝ := A.mulVec v - r • v
    have hd_nonneg : ∀ j, 0 ≤ d j := fun j => sub_nonneg.mpr (hr_le j)
    have hd_pos : ∃ j, 0 < d j := by
      obtain ⟨j, hj⟩ := hex_lt
      exact ⟨j, sub_pos.mpr hj⟩
    have hAd_pos : ∀ i, 0 < A.mulVec d i := mulVec_pos_of_nonneg_of_exists_pos hA hd_nonneg hd_pos
    have hAv_strict : ∀ i, r * A.mulVec v i < A.mulVec (A.mulVec v) i := fun i => by
      have hlin : A.mulVec d i = A.mulVec (A.mulVec v) i - r * A.mulVec v i := by
        dsimp only [d]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hAd_pos i]
    let S : ℝ := ∑ i, v i
    have hS_pos : 0 < S := Finset.sum_pos (fun i _ => hv_pos i) Finset.univ_nonempty
    let x₁ : Fin n → ℝ := S⁻¹ • v
    have hx₁_mem : x₁ ∈ Δ := by
      refine ⟨fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) (le_of_lt (hv_pos i)), ?_⟩
      simp only [x₁, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ (ne_of_gt hS_pos)
    have hg_gt : r < g x₁ := by
      rw [Finset.lt_inf'_iff]
      intro i _
      have h1 : A.mulVec x₁ i = S⁻¹ * A.mulVec v i := by
        dsimp only [x₁]
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have h2 : A.mulVec (A.mulVec x₁) i = S⁻¹ * A.mulVec (A.mulVec v) i := by
        dsimp only [x₁]
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [h1, h2, mul_div_mul_left _ _ (ne_of_gt (inv_pos.mpr hS_pos)),
        lt_div_iff₀ (hAv_pos i)]
      exact hAv_strict i
    have hle_max : g x₁ ≤ r := hx₀_max hx₁_mem
    linarith
  exact ⟨r, v, hr_pos, hv_pos, heig⟩

end PerronFrobenius

public section

namespace PerronFrobenius

/-- **Spectral radius bound**: if `A` is strictly positive with positive eigenpair `(r, v)`, then
every complex eigenvalue `μ : ℂ` of `A` satisfies `‖μ‖ ≤ r`. -/
theorem spectral_radius_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) {r : ℝ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (heig : A.mulVec v = r • v)
    {μ : ℂ} {w : Fin n → ℂ} (hw : w ≠ 0)
    (hw_eig : (A.map Complex.ofReal).mulVec w = μ • w) :
    ‖μ‖ ≤ r := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hw
    ext i
    exact (Finset.notMem_empty i (h ▸ Finset.mem_univ i)).elim
  let u : Fin n → ℝ := fun i => ‖w i‖
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => u i / v i) hne
  let c : ℝ := u i₀ / v i₀
  have hc_pos : 0 < c := by
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (funext hall)
    have hpos : 0 < u j / v j := div_pos (norm_pos_iff.mpr hj) (hv j)
    exact lt_of_lt_of_le hpos (hi₀_max j (Finset.mem_univ j))
  have hu_le : ∀ j, u j ≤ c * v j := fun j =>
    (div_le_iff₀ (hv j)).mp (hi₀_max j (Finset.mem_univ j))
  have hu_eq : u i₀ = c * v i₀ := (div_eq_iff (ne_of_gt (hv i₀))).mp rfl
  have htri : ‖μ‖ * u i₀ ≤ A.mulVec u i₀ := by
    have h1 : ‖μ * w i₀‖ = ‖((A.map Complex.ofReal).mulVec w) i₀‖ := by
      rw [hw_eig, Pi.smul_apply, smul_eq_mul]
    rw [norm_mul] at h1
    calc
      ‖μ‖ * u i₀ = ‖∑ j : Fin n, (A i₀ j : ℂ) * w j‖ := h1
      _ ≤ ∑ j : Fin n, ‖(A i₀ j : ℂ) * w j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, A i₀ j * u j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hA i₀ j))]
  have hmono : A.mulVec u i₀ ≤ c * (r * v i₀) := by
    calc
      ∑ j : Fin n, A i₀ j * u j
        ≤ ∑ j : Fin n, A i₀ j * (c * v j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu_le j) (le_of_lt (hA i₀ j))
      _ = c * ∑ j : Fin n, A i₀ j * v j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = c * (r * v i₀) := by
            have := congrFun heig i₀
            simpa [Matrix.mulVec, dotProduct] using congrArg (c * ·) this
  have hcv_pos : 0 < c * v i₀ := mul_pos hc_pos (hv i₀)
  rw [hu_eq] at htri
  have hmul : ‖μ‖ * (c * v i₀) ≤ r * (c * v i₀) := by linarith
  exact le_of_mul_le_mul_right hmul hcv_pos

/-- **Strict spectral dominance**: for a strictly positive matrix `A` with positive eigenpair
`(r, v)`, every complex eigenvalue `μ ≠ (r : ℂ)` satisfies `‖μ‖ < r`. -/
theorem spectral_radius_lt_of_ne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) {r : ℝ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (heig : A.mulVec v = r • v)
    {μ : ℂ} {w : Fin n → ℂ} (hw : w ≠ 0)
    (hw_eig : (A.map Complex.ofReal).mulVec w = μ • w) (hμ_ne : μ ≠ (r : ℂ)) :
    ‖μ‖ < r := by
  have hle : ‖μ‖ ≤ r := spectral_radius_le hA hv heig hw hw_eig
  refine lt_of_le_of_ne hle fun hnorm_eq => hμ_ne ?_
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hw
    ext i
    exact (Finset.notMem_empty i (h ▸ Finset.mem_univ i)).elim
  let u : Fin n → ℝ := fun i => ‖w i‖
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => u i / v i) hne
  let c : ℝ := u i₀ / v i₀
  have hc_pos : 0 < c := by
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (funext hall)
    exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj) (hv j)) (hi₀_max j (Finset.mem_univ j))
  have hu_le : ∀ j, u j ≤ c * v j := fun j =>
    (div_le_iff₀ (hv j)).mp (hi₀_max j (Finset.mem_univ j))
  have hu_eq_i0 : u i₀ = c * v i₀ := (div_eq_iff (ne_of_gt (hv i₀))).mp rfl
  have htri_i0 : ‖μ‖ * u i₀ ≤ A.mulVec u i₀ := by
    have h1 : ‖μ * w i₀‖ = ‖((A.map Complex.ofReal).mulVec w) i₀‖ := by
      rw [hw_eig, Pi.smul_apply, smul_eq_mul]
    rw [norm_mul] at h1
    calc
      ‖μ‖ * u i₀ = ‖∑ j : Fin n, (A i₀ j : ℂ) * w j‖ := h1
      _ ≤ ∑ j : Fin n, ‖(A i₀ j : ℂ) * w j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, A i₀ j * u j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hA i₀ j))]
  have hAv_i0 : ∑ j : Fin n, A i₀ j * (c * v j) = r * (c * v i₀) := by
    have h1 : ∑ j : Fin n, A i₀ j * v j = r * v i₀ := by
      simpa [Matrix.mulVec, dotProduct] using congrFun heig i₀
    calc
      ∑ j : Fin n, A i₀ j * (c * v j) = c * ∑ j : Fin n, A i₀ j * v j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = r * (c * v i₀) := by rw [h1]; ring
  have hsum_eq : ∑ j : Fin n, A i₀ j * u j = ∑ j : Fin n, A i₀ j * (c * v j) := by
    have h1 : ∑ j : Fin n, A i₀ j * u j ≤ ∑ j : Fin n, A i₀ j * (c * v j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu_le j) (le_of_lt (hA i₀ j))
    have h2 : r * (c * v i₀) ≤ ∑ j : Fin n, A i₀ j * u j := by
      rwa [← hnorm_eq, ← hu_eq_i0]
    linarith
  have hu_all : ∀ j, u j = c * v j := fun j => by
    by_contra hne_j
    have hlt_j : A i₀ j * u j < A i₀ j * (c * v j) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_ne (hu_le j) hne_j) (hA i₀ j)
    have hlt_sum : ∑ k : Fin n, A i₀ k * u k < ∑ k : Fin n, A i₀ k * (c * v k) :=
      Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hu_le k) (le_of_lt (hA i₀ k)))
        ⟨j, Finset.mem_univ j, hlt_j⟩
    linarith
  -- Equality in the triangle inequality at row `i₀` forces all `w j` to share one phase `α`.
  let S : ℂ := ∑ j : Fin n, (A i₀ j : ℂ) * w j
  have hS_eq : S = μ * w i₀ := by
    simpa [S, Matrix.mulVec, dotProduct] using congrFun hw_eig i₀
  have hS_norm : ‖S‖ = ∑ j : Fin n, A i₀ j * u j := by
    rw [hS_eq, norm_mul, hnorm_eq]
    change r * u i₀ = ∑ j : Fin n, A i₀ j * u j
    rw [hu_eq_i0, hsum_eq, hAv_i0]
  have hS_pos : 0 < ‖S‖ := by
    rw [hS_norm, hsum_eq, hAv_i0]
    have hr_pos : 0 < r := by
      have : 0 < ∑ j : Fin n, A i₀ j * v j :=
        Finset.sum_pos (fun j _ => mul_pos (hA i₀ j) (hv j)) hne
      have h1 : ∑ j : Fin n, A i₀ j * v j = r * v i₀ := by
        simpa [Matrix.mulVec, dotProduct] using congrFun heig i₀
      nlinarith [hv i₀]
    exact mul_pos hr_pos (mul_pos hc_pos (hv i₀))
  let α : ℂ := S / (‖S‖ : ℂ)
  have hα_norm : ‖α‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hS_pos),
      div_self (ne_of_gt hS_pos)]
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hα_norm; norm_num at hα_norm
  have hα_inv_norm : ‖α⁻¹‖ = 1 := by rw [norm_inv, hα_norm, inv_one]
  have hre_sum : ∑ j : Fin n, A i₀ j * (α⁻¹ * w j).re = ∑ j : Fin n, A i₀ j * u j := by
    have hmul_S : α⁻¹ * S = (‖S‖ : ℂ) := by
      dsimp only [α]
      rw [inv_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mp (ne_of_gt hS_pos))]
    have hre1 : (α⁻¹ * S).re = ‖S‖ := by rw [hmul_S]; simp
    rw [← hS_norm, ← hre1]
    dsimp only [S]
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomm : α⁻¹ * ((A i₀ j : ℂ) * w j) = (A i₀ j : ℂ) * (α⁻¹ * w j) := by ring
    rw [hcomm, Complex.re_ofReal_mul]
  have hre_le : ∀ j, (α⁻¹ * w j).re ≤ u j := fun j => by
    have h1 : (α⁻¹ * w j).re ≤ ‖α⁻¹ * w j‖ := Complex.re_le_norm _
    rw [norm_mul, hα_inv_norm, one_mul] at h1
    exact h1
  have hre_eq : ∀ j, (α⁻¹ * w j).re = u j := fun j => by
    by_contra hne_j
    have hlt_j : A i₀ j * (α⁻¹ * w j).re < A i₀ j * u j :=
      mul_lt_mul_of_pos_left (lt_of_le_of_ne (hre_le j) hne_j) (hA i₀ j)
    have hlt_sum : ∑ k : Fin n, A i₀ k * (α⁻¹ * w k).re < ∑ k : Fin n, A i₀ k * u k :=
      Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hre_le k) (le_of_lt (hA i₀ k)))
        ⟨j, Finset.mem_univ j, hlt_j⟩
    linarith
  have hw_col : ∀ j, w j = (α * (c : ℂ)) * (v j : ℂ) := fun j => by
    have hnorm_z : ‖α⁻¹ * w j‖ = u j := by rw [norm_mul, hα_inv_norm, one_mul]
    have him_zero : (α⁻¹ * w j).im = 0 := by
      have hsq : (α⁻¹ * w j).re ^ 2 + (α⁻¹ * w j).im ^ 2 = ‖α⁻¹ * w j‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hre_eq j, hnorm_z] at hsq
      nlinarith
    have hz_eq : α⁻¹ * w j = (u j : ℂ) := by
      apply Complex.ext
      · simp [hre_eq j]
      · simp [him_zero]
    calc
      w j = α * (α⁻¹ * w j) := by rw [mul_inv_cancel_left₀ hα_ne]
      _ = α * (u j : ℂ) := by rw [hz_eq]
      _ = (α * (c : ℂ)) * (v j : ℂ) := by rw [hu_all j, Complex.ofReal_mul]; ring
  have hmul_eq : (μ * (α * (c : ℂ))) * (v i₀ : ℂ) = ((r : ℂ) * (α * (c : ℂ))) * (v i₀ : ℂ) := by
    have h1 := congrFun hw_eig i₀
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∑ j : Fin n, (A i₀ j : ℂ) * w j = (α * (c : ℂ)) * ((r : ℂ) * (v i₀ : ℂ)) := by
      calc
        ∑ j : Fin n, (A i₀ j : ℂ) * w j
          = ∑ j : Fin n, (α * (c : ℂ)) * ((A i₀ j : ℂ) * (v j : ℂ)) := by
              refine Finset.sum_congr rfl fun j _ => ?_; rw [hw_col j]; ring
        _ = (α * (c : ℂ)) * ∑ j : Fin n, (A i₀ j : ℂ) * (v j : ℂ) := by rw [← Finset.mul_sum]
        _ = (α * (c : ℂ)) * ((r : ℂ) * (v i₀ : ℂ)) := by
              have hrv : ∑ j : Fin n, A i₀ j * v j = r * v i₀ := by
                simpa [Matrix.mulVec, dotProduct] using congrFun heig i₀
              have hrvC : ∑ j : Fin n, (A i₀ j : ℂ) * (v j : ℂ) = (r : ℂ) * (v i₀ : ℂ) := by
                exact_mod_cast hrv
              rw [hrvC]
    rw [h2, hw_col i₀] at h1
    linear_combination -h1
  have hfac_ne : (α * (c : ℂ)) * (v i₀ : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hα_ne ?_) ?_
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hv i₀))
  have hmul_eq' : μ * ((α * (c : ℂ)) * (v i₀ : ℂ)) = (r : ℂ) * ((α * (c : ℂ)) * (v i₀ : ℂ)) := by
    linear_combination hmul_eq
  exact mul_right_cancel₀ hfac_ne hmul_eq'

/-- **Geometric simplicity of the Perron eigenspace**: for a strictly positive matrix `A` with
positive eigenpair `(r, v)`, every real eigenvector `w` for `r` is a scalar multiple of `v`. -/
theorem eigenvector_eq_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) {r : ℝ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (heig : A.mulVec v = r • v)
    {w : Fin n → ℝ} (hw_eig : A.mulVec w = r • w) :
    ∃ c : ℝ, w = c • v := by
  by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => w i / v i) hne
    let c : ℝ := w i₀ / v i₀
    have hw_le : ∀ j, w j ≤ c * v j := fun j =>
      (div_le_iff₀ (hv j)).mp (hi₀_max j (Finset.mem_univ j))
    have hw_eq_i0 : w i₀ = c * v i₀ := (div_eq_iff (ne_of_gt (hv i₀))).mp rfl
    have hdiff_eig : A.mulVec (c • v - w) = r • (c • v - w) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, heig, hw_eig, smul_comm, smul_sub]
    have hsum_zero : ∑ j : Fin n, A i₀ j * (c * v j - w j) = 0 := by
      have h1 := congrFun hdiff_eig i₀
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [hw_eq_i0, sub_self, mul_zero] at h1
      exact h1
    have hterm_zero : ∀ j, A i₀ j * (c * v j - w j) = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (le_of_lt (hA i₀ k)) (sub_nonneg.mpr (hw_le k)))).mp
        hsum_zero j (Finset.mem_univ j)
    refine ⟨c, funext fun j => ?_⟩
    have h0 : c * v j - w j = 0 := (mul_eq_zero.mp (hterm_zero j)).resolve_left (ne_of_gt (hA i₀ j))
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, funext fun i => (Finset.notMem_empty i (hne ▸ Finset.mem_univ i)).elim⟩

/-- **Uniqueness of the positive eigenvalue**: for a strictly positive matrix `A` with positive
eigenpair `(r, v)`, any strictly positive eigenvector `w` of `A` has eigenvalue `r`. -/
theorem eigenvalue_eq_of_pos_eigenvector {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) {r μ : ℝ} {v w : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (heig : A.mulVec v = r • v)
    (hw : ∀ i, 0 < w i) (hw_eig : A.mulVec w = μ • w) :
    μ = r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hle : μ ≤ r := by
    have hwC : (fun i => (w i : ℂ)) ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hn⟩
      exact ne_of_gt (hw ⟨0, hn⟩) (Complex.ofReal_eq_zero.mp this)
    have hwC_eig : (A.map Complex.ofReal).mulVec (fun i => (w i : ℂ)) =
        (μ : ℂ) • (fun i => (w i : ℂ)) := by
      ext i
      have h1 := congrFun hw_eig i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      exact_mod_cast h1
    have hnorm : ‖(μ : ℂ)‖ ≤ r := spectral_radius_le hA hv heig hwC hwC_eig
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact le_trans (le_abs_self μ) hnorm
  have hge : r ≤ μ := by
    have hvC : (fun i => (v i : ℂ)) ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hn⟩
      exact ne_of_gt (hv ⟨0, hn⟩) (Complex.ofReal_eq_zero.mp this)
    have hvC_eig : (A.map Complex.ofReal).mulVec (fun i => (v i : ℂ)) =
        (r : ℂ) • (fun i => (v i : ℂ)) := by
      ext i
      have h1 := congrFun heig i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      exact_mod_cast h1
    have hnorm : ‖(r : ℂ)‖ ≤ μ := spectral_radius_le hA hw hw_eig hvC hvC_eig
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact le_trans (le_abs_self r) hnorm
  exact le_antisymm hle hge

/-- **Perron–Frobenius theorem** (strictly positive matrices): for every `n > 0` and strictly
positive matrix `A : Matrix (Fin n) (Fin n) ℝ`, there exist a positive eigenvalue `r > 0` and a
strictly positive eigenvector `v` (`A.mulVec v = r • v`) such that:
1. Every complex eigenvalue `μ : ℂ` satisfies `‖μ‖ ≤ r`, with `‖μ‖ < r` whenever `μ ≠ (r : ℂ)`.
2. Every real eigenvector `w` for `r` is a scalar multiple of `v`.
3. Every strictly positive eigenvector `w` of `A` has eigenvalue `r`. -/
theorem perron_frobenius {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) :
    ∃ (r : ℝ) (v : Fin n → ℝ),
      0 < r ∧ (∀ i, 0 < v i) ∧ A.mulVec v = r • v ∧
      (∀ (μ : ℂ) (w : Fin n → ℂ), w ≠ 0 → (A.map Complex.ofReal).mulVec w = μ • w →
        ‖μ‖ ≤ r ∧ (μ ≠ (r : ℂ) → ‖μ‖ < r)) ∧
      (∀ w : Fin n → ℝ, A.mulVec w = r • w → ∃ c : ℝ, w = c • v) ∧
      (∀ (μ : ℝ) (w : Fin n → ℝ), (∀ i, 0 < w i) → A.mulVec w = μ • w → μ = r) := by
  obtain ⟨r, v, hr_pos, hv_pos, heig⟩ := exists_collatz_wielandt_eigenpair hn hA
  exact ⟨r, v, hr_pos, hv_pos, heig,
    fun μ w hw hw_eig =>
      ⟨spectral_radius_le hA hv_pos heig hw hw_eig,
       spectral_radius_lt_of_ne hA hv_pos heig hw hw_eig⟩,
    fun w hw_eig => eigenvector_eq_smul hA hv_pos heig hw_eig,
    fun μ w hw hw_eig => eigenvalue_eq_of_pos_eigenvector hn hA hv_pos heig hw hw_eig⟩

end PerronFrobenius

end
