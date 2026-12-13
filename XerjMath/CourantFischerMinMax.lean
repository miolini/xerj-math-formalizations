/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Courant-Fischer-Weyl Min-Max Theorem

This file formalizes the Courant-Fischer-Weyl min-max theorem and Weyl's monotonicity
and sum inequalities for self-adjoint operators on finite-dimensional inner product spaces
and Hermitian matrices.

## Main Results

* `CourantFischerMinMax.rayleigh`: the Rayleigh quotient `Re ⟪T x, x⟫ / ‖x‖^2`.
* `CourantFischerMinMax.eigenvaluesAsc`: eigenvalues sorted in nondecreasing order
  `λ_0 ≤ λ_1 ≤ ... ≤ λ_{n-1}`.
* `CourantFischerMinMax.courant_fischer_min_max`: `λ_k = inf_{dim W = k+1} sup_{x ∈ W \ {0}} R_T(x)`.
* `CourantFischerMinMax.courant_fischer_max_min`: `λ_k = sup_{dim W = n-k} inf_{x ∈ W \ {0}} R_T(x)`.
* `CourantFischerMinMax.weyl_monotonicity`: if `A ≤ B` in Loewner order, `λ_k(A) ≤ λ_k(B)`.
* `CourantFischerMinMax.weyl_sum_ineq`: `λ_i(A) + λ_j(B) ≤ λ_{i+j}(A + B)`.
* `CourantFischerMinMax.matrix_courant_fischer_min_max`,
  `CourantFischerMinMax.matrix_courant_fischer_max_min`,
  `CourantFischerMinMax.matrix_weyl_monotonicity`: corresponding statements for Hermitian matrices.
-/

@[expose] public section

namespace CourantFischerMinMax

open scoped InnerProductSpace

section Operator

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The Rayleigh quotient of a linear operator `T` at a vector `x`. -/
noncomputable def rayleigh (T : E →ₗ[𝕜] E) (x : E) : ℝ :=
  RCLike.re ⟪T x, x⟫_𝕜 / ‖x‖ ^ 2

/-- The eigenvalues of a symmetric linear operator `T` sorted in nondecreasing order
`λ_0 ≤ λ_1 ≤ ... ≤ λ_{n-1}`. -/
noncomputable def eigenvaluesAsc {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (k : Fin n) : ℝ :=
  hT.eigenvalues hn (Fin.rev k)

/-- The eigenvalues in `eigenvaluesAsc` are nondecreasing. -/
public theorem eigenvaluesAsc_monotone {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) : Monotone (eigenvaluesAsc hT hn) := by
  intro i j hij
  exact hT.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij)

/-- Spectral expansion of `RCLike.re ⟪T x, x⟫_𝕜` and `‖x‖ ^ 2` in the eigenvector basis. -/
private lemma spectral_inner_eq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (x : E) :
    RCLike.re ⟪T x, x⟫_𝕜 =
      ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  let b := hT.eigenvectorBasis hn
  have hx : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
  have hTx : T x = ∑ i : Fin n, (b.repr x i * (hT.eigenvalues hn i : 𝕜)) • b i := by
    conv_lhs => rw [hx]
    simp only [b, map_sum, map_smul, LinearMap.IsSymmetric.apply_eigenvectorBasis]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  have hinner : ⟪T x, x⟫_𝕜 =
      ∑ i : Fin n, starRingEnd 𝕜 (b.repr x i * (hT.eigenvalues hn i : 𝕜)) * b.repr x i := by
    rw [hTx]
    simp only [sum_inner, inner_smul_left, b.repr_apply_apply]
  rw [hinner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul (starRingEnd 𝕜), RCLike.conj_ofReal]
  have h1 : starRingEnd 𝕜 (b.repr x i) * (hT.eigenvalues hn i : 𝕜) * b.repr x i =
      (hT.eigenvalues hn i : 𝕜) * (starRingEnd 𝕜 (b.repr x i) * b.repr x i) := by ring
  rw [h1, RCLike.re_ofReal_mul, mul_comm (starRingEnd 𝕜 (b.repr x i)), RCLike.mul_conj,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma norm_sq_eigenvectorBasis {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (x : E) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  let b := hT.eigenvectorBasis hn
  have h := b.repr.norm_map x
  rw [← h, EuclideanSpace.norm_sq_eq]

private lemma spectral_inner_eq_asc {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (x : E) :
    RCLike.re ⟪T x, x⟫_𝕜 =
      ∑ i : Fin n, eigenvaluesAsc hT hn i * ‖(hT.eigenvectorBasis hn).repr x (Fin.rev i)‖ ^ 2 := by
  rw [spectral_inner_eq hT hn x]
  exact (Fintype.sum_equiv Fin.revPerm
    (fun i => eigenvaluesAsc hT hn i * ‖(hT.eigenvectorBasis hn).repr x (Fin.rev i)‖ ^ 2)
    (fun i => hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2)
    (fun i => by simp [eigenvaluesAsc])).symm

private lemma norm_sq_asc {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (x : E) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖(hT.eigenvectorBasis hn).repr x (Fin.rev i)‖ ^ 2 := by
  rw [norm_sq_eigenvectorBasis hT hn x]
  exact (Fintype.sum_equiv Fin.revPerm
    (fun i => ‖(hT.eigenvectorBasis hn).repr x (Fin.rev i)‖ ^ 2)
    (fun i => ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2)
    (fun i => by simp)).symm

private lemma rayleigh_bounded {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (hn_pos : 0 < n) (x : E) (hx : x ≠ 0) :
    eigenvaluesAsc hT hn ⟨0, hn_pos⟩ ≤ rayleigh T x ∧
      rayleigh T x ≤ eigenvaluesAsc hT hn ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ := by
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have h_le : ∀ i : Fin n,
      eigenvaluesAsc hT hn ⟨0, hn_pos⟩ ≤ eigenvaluesAsc hT hn i := fun i =>
    eigenvaluesAsc_monotone hT hn (Nat.zero_le i.1)
  have h_ge : ∀ i : Fin n,
      eigenvaluesAsc hT hn i ≤ eigenvaluesAsc hT hn ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ :=
    fun i => eigenvaluesAsc_monotone hT hn (Nat.le_pred_of_lt i.isLt)
  rw [rayleigh, le_div_iff₀ hx2, div_le_iff₀ hx2, spectral_inner_eq_asc hT hn x,
    norm_sq_asc hT hn x, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h_le i) (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h_ge i) (sq_nonneg _)

private lemma rayleigh_bddAbove {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (hn_pos : 0 < n) (W : Submodule 𝕜 E) :
    BddAbove (Set.range fun x : {x : W // (x : E) ≠ 0} => rayleigh T x) :=
  ⟨eigenvaluesAsc hT hn ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩,
    fun _ ⟨y, hy⟩ => hy ▸ (rayleigh_bounded hT hn hn_pos y.1.1 y.2).2⟩

private lemma rayleigh_bddBelow {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (hn_pos : 0 < n) (W : Submodule 𝕜 E) :
    BddBelow (Set.range fun x : {x : W // (x : E) ≠ 0} => rayleigh T x) :=
  ⟨eigenvaluesAsc hT hn ⟨0, hn_pos⟩,
    fun _ ⟨y, hy⟩ => hy ▸ (rayleigh_bounded hT hn hn_pos y.1.1 y.2).1⟩

private lemma exists_mem_inf_ne_zero {W V : Submodule 𝕜 E} {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (hdim : n < Module.finrank 𝕜 W + Module.finrank 𝕜 V) :
    ∃ x : E, x ∈ W ∧ x ∈ V ∧ x ≠ 0 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W V
  have hsup : Module.finrank 𝕜 (↥(W ⊔ V)) ≤ n := by
    rw [← hn]
    exact Submodule.finrank_le (W ⊔ V)
  have hinf_pos : 0 < Module.finrank 𝕜 (↥(W ⊓ V)) := by omega
  have h_ne_bot : (W ⊓ V : Submodule 𝕜 E) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hinf_pos
    exact Nat.lt_irrefl 0 hinf_pos
  obtain ⟨x, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ne_bot
  exact ⟨x, (Submodule.mem_inf.mp hx.1).1, (Submodule.mem_inf.mp hx.1).2, hx.2⟩

/-- **Courant-Fischer-Weyl min-max theorem**: for a symmetric operator `T` on an
`n`-dimensional inner product space `E`, the `k`-th smallest eigenvalue satisfies
`λ_k = inf_{dim W = k + 1} sup_{x ∈ W \ {0}} R_T(x)`. -/
public theorem courant_fischer_min_max {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (k : Fin n) :
    eigenvaluesAsc hT hn k =
      ⨅ W : {W : Submodule 𝕜 E // Module.finrank 𝕜 W = k.1 + 1},
        ⨆ x : {x : W.1 // (x : E) ≠ 0}, rayleigh T x := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt k.isLt
  let b := hT.eigenvectorBasis hn
  let b_asc := fun i : Fin n => b (Fin.rev i)
  have hb_orth : Orthonormal 𝕜 b_asc := b.orthonormal.comp Fin.rev Fin.rev_injective
  have hb_li : LinearIndependent 𝕜 b_asc := hb_orth.linearIndependent
  -- Upper bound: exhibit W₀ = span {b_asc j | j ≤ k}
  let idx₀ : Fin (k.1 + 1) → Fin n := fun j => ⟨j.1, Nat.lt_of_lt_of_le j.isLt k.isLt⟩
  have hidx₀_inj : Function.Injective idx₀ := fun a b h => Fin.ext (Fin.mk.inj h)
  let W₀ : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (b_asc ∘ idx₀))
  have hW₀_dim : Module.finrank 𝕜 W₀ = k.1 + 1 := by
    rw [finrank_span_eq_card (hb_li.comp idx₀ hidx₀_inj), Fintype.card_fin]
  have h_sup_W₀ : (⨆ x : {x : W₀ // (x : E) ≠ 0}, rayleigh T x) = eigenvaluesAsc hT hn k := by
    have hk_mem : b_asc k ∈ W₀ :=
      Submodule.subset_span ⟨⟨k.1, Nat.lt_succ_self k.1⟩, rfl⟩
    have hk_ne : b_asc k ≠ 0 := hb_li.ne_zero k
    have : Nonempty {x : W₀ // (x : E) ≠ 0} := ⟨⟨⟨b_asc k, hk_mem⟩, hk_ne⟩⟩
    apply le_antisymm
    · refine ciSup_le fun ⟨x, hx⟩ => ?_
      have hx2 : 0 < ‖(x : E)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      rw [rayleigh, div_le_iff₀ hx2, spectral_inner_eq_asc hT hn x, norm_sq_asc hT hn x,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hik : i ≤ k
      · exact mul_le_mul_of_nonneg_right (eigenvaluesAsc_monotone hT hn hik) (sq_nonneg _)
      · have hi_gt : k < i := lt_of_not_ge hik
        have hcoeff : (hT.eigenvectorBasis hn).repr (x : E) (Fin.rev i) = 0 := by
          have hxW₀ : (x : E) ∈ W₀ := x.2
          have hmem : ∀ y ∈ W₀, (hT.eigenvectorBasis hn).repr y (Fin.rev i) = 0 := by
            intro y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨j, rfl⟩
              change b.repr (b (Fin.rev (idx₀ j))) (Fin.rev i) = 0
              rw [b.repr_apply_apply, b.orthonormal.inner_eq_zero]
              intro heq
              have hrev := Fin.rev_injective heq.symm
              have : j.1 = i.1 := congrArg Fin.val hrev
              omega
            · simp
            · intro u v _ _ hu hv; simp [hu, hv]
            · intro c u _ hu; simp [hu]
          exact hmem (x : E) hxW₀
        simp [hcoeff]
    · have hk_ray : rayleigh T (b_asc k) = eigenvaluesAsc hT hn k := by
        rw [rayleigh, spectral_inner_eq_asc hT hn (b_asc k), norm_sq_asc hT hn (b_asc k)]
        have hrepr : ∀ i : Fin n,
            (hT.eigenvectorBasis hn).repr (b_asc k) (Fin.rev i) = if i = k then 1 else 0 := by
          intro i
          change b.repr (b (Fin.rev k)) (Fin.rev i) = _
          rw [b.repr_apply_apply]
          by_cases hik : i = k
          · subst hik
            have h1 : ⟪b (Fin.rev i), b (Fin.rev i)⟫_𝕜 = 1 := by
              rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 (Fin.rev i)]; norm_num
            rw [h1]; simp
          · simp [hik, b.orthonormal.inner_eq_zero (Fin.rev_injective.ne hik)]
        have hnum : (∑ i : Fin n, eigenvaluesAsc hT hn i *
            ‖(hT.eigenvectorBasis hn).repr (b_asc k) (Fin.rev i)‖ ^ 2) =
            eigenvaluesAsc hT hn k := by
          rw [Finset.sum_eq_single k]
          · simp [hrepr k]
          · intro i _ hik; simp [hrepr i, hik]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        have hden : (∑ i : Fin n,
            ‖(hT.eigenvectorBasis hn).repr (b_asc k) (Fin.rev i)‖ ^ 2) = 1 := by
          rw [Finset.sum_eq_single k]
          · simp [hrepr k]
          · intro i _ hik; simp [hrepr i, hik]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hnum, hden, div_one]
      rw [← hk_ray]
      exact le_ciSup (rayleigh_bddAbove hT hn hn_pos W₀) ⟨⟨b_asc k, hk_mem⟩, hk_ne⟩
  -- Lower bound: for every W of dim k + 1, intersect with V = span {b_asc j | k ≤ j}
  have h_lower : ∀ W : {W : Submodule 𝕜 E // Module.finrank 𝕜 W = k.1 + 1},
      eigenvaluesAsc hT hn k ≤ ⨆ x : {x : W.1 // (x : E) ≠ 0}, rayleigh T x := by
    intro ⟨W, hW_dim⟩
    let idx₁ : Fin (n - k.1) → Fin n := fun j => ⟨k.1 + j.1, by omega⟩
    have hidx₁_inj : Function.Injective idx₁ := fun a b h => by
      ext; have := congrArg Fin.val h; dsimp only [idx₁] at this; omega
    let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (b_asc ∘ idx₁))
    have hV_dim : Module.finrank 𝕜 V = n - k.1 := by
      rw [finrank_span_eq_card (hb_li.comp idx₁ hidx₁_inj), Fintype.card_fin]
    obtain ⟨x, hxW, hxV, hx_ne⟩ :=
      exists_mem_inf_ne_zero (W := W) (V := V) hn (by rw [hW_dim, hV_dim]; omega)
    have hx_ge : eigenvaluesAsc hT hn k ≤ rayleigh T x := by
      have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
      rw [rayleigh, le_div_iff₀ hx2, spectral_inner_eq_asc hT hn x, norm_sq_asc hT hn x,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hki : k ≤ i
      · exact mul_le_mul_of_nonneg_right (eigenvaluesAsc_monotone hT hn hki) (sq_nonneg _)
      · have hik : i < k := lt_of_not_ge hki
        have hcoeff : (hT.eigenvectorBasis hn).repr x (Fin.rev i) = 0 := by
          have hmem : ∀ y ∈ V, (hT.eigenvectorBasis hn).repr y (Fin.rev i) = 0 := by
            intro y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨j, rfl⟩
              change b.repr (b (Fin.rev (idx₁ j))) (Fin.rev i) = 0
              rw [b.repr_apply_apply, b.orthonormal.inner_eq_zero]
              intro heq
              have hrev := Fin.rev_injective heq.symm
              have : k.1 + j.1 = i.1 := congrArg Fin.val hrev
              omega
            · simp
            · intro u v _ _ hu hv; simp [hu, hv]
            · intro c u _ hu; simp [hu]
          exact hmem x hxV
        simp [hcoeff]
    exact hx_ge.trans (le_ciSup (rayleigh_bddAbove hT hn hn_pos W) ⟨⟨x, hxW⟩, hx_ne⟩)
  have : Nonempty {W : Submodule 𝕜 E // Module.finrank 𝕜 W = k.1 + 1} := ⟨⟨W₀, hW₀_dim⟩⟩
  apply le_antisymm
  · exact le_ciInf h_lower
  · exact (ciInf_le ⟨eigenvaluesAsc hT hn k, fun r ⟨W, hW⟩ => hW ▸ h_lower W⟩
      ⟨W₀, hW₀_dim⟩).trans h_sup_W₀.le

/-- **Courant-Fischer-Weyl max-min theorem**: for a symmetric operator `T` on an
`n`-dimensional inner product space `E`, the `k`-th smallest eigenvalue satisfies
`λ_k = sup_{dim W = n - k} inf_{x ∈ W \ {0}} R_T(x)`. -/
public theorem courant_fischer_max_min {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (k : Fin n) :
    eigenvaluesAsc hT hn k =
      ⨆ W : {W : Submodule 𝕜 E // Module.finrank 𝕜 W = n - k.1},
        ⨅ x : {x : W.1 // (x : E) ≠ 0}, rayleigh T x := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt k.isLt
  let b := hT.eigenvectorBasis hn
  let b_asc := fun i : Fin n => b (Fin.rev i)
  have hb_orth : Orthonormal 𝕜 b_asc := b.orthonormal.comp Fin.rev Fin.rev_injective
  have hb_li : LinearIndependent 𝕜 b_asc := hb_orth.linearIndependent
  -- Lower bound: exhibit W₀ = span {b_asc j | k ≤ j}
  let idx₀ : Fin (n - k.1) → Fin n := fun j => ⟨k.1 + j.1, by omega⟩
  have hidx₀_inj : Function.Injective idx₀ := fun a b h => by
    ext; have := congrArg Fin.val h; dsimp only [idx₀] at this; omega
  let W₀ : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (b_asc ∘ idx₀))
  have hW₀_dim : Module.finrank 𝕜 W₀ = n - k.1 := by
    rw [finrank_span_eq_card (hb_li.comp idx₀ hidx₀_inj), Fintype.card_fin]
  have h_inf_W₀ : (⨅ x : {x : W₀ // (x : E) ≠ 0}, rayleigh T x) = eigenvaluesAsc hT hn k := by
    have hk_mem : b_asc k ∈ W₀ :=
      Submodule.subset_span ⟨⟨0, Nat.sub_pos_of_lt k.isLt⟩, by simp [idx₀]⟩
    have hk_ne : b_asc k ≠ 0 := hb_li.ne_zero k
    have : Nonempty {x : W₀ // (x : E) ≠ 0} := ⟨⟨⟨b_asc k, hk_mem⟩, hk_ne⟩⟩
    apply le_antisymm
    · have hk_ray : rayleigh T (b_asc k) = eigenvaluesAsc hT hn k := by
        rw [rayleigh, spectral_inner_eq_asc hT hn (b_asc k), norm_sq_asc hT hn (b_asc k)]
        have hrepr : ∀ i : Fin n,
            (hT.eigenvectorBasis hn).repr (b_asc k) (Fin.rev i) = if i = k then 1 else 0 := by
          intro i
          change b.repr (b (Fin.rev k)) (Fin.rev i) = _
          rw [b.repr_apply_apply]
          by_cases hik : i = k
          · subst hik
            have h1 : ⟪b (Fin.rev i), b (Fin.rev i)⟫_𝕜 = 1 := by
              rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 (Fin.rev i)]; norm_num
            rw [h1]; simp
          · simp [hik, b.orthonormal.inner_eq_zero (Fin.rev_injective.ne hik)]
        have hnum : (∑ i : Fin n, eigenvaluesAsc hT hn i *
            ‖(hT.eigenvectorBasis hn).repr (b_asc k) (Fin.rev i)‖ ^ 2) =
            eigenvaluesAsc hT hn k := by
          rw [Finset.sum_eq_single k]
          · simp [hrepr k]
          · intro i _ hik; simp [hrepr i, hik]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        have hden : (∑ i : Fin n,
            ‖(hT.eigenvectorBasis hn).repr (b_asc k) (Fin.rev i)‖ ^ 2) = 1 := by
          rw [Finset.sum_eq_single k]
          · simp [hrepr k]
          · intro i _ hik; simp [hrepr i, hik]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hnum, hden, div_one]
      rw [← hk_ray]
      exact ciInf_le (rayleigh_bddBelow hT hn hn_pos W₀) ⟨⟨b_asc k, hk_mem⟩, hk_ne⟩
    · refine le_ciInf fun ⟨x, hx⟩ => ?_
      have hx2 : 0 < ‖(x : E)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      rw [rayleigh, le_div_iff₀ hx2, spectral_inner_eq_asc hT hn x, norm_sq_asc hT hn x,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hki : k ≤ i
      · exact mul_le_mul_of_nonneg_right (eigenvaluesAsc_monotone hT hn hki) (sq_nonneg _)
      · have hik : i < k := lt_of_not_ge hki
        have hcoeff : (hT.eigenvectorBasis hn).repr (x : E) (Fin.rev i) = 0 := by
          have hmem : ∀ y ∈ W₀, (hT.eigenvectorBasis hn).repr y (Fin.rev i) = 0 := by
            intro y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨j, rfl⟩
              change b.repr (b (Fin.rev (idx₀ j))) (Fin.rev i) = 0
              rw [b.repr_apply_apply, b.orthonormal.inner_eq_zero]
              intro heq
              have hrev := Fin.rev_injective heq.symm
              have : k.1 + j.1 = i.1 := congrArg Fin.val hrev
              omega
            · simp
            · intro u v _ _ hu hv; simp [hu, hv]
            · intro c u _ hu; simp [hu]
          exact hmem (x : E) x.2
        simp [hcoeff]
  -- Upper bound: for every W of dim n - k, intersect with V = span {b_asc j | j ≤ k}
  have h_upper : ∀ W : {W : Submodule 𝕜 E // Module.finrank 𝕜 W = n - k.1},
      (⨅ x : {x : W.1 // (x : E) ≠ 0}, rayleigh T x) ≤ eigenvaluesAsc hT hn k := by
    intro ⟨W, hW_dim⟩
    let idx₁ : Fin (k.1 + 1) → Fin n := fun j => ⟨j.1, Nat.lt_of_lt_of_le j.isLt k.isLt⟩
    have hidx₁_inj : Function.Injective idx₁ := fun a b h => Fin.ext (Fin.mk.inj h)
    let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (b_asc ∘ idx₁))
    have hV_dim : Module.finrank 𝕜 V = k.1 + 1 := by
      rw [finrank_span_eq_card (hb_li.comp idx₁ hidx₁_inj), Fintype.card_fin]
    obtain ⟨x, hxW, hxV, hx_ne⟩ :=
      exists_mem_inf_ne_zero (W := W) (V := V) hn (by rw [hW_dim, hV_dim]; omega)
    have hx_le : rayleigh T x ≤ eigenvaluesAsc hT hn k := by
      have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
      rw [rayleigh, div_le_iff₀ hx2, spectral_inner_eq_asc hT hn x, norm_sq_asc hT hn x,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hik : i ≤ k
      · exact mul_le_mul_of_nonneg_right (eigenvaluesAsc_monotone hT hn hik) (sq_nonneg _)
      · have hi_gt : k < i := lt_of_not_ge hik
        have hcoeff : (hT.eigenvectorBasis hn).repr x (Fin.rev i) = 0 := by
          have hmem : ∀ y ∈ V, (hT.eigenvectorBasis hn).repr y (Fin.rev i) = 0 := by
            intro y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨j, rfl⟩
              change b.repr (b (Fin.rev (idx₁ j))) (Fin.rev i) = 0
              rw [b.repr_apply_apply, b.orthonormal.inner_eq_zero]
              intro heq
              have hrev := Fin.rev_injective heq.symm
              have : j.1 = i.1 := congrArg Fin.val hrev
              omega
            · simp
            · intro u v _ _ hu hv; simp [hu, hv]
            · intro c u _ hu; simp [hu]
          exact hmem x hxV
        simp [hcoeff]
    exact (ciInf_le (rayleigh_bddBelow hT hn hn_pos W) ⟨⟨x, hxW⟩, hx_ne⟩).trans hx_le
  have : Nonempty {W : Submodule 𝕜 E // Module.finrank 𝕜 W = n - k.1} := ⟨⟨W₀, hW₀_dim⟩⟩
  apply le_antisymm
  · exact h_inf_W₀.symm.le.trans (le_ciSup
      ⟨eigenvaluesAsc hT hn k, fun r ⟨W, hW⟩ => hW ▸ h_upper W⟩ ⟨W₀, hW₀_dim⟩)
  · exact ciSup_le h_upper

/-- **Weyl's monotonicity theorem**: if `A` and `B` are symmetric operators on a
finite-dimensional inner product space `E` with `A ≤ B` in Loewner order
(`∀ x, Re ⟪A x, x⟫ ≤ Re ⟪B x, x⟫`), then `λ_k(A) ≤ λ_k(B)` for every `k`. -/
public theorem weyl_monotonicity {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {n : ℕ} (hn : Module.finrank 𝕜 E = n)
    (hAB : ∀ x : E, RCLike.re ⟪A x, x⟫_𝕜 ≤ RCLike.re ⟪B x, x⟫_𝕜) (k : Fin n) :
    eigenvaluesAsc hA hn k ≤ eigenvaluesAsc hB hn k := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt k.isLt
  let b := hA.eigenvectorBasis hn
  let idx₀ : Fin (k.1 + 1) → Fin n := fun j => ⟨j.1, Nat.lt_of_lt_of_le j.isLt k.isLt⟩
  let W₀ : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (b ∘ idx₀))
  have hW₀_dim : Module.finrank 𝕜 W₀ = k.1 + 1 := by
    rw [finrank_span_eq_card (b.orthonormal.linearIndependent.comp idx₀
      (fun a b h => Fin.ext (Fin.mk.inj h))), Fintype.card_fin]
  have : Nonempty {W : Submodule 𝕜 E // Module.finrank 𝕜 W = k.1 + 1} := ⟨⟨W₀, hW₀_dim⟩⟩
  rw [courant_fischer_min_max hA hn k, courant_fischer_min_max hB hn k]
  refine le_ciInf fun W => ?_
  have hW_ne_bot : W.1 ≠ ⊥ := by
    intro h
    have hp := W.2
    rw [h, finrank_bot] at hp
    omega
  obtain ⟨y₀, hy₀W, hy₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  have : Nonempty {x : W.1 // (x : E) ≠ 0} := ⟨⟨⟨y₀, hy₀W⟩, hy₀ne⟩⟩
  have hsup_le :
      (⨆ x : {x : W.1 // (x : E) ≠ 0}, rayleigh A x) ≤
        ⨆ x : {x : W.1 // (x : E) ≠ 0}, rayleigh B x := by
    refine ciSup_le fun x => ?_
    have hray : rayleigh A x ≤ rayleigh B x := by
      rw [rayleigh, rayleigh]
      exact div_le_div_of_nonneg_right (hAB x.1) (sq_nonneg _)
    exact hray.trans (le_ciSup (rayleigh_bddAbove hB hn hn_pos W.1) x)
  exact (ciInf_le ⟨eigenvaluesAsc hA hn ⟨0, hn_pos⟩, fun r ⟨W', hW'⟩ => by
    rw [← hW']
    have hW'_ne_bot : W'.1 ≠ ⊥ := by
      intro h
      have hp := W'.2
      rw [h, finrank_bot] at hp
      omega
    obtain ⟨y, hyW, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne_bot
    exact (rayleigh_bounded hA hn hn_pos y hyne).1.trans
      (le_ciSup (rayleigh_bddAbove hA hn hn_pos W'.1) ⟨⟨y, hyW⟩, hyne⟩)⟩ W).trans hsup_le

/-- **Weyl's inequality for sums of symmetric operators**:
`λ_i(A) + λ_j(B) ≤ λ_{i+j}(A + B)` whenever `i + j < n`. -/
public theorem weyl_sum_ineq {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) {i j : Fin n} (hij : i.1 + j.1 < n) :
    eigenvaluesAsc hA hn i + eigenvaluesAsc hB hn j ≤
      eigenvaluesAsc (hA.add hB) hn ⟨i.1 + j.1, hij⟩ := by
  let bA := hA.eigenvectorBasis hn
  let bB := hB.eigenvectorBasis hn
  let bC := (hA.add hB).eigenvectorBasis hn
  let bA_asc := fun m : Fin n => bA (Fin.rev m)
  let bB_asc := fun m : Fin n => bB (Fin.rev m)
  let bC_asc := fun m : Fin n => bC (Fin.rev m)
  have hbA_li : LinearIndependent 𝕜 bA_asc :=
    (bA.orthonormal.comp Fin.rev Fin.rev_injective).linearIndependent
  have hbB_li : LinearIndependent 𝕜 bB_asc :=
    (bB.orthonormal.comp Fin.rev Fin.rev_injective).linearIndependent
  have hbC_li : LinearIndependent 𝕜 bC_asc :=
    (bC.orthonormal.comp Fin.rev Fin.rev_injective).linearIndependent
  let idxA : Fin (n - i.1) → Fin n := fun m => ⟨i.1 + m.1, by omega⟩
  let idxB : Fin (n - j.1) → Fin n := fun m => ⟨j.1 + m.1, by omega⟩
  let idxC : Fin (i.1 + j.1 + 1) → Fin n := fun m => ⟨m.1, by omega⟩
  let VA : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (bA_asc ∘ idxA))
  let VB : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (bB_asc ∘ idxB))
  let WC : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (bC_asc ∘ idxC))
  have hVA_dim : Module.finrank 𝕜 VA = n - i.1 := by
    rw [finrank_span_eq_card (hbA_li.comp idxA fun a b h => by
      ext; have := congrArg Fin.val h; dsimp only [idxA] at this; omega), Fintype.card_fin]
  have hVB_dim : Module.finrank 𝕜 VB = n - j.1 := by
    rw [finrank_span_eq_card (hbB_li.comp idxB fun a b h => by
      ext; have := congrArg Fin.val h; dsimp only [idxB] at this; omega), Fintype.card_fin]
  have hWC_dim : Module.finrank 𝕜 WC = i.1 + j.1 + 1 := by
    rw [finrank_span_eq_card (hbC_li.comp idxC fun a b h => Fin.ext (Fin.mk.inj h)),
      Fintype.card_fin]
  have hVAB_dim : n - i.1 - j.1 ≤ Module.finrank 𝕜 (↥(VA ⊓ VB)) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq VA VB
    have hsup : Module.finrank 𝕜 (↥(VA ⊔ VB)) ≤ n := by
      rw [← hn]; exact Submodule.finrank_le _
    omega
  obtain ⟨x, hxAB, hxWC, hx_ne⟩ :=
    exists_mem_inf_ne_zero (W := VA ⊓ VB) (V := WC) hn (by rw [hWC_dim]; omega)
  obtain ⟨hxVA, hxVB⟩ := Submodule.mem_inf.mp hxAB
  have hxA : eigenvaluesAsc hA hn i ≤ rayleigh A x := by
    have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    rw [rayleigh, le_div_iff₀ hx2, spectral_inner_eq_asc hA hn x, norm_sq_asc hA hn x,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases him : i ≤ m
    · exact mul_le_mul_of_nonneg_right (eigenvaluesAsc_monotone hA hn him) (sq_nonneg _)
    · have hmi : m < i := lt_of_not_ge him
      have hcoeff : (hA.eigenvectorBasis hn).repr x (Fin.rev m) = 0 := by
        have hmem : ∀ y ∈ VA, (hA.eigenvectorBasis hn).repr y (Fin.rev m) = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨p, rfl⟩
            change bA.repr (bA (Fin.rev (idxA p))) (Fin.rev m) = 0
            rw [bA.repr_apply_apply, bA.orthonormal.inner_eq_zero]
            intro heq
            have : i.1 + p.1 = m.1 := congrArg Fin.val (Fin.rev_injective heq.symm)
            omega
          · simp
          · intro u v _ _ hu hv; simp [hu, hv]
          · intro c u _ hu; simp [hu]
        exact hmem x hxVA
      simp [hcoeff]
  have hxB : eigenvaluesAsc hB hn j ≤ rayleigh B x := by
    have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    rw [rayleigh, le_div_iff₀ hx2, spectral_inner_eq_asc hB hn x, norm_sq_asc hB hn x,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hjm : j ≤ m
    · exact mul_le_mul_of_nonneg_right (eigenvaluesAsc_monotone hB hn hjm) (sq_nonneg _)
    · have hmj : m < j := lt_of_not_ge hjm
      have hcoeff : (hB.eigenvectorBasis hn).repr x (Fin.rev m) = 0 := by
        have hmem : ∀ y ∈ VB, (hB.eigenvectorBasis hn).repr y (Fin.rev m) = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨p, rfl⟩
            change bB.repr (bB (Fin.rev (idxB p))) (Fin.rev m) = 0
            rw [bB.repr_apply_apply, bB.orthonormal.inner_eq_zero]
            intro heq
            have : j.1 + p.1 = m.1 := congrArg Fin.val (Fin.rev_injective heq.symm)
            omega
          · simp
          · intro u v _ _ hu hv; simp [hu, hv]
          · intro c u _ hu; simp [hu]
        exact hmem x hxVB
      simp [hcoeff]
  have hxC : rayleigh (A + B) x ≤ eigenvaluesAsc (hA.add hB) hn ⟨i.1 + j.1, hij⟩ := by
    have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    rw [rayleigh, div_le_iff₀ hx2, spectral_inner_eq_asc (hA.add hB) hn x,
      norm_sq_asc (hA.add hB) hn x, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hmij : m ≤ ⟨i.1 + j.1, hij⟩
    · exact mul_le_mul_of_nonneg_right (eigenvaluesAsc_monotone (hA.add hB) hn hmij) (sq_nonneg _)
    · have hijm : i.1 + j.1 < m.1 := Fin.lt_def.mp (lt_of_not_ge hmij)
      have hcoeff : ((hA.add hB).eigenvectorBasis hn).repr x (Fin.rev m) = 0 := by
        have hmem : ∀ y ∈ WC, ((hA.add hB).eigenvectorBasis hn).repr y (Fin.rev m) = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨p, rfl⟩
            change bC.repr (bC (Fin.rev (idxC p))) (Fin.rev m) = 0
            rw [bC.repr_apply_apply, bC.orthonormal.inner_eq_zero]
            intro heq
            have : p.1 = m.1 := congrArg Fin.val (Fin.rev_injective heq.symm)
            omega
          · simp
          · intro u v _ _ hu hv; simp [hu, hv]
          · intro c u _ hu; simp [hu]
        exact hmem x hxWC
      simp [hcoeff]
  have hadd : rayleigh (A + B) x = rayleigh A x + rayleigh B x := by
    simp only [rayleigh, LinearMap.add_apply, inner_add_left, map_add, add_div]
  linarith

end Operator

section Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]

/-- Eigenvalues of a Hermitian matrix `A` sorted in nondecreasing order
`λ_0 ≤ λ_1 ≤ ... ≤ λ_{|m|-1}`. -/
noncomputable def matrixEigenvaluesAsc {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card m)) : ℝ :=
  eigenvaluesAsc (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    finrank_euclideanSpace k

/-- **Courant-Fischer-Weyl min-max theorem for Hermitian matrices**. -/
public theorem matrix_courant_fischer_min_max {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card m)) :
    matrixEigenvaluesAsc hA k =
      ⨅ W : {W : Submodule 𝕜 (EuclideanSpace 𝕜 m) // Module.finrank 𝕜 W = k.1 + 1},
        ⨆ x : {x : W.1 // (x : EuclideanSpace 𝕜 m) ≠ 0},
          rayleigh (Matrix.toEuclideanLin A) x :=
  courant_fischer_min_max (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    finrank_euclideanSpace k

/-- **Courant-Fischer-Weyl max-min theorem for Hermitian matrices**. -/
public theorem matrix_courant_fischer_max_min {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card m)) :
    matrixEigenvaluesAsc hA k =
      ⨆ W : {W : Submodule 𝕜 (EuclideanSpace 𝕜 m) //
        Module.finrank 𝕜 W = Fintype.card m - k.1},
        ⨅ x : {x : W.1 // (x : EuclideanSpace 𝕜 m) ≠ 0},
          rayleigh (Matrix.toEuclideanLin A) x :=
  courant_fischer_max_min (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    finrank_euclideanSpace k

/-- **Weyl's monotonicity theorem for Hermitian matrices**: if `A` and `B` are Hermitian
matrices with `∀ x, Re ⟪toEuclideanLin A x, x⟫ ≤ Re ⟪toEuclideanLin B x, x⟫`,
then `λ_k(A) ≤ λ_k(B)`. -/
public theorem matrix_weyl_monotonicity {A B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : ∀ x : EuclideanSpace 𝕜 m,
      RCLike.re ⟪Matrix.toEuclideanLin A x, x⟫_𝕜 ≤
        RCLike.re ⟪Matrix.toEuclideanLin B x, x⟫_𝕜)
    (k : Fin (Fintype.card m)) :
    matrixEigenvaluesAsc hA k ≤ matrixEigenvaluesAsc hB k :=
  weyl_monotonicity (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace hAB k

end Matrix

end CourantFischerMinMax
