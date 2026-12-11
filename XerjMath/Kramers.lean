module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Kramers' Degeneracy Theorem

This file formalizes **Kramers' degeneracy theorem** (1930) from quantum mechanics and operator
theory: if a time-reversal operator `T` on a complex inner product space `H` is antiunitary
(`T : H →ₛₗᵢ[starRingEnd ℂ] H`) and satisfies `T² = -1` (as holds for systems with half-integer
total spin), then every energy eigenspace corresponding to a real eigenvalue of a `T`-commuting
Hamiltonian `H_op` has even dimension (every energy level is at least doubly degenerate).

## Main results

* `Kramers.inner_map_map`: an antiunitary operator `T : H →ₛₗᵢ[starRingEnd ℂ] H` satisfies
  `inner ℂ (T x) (T y) = inner ℂ y x` (equivalently `starRingEnd ℂ (inner ℂ x y)`).
* `Kramers.inner_self_apply_eq_zero`: if `∀ x, T (T x) = -x`, then `inner ℂ x (T x) = 0` for all `x`.
* `Kramers.even_finrank_of_invariant`: every finite-dimensional `T`-invariant `ℂ`-subspace of `H`
  has even complex dimension.
* `Kramers.even_finrank_space`: any finite-dimensional complex inner product space admitting an
  antiunitary `T` with `T² = -1` has even complex dimension.
* `Kramers.kramers_degeneracy`: if `H_op : H →ₗ[ℂ] H` commutes with `T`, then for every real
  eigenvalue `E : ℝ`, the eigenspace `LinearMap.ker (H_op - (E : ℂ) • LinearMap.id)` is
  `T`-invariant and (when finite-dimensional) has even complex dimension.
* `Kramers.kramers_degeneracy_eigenspace`: the same result stated for
  `Module.End.eigenspace H_op (E : ℂ)`.
* `Kramers.kramers_partner`: every nonzero eigenvector `ψ` with real eigenvalue `E : ℝ` has a
  nonzero orthogonal Kramers partner `T ψ` with the same eigenvalue `E`, linearly independent
  from `ψ`.
-/

public section

namespace Kramers

open scoped ComplexInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An antiunitary operator `T : H →ₛₗᵢ[starRingEnd ℂ] H` conjugates inner products:
`inner ℂ (T x) (T y) = inner ℂ y x`. -/
theorem inner_map_map (T : H →ₛₗᵢ[starRingEnd ℂ] H) (x y : H) :
    inner ℂ (T x) (T y) = inner ℂ y x := by
  have hpol₁ := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (T x) (T y)
  have hpol₂ := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) y x
  have h1 : ‖T x + T y‖ = ‖y + x‖ := by
    rw [← map_add, T.norm_map, add_comm]
  have h2 : ‖T x - T y‖ = ‖y - x‖ := by
    rw [← map_sub, T.norm_map, norm_sub_rev]
  have hI : Complex.I • T y = -T (Complex.I • y) := by
    rw [map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]
  have h3 : ‖T x - Complex.I • T y‖ = ‖y - Complex.I • x‖ := by
    rw [hI, sub_neg_eq_add, ← map_add, T.norm_map]
    calc ‖x + Complex.I • y‖
        = ‖Complex.I • (x + Complex.I • y)‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ = ‖-(y - Complex.I • x)‖ := by
          congr 1
          rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub]
          abel
      _ = ‖y - Complex.I • x‖ := norm_neg _
  have h4 : ‖T x + Complex.I • T y‖ = ‖y + Complex.I • x‖ := by
    rw [hI, ← sub_eq_add_neg, ← map_sub, T.norm_map]
    calc ‖x - Complex.I • y‖
        = ‖Complex.I • (x - Complex.I • y)‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ = ‖y + Complex.I • x‖ := by
          congr 1
          rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  rw [hpol₁, hpol₂]
  simp only [RCLike.I_to_complex, h1, h2, h3, h4]

/-- Equivalent conjugate form of `inner_map_map`:
`inner ℂ (T x) (T y) = starRingEnd ℂ (inner ℂ x y)`. -/
theorem inner_map_map_conj (T : H →ₛₗᵢ[starRingEnd ℂ] H) (x y : H) :
    inner ℂ (T x) (T y) = starRingEnd ℂ (inner ℂ x y) := by
  rw [inner_map_map, inner_conj_symm]

/-- **Kramers orthogonality lemma**: if `T` is antiunitary and `T² = -1`, then every vector `x`
is orthogonal to `T x`. -/
theorem inner_self_apply_eq_zero (T : H →ₛₗᵢ[starRingEnd ℂ] H)
    (hT : ∀ x : H, T (T x) = -x) (x : H) :
    inner ℂ x (T x) = 0 := by
  have h1 : inner ℂ (T (T x)) (T x) = inner ℂ x (T x) := inner_map_map T (T x) x
  rw [hT x, inner_neg_left] at h1
  have h2 : inner ℂ x (T x) + inner ℂ x (T x) = 0 := by
    calc inner ℂ x (T x) + inner ℂ x (T x)
        = -inner ℂ x (T x) + inner ℂ x (T x) := by rw [h1]
      _ = 0 := neg_add_cancel _
  rw [← two_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For any nonzero `x : H`, `x` and `T x` are `ℂ`-linearly independent. -/
theorem linearIndependent_pair (T : H →ₛₗᵢ[starRingEnd ℂ] H)
    (hT : ∀ x : H, T (T x) = -x) {x : H} (hx : x ≠ 0) :
    LinearIndependent ℂ ![x, T x] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have horth : inner ℂ x (T x) = 0 := inner_self_apply_eq_zero T hT x
  have horth' : inner ℂ (T x) x = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hTx : T x ≠ 0 := by
    intro h0
    have := T.norm_map x
    rw [h0, norm_zero] at this
    exact hx (norm_eq_zero.mp this.symm)
  fin_cases i
  · have hinner : inner ℂ x (g 0 • x + g 1 • T x) = 0 := by rw [hg, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, horth, mul_zero, add_zero] at hinner
    exact (mul_eq_zero.mp hinner).resolve_right (inner_self_ne_zero.mpr hx)
  · have hinner : inner ℂ (T x) (g 0 • x + g 1 • T x) = 0 := by rw [hg, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, horth', mul_zero, zero_add] at hinner
    exact (mul_eq_zero.mp hinner).resolve_right (inner_self_ne_zero.mpr hTx)

private lemma even_finrank_of_invariant_aux (T : H →ₛₗᵢ[starRingEnd ℂ] H)
    (hT : ∀ x : H, T (T x) = -x) :
    ∀ n : ℕ, ∀ W : Submodule ℂ H, [FiniteDimensional ℂ W] →
      (∀ x ∈ W, T x ∈ W) → Module.finrank ℂ W = n → Even n := by
  intro n
  refine Nat.strong_induction_on n fun n ih W _ hW hdim => ?_
  by_cases hn : n = 0
  · rw [hn]; exact ⟨0, rfl⟩
  · have hpos : 0 < Module.finrank ℂ W := by omega
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    let P : Submodule ℂ H := Submodule.span ℂ ({x, T x} : Set H)
    have hPW : P ≤ W := by
      rw [Submodule.span_le]
      rintro y (rfl | rfl)
      · exact hxW
      · exact hW x hxW
    have hP_fin : FiniteDimensional ℂ P := FiniteDimensional.of_injective
      (Submodule.inclusion hPW) (Submodule.inclusion_injective hPW)
    have hP_dim : Module.finrank ℂ P = 2 := by
      have hli := linearIndependent_pair T hT hx0
      have hrange : Set.range ![x, T x] = ({x, T x} : Set H) := by
        ext y
        simp [or_comm]
      have hP_eq : P = Submodule.span ℂ (Set.range ![x, T x]) := congrArg (Submodule.span ℂ) hrange.symm
      rw [hP_eq, finrank_span_eq_card hli, Fintype.card_fin]
    let W' : Submodule ℂ H := W ⊓ Pᗮ
    have hW'_le : W' ≤ W := inf_le_left
    have hW'_fin : FiniteDimensional ℂ W' := FiniteDimensional.of_injective
      (Submodule.inclusion hW'_le) (Submodule.inclusion_injective hW'_le)
    have hW'_inv : ∀ w ∈ W', T w ∈ W' := by
      intro w ⟨hwW, hwP⟩
      refine ⟨hW w hwW, ?_⟩
      change T w ∈ Pᗮ
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hx_mem : x ∈ P := Submodule.subset_span (Set.mem_insert _ _)
      have hTx_mem : T x ∈ P := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      have hwx : inner ℂ x w = 0 := hwP x hx_mem
      have hwTx : inner ℂ (T x) w = 0 := hwP (T x) hTx_mem
      have hTxTw : inner ℂ (T x) (T w) = 0 := by
        rw [inner_map_map, ← inner_conj_symm, hwx, map_zero]
      have hxTw : inner ℂ x (T w) = 0 := by
        have h1 := inner_map_map T (T w) x
        rw [hT w, inner_neg_left] at h1
        rw [← h1, neg_eq_zero, ← inner_conj_symm, hwTx, map_zero]
      rw [Submodule.mem_span_pair] at hu
      obtain ⟨a, b, rfl⟩ := hu
      rw [inner_add_left, inner_smul_left, inner_smul_left, hxTw, hTxTw, mul_zero, mul_zero,
        add_zero]
    have hsup : W' ⊔ P = W := by
      apply le_antisymm
      · exact sup_le hW'_le hPW
      · intro w hwW
        have : CompleteSpace P := FiniteDimensional.completeSpace ℂ P
        have : P.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace P
        let p : H := P.starProjection w
        have hpP : p ∈ P := Submodule.starProjection_apply_mem P w
        have hw_sub_W : w - p ∈ W := W.sub_mem hwW (hPW hpP)
        have hw_sub_orth : w - p ∈ Pᗮ := Submodule.sub_starProjection_mem_orthogonal w
        have hdecomp : w = (w - p) + p := (sub_add_cancel w p).symm
        rw [hdecomp]
        exact Submodule.add_mem_sup ⟨hw_sub_W, hw_sub_orth⟩ hpP
    have hinf : W' ⊓ P = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨⟨_, hwP⟩, hwP'⟩
      have hmem : w ∈ P ⊓ Pᗮ := ⟨hwP', hwP⟩
      rwa [Submodule.inf_orthogonal_eq_bot] at hmem
    have hfin_eq := Submodule.finrank_sup_add_finrank_inf_eq W' P
    rw [hsup, hinf, finrank_bot, add_zero, hdim, hP_dim] at hfin_eq
    have hlt : Module.finrank ℂ W' < n := by omega
    have heven' : Even (Module.finrank ℂ W') := ih _ hlt W' hW'_inv rfl
    have hn_eq : n = Module.finrank ℂ W' + 2 := by omega
    rw [hn_eq]
    exact heven'.add even_two

/-- **Even dimension of `T`-invariant subspaces**: every finite-dimensional `ℂ`-subspace `W` of
`H` invariant under an antiunitary operator `T` with `T² = -1` has even complex dimension. -/
theorem even_finrank_of_invariant (T : H →ₛₗᵢ[starRingEnd ℂ] H)
    (hT : ∀ x : H, T (T x) = -x) (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (hW : ∀ x ∈ W, T x ∈ W) :
    Even (Module.finrank ℂ W) :=
  even_finrank_of_invariant_aux T hT (Module.finrank ℂ W) W hW rfl

/-- Any finite-dimensional complex inner product space admitting an antiunitary operator `T`
with `T² = -1` has even complex dimension. -/
theorem even_finrank_space (T : H →ₛₗᵢ[starRingEnd ℂ] H)
    (hT : ∀ x : H, T (T x) = -x) [FiniteDimensional ℂ H] :
    Even (Module.finrank ℂ H) := by
  have htop : Even (Module.finrank ℂ (⊤ : Submodule ℂ H)) :=
    even_finrank_of_invariant T hT ⊤ (fun _ _ => trivial)
  rwa [finrank_top] at htop

/-- If a `ℂ`-linear operator `H_op` commutes with an antiunitary operator `T`, then the eigenspace
`LinearMap.ker (H_op - (E : ℂ) • LinearMap.id)` of any real eigenvalue `E : ℝ` is `T`-invariant. -/
theorem eigenspace_ker_invariant (T : H →ₛₗᵢ[starRingEnd ℂ] H)
    (H_op : H →ₗ[ℂ] H) (hcomm : ∀ x : H, H_op (T x) = T (H_op x)) (E : ℝ) :
    ∀ x ∈ LinearMap.ker (H_op - (E : ℂ) • LinearMap.id),
      T x ∈ LinearMap.ker (H_op - (E : ℂ) • LinearMap.id) := by
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hx ⊢
  rw [hcomm x, hx, map_smulₛₗ, Complex.conj_ofReal]

/-- **Kramers' degeneracy theorem**: if a `ℂ`-linear operator `H_op : H →ₗ[ℂ] H` commutes with an
antiunitary operator `T` satisfying `T² = -1`, then for every real eigenvalue `E : ℝ`, any
finite-dimensional eigenspace `LinearMap.ker (H_op - (E : ℂ) • LinearMap.id)` has even complex
dimension. -/
theorem kramers_degeneracy (T : H →ₛₗᵢ[starRingEnd ℂ] H)
    (hT : ∀ x : H, T (T x) = -x)
    (H_op : H →ₗ[ℂ] H) (hcomm : ∀ x : H, H_op (T x) = T (H_op x)) (E : ℝ)
    [FiniteDimensional ℂ (LinearMap.ker (H_op - (E : ℂ) • LinearMap.id))] :
    Even (Module.finrank ℂ (LinearMap.ker (H_op - (E : ℂ) • LinearMap.id))) :=
  even_finrank_of_invariant T hT _ (eigenspace_ker_invariant T H_op hcomm E)

/-- **Kramers' degeneracy theorem** stated for Mathlib's `Module.End.eigenspace H_op (E : ℂ)`. -/
theorem kramers_degeneracy_eigenspace (T : H →ₛₗᵢ[starRingEnd ℂ] H)
    (hT : ∀ x : H, T (T x) = -x)
    (H_op : Module.End ℂ H) (hcomm : ∀ x : H, H_op (T x) = T (H_op x)) (E : ℝ)
    [FiniteDimensional ℂ (Module.End.eigenspace H_op (E : ℂ))] :
    Even (Module.finrank ℂ (Module.End.eigenspace H_op (E : ℂ))) :=
  even_finrank_of_invariant T hT (Module.End.eigenspace H_op (E : ℂ)) (fun x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hcomm x, hx, map_smulₛₗ, Complex.conj_ofReal])

/-- **Kramers partner theorem**: every nonzero eigenvector `ψ` of a `T`-commuting operator `H_op`
with real eigenvalue `E : ℝ` has a nonzero orthogonal partner `T ψ` with the same eigenvalue `E`,
linearly independent from `ψ`. -/
theorem kramers_partner (T : H →ₛₗᵢ[starRingEnd ℂ] H)
    (hT : ∀ x : H, T (T x) = -x)
    (H_op : H →ₗ[ℂ] H) (hcomm : ∀ x : H, H_op (T x) = T (H_op x))
    {E : ℝ} {ψ : H} (hψ : ψ ≠ 0) (heig : H_op ψ = (E : ℂ) • ψ) :
    T ψ ≠ 0 ∧ H_op (T ψ) = (E : ℂ) • T ψ ∧ inner ℂ ψ (T ψ) = 0 ∧
      LinearIndependent ℂ ![ψ, T ψ] := by
  refine ⟨?_, ?_, inner_self_apply_eq_zero T hT ψ, linearIndependent_pair T hT hψ⟩
  · intro h0
    have := T.norm_map ψ
    rw [h0, norm_zero] at this
    exact hψ (norm_eq_zero.mp this.symm)
  · rw [hcomm ψ, heig, map_smulₛₗ, Complex.conj_ofReal]

end Kramers

end
