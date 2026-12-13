/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Foster's Theorem

This file formalizes Foster's theorem on the sum of effective resistances across the edges
of a finite connected undirected simple graph with positive edge conductances.

## Main Definitions

* `FosterTheorem.edgeOuter`: the rank-1 matrix `(e_u - e_v)(e_u - e_v)ᵀ` for `e = s(u, v)`.
* `FosterTheorem.laplacian`: the weighted graph Laplacian `L = ∑ e ∈ G.edgeFinset, c e • edgeOuter e`.
* `FosterTheorem.laplacianPinverse`: the Moore-Penrose pseudoinverse `L⁺` via the spectral theorem.
* `FosterTheorem.effectiveResistance`: `R_eff(e) = (e_u - e_v) ⬝ᵥ L⁺ *ᵥ (e_u - e_v)`.

## Main Results

* `FosterTheorem.trace_laplacianPinverse_mul_laplacian`: `Tr(L⁺ * L) = (Fintype.card V : ℝ) - 1`
  for a connected graph `G` with positive edge conductances.
* `FosterTheorem.foster_theorem`: `∑ e ∈ G.edgeFinset, c e * effectiveResistance G c e = (card V : ℝ) - 1`.
* `FosterTheorem.foster_theorem_unit`: for unit conductances `c = 1`,
  `∑ e ∈ G.edgeFinset, effectiveResistance G (fun _ => 1) e = (card V : ℝ) - 1`.
-/

@[expose] public section

namespace FosterTheorem

open scoped Matrix InnerProductSpace

section GraphDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The rank-1 matrix `(e_u - e_v)(e_u - e_v)ᵀ` associated with an unordered pair `e = s(u, v)`. -/
noncomputable def edgeOuter (e : Sym2 V) : Matrix V V ℝ :=
  Sym2.lift
    ⟨fun u v => Matrix.vecMulVec (Pi.single u (1 : ℝ) - Pi.single v 1)
        (Pi.single u (1 : ℝ) - Pi.single v 1),
      fun u v => by
        ext i j
        simp only [Matrix.vecMulVec_apply, Pi.sub_apply]
        ring⟩
    e

omit [Fintype V] in
lemma edgeOuter_mk (u v : V) :
    edgeOuter (s(u, v)) =
      Matrix.vecMulVec (Pi.single u (1 : ℝ) - Pi.single v 1)
        (Pi.single u (1 : ℝ) - Pi.single v 1) :=
  rfl

/-- The weighted graph Laplacian `L = ∑ e ∈ G.edgeFinset, c e • edgeOuter e`. -/
noncomputable def laplacian (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    Matrix V V ℝ :=
  ∑ e ∈ G.edgeFinset, c e • edgeOuter e

lemma laplacian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    (laplacian G c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [laplacian, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeOuter_mk, Matrix.vecMulVec_apply]
    ring

/-- The Moore-Penrose pseudoinverse `L⁺` of the weighted Laplacian, obtained by inverting
nonzero eigenvalues in its orthonormal eigenbasis. -/
noncomputable def laplacianPinverse (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    Matrix V V ℝ :=
  let hL := laplacian_isHermitian G c
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  let μ : V → ℝ := fun k => if hL.eigenvalues k = 0 then 0 else (hL.eigenvalues k)⁻¹
  U * Matrix.diagonal μ * star U

/-- The effective resistance across an edge `e = s(u, v)` in `(G, c)`. -/
noncomputable def effectiveResistance (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ)
    (e : Sym2 V) : ℝ :=
  Sym2.lift
    ⟨fun u v => (Pi.single u (1 : ℝ) - Pi.single v 1) ⬝ᵥ
        (laplacianPinverse G c *ᵥ (Pi.single u (1 : ℝ) - Pi.single v 1)),
      fun u v => by
        dsimp only
        have hneg : (Pi.single v (1 : ℝ) : V → ℝ) - Pi.single u (1 : ℝ) =
            -((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ)) := by
          ext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
        rw [hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]⟩
    e

lemma effectiveResistance_mk (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) (u v : V) :
    effectiveResistance G c (s(u, v)) =
      (Pi.single u (1 : ℝ) - Pi.single v 1) ⬝ᵥ
        (laplacianPinverse G c *ᵥ (Pi.single u (1 : ℝ) - Pi.single v 1)) :=
  rfl

end GraphDefs

section Proofs

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma quad_edgeOuter (w : V → ℝ) (u v : V) :
    w ⬝ᵥ (edgeOuter (s(u, v)) *ᵥ w) = (w u - w v) ^ 2 := by
  have h1 : w ⬝ᵥ (Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)) = w u - w v := by
    simp [dotProduct, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  have h2 : (Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)) ⬝ᵥ w = w u - w v := by
    simp [dotProduct, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]
  have hdot : w ⬝ᵥ (edgeOuter (s(u, v)) *ᵥ w) =
      (w ⬝ᵥ (Pi.single u (1 : ℝ) - Pi.single v 1)) *
        ((Pi.single u (1 : ℝ) - Pi.single v 1) ⬝ᵥ w) := by
    simp only [edgeOuter_mk, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, mul_assoc,
      ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul]
  rw [hdot, h1, h2, sq]

private lemma trace_mul_edgeOuter (A : Matrix V V ℝ) (e : Sym2 V) :
    Matrix.trace (A * edgeOuter e) =
      Sym2.lift
        ⟨fun u v => (Pi.single u (1 : ℝ) - Pi.single v 1) ⬝ᵥ
            (A *ᵥ (Pi.single u (1 : ℝ) - Pi.single v 1)),
          fun u v => by
            dsimp only
            have hneg : (Pi.single v (1 : ℝ) : V → ℝ) - Pi.single u (1 : ℝ) =
                -((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ)) := by
              ext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
            rw [hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]⟩
        e := by
  induction e using Sym2.ind with
  | _ u v =>
    change Matrix.trace (A * edgeOuter (s(u, v))) =
      (Pi.single u (1 : ℝ) - Pi.single v 1) ⬝ᵥ
        (A *ᵥ (Pi.single u (1 : ℝ) - Pi.single v 1))
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, edgeOuter_mk,
      Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma laplacian_mulVec_const (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    laplacian G c *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  ext i
  simp only [laplacian, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeOuter_mk, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
      Pi.sub_apply, mul_assoc, ← Finset.mul_sum]
    have hsum : (∑ x : V, ((Pi.single u (1 : ℝ) : V → ℝ) x -
        (Pi.single v (1 : ℝ) : V → ℝ) x) * (1 : ℝ)) = 0 := by
      simp [Pi.single_apply, Finset.sum_sub_distrib]
    rw [hsum, mul_zero, mul_zero]

private lemma laplacian_ker_const (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ)
    (hconn : G.Connected) (hc : ∀ e ∈ G.edgeFinset, 0 < c e)
    (w : V → ℝ) (hw : laplacian G c *ᵥ w = 0) : ∀ u v : V, w u = w v := by
  have hquad : w ⬝ᵥ (laplacian G c *ᵥ w) = 0 := by rw [hw, dotProduct_zero]
  have hsum : ∑ e ∈ G.edgeFinset,
      c e * (w ⬝ᵥ (edgeOuter e *ᵥ w)) = 0 := by
    rw [← hquad]
    simp only [laplacian, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
      dotProduct_smul, smul_eq_mul]
  have hterm_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ c e * (w ⬝ᵥ (edgeOuter e *ᵥ w)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [quad_edgeOuter]
      exact mul_nonneg (hc s(u, v) he).le (sq_nonneg _)
  have hterm_zero : ∀ e ∈ G.edgeFinset, c e * (w ⬝ᵥ (edgeOuter e *ᵥ w)) = 0 :=
    fun e he => (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum e he
  have hadj : ∀ u v : V, G.Adj u v → w u = w v := by
    intro u v huv
    have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
    have hz := hterm_zero s(u, v) he
    rw [quad_edgeOuter] at hz
    rcases mul_eq_zero.mp hz with hc0 | hsq0
    · exact absurd hc0 (hc s(u, v) he).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  intro u v
  obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => rfl
  | @cons a b d hab _ ih => exact (hadj a b hab).trans ih

/-- For a connected graph `G` with positive edge conductances `c`,
`Tr(L⁺ * L) = (Fintype.card V : ℝ) - 1`. -/
public theorem trace_laplacianPinverse_mul_laplacian [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ)
    (hconn : G.Connected) (hc : ∀ e ∈ G.edgeFinset, 0 < c e) :
    Matrix.trace (laplacianPinverse G c * laplacian G c) = (Fintype.card V : ℝ) - 1 := by
  let hL := laplacian_isHermitian G c
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  let μ : V → ℝ := fun k => if hL.eigenvalues k = 0 then 0 else (hL.eigenvalues k)⁻¹
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hL_spec : laplacian G c = U * Matrix.diagonal hL.eigenvalues * star U := by
    have hs := hL.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_id,
      Function.id_comp, Matrix.star_eq_conjTranspose] using hs
  have hprod : laplacianPinverse G c * laplacian G c =
      U * Matrix.diagonal (fun k => μ k * hL.eigenvalues k) * star U := by
    conv_lhs => rhs; rw [hL_spec]
    dsimp only [laplacianPinverse]
    calc (U * Matrix.diagonal μ * star U) * (U * Matrix.diagonal hL.eigenvalues * star U)
        = U * Matrix.diagonal μ * ((star U * U) * Matrix.diagonal hL.eigenvalues) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal μ * Matrix.diagonal hL.eigenvalues) * star U := by
          rw [hU_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => μ k * hL.eigenvalues k) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
  rw [hprod, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal]
  have hmul_val : ∀ k : V, μ k * hL.eigenvalues k =
      if hL.eigenvalues k = 0 then 0 else 1 := by
    intro k
    by_cases hk : hL.eigenvalues k = 0
    · simp [μ, hk]
    · simp [μ, hk]
  simp_rw [hmul_val]
  have hker_one : ∃ k₀ : V, hL.eigenvalues k₀ = 0 ∧
      ∀ k : V, hL.eigenvalues k = 0 → k = k₀ := by
    let b := hL.eigenvectorBasis
    have hex_zero : ∃ k₀ : V, hL.eigenvalues k₀ = 0 := by
      by_contra hnone
      push Not at hnone
      let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ => (1 : ℝ))
      have hL_ones : laplacian G c *ᵥ (fun _ => (1 : ℝ)) = 0 := laplacian_mulVec_const G c
      have h_ne : ones ≠ 0 := by
        intro h0
        have := congrFun (congrArg WithLp.ofLp h0) (Classical.arbitrary V)
        simp [ones] at this
      have hrepr_ne : ∃ k : V, b.repr ones k ≠ 0 := by
        by_contra hall
        push Not at hall
        apply h_ne
        rw [← b.sum_repr ones]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [hall k]
      obtain ⟨k, hk⟩ := hrepr_ne
      have hzero_k : hL.eigenvalues k * b.repr ones k = 0 := by
        have hdot : (⇑(b k)) ⬝ᵥ (laplacian G c *ᵥ (fun _ => (1 : ℝ))) = 0 := by
          rw [hL_ones, dotProduct_zero]
        have hsym : (⇑(b k)) ⬝ᵥ (laplacian G c *ᵥ (fun _ => (1 : ℝ))) =
            (laplacian G c *ᵥ ⇑(b k)) ⬝ᵥ (fun _ => (1 : ℝ)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          have hT : (laplacian G c)ᵀ = laplacian G c := by
            have := laplacian_isHermitian G c
            rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
          rw [hT, dotProduct_comm]
        rw [hsym, hL.mulVec_eigenvectorBasis k, smul_dotProduct, smul_eq_mul] at hdot
        have hbk_dot : (⇑(b k)) ⬝ᵥ (fun _ => (1 : ℝ)) = b.repr ones k := by
          rw [b.repr_apply_apply]
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ones]
        rwa [hbk_dot] at hdot
      rcases mul_eq_zero.mp hzero_k with hlam | hc0
      · exact hnone k hlam
      · exact hk hc0
    obtain ⟨k₀, hk₀⟩ := hex_zero
    refine ⟨k₀, hk₀, fun k hk => ?_⟩
    have hconst₀ : ∀ u v : V, b k₀ u = b k₀ v := by
      apply laplacian_ker_const G c hconn hc
      rw [hL.mulVec_eigenvectorBasis k₀, hk₀, zero_smul]
    have hconst : ∀ u v : V, b k u = b k v := by
      apply laplacian_ker_const G c hconn hc
      rw [hL.mulVec_eigenvectorBasis k, hk, zero_smul]
    by_contra hne
    have hinner : ⟪b k₀, b k⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (Ne.symm hne)
    have hinner' : ⟪b k₀, b k⟫_ℝ =
        (Fintype.card V : ℝ) * (b k (Classical.arbitrary V) * b k₀ (Classical.arbitrary V)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      calc ∑ x : V, b k x * b k₀ x
          = ∑ _x : V, b k (Classical.arbitrary V) * b k₀ (Classical.arbitrary V) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hconst x (Classical.arbitrary V), hconst₀ x (Classical.arbitrary V)]
        _ = (Fintype.card V : ℝ) * (b k (Classical.arbitrary V) * b k₀ (Classical.arbitrary V)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [hinner'] at hinner
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hinner).resolve_left hcard) with h0 | h0
    · have hnorm := b.orthonormal.1 k
      have hzero : b k = 0 := by
        ext x
        rw [hconst x (Classical.arbitrary V), h0]
        rfl
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    · have hnorm := b.orthonormal.1 k₀
      have hzero : b k₀ = 0 := by
        ext x
        rw [hconst₀ x (Classical.arbitrary V), h0]
        rfl
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
  obtain ⟨k₀, hk₀, huniq⟩ := hker_one
  have hsum_ite : ∑ k : V, (if hL.eigenvalues k = 0 then (0 : ℝ) else 1) =
      ∑ k : V, if k = k₀ then (0 : ℝ) else 1 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = k₀
    · subst hk; simp [hk₀]
    · have hne0 : hL.eigenvalues k ≠ 0 := fun h => hk (huniq k h)
      simp [hk, hne0]
  have hsub : ∀ k : V, (if k = k₀ then (0 : ℝ) else 1) = 1 - (if k = k₀ then 1 else 0) :=
    fun k => by split_ifs <;> ring
  rw [hsum_ite]
  simp [hsub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, Finset.card_univ]

/-- **Foster's theorem** (Q5473576): for a finite connected simple graph `G` on `n ≥ 1`
vertices with positive edge conductances `c`,
`∑ e ∈ G.edgeFinset, c e * effectiveResistance G c e = (Fintype.card V : ℝ) - 1`. -/
public theorem foster_theorem [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ)
    (hconn : G.Connected) (hc : ∀ e ∈ G.edgeFinset, 0 < c e) :
    ∑ e ∈ G.edgeFinset, c e * effectiveResistance G c e = (Fintype.card V : ℝ) - 1 := by
  have hterm : ∀ e : Sym2 V,
      c e * effectiveResistance G c e =
        Matrix.trace (laplacianPinverse G c * (c e • edgeOuter e)) := by
    intro e
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_edgeOuter]
    congr 1
  simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.mul_sum]
  exact trace_laplacianPinverse_mul_laplacian G c hconn hc

/-- **Foster's theorem for unit resistors**: when every edge has conductance `1`,
the sum of effective resistances over all edges equals `n - 1`. -/
public theorem foster_theorem_unit [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ∑ e ∈ G.edgeFinset, effectiveResistance G (fun _ => 1) e = (Fintype.card V : ℝ) - 1 := by
  simpa only [one_mul] using foster_theorem G (fun _ => 1) hconn (fun _ _ => one_pos)

end Proofs

end FosterTheorem
