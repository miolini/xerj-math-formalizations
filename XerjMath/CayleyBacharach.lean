module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cayley-Bacharach theorem

This file proves the Cayley-Bacharach theorem (`Q4455043` in the Xerj Math observatory / Mathlib
1000+ list) over an arbitrary field `K`:

* `CayleyBacharach.polySpace`: the `K`-vector space of bivariate polynomials of total degree `≤ d`.
* `CayleyBacharach.finrank_polySpace`, `CayleyBacharach.finrank_polySpace_three`:
  `dim_K(polySpace d) = (d + 1) * (d + 2) / 2`, and `dim_K(polySpace 3) = 10`.
* `CayleyBacharach.evalMap`: evaluation linear map on a finite tuple of points in `K²`.
* `CayleyBacharach.cayley_bacharach_general`: general dimension-count Cayley-Bacharach theorem.
* `CayleyBacharach.ker_eval_cubic_eq_span`, `CayleyBacharach.cayley_bacharach_cubic`:
  for 9 points that are common zeros of two linearly independent cubics `F, G` such that the
  first 8 points impose independent conditions on cubics (evaluation map has rank 8),
  `ker(eval_{P₁..P₈}) = span {F, G}` and every cubic vanishing on `P₁, ..., P₈` vanishes on `P₉`.
-/

@[expose] public section

namespace CayleyBacharach

noncomputable section

open Finset MvPolynomial

/-- The `K`-subspace of bivariate polynomials `MvPolynomial (Fin 2) K` of total degree `≤ d`. -/
def polySpace (K : Type*) [Field K] (d : ℕ) : Submodule K (MvPolynomial (Fin 2) K) where
  carrier := { P | P.totalDegree ≤ d }
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := (totalDegree_add P Q).trans (max_le hP hQ)
  smul_mem' c {P} hP := (totalDegree_smul_le c P).trans hP

private def monomIdx (d : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion fun k =>
    (Finset.antidiagonal k).image fun p =>
      Finsupp.single 0 p.1 + Finsupp.single 1 p.2

private lemma mem_monomIdx_iff {d : ℕ} {e : Fin 2 →₀ ℕ} :
    e ∈ monomIdx d ↔ e 0 + e 1 ≤ d := by
  simp only [monomIdx, mem_biUnion, mem_range, mem_image, Finset.mem_antidiagonal]
  constructor
  · rintro ⟨k, hk, p, hp, rfl⟩
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    simp; omega
  · intro hle
    refine ⟨e 0 + e 1, Nat.lt_succ_of_le hle, (e 0, e 1), rfl, ?_⟩
    ext i
    fin_cases i <;> simp

private lemma card_monomIdx (d : ℕ) : (monomIdx d).card = (d + 1) * (d + 2) / 2 := by
  have h_disj : ∀ k ∈ Finset.range (d + 1), ∀ l ∈ Finset.range (d + 1), k ≠ l →
      Disjoint ((Finset.antidiagonal k).image fun p : ℕ × ℕ =>
          Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2)
        ((Finset.antidiagonal l).image fun p : ℕ × ℕ =>
          Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2) := by
    intro k _ l _ hkl
    rw [disjoint_left]
    intro e he₁ he₂
    rcases mem_image.mp he₁ with ⟨p₁, hp₁, rfl⟩
    rcases mem_image.mp he₂ with ⟨p₂, hp₂, heq⟩
    have h0 := Finsupp.ext_iff.mp heq 0
    have h1 := Finsupp.ext_iff.mp heq 1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h0 h1
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, add_zero, one_ne_zero, zero_add] at h0 h1
    rw [Finset.mem_antidiagonal] at hp₁ hp₂
    omega
  rw [monomIdx, card_biUnion]
  swap
  · intro k hk l hl hkl
    dsimp only [Function.onFun]
    exact h_disj k hk l hl hkl
  have h_inj : ∀ k : ℕ, Set.InjOn (fun p : ℕ × ℕ => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2)
      ↑(Finset.antidiagonal k) := by
    intro k p₁ _ p₂ _ heq
    have h0 := Finsupp.ext_iff.mp heq 0
    have h1 := Finsupp.ext_iff.mp heq 1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h0 h1
    simp only [↓reduceIte, zero_ne_one, add_zero, one_ne_zero, zero_add] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have h_sum : ∑ k ∈ Finset.range (d + 1),
      ((Finset.antidiagonal k).image fun p : ℕ × ℕ =>
        Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2).card =
      ∑ k ∈ Finset.range (d + 1), (k + 1) := by
    refine sum_congr rfl fun k _ => ?_
    rw [card_image_of_injOn (h_inj k), Finset.Nat.card_antidiagonal]
  rw [h_sum]
  clear h_disj h_sum
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have hdiv1 : 2 ∣ (d + 1) * (d + 2) := (Nat.even_mul_succ_self (d + 1)).two_dvd
    have hdiv2 : 2 ∣ (d + 1 + 1) * (d + 1 + 2) := (Nat.even_mul_succ_self (d + 2)).two_dvd
    have h1 : 2 * ((d + 1) * (d + 2) / 2) = (d + 1) * (d + 2) := Nat.mul_div_cancel' hdiv1
    have h2 : 2 * ((d + 1 + 1) * (d + 1 + 2) / 2) = (d + 1 + 1) * (d + 1 + 2) :=
      Nat.mul_div_cancel' hdiv2
    have h3 : (d + 1) * (d + 2) + 2 * (d + 1 + 1) = (d + 1 + 1) * (d + 1 + 2) := by ring
    omega

private lemma mem_polySpace_iff {K : Type*} [Field K] {d : ℕ} {P : MvPolynomial (Fin 2) K} :
    P ∈ polySpace K d ↔ ∀ e ∈ P.support, e ∈ monomIdx d := by
  change P.totalDegree ≤ d ↔ ∀ e ∈ P.support, e ∈ monomIdx d
  rw [MvPolynomial.totalDegree]
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun e _ => ?_
  rw [mem_monomIdx_iff]
  have hsum : e.sum (fun _ k => k) = e 0 + e 1 := by
    rw [Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two]
    · intro; rfl
  rw [hsum]

/-- The dimension of `polySpace K d` over `K` is `(d + 1) * (d + 2) / 2`. -/
theorem finrank_polySpace (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K (polySpace K d) = (d + 1) * (d + 2) / 2 := by
  let b : Module.Basis (monomIdx d) K (polySpace K d) := by
    refine Module.Basis.mk (v := fun e => ⟨monomial e.1 (1 : K), ?_⟩) ?_ ?_
    · rw [mem_polySpace_iff]
      intro e' he'
      have : e' = e.1 := mem_singleton.mp (MvPolynomial.support_monomial_subset he')
      exact this ▸ e.2
    · rw [linearIndependent_iff']
      intro s g hsum e he
      have hcoeff := congrArg (fun P : polySpace K d => P.1.coeff e.1) hsum
      simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
        AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        MvPolynomial.coeff_monomial, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply] at hcoeff
      rw [sum_eq_single e] at hcoeff
      · simpa using hcoeff
      · intro e' _ hne
        simp [Subtype.coe_ne_coe.mpr hne]
      · intro hnot
        exact absurd he hnot
    · intro P _
      have h_eq : P = ∑ e ∈ (monomIdx d).attach,
          P.1.coeff e.1 • ⟨monomial e.1 (1 : K), by
            rw [mem_polySpace_iff]
            intro e' he'
            have : e' = e.1 := mem_singleton.mp (MvPolynomial.support_monomial_subset he')
            exact this ▸ e.2⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, SetLike.val_smul]
        ext e'
        rw [MvPolynomial.coeff_sum]
        simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          MvPolynomial.coeff_monomial]
        by_cases he' : e' ∈ monomIdx d
        · rw [sum_eq_single ⟨e', he'⟩]
          · simp
          · intro b _ hne
            have hne' : b.1 ≠ e' := fun h => hne (Subtype.ext h)
            simp [hne']
          · intro hnot
            exact absurd (mem_attach _ ⟨e', he'⟩) hnot
        · rw [Finset.sum_eq_zero]
          · symm
            by_contra h0
            have hmem : e' ∈ P.1.support := MvPolynomial.mem_support_iff.mpr (Ne.symm h0)
            exact he' (mem_polySpace_iff.mp P.2 e' hmem)
          · intro b _
            have hne : b.1 ≠ e' := fun h => he' (h ▸ b.2)
            simp [hne]
      rw [h_eq]
      exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self e))
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe, card_monomIdx]

/-- The space of bivariate cubics `polySpace K 3` has dimension `10` over `K`. -/
theorem finrank_polySpace_three (K : Type*) [Field K] :
    Module.finrank K (polySpace K 3) = 10 := by
  rw [finrank_polySpace]

/-- Evaluation linear map from a subspace `V` of `MvPolynomial (Fin 2) K` to `Fin m → K` at
a tuple of points `pts : Fin m → (Fin 2 → K)`. -/
def evalMap {K : Type*} [Field K] (V : Submodule K (MvPolynomial (Fin 2) K)) {m : ℕ}
    (pts : Fin m → (Fin 2 → K)) : V →ₗ[K] (Fin m → K) where
  toFun P i := MvPolynomial.eval (pts i) P.1
  map_add' P Q := by ext i; simp
  map_smul' c P := by ext i; simp

/-- **General Cayley-Bacharach theorem** (dimension-count formulation): if `V` is a finite-dimensional
subspace of `K[X, Y]` of dimension `m + 2`, `F, G ∈ V` are linearly independent polynomials
vanishing at `m + 1` points `pts : Fin (m + 1) → K²`, and the evaluation map on the first `m`
points is surjective (rank `m`), then `ker(eval_{0..m-1}) = span {F, G}` and every `H ∈ V`
vanishing at the first `m` points automatically vanishes at the `(m + 1)`-st point. -/
theorem cayley_bacharach_general {K : Type*} [Field K]
    (V : Submodule K (MvPolynomial (Fin 2) K)) [FiniteDimensional K V] {m : ℕ}
    (hdim : Module.finrank K V = m + 2) (pts : Fin (m + 1) → (Fin 2 → K))
    (F G : V) (hFG : LinearIndependent K ![F, G])
    (hF : ∀ i : Fin (m + 1), MvPolynomial.eval (pts i) F.1 = 0)
    (hG : ∀ i : Fin (m + 1), MvPolynomial.eval (pts i) G.1 = 0)
    (hsurj : Function.Surjective (evalMap V (fun i : Fin m => pts i.castSucc))) :
    LinearMap.ker (evalMap V (fun i : Fin m => pts i.castSucc)) = Submodule.span K {F, G} ∧
      ∀ H : V, (∀ i : Fin m, MvPolynomial.eval (pts i.castSucc) H.1 = 0) →
        MvPolynomial.eval (pts (Fin.last m)) H.1 = 0 := by
  let ev := evalMap V (fun i : Fin m => pts i.castSucc)
  have hker_dim : Module.finrank K (LinearMap.ker ev) = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top, Module.finrank_fin_fun, hdim] at hrk
    omega
  have hspan_le : Submodule.span K {F, G} ≤ LinearMap.ker ev := by
    rw [Submodule.span_le]
    rintro H (rfl | rfl)
    · ext i; exact hF i.castSucc
    · ext i; exact hG i.castSucc
  have hspan_dim : Module.finrank K (Submodule.span K {F, G}) = 2 := by
    have heq_range : ({F, G} : Set V) = Set.range ![F, G] := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
    rw [heq_range, finrank_span_eq_card hFG, Fintype.card_fin]
  have hker_eq : LinearMap.ker ev = Submodule.span K {F, G} :=
    (Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_dim.trans hker_dim.symm)).symm
  refine ⟨hker_eq, fun H hH => ?_⟩
  have hH_ker : H ∈ LinearMap.ker ev := by
    rw [LinearMap.mem_ker]
    ext i
    exact hH i
  rw [hker_eq, Submodule.mem_span_pair] at hH_ker
  obtain ⟨a, b, hab⟩ := hH_ker
  have heval := congrArg (fun P : V => MvPolynomial.eval (pts (Fin.last m)) P.1) hab
  simp only [Submodule.coe_add, SetLike.val_smul, MvPolynomial.eval_add,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    hF (Fin.last m), hG (Fin.last m), mul_zero, add_zero] at heval
  exact heval.symm

/-- For 9 points `pts : Fin 9 → K²` that are common zeros of two linearly independent cubics
`F, G ∈ polySpace K 3` such that the evaluation map on the first 8 points is surjective (rank 8),
`ker(eval_{P₁..P₈}) = span {F, G}`. -/
theorem ker_eval_cubic_eq_span {K : Type*} [Field K] (pts : Fin 9 → (Fin 2 → K))
    (F G : polySpace K 3) (hFG : LinearIndependent K ![F, G])
    (hF : ∀ i : Fin 9, MvPolynomial.eval (pts i) F.1 = 0)
    (hG : ∀ i : Fin 9, MvPolynomial.eval (pts i) G.1 = 0)
    (hsurj : Function.Surjective (evalMap (polySpace K 3) (fun i : Fin 8 => pts i.castSucc))) :
    LinearMap.ker (evalMap (polySpace K 3) (fun i : Fin 8 => pts i.castSucc)) =
      Submodule.span K {F, G} := by
  have : FiniteDimensional K (polySpace K 3) :=
    Module.finite_of_finrank_pos (by rw [finrank_polySpace_three]; omega)
  exact (cayley_bacharach_general (polySpace K 3) (finrank_polySpace_three K) pts F G hFG hF hG hsurj).1

/-- **Cayley-Bacharach theorem for cubics**: if 9 points `P₁, ..., P₉` in `K²` are common
zeros of two linearly independent cubics `F, G ∈ polySpace K 3` and the evaluation map on
`P₁, ..., P₈` is surjective (rank 8), then every cubic `H ∈ polySpace K 3` vanishing at
`P₁, ..., P₈` automatically vanishes at `P₉`. -/
theorem cayley_bacharach_cubic {K : Type*} [Field K] (pts : Fin 9 → (Fin 2 → K))
    (F G : polySpace K 3) (hFG : LinearIndependent K ![F, G])
    (hF : ∀ i : Fin 9, MvPolynomial.eval (pts i) F.1 = 0)
    (hG : ∀ i : Fin 9, MvPolynomial.eval (pts i) G.1 = 0)
    (hsurj : Function.Surjective (evalMap (polySpace K 3) (fun i : Fin 8 => pts i.castSucc)))
    (H : polySpace K 3) (hH : ∀ i : Fin 8, MvPolynomial.eval (pts i.castSucc) H.1 = 0) :
    MvPolynomial.eval (pts (Fin.last 8)) H.1 = 0 := by
  have : FiniteDimensional K (polySpace K 3) :=
    Module.finite_of_finrank_pos (by rw [finrank_polySpace_three]; omega)
  exact (cayley_bacharach_general (polySpace K 3) (finrank_polySpace_three K) pts F G hFG hF hG hsurj).2
    H hH

end

end CayleyBacharach
