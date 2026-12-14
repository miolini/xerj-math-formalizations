/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Max Noether's Fundamental Theorem (AF+BG Theorem)

We formalize Max Noether's fundamental theorem (`AF+BG` theorem) for transverse intersections
in `k[X, Y, Z]` over an algebraically closed field `k`:

Let `F, G, H ∈ MvPolynomial (Fin 3) k` be homogeneous polynomials of degrees `m, n, d`
respectively. Suppose `F` and `G` have no common nonconstant factor (`IsRelativelyPrime F G`),
intersect transversely at all common projective zeros `p ≠ 0` (the gradients `∇F(p)` and `∇G(p)`
are linearly independent over `k`), and `H` vanishes at every common projective zero of `F` and `G`.
Then there exist homogeneous polynomials `A, B ∈ MvPolynomial (Fin 3) k` of degrees `d - m`
and `d - n` respectively (with `A = 0` if `d < m`, `B = 0` if `d < n`) such that
`H = A * F + B * G`.

## Proof Outline

1. **Non-minimal / Case 1 & 2 (`zeroLocus J ⊆ {0}`)**:
   For `J = {s | s * H ∈ Ideal.span {F, G}}`, if `p ≠ 0`:
   - If `F(p) ≠ 0` or `G(p) ≠ 0`, then `F ∈ J` or `G ∈ J` with `eval p ≠ 0`.
   - If `F(p) = G(p) = 0`, pick `i₀` with `p i₀ ≠ 0` and let `L₁, L₂` be the two linear forms
     `p i₀ * X j₁ - p j₁ * X i₀` and `p i₀ * X j₂ - p j₂ * X i₀` defining the line `k · p`.
     Any homogeneous polynomial vanishing at `p` lies in `Ideal.span {L₁, L₂}`, so
     `H ∈ Ideal.span {L₁, L₂}` and `F = a₁₁ L₁ + a₁₂ L₂`, `G = a₂₁ L₁ + a₂₂ L₂`.
     By Euler's identity and linear independence of `∇F(p), ∇G(p)`, the `2 × 2` determinant
     `det = a₁₁ a₂₂ - a₁₂ a₂₁` satisfies `eval p det ≠ 0`. By Cramer's rule,
     `det * H ∈ Ideal.span {F, G}`, so `det ∈ J` with `eval p det ≠ 0`.
   Hence `zeroLocus k J ⊆ {0}`.
2. **Non-zerodivisor linear form**:
   Using `finSuccEquiv` and unique factorization in `(MvPolynomial (Fin 2) k)[X]`,
   `V(F, G)` in `ℙ²(k)` is finite. Since `k` is infinite, there is a linear form `L` vanishing at
   no point of `V(F, G) \ {0}`. After a linear change of coordinates sending `X 0 ↦ L`, `F, G`
   modulo `L` are coprime in `MvPolynomial (Fin 2) k`, which implies `L` is a non-zerodivisor
   modulo `Ideal.span {F, G}`.
3. **Nullstellensatz + Homogeneous extraction**:
   By `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`, `L ∈ J.radical`, so `L^k * H ∈ (F, G)`.
   Canceling `L^k` yields `H ∈ Ideal.span {F, G}`, and projecting onto `homogeneousComponent d`
   yields homogeneous `A, B` with `H = A * F + B * G`.
-/

@[expose] public section

namespace NoetherAFBG

open MvPolynomial

section HomogeneousVanishing

private lemma other_two_fin3 (i₀ : Fin 3) :
    ∃ j₁ j₂ : Fin 3, j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧ j₁ ≠ j₂ := by
  fin_cases i₀
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma fin3_eq_or_or (i₀ j₁ j₂ : Fin 3) (h₁ : j₁ ≠ i₀) (h₂ : j₂ ≠ i₀) (h₁₂ : j₁ ≠ j₂)
    (r : Fin 3) : r = i₀ ∨ r = j₁ ∨ r = j₂ := by
  fin_cases i₀ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases r <;> simp_all

private lemma finsupp_degree_eq_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    Finsupp.degree m = ∑ r : Fin n, m r :=
  Finsupp.sum_fintype m (fun _ x => x) (fun _ => rfl)

private lemma prod_support_eq_fintype {n : ℕ} {R : Type*} [CommMonoid R]
    (m : Fin n →₀ ℕ) (f : Fin n → R) :
    ∏ i ∈ m.support, f i ^ m i = ∏ i : Fin n, f i ^ m i :=
  Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

private lemma polynomial_eval_eval₂ {σ k : Type*} [CommRing k] (f : σ → Polynomial k) (x : k)
    (P : MvPolynomial σ k) :
    (eval₂ Polynomial.C f P).eval x = eval (fun i => (f i).eval x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

private lemma eval_aeval_apply {σ τ k : Type*} [CommRing k] (f : σ → MvPolynomial τ k)
    (x : τ → k) (P : MvPolynomial σ k) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

/-- Any homogeneous polynomial `P : MvPolynomial (Fin 3) k` vanishing at `p` (with `p i₀ ≠ 0`)
belongs to `Ideal.span {L₁, L₂}`, where `L₁ = C (p i₀) * X j₁ - C (p j₁) * X i₀` and
`L₂ = C (p i₀) * X j₂ - C (p j₂) * X i₀`. -/
private lemma homogeneous_mem_span_lines {k : Type*} [Field k]
    {p : Fin 3 → k} {i₀ j₁ j₂ : Fin 3}
    (hp0 : p i₀ ≠ 0) (h₁ : j₁ ≠ i₀) (h₂ : j₂ ≠ i₀) (h₁₂ : j₁ ≠ j₂)
    {P : MvPolynomial (Fin 3) k} {d : ℕ} (hP : P.IsHomogeneous d) (hPeval : eval p P = 0) :
    P ∈ Ideal.span {C (p i₀) * X j₁ - C (p j₁) * X i₀,
      C (p i₀) * X j₂ - C (p j₂) * X i₀} := by
  let L₁ := C (p i₀) * X j₁ - C (p j₁) * X i₀
  let L₂ := C (p i₀) * X j₂ - C (p j₂) * X i₀
  let I := Ideal.span {L₁, L₂}
  let φ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval fun r => C (p r / p i₀) * X i₀
  have hX_sub : ∀ r : Fin 3, X r - φ (X r) ∈ I := by
    intro r
    rcases fin3_eq_or_or i₀ j₁ j₂ h₁ h₂ h₁₂ r with rfl | h | h
    · simp only [φ, aeval_X, div_self hp0, map_one, one_mul, sub_self]
      exact I.zero_mem
    · rw [h]
      have heq : X j₁ - φ (X j₁) = C (p i₀)⁻¹ * L₁ := by
        simp only [φ, aeval_X, L₁]
        rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp0, map_one, one_mul,
          ← mul_assoc, ← map_mul, div_eq_inv_mul]
      rw [heq]
      exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert L₁ {L₂}))
    · rw [h]
      have heq : X j₂ - φ (X j₂) = C (p i₀)⁻¹ * L₂ := by
        simp only [φ, aeval_X, L₂]
        rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp0, map_one, one_mul,
          ← mul_assoc, ← map_mul, div_eq_inv_mul]
      rw [heq]
      exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem L₁ (Set.mem_singleton L₂)))
  have hsub : ∀ Q : MvPolynomial (Fin 3) k, Q - φ Q ∈ I := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add Q₁ Q₂ hQ₁ hQ₂ =>
      rw [map_add, add_sub_add_comm]
      exact I.add_mem hQ₁ hQ₂
    | mul_X Q r hQ =>
      rw [map_mul]
      have hid : Q * X r - φ Q * φ (X r) = (Q - φ Q) * X r + φ Q * (X r - φ (X r)) := by ring
      rw [hid]
      exact I.add_mem (I.mul_mem_right _ hQ) (I.mul_mem_left _ (hX_sub r))
  have hφP : φ P = 0 := by
    have h1 : φ P = C (eval p P / p i₀ ^ d) * X i₀ ^ d := by
      rw [← mem_homogeneousSubmodule, homogeneousSubmodule_eq_finsupp_supported,
        AddMonoidAlgebra.supported_eq_span_single] at hP
      refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hP
      · rintro _ ⟨m, hm, rfl⟩
        simp only [Set.mem_ofPred] at hm
        have hdeg : ∑ r : Fin 3, m r = d := by
          rw [← finsupp_degree_eq_sum m]
          exact hm
        simp only [single_eq_monomial, φ, aeval_monomial, eval_monomial, algebraMap_eq]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have hprod : (∏ r : Fin 3, (C (p r / p i₀) * X i₀) ^ m r) =
            C ((∏ r : Fin 3, p r ^ m r) / p i₀ ^ d) * X i₀ ^ d := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
            Finset.prod_pow_eq_pow_sum, hdeg, div_pow, Finset.prod_div_distrib,
            Finset.prod_pow_eq_pow_sum, hdeg]
        rw [hprod, map_one, one_mul, one_mul]
      · simp
      · simp only [map_add, add_div, add_mul, ha, hb]
      · simp [Algebra.smul_def, ha, mul_div_assoc, mul_assoc]
    rw [h1, hPeval, zero_div, map_zero, zero_mul]
  have hmem := hsub P
  rwa [hφP, sub_zero] at hmem

/-- Case 2: At a common projective zero `p ≠ 0` of `F, G` where `F, G` intersect transversely
and `H(p) = 0`, there exists `s` with `eval p s ≠ 0` and `s * H ∈ Ideal.span {F, G}`. -/
private lemma exists_nonvanishing_mul_mem_of_transverse {k : Type*} [Field k]
    {F G H : MvPolynomial (Fin 3) k} {m n d : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hH : H.IsHomogeneous d)
    {p : Fin 3 → k} (hp : p ≠ 0)
    (hpF : eval p F = 0) (hpG : eval p G = 0) (hpH : eval p H = 0)
    (htrans : LinearIndependent k ![fun i : Fin 3 => eval p (pderiv i F),
      fun i : Fin 3 => eval p (pderiv i G)]) :
    ∃ s : MvPolynomial (Fin 3) k, eval p s ≠ 0 ∧ s * H ∈ Ideal.span {F, G} := by
  have hi₀_ex : ∃ i₀ : Fin 3, p i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (funext h)
  obtain ⟨i₀, hp0⟩ := hi₀_ex
  obtain ⟨j₁, j₂, h₁, h₂, h₁₂⟩ := other_two_fin3 i₀
  let L₁ := C (p i₀) * X j₁ - C (p j₁) * X i₀
  let L₂ := C (p i₀) * X j₂ - C (p j₂) * X i₀
  have hF_mem : F ∈ Ideal.span {L₁, L₂} :=
    homogeneous_mem_span_lines hp0 h₁ h₂ h₁₂ hF hpF
  have hG_mem : G ∈ Ideal.span {L₁, L₂} :=
    homogeneous_mem_span_lines hp0 h₁ h₂ h₁₂ hG hpG
  have hH_mem : H ∈ Ideal.span {L₁, L₂} :=
    homogeneous_mem_span_lines hp0 h₁ h₂ h₁₂ hH hpH
  rw [Ideal.mem_span_pair] at hF_mem hG_mem hH_mem
  obtain ⟨a₁₁, a₁₂, haF⟩ := hF_mem
  obtain ⟨a₂₁, a₂₂, haG⟩ := hG_mem
  obtain ⟨u₁, u₂, haH⟩ := hH_mem
  -- Compute pderiv at p
  have hpL₁ : eval p L₁ = 0 := by simp [L₁, mul_comm]
  have hpL₂ : eval p L₂ = 0 := by simp [L₂, mul_comm]
  have hdL₁_j₁ : pderiv j₁ L₁ = C (p i₀) := by
    simp [L₁, pderiv_X, h₁]
  have hdL₁_j₂ : pderiv j₂ L₁ = 0 := by
    simp [L₁, pderiv_X, h₁₂.symm, h₂]
  have hdL₂_j₁ : pderiv j₁ L₂ = 0 := by
    simp [L₂, pderiv_X, h₁₂, h₁]
  have hdL₂_j₂ : pderiv j₂ L₂ = C (p i₀) := by
    simp [L₂, pderiv_X, h₂]
  have hderiv_F₁ : eval p (pderiv j₁ F) = eval p a₁₁ * p i₀ := by
    rw [← haF, map_add, Derivation.leibniz, Derivation.leibniz]
    simp [hpL₁, hpL₂, hdL₁_j₁, hdL₂_j₁]
  have hderiv_F₂ : eval p (pderiv j₂ F) = eval p a₁₂ * p i₀ := by
    rw [← haF, map_add, Derivation.leibniz, Derivation.leibniz]
    simp [hpL₁, hpL₂, hdL₁_j₂, hdL₂_j₂]
  have hderiv_G₁ : eval p (pderiv j₁ G) = eval p a₂₁ * p i₀ := by
    rw [← haG, map_add, Derivation.leibniz, Derivation.leibniz]
    simp [hpL₁, hpL₂, hdL₁_j₁, hdL₂_j₁]
  have hderiv_G₂ : eval p (pderiv j₂ G) = eval p a₂₂ * p i₀ := by
    rw [← haG, map_add, Derivation.leibniz, Derivation.leibniz]
    simp [hpL₁, hpL₂, hdL₁_j₂, hdL₂_j₂]
  -- By Euler's identity, the 2x2 determinant at p is nonzero
  have heulerF : ∑ r : Fin 3, p r * eval p (pderiv r F) = 0 := by
    have he := congrArg (eval p) hF.sum_X_mul_pderiv
    simpa [hpF] using he
  have heulerG : ∑ r : Fin 3, p r * eval p (pderiv r G) = 0 := by
    have he := congrArg (eval p) hG.sum_X_mul_pderiv
    simpa [hpG] using he
  let det := a₁₁ * a₂₂ - a₁₂ * a₂₁
  have hdet_ne : eval p det ≠ 0 := by
    intro hdet0
    have hdet_eq : eval p a₁₁ * eval p a₂₂ - eval p a₁₂ * eval p a₂₁ = 0 := by
      simpa [det] using hdet0
    have hminor : eval p (pderiv j₁ F) * eval p (pderiv j₂ G) -
        eval p (pderiv j₂ F) * eval p (pderiv j₁ G) = 0 := by
      rw [hderiv_F₁, hderiv_F₂, hderiv_G₁, hderiv_G₂]
      calc (eval p a₁₁ * p i₀) * (eval p a₂₂ * p i₀) -
            (eval p a₁₂ * p i₀) * (eval p a₂₁ * p i₀)
          = (eval p a₁₁ * eval p a₂₂ - eval p a₁₂ * eval p a₂₁) * p i₀ ^ 2 := by ring
        _ = 0 := by rw [hdet_eq, zero_mul]
    -- Construct a nontrivial linear dependence between ∇F(p) and ∇G(p)
    have hdep : ∃ c₁ c₂ : k, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        c₁ • (fun r : Fin 3 => eval p (pderiv r F)) +
          c₂ • (fun r : Fin 3 => eval p (pderiv r G)) = 0 := by
      by_cases hG12 : eval p (pderiv j₁ G) = 0 ∧ eval p (pderiv j₂ G) = 0
      · have hG0 : eval p (pderiv i₀ G) = 0 := by
          have hsum : ∑ r : Fin 3, p r * eval p (pderiv r G) =
              p i₀ * eval p (pderiv i₀ G) + p j₁ * eval p (pderiv j₁ G) +
                p j₂ * eval p (pderiv j₂ G) := by
            have huniv : (Finset.univ : Finset (Fin 3)) = {i₀, j₁, j₂} := by
              ext r
              simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
              exact fin3_eq_or_or i₀ j₁ j₂ h₁ h₂ h₁₂ r
            rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
            · ring
            · simp [h₁₂]
            · simp [h₁.symm, h₂.symm]
          rw [hsum, hG12.1, hG12.2, mul_zero, mul_zero, add_zero, add_zero] at heulerG
          exact (mul_eq_zero.mp heulerG).resolve_left hp0
        refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
        ext r
        rcases fin3_eq_or_or i₀ j₁ j₂ h₁ h₂ h₁₂ r with rfl | rfl | rfl <;>
          simp [hG0, hG12.1, hG12.2]
      · have hc : eval p (pderiv j₁ G) ≠ 0 ∨ eval p (pderiv j₂ G) ≠ 0 := not_and_or.mp hG12
        let c₁ := eval p (pderiv j₂ G)
        let c₂ := -eval p (pderiv j₂ F)
        by_cases hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0
        · refine ⟨c₁, c₂, hc_ne, ?_⟩
          have hj₁ : c₁ * eval p (pderiv j₁ F) + c₂ * eval p (pderiv j₁ G) = 0 := by
            dsimp only [c₁, c₂]; linear_combination hminor
          have hj₂ : c₁ * eval p (pderiv j₂ F) + c₂ * eval p (pderiv j₂ G) = 0 := by
            dsimp only [c₁, c₂]; ring
          have hi₀ : c₁ * eval p (pderiv i₀ F) + c₂ * eval p (pderiv i₀ G) = 0 := by
            have hsumF : ∑ r : Fin 3, p r * eval p (pderiv r F) =
                p i₀ * eval p (pderiv i₀ F) + p j₁ * eval p (pderiv j₁ F) +
                  p j₂ * eval p (pderiv j₂ F) := by
              have huniv : (Finset.univ : Finset (Fin 3)) = {i₀, j₁, j₂} := by
                ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
                exact fin3_eq_or_or i₀ j₁ j₂ h₁ h₂ h₁₂ r
              rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
              · ring
              · simp [h₁₂]
              · simp [h₁.symm, h₂.symm]
            have hsumG : ∑ r : Fin 3, p r * eval p (pderiv r G) =
                p i₀ * eval p (pderiv i₀ G) + p j₁ * eval p (pderiv j₁ G) +
                  p j₂ * eval p (pderiv j₂ G) := by
              have huniv : (Finset.univ : Finset (Fin 3)) = {i₀, j₁, j₂} := by
                ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
                exact fin3_eq_or_or i₀ j₁ j₂ h₁ h₂ h₁₂ r
              rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
              · ring
              · simp [h₁₂]
              · simp [h₁.symm, h₂.symm]
            rw [hsumF] at heulerF
            rw [hsumG] at heulerG
            have hmul : p i₀ * (c₁ * eval p (pderiv i₀ F) + c₂ * eval p (pderiv i₀ G)) = 0 := by
              linear_combination c₁ * heulerF + c₂ * heulerG - p j₁ * hj₁ - p j₂ * hj₂
            exact (mul_eq_zero.mp hmul).resolve_left hp0
          ext r
          rcases fin3_eq_or_or i₀ j₁ j₂ h₁ h₂ h₁₂ r with rfl | rfl | rfl <;>
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          · exact hi₀
          · exact hj₁
          · exact hj₂
        · push Not at hc_ne
          -- c₁ = 0 ∧ c₂ = 0, so eval p (pderiv j₂ G) = 0, hence eval p (pderiv j₁ G) ≠ 0
          have hj₂G : eval p (pderiv j₂ G) = 0 := hc_ne.1
          have hj₁G : eval p (pderiv j₁ G) ≠ 0 := hc.resolve_right (not_not.mpr hj₂G)
          have hj₂F : eval p (pderiv j₂ F) = 0 := neg_eq_zero.mp hc_ne.2
          refine ⟨eval p (pderiv j₁ G), -eval p (pderiv j₁ F), Or.inl hj₁G, ?_⟩
          have hj₁ : eval p (pderiv j₁ G) * eval p (pderiv j₁ F) +
              (-eval p (pderiv j₁ F)) * eval p (pderiv j₁ G) = 0 := by ring
          have hj₂ : eval p (pderiv j₁ G) * eval p (pderiv j₂ F) +
              (-eval p (pderiv j₁ F)) * eval p (pderiv j₂ G) = 0 := by
            rw [hj₂F, hj₂G]; ring
          have hi₀ : eval p (pderiv j₁ G) * eval p (pderiv i₀ F) +
              (-eval p (pderiv j₁ F)) * eval p (pderiv i₀ G) = 0 := by
            have hsumF : ∑ r : Fin 3, p r * eval p (pderiv r F) =
                p i₀ * eval p (pderiv i₀ F) + p j₁ * eval p (pderiv j₁ F) +
                  p j₂ * eval p (pderiv j₂ F) := by
              have huniv : (Finset.univ : Finset (Fin 3)) = {i₀, j₁, j₂} := by
                ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
                exact fin3_eq_or_or i₀ j₁ j₂ h₁ h₂ h₁₂ r
              rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
              · ring
              · simp [h₁₂]
              · simp [h₁.symm, h₂.symm]
            have hsumG : ∑ r : Fin 3, p r * eval p (pderiv r G) =
                p i₀ * eval p (pderiv i₀ G) + p j₁ * eval p (pderiv j₁ G) +
                  p j₂ * eval p (pderiv j₂ G) := by
              have huniv : (Finset.univ : Finset (Fin 3)) = {i₀, j₁, j₂} := by
                ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
                exact fin3_eq_or_or i₀ j₁ j₂ h₁ h₂ h₁₂ r
              rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
              · ring
              · simp [h₁₂]
              · simp [h₁.symm, h₂.symm]
            rw [hsumF, hj₂F, mul_zero, add_zero] at heulerF
            rw [hsumG, hj₂G, mul_zero, add_zero] at heulerG
            have hmul : p i₀ * (eval p (pderiv j₁ G) * eval p (pderiv i₀ F) +
                (-eval p (pderiv j₁ F)) * eval p (pderiv i₀ G)) = 0 := by
              linear_combination eval p (pderiv j₁ G) * heulerF - eval p (pderiv j₁ F) * heulerG
            exact (mul_eq_zero.mp hmul).resolve_left hp0
          ext r
          rcases fin3_eq_or_or i₀ j₁ j₂ h₁ h₂ h₁₂ r with rfl | rfl | rfl <;>
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          · exact hi₀
          · exact hj₁
          · exact hj₂
    obtain ⟨c₁, c₂, hne, hlin⟩ := hdep
    have h0 := (Fintype.linearIndependent_iff.mp htrans) ![c₁, c₂] (by
      ext r
      simpa [Fin.sum_univ_two] using congrFun hlin r)
    rcases hne with h1 | h2
    · exact h1 (h0 0)
    · exact h2 (h0 1)
  refine ⟨det, hdet_ne, ?_⟩
  rw [Ideal.mem_span_pair]
  refine ⟨u₁ * a₂₂ - u₂ * a₂₁, -u₁ * a₁₂ + u₂ * a₁₁, ?_⟩
  rw [← haF, ← haG, ← haH]
  dsimp only [det]
  ring

end HomogeneousVanishing

section NonZeroDivisorLine

private lemma clear_denominators {R : Type*} [CommRing R] [IsDomain R]
    (d : Polynomial (FractionRing R)) :
    ∃ (c : R) (p₀ : Polynomial R), c ≠ 0 ∧
      p₀.map (algebraMap R (FractionRing R)) = Polynomial.C (algebraMap R (FractionRing R) c) * d := by
  classical
  let K := FractionRing R
  let s : Finset K := d.support.image d.coeff
  let den : K → nonZeroDivisors R := fun x => (IsLocalization.sec (nonZeroDivisors R) x).2
  let num : K → R := fun x => (IsLocalization.sec (nonZeroDivisors R) x).1
  let cR : R := ∏ x ∈ s, (den x : R)
  have hcR0 : cR ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => nonZeroDivisors.ne_zero (den x).2
  let d₀ : K → R := fun x => num x * ∏ y ∈ s.erase x, (den y : R)
  have hd₀_eq : ∀ x ∈ s, algebraMap R K (d₀ x) = algebraMap R K cR * x := fun x hx => by
    have hsec : algebraMap R K (den x : R) * x = algebraMap R K (num x) := by
      rw [mul_comm]; exact IsLocalization.sec_spec (nonZeroDivisors R) x
    have hc_eq : cR = (den x : R) * ∏ y ∈ s.erase x, (den y : R) := by
      dsimp only [cR]
      rw [← Finset.mul_prod_erase s (fun y => (den y : R)) hx]
    dsimp only [d₀]
    rw [map_mul, hc_eq, map_mul, mul_comm (algebraMap R K (den x : R)),
      mul_assoc, hsec, mul_comm]
  let p₀ : Polynomial R :=
    ∑ i ∈ Finset.range (d.natDegree + 1),
      Polynomial.C (if d.coeff i ∈ s then d₀ (d.coeff i) else 0) * Polynomial.X ^ i
  refine ⟨cR, p₀, hcR0, ?_⟩
  ext i
  have hlhs : (p₀.map (algebraMap R K)).coeff i =
      ∑ j ∈ Finset.range (d.natDegree + 1),
        if i = j then algebraMap R K (if d.coeff j ∈ s then d₀ (d.coeff j) else 0) else 0 := by
    rw [Polynomial.coeff_map]
    dsimp only [p₀]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hlhs, Polynomial.coeff_C_mul]
  by_cases hi : i < d.natDegree + 1
  · have hsum : (∑ j ∈ Finset.range (d.natDegree + 1),
        if i = j then algebraMap R K (if d.coeff j ∈ s then d₀ (d.coeff j) else 0) else 0) =
        algebraMap R K (if d.coeff i ∈ s then d₀ (d.coeff i) else 0) := by
      rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right (Ne.symm hj))
        (fun h => absurd (Finset.mem_range.mpr hi) h)]
      simp
    rw [hsum]
    by_cases hmem : d.coeff i ∈ s
    · rw [ite_eq_left hmem]
      exact hd₀_eq (d.coeff i) hmem
    · rw [ite_eq_right hmem, map_zero]
      have h0 : d.coeff i = 0 := by
        by_contra hne
        exact hmem (Finset.mem_image.mpr ⟨i, Polynomial.mem_support_iff.mpr hne, rfl⟩)
      rw [h0, mul_zero]
  · have hsum : (∑ j ∈ Finset.range (d.natDegree + 1),
        if i = j then algebraMap R K (if d.coeff j ∈ s then d₀ (d.coeff j) else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj =>
        ite_eq_right ((Finset.mem_range.mp hj).trans_le (not_lt.mp hi)).ne.symm
    rw [hsum, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma natDegree_multiset_prod_eq_sum {R : Type*} [CommRing R] [IsDomain R]
    (s : Multiset (Polynomial R)) (hs : (0 : Polynomial R) ∉ s) :
    s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.mem_cons, not_or] at hs
    have hs_prod : s.prod ≠ 0 := Multiset.prod_ne_zero hs.2
    rw [Multiset.prod_cons, Polynomial.natDegree_mul (Ne.symm hs.1) hs_prod,
      Multiset.map_cons, Multiset.sum_cons, ih hs.2]

/-- If `f, g : Polynomial R` over a UFD `R` are relatively prime, then they are coprime
over `FractionRing R`. -/
private lemma isCoprime_fractionRing_of_isRelativelyPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f g : Polynomial R}
    (hcop : ∀ D : Polynomial R, D ∣ f → D ∣ g → IsUnit D) :
    IsCoprime (f.map (algebraMap R (FractionRing R)))
      (g.map (algebraMap R (FractionRing R))) := by
  let K := FractionRing R
  apply EuclideanDomain.isCoprime_of_dvd
  · rintro ⟨hf, hg⟩
    have hf0 : f = 0 := Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective R K)
      (by simpa using hf)
    have hg0 : g = 0 := Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective R K)
      (by simpa using hg)
    subst hf0 hg0
    exact Polynomial.not_isUnit_X (hcop Polynomial.X (dvd_zero _) (dvd_zero _))
  · rintro d hd_nonunit hd0 ⟨u, hu⟩ ⟨v, hv⟩
    have hd_deg : 1 ≤ d.natDegree := by
      by_contra hlt
      have h0 : d.natDegree = 0 := by omega
      have hC : d.coeff 0 ≠ 0 := fun h =>
        hd0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero])
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hd_nonunit
      exact hd_nonunit (Polynomial.isUnit_C.mpr (Ne.isUnit hC))
    obtain ⟨cR, p₀, hcR0, hp₀_map⟩ := clear_denominators d
    obtain ⟨cuR, q₀, hcuR0, hq₀_map⟩ := clear_denominators u
    obtain ⟨cvR, r₀, hcvR0, hr₀_map⟩ := clear_denominators v
    have hdvd_f : p₀ ∣ Polynomial.C (cR * cuR) * f := by
      refine ⟨q₀, Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective R K) ?_⟩
      dsimp only [K] at *
      simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, hp₀_map, hq₀_map, hu]
      ring
    have hdvd_g : p₀ ∣ Polynomial.C (cR * cvR) * g := by
      refine ⟨r₀, Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective R K) ?_⟩
      dsimp only [K] at *
      simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, hp₀_map, hr₀_map, hv]
      ring
    have hp₀_deg : 1 ≤ p₀.natDegree := by
      have hdeg_map : (p₀.map (algebraMap R K)).natDegree = p₀.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) p₀
      have hcK0 : algebraMap R K cR ≠ 0 := by
        simpa using (FaithfulSMul.algebraMap_injective R K).ne hcR0
      rw [← hdeg_map, hp₀_map, Polynomial.natDegree_C_mul hcK0]
      exact hd_deg
    have hp₀_ne : p₀ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hp₀_deg; omega
    have hfac : ∃ π : Polynomial R, Irreducible π ∧ 1 ≤ π.natDegree ∧ π ∣ p₀ := by
      by_contra hno
      push Not at hno
      obtain ⟨s, hs_prime, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors p₀ hp₀_ne
      have h0_not_mem : (0 : Polynomial R) ∉ s :=
        fun h0 => (hs_prime 0 h0).ne_zero rfl
      have hprod_deg : s.prod.natDegree = 0 := by
        rw [natDegree_multiset_prod_eq_sum _ h0_not_mem]
        apply Multiset.sum_eq_zero_iff.mpr
        intro d' hd'
        obtain ⟨π, hπ_mem, rfl⟩ := Multiset.mem_map.mp hd'
        have hπ_irr : Irreducible π := (hs_prime π hπ_mem).irreducible
        have hπ_dvd : π ∣ p₀ := (Multiset.dvd_prod hπ_mem).trans hs_assoc.dvd
        have : π.natDegree = 0 := by
          by_contra hpos
          exact hno π hπ_irr (by omega) hπ_dvd
        omega
      obtain ⟨u', hu'⟩ := hs_assoc
      have hdeg_eq : p₀.natDegree = s.prod.natDegree := by
        have h0_prod : s.prod ≠ 0 := Multiset.prod_ne_zero h0_not_mem
        rw [← hu', Polynomial.natDegree_mul h0_prod u'.ne_zero,
          Polynomial.natDegree_eq_zero_of_isUnit u'.isUnit, add_zero]
      omega
    obtain ⟨π, hπ_irr, hπ_deg, hπ_dvd⟩ := hfac
    have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
    have hπ_ndvd_cu : ¬ π ∣ Polynomial.C (cR * cuR) := by
      intro hdvd
      have hne : Polynomial.C (cR * cuR) ≠ 0 := Polynomial.C_ne_zero.mpr (mul_ne_zero hcR0 hcuR0)
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [Polynomial.natDegree_C] at hle
      omega
    have hπ_ndvd_cv : ¬ π ∣ Polynomial.C (cR * cvR) := by
      intro hdvd
      have hne : Polynomial.C (cR * cvR) ≠ 0 := Polynomial.C_ne_zero.mpr (mul_ne_zero hcR0 hcvR0)
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [Polynomial.natDegree_C] at hle
      omega
    have hπ_f : π ∣ f := (hπ_prime.dvd_or_dvd (hπ_dvd.trans hdvd_f)).resolve_left hπ_ndvd_cu
    have hπ_g : π ∣ g := (hπ_prime.dvd_or_dvd (hπ_dvd.trans hdvd_g)).resolve_left hπ_ndvd_cv
    have hπ_unit : IsUnit π := hcop π hπ_f hπ_g
    exact hπ_irr.not_isUnit hπ_unit

private lemma exists_nonzero_fin2_mem_span {k : Type*} [Field k]
    {F G : MvPolynomial (Fin 3) k} (hcop : ∀ D : MvPolynomial (Fin 3) k, D ∣ F → D ∣ G → IsUnit D) :
    ∃ D : MvPolynomial (Fin 2) k, D ≠ 0 ∧ rename Fin.succ D ∈ Ideal.span {F, G} := by
  let e := finSuccEquiv k 2
  let f := e F
  let g := e G
  have hcop_fg : ∀ d : Polynomial (MvPolynomial (Fin 2) k), d ∣ f → d ∣ g → IsUnit d := by
    intro d hdf hdg
    have hdf' : e.symm d ∣ F := by simpa [f] using map_dvd e.symm.toRingHom hdf
    have hdg' : e.symm d ∣ G := by simpa [g] using map_dvd e.symm.toRingHom hdg
    exact MulEquiv.isUnit_map e.symm.toMulEquiv |>.mp (hcop (e.symm d) hdf' hdg')
  have hcop_frac := isCoprime_fractionRing_of_isRelativelyPrime hcop_fg
  obtain ⟨u, v, huv⟩ := hcop_frac
  obtain ⟨cu, u₀, hcu0, hu₀⟩ := clear_denominators u
  obtain ⟨cv, v₀, hcv0, hv₀⟩ := clear_denominators v
  let D := cu * cv
  have hD0 : D ≠ 0 := mul_ne_zero hcu0 hcv0
  have heq : (Polynomial.C cv * u₀) * f + (Polynomial.C cu * v₀) * g = Polynomial.C D := by
    apply Polynomial.map_injective (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)))
      (FaithfulSMul.algebraMap_injective _ _)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul, hu₀, hv₀, D]
    calc (Polynomial.C (algebraMap _ _ cv) * (Polynomial.C (algebraMap _ _ cu) * u)) *
            f.map (algebraMap _ _) +
          (Polynomial.C (algebraMap _ _ cu) * (Polynomial.C (algebraMap _ _ cv) * v)) *
            g.map (algebraMap _ _)
        = Polynomial.C (algebraMap _ _ cu) * Polynomial.C (algebraMap _ _ cv) *
            (u * f.map (algebraMap _ _) + v * g.map (algebraMap _ _)) := by ring
      _ = Polynomial.C (algebraMap _ _ cu) * Polynomial.C (algebraMap _ _ cv) := by rw [huv, mul_one]
  refine ⟨D, hD0, ?_⟩
  have hmem : Polynomial.C D ∈ Ideal.span {f, g} := by
    rw [Ideal.mem_span_pair]
    exact ⟨Polynomial.C cv * u₀, Polynomial.C cu * v₀, heq⟩
  have hsymm : e.symm (Polynomial.C D) = rename Fin.succ D := by
    apply e.injective
    simp only [AlgEquiv.apply_symm_apply, e]
    induction D using MvPolynomial.induction_on with
    | C c => simp [finSuccEquiv_apply]
    | add x y hx hy => simp [hx, hy]
    | mul_X x i hx => simp [hx, finSuccEquiv_X_succ]
  rw [← hsymm]
  have hmap := Ideal.mem_map_of_mem e.symm.toRingHom hmem
  simpa [Ideal.map_span, f, g] using hmap

/-- Any non-unit `P : MvPolynomial (Fin 2) k` over an algebraically closed field `k` has a
nonzero root `w : Fin 2 → k` (`w ≠ 0`). -/
private lemma exists_ne_zero_root_fin2 {k : Type*} [Field k] [IsAlgClosed k]
    {P : MvPolynomial (Fin 2) k} (hP_nu : ¬ IsUnit P) :
    ∃ w : Fin 2 → k, w ≠ 0 ∧ eval w P = 0 := by
  classical
  by_cases hP0 : P = 0
  · subst hP0; exact ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), by simp⟩
  let e := finSuccEquiv k 1
  let e1 : MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
    AlgEquiv.ofAlgHom (aeval fun _ => Polynomial.X) (Polynomial.aeval (X 0))
      (by ext; simp) (by ext i; fin_cases i; simp)
  let p := e P
  -- Case 1: P depends on X 0 (i.e., 1 ≤ p.natDegree)
  by_cases hdeg : 1 ≤ p.natDegree
  · let lc : MvPolynomial (Fin 1) k := p.leadingCoeff
    have hlc0 : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h => by
      rw [h, Polynomial.natDegree_zero] at hdeg; omega)
    let lc1 : Polynomial k := e1 lc
    have hlc1_0 : lc1 ≠ 0 := fun h => hlc0 (e1.injective (by simpa [lc1] using h))
    have hex_y : ∃ y : k, y ≠ 0 ∧ lc1.eval y ≠ 0 := by
      let bad : Finset k := insert 0 lc1.roots.toFinset
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset bad
      refine ⟨y, fun hy0 => hy (by simp [bad, hy0]), fun hev => hy ?_⟩
      exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlc1_0).mpr hev))
    obtain ⟨y, hy0, hylc⟩ := hex_y
    let q : Polynomial k := p.map (eval ![y])
    have hq_deg : q.natDegree = p.natDegree := by
      apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
      have hev : eval ![y] lc = lc1.eval y := by
        simp only [lc1, e1, AlgEquiv.ofAlgHom_apply]
        clear hdeg hlc0 hlc1_0 hy0 hylc
        induction lc using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp [ha, hb]
        | mul_X a i ha => fin_cases i; simp [ha]
      simpa [lc, hev] using hylc
    have hq_pos : 0 < q.natDegree := by rw [hq_deg]; omega
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q (Polynomial.natDegree_pos_iff_degree_pos.mp hq_pos).ne'
    refine ⟨![x, y], fun h => hy0 (congrFun h 1), ?_⟩
    have heval : eval ![x, y] P = q.eval x := by
      have hcons : ![x, y] = Fin.cons x ![y] := by
        ext i; fin_cases i <;> rfl
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval']
    rw [heval, hx]
  · -- p.natDegree = 0, so P = rename Fin.succ (p.coeff 0)
    have hdeg0 : p.natDegree = 0 := by omega
    let c0 : MvPolynomial (Fin 1) k := p.coeff 0
    have hp_eq : p = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hsymm_C : e.symm (Polynomial.C c0) = rename Fin.succ c0 := by
      apply e.injective
      simp only [AlgEquiv.apply_symm_apply, e]
      induction c0 using MvPolynomial.induction_on with
      | C c => simp [finSuccEquiv_apply]
      | add a b ha hb => simp [ha, hb]
      | mul_X a i ha => simp [ha, finSuccEquiv_X_succ]
    have hc0_nu : ¬ IsUnit c0 := by
      intro hu
      apply hP_nu
      rw [← e.symm_apply_apply P]
      change IsUnit (e.symm p)
      rw [hp_eq, hsymm_C]
      exact (rename Fin.succ).toRingHom.isUnit_map hu
    let c1 : Polynomial k := e1 c0
    have hc1_pos : 0 < c1.natDegree := by
      by_contra h0
      have h0' : c1.natDegree = 0 := by omega
      have hc0_ne : c0 ≠ 0 := fun h => hP0 (e.injective (by simp [p, hp_eq, c0, h]))
      have hc1_ne : c1 ≠ 0 := fun h => hc0_ne (e1.injective (by simpa [c1] using h))
      have hc1_eq : c1 = Polynomial.C (c1.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0'
      have hc1_0 : c1.coeff 0 ≠ 0 := fun h => hc1_ne (by rw [hc1_eq, h, map_zero])
      apply hc0_nu
      rw [← e1.symm_apply_apply c0]
      change IsUnit (e1.symm c1)
      rw [hc1_eq]
      exact RingHom.isUnit_map e1.symm.toRingHom (Polynomial.isUnit_C.mpr (Ne.isUnit hc1_0))
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root c1 (Polynomial.natDegree_pos_iff_degree_pos.mp hc1_pos).ne'
    refine ⟨![1, y], fun h => one_ne_zero (congrFun h 0), ?_⟩
    have hP_eq : P = rename Fin.succ c0 := by
      rw [← e.symm_apply_apply P]
      change e.symm p = rename Fin.succ c0
      rw [hp_eq, hsymm_C]
    rw [hP_eq, eval_rename]
    have hev : eval (![1, y] ∘ Fin.succ) c0 = c1.eval y := by
      simp only [c1, e1, AlgEquiv.ofAlgHom_apply]
      clear hp_eq hc0_nu hc1_pos hy hP_eq
      induction c0 using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp [ha, hb]
      | mul_X a i ha =>
        fin_cases i
        simp [ha]
    rw [hev, hy]

private lemma isHomogeneous_aeval_degreeOne {k : Type*} [Field k]
    {f : Fin 3 → MvPolynomial (Fin 3) k} (hf : ∀ i : Fin 3, (f i).IsHomogeneous 1)
    {P : MvPolynomial (Fin 3) k} {d : ℕ} (hP : P.IsHomogeneous d) :
    (aeval f P).IsHomogeneous d := by
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hP
  refine Submodule.span_induction ?_ (by simpa using isHomogeneous_zero (Fin 3) k d)
    (fun a b _ _ ha hb => by rw [map_add]; exact ha.add hb)
    (fun c a _ ha => by rw [map_smul]; simpa [Algebra.smul_def, smul_eq_C_mul] using ha.C_mul c) hP
  rintro _ ⟨m, hm, rfl⟩
  simp only [Set.mem_ofPred] at hm
  have hm_deg : ∑ r : Fin 3, m r = d := by
    rw [← finsupp_degree_eq_sum m]
    exact hm
  simp only [single_eq_monomial, aeval_monomial, algebraMap_eq]
  refine IsHomogeneous.C_mul ?_ _
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, ← hm_deg, Fin.sum_univ_three]
  simpa [one_mul] using (((hf 0).pow (m 0)).mul ((hf 1).pow (m 1))).mul ((hf 2).pow (m 2))

private lemma mv_X_dvd_of_coeff_zero {k : Type*} [Field k] (i : Fin 3)
    {Q : MvPolynomial (Fin 3) k} (hQ : ∀ d' : Fin 3 →₀ ℕ, d' i = 0 → Q.coeff d' = 0) :
    X i ∣ Q := by
  let e₀ := (renameEquiv k (Equiv.swap 0 i)).trans (finSuccEquiv k 2)
  have hX : e₀ (X i) = Polynomial.X := by
    simp [e₀, Equiv.swap_apply_right, finSuccEquiv_X_zero]
  have hcoeff0 : (e₀ Q).coeff 0 = 0 := by
    ext m
    simp only [AddMonoidAlgebra.coeff_zero]
    dsimp only [e₀, AlgEquiv.trans_apply]
    rw [finSuccEquiv_coeff_coeff]
    have hcons_eq : m.cons 0 = Finsupp.mapDomain (Equiv.swap 0 i)
        (Finsupp.embDomain (Equiv.swap 0 i).toEmbedding (m.cons 0)) := by
      ext j
      rw [Finsupp.mapDomain_equiv_apply, Finsupp.embDomain_apply]
      simp
    have hren : (renameEquiv k (Equiv.swap 0 i) Q).coeff (m.cons 0) =
        Q.coeff (Finsupp.embDomain (Equiv.swap 0 i).toEmbedding (m.cons 0)) := by
      conv_lhs => rw [hcons_eq]
      rw [renameEquiv_apply, coeff_rename_mapDomain _ (Equiv.swap 0 i).injective]
    rw [hren]
    apply hQ
    have h0 : (Equiv.swap 0 i) 0 = i := Equiv.swap_apply_left 0 i
    have h1 := Finsupp.embDomain_apply_self (Equiv.swap 0 i).toEmbedding (m.cons 0) 0
    change (Finsupp.embDomain (Equiv.swap 0 i).toEmbedding (m.cons 0)) ((Equiv.swap 0 i) 0) = 0 at h1
    rw [h0] at h1
    exact h1
  have hXdvd : Polynomial.X ∣ e₀ Q := Polynomial.X_dvd_iff.mpr hcoeff0
  have hmap := map_dvd e₀.symm.toRingHom hXdvd
  simpa [← hX] using hmap

/-- Existence of a nonzero linear form `L = X 0 + a * X 1 + b * X 2` that vanishes at no
common projective zero of `F, G`. -/
private lemma exists_linearForm_misses_common_zeros {k : Type*} [Field k] [IsAlgClosed k]
    {F G : MvPolynomial (Fin 3) k} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (hcop : ∀ D : MvPolynomial (Fin 3) k, D ∣ F → D ∣ G → IsUnit D) :
    ∃ a b : k, ∀ p : Fin 3 → k, p ≠ 0 → eval p F = 0 → eval p G = 0 →
      p 0 + a * p 1 + b * p 2 ≠ 0 := by
  classical
  obtain ⟨D, hD0, hD_mem⟩ := exists_nonzero_fin2_mem_span hcop
  -- Find a nonzero homogeneous component D_hom of D
  have hD_hom : ∃ k₀ : ℕ, homogeneousComponent k₀ D ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hD0
    rw [← sum_homogeneousComponent D]
    exact Finset.sum_eq_zero fun i _ => hno i
  obtain ⟨k₀, hDk₀⟩ := hD_hom
  let D_hom := homogeneousComponent k₀ D
  have hD_hom_isHom : D_hom.IsHomogeneous k₀ := homogeneousComponent_isHomogeneous k₀ D
  -- Any common zero p of F, G has eval (p ∘ Fin.succ) D_hom = 0
  have hp_Dhom : ∀ p : Fin 3 → k, eval p F = 0 → eval p G = 0 →
      eval (p ∘ Fin.succ) D_hom = 0 := by
    intro p hpF hpG
    have ht_D : ∀ t : k, eval (t • (p ∘ Fin.succ)) D = 0 := by
      intro t
      have htpF : eval (t • p) F = 0 := by
        rw [hF.eval_smul, hpF, mul_zero]
      have htpG : eval (t • p) G = 0 := by
        rw [hG.eval_smul, hpG, mul_zero]
      have hmem := hD_mem
      rw [Ideal.mem_span_pair] at hmem
      obtain ⟨u, v, huv⟩ := hmem
      have hev := congrArg (eval (t • p)) huv
      rw [map_add, map_mul, map_mul, htpF, htpG, mul_zero, mul_zero, add_zero, eval_rename] at hev
      change (eval fun x => t * p x.succ) D = 0
      exact hev.symm
    let Q : Polynomial k := ∑ i ∈ Finset.range (D.totalDegree + 1),
      Polynomial.C (eval (p ∘ Fin.succ) (homogeneousComponent i D)) * Polynomial.X ^ i
    have hQ_zero : ∀ t : k, Q.eval t = 0 := fun t => by
      have hsum : D = ∑ i ∈ Finset.range (D.totalDegree + 1), homogeneousComponent i D :=
        (sum_homogeneousComponent D).symm
      have hev := ht_D t
      conv_lhs at hev => rw [hsum, map_sum]
      change (Polynomial.evalRingHom t) Q = 0
      simp only [Q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [← hev]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(homogeneousComponent_isHomogeneous i D).eval_smul, mul_comm]
    have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q (by
      simpa [Polynomial.IsRoot, hQ_zero] using Set.infinite_univ)
    by_cases hk₀_lt : k₀ < D.totalDegree + 1
    · have hcoeff := congrArg (fun q : Polynomial k => q.coeff k₀) hQ0
      simp only [Q, Polynomial.coeff_zero] at hcoeff
      rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
      rw [Finset.sum_eq_single k₀ (fun j _ hj => ite_eq_right (Ne.symm hj))
        (fun h => absurd (Finset.mem_range.mpr hk₀_lt) h)] at hcoeff
      simpa using hcoeff
    · have h0 : D_hom = 0 := homogeneousComponent_eq_zero _ _ (by omega)
      exact absurd h0 hDk₀
  -- Define the finite set S₁ of directions (u, v) where D_hom(u, v) = 0
  let P_hom : Polynomial k := eval₂ Polynomial.C ![Polynomial.X, 1] D_hom
  have hP_hom_ne : P_hom ≠ 0 := by
    intro hP0
    apply hDk₀
    ext d'
    by_cases hd' : d' 0 + d' 1 = k₀
    · have hc := congrArg (fun q : Polynomial k => q.coeff (d' 0)) hP0
      simp only [P_hom, Polynomial.coeff_zero] at hc
      rw [MvPolynomial.eval₂_eq, ← Polynomial.lcoeff_apply, map_sum] at hc
      have hcoeff_eq : (∑ m ∈ D_hom.support, Polynomial.lcoeff k (d' 0)
          (Polynomial.C (D_hom.coeff m) * ∏ i ∈ m.support, (![Polynomial.X, 1] i) ^ m i)) =
          D_hom.coeff d' := by
        have hterm : ∀ m ∈ D_hom.support, Polynomial.lcoeff k (d' 0)
            (Polynomial.C (D_hom.coeff m) * ∏ i ∈ m.support, (![Polynomial.X, 1] i) ^ m i) =
            if m = d' then D_hom.coeff d' else 0 := by
          intro m hm
          have hm_deg : m 0 + m 1 = k₀ := by
            have := hD_hom_isHom (mem_support_iff.mp hm)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
          rw [prod_support_eq_fintype]
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow,
            mul_one, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          by_cases hmd : m = d'
          · subst hmd; simp
          · have hm0 : d' 0 ≠ m 0 := fun h => hmd (by
              ext i; fin_cases i
              · exact h.symm
              · change m 1 = d' 1; omega)
            simp [hm0, hmd]
        rw [Finset.sum_congr rfl hterm]
        by_cases hmem : d' ∈ D_hom.support
        · simp [hmem]
        · simp [notMem_support_iff.mp hmem]
      rw [hcoeff_eq] at hc
      exact hc
    · have hmem_not : d' ∉ D_hom.support := fun h =>
        hd' (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
          hD_hom_isHom (mem_support_iff.mp h))
      simpa using (notMem_support_iff.mp hmem_not)
  -- For each (u, v) ∈ S₁, either F(T, u, v) ≠ 0 or G(T, u, v) ≠ 0
  let S₁ : Finset (k × k) := insert (1, 0) (P_hom.roots.toFinset.image (fun r => (r, 1)))
  have h_dir : ∀ p : Fin 3 → k, (p 1, p 2) ≠ (0, 0) → eval (p ∘ Fin.succ) D_hom = 0 →
      ∃ (uv : k × k) (t : k), uv ∈ S₁ ∧ t ≠ 0 ∧ p 1 = t * uv.1 ∧ p 2 = t * uv.2 := by
    intro p hp12 hpD
    by_cases hp2 : p 2 = 0
    · have hp1 : p 1 ≠ 0 := fun h => hp12 (Prod.ext h hp2)
      refine ⟨(1, 0), p 1, Finset.mem_insert_self _ _, hp1, by simp, by simp [hp2]⟩
    · refine ⟨(p 1 / p 2, 1), p 2, Finset.mem_insert_of_mem ?_, hp2,
        by field_simp [hp2], by simp⟩
      refine Finset.mem_image.mpr ⟨p 1 / p 2, Multiset.mem_toFinset.mpr ?_, rfl⟩
      rw [Polynomial.mem_roots hP_hom_ne, Polynomial.IsRoot]
      have hev1 : P_hom.eval (p 1 / p 2) = eval ![p 1 / p 2, 1] D_hom := by
        rw [polynomial_eval_eval₂]
        exact congrArg (fun φ => eval φ D_hom) (funext fun i => by fin_cases i <;> simp)
      have hev2 : (p 2) ^ k₀ * eval ![p 1 / p 2, 1] D_hom = eval (p ∘ Fin.succ) D_hom := by
        rw [← hD_hom_isHom.eval_smul (p 2) ![p 1 / p 2, 1]]
        exact congrArg (fun φ => eval φ D_hom) (funext fun i => by
          fin_cases i
          · simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hp2]
          · simp [Pi.smul_apply, smul_eq_mul])
      rw [hev1]
      have hmul : (p 2) ^ k₀ * eval ![p 1 / p 2, 1] D_hom = 0 := hev2.trans hpD
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k₀ hp2)
  have hirr_X : ∀ i : Fin 3, Irreducible (X i : MvPolynomial (Fin 3) k) := by
    intro i
    let e₀ := (renameEquiv k (Equiv.swap 0 i)).trans (finSuccEquiv k 2)
    have hX : e₀ (X i) = Polynomial.X := by
      simp [e₀, Equiv.swap_apply_right, finSuccEquiv_X_zero]
    have hirr : Irreducible (e₀ (X i)) := hX ▸ Polynomial.irreducible_X
    exact (MulEquiv.irreducible_iff e₀.toMulEquiv).mp hirr
  have hdvd_of_eval_line : ∀ {Q : MvPolynomial (Fin 3) k} {dQ : ℕ} (hQ : Q.IsHomogeneous dQ)
      {u v : k} (huv : (u, v) ≠ (0, 0)),
      eval₂ Polynomial.C ![Polynomial.X, Polynomial.C u, Polynomial.C v] Q = 0 →
      (C v * X 1 - C u * X 2) ∣ Q := by
    intro Q dQ hQ u v huv hQ0
    by_cases hv : v = 0
    · subst hv
      have hu : u ≠ 0 := fun h => huv (Prod.ext h rfl)
      simp only [map_zero, zero_mul, zero_sub, neg_dvd]
      have hX2 : X 2 ∣ Q := by
        apply mv_X_dvd_of_coeff_zero 2
        intro d' hd'
        by_contra hc0
        have hm_mem : d' ∈ Q.support := mem_support_iff.mpr hc0
        have hm_deg : d' 0 + d' 1 + d' 2 = dQ := by
          have := hQ (mem_support_iff.mp hm_mem)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using this
        have hc := congrArg (fun q : Polynomial k => q.coeff (d' 0)) hQ0
        rw [Polynomial.coeff_zero, MvPolynomial.eval₂_eq, ← Polynomial.lcoeff_apply, map_sum] at hc
        have hterm : ∀ m ∈ Q.support, Polynomial.lcoeff k (d' 0)
            (Polynomial.C (Q.coeff m) * ∏ i ∈ m.support, (![Polynomial.X, Polynomial.C u, 0] i) ^ m i) =
            if m = d' then Q.coeff d' * u ^ d' 1 else 0 := by
          intro m hm
          have hm_d : m 0 + m 1 + m 2 = dQ := by
            have := hQ (mem_support_iff.mp hm)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using this
          rw [prod_support_eq_fintype]
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]
          by_cases hm2 : m 2 = 0
          · rw [hm2, pow_zero, mul_one, ← Polynomial.C_pow, mul_left_comm, ← Polynomial.C_mul,
              Polynomial.lcoeff_apply, mul_comm (Polynomial.X ^ m 0), Polynomial.coeff_C_mul_X_pow]
            by_cases hmd : m = d'
            · subst hmd; simp
            · have hm0 : d' 0 ≠ m 0 := fun h => hmd (by
                ext i; fin_cases i
                · exact h.symm
                · change m 1 = d' 1; omega
                · change m 2 = d' 2; omega)
              simp [hm0, hmd]
          · change Polynomial.lcoeff k (d' 0) (Polynomial.C (Q.coeff m) *
              (Polynomial.X ^ m 0 * Polynomial.C u ^ m 1 * (0 : Polynomial k) ^ m 2)) = _
            rw [zero_pow hm2, mul_zero, mul_zero, map_zero]
            have hmd : m ≠ d' := fun h => hm2 (by rw [h]; exact hd')
            simp [hmd]
        have hsum : (∑ m ∈ Q.support, Polynomial.lcoeff k (d' 0)
            (Polynomial.C (Q.coeff m) * ∏ i ∈ m.support, (![Polynomial.X, Polynomial.C u, 0] i) ^ m i)) =
            Q.coeff d' * u ^ d' 1 := by
          rw [Finset.sum_eq_single d'
            (fun m hm hmd => by rw [hterm m hm, ite_eq_right (fun h => absurd h hmd)])
            (fun h => absurd hm_mem h), hterm d' hm_mem]
          simp
        simp only [map_zero] at hc
        rw [hsum] at hc
        exact mul_ne_zero hc0 (pow_ne_zero _ hu) hc
      exact dvd_trans (by refine ⟨C u⁻¹, by rw [mul_right_comm, ← C_mul, mul_inv_cancel₀ hu, map_one, one_mul]⟩) hX2
    · let Φ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
        AlgEquiv.ofAlgHom
          (aeval ![X 0, C v⁻¹ * (X 1 + C u * X 2), X 2])
          (aeval ![X 0, C v * X 1 - C u * X 2, X 2])
          (by ext i; fin_cases i <;> simp [← mul_assoc, ← C_mul, mul_inv_cancel₀ hv])
          (by ext i; fin_cases i <;> simp [← mul_assoc, ← C_mul, inv_mul_cancel₀ hv])
      have hΦ_X1 : Φ.symm (X 1) = C v * X 1 - C u * X 2 := by
        simp [Φ]
      rw [← hΦ_X1]
      have hX1_dvd : X 1 ∣ Φ Q := by
        have hΦQ_hom : (Φ Q).IsHomogeneous dQ := by
          refine isHomogeneous_aeval_degreeOne (fun i => ?_) hQ
          fin_cases i
          · simpa using isHomogeneous_X k (0 : Fin 3)
          · exact ((isHomogeneous_X k (1 : Fin 3)).add
              ((isHomogeneous_X k (2 : Fin 3)).C_mul u)).C_mul v⁻¹
          · simpa using isHomogeneous_X k (2 : Fin 3)
        -- Evaluate Φ Q at ![Polynomial.X, 0, 1]
        have hΦQ_eval : eval₂ Polynomial.C ![Polynomial.X, 0, 1] (Φ Q) = 0 := by
          ext j
          rw [Polynomial.coeff_zero]
          -- It suffices to show evaluation at every t : k is 0
          have ht : ∀ t : k, (eval₂ Polynomial.C ![Polynomial.X, 0, 1] (Φ Q)).eval t = 0 := by
            intro t
            have hev1 : (eval₂ Polynomial.C ![Polynomial.X, 0, 1] (Φ Q)).eval t =
                eval ![t, 0, 1] (Φ Q) := by
              rw [polynomial_eval_eval₂]
              exact congrArg (fun φ => eval φ (Φ Q)) (funext fun i => by fin_cases i <;> simp)
            have hev2 : eval ![t, 0, 1] (Φ Q) = eval ![t, v⁻¹ * u, 1] Q := by
              change eval ![t, 0, 1] (aeval ![X 0, C v⁻¹ * (X 1 + C u * X 2), X 2] Q) =
                eval ![t, v⁻¹ * u, 1] Q
              rw [eval_aeval_apply]
              exact congrArg (fun φ => eval φ Q) (funext fun i => by fin_cases i <;> simp)
            have hev3 : v ^ dQ * eval ![t, v⁻¹ * u, 1] Q = eval ![v * t, u, v] Q := by
              rw [← hQ.eval_smul v ![t, v⁻¹ * u, 1]]
              exact congrArg (fun φ => eval φ Q) (funext fun i => by
                fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hv])
            have hev4 : eval ![v * t, u, v] Q = 0 := by
              have hc := congrArg (Polynomial.eval (v * t)) hQ0
              have hev_eq : (eval₂ Polynomial.C ![Polynomial.X, Polynomial.C u, Polynomial.C v] Q).eval (v * t) =
                  eval ![v * t, u, v] Q := by
                rw [polynomial_eval_eval₂]
                exact congrArg (fun φ => eval φ Q) (funext fun i => by fin_cases i <;> simp)
              rwa [hev_eq, Polynomial.eval_zero] at hc
            rw [hev1, hev2]
            rw [hev4] at hev3
            exact (mul_eq_zero.mp hev3).resolve_left (pow_ne_zero dQ hv)
          have hpoly0 : eval₂ Polynomial.C ![Polynomial.X, 0, 1] (Φ Q) = 0 :=
            Polynomial.eq_zero_of_infinite_isRoot _ (by
              simpa [Polynomial.IsRoot, ht] using Set.infinite_univ)
          rw [hpoly0, Polynomial.coeff_zero]
        apply mv_X_dvd_of_coeff_zero 1
        intro d' hd'
        by_contra hc0
        have hm_mem : d' ∈ (Φ Q).support := mem_support_iff.mpr hc0
        have hm_deg : d' 0 + d' 1 + d' 2 = dQ := by
          have := hΦQ_hom (mem_support_iff.mp hm_mem)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using this
        have hc := congrArg (fun q : Polynomial k => q.coeff (d' 0)) hΦQ_eval
        rw [Polynomial.coeff_zero, MvPolynomial.eval₂_eq, ← Polynomial.lcoeff_apply, map_sum] at hc
        have hterm : ∀ m ∈ (Φ Q).support, Polynomial.lcoeff k (d' 0)
            (Polynomial.C ((Φ Q).coeff m) * ∏ i ∈ m.support, (![Polynomial.X, 0, 1] i) ^ m i) =
            if m = d' then (Φ Q).coeff d' else 0 := by
          intro m hm
          have hm_d : m 0 + m 1 + m 2 = dQ := by
            have := hΦQ_hom (mem_support_iff.mp hm)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using this
          rw [prod_support_eq_fintype]
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero]
          change Polynomial.lcoeff k (d' 0) (Polynomial.C ((Φ Q).coeff m) *
            (Polynomial.X ^ m 0 * (0 : Polynomial k) ^ m 1 * (1 : Polynomial k) ^ m 2)) = _
          rw [one_pow, mul_one]
          by_cases hm1 : m 1 = 0
          · rw [hm1, pow_zero, mul_one, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            by_cases hmd : m = d'
            · subst hmd; simp
            · have hm0 : d' 0 ≠ m 0 := fun h => hmd (by
                ext i; fin_cases i
                · exact h.symm
                · change m 1 = d' 1; omega
                · change m 2 = d' 2; omega)
              simp [hm0, hmd]
          · rw [zero_pow hm1, mul_zero, mul_zero, map_zero]
            have hmd : m ≠ d' := fun h => hm1 (by rw [h]; exact hd')
            simp [hmd]
        have hsum : (∑ m ∈ (Φ Q).support, Polynomial.lcoeff k (d' 0)
            (Polynomial.C ((Φ Q).coeff m) * ∏ i ∈ m.support, (![Polynomial.X, 0, 1] i) ^ m i)) =
            (Φ Q).coeff d' := by
          rw [Finset.sum_eq_single d'
            (fun m hm hmd => by rw [hterm m hm, ite_eq_right (fun h => absurd h hmd)])
            (fun h => absurd hm_mem h), hterm d' hm_mem]
          simp
        rw [hsum] at hc
        exact hc0 hc
      have hmap := map_dvd Φ.symm.toRingHom hX1_dvd
      simpa using hmap
  -- For each uv ∈ S₁, the set of t : k such that eval ![t, uv.1, uv.2] F = 0 ∧ eval ![t, uv.1, uv.2] G = 0 is finite
  have h_fin_t : ∀ uv ∈ S₁, ∃ T : Finset k, ∀ t : k,
      eval ![t, uv.1, uv.2] F = 0 → eval ![t, uv.1, uv.2] G = 0 → t ∈ T := by
    intro uv huv
    let f₁ : Polynomial k := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C uv.1, Polynomial.C uv.2] F
    let g₁ : Polynomial k := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C uv.1, Polynomial.C uv.2] G
    by_cases hf₁ : f₁ = 0
    · by_cases hg₁ : g₁ = 0
      · -- Then (uv.2 * X 1 - uv.1 * X 2) divides both F and G, contradicting hcop
        exfalso
        have huv_ne : uv ≠ (0, 0) := by
          rcases Finset.mem_insert.mp huv with rfl | h
          · simp
          · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
            simp
        let L : MvPolynomial (Fin 3) k := C uv.2 * X 1 - C uv.1 * X 2
        have hL_irr : Irreducible L := by
          by_cases hv : uv.2 = 0
          · have hu : uv.1 ≠ 0 := fun h => huv_ne (Prod.ext h hv)
            have hL_eq : L = C (-uv.1) * X 2 := by simp [L, hv]
            rw [hL_eq]
            exact (Associated.irreducible_iff (associated_unit_mul_left _ _
              (RingHom.isUnit_map C (Ne.isUnit (neg_ne_zero.mpr hu))))).mpr (hirr_X 2)
          · let Φ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
              AlgEquiv.ofAlgHom
                (aeval ![X 0, C uv.2⁻¹ * (X 1 + C uv.1 * X 2), X 2])
                (aeval ![X 0, C uv.2 * X 1 - C uv.1 * X 2, X 2])
                (by ext i; fin_cases i <;> simp [← mul_assoc, ← C_mul, mul_inv_cancel₀ hv])
                (by ext i; fin_cases i <;> simp [← mul_assoc, ← C_mul, inv_mul_cancel₀ hv])
            have hΦ_X1 : Φ.symm (X 1) = L := by
              change (aeval ![X 0, C uv.2 * X 1 - C uv.1 * X 2, X 2] (X 1) : MvPolynomial (Fin 3) k) = L
              simp [L]
            rw [← hΦ_X1]
            exact (MulEquiv.irreducible_iff Φ.symm.toMulEquiv).mpr (hirr_X 1)
        have hL_dvd_F : L ∣ F := hdvd_of_eval_line hF huv_ne hf₁
        have hL_dvd_G : L ∣ G := hdvd_of_eval_line hG huv_ne hg₁
        exact hL_irr.not_isUnit (hcop L hL_dvd_F hL_dvd_G)
      · refine ⟨g₁.roots.toFinset, fun t _ hg => Multiset.mem_toFinset.mpr ?_⟩
        rw [Polynomial.mem_roots hg₁, Polynomial.IsRoot]
        have hev : g₁.eval t = eval ![t, uv.1, uv.2] G := by
          rw [polynomial_eval_eval₂]
          exact congrArg (fun φ => eval φ G) (funext fun i => by fin_cases i <;> simp)
        rw [hev]
        exact hg
    · refine ⟨f₁.roots.toFinset, fun t hf _ => Multiset.mem_toFinset.mpr ?_⟩
      rw [Polynomial.mem_roots hf₁, Polynomial.IsRoot]
      have hev : f₁.eval t = eval ![t, uv.1, uv.2] F := by
        rw [polynomial_eval_eval₂]
        exact congrArg (fun φ => eval φ F) (funext fun i => by fin_cases i <;> simp)
      rw [hev]
      exact hf
  choose T_fn hT_fn using h_fin_t
  let S : Finset (Fin 3 → k) :=
    S₁.attach.biUnion fun ⟨uv, huv⟩ => (T_fn uv huv).image fun t => ![t, uv.1, uv.2]
  have hS_cov : ∀ p : Fin 3 → k, (p 1, p 2) ≠ (0, 0) → eval p F = 0 → eval p G = 0 →
      ∃ q ∈ S, ∃ s : k, s ≠ 0 ∧ p = s • q := by
    intro p hp12 hpF hpG
    obtain ⟨uv, s, huv, hs0, hp1, hp2⟩ := h_dir p hp12 (hp_Dhom p hpF hpG)
    have hp_eq : p = s • ![p 0 / s, uv.1, uv.2] := by
      ext i; fin_cases i
      · simp [mul_div_cancel₀ _ hs0]
      · exact hp1
      · exact hp2
    have hqF : eval ![p 0 / s, uv.1, uv.2] F = 0 := by
      have := hF.eval_smul s ![p 0 / s, uv.1, uv.2]
      rw [← hp_eq, hpF] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero m hs0)
    have hqG : eval ![p 0 / s, uv.1, uv.2] G = 0 := by
      have := hG.eval_smul s ![p 0 / s, uv.1, uv.2]
      rw [← hp_eq, hpG] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero n hs0)
    have ht_mem : p 0 / s ∈ T_fn uv huv := hT_fn uv huv (p 0 / s) hqF hqG
    refine ⟨![p 0 / s, uv.1, uv.2], Finset.mem_biUnion.mpr ⟨⟨uv, huv⟩, Finset.mem_attach _ _,
      Finset.mem_image.mpr ⟨p 0 / s, ht_mem, rfl⟩⟩, s, hs0, hp_eq⟩
  -- Pick b and a avoiding all q ∈ S
  let bad_b : Finset k := S.image fun q => -q 0 / q 2
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset bad_b
  let bad_a : Finset k := S.image fun q => -(q 0 + b * q 2) / q 1
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset bad_a
  refine ⟨a, b, fun p hp hpF hpG => ?_⟩
  by_cases hp12 : (p 1, p 2) = (0, 0)
  · have hp1 : p 1 = 0 := congrArg Prod.fst hp12
    have hp2 : p 2 = 0 := congrArg Prod.snd hp12
    have hp0 : p 0 ≠ 0 := fun h => hp (by ext i; fin_cases i <;> assumption)
    simpa [hp1, hp2] using hp0
  · obtain ⟨q, hqS, s, hs0, rfl⟩ := hS_cov p hp12 hpF hpG
    have hq12 : (q 1, q 2) ≠ (0, 0) := fun h => hp12 (by
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      dsimp at h1 h2
      exact Prod.ext (by simp [Pi.smul_apply, smul_eq_mul, h1])
        (by simp [Pi.smul_apply, smul_eq_mul, h2]))
    have hq_ne : q 0 + a * q 1 + b * q 2 ≠ 0 := by
      by_cases hq1 : q 1 = 0
      · have hq2 : q 2 ≠ 0 := fun h => hq12 (Prod.ext hq1 h)
        intro h0
        apply hb
        refine Finset.mem_image.mpr ⟨q, hqS, ?_⟩
        rw [hq1, mul_zero, add_zero] at h0
        field_simp [hq2]
        linear_combination -h0
      · intro h0
        apply ha
        refine Finset.mem_image.mpr ⟨q, hqS, ?_⟩
        field_simp [hq1]
        linear_combination -h0
    simp only [Pi.smul_apply, smul_eq_mul]
    have heq : s * q 0 + a * (s * q 1) + b * (s * q 2) = s * (q 0 + a * q 1 + b * q 2) := by ring
    rw [heq]
    exact mul_ne_zero hs0 hq_ne

private lemma dvd_of_dvd_mul_right_of_coprime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a b c : R}
    (hcop : ∀ d, d ∣ a → d ∣ b → IsUnit d) (habc : a ∣ c * b) : a ∣ c := by
  by_cases ha0 : a = 0
  · subst ha0
    have hcb : c * b = 0 := zero_dvd_iff.mp habc
    rcases mul_eq_zero.mp hcb with rfl | rfl
    · exact dvd_refl 0
    · exact (hcop 0 (dvd_refl 0) (dvd_refl 0)).dvd
  obtain ⟨s, hs_prime, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha0
  have hprod : ∀ s : Multiset R, ∀ c : R, (∀ x ∈ s, Prime x) →
      (∀ d, d ∣ s.prod → d ∣ b → IsUnit d) → s.prod ∣ c * b → s.prod ∣ c := by
    intro s c hs hcop_s hdvd
    induction s using Multiset.induction_on generalizing c with
    | empty => simp
    | @cons x s ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp, Multiset.prod_cons] at hs hcop_s hdvd ⊢
      have hx_prime := hs.1
      have hx_ndvd_b : ¬ x ∣ b := fun hxb =>
        hx_prime.not_isUnit (hcop_s x (dvd_mul_right x _) hxb)
      have hx_dvd_c : x ∣ c :=
        (hx_prime.dvd_or_dvd ((dvd_mul_right x _).trans hdvd)).resolve_right hx_ndvd_b
      obtain ⟨c', rfl⟩ := hx_dvd_c
      have hs_dvd : s.prod ∣ c' * b := by
        obtain ⟨k, hk⟩ := hdvd
        exact ⟨k, mul_left_cancel₀ hx_prime.ne_zero (by linear_combination hk)⟩
      have hcop_s' : ∀ d, d ∣ s.prod → d ∣ b → IsUnit d :=
        fun d hd hdb => hcop_s d (hd.trans (dvd_mul_left _ _)) hdb
      exact mul_dvd_mul_left x (ih c' hs.2 hcop_s' hs_dvd)
  have hcop_s : ∀ d, d ∣ s.prod → d ∣ b → IsUnit d :=
    fun d hd hdb => hcop d (hd.trans hs_assoc.dvd) hdb
  exact hs_assoc.symm.dvd.trans (hprod s c hs_prime hcop_s (hs_assoc.dvd.trans habc))

private lemma linearForm_nonZeroDivisor {k : Type*} [Field k] [IsAlgClosed k]
    {F G : MvPolynomial (Fin 3) k} {m n : ℕ}
    (hm : 1 ≤ m) (_hn : 1 ≤ n)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (a b : k)
    (hmiss : ∀ p : Fin 3 → k, p ≠ 0 → eval p F = 0 → eval p G = 0 →
      p 0 + a * p 1 + b * p 2 ≠ 0) :
    ∀ A : MvPolynomial (Fin 3) k,
      (X 0 + C a * X 1 + C b * X 2) * A ∈ Ideal.span {F, G} →
      A ∈ Ideal.span {F, G} := by
  let L : MvPolynomial (Fin 3) k := X 0 + C a * X 1 + C b * X 2
  let Φ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
    AlgEquiv.ofAlgHom
      (aeval ![X 0 + C a * X 1 + C b * X 2, X 1, X 2])
      (aeval ![X 0 - C a * X 1 - C b * X 2, X 1, X 2])
      (by ext i; fin_cases i <;> simp; ring)
      (by ext i; fin_cases i <;> simp; ring)
  have hΦ_X0 : Φ (X 0) = L := by simp [Φ, L]
  have hΦs_L : Φ.symm L = X 0 := by
    rw [← hΦ_X0, Φ.symm_apply_apply]
  let F' := Φ.symm F
  let G' := Φ.symm G
  have hF'_hom : F'.IsHomogeneous m := by
    refine isHomogeneous_aeval_degreeOne (fun i => ?_) hF
    fin_cases i
    · exact ((isHomogeneous_X k (0 : Fin 3)).sub ((isHomogeneous_X k (1 : Fin 3)).C_mul a)).sub
        ((isHomogeneous_X k (2 : Fin 3)).C_mul b)
    · simpa using isHomogeneous_X k (1 : Fin 3)
    · simpa using isHomogeneous_X k (2 : Fin 3)
  have hG'_hom : G'.IsHomogeneous n := by
    refine isHomogeneous_aeval_degreeOne (fun i => ?_) hG
    fin_cases i
    · exact ((isHomogeneous_X k (0 : Fin 3)).sub ((isHomogeneous_X k (1 : Fin 3)).C_mul a)).sub
        ((isHomogeneous_X k (2 : Fin 3)).C_mul b)
    · simpa using isHomogeneous_X k (1 : Fin 3)
    · simpa using isHomogeneous_X k (2 : Fin 3)
  let π₀ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k := aeval (Fin.cases 0 X)
  let Fbar := π₀ F'
  let Gbar := π₀ G'
  have hq_miss : ∀ q : Fin 3 → k, q ≠ 0 → eval q F' = 0 → eval q G' = 0 → q 0 ≠ 0 := by
    intro q hq hqF hqG
    let p : Fin 3 → k := ![q 0 - a * q 1 - b * q 2, q 1, q 2]
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hq
      ext i; fin_cases i
      · have h0 := congrFun hp0 0
        have h1 := congrFun hp0 1
        have h2 := congrFun hp0 2
        dsimp [p] at h0 h1 h2
        rw [h1, h2] at h0
        simpa using h0
      · exact congrFun hp0 1
      · exact congrFun hp0 2
    have hev_F : eval q F' = eval p F := by
      change eval q (aeval ![X 0 - C a * X 1 - C b * X 2, X 1, X 2] F) = eval p F
      rw [eval_aeval_apply]
      exact congrArg (fun φ => eval φ F) (funext fun i => by fin_cases i <;> simp [p])
    have hev_G : eval q G' = eval p G := by
      change eval q (aeval ![X 0 - C a * X 1 - C b * X 2, X 1, X 2] G) = eval p G
      rw [eval_aeval_apply]
      exact congrArg (fun φ => eval φ G) (funext fun i => by fin_cases i <;> simp [p])
    rw [hev_F] at hqF
    rw [hev_G] at hqG
    have hneq := hmiss p hp_ne hqF hqG
    have hq0 : p 0 + a * p 1 + b * p 2 = q 0 := by
      change (q 0 - a * q 1 - b * q 2) + a * q 1 + b * q 2 = q 0
      ring
    rwa [hq0] at hneq
  have heval_π₀ : ∀ (P : MvPolynomial (Fin 3) k) (w : Fin 2 → k),
      eval (Fin.cases 0 w) P = eval w (π₀ P) := by
    intro P w
    dsimp only [π₀]
    rw [eval_aeval_apply]
    exact congrArg (fun φ => eval φ P) (funext fun i => by
      fin_cases i
      · simp
      · exact (eval_X 0).symm
      · exact (eval_X 1).symm)
  have hcop_bar : ∀ d : MvPolynomial (Fin 2) k, d ∣ Fbar → d ∣ Gbar → IsUnit d := by
    intro d hdF hdG
    by_contra hnu
    obtain ⟨w, hw0, hwd⟩ := exists_ne_zero_root_fin2 hnu
    have hwF : eval w Fbar = 0 := by
      obtain ⟨u, hu⟩ := hdF
      rw [hu, map_mul, hwd, zero_mul]
    have hwG : eval w Gbar = 0 := by
      obtain ⟨u, hu⟩ := hdG
      rw [hu, map_mul, hwd, zero_mul]
    let q : Fin 3 → k := Fin.cases 0 w
    have hq_ne : q ≠ 0 := fun h => hw0 (funext fun i => by simpa [q] using congrFun h i.succ)
    have hqF : eval q F' = 0 := by rwa [heval_π₀ F' w]
    have hqG : eval q G' = 0 := by rwa [heval_π₀ G' w]
    exact hq_miss q hq_ne hqF hqG rfl
  have hGbar_ne : Gbar ≠ 0 := by
    intro h0
    have hFbar_nu : ¬ IsUnit Fbar := by
      intro hu
      have hF'0 : eval 0 F' = 0 := by
        have h := hF'_hom.eval_smul (0 : k) 0
        simpa [zero_pow (by omega : m ≠ 0)] using h
      have hev0 : eval 0 Fbar = eval 0 F' := by
        have hz : (Fin.cases 0 (0 : Fin 2 → k) : Fin 3 → k) = 0 := by
          ext i; fin_cases i <;> rfl
        rw [← hz, heval_π₀ F' 0]
      have h0' : eval 0 Fbar = 0 := hev0.trans hF'0
      obtain ⟨u, hu'⟩ := hu.exists_right_inv
      have := congrArg (eval 0) hu'
      rw [map_mul, map_one, h0', zero_mul] at this
      exact zero_ne_one this
    obtain ⟨w, hw0, hwF⟩ := exists_ne_zero_root_fin2 hFbar_nu
    have hwG : eval w Gbar = 0 := by simp [h0]
    let q : Fin 3 → k := Fin.cases 0 w
    have hq_ne : q ≠ 0 := fun h => hw0 (funext fun i => by simpa [q] using congrFun h i.succ)
    have hqF : eval q F' = 0 := by rwa [heval_π₀ F' w]
    have hqG : eval q G' = 0 := by rwa [heval_π₀ G' w]
    exact hq_miss q hq_ne hqF hqG rfl
  have hker_π₀ : ∀ Q : MvPolynomial (Fin 3) k, π₀ Q = 0 → X 0 ∣ Q := by
    let e := finSuccEquiv k 2
    have hcoeff0 : ∀ Q : MvPolynomial (Fin 3) k, (e Q).coeff 0 = π₀ Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp [e, π₀, finSuccEquiv_apply]
      | add x y hx hy => simp [hx, hy]
      | mul_X x i hx =>
        fin_cases i
        · rw [map_mul]
          change (e x * e (X 0)).coeff 0 = π₀ (x * X 0)
          dsimp only [e]
          rw [finSuccEquiv_X_zero, Polynomial.coeff_mul_X_zero]; simp [π₀]
        · rw [map_mul]
          change (e x * e (X (Fin.succ 0))).coeff 0 = π₀ (x * X (Fin.succ 0))
          dsimp only [e]
          rw [finSuccEquiv_X_succ, Polynomial.coeff_mul_C, hx]; simp [π₀]; exact Or.inl rfl
        · rw [map_mul]
          change (e x * e (X (Fin.succ 1))).coeff 0 = π₀ (x * X (Fin.succ 1))
          dsimp only [e]
          rw [finSuccEquiv_X_succ, Polynomial.coeff_mul_C, hx]; simp [π₀]; exact Or.inl rfl
    intro Q hQ0
    have hXdvd : Polynomial.X ∣ e Q := by
      rw [Polynomial.X_dvd_iff, hcoeff0 Q, hQ0]
    have hmap := map_dvd e.symm.toRingHom hXdvd
    have hsymm_X : e.symm Polynomial.X = X 0 := by
      apply e.injective; simp [e, finSuccEquiv_X_zero]
    simpa [e, hsymm_X] using hmap
  intro A hLA
  rw [Ideal.mem_span_pair] at hLA ⊢
  obtain ⟨U, V, hUV⟩ := hLA
  change U * F + V * G = L * A at hUV
  have hUV' := congrArg Φ.symm hUV
  simp only [map_add, map_mul, hΦs_L] at hUV'
  have hbar := congrArg π₀ hUV'
  have hπ0 : π₀ (X 0) = 0 := by simp [π₀]
  rw [map_add, map_mul, map_mul, map_mul, hπ0, zero_mul] at hbar

  have hdvd_U : Gbar ∣ π₀ (Φ.symm U) := by
    have h1 : Gbar ∣ π₀ (Φ.symm U) * Fbar := ⟨-π₀ (Φ.symm V), by linear_combination -hbar.symm⟩
    exact dvd_of_dvd_mul_right_of_coprime (fun d hdG hdF => hcop_bar d hdF hdG) h1
  obtain ⟨Wbar, hWbar⟩ := hdvd_U
  have hVbar : π₀ (Φ.symm V) = -Wbar * Fbar := by
    have hmul : Gbar * (π₀ (Φ.symm V) + Wbar * Fbar) = 0 := by
      calc Gbar * (π₀ (Φ.symm V) + Wbar * Fbar)
          = (Wbar * Gbar) * Fbar + π₀ (Φ.symm V) * Gbar := by ring
        _ = π₀ (Φ.symm U) * Fbar + π₀ (Φ.symm V) * Gbar := by rw [hWbar]; ring
        _ = 0 := hbar
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left hGbar_ne)
  have hπ_ren : ∀ P : MvPolynomial (Fin 2) k, π₀ (rename Fin.succ P) = P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp [π₀]
    | add x y hx hy => simp [hx, hy]
    | mul_X x i hx =>
      rw [map_mul, rename_X, map_mul, hx]
      dsimp [π₀]
      rw [aeval_X, Fin.cases_succ]
  let W := rename Fin.succ Wbar
  have hπW : π₀ W = Wbar := hπ_ren Wbar
  have hdvd_U1 : X 0 ∣ Φ.symm U - W * G' :=
    hker_π₀ _ (by simp only [map_sub, map_mul, hπW, hWbar]; ring)
  have hdvd_V1 : X 0 ∣ Φ.symm V + W * F' :=
    hker_π₀ _ (by simp only [map_add, map_mul, hπW, hVbar]; ring)
  obtain ⟨U₁, hU₁⟩ := hdvd_U1
  obtain ⟨V₁, hV₁⟩ := hdvd_V1
  have hU_eq : Φ.symm U = X 0 * U₁ + W * G' := eq_add_of_sub_eq hU₁
  have hV_eq : Φ.symm V = X 0 * V₁ - W * F' := eq_sub_of_add_eq hV₁
  have hX0A : X 0 * Φ.symm A = X 0 * (U₁ * F' + V₁ * G') := by
    change Φ.symm U * F' + Φ.symm V * G' = X 0 * Φ.symm A at hUV'
    rw [← hUV', hU_eq, hV_eq]
    ring
  have hX0_ne : (X 0 : MvPolynomial (Fin 3) k) ≠ 0 := X_ne_zero 0
  have hA' : Φ.symm A = U₁ * F' + V₁ * G' := mul_left_cancel₀ hX0_ne hX0A
  refine ⟨Φ U₁, Φ V₁, ?_⟩
  have hA := congrArg Φ hA'
  simp only [Φ.apply_symm_apply, map_add, map_mul, F', G'] at hA
  exact hA.symm

end NonZeroDivisorLine

section MainTheorems

private lemma eq_C_of_isHomogeneous_zero {k : Type*} [Field k]
    {P : MvPolynomial (Fin 3) k} (hP : P.IsHomogeneous 0) :
    P = C (P.coeff 0) := by
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hP
  refine Submodule.span_induction (fun _ hm => ?_) (by simp)
    (fun a b _ _ ha hb => by rw [ha, hb, ← C_add]; simp [coeff_C])
    (fun c a _ ha => by rw [ha, smul_eq_C_mul, ← C_mul]; simp [coeff_C]) hP
  obtain ⟨d', hd', rfl⟩ := hm
  simp only [Set.mem_ofPred] at hd'
  have hd0 : d' = 0 := by
    ext i
    have hle : d' i ≤ ∑ j : Fin 3, d' j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hsum : ∑ j : Fin 3, d' j = 0 := by
      rw [← finsupp_degree_eq_sum d']
      exact hd'
    change d' i = 0
    omega
  subst hd0
  simp [MvPolynomial.single_eq_monomial]

/-- **Max Noether's Fundamental Theorem (AF+BG Theorem)**, ideal-membership form. -/
theorem noether_af_bg_ideal {k : Type*} [Field k] [IsAlgClosed k]
    {F G H : MvPolynomial (Fin 3) k} {m n d : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (_hH : H.IsHomogeneous d)
    (hcop : ∀ D : MvPolynomial (Fin 3) k, D ∣ F → D ∣ G → IsUnit D)
    (htrans : ∀ p : Fin 3 → k, p ≠ 0 →
      eval p F = 0 → eval p G = 0 →
      LinearIndependent k ![fun i : Fin 3 => eval p (pderiv i F),
        fun i : Fin 3 => eval p (pderiv i G)])
    (hvan : ∀ p : Fin 3 → k, p ≠ 0 →
      eval p F = 0 → eval p G = 0 →
      eval p H = 0) :
    H ∈ Ideal.span {F, G} := by
  by_cases hF0 : F = 0
  · subst hF0
    have hGu : IsUnit G := hcop G (dvd_zero G) (dvd_refl G)
    rw [Ideal.span_pair_comm]
    have htop : Ideal.span {G, (0 : MvPolynomial (Fin 3) k)} = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hGu
    rw [htop]
    trivial
  by_cases hG0 : G = 0
  · subst hG0
    have hFu : IsUnit F := hcop F (dvd_refl F) (dvd_zero F)
    have htop : Ideal.span {F, (0 : MvPolynomial (Fin 3) k)} = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hFu
    rw [htop]
    trivial
  by_cases hm0 : m = 0
  · subst hm0
    have hFc : F = C (F.coeff 0) := eq_C_of_isHomogeneous_zero hF
    have hc0 : F.coeff 0 ≠ 0 := fun h => hF0 (by rw [hFc, h, map_zero])
    have hFu : IsUnit F := by rw [hFc]; exact RingHom.isUnit_map C (Ne.isUnit hc0)
    have htop : Ideal.span {F, G} = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hFu
    rw [htop]; trivial
  by_cases hn0 : n = 0
  · subst hn0
    have hGc : G = C (G.coeff 0) := eq_C_of_isHomogeneous_zero hG
    have hc0 : G.coeff 0 ≠ 0 := fun h => hG0 (by rw [hGc, h, map_zero])
    have hGu : IsUnit G := by rw [hGc]; exact RingHom.isUnit_map C (Ne.isUnit hc0)
    have htop : Ideal.span {F, G} = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hGu
    rw [htop]; trivial
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  -- Step 1: Colon ideal J = {s | s * H ∈ Ideal.span {F, G}} has zeroLocus k J ⊆ {0}
  let I := Ideal.span {F, G}
  let J : Ideal (MvPolynomial (Fin 3) k) := I.colon (Ideal.span {H})
  have hzero_J : zeroLocus k J ⊆ {(0 : Fin 3 → k)} := by
    intro p hp
    by_contra hp0
    rw [Set.mem_singleton_iff] at hp0
    have hex_s : ∃ s : MvPolynomial (Fin 3) k, eval p s ≠ 0 ∧ s * H ∈ I := by
      by_cases hpF : eval p F = 0
      · by_cases hpG : eval p G = 0
        · exact exists_nonvanishing_mul_mem_of_transverse hF hG _hH hp0 hpF hpG
            (hvan p hp0 hpF hpG) (htrans p hp0 hpF hpG)
        · refine ⟨G, hpG, I.mul_mem_right H (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
      · refine ⟨F, hpF, I.mul_mem_right H (Ideal.subset_span (Set.mem_insert _ _))⟩
    obtain ⟨s, hs_ne, hsH⟩ := hex_s
    have hsJ : s ∈ J := by
      rw [Submodule.mem_colon]
      intro y hy
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      change s * (H * r) ∈ I
      have hmul : s * (H * r) = (s * H) * r := by ring
      rw [hmul]
      exact I.mul_mem_right r hsH
    exact hs_ne (hp s hsJ)
  -- Step 2: Pick a linear form L missing all common projective zeros of F, G
  obtain ⟨a, b, hmiss⟩ := exists_linearForm_misses_common_zeros hF hG hcop
  let L : MvPolynomial (Fin 3) k := X 0 + C a * X 1 + C b * X 2
  have hL_rad : L ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro p hp
    have hp0 : p = 0 := Set.mem_singleton_iff.mp (hzero_J hp)
    subst hp0
    simp [L]
  obtain ⟨k_pow, hk_pow⟩ := hL_rad
  have hk_mem : L ^ k_pow * H ∈ I := by
    rw [Submodule.mem_colon] at hk_pow
    have h1 := hk_pow H (Ideal.subset_span (Set.mem_singleton H))
    simpa [smul_eq_mul, mul_comm] using h1
  -- Step 3: Cancel L^k_pow using linearForm_nonZeroDivisor
  have hcancel : ∀ N : ℕ, L ^ N * H ∈ I → H ∈ I := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro hN
      rw [pow_succ', mul_assoc] at hN
      exact ih (linearForm_nonZeroDivisor hm1 hn1 hF hG a b hmiss _ hN)
  exact hcancel k_pow hk_mem

/-- **Max Noether's Fundamental Theorem (AF+BG Theorem)**:
For homogeneous `F, G, H ∈ MvPolynomial (Fin 3) k` of degrees `m, n, d` over an algebraically
closed field `k`, if `F` and `G` have no common nonconstant factor, intersect transversely at
all common projective zeros, and `H` vanishes at every common projective zero of `F` and `G`,
then `H = A * F + B * G` for homogeneous `A, B` of degrees `d - m` and `d - n` (with
`A = 0` when `d < m`, `B = 0` when `d < n`). -/
theorem noether_af_bg {k : Type*} [Field k] [IsAlgClosed k]
    {F G H : MvPolynomial (Fin 3) k} {m n d : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hH : H.IsHomogeneous d)
    (hcop : ∀ D : MvPolynomial (Fin 3) k, D ∣ F → D ∣ G → IsUnit D)
    (htrans : ∀ p : Fin 3 → k, p ≠ 0 →
      eval p F = 0 → eval p G = 0 →
      LinearIndependent k ![fun i : Fin 3 => eval p (pderiv i F),
        fun i : Fin 3 => eval p (pderiv i G)])
    (hvan : ∀ p : Fin 3 → k, p ≠ 0 →
      eval p F = 0 → eval p G = 0 →
      eval p H = 0) :
    ∃ A B : MvPolynomial (Fin 3) k,
      (m ≤ d → A.IsHomogeneous (d - m)) ∧ (d < m → A = 0) ∧
      (n ≤ d → B.IsHomogeneous (d - n)) ∧ (d < n → B = 0) ∧
      H = A * F + B * G := by
  have hmem := noether_af_bg_ideal hF hG hH hcop htrans hvan
  rw [Ideal.mem_span_pair] at hmem
  obtain ⟨A', B', hAB'⟩ := hmem
  let A : MvPolynomial (Fin 3) k := if m ≤ d then homogeneousComponent (d - m) A' else 0
  let B : MvPolynomial (Fin 3) k := if n ≤ d then homogeneousComponent (d - n) B' else 0
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm; simp only [A, ite_eq_left hm]; exact homogeneousComponent_isHomogeneous _ _
  · intro hm; simp only [A, ite_eq_right (not_le.mpr hm)]
  · intro hn; simp only [B, ite_eq_left hn]; exact homogeneousComponent_isHomogeneous _ _
  · intro hn; simp only [B, ite_eq_right (not_le.mpr hn)]
  · have hcomp := congrArg (homogeneousComponent d) hAB'
    have hH_comp : homogeneousComponent d H = H := homogeneousComponent_eq_self hH
    have hmul_comp : ∀ (P Q : MvPolynomial (Fin 3) k) (degQ : ℕ), Q.IsHomogeneous degQ →
        homogeneousComponent d (P * Q) =
          (if degQ ≤ d then homogeneousComponent (d - degQ) P else 0) * Q := by
      intro P Q degQ hQ
      have hP_sum : P = ∑ i ∈ Finset.range (P.totalDegree + 1), homogeneousComponent i P :=
        (sum_homogeneousComponent P).symm
      conv_lhs => rw [hP_sum, Finset.sum_mul, map_sum]
      have hterm : ∀ i ∈ Finset.range (P.totalDegree + 1),
          homogeneousComponent d (homogeneousComponent i P * Q) =
            if i + degQ = d then homogeneousComponent i P * Q else 0 := by
        intro i _
        have hiQ : (homogeneousComponent i P * Q).IsHomogeneous (i + degQ) :=
          (homogeneousComponent_isHomogeneous i P).mul hQ
        by_cases hid : i + degQ = d
        · subst hid; rw [ite_eq_left rfl, homogeneousComponent_eq_self hiQ]
        · rw [ite_eq_right hid]
          rw [homogeneousComponent_of_mem hiQ, ite_eq_right (Ne.symm hid)]
      rw [Finset.sum_congr rfl hterm]
      by_cases hle : degQ ≤ d
      · rw [ite_eq_left hle]
        by_cases hlt : d - degQ < P.totalDegree + 1
        · rw [Finset.sum_eq_single (d - degQ)
            (fun i _ hi => ite_eq_right (by omega))
            (fun h => absurd (Finset.mem_range.mpr hlt) h)]
          rw [ite_eq_left (by omega)]
        · rw [Finset.sum_eq_zero (fun i hi => by
            have := Finset.mem_range.mp hi
            exact ite_eq_right (by omega))]
          rw [homogeneousComponent_eq_zero _ P (by omega), zero_mul]
      · rw [ite_eq_right hle, zero_mul]
        exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
    rw [hH_comp, map_add, hmul_comp A' F m hF, hmul_comp B' G n hG] at hcomp
    exact hcomp.symm

end MainTheorems

end NoetherAFBG
