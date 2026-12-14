module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

namespace SchroderBernsteinProjections

open scoped InnerProductSpace
open Filter Topology

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An orthogonal projection on a complex Hilbert space `H` is an idempotent,
self-adjoint bounded linear operator `P : H →L[ℂ] H`. -/
def IsOrthProj (P : H →L[ℂ] H) : Prop :=
  P * P = P ∧ ContinuousLinearMap.adjoint P = P

/-- Murray-von Neumann equivalence of projections: `P ∼ Q` if there exists a partial
isometry `V : H →L[ℂ] H` with initial projection `V† * V = P` and final projection
`V * V† = Q`. -/
def MvNEquiv (P Q : H →L[ℂ] H) : Prop :=
  ∃ V : H →L[ℂ] H, ContinuousLinearMap.adjoint V * V = P ∧ V * ContinuousLinearMap.adjoint V = Q

/-- Murray-von Neumann subequivalence of projections: `P ⪯ Q` if there exists an
orthogonal projection `P₁ ≤ Q` (i.e. `Q * P₁ = P₁`) such that `P ∼ P₁`. -/
def MvNSubequiv (P Q : H →L[ℂ] H) : Prop :=
  ∃ P₁ : H →L[ℂ] H, IsOrthProj P₁ ∧ Q * P₁ = P₁ ∧ MvNEquiv P P₁

end Definitions

section BasicLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_mul (A B : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (A * B) =
      ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A :=
  ContinuousLinearMap.adjoint_comp A B

omit [CompleteSpace H] in
private lemma clm_mul_apply (A B : H →L[ℂ] H) (x : H) : (A * B) x = A (B x) := rfl

private lemma orthProj_norm_sq_eq_inner {P : H →L[ℂ] H} (hP : IsOrthProj P) (x : H) :
    ‖P x‖ ^ 2 = RCLike.re (inner ℂ (P x) x) := by
  calc ‖P x‖ ^ 2
      = RCLike.re (inner ℂ (P x) (P x)) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    _ = RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint P * P) x) x) := by
        rw [clm_mul_apply, ContinuousLinearMap.adjoint_inner_left]
    _ = RCLike.re (inner ℂ (P x) x) := by rw [hP.2, hP.1]

private lemma orthProj_norm_le {P : H →L[ℂ] H} (hP : IsOrthProj P) (x : H) :
    ‖P x‖ ≤ ‖x‖ := by
  by_cases hx : P x = 0
  · simp [hx]
  · have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
      calc ‖P x‖ ^ 2
          = RCLike.re (inner ℂ (P x) x) := orthProj_norm_sq_eq_inner hP x
        _ ≤ ‖inner ℂ (P x) x‖ := RCLike.re_le_norm _
        _ ≤ ‖P x‖ * ‖x‖ := norm_inner_le_norm _ _
    have hpos : 0 < ‖P x‖ := norm_pos_iff.mpr hx
    nlinarith

private lemma orthProj_sub_of_mul_eq {P Q : H →L[ℂ] H} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hPQ : P * Q = Q) :
    IsOrthProj (P - Q) ∧ Q * P = Q := by
  have hQP : Q * P = Q := by
    calc Q * P = ContinuousLinearMap.adjoint Q * ContinuousLinearMap.adjoint P := by
          rw [hQ.2, hP.2]
      _ = ContinuousLinearMap.adjoint (P * Q) := by rw [adjoint_mul]
      _ = ContinuousLinearMap.adjoint Q := by rw [hPQ]
      _ = Q := hQ.2
  refine ⟨⟨?_, ?_⟩, hQP⟩
  · calc (P - Q) * (P - Q)
        = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
      _ = P - Q - Q + Q := by rw [hP.1, hPQ, hQP, hQ.1]
      _ = P - Q := by abel
  · rw [map_sub, hP.2, hQ.2]

private lemma orthProj_mul_comm_of_mul_eq {P Q : H →L[ℂ] H} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hPQ : P * Q = Q) :
    Q * P = Q :=
  (orthProj_sub_of_mul_eq hP hQ hPQ).2

private lemma partialIsometry_mul_init {V P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (h1 : ContinuousLinearMap.adjoint V * V = P)
    (h2 : V * ContinuousLinearMap.adjoint V = Q) :
    V * P = V ∧ Q * V = V := by
  have hVP : V - V * P = 0 := by
    rw [← ContinuousLinearMap.adjoint_comp_self_eq_zero_iff]
    change ContinuousLinearMap.adjoint (V - V * P) * (V - V * P) = 0
    rw [map_sub, adjoint_mul, hP.2]
    calc (ContinuousLinearMap.adjoint V - P * ContinuousLinearMap.adjoint V) * (V - V * P)
        = ContinuousLinearMap.adjoint V * V - ContinuousLinearMap.adjoint V * V * P -
            P * (ContinuousLinearMap.adjoint V * V) +
            P * (ContinuousLinearMap.adjoint V * V) * P := by noncomm_ring
      _ = P - P * P - P * P + P * P * P := by rw [h1]
      _ = 0 := by rw [hP.1, hP.1]; abel
  have hQV : ContinuousLinearMap.adjoint V - ContinuousLinearMap.adjoint V * Q = 0 := by
    rw [← ContinuousLinearMap.adjoint_comp_self_eq_zero_iff]
    change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint V - ContinuousLinearMap.adjoint V * Q) *
        (ContinuousLinearMap.adjoint V - ContinuousLinearMap.adjoint V * Q) = 0
    rw [map_sub, adjoint_mul, ContinuousLinearMap.adjoint_adjoint, hQ.2]
    calc (V - Q * V) * (ContinuousLinearMap.adjoint V - ContinuousLinearMap.adjoint V * Q)
        = V * ContinuousLinearMap.adjoint V - V * ContinuousLinearMap.adjoint V * Q -
            Q * (V * ContinuousLinearMap.adjoint V) +
            Q * (V * ContinuousLinearMap.adjoint V) * Q := by noncomm_ring
      _ = Q - Q * Q - Q * Q + Q * Q * Q := by rw [h2]
      _ = 0 := by rw [hQ.1, hQ.1]; abel
  constructor
  · exact (sub_eq_zero.mp hVP).symm
  · have := congr_arg ContinuousLinearMap.adjoint hQV
    rw [map_sub, adjoint_mul, ContinuousLinearMap.adjoint_adjoint,
      hQ.2, map_zero] at this
    exact (sub_eq_zero.mp this).symm

private lemma orthProj_finset_sum {E : ℕ → H →L[ℂ] H}
    (hE : ∀ n, IsOrthProj (E n))
    (hE_orth : ∀ m n, m ≠ n → E m * E n = 0)
    (s : Finset ℕ) :
    IsOrthProj (∑ n ∈ s, E n) := by
  classical
  constructor
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single m]
    · exact (hE m).1
    · intro n _ hnm
      exact hE_orth m n hnm.symm
    · intro hm'
      exact absurd hm hm'
  · rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => (hE n).2

omit [CompleteSpace H] in
private lemma norm_sum_sq_eq_sum_norm_sq {v : ℕ → H}
    (hv : ∀ m n, m ≠ n → inner ℂ (v m) (v n) = 0) (s : Finset ℕ) :
    ‖∑ n ∈ s, v n‖ ^ 2 = ∑ n ∈ s, ‖v n‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth : inner ℂ (v a) (∑ n ∈ s, v n) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun n hn => hv a n (fun h => ha (h ▸ hn))
    have hadd : ‖v a + ∑ n ∈ s, v n‖ ^ 2 = ‖v a‖ ^ 2 + ‖∑ n ∈ s, v n‖ ^ 2 := by
      have hre : RCLike.re (inner ℂ (v a + ∑ n ∈ s, v n) (v a + ∑ n ∈ s, v n)) =
          RCLike.re (inner ℂ (v a) (v a)) + RCLike.re (inner ℂ (∑ n ∈ s, v n) (∑ n ∈ s, v n)) := by
        rw [inner_add_left, inner_add_right, inner_add_right, horth, inner_eq_zero_symm.mpr horth]
        simp
      have h1 : ‖v a + ∑ n ∈ s, v n‖ ^ 2 =
          RCLike.re (inner ℂ (v a + ∑ n ∈ s, v n) (v a + ∑ n ∈ s, v n)) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have h2 : ‖v a‖ ^ 2 = RCLike.re (inner ℂ (v a) (v a)) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have h3 : ‖∑ n ∈ s, v n‖ ^ 2 = RCLike.re (inner ℂ (∑ n ∈ s, v n) (∑ n ∈ s, v n)) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      linarith
    rw [hadd, ih]

private lemma orthProj_seq_summable {E : ℕ → H →L[ℂ] H}
    (hE : ∀ n, IsOrthProj (E n))
    (hE_orth : ∀ m n, m ≠ n → E m * E n = 0)
    (x : H) :
    Summable (fun n => E n x) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hsum_sq : Summable (fun n => ‖E n x‖ ^ 2) := by
    refine summable_of_sum_le (c := ‖x‖ ^ 2) (fun _ => sq_nonneg _) fun s => ?_
    have hs := orthProj_finset_sum hE hE_orth s
    calc ∑ n ∈ s, ‖E n x‖ ^ 2
        = ∑ n ∈ s, RCLike.re (inner ℂ (E n x) x) :=
          Finset.sum_congr rfl fun n _ => orthProj_norm_sq_eq_inner (hE n) x
      _ = RCLike.re (inner ℂ ((∑ n ∈ s, E n) x) x) := by
          have hsum_apply : ∀ t : Finset ℕ, (∑ n ∈ t, E n) x = ∑ n ∈ t, E n x := fun t => by
            induction t using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
          rw [hsum_apply, sum_inner, map_sum]
      _ = ‖(∑ n ∈ s, E n) x‖ ^ 2 := (orthProj_norm_sq_eq_inner hs x).symm
      _ ≤ ‖x‖ ^ 2 := by gcongr; exact orthProj_norm_le hs x
  rcases summable_iff_vanishing_norm.mp hsum_sq (ε ^ 2) (sq_pos_of_pos hε) with ⟨s, hs⟩
  refine ⟨s, fun t hts => ?_⟩
  have hsq : ‖∑ n ∈ t, E n x‖ ^ 2 = ∑ n ∈ t, ‖E n x‖ ^ 2 := by
    apply norm_sum_sq_eq_sum_norm_sq
    intro a b hab
    rw [← ContinuousLinearMap.adjoint_inner_left, ← clm_mul_apply,
      (hE b).2, hE_orth b a hab.symm]
    simp
  have hlt := hs t hts
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hsq] at hlt
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt

end BasicLemmas

section Telescoping

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def chainAB (P Q U V : H →L[ℂ] H) : ℕ → (H →L[ℂ] H) × (H →L[ℂ] H)
  | 0 => (P, Q)
  | n + 1 =>
      (V * (chainAB P Q U V n).2 * ContinuousLinearMap.adjoint V,
       U * (chainAB P Q U V n).1 * ContinuousLinearMap.adjoint U)

private noncomputable def chainA (P Q U V : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (chainAB P Q U V n).1

private noncomputable def chainB (P Q U V : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (chainAB P Q U V n).2

private lemma chainA_zero (P Q U V : H →L[ℂ] H) : chainA P Q U V 0 = P := rfl
private lemma chainB_zero (P Q U V : H →L[ℂ] H) : chainB P Q U V 0 = Q := rfl
private lemma chainA_succ (P Q U V : H →L[ℂ] H) (n : ℕ) :
    chainA P Q U V (n + 1) = V * chainB P Q U V n * ContinuousLinearMap.adjoint V := rfl
private lemma chainB_succ (P Q U V : H →L[ℂ] H) (n : ℕ) :
    chainB P Q U V (n + 1) = U * chainA P Q U V n * ContinuousLinearMap.adjoint U := rfl

private lemma chain_isOrthProj {P Q P₁ Q₁ U V : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hP₁ : IsOrthProj P₁) (hQP₁ : Q * P₁ = P₁)
    (hU1 : ContinuousLinearMap.adjoint U * U = P) (hU2 : U * ContinuousLinearMap.adjoint U = P₁)
    (hQ₁ : IsOrthProj Q₁) (hPQ₁ : P * Q₁ = Q₁)
    (hV1 : ContinuousLinearMap.adjoint V * V = Q) (hV2 : V * ContinuousLinearMap.adjoint V = Q₁) :
    ∀ n, IsOrthProj (chainA P Q U V n) ∧ IsOrthProj (chainB P Q U V n) ∧
      P * chainA P Q U V n = chainA P Q U V n ∧ Q * chainB P Q U V n = chainB P Q U V n := by
  have hPU : Q * U = U := by
    have hP₁U := (partialIsometry_mul_init hP hP₁ hU1 hU2).2
    calc Q * U = Q * (P₁ * U) := by rw [hP₁U]
      _ = (Q * P₁) * U := by noncomm_ring
      _ = P₁ * U := by rw [hQP₁]
      _ = U := hP₁U
  have hQV : P * V = V := by
    have hQ₁V := (partialIsometry_mul_init hQ hQ₁ hV1 hV2).2
    calc P * V = P * (Q₁ * V) := by rw [hQ₁V]
      _ = (P * Q₁) * V := by noncomm_ring
      _ = Q₁ * V := by rw [hPQ₁]
      _ = V := hQ₁V
  intro n
  induction n with
  | zero =>
    exact ⟨hP, hQ, hP.1, hQ.1⟩
  | succ n ih =>
    rcases ih with ⟨hAn, hBn, hPAn, hQBn⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [chainA_succ]
      calc (V * chainB P Q U V n * ContinuousLinearMap.adjoint V) *
              (V * chainB P Q U V n * ContinuousLinearMap.adjoint V)
          = V * chainB P Q U V n * (ContinuousLinearMap.adjoint V * V) *
              chainB P Q U V n * ContinuousLinearMap.adjoint V := by noncomm_ring
        _ = V * (chainB P Q U V n * (Q * chainB P Q U V n)) *
              ContinuousLinearMap.adjoint V := by rw [hV1]; noncomm_ring
        _ = V * (chainB P Q U V n * chainB P Q U V n) *
              ContinuousLinearMap.adjoint V := by rw [hQBn]
        _ = V * chainB P Q U V n * ContinuousLinearMap.adjoint V := by rw [hBn.1]
    · rw [chainA_succ, adjoint_mul, adjoint_mul, ContinuousLinearMap.adjoint_adjoint, hBn.2]
      noncomm_ring
    · rw [chainB_succ]
      calc (U * chainA P Q U V n * ContinuousLinearMap.adjoint U) *
              (U * chainA P Q U V n * ContinuousLinearMap.adjoint U)
          = U * chainA P Q U V n * (ContinuousLinearMap.adjoint U * U) *
              chainA P Q U V n * ContinuousLinearMap.adjoint U := by noncomm_ring
        _ = U * (chainA P Q U V n * (P * chainA P Q U V n)) *
              ContinuousLinearMap.adjoint U := by rw [hU1]; noncomm_ring
        _ = U * (chainA P Q U V n * chainA P Q U V n) *
              ContinuousLinearMap.adjoint U := by rw [hPAn]
        _ = U * chainA P Q U V n * ContinuousLinearMap.adjoint U := by rw [hAn.1]
    · rw [chainB_succ, adjoint_mul, adjoint_mul, ContinuousLinearMap.adjoint_adjoint, hAn.2]
      noncomm_ring
    · rw [chainA_succ]
      calc P * (V * chainB P Q U V n * ContinuousLinearMap.adjoint V)
          = (P * V) * chainB P Q U V n * ContinuousLinearMap.adjoint V := by noncomm_ring
        _ = V * chainB P Q U V n * ContinuousLinearMap.adjoint V := by rw [hQV]
    · rw [chainB_succ]
      calc Q * (U * chainA P Q U V n * ContinuousLinearMap.adjoint U)
          = (Q * U) * chainA P Q U V n * ContinuousLinearMap.adjoint U := by noncomm_ring
        _ = U * chainA P Q U V n * ContinuousLinearMap.adjoint U := by rw [hPU]

private lemma chain_decreasing_succ {P Q P₁ Q₁ U V : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hP₁ : IsOrthProj P₁) (hQP₁ : Q * P₁ = P₁)
    (hU1 : ContinuousLinearMap.adjoint U * U = P) (hU2 : U * ContinuousLinearMap.adjoint U = P₁)
    (hQ₁ : IsOrthProj Q₁) (hPQ₁ : P * Q₁ = Q₁)
    (hV1 : ContinuousLinearMap.adjoint V * V = Q) (hV2 : V * ContinuousLinearMap.adjoint V = Q₁) :
    ∀ n, chainA P Q U V n * chainA P Q U V (n + 1) = chainA P Q U V (n + 1) ∧
      chainB P Q U V n * chainB P Q U V (n + 1) = chainB P Q U V (n + 1) := by
  have hchain := chain_isOrthProj hP hQ hP₁ hQP₁ hU1 hU2 hQ₁ hPQ₁ hV1 hV2
  intro n
  induction n with
  | zero =>
    exact ⟨(hchain 1).2.2.1, (hchain 1).2.2.2⟩
  | succ n ih =>
    rcases ih with ⟨ihA, ihB⟩
    constructor
    · rw [chainA_succ, chainA_succ]
      calc (V * chainB P Q U V n * ContinuousLinearMap.adjoint V) *
              (V * chainB P Q U V (n + 1) * ContinuousLinearMap.adjoint V)
          = V * chainB P Q U V n * (ContinuousLinearMap.adjoint V * V) *
              chainB P Q U V (n + 1) * ContinuousLinearMap.adjoint V := by noncomm_ring
        _ = V * (chainB P Q U V n * (Q * chainB P Q U V (n + 1))) *
              ContinuousLinearMap.adjoint V := by rw [hV1]; noncomm_ring
        _ = V * (chainB P Q U V n * chainB P Q U V (n + 1)) *
              ContinuousLinearMap.adjoint V := by rw [(hchain (n + 1)).2.2.2]
        _ = V * chainB P Q U V (n + 1) * ContinuousLinearMap.adjoint V := by rw [ihB]
    · rw [chainB_succ, chainB_succ]
      calc (U * chainA P Q U V n * ContinuousLinearMap.adjoint U) *
              (U * chainA P Q U V (n + 1) * ContinuousLinearMap.adjoint U)
          = U * chainA P Q U V n * (ContinuousLinearMap.adjoint U * U) *
              chainA P Q U V (n + 1) * ContinuousLinearMap.adjoint U := by noncomm_ring
        _ = U * (chainA P Q U V n * (P * chainA P Q U V (n + 1))) *
              ContinuousLinearMap.adjoint U := by rw [hU1]; noncomm_ring
        _ = U * (chainA P Q U V n * chainA P Q U V (n + 1)) *
              ContinuousLinearMap.adjoint U := by rw [(hchain (n + 1)).2.2.1]
        _ = U * chainA P Q U V (n + 1) * ContinuousLinearMap.adjoint U := by rw [ihA]

private lemma chain_le_of_le {C : ℕ → H →L[ℂ] H}
    (hC : ∀ n, IsOrthProj (C n))
    (hC_succ : ∀ n, C n * C (n + 1) = C (n + 1))
    {m n : ℕ} (hmn : m ≤ n) :
    C m * C n = C n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp [(hC m).1]
  | succ k ih =>
    calc C m * C (m + (k + 1))
        = C m * C (m + k + 1) := by rw [add_assoc]
      _ = C m * (C (m + k) * C (m + k + 1)) := by rw [hC_succ (m + k)]
      _ = (C m * C (m + k)) * C (m + k + 1) := by noncomm_ring
      _ = C (m + k) * C (m + k + 1) := by rw [ih]
      _ = C (m + (k + 1)) := by rw [hC_succ (m + k), add_assoc]

private lemma chain_diff_orth {C : ℕ → H →L[ℂ] H}
    (hC : ∀ n, IsOrthProj (C n))
    (hC_succ : ∀ n, C n * C (n + 1) = C (n + 1))
    {m n : ℕ} (hmn : m ≠ n) :
    (C m - C (m + 1)) * (C n - C (n + 1)) = 0 := by
  have hle : ∀ {a b}, a ≤ b → C a * C b = C b := fun h => chain_le_of_le hC hC_succ h
  have hge : ∀ {a b}, a ≤ b → C b * C a = C b := fun h =>
    orthProj_mul_comm_of_mul_eq (hC _) (hC _) (hle h)
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have h1 : m ≤ n := hlt.le
    have h2 : m + 1 ≤ n := hlt
    have h3 : m ≤ n + 1 := Nat.le_succ_of_le h1
    have h4 : m + 1 ≤ n + 1 := Nat.succ_le_succ h1
    calc (C m - C (m + 1)) * (C n - C (n + 1))
        = C m * C n - C m * C (n + 1) - C (m + 1) * C n + C (m + 1) * C (n + 1) := by
          noncomm_ring
      _ = C n - C (n + 1) - C n + C (n + 1) := by
          rw [hle h1, hle h3, hle h2, hle h4]
      _ = 0 := by abel
  · have h1 : n ≤ m := hgt.le
    have h2 : n + 1 ≤ m := hgt
    have h3 : n ≤ m + 1 := Nat.le_succ_of_le h1
    have h4 : n + 1 ≤ m + 1 := Nat.succ_le_succ h1
    calc (C m - C (m + 1)) * (C n - C (n + 1))
        = C m * C n - C m * C (n + 1) - C (m + 1) * C n + C (m + 1) * C (n + 1) := by
          noncomm_ring
      _ = C m - C m - C (m + 1) + C (m + 1) := by
          rw [hge h1, hge h2, hge h3, hge h4]
      _ = 0 := by abel

private lemma chain_cauchy {C : ℕ → H →L[ℂ] H}
    (hC : ∀ n, IsOrthProj (C n))
    (hC_succ : ∀ n, C n * C (n + 1) = C (n + 1)) (x : H) :
    CauchySeq (fun n => C n x) := by
  have hdiff : ∀ {m n}, m ≤ n → ‖C m x - C n x‖ ^ 2 = ‖C m x‖ ^ 2 - ‖C n x‖ ^ 2 := by
    intro m n hmn
    have hsub := (orthProj_sub_of_mul_eq (hC m) (hC n) (chain_le_of_le hC hC_succ hmn)).1
    change ‖(C m - C n) x‖ ^ 2 = ‖C m x‖ ^ 2 - ‖C n x‖ ^ 2
    rw [orthProj_norm_sq_eq_inner hsub]
    change RCLike.re (inner ℂ (C m x - C n x) x) = ‖C m x‖ ^ 2 - ‖C n x‖ ^ 2
    rw [inner_sub_left, map_sub, orthProj_norm_sq_eq_inner (hC m),
      orthProj_norm_sq_eq_inner (hC n)]
  have hanti : Antitone (fun n => ‖C n x‖ ^ 2) := by
    intro m n hmn
    have h0 : 0 ≤ ‖C m x - C n x‖ ^ 2 := sq_nonneg _
    rw [hdiff hmn] at h0
    linarith
  have hconv : CauchySeq (fun n => ‖C n x‖ ^ 2) :=
    (tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨_, hn⟩ => hn ▸ sq_nonneg _⟩).cauchySeq
  rw [Metric.cauchySeq_iff] at hconv ⊢
  intro ε hε
  rcases hconv (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  rcases le_total m n with hmn | hnm
  · have hlt : ‖C m x‖ ^ 2 - ‖C n x‖ ^ 2 < ε ^ 2 := by
      have := hN m hm n hn
      rw [Real.dist_eq] at this
      exact lt_of_abs_lt this
    rw [← hdiff hmn] at hlt
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
  · have hlt : ‖C n x‖ ^ 2 - ‖C m x‖ ^ 2 < ε ^ 2 := by
      have := hN n hn m hm
      rw [Real.dist_eq] at this
      exact lt_of_abs_lt this
    rw [← hdiff hnm] at hlt
    rw [norm_sub_rev]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt

private noncomputable def projLimit (C : ℕ → H →L[ℂ] H)
    (hC : ∀ n, IsOrthProj (C n))
    (hC_succ : ∀ n, C n * C (n + 1) = C (n + 1)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => limUnder atTop (fun n => C n x)
      map_add' := fun x y => by
        obtain ⟨lx, hlx⟩ := cauchySeq_tendsto_of_complete (chain_cauchy hC hC_succ x)
        obtain ⟨ly, hly⟩ := cauchySeq_tendsto_of_complete (chain_cauchy hC hC_succ y)
        have hlxy : Tendsto (fun n => C n (x + y)) atTop (𝓝 (lx + ly)) := by
          simpa only [map_add] using hlx.add hly
        rw [hlx.limUnder_eq, hly.limUnder_eq, hlxy.limUnder_eq]
      map_smul' := fun c x => by
        obtain ⟨lx, hlx⟩ := cauchySeq_tendsto_of_complete (chain_cauchy hC hC_succ x)
        have hlcx : Tendsto (fun n => C n (c • x)) atTop (𝓝 (c • lx)) := by
          simpa only [map_smul] using hlx.const_smul c
        rw [hlx.limUnder_eq, hlcx.limUnder_eq]
        rfl }
    1
    fun x => by
      obtain ⟨lx, hlx⟩ := cauchySeq_tendsto_of_complete (chain_cauchy hC hC_succ x)
      change ‖limUnder atTop (fun n => C n x)‖ ≤ 1 * ‖x‖
      rw [hlx.limUnder_eq, one_mul]
      exact le_of_tendsto hlx.norm (Eventually.of_forall fun n => orthProj_norm_le (hC n) x)

private lemma tendsto_projLimit {C : ℕ → H →L[ℂ] H}
    (hC : ∀ n, IsOrthProj (C n))
    (hC_succ : ∀ n, C n * C (n + 1) = C (n + 1)) (x : H) :
    Tendsto (fun n => C n x) atTop (𝓝 (projLimit C hC hC_succ x)) := by
  obtain ⟨lx, hlx⟩ := cauchySeq_tendsto_of_complete (chain_cauchy hC hC_succ x)
  change Tendsto (fun n => C n x) atTop (𝓝 (limUnder atTop (fun n => C n x)))
  rwa [hlx.limUnder_eq]

private lemma mul_projLimit {C : ℕ → H →L[ℂ] H}
    (hC : ∀ n, IsOrthProj (C n))
    (hC_succ : ∀ n, C n * C (n + 1) = C (n + 1)) (m : ℕ) :
    C m * projLimit C hC hC_succ = projLimit C hC hC_succ := by
  ext x
  have h1 : Tendsto (fun n => C m (C n x)) atTop (𝓝 (C m (projLimit C hC hC_succ x))) :=
    (C m).continuous.continuousAt.tendsto.comp (tendsto_projLimit hC hC_succ x)
  have h2 : Tendsto (fun n => C m (C n x)) atTop (𝓝 (projLimit C hC hC_succ x)) := by
    refine (tendsto_projLimit hC hC_succ x).congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hmn
    change C n x = (C m * C n) x
    rw [chain_le_of_le hC hC_succ hmn]
  exact tendsto_nhds_unique h1 h2

private lemma projLimit_isOrthProj {C : ℕ → H →L[ℂ] H}
    (hC : ∀ n, IsOrthProj (C n))
    (hC_succ : ∀ n, C n * C (n + 1) = C (n + 1)) :
    IsOrthProj (projLimit C hC hC_succ) := by
  let L := projLimit C hC hC_succ
  have hadj : ContinuousLinearMap.adjoint L = L := by
    ext y
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 : Tendsto (fun n => inner ℂ (C n x) y) atTop (𝓝 (inner ℂ (L x) y)) :=
      (tendsto_projLimit hC hC_succ x).inner tendsto_const_nhds
    have h2 : Tendsto (fun n => inner ℂ x (C n y)) atTop (𝓝 (inner ℂ x (L y))) :=
      tendsto_const_nhds.inner (tendsto_projLimit hC hC_succ y)
    have heq : (fun n => inner ℂ (C n x) y) = (fun n => inner ℂ x (C n y)) := by
      ext n
      rw [← ContinuousLinearMap.adjoint_inner_right, (hC n).2]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨?_, hadj⟩
  ext x
  have h1 : Tendsto (fun n => C n (L x)) atTop (𝓝 (L (L x))) :=
    tendsto_projLimit hC hC_succ (L x)
  have h2 : (fun n => C n (L x)) = (fun _ => L x) := by
    ext n
    change (C n * L) x = L x
    rw [mul_projLimit hC hC_succ n]
  rw [h2] at h1
  change L (L x) = L x
  exact tendsto_nhds_unique h1 tendsto_const_nhds

private lemma projLimit_mul_diff {C : ℕ → H →L[ℂ] H}
    (hC : ∀ n, IsOrthProj (C n))
    (hC_succ : ∀ n, C n * C (n + 1) = C (n + 1)) (m : ℕ) :
    projLimit C hC hC_succ * (C m - C (m + 1)) = 0 := by
  have hL := projLimit_isOrthProj hC hC_succ
  have hm1 := orthProj_mul_comm_of_mul_eq (hC m) hL (mul_projLimit hC hC_succ m)
  have hm2 := orthProj_mul_comm_of_mul_eq (hC (m + 1)) hL (mul_projLimit hC hC_succ (m + 1))
  calc projLimit C hC hC_succ * (C m - C (m + 1))
      = projLimit C hC hC_succ * C m - projLimit C hC hC_succ * C (m + 1) := by noncomm_ring
    _ = projLimit C hC hC_succ - projLimit C hC hC_succ := by rw [hm1, hm2]
    _ = 0 := by abel

private lemma tendsto_sum_chain_diff {C : ℕ → H →L[ℂ] H}
    (hC : ∀ n, IsOrthProj (C n))
    (hC_succ : ∀ n, C n * C (n + 1) = C (n + 1)) (x : H) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, (C n - C (n + 1)) x) atTop
      (𝓝 ((C 0 - projLimit C hC hC_succ) x)) := by
  have heq : ∀ N, (∑ n ∈ Finset.range N, (C n - C (n + 1)) x) = C 0 x - C N x := by
    intro N
    exact Finset.sum_range_sub' (fun n => C n x) N
  simp_rw [heq]
  exact tendsto_const_nhds.sub (tendsto_projLimit hC hC_succ x)

end Telescoping

section OrthSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma orthSeries_summable
    {T E F : ℕ → H →L[ℂ] H}
    (hE : ∀ n, IsOrthProj (E n))
    (hE_orth : ∀ m n, m ≠ n → E m * E n = 0)
    (hT_init : ∀ n, ContinuousLinearMap.adjoint (T n) * T n = E n)
    (hT_final : ∀ n, T n * ContinuousLinearMap.adjoint (T n) = F n)
    (hF : ∀ n, IsOrthProj (F n))
    (hF_orth : ∀ m n, m ≠ n → F m * F n = 0)
    (x : H) :
    Summable (fun n => T n x) ∧ ‖∑' n, T n x‖ ≤ ‖x‖ ∧
      ∀ m n, m ≠ n → inner ℂ (T m x) (T n x) = 0 := by
  have hT_orth : ∀ m n, m ≠ n → ContinuousLinearMap.adjoint (T n) * T m = 0 := by
    intro m n hmn
    have hm := (partialIsometry_mul_init (hE m) (hF m) (hT_init m) (hT_final m)).2
    have hn := (partialIsometry_mul_init (hE n) (hF n) (hT_init n) (hT_final n)).2
    have hnad : ContinuousLinearMap.adjoint (T n) = ContinuousLinearMap.adjoint (T n) * F n := by
      have := congr_arg ContinuousLinearMap.adjoint hn
      rw [adjoint_mul, (hF n).2] at this
      exact this.symm
    calc ContinuousLinearMap.adjoint (T n) * T m
        = (ContinuousLinearMap.adjoint (T n) * F n) * (F m * T m) := by
          conv_lhs => rw [hnad, ← hm]
      _ = ContinuousLinearMap.adjoint (T n) * (F n * F m) * T m := by noncomm_ring
      _ = 0 := by rw [hF_orth n m hmn.symm, mul_zero, zero_mul]
  have hinner_orth : ∀ m n, m ≠ n → inner ℂ (T m x) (T n x) = 0 := by
    intro m n hmn
    rw [← ContinuousLinearMap.adjoint_inner_left, ← clm_mul_apply,
      hT_orth m n hmn]
    simp
  have hnorm_sq : ∀ n, ‖T n x‖ ^ 2 = RCLike.re (inner ℂ (E n x) x) := by
    intro n
    calc ‖T n x‖ ^ 2
        = RCLike.re (inner ℂ (T n x) (T n x)) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      _ = RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint (T n) * T n) x) x) := by
          rw [clm_mul_apply, ContinuousLinearMap.adjoint_inner_left]
      _ = RCLike.re (inner ℂ (E n x) x) := by rw [hT_init n]
  have hfin_bound : ∀ s : Finset ℕ, ∑ n ∈ s, ‖T n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    intro s
    have hsum_proj : IsOrthProj (∑ n ∈ s, E n) := orthProj_finset_sum hE hE_orth s
    calc ∑ n ∈ s, ‖T n x‖ ^ 2
        = ∑ n ∈ s, RCLike.re (inner ℂ (E n x) x) := Finset.sum_congr rfl fun n _ => hnorm_sq n
      _ = RCLike.re (inner ℂ ((∑ n ∈ s, E n) x) x) := by
          have hsum_apply : ∀ t : Finset ℕ, (∑ n ∈ t, E n) x = ∑ n ∈ t, E n x := fun t => by
            induction t using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
          rw [hsum_apply, sum_inner, map_sum]
      _ = ‖(∑ n ∈ s, E n) x‖ ^ 2 := (orthProj_norm_sq_eq_inner hsum_proj x).symm
      _ ≤ ‖x‖ ^ 2 := by
          gcongr
          exact orthProj_norm_le hsum_proj x
  have hsum_sq : Summable (fun n => ‖T n x‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin_bound
  have hsummable : Summable (fun n => T n x) := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    rcases summable_iff_vanishing_norm.mp hsum_sq (ε ^ 2) (sq_pos_of_pos hε) with ⟨s, hs⟩
    refine ⟨s, fun t hts => ?_⟩
    have hsq : ‖∑ n ∈ t, T n x‖ ^ 2 = ∑ n ∈ t, ‖T n x‖ ^ 2 :=
      norm_sum_sq_eq_sum_norm_sq hinner_orth t
    have hlt := hs t hts
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hsq] at hlt
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
  have hnorm_le : ‖∑' n, T n x‖ ≤ ‖x‖ := by
    have htend : Tendsto (fun N => ‖∑ n ∈ Finset.range N, T n x‖) atTop (𝓝 ‖∑' n, T n x‖) :=
      hsummable.hasSum.tendsto_sum_nat.norm
    refine le_of_tendsto htend (Eventually.of_forall fun N => ?_)
    have hsq : ‖∑ n ∈ Finset.range N, T n x‖ ^ 2 = ∑ n ∈ Finset.range N, ‖T n x‖ ^ 2 :=
      norm_sum_sq_eq_sum_norm_sq hinner_orth (Finset.range N)
    have hle : ‖∑ n ∈ Finset.range N, T n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hsq]
      exact hfin_bound (Finset.range N)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  exact ⟨hsummable, hnorm_le, hinner_orth⟩

private noncomputable def orthSeriesOp
    {T E F : ℕ → H →L[ℂ] H}
    (hE : ∀ n, IsOrthProj (E n))
    (hE_orth : ∀ m n, m ≠ n → E m * E n = 0)
    (hT_init : ∀ n, ContinuousLinearMap.adjoint (T n) * T n = E n)
    (hT_final : ∀ n, T n * ContinuousLinearMap.adjoint (T n) = F n)
    (hF : ∀ n, IsOrthProj (F n))
    (hF_orth : ∀ m n, m ≠ n → F m * F n = 0) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n, T n x
      map_add' := fun x y => by
        have hx := (orthSeries_summable hE hE_orth hT_init hT_final hF hF_orth x).1
        have hy := (orthSeries_summable hE hE_orth hT_init hT_final hF hF_orth y).1
        simpa only [map_add] using hx.tsum_add hy
      map_smul' := fun c x => by
        have hx := (orthSeries_summable hE hE_orth hT_init hT_final hF hF_orth x).1
        simpa only [map_smul, RingHom.id_apply] using hx.tsum_const_smul c }
    1
    fun x => by
      change ‖∑' n, T n x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact (orthSeries_summable hE hE_orth hT_init hT_final hF hF_orth x).2.1

private lemma orthSeriesOp_adjoint_comp
    {T E F : ℕ → H →L[ℂ] H}
    (hE : ∀ n, IsOrthProj (E n))
    (hE_orth : ∀ m n, m ≠ n → E m * E n = 0)
    (hT_init : ∀ n, ContinuousLinearMap.adjoint (T n) * T n = E n)
    (hT_final : ∀ n, T n * ContinuousLinearMap.adjoint (T n) = F n)
    (hF : ∀ n, IsOrthProj (F n))
    (hF_orth : ∀ m n, m ≠ n → F m * F n = 0)
    {P : H →L[ℂ] H} (hP : ∀ x, HasSum (fun n => E n x) (P x)) :
    ContinuousLinearMap.adjoint (orthSeriesOp hE hE_orth hT_init hT_final hF hF_orth) *
      orthSeriesOp hE hE_orth hT_init hT_final hF hF_orth = P := by
  let W := orthSeriesOp hE hE_orth hT_init hT_final hF hF_orth
  ext x
  refine ext_inner_right ℂ fun y => ?_
  rw [clm_mul_apply, ContinuousLinearMap.adjoint_inner_left]
  have hWx : HasSum (fun n => T n x) (W x) :=
    (orthSeries_summable hE hE_orth hT_init hT_final hF hF_orth x).1.hasSum
  have hWy : HasSum (fun n => T n y) (W y) :=
    (orthSeries_summable hE hE_orth hT_init hT_final hF hF_orth y).1.hasSum
  have hW_inner : Tendsto (fun N => ∑ n ∈ Finset.range N, inner ℂ (E n x) y) atTop
      (𝓝 (inner ℂ (W x) (W y))) := by
    have h1 : Tendsto (fun N => inner ℂ (∑ n ∈ Finset.range N, T n x) (W y)) atTop
        (𝓝 (inner ℂ (W x) (W y))) :=
      hWx.tendsto_sum_nat.inner tendsto_const_nhds
    have heq : ∀ N, inner ℂ (∑ n ∈ Finset.range N, T n x) (W y) =
        ∑ n ∈ Finset.range N, inner ℂ (E n x) y := by
      intro N
      rw [sum_inner]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hn : Tendsto (fun M => inner ℂ (T n x) (∑ m ∈ Finset.range M, T m y)) atTop
          (𝓝 (inner ℂ (T n x) (W y))) :=
        tendsto_const_nhds.inner hWy.tendsto_sum_nat
      have hn_eq : ∀ M > n, inner ℂ (T n x) (∑ m ∈ Finset.range M, T m y) =
          inner ℂ (E n x) y := by
        intro M hM
        rw [inner_sum, Finset.sum_eq_single n]
        · rw [← ContinuousLinearMap.adjoint_inner_left, ← clm_mul_apply, hT_init n]
        · intro m _ hmn
          have hm := (partialIsometry_mul_init (hE m) (hF m) (hT_init m) (hT_final m)).2
          have hn' := (partialIsometry_mul_init (hE n) (hF n) (hT_init n) (hT_final n)).2
          have hnad : ContinuousLinearMap.adjoint (T n) = ContinuousLinearMap.adjoint (T n) * F n := by
            have := congr_arg ContinuousLinearMap.adjoint hn'
            rw [adjoint_mul, (hF n).2] at this
            exact this.symm
          rw [← ContinuousLinearMap.adjoint_inner_left, ← clm_mul_apply]
          have hzero : ContinuousLinearMap.adjoint (T m) * T n = 0 := by
            have hmad : ContinuousLinearMap.adjoint (T m) = ContinuousLinearMap.adjoint (T m) * F m := by
              have := congr_arg ContinuousLinearMap.adjoint hm
              rw [adjoint_mul, (hF m).2] at this
              exact this.symm
            calc ContinuousLinearMap.adjoint (T m) * T n
                = (ContinuousLinearMap.adjoint (T m) * F m) * (F n * T n) := by
                  conv_lhs => rw [hmad, ← hn']
              _ = ContinuousLinearMap.adjoint (T m) * (F m * F n) * T n := by noncomm_ring
              _ = 0 := by rw [hF_orth m n hmn, mul_zero, zero_mul]
          rw [hzero]
          simp
        · intro hn_mem
          exact absurd (Finset.mem_range.mpr hM) hn_mem
      have hconst : Tendsto (fun M => inner ℂ (T n x) (∑ m ∈ Finset.range M, T m y)) atTop
          (𝓝 (inner ℂ (E n x) y)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop n] with M hM
        exact (hn_eq M hM).symm
      exact tendsto_nhds_unique hn hconst
    simp_rw [heq] at h1
    exact h1
  have hP_inner : Tendsto (fun N => ∑ n ∈ Finset.range N, inner ℂ (E n x) y) atTop
      (𝓝 (inner ℂ (P x) y)) := by
    have h1 := ((hP x).tendsto_sum_nat.inner (𝕜 := ℂ) (tendsto_const_nhds (x := y)))
    simpa only [sum_inner] using h1
  exact tendsto_nhds_unique hW_inner hP_inner

private lemma orthSeriesOp_adjoint
    {T E F : ℕ → H →L[ℂ] H}
    (hE : ∀ n, IsOrthProj (E n))
    (hE_orth : ∀ m n, m ≠ n → E m * E n = 0)
    (hT_init : ∀ n, ContinuousLinearMap.adjoint (T n) * T n = E n)
    (hT_final : ∀ n, T n * ContinuousLinearMap.adjoint (T n) = F n)
    (hF : ∀ n, IsOrthProj (F n))
    (hF_orth : ∀ m n, m ≠ n → F m * F n = 0) :
    ContinuousLinearMap.adjoint (orthSeriesOp hE hE_orth hT_init hT_final hF hF_orth) =
      orthSeriesOp (T := fun n => ContinuousLinearMap.adjoint (T n)) hF hF_orth
        (fun n => by simpa [ContinuousLinearMap.adjoint_adjoint] using hT_final n)
        (fun n => by simpa [ContinuousLinearMap.adjoint_adjoint] using hT_init n)
        hE hE_orth := by
  let W := orthSeriesOp hE hE_orth hT_init hT_final hF hF_orth
  let W' := orthSeriesOp (T := fun n => ContinuousLinearMap.adjoint (T n)) hF hF_orth
    (fun n => by simpa [ContinuousLinearMap.adjoint_adjoint] using hT_final n)
    (fun n => by simpa [ContinuousLinearMap.adjoint_adjoint] using hT_init n)
    hE hE_orth
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hWx : HasSum (fun n => T n x) (W x) :=
    (orthSeries_summable hE hE_orth hT_init hT_final hF hF_orth x).1.hasSum
  have hW'y : HasSum (fun n => ContinuousLinearMap.adjoint (T n) y) (W' y) :=
    (orthSeries_summable hF hF_orth
      (fun n => by simpa [ContinuousLinearMap.adjoint_adjoint] using hT_final n)
      (fun n => by simpa [ContinuousLinearMap.adjoint_adjoint] using hT_init n)
      hE hE_orth y).1.hasSum
  have h1 : Tendsto (fun N => ∑ n ∈ Finset.range N, inner ℂ (T n x) y) atTop
      (𝓝 (inner ℂ (W x) y)) := by
    have := hWx.tendsto_sum_nat.inner (𝕜 := ℂ) (tendsto_const_nhds (x := y))
    simpa only [sum_inner] using this
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range N, inner ℂ x (ContinuousLinearMap.adjoint (T n) y))
      atTop (𝓝 (inner ℂ x (W' y))) := by
    have := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hW'y.tendsto_sum_nat
    simpa only [inner_sum] using this
  have heq : (fun N => ∑ n ∈ Finset.range N, inner ℂ (T n x) y) =
      (fun N => ∑ n ∈ Finset.range N, inner ℂ x (ContinuousLinearMap.adjoint (T n) y)) := by
    ext N
    refine Finset.sum_congr rfl fun n _ => ?_
    exact (ContinuousLinearMap.adjoint_inner_right (T n) x y).symm
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma orthSeriesOp_comp_adjoint
    {T E F : ℕ → H →L[ℂ] H}
    (hE : ∀ n, IsOrthProj (E n))
    (hE_orth : ∀ m n, m ≠ n → E m * E n = 0)
    (hT_init : ∀ n, ContinuousLinearMap.adjoint (T n) * T n = E n)
    (hT_final : ∀ n, T n * ContinuousLinearMap.adjoint (T n) = F n)
    (hF : ∀ n, IsOrthProj (F n))
    (hF_orth : ∀ m n, m ≠ n → F m * F n = 0)
    {Q : H →L[ℂ] H} (hQ : ∀ x, HasSum (fun n => F n x) (Q x)) :
    orthSeriesOp hE hE_orth hT_init hT_final hF hF_orth *
      ContinuousLinearMap.adjoint (orthSeriesOp hE hE_orth hT_init hT_final hF hF_orth) = Q := by
  have hadj := orthSeriesOp_adjoint hE hE_orth hT_init hT_final hF hF_orth
  have hmain := orthSeriesOp_adjoint_comp (T := fun n => ContinuousLinearMap.adjoint (T n))
    hF hF_orth
    (fun n => by simpa [ContinuousLinearMap.adjoint_adjoint] using hT_final n)
    (fun n => by simpa [ContinuousLinearMap.adjoint_adjoint] using hT_init n)
    hE hE_orth hQ
  rw [← hadj, ContinuousLinearMap.adjoint_adjoint] at hmain
  exact hmain

end OrthSeries

section Main

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Schröder-Bernstein theorem for projections**: If `P` and `Q` are orthogonal
projections on a complex Hilbert space `H` with `P ⪯ Q` and `Q ⪯ P`, then `P ∼ Q`
(they are Murray-von Neumann equivalent). -/
theorem schroder_bernstein {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hPQ : MvNSubequiv P Q) (hQP : MvNSubequiv Q P) :
    MvNEquiv P Q := by
  rcases hPQ with ⟨P₁, hP₁, hQP₁, U, hU1, hU2⟩
  rcases hQP with ⟨Q₁, hQ₁, hPQ₁, V, hV1, hV2⟩
  let A := chainA P Q U V
  let B := chainB P Q U V
  have hAB := chain_isOrthProj hP hQ hP₁ hQP₁ hU1 hU2 hQ₁ hPQ₁ hV1 hV2
  have hA : ∀ n, IsOrthProj (A n) := fun n => (hAB n).1
  have hB : ∀ n, IsOrthProj (B n) := fun n => (hAB n).2.1
  have hPA : ∀ n, P * A n = A n := fun n => (hAB n).2.2.1
  have hQB : ∀ n, Q * B n = B n := fun n => (hAB n).2.2.2
  have hAB_dec := chain_decreasing_succ hP hQ hP₁ hQP₁ hU1 hU2 hQ₁ hPQ₁ hV1 hV2
  have hA_succ : ∀ n, A n * A (n + 1) = A (n + 1) := fun n => (hAB_dec n).1
  have hB_succ : ∀ n, B n * B (n + 1) = B (n + 1) := fun n => (hAB_dec n).2
  let Ainf := projLimit A hA hA_succ
  let Binf := projLimit B hB hB_succ
  have hAinf : IsOrthProj Ainf := projLimit_isOrthProj hA hA_succ
  have hBinf : IsOrthProj Binf := projLimit_isOrthProj hB hB_succ
  have hPAinf : P * Ainf = Ainf := mul_projLimit hA hA_succ 0
  have hU_Ainf : U * Ainf * ContinuousLinearMap.adjoint U = Binf := by
    ext x
    have h1 : Tendsto (fun n => U (A n (ContinuousLinearMap.adjoint U x))) atTop
        (𝓝 (U (Ainf (ContinuousLinearMap.adjoint U x)))) :=
      U.continuous.continuousAt.tendsto.comp
        (tendsto_projLimit hA hA_succ (ContinuousLinearMap.adjoint U x))
    have h2 : Tendsto (fun n => B (n + 1) x) atTop (𝓝 (Binf x)) :=
      (tendsto_projLimit hB hB_succ x).comp (tendsto_add_atTop_nat 1)
    have heq : (fun n => U (A n (ContinuousLinearMap.adjoint U x))) = (fun n => B (n + 1) x) := by
      ext n; rfl
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  let E : ℕ → H →L[ℂ] H
    | 0 => Ainf
    | n + 1 => A n - A (n + 1)
  let F : ℕ → H →L[ℂ] H
    | 0 => Binf
    | n + 1 => if n % 2 = 0 then B (n + 1) - B (n + 2) else B (n - 1) - B n
  let T : ℕ → H →L[ℂ] H
    | 0 => U * Ainf
    | n + 1 => if n % 2 = 0 then U * (A n - A (n + 1)) else
        (B (n - 1) - B n) * ContinuousLinearMap.adjoint V
  have hE : ∀ n, IsOrthProj (E n) := by
    intro n
    cases n with
    | zero => exact hAinf
    | succ n => exact (orthProj_sub_of_mul_eq (hA n) (hA (n + 1)) (hA_succ n)).1
  have hF : ∀ n, IsOrthProj (F n) := by
    intro n
    cases n with
    | zero => exact hBinf
    | succ n =>
      dsimp only [F]
      split_ifs with hn
      · exact (orthProj_sub_of_mul_eq (hB (n + 1)) (hB (n + 2)) (hB_succ (n + 1))).1
      · have hn1 : n ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hn)
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
        exact (orthProj_sub_of_mul_eq (hB (n - 1)) (hB n) (by rw [← hsub]; exact hB_succ (n - 1))).1
  have hE_orth : ∀ m n, m ≠ n → E m * E n = 0 := by
    intro m n hmn
    cases m with
    | zero =>
      cases n with
      | zero => exact absurd rfl hmn
      | succ n => exact projLimit_mul_diff hA hA_succ n
    | succ m =>
      cases n with
      | zero =>
        have h1 := projLimit_mul_diff hA hA_succ m
        have h2 := congr_arg ContinuousLinearMap.adjoint h1
        rw [adjoint_mul, (hE (m + 1)).2, hAinf.2, map_zero] at h2
        exact h2
      | succ n =>
        exact chain_diff_orth hA hA_succ (fun h => hmn (congr_arg Nat.succ h))
  have hF_orth : ∀ m n, m ≠ n → F m * F n = 0 := by
    intro m n hmn
    let idx : ℕ → ℕ := fun k => if k % 2 = 0 then k + 1 else k - 1
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      dsimp only [idx] at hab
      split_ifs at hab <;> omega
    cases m with
    | zero =>
      cases n with
      | zero => exact absurd rfl hmn
      | succ n =>
        dsimp only [F]
        split_ifs with hn
        · exact projLimit_mul_diff hB hB_succ (n + 1)
        · have hn1 : n ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hn)
          have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
          have h := projLimit_mul_diff hB hB_succ (n - 1)
          rwa [hsub] at h
    | succ m =>
      cases n with
      | zero =>
        have h1 : Binf * F (m + 1) = 0 := by
          dsimp only [F]
          split_ifs with hm
          · exact projLimit_mul_diff hB hB_succ (m + 1)
          · have hm1 : m ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hm)
            have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
            have h := projLimit_mul_diff hB hB_succ (m - 1)
            rwa [hsub] at h
        have h2 := congr_arg ContinuousLinearMap.adjoint h1
        rw [adjoint_mul, (hF (m + 1)).2, hBinf.2, map_zero] at h2
        exact h2
      | succ n =>
        have hne : idx m ≠ idx n := hidx_inj.ne (fun h => hmn (congr_arg Nat.succ h))
        have hdiff := chain_diff_orth hB hB_succ hne
        dsimp only [F, idx] at hdiff ⊢
        by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0 <;> simp only [hm, hn, ↓reduceIte] at hdiff ⊢
        · exact hdiff
        · have hn1 : n ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hn)
          have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
          rwa [hsub] at hdiff
        · have hm1 : m ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hm)
          have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
          rwa [hsub] at hdiff
        · have hm1 : m ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hm)
          have hn1 : n ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hn)
          have hsubm : m - 1 + 1 = m := Nat.sub_add_cancel hm1
          have hsubn : n - 1 + 1 = n := Nat.sub_add_cancel hn1
          rwa [hsubm, hsubn] at hdiff
  have hT_init : ∀ n, ContinuousLinearMap.adjoint (T n) * T n = E n := by
    intro n
    cases n with
    | zero =>
      change ContinuousLinearMap.adjoint (U * Ainf) * (U * Ainf) = Ainf
      rw [adjoint_mul, hAinf.2]
      calc Ainf * ContinuousLinearMap.adjoint U * (U * Ainf)
          = Ainf * (ContinuousLinearMap.adjoint U * U) * Ainf := by noncomm_ring
        _ = Ainf * P * Ainf := by rw [hU1]
        _ = (Ainf * P) * Ainf := by noncomm_ring
        _ = Ainf * Ainf := by rw [orthProj_mul_comm_of_mul_eq hP hAinf hPAinf]
        _ = Ainf := hAinf.1
    | succ n =>
      dsimp only [T, E]
      split_ifs with hn
      · rw [adjoint_mul, (hE (n + 1)).2]
        have hP_diff : P * (A n - A (n + 1)) = A n - A (n + 1) := by
          calc P * (A n - A (n + 1))
              = P * A n - P * A (n + 1) := by noncomm_ring
            _ = A n - A (n + 1) := by rw [hPA n, hPA (n + 1)]
        have h_diff_P : (A n - A (n + 1)) * P = A n - A (n + 1) :=
          orthProj_mul_comm_of_mul_eq hP (hE (n + 1)) hP_diff
        calc (A n - A (n + 1)) * ContinuousLinearMap.adjoint U * (U * (A n - A (n + 1)))
            = (A n - A (n + 1)) * (ContinuousLinearMap.adjoint U * U) * (A n - A (n + 1)) := by
              noncomm_ring
          _ = (A n - A (n + 1)) * P * (A n - A (n + 1)) := by rw [hU1]
          _ = (A n - A (n + 1)) * (A n - A (n + 1)) := by rw [h_diff_P]
          _ = A n - A (n + 1) := (hE (n + 1)).1
      · have hn1 : n ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hn)
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
        have hFn : IsOrthProj (B (n - 1) - B n) :=
          (orthProj_sub_of_mul_eq (hB (n - 1)) (hB n) (by rw [← hsub]; exact hB_succ (n - 1))).1
        rw [adjoint_mul, ContinuousLinearMap.adjoint_adjoint, hFn.2]
        calc V * (B (n - 1) - B n) * ((B (n - 1) - B n) * ContinuousLinearMap.adjoint V)
            = V * ((B (n - 1) - B n) * (B (n - 1) - B n)) * ContinuousLinearMap.adjoint V := by
              noncomm_ring
          _ = V * (B (n - 1) - B n) * ContinuousLinearMap.adjoint V := by rw [hFn.1]
          _ = V * B (n - 1) * ContinuousLinearMap.adjoint V -
                V * B n * ContinuousLinearMap.adjoint V := by noncomm_ring
          _ = A n - A (n + 1) := by
              have h1 : V * B (n - 1) * ContinuousLinearMap.adjoint V = A n := by
                conv_rhs => rw [← hsub]
                rfl
              have h2 : V * B n * ContinuousLinearMap.adjoint V = A (n + 1) :=
                (chainA_succ P Q U V n).symm
              rw [h1, h2]
  have hT_final : ∀ n, T n * ContinuousLinearMap.adjoint (T n) = F n := by
    intro n
    cases n with
    | zero =>
      change (U * Ainf) * ContinuousLinearMap.adjoint (U * Ainf) = Binf
      rw [adjoint_mul, hAinf.2]
      calc U * Ainf * (Ainf * ContinuousLinearMap.adjoint U)
          = U * (Ainf * Ainf) * ContinuousLinearMap.adjoint U := by noncomm_ring
        _ = U * Ainf * ContinuousLinearMap.adjoint U := by rw [hAinf.1]
        _ = Binf := hU_Ainf
    | succ n =>
      dsimp only [T, F]
      split_ifs with hn
      · rw [adjoint_mul, (hE (n + 1)).2]
        calc U * (A n - A (n + 1)) * ((A n - A (n + 1)) * ContinuousLinearMap.adjoint U)
            = U * ((A n - A (n + 1)) * (A n - A (n + 1))) * ContinuousLinearMap.adjoint U := by
              noncomm_ring
          _ = U * (A n - A (n + 1)) * ContinuousLinearMap.adjoint U := by rw [(hE (n + 1)).1]
          _ = U * A n * ContinuousLinearMap.adjoint U -
                U * A (n + 1) * ContinuousLinearMap.adjoint U := by noncomm_ring
          _ = B (n + 1) - B (n + 2) := rfl
      · have hn1 : n ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hn)
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
        have hFn : IsOrthProj (B (n - 1) - B n) :=
          (orthProj_sub_of_mul_eq (hB (n - 1)) (hB n) (by rw [← hsub]; exact hB_succ (n - 1))).1
        have hQ_diff : Q * (B (n - 1) - B n) = B (n - 1) - B n := by
          calc Q * (B (n - 1) - B n)
              = Q * B (n - 1) - Q * B n := by noncomm_ring
            _ = B (n - 1) - B n := by rw [hQB (n - 1), hQB n]
        have h_diff_Q : (B (n - 1) - B n) * Q = B (n - 1) - B n :=
          orthProj_mul_comm_of_mul_eq hQ hFn hQ_diff
        rw [adjoint_mul, ContinuousLinearMap.adjoint_adjoint, hFn.2]
        calc (B (n - 1) - B n) * ContinuousLinearMap.adjoint V * (V * (B (n - 1) - B n))
            = (B (n - 1) - B n) * (ContinuousLinearMap.adjoint V * V) * (B (n - 1) - B n) := by
              noncomm_ring
          _ = (B (n - 1) - B n) * Q * (B (n - 1) - B n) := by rw [hV1]
          _ = (B (n - 1) - B n) * (B (n - 1) - B n) := by rw [h_diff_Q]
          _ = B (n - 1) - B n := hFn.1
  let W := orthSeriesOp hE hE_orth hT_init hT_final hF hF_orth
  have hE_sum : ∀ x, HasSum (fun n => E n x) (P x) := by
    intro x
    have hsum := orthProj_seq_summable hE hE_orth x
    have htend : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), E n x) atTop (𝓝 (P x)) := by
      have heq : ∀ N, ∑ n ∈ Finset.range (N + 1), E n x =
          Ainf x + ∑ n ∈ Finset.range N, (A n - A (n + 1)) x := by
        intro N
        rw [Finset.sum_range_succ']
        simp [E, add_comm]
      simp_rw [heq]
      have hsub := tendsto_sum_chain_diff hA hA_succ x
      have hadd := (tendsto_const_nhds (x := Ainf x)).add hsub
      simpa [A, chainA_zero, Ainf] using hadd
    have h1 := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have heq : ∑' n, E n x = P x := tendsto_nhds_unique h1 htend
    rw [← heq]
    exact hsum.hasSum
  have hF_sum : ∀ x, HasSum (fun n => F n x) (Q x) := by
    intro x
    have hsum := orthProj_seq_summable hF hF_orth x
    have htend : Tendsto (fun N => ∑ n ∈ Finset.range (2 * N + 1), F n x) atTop (𝓝 (Q x)) := by
      have heq : ∀ N, ∑ n ∈ Finset.range (2 * N + 1), F n x =
          Binf x + ∑ n ∈ Finset.range (2 * N), (B n - B (n + 1)) x := by
        intro N
        rw [Finset.sum_range_succ']
        have hpair : ∀ K, ∑ n ∈ Finset.range (2 * K), F (n + 1) x =
            ∑ n ∈ Finset.range (2 * K), (B n - B (n + 1)) x := by
          intro K
          induction K with
          | zero => simp
          | succ K ih =>
            have h2K : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
            rw [h2K, Finset.sum_range_succ, Finset.sum_range_succ, ih,
              Finset.sum_range_succ, Finset.sum_range_succ]
            have hmod0 : (2 * K) % 2 = 0 := by omega
            have hmod1 : (2 * K + 1) % 2 = 1 := by omega
            have hF1 : F (2 * K + 1) x = (B (2 * K + 1) - B (2 * K + 2)) x := by
              dsimp only [F]; simp [hmod0]
            have hF2 : F (2 * K + 2) x = (B (2 * K) - B (2 * K + 1)) x := by
              dsimp only [F]; simp [hmod1]
            rw [hF1, hF2]
            abel
        rw [hpair N]
        simp [F, add_comm]
      simp_rw [heq]
      have h2N : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by omega⟩
      have hsub := (tendsto_sum_chain_diff hB hB_succ x).comp h2N
      have hadd := (tendsto_const_nhds (x := Binf x)).add hsub
      simpa [B, chainB_zero, Binf] using hadd
    have h2N1 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by omega⟩
    have h1 := hsum.hasSum.tendsto_sum_nat.comp h2N1
    have heq : ∑' n, F n x = Q x := tendsto_nhds_unique h1 htend
    rw [← heq]
    exact hsum.hasSum
  exact ⟨W,
    orthSeriesOp_adjoint_comp hE hE_orth hT_init hT_final hF hF_orth hE_sum,
    orthSeriesOp_comp_adjoint hE hE_orth hT_init hT_final hF hF_orth hF_sum⟩

end Main

end SchroderBernsteinProjections
