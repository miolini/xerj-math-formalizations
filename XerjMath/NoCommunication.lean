module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The No-Communication Theorem

This file formalizes the **no-communication theorem** (no-signaling theorem) of quantum
information theory: for any finite-dimensional bipartite quantum system `H_A ⊗ H_B` represented
by matrices `Matrix (α × β) (α × β) ℂ`, no local trace-preserving quantum operation (Kraus CPTP
channel, local unitary, or local projective measurement) performed on subsystem `B` can alter the
reduced density matrix `Tr_B(ρ)` on subsystem `A` or the expectation value of any observable on `A`.

## Main results

* `NoCommunication.partialTraceB` & `NoCommunication.partialTraceA`: partial traces over
  subsystems `B` and `A`.
* `NoCommunication.IsDensityMatrix`: positive semidefinite matrix of trace `1`, with
  `isDensityMatrix_partialTraceB` showing `partialTraceB` preserves density matrices.
* `NoCommunication.localOpB` & `NoCommunication.localChannelB`: local operators `I_A ⊗ E` and
  Kraus channels `∑_k (I_A ⊗ E_k) ρ (I_A ⊗ E_k)†` acting on subsystem `B`.
* `NoCommunication.no_communication_kraus`: **No-communication theorem (general CPTP Kraus
  channel)**: if `∑ k, (E k)ᴴ * E k = 1`, then `partialTraceB (localChannelB E ρ) = partialTraceB ρ`.
* `NoCommunication.no_communication_unitary`: invariance of `partialTraceB` under any local
  unitary `U` on `B` (`Uᴴ * U = 1`).
* `NoCommunication.no_communication_projective_measurement`: invariance of `partialTraceB` under
  any local projective measurement `{P_k}` on `B` (`P_kᴴ = P_k`, `P_k^2 = P_k`, `∑_k P_k = 1`).
* `NoCommunication.no_communication_expectation`: invariance of Alice's measurement expectation
  values `Tr((M ⊗ I_B) ρ') = Tr((M ⊗ I_B) ρ)` for every observable `M` on `A`.
* `NoCommunication.no_communication_kraus_A`: symmetric version for local channels on `A`.
-/

public section

namespace NoCommunication

open Matrix Finset
open scoped Matrix ComplexOrder

section Definitions

variable {α β γ : Type*}

/-- Partial trace over subsystem `B`: `(Tr_B ρ)_{i, j} = ∑ b, ρ (i, b) (j, b)`. -/
@[expose] def partialTraceB [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => ∑ b : β, ρ (i, b) (j, b)

/-- Partial trace over subsystem `A`: `(Tr_A ρ)_{b₁, b₂} = ∑ a, ρ (a, b₁) (a, b₂)`. -/
@[expose] def partialTraceA [Fintype α] (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : α, ρ (a, b₁) (a, b₂)

/-- A quantum density matrix is a positive semidefinite complex matrix of trace `1`. -/
@[expose] def IsDensityMatrix [Fintype γ] (ρ : Matrix γ γ ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Local operator `I_A ⊗ E` acting on subsystem `B`. -/
@[expose] def localOpB [DecidableEq α] (E : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) E

/-- Local operator `E ⊗ I_B` acting on subsystem `A`. -/
@[expose] def localOpA [DecidableEq β] (E : Matrix α α ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.kroneckerMap (· * ·) E (1 : Matrix β β ℂ)

/-- Local Kraus quantum channel on subsystem `B`: `ρ ↦ ∑ k, (I_A ⊗ E k) * ρ * (I_A ⊗ E k)ᴴ`. -/
@[expose] def localChannelB [Fintype α] [Fintype β] [DecidableEq α] {κ : Type*} [Fintype κ]
    (E : κ → Matrix β β ℂ) (ρ : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  ∑ k : κ, localOpB (E k) * ρ * (localOpB (E k))ᴴ

/-- Local Kraus quantum channel on subsystem `A`: `ρ ↦ ∑ k, (E k ⊗ I_B) * ρ * (E k ⊗ I_B)ᴴ`. -/
@[expose] def localChannelA [Fintype α] [Fintype β] [DecidableEq β] {κ : Type*} [Fintype κ]
    (E : κ → Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  ∑ k : κ, localOpA (E k) * ρ * (localOpA (E k))ᴴ

end Definitions

section BasicProperties

variable {α β : Type*}

@[simp]
theorem partialTraceB_apply [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) (i j : α) :
    partialTraceB ρ i j = ∑ b : β, ρ (i, b) (j, b) := rfl

@[simp]
theorem partialTraceA_apply [Fintype α] (ρ : Matrix (α × β) (α × β) ℂ) (b₁ b₂ : β) :
    partialTraceA ρ b₁ b₂ = ∑ a : α, ρ (a, b₁) (a, b₂) := rfl

theorem partialTraceB_sum [Fintype β] {κ : Type*} (s : Finset κ)
    (f : κ → Matrix (α × β) (α × β) ℂ) :
    partialTraceB (∑ k ∈ s, f k) = ∑ k ∈ s, partialTraceB (f k) := by
  ext i j
  simp only [partialTraceB_apply, Matrix.sum_apply]
  exact Finset.sum_comm

theorem partialTraceA_sum [Fintype α] {κ : Type*} (s : Finset κ)
    (f : κ → Matrix (α × β) (α × β) ℂ) :
    partialTraceA (∑ k ∈ s, f k) = ∑ k ∈ s, partialTraceA (f k) := by
  ext b₁ b₂
  simp only [partialTraceA_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- The trace of the reduced matrix `Tr_B(ρ)` equals the full trace `Tr(ρ)`. -/
theorem trace_partialTraceB [Fintype α] [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) :
    (partialTraceB ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceB_apply]
  exact (Fintype.sum_prod_type fun p : α × β => ρ p p).symm

/-- The partial trace of a product state `ρ_A ⊗ ρ_B` is `Tr(ρ_B) • ρ_A`. -/
theorem partialTraceB_kronecker [Fintype β] (ρA : Matrix α α ℂ) (ρB : Matrix β β ℂ) :
    partialTraceB (Matrix.kroneckerMap (· * ·) ρA ρB) = ρB.trace • ρA := by
  ext i j
  simp only [partialTraceB_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- `partialTraceB` preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceB [Fintype α] [Fintype β] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceB ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hρ_dot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, partialTraceB_apply, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hH := congrFun (congrFun hρ.isHermitian (i, b)) (j, b)
    simpa [Matrix.conjTranspose_apply] using hH
  · have hsum : star x ⬝ᵥ (partialTraceB ρ).mulVec x =
        ∑ b : β, star (fun p : α × β => if p.2 = b then x p.1 else 0) ⬝ᵥ
          ρ.mulVec (fun p : α × β => if p.2 = b then x p.1 else 0) := by
      have hrhs : ∀ b : β,
          star (fun p : α × β => if p.2 = b then x p.1 else 0) ⬝ᵥ
            ρ.mulVec (fun p : α × β => if p.2 = b then x p.1 else 0) =
            ∑ i : α, ∑ j : α, star (x i) * (ρ (i, b) (j, b) * x j) := by
        intro b
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb']
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        · intro b' _ hb'; simp [hb']
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      simp_rw [hrhs]
      simp only [dotProduct, Matrix.mulVec, partialTraceB_apply, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      calc ∑ i : α, ∑ j : α, ∑ b : β, star (x i) * (ρ (i, b) (j, b) * x j)
          = ∑ i : α, ∑ b : β, ∑ j : α, star (x i) * (ρ (i, b) (j, b) * x j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b : β, ∑ i : α, ∑ j : α, star (x i) * (ρ (i, b) (j, b) * x j) := Finset.sum_comm
    rw [hsum]
    exact Finset.sum_nonneg fun b _ => hρ_dot _

/-- `partialTraceB` maps bipartite density matrices to reduced density matrices on `A`. -/
theorem isDensityMatrix_partialTraceB [Fintype α] [Fintype β] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (partialTraceB ρ) :=
  ⟨posSemidef_partialTraceB hρ.1, by rw [trace_partialTraceB, hρ.2]⟩

/-- For any observable `M` on `A`, `Tr((M ⊗ I_B) * ρ) = Tr(M * Tr_B(ρ))`. -/
theorem trace_localOpA_mul [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    (localOpA M * ρ).trace = (M * partialTraceB ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, localOpA, Matrix.kroneckerMap_apply,
    Matrix.one_apply, partialTraceB_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Fintype.sum_prod_type]
  trans ∑ b : β, ∑ k : α, M i k * ρ (k, b) (i, b)
  · refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]

end BasicProperties

section NoCommunicationTheorems

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
private lemma localOpB_mul_apply (E : Matrix β β ℂ) (ρ : Matrix (α × β) (α × β) ℂ)
    (i j : α) (b₁ b₂ : β) :
    (localOpB (α := α) E * ρ) (i, b₁) (j, b₂) = ∑ k : β, E b₁ k * ρ (i, k) (j, b₂) := by
  simp only [Matrix.mul_apply, localOpB, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'; simp [Ne.symm hi']
  · intro hi; exact (hi (Finset.mem_univ i)).elim

omit [DecidableEq β] in
private lemma mul_localOpB_conjTranspose_apply (M : Matrix (α × β) (α × β) ℂ) (E : Matrix β β ℂ)
    (i j : α) (b₁ b₂ : β) :
    (M * (localOpB (α := α) E)ᴴ) (i, b₁) (j, b₂) = ∑ l : β, M (i, b₁) (j, l) * (Eᴴ) l b₂ := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, localOpB, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [Ne.symm hj']
  · intro hj; exact (hj (Finset.mem_univ j)).elim

omit [DecidableEq β] in
/-- **Cyclic property of partial trace for local operators on `B`**:
`Tr_B((I_A ⊗ E) ρ (I_A ⊗ E)†) = Tr_B((I_A ⊗ E† E) ρ)`. -/
theorem partialTraceB_localOpB_conj (E : Matrix β β ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    partialTraceB (localOpB E * ρ * (localOpB E)ᴴ) =
      partialTraceB (localOpB (Eᴴ * E) * ρ) := by
  ext i j
  simp only [partialTraceB_apply]
  simp_rw [mul_localOpB_conjTranspose_apply, localOpB_mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  calc ∑ b : β, ∑ l : β, ∑ k : β, E b k * ρ (i, k) (j, l) * Eᴴ l b
      = ∑ b : β, ∑ l : β, ∑ k : β, Eᴴ l b * E b k * ρ (i, k) (j, l) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ l : β, ∑ b : β, ∑ k : β, Eᴴ l b * E b k * ρ (i, k) (j, l) := Finset.sum_comm
    _ = ∑ l : β, ∑ k : β, ∑ b : β, Eᴴ l b * E b k * ρ (i, k) (j, l) := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_comm

/-- **No-communication theorem (general CPTP Kraus channel on `B`)**:
if `{E_k}` is any trace-preserving family of Kraus operators on subsystem `B`
(`∑ k, (E k)ᴴ * E k = 1`), then the reduced state on subsystem `A` is completely invariant:
`partialTraceB (localChannelB E ρ) = partialTraceB ρ`. -/
theorem no_communication_kraus {κ : Type*} [Fintype κ]
    (E : κ → Matrix β β ℂ) (hTP : ∑ k : κ, (E k)ᴴ * E k = 1)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    partialTraceB (localChannelB E ρ) = partialTraceB ρ := by
  unfold localChannelB
  rw [partialTraceB_sum]
  simp_rw [partialTraceB_localOpB_conj]
  rw [← partialTraceB_sum]
  have hsum : ∑ k : κ, localOpB ((E k)ᴴ * E k) * ρ = ρ := by
    rw [← Finset.sum_mul]
    have hop : ∑ k : κ, localOpB (α := α) ((E k)ᴴ * E k) = 1 := by
      ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
      simp only [Matrix.sum_apply, localOpB, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Prod.mk.injEq]
      rw [← Finset.mul_sum]
      have hTP_entry := congrFun (congrFun hTP b₁) b₂
      simp only [Matrix.sum_apply, Matrix.one_apply] at hTP_entry
      rw [hTP_entry]
      split_ifs <;> simp_all
    rw [hop, Matrix.one_mul]
  rw [hsum]

/-- **No-communication theorem (local unitary on `B`)**:
any local unitary transformation `U` on `B` (`Uᴴ * U = 1`) leaves `Tr_B(ρ)` invariant. -/
theorem no_communication_unitary (U : Matrix β β ℂ) (hU : Uᴴ * U = 1)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    partialTraceB (localOpB U * ρ * (localOpB U)ᴴ) = partialTraceB ρ := by
  have h := no_communication_kraus (κ := Unit) (fun _ => U) (by simpa using hU) ρ
  simpa [localChannelB] using h

/-- **No-communication theorem (local projective measurement on `B`)**:
for any projective measurement `{P_k}` on `B` (`P_kᴴ = P_k`, `P_k * P_k = P_k`, `∑ k, P_k = 1`),
the post-measurement ensemble `∑ k, (I_A ⊗ P_k) ρ (I_A ⊗ P_k)ᴴ` has the same reduced state on `A`. -/
theorem no_communication_projective_measurement {κ : Type*} [Fintype κ]
    (P : κ → Matrix β β ℂ)
    (hHerm : ∀ k, (P k)ᴴ = P k)
    (hIdem : ∀ k, P k * P k = P k)
    (hSum : ∑ k : κ, P k = 1)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    partialTraceB (localChannelB P ρ) = partialTraceB ρ := by
  refine no_communication_kraus P ?_ ρ
  simp_rw [hHerm, hIdem]
  exact hSum

/-- **No-communication theorem (observable expectation values on `A`)**:
for any local CPTP channel `{E_k}` on `B` and any observable `M` on `A`, Alice's expectation
value `Tr((M ⊗ I_B) ρ')` is completely unaffected by Bob's operation. -/
theorem no_communication_expectation {κ : Type*} [Fintype κ]
    (E : κ → Matrix β β ℂ) (hTP : ∑ k : κ, (E k)ᴴ * E k = 1)
    (M : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    (localOpA M * localChannelB E ρ).trace = (localOpA M * ρ).trace := by
  rw [trace_localOpA_mul, trace_localOpA_mul, no_communication_kraus E hTP ρ]

omit [DecidableEq α] in
private lemma localOpA_mul_apply (E : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ)
    (i j : α) (b₁ b₂ : β) :
    (localOpA (β := β) E * ρ) (i, b₁) (j, b₂) = ∑ k : α, E i k * ρ (k, b₁) (j, b₂) := by
  simp only [Matrix.mul_apply, localOpA, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single b₁]
  · simp
  · intro b' _ hb'; simp [Ne.symm hb']
  · intro hb; exact (hb (Finset.mem_univ b₁)).elim

omit [DecidableEq α] in
private lemma mul_localOpA_conjTranspose_apply (M : Matrix (α × β) (α × β) ℂ) (E : Matrix α α ℂ)
    (i j : α) (b₁ b₂ : β) :
    (M * (localOpA (β := β) E)ᴴ) (i, b₁) (j, b₂) = ∑ l : α, M (i, b₁) (l, b₂) * (Eᴴ) l j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, localOpA, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single b₂]
  · simp
  · intro b' _ hb'; simp [Ne.symm hb']
  · intro hb; exact (hb (Finset.mem_univ b₂)).elim

/-- **Symmetric no-communication theorem (local CPTP Kraus channel on `A`)**:
if `{E_k}` is any trace-preserving family of Kraus operators on `A` (`∑ k, (E k)ᴴ * E k = 1`),
then the reduced state on subsystem `B` is completely invariant:
`partialTraceA (localChannelA E ρ) = partialTraceA ρ`. -/
theorem no_communication_kraus_A {κ : Type*} [Fintype κ]
    (E : κ → Matrix α α ℂ) (hTP : ∑ k : κ, (E k)ᴴ * E k = 1)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    partialTraceA (localChannelA E ρ) = partialTraceA ρ := by
  unfold localChannelA
  rw [partialTraceA_sum]
  have hconj : ∀ k : κ,
      partialTraceA (localOpA (E k) * ρ * (localOpA (E k))ᴴ) =
        partialTraceA (localOpA ((E k)ᴴ * E k) * ρ) := by
    intro k
    ext b₁ b₂
    simp only [partialTraceA_apply]
    simp_rw [mul_localOpA_conjTranspose_apply, localOpA_mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    calc ∑ a : α, ∑ l : α, ∑ m : α, E k a m * ρ (m, b₁) (l, b₂) * (E k)ᴴ l a
        = ∑ a : α, ∑ l : α, ∑ m : α, (E k)ᴴ l a * E k a m * ρ (m, b₁) (l, b₂) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ l : α, ∑ a : α, ∑ m : α, (E k)ᴴ l a * E k a m * ρ (m, b₁) (l, b₂) := Finset.sum_comm
      _ = ∑ l : α, ∑ m : α, ∑ a : α, (E k)ᴴ l a * E k a m * ρ (m, b₁) (l, b₂) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
  simp_rw [hconj]
  rw [← partialTraceA_sum]
  have hsum : ∑ k : κ, localOpA (β := β) ((E k)ᴴ * E k) * ρ = ρ := by
    rw [← Finset.sum_mul]
    have hop : ∑ k : κ, localOpA (β := β) ((E k)ᴴ * E k) = 1 := by
      ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
      simp only [Matrix.sum_apply, localOpA, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Prod.mk.injEq]
      rw [← Finset.sum_mul]
      have hTP_entry := congrFun (congrFun hTP i₁) i₂
      simp only [Matrix.sum_apply, Matrix.one_apply] at hTP_entry
      rw [hTP_entry]
      split_ifs <;> simp_all
    rw [hop, Matrix.one_mul]
  rw [hsum]

end NoCommunicationTheorems

end NoCommunication

end
