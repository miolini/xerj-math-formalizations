/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# No-Communication Theorem

This file formalizes the **No-communication theorem** in quantum information theory on a
finite-dimensional bipartite system `Fin m × Fin n`:
1. `partialTraceA ρ`: the partial trace over Alice's subsystem `Fin m`, yielding Bob's reduced
   density matrix on `Fin n`.
2. `applyLocalA E ρ`: Alice's local trace-preserving Kraus / CPTP quantum operation
   `∑ k, (E k ⊗ₖ 1) * ρ * ((E k)ᴴ ⊗ₖ 1)` with `∑ k, (E k)ᴴ * E k = 1`.
3. `no_communication`: `partialTraceA (applyLocalA E ρ) = partialTraceA ρ`.
4. `no_communication_observable`: for every observable / POVM element `M_B` on Bob's system,
   `Tr((1 ⊗ₖ M_B) * applyLocalA E ρ) = Tr(M_B * partialTraceA ρ)`.
5. `no_communication_unitary` and `no_communication_measurement`: specializations to local
   unitaries and projective measurements.
-/

namespace NoCommunication

open Matrix
open scoped Kronecker

public section

/-- Partial trace over Alice's subsystem `Fin m` of a bipartite operator `ρ` on `Fin m × Fin n`. -/
@[expose] public def partialTraceA {m n : ℕ}
    (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j₁ j₂ => ∑ i : Fin m, ρ (i, j₁) (i, j₂)

/-- Alice's local Kraus operation `(E k ⊗ₖ 1) * ρ * ((E k)ᴴ ⊗ₖ 1)` summed over Kraus index `k`. -/
@[expose] public def applyLocalA {m n r : ℕ} (E : Fin r → Matrix (Fin m) (Fin m) ℂ)
    (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  ∑ k : Fin r, (E k ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ *
    ((E k)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))

/-- **No-communication theorem**: any local trace-preserving Kraus operation on Alice's
subsystem leaves Bob's reduced density matrix `partialTraceA ρ` invariant. -/
public theorem no_communication {m n r : ℕ} (E : Fin r → Matrix (Fin m) (Fin m) ℂ)
    (hTP : ∑ k : Fin r, (E k)ᴴ * E k = 1)
    (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    partialTraceA (applyLocalA E ρ) = partialTraceA ρ := by
  ext j₁ j₂
  simp only [partialTraceA, applyLocalA, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  have hterm : ∀ k : Fin r, ∀ i : Fin m,
      (∑ x : Fin m, ∑ y : Fin n,
        (∑ x₁ : Fin m, ∑ y₁ : Fin n,
          (E k ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) (i, j₁) (x₁, y₁) * ρ (x₁, y₁) (x, y)) *
        ((E k)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) (x, y) (i, j₂)) =
      ∑ x : Fin m, ∑ x₁ : Fin m, (E k)ᴴ x i * E k i x₁ * ρ (x₁, j₁) (x, j₂) := by
    intro k i
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul,
      Finset.sum_ite_eq']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : (∑ x : Fin r, ∑ i : Fin m, ∑ x₁ : Fin m, ∑ x₂ : Fin m,
      (E x)ᴴ x₁ i * E x i x₂ * ρ (x₂, j₁) (x₁, j₂)) =
      ∑ x₁ : Fin m, ∑ x₂ : Fin m,
        (∑ x : Fin r, ((E x)ᴴ * E x) x₁ x₂) * ρ (x₂, j₁) (x₁, j₂) := by
    calc (∑ x : Fin r, ∑ i : Fin m, ∑ x₁ : Fin m, ∑ x₂ : Fin m,
            (E x)ᴴ x₁ i * E x i x₂ * ρ (x₂, j₁) (x₁, j₂))
        = ∑ x : Fin r, ∑ x₁ : Fin m, ∑ x₂ : Fin m, ∑ i : Fin m,
            (E x)ᴴ x₁ i * E x i x₂ * ρ (x₂, j₁) (x₁, j₂) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
      _ = ∑ x₁ : Fin m, ∑ x₂ : Fin m, ∑ x : Fin r, ∑ i : Fin m,
            (E x)ᴴ x₁ i * E x i x₂ * ρ (x₂, j₁) (x₁, j₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
      _ = ∑ x₁ : Fin m, ∑ x₂ : Fin m,
            (∑ x : Fin r, ((E x)ᴴ * E x) x₁ x₂) * ρ (x₂, j₁) (x₁, j₂) := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul, Matrix.mul_apply]
  rw [hswap]
  have hsum : ∀ x₁ x₂ : Fin m, (∑ x : Fin r, ((E x)ᴴ * E x) x₁ x₂) =
      (1 : Matrix (Fin m) (Fin m) ℂ) x₁ x₂ := by
    intro x₁ x₂
    rw [← Matrix.sum_apply, hTP]
  simp only [hsum, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Expectation value of a Bob-local observable `M_B` on a bipartite state `σ` depends only on
Bob's reduced density matrix `partialTraceA σ`. -/
public theorem bob_expectation_eq_partialTraceA {m n : ℕ}
    (M_B : Matrix (Fin n) (Fin n) ℂ)
    (σ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix.trace (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ M_B) * σ) =
      Matrix.trace (M_B * partialTraceA σ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceA, Matrix.of_apply,
    Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ y x : Fin m,
      (∑ x₁ : Fin n, if x = y then M_B j x₁ * σ (y, x₁) (x, j) else 0) =
        if x = y then ∑ x₁ : Fin n, M_B j x₁ * σ (y, x₁) (x, j) else 0 :=
    fun y x => by split_ifs <;> simp
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- **No-communication for Bob's observables**: for any observable / POVM element `M_B` on
Bob's system, `Tr((1 ⊗ₖ M_B) * applyLocalA E ρ) = Tr(M_B * partialTraceA ρ)`. -/
public theorem no_communication_observable {m n r : ℕ}
    (E : Fin r → Matrix (Fin m) (Fin m) ℂ)
    (hTP : ∑ k : Fin r, (E k)ᴴ * E k = 1)
    (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (M_B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ M_B) * applyLocalA E ρ) =
      Matrix.trace (M_B * partialTraceA ρ) := by
  rw [bob_expectation_eq_partialTraceA, no_communication E hTP ρ]

/-- **Special case (local unitary)**: a local unitary `U ⊗ₖ 1` on Alice's subsystem preserves
Bob's reduced density matrix. -/
public theorem no_communication_unitary {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ * U = 1)
    (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    partialTraceA ((U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ *
      (Uᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) = partialTraceA ρ := by
  have h := no_communication (m := m) (n := n) (r := 1) (fun _ => U) (by simpa using hU) ρ
  simpa [applyLocalA] using h

/-- **Special case (projective measurement)**: a local projective measurement `{P_k}` on Alice's
subsystem (`∑ k, P k = 1`, `(P k)ᴴ * P k = P k`) preserves Bob's reduced density matrix. -/
public theorem no_communication_measurement {m n r : ℕ}
    (P : Fin r → Matrix (Fin m) (Fin m) ℂ)
    (hsum : ∑ k : Fin r, P k = 1) (hproj : ∀ k : Fin r, (P k)ᴴ * P k = P k)
    (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    partialTraceA (applyLocalA P ρ) = partialTraceA ρ :=
  no_communication P (by simp_rw [hproj]; exact hsum) ρ

end

end NoCommunication
